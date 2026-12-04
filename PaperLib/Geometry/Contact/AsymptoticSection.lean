module

public import PaperLib.Geometry.Contact.NearPeakApprox

import Mathlib.Data.Fin.VecNotation
import PaperLib.Geometry.Contact.PolynomialAvoidance

/-!
# Asymptotically Holomorphic Transverse Sections on Closed Contact 3-Manifolds

This module proves `exists_asymptoticallyHolomorphic_transverse_section`, constructing for all
sufficiently large `k ≥ k₀` a smooth complex-valued function `f : Y → ℂ` on a closed 3-manifold
equipped with a `UniformContactAtlas` such that:
1. `f` and its horizontal/Reeb derivatives satisfy uniform Donaldson–Mohsen–Giroux asymptotic
   bounds (`‖f‖ ≤ M`, `‖dX1 f‖, ‖dX2 f‖, ‖reebErr k f‖ ≤ M √k`, `‖dbarHor f‖ ≤ M`, and
   second/mixed derivatives `≤ M k`), and
2. `f` is uniformly `ε₀`-transverse to `0` along the contact planes: whenever `‖f y‖ < ε₀`,
   `c₀ √k ≤ ‖delHor U f y‖`.

The proof runs a non-circular `K`-color greedy perturbation over a `(ρ / √k)`-separated net `P`
using explicit polynomial avoidance (`exists_avoidance_point_of_poly_approx`) and near-peak
polynomial approximations (`exists_near_peak_poly_approx`), with all geometric parameters fixed
prior to `k₀`.

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II,
  Higher Education Press, Beijing, 2002, pp. 405–414.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

section AsymptoticSection

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-! ### 1. Finite Peak Sums and Uniform Global / Tail Bounds -/

/-- Linear combination of `peak0` and `peak1` centered at points of a finite set `S`. -/
private noncomputable def peakSum (k : ℝ) (S : Finset Y) (a b : Y → ℂ) : Y → ℂ :=
  fun y ↦ ∑ p ∈ S, (a p * peak0 U k p y + b p * peak1 U k p y)

omit U [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Y] in
private theorem contMDiff_cpx_const_mul (c : ℂ) {f : Y → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ c * f y) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp hf

private theorem contMDiff_peakSum (k : ℝ) (S : Finset Y) (a b : Y → ℂ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (peakSum U k S a b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : peakSum U k ∅ a b = fun _ ↦ 0 := funext fun _ ↦ by simp [peakSum]
    rw [heq]; exact contMDiff_const
  | @insert p s hp ih =>
    have heq : peakSum U k (insert p s) a b = fun y ↦
        (a p * peak0 U k p y + b p * peak1 U k p y) + peakSum U k s a b y :=
      funext fun y ↦ by dsimp only [peakSum]; exact Finset.sum_insert hp
    rw [heq]
    exact ((contMDiff_cpx_const_mul (a p) (contMDiff_peak0 U k p)).add
      (contMDiff_cpx_const_mul (b p) (contMDiff_peak1 U k p))).add ih

private theorem peakSum_union_disjoint [DecidableEq Y] (k : ℝ) {S₁ S₂ : Finset Y}
    (hdisj : Disjoint S₁ S₂) (a b : Y → ℂ) :
    peakSum U k (S₁ ∪ S₂) a b = fun y ↦ peakSum U k S₁ a b y + peakSum U k S₂ a b y :=
  funext fun y ↦ by dsimp only [peakSum]; exact Finset.sum_union hdisj

private theorem peakSum_congr (k : ℝ) {S : Finset Y} {a₁ b₁ a₂ b₂ : Y → ℂ}
    (ha : ∀ p ∈ S, a₁ p = a₂ p) (hb : ∀ p ∈ S, b₁ p = b₂ p) :
    peakSum U k S a₁ b₁ = peakSum U k S a₂ b₂ :=
  funext fun y ↦ Finset.sum_congr rfl fun p hp ↦ by rw [ha p hp, hb p hp]

/-- Generic linearity bound for any linear operator `L` on smooth functions applied to `peakSum`. -/
private theorem norm_op_peakSum_le (L : (Y → ℂ) → Y → ℂ)
    (h0 : ∀ y, L (fun _ ↦ 0) y = 0)
    (hadd : ∀ {f g : Y → ℂ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g →
      ∀ y, L (fun x ↦ f x + g x) y = L f y + L g y)
    (hmul : ∀ (c : ℂ) {f : Y → ℂ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f →
      ∀ y, L (fun x ↦ c * f x) y = c * L f y)
    {k δ B : ℝ} (hδ : 0 ≤ δ) (_hB : 0 ≤ B)
    (hB0 : ∀ p y, ‖L (peak0 U k p) y‖ ≤ B * Real.exp (-decayRate U * k * U.distY y p ^ 2))
    (hB1 : ∀ p y, ‖L (peak1 U k p) y‖ ≤ B * Real.exp (-decayRate U * k * U.distY y p ^ 2))
    {S : Finset Y} {a b : Y → ℂ} (hab : ∀ p ∈ S, ‖a p‖ ≤ δ ∧ ‖b p‖ ≤ δ) (y : Y) :
    ‖L (peakSum U k S a b) y‖ ≤
      2 * δ * B * ∑ p ∈ S, Real.exp (-decayRate U * k * U.distY y p ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : peakSum U k ∅ a b = fun _ ↦ 0 := funext fun _ ↦ by simp [peakSum]
    rw [heq, h0 y, norm_zero]; simp
  | @insert p s hp ih =>
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ a p * peak0 U k p x + b p * peak1 U k p x) :=
      (contMDiff_cpx_const_mul (a p) (contMDiff_peak0 U k p)).add
        (contMDiff_cpx_const_mul (b p) (contMDiff_peak1 U k p))
    have hs_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (peakSum U k s a b) := contMDiff_peakSum U k s a b
    have heq : peakSum U k (insert p s) a b = fun x ↦
        (a p * peak0 U k p x + b p * peak1 U k p x) + peakSum U k s a b x :=
      funext fun x ↦ by dsimp only [peakSum]; exact Finset.sum_insert hp
    rw [heq, hadd hf hs_sm y,
      hadd (contMDiff_cpx_const_mul (a p) (contMDiff_peak0 U k p))
        (contMDiff_cpx_const_mul (b p) (contMDiff_peak1 U k p)) y,
      hmul (a p) (contMDiff_peak0 U k p) y, hmul (b p) (contMDiff_peak1 U k p) y]
    have hap := hab p (Finset.mem_insert_self p s)
    have hih := ih fun q hq ↦ hab q (Finset.mem_insert_of_mem hq)
    have ht0 : ‖a p * L (peak0 U k p) y‖ ≤
        δ * (B * Real.exp (-decayRate U * k * U.distY y p ^ 2)) := by
      rw [norm_mul]; exact mul_le_mul hap.1 (hB0 p y) (norm_nonneg _) hδ
    have ht1 : ‖b p * L (peak1 U k p) y‖ ≤
        δ * (B * Real.exp (-decayRate U * k * U.distY y p ^ 2)) := by
      rw [norm_mul]; exact mul_le_mul hap.2 (hB1 p y) (norm_nonneg _) hδ
    rw [Finset.sum_insert hp, mul_add]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht0 ht1)) hih)
    linarith [show δ * (B * Real.exp (-decayRate U * k * U.distY y p ^ 2)) +
      δ * (B * Real.exp (-decayRate U * k * U.distY y p ^ 2)) =
      2 * δ * B * Real.exp (-decayRate U * k * U.distY y p ^ 2) by ring]

/-- Shorthand for the eleven Gaussian derivative estimates on `peak0` and `peak1`. -/
private abbrev PeakBounds (C_p k : ℝ) : Prop :=
  ∀ q y : Y,
    let E := Real.exp (-decayRate U * k * U.distY y q ^ 2)
    (‖peak0 U k q y‖ ≤ C_p * E ∧ ‖dX1 U (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
     ‖dX2 U (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧ ‖dbarHor U (peak0 U k q) y‖ ≤ C_p * E ∧
     ‖reebErr U k (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
     ‖dX1 U (reebErr U k (peak0 U k q)) y‖ ≤ C_p * k * E ∧
     ‖dX2 U (reebErr U k (peak0 U k q)) y‖ ≤ C_p * k * E ∧
     ‖dX11 U (peak0 U k q) y‖ ≤ C_p * k * E ∧ ‖dX12 U (peak0 U k q) y‖ ≤ C_p * k * E ∧
     ‖dX21 U (peak0 U k q) y‖ ≤ C_p * k * E ∧ ‖dX22 U (peak0 U k q) y‖ ≤ C_p * k * E) ∧
    (‖peak1 U k q y‖ ≤ C_p * E ∧ ‖dX1 U (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
     ‖dX2 U (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧ ‖dbarHor U (peak1 U k q) y‖ ≤ C_p * E ∧
     ‖reebErr U k (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
     ‖dX1 U (reebErr U k (peak1 U k q)) y‖ ≤ C_p * k * E ∧
     ‖dX2 U (reebErr U k (peak1 U k q)) y‖ ≤ C_p * k * E ∧
     ‖dX11 U (peak1 U k q) y‖ ≤ C_p * k * E ∧ ‖dX12 U (peak1 U k q) y‖ ≤ C_p * k * E ∧
     ‖dX21 U (peak1 U k q) y‖ ≤ C_p * k * E ∧ ‖dX22 U (peak1 U k q) y‖ ≤ C_p * k * E)

/-- All eleven Donaldson–Mohsen–Giroux derivative estimates for `peakSum U k S a b`. -/
private theorem peakSum_all_bounds {C_p k δ : ℝ} (hCp : 0 < C_p) (hk : 1 ≤ k) (hδ : 0 ≤ δ)
    (hpeak : PeakBounds U C_p k)
    {S : Finset Y} {a b : Y → ℂ} (hab : ∀ p ∈ S, ‖a p‖ ≤ δ ∧ ‖b p‖ ≤ δ) (y : Y) :
    let f := peakSum U k S a b
    let E_sum := ∑ p ∈ S, Real.exp (-decayRate U * k * U.distY y p ^ 2)
    ‖f y‖ ≤ 2 * δ * C_p * E_sum ∧
    ‖dX1 U f y‖ ≤ 2 * δ * C_p * Real.sqrt k * E_sum ∧
    ‖dX2 U f y‖ ≤ 2 * δ * C_p * Real.sqrt k * E_sum ∧
    ‖dbarHor U f y‖ ≤ 2 * δ * C_p * E_sum ∧
    ‖reebErr U k f y‖ ≤ 2 * δ * C_p * Real.sqrt k * E_sum ∧
    ‖dX1 U (reebErr U k f) y‖ ≤ 2 * δ * C_p * k * E_sum ∧
    ‖dX2 U (reebErr U k f) y‖ ≤ 2 * δ * C_p * k * E_sum ∧
    ‖dX11 U f y‖ ≤ 2 * δ * C_p * k * E_sum ∧
    ‖dX12 U f y‖ ≤ 2 * δ * C_p * k * E_sum ∧
    ‖dX21 U f y‖ ≤ 2 * δ * C_p * k * E_sum ∧
    ‖dX22 U f y‖ ≤ 2 * δ * C_p * k * E_sum := by
  have hk_nn : 0 ≤ k := by linarith
  have hsqk_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hB1 : 0 ≤ C_p * Real.sqrt k := mul_nonneg hCp.le hsqk_nn
  have hB2 : 0 ≤ C_p * k := mul_nonneg hCp.le hk_nn
  have h1 := norm_op_peakSum_le U (fun f ↦ f) (fun _ ↦ rfl) (fun {_ _} _ _ _ ↦ rfl)
    (fun _ {_} _ _ ↦ rfl) hδ hCp.le (fun p y ↦ (hpeak p y).1.1) (fun p y ↦ (hpeak p y).2.1) hab y
  have h2 := norm_op_peakSum_le U (dX1 U) (dX1_zero U) (fun {_ _} hf hg ↦ dX1_add U hf hg)
    (fun c {_} hf ↦ dX1_const_mul U c hf) hδ hB1
    (fun p y ↦ (hpeak p y).1.2.1) (fun p y ↦ (hpeak p y).2.2.1) hab y
  have h3 := norm_op_peakSum_le U (dX2 U) (dX2_zero U) (fun {_ _} hf hg ↦ dX2_add U hf hg)
    (fun c {_} hf ↦ dX2_const_mul U c hf) hδ hB1
    (fun p y ↦ (hpeak p y).1.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.1) hab y
  have h4 := norm_op_peakSum_le U (dbarHor U) (dbarHor_zero U)
    (fun {_ _} hf hg ↦ dbarHor_add U hf hg) (fun c {_} hf ↦ dbarHor_const_mul U c hf) hδ hCp.le
    (fun p y ↦ (hpeak p y).1.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.1) hab y
  have h5 := norm_op_peakSum_le U (reebErr U k) (reebErr_zero U k)
    (fun {_ _} hf hg ↦ reebErr_add U k hf hg) (fun c {_} hf ↦ reebErr_const_mul U k c hf) hδ hB1
    (fun p y ↦ (hpeak p y).1.2.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.2.1) hab y
  have h6 := norm_op_peakSum_le U (fun f ↦ dX1 U (reebErr U k f))
    (fun y ↦ by
      have : reebErr U k (fun _ ↦ 0) = fun _ ↦ 0 := funext fun x ↦ reebErr_zero U k x
      rw [this]; exact dX1_zero U y)
    (fun {f g} hf hg y ↦ by
      have : reebErr U k (fun x ↦ f x + g x) = fun x ↦ reebErr U k f x + reebErr U k g x :=
        funext fun x ↦ reebErr_add U k hf hg x
      rw [this]; exact dX1_add U (contMDiff_reebErr U k hf) (contMDiff_reebErr U k hg) y)
    (fun c {f} hf y ↦ by
      have : reebErr U k (fun x ↦ c * f x) = fun x ↦ c * reebErr U k f x :=
        funext fun x ↦ reebErr_const_mul U k c hf x
      rw [this]; exact dX1_const_mul U c (contMDiff_reebErr U k hf) y)
    hδ hB2 (fun p y ↦ (hpeak p y).1.2.2.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.2.2.1) hab y
  have h7 := norm_op_peakSum_le U (fun f ↦ dX2 U (reebErr U k f))
    (fun y ↦ by
      have : reebErr U k (fun _ ↦ 0) = fun _ ↦ 0 := funext fun x ↦ reebErr_zero U k x
      rw [this]; exact dX2_zero U y)
    (fun {f g} hf hg y ↦ by
      have : reebErr U k (fun x ↦ f x + g x) = fun x ↦ reebErr U k f x + reebErr U k g x :=
        funext fun x ↦ reebErr_add U k hf hg x
      rw [this]; exact dX2_add U (contMDiff_reebErr U k hf) (contMDiff_reebErr U k hg) y)
    (fun c {f} hf y ↦ by
      have : reebErr U k (fun x ↦ c * f x) = fun x ↦ c * reebErr U k f x :=
        funext fun x ↦ reebErr_const_mul U k c hf x
      rw [this]; exact dX2_const_mul U c (contMDiff_reebErr U k hf) y)
    hδ hB2 (fun p y ↦ (hpeak p y).1.2.2.2.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.2.2.2.1) hab y
  have h8 := norm_op_peakSum_le U (dX11 U) (dX11_zero U) (fun {_ _} hf hg ↦ dX11_add U hf hg)
    (fun c {_} hf ↦ dX11_const_mul U c hf) hδ hB2
    (fun p y ↦ (hpeak p y).1.2.2.2.2.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.2.2.2.2.1) hab y
  have h9 := norm_op_peakSum_le U (dX12 U) (dX12_zero U) (fun {_ _} hf hg ↦ dX12_add U hf hg)
    (fun c {_} hf ↦ dX12_const_mul U c hf) hδ hB2
    (fun p y ↦ (hpeak p y).1.2.2.2.2.2.2.2.2.1) (fun p y ↦ (hpeak p y).2.2.2.2.2.2.2.2.2.1) hab y
  have h10 := norm_op_peakSum_le U (dX21 U) (dX21_zero U) (fun {_ _} hf hg ↦ dX21_add U hf hg)
    (fun c {_} hf ↦ dX21_const_mul U c hf) hδ hB2
    (fun p y ↦ (hpeak p y).1.2.2.2.2.2.2.2.2.2.1)
    (fun p y ↦ (hpeak p y).2.2.2.2.2.2.2.2.2.2.1) hab y
  have h11 := norm_op_peakSum_le U (dX22 U) (dX22_zero U) (fun {_ _} hf hg ↦ dX22_add U hf hg)
    (fun c {_} hf ↦ dX22_const_mul U c hf) hδ hB2
    (fun p y ↦ (hpeak p y).1.2.2.2.2.2.2.2.2.2.2)
    (fun p y ↦ (hpeak p y).2.2.2.2.2.2.2.2.2.2.2) hab y
  refine ⟨h1, ?_, ?_, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using h2
  · simpa only [mul_assoc] using h3
  · simpa only [mul_assoc] using h5
  · simpa only [mul_assoc] using h6
  · simpa only [mul_assoc] using h7
  · simpa only [mul_assoc] using h8
  · simpa only [mul_assoc] using h9
  · simpa only [mul_assoc] using h10
  · simpa only [mul_assoc] using h11

/-! ### 2. `jetMap` Linearity and Tail / Global Bounds for `peakSum` -/

private theorem distY_symm (p q : Y) : U.distY p q = U.distY q p := by
  dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _

private theorem distY_triangle (p q r : Y) : U.distY p r ≤ U.distY p q + U.distY q r := by
  dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private theorem distY_scaleCube_le {k : ℝ} (hk : 1 ≤ k) (hk_r₀ : 2 / Real.sqrt k < U.r₀)
    (q : Y) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    U.distY ((U.chart q).symm (scaleCube k x)) q ≤ 2 * U.CLip / Real.sqrt k := by
  have hq0 : (U.chart q).symm 0 = q := by
    have h := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
    rwa [U.chart_self q] at h
  have hz_norm := norm_scaleCube_le hk hx
  have hz_cl : scaleCube k x ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
    mem_closedBall_zero_iff.mpr (hz_norm.trans hk_r₀.le)
  have h0_cl : (0 : ℂ × ℝ) ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ := mem_closedBall_self U.r₀_pos.le
  have hdl := U.dist_le_of_mem_closedBall q (scaleCube k x) hz_cl 0 h0_cl
  rw [hq0, sub_zero] at hdl
  calc U.distY ((U.chart q).symm (scaleCube k x)) q
      ≤ U.CLip * ‖scaleCube k x‖ := hdl
    _ ≤ U.CLip * (2 / Real.sqrt k) := mul_le_mul_of_nonneg_left hz_norm U.CLip_pos.le
    _ = 2 * U.CLip / Real.sqrt k := by ring

private theorem jetMap_scaledQuot_peakSum {k : ℝ} (hk : 1 ≤ k) (hk_r₀ : 2 / Real.sqrt k < U.r₀)
    (q : Y) (S : Finset Y) (a b : Y → ℂ) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    jetMap (scaledQuot U k q (peakSum U k S a b)) x =
      (∑ p ∈ S, (a p * (jetMap (scaledQuot U k q (peak0 U k p)) x).1 +
          b p * (jetMap (scaledQuot U k q (peak1 U k p)) x).1),
       ∑ p ∈ S, (a p * (jetMap (scaledQuot U k q (peak0 U k p)) x).2 +
          b p * (jetMap (scaledQuot U k q (peak1 U k p)) x).2)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : scaledQuot U k q (peakSum U k ∅ a b) = fun _ ↦ 0 := by
      funext u; simp [scaledQuot_def, peakSum]
    rw [heq, jetMap_zero]; simp
  | @insert p s hp ih =>
    have hf0 : DifferentiableAt ℝ (scaledQuot U k q (peak0 U k p)) x :=
      differentiableAt_scaledQuot U hk hk_r₀ q (contMDiff_peak0 U k p) hx
    have hf1 : DifferentiableAt ℝ (scaledQuot U k q (peak1 U k p)) x :=
      differentiableAt_scaledQuot U hk hk_r₀ q (contMDiff_peak1 U k p) hx
    have hfs : DifferentiableAt ℝ (scaledQuot U k q (peakSum U k s a b)) x :=
      differentiableAt_scaledQuot U hk hk_r₀ q (contMDiff_peakSum U k s a b) hx
    have heq : scaledQuot U k q (peakSum U k (insert p s) a b) = fun u ↦
        (a p * scaledQuot U k q (peak0 U k p) u + b p * scaledQuot U k q (peak1 U k p) u) +
        scaledQuot U k q (peakSum U k s a b) u := by
      funext u
      dsimp only [scaledQuot_def, peakSum]
      rw [Finset.sum_insert hp, add_div, add_div, mul_div_assoc, mul_div_assoc]
    rw [heq, jetMap_add ((hf0.const_mul (a p)).fun_add (hf1.const_mul (b p))) hfs,
      jetMap_add (hf0.const_mul (a p)) (hf1.const_mul (b p)),
      jetMap_const_mul (a p) hf0, jetMap_const_mul (b p) hf1, ih]
    refine Prod.ext ?_ ?_ <;> simp [Finset.sum_insert hp]

/-- Global `jetMap` norm bound for `peakSum` given a uniform Gaussian sum bound `E_bound`. -/
private theorem jetMap_peakSum_le_of_gaussian {C_p k δ E_bound : ℝ}
    (hCp : 0 < C_p) (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hE : 0 ≤ E_bound)
    (hk_small : 2 / Real.sqrt k < min U.rTr (U.δTr / U.CLip))
    (hpeak : PeakBounds U C_p k)
    (q : Y) {S : Finset Y} {a b : Y → ℂ} (hab : ∀ p ∈ S, ‖a p‖ ≤ δ ∧ ‖b p‖ ≤ δ)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube)
    (hsum_le : ∑ p ∈ S,
        Real.exp (-decayRate U * k * U.distY ((U.chart q).symm (scaleCube k x)) p ^ 2) ≤ E_bound) :
    ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).1‖ ≤
      6 * (12 * (1 + U.CTr)) * C_p * E_bound * δ ∧
    ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).2‖ ≤
      6 * (12 * (1 + U.CTr)) * C_p * E_bound * δ := by
  set y := (U.chart q).symm (scaleCube k x)
  have hsqk_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hall := peakSum_all_bounds U hCp hk hδ hpeak hab y
  set M₀ : ℝ := 2 * δ * C_p * E_bound
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hf0 : ‖peakSum U k S a b y‖ ≤ M₀ :=
    hall.1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hf1 : ‖dX1 U (peakSum U k S a b) y‖ ≤ M₀ * Real.sqrt k := by
    refine hall.2.1.trans ?_
    rw [show M₀ * Real.sqrt k = (2 * δ * C_p * Real.sqrt k) * E_bound by dsimp only [M₀]; ring]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hf2 : ‖dX2 U (peakSum U k S a b) y‖ ≤ M₀ * Real.sqrt k := by
    refine hall.2.2.1.trans ?_
    rw [show M₀ * Real.sqrt k = (2 * δ * C_p * Real.sqrt k) * E_bound by dsimp only [M₀]; ring]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hfR : ‖reebErr U k (peakSum U k S a b) y‖ ≤ M₀ * Real.sqrt k := by
    refine hall.2.2.2.2.1.trans ?_
    rw [show M₀ * Real.sqrt k = (2 * δ * C_p * Real.sqrt k) * E_bound by dsimp only [M₀]; ring]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hjet := jetMap_norm_le_of_global_bounds U hk hk_small q (contMDiff_peakSum U k S a b) hx
    hM₀_nn hM₀_nn hM₀_nn hf0 hf1 hf2 hfR
  have heq : 12 * (1 + U.CTr) * (M₀ + M₀ + M₀) = 6 * (12 * (1 + U.CTr)) * C_p * E_bound * δ := by
    dsimp only [M₀]; ring
  exact ⟨hjet.1.trans_eq heq, hjet.2.trans_eq heq⟩

/-! ### 3. Single-Point Avoidance Lemma for `peakSum` -/

/-- For a natural `m ≥ (2 * C_R + γ / 2) * R ^ 2`, `exp(2 * C_R * R ^ 2) / 2 ^ (2 * m) ≤
exp(-(γ / 2) * R ^ 2)`. -/
private theorem exp_div_two_pow_le {C_R γ R : ℝ} (_hCR : 0 < C_R) (_hγ : 0 < γ) (m : ℕ)
    (hm : (2 * C_R + γ / 2) * R ^ 2 ≤ (m : ℝ)) :
    Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ (2 * m) ≤ Real.exp (-(γ / 2) * R ^ 2) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [div_le_iff₀ h2m_pos]
  have h1 : Real.exp ((2 * C_R + γ / 2) * R ^ 2) ≤ (2 : ℝ) ^ (2 * m) := by
    calc Real.exp ((2 * C_R + γ / 2) * R ^ 2)
        ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (exp_one_le_three.trans (by norm_num)) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have hsplit : Real.exp (2 * C_R * R ^ 2) =
      Real.exp (-(γ / 2) * R ^ 2) * Real.exp ((2 * C_R + γ / 2) * R ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Elementary exponential upper bound `C * L ^ p ≤ exp(C + p * L)` for `C ≥ 0, L ≥ 1`. -/
private theorem mul_pow_le_exp_linear {C L : ℝ} (_hC : 0 ≤ C) (hL : 1 ≤ L) (p : ℕ) :
    C * L ^ p ≤ Real.exp (C + (p : ℝ) * L) := by
  have h1 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have h2 : L ^ p ≤ Real.exp ((p : ℝ) * L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp L]) p
  calc C * L ^ p ≤ Real.exp C * Real.exp ((p : ℝ) * L) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos C).le
    _ = Real.exp (C + (p : ℝ) * L) := (Real.exp_add _ _).symm

/-- Contact `ℂ × ℂ` specialization of `exists_avoidance_point_of_poly_approx`. -/
private lemma avoid_cpx_pair_of_approx
    {G : (Fin 3 → ℝ) → ℂ × ℂ} {S : Set (Fin 3 → ℝ)} {d : ℕ} (hd : 1 ≤ d)
    (Q1 Q2 : CpxPoly) (hQ1 : Q1.deg ≤ d) (hQ2 : Q2.deg ≤ d) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 2 * ε ≤ δ / (16 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3))
    (happrox : ∀ x ∈ S, ‖(G x).1 - Q1.eval x‖ ≤ ε ∧ ‖(G x).2 - Q2.eval x‖ ≤ ε) :
    ∃ a b : ℂ, ‖a‖ ≤ δ ∧ ‖b‖ ≤ δ ∧
      ∀ x ∈ S, δ / (32 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3) ≤
        max ‖(G x).1 + a‖ ‖(G x).2 + b‖ := by
  let p_vec : Fin 4 → MvPolynomial (Fin 3) ℝ := ![Q1.re, Q1.im, Q2.re, Q2.im]
  have hp_deg : ∀ i : Fin 4, (p_vec i).totalDegree ≤ d := fun i ↦ by
    fin_cases i <;> [exact (le_max_left _ _).trans hQ1; exact (le_max_right _ _).trans hQ1;
      exact (le_max_left _ _).trans hQ2; exact (le_max_right _ _).trans hQ2]
  have hden_le : (2 * (4 : ℝ) * (((3 + 2) * (max d 1) ^ 3 + 2 * 4 : ℕ) : ℝ) ^ 2) ≤
      16 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3 := by
    rw [max_eq_left hd]
    set X : ℝ := ((5 * d ^ 3 + 8 : ℕ) : ℝ)
    have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; norm_cast; omega
    have hX9 : ((5 * d ^ 3 + 9 : ℕ) : ℝ) = X + 1 := by dsimp only [X]; push_cast; ring
    rw [hX9]; nlinarith
  have hε' : 2 * ε ≤ δ / (2 * (4 : ℝ) * (((3 + 2) * (max d 1) ^ 3 + 2 * 4 : ℕ) : ℝ) ^ 2) :=
    hε.trans (div_le_div_of_nonneg_left hδ.le (by positivity) hden_le)
  let G_vec : (Fin 3 → ℝ) → Fin 4 → ℝ := fun x ↦
    ![(G x).1.re, (G x).1.im, (G x).2.re, (G x).2.im]
  have happrox_real : ∀ x ∈ S, ∀ j : Fin 4, |G_vec x j - MvPolynomial.eval x (p_vec j)| ≤ ε := by
    intro x hx j; obtain ⟨h1, h2⟩ := happrox x hx
    fin_cases j <;> [
      simpa [G_vec, p_vec, CpxPoly.eval_def] using (Complex.abs_re_le_norm _).trans h1;
      simpa [G_vec, p_vec, CpxPoly.eval_def] using (Complex.abs_im_le_norm _).trans h1;
      simpa [G_vec, p_vec, CpxPoly.eval_def] using (Complex.abs_re_le_norm _).trans h2;
      simpa [G_vec, p_vec, CpxPoly.eval_def] using (Complex.abs_im_le_norm _).trans h2]
  obtain ⟨v, hv_le, hv_avoid⟩ := exists_avoidance_point_of_poly_approx
    (m := 3) (n := 4) (by decide) p_vec hp_deg hδ hε' happrox_real
  let a_av : ℂ := ⟨v 0, v 1⟩
  let b_av : ℂ := ⟨v 2, v 3⟩
  have ha : ‖-a_av‖ ≤ δ := by
    rw [norm_neg]
    exact (Complex.norm_le_abs_re_add_abs_im a_av).trans (by linarith [hv_le 0, hv_le 1])
  have hb : ‖-b_av‖ ≤ δ := by
    rw [norm_neg]
    exact (Complex.norm_le_abs_re_add_abs_im b_av).trans (by linarith [hv_le 2, hv_le 3])
  refine ⟨-a_av, -b_av, ha, hb, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hv_avoid x hx
  have hj' := (div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith [hden_le] :
      4 * (4 : ℝ) * (((3 + 2) * (max d 1) ^ 3 + 2 * 4 : ℕ) : ℝ) ^ 2 ≤
        32 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3)).trans hj
  fin_cases j
  · rw [abs_sub_comm] at hj'; exact hj'.trans (by simpa [G_vec, a_av, sub_eq_add_neg] using
      (Complex.abs_re_le_norm ((G x).1 + -a_av)).trans (le_max_left _ ‖(G x).2 + -b_av‖))
  · rw [abs_sub_comm] at hj'; exact hj'.trans (by simpa [G_vec, a_av, sub_eq_add_neg] using
      (Complex.abs_im_le_norm ((G x).1 + -a_av)).trans (le_max_left _ ‖(G x).2 + -b_av‖))
  · rw [abs_sub_comm] at hj'; exact hj'.trans (by simpa [G_vec, b_av, sub_eq_add_neg] using
      (Complex.abs_re_le_norm ((G x).2 + -b_av)).trans (le_max_right ‖(G x).1 + -a_av‖ _))
  · rw [abs_sub_comm] at hj'; exact hj'.trans (by simpa [G_vec, b_av, sub_eq_add_neg] using
      (Complex.abs_im_le_norm ((G x).2 + -b_av)).trans (le_max_right ‖(G x).1 + -a_av‖ _))

/-- Single-point quantitative avoidance for `jetMap (scaledQuot U k q (peakSum U k S a b))`
on `unitCube`. Produces `(c_q, d_q)` of norm `≤ δ` so that adding `c_q * peak0 + d_q * peak1`
makes the 1-jet avoid `0` by at least `δ / (32 * (5 * d ^ 3 + 9) ^ 3)` on `unitCube`. -/
private theorem exists_point_perturbation
    {C_p C_R C_k C_t C_tail ρ R k δ : ℝ}
    (hCp : 0 < C_p) (hCR : 0 < C_R) (hCk : 0 < C_k) (hCt : 0 < C_t) (hCtail : 0 < C_tail)
    (hρ : 0 < ρ) (hR : 2 * U.CLip + 1 ≤ R) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hk_small : 2 / Real.sqrt k < min U.rTr (U.δTr / U.CLip))
    (_hk_near : (R + 4 * U.CLip + 4) / Real.sqrt k <
      min (U.rTr / 2) (min (U.δTr / 2) (U.cLip * peakRadius U / 4)))
    (_hCk_le1 : C_k * R ^ 4 / Real.sqrt k ≤ 1)
    (hpeak : PeakBounds U C_p k)
    (hnear_approx : ∀ {q p : Y}, U.distY q p < R / Real.sqrt k →
      ∀ {n : ℕ}, 2 * (C_R * R ^ 2) ≤ (n : ℝ) →
      ∃ (P0_1 P0_2 P1_1 P1_2 : CpxPoly),
        P0_1.deg ≤ 2 * n + 3 ∧ P0_2.deg ≤ 2 * n + 3 ∧
        P1_1.deg ≤ 2 * n + 3 ∧ P1_2.deg ≤ 2 * n + 3 ∧
        ∀ x ∈ unitCube,
          let err := C_k * R ^ 4 / Real.sqrt k +
            C_t * R ^ 2 * Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ n
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).1 - P0_1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).2 - P0_2.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).1 - P1_1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).2 - P1_2.eval x‖ ≤ err)
    (htail : ∀ {R' : ℝ}, 0 ≤ R' → ∀ (P S' : Finset Y), S' ⊆ P →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q) →
      ∀ y : Y, (∀ p ∈ S', R' / Real.sqrt k ≤ U.distY y p) →
      ∑ p ∈ S', Real.exp (-decayRate U * k * U.distY y p ^ 2) ≤
        C_tail * Real.exp (-(decayRate U / 2) * R' ^ 2))
    {P S : Finset Y} (hSP : S ⊆ P)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q)
    {a b : Y → ℂ} (hab : ∀ p ∈ S, ‖a p‖ ≤ 1 ∧ ‖b p‖ ≤ 1) (q : Y)
    (n : ℕ) (hn_eq : n = 2 * (Nat.ceil ((2 * C_R + decayRate U / 2) * R ^ 2) + 1))
    (herr_le :
      let d : ℕ := 2 * n + 3
      let D : ℝ := 32 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3
      let C_far : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_tail
      let N_near : ℝ := (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N
      2 * N_near * (C_k * R ^ 4 / Real.sqrt k) +
        (C_far + 2 * N_near * C_t * R ^ 2) *
          Real.exp (-(decayRate U / 2) * (R - 2 * U.CLip) ^ 2) ≤ δ / D) :
    let d : ℕ := 2 * n + 3
    let D : ℝ := 32 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3
    ∃ c d_c : ℂ, ‖c‖ ≤ δ ∧ ‖d_c‖ ≤ δ ∧
      ∀ x ∈ unitCube,
        δ / D ≤ max
          ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).1 + c‖
          ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).2 + d_c‖ := by
  classical
  intro d D
  set γ := decayRate U
  have hγ : 0 < γ := decayRate_pos U
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hk_r₀ : 2 / Real.sqrt k < U.r₀ :=
    (lt_of_lt_of_le hk_small (min_le_left _ _)).trans_le (by linarith [U.rTr_le, U.r₀_pos])
  have hR_pos : 0 < R := by linarith [U.CLip_pos]
  have hR_sub_nn : 0 ≤ R - 2 * U.CLip := by linarith [U.CLip_pos]
  set m : ℕ := Nat.ceil ((2 * C_R + γ / 2) * R ^ 2) + 1
  have hm_ge : (2 * C_R + γ / 2) * R ^ 2 ≤ (m : ℝ) := by
    dsimp only [m]; push_cast; linarith [Nat.le_ceil ((2 * C_R + γ / 2) * R ^ 2)]
  have hn_ge : 2 * (C_R * R ^ 2) ≤ (n : ℝ) := by
    rw [hn_eq]; push_cast; nlinarith [sq_nonneg R]
  set S_near : Finset Y := S.filter (fun p ↦ U.distY q p < R / Real.sqrt k)
  set S_far : Finset Y := S.filter (fun p ↦ ¬ (U.distY q p < R / Real.sqrt k))
  have hS_union : S = S_near ∪ S_far := by
    ext p; simp only [S_near, S_far, Finset.mem_union, Finset.mem_filter]; tauto
  have hS_disj : Disjoint S_near S_far := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  -- Choose polynomial approximations for each `p ∈ S_near`
  have hex_p : ∀ p : Y, ∃ P : CpxPoly × CpxPoly × CpxPoly × CpxPoly,
      U.distY q p < R / Real.sqrt k →
        P.1.deg ≤ d ∧ P.2.1.deg ≤ d ∧ P.2.2.1.deg ≤ d ∧ P.2.2.2.deg ≤ d ∧
        ∀ x ∈ unitCube,
          let err := C_k * R ^ 4 / Real.sqrt k +
            C_t * R ^ 2 * Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ n
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).1 - P.1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).2 - P.2.1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).1 - P.2.2.1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).2 - P.2.2.2.eval x‖ ≤ err := by
    intro p
    by_cases h : U.distY q p < R / Real.sqrt k
    · obtain ⟨P0_1, P0_2, P1_1, P1_2, h1, h2, h3, h4, hev⟩ := hnear_approx h hn_ge
      exact ⟨(P0_1, P0_2, P1_1, P1_2), fun _ ↦ ⟨h1, h2, h3, h4, hev⟩⟩
    · exact ⟨(CpxPoly.zero, CpxPoly.zero, CpxPoly.zero, CpxPoly.zero), fun h' ↦ (h h').elim⟩
  choose Pfun hPfun using hex_p
  let Q1 : CpxPoly := CpxPoly.finsetSum S_near fun p ↦
    ((Pfun p).1.smul (a p)).add ((Pfun p).2.2.1.smul (b p))
  let Q2 : CpxPoly := CpxPoly.finsetSum S_near fun p ↦
    ((Pfun p).2.1.smul (a p)).add ((Pfun p).2.2.2.smul (b p))
  have hQ1_deg : Q1.deg ≤ d := by
    refine CpxPoly.deg_finsetSum S_near _ fun p hp ↦ ?_
    have hlt := (Finset.mem_filter.mp hp).2
    have hP := hPfun p hlt
    exact (CpxPoly.deg_add _ _).trans (max_le ((CpxPoly.deg_smul _ _).trans hP.1)
      ((CpxPoly.deg_smul _ _).trans hP.2.2.1))
  have hQ2_deg : Q2.deg ≤ d := by
    refine CpxPoly.deg_finsetSum S_near _ fun p hp ↦ ?_
    have hlt := (Finset.mem_filter.mp hp).2
    have hP := hPfun p hlt
    exact (CpxPoly.deg_add _ _).trans (max_le ((CpxPoly.deg_smul _ _).trans hP.2.1)
      ((CpxPoly.deg_smul _ _).trans hP.2.2.2.1))
  -- Cardinality bound on `S_near`
  set N_near : ℝ := (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N
  have hSnear_card : (S_near.card : ℝ) ≤ N_near := by
    have hsub : ∀ p ∈ S_near, U.distY p q ≤ R / Real.sqrt k := fun p hp ↦ by
      rw [distY_symm]; exact (Finset.mem_filter.mp hp).2.le
    have hSn_sep : ∀ p₁ ∈ S_near, ∀ p₂ ∈ S_near, p₁ ≠ p₂ → ρ / Real.sqrt k ≤ U.distY p₁ p₂ :=
      fun p₁ h1 p₂ h2 hne ↦
        hsep p₁ (hSP (Finset.mem_filter.mp h1).1) p₂ (hSP (Finset.mem_filter.mp h2).1) hne
    have hpack := card_ball_le_of_separated U (div_pos hρ hsqk_pos) (by positivity) hsub hSn_sep
    have heq : 2 * ((U.N : ℝ) + 1) * (R / Real.sqrt k) / (ρ / Real.sqrt k) + 4 =
        2 * ((U.N : ℝ) + 1) * (R / ρ) + 4 := by field_simp [hsqk_pos.ne', hρ.ne']
    rwa [heq] at hpack
  -- Approximation error on `unitCube`
  set C_far : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_tail
  set ε : ℝ := 2 * N_near * (C_k * R ^ 4 / Real.sqrt k) +
    (C_far + 2 * N_near * C_t * R ^ 2) * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2)
  have hexp_n : Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ n ≤
      Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) := by
    rw [hn_eq]
    refine (exp_div_two_pow_le hCR hγ m hm_ge).trans (Real.exp_le_exp.mpr ?_)
    have hsq : (R - 2 * U.CLip) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ hR_sub_nn (by linarith [U.CLip_pos]) 2
    nlinarith
  have happrox_cpx : ∀ x ∈ unitCube,
      ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).1 - Q1.eval x‖ ≤ ε ∧
      ‖(jetMap (scaledQuot U k q (peakSum U k S a b)) x).2 - Q2.eval x‖ ≤ ε := by
    intro x hx
    have hsplit_eq : peakSum U k S a b =
        fun y ↦ peakSum U k S_near a b y + peakSum U k S_far a b y := by
      rw [hS_union, peakSum_union_disjoint U k hS_disj]
    have hdiff_n := differentiableAt_scaledQuot U hk hk_r₀ q (contMDiff_peakSum U k S_near a b) hx
    have hdiff_f := differentiableAt_scaledQuot U hk hk_r₀ q (contMDiff_peakSum U k S_far a b) hx
    have hjet_split : jetMap (scaledQuot U k q (peakSum U k S a b)) x =
        (jetMap (scaledQuot U k q (peakSum U k S_near a b)) x +
          jetMap (scaledQuot U k q (peakSum U k S_far a b)) x) := by
      rw [hsplit_eq]
      have hsq_eq : scaledQuot U k q (fun y ↦ peakSum U k S_near a b y + peakSum U k S_far a b y) =
          fun u ↦ scaledQuot U k q (peakSum U k S_near a b) u +
            scaledQuot U k q (peakSum U k S_far a b) u :=
        funext fun u ↦ scaledQuot_add U k q _ _ u
      rw [hsq_eq, jetMap_add hdiff_n hdiff_f]
    -- Far tail bound
    have hfar_jet :
        ‖(jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).1‖ ≤
          C_far * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) ∧
        ‖(jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).2‖ ≤
          C_far * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) := by
      set y := (U.chart q).symm (scaleCube k x)
      have hyq := distY_scaleCube_le U hk hk_r₀ q hx
      have hfar_dist : ∀ p ∈ S_far, (R - 2 * U.CLip) / Real.sqrt k ≤ U.distY y p := by
        intro p hp
        have hge : R / Real.sqrt k ≤ U.distY q p := not_lt.mp (Finset.mem_filter.mp hp).2
        have htri := distY_triangle U q y p
        rw [distY_symm U q y] at htri
        rw [sub_div]; linarith
      have hsum_far := htail hR_sub_nn P S_far ((Finset.filter_subset _ S).trans hSP) hsep y
        hfar_dist
      have hjb := jetMap_peakSum_le_of_gaussian U hCp hk zero_le_one (by positivity) hk_small hpeak
        q (fun p hp ↦ hab p (Finset.mem_filter.mp hp).1) hx hsum_far
      have hCeq : 6 * (12 * (1 + U.CTr)) * C_p *
          (C_tail * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2)) * 1 =
          C_far * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) := by
        dsimp only [C_far]; ring
      rwa [hCeq] at hjb
    -- Near polynomial approximation bound
    set err1 := C_k * R ^ 4 / Real.sqrt k +
      C_t * R ^ 2 * Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ n
    have herr1_le : err1 ≤ C_k * R ^ 4 / Real.sqrt k +
        C_t * R ^ 2 * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) := by
      dsimp only [err1]
      have := mul_le_mul_of_nonneg_left hexp_n (by positivity : 0 ≤ C_t * R ^ 2)
      rw [← mul_div_assoc] at this; linarith
    have hnear_err :
        ‖(jetMap (scaledQuot U k q (peakSum U k S_near a b)) x).1 - Q1.eval x‖ ≤
          2 * N_near * err1 ∧
        ‖(jetMap (scaledQuot U k q (peakSum U k S_near a b)) x).2 - Q2.eval x‖ ≤
          2 * N_near * err1 := by
      rw [jetMap_scaledQuot_peakSum U hk hk_r₀ q S_near a b hx]
      have hQ1_ev : Q1.eval x = ∑ p ∈ S_near,
          (a p * (Pfun p).1.eval x + b p * (Pfun p).2.2.1.eval x) := by
        dsimp only [Q1]; rw [CpxPoly.eval_finsetSum]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [CpxPoly.eval_add, CpxPoly.eval_smul, CpxPoly.eval_smul]
      have hQ2_ev : Q2.eval x = ∑ p ∈ S_near,
          (a p * (Pfun p).2.1.eval x + b p * (Pfun p).2.2.2.eval x) := by
        dsimp only [Q2]; rw [CpxPoly.eval_finsetSum]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [CpxPoly.eval_add, CpxPoly.eval_smul, CpxPoly.eval_smul]
      rw [hQ1_ev, hQ2_ev, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have herr1_nn : 0 ≤ err1 := by positivity
      have hterm_le : ∀ {c₁ c₂ z₁ z₂ w₁ w₂ : ℂ},
          ‖c₁‖ ≤ 1 → ‖c₂‖ ≤ 1 → ‖z₁ - w₁‖ ≤ err1 → ‖z₂ - w₂‖ ≤ err1 →
          ‖c₁ * z₁ + c₂ * z₂ - (c₁ * w₁ + c₂ * w₂)‖ ≤ 2 * err1 := by
        intro c₁ c₂ z₁ z₂ w₁ w₂ hc₁ hc₂ hz₁ hz₂
        rw [show c₁ * z₁ + c₂ * z₂ - (c₁ * w₁ + c₂ * w₂) =
            c₁ * (z₁ - w₁) + c₂ * (z₂ - w₂) by ring]
        have h1 : ‖c₁ * (z₁ - w₁)‖ ≤ err1 := by
          rw [norm_mul]; exact (mul_le_mul hc₁ hz₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : ‖c₂ * (z₂ - w₂)‖ ≤ err1 := by
          rw [norm_mul]; exact (mul_le_mul hc₂ hz₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (norm_add_le _ _).trans (by linarith)
      constructor
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ p ∈ S_near,
              ‖a p * (jetMap (scaledQuot U k q (peak0 U k p)) x).1 +
                b p * (jetMap (scaledQuot U k q (peak1 U k p)) x).1 -
                (a p * (Pfun p).1.eval x + b p * (Pfun p).2.2.1.eval x)‖
            ≤ ∑ _p ∈ S_near, (2 * err1) := Finset.sum_le_sum fun p hp ↦
              let hpS := (Finset.mem_filter.mp hp).1
              let hP := (hPfun p (Finset.mem_filter.mp hp).2).2.2.2.2 x hx
              hterm_le (hab p hpS).1 (hab p hpS).2 hP.1 hP.2.2.1
          _ = (S_near.card : ℝ) * (2 * err1) := by simp
          _ ≤ N_near * (2 * err1) := mul_le_mul_of_nonneg_right hSnear_card (by positivity)
          _ = 2 * N_near * err1 := by ring
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ p ∈ S_near,
              ‖a p * (jetMap (scaledQuot U k q (peak0 U k p)) x).2 +
                b p * (jetMap (scaledQuot U k q (peak1 U k p)) x).2 -
                (a p * (Pfun p).2.1.eval x + b p * (Pfun p).2.2.2.eval x)‖
            ≤ ∑ _p ∈ S_near, (2 * err1) := Finset.sum_le_sum fun p hp ↦
              let hpS := (Finset.mem_filter.mp hp).1
              let hP := (hPfun p (Finset.mem_filter.mp hp).2).2.2.2.2 x hx
              hterm_le (hab p hpS).1 (hab p hpS).2 hP.2.1 hP.2.2.2
          _ = (S_near.card : ℝ) * (2 * err1) := by simp
          _ ≤ N_near * (2 * err1) := mul_le_mul_of_nonneg_right hSnear_card (by positivity)
          _ = 2 * N_near * err1 := by ring
    have hcomb : 2 * N_near * err1 + C_far * Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) ≤ ε := by
      have hN_nn : 0 ≤ N_near := by positivity
      have h1 := mul_le_mul_of_nonneg_left herr1_le (by positivity : 0 ≤ 2 * N_near)
      dsimp only [ε]; linarith
    rw [hjet_split]
    constructor
    · have heq : (jetMap (scaledQuot U k q (peakSum U k S_near a b)) x +
          jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).1 - Q1.eval x =
          ((jetMap (scaledQuot U k q (peakSum U k S_near a b)) x).1 - Q1.eval x) +
          (jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).1 := by
        simp only [Prod.fst_add]; ring
      rw [heq]
      exact ((norm_add_le _ _).trans (add_le_add hnear_err.1 hfar_jet.1)).trans hcomb
    · have heq : (jetMap (scaledQuot U k q (peakSum U k S_near a b)) x +
          jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).2 - Q2.eval x =
          ((jetMap (scaledQuot U k q (peakSum U k S_near a b)) x).2 - Q2.eval x) +
          (jetMap (scaledQuot U k q (peakSum U k S_far a b)) x).2 := by
        simp only [Prod.snd_add]; ring
      rw [heq]
      exact ((norm_add_le _ _).trans (add_le_add hnear_err.2 hfar_jet.2)).trans hcomb
  -- Apply quantitative polynomial avoidance
  have hε_cond : 2 * ε ≤ δ / (16 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3) := by
    have heq : δ / (16 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3) = 2 * (δ / D) := by dsimp only [D]; ring
    rw [heq]; linarith [herr_le]
  exact avoid_cpx_pair_of_approx (by dsimp only [d]; omega) Q1 Q2 hQ1_deg hQ2_deg hδ hε_cond
    happrox_cpx

/-! ### 4. Explicit Non-Circular Parameter Selection -/

/-- Helper verifying the second exponential tail inequality for the non-circular parameter tuple
`(L, R = L ^ (N + 1), r = inv_r⁻¹)`. -/
private theorem donaldson_cond2
    {γ CLip C_far C_t cK c_D c_r c_near N_near L D inv_r : ℝ} {N K : ℕ}
    (hγ : 0 < γ) (hCfar : 0 < C_far) (hCt : 0 < C_t) (hcK : 0 < cK)
    (hcD : 0 < c_D) (hcr : 0 < c_r) (hcnear : 0 < c_near) (_hNnear_nn : 0 ≤ N_near)
    (hD : 0 < D) (hinv_r : 0 < inv_r) (hL1 : 1 ≤ L) (hL_lip : 4 * CLip + 2 ≤ L)
    (hL_A2 : (8 / γ) * (2 * (C_far + 2 * c_near * C_t) * c_D +
      (((N + 20) * (N + 1) : ℕ) : ℝ) + cK * (c_r + ((18 * (N + 1) : ℕ) : ℝ))) ≤ L)
    (hK_le : (K : ℝ) ≤ cK * L ^ N)
    (hD_le : D ≤ c_D * L ^ (18 * (N + 1)))
    (hinv_r_le : inv_r ≤ c_r * L ^ (18 * (N + 1)))
    (hNnear_le : N_near ≤ c_near * L ^ (N * (N + 1))) :
    let R := L ^ (N + 1)
    (C_far + 2 * N_near * C_t * R ^ 2) *
      Real.exp (-(γ / 2) * (R - 2 * CLip) ^ 2) ≤ inv_r⁻¹ ^ K / (2 * D) := by
  intro R
  set p1 : ℕ := 18 * (N + 1)
  set p2 : ℕ := (N + 20) * (N + 1)
  set c_2 : ℝ := 2 * (C_far + 2 * c_near * C_t) * c_D
  have hc2_pos : 0 < c_2 := by positivity
  have hL_pos : 0 < L := by linarith
  have hL_le_R : L ≤ R := by
    dsimp only [R]; rw [pow_succ']
    exact (mul_one L).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hL_pos.le)
  have hR1 : 1 ≤ R := hL1.trans hL_le_R
  have hR_pos : 0 < R := by linarith
  have hpos_m : 0 < 2 * D * inv_r ^ K := by positivity
  have hmul_rhs : inv_r⁻¹ ^ K / (2 * D) * (2 * D * inv_r ^ K) = 1 := by
    rw [inv_pow]; field_simp [hD.ne', hinv_r.ne']
  refine le_of_mul_le_mul_right ?_ hpos_m
  rw [hmul_rhs]
  have hfac1 : 2 * (C_far + 2 * N_near * C_t * R ^ 2) * D ≤ c_2 * L ^ p2 := by
    have h1_pow1 : 1 ≤ L ^ ((N + 2) * (N + 1)) := one_le_pow₀ hL1
    have hR2_eq : R ^ 2 = L ^ (2 * (N + 1)) := by dsimp only [R]; rw [← pow_mul, mul_comm]
    have hNR2 : N_near * R ^ 2 ≤ c_near * L ^ ((N + 2) * (N + 1)) := by
      calc N_near * R ^ 2
          ≤ (c_near * L ^ (N * (N + 1))) * L ^ (2 * (N + 1)) := by
            rw [hR2_eq]; exact mul_le_mul_of_nonneg_right hNnear_le (by positivity)
        _ = c_near * L ^ ((N + 2) * (N + 1)) := by
            rw [mul_assoc, ← pow_add, show N * (N + 1) + 2 * (N + 1) = (N + 2) * (N + 1) by ring]
    have hsum_le : C_far + 2 * N_near * C_t * R ^ 2 ≤
        (C_far + 2 * c_near * C_t) * L ^ ((N + 2) * (N + 1)) := by
      have hCfar_pow : C_far ≤ C_far * L ^ ((N + 2) * (N + 1)) := by
        simpa using mul_le_mul_of_nonneg_left h1_pow1 hCfar.le
      have hNR2' := mul_le_mul_of_nonneg_left hNR2 (by positivity : 0 ≤ 2 * C_t)
      have hrew1 : 2 * N_near * C_t * R ^ 2 = 2 * C_t * (N_near * R ^ 2) := by ring
      have hrew2 : (C_far + 2 * c_near * C_t) * L ^ ((N + 2) * (N + 1)) =
          C_far * L ^ ((N + 2) * (N + 1)) +
            2 * C_t * (c_near * L ^ ((N + 2) * (N + 1))) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hsum_le hD_le hD.le (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)
    have hp2_eq : (N + 2) * (N + 1) + p1 = p2 := by dsimp only [p1, p2]; ring
    have hrhs : 2 * ((C_far + 2 * c_near * C_t) * L ^ ((N + 2) * (N + 1)) * (c_D * L ^ p1)) =
        c_2 * L ^ p2 := by dsimp only [c_2]; rw [← hp2_eq, pow_add]; ring
    linarith
  have hfac1_exp : 2 * (C_far + 2 * N_near * C_t * R ^ 2) * D ≤ Real.exp (c_2 + (p2 : ℝ) * L) :=
    hfac1.trans (mul_pow_le_exp_linear hc2_pos.le hL1 p2)
  have hfac2_exp : inv_r ^ K ≤ Real.exp (cK * (c_r + (p1 : ℝ)) * R) := by
    have hbase : inv_r ≤ Real.exp (c_r + (p1 : ℝ) * L) :=
      hinv_r_le.trans (mul_pow_le_exp_linear hcr.le hL1 p1)
    have hpow : inv_r ^ K ≤ Real.exp ((K : ℝ) * (c_r + (p1 : ℝ) * L)) :=
      (pow_le_pow_left₀ hinv_r.le hbase K).trans_eq (Real.exp_nat_mul _ _).symm
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hlin : c_r + (p1 : ℝ) * L ≤ (c_r + (p1 : ℝ)) * L := by
      have := mul_le_mul_of_nonneg_left hL1 hcr.le
      linarith [show (c_r + (p1 : ℝ)) * L = c_r * L + (p1 : ℝ) * L by ring]
    have h1 : (K : ℝ) * (c_r + (p1 : ℝ) * L) ≤ (cK * L ^ N) * ((c_r + (p1 : ℝ)) * L) :=
      mul_le_mul hK_le hlin (by positivity) (by positivity)
    have hR_eq : L ^ N * L = R := by dsimp only [R]; rw [← pow_succ]
    linarith [show (cK * L ^ N) * ((c_r + (p1 : ℝ)) * L) = cK * (c_r + (p1 : ℝ)) * R by
      rw [← hR_eq]; ring]
  have hexp_sum : (c_2 + (p2 : ℝ) * L) + cK * (c_r + (p1 : ℝ)) * R ≤
      (γ / 2) * (R - 2 * CLip) ^ 2 := by
    have hsq : R ^ 2 / 4 ≤ (R - 2 * CLip) ^ 2 := by
      calc R ^ 2 / 4 = (R / 2) ^ 2 := by ring
        _ ≤ (R - 2 * CLip) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hγsq : (γ / 8) * R ^ 2 ≤ (γ / 2) * (R - 2 * CLip) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ γ / 2)
      linarith [show (γ / 2) * (R ^ 2 / 4) = (γ / 8) * R ^ 2 by ring]
    have hlin1 : c_2 + (p2 : ℝ) * L ≤ (c_2 + (p2 : ℝ)) * R := by
      have h1 := mul_le_mul_of_nonneg_left hR1 hc2_pos.le
      have h2 := mul_le_mul_of_nonneg_left hL_le_R (Nat.cast_nonneg p2)
      linarith [show (c_2 + (p2 : ℝ)) * R = c_2 * R + (p2 : ℝ) * R by ring]
    have hA : (c_2 + (p2 : ℝ) + cK * (c_r + (p1 : ℝ))) * R ≤ (γ / 8) * R ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hL_A2.trans hL_le_R)
        (by positivity : 0 ≤ (γ / 8) * R)
      have hsimp : (γ / 8) * R *
          ((8 / γ) * (c_2 + (p2 : ℝ) + cK * (c_r + (p1 : ℝ)))) =
          (c_2 + (p2 : ℝ) + cK * (c_r + (p1 : ℝ))) * R := by field_simp [hγ.ne']
      linarith [show (γ / 8) * R * R = (γ / 8) * R ^ 2 by ring]
    linarith [show (c_2 + (p2 : ℝ)) * R + cK * (c_r + (p1 : ℝ)) * R =
      (c_2 + (p2 : ℝ) + cK * (c_r + (p1 : ℝ))) * R by ring]
  have hlhs_eq :
      (C_far + 2 * N_near * C_t * R ^ 2) * Real.exp (-(γ / 2) * (R - 2 * CLip) ^ 2) *
        (2 * D * inv_r ^ K) =
      ((2 * (C_far + 2 * N_near * C_t * R ^ 2) * D) * inv_r ^ K) *
        Real.exp (-(γ / 2) * (R - 2 * CLip) ^ 2) := by ring
  rw [hlhs_eq]
  have hprod_exp :
      (2 * (C_far + 2 * N_near * C_t * R ^ 2) * D) * inv_r ^ K ≤
        Real.exp ((γ / 2) * (R - 2 * CLip) ^ 2) :=
    ((mul_le_mul hfac1_exp hfac2_exp (by positivity) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hexp_sum)
  refine (mul_le_mul_of_nonneg_right hprod_exp (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, show (γ / 2) * (R - 2 * CLip) ^ 2 +
    -(γ / 2) * (R - 2 * CLip) ^ 2 = 0 by ring, Real.exp_zero]

/-- Helper verifying the first exponential tail inequality for `L`. -/
private theorem donaldson_cond1
    {γ CLip C_far c_D L D : ℝ} {p1 : ℕ}
    (hγ : 0 < γ) (hCfar : 0 < C_far) (hcD : 0 < c_D) (hD : 0 < D)
    (hL1 : 1 ≤ L) (hL_lip : 4 * CLip + 2 ≤ L)
    (hL_A1 : (8 / γ) * (2 * C_far * c_D + (p1 : ℝ)) ≤ L)
    (hD_le : D ≤ c_D * L ^ p1) :
    C_far * Real.exp (-(γ / 2) * (L - 2 * CLip) ^ 2) ≤ 1 / (2 * D) := by
  have hL_pos : 0 < L := by linarith only [hL1]
  rw [le_div_iff₀ (by positivity : 0 < 2 * D)]
  have hlhs : C_far * Real.exp (-(γ / 2) * (L - 2 * CLip) ^ 2) * (2 * D) =
      (2 * C_far * D) * Real.exp (-(γ / 2) * (L - 2 * CLip) ^ 2) := by ring
  rw [hlhs]
  have h1 : 2 * C_far * D ≤ Real.exp (2 * C_far * c_D + (p1 : ℝ) * L) :=
    (mul_le_mul_of_nonneg_left hD_le (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_pow_le_exp_linear (by positivity) hL1 p1)
  have hexp_le : 2 * C_far * c_D + (p1 : ℝ) * L ≤ (γ / 2) * (L - 2 * CLip) ^ 2 := by
    have hsq : L ^ 2 / 4 ≤ (L - 2 * CLip) ^ 2 := by
      calc L ^ 2 / 4 = (L / 2) ^ 2 := by ring
        _ ≤ (L - 2 * CLip) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hL_lip]) 2
    have hγsq : (γ / 8) * L ^ 2 ≤ (γ / 2) * (L - 2 * CLip) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ γ / 2)
      linarith only [h, show (γ / 2) * (L ^ 2 / 4) = (γ / 8) * L ^ 2 by ring]
    have hA : (2 * C_far * c_D + (p1 : ℝ)) * L ≤ (γ / 8) * L ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hL_A1 (by positivity : 0 ≤ (γ / 8) * L)
      have hsimp : (γ / 8) * L * ((8 / γ) * (2 * C_far * c_D + (p1 : ℝ))) =
          (2 * C_far * c_D + (p1 : ℝ)) * L := by field_simp [hγ.ne']
      linarith only [hmul, hsimp, show (γ / 8) * L * L = (γ / 8) * L ^ 2 by ring]
    have hlin : 2 * C_far * c_D + (p1 : ℝ) * L ≤ (2 * C_far * c_D + (p1 : ℝ)) * L := by
      have h := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 2 * C_far * c_D)
      linarith only [h, show (2 * C_far * c_D + (p1 : ℝ)) * L =
        2 * C_far * c_D * L + (p1 : ℝ) * L by ring]
    linarith only [hlin, hA, hγsq]
  calc (2 * C_far * D) * Real.exp (-(γ / 2) * (L - 2 * CLip) ^ 2)
      ≤ Real.exp ((γ / 2) * (L - 2 * CLip) ^ 2) *
          Real.exp (-(γ / 2) * (L - 2 * CLip) ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans (Real.exp_le_exp.mpr hexp_le)) (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_add, show (γ / 2) * (L - 2 * CLip) ^ 2 +
          -(γ / 2) * (L - 2 * CLip) ^ 2 = 0 by ring, Real.exp_zero]

/-- Polynomial upper bounds on `K`, `D`, `inv_r`, and `N_near` as powers of `L ≥ 1`. -/
private theorem donaldson_poly_bounds
    {γ C_R C_step ρ L : ℝ} {N : ℕ}
    (hγ : 0 < γ) (hCR : 0 < C_R) (hCstep : 0 < C_step) (hρ : 0 < ρ) (hL1 : 1 ≤ L) :
    let R := L ^ (N + 1)
    let n := 2 * (Nat.ceil ((2 * C_R + γ / 2) * R ^ 2) + 1)
    let D := 32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3
    let c_near := (2 * ((N : ℝ) + 1) / ρ + 4) ^ N
    let c_d := 2 * (4 * (2 * C_R + γ / 2) + 8) + 3
    let c_D := 32 * (5 * c_d ^ 3 + 9) ^ 3
    ((coloringCount N (L / ρ) : ℝ) ≤ (c_near + 2) * L ^ N) ∧
    (D ≤ c_D * L ^ (18 * (N + 1))) ∧
    (max 2 (8 * C_step * D) ≤ (2 + 8 * C_step * c_D) * L ^ (18 * (N + 1))) ∧
    ((2 * ((N : ℝ) + 1) * (R / ρ) + 4) ^ N ≤ c_near * L ^ (N * (N + 1))) := by
  intro R n D c_near c_d c_D
  set c_n : ℝ := 4 * (2 * C_R + γ / 2) + 8
  set d : ℕ := 2 * n + 3
  have hL_pos : 0 < L := by linarith only [hL1]
  have hL_le_R : L ≤ R := by
    dsimp only [R]; rw [pow_succ']
    exact (mul_one L).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hL_pos.le)
  have hR1 : 1 ≤ R := hL1.trans hL_le_R
  have hK_le : (coloringCount N (L / ρ) : ℝ) ≤ (c_near + 2) * L ^ N := by
    dsimp only [coloringCount_def]
    have hbase : 2 * ((N : ℝ) + 1) * (L / ρ) + 4 ≤ (2 * ((N : ℝ) + 1) / ρ + 4) * L := by
      linarith only [hL1, show 2 * ((N : ℝ) + 1) * (L / ρ) = (2 * ((N : ℝ) + 1) / ρ) * L by ring]
    have hpow : (2 * ((N : ℝ) + 1) * (L / ρ) + 4) ^ N ≤ c_near * L ^ N := by
      dsimp only [c_near]; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase N
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * ((N : ℝ) + 1) * (L / ρ) + 4) ^ N)
    have h2_LN : (2 : ℝ) ≤ 2 * L ^ N := by linarith only [one_le_pow₀ hL1 (n := N)]
    push_cast
    linarith only [hpow, hceil, h2_LN, show (c_near + 2) * L ^ N = c_near * L ^ N + 2 * L ^ N by
      ring]
  have hn_le : (n : ℝ) ≤ c_n * L ^ (2 * (N + 1)) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * C_R + γ / 2) * R ^ 2)
    have hR2_eq : R ^ 2 = L ^ (2 * (N + 1)) := by dsimp only [R]; rw [← pow_mul, mul_comm]
    have h1_R2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have hcn_eq : c_n * R ^ 2 = 4 * ((2 * C_R + γ / 2) * R ^ 2) + 8 * R ^ 2 := by
      dsimp only [c_n]; ring
    have hpos : 0 ≤ (2 * C_R + γ / 2) * R ^ 2 := by positivity
    dsimp only [n]; push_cast; rw [← hR2_eq]; linarith only [hceil, h1_R2, hcn_eq, hpos]
  have hd_le : (d : ℝ) ≤ c_d * L ^ (2 * (N + 1)) := by
    have h1_pow : 1 ≤ L ^ (2 * (N + 1)) := one_le_pow₀ hL1
    have hcd_eq : c_d * L ^ (2 * (N + 1)) =
        2 * (c_n * L ^ (2 * (N + 1))) + 3 * L ^ (2 * (N + 1)) := by dsimp only [c_d, c_n]; ring
    dsimp only [d]; push_cast; linarith only [hn_le, h1_pow, hcd_eq]
  have hD_le : D ≤ c_D * L ^ (18 * (N + 1)) := by
    have h1_pow : 1 ≤ L ^ (6 * (N + 1)) := one_le_pow₀ hL1
    have hd3 : (d : ℝ) ^ 3 ≤ c_d ^ 3 * L ^ (6 * (N + 1)) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 3
      rwa [mul_pow, ← pow_mul, show 2 * (N + 1) * 3 = 6 * (N + 1) by ring] at this
    have hbase : 5 * (d : ℝ) ^ 3 + 9 ≤ (5 * c_d ^ 3 + 9) * L ^ (6 * (N + 1)) := by
      linarith only [hd3, h1_pow, show (5 * c_d ^ 3 + 9) * L ^ (6 * (N + 1)) =
        5 * (c_d ^ 3 * L ^ (6 * (N + 1))) + 9 * L ^ (6 * (N + 1)) by ring]
    have hcube := pow_le_pow_left₀ (by positivity) hbase 3
    rw [mul_pow, ← pow_mul, show 6 * (N + 1) * 3 = 18 * (N + 1) by ring] at hcube
    have hcD_eq : c_D * L ^ (18 * (N + 1)) = 32 * ((5 * c_d ^ 3 + 9) ^ 3 * L ^ (18 * (N + 1))) := by
      dsimp only [c_D]; ring
    dsimp only [D]; dsimp only [d] at hcube; push_cast at hcube ⊢
    linarith only [hcD_eq, mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 32)]
  have hinv_r_le : max 2 (8 * C_step * D) ≤ (2 + 8 * C_step * c_D) * L ^ (18 * (N + 1)) := by
    have h1_p1 : 1 ≤ L ^ (18 * (N + 1)) := one_le_pow₀ hL1
    have hcr_eq : (2 + 8 * C_step * c_D) * L ^ (18 * (N + 1)) =
        2 * L ^ (18 * (N + 1)) + 8 * C_step * (c_D * L ^ (18 * (N + 1))) := by ring
    have h8D := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 8 * C_step)
    have hnn1 : 0 ≤ 8 * C_step * (c_D * L ^ (18 * (N + 1))) := by
      have : 0 ≤ c_D := by dsimp only [c_D, c_d]; positivity
      positivity
    have hnn2 : 0 ≤ 2 * L ^ (18 * (N + 1)) := by positivity
    exact max_le (by linarith only [h1_p1, hcr_eq, hnn1]) (by linarith only [h8D, hcr_eq, hnn2])
  have hNnear_le : (2 * ((N : ℝ) + 1) * (R / ρ) + 4) ^ N ≤ c_near * L ^ (N * (N + 1)) := by
    have hbase : 2 * ((N : ℝ) + 1) * (R / ρ) + 4 ≤ (2 * ((N : ℝ) + 1) / ρ + 4) * R := by
      linarith only [hR1, show 2 * ((N : ℝ) + 1) * (R / ρ) = (2 * ((N : ℝ) + 1) / ρ) * R by ring]
    have hpow : (2 * ((N : ℝ) + 1) * (R / ρ) + 4) ^ N ≤ c_near * R ^ N := by
      dsimp only [c_near]; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase N
    have hRN : R ^ N = L ^ (N * (N + 1)) := by dsimp only [R]; rw [← pow_mul, mul_comm]
    rwa [hRN] at hpow
  exact ⟨hK_le, hD_le, hinv_r_le, hNnear_le⟩

/-- Existence of a non-circular Donaldson–Mohsen–Giroux parameter tuple `(L, R, n, r)` depending
only on `U` and the atlas constants. -/
private theorem exists_donaldson_parameters
    {C_p C_R C_t C_sum C_tail ρ : ℝ}
    (hCp : 0 < C_p) (hCR : 0 < C_R) (hCt : 0 < C_t) (hCsum : 0 < C_sum)
    (hCtail : 0 < C_tail) (hρ : 0 < ρ) :
    ∃ (L R r : ℝ) (n : ℕ),
      1 ≤ L ∧ 2 * U.CLip + 1 ≤ L ∧ 2 * U.CLip + 1 ≤ R ∧
      0 < r ∧ r ≤ 1 / 2 ∧
      n = 2 * (Nat.ceil ((2 * C_R + decayRate U / 2) * R ^ 2) + 1) ∧
      (let K := coloringCount U.N (L / ρ)
       let d := 2 * n + 3
       let D := 32 * ((5 * d ^ 3 + 9 : ℕ) : ℝ) ^ 3
       let C_far := 6 * (12 * (1 + U.CTr)) * C_p * C_tail
       let C_step := 6 * (12 * (1 + U.CTr)) * C_p * C_sum
       let N_near := (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N
       8 * C_step * D * r ≤ 1 ∧
       C_far * Real.exp (-(decayRate U / 2) * (L - 2 * U.CLip) ^ 2) ≤ 1 / (2 * D) ∧
       (C_far + 2 * N_near * C_t * R ^ 2) *
         Real.exp (-(decayRate U / 2) * (R - 2 * U.CLip) ^ 2) ≤ r ^ K / (2 * D)) := by
  set γ := decayRate U
  have hγ : 0 < γ := decayRate_pos U
  set C_far : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_tail
  set C_step : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_sum
  have hCtr : 0 < 1 + U.CTr := by linarith [U.CTr_pos]
  have hCfar : 0 < C_far := by positivity
  have hCstep : 0 < C_step := by positivity
  set N := U.N
  set c_near : ℝ := (2 * ((N : ℝ) + 1) / ρ + 4) ^ N
  set c_d : ℝ := 2 * (4 * (2 * C_R + γ / 2) + 8) + 3
  set c_D : ℝ := 32 * (5 * c_d ^ 3 + 9) ^ 3
  set c_r : ℝ := 2 + 8 * C_step * c_D
  set cK : ℝ := c_near + 2
  have hcnear_pos : 0 < c_near := by positivity
  have hcd_pos : 0 < c_d := by positivity
  have hcD_pos : 0 < c_D := by positivity
  have hcr_pos : 0 < c_r := by positivity
  have hcK_pos : 0 < cK := by positivity
  set A1 : ℝ := (8 / γ) * (2 * C_far * c_D + ((18 * (N + 1) : ℕ) : ℝ))
  set A2 : ℝ := (8 / γ) * (2 * (C_far + 2 * c_near * C_t) * c_D +
    (((N + 20) * (N + 1) : ℕ) : ℝ) + cK * (c_r + ((18 * (N + 1) : ℕ) : ℝ)))
  obtain ⟨L, hL1, hL_lip, hL_A1, hL_A2⟩ :
      ∃ L : ℝ, 1 ≤ L ∧ 4 * U.CLip + 2 ≤ L ∧ A1 ≤ L ∧ A2 ≤ L :=
    ⟨max (max 1 (4 * U.CLip + 2)) (max A1 A2),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hL_pos : 0 < L := by linarith only [hL1]
  set R : ℝ := L ^ (N + 1)
  have hL_le_R : L ≤ R := by
    dsimp only [R]; rw [pow_succ']
    exact (mul_one L).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hL_pos.le)
  set n : ℕ := 2 * (Nat.ceil ((2 * C_R + γ / 2) * R ^ 2) + 1)
  set D : ℝ := 32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3
  set inv_r : ℝ := max 2 (8 * C_step * D)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hinv_r_ge2 : 2 ≤ inv_r := le_max_left _ _
  have hinv_r_pos : 0 < inv_r := by linarith only [hinv_r_ge2]
  have hr_pos : 0 < inv_r⁻¹ := inv_pos.mpr hinv_r_pos
  have hr_half : inv_r⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hinv_r_ge2
  have h8_le : 8 * C_step * D * inv_r⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hinv_r_pos, one_mul]; exact le_max_right _ _
  obtain ⟨hK_le, hD_le, hinv_r_le, hNnear_le⟩ :=
    donaldson_poly_bounds hγ hCR hCstep hρ hL1 (N := N)
  have hcond1 := donaldson_cond1 hγ hCfar hcD_pos hD_pos hL1 hL_lip hL_A1 hD_le
  have hcond2 := donaldson_cond2 hγ hCfar hCt hcK_pos hcD_pos hcr_pos hcnear_pos
    (by positivity) hD_pos hinv_r_pos hL1 hL_lip hL_A2 hK_le hD_le hinv_r_le hNnear_le
  exact ⟨L, R, inv_r⁻¹, n, hL1, by linarith only [hL_lip, U.CLip_pos],
    by linarith only [hL_lip, hL_le_R, U.CLip_pos], hr_pos, hr_half, rfl,
    h8_le, hcond1, hcond2⟩

/-! ### 5. `K`-Step Color Induction and Main Section Existence Theorem -/

/-- Geometric tail bound `∑ i ∈ [a, b), r ^ i ≤ 2 * r ^ a` for `0 ≤ r ≤ 1 / 2`. -/
private theorem sum_Ico_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (a b : ℕ) :
    ∑ i ∈ Finset.Ico a b, r ^ i ≤ 2 * r ^ a := by
  have haux : ∀ m : ℕ, ∑ i ∈ Finset.Ico a m, r ^ i + 2 * r ^ max a m ≤ 2 * r ^ a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hlt : m < a
      · have hle : m + 1 ≤ a := hlt
        rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, max_eq_left hle, zero_add]
      · have hle : a ≤ m := not_lt.mp hlt
        have hle1 : a ≤ m + 1 := Nat.le_succ_of_le hle
        rw [Finset.sum_Ico_succ_top hle, max_eq_right hle1]
        rw [max_eq_right hle] at ih
        have hstep : 2 * r ^ (m + 1) ≤ r ^ m := by
          rw [pow_succ]; nlinarith [pow_nonneg hr0 m]
        linarith
  have h := haux b
  have hnn : 0 ≤ 2 * r ^ max a b := by positivity
  linarith

/-- Perturbation stability for the max-norm of a complex pair. -/
private theorem max_norm_add_ge {u v : ℂ × ℂ} {M E : ℝ}
    (hM : M ≤ max ‖u.1‖ ‖u.2‖) (hv1 : ‖v.1‖ ≤ E) (hv2 : ‖v.2‖ ≤ E) :
    M - E ≤ max ‖(u + v).1‖ ‖(u + v).2‖ := by
  change M - E ≤ max ‖u.1 + v.1‖ ‖u.2 + v.2‖
  rcases le_total ‖u.1‖ ‖u.2‖ with hle | hle
  · rw [max_eq_right hle] at hM
    have htri : ‖u.2‖ ≤ ‖u.2 + v.2‖ + ‖v.2‖ := by simpa using norm_sub_le (u.2 + v.2) v.2
    exact le_trans (by linarith) (le_max_right ‖u.1 + v.1‖ ‖u.2 + v.2‖)
  · rw [max_eq_left hle] at hM
    have htri : ‖u.1‖ ≤ ‖u.1 + v.1‖ + ‖v.1‖ := by simpa using norm_sub_le (u.1 + v.1) v.1
    exact le_trans (by linarith) (le_max_left ‖u.1 + v.1‖ ‖u.2 + v.2‖)

/-- Net-to-cube covering lemma: any point `y` within ambient distance `ρ / √k` of `q` (with
`ρ ≤ U.cLip`) is the image of some `x ∈ unitCube` under `(U.chart q).symm ∘ scaleCube k`. -/
private theorem exists_unitCube_of_distY_lt {k ρ : ℝ} (hk : 1 ≤ k) (_hρ : 0 < ρ)
    (hρ_lip : ρ ≤ U.cLip) (hρ_δ : ρ / Real.sqrt k < U.δLip) {q y : Y}
    (hdist : U.distY y q < ρ / Real.sqrt k) :
    ∃ x ∈ unitCube, (U.chart q).symm (scaleCube k x) = y := by
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hqy : ‖U.emb q - U.emb y‖ < U.δLip := by
    have : ‖U.emb q - U.emb y‖ = U.distY y q := by rw [distY_symm]; rfl
    linarith
  obtain ⟨hy_src, hz_ball⟩ := U.mem_source_of_dist_lt q y hqy
  set z := U.chart q y
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖z‖ < U.r₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    linarith [U.r₀_pos]
  have hq0 : (U.chart q).symm 0 = q := by
    have h := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
    rwa [U.chart_self q] at h
  have hyz : (U.chart q).symm z = y := (U.chart q).toPartialEquiv.left_inv hy_src
  have hdl := U.le_dist_of_mem_closedBall q z hz_cl 0 (mem_closedBall_self U.r₀_pos.le)
  rw [hyz, hq0, sub_zero] at hdl
  have hznorm : ‖z‖ ≤ 1 / Real.sqrt k := by
    have h1 : U.cLip * ‖z‖ ≤ U.cLip / Real.sqrt k :=
      hdl.trans (hdist.le.trans (div_le_div_of_nonneg_right hρ_lip hsqk_pos.le))
    exact le_of_mul_le_mul_left (by rwa [mul_one_div]) U.cLip_pos
  let x : Fin 3 → ℝ := ![z.1.re * Real.sqrt k, z.1.im * Real.sqrt k, z.2 * Real.sqrt k]
  have hmul1 : ∀ t : ℝ, |t| ≤ 1 / Real.sqrt k → |t * Real.sqrt k| ≤ 1 := fun t ht ↦ by
    rw [abs_mul, abs_of_pos hsqk_pos]
    exact (mul_le_mul_of_nonneg_right ht hsqk_pos.le).trans_eq (one_div_mul_cancel hsqk_pos.ne')
  have hx_mem : x ∈ unitCube := by
    intro i; fin_cases i
    · exact hmul1 z.1.re ((Complex.abs_re_le_norm z.1).trans ((norm_fst_le z).trans hznorm))
    · exact hmul1 z.1.im ((Complex.abs_im_le_norm z.1).trans ((norm_fst_le z).trans hznorm))
    · exact hmul1 z.2 (by simpa [Real.norm_eq_abs] using (norm_snd_le z).trans hznorm)
  refine ⟨x, hx_mem, ?_⟩
  have hsc : scaleCube k x = z := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [scaleCube_def, x, hsqk_pos.ne']
  rw [hsc, hyz]

/-- `K`-step color induction constructing coefficients `a, b : Y → ℂ` on a `K`-colored
`(ρ / √k)`-separated net `P` so that the 1-jet of `scaledQuot U k q (peakSum U k P a b)` avoids
`0` uniformly on `unitCube` for every `q ∈ P`. -/
private theorem exists_coloring_coeffs
    {C_p C_R C_k C_t C_sum C_tail ρ L R r k : ℝ} {n K : ℕ}
    (hCp : 0 < C_p) (hCR : 0 < C_R) (hCk : 0 < C_k) (hCt : 0 < C_t)
    (hCsum : 0 < C_sum) (hCtail : 0 < C_tail) (hρ : 0 < ρ)
    (hL_lip : 2 * U.CLip ≤ L) (hR_lip : 2 * U.CLip + 1 ≤ R)
    (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2) (hk1 : 1 ≤ k)
    (hn_eq : n = 2 * (Nat.ceil ((2 * C_R + decayRate U / 2) * R ^ 2) + 1))
    (hk_small : 2 / Real.sqrt k < min U.rTr (U.δTr / U.CLip))
    (hk_near : (R + 4 * U.CLip + 4) / Real.sqrt k <
      min (U.rTr / 2) (min (U.δTr / 2) (U.cLip * peakRadius U / 4)))
    (hk_Rpeak : 4 / Real.sqrt k < peakRadius U)
    (hk_Ck : C_k * R ^ 4 / Real.sqrt k ≤ 1)
    (hcond1 : 6 * (12 * (1 + U.CTr)) * C_p * C_tail *
      Real.exp (-(decayRate U / 2) * (L - 2 * U.CLip) ^ 2) ≤
      1 / (2 * (32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3)))
    (hcond2 : (6 * (12 * (1 + U.CTr)) * C_p * C_tail +
      2 * (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N * C_t * R ^ 2) *
      Real.exp (-(decayRate U / 2) * (R - 2 * U.CLip) ^ 2) ≤
      r ^ K / (2 * (32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3)))
    (hk_Nnear : 2 * (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N * (C_k * R ^ 4 / Real.sqrt k) ≤
      r ^ K / (2 * (32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3)))
    (hpeak : PeakBounds U C_p k)
    (hnear_approx : ∀ {q p : Y}, U.distY q p < R / Real.sqrt k →
      ∀ {n' : ℕ}, 2 * (C_R * R ^ 2) ≤ (n' : ℝ) →
      ∃ (P0_1 P0_2 P1_1 P1_2 : CpxPoly),
        P0_1.deg ≤ 2 * n' + 3 ∧ P0_2.deg ≤ 2 * n' + 3 ∧
        P1_1.deg ≤ 2 * n' + 3 ∧ P1_2.deg ≤ 2 * n' + 3 ∧
        ∀ x ∈ unitCube,
          let err := C_k * R ^ 4 / Real.sqrt k +
            C_t * R ^ 2 * Real.exp (2 * C_R * R ^ 2) / (2 : ℝ) ^ n'
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).1 - P0_1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).2 - P0_2.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).1 - P1_1.eval x‖ ≤ err ∧
          ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).2 - P1_2.eval x‖ ≤ err)
    (hsum_all : ∀ (P : Finset Y),
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q) → ∀ y : Y,
      ∑ p ∈ P, Real.exp (-decayRate U * k * U.distY y p ^ 2) ≤ C_sum)
    (htail : ∀ {R' : ℝ}, 0 ≤ R' → ∀ (P S' : Finset Y), S' ⊆ P →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q) →
      ∀ y : Y, (∀ p ∈ S', R' / Real.sqrt k ≤ U.distY y p) →
      ∑ p ∈ S', Real.exp (-decayRate U * k * U.distY y p ^ 2) ≤
        C_tail * Real.exp (-(decayRate U / 2) * R' ^ 2))
    (P : Finset Y) (hP_sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ρ / Real.sqrt k ≤ U.distY p q)
    (col : Y → Fin K)
    (hcol_sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → col p = col q → L / Real.sqrt k ≤ U.distY p q) :
    let D : ℝ := 32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3
    let C_step : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_sum
    ∃ a b : Y → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ r ^ (col p : ℕ) ∧ ‖b p‖ ≤ r ^ (col p : ℕ)) ∧
      (∀ q ∈ P, ∀ x ∈ unitCube,
        r ^ (col q : ℕ) / (2 * D) - (∑ i ∈ Finset.Ico ((col q : ℕ) + 1) K, C_step * r ^ i) ≤
          max ‖(jetMap (scaledQuot U k q (peakSum U k P a b)) x).1‖
              ‖(jetMap (scaledQuot U k q (peakSum U k P a b)) x).2‖) := by
  classical
  intro D C_step
  set γ := decayRate U
  set C_far : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_tail
  set N_near : ℝ := (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hk_r₀ : 2 / Real.sqrt k < U.r₀ :=
    (lt_of_lt_of_le hk_small (min_le_left _ _)).trans_le (by linarith [U.rTr_le, U.r₀_pos])
  let S_lt : ℕ → Finset Y := fun m ↦ P.filter (fun p ↦ (col p : ℕ) < m)
  let S_eq : ℕ → Finset Y := fun m ↦ P.filter (fun p ↦ (col p : ℕ) = m)
  have hind : ∀ m : ℕ, m ≤ K →
      ∃ a b : Y → ℂ,
        (∀ p ∈ S_lt m, ‖a p‖ ≤ r ^ (col p : ℕ) ∧ ‖b p‖ ≤ r ^ (col p : ℕ)) ∧
        (∀ q ∈ S_lt m, ∀ x ∈ unitCube,
          r ^ (col q : ℕ) / (2 * D) - (∑ i ∈ Finset.Ico ((col q : ℕ) + 1) m, C_step * r ^ i) ≤
            max ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a b)) x).1‖
                ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a b)) x).2‖) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ ↦ 0, fun _ ↦ 0,
        fun _ hp ↦ by simp [S_lt] at hp, fun _ hq ↦ by simp [S_lt] at hq⟩
    | succ m ih =>
      intro hmK
      obtain ⟨a_m, b_m, hab_m, hlb_m⟩ := ih (Nat.le_of_succ_le hmK)
      have hab_m1 : ∀ p ∈ S_lt m, ‖a_m p‖ ≤ 1 ∧ ‖b_m p‖ ≤ 1 := fun p hp ↦
        ⟨(hab_m p hp).1.trans (pow_le_one₀ hr_pos.le (by linarith)),
         (hab_m p hp).2.trans (pow_le_one₀ hr_pos.le (by linarith))⟩
      have hrm_ge_rK : r ^ K ≤ r ^ m :=
        pow_le_pow_of_le_one hr_pos.le (by linarith) (Nat.le_of_succ_le hmK)
      have herr_step :
          2 * N_near * (C_k * R ^ 4 / Real.sqrt k) +
            (C_far + 2 * N_near * C_t * R ^ 2) *
              Real.exp (-(γ / 2) * (R - 2 * U.CLip) ^ 2) ≤ r ^ m / D := by
        have hsum_rK : r ^ K / (2 * D) + r ^ K / (2 * D) = r ^ K / D := by ring
        have hdiv_le : r ^ K / D ≤ r ^ m / D := div_le_div_of_nonneg_right hrm_ge_rK hD_pos.le
        linarith [hk_Nnear, hcond2]
      have hex_cd : ∀ q : Y, ∃ cd : ℂ × ℂ,
          ‖cd.1‖ ≤ r ^ m ∧ ‖cd.2‖ ≤ r ^ m ∧
          (∀ x ∈ unitCube,
            r ^ m / D ≤ max
              ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a_m b_m)) x).1 + cd.1‖
              ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a_m b_m)) x).2 + cd.2‖) := by
        intro q
        obtain ⟨c, d_c, hc, hd, hav⟩ := exists_point_perturbation U hCp hCR hCk hCt hCtail hρ
          hR_lip hk1 (pow_pos hr_pos m) hk_small hk_near hk_Ck hpeak hnear_approx htail
          (Finset.filter_subset _ P) hP_sep hab_m1 q n hn_eq herr_step
        exact ⟨(c, d_c), hc, hd, hav⟩
      choose cd hcd using hex_cd
      let a' : Y → ℂ := fun p ↦ if (col p : ℕ) = m then (cd p).1 else a_m p
      let b' : Y → ℂ := fun p ↦ if (col p : ℕ) = m then (cd p).2 else b_m p
      have hS_union : S_lt (m + 1) = S_lt m ∪ S_eq m := by
        ext p; by_cases hp : p ∈ P <;> simp [S_lt, S_eq, hp]; omega
      have hS_disj : Disjoint (S_lt m) (S_eq m) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have heq := (Finset.mem_filter.mp h2).2
        omega
      have hf_eq_lt : peakSum U k (S_lt m) a' b' = peakSum U k (S_lt m) a_m b_m :=
        peakSum_congr U k
          (fun p hp ↦ by simp [a', ne_of_lt (Finset.mem_filter.mp hp).2])
          (fun p hp ↦ by simp [b', ne_of_lt (Finset.mem_filter.mp hp).2])
      have hf_split : peakSum U k (S_lt (m + 1)) a' b' =
          fun y ↦ peakSum U k (S_lt m) a_m b_m y + peakSum U k (S_eq m) a' b' y := by
        rw [hS_union, peakSum_union_disjoint U k hS_disj, hf_eq_lt]
      have hab' : ∀ p ∈ S_lt (m + 1), ‖a' p‖ ≤ r ^ (col p : ℕ) ∧ ‖b' p‖ ≤ r ^ (col p : ℕ) := by
        intro p hp; rw [hS_union, Finset.mem_union] at hp
        rcases hp with hlt | heq
        · simpa [a', b', ne_of_lt (Finset.mem_filter.mp hlt).2] using hab_m p hlt
        · simpa [a', b', (Finset.mem_filter.mp heq).2] using ⟨(hcd p).1, (hcd p).2.1⟩
      have hab'_eq : ∀ p ∈ S_eq m, ‖a' p‖ ≤ r ^ m ∧ ‖b' p‖ ≤ r ^ m := fun p hp ↦ by
        simpa [a', b', (Finset.mem_filter.mp hp).2] using ⟨(hcd p).1, (hcd p).2.1⟩
      refine ⟨a', b', hab', fun q hq x hx ↦ ?_⟩
      rw [hS_union, Finset.mem_union] at hq
      have hdiff_lt := differentiableAt_scaledQuot U hk1 hk_r₀ q
        (contMDiff_peakSum U k (S_lt m) a_m b_m) hx
      have hdiff_eq := differentiableAt_scaledQuot U hk1 hk_r₀ q
        (contMDiff_peakSum U k (S_eq m) a' b') hx
      have hjet_split :
          jetMap (scaledQuot U k q (peakSum U k (S_lt (m + 1)) a' b')) x =
            jetMap (scaledQuot U k q (peakSum U k (S_lt m) a_m b_m)) x +
            jetMap (scaledQuot U k q (peakSum U k (S_eq m) a' b')) x := by
        rw [hf_split]
        have hsq : scaledQuot U k q (fun y ↦ peakSum U k (S_lt m) a_m b_m y +
            peakSum U k (S_eq m) a' b' y) =
            fun u ↦ scaledQuot U k q (peakSum U k (S_lt m) a_m b_m) u +
              scaledQuot U k q (peakSum U k (S_eq m) a' b') u :=
          funext fun u ↦ scaledQuot_add U k q _ _ u
        rw [hsq, jetMap_add hdiff_lt hdiff_eq]
      rcases hq with hq_lt | hq_eq
      · have hcq_lt : (col q : ℕ) < m := (Finset.mem_filter.mp hq_lt).2
        have hstep_sum :
            ∑ p ∈ S_eq m, Real.exp (-γ * k * U.distY ((U.chart q).symm (scaleCube k x)) p ^ 2) ≤
              C_sum :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P)
            (fun _ _ _ ↦ (Real.exp_pos _).le)).trans
            (hsum_all P hP_sep ((U.chart q).symm (scaleCube k x)))
        have hjb := jetMap_peakSum_le_of_gaussian U hCp hk1 (pow_nonneg hr_pos.le m) hCsum.le
          hk_small hpeak q hab'_eq hx hstep_sum
        change ‖(jetMap _ x).1‖ ≤ C_step * r ^ m ∧ ‖(jetMap _ x).2‖ ≤ C_step * r ^ m at hjb
        rw [hjet_split]
        have hmax := max_norm_add_ge (hlb_m q hq_lt x hx) hjb.1 hjb.2
        have hIco : ∑ i ∈ Finset.Ico ((col q : ℕ) + 1) (m + 1), C_step * r ^ i =
            (∑ i ∈ Finset.Ico ((col q : ℕ) + 1) m, C_step * r ^ i) + C_step * r ^ m :=
          Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hcq_lt) (fun i ↦ C_step * r ^ i)
        linarith
      · have hcq_eq : (col q : ℕ) = m := (Finset.mem_filter.mp hq_eq).2
        rw [hcq_eq, Finset.Ico_self, Finset.sum_empty, sub_zero]
        set S_rem : Finset Y := (S_eq m).erase q
        have hf_eq_split : peakSum U k (S_eq m) a' b' =
            fun y ↦ (a' q * peak0 U k q y + b' q * peak1 U k q y) +
              peakSum U k S_rem a' b' y := funext fun y ↦ by
          dsimp only [peakSum]
          rw [← Finset.insert_erase hq_eq, Finset.sum_insert (Finset.notMem_erase q (S_eq m))]
        have hdiff_p0 := differentiableAt_scaledQuot U hk1 hk_r₀ q (contMDiff_peak0 U k q) hx
        have hdiff_p1 := differentiableAt_scaledQuot U hk1 hk_r₀ q (contMDiff_peak1 U k q) hx
        have hsq_self :
            scaledQuot U k q (fun y ↦ a' q * peak0 U k q y + b' q * peak1 U k q y) =
            fun u ↦ a' q * scaledQuot U k q (peak0 U k q) u +
              b' q * scaledQuot U k q (peak1 U k q) u := funext fun u ↦ by
          rw [scaledQuot_add, scaledQuot_const_mul, scaledQuot_const_mul]
        have hdiff_self : DifferentiableAt ℝ
            (scaledQuot U k q (fun y ↦ a' q * peak0 U k q y + b' q * peak1 U k q y)) x := by
          rw [hsq_self]; exact (hdiff_p0.const_mul (a' q)).fun_add (hdiff_p1.const_mul (b' q))
        have hdiff_rem := differentiableAt_scaledQuot U hk1 hk_r₀ q
          (contMDiff_peakSum U k S_rem a' b') hx
        have hjet_self :
            jetMap (scaledQuot U k q (fun y ↦ a' q * peak0 U k q y + b' q * peak1 U k q y)) x =
              cd q := by
          rw [hsq_self, jetMap_add (hdiff_p0.const_mul _) (hdiff_p1.const_mul _),
            jetMap_const_mul (a' q) hdiff_p0, jetMap_const_mul (b' q) hdiff_p1,
            jetMap_peak0_self U hk1 hk_Rpeak q hx, jetMap_peak1_self U hk1 hk_Rpeak q hx]
          refine Prod.ext ?_ ?_ <;> simp [a', b', hcq_eq]
        have hjet_eq_split :
            jetMap (scaledQuot U k q (peakSum U k (S_eq m) a' b')) x =
              cd q + jetMap (scaledQuot U k q (peakSum U k S_rem a' b')) x := by
          rw [hf_eq_split]
          have hsq : scaledQuot U k q (fun y ↦ (a' q * peak0 U k q y + b' q * peak1 U k q y) +
              peakSum U k S_rem a' b' y) =
              fun u ↦ scaledQuot U k q (fun y ↦ a' q * peak0 U k q y + b' q * peak1 U k q y) u +
                scaledQuot U k q (peakSum U k S_rem a' b') u :=
            funext fun u ↦ scaledQuot_add U k q _ _ u
          rw [hsq, jetMap_add hdiff_self hdiff_rem, hjet_self]
        have hfar_rem :
            ‖(jetMap (scaledQuot U k q (peakSum U k S_rem a' b')) x).1‖ ≤ r ^ m / (2 * D) ∧
            ‖(jetMap (scaledQuot U k q (peakSum U k S_rem a' b')) x).2‖ ≤ r ^ m / (2 * D) := by
          set y := (U.chart q).symm (scaleCube k x)
          have hyq := distY_scaleCube_le U hk1 hk_r₀ q hx
          have hL_sub_nn : 0 ≤ L - 2 * U.CLip := by linarith
          have hrem_dist : ∀ p ∈ S_rem, (L - 2 * U.CLip) / Real.sqrt k ≤ U.distY y p := by
            intro p hp
            have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
            have hp_eq := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
            have hq_P := (Finset.mem_filter.mp hq_eq).1
            have hge : L / Real.sqrt k ≤ U.distY q p := by
              rw [distY_symm]
              exact hcol_sep p hp_eq.1 q hq_P hp_ne (Fin.ext (hp_eq.2.trans hcq_eq.symm))
            have htri := distY_triangle U q y p
            rw [distY_symm U q y] at htri; rw [sub_div]; linarith
          have hsum_rem := htail hL_sub_nn P S_rem
            ((Finset.erase_subset q (S_eq m)).trans (Finset.filter_subset _ P)) hP_sep y hrem_dist
          have hjb := jetMap_peakSum_le_of_gaussian U hCp hk1 (pow_nonneg hr_pos.le m)
            (by positivity) hk_small hpeak q
            (fun p hp ↦ hab'_eq p (Finset.mem_of_mem_erase hp)) hx hsum_rem
          have hfac : 6 * (12 * (1 + U.CTr)) * C_p *
              (C_tail * Real.exp (-(γ / 2) * (L - 2 * U.CLip) ^ 2)) * r ^ m =
              r ^ m * (C_far * Real.exp (-(γ / 2) * (L - 2 * U.CLip) ^ 2)) := by
            dsimp only [C_far]; ring
          have hbd : r ^ m * (C_far * Real.exp (-(γ / 2) * (L - 2 * U.CLip) ^ 2)) ≤
              r ^ m / (2 * D) := by
            have := mul_le_mul_of_nonneg_left hcond1 (pow_nonneg hr_pos.le m)
            linarith [show r ^ m * (1 / (2 * D)) = r ^ m / (2 * D) by ring]
          rw [hfac] at hjb
          exact ⟨hjb.1.trans hbd, hjb.2.trans hbd⟩
        rw [hjet_split, hjet_eq_split, ← add_assoc]
        have hcd_q : r ^ m / D ≤
            max ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a_m b_m)) x + cd q).1‖
                ‖(jetMap (scaledQuot U k q (peakSum U k (S_lt m) a_m b_m)) x + cd q).2‖ :=
          (hcd q).2.2 x hx
        have hmax := max_norm_add_ge hcd_q hfar_rem.1 hfar_rem.2
        linarith [show r ^ m / D - r ^ m / (2 * D) = r ^ m / (2 * D) by ring]
  obtain ⟨a, b, hab_K, hlb_K⟩ := hind K le_rfl
  have hS_K : S_lt K = P := by
    ext p; simp only [S_lt, Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact (col p).2
  rw [hS_K] at hab_K hlb_K
  exact ⟨a, b, hab_K, hlb_K⟩

/-- **Donaldson–Mohsen–Giroux asymptotically holomorphic transverse section theorem** on a
compact contact three-manifold equipped with a uniform strict symmetric Darboux atlas `U`.

For every sufficiently large `k ≥ k₀`, there exists a smooth complex-valued function `f : Y → ℂ`
satisfying uniform `C²`, antiholomorphic (`dbarHor`), and Reeb-defect (`reebErr`) bounds together
with the uniform quantitative transversality lower bound `c₀ * √k ≤ ‖delHor U f y‖` whenever
`‖f y‖ < c₀`. -/
theorem exists_asymptoticallyHolomorphic_transverse_section [CompactSpace Y] :
    ∃ (M c₀ k₀ : ℝ), 0 < M ∧ 0 < c₀ ∧ 1 ≤ k₀ ∧
      ∀ {k : ℝ}, k₀ ≤ k →
        ∃ f : Y → ℂ,
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f ∧
          (∀ y : Y,
            ‖f y‖ ≤ M ∧
            ‖dX1 U f y‖ ≤ M * Real.sqrt k ∧
            ‖dX2 U f y‖ ≤ M * Real.sqrt k ∧
            ‖dbarHor U f y‖ ≤ M ∧
            ‖reebErr U k f y‖ ≤ M * Real.sqrt k ∧
            ‖dX1 U (reebErr U k f) y‖ ≤ M * k ∧
            ‖dX2 U (reebErr U k f) y‖ ≤ M * k ∧
            ‖dX11 U f y‖ ≤ M * k ∧
            ‖dX12 U f y‖ ≤ M * k ∧
            ‖dX21 U f y‖ ≤ M * k ∧
            ‖dX22 U f y‖ ≤ M * k) ∧
          (∀ y : Y, ‖f y‖ < c₀ → c₀ * Real.sqrt k ≤ ‖delHor U f y‖) := by
  classical
  set γ := decayRate U
  have hγ : 0 < γ := decayRate_pos U
  set ρ : ℝ := min (U.cLip / 2) 1
  have hρ_pos : 0 < ρ := lt_min (half_pos U.cLip_pos) zero_lt_one
  have hρ_lip : ρ ≤ U.cLip := (min_le_left _ _).trans (by linarith [U.cLip_pos])
  obtain ⟨C_p, hCp, hpeak_all⟩ := exists_peak_estimates U
  obtain ⟨C_R, C_k, C_t, hCR, hCk, hCt, hnear_all⟩ := exists_near_peak_poly_approx U
  obtain ⟨C_sum, hCsum, hsum_all⟩ := gaussian_sum_le_of_separated U hρ_pos hγ
  obtain ⟨C_tail, hCtail, htail_all⟩ := gaussian_tail_le_of_separated U hρ_pos hγ
  obtain ⟨L, R, r, n, _hL1, hL_lip, hR_lip, hr_pos, hr_half, hn_eq, h8_le, hcond1, hcond2⟩ :=
    exists_donaldson_parameters U hCp hCR hCt hCsum hCtail hρ_pos
  set K : ℕ := coloringCount U.N (L / ρ)
  set D : ℝ := 32 * ((5 * (2 * n + 3) ^ 3 + 9 : ℕ) : ℝ) ^ 3
  set C_step : ℝ := 6 * (12 * (1 + U.CTr)) * C_p * C_sum
  set N_near : ℝ := (2 * ((U.N : ℝ) + 1) * (R / ρ) + 4) ^ U.N
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hCstep_pos : 0 < C_step := by dsimp only [C_step]; have := U.CTr_pos; positivity
  have hrK_pos : 0 < r ^ K := pow_pos hr_pos K
  set M : ℝ := 2 * C_p * C_sum
  have hM_pos : 0 < M := by positivity
  set η : ℝ := r ^ K / (4 * D)
  have hη_pos : 0 < η := by positivity
  set c₀ : ℝ := min (η / 36) (η / (24 * (1 + (U.CAnti * U.δTr) ^ 2)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (div_pos hη_pos (by positivity))
  set τ₁ : ℝ := min (U.rTr / 2) (min (U.δTr / 2) (U.cLip * peakRadius U / 4))
  set τ₂ : ℝ := min U.rTr (U.δTr / U.CLip)
  have hτ₁_pos : 0 < τ₁ := lt_min (half_pos U.rTr_pos) (lt_min (half_pos U.δTr_pos)
    (div_pos (mul_pos U.cLip_pos (peakRadius_pos U)) (by norm_num)))
  have hτ₂_pos : 0 < τ₂ := lt_min U.rTr_pos (div_pos U.δTr_pos U.CLip_pos)
  set S₀ : ℝ :=
    max (max (max 1 (ρ / U.δLip + 1))
          (max ((R + 4 * U.CLip + 4) / τ₁ + 1) (2 / τ₂ + 1)))
        (max (max (4 / peakRadius U + 1) (C_k * R ^ 4 + 1))
          (max (2 * N_near * (C_k * R ^ 4) * (2 * D) / r ^ K + 1)
            (24 * (M + (U.CAnti * U.δTr) * M) / η + 1)))
  have hS₀_ge1 : 1 ≤ S₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  set k₀ : ℝ := S₀ ^ 2
  have hk₀_ge1 : 1 ≤ k₀ := by dsimp only [k₀]; nlinarith
  refine ⟨M, c₀, k₀, hM_pos, hc₀_pos, hk₀_ge1, fun {k} hk_ge ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀_ge1.trans hk_ge
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hS₀_le_sqk : S₀ ≤ Real.sqrt k := by
    have h := Real.sqrt_le_sqrt hk_ge; rwa [Real.sqrt_sq (by linarith : 0 ≤ S₀)] at h
  have hρ_δ : ρ / Real.sqrt k < U.δLip := by
    have hS : ρ / U.δLip + 1 ≤ S₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1 : ρ / U.δLip < Real.sqrt k := by linarith
    rw [div_lt_iff₀ hsqk_pos]; linarith [(div_lt_iff₀ U.δLip_pos).mp h1]
  have hk_near : (R + 4 * U.CLip + 4) / Real.sqrt k < τ₁ := by
    have hS : (R + 4 * U.CLip + 4) / τ₁ + 1 ≤ S₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1 : (R + 4 * U.CLip + 4) / τ₁ < Real.sqrt k := by linarith
    rw [div_lt_iff₀ hsqk_pos]; linarith [(div_lt_iff₀ hτ₁_pos).mp h1]
  have hk_small : 2 / Real.sqrt k < τ₂ := by
    have hS : 2 / τ₂ + 1 ≤ S₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1 : 2 / τ₂ < Real.sqrt k := by linarith
    rw [div_lt_iff₀ hsqk_pos]; linarith [(div_lt_iff₀ hτ₂_pos).mp h1]
  have hk_Rpeak : 4 / Real.sqrt k < peakRadius U := by
    have hS : 4 / peakRadius U + 1 ≤ S₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : 4 / peakRadius U < Real.sqrt k := by linarith
    rw [div_lt_iff₀ hsqk_pos]; linarith [(div_lt_iff₀ (peakRadius_pos U)).mp h1]
  have hk_Ck : C_k * R ^ 4 / Real.sqrt k ≤ 1 := by
    have hS : C_k * R ^ 4 + 1 ≤ S₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    refine (div_le_one hsqk_pos).mpr (by linarith)
  have hk_Nnear : 2 * N_near * (C_k * R ^ 4 / Real.sqrt k) ≤ r ^ K / (2 * D) := by
    have hS : 2 * N_near * (C_k * R ^ 4) * (2 * D) / r ^ K + 1 ≤ S₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : 2 * N_near * (C_k * R ^ 4) * (2 * D) / r ^ K ≤ Real.sqrt k := by linarith
    have h2 : 2 * N_near * (C_k * R ^ 4) * (2 * D) ≤ r ^ K * Real.sqrt k := by
      linarith [(div_le_iff₀ hrK_pos).mp h1]
    rw [show 2 * N_near * (C_k * R ^ 4 / Real.sqrt k) = 2 * N_near * (C_k * R ^ 4) / Real.sqrt k
      by ring, div_le_div_iff₀ hsqk_pos (by positivity : 0 < 2 * D)]
    exact h2
  have hk_del : M + (U.CAnti * U.δTr) * M ≤ (η / 24) * Real.sqrt k := by
    have hS : 24 * (M + (U.CAnti * U.δTr) * M) / η + 1 ≤ S₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : 24 * (M + (U.CAnti * U.δTr) * M) / η ≤ Real.sqrt k := by linarith
    linarith [(div_le_iff₀ hη_pos).mp h1]
  obtain ⟨P, hP_sep, hP_cov⟩ := exists_separated_net U (div_pos hρ_pos hsqk_pos)
  obtain ⟨col_raw, hcol_raw⟩ := exists_greedy_coloring U (div_pos hρ_pos hsqk_pos)
    (by positivity : 0 ≤ L / Real.sqrt k) hP_sep
  have hK_eq : coloringCount U.N ((L / Real.sqrt k) / (ρ / Real.sqrt k)) = K :=
    congrArg (coloringCount U.N) (by field_simp [hsqk_pos.ne', hρ_pos.ne'])
  let col : Y → Fin K := fun y ↦ (col_raw y).cast hK_eq
  have hcol_sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → col p = col q → L / Real.sqrt k ≤ U.distY p q :=
    fun p hp q hq hne heq ↦ hcol_raw p hp q hq hne
      (Fin.ext (by simpa [col] using congrArg Fin.val heq))
  have hR1 : 1 ≤ R := by linarith [U.CLip_pos]
  obtain ⟨a, b, hab_K, hlb_K⟩ := exists_coloring_coeffs U hCp hCR hCk hCt hCsum hCtail hρ_pos
    (by linarith) hR_lip hr_pos hr_half hk1 hn_eq hk_small hk_near hk_Rpeak hk_Ck hcond1 hcond2
    hk_Nnear (hpeak_all hk1) (fun {q' p'} hqp' {n'} hn' ↦ hnear_all hR1 hk1 hk_near hk_Ck hqp' hn')
    (hsum_all hk1) (fun {R'} hR' P' S' hSP' hsep' y' hfar' ↦
      htail_all hk1 hR' P' S' hSP' hsep' y' hfar') P hP_sep col hcol_sep
  let f : Y → ℂ := peakSum U k P a b
  have hab_1 : ∀ p ∈ P, ‖a p‖ ≤ 1 ∧ ‖b p‖ ≤ 1 := fun p hp ↦
    ⟨(hab_K p hp).1.trans (pow_le_one₀ hr_pos.le (by linarith)),
     (hab_K p hp).2.trans (pow_le_one₀ hr_pos.le (by linarith))⟩
  refine ⟨f, contMDiff_peakSum U k P a b, ?_, ?_⟩
  · intro y
    have hpb := peakSum_all_bounds U hCp hk1 zero_le_one (hpeak_all hk1) hab_1 y
    have hsum_y := hsum_all hk1 P hP_sep y
    have h1 : 2 * 1 * C_p * (∑ p ∈ P, Real.exp (-γ * k * U.distY y p ^ 2)) ≤ M := by
      have := mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 2 * C_p)
      dsimp only [M]; linarith
    have h2 : 2 * 1 * C_p * Real.sqrt k *
        (∑ p ∈ P, Real.exp (-γ * k * U.distY y p ^ 2)) ≤ M * Real.sqrt k := by
      dsimp only [M]
      linarith [mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 2 * C_p * Real.sqrt k)]
    have h3 : 2 * 1 * C_p * k *
        (∑ p ∈ P, Real.exp (-γ * k * U.distY y p ^ 2)) ≤ M * k := by
      dsimp only [M]
      linarith [mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 2 * C_p * k)]
    exact ⟨hpb.1.trans h1, hpb.2.1.trans h2, hpb.2.2.1.trans h2, hpb.2.2.2.1.trans h1,
      hpb.2.2.2.2.1.trans h2, hpb.2.2.2.2.2.1.trans h3, hpb.2.2.2.2.2.2.1.trans h3,
      hpb.2.2.2.2.2.2.2.1.trans h3, hpb.2.2.2.2.2.2.2.2.1.trans h3,
      hpb.2.2.2.2.2.2.2.2.2.1.trans h3, hpb.2.2.2.2.2.2.2.2.2.2.trans h3⟩
  · intro y hy_small
    obtain ⟨q, hqP, hdist_yq⟩ := hP_cov y
    obtain ⟨x, hx_cube, hxy⟩ := exists_unitCube_of_distY_lt U hk1 hρ_pos hρ_lip hρ_δ hdist_yq
    have hjet_ge : η ≤ max ‖(jetMap (scaledQuot U k q f) x).1‖
        ‖(jetMap (scaledQuot U k q f) x).2‖ := by
      have h1 := hlb_K q hqP x hx_cube
      set j : ℕ := (col q : ℕ)
      change r ^ j / (2 * D) - (∑ i ∈ Finset.Ico (j + 1) K, C_step * r ^ i) ≤
        max ‖(jetMap (scaledQuot U k q f) x).1‖ ‖(jetMap (scaledQuot U k q f) x).2‖ at h1
      have hgeom : ∑ i ∈ Finset.Ico (j + 1) K, C_step * r ^ i ≤ r ^ j / (4 * D) := by
        rw [← Finset.mul_sum]
        have hmul : C_step * (∑ i ∈ Finset.Ico (j + 1) K, r ^ i) ≤ (2 * C_step * r) * r ^ j := by
          have := mul_le_mul_of_nonneg_left (sum_Ico_pow_le hr_pos.le hr_half (j + 1) K)
            hCstep_pos.le
          rw [pow_succ'] at this; linarith
        have h2C : 2 * C_step * r ≤ 1 / (4 * D) := by
          rw [le_div_iff₀ (by positivity : 0 < 4 * D)]; linarith [h8_le]
        exact hmul.trans (by
          have := mul_le_mul_of_nonneg_right h2C (pow_nonneg hr_pos.le j)
          linarith [show 1 / (4 * D) * r ^ j = r ^ j / (4 * D) by ring])
      have hdiv : η ≤ r ^ j / (4 * D) := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hr_pos.le (by linarith) (Nat.le_of_lt (col q).2)) (by positivity)
      linarith [show r ^ j / (2 * D) - r ^ j / (4 * D) = r ^ j / (4 * D) by ring]
    have hpb := peakSum_all_bounds U hCp hk1 zero_le_one (hpeak_all hk1) hab_1 y
    have hsum_y := hsum_all hk1 P hP_sep y
    have hdbar_y : ‖dbarHor U f y‖ ≤ M := hpb.2.2.2.1.trans (by
      have := mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 2 * C_p)
      dsimp only [M]; linarith)
    have hreeb_y : ‖reebErr U k f y‖ ≤ M * Real.sqrt k :=
      hpb.2.2.2.2.1.trans (by
        dsimp only [M]
        linarith [mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 2 * C_p * Real.sqrt k)])
    have hdel_raw := delHor_ge_of_jetMap_ge U hk1 hk_small q (contMDiff_peakSum U k P a b)
      hx_cube (M_dbar := M) (M_R := M) hη_pos hM_pos.le hjet_ge
      (by rw [hxy]; exact hy_small.trans_le (min_le_left _ _))
      (by rw [hxy]; exact hdbar_y) (by rw [hxy]; exact hreeb_y)
    rw [hxy] at hdel_raw
    have h24 : (η / 24) * Real.sqrt k ≤
        (1 + (U.CAnti * U.δTr) ^ 2) * ‖delHor U f y‖ := by
      change (1 + (U.CAnti * U.δTr) ^ 2) * ‖delHor U f y‖ ≥
        η / 12 * Real.sqrt k - M - U.CAnti * U.δTr * M at hdel_raw
      linarith only [hdel_raw, hk_del]
    have hdiv : η / (24 * (1 + (U.CAnti * U.δTr) ^ 2)) * Real.sqrt k ≤ ‖delHor U f y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [show 24 * ((η / 24) * Real.sqrt k) = η * Real.sqrt k by ring]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hsqk_pos.le).trans hdiv

end AsymptoticSection

end PaperLib.Contact
