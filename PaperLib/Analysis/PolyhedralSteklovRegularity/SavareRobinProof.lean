/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.PolyhedralSteklovRegularity.VariableSteklov

import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareBoundaryShift
import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareConeBridge
import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareEnergyShift
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Proof of Savar\'e's Variable-Coefficient Robin/Steklov `H^{1+r}` Regularity

Assembles the localized interior all-directions shift estimate (`savare_interior_shift_bound`),
the boundary-chart inward-cone shift estimate (`savare_boundary_chart_cone_shift_bound`), and the
two-step cone-bridge Slobodeckij inequality (`exists_slobodeckij_cone_bridge_const`) via a finite
boundary-chart cover and the Lebesgue number lemma on `\overline{\Omega}` to prove
`TauCeti.savare_variable_robin_regularity_proof`.

## Main declarations
* `TauCeti.savare_variable_robin_regularity_proof`: complete proof under standard Lean axioms of
  `H^{1+r}(\Omega)`
  regularity (`0 < r < 1/2`) for `varSteklovSourceSol` on bounded Lipschitz domains.

## Source correspondence
G. Savar\'e, *Regularity results for elliptic equations in Lipschitz domains*, J. Funct. Anal. 152
(1998), Theorems 2 and 4; E. M. Garau & P. Morin, *Convergence and quasi-optimality of adaptive FEM
for Steklov eigenvalue problems*, IMA J. Numer. Anal. 31 (2011), Remark 2.1.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

open PaperLib

namespace TauCeti

section SavareAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Localized boundary-chart patch around a frontier point `x \in \partial\Omega`, carrying an
open neighborhood `V \ni x`, a rigid Lipschitz chart isometry `e`, an admissible cone radius
`\delta > 0`, and the Savar\'e inward-cone shift bound on `\Omega \cap V`. -/
private lemma exists_boundary_chart_patch
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (V : Set (WithLp 2 (ℝ × E))) (δ C_bd : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < δ ∧ 0 ≤ C_bd ∧
      ∀ (f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))))
        {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
        Measurable g →
        g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          W1p.gradient (varSteklovSourceSol hΩ hb hcoeff f) →
        ∀ h ∈ inwardCone e L ∩ ball (0 : WithLp 2 (ℝ × E)) δ,
          ∫⁻ z in ((Ω : Set (WithLp 2 (ℝ × E))) ∩ V),
            ENNReal.ofReal (‖g (z + h) - g z‖ ^ 2) ≤
            ENNReal.ofReal (C_bd * ‖f‖ ^ 2 * ‖h‖) := by
  let X := WithLp 2 (ℝ × E)
  have hAt := ((Set.isLipschitzDomainWith_iff (Ω : Set X) L).1 hΩ).2 x hx
  obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff (Ω : Set X) L x).1 hAt
  rcases (Set.isLipschitzChartWith_iff (Ω : Set X) L e φ a b).1 hchart with ⟨ha, hb', -, -, -⟩
  let a₁ : ℝ := a / 2
  let b₁ : ℝ := b / 2
  let δ : ℝ := min (a / 2) (b / 2)
  have ha₁ : 0 < a₁ := half_pos ha
  have hb₁ : 0 < b₁ := half_pos hb'
  have hδ : 0 < δ := lt_min ha₁ hb₁
  have ha_m : a₁ + δ ≤ a := by
    have h1 : δ ≤ a / 2 := min_le_left _ _
    dsimp only [a₁]; linarith
  have hb_m : b₁ + δ ≤ b := by
    have h1 : δ ≤ b / 2 := min_le_right _ _
    dsimp only [b₁]; linarith
  let V : Set X := e ⁻¹' normalCylinder (a / 4) (b / 4)
  have hV_open : IsOpen V := (isOpen_normalCylinder (a / 4) (b / 4)).preimage e.continuous
  have hxV : x ∈ V := by
    change e x ∈ normalCylinder (a / 4) (b / 4)
    rw [hex]
    exact zero_mem_normalCylinder (by linarith) (by linarith)
  let K : Set X := e ⁻¹' ((WithLp.homeomorphProd 2 ℝ E) ⁻¹'
    (Icc (-(a / 4)) (a / 4) ×ˢ closedBall (0 : E) (b / 4)))
  have hK_cpt : IsCompact K := by
    have h1 : IsCompact (Icc (-(a / 4)) (a / 4) ×ˢ closedBall (0 : E) (b / 4)) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : E) (b / 4))
    have h2 : IsCompact ((WithLp.homeomorphProd 2 ℝ E) ⁻¹'
        (Icc (-(a / 4)) (a / 4) ×ˢ closedBall (0 : E) (b / 4))) :=
      (WithLp.homeomorphProd 2 ℝ E).isCompact_preimage.2 h1
    exact e.toHomeomorph.isCompact_preimage.2 h2
  have hhomeo : ∀ q : X, WithLp.homeomorphProd 2 ℝ E q = (q.fst, q.snd) := fun _ ↦ rfl
  have hVK : V ⊆ K := by
    intro z hz
    simp only [V, mem_preimage, mem_normalCylinder] at hz
    simp only [K, mem_preimage, hhomeo, mem_prod, mem_Icc, mem_closedBall_zero_iff]
    exact ⟨⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩
  have hKU : K ⊆ e ⁻¹' normalCylinder a₁ b₁ := by
    intro z hz
    simp only [K, mem_preimage, hhomeo, mem_prod, mem_Icc, mem_closedBall_zero_iff] at hz
    simp only [mem_preimage, mem_normalCylinder]
    exact ⟨by dsimp only [a₁]; linarith [hz.1.1], by dsimp only [a₁]; linarith [hz.1.2],
      by dsimp only [b₁]; linarith [hz.2]⟩
  obtain ⟨η, M, hη, hη_range, hη_one, -, hsupp, hM, hηM, hgηM⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds
      ((isOpen_normalCylinder a₁ b₁).preimage e.continuous) hKU
  have hη01 : ∀ z, η z ∈ Icc (0 : ℝ) 1 := fun z ↦ hη_range (mem_range_self z)
  have hηV : ∀ z ∈ V, η z = 1 := fun z hz ↦ interior_subset (hη_one (hVK hz))
  obtain ⟨C_bd, hC_bd_nn, hbound⟩ :=
    savare_boundary_chart_cone_shift_bound hΩ hb hcoeff hchart ha₁ hb₁ hδ ha_m hb_m
      hη hη01 hM hηM hgηM hsupp hηV
  exact ⟨e, V, δ, C_bd, hV_open, hxV, hδ, hC_bd_nn, hbound⟩

/-- Localized interior patch around a compact subset `K_0 \subseteq \Omega`, carrying an open
thickening `V_0 \supseteq K_0`, a translation radius `\varepsilon > 0`, and the Savar\'e
all-directions shift bound on `V_0`. Works uniformly even when `K_0 = \emptyset`. -/
private lemma exists_interior_patch
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {K₀ : Set (WithLp 2 (ℝ × E))} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (V₀ : Set (WithLp 2 (ℝ × E))) (ε C_int : ℝ),
      IsOpen V₀ ∧ K₀ ⊆ V₀ ∧ V₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E))) ∧ 0 < ε ∧ 0 ≤ C_int ∧
      ∀ (f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))))
        {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
        Measurable g →
        g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          W1p.gradient (varSteklovSourceSol hΩ hb hcoeff f) →
        ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) ε,
          ∫⁻ x in V₀, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
            ENNReal.ofReal (C_int * ‖f‖ ^ 2 * ‖h‖) := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨d₀, hd₀, hd₀_sub⟩ := hK₀.exists_thickening_subset_open Ω.isOpen hK₀_sub
  let ε : ℝ := d₀ / 4
  have hε : 0 < ε := by positivity
  let V₀ : Set X := thickening ε K₀
  have hV₀_open : IsOpen V₀ := isOpen_thickening
  have hK₀_V₀ : K₀ ⊆ V₀ := self_subset_thickening hε K₀
  have hV₀_Ω : V₀ ⊆ (Ω : Set X) := (thickening_mono (by dsimp only [ε]; linarith) K₀).trans hd₀_sub
  let K₀' : Set X := cthickening ε K₀
  let U₀ : Opens X := ⟨thickening (2 * ε) K₀, isOpen_thickening⟩
  have hU₀ : U₀ ≤ Ω := (thickening_mono (by dsimp only [ε]; linarith) K₀).trans hd₀_sub
  have hK₀'_U₀ : K₀' ⊆ (U₀ : Set X) :=
    cthickening_subset_thickening' (by positivity) (by linarith) K₀
  have hK₀'_cpt : IsCompact K₀' :=
    hb.isCompact_closure.of_isClosed_subset isClosed_cthickening
      (hK₀'_U₀.trans ((SetLike.coe_subset_coe.2 hU₀).trans subset_closure))
  have hseg₀ : ∀ h ∈ ball (0 : X) ε,
      ∀ x ∈ (U₀ : Set X), ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ (Ω : Set X) := by
    intro h hh x hx t ⟨ht0, ht1⟩
    rw [mem_ball_zero_iff] at hh
    obtain ⟨y, hyK, hxy⟩ := mem_thickening_iff.1 hx
    apply hd₀_sub
    rw [mem_thickening_iff]
    refine ⟨y, hyK, ?_⟩
    have hstep : dist (x + t • h) x ≤ ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg h)).trans (by linarith)
    calc
      dist (x + t • h) y ≤ dist (x + t • h) x + dist x y := dist_triangle _ _ _
      _ < ε + 2 * ε := add_lt_add_of_le_of_lt hstep hxy
      _ < d₀ := by dsimp only [ε]; linarith
  obtain ⟨η₀, M₀, hη₀, hη₀_range, hη₀_one, -, hsupp₀, hM₀, hη₀M, hgη₀M⟩ :=
    hK₀'_cpt.exists_contDiff_cutoff_with_bounds U₀.isOpen hK₀'_U₀
  have hη₀01 : ∀ x, η₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ hη₀_range (mem_range_self x)
  have hη₀V : ∀ x ∈ V₀, η₀ x = 1 := fun x hx ↦
    interior_subset (hη₀_one (thickening_subset_cthickening ε K₀ hx))
  obtain ⟨C_int, hC_int_nn, hbound⟩ :=
    savare_interior_shift_bound hΩ hb hcoeff hU₀ hε hseg₀ hη₀ hη₀01 hM₀ hη₀M hgη₀M hsupp₀ hη₀V
  exact ⟨V₀, ε, C_int, hV₀_open, hK₀_V₀, hV₀_Ω, hε, hC_int_nn, hbound⟩

/-- Restricting a double lintegral of a product-set indicator `(S ×ˢ S).indicator F` over `Ω × Ω`
is bounded above by the double lintegral of `F` over `S × S`. -/
private lemma lintegral_indicator_prod_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Ω S : Set X} (hS : MeasurableSet S) (F : X × X → ℝ≥0∞) :
    (∫⁻ x in Ω, ∫⁻ y in Ω, (S ×ˢ S).indicator F (x, y) ∂μ ∂μ) ≤
      ∫⁻ x in S, ∫⁻ y in S, F (x, y) ∂μ ∂μ := by
  have hsplit : ∀ x y : X, (S ×ˢ S).indicator F (x, y) =
      S.indicator (fun x ↦ S.indicator (fun y ↦ F (x, y)) y) x := fun x y ↦ by
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp [mem_prod, hx, hy]
      · simp [mem_prod, hx, hy]
    · simp [mem_prod, hx]
  calc
    (∫⁻ x in Ω, ∫⁻ y in Ω, (S ×ˢ S).indicator F (x, y) ∂μ ∂μ)
        = ∫⁻ x in Ω, ∫⁻ y in Ω, S.indicator (fun x ↦ S.indicator (fun y ↦ F (x, y)) y) x ∂μ ∂μ :=
          lintegral_congr fun x ↦ lintegral_congr fun y ↦ hsplit x y
    _ ≤ ∫⁻ x in Ω, S.indicator (fun x ↦ ∫⁻ y in S, F (x, y) ∂μ) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ S
          · simp only [indicator_of_mem hx]
            calc
              ∫⁻ y in Ω, S.indicator (fun y ↦ F (x, y)) y ∂μ
                  ≤ ∫⁻ y, S.indicator (fun y ↦ F (x, y)) y ∂μ := setLIntegral_le_lintegral _ _
              _ = ∫⁻ y in S, F (x, y) ∂μ := lintegral_indicator hS _
          · simp [hx]
    _ ≤ ∫⁻ x, S.indicator (fun x ↦ ∫⁻ y in S, F (x, y) ∂μ) x ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in S, ∫⁻ y in S, F (x, y) ∂μ ∂μ := lintegral_indicator hS _

/-- Per-solution assembly of the `H^{1+r}(\Omega)` Slobodeckij seminorm bound from the far-pair
`L^2` bound, the interior all-directions shift estimate, and the finitely many boundary-chart
inward-cone shift estimates bridged by `exists_slobodeckij_cone_bridge_const`. -/
private lemma savare_assemble_energy_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ι : Type*} (t : Finset ι)
    {V₀ : Set (WithLp 2 (ℝ × E))} (hV₀_open : IsOpen V₀)
    {e : ι → WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {V : ι → Set (WithLp 2 (ℝ × E))} (hV_open : ∀ i, IsOpen (V i))
    {ρ ρ_Leb : ℝ} (hρ_pos : 0 < ρ) (hρ_Leb_pos : 0 < ρ_Leb) (hρ_Leb : ρ ≤ ρ_Leb)
    (hLeb : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      ball x ρ_Leb ⊆ V₀ ∨ ∃ i ∈ t, ball x ρ_Leb ⊆ V i)
    {C_sol C_int K_far K_int K_bd K_tot M : ℝ} {C_bd : ι → ℝ}
    (hC_bd_nn : ∀ i, 0 ≤ C_bd i)
    (hK_far_nn : 0 ≤ K_far) (hK_int_nn : 0 ≤ K_int) (hK_bd_nn : 0 ≤ K_bd)
    (hK_tot_pos : 0 < K_tot) (hM_nn : 0 ≤ M)
    {I_int K_bridge : ℝ≥0∞} (hvol_lt : volume (Ω : Set (WithLp 2 (ℝ × E))) < ⊤)
    (hI_int_eq : I_int = ∫⁻ h in ball (0 : WithLp 2 (ℝ × E)) ρ,
      ENNReal.ofReal (‖h‖ / ‖h‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)))
    (hI_int_lt : I_int < ⊤) (hK_bridge_lt : K_bridge < ⊤)
    (hK_far_eq : K_far = (4 / ρ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) *
      (volume (Ω : Set (WithLp 2 (ℝ × E)))).toReal * C_sol ^ 2)
    (hK_int_eq : K_int = I_int.toReal * C_int)
    (hK_bd_eq : K_bd = K_bridge.toReal * ∑ i ∈ t, C_bd i)
    (hK_tot_ge : C_sol ^ 2 + K_far + K_int + K_bd ≤ K_tot)
    (hbridge : ∀ (e₀ : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
      (S : Set (WithLp 2 (ℝ × E))) (g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)),
      Measurable g → ∀ {C : ℝ}, 0 ≤ C →
      (∀ h ∈ inwardCone e₀ L ∩ ball (0 : WithLp 2 (ℝ × E)) (((L : ℝ) + 3) * ρ),
        ∫⁻ x in S, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤ ENNReal.ofReal (C * ‖h‖)) →
      ∫⁻ x in S, ∫⁻ y in S,
        ({p : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) | ‖p.1 - p.2‖ < ρ}.indicator
          (fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r))) (x, y)) ≤
        K_bridge * ENNReal.ofReal C)
    {u : W1p volume Ω 2} (hu_le : ‖u‖ ^ 2 ≤ C_sol ^ 2 * M ^ 2)
    (hshift_int : ∀ {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
      Measurable g → g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.gradient u →
      ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) ρ,
        ∫⁻ x in V₀, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
          ENNReal.ofReal (C_int * M ^ 2 * ‖h‖))
    (hshift_bd : ∀ i ∈ t, ∀ {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
      Measurable g → g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.gradient u →
      ∀ h ∈ inwardCone (e i) L ∩ ball (0 : WithLp 2 (ℝ × E)) (((L : ℝ) + 3) * ρ),
        ∫⁻ z in ((Ω : Set (WithLp 2 (ℝ × E))) ∩ V i),
          ENNReal.ofReal (‖g (z + h) - g z‖ ^ 2) ≤ ENNReal.ofReal (C_bd i * M ^ 2 * ‖h‖)) :
    MemDomainHsScale Ω r hr0.le hr1.le u ∧
      domainHsScaleNorm Ω r hr0.le hr1.le u ≤ Real.sqrt K_tot * M := by
  let X := WithLp 2 (ℝ × E)
  let α_exp : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  let g : X → X := (Lp.aestronglyMeasurable (W1p.gradient u)).mk
  have hg_meas : Measurable g := AEStronglyMeasurable.measurable_mk _
  have hg_ae : g =ᵐ[volume.restrict (Ω : Set X)] W1p.gradient u :=
    (AEStronglyMeasurable.ae_eq_mk _).symm
  have hg_L2_le :
      (∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖g x‖ ^ 2)) ≤ ENNReal.ofReal (C_sol ^ 2 * M ^ 2) := by
    have hgrad_le_u : ‖W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
      linarith only [hnorm, sq_nonneg ‖W1p.value u‖]
    calc
      ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖g x‖ ^ 2)
          = ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖W1p.gradient u x‖ ^ 2) :=
            lintegral_congr_ae (hg_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
      _ = ENNReal.ofReal (∫ x in (Ω : Set X), ‖W1p.gradient u x‖ ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal (Lp.memLp (W1p.gradient u)).norm.integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal (‖W1p.gradient u‖ ^ 2) := by
            rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
      _ ≤ ENNReal.ofReal (C_sol ^ 2 * M ^ 2) :=
            ENNReal.ofReal_le_ofReal (hgrad_le_u.trans hu_le)
  let K_ker : X × X → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖g p.1 - g p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α_exp)
  let near : Set (X × X) := {p | ‖p.1 - p.2‖ < ρ}
  let far : Set (X × X) := {p | ρ ≤ ‖p.1 - p.2‖}
  have hK_ker_meas : Measurable K_ker := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hg_meas.comp measurable_fst).sub (hg_meas.comp measurable_snd)).norm).pow_const 2
    · exact ((measurable_fst.sub measurable_snd).norm).pow_const α_exp
  have hnear_meas : MeasurableSet near :=
    (isOpen_lt ((continuous_fst.sub continuous_snd).norm) continuous_const).measurableSet
  have hfar_meas : MeasurableSet far :=
    (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm)).measurableSet
  have hF_far_meas : Measurable (far.indicator K_ker) := hK_ker_meas.indicator hfar_meas
  have hF_near_meas : Measurable (near.indicator K_ker) := hK_ker_meas.indicator hnear_meas
  have hF_int_meas : Measurable ((V₀ ×ˢ V₀).indicator (near.indicator K_ker)) :=
    hF_near_meas.indicator (hV₀_open.measurableSet.prod hV₀_open.measurableSet)
  have hF_bd_meas : ∀ i, Measurable ((((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
      (near.indicator K_ker)) := fun i ↦
    hF_near_meas.indicator ((Ω.isOpen.inter (hV_open i)).measurableSet.prod
      (Ω.isOpen.inter (hV_open i)).measurableSet)
  -- Pointwise domination of `K_ker (x, y)` on `Ω × Ω` by far + interior + boundary patches.
  have hpt : ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X),
      K_ker (x, y) ≤
        far.indicator K_ker (x, y) +
          ((V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y) +
            ∑ i ∈ t, (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
              (near.indicator K_ker) (x, y)) := by
    intro x hxΩ y hyΩ
    by_cases hxy : ρ ≤ ‖x - y‖
    · have hmem : (x, y) ∈ far := hxy
      rw [indicator_of_mem hmem]
      exact le_self_add
    · push Not at hxy
      have hnear : (x, y) ∈ near := hxy
      have hx_ball : x ∈ ball x ρ_Leb := mem_ball_self hρ_Leb_pos
      have hy_ball : y ∈ ball x ρ_Leb := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        exact hxy.trans_le hρ_Leb
      rcases hLeb x hxΩ with ho | ⟨i, hi, ho⟩
      · have hpair : (x, y) ∈ V₀ ×ˢ V₀ := ⟨ho hx_ball, ho hy_ball⟩
        have hterm : (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y) = K_ker (x, y) := by
          rw [indicator_of_mem hpair, indicator_of_mem hnear]
        exact le_trans hterm.ge (le_add_left le_self_add)
      · have hpair : (x, y) ∈ ((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i) :=
          ⟨⟨hxΩ, ho hx_ball⟩, ⟨hyΩ, ho hy_ball⟩⟩
        have hterm :
            (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
              (near.indicator K_ker) (x, y) = K_ker (x, y) := by
          rw [indicator_of_mem hpair, indicator_of_mem hnear]
        have hsum := Finset.single_le_sum (f := fun j ↦
            (((Ω : Set X) ∩ V j) ×ˢ ((Ω : Set X) ∩ V j)).indicator (near.indicator K_ker) (x, y))
          (fun _ _ ↦ zero_le) hi
        exact (hterm.ge.trans hsum).trans (le_add_left (le_add_left le_rfl))
  -- Bounds for each piece of the Slobodeckij integral.
  have hpiece_far :
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X), far.indicator K_ker (x, y)) ≤
        ENNReal.ofReal (K_far * M ^ 2) := by
    calc
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X), far.indicator K_ker (x, y))
          ≤ ENNReal.ofReal (4 / ρ ^ α_exp) * volume (Ω : Set X) *
              ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖g x‖ ^ 2) :=
            lintegral_slobodeckij_far_le hρ_pos hr0 hg_meas
      _ ≤ ENNReal.ofReal (4 / ρ ^ α_exp) * volume (Ω : Set X) *
            ENNReal.ofReal (C_sol ^ 2 * M ^ 2) :=
            mul_le_mul_of_nonneg_left hg_L2_le zero_le
      _ = ENNReal.ofReal (K_far * M ^ 2) := by
            rw [← ENNReal.ofReal_toReal hvol_lt.ne,
              ← ENNReal.ofReal_mul (div_nonneg (by norm_num) (Real.rpow_nonneg hρ_pos.le _)),
              ← ENNReal.ofReal_mul (mul_nonneg
                (div_nonneg (by norm_num) (Real.rpow_nonneg hρ_pos.le _)) ENNReal.toReal_nonneg),
              hK_far_eq]
            congr 1; ring
  have hpiece_int :
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y)) ≤
        ENNReal.ofReal (K_int * M ^ 2) := by
    calc
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y))
          ≤ ∫⁻ x in V₀, ∫⁻ y in V₀, near.indicator K_ker (x, y) :=
            lintegral_indicator_prod_le hV₀_open.measurableSet _
      _ ≤ I_int * ENNReal.ofReal (C_int * M ^ 2) := by
            rw [hI_int_eq]
            exact lintegral_slobodeckij_interior_le hr0 hg_meas fun h hh ↦
              hshift_int hg_meas hg_ae h hh
      _ = ENNReal.ofReal (K_int * M ^ 2) := by
            rw [← ENNReal.ofReal_toReal hI_int_lt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              hK_int_eq]
            congr 1; ring
  have hpiece_bd : ∀ i ∈ t,
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator (near.indicator K_ker) (x, y)) ≤
        K_bridge * ENNReal.ofReal (C_bd i * M ^ 2) := by
    intro i hi
    calc
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator (near.indicator K_ker) (x, y))
          ≤ ∫⁻ x in ((Ω : Set X) ∩ V i), ∫⁻ y in ((Ω : Set X) ∩ V i),
              near.indicator K_ker (x, y) :=
            lintegral_indicator_prod_le (Ω.isOpen.inter (hV_open i)).measurableSet _
      _ ≤ K_bridge * ENNReal.ofReal (C_bd i * M ^ 2) :=
            hbridge (e i) ((Ω : Set X) ∩ V i) g hg_meas (mul_nonneg (hC_bd_nn i) (sq_nonneg M))
              fun h hh ↦ hshift_bd i hi hg_meas hg_ae h hh
  have hpiece_bd_sum :
      (∑ i ∈ t, ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator (near.indicator K_ker) (x, y)) ≤
        ENNReal.ofReal (K_bd * M ^ 2) := by
    calc
      (∑ i ∈ t, ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator (near.indicator K_ker) (x, y))
          ≤ ∑ i ∈ t, K_bridge * ENNReal.ofReal (C_bd i * M ^ 2) := Finset.sum_le_sum hpiece_bd
      _ = K_bridge * ∑ i ∈ t, ENNReal.ofReal (C_bd i * M ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = K_bridge * ENNReal.ofReal (∑ i ∈ t, C_bd i * M ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hC_bd_nn i) (sq_nonneg M)]
      _ = ENNReal.ofReal (K_bd * M ^ 2) := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_toReal hK_bridge_lt.ne,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hK_bd_eq]
            congr 1; ring
  -- Combine the double lintegral via `lintegral_add_left` and `lintegral_finsetSum`.
  have hslob_le :
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ α_exp)) ≤
        ENNReal.ofReal ((K_far + K_int + K_bd) * M ^ 2) := by
    have hslob_eq :
        (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ α_exp)) =
        ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X), K_ker (x, y) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae] with y hy
      dsimp only [K_ker]
      rw [hx, hy]
    rw [hslob_eq]
    have hinner_split : ∀ x : X,
        (∫⁻ y in (Ω : Set X),
            (far.indicator K_ker (x, y) +
              ((V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y) +
                ∑ i ∈ t, (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
                  (near.indicator K_ker) (x, y)))) =
          (∫⁻ y in (Ω : Set X), far.indicator K_ker (x, y)) +
            ((∫⁻ y in (Ω : Set X), (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y)) +
              ∑ i ∈ t, ∫⁻ y in (Ω : Set X),
                (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
                  (near.indicator K_ker) (x, y)) := by
      intro x
      have hfar_y : Measurable fun y : X ↦ far.indicator K_ker (x, y) :=
        hF_far_meas.comp (measurable_const.prodMk measurable_id)
      have hint_y : Measurable fun y : X ↦ (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y) :=
        hF_int_meas.comp (measurable_const.prodMk measurable_id)
      have hbd_y : ∀ i ∈ t, Measurable fun y : X ↦
          (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator (near.indicator K_ker) (x, y) :=
        fun i _ ↦ (hF_bd_meas i).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_add_left hfar_y, lintegral_add_left hint_y, lintegral_finsetSum t hbd_y]
    calc
      (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X), K_ker (x, y))
          ≤ ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
              (far.indicator K_ker (x, y) +
                ((V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y) +
                  ∑ i ∈ t, (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
                    (near.indicator K_ker) (x, y))) := by
            refine setLIntegral_mono_ae' Ω.isOpen.measurableSet ?_
            exact Eventually.of_forall fun x hxΩ ↦
              setLIntegral_mono' Ω.isOpen.measurableSet fun y hyΩ ↦ hpt x hxΩ y hyΩ
      _ = (∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X), far.indicator K_ker (x, y)) +
            ((∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
                (V₀ ×ˢ V₀).indicator (near.indicator K_ker) (x, y)) +
              ∑ i ∈ t, ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
                (((Ω : Set X) ∩ V i) ×ˢ ((Ω : Set X) ∩ V i)).indicator
                  (near.indicator K_ker) (x, y)) := by
            simp_rw [hinner_split]
            rw [lintegral_add_left hF_far_meas.lintegral_prod_right',
              lintegral_add_left hF_int_meas.lintegral_prod_right',
              lintegral_finsetSum t fun i _ ↦ (hF_bd_meas i).lintegral_prod_right']
      _ ≤ ENNReal.ofReal (K_far * M ^ 2) +
            (ENNReal.ofReal (K_int * M ^ 2) + ENNReal.ofReal (K_bd * M ^ 2)) :=
            add_le_add hpiece_far (add_le_add hpiece_int hpiece_bd_sum)
      _ = ENNReal.ofReal ((K_far + K_int + K_bd) * M ^ 2) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hK_int_nn (sq_nonneg M))
                  (mul_nonneg hK_bd_nn (sq_nonneg M)),
              ← ENNReal.ofReal_add (mul_nonneg hK_far_nn (sq_nonneg M))
                  (add_nonneg (mul_nonneg hK_int_nn (sq_nonneg M))
                    (mul_nonneg hK_bd_nn (sq_nonneg M)))]
            congr 1; ring
  -- Conclude `domainH1PlusSEnergy Ω r hr0 hr1 u ≤ ENNReal.ofReal (K_tot * M ^ 2)` and both goals.
  have henergy_le : domainH1PlusSEnergy Ω r hr0 hr1 u ≤ ENNReal.ofReal (K_tot * M ^ 2) := by
    calc
      domainH1PlusSEnergy Ω r hr0 hr1 u
          = ENNReal.ofReal (‖u‖ ^ 2) +
              ∫⁻ x in (Ω : Set X), ∫⁻ y in (Ω : Set X),
                ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 / ‖x - y‖ ^ α_exp) :=
            domainH1PlusSEnergy_def Ω r hr0 hr1 u
      _ ≤ ENNReal.ofReal (C_sol ^ 2 * M ^ 2) +
            ENNReal.ofReal ((K_far + K_int + K_bd) * M ^ 2) :=
            add_le_add (ENNReal.ofReal_le_ofReal hu_le) hslob_le
      _ = ENNReal.ofReal ((C_sol ^ 2 + K_far + K_int + K_bd) * M ^ 2) := by
            rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg C_sol) (sq_nonneg M))
              (mul_nonneg (by linarith only [hK_far_nn, hK_int_nn, hK_bd_nn]) (sq_nonneg M))]
            congr 1; ring
      _ ≤ ENNReal.ofReal (K_tot * M ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK_tot_ge (sq_nonneg M))
  refine ⟨(memDomainHsScale_iff_of_pos_of_lt_one hr0 hr1 u).2
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top henergy_le), ?_⟩
  rw [domainHsScaleNorm_of_pos_of_lt_one hr0 hr1 u]
  have htoReal : (domainH1PlusSEnergy Ω r hr0 hr1 u).toReal ≤ K_tot * M ^ 2 := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg hK_tot_pos.le (sq_nonneg M))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy_le
  calc
    Real.sqrt (domainH1PlusSEnergy Ω r hr0 hr1 u).toReal
        ≤ Real.sqrt (K_tot * M ^ 2) := Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt K_tot * Real.sqrt (M ^ 2) := Real.sqrt_mul hK_tot_pos.le _
    _ = Real.sqrt K_tot * M := by rw [Real.sqrt_sq hM_nn]

/-- **Proof of Savar\'e--Garau--Morin variable-coefficient Robin/Steklov `H^{1+r}` regularity**:
for any bounded Lipschitz domain `\Omega \subseteq \mathbb{R} \times E`, elliptic coefficients
`(\alpha, \beta)` with Lipschitz `\alpha`, and `0 < r < 1/2`, the boundary source solution map
`varSteklovSourceSol` maps `L^2(\partial\Omega)` boundedly into `H^{1+r}(\Omega)`. -/
theorem savare_variable_robin_regularity_proof
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Creg : ℝ, 0 < Creg ∧
      ∀ f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))),
        MemDomainHsScale Ω r hr0.le (by linarith) (varSteklovSourceSol hΩ hb hcoeff f) ∧
        domainHsScaleNorm Ω r hr0.le (by linarith) (varSteklovSourceSol hΩ hb hcoeff f) ≤
          Creg * ‖f‖ := by
  let X := WithLp 2 (ℝ × E)
  let α_exp : ℝ := (Module.finrank ℝ X : ℝ) + 2 * r
  have hr1 : r < 1 := by linarith
  -- Step 1: Finite boundary-chart cover of compact `frontier Ω`.
  have hclos_cpt : IsCompact (closure (Ω : Set X)) := hb.isCompact_closure
  have hF_cpt : IsCompact (frontier (Ω : Set X)) :=
    hclos_cpt.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose e V δ C_bd hV_open hxV hδ_pos hC_bd_nn hshift_bd using
    fun x : ↑(frontier (Ω : Set X)) ↦ exists_boundary_chart_patch hΩ hb hcoeff x.2
  have hF_cover : frontier (Ω : Set X) ⊆ ⋃ i : ↑(frontier (Ω : Set X)), V i := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht_cover⟩ := hF_cpt.elim_finite_subcover V hV_open hF_cover
  -- Step 2: Compact interior remainder `K₀ ⊆ Ω` and interior patch `V₀`.
  let U_bd : Set X := ⋃ i ∈ t, V i
  have hU_bd_open : IsOpen U_bd := isOpen_biUnion fun i _ ↦ hV_open i
  let K₀ : Set X := closure (Ω : Set X) \ U_bd
  have hK₀_cpt : IsCompact K₀ := hclos_cpt.diff hU_bd_open
  have hK₀_sub : K₀ ⊆ (Ω : Set X) := by
    intro x ⟨hx_clos, hx_not⟩
    by_contra hxΩ
    exact hx_not (ht_cover ⟨hx_clos, by rwa [Ω.isOpen.interior_eq]⟩)
  obtain ⟨V₀, ε, C_int, hV₀_open, hK₀_V₀, -, hε_pos, hC_int_nn, hshift_int⟩ :=
    exists_interior_patch hΩ hb hcoeff hK₀_cpt hK₀_sub
  -- Step 3: Lebesgue number on `closure Ω` and uniform small radius `ρ > 0`.
  let cover : Option ↑t → Set X := fun o ↦ match o with
    | none => V₀
    | some i => V i.1
  have hcover_open : ∀ o, IsOpen (cover o) := fun o ↦ by
    cases o with
    | none => exact hV₀_open
    | some i => exact hV_open i.1
  have hcover_sub : closure (Ω : Set X) ⊆ ⋃ o, cover o := by
    intro x hx_clos
    by_cases hx : x ∈ U_bd
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨some ⟨i, hi⟩, hxi⟩
    · exact mem_iUnion.2 ⟨none, hK₀_V₀ ⟨hx_clos, hx⟩⟩
  obtain ⟨ρ_Leb, hρ_Leb_pos, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hclos_cpt hcover_open hcover_sub
  have hLeb' : ∀ x ∈ (Ω : Set X), ball x ρ_Leb ⊆ V₀ ∨ ∃ i ∈ t, ball x ρ_Leb ⊆ V i := by
    intro x hxΩ
    obtain ⟨o, ho⟩ := hLeb x (subset_closure hxΩ)
    cases o with
    | none => exact Or.inl ho
    | some i => exact Or.inr ⟨i.1, i.2, ho⟩
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_Leb ∧ ρ ≤ ε ∧ ∀ i ∈ t, ((L : ℝ) + 3) * ρ ≤ δ i := by
    by_cases ht : t.Nonempty
    · obtain ⟨i₀, _, hmin⟩ := t.exists_min_image δ ht
      have hL3_pos : (0 : ℝ) < (L : ℝ) + 3 := by positivity
      refine ⟨min (min ρ_Leb ε) (δ i₀ / ((L : ℝ) + 3)),
        lt_min (lt_min hρ_Leb_pos hε_pos) (div_pos (hδ_pos i₀) hL3_pos),
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), fun i hi ↦ ?_⟩
      calc
        ((L : ℝ) + 3) * min (min ρ_Leb ε) (δ i₀ / ((L : ℝ) + 3))
            ≤ ((L : ℝ) + 3) * (δ i₀ / ((L : ℝ) + 3)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hL3_pos.le
        _ = δ i₀ := mul_div_cancel₀ _ hL3_pos.ne'
        _ ≤ δ i := hmin i hi
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      exact ⟨min ρ_Leb ε, lt_min hρ_Leb_pos hε_pos, min_le_left _ _, min_le_right _ _, by
        simp [ht]⟩
  obtain ⟨ρ, hρ_pos, hρ_Leb, hρ_ε, hρ_δ⟩ := hρ_ex
  -- Step 4: Global finite geometric constants independent of `f`.
  obtain ⟨K_bridge, hK_bridge_lt, hbridge⟩ :=
    exists_slobodeckij_cone_bridge_const (E := E) L hρ_pos hr0 hrhalf
  let I_int : ℝ≥0∞ :=
    ∫⁻ h in ball (0 : X) ρ, ENNReal.ofReal (‖h‖ / ‖h‖ ^ α_exp)
  have hI_int_lt : I_int < ⊤ := lintegral_ball_norm_div_rpow_lt_top hρ_pos hr0 hrhalf
  have hvol_lt : volume (Ω : Set X) < ⊤ := hb.measure_lt_top
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, -, -, hβ₀, -, -, -, -, -, -⟩
  let C_sol : ℝ := ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ / min α₀ β₀
  have hC_sol_nn : 0 ≤ C_sol := div_nonneg (norm_nonneg _) (lt_min hα₀ hβ₀).le
  let K_far : ℝ := (4 / ρ ^ α_exp) * (volume (Ω : Set X)).toReal * C_sol ^ 2
  let K_int : ℝ := I_int.toReal * C_int
  let K_bd : ℝ := K_bridge.toReal * ∑ i ∈ t, C_bd i
  let K_tot : ℝ := C_sol ^ 2 + K_far + K_int + K_bd + 1
  have hK_far_nn : 0 ≤ K_far := by
    have h1 : 0 ≤ 4 / ρ ^ α_exp := div_nonneg (by norm_num) (Real.rpow_nonneg hρ_pos.le _)
    exact mul_nonneg (mul_nonneg h1 ENNReal.toReal_nonneg) (sq_nonneg C_sol)
  have hK_int_nn : 0 ≤ K_int := mul_nonneg ENNReal.toReal_nonneg hC_int_nn
  have hsum_bd_nn : 0 ≤ ∑ i ∈ t, C_bd i := Finset.sum_nonneg fun i _ ↦ hC_bd_nn i
  have hK_bd_nn : 0 ≤ K_bd := mul_nonneg ENNReal.toReal_nonneg hsum_bd_nn
  have hK_tot_pos : 0 < K_tot := by
    dsimp only [K_tot]
    linarith only [sq_nonneg C_sol, hK_far_nn, hK_int_nn, hK_bd_nn]
  have hK_tot_ge : C_sol ^ 2 + K_far + K_int + K_bd ≤ K_tot := by
    dsimp only [K_tot]; linarith only
  refine ⟨Real.sqrt K_tot, Real.sqrt_pos.2 hK_tot_pos, fun f ↦ ?_⟩
  -- Step 5: Invoke the per-solution energy assembly lemma.
  have hu_le : ‖varSteklovSourceSol hΩ hb hcoeff f‖ ^ 2 ≤ C_sol ^ 2 * ‖f‖ ^ 2 := by
    have h1 : ‖varSteklovSourceSol hΩ hb hcoeff f‖ ≤ C_sol * ‖f‖ :=
      norm_varSteklovSourceSol_le hΩ hb hcoeff f
    have h2 : ‖varSteklovSourceSol hΩ hb hcoeff f‖ ^ 2 ≤ (C_sol * ‖f‖) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
    simpa [mul_pow] using h2
  refine savare_assemble_energy_bound (e := e) hr0 hr1 t hV₀_open hV_open hρ_pos hρ_Leb_pos hρ_Leb
    hLeb' hC_bd_nn hK_far_nn hK_int_nn hK_bd_nn hK_tot_pos (norm_nonneg f) hvol_lt rfl hI_int_lt
    hK_bridge_lt rfl rfl rfl hK_tot_ge hbridge hu_le ?_ ?_
  · intro g hg hg_ae h hh
    exact hshift_int f hg hg_ae h (ball_subset_ball hρ_ε hh)
  · intro i hi g hg hg_ae h ⟨hh_cone, hh_ball⟩
    exact hshift_bd i f hg hg_ae h ⟨hh_cone, ball_subset_ball (hρ_δ i hi) hh_ball⟩

end SavareAssembly

end TauCeti

end
