/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.DirichletGagliardoNirenberg
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parabolic `W^{1,q}_0 ∩ L^\infty(L^2)` Sobolev Embedding

Local parabolic Sobolev embeddings for
`L^q(t_1, t_2; W^{1,q}_0(\Omega)) \cap L^\infty(t_1, t_2; L^2(\Omega))` in every spatial
dimension `d = Module.finrank ℝ E ≥ 1` and every exponent `q > 1` (DiBenedetto, *Degenerate
Parabolic Equations*, Chapter I, Proposition 3.1).

Building on the spatial multiplicative Gagliardo--Nirenberg inequality on `W^{1,q}_0(Ω, μ)` from
`PaperLib.Analysis.Sobolev.DirichletGagliardoNirenberg`, for every open subset `Ω ⊆ E` of a
finite-dimensional nontrivial real inner product space `E` with an additive Haar measure `μ` and
every `q > 1`, there exists `C > 0` depending only on `(E, μ, q)` (independent of `Ω`, `t_1`, and
`t_2`) such that every space-time function `u` with a.e. slices in `W^{1,q}_0(Ω, μ)` satisfies
$$\int_{t_1}^{t_2} \int_\Omega |u(x, t)|^{q(1 + 2/d)}\,d\mu\,dt \le
  C \left(\int_{t_1}^{t_2} \int_\Omega \|\nabla u(x, t)\|^q\,d\mu\,dt\right)
    \left(\mathrm{ess\,sup}_{t \in (t_1, t_2)} \int_\Omega |u(x, t)|^2\,d\mu\right)^{q/d}.$$

All proofs use only standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_parabolic_w1p0_sobolev_lintegral`: extended-real space-time parabolic
  Sobolev embedding on `Ω × (t_1, t_2)`.
* `MeasureTheory.exists_parabolic_w1p0_sobolev` and
  `MeasureTheory.exists_parabolic_w1p0_sobolev_of_ae_le`: real-valued parabolic integrability and
  space-time integral bounds in terms of the essential supremum (or a uniform a.e. bound) of the
  `L^2` slice energy.
* `MeasureTheory.exists_parabolic_w1p0_sobolev_witness`: active positive non-vacuity witness on
  `B_1(0) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`.

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer Universitext, 1993, Chapter I,
  Proposition 3.1.
-/

public section
noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

/-! ### Parabolic space-time Sobolev embeddings on `Ω × (t₁, t₂)` -/

section ParabolicPublic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Parabolic space-time `W^{1,q}_0 ∩ L^\infty(L^2)` Sobolev embedding (`ℝ≥0∞` form)**
(DiBenedetto, Ch. I, Prop. 3.1). For any spatial dimension `d = Module.finrank ℝ E ≥ 1` and
`q > 1`, there exists `C > 0` independent of `Ω`, `t₁`, and `t₂` bounding the space-time
`L^{q(1 + 2/d)}` lintegral of any `(u, gu)` with a.e. slices in `W^{1,q}_0(Ω, μ)` by the product
of the space-time gradient `L^q` lintegral and the `(q / d)`-th power of the essential supremum of
the spatial `L^2` slice lintegral. -/
theorem exists_parabolic_w1p0_sobolev_lintegral {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (t₁ t₂ : ℝ) (u : E × ℝ → ℝ) (gu : E × ℝ → E),
      AEMeasurable (fun z : E × ℝ ↦ ‖gu z‖ ^ q)
        ((μ.restrict Ω).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      (∃ U : ℝ → TauCeti.W1p0 μ Ω (ENNReal.ofReal q),
        ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
          (fun x ↦ u (x, t)) =ᵐ[μ.restrict Ω]
            TauCeti.W1p.value (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) ∧
          (fun x ↦ gu (x, t)) =ᵐ[μ.restrict Ω]
            TauCeti.W1p.gradient (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q))) →
      let d : ℕ := Module.finrank ℝ E
      ∫⁻ t in Set.Ioo t₁ t₂,
        ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ (q * (1 + 2 / (d : ℝ)))) ∂μ ∂volume ≤
        ENNReal.ofReal C *
          (∫⁻ t in Set.Ioo t₁ t₂,
            ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂volume) *
          (essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ)
            (volume.restrict (Set.Ioo t₁ t₂))) ^ (q / (d : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hsp⟩ := exists_w1p0_gagliardoNirenberg_lintegral (μ := μ) hq
  refine ⟨C, hC, fun Ω t₁ t₂ u gu hgu_m ⟨U, hU⟩ ↦ ?_⟩
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  set ν : Measure ℝ := volume.restrict (Set.Ioo t₁ t₂)
  set M : ℝ≥0∞ := essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) ν
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hslice : ∀ᵐ t ∂ν,
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ≤
        ENNReal.ofReal C *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ) *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
    filter_upwards [hU] with t ⟨hut, hgut⟩
    have h1 : ∫⁻ x in (Ω : Set E),
        ENNReal.ofReal (|TauCeti.W1p.value (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x| ^ p)
          ∂μ ≤
        ENNReal.ofReal C *
          (∫⁻ x in (Ω : Set E),
            ENNReal.ofReal
              (‖TauCeti.W1p.gradient (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x‖ ^ q) ∂μ) *
          (∫⁻ x in (Ω : Set E),
            ENNReal.ofReal (|TauCeti.W1p.value (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x| ^ 2)
            ∂μ) ^ (q / (d : ℝ)) := hsp Ω (U t)
    have hp_eq : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ =
        ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (|TauCeti.W1p.value (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x| ^ p)
          ∂μ := lintegral_congr_ae (hut.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hg_eq : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ =
        ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal
            (‖TauCeti.W1p.gradient (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x‖ ^ q)
          ∂μ := lintegral_congr_ae (hgut.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have h2_eq : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ =
        ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (|TauCeti.W1p.value (U t : TauCeti.W1p μ Ω (ENNReal.ofReal q)) x| ^ 2)
          ∂μ := lintegral_congr_ae (hut.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hp_eq, hg_eq, h2_eq]
    exact h1
  by_cases hM : M = ∞
  · by_cases hG0 : ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν = 0
    · have hG_ae := (lintegral_eq_zero_iff' (hgu_m.ennreal_ofReal.lintegral_prod_left')).mp hG0
      have hlhs0 : ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν = 0 := by
        refine le_antisymm ?_ bot_le
        calc _ ≤ ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂ν := lintegral_mono_ae (by
                filter_upwards [hslice, hG_ae] with t ht hgt
                simpa only [hgt, Pi.zero_apply, mul_zero, zero_mul] using ht)
          _ = 0 := lintegral_zero
      change ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν ≤ _
      rw [hlhs0]; exact bot_le
    · change _ ≤ ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν) * M ^ (q / (d : ℝ))
      rw [hM, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' hG0)]
      exact le_top
  · have hpt : ∀ᵐ t ∂ν,
        ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ≤
          (ENNReal.ofReal C * M ^ (q / (d : ℝ))) *
            (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ) := by
      filter_upwards [hslice,
        ae_le_essSup (μ := ν)
          (f := fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ)] with t ht hMt
      have hMt' : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ ≤ M := hMt
      calc ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ
          ≤ ENNReal.ofReal C * (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ) *
              M ^ (q / (d : ℝ)) :=
            ht.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hMt' (by positivity)) _)
        _ = _ := by ring
    change ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν ≤
      ENNReal.ofReal C *
        (∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν) * M ^ (q / (d : ℝ))
    calc ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν
        ≤ ∫⁻ t, (ENNReal.ofReal C * M ^ (q / (d : ℝ))) *
            (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ) ∂ν :=
          lintegral_mono_ae hpt
      _ = (ENNReal.ofReal C * M ^ (q / (d : ℝ))) *
            ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν :=
          lintegral_const_mul'' _ (hgu_m.ennreal_ofReal.lintegral_prod_left')
      _ = _ := by ring

/-- **Real-valued parabolic space-time `W^{1,q}_0 ∩ L^\infty(L^2)` Sobolev embedding**
(DiBenedetto, Ch. I, Prop. 3.1). Under finite space-time gradient `L^q` energy and finite essential
supremum of the spatial `L^2` slice energy on `(t₁, t₂)`, `|u|^{q(1 + 2/d)}` is integrable on
`Ω × (t₁, t₂)` and obeys the parabolic Sobolev inequality with a constant `C > 0` independent of
`Ω`, `t₁`, and `t₂`. -/
theorem exists_parabolic_w1p0_sobolev {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (t₁ t₂ : ℝ) (u : E × ℝ → ℝ) (gu : E × ℝ → E),
      AEStronglyMeasurable u ((μ.restrict Ω).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      IntegrableOn (fun z : E × ℝ ↦ ‖gu z‖ ^ q) ((Ω : Set E) ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) →
      essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ)
        (volume.restrict (Set.Ioo t₁ t₂)) ≠ ∞ →
      (∃ U : ℝ → TauCeti.W1p0 μ Ω (ENNReal.ofReal q), ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
        (fun x ↦ u (x, t)) =ᵐ[μ.restrict Ω] TauCeti.W1p.value (U t).1 ∧
        (fun x ↦ gu (x, t)) =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient (U t).1) →
      let d : ℕ := Module.finrank ℝ E
      IntegrableOn (fun z : E × ℝ ↦ |u z| ^ (q * (1 + 2 / (d : ℝ))))
        ((Ω : Set E) ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) ∧
        ∫ t in Set.Ioo t₁ t₂,
          ∫ x in (Ω : Set E), |u (x, t)| ^ (q * (1 + 2 / (d : ℝ))) ∂μ ∂volume ≤
          C * (∫ t in Set.Ioo t₁ t₂, ∫ x in (Ω : Set E), ‖gu (x, t)‖ ^ q ∂μ ∂volume) *
            (essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ)
              (volume.restrict (Set.Ioo t₁ t₂))).toReal ^ (q / (d : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hlint⟩ := exists_parabolic_w1p0_sobolev_lintegral (μ := μ) hq
  refine ⟨C, hC, fun Ω t₁ t₂ u gu hu_m hgu_int hM_fin hslices ↦ ?_⟩
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  set ν : Measure ℝ := volume.restrict (Set.Ioo t₁ t₂)
  set M : ℝ≥0∞ := essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) ν
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp_pos : 0 < p := by positivity
  have hprod : (μ.prod volume).restrict ((Ω : Set E) ×ˢ Set.Ioo t₁ t₂) =
      (μ.restrict Ω).prod ν := (Measure.prod_restrict (Ω : Set E) (Set.Ioo t₁ t₂)).symm
  have hgu_int' : Integrable (fun z : E × ℝ ↦ ‖gu z‖ ^ q) ((μ.restrict Ω).prod ν) := by
    rwa [IntegrableOn, hprod] at hgu_int
  have hbound : ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν ≤
      ENNReal.ofReal C * (∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν) *
        M ^ (q / (d : ℝ)) :=
    hlint Ω t₁ t₂ u gu hgu_int'.aestronglyMeasurable.aemeasurable hslices
  have hgu_lint_eq :
      ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν =
        ENNReal.ofReal (∫ t, ∫ x in (Ω : Set E), ‖gu (x, t)‖ ^ q ∂μ ∂ν) := by
    rw [← lintegral_prod_symm _ hgu_int'.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hgu_int' (Eventually.of_forall fun _ ↦ by positivity),
      integral_prod_symm _ hgu_int']
  have hrhs_eq :
      ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖gu (x, t)‖ ^ q) ∂μ ∂ν) * M ^ (q / (d : ℝ)) =
        ENNReal.ofReal (C * (∫ t, ∫ x in (Ω : Set E), ‖gu (x, t)‖ ^ q ∂μ ∂ν) *
          M.toReal ^ (q / (d : ℝ))) := by
    have hg_nn : 0 ≤ ∫ t, ∫ x in (Ω : Set E), ‖gu (x, t)‖ ^ q ∂μ ∂ν :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
    have hM_rpow : M ^ (q / (d : ℝ)) = ENNReal.ofReal (M.toReal ^ (q / (d : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hM_fin]
    rw [hgu_lint_eq, hM_rpow, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le hg_nn)]
  rw [hrhs_eq] at hbound
  have hup_sm : AEStronglyMeasurable (fun z : E × ℝ ↦ |u z| ^ p) ((μ.restrict Ω).prod ν) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable hu_m
  have hup_lint_eq : ∫⁻ z, ENNReal.ofReal (|u z| ^ p) ∂((μ.restrict Ω).prod ν) =
      ∫⁻ t, ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ p) ∂μ ∂ν :=
    lintegral_prod_symm _ hup_sm.aemeasurable.ennreal_ofReal
  have hup_int' : Integrable (fun z : E × ℝ ↦ |u z| ^ p) ((μ.restrict Ω).prod ν) := by
    refine ⟨hup_sm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity), hup_lint_eq]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨by rwa [IntegrableOn, hprod], ?_⟩
  rw [← hup_lint_eq, ← ofReal_integral_eq_lintegral_ofReal hup_int'
      (Eventually.of_forall fun _ ↦ by positivity), integral_prod_symm _ hup_int'] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp hbound

/-- **Parabolic space-time `W^{1,q}_0 ∩ L^\infty(L^2)` Sobolev embedding with uniform `L^2` slice
bound.** When the spatial `L^2` slice integral `∫_Ω |u(x, t)|^2 dμ` is bounded a.e. on `(t₁, t₂)`
by a real constant `M ≥ 0`, `|u|^{q(1 + 2/d)}` is integrable on `Ω × (t₁, t₂)` and satisfies the
parabolic Sobolev inequality with factor `M^{q / d}`. -/
theorem exists_parabolic_w1p0_sobolev_of_ae_le {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (t₁ t₂ : ℝ) (u : E × ℝ → ℝ) (gu : E × ℝ → E)
      {M : ℝ}, 0 ≤ M →
      AEStronglyMeasurable u ((μ.restrict Ω).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      IntegrableOn (fun z : E × ℝ ↦ ‖gu z‖ ^ q) ((Ω : Set E) ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
        MemLp (fun x ↦ u (x, t)) 2 (μ.restrict Ω) ∧
          ∫ x in (Ω : Set E), |u (x, t)| ^ 2 ∂μ ≤ M) →
      (∃ U : ℝ → TauCeti.W1p0 μ Ω (ENNReal.ofReal q), ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
        (fun x ↦ u (x, t)) =ᵐ[μ.restrict Ω] TauCeti.W1p.value (U t).1 ∧
        (fun x ↦ gu (x, t)) =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient (U t).1) →
      let d : ℕ := Module.finrank ℝ E
      IntegrableOn (fun z : E × ℝ ↦ |u z| ^ (q * (1 + 2 / (d : ℝ))))
        ((Ω : Set E) ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) ∧
        ∫ t in Set.Ioo t₁ t₂,
          ∫ x in (Ω : Set E), |u (x, t)| ^ (q * (1 + 2 / (d : ℝ))) ∂μ ∂volume ≤
          C * (∫ t in Set.Ioo t₁ t₂, ∫ x in (Ω : Set E), ‖gu (x, t)‖ ^ q ∂μ ∂volume) *
            M ^ (q / (d : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hpar⟩ := exists_parabolic_w1p0_sobolev (μ := μ) hq
  refine ⟨C, hC, fun Ω t₁ t₂ u gu M hM hu_m hgu_int hM_ae hslices ↦ ?_⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioo t₁ t₂)
  have hess_le : essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) ν ≤
      ENNReal.ofReal M := by
    refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
    filter_upwards [hM_ae] with t ⟨ht2, htM⟩
    have hint2 : Integrable (fun x ↦ |u (x, t)| ^ 2) (μ.restrict Ω) := by
      simpa only [sq_abs] using ht2.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal htM
  obtain ⟨hint, hineq⟩ := hpar Ω t₁ t₂ u gu hu_m hgu_int
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hess_le) hslices
  refine ⟨hint, hineq.trans ?_⟩
  have htoReal : (essSup (fun t ↦ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ)
      ν).toReal ≤ M := by
    simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hess_le
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by positivity))
    (mul_nonneg hC.le (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity))

end ParabolicPublic

/-! ### Active positive parabolic non-vacuity witness -/

section Witness

/-- Active positive parabolic space-time witness on `B_1(0) × (0, 1)` in
`EuclideanSpace ℝ (Fin 2)` for every `q > 1`: taking a time-independent smooth bump function
yields strictly positive space-time `L^{2q}`, gradient `L^q`, and `L^2` slice energies satisfying
`exists_parabolic_w1p0_sobolev`. -/
theorem exists_parabolic_w1p0_sobolev_witness {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
        (gu : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < ∫ t in Set.Ioo (0 : ℝ) 1,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            |u (x, t)| ^ (q * (1 + 2 / (2 : ℝ))) ∧
        0 < ∫ t in Set.Ioo (0 : ℝ) 1,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖gu (x, t)‖ ^ q ∧
        0 < (essSup (fun t ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal (|u (x, t)| ^ 2)) (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal ∧
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            |u (x, t)| ^ (q * (1 + 2 / (2 : ℝ))) ≤
          C * (∫ t in Set.Ioo (0 : ℝ) 1,
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖gu (x, t)‖ ^ q) *
            (essSup (fun t ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ENNReal.ofReal (|u (x, t)| ^ 2))
              (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal ^ (q / (2 : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hpar⟩ :=
    exists_parabolic_w1p0_sobolev (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) hq
  obtain ⟨-, -, u₀, hp_pos, hg_pos, h2_pos, -⟩ :=
    exists_w1p0_gagliardoNirenberg_ball_euclideanSpace_two hq
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let v₀ := TauCeti.W1p.value (u₀ : TauCeti.W1p volume Ω (ENNReal.ofReal q))
  let g₀ := TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω (ENNReal.ofReal q))
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ v₀ z.1
  let gu : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ g₀ z.1
  have hu_m : AEStronglyMeasurable u
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    (Lp.aestronglyMeasurable v₀).comp_fst
  have hg0_int : Integrable (fun x ↦ ‖g₀ x‖ ^ q) (volume.restrict Ω) := by
    have hq0 : 0 < q := by linarith
    have hsm : AEStronglyMeasurable (fun x ↦ ‖g₀ x‖ ^ q) (volume.restrict Ω) :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g₀)
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
    have hlint : ∫⁻ x, ENNReal.ofReal (‖g₀ x‖ ^ q) ∂(volume.restrict Ω) =
        eLpNorm (g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (ENNReal.ofReal q) (volume.restrict Ω) ^ q := by
      have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable g₀), ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hlint]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (Lp.memLp g₀).eLpNorm_ne_top
  have hgu_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖gu z‖ ^ q)
      ((Ω : Set _) ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have ht_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      integrableOn_const (by simp)
    simpa only [gu, mul_one] using hg0_int.mul_prod ht_int
  have hv2_int : Integrable (fun x ↦ |v₀ x| ^ 2) (volume.restrict (Metric.ball 0 1)) := by
    by_contra hnot
    have hzero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v₀ x| ^ 2 = 0 :=
      integral_undef hnot
    linarith
  have hIoo_ne : volume.restrict (Set.Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0; simp [Real.volume_Ioo] at this
  have hess_eq :
      essSup (fun t ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal (|u (x, t)| ^ 2)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ENNReal.ofReal (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v₀ x| ^ 2) := by
    have hconst : (fun t ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal (|u (x, t)| ^ 2)) =
        fun _ ↦ ENNReal.ofReal
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v₀ x| ^ 2) := by
      ext t
      exact (ofReal_integral_eq_lintegral_ofReal hv2_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [hconst, essSup_const _ hIoo_ne]
  have hΩ_coe : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := rfl
  have hbound := (hpar Ω 0 1 u gu hu_m hgu_int (hess_eq ▸ ENNReal.ofReal_ne_top)
    ⟨fun _ ↦ u₀, Eventually.of_forall fun _ ↦ ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩⟩).2
  rw [finrank_euclideanSpace_fin, hΩ_coe] at hbound
  refine ⟨C, hC, u, gu, ?_, ?_, ?_, by simpa only [Nat.cast_ofNat] using hbound⟩
  · simpa only [u, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, one_mul, Nat.cast_ofNat] using hp_pos
  · simpa only [gu, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, one_mul] using hg_pos
  · rw [hess_eq, ENNReal.toReal_ofReal h2_pos.le]; exact h2_pos

end Witness

end MeasureTheory
end
