module

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import PaperLib.Analysis.PDE.NeumannSemigroup.WeakFormLq
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Analysis.PDE.NeumannSemigroup.BoundaryReflection
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.PDE.Caccioppoli.Truncation
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Continuity and Dense Range for the Neumann Laplacian Semigroup

Proves global continuity up to the boundary (via De Giorgi--Nash--Moser interior regularity and
Lipschitz boundary flattening/reflection) and dense range in $C(\overline{\Omega}, \mathbb{R})$
for the Neumann Laplacian $L^q$-resolvent and generator domain on nonempty bounded Lipschitz
domains $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) whenever $1 < q < \infty$ satisfies $d < 2q$.

## Main declarations

* `TauCeti.PDE.neumannResolventToContinuous` (`_ae`, `_ae_w1p`, `_nonneg`, `_injective`,
  `eq_neumannResolventToContinuous_of_ae`): continuous, positive, injective linear operator
  $L^q(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ for $R_q(\lambda)$.
* `TauCeti.PDE.neumannDomainToContinuous` (`_apply`, `_ae`, `_nonneg_iff`, `_injective`,
  `range_neumannResolventToContinuous_eq_range_neumannDomainToContinuous`): continuous, injective,
  bipositive embedding $\mathrm{graph}(\Delta_{N,q}) \to C(\overline{\Omega}, \mathbb{R})$.
* `TauCeti.PDE.closureContinuousToLp`, `TauCeti.PDE.closureContinuousToLp_ae`: canonical
  inclusion $C(\overline{\Omega}, \mathbb{R}) \to L^p(\Omega)$ on bounded open sets.
* `TauCeti.PDE.tendsto_smul_neumannResolventToContinuous`,
  `TauCeti.PDE.denseRange_neumannResolventToContinuous`,
  `TauCeti.PDE.denseRange_neumannDomainToContinuous`: uniform approximation
  $\lambda J_\lambda(g|_\Omega) \to g$ and density in $C(\overline{\Omega}, \mathbb{R})$.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter Matrix _root_.MeasureTheory Metric Module Set TopologicalSpace
open TauCeti.MeasureTheory TauCeti.Semigroups
open PaperLib.Analysis.PDE.NeumannSemigroup
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Elementary Continuity and Density Helpers on $\overline{\Omega}$ -/

section PatchingHelpers

variable {ι : Type*} [Fintype ι]

private theorem eqOn_inter_closure_of_ae_eq {Ω : Opens (EuclideanSpace ℝ ι)}
    {W : Set (EuclideanSpace ℝ ι)} (hW : IsOpen W) {g₁ g₂ : EuclideanSpace ℝ ι → ℝ}
    (hg₁ : ContinuousOn g₁ W) (hg₂ : ContinuousOn g₂ W)
    (hae : ∀ᵐ x ∂volume.restrict (W ∩ (Ω : Set _)), g₁ x = g₂ x) :
    EqOn g₁ g₂ (W ∩ closure (Ω : Set (EuclideanSpace ℝ ι))) := by
  have hopen : EqOn g₁ g₂ (W ∩ (Ω : Set (EuclideanSpace ℝ ι))) := fun x hx ↦ by
    by_contra hne
    have hV : IsOpen ((W ∩ (Ω : Set _)) ∩ {y | g₁ y ≠ g₂ y}) := by
      simpa only [Set.preimage, Set.mem_ofPred_eq, Pi.sub_apply, sub_ne_zero] using
        ((hg₁.mono inter_subset_left).sub (hg₂.mono inter_subset_left)).isOpen_inter_preimage
          (hW.inter Ω.isOpen) (isOpen_ne (x := (0 : ℝ)))
    rw [ae_iff, Measure.restrict_apply' (hW.inter Ω.isOpen).measurableSet] at hae
    exact (hV.measure_pos volume ⟨x, hx, hne⟩).ne' (by simpa only [Set.inter_comm] using hae)
  intro x ⟨hxW, hxcl⟩
  have : (𝓝[W ∩ (Ω : Set (EuclideanSpace ℝ ι))] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp <| _root_.mem_closure_iff.mpr fun o ho hxo ↦ by
      obtain ⟨y, ⟨hyo, hyW⟩, hyΩ⟩ :=
        _root_.mem_closure_iff.mp hxcl (o ∩ W) (ho.inter hW) ⟨hxo, hxW⟩
      exact ⟨y, hyo, hyW, hyΩ⟩
  exact tendsto_nhds_unique
    ((hg₁.continuousAt (hW.mem_nhds hxW)).tendsto.mono_left nhdsWithin_le_nhds)
    (((hg₂.continuousAt (hW.mem_nhds hxW)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((eventually_nhdsWithin_of_forall hopen).mono fun _ h ↦ h.symm))

private theorem abs_le_of_ae_abs_le_on_open {W : Set (EuclideanSpace ℝ ι)} (hW : IsOpen W)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContinuousOn g W) {M : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict W, |g x| ≤ M) : ∀ x ∈ W, |g x| ≤ M := fun x hx ↦
  (le_max_left |g x| M).trans_eq <| eqOn_inter_closure_of_ae_eq (Ω := ⟨W, hW⟩) hW
    (hg.abs.sup continuousOn_const) continuousOn_const
    (by simpa only [Opens.coe_mk, inter_self] using hae.mono fun _ h ↦ max_eq_right h)
    ⟨hx, subset_closure hx⟩

private theorem continuousMap_le_on_open_of_ae_le {Ω : Opens (EuclideanSpace ℝ ι)}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {M : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict (U ∩ (Ω : Set (EuclideanSpace ℝ ι))),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), g ⟨x, hx⟩ ≤ M)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) (hxU : x.1 ∈ U) : g x ≤ M := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp (isOpen_lt continuous_const g.continuous)
  have hxW : x.1 ∈ W := show x ∈ Subtype.val ⁻¹' W by rw [hWeq]; exact hlt
  obtain ⟨y, ⟨hyW, hyU⟩, hyΩ⟩ :=
    _root_.mem_closure_iff.mp x.2 (W ∩ U) (hWopen.inter hU) ⟨hxW, hxU⟩
  have hV_sub : (W ∩ U) ∩ (Ω : Set (EuclideanSpace ℝ ι)) ⊆
      (U ∩ (Ω : Set _)) ∩ {z | ¬ ∀ hz : z ∈ closure (Ω : Set _), g ⟨z, hz⟩ ≤ M} := by
    rintro z ⟨⟨hzW, hzU⟩, hzΩ⟩
    refine ⟨⟨hzU, hzΩ⟩, fun hle ↦ (hle (subset_closure hzΩ)).not_gt ?_⟩
    have : (⟨z, subset_closure hzΩ⟩ : closure (Ω : Set _)) ∈ Subtype.val ⁻¹' W := hzW
    rwa [hWeq] at this
  rw [ae_iff, Measure.restrict_apply' (hU.inter Ω.isOpen).measurableSet] at hae
  exact (((hWopen.inter hU).inter Ω.isOpen).measure_pos volume ⟨y, ⟨hyW, hyU⟩, hyΩ⟩).ne'
    (measure_mono_null hV_sub (by simpa only [Set.inter_comm] using hae))

private theorem continuousMap_ge_of_ae_ge {Ω : Opens (EuclideanSpace ℝ ι)}
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {M : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), M ≤ g ⟨x, hx⟩) :
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), M ≤ g x := fun x ↦ by
  have hneg : ∀ᵐ y ∂volume.restrict (univ ∩ (Ω : Set (EuclideanSpace ℝ ι))),
      ∀ hy : y ∈ closure (Ω : Set _), (-g) ⟨y, hy⟩ ≤ -M := by
    rw [univ_inter]; exact hae.mono fun _ hy hcl ↦ by simpa [ContinuousMap.neg_apply] using hy hcl
  simpa only [ContinuousMap.neg_apply, neg_le_neg_iff] using
    continuousMap_le_on_open_of_ae_le isOpen_univ (-g) hneg x trivial

private theorem continuousMap_eq_of_ae_eq {Ω : Opens (EuclideanSpace ℝ ι)}
    {g₁ g₂ : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set _), g₁ ⟨x, hx⟩ = g₂ ⟨x, hx⟩) : g₁ = g₂ := by
  ext x
  have h1 := continuousMap_ge_of_ae_ge (g₂ - g₁) (M := 0) (hae.mono fun _ hy h ↦ by simp [hy h]) x
  have h2 := continuousMap_ge_of_ae_ge (g₁ - g₂) (M := 0) (hae.mono fun _ hy h ↦ by simp [hy h]) x
  simp only [ContinuousMap.sub_apply] at h1 h2; linarith

end PatchingHelpers

/-! ### Section 2: Shared Boundary Chart & Local Regularity Helpers -/

section ChartHelpers

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Flattening homeomorphism `ψ = L_e⁻¹ ∘ Φ ∘ e` of a `BoundaryReflectionChart`. -/
private def chartFlatHomeo [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀) :
    EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
  C.e.toHomeomorph.trans ((graphFlattening C.γ C.hc.lipschitzWith.continuous).trans
    C.e.linearIsometryEquiv.symm.toHomeomorph)

private theorem chartFlatHomeo_x0 [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀) :
    chartFlatHomeo C x₀ = 0 := by
  simp only [chartFlatHomeo, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph, C.ex₀,
    LinearIsometryEquiv.coe_toHomeomorph]
  rw [show graphFlattening C.γ C.hc.lipschitzWith.continuous 0 = 0 from
    (WithLp.ext_iff 2).mpr (by simp [C.hc.apply_zero]), map_zero]

private theorem qmp_chartFlatHomeo_restrict [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀)
    {S T : Set (EuclideanSpace ℝ ι)} (hTm : MeasurableSet T)
    (hST : S ⊆ chartFlatHomeo C ⁻¹' T) :
    QuasiMeasurePreserving (chartFlatHomeo C) (volume.restrict S) (volume.restrict T) :=
  ((C.e.linearIsometryEquiv.symm.toAffineIsometryEquiv.measurePreserving.comp
    ((measurePreserving_graphFlattening C.γ C.hc.lipschitzWith.continuous).comp
      C.e.measurePreserving)).restrict_preimage hTm).quasiMeasurePreserving.mono
    (Measure.restrict_mono hST le_rfl).absolutelyContinuous Measure.AbsolutelyContinuous.rfl

private theorem chartFlatHomeo_fst_pos [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀) {r : ℝ}
    (hr : r ≤ 2 * C.ρ) {x : EuclideanSpace ℝ ι}
    (hxU : chartFlatHomeo C x ∈ ball (0 : EuclideanSpace ℝ ι) r)
    (hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ ι))) :
    0 < (C.e.linearIsometryEquiv (chartFlatHomeo C x)).fst := by
  set Φ := graphFlattening C.γ C.hc.lipschitzWith.continuous
  have hLeψ : C.e.linearIsometryEquiv (chartFlatHomeo C x) = Φ (C.e x) := by
    simp [chartFlatHomeo, Φ]
  have hcb : Φ (C.e x) ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * C.ρ) := by
    rw [← hLeψ, mem_closedBall_zero_iff, C.e.linearIsometryEquiv.norm_map]
    exact (mem_ball_zero_iff.mp hxU).le.trans hr
  have hcyl : C.e x ∈ normalCylinder C.h C.r := by
    have h := C.closedBall_subset_cyl (Φ (C.e x)) hcb; rwa [Φ.symm_apply_apply] at h
  rw [hLeψ]; have hgt : C.γ (C.e x).snd < (C.e x).fst := (C.hc.mem_iff hcyl).mp hxΩ
  simp only [Φ, graphFlattening_apply, WithLp.toLp_fst]; linarith

private theorem value_extW_comp_chartFlatHomeo_ae [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    (C : BoundaryReflectionChart Ω E x₀) {r : ℝ} (hr : r ≤ 2 * C.ρ) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict ((chartFlatHomeo C ⁻¹' ball 0 r) ∩ (Ω : Set _)),
      W1p.value (C.extW u) (chartFlatHomeo C x) = W1p.value u x := by
  have hmp := qmp_chartFlatHomeo_restrict C (S := (chartFlatHomeo C ⁻¹' ball 0 r) ∩ (Ω : Set _))
    C.B.isOpen.measurableSet
    (fun _ ⟨hxU, _⟩ ↦ by rw [mem_preimage, C.B_eq]; exact ball_subset_ball hr hxU)
  filter_upwards [hmp.ae (C.value_extW_ae u), ae_restrict_mem
    ((isOpen_ball.preimage (chartFlatHomeo C).continuous).measurableSet.inter
      Ω.isOpen.measurableSet)] with x hx ⟨hxU, hxΩ⟩
  have hLeψ : C.e.linearIsometryEquiv (chartFlatHomeo C x) =
      graphFlattening C.γ C.hc.lipschitzWith.continuous (C.e x) := by simp [chartFlatHomeo]
  dsimp only at hx
  rwa [ite_eq_left_iff.mpr (fun h ↦ (h (chartFlatHomeo_fst_pos C hr hxU hxΩ)).elim), hLeψ,
    Homeomorph.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at hx

end ChartHelpers

section LocalRegularity

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_mul_w1p0_of_memLp {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ ι)) ≠ ∞)
    {q : ℝ≥0} (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : MemLp g q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) (v : W1p0 volume Ω 2) :
    Integrable (fun x ↦ g x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  let q' : ℝ≥0∞ := (1 - ((q : ℝ≥0∞)⁻¹))⁻¹
  have hqinv : (q : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by exact_mod_cast hq1)
  have : (q : ℝ≥0∞).HolderConjugate q' :=
    ⟨by rw [show q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ from inv_inv _, add_tsub_cancel_of_le hqinv.le, inv_one]⟩
  have hq'_ne_top : q' ≠ ∞ := by
    simp only [q', ne_eq, ENNReal.inv_eq_top]; exact (tsub_pos_of_lt hqinv).ne'
  refine hg.integrable_mul (q := q') ?_
  by_cases h2q' : (2 : ℝ≥0∞) ≤ q'
  · let q'nn := q'.toNNReal; have hq'coe : (q'nn : ℝ≥0∞) = q' := ENNReal.coe_toNNReal hq'_ne_top
    have hgap : (2 : ℝ)⁻¹ - (q'nn : ℝ)⁻¹ < (finrank ℝ (EuclideanSpace ℝ ι) : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace, show (q'nn : ℝ)⁻¹ = 1 - (q : ℝ)⁻¹ by
        change q'.toReal⁻¹ = _
        rw [← ENNReal.toReal_inv, show q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ from inv_inv _,
          ENNReal.toReal_sub_of_le hqinv.le ENNReal.one_ne_top]; simp [ENNReal.toReal_inv]]
      have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq1
      have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hinv : (q : ℝ)⁻¹ < 2 / (Fintype.card ι : ℝ) := by
        rw [inv_lt_comm₀ hq0 (by positivity), inv_div]; linarith
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := ι))) with hd1 | hd2
      · rw [← hd1]; simp only [Nat.cast_one, inv_one]
        linarith [inv_lt_one_of_one_lt₀ (show (1 : ℝ) < q by exact_mod_cast hq1)]
      · have hle : (Fintype.card ι : ℝ)⁻¹ ≤ 2⁻¹ :=
          (inv_le_inv₀ hd0 two_pos).mpr (by exact_mod_cast hd2)
        have : 2 / (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ)⁻¹ + (Fintype.card ι : ℝ)⁻¹ := by ring
        linarith
    have he := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
      (mu := volume) (Omega := Ω) (p := 2) (q := q'nn) ENNReal.ofNat_ne_top hΩfin
      (hq'coe.symm ▸ h2q') (δ := 2⁻¹ - (q'nn : ℝ)⁻¹) (by rw [ENNReal.toReal_ofNat]) hgap v.2
    rw [← hq'coe, memLp_iff]
    refine he.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by
        have h2le : (2 : ℝ) ≤ q'nn := by
          change (2 : ℝ) ≤ q'.toReal; simpa using ENNReal.toReal_mono hq'_ne_top h2q'
        linarith [(inv_le_inv₀ (by positivity) two_pos).mpr h2le]) hΩfin)) eNorm_lt_top)
  · have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      isFiniteMeasure_restrict.mpr hΩfin
    exact (Lp.memLp (W1p.value (v : W1p volume Ω 2))).mono_exponent (not_le.mp h2q').le

omit [Nonempty ι] in
private theorem sqrt_setIntegral_sq_value_le_norm {Ω : Opens (EuclideanSpace ℝ ι)}
    {s : Set (EuclideanSpace ℝ ι)} (hs : s ⊆ (Ω : Set (EuclideanSpace ℝ ι)))
    (u : W1p volume Ω 2) : √(∫ x in s, W1p.value u x ^ 2) ≤ ‖u‖ := by
  have h1 := setIntegral_mono_set (Lp.memLp (W1p.value u)).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hs)
  have h2 : ∫ x in (Ω : Set _), W1p.value u x ^ 2 = ‖W1p.value u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
    exact integral_congr_ae (.of_forall fun _ ↦ sq _)
  exact ((Real.sqrt_le_sqrt h1).trans_eq (by rw [h2, Real.sqrt_sq (norm_nonneg _)])).trans
    (W1p.norm_value_le u)

private theorem mul_add_div_le {D a b c x x' y y' : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x ≤ x') (hy : y ≤ y') :
    D * (a * x + b * y / c) ≤ D * (a * x' + b * y' / c) := by gcongr

/-- Shared De Giorgi--Nash--Moser local continuity and uniform `L^∞` estimate on `B(z₀, R)`. -/
private theorem exists_dgnm_ball_rep [DecidableEq ι] {lamE LamE : ℝ} (hEpos : 0 < lamE)
    {q : ℝ≥0} (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {U : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p volume U 2} {z₀ : EuclideanSpace ℝ ι} {R : ℝ},
      0 < R → ball z₀ (2 * R) ⊆ (U : Set (EuclideanSpace ℝ ι)) →
      UniformlyEllipticOn (U : Set (EuclideanSpace ℝ ι)) a lamE LamE →
      AEStronglyMeasurable a (volume.restrict (U : Set (EuclideanSpace ℝ ι))) →
      MemLp f q (volume.restrict (U : Set (EuclideanSpace ℝ ι))) →
      (∀ v : W1p0 volume U 2, energyFormH1 a 0 0 u (v : W1p volume U 2) =
        ∫ x in (U : Set (EuclideanSpace ℝ ι)), f x * W1p.value (v : W1p volume U 2) x) →
      ContinuousOn (preciseRepresentative volume (W1p.value u)) (ball z₀ R) ∧
      ∀ x ∈ ball z₀ R, |preciseRepresentative volume (W1p.value u) x| ≤
        D * ((2 * R) ^ (-(Fintype.card ι : ℝ) / 2) * ‖u‖ +
          (2 * R) ^ (2 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm f q (volume.restrict (U : Set (EuclideanSpace ℝ ι)))).toReal / lamE) := by
  obtain ⟨α, _, hα, _, _, hhol⟩ := exists_holderOnWith_preciseRepresentative_of_memLp
    (mu := volume) (lam := lamE) (Lam := LamE) hq1 hdq
  obtain ⟨D, hD, hloc⟩ := exists_ae_abs_value_le_mul_add_of_memLp
    (mu := volume) (lam := lamE) (Lam := LamE) hq1 hdq
  refine ⟨D, hD, fun {U a f u z₀ R} hR hB2 hell ha hf hpde ↦ ?_⟩
  have hK : cthickening (R / 2) (closedBall z₀ R) ⊆ (U : Set _) := by
    rw [cthickening_closedBall (by positivity) hR.le]
    exact (closedBall_subset_ball (by linarith)).trans hB2
  have hcont := ((hhol hell ha hf hpde (by positivity) hK).continuousOn hα).mono
    ball_subset_closedBall
  have hloc_u := hloc hell ha (hf.mono_measure (Measure.restrict_mono hB2 le_rfl))
    hpde (by positivity) hB2
  rw [show (2 * R) / 2 = R by ring] at hloc_u
  refine ⟨hcont, abs_le_of_ae_abs_le_on_open isOpen_ball hcont ?_⟩
  filter_upwards [hloc_u, ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (by linarith)).trans hB2) (W1p.ae_eq_preciseRepresentative u)] with _ hx hrep
  rw [← hrep]
  exact hx.trans (mul_add_div_le hD.le (by positivity) (by positivity) hEpos.le
    (sqrt_setIntegral_sq_value_le_norm hB2 u)
    (ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hB2 le_rfl))))

omit [Nonempty ι] in
private theorem subcritical_of_lt_two_mul {q : ℝ≥0} (hq1 : 1 < q)
    (hdq : (Fintype.card ι : ℝ) < 2 * q) :
    (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q := by
  have : (1 : ℝ) < q := by exact_mod_cast hq1
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

section ResolventLocal

variable {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
  (hdq : (Fintype.card ι : ℝ) < 2 * q)

private theorem memLp_and_eLpNorm_value_neumannResolventLpToW1p {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    let u := neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
    MemLp (W1p.value u) (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) ∧
    (eLpNorm (W1p.value u) (q : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal ≤ (1 / lam) * ‖f‖ := by
  intro u; let S := neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top
  have hae := value_neumannResolventLpToW1p_ae
    hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
  refine ⟨(Lp.memLp (S.resolvent lam hlam f)).ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae, ← Lp.norm_def]
  exact ((S.resolvent lam hlam).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (S.resolvent_norm_le lam hlam) (norm_nonneg f))

private theorem memLp_and_eLpNorm_interior_forcing {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    let u := neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
    MemLp (fun x ↦ f x - lam * W1p.value u x) (q : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) ∧
    (eLpNorm (fun x ↦ f x - lam * W1p.value u x) (q : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal ≤ 2 * ‖f‖ := by
  intro u
  obtain ⟨huq, huq_le⟩ :=
    memLp_and_eLpNorm_value_neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam f
  refine ⟨(Lp.memLp f).sub (huq.const_mul lam), ?_⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  have hsmul : eLpNorm (fun x ↦ lam * W1p.value u x) (q : ℝ≥0∞) μ =
      ENNReal.ofReal |lam| * eLpNorm (W1p.value u) (q : ℝ≥0∞) μ := by
    simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs] using
      eLpNorm_const_smul lam (W1p.value u) (q : ℝ≥0∞) μ
  have hfin2 : ENNReal.ofReal |lam| * eLpNorm (W1p.value u) (q : ℝ≥0∞) μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top huq.eLpNorm_ne_top
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(Lp.memLp f).eLpNorm_ne_top, hfin2⟩)
    (hsmul ▸ eLpNorm_sub_le (f := (f : EuclideanSpace ℝ ι → ℝ))
      (g := fun x ↦ lam * W1p.value u x) (p := (q : ℝ≥0∞)) (μ := μ) Fact.out)
  rw [ENNReal.toReal_add (Lp.memLp f).eLpNorm_ne_top hfin2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg lam), abs_of_pos hlam, ← Lp.norm_def] at h1
  exact h1.trans <| (add_le_add le_rfl (mul_le_mul_of_nonneg_left huq_le hlam.le)).trans_eq
    (by field_simp; ring)

private theorem interior_weak_pde_neumannResolvent [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (v : W1p0 volume Ω 2) :
    let u := neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 u (v : W1p volume Ω 2) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (f x - lam * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x := by
  intro u
  have hweak := neumannForm_neumannResolventLpToW1p
    hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f (v : W1p volume Ω 2)
  rw [neumannForm_apply, W1p.inner_value_eq_setIntegral] at hweak
  rw [energyFormH1_one_zero_zero_eq_inner]
  have hint_uv : Integrable (fun x ↦ lam * (W1p.value u x * W1p.value (v : W1p volume Ω 2) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    ((Lp.memLp (W1p.value u)).integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume Ω 2)))).const_mul lam
  have hsub : ∫ x in (Ω : Set _),
      (f x - lam * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x =
      (∫ x in (Ω : Set _), f x * W1p.value (v : W1p volume Ω 2) x) -
      lam * ∫ x in (Ω : Set _), W1p.value u x * W1p.value (v : W1p volume Ω 2) x := by
    rw [← integral_const_mul, ← integral_sub
      (integrable_mul_w1p0_of_memLp hbd.measure_lt_top.ne hq1 hdq (Lp.memLp f) v) hint_uv]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  linarith

private theorem exists_local_rep_interior {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ (U : Set (EuclideanSpace ℝ ι)) (M : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 ≤ M ∧
      ∀ f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))),
        ∃ g : EuclideanSpace ℝ ι → ℝ, ContinuousOn g U ∧
          (∀ x ∈ U, |g x| ≤ M * ‖f‖) ∧
          ∀ᵐ x ∂volume.restrict (U ∩ (Ω : Set (EuclideanSpace ℝ ι))),
            g x = W1p.value (neumannResolventLpToW1p hne hbd hlip hq1
              (subcritical_of_lt_two_mul hq1 hdq) hlam f) x := by
  classical
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  set R := r / 2; have hRpos : 0 < R := half_pos hrpos
  have hB2R : ball x₀ (2 * R) ⊆ (Ω : Set _) := (show 2 * R = r by ring) ▸ hrsub
  obtain ⟨D, hD, hdgnm⟩ :=
    exists_dgnm_ball_rep (ι := ι) (lamE := 1) (LamE := 1) one_pos hq1 hdq
  set N_R := ‖neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam‖
  set M := D * ((2 * R) ^ (-(Fintype.card ι : ℝ) / 2) * N_R +
    (2 * R) ^ (2 - (Fintype.card ι : ℝ) / q) * 2 / 1)
  refine ⟨ball x₀ R, M, isOpen_ball, mem_ball_self hRpos, by positivity, fun f ↦ ?_⟩
  let u := neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
  obtain ⟨hf_mem, hf_le⟩ := memLp_and_eLpNorm_interior_forcing hne hbd hlip hq1 hdq hlam f
  obtain ⟨hcont, hbd_g⟩ := hdgnm hRpos hB2R (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const hf_mem
    (interior_weak_pde_neumannResolvent hne hbd hlip hq1 hdq hlam f)
  exact ⟨preciseRepresentative volume (W1p.value u), hcont, fun x hx ↦ (hbd_g x hx).trans <|
    (mul_add_div_le hD.le (by positivity) (by positivity) zero_le_one
      ((neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq)
        hlam).le_opNorm f) hf_le).trans_eq (by simp only [M]; ring),
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (W1p.ae_eq_preciseRepresentative u)).mono fun _ h ↦ h.symm⟩

private theorem exists_local_rep_frontier {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ (U : Set (EuclideanSpace ℝ ι)) (M : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 ≤ M ∧
      ∀ f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))),
        ∃ g : EuclideanSpace ℝ ι → ℝ, ContinuousOn g U ∧
          (∀ x ∈ U, |g x| ≤ M * ‖f‖) ∧
          ∀ᵐ x ∂volume.restrict (U ∩ (Ω : Set (EuclideanSpace ℝ ι))),
            g x = W1p.value (neumannResolventLpToW1p hne hbd hlip hq1
              (subcritical_of_lt_two_mul hq1 hdq) hlam f) x := by
  classical
  obtain ⟨C⟩ := exists_boundaryReflectionChart hlip hx₀
  let ψ := chartFlatHomeo C
  set U : Set (EuclideanSpace ℝ ι) := ψ ⁻¹' ball (0 : EuclideanSpace ℝ ι) C.ρ
  have hρpos : 0 < C.ρ := C.ρ_pos; have hEpos : 0 < C.ellipLower := C.elliptic.pos
  obtain ⟨D, hD, hdgnm⟩ := exists_dgnm_ball_rep (ι := ι) (LamE := C.ellipUpper) hEpos hq1 hdq
  set N_ext := ‖C.extW‖ *
    ‖neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam‖
  set M := D * ((2 * C.ρ) ^ (-(Fintype.card ι : ℝ) / 2) * N_ext +
    (2 * C.ρ) ^ (2 - (Fintype.card ι : ℝ) / q) * 4 / C.ellipLower)
  refine ⟨U, M, isOpen_ball.preimage ψ.continuous,
    by simpa [U, ψ, chartFlatHomeo_x0 C] using
      mem_ball_self (x := (0 : EuclideanSpace ℝ ι)) hρpos, by positivity, fun f ↦ ?_⟩
  let u := neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f
  obtain ⟨huq, huq_le⟩ :=
    memLp_and_eLpNorm_value_neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam f
  obtain ⟨hf_mem, hf_norm, hpde⟩ := C.weak_pde u f lam q hq1 hdq (Lp.memLp f) huq
    (neumannForm_neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam f)
  have hftilde_le : _ ≤ 4 * ‖f‖ :=
    hf_norm.trans <| (by rw [← Lp.norm_def, abs_of_pos hlam]; gcongr :
      2 * ((eLpNorm f (q : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal +
        |lam| * (eLpNorm (W1p.value u) (q : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal) ≤
      2 * (‖f‖ + lam * ((1 / lam) * ‖f‖))).trans_eq (by field_simp; ring)
  obtain ⟨hcont_ball, hbd_ball⟩ := hdgnm hρpos (by rw [C.B_eq]) C.elliptic C.a_meas hf_mem hpde
  have hu_ext_le : ‖C.extW u‖ ≤ N_ext * ‖f‖ := (C.extW.le_opNorm u).trans <|
    (mul_le_mul_of_nonneg_left ((neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam).le_opNorm f) (norm_nonneg _)).trans_eq (by ring)
  have hmp_res := qmp_chartFlatHomeo_restrict C (S := U ∩ (Ω : Set _)) C.B.isOpen.measurableSet
    (fun _ ⟨hxU, _⟩ ↦ by rw [mem_preimage, C.B_eq]; exact ball_subset_ball (by linarith) hxU)
  exact ⟨preciseRepresentative volume (W1p.value (C.extW u)) ∘ ψ,
    hcont_ball.comp ψ.continuous.continuousOn (fun _ hx ↦ hx),
    fun x hx ↦ (hbd_ball (ψ x) hx).trans <|
      (mul_add_div_le hD.le (by positivity) (by positivity) hEpos.le hu_ext_le
        hftilde_le).trans_eq (by simp only [M]; ring), by
      filter_upwards [hmp_res.ae (W1p.ae_eq_preciseRepresentative (C.extW u)),
        value_extW_comp_chartFlatHomeo_ae C (by linarith) u] with _ h1 h2
      exact h1.symm.trans h2⟩

private theorem exists_continuous_rep_neumannResolvent {lam : ℝ} (hlam : 0 < lam) :
    ∃ (M : ℝ), 0 ≤ M ∧
      ∀ f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))),
        ∃ g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ),
          (∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), |g x| ≤ M * ‖f‖) ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
            ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
              g ⟨x, hx⟩ = W1p.value (neumannResolventLpToW1p hne hbd hlip hq1
                (subcritical_of_lt_two_mul hq1 hdq) hlam f) x := by
  have hloc (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    (show x.1 ∈ (Ω : Set (EuclideanSpace ℝ ι)) ∪ frontier (Ω : Set _) from
      closure_eq_self_union_frontier (s := (Ω : Set (EuclideanSpace ℝ ι))) ▸ x.2).elim
      (exists_local_rep_interior hne hbd hlip hq1 hdq hlam)
      (exists_local_rep_frontier hne hbd hlip hq1 hdq hlam)
  let U := fun x ↦ Classical.choose (hloc x)
  let Mloc := fun x ↦ Classical.choose (Classical.choose_spec (hloc x))
  have hspec := fun x ↦ Classical.choose_spec (Classical.choose_spec (hloc x))
  obtain ⟨s, hs⟩ :=
    (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure).elim_finite_subcover U
      (fun x ↦ (hspec x).1) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, (hspec ⟨y, hy⟩).2.1⟩)
  refine ⟨∑ i ∈ s, Mloc i, Finset.sum_nonneg fun i _ ↦ (hspec i).2.2.1, fun f ↦ ?_⟩
  let gloc := fun i ↦ Classical.choose ((hspec i).2.2.2 f)
  have hgloc := fun i ↦ Classical.choose_spec ((hspec i).2.2.2 f)
  have hmem_s (x : closure (Ω : Set _)) : ∃ i ∈ s, x.1 ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using hs x.2
  let idx := fun x ↦ Classical.choose (hmem_s x)
  have hidx_U := fun x ↦ (Classical.choose_spec (hmem_s x)).2
  let gfun : closure (Ω : Set (EuclideanSpace ℝ ι)) → ℝ := fun x ↦ gloc (idx x) x.1
  have hgfun_eq (i) (x : closure (Ω : Set _)) (hxi : x.1 ∈ U i) : gfun x = gloc i x.1 :=
    eqOn_inter_closure_of_ae_eq ((hspec (idx x)).1.inter (hspec i).1)
      ((hgloc (idx x)).1.mono inter_subset_left) ((hgloc i).1.mono inter_subset_right) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Set.inter_subset_inter_left _ (inter_subset_left (s := U (idx x)) (t := U i)))
            (hgloc (idx x)).2.2,
          ae_restrict_of_ae_restrict_of_subset
            (Set.inter_subset_inter_left _ (inter_subset_right (s := U (idx x)) (t := U i)))
            (hgloc i).2.2] with _ h1 h2
        exact h1.trans h2.symm) ⟨⟨hidx_U x, hxi⟩, x.2⟩
  refine ⟨⟨gfun, continuous_iff_continuousAt.mpr fun x ↦
    (((hgloc (idx x)).1.continuousAt ((hspec (idx x)).1.mem_nhds (hidx_U x))).comp
      continuous_subtype_val.continuousAt).congr <| Filter.Eventually.mono
        (((hspec (idx x)).1.preimage continuous_subtype_val).mem_nhds (hidx_U x))
        fun y hy ↦ (hgfun_eq (idx x) y hy).symm⟩,
    fun x ↦ ((hgloc (idx x)).2.1 x.1 (hidx_U x)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ (hspec j).2.2.1) (Classical.choose_spec (hmem_s x)).1)
      (norm_nonneg f)), ?_⟩
  refine ae_restrict_of_ae_restrict_of_subset (t := ⋃ i ∈ (s : Set _), U i ∩ (Ω : Set _))
    (fun x hx ↦ by obtain ⟨i, his, hxi⟩ := hmem_s ⟨x, subset_closure hx⟩
                   exact mem_biUnion (Finset.mem_coe.mpr his) ⟨hxi, hx⟩) ?_
  rw [ae_restrict_biUnion_iff _ s.countable_toSet]; intro i _
  filter_upwards [(hgloc i).2.2,
    ae_restrict_mem ((hspec i).1.inter Ω.isOpen).measurableSet] with x hx ⟨hxi, _⟩ hcl
  exact (hgfun_eq i ⟨x, hcl⟩ hxi).trans hx

end ResolventLocal

/-! ### Section 3: Continuous Resolvent and Generator-Graph Embeddings -/

/-- **Continuous Neumann resolvent into $C(\overline{\Omega}, \mathbb{R})$**: assigns to each
$f \in L^q(\Omega)$ the unique continuous representative on $\overline{\Omega}$ of $R_q(\lambda)f$
for $1 < q < \infty$ with $d < 2q$ and $\lambda > 0$. -/
def neumannResolventToContinuous
    {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (Fintype.card ι : ℝ) < 2 * q) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →L[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) := by
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  let h := exists_continuous_rep_neumannResolvent hne hbd hlip hq1 hdq hlam
  let M : ℝ := Classical.choose h; have hspec := Classical.choose_spec h
  let rep := fun f ↦ Classical.choose (hspec.2 f)
  have hrep := fun f ↦ Classical.choose_spec (hspec.2 f)
  refine LinearMap.mkContinuous
    { toFun := rep
      map_add' := fun f₁ f₂ ↦ continuousMap_eq_of_ae_eq <| by
        filter_upwards [(hrep (f₁ + f₂)).2, (hrep f₁).2, (hrep f₂).2, W1p.value_add_ae
          (neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f₁)
          (neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam f₂)]
          with _ h12 h1 h2 hW hx
        rw [h12 hx, ContinuousMap.add_apply, h1 hx, h2 hx, map_add, hW, Pi.add_apply]
      map_smul' := fun c f ↦ continuousMap_eq_of_ae_eq <| by
        filter_upwards [(hrep (c • f)).2, (hrep f).2,
          W1p.value_smul_ae c (neumannResolventLpToW1p hne hbd hlip hq1
            (subcritical_of_lt_two_mul hq1 hdq) hlam f)] with _ hcf hf hW hx
        rw [hcf hx, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, hf hx, map_smul,
          hW, Pi.smul_apply, smul_eq_mul] }
    M fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg hspec.1 (norm_nonneg f))).mpr fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using (hrep f).1 x

/-- **Continuous embedding of the Neumann generator graph into $C(\overline{\Omega}, \mathbb{R})$**:
maps each graph element `(u, Δ_{N,q} u)` to `J_1(u - Δ_{N,q} u)`. -/
def neumannDomainToContinuous
    {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (Fintype.card ι : ℝ) < 2 * q) :
    (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
        ENNReal.coe_ne_top).generator.graph →L[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) :=
  let X := Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
  (neumannResolventToContinuous hne hbd hlip hq1 hdq one_pos).comp
    ((ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X).comp (Submodule.subtypeL _))

section ContinuousEmbeddingsAPI

variable {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
  (hdq : (Fintype.card ι : ℝ) < 2 * q)

omit [Nonempty ι] in
private theorem neumannSemigroupLp_resolvent_graph {lam : ℝ} (hlam : 0 < lam)
    (p : (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
      ENNReal.coe_ne_top).generator.graph) :
    (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
        ENNReal.coe_ne_top).resolvent lam hlam (lam • p.1.1 - p.1.2) = p.1.1 := by
  let S := neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff S.generator).mp p.2
  have h := S.resolventLeftInv lam hlam
    ⟨y.1, by rw [← StronglyContinuousSemigroup.generator_domain]; exact y.2⟩
  change S.resolvent lam hlam (lam • y.1 - S.generator y) = y.1 at h
  rwa [hy1, hy2] at h

/-- A.e. agreement of `neumannResolventToContinuous` with `neumannResolventLpToW1p` on `Ω`. -/
theorem neumannResolventToContinuous_ae_w1p {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        neumannResolventToContinuous hne hbd hlip hq1 hdq hlam f ⟨x, hx⟩ =
          W1p.value (neumannResolventLpToW1p hne hbd hlip hq1
            (by
              have : (1 : ℝ) < q := by exact_mod_cast hq1
              nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) hlam f) x :=
  (Classical.choose_spec
    ((Classical.choose_spec
      (exists_continuous_rep_neumannResolvent hne hbd hlip hq1 hdq hlam)).2 f)).2

/-- A.e. agreement of `neumannResolventToContinuous` with the `L^q`-semigroup resolvent on `Ω`. -/
theorem neumannResolventToContinuous_ae {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        neumannResolventToContinuous hne hbd hlip hq1 hdq hlam f ⟨x, hx⟩ =
          (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
            ENNReal.coe_ne_top).resolvent lam hlam f x := by
  filter_upwards [neumannResolventToContinuous_ae_w1p hne hbd hlip hq1 hdq hlam f,
    value_neumannResolventLpToW1p_ae hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam f] with _ h1 h2 hx; exact (h1 hx).trans h2

/-- Uniqueness of the continuous representative on `closure Ω` for the `L^q`-Neumann resolvent. -/
theorem eq_neumannResolventToContinuous_of_ae {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        g ⟨x, hx⟩ = (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
            ENNReal.coe_ne_top).resolvent lam hlam f x) :
    g = neumannResolventToContinuous hne hbd hlip hq1 hdq hlam f :=
  continuousMap_eq_of_ae_eq <| by
    filter_upwards [hg, neumannResolventToContinuous_ae hne hbd hlip hq1 hdq hlam f] with _ h1 h2 hx
    exact (h1 hx).trans (h2 hx).symm

/-- **Positivity of `neumannResolventToContinuous`**. -/
theorem neumannResolventToContinuous_nonneg {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    (hf : 0 ≤ f) :
    0 ≤ neumannResolventToContinuous hne hbd hlip hq1 hdq hlam f :=
  continuousMap_ge_of_ae_ge _ (M := 0) <| by
    filter_upwards [neumannResolventToContinuous_ae hne hbd hlip hq1 hdq hlam f,
      (Lp.coeFn_nonneg _).2 (neumannSemigroupLp_resolvent_nonneg Ω hbd.measure_lt_top.ne
        (q : ℝ≥0∞) ENNReal.coe_ne_top hlam hf)] with _ hy hp hcl
    rw [hy hcl]; exact hp

/-- **Injectivity of `neumannResolventToContinuous`**. -/
theorem neumannResolventToContinuous_injective {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (neumannResolventToContinuous hne hbd hlip hq1 hdq hlam) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  let S := neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  have hres0 : S.resolvent lam hlam f = 0 := Lp.ext <| by
    filter_upwards [neumannResolventToContinuous_ae hne hbd hlip hq1 hdq hlam f,
      ae_restrict_mem Ω.isOpen.measurableSet, Lp.coeFn_zero ℝ (q : ℝ≥0∞) μ] with _ hx hxΩ h0
    rw [h0, Pi.zero_apply, ← hx (subset_closure hxΩ), hf, ContinuousMap.zero_apply]
  have hright := S.resolventRightInv lam hlam f
  have hdom0 : (⟨S.resolvent lam hlam f, by
      rw [StronglyContinuousSemigroup.generator_domain]; exact S.resolvent_mem_domain lam hlam f⟩ :
      S.toStronglyContinuousSemigroup.generator.domain) = 0 := Subtype.ext hres0
  rw [hdom0, LinearPMap.map_zero, hres0, smul_zero, sub_zero] at hright; exact hright.symm

/-- Evaluation formula for `neumannDomainToContinuous`. -/
@[simp, grind =]
theorem neumannDomainToContinuous_apply (p : (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
      ENNReal.coe_ne_top).generator.graph) :
    neumannDomainToContinuous hne hbd hlip hq1 hdq p =
      neumannResolventToContinuous hne hbd hlip hq1 hdq one_pos (p.1.1 - p.1.2) := by
  simp [neumannDomainToContinuous]

/-- Almost-everywhere agreement of `neumannDomainToContinuous p` with `p.1.1` on `Ω`. -/
theorem neumannDomainToContinuous_ae (p : (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
      ENNReal.coe_ne_top).generator.graph) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        neumannDomainToContinuous hne hbd hlip hq1 hdq p ⟨x, hx⟩ = p.1.1 x := by
  have hleft := neumannSemigroupLp_resolvent_graph hbd one_pos p; rw [one_smul] at hleft
  filter_upwards [neumannResolventToContinuous_ae hne hbd hlip hq1 hdq one_pos (p.1.1 - p.1.2)]
    with _ hx hcl
  rw [neumannDomainToContinuous_apply, hx hcl, hleft]

/-- **Bipositivity of `neumannDomainToContinuous`**: `0 ≤ neumannDomainToContinuous p` iff
`0 ≤ p.1.1` in `L^q(Ω)`. -/
theorem neumannDomainToContinuous_nonneg_iff
    (p : (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞)
      ENNReal.coe_ne_top).generator.graph) :
    0 ≤ neumannDomainToContinuous hne hbd hlip hq1 hdq p ↔ 0 ≤ p.1.1 :=
  ⟨fun h0 ↦ (Lp.coeFn_nonneg p.1.1).1 <| by
      filter_upwards [neumannDomainToContinuous_ae hne hbd hlip hq1 hdq p,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [Pi.zero_apply, ← hx (subset_closure hxΩ)]; exact h0 ⟨x, subset_closure hxΩ⟩,
    fun h0 ↦ continuousMap_ge_of_ae_ge _ (M := 0) <| by
      filter_upwards [neumannDomainToContinuous_ae hne hbd hlip hq1 hdq p,
        (Lp.coeFn_nonneg p.1.1).2 h0] with _ hy hp hcl
      rw [hy hcl]; exact hp⟩

/-- **Injectivity of `neumannDomainToContinuous`**. -/
theorem neumannDomainToContinuous_injective :
    Function.Injective (neumannDomainToContinuous hne hbd hlip hq1 hdq) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
  let S := neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  have hp1 : p.1.1 = 0 := Lp.ext <| by
    filter_upwards [neumannDomainToContinuous_ae hne hbd hlip hq1 hdq p,
      ae_restrict_mem Ω.isOpen.measurableSet, Lp.coeFn_zero ℝ (q : ℝ≥0∞) μ] with _ hx hxΩ h0
    rw [h0, Pi.zero_apply, ← hx (subset_closure hxΩ), hp, ContinuousMap.zero_apply]
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff S.generator).mp p.2
  exact Subtype.ext <| Prod.ext hp1 <| by
    rw [← hy2, show y = 0 from Subtype.ext (hy1.trans hp1)]; exact LinearPMap.map_zero _

/-- For every `λ > 0`, `neumannResolventToContinuous ... λ` and `neumannDomainToContinuous` have
the exact same range in `C(closure Ω, ℝ)`. -/
theorem range_neumannResolventToContinuous_eq_range_neumannDomainToContinuous
    {lam : ℝ} (hlam : 0 < lam) :
    Set.range (neumannResolventToContinuous hne hbd hlip hq1 hdq hlam) =
      Set.range (neumannDomainToContinuous hne hbd hlip hq1 hdq) := by
  let S := neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top
  ext g; constructor
  · rintro ⟨f, rfl⟩
    have hdom : S.resolvent lam hlam f ∈ S.generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain]; exact S.resolvent_mem_domain lam hlam f
    let p : S.generator.graph := ⟨(S.resolvent lam hlam f, S.generator ⟨_, hdom⟩),
      (LinearPMap.mem_graph_iff S.generator).mpr ⟨⟨S.resolvent lam hlam f, hdom⟩, rfl, rfl⟩⟩
    exact ⟨p, continuousMap_eq_of_ae_eq <| by
      filter_upwards [neumannDomainToContinuous_ae hne hbd hlip hq1 hdq p,
        neumannResolventToContinuous_ae hne hbd hlip hq1 hdq hlam f] with _ h1 h2 hx
      exact (h1 hx).trans (h2 hx).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨lam • p.1.1 - p.1.2, continuousMap_eq_of_ae_eq <| by
      filter_upwards [neumannResolventToContinuous_ae hne hbd hlip hq1 hdq hlam
          (lam • p.1.1 - p.1.2),
        neumannDomainToContinuous_ae hne hbd hlip hq1 hdq p] with _ h1 h2 hx
      rw [h1 hx, neumannSemigroupLp_resolvent_graph hbd hlam p, h2 hx]⟩

end ContinuousEmbeddingsAPI

/-! ### Section 4: Uniform Resolvent Approximation and Dense Range (`thm:neumann-dense-range`) -/

/-- Zero-extension of a continuous function on `closure Ω` to `EuclideanSpace ℝ ι`. -/
private def closureExtFun {Ω : Opens (EuclideanSpace ℝ ι)}
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) : EuclideanSpace ℝ ι → ℝ :=
  Function.extend Subtype.val g 0

omit [Fintype ι] [Nonempty ι] in
private theorem closureExtFun_of_mem {Ω : Opens (EuclideanSpace ℝ ι)}
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι))) : closureExtFun g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩

omit [Nonempty ι] in
private theorem memLp_closureExtFun {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (p : ℝ≥0∞)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    MemLp (closureExtFun g) p (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  refine MemLp.of_bound (ContinuousOn.aestronglyMeasurable ?_ Ω.isOpen.measurableSet) ‖g‖
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      rw [closureExtFun_of_mem g (subset_closure hx)]
      exact ContinuousMap.norm_coe_le_norm g ⟨x, subset_closure hx⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (g.continuous.comp (continuous_subtype_val.subtype_mk fun x ↦ subset_closure x.2)).congr
    fun x ↦ (closureExtFun_of_mem g (subset_closure x.2)).symm

/-- Canonical continuous linear inclusion `C(closure Ω, ℝ) →L[ℝ] L^p(Ω)` on a bounded open
set `Ω` for `1 ≤ p ≤ ∞`. -/
def closureContinuousToLp {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_closureExtFun hbd p g).toLp (closureExtFun g)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_closureExtFun hbd p (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_closureExtFun hbd p g₁).toLp _)
            ((memLp_closureExtFun hbd p g₂).toLp _),
          (memLp_closureExtFun hbd p g₁).coeFn_toLp, (memLp_closureExtFun hbd p g₂).coeFn_toLp,
          ae_restrict_mem Ω.isOpen.measurableSet] with _ h12 hadd h1 h2 hxΩ
        simp only [h12, hadd, Pi.add_apply, h1, h2, closureExtFun_of_mem _ (subset_closure hxΩ),
          ContinuousMap.add_apply]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(memLp_closureExtFun hbd p (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_closureExtFun hbd p g).toLp _),
          (memLp_closureExtFun hbd p g).coeFn_toLp,
          ae_restrict_mem Ω.isOpen.measurableSet] with _ hcg hsmul hg hxΩ
        simp only [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hg,
          closureExtFun_of_mem _ (subset_closure hxΩ), ContinuousMap.smul_apply] }
    ((volume (Ω : Set (EuclideanSpace ℝ ι))) ^ p.toReal⁻¹).toReal fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
        eLpNorm_congr_ae (memLp_closureExtFun hbd p g).coeFn_toLp]
      have hle : eLpNorm (closureExtFun g) p (volume.restrict (Ω : Set _)) ≤
          (volume (Ω : Set (EuclideanSpace ℝ ι))) ^ p.toReal⁻¹ * ENNReal.ofReal ‖g‖ := by
        simpa [Measure.restrict_apply_univ, Real.eNorm_eq_ofReal (norm_nonneg g)] using
          eLpNorm_le_of_ae_bound (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) (p := p)
            (C := ‖g‖) (memLp_closureExtFun hbd p g).aestronglyMeasurable
            ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
              rw [closureExtFun_of_mem g (subset_closure hx)]
              exact ContinuousMap.norm_coe_le_norm g ⟨x, subset_closure hx⟩)
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hbd.measure_lt_top.ne).ne
        ENNReal.ofReal_ne_top) hle).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg g)])

omit [Nonempty ι] in
/-- Almost-everywhere evaluation of `closureContinuousToLp` on `Ω`. -/
theorem closureContinuousToLp_ae {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        closureContinuousToLp hbd p g x = g ⟨x, hx⟩ :=
  (memLp_closureExtFun hbd p g).coeFn_toLp.mono fun _ hx hcl ↦
    hx.trans (closureExtFun_of_mem g hcl)

/-- De Giorgi local upper bound for resolvent equations above a local ceiling `k` with constants
independent of `λ > 0`. -/
private theorem exists_dg_upper_bound_resolvent_pde [DecidableEq ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {U : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lamE LamE lam k r₀ : ℝ}
      {z₀ : EuclideanSpace ℝ ι} {u : W1p volume U 2} {h : EuclideanSpace ℝ ι → ℝ},
      0 < lam → 0 < r₀ →
      (hB2 : ball z₀ (2 * r₀) ⊆ (U : Set (EuclideanSpace ℝ ι))) →
      UniformlyEllipticOn (ball z₀ (2 * r₀)) a lamE LamE →
      AEStronglyMeasurable a (volume.restrict (ball z₀ (2 * r₀))) →
      MemLp h 2 (volume.restrict (ball z₀ (2 * r₀))) →
      (∀ᵐ z ∂volume.restrict (ball z₀ (2 * r₀)), h z ≤ k) →
      (let B : Opens (EuclideanSpace ℝ ι) := ⟨ball z₀ (2 * r₀), isOpen_ball⟩
       ∀ v : W1p0 volume B 2,
        energyFormH1 a 0 0 (W1p.restrictL (U := B) hB2 u) (v : W1p volume B 2) =
          ∫ z in ball z₀ (2 * r₀),
            (lam * (h z - W1p.value (W1p.restrictL (U := B) hB2 u) z)) *
              W1p.value (v : W1p volume B 2) z) →
      ∀ᵐ z ∂volume.restrict (ball z₀ r₀),
        W1p.value u z ≤ k + D * (1 + (2 * LamE / lamE) ^ 2) ^ Fintype.card ι *
          (2 * r₀) ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ w in ball z₀ (2 * r₀), (W1p.value u w - h w) ^ 2) := by
  obtain ⟨D, hD, hdg⟩ :=
    exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_of_caccioppoli (mu := volume)
      (ι := ι)
  refine ⟨D, hD, fun {U a lamE LamE lam k r₀ z₀ u h} hlam hr₀ hB2 hell ha hh2 hhk hpde ↦ ?_⟩
  set Uball : Opens (EuclideanSpace ℝ ι) := ⟨ball z₀ (2 * r₀), isOpen_ball⟩
  set uB := W1p.restrictL (U := Uball) hB2 u
  have hf2 : MemLp (fun z ↦ lam * (h z - W1p.value uB z)) 2 (volume.restrict (ball z₀ (2 * r₀))) :=
    (hh2.sub (Lp.memLp (W1p.value uB))).const_mul lam
  set fLp := hf2.toLp (fun z ↦ lam * (h z - W1p.value uB z))
  have hsub (v : W1p0 volume Uball 2)
      (_ : ∀ᵐ z ∂volume.restrict (ball z₀ (2 * r₀)), 0 ≤ W1p.value (v : W1p volume Uball 2) z) :
      energyFormH1 a 0 0 uB (v : W1p volume Uball 2) ≤
        ∫ z in ball z₀ (2 * r₀), fLp z * W1p.value (v : W1p volume Uball 2) z :=
    (hpde v).trans_le <| le_of_eq <|
      integral_congr_ae (hf2.coeFn_toLp.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hcacc : CaccioppoliAbove uB k ((2 * LamE / lamE) ^ 2) 0 :=
    CaccioppoliAbove.intro fun l hkl hl ψ hψ hcpt hts ↦ by
      have hc := hell.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_of_memLp
        ha hsub hl hψ hcpt hts
      have hnonpos : ∫ z in ball z₀ (2 * r₀),
          ψ z ^ 2 * fLp z * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l uB hl) z ≤ 0 :=
        integral_nonpos_of_ae <| by
          filter_upwards [hf2.coeFn_toLp, hhk,
            W1p.value_posPartAboveOfMemLp_ae (by norm_num) l uB hl] with z hfz hzk hwz
          rw [Pi.zero_apply, hfz, hwz]
          by_cases hlu : l < W1p.value uB z
          · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith))) (le_max_right _ _)
          · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlu)), mul_zero]
      rw [zero_mul, add_zero]
      exact hc.trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hell.pos.le) hnonpos))
  have hbound := hdg (u := u) (k := k) (A := (2 * LamE / lamE) ^ 2) (B := 0) hB2 (sq_nonneg _)
    le_rfl (by positivity) hcacc
  rw [show (2 * r₀) / 2 = r₀ by ring, zero_mul, add_zero] at hbound
  have : IsFiniteMeasure (volume.restrict (ball z₀ (2 * r₀))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu_mem := (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hB2 le_rfl)
  have hint_le : ∫ w in ball z₀ (2 * r₀), max (W1p.value u w - k) 0 ^ 2 ≤
      ∫ w in ball z₀ (2 * r₀), (W1p.value u w - h w) ^ 2 :=
    integral_mono_ae ((hu_mem.sub (memLp_const k)).pos_part).integrable_sq
      (hu_mem.sub hh2).integrable_sq (hhk.mono fun _ hwk ↦
        (pow_le_pow_left₀ (le_max_right _ _)
          (max_le ((sub_le_sub_left hwk _).trans (le_abs_self _)) (abs_nonneg _)) 2).trans_eq
          (sq_abs _))
  exact hbound.mono fun _ hz ↦ hz.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_le) (by positivity)))

omit [Nonempty ι] in
private theorem exists_threshold_mul_resolventL2_sub_le
    {Ω : Opens (EuclideanSpace ℝ ι)} (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {C₀ ε : ℝ}
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ {lam : ℝ} (hlam : 0 < lam), Λ ≤ lam →
      C₀ * ‖lam • neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) -
        closureContinuousToLp hbd 2 g‖ ≤ ε / 4 := by
  set g2 := closureContinuousToLp hbd 2 g
  have hlim : Tendsto (fun lam : ℝ ↦
      if h : 0 < lam then ‖lam • neumannResolventL2 Ω h g2 - g2‖ else 0) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa using ((isMDissipative_neumannLaplacianL2 Ω).tendsto_smul_resolvent_apply_atTop
        (dense_neumannLaplacianL2_domain Ω) g2).sub_const g2)).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
        simp only [hlam, ↓reduceDIte, neumannLaplacianL2_resolvent_eq Ω hlam]
  obtain ⟨Λ₀, hΛ₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / (4 * C₀)) (by positivity)
  refine ⟨max 1 Λ₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun {lam} hlam hlamΛ ↦ ?_⟩
  have h := hΛ₀ lam ((le_max_right 1 Λ₀).trans hlamΛ)
  simp only [hlam, ↓reduceDIte, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  exact (mul_lt_mul_of_pos_left h hC₀).le.trans_eq (by field_simp)

private def chartFoldMap [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let w := C.e.linearIsometryEquiv z
  C.e.symm ((graphFlattening C.γ C.hc.lipschitzWith.continuous).symm
    (if 0 < w.fst then w else normalReflection E 0 w))

omit [Nonempty ι] in
private theorem continuous_chartFoldMap [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀) :
    Continuous (chartFoldMap C) := by
  have hfold : Continuous (fun w : WithLp 2 (ℝ × E) ↦
      if 0 < w.fst then w else normalReflection E 0 w) := by
    rw [show (fun w : WithLp 2 (ℝ × E) ↦ if 0 < w.fst then w else normalReflection E 0 w) =
        fun w ↦ WithLp.toLp 2 (|w.fst|, w.snd) from funext fun w ↦ (WithLp.ext_iff 2).mpr <| by
      by_cases hw : 0 < w.fst
      · simp only [hw, ↓reduceIte, abs_of_pos hw]; rfl
      · simp [hw, normalReflection_apply, abs_of_nonpos (not_lt.mp hw)]]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      ((continuous_abs.comp (WithLp.fstL 2 ℝ ℝ E).continuous).prodMk
        (WithLp.sndL 2 ℝ ℝ E).continuous)
  exact C.e.symm.continuous.comp
    ((graphFlattening C.γ C.hc.lipschitzWith.continuous).symm.continuous.comp
      (hfold.comp C.e.linearIsometryEquiv.continuous))

omit [Nonempty ι] in
private theorem chartFoldMap_zero [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀) :
    chartFoldMap C 0 = x₀ := by
  have hΦ0 : (graphFlattening C.γ C.hc.lipschitzWith.continuous).symm 0 = 0 :=
    (WithLp.ext_iff 2).mpr (by simp [C.hc.apply_zero])
  have hnr0 : normalReflection E 0 (0 : WithLp 2 (ℝ × E)) = 0 :=
    (WithLp.ext_iff 2).mpr (by simp [normalReflection_apply])
  simp only [chartFoldMap, map_zero, show (0 : WithLp 2 (ℝ × E)).fst = 0 from rfl,
    lt_irrefl, ↓reduceIte, hnr0, hΦ0]
  rw [← C.ex₀, C.e.symm_apply_apply]

omit [Nonempty ι] in
private theorem chartFoldMap_mem_closure [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀)
    {z : EuclideanSpace ℝ ι} (hzB : z ∈ (C.B : Set (EuclideanSpace ℝ ι))) :
    chartFoldMap C z ∈ closure (Ω : Set (EuclideanSpace ℝ ι)) := by
  set Φ := graphFlattening C.γ C.hc.lipschitzWith.continuous; set Le := C.e.linearIsometryEquiv
  set w' : WithLp 2 (ℝ × E) := if 0 < (Le z).fst then Le z else normalReflection E 0 (Le z)
  have hz : ‖Le z‖ < 2 * C.ρ := by
    rw [Le.norm_map]; rw [C.B_eq] at hzB; exact mem_ball_zero_iff.mp hzB
  have hnorm : ‖w'‖ < 2 * C.ρ := by
    dsimp only [w']; split_ifs
    · exact hz
    · rw [normalReflection_apply]
      simpa [normalLinearReflection_apply] using ((normalLinearReflection E).norm_map _).trans_lt hz
  have hfst_nn : 0 ≤ w'.fst := by
    dsimp only [w']; split_ifs with h
    · exact h.le
    · simp only [normalReflection_apply, mul_zero, zero_sub, WithLp.toLp_fst]
      linarith [not_lt.mp h]
  let curve : ℝ → EuclideanSpace ℝ ι :=
    fun t ↦ C.e.symm (Φ.symm (WithLp.toLp 2 (w'.fst + t, w'.snd)))
  have hcont : Continuous curve := C.e.symm.continuous.comp <| Φ.symm.continuous.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp <|
      (continuous_const.add continuous_id).prodMk continuous_const
  rw [_root_.mem_closure_iff]; intro o ho hxo
  obtain ⟨η, hηpos, hη⟩ := Metric.isOpen_iff.mp (ho.preimage hcont) 0
    (by simpa [curve, chartFoldMap, Φ, Le, w'] using hxo)
  set δ := min (η / 2) ((2 * C.ρ - ‖w'‖) / 2)
  have hδpos : 0 < δ := lt_min (half_pos hηpos) (half_pos (sub_pos.mpr hnorm))
  refine ⟨curve δ, hη (mem_ball_zero_iff.mpr <| by
    rw [Real.norm_eq_abs, abs_of_pos hδpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hηpos)), ?_⟩
  set wn : WithLp 2 (ℝ × E) := WithLp.toLp 2 (w'.fst + δ, w'.snd)
  have hcb : wn ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * C.ρ) := by
    have hnd : ‖wn - w'‖ = δ := by
      rw [show wn - w' = WithLp.toLp 2 (δ, (0 : E)) from
        (WithLp.ext_iff 2).mpr (Prod.ext (by simp [wn]) (by simp [wn])),
        WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq hδpos.le]
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' wn w', min_le_right (η / 2) ((2 * C.ρ - ‖w'‖) / 2)]
  refine (C.hc.mem_iff (by
    dsimp only [curve]; rw [C.e.apply_symm_apply]; exact C.closedBall_subset_cyl wn hcb)).mpr ?_
  simp only [curve, C.e.apply_symm_apply, Φ, graphFlattening_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd]; linarith

omit [Nonempty ι] in
private theorem continuousOn_and_memLp_closureExtFun_comp_chartFoldMap [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ContinuousOn (fun z ↦ closureExtFun g (chartFoldMap C z)) (C.B : Set _) ∧
    MemLp (fun z ↦ closureExtFun g (chartFoldMap C z)) 2
      (volume.restrict (C.B : Set (EuclideanSpace ℝ ι))) := by
  have hcont : ContinuousOn (fun z ↦ closureExtFun g (chartFoldMap C z)) (C.B : Set _) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (g.continuous.comp (((continuous_chartFoldMap C).comp continuous_subtype_val).subtype_mk
      fun z ↦ chartFoldMap_mem_closure C z.2)).congr fun z ↦
        (closureExtFun_of_mem g (chartFoldMap_mem_closure C z.2)).symm
  have : IsFiniteMeasure (volume.restrict (C.B : Set (EuclideanSpace ℝ ι))) := by
    rw [C.B_eq]; exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  exact ⟨hcont, MemLp.of_bound (hcont.aestronglyMeasurable C.B.isOpen.measurableSet) ‖g‖
    ((ae_restrict_mem C.B.isOpen.measurableSet).mono fun z hz ↦ by
      rw [closureExtFun_of_mem g (chartFoldMap_mem_closure C hz)]
      exact ContinuousMap.norm_coe_le_norm g ⟨_, chartFoldMap_mem_closure C hz⟩)⟩

omit [Nonempty ι] in
private theorem setIntegral_sq_extW_sub_chartFoldMap_le [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {x₀ : EuclideanSpace ℝ ι} (C : BoundaryReflectionChart Ω E x₀)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {r₀ : ℝ}
    (hB2_sub : ball (0 : EuclideanSpace ℝ ι) (2 * r₀) ⊆ (C.B : Set (EuclideanSpace ℝ ι)))
    (uW : W1p volume Ω 2) :
    ∫ z in ball (0 : EuclideanSpace ℝ ι) (2 * r₀),
        (W1p.value (C.extW uW) z - closureExtFun g (chartFoldMap C z)) ^ 2 ≤
      2 * ∫ y in (Ω : Set (EuclideanSpace ℝ ι)),
        (W1p.value uW y - closureContinuousToLp hbd 2 g y) ^ 2 := by
  set Φ := graphFlattening C.γ C.hc.lipschitzWith.continuous
  set Le := C.e.linearIsometryEquiv; set g2 := closureContinuousToLp hbd 2 g
  set Bp : Set (EuclideanSpace ℝ ι) := (C.B : Set _) ∩ {z | 0 < (Le z).fst}
  set Bm : Set (EuclideanSpace ℝ ι) := (C.B : Set _) ∩ {z | (Le z).fst < 0}
  have hmpLe := Le.toAffineIsometryEquiv.measurePreserving
  have hG_int : Integrable (fun z ↦ (W1p.value (C.extW uW) z -
      closureExtFun g (chartFoldMap C z)) ^ 2) (volume.restrict (C.B : Set _)) :=
    ((Lp.memLp (W1p.value (C.extW uW))).sub
      (continuousOn_and_memLp_closureExtFun_comp_chartFoldMap hbd C g).2).integrable_sq
  have hhalf (T : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (S : Set (EuclideanSpace ℝ ι))
      (hSm : MeasurableSet S) (hSB : S ⊆ (C.B : Set _))
      (hTeq : ∀ z ∈ S, (if 0 < (Le z).fst then Le z else normalReflection E 0 (Le z)) = T (Le z))
      (hTpos : ∀ z ∈ S, 0 < (T (Le z)).fst) :
      ∫ z in S, (W1p.value (C.extW uW) z - closureExtFun g (chartFoldMap C z)) ^ 2 ≤
        ∫ y in (Ω : Set _), (W1p.value uW y - g2 y) ^ 2 := by
    let Ψ := fun z ↦ C.e.symm (Φ.symm (T (Le z)))
    have hmpΨ : MeasurePreserving Ψ volume volume := C.e.symm.measurePreserving.comp
      ((measurePreserving_graphFlattening_symm C.γ C.hc.lipschitzWith.continuous).comp
        (T.toAffineIsometryEquiv.measurePreserving.comp hmpLe))
    have hΨ_emb : MeasurableEmbedding Ψ :=
      C.e.symm.toHomeomorph.measurableEmbedding.comp (Φ.symm.measurableEmbedding.comp
        (T.toHomeomorph.measurableEmbedding.comp Le.toHomeomorph.measurableEmbedding))
    have himg : Ψ '' S ⊆ (Ω : Set _) := by
      rintro _ ⟨z, hzS, rfl⟩
      have hcb : T (Le z) ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * C.ρ) := by
        rw [mem_closedBall_zero_iff, T.norm_map, Le.norm_map]
        have hzB := hSB hzS; rw [C.B_eq] at hzB; exact (mem_ball_zero_iff.mp hzB).le
      refine (C.hc.mem_iff (by
        dsimp only [Ψ]; rw [C.e.apply_symm_apply]; exact C.closedBall_subset_cyl _ hcb)).mpr ?_
      have hp := hTpos z hzS
      simp only [Ψ, C.e.apply_symm_apply, Φ, graphFlattening_symm_apply, WithLp.toLp_fst,
        WithLp.toLp_snd]; linarith
    have hSsub : S ⊆ Ψ ⁻¹' (Ω : Set _) := fun z hz ↦ himg ⟨z, hz, rfl⟩
    have hmp_S : QuasiMeasurePreserving Ψ (volume.restrict S) (volume.restrict (Ω : Set _)) :=
      (hmpΨ.restrict_preimage Ω.isOpen.measurableSet).quasiMeasurePreserving.mono
        (Measure.restrict_mono hSsub le_rfl).absolutelyContinuous .rfl
    have hE : (fun z ↦ (W1p.value (C.extW uW) z - closureExtFun g (chartFoldMap C z)) ^ 2)
        =ᵐ[volume.restrict S] (fun y ↦ (W1p.value uW y - g2 y) ^ 2) ∘ Ψ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB (C.value_extW_ae uW),
        ae_restrict_mem hSm, hmp_S.ae (closureContinuousToLp_ae hbd 2 g)] with z hzv hzS hg2
      have hmemΩ : Ψ z ∈ (Ω : Set _) := himg ⟨z, hzS, rfl⟩
      dsimp only [Function.comp_apply, chartFoldMap, Ψ] at hzv ⊢
      rw [hzv, hTeq z hzS, hg2 (subset_closure hmemΩ),
        closureExtFun_of_mem g (subset_closure hmemΩ)]
    rw [(integral_congr_ae hE).trans
      (hmpΨ.setIntegral_image_emb hΨ_emb (fun y ↦ (W1p.value uW y - g2 y) ^ 2) S).symm]
    exact setIntegral_mono_set ((Lp.memLp (W1p.value uW)).sub (Lp.memLp g2)).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall himg)
  have hfstc : Continuous fun z ↦ (Le z).fst := (WithLp.fstL 2 ℝ ℝ E).continuous.comp Le.continuous
  have hmBp : MeasurableSet Bp :=
    C.B.isOpen.measurableSet.inter (isOpen_lt continuous_const hfstc).measurableSet
  have hmBm : MeasurableSet Bm :=
    C.B.isOpen.measurableSet.inter (isOpen_lt hfstc continuous_const).measurableSet
  have hdisj : Disjoint Bp Bm := Set.disjoint_left.mpr fun z h1 h2 ↦
    lt_asymm (show 0 < (Le z).fst from h1.2) (show (Le z).fst < 0 from h2.2)
  have hae_union : (C.B : Set _) =ᵐ[volume] (Bp ∪ Bm : Set _) :=
    measure_mono_null (fun z hz ↦ by
      by_contra hne0; apply hz
      exact ⟨fun hzB ↦ (lt_or_gt_of_ne hne0).elim (fun h ↦ Or.inr ⟨hzB, h⟩)
        (fun h ↦ Or.inl ⟨hzB, h⟩), fun h ↦ h.elim And.left And.left⟩)
      (hmpLe.quasiMeasurePreserving.preimage_null (Measure.addHaar_setOf_fst_eq (E := E) volume 0))
  have hp_le := hhalf (LinearIsometryEquiv.refl ℝ _) Bp hmBp inter_subset_left
    (fun _ hz ↦ by simp [show 0 < (Le _).fst from hz.2]) (fun _ hz ↦ hz.2)
  have hm_le := hhalf (normalLinearReflection E) Bm hmBm inter_subset_left
    (fun _ hz ↦ by
      have hn : ¬ (0 < (Le _).fst) := not_lt.mpr (show (Le _).fst < 0 from hz.2).le
      simp [hn, normalReflection_apply, normalLinearReflection_apply])
    (fun _ hz ↦ by
      have hn : (Le _).fst < 0 := hz.2
      simp only [normalLinearReflection_apply, WithLp.toLp_fst]; linarith)
  have h_sub := setIntegral_mono_set hG_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    hB2_sub.eventuallySubset
  rw [setIntegral_congr_set hae_union, setIntegral_union hdisj hmBm
    (hG_int.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (hG_int.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))] at h_sub
  linarith only [h_sub, hp_le, hm_le]

section DenseRangeAPI

variable {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
  (hdq : (Fintype.card ι : ℝ) < 2 * q)

private theorem neumannResolventLpToW1p_closureContinuousToLp {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    neumannResolventLpToW1p hne hbd hlip hq1 (subcritical_of_lt_two_mul hq1 hdq) hlam
        (closureContinuousToLp hbd (q : ℝ≥0∞) g) =
      neumannResolventW1p Ω hlam (closureContinuousToLp hbd 2 g) := by
  refine eq_neumannResolventW1p Ω hlam fun v ↦ ?_
  rw [neumannForm_neumannResolventLpToW1p, L2.inner_def]
  exact integral_congr_ae <| by
    filter_upwards [closureContinuousToLp_ae hbd (q : ℝ≥0∞) g, closureContinuousToLp_ae hbd 2 g,
      ae_restrict_mem Ω.isOpen.measurableSet] with _ hq h2 hxΩ
    simp only [RCLike.inner_apply, conj_trivial, hq (subset_closure hxΩ),
      h2 (subset_closure hxΩ), mul_comm]

private theorem setIntegral_sq_smul_neumannResolvent_sub {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ ι)),
        (W1p.value (lam • neumannResolventLpToW1p hne hbd hlip hq1
            (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)) y -
          closureContinuousToLp hbd 2 g y) ^ 2 =
      ‖lam • neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) -
        closureContinuousToLp hbd 2 g‖ ^ 2 := by
  set a := lam • neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g)
  set b := closureContinuousToLp hbd 2 g
  have huW_val : W1p.value (lam • neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)) = a := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply,
      neumannResolventLpToW1p_closureContinuousToLp (hdq := hdq), ← neumannResolventL2_apply]
  rw [huW_val, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_sub a b).mono fun _ hy ↦ by
    simp only [RCLike.inner_apply, conj_trivial, hy, Pi.sub_apply, sq])

private theorem smul_neumannResolventToContinuous_le_on_open_of_ae {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ))
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {M : ℝ}
    (hae : ∀ᵐ y ∂volume.restrict (U ∩ (Ω : Set (EuclideanSpace ℝ ι))),
      W1p.value (lam • neumannResolventLpToW1p hne hbd hlip hq1
        (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)) y ≤ M)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) (hxU : x.1 ∈ U) :
    (lam • neumannResolventToContinuous hne hbd hlip hq1 hdq hlam
      (closureContinuousToLp hbd (q : ℝ≥0∞) g)) x ≤ M := by
  refine continuousMap_le_on_open_of_ae_le hU _ ?_ x hxU
  set gq := closureContinuousToLp hbd (q : ℝ≥0∞) g
  filter_upwards [hae, ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (neumannResolventToContinuous_ae_w1p hne hbd hlip hq1 hdq hlam gq),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (W1p.value_smul_ae lam (neumannResolventLpToW1p hne hbd hlip hq1
        (subcritical_of_lt_two_mul hq1 hdq) hlam gq))] with y hy hrep hsmul hycl
  rw [ContinuousMap.smul_apply, smul_eq_mul, hrep hycl]
  simpa [Pi.smul_apply, smul_eq_mul] using hsmul.symm.trans_le hy

private theorem interior_resolvent_pde [DecidableEq ι] {lam r₀ : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {z₀ : EuclideanSpace ℝ ι}
    (hB2 : ball z₀ (2 * r₀) ⊆ (Ω : Set (EuclideanSpace ℝ ι))) :
    let uW := lam • neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)
    let B : Opens (EuclideanSpace ℝ ι) := ⟨ball z₀ (2 * r₀), isOpen_ball⟩
    ∀ v : W1p0 volume B 2,
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 (W1p.restrictL (U := B) hB2 uW)
          (v : W1p volume B 2) =
        ∫ y in ball z₀ (2 * r₀), (lam * (closureExtFun g y -
          W1p.value (W1p.restrictL (U := B) hB2 uW) y)) * W1p.value (v : W1p volume B 2) y := by
  intro uW B v; set gq := closureContinuousToLp hbd (q : ℝ≥0∞) g
  have huW_eq : neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam (lam • gq) = uW := map_smul ..
  have hpde_Ω (w : W1p0 volume Ω 2) :
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 uW (w : W1p volume Ω 2) =
        ∫ y in (Ω : Set _),
          (lam * (closureExtFun g y - W1p.value uW y)) * W1p.value (w : W1p volume Ω 2) y := by
    have h := interior_weak_pde_neumannResolvent hne hbd hlip hq1 hdq hlam (lam • gq) w
    dsimp only at h; rw [huW_eq] at h; rw [h]
    exact integral_congr_ae <| by
      filter_upwards [Lp.coeFn_smul lam gq, closureContinuousToLp_ae hbd (q : ℝ≥0∞) g,
        ae_restrict_mem Ω.isOpen.measurableSet] with _ hsmul hgq hyΩ
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hgq (subset_closure hyΩ),
        closureExtFun_of_mem g (subset_closure hyΩ)]; ring
  exact (energyFormH1_restrictL_eq_setIntegral (U := B) hB2 hpde_Ω v).trans
    (integral_congr_ae ((W1p.value_restrictL_ae (U := B) hB2 uW).mono fun _ hy ↦ by
      dsimp only; rw [hy]))

private theorem sqrt_setIntegral_sq_interior_le {lam r₀ : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {z₀ : EuclideanSpace ℝ ι}
    (hB2 : ball z₀ (2 * r₀) ⊆ (Ω : Set (EuclideanSpace ℝ ι))) :
    √(∫ w in ball z₀ (2 * r₀),
        (W1p.value (lam • neumannResolventLpToW1p hne hbd hlip hq1
            (subcritical_of_lt_two_mul hq1 hdq) hlam
            (closureContinuousToLp hbd (q : ℝ≥0∞) g)) w - closureExtFun g w) ^ 2) ≤
      ‖lam • neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) -
        closureContinuousToLp hbd 2 g‖ := by
  set uW := lam • neumannResolventLpToW1p hne hbd hlip hq1
    (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)
  set g2 := closureContinuousToLp hbd 2 g
  have hcongr : ∫ w in ball z₀ (2 * r₀), (W1p.value uW w - closureExtFun g w) ^ 2 =
      ∫ w in ball z₀ (2 * r₀), (W1p.value uW w - g2 w) ^ 2 := integral_congr_ae <| by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hB2 (closureContinuousToLp_ae hbd 2 g)] with _ hw hg2w
    rw [hg2w (subset_closure (hB2 hw)), closureExtFun_of_mem g (subset_closure (hB2 hw))]
  rw [hcongr]
  exact (Real.sqrt_le_sqrt ((setIntegral_mono_set
    ((Lp.memLp (W1p.value uW)).sub (Lp.memLp g2)).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hB2)).trans_eq
    (setIntegral_sq_smul_neumannResolvent_sub hne hbd hlip hq1 hdq hlam g))).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

private theorem frontier_resolvent_pde [DecidableEq ι] {lam r₀ : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {x₀ : EuclideanSpace ℝ ι}
    (C : BoundaryReflectionChart Ω E x₀)
    (hB2 : ball (0 : EuclideanSpace ℝ ι) (2 * r₀) ⊆ (C.B : Set (EuclideanSpace ℝ ι))) :
    let uW := lam • neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)
    let B : Opens (EuclideanSpace ℝ ι) := ⟨ball 0 (2 * r₀), isOpen_ball⟩
    ∀ v : W1p0 volume B 2,
      energyFormH1 C.a 0 0 (W1p.restrictL (U := B) hB2 (C.extW uW)) (v : W1p volume B 2) =
        ∫ z in ball (0 : EuclideanSpace ℝ ι) (2 * r₀),
          (lam * (closureExtFun g (chartFoldMap C z) -
            W1p.value (W1p.restrictL (U := B) hB2 (C.extW uW)) z)) *
          W1p.value (v : W1p volume B 2) z := by
  intro uW B v; set gq := closureContinuousToLp hbd (q : ℝ≥0∞) g
  have huW_eq : neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam (lam • gq) = uW := map_smul ..
  obtain ⟨huq, -⟩ := memLp_and_eLpNorm_value_neumannResolventLpToW1p
    hne hbd hlip hq1 hdq hlam (lam • gq)
  rw [huW_eq] at huq
  have hweak_uW (w : W1p volume Ω 2) : neumannForm Ω lam uW w =
      ∫ y in (Ω : Set _), (lam * closureExtFun g y) * W1p.value w y := by
    rw [← huW_eq, neumannForm_neumannResolventLpToW1p]
    exact integral_congr_ae <| by
      filter_upwards [Lp.coeFn_smul lam gq, closureContinuousToLp_ae hbd (q : ℝ≥0∞) g,
        ae_restrict_mem Ω.isOpen.measurableSet] with _ hsmul hgq hyΩ
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hgq (subset_closure hyΩ),
        closureExtFun_of_mem g (subset_closure hyΩ)]
  obtain ⟨-, -, hpde_B⟩ := C.weak_pde uW (fun y ↦ lam * closureExtFun g y) lam q hq1 hdq
    ((memLp_closureExtFun hbd (q : ℝ≥0∞) g).const_mul lam) huq hweak_uW
  exact (energyFormH1_restrictL_eq_setIntegral (U := B) hB2 hpde_B v).trans
    (integral_congr_ae ((W1p.value_restrictL_ae (U := B) hB2 (C.extW uW)).mono
      fun _ hz ↦ by dsimp only [chartFoldMap]; rw [hz]; ring))

private theorem sqrt_setIntegral_sq_frontier_le [DecidableEq ι] {lam r₀ : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {x₀ : EuclideanSpace ℝ ι}
    (C : BoundaryReflectionChart Ω E x₀)
    (hB2 : ball (0 : EuclideanSpace ℝ ι) (2 * r₀) ⊆ (C.B : Set (EuclideanSpace ℝ ι))) :
    √(∫ w in ball (0 : EuclideanSpace ℝ ι) (2 * r₀),
        (W1p.value (C.extW (lam • neumannResolventLpToW1p hne hbd hlip hq1
            (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g))) w -
          closureExtFun g (chartFoldMap C w)) ^ 2) ≤
      √2 * ‖lam • neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) -
        closureContinuousToLp hbd 2 g‖ :=
  (Real.sqrt_le_sqrt ((setIntegral_sq_extW_sub_chartFoldMap_le hbd C g hB2 _).trans_eq
    (by rw [setIntegral_sq_smul_neumannResolvent_sub hne hbd hlip hq1 hdq hlam g]))).trans_eq
    (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)])

private theorem exists_local_upper_bound_interior
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ))
    {x₀ : closure (Ω : Set (EuclideanSpace ℝ ι))}
    (hxΩ : x₀.1 ∈ (Ω : Set (EuclideanSpace ℝ ι))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set (EuclideanSpace ℝ ι)) (Λ : ℝ), IsOpen U ∧ x₀.1 ∈ U ∧ 0 < Λ ∧
      ∀ {lam : ℝ} (hlam : 0 < lam), Λ ≤ lam →
        ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), x.1 ∈ U →
          (lam • neumannResolventToContinuous hne hbd hlip hq1 hdq hlam
            (closureContinuousToLp hbd (q : ℝ≥0∞) g)) x ≤ g x + ε := by
  classical
  set k := g x₀ + ε / 2; have hk : k = g x₀ + ε / 2 := rfl
  obtain ⟨D, hD, hdg⟩ := exists_dg_upper_bound_resolvent_pde (ι := ι)
  obtain ⟨r₁, hr₁pos, hr₁sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀.1 hxΩ
  obtain ⟨r₂, hr₂pos, hr₂⟩ :=
    Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 4) (by positivity)
  set r₀ := min (r₁ / 2) (r₂ / 2)
  have hr₀pos : 0 < r₀ := lt_min (half_pos hr₁pos) (half_pos hr₂pos)
  have hB2_sub : ball x₀.1 (2 * r₀) ⊆ (Ω : Set _) :=
    (ball_subset_ball (by linarith only [min_le_left (r₁ / 2) (r₂ / 2)])).trans hr₁sub
  have hB2_osc : ∀ x ∈ ball x₀.1 (2 * r₀),
      ∀ hx : x ∈ closure (Ω : Set _), |g ⟨x, hx⟩ - g x₀| ≤ ε / 4 := fun x hx hcl ↦ by
    have h1 := hr₂ (show dist (⟨x, hcl⟩ : closure (Ω : Set _)) x₀ < r₂ by
      rw [Subtype.dist_eq]
      exact (mem_ball.mp hx).trans_le (by linarith only [min_le_right (r₁ / 2) (r₂ / 2)]))
    rw [Real.dist_eq] at h1; exact h1.le
  set C₀ := D * (1 + (2 * (1 : ℝ) / 1) ^ 2) ^ Fintype.card ι *
    (2 * r₀) ^ (-(Fintype.card ι : ℝ) / 2)
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨Λ, hΛpos, hΛ⟩ := exists_threshold_mul_resolventL2_sub_le hbd g (C₀ := C₀) hC₀ hε
  refine ⟨ball x₀.1 r₀, Λ, isOpen_ball, mem_ball_self hr₀pos, hΛpos,
    fun {lam} hlam hlamΛ x hx ↦ ?_⟩
  set uW := lam • neumannResolventLpToW1p hne hbd hlip hq1
    (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)
  have hbound := hdg (u := uW) (k := k) hlam hr₀pos hB2_sub (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const
    ((memLp_closureExtFun hbd 2 g).mono_measure (Measure.restrict_mono hB2_sub le_rfl))
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy ↦ by
      have hycl := subset_closure (hB2_sub hy)
      rw [closureExtFun_of_mem g hycl]
      linarith only [hk, (abs_le.mp (hB2_osc y hy hycl)).2, hε])
    (interior_resolvent_pde hne hbd hlip hq1 hdq hlam g hB2_sub)
  have hprod : C₀ * √(∫ w in ball x₀.1 (2 * r₀), (W1p.value uW w - closureExtFun g w) ^ 2) ≤
      ε / 4 :=
    (mul_le_mul_of_nonneg_left
      (sqrt_setIntegral_sq_interior_le hne hbd hlip hq1 hdq hlam g hB2_sub) hC₀.le).trans
      (hΛ hlam hlamΛ)
  have hpt := smul_neumannResolventToContinuous_le_on_open_of_ae hne hbd hlip hq1 hdq hlam g
    isOpen_ball (M := k + ε / 4)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (hbound.mono fun _ hy ↦ hy.trans (add_le_add le_rfl hprod))) x hx
  have hgx := (abs_le.mp (hB2_osc x.1 (ball_subset_ball (by linarith only [hr₀pos]) hx) x.2)).1
  linarith only [hk, hpt, hgx]

private theorem exists_local_upper_bound_frontier
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ))
    {x₀ : closure (Ω : Set (EuclideanSpace ℝ ι))}
    (hxfr : x₀.1 ∈ frontier (Ω : Set (EuclideanSpace ℝ ι))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set (EuclideanSpace ℝ ι)) (Λ : ℝ), IsOpen U ∧ x₀.1 ∈ U ∧ 0 < Λ ∧
      ∀ {lam : ℝ} (hlam : 0 < lam), Λ ≤ lam →
        ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), x.1 ∈ U →
          (lam • neumannResolventToContinuous hne hbd hlip hq1 hdq hlam
            (closureContinuousToLp hbd (q : ℝ≥0∞) g)) x ≤ g x + ε := by
  classical
  set k := g x₀ + ε / 2; have hk : k = g x₀ + ε / 2 := rfl
  obtain ⟨D, hD, hdg⟩ := exists_dg_upper_bound_resolvent_pde (ι := ι)
  obtain ⟨C⟩ := exists_boundaryReflectionChart hlip hxfr
  let ψ := chartFlatHomeo C
  obtain ⟨hcont_gΨ_on, hmem_gΨ_B⟩ :=
    continuousOn_and_memLp_closureExtFun_comp_chartFoldMap hbd C g
  obtain ⟨δg, hδgpos, hδg⟩ := Metric.continuousAt_iff.mp
    (hcont_gΨ_on.continuousAt (C.B.isOpen.mem_nhds
      (by rw [C.B_eq]; exact mem_ball_self (by linarith [C.ρ_pos])))) (ε / 4) (by positivity)
  set r₀ := min C.ρ (δg / 2)
  have hr₀pos : 0 < r₀ := lt_min C.ρ_pos (half_pos hδgpos)
  have hr₀_le : r₀ ≤ C.ρ := min_le_left _ _
  have hB2_sub : ball (0 : EuclideanSpace ℝ ι) (2 * r₀) ⊆ (C.B : Set _) := by
    rw [C.B_eq]; exact ball_subset_ball (by linarith only [hr₀_le])
  have hB2_osc : ∀ z ∈ ball (0 : EuclideanSpace ℝ ι) (2 * r₀),
      |closureExtFun g (chartFoldMap C z) - g x₀| ≤ ε / 4 := fun z hz ↦ by
    have h1 := hδg ((mem_ball.mp hz).trans_le (by linarith only [min_le_right C.ρ (δg / 2)]))
    rw [chartFoldMap_zero C, closureExtFun_of_mem g x₀.2, Real.dist_eq] at h1; exact h1.le
  set U : Set (EuclideanSpace ℝ ι) := ψ ⁻¹' ball (0 : EuclideanSpace ℝ ι) r₀
  have hU_open : IsOpen U := isOpen_ball.preimage ψ.continuous
  set P₀ := D * (1 + (2 * C.ellipUpper / C.ellipLower) ^ 2) ^ Fintype.card ι *
    (2 * r₀) ^ (-(Fintype.card ι : ℝ) / 2)
  have hP₀ : 0 < P₀ := by have := C.elliptic.pos; positivity
  obtain ⟨Λ, hΛpos, hΛ⟩ :=
    exists_threshold_mul_resolventL2_sub_le hbd g (C₀ := P₀ * √2) (by positivity) hε
  refine ⟨U, Λ, hU_open, by
    simpa [U, ψ, chartFlatHomeo_x0 C] using mem_ball_self (x := (0 : EuclideanSpace ℝ ι)) hr₀pos,
    hΛpos, fun {lam} hlam hlamΛ x hxU ↦ ?_⟩
  set uW := lam • neumannResolventLpToW1p hne hbd hlip hq1
    (subcritical_of_lt_two_mul hq1 hdq) hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g)
  have hbound := hdg (u := C.extW uW) (k := k) hlam hr₀pos hB2_sub (C.elliptic.mono_set hB2_sub)
    (C.a_meas.mono_measure (Measure.restrict_mono hB2_sub le_rfl))
    (hmem_gΨ_B.mono_measure (Measure.restrict_mono hB2_sub le_rfl))
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦
      by linarith only [hk, (abs_le.mp (hB2_osc z hz)).2, hε])
    (frontier_resolvent_pde hne hbd hlip hq1 hdq hlam g C hB2_sub)
  have hprod : P₀ * √(∫ w in ball (0 : EuclideanSpace ℝ ι) (2 * r₀),
      (W1p.value (C.extW uW) w - closureExtFun g (chartFoldMap C w)) ^ 2) ≤ ε / 4 :=
    ((mul_le_mul_of_nonneg_left
      (sqrt_setIntegral_sq_frontier_le hne hbd hlip hq1 hdq hlam g C hB2_sub) hP₀.le).trans_eq
      (mul_assoc _ _ _).symm).trans (hΛ hlam hlamΛ)
  have hmp_ball := qmp_chartFlatHomeo_restrict C isOpen_ball.measurableSet
    (S := U ∩ (Ω : Set _)) inter_subset_left
  have hpt := smul_neumannResolventToContinuous_le_on_open_of_ae hne hbd hlip hq1 hdq hlam g
    hU_open (M := k + ε / 4) (by
      filter_upwards [hmp_ball.ae (hbound.mono fun _ hz ↦ hz.trans (add_le_add le_rfl hprod)),
        value_extW_comp_chartFlatHomeo_ae C (by linarith only [hr₀_le, C.ρ_pos]) uW] with _ h1 h2
      rwa [← h2]) x hxU
  have hfst_nn : 0 ≤ (C.e.linearIsometryEquiv (ψ x.1)).fst := by
    by_contra hlt; push Not at hlt
    obtain ⟨y, ⟨hyU, hyneg⟩, hyΩ⟩ := _root_.mem_closure_iff.mp x.2
      (U ∩ {y | (C.e.linearIsometryEquiv (ψ y)).fst < 0})
      (hU_open.inter (isOpen_lt ((WithLp.fstL 2 ℝ ℝ E).continuous.comp
        (C.e.linearIsometryEquiv.continuous.comp ψ.continuous)) continuous_const)) ⟨hxU, hlt⟩
    exact (chartFlatHomeo_fst_pos C (by linarith only [hr₀_le, C.ρ_pos]) hyU hyΩ).not_gt hyneg
  have hΨψx : chartFoldMap C (ψ x.1) = x.1 := by
    have hLeψx : C.e.linearIsometryEquiv (ψ x.1) =
        graphFlattening C.γ C.hc.lipschitzWith.continuous (C.e x.1) := by simp [ψ, chartFlatHomeo]
    have hfold_x : (if 0 < (C.e.linearIsometryEquiv (ψ x.1)).fst then
        C.e.linearIsometryEquiv (ψ x.1) else
        normalReflection E 0 (C.e.linearIsometryEquiv (ψ x.1))) =
        C.e.linearIsometryEquiv (ψ x.1) := by
      split_ifs with h
      · rfl
      · exact (WithLp.ext_iff 2).mpr (Prod.ext
          (by simp [normalReflection_apply, le_antisymm (not_lt.mp h) hfst_nn])
          (by simp [normalReflection_apply]))
    dsimp only [chartFoldMap]
    rw [hfold_x, hLeψx, Homeomorph.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply]
  have hgx := (abs_le.mp (hB2_osc (ψ x.1) (ball_subset_ball (by linarith only [hr₀pos]) hxU))).1
  rw [hΨψx, closureExtFun_of_mem g x.2] at hgx
  linarith only [hk, hpt, hgx]

/-- **Uniform resolvent approximation in $C(\overline{\Omega}, \mathbb{R})$**: for every
$g \in C(\overline{\Omega}, \mathbb{R})$,
$\lambda J_\lambda(g|_\Omega) \to g$ uniformly on $\overline{\Omega}$ as $\lambda \to +\infty$. -/
theorem tendsto_smul_neumannResolventToContinuous
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    Tendsto (fun lam : ℝ ↦
      if h : 0 < lam then
        lam • neumannResolventToContinuous hne hbd hlip hq1 hdq h
          (closureContinuousToLp hbd (q : ℝ≥0∞) g)
      else 0) atTop (𝓝 g) := by
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hupper (f : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ))
      (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :=
    (show x.1 ∈ (Ω : Set (EuclideanSpace ℝ ι)) ∪ frontier (Ω : Set _) from
      closure_eq_self_union_frontier (s := (Ω : Set (EuclideanSpace ℝ ι))) ▸ x.2).elim
      (fun h ↦ exists_local_upper_bound_interior hne hbd hlip hq1 hdq f h (half_pos hε))
      (fun h ↦ exists_local_upper_bound_frontier hne hbd hlip hq1 hdq f h (half_pos hε))
  have hloc (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :
      ∃ (U : Set (EuclideanSpace ℝ ι)) (Λ : ℝ), IsOpen U ∧ x.1 ∈ U ∧ 0 < Λ ∧
        ∀ {lam : ℝ} (hlam : 0 < lam), Λ ≤ lam →
          ∀ y : closure (Ω : Set (EuclideanSpace ℝ ι)), y.1 ∈ U →
            |(lam • neumannResolventToContinuous hne hbd hlip hq1 hdq hlam
              (closureContinuousToLp hbd (q : ℝ≥0∞) g)) y - g y| ≤ ε / 2 := by
    obtain ⟨U₁, Λ₁, hU₁, hxU₁, hΛ₁, hup⟩ := hupper g x
    obtain ⟨U₂, Λ₂, hU₂, hxU₂, hΛ₂, hlo⟩ := hupper (-g) x
    refine ⟨U₁ ∩ U₂, max Λ₁ Λ₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩,
      lt_of_lt_of_le hΛ₁ (le_max_left _ _), fun {lam} hlam hlamΛ y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    have h1 := hup hlam ((le_max_left _ _).trans hlamΛ) y hy₁
    have h2 := hlo hlam ((le_max_right _ _).trans hlamΛ) y hy₂
    simp only [map_neg, smul_neg, ContinuousMap.neg_apply] at h2
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
  let U := fun x ↦ Classical.choose (hloc x)
  let Λ := fun x ↦ Classical.choose (Classical.choose_spec (hloc x))
  have hspec := fun x ↦ Classical.choose_spec (Classical.choose_spec (hloc x))
  obtain ⟨s, hs⟩ :=
    (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure).elim_finite_subcover U
      (fun x ↦ (hspec x).1) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, (hspec ⟨y, hy⟩).2.1⟩)
  have hmem_s (y : closure (Ω : Set _)) : ∃ i ∈ s, y.1 ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using hs y.2
  have hsne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨i, hi, -⟩ := hmem_s ⟨x₀, subset_closure hx₀⟩; exact ⟨i, hi⟩
  refine ⟨max 1 (s.sup' hsne Λ), fun lam hlamΛ ↦ ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hlamΛ)
  simp only [hlam, ↓reduceDIte]; rw [ContinuousMap.dist_lt_iff hε]; intro y
  obtain ⟨i, his, hyi⟩ := hmem_s y; rw [Real.dist_eq]
  exact ((hspec i).2.2.2 hlam (((Finset.le_sup' Λ his).trans (le_max_right _ _)).trans hlamΛ)
    y hyi).trans_lt (half_lt_self hε)

/-- **Dense range of `neumannDomainToContinuous`** in $C(\overline{\Omega}, \mathbb{R})$. -/
theorem denseRange_neumannDomainToContinuous :
    DenseRange (neumannDomainToContinuous hne hbd hlip hq1 hdq) := fun g ↦
  mem_closure_of_tendsto (tendsto_smul_neumannResolventToContinuous hne hbd hlip hq1 hdq g) <|
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
      simp only [hlam, ↓reduceDIte, ← map_smul]
      exact range_neumannResolventToContinuous_eq_range_neumannDomainToContinuous
        hne hbd hlip hq1 hdq hlam ▸ Set.mem_range_self _

/-- **Dense range of `neumannResolventToContinuous`** in $C(\overline{\Omega}, \mathbb{R})$ for
every $\lambda > 0$. -/
theorem denseRange_neumannResolventToContinuous {lam : ℝ} (hlam : 0 < lam) :
    DenseRange (neumannResolventToContinuous hne hbd hlip hq1 hdq hlam) := by
  rw [DenseRange, range_neumannResolventToContinuous_eq_range_neumannDomainToContinuous
    hne hbd hlip hq1 hdq hlam]; exact denseRange_neumannDomainToContinuous hne hbd hlip hq1 hdq

/-- Non-vacuity witness: constant functions on `closure Ω` are fixed by
`λ • neumannResolventToContinuous ... λ`. -/
theorem smul_neumannResolventToContinuous_const {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    lam • neumannResolventToContinuous hne hbd hlip hq1 hdq hlam
        (closureContinuousToLp hbd (q : ℝ≥0∞) (ContinuousMap.const _ c)) =
      ContinuousMap.const _ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  set cW : W1p volume Ω 2 := W1p.const c
  have hcLp : W1p.value cW = closureContinuousToLp hbd 2 (ContinuousMap.const _ c) := by
    rw [W1p.value_const]; exact Lp.ext <| by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) c,
        closureContinuousToLp_ae hbd 2 (ContinuousMap.const _ c),
        ae_restrict_mem Ω.isOpen.measurableSet] with _ h1 h2 hxΩ
      rw [h1, Function.const_apply, h2 (subset_closure hxΩ), ContinuousMap.const_apply]
  have hW : lam⁻¹ • cW = neumannResolventLpToW1p hne hbd hlip hq1
      (subcritical_of_lt_two_mul hq1 hdq) hlam
      (closureContinuousToLp hbd (q : ℝ≥0∞) (ContinuousMap.const _ c)) := by
    rw [neumannResolventLpToW1p_closureContinuousToLp (hdq := hdq)]
    refine eq_neumannResolventW1p Ω hlam fun v ↦ ?_
    rw [neumannForm_apply, show W1p.gradient (lam⁻¹ • cW) = 0 by
        rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, W1p.gradient_const, smul_zero],
      inner_zero_left, zero_add, show W1p.value (lam⁻¹ • cW) = lam⁻¹ • W1p.value cW by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply], inner_smul_left, hcLp]; simp [hlam.ne']
  exact continuousMap_eq_of_ae_eq <| by
    filter_upwards [neumannResolventToContinuous_ae_w1p hne hbd hlip hq1 hdq hlam
        (closureContinuousToLp hbd (q : ℝ≥0∞) (ContinuousMap.const _ c)),
      W1p.value_smul_ae lam⁻¹ cW,
      closureContinuousToLp_ae hbd 2 (ContinuousMap.const _ c)] with _ hrep hsmul hc2 hxcl
    rw [ContinuousMap.smul_apply, smul_eq_mul, hrep hxcl, ← hW, hsmul, Pi.smul_apply, smul_eq_mul,
      hcLp, hc2 hxcl, ContinuousMap.const_apply, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
end DenseRangeAPI
end LocalRegularity
end TauCeti.PDE
end
