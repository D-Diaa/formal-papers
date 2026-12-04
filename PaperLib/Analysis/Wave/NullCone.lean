/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.PointSource

import PaperLib.Analysis.Microlocal.EllipticRegularity
import PaperLib.Analysis.Microlocal.NonstationaryPhase
import PaperLib.Analysis.Microlocal.SingularSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Wavefront Set of the Euclidean Point-Source Wave Distribution

This module defines the punctured forward Euclidean null-cone cotangent bundle
`euclNullConeWaveFront p` over `Spacetime 3` and proves the exact microlocal wavefront formula
`(euclPointSourceDist p).waveFrontSet = euclNullConeWaveFront p ∪ sourceAxisWaveFront p` by
combining constant-coefficient principal-symbol propagation, interior smoothness, time-derivative
vanishing inside the forward cone, nonstationary-phase decay along non-conormal directions on the
cone mantle, and jump singularity propagation along null rays.

## Main declarations

* `TauCeti.euclNullConeWaveFront`, `TauCeti.mem_euclNullConeWaveFront_iff`,
  `TauCeti.exists_mem_euclNullConeWaveFront`, `TauCeti.exists_notMem_euclNullConeWaveFront`:
  punctured forward Euclidean null-cone cotangent bundle and non-vacuity / non-tautology witnesses.
* `TauCeti.waveFrontSet_euclPointSourceDist`: exact wavefront set
  `WF(euclPointSourceDist p) = euclNullConeWaveFront p ∪ sourceAxisWaveFront p`.
-/

@[expose] public section
noncomputable section
open Complex Distribution Filter Function InnerProductSpace LineDeriv MeasureTheory Metric
  PaperLib Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace
namespace TauCeti
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
/-! ### Punctured forward Euclidean null-cone wavefront bundle -/
section EuclNullConeWaveFront
/-- Punctured forward Euclidean null-cone cotangent bundle emanating from `p ∈ ℝ³`:
`{((p + t ω, t), (r ω, -r)) | ω ∈ S², t > 0, r ≠ 0}` in `Spacetime 3 × Spacetime 3`. -/
def euclNullConeWaveFront (p : EuclideanSpace ℝ (Fin 3)) : Set (Spacetime 3 × Spacetime 3) :=
  {q | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t > 0, ∃ r : ℝ, r ≠ 0 ∧
    q.1 = toLp 2 (p + t • u, t) ∧ q.2 = toLp 2 (r • u, -r)}

/-- Definitional unfolding of `TauCeti.euclNullConeWaveFront`. -/
theorem euclNullConeWaveFront_def (p : EuclideanSpace ℝ (Fin 3)) :
    euclNullConeWaveFront p =
      {q | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t > 0, ∃ r : ℝ, r ≠ 0 ∧
        q.1 = toLp 2 (p + t • u, t) ∧ q.2 = toLp 2 (r • u, -r)} := rfl

/-- Membership characterization for `TauCeti.euclNullConeWaveFront`. -/
@[simp, grind =]
theorem mem_euclNullConeWaveFront_iff {p : EuclideanSpace ℝ (Fin 3)} {z ζ : Spacetime 3} :
    (z, ζ) ∈ euclNullConeWaveFront p ↔
      ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t > 0, ∃ r : ℝ, r ≠ 0 ∧
        z = toLp 2 (p + t • u, t) ∧ ζ = toLp 2 (r • u, -r) := Iff.rfl

/-- Non-vacuity witness: every point source `p` has a nontrivial forward null-cone covector. -/
theorem exists_mem_euclNullConeWaveFront (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : Spacetime 3 × Spacetime 3, q ∈ euclNullConeWaveFront p := by
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ∈ sphere (0 : E3) 1 := by simp [e₀]
  exact ⟨(toLp 2 (p + (1 : ℝ) • e₀, 1), toLp 2 ((1 : ℝ) • e₀, -1)),
    mem_euclNullConeWaveFront_iff.mpr ⟨e₀, he₀, 1, one_pos, 1, one_ne_zero, rfl, rfl⟩⟩

/-- Non-tautology witness: the zero covector does not lie in `euclNullConeWaveFront p`. -/
theorem exists_notMem_euclNullConeWaveFront (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : Spacetime 3 × Spacetime 3, q ∉ euclNullConeWaveFront p := by
  refine ⟨(0, 0), fun h ↦ ?_⟩
  obtain ⟨_, _, _, _, r, hr, _, hζ⟩ := mem_euclNullConeWaveFront_iff.mp h
  have hr0 : (0 : ℝ) = -r := congrArg WithLp.snd hζ
  exact hr (neg_eq_zero.mp hr0.symm)

private lemma contDiffOn_fderiv_snd_of_isOpen {P G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set P} {U : Set E3} (hW : IsOpen W) (hU : IsOpen U) {F : P × E3 → G}
    (hF : ContDiffOn ℝ ∞ F (W ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun q : P × E3 ↦ fderiv ℝ (fun x ↦ F (q.1, x)) q.2) (W ×ˢ U) := by
  have hsw_sm : ContDiff ℝ ∞ (Prod.swap : E3 × P → P × E3) := contDiff_snd.prodMk contDiff_fst
  have hsw2_sm : ContDiff ℝ ∞ (Prod.swap : P × E3 → E3 × P) := contDiff_snd.prodMk contDiff_fst
  have hsw : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) (fun p : E3 × P ↦ F (p.2, p.1)) (U ×ˢ W) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : E3 × P ↦ F (p.2, p.1)) (U ×ˢ W) :=
      hF.comp hsw_sm.contDiffOn (fun p (hp : p ∈ U ×ˢ W) ↦ ⟨hp.2, hp.1⟩)
    simpa using h1
  exact (ContDiffOn.fderiv_partial_of_isOpen (m := ∞) hsw (hU.prod hW)).comp
    hsw2_sm.contDiffOn (fun q (hq : q ∈ W ×ˢ U) ↦ ⟨hq.2, hq.1⟩)

private lemma contDiff_mul_cutoff_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ g : E → ℝ} {s : Set E} (hχ : ContDiff ℝ ∞ χ) (hg : ContDiffOn ℝ ∞ g s)
    (hs : IsOpen s) (hχs : tsupport χ ⊆ s) :
    ContDiff ℝ ∞ (fun x ↦ χ x * g x) :=
  hg.contDiff_smul_of_tsupport_subset hs hχ.contDiffOn hχs

private lemma contDiff_of_tsupport_subset_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {s : Set E} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hus : tsupport u ⊆ s) :
    ContDiff ℝ ∞ u := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · exact hu.contDiffAt (hs.mem_nhds hx)
  · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    exact notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hus hm)

private lemma contDiff_cutoff_mul_norm_sub (p : E3) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχp : tsupport χ ⊆ {p}ᶜ) :
    ContDiff ℝ ∞ (fun z : Spacetime 3 ↦ χ z.fst * ‖z.fst - p‖) :=
  ContDiff.comp (contDiff_mul_cutoff_left hχ
    (fun _ hx ↦ (((contDiffAt_id.sub contDiffAt_const).norm ℝ
      (sub_ne_zero.mpr hx)).contDiffWithinAt)) isOpen_compl_singleton hχp)
    (WithLp.fstL 2 ℝ E3 ℝ).contDiff

private lemma euclWaveConstDiffOp_eq (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    Distribution.constDiffOp (k := fun _ : Fin 4 ↦ 2) Finset.univ
      (fun m (_ : Fin 2) ↦ if h : m.val < 3 then spacetimeBasisSpatial ⟨m.val, h⟩
        else spacetimeBasisTime)
      (fun m ↦ if m.val < 3 then (-1 : ℂ) else 1) U =
    acousticWaveOpDist (A := fun _ ↦ (1 : M3)) (b := fun _ ↦ (0 : E3))
      (c := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      contDiff_const U := by
  ext φ
  rw [Distribution.constDiffOp_apply, acousticWaveOpDist_apply]
  have hsmul0 : ∀ {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f), (∀ x, f x = 0) →
      ∀ T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ),
        Distribution.smulLeftCLM (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) T φ = 0 :=
    fun hf hf0 T ↦ by
      rw [Distribution.smulLeftCLM_apply, show TestFunction.smulLeftCLM
        (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) φ = 0 by
        ext z; simp [TestFunction.smulLeftCLM_apply, hf0 z.fst], map_zero]
  have hsmul1 : ∀ {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f), (∀ x, f x = 1) →
      ∀ T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ),
        Distribution.smulLeftCLM (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) T φ = T φ :=
    fun hf hf1 T ↦ by
      rw [Distribution.smulLeftCLM_apply]; congr 1
      ext z; simp [TestFunction.smulLeftCLM_apply, hf1 z.fst]
  have hA : (∑ i : Fin 3, ∑ j : Fin 3, Distribution.smulLeftCLM
      ((contDiff_const (c := (1 : M3) i j)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
      (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U)) φ) =
      ∑ i : Fin 3, (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} U)) φ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact hsmul1 (contDiff_const (c := (1 : M3) i i)) (fun _ ↦ Matrix.one_apply_eq i) _
    · exact fun j _ hji ↦
        hsmul0 (contDiff_const (c := (1 : M3) i j)) (fun _ ↦ Matrix.one_apply_ne' hji) _
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hb : (∑ i : Fin 3, Distribution.smulLeftCLM
      ((contDiff_const (c := (0 : E3) i)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
      (∂_{spacetimeBasisSpatial i} U) φ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hsmul0 (contDiff_const (c := (0 : E3) i)) (fun _ ↦ rfl) _
  have hc : Distribution.smulLeftCLM
      ((contDiff_const (c := (0 : ℝ))).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) U φ = 0 :=
    hsmul0 (contDiff_const (c := (0 : ℝ))) (fun _ ↦ rfl) _
  have hiter : ∀ v : Spacetime 3,
      (∂^{fun _ : Fin 2 ↦ v} U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) = ∂_{v} (∂_{v} U) := by
    intro v; rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_fin_zero]; rfl
  simp only [hb, hc, sub_zero, hA, FunLike.coe_sum, Finset.sum_apply, hiter]
  rw [Fin.sum_univ_four, Fin.sum_univ_three]; simp; ring

private lemma euclWavePrincipalSymbol_eq_zero_iff (ζ : Spacetime 3) :
    Distribution.constDiffPrincipalSymbol (k := fun _ : Fin 4 ↦ 2) 2 Finset.univ
      (fun m (_ : Fin 2) ↦ if h : m.val < 3 then spacetimeBasisSpatial ⟨m.val, h⟩
        else spacetimeBasisTime)
      (fun m ↦ if m.val < 3 then (-1 : ℂ) else 1) ζ = 0 ↔
    ζ.snd ^ 2 = ‖ζ.fst‖ ^ 2 := by
  rw [Distribution.constDiffPrincipalSymbol_apply,
    show (Finset.univ.filter fun _ : Fin 4 ↦ (2 : ℕ) = 2) = Finset.univ by simp,
    Fin.sum_univ_four]
  have hsq_term : ∀ v : Spacetime 3,
      ∏ _j : Fin 2, (2 * Real.pi * Complex.I * (⟪v, ζ⟫ : ℂ)) =
        ((-4 * Real.pi ^ 2 * ⟪v, ζ⟫ ^ 2 : ℝ) : ℂ) := fun v ↦ by
    rw [Fin.prod_univ_two]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceDIte,
    ↓reduceIte, show ¬((3 : Fin 4).val < 3) by decide, hsq_term]
  simp only [inner_spacetimeBasisSpatial, inner_spacetimeBasisTime, one_mul,
    show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
    show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  have hlhs : (-1 : ℂ) * ((-4 * Real.pi ^ 2 * (ζ.fst 0) ^ 2 : ℝ) : ℂ) +
      (-1 : ℂ) * ((-4 * Real.pi ^ 2 * (ζ.fst 1) ^ 2 : ℝ) : ℂ) +
      (-1 : ℂ) * ((-4 * Real.pi ^ 2 * (ζ.fst 2) ^ 2 : ℝ) : ℂ) +
      ((-4 * Real.pi ^ 2 * ζ.snd ^ 2 : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2 * ((ζ.fst 0 ^ 2 + ζ.fst 1 ^ 2 + ζ.fst 2 ^ 2) - ζ.snd ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hlhs, Complex.ofReal_eq_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]; have : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  constructor <;> intro h <;> nlinarith

private lemma waveFrontSet_euclPointSourceDist_char_or_axis (p : E3)
    {z ζ : Spacetime 3} (hwf : (z, ζ) ∈ (euclPointSourceDist p).waveFrontSet) :
    (z, ζ) ∈ sourceAxisWaveFront p ∨ (ζ ≠ 0 ∧ ζ.snd ^ 2 = ‖ζ.fst‖ ^ 2) := by
  have hsub := Distribution.waveFrontSet_subset_constDiffOp_union_charSet
    (k := fun _ : Fin 4 ↦ 2) (m := 2) (s := Finset.univ)
    (v := fun m (_ : Fin 2) ↦ if h : m.val < 3 then spacetimeBasisSpatial ⟨m.val, h⟩
      else spacetimeBasisTime)
    (c := fun m ↦ if m.val < 3 then (-1 : ℂ) else 1) (fun _ _ ↦ le_rfl)
    (euclPointSourceDist p) hwf
  rw [euclWaveConstDiffOp_eq, acousticWaveOpDist_euclPointSourceDist,
    Distribution.waveFrontSet_smul (by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0)),
    waveFrontSet_pointSourceImpulse] at hsub
  rcases hsub with hax | hch
  · exact Or.inl hax
  · rw [Distribution.mem_constDiffCharSet_iff, euclWavePrincipalSymbol_eq_zero_iff] at hch
    exact Or.inr ⟨hch.2.1, hch.2.2⟩

private lemma isSmoothNear_euclPointSourceDist_interior (p : E3) {z : Spacetime 3}
    (hint : ‖z.fst - p‖ < z.snd) (hne : z.fst ≠ p) :
    (euclPointSourceDist p).IsSmoothNear z := by
  let U : Set (Spacetime 3) := {w | ‖w.fst - p‖ < w.snd ∧ w.fst ≠ p}
  have hcnorm : Continuous (fun w : Spacetime 3 ↦ ‖w.fst - p‖) :=
    continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const)
  have hUo : IsOpen U := (isOpen_lt hcnorm (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
    (isClosed_singleton.preimage (WithLp.fstL 2 ℝ E3 ℝ).continuous).isOpen_compl
  have hf : ContDiffOn ℝ ∞ (fun w : Spacetime 3 ↦ ((‖w.fst - p‖)⁻¹ : ℂ)) U := fun w hw ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun w : Spacetime 3 ↦ (‖w.fst - p‖)⁻¹) w :=
      ((((WithLp.fstL 2 ℝ E3 ℝ).contDiff.contDiffAt.sub contDiffAt_const).norm ℝ
        (sub_ne_zero.mpr hw.2)).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.2)))
    have h2 : ContDiffAt ℝ ∞ (fun w : Spacetime 3 ↦ (((‖w.fst - p‖)⁻¹ : ℝ) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w h1
    simpa only [Complex.ofReal_inv] using h2.contDiffWithinAt
  refine ⟨U, hUo, subset_univ _, ⟨hint, hne⟩, fun w ↦ ((‖w.fst - p‖)⁻¹ : ℂ), hf, fun φ hφ ↦ ?_⟩
  rw [euclPointSourceDist_apply]; refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ tsupport φ
  · simp [Complex.real_smul, euclPointSourceFun_apply, (hφ hw).1.le]
  · simp [image_eq_zero_of_notMem_tsupport hw]

private lemma isVanishingOn_timeDeriv_euclPointSourceDist_cone (p : E3) :
    IsVanishingOn (∂_{spacetimeBasisTime (n := 3)} (euclPointSourceDist p) :
      𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) {w : Spacetime 3 | ‖w.fst - p‖ < w.snd} := by
  intro φ hφ
  rw [lineDerivOp_apply_apply, map_neg, neg_eq_zero, euclPointSourceDist_apply]
  have hcast : (∫ z : Spacetime 3, ((∂_{spacetimeBasisTime (n := 3)} φ) z : ℂ) *
      (euclPointSourceFun p z : ℂ)) = ((∫ z : Spacetime 3,
      (∂_{spacetimeBasisTime (n := 3)} φ) z * euclPointSourceFun p z : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [hcast, Complex.ofReal_eq_zero, polar_integral_euclPointSourceFun p]
  have h0 : EqOn (fun r : ℝ ↦ r * ∫ t in Ici r,
      sphericalMean (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) r p)
      0 (Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only [Pi.zero_apply]
    obtain ⟨R₁, _, hφ₁_zero⟩ :=
      exists_spacetime_support_bound (∂_{spacetimeBasisTime (n := 3)} φ) p
    let M : ℝ → ℝ := fun t ↦ sphericalMean (fun y ↦ φ (toLp 2 (y, t))) r p
    obtain ⟨R₀, _, hφ₀_zero⟩ := exists_spacetime_support_bound φ p
    have hM_tend : Tendsto M atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop R₀] with t ht
      dsimp only [M]; rw [sphericalMean_eq_integral]
      have hθ0 : ∀ θ : sphere (0 : E3) 1, φ (toLp 2 (p + r • (θ : E3), t)) = 0 :=
        fun θ ↦ hφ₀_zero _ t (Or.inr (ht.trans_le (le_abs_self t)))
      simp [hθ0]
    have hM_r : M r = 0 := by
      dsimp only [M]; rw [sphericalMean_eq_integral]
      have hθ0 : ∀ θ : sphere (0 : E3) 1, φ (toLp 2 (p + r • (θ : E3), r)) = 0 := fun θ ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          have hlt : ‖(toLp 2 (p + r • (θ : E3), r)).fst - p‖ <
              (toLp 2 (p + r • (θ : E3), r)).snd := hφ hmem
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, add_sub_cancel_left, norm_smul,
            norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le] at hlt
          exact lt_irrefl r hlt
      simp [hθ0]
    have hg_sm : ContDiff ℝ ∞ (Function.uncurry fun (y : E3) (t : ℝ) ↦
        (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) :=
      (∂_{spacetimeBasisTime (n := 3)} φ).contDiff.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff
    have hM'_sm : ContDiff ℝ ∞ (fun t ↦ sphericalMean
        (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) r p) :=
      (contDiff_sphericalMean_uncurry hg_sm p).comp
        ((contDiff_const (c := r)).prodMk contDiff_id)
    have hM'_int : IntegrableOn (fun t ↦ sphericalMean
        (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) r p) (Ioi r) := by
      refine (hM'_sm.continuous.integrable_of_hasCompactSupport ?_).integrableOn
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₁) (b := R₁))
        fun t ht ↦ ?_
      rw [Function.mem_support] at ht; by_contra hout; apply ht
      rw [sphericalMean_eq_integral]
      have habs : R₁ < |t| := by rwa [mem_Icc, ← abs_le, not_le] at hout
      have hθ0 : ∀ θ : sphere (0 : E3) 1,
          (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (p + r • (θ : E3), t)) = 0 :=
        fun θ ↦ hφ₁_zero _ t (Or.inr habs)
      simp [hθ0]
    have hint_eq : (∫ t in Ioi r,
        sphericalMean (fun y ↦ (∂_{spacetimeBasisTime (n := 3)} φ) (toLp 2 (y, t))) r p) =
        0 - M r :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ ↦ hasDerivAt_sphericalMean_time φ p r t) hM'_int hM_tend
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hint_eq, hM_r, sub_self, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp

private lemma snd_eq_zero_of_mem_waveFrontSet_cone_interior (p : E3)
    {z ζ : Spacetime 3} (hint : ‖z.fst - p‖ < z.snd)
    (hwf : (z, ζ) ∈ (euclPointSourceDist p).waveFrontSet) : ζ.snd = 0 := by
  let W : Opens (Spacetime 3) :=
    ⟨{w | ‖w.fst - p‖ < w.snd},
      isOpen_lt (continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const))
        (WithLp.sndL 2 ℝ E3 ℝ).continuous⟩
  have hsub := Distribution.waveFrontSet_subset_constDiffOp_union_charSet
    (k := fun _ : Unit ↦ 1) (m := 1) (s := Finset.univ)
    (v := fun _ (_ : Fin 1) ↦ spacetimeBasisTime (n := 3)) (c := fun _ ↦ (1 : ℂ))
    (fun _ _ ↦ le_rfl) (euclPointSourceDist p) hwf
  have hop : Distribution.constDiffOp (k := fun _ : Unit ↦ 1) Finset.univ
      (fun _ (_ : Fin 1) ↦ spacetimeBasisTime (n := 3)) (fun _ ↦ (1 : ℂ))
      (euclPointSourceDist p) =
      ∂_{spacetimeBasisTime (n := 3)} (euclPointSourceDist p) := by
    rw [Distribution.constDiffOp_apply, Finset.univ_unique, Finset.sum_singleton, one_smul,
      iteratedLineDerivOp_succ_left, iteratedLineDerivOp_fin_zero]
  rw [hop] at hsub
  rcases hsub with hdt | hch
  · exfalso
    have hdisj := (Distribution.isVanishingOn_iff_disjoint_dsupport _ W.isOpen).mp
      (isVanishingOn_timeDeriv_euclPointSourceDist_cone p)
    exact Set.disjoint_left.mp hdisj hint
      ((Distribution.waveFrontSet_subset_dsupport _ hdt).1)
  · rw [Distribution.mem_constDiffCharSet_iff, Distribution.constDiffPrincipalSymbol_apply,
      show (Finset.univ.filter fun _ : Unit ↦ (1 : ℕ) = 1) = Finset.univ by simp,
      Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_one, one_mul,
      inner_spacetimeBasisTime] at hch
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hch.2.2).resolve_left h2pi)

private lemma timeDeriv_mul_norm_euclPointSourceDist_localFourier (p : E3)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχp : tsupport χ ⊆ {p}ᶜ)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) (η : Spacetime 3) :
    (∂_{spacetimeBasisTime (n := 3)} (Distribution.smulLeftCLM
      (contDiff_cutoff_mul_norm_sub p hχ hχp) (euclPointSourceDist p))).localFourier ψ η =
    ∫ x : E3, (χ x : ℂ) * ψ (toLp 2 (x, ‖x - p‖)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((⟪x, η.fst⟫_ℝ + ‖x - p‖ * η.snd : ℝ) : ℂ)) := by
  let hg := contDiff_cutoff_mul_norm_sub p hχ hχp
  set Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (contDiff_fourierAtom η) ψ
  have hΦ_apply : ∀ z : Spacetime 3, Φ z = ψ z * fourierAtom η z := fun _ ↦ rfl
  rw [Distribution.localFourier_eq _ ψ (ψ := Φ) (fun z ↦ by
      simp [Φ, TestFunction.bilinLeftCLM_apply, fourierAtom_eq_fourierChar, -fourierAtom_apply]),
    Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_smulLeftCLM]
  let Ψ := TestFunction.smulLeftCLM hg (∂_{spacetimeBasisTime (n := 3)} Φ)
  have hloc :=
    (locallyIntegrable_euclPointSourceFun p).locallyIntegrableOn (⊤ : Opens (Spacetime 3))
  rw [euclPointSourceDist_def, Distribution.complexPairing_ofFun hloc Ψ]
  have hΨ_re : ∀ x t, -(Ψ (toLp 2 (x, t)) * (euclPointSourceFun p (toLp 2 (x, t)) : ℂ)) =
      if ‖x - p‖ ≤ t then
        -(χ x : ℂ) * (∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t))
      else 0 :=
    fun x t ↦ by
    dsimp only [Ψ]; rw [TestFunction.smulLeftCLM_apply, euclPointSourceFun_apply, Complex.real_smul]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    by_cases hx : x = p
    · subst hx; simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hχp hm rfl]
    · have hnorm_ne : (‖x - p‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
      by_cases hle : ‖x - p‖ ≤ t
      · simp only [hle, ↓reduceIte]; push_cast; field_simp [hnorm_ne]
      · simp only [hle, ↓reduceIte, Complex.ofReal_zero, mul_zero, neg_zero]
  let G : E3 × ℝ → ℂ := fun q ↦ -(Ψ (toLp 2 q) * (euclPointSourceFun p (toLp 2 q) : ℂ))
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ
  have hG_int : Integrable G (volume.prod volume) := by
    have hsp_int : Integrable (fun z : Spacetime 3 ↦
        -(Ψ z * (euclPointSourceFun p z : ℂ))) volume := by
      have hre := Ψ.postcompCLM (𝕜 := ℝ) Complex.reCLM |>.integrable_smul hloc
      have him := Ψ.postcompCLM (𝕜 := ℝ) Complex.imCLM |>.integrable_smul hloc
      refine ((hre.add (him.const_mul Complex.I)).congr (Eventually.of_forall fun z ↦ ?_)).neg
      change (Ψ z).re * (euclPointSourceFun p z : ℂ) +
        Complex.I * ((Ψ z).im * (euclPointSourceFun p z : ℂ)) =
        Ψ z * (euclPointSourceFun p z : ℂ)
      conv_rhs => rw [← Complex.re_add_im (Ψ z)]
      ring
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hsp_int
  have htrans_G : (∫ z : Spacetime 3, G (e z)) = ∫ q : E3 × ℝ, G q ∂(volume.prod volume) :=
    hmp.integral_comp e.measurableEmbedding G
  rw [← integral_neg, show (∫ z : Spacetime 3, -(Ψ z *
    (euclPointSourceFun p z : ℂ))) = ∫ z, G (e z) from rfl, htrans_G,
    MeasureTheory.integral_prod _ hG_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [G]
  simp_rw [hΨ_re x]
  have hcongr_ind : (fun t : ℝ ↦ if ‖x - p‖ ≤ t then
      -(χ x : ℂ) * (∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t)) else 0) =
      (Ici ‖x - p‖).indicator (fun t ↦
        -(χ x : ℂ) * (∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t))) :=
    funext fun t ↦ by by_cases ht : ‖x - p‖ ≤ t <;> simp [ht]
  rw [hcongr_ind, integral_indicator measurableSet_Ici, integral_const_mul,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  let f : ℝ → ℂ := fun t ↦ Φ (toLp 2 (x, t))
  have hf_sm : ContDiff ℝ ∞ f := Φ.contDiff.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f ((∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t))) t :=
    fun t ↦ by
      have hd := Φ.contDiff.differentiable (by simp) (toLp 2 (x, t))
      have hγ : HasDerivAt (fun r : ℝ ↦ toLp 2 (x, r)) spacetimeBasisTime t :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
      refine (hd.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
      rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hf_cpt : HasCompactSupport f := by
    obtain ⟨B, hB⟩ :=
      Φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (toLp 2 (x, (0 : ℝ)))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
      fun t ht ↦ ?_
    have hmem : ‖toLp 2 (x, t) - toLp 2 (x, (0 : ℝ))‖ ≤ B := by
      simpa only [mem_closedBall, dist_eq_norm] using hB (subset_tsupport Φ ht)
    have hsnd : |t| ≤ ‖toLp 2 (x, t) - toLp 2 (x, (0 : ℝ))‖ := by
      have h := @WithLp.norm_snd_le (2 : ℝ≥0∞) E3 ℝ _ _ _ (toLp 2 (x, t) - toLp 2 (x, (0 : ℝ)))
      simpa [Real.norm_eq_abs] using h
    rw [mem_Icc, ← abs_le]; exact hsnd.trans hmem
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hf_cpt.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop R] with s hs
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at h1; linarith [le_abs_self s]
  have hdf_int : IntegrableOn (fun t ↦ (∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t)))
      (Ioi ‖x - p‖) := by
    have heq : (fun t : ℝ ↦ (∂_{spacetimeBasisTime (n := 3)} Φ) (toLp 2 (x, t))) = deriv f :=
      funext fun t ↦ (hf_deriv t).deriv.symm
    rw [heq]
    exact ((hf_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      hf_cpt.deriv).integrableOn
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hf_deriv t) hdf_int hf_tend,
    zero_sub, mul_neg, neg_mul, neg_neg]
  dsimp only [f]; rw [hΦ_apply, fourierAtom_apply, WithLp.prod_inner_apply]
  have hreal_in : ⟪(toLp 2 (x, ‖x - p‖)).fst, η.fst⟫_ℝ +
      ⟪(toLp 2 (x, ‖x - p‖)).snd, η.snd⟫_ℝ = ⟪x, η.fst⟫_ℝ + ‖x - p‖ * η.snd := by
    change ⟪x, η.fst⟫_ℝ + η.snd * ‖x - p‖ = ⟪x, η.fst⟫_ℝ + ‖x - p‖ * η.snd; ring
  change (χ x : ℂ) * (ψ (toLp 2 (x, ‖x - p‖)) * Complex.exp (-2 * Real.pi * Complex.I *
    ((⟪(toLp 2 (x, ‖x - p‖)).fst, η.fst⟫_ℝ +
      ⟪(toLp 2 (x, ‖x - p‖)).snd, η.snd⟫_ℝ : ℝ) : ℂ))) = _
  rw [hreal_in]; ring

private lemma contDiffOn_uncurry_iterate_nonstationaryPhaseOp
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Set P} (hW : IsOpen W) {U : Set E3} (hU : IsOpen U)
    {ϕ : P → E3 → ℝ} (hϕ : ContDiffOn ℝ ∞ (Function.uncurry ϕ) (W ×ˢ U))
    (hgrad : ∀ θ ∈ W, ∀ x ∈ U, ∇ (ϕ θ) x ≠ 0)
    {u : P → E3 → ℂ} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (W ×ˢ univ))
    {K : Set E3} (hKc : IsClosed K) (hKU : K ⊆ U) (hsupp : ∀ θ ∈ W, tsupport (u θ) ⊆ K) :
    ∀ N : ℕ, ContDiffOn ℝ ∞
      (fun q : P × E3 ↦ ((Microlocal.nonstationaryPhaseOp (ϕ q.1))^[N] (u q.1)) q.2)
      (W ×ˢ univ) := by
  have hg_joint : ContDiffOn ℝ ∞ (fun q : P × E3 ↦ ∇ (ϕ q.1) q.2) (W ×ˢ U) :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_fderiv_snd_of_isOpen hW hU hϕ)
  have hX_joint : ContDiffOn ℝ ∞ (fun q : P × E3 ↦ Microlocal.phaseVectorField (ϕ q.1) q.2)
      (W ×ˢ U) := ((hg_joint.norm_sq ℝ).inv fun q hq ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad q.1 hq.1 q.2 hq.2))).smul hg_joint
  have hdiv_joint : ContDiffOn ℝ ∞ (fun q : P × E3 ↦ -(LinearMap.trace ℝ E3
      (fderiv ℝ (Microlocal.phaseVectorField (ϕ q.1)) q.2 : E3 →ₗ[ℝ] E3))) (W ×ˢ U) := by
    simpa only [Function.comp_def, traceCLM_apply] using
      ((traceCLM ℝ E3).contDiff.comp_contDiffOn
        (contDiffOn_fderiv_snd_of_isOpen hW hU hX_joint)).neg
  intro N; induction N with
  | zero => exact hu
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    let vk : P → E3 → ℂ := fun θ x ↦ ((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] (u θ)) x
    have hvk_tsupp : ∀ θ ∈ W, tsupport (vk θ) ⊆ K := fun θ hθ ↦
      (Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset (ϕ θ) (u θ) k).trans (hsupp θ hθ)
    have hDvk : ContDiffOn ℝ ∞ (fun q : P × E3 ↦ fderiv ℝ (vk q.1) q.2) (W ×ˢ univ) := by
      exact contDiffOn_fderiv_snd_of_isOpen hW isOpen_univ ih
    refine fun q hq ↦ ?_
    by_cases hqU : q.2 ∈ U
    · have hnhd : W ×ˢ U ∈ 𝓝 q := (hW.prod hU).mem_nhds ⟨hq.1, hqU⟩
      have hnhd_univ : W ×ˢ (univ : Set E3) ∈ 𝓝 q := (hW.prod isOpen_univ).mem_nhds hq
      have ht1 : ContDiffAt ℝ ∞ (fun r : P × E3 ↦
          (-(LinearMap.trace ℝ E3
            (fderiv ℝ (Microlocal.phaseVectorField (ϕ r.1)) r.2 : E3 →ₗ[ℝ] E3))) • vk r.1 r.2) q :=
        (hdiv_joint.contDiffAt hnhd).smul (ih.contDiffAt hnhd_univ)
      have ht2 : ContDiffAt ℝ ∞ (fun r : P × E3 ↦
          fderiv ℝ (vk r.1) r.2 (Microlocal.phaseVectorField (ϕ r.1) r.2)) q :=
        (hDvk.contDiffAt hnhd_univ).clm_apply (hX_joint.contDiffAt hnhd)
      have hstep := ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ
        ).contDiff.contDiffAt.comp q (ht1.sub ht2)
      exact hstep.contDiffWithinAt
    · have hqK : q.2 ∉ K := fun hm ↦ hqU (hKU hm)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [(hW.prod hKc.isOpen_compl).mem_nhds ⟨hq.1, hqK⟩] with r hr
      have hr_not : r.2 ∉ tsupport (vk r.1) := fun hm ↦ hr.2 (hvk_tsupp r.1 hr.1 hm)
      have hv0 : vk r.1 r.2 = 0 := image_eq_zero_of_notMem_tsupport hr_not
      have hdf0 : fderiv ℝ (vk r.1) r.2 = 0 := fderiv_of_notMem_tsupport ℝ hr_not
      change Microlocal.nonstationaryPhaseOp (ϕ r.1) (vk r.1) r.2 = 0
      rw [Microlocal.nonstationaryPhaseOp_apply, Microlocal.transposeVecFieldOp_apply, hv0, hdf0]
      simp

private lemma cone_uniform_decay_oscillatoryPhaseIntegral
    {W : Set (Spacetime 3)} (hW : IsOpen W) {U : Set E3} (hU : IsOpen U)
    {ϕ : Spacetime 3 → E3 → ℝ} (hϕ : ContDiffOn ℝ ∞ (Function.uncurry ϕ) (W ×ˢ U))
    (hgrad : ∀ θ ∈ W, ∀ x ∈ U, ∇ (ϕ θ) x ≠ 0)
    {u : E3 → ℂ} (hu : ContDiff ℝ ∞ u) {K : Set E3} (hKc : IsCompact K) (hKU : K ⊆ U)
    (hsupp : tsupport u ⊆ K) {Kθ : Set (Spacetime 3)} (hKθc : IsCompact Kθ)
    (hKθW : Kθ ⊆ W) (N : ℕ) :
    ∃ C : ℝ, ∀ θ ∈ Kθ, ∀ w : ℝ, 0 < w →
      (1 + w) ^ N * ‖Microlocal.oscillatoryPhaseIntegral (ϕ θ) u w‖ ≤ C := by
  have hu_joint : ContDiffOn ℝ ∞ (Function.uncurry fun _ : Spacetime 3 ↦ u) (W ×ˢ univ) :=
    (hu.comp contDiff_snd).contDiffOn
  have hit_joint := contDiffOn_uncurry_iterate_nonstationaryPhaseOp hW hU hϕ hgrad hu_joint
    hKc.isClosed hKU (fun _ _ ↦ hsupp)
  have hbound_k : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ θ ∈ Kθ,
      ∫ x : E3, ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖ ≤ Mk := fun k ↦ by
    have hcont : ContinuousOn
        (fun q : Spacetime 3 × E3 ↦
          ‖((Microlocal.nonstationaryPhaseOp (ϕ q.1))^[k] u) q.2‖)
        (Kθ ×ˢ K) :=
      continuous_norm.comp_continuousOn ((hit_joint k).continuousOn.mono
        (Set.prod_mono hKθW (subset_univ K)))
    obtain ⟨B, hB⟩ := (hKθc.prod hKc).exists_bound_of_continuousOn hcont
    let MB := max 0 B
    refine ⟨MB * volume.real K, by positivity, fun θ hθ ↦ ?_⟩
    have hts_k : tsupport ((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) ⊆ K :=
      (Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset (ϕ θ) u k).trans hsupp
    have heq_set : ∫ x : E3, ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖ =
        ∫ x in K, ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hts_k hm)]).symm
    rw [heq_set]
    have hconst_int : IntegrableOn (fun _ : E3 ↦ MB) K volume :=
      integrableOn_const (hs := hKc.measure_lt_top.ne) (hC := by simp)
    have hfn_int : IntegrableOn
        (fun x : E3 ↦ ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖) K volume :=
      (Microlocal.contDiff_iterate_nonstationaryPhaseOp hU
        (hϕ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨hKθW hθ, hx⟩)
        (hgrad θ (hKθW hθ)) hu (hsupp.trans hKU) k
        ).continuous.norm.continuousOn.integrableOn_compact hKc
    calc ∫ x in K, ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖
        ≤ ∫ _ in K, MB := setIntegral_mono_on hfn_int hconst_int hKc.measurableSet fun x hx ↦ by
          have hb1 : ‖((Microlocal.nonstationaryPhaseOp (ϕ θ))^[k] u) x‖ ≤ B := by
            simpa only [Real.norm_eq_abs, abs_norm] using hB (θ, x) ⟨hθ, hx⟩
          exact hb1.trans (le_max_right 0 B)
      _ = MB * volume.real K := by simp [mul_comm]
  obtain ⟨M₀, _, hM₀⟩ := hbound_k 0; obtain ⟨MN, _, hMN⟩ := hbound_k N
  refine ⟨(2 : ℝ) ^ N * max M₀ MN, fun θ hθ w hw ↦ ?_⟩
  have hϕθ_sm : ContDiffOn ℝ ∞ (ϕ θ) U :=
    hϕ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨hKθW hθ, hx⟩
  by_cases hw1 : w ≤ 1
  · calc (1 + w) ^ N * ‖Microlocal.oscillatoryPhaseIntegral (ϕ θ) u w‖
        ≤ (2 : ℝ) ^ N * ∫ x : E3, ‖u x‖ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
            (Microlocal.norm_oscillatoryPhaseIntegral_le_integral_norm (ϕ θ) u w)
            (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ N * M₀ := mul_le_mul_of_nonneg_left (hM₀ θ hθ) (by positivity)
      _ ≤ (2 : ℝ) ^ N * max M₀ MN := mul_le_mul_of_nonneg_left (le_max_left M₀ MN) (by positivity)
  · push Not at hw1
    have hhi := Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le hU hϕθ_sm
      (hgrad θ (hKθW hθ)) hu (HasCompactSupport.of_support_subset_isCompact hKc
        ((subset_tsupport u).trans hsupp)) (hsupp.trans hKU) N hw.ne'
    rw [abs_of_pos hw] at hhi
    calc (1 + w) ^ N * ‖Microlocal.oscillatoryPhaseIntegral (ϕ θ) u w‖
        ≤ (2 * w) ^ N * ‖Microlocal.oscillatoryPhaseIntegral (ϕ θ) u w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) N)
            (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (w ^ N * ‖Microlocal.oscillatoryPhaseIntegral (ϕ θ) u w‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ N * MN :=
          mul_le_mul_of_nonneg_left (hhi.trans (hMN θ hθ)) (by positivity)
      _ ≤ (2 : ℝ) ^ N * max M₀ MN := mul_le_mul_of_nonneg_left (le_max_right M₀ MN) (by positivity)

private lemma cone_ray_unit_mem_closedBall {θ₀ η : Spacetime 3} {δθ : ℝ}
    (hθ₀_norm : ‖θ₀‖ = 1) (hδ_half : δθ ≤ 1 / 2)
    (hη : η ∈ ⋃ t ∈ Ioi (0 : ℝ), (t • ·) ⁻¹' ball θ₀ δθ) :
    η ≠ 0 ∧ ‖η‖⁻¹ • η ∈ closedBall θ₀ (2 * δθ) := by
  simp only [mem_iUnion, mem_preimage] at hη
  obtain ⟨t, ht, htη⟩ := hη
  have hη_ne : η ≠ 0 := by
    rintro rfl; rw [smul_zero, mem_ball, dist_zero_left, hθ₀_norm] at htη; linarith
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  refine ⟨hη_ne, ?_⟩
  rw [mem_ball, dist_eq_norm] at htη; rw [mem_closedBall, dist_eq_norm]
  have habs : |t * ‖η‖ - 1| ≤ ‖t • η - θ₀‖ := by
    have h1 := abs_norm_sub_norm_le (t • η) θ₀
    rwa [norm_smul, Real.norm_of_nonneg ht.le, hθ₀_norm] at h1
  have hsplit : ‖η‖⁻¹ • η - θ₀ = (1 - t * ‖η‖) • (‖η‖⁻¹ • η) + (t • η - θ₀) := by
    rw [sub_smul, one_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hη_pos.ne', mul_one]; abel
  calc ‖‖η‖⁻¹ • η - θ₀‖
      ≤ ‖(1 - t * ‖η‖) • (‖η‖⁻¹ • η)‖ + ‖t • η - θ₀‖ := hsplit ▸ norm_add_le _ _
    _ = |t * ‖η‖ - 1| + ‖t • η - θ₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le),
          inv_mul_cancel₀ hη_pos.ne', mul_one, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ 2 * δθ := by linarith

private lemma gradient_cone_phase (p : E3) (θ : Spacetime 3) {x : E3} (hxp : x ≠ p) :
    ∇ (fun y : E3 ↦ -2 * Real.pi * (⟪y, θ.fst⟫_ℝ + ‖y - p‖ * θ.snd)) x =
      (-2 * Real.pi) • (θ.fst + θ.snd • (‖x - p‖⁻¹ • (x - p))) := by
  have h1 : HasGradientAt (fun y : E3 ↦ ⟪y, θ.fst⟫_ℝ) θ.fst x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd0 : HasFDerivAt (fun y : E3 ↦ ⟪θ.fst, y⟫_ℝ) (innerSL ℝ θ.fst) x :=
      (innerSL ℝ θ.fst).hasFDerivAt (x := x)
    have hfun_eq : (fun y : E3 ↦ ⟪θ.fst, y⟫_ℝ) = fun y : E3 ↦ ⟪y, θ.fst⟫_ℝ :=
      funext fun y ↦ real_inner_comm y θ.fst
    rw [hfun_eq] at hd0
    exact hd0.congr_fderiv (by ext v; simp)
  have h2 : HasGradientAt (fun y : E3 ↦ ‖y - p‖) (‖x - p‖⁻¹ • (x - p)) x := by
    have hsq_ne : ‖x - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp))
    have hg2 := HasDerivAt.comp_hasGradientAt (g := fun y : E3 ↦ ‖y - p‖ ^ 2)
      (Real.hasDerivAt_sqrt hsq_ne) (hasGradientAt_norm_sq_sub p x)
    have hfun : (Real.sqrt ∘ fun y : E3 ↦ ‖y - p‖ ^ 2) = fun y ↦ ‖y - p‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hg2
    convert hg2 using 1
    rw [smul_smul]; congr 1
    have hne_n : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp)
    change ‖x - p‖⁻¹ = (1 / (2 * ‖x - p‖)) * (2 : ℝ); field_simp [hne_n]
  have h3 : HasGradientAt (fun y : E3 ↦ -2 * Real.pi * (⟪y, θ.fst⟫_ℝ + ‖y - p‖ * θ.snd))
      ((-2 * Real.pi) • (θ.fst + θ.snd • (‖x - p‖⁻¹ • (x - p)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
    have h2s : HasFDerivAt (fun y : E3 ↦ ‖y - p‖ * θ.snd)
        (θ.snd • (toDual ℝ E3) (‖x - p‖⁻¹ • (x - p))) x := by
      have h2c : HasFDerivAt (fun y : E3 ↦ θ.snd * ‖y - p‖)
          (θ.snd • (toDual ℝ E3) (‖x - p‖⁻¹ • (x - p))) x := h2.fun_const_smul θ.snd
      have hfn : (fun y : E3 ↦ θ.snd * ‖y - p‖) = fun y : E3 ↦ ‖y - p‖ * θ.snd :=
        funext fun y ↦ mul_comm _ _
      rwa [hfn] at h2c
    have hsum : HasFDerivAt (fun y : E3 ↦ ⟪y, θ.fst⟫_ℝ + ‖y - p‖ * θ.snd)
        ((toDual ℝ E3) (θ.fst + θ.snd • (‖x - p‖⁻¹ • (x - p)))) x :=
      (h1.fun_add h2s).congr_fderiv (by simp [map_add, map_smul])
    exact (hsum.fun_const_smul (-2 * Real.pi)).congr_fderiv (by simp [map_smul])
  exact h3.gradient

private lemma isMicrolocallySmoothAt_cone_surface_nonstationary (p x₀ : E3) (hx₀ : x₀ ≠ p)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχp : tsupport χ ⊆ {p}ᶜ)
    {ζ₀ : Spacetime 3} (hζ₀ : ζ₀ ≠ 0)
    (hnonstat : ζ₀.fst + ζ₀.snd • (‖x₀ - p‖⁻¹ • (x₀ - p)) ≠ 0) :
    (∂_{spacetimeBasisTime (n := 3)} (Distribution.smulLeftCLM
      (contDiff_cutoff_mul_norm_sub p hχ hχp) (euclPointSourceDist p))).IsMicrolocallySmoothAt
      (toLp 2 (x₀, ‖x₀ - p‖)) ζ₀ := by
  let hg := contDiff_cutoff_mul_norm_sub p hχ hχp
  set z₀ : Spacetime 3 := toLp 2 (x₀, ‖x₀ - p‖); set ω₀ : E3 := ‖x₀ - p‖⁻¹ • (x₀ - p)
  set θ₀ : Spacetime 3 := ‖ζ₀‖⁻¹ • ζ₀; have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    dsimp only [θ₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ₀_pos.le),
      inv_mul_cancel₀ hζ₀_pos.ne']
  have hgrad₀_ne : θ₀.fst + θ₀.snd • ω₀ ≠ 0 := by
    have hsm : θ₀.fst + θ₀.snd • ω₀ = ‖ζ₀‖⁻¹ • (ζ₀.fst + ζ₀.snd • ω₀) := by
      dsimp only [θ₀]; rw [WithLp.smul_fst, WithLp.smul_snd, smul_add, smul_eq_mul, mul_smul]
    rw [hsm]; exact smul_ne_zero (inv_ne_zero hζ₀_pos.ne') hnonstat
  let Fgrad : Spacetime 3 × E3 → E3 :=
    fun q ↦ q.1.fst + q.1.snd • (‖q.2 - p‖⁻¹ • (q.2 - p))
  have hFgrad_cont : ContinuousOn Fgrad (univ ×ˢ ({p}ᶜ : Set E3)) := by
    refine (((WithLp.fstL 2 ℝ E3 ℝ).continuous.comp continuous_fst).continuousOn).add ?_
    refine (((WithLp.sndL 2 ℝ E3 ℝ).continuous.comp continuous_fst).continuousOn).smul ?_
    exact ((continuous_norm.comp (continuous_snd.sub continuous_const)).continuousOn.inv₀
      fun q (hq : q ∈ univ ×ˢ ({p}ᶜ : Set E3)) ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq.2)).smul
      (continuous_snd.sub continuous_const).continuousOn
  have hopen_ne : IsOpen ((univ ×ˢ ({p}ᶜ : Set E3)) ∩ Fgrad ⁻¹' ({0}ᶜ : Set E3)) :=
    hFgrad_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_compl_singleton)
      isOpen_compl_singleton
  obtain ⟨εθ, hεθ, εx, hεx, hprod_sub⟩ :=
    mem_nhds_prod_iff.mp (hopen_ne.mem_nhds ⟨⟨trivial, hx₀⟩, hgrad₀_ne⟩)
  obtain ⟨rθ, hrθ_pos, hrθ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀
    (mem_interior_iff_mem_nhds.mpr hεθ)
  obtain ⟨rx, hrx_pos, hrx_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀
    (mem_interior_iff_mem_nhds.mpr hεx)
  let δθ := min (rθ / 4) (1 / 2); have hδθ_pos : 0 < δθ := lt_min (by positivity) (by norm_num)
  let δx := min (rx / 2) (‖x₀ - p‖ / 2)
  have hδx_pos : 0 < δx := lt_min (half_pos hrx_pos)
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)))
  let W : Set (Spacetime 3) := ball θ₀ rθ; let U : Set E3 := ball x₀ (3 * δx / 2)
  have hUW_sub : W ×ˢ U ⊆ (univ ×ˢ ({p}ᶜ : Set E3)) ∩ Fgrad ⁻¹' ({0}ᶜ : Set E3) := by
    refine (Set.prod_mono (hrθ_sub.trans interior_subset) ?_).trans hprod_sub
    exact (ball_subset_ball (by have : δx ≤ rx / 2 := min_le_left _ _; linarith)).trans
      (hrx_sub.trans interior_subset)
  let fB : ContDiffBump z₀ := ⟨δx / 2, δx, half_pos hδx_pos, half_lt_self hδx_pos⟩
  let ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ) :=
    ⟨fun z ↦ (fB z : ℂ), Complex.ofRealCLM.contDiff.comp fB.contDiff,
      fB.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
  have hψz₀ : ψ z₀ ≠ 0 := by
    change (fB z₀ : ℂ) ≠ 0
    rw [fB.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Complex.ofReal_one]
    exact one_ne_zero
  let u : E3 → ℂ := fun x ↦ (χ x : ℂ) * ψ (toLp 2 (x, ‖x - p‖))
  have hu_tsupp : tsupport u ⊆ closedBall x₀ δx := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    have hψ_ne : fB (toLp 2 (x, ‖x - p‖)) ≠ 0 := fun h0 ↦ hx <| by
      change (χ x : ℂ) * (fB (toLp 2 (x, ‖x - p‖)) : ℂ) = 0; simp [h0]
    have hball_z : toLp 2 (x, ‖x - p‖) ∈ ball z₀ δx := by
      have hm := Function.mem_support.mpr hψ_ne; rwa [fB.support_eq] at hm
    rw [mem_ball, dist_eq_norm] at hball_z; rw [mem_closedBall, dist_eq_norm]
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (x, ‖x - p‖) - z₀)
    have hf : (toLp 2 (x, ‖x - p‖) - z₀).fst = x - x₀ := rfl
    have hfst_le : ‖x - x₀‖ ≤ ‖toLp 2 (x, ‖x - p‖) - z₀‖ := by
      nlinarith [norm_nonneg (x - x₀), norm_nonneg (toLp 2 (x, ‖x - p‖) - z₀),
        sq_nonneg ‖(toLp 2 (x, ‖x - p‖) - z₀).snd‖, hf ▸ hsq]
    exact hfst_le.trans hball_z.le
  have hKU : closedBall x₀ δx ⊆ U := closedBall_subset_ball (by linarith)
  have hu_sm : ContDiff ℝ ∞ u := by
    refine contDiff_of_tsupport_subset_open isOpen_ball ?_ (hu_tsupp.trans hKU)
    intro x (hxU : x ∈ U)
    have hq_mem : (θ₀, x) ∈ W ×ˢ U := ⟨mem_ball_self hrθ_pos, hxU⟩
    have hxp : x ≠ p := (hUW_sub hq_mem).1.2
    have hnorm_sm : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y - p‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxp)
    exact ((Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
      (ψ.contDiff.contDiffAt.comp x
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.contDiffAt.comp x
          (contDiffAt_id.prodMk hnorm_sm)))).contDiffWithinAt
  let ϕ : Spacetime 3 → E3 → ℝ :=
    fun θ x ↦ -2 * Real.pi * (⟪x, θ.fst⟫_ℝ + ‖x - p‖ * θ.snd)
  have hϕ_joint : ContDiffOn ℝ ∞ (Function.uncurry ϕ) (W ×ˢ U) := by
    intro q hq
    have hxp : q.2 ≠ p := (hUW_sub hq).1.2
    have hnorm_sm : ContDiffAt ℝ ∞ (fun r : Spacetime 3 × E3 ↦ ‖r.2 - p‖) q :=
      (contDiffAt_snd.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxp)
    have h1 : ContDiffAt ℝ ∞ (fun r : Spacetime 3 × E3 ↦ ⟪r.2, r.1.fst⟫_ℝ) q :=
      contDiffAt_snd.inner ℝ ((WithLp.fstL 2 ℝ E3 ℝ).contDiff.contDiffAt.comp q contDiffAt_fst)
    have h2 : ContDiffAt ℝ ∞ (fun r : Spacetime 3 × E3 ↦ ‖r.2 - p‖ * r.1.snd) q :=
      hnorm_sm.mul ((WithLp.sndL 2 ℝ E3 ℝ).contDiff.contDiffAt.comp q contDiffAt_fst)
    exact (contDiffAt_const.mul (h1.add h2)).contDiffWithinAt
  have hϕ_grad : ∀ θ ∈ W, ∀ x ∈ U, ∇ (ϕ θ) x ≠ 0 := fun θ (hθ : θ ∈ W) x (hx : x ∈ U) ↦ by
    have hmem := hUW_sub (⟨hθ, hx⟩ : (θ, x) ∈ W ×ˢ U)
    rw [gradient_cone_phase p θ hmem.1.2]
    exact smul_ne_zero (by linarith [Real.pi_pos]) hmem.2
  let Γ : Set (Spacetime 3) := ⋃ t ∈ Ioi (0 : ℝ), (t • ·) ⁻¹' ball θ₀ δθ
  have hΓ_open : IsOpen Γ := isOpen_biUnion fun t _ ↦ isOpen_ball.preimage (continuous_const_smul t)
  have hζ₀_Γ : ζ₀ ∈ Γ := by
    simp only [Γ, mem_iUnion, mem_preimage]
    exact ⟨‖ζ₀‖⁻¹, inv_pos.mpr hζ₀_pos, mem_ball_self hδθ_pos⟩
  have hΓ_cone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ := fun s hs η hη ↦ by
    simp only [Γ, mem_iUnion, mem_preimage] at hη ⊢
    obtain ⟨t, ht, htη⟩ := hη
    exact ⟨t / s, div_pos ht hs, by rwa [smul_smul, div_mul_cancel₀ _ hs.ne']⟩
  have hη_unit : ∀ η ∈ Γ, η ≠ 0 ∧ ‖η‖⁻¹ • η ∈ closedBall θ₀ (2 * δθ) :=
    fun η hη ↦ cone_ray_unit_mem_closedBall hθ₀_norm (min_le_right _ _) hη
  have hKθW : closedBall θ₀ (2 * δθ) ⊆ W :=
    closedBall_subset_ball (by have : δθ ≤ rθ / 4 := min_le_left _ _; linarith)
  rw [Distribution.isMicrolocallySmoothAt_iff]
  refine ⟨ψ, hψz₀, Γ, hΓ_open, hζ₀_Γ, hΓ_cone, fun N ↦ ?_⟩
  obtain ⟨C, hC⟩ := cone_uniform_decay_oscillatoryPhaseIntegral isOpen_ball isOpen_ball
    hϕ_joint hϕ_grad hu_sm (isCompact_closedBall x₀ δx) hKU hu_tsupp
    (isCompact_closedBall θ₀ (2 * δθ)) hKθW N
  refine ⟨C, fun η hη ↦ ?_⟩; obtain ⟨hη_ne, hη_cb⟩ := hη_unit η hη
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  have hlf : (∂_{spacetimeBasisTime (n := 3)}
      (Distribution.smulLeftCLM hg (euclPointSourceDist p))).localFourier ψ η =
      Microlocal.oscillatoryPhaseIntegral (ϕ (‖η‖⁻¹ • η)) u ‖η‖ := by
    rw [timeDeriv_mul_norm_euclPointSourceDist_localFourier p hχ hχp ψ η,
      Microlocal.oscillatoryPhaseIntegral_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [u, ϕ]
    rw [WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
    have hexp : -2 * (Real.pi : ℂ) * Complex.I *
          (((⟪x, η.fst⟫_ℝ + ‖x - p‖ * η.snd : ℝ) : ℂ)) =
        Complex.I * (‖η‖ : ℂ) *
          ((-2 * Real.pi * (‖η‖⁻¹ * ⟪x, η.fst⟫_ℝ + ‖x - p‖ * (‖η‖⁻¹ * η.snd)) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hη_pos.ne']
    rw [hexp, mul_comm (Complex.exp _)]
  rw [hlf]; exact hC (‖η‖⁻¹ • η) hη_cb ‖η‖ hη_pos

private lemma waveFrontSet_euclPointSourceDist_subset (p : E3) :
    (euclPointSourceDist p).waveFrontSet ⊆
      euclNullConeWaveFront p ∪ sourceAxisWaveFront p := by
  rintro ⟨z, ζ⟩ hwf
  have hsupp : ‖z.fst - p‖ ≤ z.snd := by
    have hz := (Distribution.waveFrontSet_subset_dsupport _ hwf).1
    rwa [dsupport_euclPointSourceDist p] at hz
  rcases waveFrontSet_euclPointSourceDist_char_or_axis p hwf with hax | ⟨hζ_ne, hnull⟩
  · exact Or.inr hax
  · rcases hsupp.lt_or_eq with hint | hcone_eq
    · by_cases hzp : z.fst = p
      · have hτ0 := snd_eq_zero_of_mem_waveFrontSet_cone_interior p hint hwf
        have hz_pos : 0 < z.snd := (norm_nonneg _).trans_lt hint
        have hξ_ne : ζ.fst ≠ 0 := fun h0 ↦ hζ_ne <|
          (WithLp.equiv 2 (E3 × ℝ)).injective (Prod.ext h0 hτ0)
        exact Or.inr (mem_sourceAxisWaveFront_iff.mpr (Or.inr ⟨hzp, hz_pos, hξ_ne, hτ0⟩))
      · exfalso
        have hsing := Distribution.fst_image_waveFrontSet_subset_singularSupport
          (euclPointSourceDist p) ⟨(z, ζ), hwf, rfl⟩
        exact (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hsing).2
          (isSmoothNear_euclPointSourceDist_interior p hint hzp)
    · by_cases hzp : z.fst = p
      · have hsnd0 : z.snd = 0 := by rw [← hcone_eq, hzp, sub_self, norm_zero]
        have hz_eq : z = toLp 2 (p, 0) := (WithLp.equiv 2 (E3 × ℝ)).injective (Prod.ext hzp hsnd0)
        exact Or.inr (mem_sourceAxisWaveFront_iff.mpr (Or.inl ⟨hz_eq, hζ_ne⟩))
      · refine Or.inl ?_
        set x₀ := z.fst; have ht₀_pos : 0 < ‖x₀ - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
        have hz_eq : z = toLp 2 (x₀, ‖x₀ - p‖) :=
          (WithLp.equiv 2 (E3 × ℝ)).injective (Prod.ext rfl hcone_eq.symm)
        have hτ_ne : ζ.snd ≠ 0 := fun h0 ↦ hζ_ne <| by
          have hξ0 : ζ.fst = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ζ.fst])
          exact (WithLp.equiv 2 (E3 × ℝ)).injective (Prod.ext hξ0 h0)
        set ω₀ : E3 := ‖x₀ - p‖⁻¹ • (x₀ - p)
        have hω₀_sph : ω₀ ∈ sphere (0 : E3) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₀_pos.le),
            inv_mul_cancel₀ ht₀_pos.ne']
        have hstat : ζ.fst + ζ.snd • ω₀ = 0 := by
          by_contra hnonstat
          obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ :=
            (isCompact_singleton (x := x₀)).exists_contDiff_cutoff isOpen_compl_singleton
              (singleton_subset_iff.mpr hzp)
          have hχx₀ : χ x₀ = 1 := interior_subset (hχ1 rfl)
          let hg := contDiff_cutoff_mul_norm_sub p hχ hχs
          have hgz : χ z.fst * ‖z.fst - p‖ ≠ 0 := by
            change χ x₀ * ‖x₀ - p‖ ≠ 0; rw [hχx₀, one_mul]; exact ht₀_pos.ne'
          have hwf_g := (Distribution.mem_waveFrontSet_smulLeftCLM_iff hg hgz).mpr hwf
          have hop_sub := Distribution.waveFrontSet_subset_constDiffOp_union_charSet
            (k := fun _ : Unit ↦ 1) (m := 1) (s := Finset.univ)
            (v := fun _ (_ : Fin 1) ↦ spacetimeBasisTime (n := 3)) (c := fun _ ↦ (1 : ℂ))
            (fun _ _ ↦ le_rfl) (Distribution.smulLeftCLM hg (euclPointSourceDist p)) hwf_g
          have hop : Distribution.constDiffOp (k := fun _ : Unit ↦ 1) Finset.univ
              (fun _ (_ : Fin 1) ↦ spacetimeBasisTime (n := 3)) (fun _ ↦ (1 : ℂ))
              (Distribution.smulLeftCLM hg (euclPointSourceDist p)) =
              ∂_{spacetimeBasisTime (n := 3)}
                (Distribution.smulLeftCLM hg (euclPointSourceDist p)) := by
            rw [Distribution.constDiffOp_apply, Finset.univ_unique, Finset.sum_singleton, one_smul,
              iteratedLineDerivOp_succ_left, iteratedLineDerivOp_fin_zero]
          rw [hop] at hop_sub
          rcases hop_sub with hwf_dt | hch
          · have hms := isMicrolocallySmoothAt_cone_surface_nonstationary p x₀ hzp hχ hχs hζ_ne
              hnonstat
            rw [← hz_eq] at hms; exact (Distribution.mem_waveFrontSet_iff.mp hwf_dt).2.2 hms
          · rw [Distribution.mem_constDiffCharSet_iff, Distribution.constDiffPrincipalSymbol_apply,
              show (Finset.univ.filter fun _ : Unit ↦ (1 : ℕ) = 1) = Finset.univ by simp,
              Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_one, one_mul,
              inner_spacetimeBasisTime] at hch
            have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
              (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
            exact hτ_ne (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hch.2.2).resolve_left h2pi))
        refine mem_euclNullConeWaveFront_iff.mpr
          ⟨ω₀, hω₀_sph, ‖x₀ - p‖, ht₀_pos, -ζ.snd, neg_ne_zero.mpr hτ_ne, ?_, ?_⟩
        · rw [hz_eq]; congr 1; refine Prod.ext ?_ rfl
          dsimp only [ω₀]; rw [smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul, add_sub_cancel]
        · refine (WithLp.equiv 2 (E3 × ℝ)).injective (Prod.ext ?_ (neg_neg ζ.snd).symm)
          change ζ.fst = (-ζ.snd) • ω₀; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hstat

private lemma mapCLM_conj_euclPointSourceDist (p : E3) :
    Distribution.mapCLM conjCLE.toContinuousLinearMap (euclPointSourceDist p) =
      euclPointSourceDist p := by
  ext φ
  rw [Distribution.mapCLM_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    euclPointSourceDist_apply]
  have hreal : (∫ z : Spacetime 3, (φ z : ℂ) * (euclPointSourceFun p z : ℂ)) =
      ((∫ z : Spacetime 3, φ z * euclPointSourceFun p z : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [hreal, Complex.conj_ofReal]

private lemma not_isSmoothNear_euclPointSourceDist_cone (p : E3) {u₀ : E3}
    (hu₀ : u₀ ∈ sphere (0 : E3) 1) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ (euclPointSourceDist p).IsSmoothNear (toLp 2 (p + t₀ • u₀, t₀)) := by
  rintro ⟨V, hVo, _, hz₀V, f, hf, hrep⟩
  set z₀ : Spacetime 3 := toLp 2 (p + t₀ • u₀, t₀)
  have hcont_f : ContinuousOn f V := hf.continuousOn
  have hcont_sol_in : ContinuousOn (fun z : Spacetime 3 ↦ (euclPointSourceFun p z : ℂ))
      (V ∩ {z | ‖z.fst - p‖ < z.snd ∧ z.fst ≠ p}) := by
    have hcn : Continuous (fun z : Spacetime 3 ↦ ‖z.fst - p‖) :=
      continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const)
    refine ContinuousOn.congr (f := fun z ↦ (((‖z.fst - p‖)⁻¹ : ℝ) : ℂ)) ?_ fun z hz ↦ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (hcn.continuousOn.inv₀ fun z (hz : z ∈ V ∩ {z | ‖z.fst - p‖ < z.snd ∧ z.fst ≠ p}) ↦
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2.2))
    · have hlt : ‖z.fst - p‖ < z.snd := hz.2.1
      simp [euclPointSourceFun_apply, hlt.le]
  have hcont_sol_out : ContinuousOn (fun z : Spacetime 3 ↦ (euclPointSourceFun p z : ℂ))
      (V ∩ {z | z.snd < ‖z.fst - p‖}) := by
    refine ContinuousOn.congr (f := fun _ ↦ (0 : ℂ)) continuousOn_const fun z hz ↦ ?_
    have hlt : z.snd < ‖z.fst - p‖ := hz.2
    simp [euclPointSourceFun_apply, not_le.mpr hlt]
  have hae_diff :
      (fun z : Spacetime 3 ↦ f z - (euclPointSourceFun p z : ℂ)) =ᵐ[volume.restrict V] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hVo.measurableSet]
    refine hVo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hcont_f.locallyIntegrableOn hVo.measurableSet).sub
        ((locallyIntegrable_euclPointSourceFun p).locallyIntegrableOn V))
      fun ψ hψc hψk hψs ↦ ?_
    let φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ⟨ψ, hψc, hψk, subset_univ _⟩
    have h1 := hrep φ hψs
    rw [euclPointSourceDist_apply] at h1
    have hi1 : Integrable (fun y : Spacetime 3 ↦ ψ y • f y) volume :=
      TestFunction.integrable_smul (Ω := ⟨V, hVo⟩) ⟨ψ, hψc, hψk, hψs⟩
        (hcont_f.locallyIntegrableOn hVo.measurableSet)
    have hi2 : Integrable (fun y : Spacetime 3 ↦ ψ y • (euclPointSourceFun p y : ℂ)) volume :=
      TestFunction.integrable_smul (Ω := ⟨V, hVo⟩) ⟨ψ, hψc, hψk, hψs⟩
        ((locallyIntegrable_euclPointSourceFun p).locallyIntegrableOn V)
    have heq_sub : (∫ y : Spacetime 3, ψ y • (f y - (euclPointSourceFun p y : ℂ))) =
        (∫ y : Spacetime 3, ψ y • f y) - ∫ y : Spacetime 3, ψ y • (euclPointSourceFun p y : ℂ) := by
      simp_rw [smul_sub]; exact integral_sub hi1 hi2
    change (∫ y : Spacetime 3, ψ y • (f y - (euclPointSourceFun p y : ℂ))) = 0
    rw [heq_sub, sub_eq_zero]
    exact h1.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ by
      have hφy : φ y = ψ y := rfl
      rw [hφy, Complex.real_smul])).symm
  let Vin : Set (Spacetime 3) := V ∩ {z | ‖z.fst - p‖ < z.snd ∧ z.fst ≠ p}
  let Vout : Set (Spacetime 3) := V ∩ {z | z.snd < ‖z.fst - p‖}
  have hcnorm : Continuous (fun z : Spacetime 3 ↦ ‖z.fst - p‖) :=
    continuous_norm.comp ((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const)
  have hVin_o : IsOpen Vin := hVo.inter <|
    (isOpen_lt hcnorm (WithLp.sndL 2 ℝ E3 ℝ).continuous).inter
      (isClosed_singleton.preimage (WithLp.fstL 2 ℝ E3 ℝ).continuous).isOpen_compl
  have hVout_o : IsOpen Vout := hVo.inter (isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous hcnorm)
  have heq_in : EqOn f (fun z ↦ (euclPointSourceFun p z : ℂ)) Vin := by
    have hae_in : (fun z ↦ f z - (euclPointSourceFun p z : ℂ)) =ᵐ[volume.restrict Vin]
        0 := ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_diff
    intro z hz
    exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae_in hVin_o
      ((hcont_f.mono inter_subset_left).sub hcont_sol_in) continuousOn_const hz)
  have heq_out : EqOn f (fun z ↦ (euclPointSourceFun p z : ℂ)) Vout := by
    have hae_out : (fun z ↦ f z - (euclPointSourceFun p z : ℂ)) =ᵐ[volume.restrict Vout]
        0 := ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_diff
    intro z hz
    exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae_out hVout_o
      ((hcont_f.mono inter_subset_left).sub hcont_sol_out) continuousOn_const hz)
  let γ : ℝ → Spacetime 3 := fun s ↦ toLp 2 (p + t₀ • u₀, s)
  have hγ_cont : Continuous γ := (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hnorm_γ : ‖(p + t₀ • u₀) - p‖ = t₀ := by
    rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp hu₀, mul_one,
      Real.norm_of_nonneg ht₀.le]
  have hne_p : p + t₀ • u₀ ≠ p := fun h ↦ by
    rw [h, sub_self, norm_zero] at hnorm_γ; exact ht₀.ne hnorm_γ
  have htend_f : Tendsto (f ∘ γ) (𝓝 t₀) (𝓝 (f z₀)) :=
    (hcont_f.continuousAt (hVo.mem_nhds hz₀V)).tendsto.comp hγ_cont.continuousAt
  have htend_gt : Tendsto (f ∘ γ) (𝓝[>] t₀) (𝓝 ((t₀⁻¹ : ℝ) : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hγ_cont.continuousAt.eventually (hVo.mem_nhds hz₀V)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hsV (hs_gt : t₀ < s)
    have hs_in : γ s ∈ Vin := ⟨hsV, by dsimp [γ]; rw [hnorm_γ]; exact hs_gt, hne_p⟩
    rw [Function.comp_apply, heq_in hs_in]; dsimp only; rw [euclPointSourceFun_apply]
    simp only [γ, WithLp.toLp_fst, WithLp.toLp_snd, hnorm_γ, hs_gt.le, ↓reduceIte]
  have htend_lt : Tendsto (f ∘ γ) (𝓝[<] t₀) (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hγ_cont.continuousAt.eventually (hVo.mem_nhds hz₀V)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hsV (hs_lt : s < t₀)
    have hs_out : γ s ∈ Vout := ⟨hsV, by dsimp [γ]; rw [hnorm_γ]; exact hs_lt⟩
    rw [Function.comp_apply, heq_out hs_out]; dsimp only; rw [euclPointSourceFun_apply]
    simp only [γ, WithLp.toLp_fst, WithLp.toLp_snd, hnorm_γ, not_le.mpr hs_lt, ↓reduceIte,
      Complex.ofReal_zero]
  have heq1 := tendsto_nhds_unique (htend_f.mono_left nhdsWithin_le_nhds) htend_gt
  have heq2 := tendsto_nhds_unique (htend_f.mono_left nhdsWithin_le_nhds) htend_lt
  exact (inv_pos.mpr ht₀).ne' (Complex.ofReal_eq_zero.mp (heq1.symm.trans heq2))

/-- Exact wavefront set of the Euclidean point-source distribution:
`WF(euclPointSourceDist p) = Λ_{p,Eucl}^* ∪ 𝒵_p`. -/
theorem waveFrontSet_euclPointSourceDist (p : EuclideanSpace ℝ (Fin 3)) :
    (euclPointSourceDist p).waveFrontSet =
      euclNullConeWaveFront p ∪ sourceAxisWaveFront p := by
  refine Subset.antisymm (waveFrontSet_euclPointSourceDist_subset p) ?_
  refine Set.union_subset (fun ⟨z₀, ζ₀⟩ hmem ↦ ?_) ?_
  · obtain ⟨u₀, hu₀, t₀, ht₀, r₀, hr₀, rfl, rfl⟩ :=
      (mem_euclNullConeWaveFront_iff).mp hmem
    by_contra hnot
    have hconj_symm : ∀ ξ : Spacetime 3,
        (toLp 2 (p + t₀ • u₀, t₀), -ξ) ∈ (euclPointSourceDist p).waveFrontSet ↔
          (toLp 2 (p + t₀ • u₀, t₀), ξ) ∈ (euclPointSourceDist p).waveFrontSet := fun ξ ↦ by
      have hc := Set.ext_iff.mp (Distribution.waveFrontSet_conj (euclPointSourceDist p))
        (toLp 2 (p + t₀ • u₀, t₀), ξ)
      rw [mapCLM_conj_euclPointSourceDist p] at hc
      simpa using hc.symm
    have hray_not : ∀ r : ℝ, r ≠ 0 →
        (toLp 2 (p + t₀ • u₀, t₀), toLp 2 (r • u₀, -r)) ∉ (euclPointSourceDist p).waveFrontSet :=
      fun r hr hm ↦ hnot <| by
        have hratio_ne : r₀ / r ≠ 0 := div_ne_zero hr₀ hr
        rcases lt_or_gt_of_ne hratio_ne with hneg | hpos
        · convert (hconj_symm _).mpr
              ((Distribution.smul_mem_waveFrontSet_iff (neg_pos.mpr hneg)).mpr hm) using 2
          exact (WithLp.equiv 2 (E3 × ℝ)).injective
            (Prod.ext (by simp [smul_smul, div_mul_cancel₀ _ hr]) (by simp [div_mul_cancel₀ _ hr]))
        · convert (Distribution.smul_mem_waveFrontSet_iff hpos).mpr hm using 2
          exact (WithLp.equiv 2 (E3 × ℝ)).injective
            (Prod.ext (by simp [smul_smul, div_mul_cancel₀ _ hr])
              (by simp [div_mul_cancel₀ _ hr]))
    have hall_not : ∀ ξ : Spacetime 3,
        (toLp 2 (p + t₀ • u₀, t₀), ξ) ∉ (euclPointSourceDist p).waveFrontSet := fun ξ hwf_ξ ↦ by
      rcases waveFrontSet_euclPointSourceDist_subset p hwf_ξ with hnull_wf | hax
      · obtain ⟨u', _, t', ht', r', hr', hz_eq, hζ_eq⟩ := mem_euclNullConeWaveFront_iff.mp hnull_wf
        have ht_eq : t' = t₀ := (congrArg WithLp.snd hz_eq).symm; subst ht_eq
        have hu_eq : u' = u₀ :=
          smul_right_injective _ ht'.ne' (add_left_cancel (congrArg WithLp.fst hz_eq).symm)
        subst hu_eq; subst hζ_eq; exact hray_not r' hr' hwf_ξ
      · have hne_p : p + t₀ • u₀ ≠ p := fun h ↦ by
          have := norm_eq_of_mem_sphere ⟨u₀, hu₀⟩
          rw [add_eq_left, smul_eq_zero] at h
          rcases h with rfl | h0
          · exact ht₀.ne rfl
          · simp [h0] at this
        rcases mem_sourceAxisWaveFront_iff.mp hax with ⟨hz0, _⟩ | ⟨hzp, _, _, _⟩
        · exact ht₀.ne' (congrArg WithLp.snd hz0)
        · exact hne_p hzp
    exact not_isSmoothNear_euclPointSourceDist_cone p hu₀ ht₀
      (Distribution.isSmoothNear_of_forall_notMem_waveFrontSet trivial hall_not)
  · have hsub := waveFrontSet_acousticWaveOpDist_subset (A := fun _ ↦ (1 : M3))
      (b := fun _ ↦ (0 : E3)) (c := fun _ ↦ (0 : ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const) contDiff_const
      (euclPointSourceDist p)
    rwa [acousticWaveOpDist_euclPointSourceDist p,
      Distribution.waveFrontSet_smul (by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0)),
      waveFrontSet_pointSourceImpulse p] at hsub
end EuclNullConeWaveFront
end TauCeti
end
