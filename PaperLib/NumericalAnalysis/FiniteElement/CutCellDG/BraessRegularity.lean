module

public import PaperLib.NumericalAnalysis.FiniteElement.CutCellDG.PiecewiseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Braess's Piecewise-Smooth Sobolev Regularity Criterion (Necessity & Characterization)

Proves the necessity direction of Braess's piecewise-smooth Sobolev regularity criterion on
cut-cell meshes `(G : CartesianGrid d, Ω)`: for every `k ≥ 1`, any piecewise-smooth function on
`(G, Ω)` representing an element of `W^{k,2}(Ω)` agrees almost everywhere on `Ω` with a function
of class `C^{k-1}(Ω)`. Combining this with `exists_wkp_of_isPiecewiseSmooth_of_contDiffOn`
establishes the full equivalence `exists_wkp_iff_exists_contDiffOn_of_isPiecewiseSmooth`.

## Main definitions

* None (uses `PaperLib.NumericalAnalysis.CutCellDG.IsPiecewiseSmooth` and
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid`).

## Main results

* `PaperLib.NumericalAnalysis.CutCellDG.exists_contDiffOn_of_wkp_of_isPiecewiseSmooth`: necessity
  (`W^{k,2}(Ω)` and piecewise smooth implies `C^{k-1}(Ω)` representative).
* `PaperLib.NumericalAnalysis.CutCellDG.exists_wkp_iff_exists_contDiffOn_of_isPiecewiseSmooth`:
  combined iff characterization.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, 2002. DOI: `10.1007/978-1-4757-3658-8`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011. DOI: `10.1007/978-3-642-15564-2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions Gradient InnerProductSpace Interval Topology

namespace PaperLib.NumericalAnalysis.CutCellDG

section BraessNecessity

variable {d : ℕ}

private lemma mem_closure_cutCell_of_mem_closure_cell {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {idx : G.Index} {x : EuclideanSpace ℝ (Fin d)}
    (hx_cell : x ∈ closure (G.cell idx : Set (EuclideanSpace ℝ (Fin d))))
    (hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨y, ⟨hyo, hyΩ⟩, hyc⟩ :=
    mem_closure_iff.mp hx_cell (o ∩ (Ω : Set _)) (ho.inter Ω.isOpen) ⟨hxo, hxΩ⟩
  exact ⟨y, hyo, hyc, hyΩ⟩

private lemma insertNth_volume_preserving {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving
      (fun p : ℝ × (Fin n → ℝ) ↦
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2))
      (volume.prod volume) volume := by
  have h1 := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  rwa [← Measure.volume_eq_prod]

private lemma continuous_insertNth_prod {n : ℕ} (i : Fin (n + 1)) :
    Continuous
      (fun p : ℝ × (Fin n → ℝ) ↦
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2)) := by
  have hcomp_toLp :
      (fun p : ℝ × (Fin n → ℝ) ↦
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2)) =
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm ∘
        (fun p : ℝ × (Fin n → ℝ) ↦ Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) := rfl
  rw [hcomp_toLp]
  refine (WithLp.linearEquiv 2 ℝ
    (Fin (n + 1) → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
  rw [continuous_pi_iff]
  intro s
  by_cases hsi : s = i
  · subst hsi
    simp_rw [Fin.insertNth_apply_same]
    exact continuous_fst
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi
    simp_rw [Fin.insertNth_apply_succAbove]
    exact (continuous_apply k).comp continuous_snd

private lemma hasDerivAt_insertNth_line {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i s y))
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) t := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ i
  have hadd :
      (fun s : ℝ ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i s y)) =
      fun s : ℝ ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) + (s - t) • e := by
    ext s j
    by_cases hji : j = i
    · subst hji; simp [e, EuclideanSpace.basisFun_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [e, EuclideanSpace.basisFun_apply, Fin.succAbove_ne i k]
  rw [hadd]
  have hd := ((hasDerivAt_id t).sub_const t).smul_const e
  change HasDerivAt ((fun _ : ℝ ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) +
      fun s : ℝ ↦ (id s - t) • e) e t
  exact ((hasDerivAt_const t
    (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))).add hd).congr_deriv (by simp)

private lemma lineDeriv_mul_insertNth_eq {n : ℕ} (i : Fin (n + 1))
    {η : ℝ → ℝ} (hη : Differentiable ℝ η) (ζ : (Fin n → ℝ) → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    lineDeriv ℝ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      η (x i) * ζ (fun k ↦ x (i.succAbove k)))
      (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) = deriv η t * ζ y := by
  have hline : HasLineDerivAt ℝ
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ η (x i) * ζ (fun k ↦ x (i.succAbove k)))
      (deriv η t * ζ y) (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
    change HasDerivAt (fun s : ℝ ↦
        η ((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) i) *
        ζ (fun k ↦ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (i.succAbove k)))
      (deriv η t * ζ y) 0
    have hfun : (fun s : ℝ ↦
        η ((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) i) *
        ζ (fun k ↦ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (i.succAbove k))) =
        fun s : ℝ ↦ η (t + s) * ζ y := by
      ext s
      have hi : (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) i = t + s := by
        simp [EuclideanSpace.basisFun_apply]
      have hk : ∀ k : Fin n, (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) +
          s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (i.succAbove k) = y k := fun k ↦ by
        simp [EuclideanSpace.basisFun_apply, Fin.succAbove_ne i k]
      simp_rw [hi, hk]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ η (t + s)) (deriv η t) 0 := by
      have hcomp := (hη (t + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      simp only [add_zero, mul_one] at hcomp
      exact hcomp
    exact h1.mul_const (ζ y)
  exact hline.lineDeriv

private lemma ae_eq_lineDeriv_cutCell_of_wkp_one {n : ℕ} (G : CartesianGrid (n + 1))
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    (w : TauCeti.Wkp volume Ω 2 1) (idx : G.Index)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hcl : closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U)
    {g_idx : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g_idx U)
    (hw_idx : (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))] g_idx) :
    (fun x ↦ innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x)
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))
      =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ lineDeriv ℝ g_idx x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hw1 := (((TauCeti.Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn (b i)).mono
    (G.cutCell_le_domain Ω idx)).congr_ae hw_idx
  have hcd1 : ContDiffOn ℝ 1 g_idx U := hg_cd.of_le (by simp)
  have hsub : (G.cutCell Ω idx : Set _) ⊆ U := subset_closure.trans hcl
  have hloc_ld : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ g_idx x (b i))
      (G.cutCell Ω idx : Set _) volume := by
    have hcont_fd : ContinuousOn (fderiv ℝ g_idx) U :=
      hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
    have hcont_ld : ContinuousOn (fun x ↦ lineDeriv ℝ g_idx x (b i))
        (G.cutCell Ω idx : Set _) := by
      refine ContinuousOn.congr (f := fun x ↦ fderiv ℝ g_idx x (b i))
        ((hcont_fd.clm_apply (continuousOn_const (c := b i))).mono hsub) fun x hx ↦ ?_
      exact ((hcd1.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hsub hx))).lineDeriv_eq_fderiv
    exact hcont_ld.locallyIntegrableOn (G.cutCell Ω idx).isOpen.measurableSet
  exact hw1.ae_eq_lineDeriv hloc_ld fun x hx ↦
    ((hcd1.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsub hx))).lineDifferentiableAt

private lemma intervalIntegral_cutCell_bump {n : ℕ} (G : CartesianGrid (n + 1))
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    (w : TauCeti.Wkp volume Ω 2 1) (φ : 𝓓(Ω, ℝ))
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η) {ζ : (Fin n → ℝ) → ℝ} (y : Fin n → ℝ)
    (hφ_val : ∀ t : ℝ,
      (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) = η t * ζ y)
    (hφ_ld : ∀ t : ℝ,
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) = deriv η t * ζ y)
    {idx : G.Index} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {g_idx : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_cd : ContDiffOn ℝ ∞ g_idx U)
    {a b : ℝ} (hab : a ≤ b)
    (hIcc_U : ∀ t ∈ Icc a b,
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) ∈ U)
    (hIoo_cut : ∀ t ∈ Ioo a b,
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) ∈ (G.cutCell Ω idx : Set _))
    (hae_cut : ∀ᵐ t : ℝ ∂volume,
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y) ∈ (G.cutCell Ω idx : Set _) →
        TauCeti.Wkp.value 1 w (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) =
          g_idx (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) ∧
        innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w
            (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)))
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) =
          lineDeriv ℝ g_idx (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) :
    ∫ t in a..b,
      (lineDeriv ℝ (φ : _ → ℝ)
          (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
        TauCeti.Wkp.value 1 w (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) +
      (φ : _ → ℝ) (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)) *
        innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w
          (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) =
      ζ y * (η b * g_idx (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i b y)) -
        η a * g_idx (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i a y))) := by
  let Ψt : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)
  let F : ℝ → ℝ := fun t ↦ η t * g_idx (Ψt t)
  let basis := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hF_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt F (deriv η t * g_idx (Ψt t) + η t * lineDeriv ℝ g_idx (Ψt t) (basis i)) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ g_idx (Ψt t) :=
      ((hg_cd.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hIcc_U t ⟨ht.1.le, ht.2.le⟩)))
    have hg_d : HasDerivAt (fun s ↦ g_idx (Ψt s)) (lineDeriv ℝ g_idx (Ψt t) (basis i)) t := by
      rw [hdiff.lineDeriv_eq_fderiv]
      exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth_line i y t)
    exact ((hη_cd.differentiable (by simp)) t).hasDerivAt.mul hg_d
  have hΨt_cont : Continuous Ψt :=
    (continuous_insertNth_prod i).comp (continuous_id.prodMk continuous_const)
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hη_cd.continuous.continuousOn).mul
      (hg_cd.continuousOn.comp hΨt_cont.continuousOn fun t ht ↦ hIcc_U t ht)
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by rw [ae_iff]; simp
  have hae_eq : ∀ᵐ t : ℝ ∂volume, t ∈ Ι a b →
      (lineDeriv ℝ (φ : _ → ℝ) (Ψt t) (basis i) * TauCeti.Wkp.value 1 w (Ψt t) +
        (φ : _ → ℝ) (Ψt t) * innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w (Ψt t)) (basis i)) =
      ζ y * deriv F t := by
    filter_upwards [hae_cut, hne_b] with t hcut htb hmem
    rw [uIoc_of_le hab] at hmem
    have ht_oo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    obtain ⟨hv, hg⟩ := hcut (hIoo_cut t ht_oo)
    rw [hφ_ld t, hφ_val t, hv, hg, (hF_deriv t ht_oo).deriv]
    ring
  have hcongr : ∫ t in a..b,
      (lineDeriv ℝ (φ : _ → ℝ) (Ψt t) (basis i) * TauCeti.Wkp.value 1 w (Ψt t) +
        (φ : _ → ℝ) (Ψt t) * innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w (Ψt t)) (basis i)) =
      ∫ t in a..b, ζ y * deriv F t :=
    intervalIntegral.integral_congr_ae hae_eq
  let F' : ℝ → ℝ := fun t ↦ deriv η t * g_idx (Ψt t) + η t * fderiv ℝ g_idx (Ψt t) (basis i)
  have hF'_cont : ContinuousOn F' (Icc a b) := by
    have hη' : Continuous (deriv η) := hη_cd.continuous_deriv (by simp)
    have hcd1 : ContDiffOn ℝ 1 g_idx U := hg_cd.of_le (by simp)
    have hfd : ContinuousOn (fderiv ℝ g_idx) U := hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
    exact (hη'.continuousOn.mul
      (hg_cd.continuousOn.comp hΨt_cont.continuousOn fun t ht ↦ hIcc_U t ht)).add
      (hη_cd.continuous.continuousOn.mul
        ((hfd.clm_apply (continuousOn_const (c := basis i))).comp
          hΨt_cont.continuousOn fun t ht ↦ hIcc_U t ht))
  have hint_deriv : IntervalIntegrable (deriv F) volume a b := by
    refine (hF'_cont.intervalIntegrable_of_Icc hab).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne_b] with t htb hmem
    rw [uIoc_of_le hab] at hmem
    have ht_oo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    have hdiff := ((hg_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hIcc_U t ⟨ht_oo.1.le, ht_oo.2.le⟩))
    have hd := (hF_deriv t ht_oo).deriv.symm
    rw [hdiff.lineDeriv_eq_fderiv] at hd
    exact hd
  have hftc := intervalIntegral.integral_deriv_eq_sub_uIoo
    (by simpa [uIcc_of_le hab] using hF_cont)
    (fun t ht ↦ by rw [uIoo_of_le hab] at ht; exact (hF_deriv t ht).differentiableAt)
    hint_deriv
  rw [hcongr, intervalIntegral.integral_const_mul, hftc]

private lemma step_agree_of_adjacent {n : ℕ} (G : CartesianGrid (n + 1))
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (U_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (g_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hU_open : ∀ idx hidx, IsOpen (U_cell idx hidx))
    (hcl_sub : ∀ idx hidx,
      closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U_cell idx hidx)
    (hg_cell_cd : ∀ idx hidx, ContDiffOn ℝ ∞ (g_cell idx hidx) (U_cell idx hidx))
    (w : TauCeti.Wkp volume Ω 2 1)
    (hw_cell : ∀ idx (hidx : idx ∈ G.activeCells Ω),
      (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        g_cell idx hidx)
    {idx₁ idx₂ : G.Index} (hidx₁ : idx₁ ∈ G.activeCells Ω) (hidx₂ : idx₂ ∈ G.activeCells Ω)
    (i : Fin (n + 1)) (hstep : (idx₂ i).val = (idx₁ i).val + 1)
    (hrest : ∀ k, k ≠ i → idx₁ k = idx₂ k)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hzΩ : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hz₁ : z ∈ closure (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hz₂ : z ∈ closure (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    g_cell idx₁ hidx₁ z = g_cell idx₂ hidx₂ z := by
  classical
  let c : ℝ := G.coords i (idx₂ i).castSucc
  have hc₁ : G.coords i (idx₁ i).succ = c := congrArg (G.coords i) (Fin.ext (by simp [hstep]))
  rw [CartesianGrid.closure_cell, Set.mem_ofPred_eq] at hz₁ hz₂
  have hzi : z i = c := le_antisymm (hc₁ ▸ (hz₁ i).2) (hz₂ i).1
  let Ψ : ℝ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t y ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t y)
  have hΨ_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Ψ p.1 p.2) :=
    continuous_insertNth_prod i
  have hΨ_cont_y : Continuous (fun y : Fin n → ℝ ↦ Ψ c y) :=
    hΨ_cont.comp (continuous_const.prodMk continuous_id)
  let y₀ : Fin n → ℝ := fun k ↦ z (i.succAbove k)
  have hΨ_z : Ψ c y₀ = z := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [Ψ, hzi]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Ψ, y₀]
  let B_y : Set (Fin n → ℝ) :=
    {y | (∀ k : Fin n, G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc < y k ∧
        y k < G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ) ∧
      Ψ c y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))}
  have hBy_open : IsOpen B_y := by
    have hbox : IsOpen (Set.univ.pi fun k : Fin n ↦
        Ioo (G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc)
          (G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ)) :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hEq : B_y = (Set.univ.pi fun k : Fin n ↦
        Ioo (G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc)
          (G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ)) ∩
        ((fun y ↦ Ψ c y) ⁻¹' (Ω : Set _)) := by
      ext y; simp [B_y, Set.mem_pi]
    rw [hEq]; exact hbox.inter (Ω.isOpen.preimage hΨ_cont_y)
  have hΨ_face : ∀ y ∈ B_y, g_cell idx₁ hidx₁ (Ψ c y) = g_cell idx₂ hidx₂ (Ψ c y) := by
    intro y₁ hy₁
    have hcl_y : ∀ idx', (∀ k, k ≠ i → idx₁ k = idx' k) →
        G.coords i (idx' i).castSucc ≤ c → c ≤ G.coords i (idx' i).succ →
        Ψ c y₁ ∈ closure (G.cell idx' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro idx' hrest' hlo hhi
      rw [CartesianGrid.closure_cell, Set.mem_ofPred_eq]
      intro s
      by_cases hsi : s = i
      · subst hsi; simp [Ψ, hlo, hhi]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi
        rw [← hrest' _ (Fin.succAbove_ne i k)]
        simpa [Ψ] using ⟨(hy₁.1 k).1.le, (hy₁.1 k).2.le⟩
    have hU₁ : Ψ c y₁ ∈ U_cell idx₁ hidx₁ :=
      hcl_sub idx₁ hidx₁ (mem_closure_cutCell_of_mem_closure_cell
        (hcl_y idx₁ (fun _ _ ↦ rfl) (hc₁ ▸ (G.coords_castSucc_lt_succ i (idx₁ i)).le) hc₁.symm.le)
        hy₁.2)
    have hU₂ : Ψ c y₁ ∈ U_cell idx₂ hidx₂ :=
      hcl_sub idx₂ hidx₂ (mem_closure_cutCell_of_mem_closure_cell
        (hcl_y idx₂ hrest le_rfl (G.coords_castSucc_lt_succ i (idx₂ i)).le) hy₁.2)
    let U_all := (Ω : Set _) ∩ U_cell idx₁ hidx₁ ∩ U_cell idx₂ hidx₂
    let W₀ : Set (ℝ × (Fin n → ℝ)) :=
      ((fun p : ℝ × (Fin n → ℝ) ↦ Ψ p.1 p.2) ⁻¹' U_all) ∩
        (Ioo (G.coords i (idx₁ i).castSucc) (G.coords i (idx₂ i).succ) ×ˢ B_y)
    have hW₀_open : IsOpen W₀ :=
      (((Ω.isOpen.inter (hU_open idx₁ hidx₁)).inter (hU_open idx₂ hidx₂)).preimage
        hΨ_cont).inter (isOpen_Ioo.prod hBy_open)
    have hW₀_mem : (c, y₁) ∈ W₀ :=
      ⟨⟨⟨hy₁.2, hU₁⟩, hU₂⟩, ⟨hc₁ ▸ G.coords_castSucc_lt_succ i (idx₁ i),
        G.coords_castSucc_lt_succ i (idx₂ i)⟩, hy₁⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW₀_open (c, y₁) hW₀_mem
    have hball_sub : Ioo (c - r) (c + r) ×ˢ Metric.ball y₁ r ⊆ W₀ := by
      rw [← Real.ball_eq_Ioo, ball_prod_same]; exact hrW
    let r₂ := r / 2
    have hr₂ : 0 < r₂ := half_pos hr
    have hr₂_eq : r₂ = r / 2 := rfl
    obtain ⟨η, hη_ts, hη_supp, hη_cd, _, hη_c⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (isOpen_Ioo.mem_nhds
        ⟨sub_lt_self c hr₂, lt_add_of_pos_right c hr₂⟩ : Ioo (c - r₂) (c + r₂) ∈ 𝓝 c)
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hweak₁ := ae_eq_lineDeriv_cutCell_of_wkp_one G Ω i w idx₁ (hU_open idx₁ hidx₁)
      (hcl_sub idx₁ hidx₁) (hg_cell_cd idx₁ hidx₁) (hw_cell idx₁ hidx₁)
    have hweak₂ := ae_eq_lineDeriv_cutCell_of_wkp_one G Ω i w idx₂ (hU_open idx₂ hidx₂)
      (hcl_sub idx₂ hidx₂) (hg_cell_cd idx₂ hidx₂) (hw_cell idx₂ hidx₂)
    let diff : (Fin n → ℝ) → ℝ := fun y ↦ g_cell idx₁ hidx₁ (Ψ c y) - g_cell idx₂ hidx₂ (Ψ c y)
    have hdiff_cont : ContinuousOn diff (Metric.ball y₁ r) := by
      have hsub₁ : Set.MapsTo (fun y ↦ Ψ c y) (Metric.ball y₁ r) (U_cell idx₁ hidx₁) :=
        fun y hy ↦ (hball_sub
          (Set.mk_mem_prod ⟨sub_lt_self c hr, lt_add_of_pos_right c hr⟩ hy)).1.1.2
      have hsub₂ : Set.MapsTo (fun y ↦ Ψ c y) (Metric.ball y₁ r) (U_cell idx₂ hidx₂) :=
        fun y hy ↦ (hball_sub
          (Set.mk_mem_prod ⟨sub_lt_self c hr, lt_add_of_pos_right c hr⟩ hy)).1.2
      exact ((hg_cell_cd idx₁ hidx₁).continuousOn.comp hΨ_cont_y.continuousOn hsub₁).sub
        ((hg_cell_cd idx₂ hidx₂).continuousOn.comp hΨ_cont_y.continuousOn hsub₂)
    have hdiff_ae0 : ∀ᵐ y : Fin n → ℝ ∂volume, y ∈ Metric.ball y₁ r → diff y = 0 := by
      refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hdiff_cont.locallyIntegrableOn measurableSet_ball) fun ζ hζ_cd hζ_supp hζ_ts ↦ ?_
      let φ_fn : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
        fun x ↦ η (x i) * ζ (fun k ↦ x (i.succAbove k))
      let π_rest : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin n → ℝ) :=
        ContinuousLinearMap.pi fun k ↦
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) (i.succAbove k)
      have hφ_cd : ContDiff ℝ ∞ φ_fn :=
        (hη_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i).contDiff).mul
          (hζ_cd.comp π_rest.contDiff)
      let K_box : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        (fun p : ℝ × (Fin n → ℝ) ↦ Ψ p.1 p.2) '' (tsupport η ×ˢ tsupport ζ)
      have hK_comp : IsCompact K_box :=
        (hη_supp.isCompact.prod hζ_supp.isCompact).image hΨ_cont
      have hsupp_sub : Function.support φ_fn ⊆ K_box := by
        intro x hx
        rw [Function.mem_support] at hx
        refine ⟨(x i, fun k ↦ x (i.succAbove k)),
          ⟨subset_tsupport _ (fun h0 ↦ hx (by simp [φ_fn, h0])),
            subset_tsupport _ (fun h0 ↦ hx (by simp [φ_fn, h0]))⟩, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [Ψ]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Ψ]
      have hK_subΩ : K_box ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
        have ht_oo := hη_ts ht
        have ht_mem : t ∈ Ioo (c - r) (c + r) :=
          ⟨by linarith [ht_oo.1, hr, hr₂_eq], by linarith [ht_oo.2, hr, hr₂_eq]⟩
        exact (hball_sub (Set.mk_mem_prod ht_mem (hζ_ts hy))).1.1.1
      let φ : 𝓓(Ω, ℝ) :=
        { toFun := φ_fn
          contDiff' := hφ_cd
          hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub
          tsupport_subset' := (closure_minimal hsupp_sub hK_comp.isClosed).trans hK_subΩ }
      let I_w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) *
            TauCeti.Wkp.value 1 w x +
          (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
            innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x) (b i)
      have hInt1 : Integrable (fun x ↦
          lineDeriv ℝ (φ : _ → ℝ) x (b i) * TauCeti.Wkp.value 1 w x) := by
        simpa only [smul_eq_mul] using TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          (MeasureTheory.Lp.locallyIntegrableOn (TauCeti.Wkp.value 1 w) (by norm_num)) φ (b i)
      have hgrad_loc : LocallyIntegrableOn
          (fun x ↦ innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x) (b i))
          (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        have hcomp_grad : (fun x ↦ innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x) (b i)) =
            (innerSL ℝ (b i)) ∘ (TauCeti.Wkp.iteratedGradient 0 w : _ → _) := by
          ext x; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
        have hmem := (innerSL ℝ (b i)).comp_memLp (TauCeti.Wkp.iteratedGradient 0 w)
        rw [← hcomp_grad] at hmem
        exact (MeasureTheory.Lp.locallyIntegrableOn (hmem.toLp _) (by norm_num)).congr
          hmem.coeFn_toLp
      have hInt2 : Integrable (fun x ↦
          (φ : _ → ℝ) x * innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x) (b i)) := by
        simpa only [smul_eq_mul] using TestFunction.integrable_smul φ hgrad_loc
      have hzero_w : ∫ x, I_w x = 0 := by
        have hpair := ((TauCeti.Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn
          (b i)).integral_lineDeriv_smul_eq_neg_integral_smul φ
        simp only [smul_eq_mul] at hpair
        rw [integral_add hInt1 hInt2, hpair, neg_add_cancel]
      let Ψ_equiv : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
          (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
      have hmp : MeasurePreserving Ψ_equiv (volume.prod volume) volume :=
        insertNth_volume_preserving i
      have hInt_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ I_w (Ψ p.1 p.2))
          (volume.prod volume) :=
        (hmp.integrable_comp_emb Ψ_equiv.measurableEmbedding).mpr (hInt1.add hInt2)
      have hInt_eq : ∫ x, I_w x = ∫ y : Fin n → ℝ, ∫ t : ℝ, I_w (Ψ t y) := by
        rw [← hmp.integral_comp']
        exact MeasureTheory.integral_prod_symm
          (fun p : ℝ × (Fin n → ℝ) ↦ I_w (Ψ p.1 p.2)) hInt_p
      have hae_slice : ∀ idx (hidx : idx ∈ G.activeCells Ω),
          ((fun x ↦ innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w x) (b i))
            =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)]
            fun x ↦ lineDeriv ℝ (g_cell idx hidx) x (b i)) →
          ∀ᵐ y : Fin n → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
            Ψ t y ∈ (G.cutCell Ω idx : Set _) →
              TauCeti.Wkp.value 1 w (Ψ t y) = g_cell idx hidx (Ψ t y) ∧
              innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w (Ψ t y)) (b i) =
                lineDeriv ℝ (g_cell idx hidx) (Ψ t y) (b i) := by
        intro idx hidx hwk
        have h1 := (ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet).mp (hw_cell idx hidx)
        have h2 := (ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet).mp hwk
        have h12 : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
            Ψ p.2 p.1 ∈ (G.cutCell Ω idx : Set _) →
              TauCeti.Wkp.value 1 w (Ψ p.2 p.1) = g_cell idx hidx (Ψ p.2 p.1) ∧
              innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 w (Ψ p.2 p.1)) (b i) =
                lineDeriv ℝ (g_cell idx hidx) (Ψ p.2 p.1) (b i) := by
          filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae
            (hmp.quasiMeasurePreserving.ae (h1.and h2))] with p ⟨hp1, hp2⟩ hmem
          exact ⟨hp1 hmem, hp2 hmem⟩
        exact Measure.ae_ae_of_ae_prod h12
      have hslice_eq : ∀ᵐ y : Fin n → ℝ ∂volume, ∫ t : ℝ, I_w (Ψ t y) = ζ y • diff y := by
        filter_upwards [hInt_p.prod_left_ae, hae_slice idx₁ hidx₁ hweak₁,
          hae_slice idx₂ hidx₂ hweak₂] with y hy_int hy₁_ae hy₂_ae
        have hφ_val : ∀ t : ℝ, (φ : _ → ℝ) (Ψ t y) = η t * ζ y := fun t ↦ by
          change φ_fn (Ψ t y) = η t * ζ y
          simp [φ_fn, Ψ]
        have hφ_ld : ∀ t : ℝ, lineDeriv ℝ (φ : _ → ℝ) (Ψ t y) (b i) = deriv η t * ζ y :=
          fun t ↦ lineDeriv_mul_insertNth_eq i (hη_cd.differentiable (by simp)) ζ t y
        by_cases hy_ball : y ∈ Metric.ball y₁ r
        · have hyBy : y ∈ B_y :=
            (hball_sub (Set.mk_mem_prod ⟨sub_lt_self c hr, lt_add_of_pos_right c hr⟩ hy_ball)).2.2
          have hsupp_t : ∀ t : ℝ, t ∉ Ioo (c - r₂) (c + r₂) → I_w (Ψ t y) = 0 := by
            intro t ht
            have hnt : t ∉ tsupport η := fun hmem ↦ ht (hη_ts hmem)
            have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport hnt
            have hη'0 : deriv η t = 0 := by
              rw [(notMem_tsupport_iff_eventuallyEq.mp hnt).deriv_eq]
              simp
            simp [I_w, hφ_val t, hφ_ld t, hη0, hη'0]
          have hsplit : ∫ t : ℝ, I_w (Ψ t y) =
              (∫ t in (c - r₂)..c, I_w (Ψ t y)) + (∫ t in c..(c + r₂), I_w (Ψ t y)) := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (c - r₂) (c + r₂))
              (fun t ht ↦ hsupp_t t fun ht' ↦ ht (Ioo_subset_Ioc_self ht')),
              ← intervalIntegral.integral_of_le (by linarith : c - r₂ ≤ c + r₂),
              ← intervalIntegral.integral_add_adjacent_intervals
                hy_int.intervalIntegrable hy_int.intervalIntegrable]
          have hI₁ := intervalIntegral_cutCell_bump G Ω i w φ hη_cd y hφ_val hφ_ld
            (hU_open idx₁ hidx₁) (hg_cell_cd idx₁ hidx₁) (a := c - r₂) (b := c)
            (sub_le_self c hr₂.le)
            (fun t ht ↦
              have ht_mem : t ∈ Ioo (c - r) (c + r) :=
                ⟨by linarith [ht.1, hr, hr₂_eq], by linarith [ht.2, hr, hr₂_eq]⟩
              (hball_sub (Set.mk_mem_prod ht_mem hy_ball)).1.1.2)
            (fun t ht ↦ by
              have ht_mem : t ∈ Ioo (c - r) (c + r) :=
                ⟨by linarith [ht.1, hr, hr₂_eq], by linarith [ht.2, hr, hr₂_eq]⟩
              have htW := hball_sub (Set.mk_mem_prod ht_mem hy_ball)
              refine ⟨?_, htW.1.1.1⟩
              simp only [SetLike.mem_coe, CartesianGrid.mem_cell_iff]
              intro s
              by_cases hsi : s = i
              · subst hsi; simpa [hc₁] using ⟨htW.2.1.1, ht.2⟩
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi; simpa using hyBy.1 k)
            hy₁_ae
          have hI₂ := intervalIntegral_cutCell_bump G Ω i w φ hη_cd y hφ_val hφ_ld
            (hU_open idx₂ hidx₂) (hg_cell_cd idx₂ hidx₂) (a := c) (b := c + r₂)
            (le_add_of_nonneg_right hr₂.le)
            (fun t ht ↦
              have ht_mem : t ∈ Ioo (c - r) (c + r) :=
                ⟨by linarith [ht.1, hr, hr₂_eq], by linarith [ht.2, hr, hr₂_eq]⟩
              (hball_sub (Set.mk_mem_prod ht_mem hy_ball)).1.2)
            (fun t ht ↦ by
              have ht_mem : t ∈ Ioo (c - r) (c + r) :=
                ⟨by linarith [ht.1, hr, hr₂_eq], by linarith [ht.2, hr, hr₂_eq]⟩
              have htW := hball_sub (Set.mk_mem_prod ht_mem hy_ball)
              refine ⟨?_, htW.1.1.1⟩
              simp only [SetLike.mem_coe, CartesianGrid.mem_cell_iff]
              intro s
              by_cases hsi : s = i
              · subst hsi; simpa [c] using ⟨ht.1, htW.2.1.2⟩
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi
                rw [← hrest _ (Fin.succAbove_ne i k)]
                simpa using hyBy.1 k)
            hy₂_ae
          have hη_left : η (c - r₂) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ (hη_ts hmem).1.false
          have hη_right : η (c + r₂) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ (hη_ts hmem).2.false
          rw [hsplit, hI₁, hI₂, hη_c, hη_left, hη_right, smul_eq_mul]
          dsimp only [diff]
          ring
        · have hny : y ∉ tsupport ζ := fun hmem ↦ hy_ball (hζ_ts hmem)
          have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hny
          have hzero_t : ∀ t : ℝ, I_w (Ψ t y) = 0 := fun t ↦ by
            simp [I_w, hφ_val t, hφ_ld t, hζ0]
          simp [hzero_t, hζ0]
      rw [← hInt_eq.symm.trans hzero_w]
      exact (integral_congr_ae hslice_eq).symm
    have hdiff_on := Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' measurableSet_ball).mpr hdiff_ae0)
      Metric.isOpen_ball hdiff_cont continuousOn_const
    exact sub_eq_zero.mp (hdiff_on (Metric.mem_ball_self hr))
  have hy₀_cl : y₀ ∈ closure B_y := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁Ω⟩ := Metric.isOpen_iff.mp (Ω.isOpen.preimage hΨ_cont_y) y₀
      (by simpa [hΨ_z] using hzΩ)
    let δ := min ε δ₁
    have hδ : 0 < δ := lt_min hε hδ₁
    let mid : Fin n → ℝ := fun k ↦
      (G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc +
        G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ) / 2
    let θ : ℝ := min (1 / 2) (δ / (2 * (‖mid - y₀‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y_θ : Fin n → ℝ := (1 - θ) • y₀ + θ • mid
    have hdist_lt : dist y_θ y₀ < δ := by
      have hsub : y_θ - y₀ = θ • (mid - y₀) := by ext k; simp [y_θ]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (2 * (‖mid - y₀‖ + 1))))
        (norm_nonneg (mid - y₀))
      have hlt : δ / (2 * (‖mid - y₀‖ + 1)) * ‖mid - y₀‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (mid - y₀)]
      exact lt_of_le_of_lt hmul hlt
    refine ⟨y_θ, ⟨fun k ↦ ?_, hδ₁Ω (mem_ball_iff_norm.mpr
        (by simpa [dist_eq_norm] using hdist_lt.trans_le (min_le_right _ _)))⟩,
      by rw [dist_comm]; exact hdist_lt.trans_le (min_le_left _ _)⟩
    have hk_lt := G.coords_castSucc_lt_succ (i.succAbove k) (idx₁ (i.succAbove k))
    have hyk := hz₁ (i.succAbove k)
    have hmid_lo : G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc < mid k := by
      dsimp only [mid]; linarith
    have hmid_hi : mid k < G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ := by
      dsimp only [mid]; linarith
    have : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    change G.coords (i.succAbove k) (idx₁ (i.succAbove k)).castSucc <
        (1 - θ) * y₀ k + θ * mid k ∧
      (1 - θ) * y₀ k + θ * mid k < G.coords (i.succAbove k) (idx₁ (i.succAbove k)).succ
    constructor <;> nlinarith [show y₀ k = z (i.succAbove k) from rfl]
  have hz_U₁ : z ∈ U_cell idx₁ hidx₁ := hcl_sub idx₁ hidx₁
    (mem_closure_cutCell_of_mem_closure_cell (by simpa [CartesianGrid.closure_cell] using hz₁) hzΩ)
  have hz_U₂ : z ∈ U_cell idx₂ hidx₂ := hcl_sub idx₂ hidx₂
    (mem_closure_cutCell_of_mem_closure_cell (by simpa [CartesianGrid.closure_cell] using hz₂) hzΩ)
  have hcont₁ : ContinuousAt (fun y : Fin n → ℝ ↦ g_cell idx₁ hidx₁ (Ψ c y)) y₀ :=
    ((hg_cell_cd idx₁ hidx₁).continuousOn.continuousAt
      ((hU_open idx₁ hidx₁).mem_nhds (by simpa [hΨ_z] using hz_U₁))).comp hΨ_cont_y.continuousAt
  have hcont₂ : ContinuousAt (fun y : Fin n → ℝ ↦ g_cell idx₂ hidx₂ (Ψ c y)) y₀ :=
    ((hg_cell_cd idx₂ hidx₂).continuousOn.continuousAt
      ((hU_open idx₂ hidx₂).mem_nhds (by simpa [hΨ_z] using hz_U₂))).comp hΨ_cont_y.continuousAt
  have hneBot : (𝓝[B_y] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy₀_cl
  rw [← hΨ_z]
  exact tendsto_nhds_unique_of_eventuallyEq hcont₁.continuousWithinAt hcont₂.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun y hy ↦ hΨ_face y hy)

private lemma agree_on_closure_inter {n : ℕ} (G : CartesianGrid (n + 1))
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (U_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (g_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hU_open : ∀ idx hidx, IsOpen (U_cell idx hidx))
    (hcl_sub : ∀ idx hidx,
      closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U_cell idx hidx)
    (hg_cell_cd : ∀ idx hidx, ContDiffOn ℝ ∞ (g_cell idx hidx) (U_cell idx hidx))
    (w : TauCeti.Wkp volume Ω 2 1)
    (hw_cell : ∀ idx (hidx : idx ∈ G.activeCells Ω),
      (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        g_cell idx hidx)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hzΩ : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {idx₁ idx₂ : G.Index} :
    ∀ (m : ℕ), (Finset.univ.filter fun k : Fin (n + 1) ↦ idx₁ k ≠ idx₂ k).card = m →
      (hidx₁ : idx₁ ∈ G.activeCells Ω) → (hidx₂ : idx₂ ∈ G.activeCells Ω) →
      z ∈ closure (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      z ∈ closure (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      g_cell idx₁ hidx₁ z = g_cell idx₂ hidx₂ z := by
  intro m
  induction m generalizing idx₁ with
  | zero =>
    intro hm hidx₁ hidx₂ _ _
    have hempty : Finset.univ.filter (fun k : Fin (n + 1) ↦ idx₁ k ≠ idx₂ k) = ∅ :=
      Finset.card_eq_zero.mp hm
    have hidxeq : idx₁ = idx₂ := by
      ext k
      by_contra hne
      have hmem : k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ idx₁ k ≠ idx₂ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun heq ↦ hne (congrArg Fin.val heq)⟩
      rw [hempty] at hmem
      simp at hmem
    subst hidxeq
    rfl
  | succ m ih =>
    intro hm hidx₁ hidx₂ hz₁ hz₂
    have hne : (Finset.univ.filter fun k : Fin (n + 1) ↦ idx₁ k ≠ idx₂ k).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hki : idx₁ i ≠ idx₂ i := (Finset.mem_filter.mp hi).2
    have hz₁_box : ∀ k, G.coords k (idx₁ k).castSucc ≤ z k ∧ z k ≤ G.coords k (idx₁ k).succ := by
      simpa [CartesianGrid.closure_cell] using hz₁
    have hz₂_box : ∀ k, G.coords k (idx₂ k).castSucc ≤ z k ∧ z k ≤ G.coords k (idx₂ k).succ := by
      simpa [CartesianGrid.closure_cell] using hz₂
    let idx' : G.Index := Function.update idx₁ i (idx₂ i)
    have hz' : z ∈ closure (G.cell idx' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [CartesianGrid.closure_cell, Set.mem_ofPred_eq]
      intro k
      by_cases hki' : k = i
      · rw [hki']; simpa [idx'] using hz₂_box i
      · dsimp only [idx']; rw [Function.update_of_ne hki']; exact hz₁_box k
    have hidx' : idx' ∈ G.activeCells Ω := by
      rw [CartesianGrid.mem_activeCells_iff]
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hcl := mem_closure_cutCell_of_mem_closure_cell hz' hzΩ
      rw [hempty, closure_empty] at hcl
      exact hcl
    have hrest : ∀ k, k ≠ i → idx₁ k = idx' k := fun k hk ↦ by simp [idx', hk]
    have hstep1 : g_cell idx₁ hidx₁ z = g_cell idx' hidx' z := by
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hki) with hlt | hgt
      · have hle : (idx₁ i).succ ≤ (idx₂ i).castSucc := Nat.succ_le_of_lt hlt
        have h1 : G.coords i (idx₁ i).succ ≤ G.coords i (idx₂ i).castSucc := G.coords_mono i hle
        have hc : G.coords i (idx₁ i).succ = G.coords i (idx₂ i).castSucc :=
          le_antisymm h1 (by linarith [(hz₁_box i).2, (hz₂_box i).1])
        have hstep : (idx' i).val = (idx₁ i).val + 1 := by
          have heq : (idx₁ i).succ = (idx₂ i).castSucc := (G.strictMono i).injective hc
          simpa [idx', Fin.ext_iff] using heq.symm
        exact step_agree_of_adjacent G Ω U_cell g_cell hU_open hcl_sub hg_cell_cd w hw_cell
          hidx₁ hidx' i hstep hrest hzΩ hz₁ hz'
      · have hle : (idx₂ i).succ ≤ (idx₁ i).castSucc := Nat.succ_le_of_lt hgt
        have h1 : G.coords i (idx₂ i).succ ≤ G.coords i (idx₁ i).castSucc := G.coords_mono i hle
        have hc : G.coords i (idx₂ i).succ = G.coords i (idx₁ i).castSucc :=
          le_antisymm h1 (by linarith [(hz₁_box i).1, (hz₂_box i).2])
        have hstep : (idx₁ i).val = (idx' i).val + 1 := by
          have heq : (idx₂ i).succ = (idx₁ i).castSucc := (G.strictMono i).injective hc
          simpa [idx', Fin.ext_iff] using heq.symm
        exact (step_agree_of_adjacent G Ω U_cell g_cell hU_open hcl_sub hg_cell_cd w hw_cell
          hidx' hidx₁ i hstep (fun k hk ↦ (hrest k hk).symm) hzΩ hz' hz₁).symm
    have hcard' : (Finset.univ.filter fun k : Fin (n + 1) ↦ idx' k ≠ idx₂ k).card = m := by
      have hfil : Finset.univ.filter (fun k : Fin (n + 1) ↦ idx' k ≠ idx₂ k) =
          (Finset.univ.filter fun k : Fin (n + 1) ↦ idx₁ k ≠ idx₂ k).erase i := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        by_cases hki' : k = i
        · subst hki'; simp [idx']
        · simp [idx', hki']
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩), hm]
      simp
    exact hstep1.trans (ih hcard' hidx' hidx₂ hz' hz₂)

private lemma exists_continuousOn_of_wkp_one_of_isPiecewiseSmooth {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPiecewiseSmooth G Ω f) (w : TauCeti.Wkp volume Ω 2 1)
    (hw : (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] f) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      f =ᵐ[volume.restrict (Ω : Set _)] g := by
  classical
  cases d with
  | zero =>
    exact ⟨fun _ ↦ f 0, continuousOn_const,
      Filter.Eventually.of_forall fun x ↦ by rw [Subsingleton.elim x 0]⟩
  | succ n =>
    have hpiece_data : ∀ idx ∈ G.activeCells Ω,
        ∃ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) (g_idx : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          IsOpen U ∧ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U ∧
          ContDiffOn ℝ ∞ g_idx U ∧
          f =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))] g_idx := by
      intro idx hidx
      obtain ⟨U, hU, hcl, g_idx, hg_idx, hae⟩ := hf idx hidx
      exact ⟨U, g_idx, hU, hcl, hg_idx, hae⟩
    choose U_cell g_cell hU_open hcl_sub hg_cell_cd hfae_cell using hpiece_data
    have hw_cell : ∀ idx (hidx : idx ∈ G.activeCells Ω),
        (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          g_cell idx hidx := fun idx hidx ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hw,
        hfae_cell idx hidx] with x hx1 hx2
      exact hx1.trans hx2
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      if h : ∃ idx ∈ G.activeCells Ω,
          x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))
      then g_cell h.choose h.choose_spec.1 x else 0
    have hagree : ∀ {x : EuclideanSpace ℝ (Fin (n + 1))},
        x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ idx (hidx : idx ∈ G.activeCells Ω),
          x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          g x = g_cell idx hidx x := by
      intro x hxΩ idx hidx hxcl
      have hex : ∃ idx' ∈ G.activeCells Ω,
          x ∈ closure (G.cutCell Ω idx' : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        ⟨idx, hidx, hxcl⟩
      have hg_eq : g x = g_cell hex.choose hex.choose_spec.1 x := by
        dsimp only [g]; exact dite_eq_left_of_eq_true (eq_true hex)
      rw [hg_eq]
      exact agree_on_closure_inter G Ω U_cell g_cell hU_open hcl_sub hg_cell_cd w hw_cell hxΩ
        _ rfl hex.choose_spec.1 hidx
        (closure_mono (SetLike.coe_subset_coe.mpr (G.cutCell_le_cell Ω _)) hex.choose_spec.2)
        (closure_mono (SetLike.coe_subset_coe.mpr (G.cutCell_le_cell Ω _)) hxcl)
    have hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro x hxΩ
      rw [continuousWithinAt_iff_continuousAt (Ω.isOpen.mem_nhds hxΩ), ContinuousAt,
        Filter.tendsto_iff_forall_eventually_mem]
      intro s hs
      let S := (G.activeCells Ω).filter fun idx ↦
        x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))
      let T := (G.activeCells Ω).filter fun idx ↦
        x ∉ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))
      let K : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        ⋃ idx ∈ T, closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1))))
      have hK_closed : IsClosed K := T.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
      have hxK : x ∉ K := by
        simp only [K, mem_iUnion, exists_prop, not_exists, not_and, T, Finset.mem_filter]
        exact fun _ h hxcl ↦ h.2 hxcl
      have hV_mem : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ K ∈ 𝓝 x :=
        (Ω.isOpen.sdiff hK_closed).mem_nhds ⟨hxΩ, hxK⟩
      have hinter_mem :
          (((Ω : Set _) \ K) ∩ ⋂ idx ∈ S,
            {y : EuclideanSpace ℝ (Fin (n + 1)) |
              ∃ hidx : idx ∈ G.activeCells Ω, g_cell idx hidx y ∈ s}) ∈ 𝓝 x := by
        refine Filter.inter_mem hV_mem ((Filter.biInter_finset_mem S).mpr fun idx hidxS ↦ ?_)
        have hidx := (Finset.mem_filter.mp hidxS).1
        have hxcl := (Finset.mem_filter.mp hidxS).2
        have hcont_idx : ContinuousAt (g_cell idx hidx) x :=
          ((hg_cell_cd idx hidx).continuousOn.continuousAt
            ((hU_open idx hidx).mem_nhds (hcl_sub idx hidx hxcl)))
        rw [hagree hxΩ idx hidx hxcl] at hs
        filter_upwards [hcont_idx.preimage_mem_nhds hs] with y hy
        exact ⟨hidx, hy⟩
      filter_upwards [hinter_mem] with y ⟨⟨hyΩ, hyK⟩, hyS⟩
      have hy_cl : y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := subset_closure hyΩ
      rw [← G.iUnion_closure_cutCell_eq_closure Ω hΩsub, mem_iUnion₂] at hy_cl
      obtain ⟨idx, hidx, hy_cl_idx⟩ := hy_cl
      have hx_cl_idx : x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        by_contra hnot
        exact hyK (mem_biUnion (Finset.mem_filter.mpr ⟨hidx, hnot⟩) hy_cl_idx)
      simp only [Set.mem_iInter] at hyS
      obtain ⟨hidx', hmem_s⟩ := hyS idx (Finset.mem_filter.mpr ⟨hidx, hx_cl_idx⟩)
      simpa [hagree hyΩ idx hidx' hy_cl_idx] using hmem_s
    refine ⟨g, hg_cont, ?_⟩
    have hae_union : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have hnull := G.volume_diff_biUnion_cutCell_eq_zero Ω hΩsub
      have hnull' : volume {x : EuclideanSpace ℝ (Fin (n + 1)) |
          ¬ (x ∈ (Ω : Set _) →
            x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set _))} = 0 := by
        convert hnull using 2; ext x; simp
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact ae_iff.mpr hnull'
    have hae_cell : ∀ idx : {idx : G.Index // idx ∈ G.activeCells Ω},
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          x ∈ (G.cutCell Ω idx.1 : Set _) → f x = g_cell idx.1 idx.2 x := fun idx ↦ by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      have hres := (ae_restrict_iff' (G.cutCell Ω idx.1).isOpen.measurableSet).mp
        (hfae_cell idx.1 idx.2)
      filter_upwards [hres] with x hx _ hxcell
      exact hx hxcell
    filter_upwards [hae_union, ae_all_iff.mpr hae_cell,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hux hcells hxΩ
    rw [mem_iUnion₂] at hux
    obtain ⟨idx, hidx, hxcell⟩ := hux
    exact (hcells ⟨idx, hidx⟩ hxcell).trans (hagree hxΩ idx hidx (subset_closure hxcell)).symm

/-- **Braess's piecewise-smooth Sobolev regularity criterion (necessity)**: if `k ≥ 1`,
`Ω ⊆ G.domain`, `f` is piecewise smooth on `(G, Ω)`, and `f` agrees almost everywhere on `Ω` with
a Sobolev function `w ∈ W^{k,2}(Ω)`, then `f` agrees almost everywhere on `Ω` with a function
`g ∈ C^{k-1}(Ω)`. -/
theorem exists_contDiffOn_of_wkp_of_isPiecewiseSmooth {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPiecewiseSmooth G Ω f) (w : TauCeti.Wkp volume Ω 2 k)
    (hw : (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] f) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) g (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      f =ᵐ[volume.restrict (Ω : Set _)] g := by
  induction k, hk using Nat.le_induction generalizing f with
  | base =>
    simp_rw [Nat.sub_self, Nat.cast_zero, contDiffOn_zero]
    exact exists_continuousOn_of_wkp_one_of_isPiecewiseSmooth hΩsub hf w hw
  | succ m hm ih =>
    have hw1 : (TauCeti.Wkp.value 1 (FiniteElement.lowerOrderN Ω (by omega : 1 ≤ m + 1) w) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f := by
      simpa only [FiniteElement.value_lowerOrderN] using hw
    obtain ⟨g, hg_cont, hfg⟩ := exists_continuousOn_of_wkp_one_of_isPiecewiseSmooth hΩsub hf
      (FiniteElement.lowerOrderN Ω (by omega : 1 ≤ m + 1) w) hw1
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hd_all : ∀ j : Fin d, ∃ (dw : TauCeti.Wkp volume Ω 2 m)
        (Gj : EuclideanSpace ℝ (Fin d) → ℝ),
        TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.Wkp.value (m + 1) w)
          (TauCeti.Wkp.value m dw) (b j) ∧
        ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) Gj (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        (TauCeti.Wkp.value m dw : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          Gj := by
      intro j
      obtain ⟨dw, hdw⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value m w (b j)
      have hpiece_dw : IsPiecewiseSmooth G Ω (TauCeti.Wkp.value m dw) := by
        intro idx hidx
        obtain ⟨U, hU, hcl, g_idx, hg_idx, hae_idx⟩ := hf idx hidx
        have hw_idx : (TauCeti.Wkp.value (m + 1) w : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] g_idx := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hw, hae_idx] with x hx1 hx2
          exact hx1.trans hx2
        have hdw_idx := (hdw.mono (G.cutCell_le_domain Ω idx)).congr_ae hw_idx
        have hcd1 : ContDiffOn ℝ 1 g_idx U := hg_idx.of_le (by simp)
        have hsub : (G.cutCell Ω idx : Set _) ⊆ U := subset_closure.trans hcl
        have hloc_ld : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ g_idx x (b j))
            (G.cutCell Ω idx : Set _) volume := by
          have hcont_fd : ContinuousOn (fderiv ℝ g_idx) U :=
            hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
          have hcont_ld : ContinuousOn (fun x ↦ lineDeriv ℝ g_idx x (b j))
              (G.cutCell Ω idx : Set _) := by
            refine ContinuousOn.congr (f := fun x ↦ fderiv ℝ g_idx x (b j))
              ((hcont_fd.clm_apply (continuousOn_const (c := b j))).mono hsub) fun x hx ↦ ?_
            exact ((hcd1.differentiableOn one_ne_zero).differentiableAt
              (hU.mem_nhds (hsub hx))).lineDeriv_eq_fderiv
          exact hcont_ld.locallyIntegrableOn (G.cutCell Ω idx).isOpen.measurableSet
        have hae_ld := hdw_idx.ae_eq_lineDeriv hloc_ld fun x hx ↦
          ((hcd1.differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds (hsub hx))).lineDifferentiableAt
        refine ⟨U, hU, hcl, fun x ↦ fderiv ℝ g_idx x (b j),
          (hg_idx.fderiv_of_isOpen hU (by simp)).clm_apply (contDiffOn_const (c := b j)), ?_⟩
        filter_upwards [hae_ld, ae_restrict_mem (G.cutCell Ω idx).isOpen.measurableSet] with
          x hx hmx
        have hdiff := (hcd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hmx))
        exact hx.trans hdiff.lineDeriv_eq_fderiv
      obtain ⟨Gj, hGj_cd, hGj_ae⟩ := ih hpiece_dw dw EventuallyEq.rfl
      exact ⟨dw, Gj, hdw, hGj_cd, hGj_ae⟩
    choose dw G hdw hG_cd hG_ae using hd_all
    have hdG : ∀ j : Fin d, TauCeti.HasWeakLineDerivOn volume Ω g (G j) (b j) := fun j ↦
      ((hdw j).congr_ae (hw.trans hfg)).congr_ae_deriv (hG_ae j)
    have hG_cd' : ∀ j : Fin d, ContDiffOn ℝ (((m - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (G j)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun j ↦ by
      exact_mod_cast hG_cd j
    obtain ⟨hD, hgD⟩ := TauCeti.contDiffOn_sum_innerSL_and_hasWeakFDerivOn
      (b := b) hG_cd' (hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet) hdG
    have hg_cd := hgD.contDiffOn_succ hg_cont hD
    have hexp : (((m - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 = ((m + 1 - 1 : ℕ) : WithTop ℕ∞) := by
      norm_cast
      omega
    exact ⟨g, hexp ▸ hg_cd, hfg⟩

/-- **Braess's piecewise-smooth Sobolev regularity criterion**: if `k ≥ 1`, `Ω ⊆ G.domain`, and
`f` is piecewise smooth on `(G, Ω)`, then `f` represents an element of `W^{k,2}(Ω)` if and only
if `f` agrees almost everywhere on `Ω` with a function `g ∈ C^{k-1}(Ω)`. -/
theorem exists_wkp_iff_exists_contDiffOn_of_isPiecewiseSmooth {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPiecewiseSmooth G Ω f) :
    (∃ w : TauCeti.Wkp volume Ω 2 k,
        (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) ↔
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) g (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        f =ᵐ[volume.restrict (Ω : Set _)] g :=
  ⟨fun ⟨w, hw⟩ ↦ exists_contDiffOn_of_wkp_of_isPiecewiseSmooth hΩsub hk hf w hw,
    fun ⟨_g, hg_cd, hfg⟩ ↦ exists_wkp_of_isPiecewiseSmooth_of_contDiffOn hΩsub hk hf hfg hg_cd⟩

end BraessNecessity

section Witnesses

private lemma uniformUnitSquare2x2_x0_lt_of_idx0_eq_zero {idx : uniformUnitSquare2x2.Index}
    (h0 : (idx 0 : ℕ) = 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (uniformUnitSquare2x2.cutCell cutTriangleΩ idx : Set (EuclideanSpace ℝ (Fin 2)))) :
    x 0 < 1 / 2 := by
  have hcoord := (uniformUnitSquare2x2.mem_cell_iff.mp hx.1 0).2
  have hval : uniformUnitSquare2x2.coords 0 (idx 0).succ = 1 / 2 := by
    have h1 : ((idx 0).succ : ℕ) = 1 := by simp [h0]
    change (0 : ℝ) + (((idx 0).succ : ℕ) : ℝ) / (2 : ℕ) * ((1 : ℝ) - 0) = 1 / 2
    rw [h1]; norm_num
  linarith

private lemma uniformUnitSquare2x2_half_lt_x0_of_idx0_eq_one {idx : uniformUnitSquare2x2.Index}
    (h0 : (idx 0 : ℕ) = 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (uniformUnitSquare2x2.cutCell cutTriangleΩ idx : Set (EuclideanSpace ℝ (Fin 2)))) :
    1 / 2 < x 0 := by
  have hcoord := (uniformUnitSquare2x2.mem_cell_iff.mp hx.1 0).1
  have hval : uniformUnitSquare2x2.coords 0 (idx 0).castSucc = 1 / 2 := by
    have h1 : ((idx 0).castSucc : ℕ) = 1 := by simp [h0]
    change (0 : ℝ) + (((idx 0).castSucc : ℕ) : ℝ) / (2 : ℕ) * ((1 : ℝ) - 0) = 1 / 2
    rw [h1]; norm_num
  linarith

/-- Positive witness for Braess's criterion: on `uniformUnitSquare2x2` and `cutTriangleΩ`, the
continuous piecewise-linear hat function `max 0 (1 / 2 - x 0)` is piecewise smooth and continuous on
`cutTriangleΩ`, hence represents an element of `W^{1,2}(cutTriangleΩ)` (even though it is not
globally `W^{2,2}`). -/
private theorem cutTriangleΩ_braess_hat_witness :
    let G := uniformUnitSquare2x2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (1 / 2 - x 0)
    IsPiecewiseSmooth G cutTriangleΩ f ∧
      ∃ w : TauCeti.Wkp volume cutTriangleΩ 2 1,
        (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f := by
  intro G f
  have hpiece : IsPiecewiseSmooth G cutTriangleΩ f := by
    intro idx _
    have hlt : (idx 0 : ℕ) < 2 := (idx 0).isLt
    rcases (by omega : (idx 0 : ℕ) = 0 ∨ (idx 0 : ℕ) = 1) with h0 | h0
    · refine ⟨Set.univ, isOpen_univ, subset_univ _, fun x ↦ 1 / 2 - x 0,
        (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).contDiffOn,
        ?_⟩
      filter_upwards [ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet] with x hx
      have hx0 : x 0 < 1 / 2 := uniformUnitSquare2x2_x0_lt_of_idx0_eq_zero h0 hx
      simp only [f]
      exact max_eq_right (by linarith)
    · refine ⟨Set.univ, isOpen_univ, subset_univ _, fun _ ↦ 0, contDiffOn_const, ?_⟩
      filter_upwards [ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet] with x hx
      have hx0 : 1 / 2 < x 0 := uniformUnitSquare2x2_half_lt_x0_of_idx0_eq_one h0 hx
      simp only [f]
      exact max_eq_left (by linarith)
  have hcont_f : ContinuousOn f (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (continuous_const.max
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous)).continuousOn
  refine ⟨hpiece, exists_wkp_of_isPiecewiseSmooth_of_contDiffOn cutTriangleΩ_subset_domain
    (k := 1) le_rfl hpiece EventuallyEq.rfl (by simpa [contDiffOn_zero] using hcont_f)⟩

/-- Negative witness for Braess's criterion: on `uniformUnitSquare2x2` and `cutTriangleΩ`, the
piecewise-constant jump function equal to `1` for `x 0 < 1 / 2` and `0` for `1 / 2 ≤ x 0` is
piecewise smooth on `(uniformUnitSquare2x2, cutTriangleΩ)` yet represents no element of
`W^{1,2}(cutTriangleΩ)`. -/
private theorem cutTriangleΩ_braess_jump_witness :
    let G := uniformUnitSquare2x2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 1 / 2 then 1 else 0
    IsPiecewiseSmooth G cutTriangleΩ f ∧
      ¬ ∃ w : TauCeti.Wkp volume cutTriangleΩ 2 1,
        (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (cutTriangleΩ : Set _)] f := by
  intro G f
  have hpiece : IsPiecewiseSmooth G cutTriangleΩ f := by
    intro idx _
    have hlt : (idx 0 : ℕ) < 2 := (idx 0).isLt
    rcases (by omega : (idx 0 : ℕ) = 0 ∨ (idx 0 : ℕ) = 1) with h0 | h0
    · refine ⟨Set.univ, isOpen_univ, subset_univ _, fun _ ↦ 1, contDiffOn_const, ?_⟩
      filter_upwards [ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet] with x hx
      have hx0 : x 0 < 1 / 2 := uniformUnitSquare2x2_x0_lt_of_idx0_eq_zero h0 hx
      simp only [f]
      exact ite_eq_left hx0
    · refine ⟨Set.univ, isOpen_univ, subset_univ _, fun _ ↦ 0, contDiffOn_const, ?_⟩
      filter_upwards [ae_restrict_mem (G.cutCell cutTriangleΩ idx).isOpen.measurableSet] with x hx
      have hx0 : 1 / 2 < x 0 := uniformUnitSquare2x2_half_lt_x0_of_idx0_eq_one h0 hx
      simp only [f]
      exact ite_eq_right (not_lt.mpr hx0.le)
  refine ⟨hpiece, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨g, hg_cd, hfg⟩ := exists_contDiffOn_of_wkp_of_isPiecewiseSmooth
    cutTriangleΩ_subset_domain (k := 1) le_rfl hpiece w hw
  have hg_cont : ContinuousOn g (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [contDiffOn_zero] using hg_cd
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    (cutTriangleΩ : Set _) ∩ {x | x 0 < 1 / 2}
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    (cutTriangleΩ : Set _) ∩ {x | 1 / 2 < x 0}
  have hS₀_open : IsOpen S₀ :=
    cutTriangleΩ.isOpen.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      continuous_const)
  have hS₁_open : IsOpen S₁ :=
    cutTriangleΩ.isOpen.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous)
  have hg_eq_one : Set.EqOn g (fun _ ↦ 1) S₀ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hS₀_open (hg_cont.mono inter_subset_left)
      continuousOn_const
    have hres : f =ᵐ[volume.restrict S₀] g :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hfg
    filter_upwards [hres, ae_restrict_mem hS₀_open.measurableSet] with x hxg hxS
    rw [← hxg]; simp only [f]; exact ite_eq_left hxS.2
  have hg_eq_zero : Set.EqOn g (fun _ ↦ 0) S₁ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hS₁_open (hg_cont.mono inter_subset_left)
      continuousOn_const
    have hres : f =ᵐ[volume.restrict S₁] g :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hfg
    filter_upwards [hres, ae_restrict_mem hS₁_open.measurableSet] with x hxg hxS
    rw [← hxg]; simp only [f]; exact ite_eq_right (not_lt.mpr hxS.2.le)
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 4]
  have hz : z ∈ (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, mem_cutTriangleΩ_iff]
    norm_num [z]
  have hcont_at : ContinuousAt g z := hg_cont.continuousAt (cutTriangleΩ.isOpen.mem_nhds hz)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (1 / 2) (by norm_num)
  let ε : ℝ := min (δ / 2) (1 / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hε_le : ε ≤ 1 / 8 := min_le_right _ _
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2 - ε, 1 / 4]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2 + ε, 1 / 4]
  have hp₀ : p₀ ∈ S₀ := by
    refine ⟨?_, by simp [p₀]; linarith⟩
    rw [SetLike.mem_coe, mem_cutTriangleΩ_iff]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hp₁ : p₁ ∈ S₁ := by
    refine ⟨?_, by simp [p₁]; linarith⟩
    rw [SetLike.mem_coe, mem_cutTriangleΩ_iff]
    simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hdist₀ : dist p₀ z < δ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₀, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sub_self, abs_zero, sq, mul_zero, add_zero]
    have : 1 / 2 - ε - 1 / 2 = -ε := by ring
    rw [this, abs_neg, abs_of_pos hε_pos, Real.sqrt_mul_self hε_pos.le]
    exact hε_lt_δ
  have hdist₁ : dist p₁ z < δ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₁, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sub_self, abs_zero, sq, mul_zero, add_zero]
    have : 1 / 2 + ε - 1 / 2 = ε := by ring
    rw [this, abs_of_pos hε_pos, Real.sqrt_mul_self hε_pos.le]
    exact hε_lt_δ
  have h0' : |1 - g z| < 1 / 2 := by
    simpa [Real.dist_eq, hg_eq_one hp₀] using hδ hdist₀
  have h1' : |0 - g z| < 1 / 2 := by
    simpa [Real.dist_eq, hg_eq_zero hp₁] using hδ hdist₁
  rw [abs_lt] at h0' h1'
  linarith

end Witnesses

end PaperLib.NumericalAnalysis.CutCellDG

end
