module

public import PaperLib.Analysis.Ultradifferentiable.PeriodicRoumieu.Fourier

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Partial Fourier Characterization on Product Tori $\mathbb{T}^{n+m}$

Splitting homeomorphism $\mathbb{T}^{n+m} \simeq \mathbb{T}^n \times \mathbb{T}^m$, partial
Fourier coefficients $\hat{\psi}(t, \xi)$ with respect to the second block of variables,
commutation of partial differentiation in $t$ under the torus integral, and the mixed
partial-derivative / sub-exponential Fourier-decay characterization of
$\mathcal{E}_{\{\omega\}}(\mathbb{T}^{n+m})$.

## Main declarations

* `Ultradifferentiable.torusSplitHomeo`: canonical homeomorphism
  `PeriodicTorus (n + m) ≃ₜ PeriodicTorus n × PeriodicTorus m`.
* `Ultradifferentiable.partialTorusFourierCoeff`: partial Fourier coefficient $\hat{\psi}(t, \xi)$
  in the second torus block.
* `Ultradifferentiable.HasPartialFourierRoumieuDecay`: joint derivative/decay predicate
  $|\partial_t^\alpha \hat{\psi}(t, \xi)| \le C \exp(\lambda^{-1} \varphi^*(|\alpha|\lambda))
  \exp(-\varepsilon \omega(\sum |\xi_j|))$.
* `Ultradifferentiable.isPeriodicRoumieu_split_iff_partialFourierDecay`: exact equivalence
  between `IsPeriodicRoumieu ω ψ` and continuity together with
  `HasPartialFourierRoumieuDecay`.
-/

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Ultradifferentiable

@[expose] public section

/-! ### 1. Splitting of $\mathbb{T}^{n+m}$, Partial Derivatives, and Partial Fourier Coefficients -/

section PartialFourierSetup

/-- Canonical splitting homeomorphism `PeriodicTorus (n + m) ≃ₜ PeriodicTorus n × PeriodicTorus m`.
-/
def torusSplitHomeo (n m : ℕ) :
    PeriodicTorus (n + m) ≃ₜ PeriodicTorus n × PeriodicTorus m where
  toFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  right_inv p := by
    ext i
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Continuous fun p : PeriodicTorus n × PeriodicTorus m ↦
        Fin.append p.1 p.2 (Fin.castAdd m i)
      simp_rw [Fin.append_left]
      exact (continuous_apply i).comp continuous_fst
    · change Continuous fun p : PeriodicTorus n × PeriodicTorus m ↦
        Fin.append p.1 p.2 (Fin.natAdd n j)
      simp_rw [Fin.append_right]
      exact (continuous_apply j).comp continuous_snd

theorem torusSplitHomeo_apply {n m : ℕ} (z : PeriodicTorus (n + m)) :
    torusSplitHomeo n m z = (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j)) := rfl

theorem torusSplitHomeo_symm_apply {n m : ℕ} (t : PeriodicTorus n) (x : PeriodicTorus m) :
    (torusSplitHomeo n m).symm (t, x) = Fin.append t x := rfl

@[simp]
theorem torusSplitHomeo_symm_torusCoe {n m : ℕ} (t : Fin n → ℝ) (x : Fin m → ℝ) :
    (torusSplitHomeo n m).symm (torusCoe t, torusCoe x) = torusCoe (Fin.append t x) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [torusSplitHomeo, Fin.append_left, torusCoe_apply]
  · simp [torusSplitHomeo, Fin.append_right, torusCoe_apply]

/-- Partial Fourier coefficient $\hat{\psi}(t, \xi)$ of $\psi : \mathbb{T}^{n+m} \to \mathbb{C}$
with respect to the second block of variables `PeriodicTorus m`. -/
noncomputable def partialTorusFourierCoeff {n m : ℕ} (ψ : PeriodicTorus (n + m) → ℂ)
    (t : Fin n → ℝ) (ξ : Fin m → ℤ) : ℂ :=
  torusFourierCoeff (fun x : PeriodicTorus m ↦ ψ ((torusSplitHomeo n m).symm (torusCoe t, x))) ξ

theorem partialTorusFourierCoeff_def {n m : ℕ} (ψ : PeriodicTorus (n + m) → ℂ)
    (t : Fin n → ℝ) (ξ : Fin m → ℤ) :
    partialTorusFourierCoeff ψ t ξ =
      torusFourierCoeff (fun x : PeriodicTorus m ↦ ψ ((torusSplitHomeo n m).symm (torusCoe t, x)))
        ξ := rfl

theorem partialTorusFourierCoeff_periodic {n m : ℕ} (ψ : PeriodicTorus (n + m) → ℂ)
    (ξ : Fin m → ℤ) (k : Fin n → ℤ) :
    Function.Periodic (fun t ↦ partialTorusFourierCoeff ψ t ξ)
      (fun i ↦ (k i : ℝ) * (2 * Real.pi)) := fun t ↦ by
  simp only [partialTorusFourierCoeff]
  have hcoe : torusCoe (t + fun i ↦ (k i : ℝ) * (2 * Real.pi)) = torusCoe t := by
    ext i; simp [← zsmul_eq_mul]
  rw [hcoe]

private noncomputable def appendLeftCLM (n m : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + m) → ℝ) where
  toFun t' := Fin.append t' 0
  map_add' a b := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' c a := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  cont := by
    refine continuous_pi fun r ↦ Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
    · simp_rw [Fin.append_left]; exact continuous_apply p
    · simp_rw [Fin.append_right]; exact continuous_const

private noncomputable def appendRightCLM (n m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (n + m) → ℝ) where
  toFun x' := Fin.append 0 x'
  map_add' a b := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' c a := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  cont := by
    refine continuous_pi fun r ↦ Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
    · simp_rw [Fin.append_left]; exact continuous_const
    · simp_rw [Fin.append_right]; exact continuous_apply q

private noncomputable def projLeftCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun z i := z (Fin.castAdd m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)

private noncomputable def projRightCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun z j := z (Fin.natAdd n j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j)

private noncomputable def appendScaleRightCLM (n m : ℕ) :
    (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 ((2 * Real.pi) • p.2)
  map_add' a b := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' c a := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right, smul_smul]; ring
  cont := by
    refine continuous_pi fun r ↦ Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
    · simp_rw [Fin.append_left]; exact (continuous_apply p).comp continuous_fst
    · simp_rw [Fin.append_right]
      exact continuous_const.mul ((continuous_apply q).comp continuous_snd)

private lemma torusLift_comp_torusToUnitHomeo_symm {n : ℕ} (f : PeriodicTorus n → ℂ)
    (y : Fin n → ℝ) :
    (f ∘ (torusToUnitHomeo n).symm) (fun i ↦ (y i : UnitAddCircle)) =
      torusLift f ((2 * Real.pi) • y) := by
  simp only [Function.comp_apply, torusLift_apply]
  congr 1; ext i; simp [mul_comm]

private lemma partialTorusFourierCoeff_eq_integral {n m : ℕ} {ψ : PeriodicTorus (n + m) → ℂ}
    (hψ : Continuous ψ) (t : Fin n → ℝ) (ξ : Fin m → ℤ) :
    partialTorusFourierCoeff ψ t ξ =
      ∫ y : Fin m → ℝ in {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1},
        (∏ j : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (-ξ j : ℂ) * (y j : ℂ))) *
          torusLift ψ (Fin.append t ((2 * Real.pi) • y)) := by
  let f' : C(UnitAddTorus (Fin m), ℂ) :=
    ⟨(fun x : PeriodicTorus m ↦ ψ ((torusSplitHomeo n m).symm (torusCoe t, x))) ∘
        (torusToUnitHomeo m).symm,
      hψ.comp ((torusSplitHomeo n m).symm.continuous.comp
        ((continuous_const.prodMk continuous_id).comp (torusToUnitHomeo m).symm.continuous))⟩
  rw [partialTorusFourierCoeff, torusFourierCoeff_eq_mFourierCoeff]
  change _root_.UnitAddTorus.mFourierCoeff f' ξ = _
  rw [_root_.UnitAddTorus.mFourierCoeff_eq_integral f' ξ (0 : Fin m → ℝ)]
  have hs_eq : {y : Fin m → ℝ | ∀ i : Fin m, y i ∈ Set.Ioc ((0 : Fin m → ℝ) i)
      ((0 : Fin m → ℝ) i + 1)} = {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} := by
    ext y; simp
  have hs_meas : MeasurableSet {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} := by
    rw [show {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} =
      Set.univ.pi fun _ : Fin m ↦ Set.Ioc 0 1 from by ext y; simp]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  rw [hs_eq]
  simp only [smul_eq_mul]
  refine setIntegral_congr_fun hs_meas fun y _ ↦ ?_
  have h1 : _root_.UnitAddTorus.mFourier (-ξ) (fun j ↦ (y j : UnitAddCircle)) =
      ∏ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * (-ξ j : ℂ) * (y j : ℂ)) := by
    simp only [_root_.UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fourier_coe_apply]
    congr 1; push_cast; ring
  have h2 : f' (fun j ↦ (y j : UnitAddCircle)) =
      torusLift ψ (Fin.append t ((2 * Real.pi) • y)) :=
    (torusLift_comp_torusToUnitHomeo_symm
      (fun x : PeriodicTorus m ↦ ψ ((torusSplitHomeo n m).symm (torusCoe t, x))) y).trans
      (by rw [torusLift_apply, torusSplitHomeo_symm_torusCoe, torusLift_apply])
  rw [h1, h2]

private lemma partialDerivVec_comp_append_left {n m : ℕ} (G : (Fin (n + m) → ℝ) → ℂ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : Fin m → ℝ) :
    ∀ (k : ℕ) (α : MultiIndex n), α.degree = k → ∀ t : Fin n → ℝ,
      partialDerivVec ℝ α (fun t' ↦ G (Fin.append t' x)) t =
        partialDerivVec ℝ (Fin.append α 0) G (Fin.append t x)
  | 0, α, hdeg, t => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    have h0 : (Fin.append (0 : MultiIndex n) (0 : MultiIndex m) : MultiIndex (n + m)) = 0 := by
      ext r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;>
        simp [Fin.append_left, Fin.append_right]
    simp [h0, partialDerivVec_zero]
  | k + 1, α, hdeg, t => by
    have hα_ne : α ≠ 0 := fun h ↦ by subst h; simp at hdeg
    obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 < α i := by
      by_contra! h; exact hα_ne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let α' : MultiIndex n := α - Pi.single i 1
    have hα_eq : α = Pi.single i 1 + α' := by
      ext r; by_cases hr : r = i
      · subst hr; simp only [α', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [α', hr]
    have hα'_deg : α'.degree = k := by
      have h := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h; omega
    have heq_app : (fun t' : Fin n → ℝ ↦ Fin.append t' x) =
        (fun t' : Fin n → ℝ ↦ appendLeftCLM n m t') + fun _ ↦ Fin.append 0 x := by
      funext t'; ext r
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r <;>
        simp [appendLeftCLM, Fin.append_left, Fin.append_right]
    have hG_comp : ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ G (Fin.append t' x)) := by
      have heqG : (fun t' : Fin n → ℝ ↦ G (Fin.append t' x)) =
          fun t' ↦ G (appendLeftCLM n m t' + Fin.append 0 x) := by
        funext t'; exact congrArg G (congrFun heq_app t')
      rw [heqG]
      exact hG.comp ((appendLeftCLM n m).contDiff.add contDiff_const)
    have ih : partialDerivVec ℝ α' (fun t' ↦ G (Fin.append t' x)) =
        fun t' ↦ partialDerivVec ℝ (Fin.append α' 0) G (Fin.append t' x) :=
      funext fun t' ↦ partialDerivVec_comp_append_left G hG x k α' hα'_deg t'
    have happ_eq : Fin.append (Pi.single i 1 + α') (0 : MultiIndex m) =
        Pi.single (Fin.castAdd m i) 1 + Fin.append α' 0 := by
      ext r
      refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
      · by_cases hp : p = i
        · subst hp; simp [Fin.append_left]
        · simp [Fin.append_left, hp, Fin.castAdd_inj]
      · simp [Fin.append_right, Pi.single_apply, Fin.ext_iff]; omega
    conv_lhs => rw [hα_eq]
    rw [partialDerivVec_single_add (𝕜 := ℝ) i α' (hG_comp.contDiffAt.of_le (by simp)), ih,
      hα_eq, happ_eq, partialDerivVec_single_add (𝕜 := ℝ) (Fin.castAdd m i) (Fin.append α' 0)
        (hG.contDiffAt.of_le (by simp))]
    have hpd_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ (Fin.append α' 0) G) :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (MultiIndex.degree (Fin.append α' (0 : MultiIndex m))) ↦
          Fin (n + m) → ℝ) ℂ
        _).contDiff.comp (hG.iteratedFDeriv_right (by simp))
    have hderiv := (hpd_cd.differentiable (by simp) (Fin.append t x)).hasFDerivAt
    have hL₀ : HasFDerivAt (fun t' : Fin n → ℝ ↦ Fin.append t' x) (appendLeftCLM n m) t := by
      have heq_f : (fun t' : Fin n → ℝ ↦ Fin.append t' x) =
          fun t' ↦ appendLeftCLM n m t' + Fin.append 0 x := by
        funext t'; exact congrFun heq_app t'
      rw [heq_f]
      exact (appendLeftCLM n m).hasFDerivAt.add_const (Fin.append 0 x)
    have hcomp := (hderiv.comp t hL₀).fderiv
    change fderiv ℝ ((partialDerivVec ℝ (Fin.append α' 0) G) ∘
      fun t' : Fin n → ℝ ↦ Fin.append t' x) t (Pi.single i 1) = _
    rw [hcomp]
    refine congrArg (fderiv ℝ (partialDerivVec ℝ (Fin.append α' 0) G) (Fin.append t x)) ?_
    ext r
    refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
    · by_cases hp : p = i
      · subst hp; simp [appendLeftCLM, Fin.append_left]
      · simp [appendLeftCLM, Fin.append_left, hp, Fin.castAdd_inj]
    · change Fin.append (Pi.single i (1 : ℝ)) (0 : Fin m → ℝ) (Fin.natAdd n q) = _
      rw [Fin.append_right]
      exact (Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℝ)
        (by simp [Fin.ext_iff]; omega) (1 : ℝ)).symm

private lemma partialDerivVec_append_prod_aux {n m : ℕ} (g : (Fin n → ℝ) → ℂ)
    (h : (Fin m → ℝ) → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ (k : ℕ) (γ : MultiIndex (n + m)), γ.degree = k → ∀ z : Fin (n + m) → ℝ,
      partialDerivVec ℝ γ (fun z' ↦
          g (fun i ↦ z' (Fin.castAdd m i)) * h (fun j ↦ z' (Fin.natAdd n j))) z =
        partialDerivVec ℝ (fun i ↦ γ (Fin.castAdd m i)) g (fun i ↦ z (Fin.castAdd m i)) *
          partialDerivVec ℝ (fun j ↦ γ (Fin.natAdd n j)) h (fun j ↦ z (Fin.natAdd n j))
  | 0, γ, hdeg, z => by
    have hγ : γ = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hγ
    have hα0 : (fun i ↦ (0 : MultiIndex (n + m)) (Fin.castAdd m i)) = (0 : MultiIndex n) := rfl
    have hβ0 : (fun j ↦ (0 : MultiIndex (n + m)) (Fin.natAdd n j)) = (0 : MultiIndex m) := rfl
    simp only [hα0, hβ0, partialDerivVec_zero]
  | k + 1, γ, hdeg, z => by
    have hγ_ne : γ ≠ 0 := fun h0 ↦ by subst h0; simp at hdeg
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + m), 0 < γ r := by
      by_contra! h0; exact hγ_ne (funext fun q ↦ Nat.eq_zero_of_le_zero (h0 q))
    let γ' : MultiIndex (n + m) := γ - Pi.single r 1
    have hγ_eq : γ = Pi.single r 1 + γ' := by
      ext q; by_cases hq : q = r
      · subst hq; simp only [γ', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [γ', hq]
    have hγ'_deg : γ'.degree = k := by
      have h1 := congr_arg MultiIndex.degree hγ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h1; omega
    let L₁ : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) := projLeftCLM n m
    let L₂ : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) := projRightCLM n m
    have hprod_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun z' : Fin (n + m) → ℝ ↦ g (L₁ z') * h (L₂ z')) :=
      (hg.comp L₁.contDiff).mul (hh.comp L₂.contDiff)
    have ih : partialDerivVec ℝ γ' (fun z' ↦ g (L₁ z') * h (L₂ z')) =
        fun z' ↦ partialDerivVec ℝ (fun i ↦ γ' (Fin.castAdd m i)) g (L₁ z') *
          partialDerivVec ℝ (fun j ↦ γ' (Fin.natAdd n j)) h (L₂ z') :=
      funext fun z' ↦ partialDerivVec_append_prod_aux g h hg hh k γ' hγ'_deg z'
    let α' : MultiIndex n := fun i ↦ γ' (Fin.castAdd m i)
    let β' : MultiIndex m := fun j ↦ γ' (Fin.natAdd n j)
    have hα'_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ α' g) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α'.degree ↦ Fin n → ℝ) ℂ _).contDiff.comp
        (hg.iteratedFDeriv_right (by simp))
    have hβ'_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ β' h) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin β'.degree ↦ Fin m → ℝ) ℂ _).contDiff.comp
        (hh.iteratedFDeriv_right (by simp))
    have hfd₁ : HasFDerivAt (fun z' ↦ partialDerivVec ℝ α' g (L₁ z'))
        ((fderiv ℝ (partialDerivVec ℝ α' g) (L₁ z)).comp L₁) z :=
      ((hα'_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp z L₁.hasFDerivAt
    have hfd₂ : HasFDerivAt (fun z' ↦ partialDerivVec ℝ β' h (L₂ z'))
        ((fderiv ℝ (partialDerivVec ℝ β' h) (L₂ z)).comp L₂) z :=
      ((hβ'_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp z L₂.hasFDerivAt
    have hmul := (hfd₁.mul hfd₂).fderiv
    change partialDerivVec ℝ γ (fun z' ↦ g (L₁ z') * h (L₂ z')) z = _
    rw [hγ_eq, partialDerivVec_single_add (𝕜 := ℝ) r γ' (hprod_cd.contDiffAt.of_le (by simp))]
    change fderiv ℝ (partialDerivVec ℝ γ' (fun z' ↦ g (L₁ z') * h (L₂ z'))) z (Pi.single r 1) = _
    rw [ih]
    change fderiv ℝ ((fun z' ↦ partialDerivVec ℝ α' g (L₁ z')) *
      (fun z' ↦ partialDerivVec ℝ β' h (L₂ z'))) z (Pi.single r 1) = _
    rw [hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · have hL₁ : L₁ (Pi.single (Fin.castAdd m i) 1) = Pi.single i 1 := by
        ext p; simp [L₁, projLeftCLM, Pi.single_apply, Fin.castAdd_inj]
      have hL₂ : L₂ (Pi.single (Fin.castAdd m i) 1) = 0 := by
        ext q
        change (Pi.single (Fin.castAdd m i) (1 : ℝ) : Fin (n + m) → ℝ) (Fin.natAdd n q) = 0
        exact Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℝ)
          (by simp [Fin.ext_iff]; omega) (1 : ℝ)
      have hα_eq : (fun p ↦ ((Pi.single (Fin.castAdd m i) 1 : MultiIndex (n + m)) + γ')
          (Fin.castAdd m p)) = Pi.single i 1 + α' := by
        ext p; simp [α', Pi.single_apply]
      have hβ_eq : (fun q ↦ ((Pi.single (Fin.castAdd m i) 1 : MultiIndex (n + m)) + γ')
          (Fin.natAdd n q)) = β' := by
        ext q
        simp only [Pi.add_apply]
        rw [Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℕ)
          (by simp [Fin.ext_iff]; omega) (1 : ℕ), zero_add]
      rw [hα_eq, hβ_eq, hL₁, hL₂, map_zero, mul_zero, zero_add,
        partialDerivVec_single_add (𝕜 := ℝ) i α' (hg.contDiffAt.of_le (by simp))]
      dsimp [L₁, L₂, projLeftCLM, projRightCLM]; ring
    · have hL₁ : L₁ (Pi.single (Fin.natAdd n j) 1) = 0 := by
        ext p
        change (Pi.single (Fin.natAdd n j) (1 : ℝ) : Fin (n + m) → ℝ) (Fin.castAdd m p) = 0
        exact Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℝ)
          (by simp [Fin.ext_iff]; omega) (1 : ℝ)
      have hL₂ : L₂ (Pi.single (Fin.natAdd n j) 1) = Pi.single j 1 := by
        ext q; simp [L₂, projRightCLM, Pi.single_apply, Fin.natAdd_inj]
      have hα_eq : (fun p ↦ ((Pi.single (Fin.natAdd n j) 1 : MultiIndex (n + m)) + γ')
          (Fin.castAdd m p)) = α' := by
        ext p
        simp only [Pi.add_apply]
        rw [Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℕ)
          (by simp [Fin.ext_iff]; omega) (1 : ℕ), zero_add]
      have hβ_eq : (fun q ↦ ((Pi.single (Fin.natAdd n j) 1 : MultiIndex (n + m)) + γ')
          (Fin.natAdd n q)) = Pi.single j 1 + β' := by
        ext q; simp [β', Pi.single_apply]
      rw [hα_eq, hβ_eq, hL₁, hL₂, map_zero, mul_zero, add_zero,
        partialDerivVec_single_add (𝕜 := ℝ) j β' (hh.contDiffAt.of_le (by simp))]
      dsimp [L₁, L₂, projLeftCLM, projRightCLM]

private lemma iteratedFDeriv_uncurry_left {n m : ℕ} (H : (Fin n → ℝ) → (Fin m → ℝ) → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H.uncurry) (k : ℕ) (p : (Fin n → ℝ) × (Fin m → ℝ))
    (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun t' ↦ H t' p.2) p.1 v =
      iteratedFDeriv ℝ k H.uncurry p
        (fun r ↦ ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ) (v r)) := by
  let L := ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
  have hshift : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ H.uncurry (q + (0, p.2))) :=
    hH.comp (contDiff_id.add contDiff_const)
  have heq : (fun t' ↦ H t' p.2) = (fun q ↦ H.uncurry (q + (0, p.2))) ∘ L := by
    funext t'; simp [L, Function.uncurry_apply_pair]
  rw [heq]
  have hcomp := L.iteratedFDeriv_comp_right hshift p.1 (i := k) (WithTop.coe_le_coe.2 le_top)
  have hadd := congr_fun (iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := H.uncurry) k (0, p.2))
    (L p.1)
  have hL_add : L p.1 + (0, p.2) = p := by ext <;> simp [L]
  rw [hcomp]
  simp only [hadd, hL_add]
  rfl

private lemma contDiff_partialDerivVec_uncurry_left {n m : ℕ}
    (H : (Fin n → ℝ) → (Fin m → ℝ) → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) H.uncurry)
    (α : MultiIndex n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      partialDerivVec ℝ α (fun t' ↦ H t' p.2) p.1) := by
  have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      partialDerivVec ℝ α (fun t' ↦ H t' p.2) p.1) =
      fun p ↦ iteratedFDeriv ℝ α.degree H.uncurry p
        (fun r ↦ ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
          (Pi.single (α.coordFun r) 1)) := by
    funext p
    exact iteratedFDeriv_uncurry_left H hH α.degree p (fun r ↦ Pi.single (α.coordFun r) 1)
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin α.degree ↦ (Fin n → ℝ) × (Fin m → ℝ)) ℂ _).contDiff.comp
    (hH.iteratedFDeriv_right (by simp))

private lemma partialDerivVec_parametric_integral_aux {n m : ℕ} (w : (Fin m → ℝ) → ℂ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ∀ (k : ℕ) (H : (Fin n → ℝ) → (Fin m → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) H.uncurry →
      ∀ (α : MultiIndex n), α.degree = k → ∀ t : Fin n → ℝ,
        partialDerivVec ℝ α
            (fun t' ↦ ∫ y : Fin m → ℝ in {y | ∀ j : Fin m, y j ∈ Set.Ioc 0 1},
              w y * H t' y) t =
          ∫ y : Fin m → ℝ in {y | ∀ j : Fin m, y j ∈ Set.Ioc 0 1},
            w y * partialDerivVec ℝ α (fun t' ↦ H t' y) t
  | 0, H, _, α, hdeg, t => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα; simp [partialDerivVec_zero]
  | k + 1, H, hH, α, hdeg, t => by
    let s₀ : Set (Fin m → ℝ) := {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1}
    let k₀ : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 1
    have hk₀ : IsCompact k₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hs₀k₀ : s₀ ⊆ k₀ := fun y hy j _ ↦ Set.Ioc_subset_Icc_self (hy j)
    have hμs₀ : volume s₀ ≠ ⊤ := ((measure_mono hs₀k₀).trans_lt hk₀.measure_lt_top).ne
    have hα_ne : α ≠ 0 := fun h0 ↦ by subst h0; simp at hdeg
    obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 < α i := by
      by_contra! h0; exact hα_ne (funext fun r ↦ Nat.eq_zero_of_le_zero (h0 r))
    let α' : MultiIndex n := α - Pi.single i 1
    have hα_eq : α = Pi.single i 1 + α' := by
      ext r; by_cases hr : r = i
      · subst hr; simp only [α', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [α', hr]
    have hα'_deg : α'.degree = k := by
      have h1 := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h1; omega
    have hI_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ ∫ y in s₀, w y * H t' y) :=
      ContDiff.parametric_integral hk₀ hs₀k₀ hμs₀ ((hw.comp contDiff_snd).mul hH)
    have ih : partialDerivVec ℝ α' (fun t' ↦ ∫ y in s₀, w y * H t' y) =
        fun t' ↦ ∫ y in s₀, w y * partialDerivVec ℝ α' (fun s ↦ H s y) t' :=
      funext fun t' ↦ partialDerivVec_parametric_integral_aux w hw k H hH α' hα'_deg t'
    let H₁ : (Fin n → ℝ) → (Fin m → ℝ) → ℂ := fun t' y ↦ partialDerivVec ℝ α' (fun s ↦ H s y) t'
    have hH₁_cd : ContDiff ℝ (⊤ : ℕ∞) H₁.uncurry :=
      contDiff_partialDerivVec_uncurry_left H hH α'
    have hI₁_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ ∫ y in s₀, w y * H₁ t' y) :=
      ContDiff.parametric_integral hk₀ hs₀k₀ hμs₀ ((hw.comp contDiff_snd).mul hH₁_cd)
    have hI₁_deriv : fderiv ℝ (fun t' ↦ ∫ y in s₀, w y * H₁ t' y) t (Pi.single i 1) =
        deriv (fun s : ℝ ↦ ∫ y in s₀, w y * H₁ (t + s • Pi.single i 1) y) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ t + s • Pi.single i 1) (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add t
      have hfd := ((hI₁_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        hline)
      simpa [Function.comp_def] using hfd.deriv.symm
    let F : ℝ → (Fin m → ℝ) → ℂ := fun s y ↦ w y * H₁ (t + s • Pi.single i 1) y
    let F' : ℝ → (Fin m → ℝ) → ℂ := fun s y ↦
      w y * fderiv ℝ (fun t' ↦ H₁ t' y) (t + s • Pi.single i 1) (Pi.single i 1)
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F.uncurry := by
      have heq : F.uncurry = fun p : ℝ × (Fin m → ℝ) ↦
          w p.2 * H₁.uncurry (t + p.1 • Pi.single i 1, p.2) := rfl
      rw [heq]
      exact (hw.comp contDiff_snd).mul (hH₁_cd.comp ((contDiff_const.add
        (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd))
    have hF'_cont : Continuous F'.uncurry := by
      let G₁ : (Fin n → ℝ) → (Fin m → ℝ) → ℂ := fun t' y ↦
        fderiv ℝ (fun s' ↦ H₁ s' y) t' (Pi.single i 1)
      have hG₁_cd : ContDiff ℝ (⊤ : ℕ∞) G₁.uncurry := by
        have heq : G₁ = fun t' y ↦
            partialDerivVec ℝ (Pi.single i 1) (fun s' ↦ H₁ s' y) t' := by
          funext t' y
          have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s' ↦ H₁ s' y) :=
            hH₁_cd.comp (contDiff_id.prodMk contDiff_const)
          have h0 : partialDerivVec ℝ (0 : MultiIndex n) (fun s' ↦ H₁ s' y) =
              fun s' ↦ H₁ s' y := funext fun s' ↦ partialDerivVec_zero _ _
          have hstep := partialDerivVec_single_add (𝕜 := ℝ) (x := t') i (0 : MultiIndex n)
            (h1.contDiffAt.of_le (by simp))
          rw [h0, add_zero] at hstep
          exact hstep.symm
        rw [heq]
        exact contDiff_partialDerivVec_uncurry_left H₁ hH₁_cd (Pi.single i 1)
      have heqF' : F'.uncurry = fun p : ℝ × (Fin m → ℝ) ↦
          w p.2 * G₁.uncurry (t + p.1 • Pi.single i 1, p.2) := rfl
      rw [heqF']
      exact ((hw.comp contDiff_snd).mul (hG₁_cd.comp ((contDiff_const.add
        (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd))).continuous
    have hK_comp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ k₀) := isCompact_Icc.prod hk₀
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      (continuous_norm.comp hF'_cont).continuousOn
    have hdiff_pt (s : ℝ) (y : Fin m → ℝ) : HasDerivAt (F · y) (F' s y) s := by
      have hH₁_y : ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ H₁ t' y) :=
        hH₁_cd.comp (contDiff_id.prodMk contDiff_const)
      have hline : HasDerivAt (fun r : ℝ ↦ t + r • Pi.single i 1) (Pi.single i 1) s := by
        simpa using ((hasDerivAt_id s).smul_const (Pi.single i 1)).const_add t
      exact ((hH₁_y.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        hline).const_mul (w y)
    have hF_int : Integrable (F 0) (volume.restrict s₀) := by
      have hcont : ContinuousOn (F 0) k₀ :=
        (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact (hcont.integrableOn_compact hk₀).mono_set hs₀k₀
    have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict s₀) :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbound_int : Integrable (fun _ : Fin m → ℝ ↦ M) (volume.restrict s₀) := by
      have : IsFiniteMeasure (volume.restrict s₀) := ⟨by simpa using hμs₀.lt_top⟩
      exact integrable_const M
    have hs₀_meas : MeasurableSet s₀ := by
      rw [show s₀ = Set.univ.pi fun _ : Fin m ↦ Set.Ioc 0 1 from by ext y; simp [s₀]]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo (-1 : ℝ) 1)
      (x₀ := 0) (μ := volume.restrict s₀) (F := F) (F' := F')
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun s ↦
        (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hF_int hF'_meas
      (ae_restrict_of_forall_mem hs₀_meas fun y hy s hs ↦ by
        have hmem : (s, y) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ k₀ :=
          ⟨Set.Ioo_subset_Icc_self hs, hs₀k₀ hy⟩
        simpa using hM (s, y) hmem)
      hbound_int
      (Eventually.of_forall fun y s _ ↦ hdiff_pt s y)
    rw [hα_eq, partialDerivVec_single_add (𝕜 := ℝ) i α' (hI_cd.contDiffAt.of_le (by simp)), ih,
      hI₁_deriv, hderiv_int.2.deriv]
    refine setIntegral_congr_fun hs₀_meas fun y _ ↦ ?_
    simp only [F', zero_smul, add_zero]
    congr 1
    have hH_y : ContDiff ℝ (⊤ : ℕ∞) (fun s' ↦ H s' y) :=
      hH.comp (contDiff_id.prodMk contDiff_const)
    exact (partialDerivVec_single_add (𝕜 := ℝ) i α' (hH_y.contDiffAt.of_le (by simp))).symm

/-- Smoothness of partial Fourier coefficients `t ↦ partialTorusFourierCoeff ψ t ξ` for any
smooth function `ψ : PeriodicTorus (n + m) → ℂ`. -/
theorem contDiff_partialTorusFourierCoeff {n m : ℕ} {ψ : PeriodicTorus (n + m) → ℂ}
    (hψ : IsSmoothTorus ψ) (ξ : Fin m → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ partialTorusFourierCoeff ψ t ξ) := by
  let s₀ : Set (Fin m → ℝ) := {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1}
  let k₀ : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc 0 1
  have hk₀ : IsCompact k₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hs₀k₀ : s₀ ⊆ k₀ := fun y hy j _ ↦ Set.Ioc_subset_Icc_self (hy j)
  have hμs₀ : volume s₀ ≠ ⊤ := ((measure_mono hs₀k₀).trans_lt hk₀.measure_lt_top).ne
  let w : (Fin m → ℝ) → ℂ := fun y ↦
    ∏ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * (-ξ j : ℂ) * (y j : ℂ))
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_prod fun j _ ↦
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp contDiff_id j : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin m → ℝ ↦ y j)))).cexp)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      w p.2 * torusLift ψ (appendScaleRightCLM n m p)) :=
    (hw_cd.comp contDiff_snd).mul (hψ.comp (appendScaleRightCLM n m).contDiff)
  have heq : (fun t ↦ partialTorusFourierCoeff ψ t ξ) =
      fun t ↦ ∫ y in s₀, w y * torusLift ψ (appendScaleRightCLM n m (t, y)) := by
    funext t; exact partialTorusFourierCoeff_eq_integral hψ.continuous t ξ
  rw [heq]
  exact ContDiff.parametric_integral hk₀ hs₀k₀ hμs₀ hF_cd

/-- Commutation of `t`-derivatives with partial Fourier coefficients: for any `g` representing
the slice `x ↦ ∂_t^α (torusLift ψ)(t, x)`, `∂_t^α \hat{\psi}(t, ξ) = \hat{g}(ξ)`. -/
theorem partialDerivVec_partialTorusFourierCoeff {n m : ℕ} {ψ : PeriodicTorus (n + m) → ℂ}
    (hψ : IsSmoothTorus ψ) (α : MultiIndex n) (t : Fin n → ℝ) (ξ : Fin m → ℤ)
    {g : PeriodicTorus m → ℂ}
    (hg : ∀ x : Fin m → ℝ, torusLift g x =
      partialDerivVec ℝ (Fin.append α 0) (torusLift ψ) (Fin.append t x)) :
    partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t = torusFourierCoeff g ξ := by
  let w : (Fin m → ℝ) → ℂ := fun y ↦
    ∏ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * (-ξ j : ℂ) * (y j : ℂ))
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_prod fun j _ ↦
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp contDiff_id j : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin m → ℝ ↦ y j)))).cexp)
  let H : (Fin n → ℝ) → (Fin m → ℝ) → ℂ :=
    fun t' y ↦ torusLift ψ (appendScaleRightCLM n m (t', y))
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H.uncurry := hψ.comp (appendScaleRightCLM n m).contDiff
  have heq : (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) =
      fun t' ↦ ∫ y in {y : Fin m → ℝ | ∀ j, y j ∈ Set.Ioc 0 1}, w y * H t' y := by
    funext t'; exact partialTorusFourierCoeff_eq_integral hψ.continuous t' ξ
  rw [heq, partialDerivVec_parametric_integral_aux w hw_cd α.degree H hH_cd α rfl t]
  have hper_psi : ∀ y : Fin m → ℝ,
      partialDerivVec ℝ α (fun t' ↦ H t' y) t = torusLift g ((2 * Real.pi) • y) := fun y ↦ by
    change partialDerivVec ℝ α (fun t' ↦ torusLift ψ (Fin.append t' ((2 * Real.pi) • y))) t =
      torusLift g ((2 * Real.pi) • y)
    rw [partialDerivVec_comp_append_left (torusLift ψ) hψ ((2 * Real.pi) • y) α.degree α rfl t,
      hg ((2 * Real.pi) • y)]
  simp_rw [hper_psi]
  have hpd_cont : Continuous (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ)) :=
    ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (MultiIndex.degree (Fin.append α (0 : MultiIndex m))) ↦ Fin (n + m) → ℝ) ℂ
      _).contDiff.comp (hψ.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
  have hg_lift_cont : Continuous (torusLift g) := by
    rw [show torusLift g = fun x ↦ partialDerivVec ℝ (Fin.append α 0) (torusLift ψ)
        (Fin.append t 0 + appendRightCLM n m x) from funext fun x ↦ by
      rw [hg x]
      congr 1; ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
        simp [appendRightCLM, Fin.append_left, Fin.append_right]]
    exact hpd_cont.comp (continuous_const.add (appendRightCLM n m).continuous)
  have hg_cont : Continuous g :=
    (isOpenQuotientMap_torusCoe (n := m)).isQuotientMap.continuous_iff.2 hg_lift_cont
  let g' : C(UnitAddTorus (Fin m), ℂ) :=
    ⟨g ∘ (torusToUnitHomeo m).symm, hg_cont.comp (torusToUnitHomeo m).symm.continuous⟩
  rw [torusFourierCoeff_eq_mFourierCoeff]
  change _ = _root_.UnitAddTorus.mFourierCoeff g' ξ
  rw [_root_.UnitAddTorus.mFourierCoeff_eq_integral g' ξ (0 : Fin m → ℝ)]
  have hs_eq : {y : Fin m → ℝ | ∀ i : Fin m, y i ∈ Set.Ioc ((0 : Fin m → ℝ) i)
      ((0 : Fin m → ℝ) i + 1)} = {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} := by
    ext y; simp
  have hs_meas : MeasurableSet {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} := by
    rw [show {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Ioc 0 1} =
      Set.univ.pi fun _ : Fin m ↦ Set.Ioc 0 1 from by ext y; simp]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  rw [hs_eq]
  simp only [smul_eq_mul]
  refine setIntegral_congr_fun hs_meas fun y _ ↦ ?_
  have h1 : _root_.UnitAddTorus.mFourier (-ξ) (fun j ↦ (y j : UnitAddCircle)) = w y := by
    simp only [w, _root_.UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  have h2 : g' (fun j ↦ (y j : UnitAddCircle)) = torusLift g ((2 * Real.pi) • y) :=
    torusLift_comp_torusToUnitHomeo_symm g y
  rw [h1, h2]

end PartialFourierSetup

/-! ### 2. Partial Fourier Characterization $\mathcal{E}_{\{\omega\}}(\mathbb{T}^{n+m})$ -/

section PartialFourierCharacterization

/-- Mixed partial-derivative and Fourier-decay estimate for
`ψ : PeriodicTorus (n + m) → ℂ`: each `t ↦ \hat{\psi}(t, ξ)` is smooth and satisfies
`‖∂_t^α \hat{\psi}(t, ξ)‖ ≤ C * exp (λ⁻¹ * φ^*(|α| λ)) * exp (-ε * ω (∑ j, |ξ j|))`. -/
def HasPartialFourierRoumieuDecay {n m : ℕ} (ω : ℝ → ℝ) (ψ : PeriodicTorus (n + m) → ℂ)
    (C lam ε : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ 0 < ε ∧
    (∀ ξ : Fin m → ℤ, ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ partialTorusFourierCoeff ψ t' ξ)) ∧
    ∀ (α : MultiIndex n) (t : Fin n → ℝ) (ξ : Fin m → ℤ),
      ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖ ≤
        C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
          Real.exp (-ε * ω (∑ j : Fin m, |(ξ j : ℝ)|))

theorem hasPartialFourierRoumieuDecay_def {n m : ℕ} (ω : ℝ → ℝ)
    (ψ : PeriodicTorus (n + m) → ℂ) (C lam ε : ℝ) :
    HasPartialFourierRoumieuDecay ω ψ C lam ε =
      (0 < C ∧ 0 < lam ∧ 0 < ε ∧
        (∀ ξ : Fin m → ℤ, ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ partialTorusFourierCoeff ψ t' ξ)) ∧
        ∀ (α : MultiIndex n) (t : Fin n → ℝ) (ξ : Fin m → ℤ),
          ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖ ≤
            C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
              Real.exp (-ε * ω (∑ j : Fin m, |(ξ j : ℝ)|))) := rfl

@[simp, grind =]
theorem hasPartialFourierRoumieuDecay_iff {n m : ℕ} (ω : ℝ → ℝ)
    (ψ : PeriodicTorus (n + m) → ℂ) (C lam ε : ℝ) :
    HasPartialFourierRoumieuDecay ω ψ C lam ε ↔
      0 < C ∧ 0 < lam ∧ 0 < ε ∧
        (∀ ξ : Fin m → ℤ, ContDiff ℝ (⊤ : ℕ∞) (fun t' ↦ partialTorusFourierCoeff ψ t' ξ)) ∧
        ∀ (α : MultiIndex n) (t : Fin n → ℝ) (ξ : Fin m → ℤ),
          ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖ ≤
            C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
              Real.exp (-ε * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := Iff.rfl

private lemma partialDerivVec_add_index_complex {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ (k : ℕ) (β α : MultiIndex d), β.degree = k → ∀ x : Fin d → ℝ,
      partialDerivVec ℝ (β + α) f x = partialDerivVec ℝ β (partialDerivVec ℝ α f) x
  | 0, β, α, hdeg, x => by
    have hβ : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hβ; simp [partialDerivVec_zero]
  | k + 1, β, α, hdeg, x => by
    have hβ_ne : β ≠ 0 := fun h ↦ by subst h; simp at hdeg
    obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < β i := by
      by_contra! h; exact hβ_ne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let β' : MultiIndex d := β - Pi.single i 1
    have hβ_eq : β = Pi.single i 1 + β' := by
      ext r; by_cases hr : r = i
      · subst hr; simp only [β', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [β', hr]
    have hβ'_deg : β'.degree = k := by
      have h := congr_arg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h; omega
    have hα_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ α f) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℂ _).contDiff.comp
        (hf.iteratedFDeriv_right (by simp))
    have ih : partialDerivVec ℝ (β' + α) f = partialDerivVec ℝ β' (partialDerivVec ℝ α f) :=
      funext fun y ↦ partialDerivVec_add_index_complex hf k β' α hβ'_deg y
    rw [hβ_eq, add_assoc,
      partialDerivVec_single_add (𝕜 := ℝ) i (β' + α) (hf.contDiffAt.of_le (by simp)),
      ih, partialDerivVec_single_add (𝕜 := ℝ) i β' (hα_cd.contDiffAt.of_le (by simp))]

private lemma partialDerivVec_comp_append_right {n m : ℕ} (G : (Fin (n + m) → ℝ) → ℂ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (t : Fin n → ℝ) :
    ∀ (k : ℕ) (β : MultiIndex m), β.degree = k → ∀ x : Fin m → ℝ,
      partialDerivVec ℝ β (fun x' ↦ G (Fin.append t x')) x =
        partialDerivVec ℝ (Fin.append 0 β) G (Fin.append t x)
  | 0, β, hdeg, x => by
    have hβ : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hβ
    have h0 : (Fin.append (0 : MultiIndex n) (0 : MultiIndex m) : MultiIndex (n + m)) = 0 := by
      ext r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;>
        simp [Fin.append_left, Fin.append_right]
    simp [h0, partialDerivVec_zero]
  | k + 1, β, hdeg, x => by
    have hβ_ne : β ≠ 0 := fun h ↦ by subst h; simp at hdeg
    obtain ⟨j, hj⟩ : ∃ j : Fin m, 0 < β j := by
      by_contra! h; exact hβ_ne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let β' : MultiIndex m := β - Pi.single j 1
    have hβ_eq : β = Pi.single j 1 + β' := by
      ext r; by_cases hr : r = j
      · subst hr; simp only [β', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [β', hr]
    have hβ'_deg : β'.degree = k := by
      have h := congr_arg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h; omega
    have hL_eq : (fun x' : Fin m → ℝ ↦ Fin.append t x') =
        (fun x' : Fin m → ℝ ↦ appendRightCLM n m x') + fun _ ↦ Fin.append t 0 := by
      funext x'; ext r
      refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
        simp [appendRightCLM, Fin.append_left, Fin.append_right]
    have hG_comp : ContDiff ℝ (⊤ : ℕ∞) (fun x' ↦ G (Fin.append t x')) := by
      have heqG : (fun x' : Fin m → ℝ ↦ G (Fin.append t x')) =
          fun x' ↦ G (appendRightCLM n m x' + Fin.append t 0) := by
        funext x'; exact congrArg G (congrFun hL_eq x')
      rw [heqG]
      exact hG.comp ((appendRightCLM n m).contDiff.add contDiff_const)
    have ih : partialDerivVec ℝ β' (fun x' ↦ G (Fin.append t x')) =
        fun x' ↦ partialDerivVec ℝ (Fin.append 0 β') G (Fin.append t x') :=
      funext fun x' ↦ partialDerivVec_comp_append_right G hG t k β' hβ'_deg x'
    have happ_eq : Fin.append (0 : MultiIndex n) (Pi.single j 1 + β') =
        Pi.single (Fin.natAdd n j) 1 + Fin.append 0 β' := by
      ext r
      refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
      · simp [Fin.append_left, Pi.single_apply, Fin.ext_iff]; omega
      · by_cases hq : q = j
        · subst hq; simp [Fin.append_right]
        · simp [Fin.append_right, hq, Fin.natAdd_inj]
    conv_lhs => rw [hβ_eq]
    rw [partialDerivVec_single_add (𝕜 := ℝ) j β' (hG_comp.contDiffAt.of_le (by simp)), ih,
      hβ_eq, happ_eq, partialDerivVec_single_add (𝕜 := ℝ) (Fin.natAdd n j) (Fin.append 0 β')
        (hG.contDiffAt.of_le (by simp))]
    have hpd_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ (Fin.append 0 β') G) :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (MultiIndex.degree (Fin.append (0 : MultiIndex n) β')) ↦
          Fin (n + m) → ℝ) ℂ
        _).contDiff.comp (hG.iteratedFDeriv_right (by simp))
    have hderiv := (hpd_cd.differentiable (by simp) (Fin.append t x)).hasFDerivAt
    have hL₀ : HasFDerivAt (fun x' : Fin m → ℝ ↦ Fin.append t x') (appendRightCLM n m) x := by
      have heq_f : (fun x' : Fin m → ℝ ↦ Fin.append t x') =
          fun x' ↦ appendRightCLM n m x' + Fin.append t 0 := by
        funext x'; exact congrFun hL_eq x'
      rw [heq_f]
      exact (appendRightCLM n m).hasFDerivAt.add_const (Fin.append t 0)
    have hcomp := (hderiv.comp x hL₀).fderiv
    change fderiv ℝ ((partialDerivVec ℝ (Fin.append 0 β') G) ∘
      fun x' : Fin m → ℝ ↦ Fin.append t x') x (Pi.single j 1) = _
    rw [hcomp]
    refine congrArg (fderiv ℝ (partialDerivVec ℝ (Fin.append 0 β') G) (Fin.append t x)) ?_
    ext r
    refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
    · change Fin.append (0 : Fin n → ℝ) (Pi.single j (1 : ℝ)) (Fin.castAdd m p) = _
      rw [Fin.append_left]
      exact (Pi.single_eq_of_ne (M := fun _ : Fin (n + m) ↦ ℝ)
        (by simp [Fin.ext_iff]; omega) (1 : ℝ)).symm
    · by_cases hq : q = j
      · subst hq; simp [appendRightCLM, Fin.append_right]
      · simp [appendRightCLM, Fin.append_right, hq, Fin.natAdd_inj]

private lemma exp_youngConjugate_add_le_half {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {lam : ℝ}
    (hlam : 0 < lam) (a b : ℕ) :
    Real.exp (lam⁻¹ * youngConjugate ω (((a + b : ℕ) : ℝ) * lam)) ≤
      Real.exp ((2 * lam)⁻¹ * youngConjugate ω (a * (2 * lam))) *
        Real.exp ((2 * lam)⁻¹ * youngConjugate ω (b * (2 * lam))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hconv := (convexOn_univ_youngConjugate hω).2 (Set.mem_univ ((a : ℝ) * (2 * lam)))
    (Set.mem_univ ((b : ℝ) * (2 * lam))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((a : ℝ) * (2 * lam)) + (1 / 2 : ℝ) • ((b : ℝ) * (2 * lam)) =
      (((a + b : ℕ) : ℝ) * lam) := by
    simp only [smul_eq_mul, Nat.cast_add]; ring
  rw [hmid] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (inv_pos.mpr hlam).le
  refine hmul.trans_eq ?_
  simp only [smul_eq_mul]; ring

private lemma partialDerivVec_partialTorusFourierCoeff_norm_le {n m : ℕ} {ω : ℝ → ℝ}
    (hω : IsBMTWeight ω) {ψ : PeriodicTorus (n + m) → ℂ} {lam C : ℝ}
    (hψ : HasRoumieuBound ω lam ψ C) (α : MultiIndex n) (t : Fin n → ℝ) (j : Fin m) (k : ℕ)
    (ξ : Fin m → ℤ) :
    |(ξ j : ℝ)| ^ k * ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖ ≤
      C * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) *
        Real.exp ((2 * lam)⁻¹ * youngConjugate ω (k * (2 * lam))) := by
  have hpd_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ)) :=
    (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (MultiIndex.degree (Fin.append α (0 : MultiIndex m))) ↦
        Fin (n + m) → ℝ) ℂ
      _).contDiff.comp (hψ.2.1.iteratedFDeriv_right (by simp))
  have hpd_per : ∀ m' : Fin (n + m) → ℤ,
      Function.Periodic (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ))
        (fun r ↦ (m' r : ℝ) * (2 * Real.pi)) := fun m' z ↦ by
    have hev : (fun z' ↦ torusLift ψ (z' + fun r ↦ (m' r : ℝ) * (2 * Real.pi))) = torusLift ψ :=
      funext fun z' ↦ periodic_torusLift ψ m' z'
    simp only [partialDerivVec_def,
      ← congr_fun (iteratedFDeriv_comp_add_right'
        (MultiIndex.degree (Fin.append α (0 : MultiIndex m))) _) z,
      hev]
  obtain ⟨g, _, hg⟩ := exists_continuous_descend_of_periodic hpd_cd.continuous hpd_per
  let gSlice : PeriodicTorus m → ℂ := fun x ↦ g ((torusSplitHomeo n m).symm (torusCoe t, x))
  have hgSlice_lift (x : Fin m → ℝ) :
      torusLift gSlice x = partialDerivVec ℝ (Fin.append α 0) (torusLift ψ) (Fin.append t x) := by
    rw [torusLift_apply gSlice x]; dsimp [gSlice]; rw [torusSplitHomeo_symm_torusCoe, hg]
  have hgSlice_sm : IsSmoothTorus gSlice := by
    rw [isSmoothTorus_iff]
    have heq : torusLift gSlice =
        fun x ↦ partialDerivVec ℝ (Fin.append α 0) (torusLift ψ) (Fin.append t x) :=
      funext hgSlice_lift
    rw [heq]
    have hL_eq : (fun x : Fin m → ℝ ↦ Fin.append t x) =
        fun x ↦ Fin.append t 0 + appendRightCLM n m x := by
      funext x; ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
        simp [appendRightCLM, Fin.append_left, Fin.append_right]
    have hL_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ ↦ Fin.append t 0 + appendRightCLM n m x) :=
      contDiff_const.add (appendRightCLM n m).contDiff
    have hL_cd' : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ ↦ Fin.append t x) := by
      rw [hL_eq]; exact hL_cd
    exact hpd_cd.comp hL_cd'
  rw [partialDerivVec_partialTorusFourierCoeff hψ.2.1 α t ξ hgSlice_lift]
  refine pow_mul_norm_torusFourierCoeff_le hgSlice_sm j (fun x ↦ ?_) ξ
  have h1 : partialDerivVec ℝ (k • Pi.single j 1) (torusLift gSlice) x =
      partialDerivVec ℝ (Fin.append 0 (k • Pi.single j 1))
        (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ)) (Fin.append t x) := by
    have heq : torusLift gSlice =
        fun y ↦ partialDerivVec ℝ (Fin.append α 0) (torusLift ψ) (Fin.append t y) :=
      funext hgSlice_lift
    rw [heq]
    exact partialDerivVec_comp_append_right (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ))
      hpd_cd t (k • Pi.single j 1 : MultiIndex m).degree (k • Pi.single j 1) rfl x
  have h2 : Fin.append (0 : MultiIndex n) (k • Pi.single j 1) + Fin.append α (0 : MultiIndex m) =
      Fin.append α (k • Pi.single j 1) := by
    ext r; refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r <;>
      simp [Fin.append_left, Fin.append_right]
  have hdeg : MultiIndex.degree (Fin.append α (k • Pi.single j 1)) = α.degree + k := by
    simp only [MultiIndex.degree_def]
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ Fin.append_left _ _ p
    · calc (∑ q : Fin m, Fin.append α (k • Pi.single j 1) (Fin.natAdd n q))
          = ∑ q : Fin m, (k • Pi.single j 1) q :=
              Finset.sum_congr rfl fun q _ ↦ Fin.append_right _ _ q
        _ = ∑ q : Fin m, (if q = j then k else 0) :=
              Finset.sum_congr rfl fun q _ ↦ by simp [Pi.single_apply]
        _ = k := by simp
  rw [h1, ← partialDerivVec_add_index_complex hψ.2.1 _ _ _ rfl _, h2]
  have hbd := hψ.2.2.2 (Fin.append α (k • Pi.single j 1)) (Fin.append t x)
  rw [bmtMatrixSeq_eq_exp_youngConjugate, hdeg] at hbd
  exact hbd.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_youngConjugate_add_le_half hω hψ.1 α.degree k) hψ.2.2.1)

private lemma partialDerivVec_append_prod {n m : ℕ} (g : (Fin n → ℝ) → ℂ) (h : (Fin m → ℝ) → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (γ : MultiIndex (n + m))
    (z : Fin (n + m) → ℝ) :
    partialDerivVec ℝ γ (fun z' ↦
        g (fun i ↦ z' (Fin.castAdd m i)) * h (fun j ↦ z' (Fin.natAdd n j))) z =
      partialDerivVec ℝ (fun i ↦ γ (Fin.castAdd m i)) g (fun i ↦ z (Fin.castAdd m i)) *
        partialDerivVec ℝ (fun j ↦ γ (Fin.natAdd n j)) h (fun j ↦ z (Fin.natAdd n j)) :=
  partialDerivVec_append_prod_aux g h hg hh γ.degree γ rfl z

private lemma partialDerivVec_split_bound {n m : ℕ} {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    {C lam ε : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hε : 0 < ε)
    {ψ : PeriodicTorus (n + m) → ℂ} (hdec : HasPartialFourierRoumieuDecay ω ψ C lam ε)
    (γ : MultiIndex (n + m)) (ξ : Fin m → ℤ) (z : Fin (n + m) → ℝ) :
    ‖partialDerivVec ℝ γ (fun z' ↦
        partialTorusFourierCoeff ψ (fun i ↦ z' (Fin.castAdd m i)) ξ *
          torusLift (torusFourier ξ) (fun j ↦ z' (Fin.natAdd n j))) z‖ ≤
      (C * Real.exp ((ε / 2) * ω 1)) *
        Real.exp ((max lam (2 / ε))⁻¹ * youngConjugate ω (γ.degree * max lam (2 / ε))) *
        Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by
  let α : MultiIndex n := fun i ↦ γ (Fin.castAdd m i)
  let β : MultiIndex m := fun j ↦ γ (Fin.natAdd n j)
  have hdeg : γ.degree = α.degree + β.degree := by
    simp [MultiIndex.degree_def, Fin.sum_univ_add, α, β]
  have hprod := partialDerivVec_append_prod
    (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) (torusLift (torusFourier ξ))
    (hdec.2.2.2.1 ξ) (torusFourier_smooth ξ) γ z
  rw [hprod, norm_mul]
  let r : ℝ := max 1 (∑ j : Fin m, |(ξ j : ℝ)|)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hsum_r : ∑ j : Fin m, |(ξ j : ℝ)| ≤ r := le_max_right _ _
  have hlam2 : (0 : ℝ) < 2 / ε := by positivity
  have hyc := rpow_mul_exp_neg_div_le_exp_youngConjugate hω hr1 hlam2 β.degree
  have hω_le : Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) ≤
      Real.exp ((ε / 2) * ω 1) * Real.exp (-ω r / (2 / ε)) := by
    have hsum_nn : 0 ≤ ∑ j : Fin m, |(ξ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : (ε / 2) * ω r - (ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|) ≤ (ε / 2) * ω 1 := by
      rcases le_total (∑ j : Fin m, |(ξ j : ℝ)|) 1 with hle | hge
      · dsimp [r]; rw [max_eq_left hle]; nlinarith [hω.nonneg hsum_nn, hε]
      · dsimp [r]; rw [max_eq_right hge, sub_self]
        exact mul_nonneg (half_pos hε).le (hω.nonneg zero_le_one)
    have hdiv_eq : -ω r / (2 / ε) = -(ε / 2) * ω r := by field_simp [hε.ne']
    rw [hdiv_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hα_bd := hdec.2.2.2.2 α (fun i ↦ z (Fin.castAdd m i)) ξ
  have hβ_bd := norm_partialDerivVec_torusLift_torusFourier_le ξ β (fun j ↦ z (Fin.natAdd n j))
  have hpow_r : (∑ j : Fin m, |(ξ j : ℝ)|) ^ β.degree ≤ r ^ β.degree :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_r _
  let lam' : ℝ := max lam (2 / ε)
  have hlam' : 0 < lam' := lt_of_lt_of_le hlam (le_max_left _ _)
  have hm₁ := roumieu_exp_mono hω hlam (le_max_left lam (2 / ε)) α.degree
  have hm₂ := roumieu_exp_mono hω hlam2 (le_max_right lam (2 / ε)) β.degree
  have hsuper : lam'⁻¹ * youngConjugate ω (α.degree * lam') +
      lam'⁻¹ * youngConjugate ω (β.degree * lam') ≤
      lam'⁻¹ * youngConjugate ω (γ.degree * lam') := by
    rw [← mul_add, hdeg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlam').le
    have h1 := superadditive_youngConjugate hω
      (mul_nonneg (Nat.cast_nonneg α.degree) hlam'.le)
      (mul_nonneg (Nat.cast_nonneg β.degree) hlam'.le)
    rwa [← add_mul, ← Nat.cast_add] at h1
  have hexp_split : Real.exp (-ε * ω (∑ j : Fin m, |(ξ j : ℝ)|)) =
      Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) *
        Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) _‖ *
        ‖partialDerivVec ℝ β (torusLift (torusFourier ξ)) _‖
      ≤ (C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
            Real.exp (-ε * ω (∑ j : Fin m, |(ξ j : ℝ)|))) *
          ((∑ j : Fin m, |(ξ j : ℝ)|) ^ β.degree) :=
        mul_le_mul hα_bd hβ_bd (norm_nonneg _) (by positivity)
    _ ≤ C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
          (Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) *
            Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|))) * r ^ β.degree := by
        rw [hexp_split]; gcongr
    _ ≤ C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
          ((Real.exp ((ε / 2) * ω 1) * Real.exp (-ω r / (2 / ε))) *
            Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|))) * r ^ β.degree := by gcongr
    _ = (C * Real.exp ((ε / 2) * ω 1)) *
          (Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
            (r ^ β.degree * Real.exp (-ω r / (2 / ε)))) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by ring
    _ ≤ (C * Real.exp ((ε / 2) * ω 1)) *
          (Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (β.degree * (2 / ε)))) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by gcongr
    _ ≤ (C * Real.exp ((ε / 2) * ω 1)) *
          (Real.exp (lam'⁻¹ * youngConjugate ω (α.degree * lam')) *
            Real.exp (lam'⁻¹ * youngConjugate ω (β.degree * lam'))) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by
        have h1 := Real.exp_le_exp.mpr hm₁
        have h2 := Real.exp_le_exp.mpr hm₂
        gcongr
    _ = (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp (lam'⁻¹ * youngConjugate ω (α.degree * lam') +
            lam'⁻¹ * youngConjugate ω (β.degree * lam')) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by
        rw [← Real.exp_add]
    _ ≤ (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by
        gcongr

/-- Partial Fourier characterization of `IsPeriodicRoumieu ω ψ` on `PeriodicTorus (n + m)`. -/
theorem isPeriodicRoumieu_split_iff_partialFourierDecay {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    {n m : ℕ} {ψ : PeriodicTorus (n + m) → ℂ} :
    IsPeriodicRoumieu ω ψ ↔
      Continuous ψ ∧ ∃ C lam ε : ℝ, HasPartialFourierRoumieuDecay ω ψ C lam ε := by
  constructor
  · rintro ⟨lam, C, hψ⟩
    refine ⟨hψ.2.1.continuous, ?_⟩
    let B₁ : ℝ := max (m : ℝ) 1
    have hB₁ : 0 < B₁ := zero_lt_one.trans_le (le_max_right _ _)
    have hlam : 0 < lam := hψ.1
    have h2lam : 0 < 2 * lam := by positivity
    obtain ⟨K₁, hK₁, lam₁, hlam₁, hB_abs⟩ := exists_const_mul_exp_youngConjugate_le hω hB₁ h2lam
    have hlam₁_pos : 0 < lam₁ := h2lam.trans hlam₁
    obtain ⟨C₂, hC₂, hleg⟩ := exists_exp_youngConjugate_div_rpow_le hω hlam₁_pos
    let ε : ℝ := (2 * lam₁)⁻¹
    have hε : 0 < ε := by positivity
    have hC0 : 0 ≤ C := hψ.2.2.1
    let C' : ℝ := max ((C + 1) * K₁ * C₂) ((C + 1) * Real.exp (ε * ω 1))
    have hC' : 0 < C' := lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _))
      (le_max_right _ _)
    refine ⟨C', 2 * lam, ε, hC', h2lam, hε,
      fun ξ ↦ contDiff_partialTorusFourierCoeff hψ.2.1 ξ, fun α t ξ ↦ ?_⟩
    let r : ℝ := ∑ j : Fin m, |(ξ j : ℝ)|
    by_cases hr : r ≤ 1
    · have hpd_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ)) :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin (MultiIndex.degree (Fin.append α (0 : MultiIndex m))) ↦
            Fin (n + m) → ℝ) ℂ
          _).contDiff.comp (hψ.2.1.iteratedFDeriv_right (by simp))
      have hpd_per : ∀ m' : Fin (n + m) → ℤ,
          Function.Periodic (partialDerivVec ℝ (Fin.append α 0) (torusLift ψ))
            (fun r ↦ (m' r : ℝ) * (2 * Real.pi)) := fun m' z ↦ by
        have hev : (fun z' ↦ torusLift ψ (z' + fun r ↦ (m' r : ℝ) * (2 * Real.pi))) = torusLift ψ :=
          funext fun z' ↦ periodic_torusLift ψ m' z'
        simp only [partialDerivVec_def,
          ← congr_fun (iteratedFDeriv_comp_add_right'
            (MultiIndex.degree (Fin.append α (0 : MultiIndex m))) _) z,
          hev]
      obtain ⟨g, _, hg⟩ := exists_continuous_descend_of_periodic hpd_cd.continuous hpd_per
      let gSlice : PeriodicTorus m → ℂ := fun x ↦ g ((torusSplitHomeo n m).symm (torusCoe t, x))
      have hgSlice_lift (x : Fin m → ℝ) :
          torusLift gSlice x =
            partialDerivVec ℝ (Fin.append α 0) (torusLift ψ) (Fin.append t x) := by
        rw [torusLift_apply gSlice x]; dsimp [gSlice]; rw [torusSplitHomeo_symm_torusCoe, hg]
      rw [partialDerivVec_partialTorusFourierCoeff hψ.2.1 α t ξ hgSlice_lift]
      have hsup : ∀ x : PeriodicTorus m,
          ‖gSlice x‖ ≤ C * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) :=
        fun x ↦ by
          obtain ⟨y, rfl⟩ := surjective_torusCoe x
          rw [← torusLift_apply gSlice y, hgSlice_lift y]
          have hdeg : MultiIndex.degree (Fin.append α (0 : MultiIndex m)) = α.degree := by
            simp only [MultiIndex.degree_def]
            rw [Fin.sum_univ_add]
            calc (∑ p : Fin n, Fin.append α (0 : MultiIndex m) (Fin.castAdd m p)) +
                  ∑ q : Fin m, Fin.append α (0 : MultiIndex m) (Fin.natAdd n q)
                = (∑ p : Fin n, α p) + ∑ _q : Fin m, (0 : ℕ) := by
                  congr 1
                  · exact Finset.sum_congr rfl fun p _ ↦ Fin.append_left _ _ p
                  · exact Finset.sum_congr rfl fun q _ ↦ Fin.append_right _ _ q
              _ = α.degree := by simp [MultiIndex.degree_def]
          have hbd := hψ.2.2.2 (Fin.append α 0) (Fin.append t y)
          rw [bmtMatrixSeq_eq_exp_youngConjugate, hdeg] at hbd
          have hmono := Real.exp_le_exp.mpr
            (roumieu_exp_mono hω hψ.1 (by linarith : lam ≤ 2 * lam) α.degree)
          exact hbd.trans (mul_le_mul_of_nonneg_left hmono hψ.2.2.1)
      have hbd0 := norm_torusFourierCoeff_le_sup hsup ξ
      have hω_le : ω r ≤ ω 1 := hω.monotoneOn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        zero_le_one hr
      have hexp1 : (1 : ℝ) ≤ Real.exp (ε * ω 1 - ε * ω r) := Real.one_le_exp (by nlinarith)
      have hE : 0 ≤ Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) :=
        (Real.exp_pos _).le
      calc ‖torusFourierCoeff gSlice ξ‖
          ≤ C * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) := hbd0
        _ ≤ (C + 1) * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) := by
            nlinarith
        _ ≤ (C + 1) * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) *
              Real.exp (ε * ω 1 - ε * ω r) :=
            le_mul_of_one_le_right (by positivity) hexp1
        _ = ((C + 1) * Real.exp (ε * ω 1)) *
              Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) *
              Real.exp (-ε * ω r) := by
            rw [Real.exp_sub, show -ε * ω r = -(ε * ω r) by ring, Real.exp_neg,
              div_eq_mul_inv]; ring
        _ ≤ C' * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam))) *
              Real.exp (-ε * ω r) := by
            gcongr; exact le_max_right _ _
    · have hr1 : 1 ≤ r := (not_le.1 hr).le
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hem
        have h0 : r = 0 := by simp [r, hem]
        linarith
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ |(ξ j : ℝ)|) hne
      have hr_le : r ≤ B₁ * |(ξ j₀ : ℝ)| := by
        calc r = ∑ j : Fin m, |(ξ j : ℝ)| := rfl
          _ ≤ ∑ _j : Fin m, |(ξ j₀ : ℝ)| := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
          _ = (m : ℝ) * |(ξ j₀ : ℝ)| := by simp [Finset.sum_const]
          _ ≤ B₁ * |(ξ j₀ : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      have hj₀_pos : 0 < |(ξ j₀ : ℝ)| := by
        by_contra! hle
        have h0 : r ≤ 0 := hr_le.trans (mul_nonpos_of_nonneg_of_nonpos hB₁.le hle)
        linarith
      obtain ⟨k, hk⟩ := hleg r hr1
      have hpow_bd := partialDerivVec_partialTorusFourierCoeff_norm_le hω hψ α t j₀ k ξ
      have hr_div_le : (r / B₁) ^ k ≤ |(ξ j₀ : ℝ)| ^ k :=
        pow_le_pow_left₀ (div_nonneg (by positivity) hB₁.le) ((div_le_iff₀' hB₁).2 hr_le) k
      have hr_pow_pos : 0 < r ^ k := pow_pos (by positivity) k
      let A : ℝ := Real.exp ((2 * lam)⁻¹ * youngConjugate ω (α.degree * (2 * lam)))
      have hA : 0 ≤ A := (Real.exp_pos _).le
      calc ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖
          = (r / B₁) ^ k *
              ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖ *
              (B₁ ^ k / r ^ k) := by
            rw [div_pow]; field_simp [hB₁.ne', hr_pow_pos.ne']
        _ ≤ (|(ξ j₀ : ℝ)| ^ k *
              ‖partialDerivVec ℝ α (fun t' ↦ partialTorusFourierCoeff ψ t' ξ) t‖) *
              (B₁ ^ k / r ^ k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr_div_le (norm_nonneg _)) (by positivity)
        _ ≤ (C * A * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (k * (2 * lam)))) *
              (B₁ ^ k / r ^ k) :=
            mul_le_mul_of_nonneg_right hpow_bd (by positivity)
        _ = (C * A) * (B₁ ^ k * Real.exp ((2 * lam)⁻¹ * youngConjugate ω (k * (2 * lam)))) /
              r ^ k := by ring
        _ ≤ (C * A) * (K₁ * Real.exp (lam₁⁻¹ * youngConjugate ω (k * lam₁))) / r ^ k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_abs k) (mul_nonneg hC0 hA))
              hr_pow_pos.le
        _ = (C * A * K₁) * (Real.exp (lam₁⁻¹ * youngConjugate ω (k * lam₁)) / r ^ k) := by ring
        _ ≤ (C * A * K₁) * (C₂ * Real.exp (-ε * ω r)) :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hC0 hA) hK₁.le)
        _ = (C * K₁ * C₂) * A * Real.exp (-ε * ω r) := by ring
        _ ≤ C' * A * Real.exp (-ε * ω r) := by
            have hCK : C * K₁ * C₂ ≤ C' := le_trans (by
              have h1 : C * (K₁ * C₂) ≤ (C + 1) * (K₁ * C₂) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK₁.le hC₂.le)
              linarith) (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hA)
              (Real.exp_pos _).le
  · rintro ⟨hψ_cont, C, lam, ε, hdec⟩
    have ⟨hC, hlam, hε, hcd_coeff, hbd_coeff⟩ := hdec
    have hsum_half : Summable fun ξ : Fin m → ℤ ↦
        Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) :=
      summable_exp_neg_mul_bmt_sum_abs hω (half_pos hε)
    let lam' : ℝ := max lam (2 / ε)
    have hlam' : 0 < lam' := lt_of_lt_of_le hlam (le_max_left _ _)
    let u : (Fin m → ℤ) → (Fin (n + m) → ℝ) → ℂ := fun ξ z ↦
      partialTorusFourierCoeff ψ (fun i ↦ z (Fin.castAdd m i)) ξ *
        torusLift (torusFourier ξ) (fun j ↦ z (Fin.natAdd n j))
    let v : ℕ → (Fin m → ℤ) → ℝ := fun k ξ ↦
      ((n + m : ℕ) : ℝ) ^ k * ((C * Real.exp ((ε / 2) * ω 1)) *
        Real.exp (lam'⁻¹ * youngConjugate ω (k * lam'))) *
        Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|))
    have hv_sum (k : ℕ) : Summable (v k) := hsum_half.mul_left _
    have hu_cd (ξ : Fin m → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (u ξ) :=
      ((hcd_coeff ξ).comp (projLeftCLM n m).contDiff).mul
        ((torusFourier_smooth ξ).comp (projRightCLM n m).contDiff)
    have hu_bd (k : ℕ) (ξ : Fin m → ℤ) (z : Fin (n + m) → ℝ) (_ : (k : ℕ∞) ≤ (⊤ : ℕ∞)) :
        ‖iteratedFDeriv ℝ k (u ξ) z‖ ≤ v k ξ := by
      have hB0 : 0 ≤ (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp (lam'⁻¹ * youngConjugate ω (k * lam')) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := by positivity
      refine (norm_iteratedFDeriv_le_of_partialDerivVec (j := k)
        ((hu_cd ξ).of_le (WithTop.coe_le_coe.2 le_top)) hB0 fun γ hγ ↦ ?_).trans_eq (by ring)
      rw [← hγ]
      exact partialDerivVec_split_bound hω hC hlam hε hdec γ ξ z
    have hpsi_eq : torusLift ψ = fun z ↦ ∑' ξ : Fin m → ℤ, u ξ z := by
      funext z
      let t : Fin n → ℝ := fun i ↦ z (Fin.castAdd m i)
      let x : Fin m → ℝ := fun j ↦ z (Fin.natAdd n j)
      have hz_eq : z = Fin.append t x := by
        ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · simp [t, Fin.append_left]
        · simp [x, Fin.append_right]
      let slice : PeriodicTorus m → ℂ := fun x_T ↦ ψ ((torusSplitHomeo n m).symm (torusCoe t, x_T))
      have hslice_cont : Continuous slice :=
        hψ_cont.comp ((torusSplitHomeo n m).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
      have hsumm : Summable (torusFourierCoeff (⟨slice, hslice_cont⟩ : C(PeriodicTorus m, ℂ))) := by
        refine Summable.of_norm_bounded
          ((summable_exp_neg_mul_bmt_sum_abs hω hε).mul_left
            (C * Real.exp (lam⁻¹ * youngConjugate ω 0))) fun ξ ↦ ?_
        have h0 := hbd_coeff 0 t ξ
        rw [partialDerivVec_zero, MultiIndex.degree_zero, Nat.cast_zero, zero_mul] at h0
        simpa [slice, partialTorusFourierCoeff] using h0
      have hsum_pt := (hasSum_torusFourier_apply_of_summable hsumm (torusCoe x)).tsum_eq.symm
      calc torusLift ψ z
          = ψ (torusCoe (Fin.append t x)) := by rw [← hz_eq, torusLift_apply]
        _ = slice (torusCoe x) := by dsimp [slice]; rw [torusSplitHomeo_symm_torusCoe]
        _ = ∑' ξ : Fin m → ℤ, torusFourierCoeff slice ξ * torusFourier ξ (torusCoe x) := hsum_pt
        _ = ∑' ξ : Fin m → ℤ, u ξ z := rfl
    have hpsi_cd : ContDiff ℝ (⊤ : ℕ∞) (torusLift ψ) := by
      rw [hpsi_eq]; exact contDiff_tsum hu_cd (fun k _ ↦ hv_sum k) hu_bd
    have hpsi_pd (γ : MultiIndex (n + m)) (z : Fin (n + m) → ℝ) :
        partialDerivVec ℝ γ (torusLift ψ) z = ∑' ξ : Fin m → ℤ, partialDerivVec ℝ γ (u ξ) z := by
      rw [partialDerivVec_def, hpsi_eq,
        iteratedFDeriv_tsum_apply hu_cd (fun k _ ↦ hv_sum k) hu_bd (by simp) z]
      have hsum_iter : Summable fun ξ : Fin m → ℤ ↦ iteratedFDeriv ℝ γ.degree (u ξ) z :=
        Summable.of_norm_bounded (hv_sum γ.degree) fun ξ ↦ hu_bd γ.degree ξ z (by simp)
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin (n + m) → ℝ) ℂ
        (fun r ↦ Pi.single (γ.coordFun r) 1)
      change ev (∑' ξ, iteratedFDeriv ℝ γ.degree (u ξ) z) = _
      exact ev.map_tsum hsum_iter
    let S₀ : ℝ := ∑' ξ : Fin m → ℤ, Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|))
    refine ⟨lam', C * Real.exp ((ε / 2) * ω 1) * S₀ + 1,
      hlam', hpsi_cd, by positivity, fun γ z ↦ ?_⟩
    rw [hpsi_pd γ z, bmtMatrixSeq_eq_exp_youngConjugate]
    have hsum_term : Summable fun ξ : Fin m → ℤ ↦
        (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) *
          Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := hsum_half.mul_left _
    have hnorm_sum : Summable fun ξ : Fin m → ℤ ↦ ‖partialDerivVec ℝ γ (u ξ) z‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ξ ↦ partialDerivVec_split_bound hω hC hlam hε hdec γ ξ z) hsum_term
    have htsum_bd :
        (∑' ξ : Fin m → ℤ, ‖partialDerivVec ℝ γ (u ξ) z‖) ≤
          ∑' ξ : Fin m → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) *
            Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) :=
      hnorm_sum.tsum_le_tsum
        (fun ξ ↦ partialDerivVec_split_bound hω hC hlam hε hdec γ ξ z) hsum_term
    have htsum_eq :
        (∑' ξ : Fin m → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) *
            Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|))) =
          (C * Real.exp ((ε / 2) * ω 1) * S₀) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) := by
      have hsm := hsum_half.tsum_const_smul
        ((C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')))
      simpa [S₀, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsm
    calc ‖∑' ξ : Fin m → ℤ, partialDerivVec ℝ γ (u ξ) z‖
        ≤ ∑' ξ : Fin m → ℤ, ‖partialDerivVec ℝ γ (u ξ) z‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' ξ : Fin m → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) *
            Real.exp (-(ε / 2) * ω (∑ j : Fin m, |(ξ j : ℝ)|)) := htsum_bd
      _ = (C * Real.exp ((ε / 2) * ω 1) * S₀) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) := htsum_eq
      _ ≤ (C * Real.exp ((ε / 2) * ω 1) * S₀ + 1) *
            Real.exp (lam'⁻¹ * youngConjugate ω (γ.degree * lam')) := by
          gcongr; linarith

end PartialFourierCharacterization
end
end Ultradifferentiable

