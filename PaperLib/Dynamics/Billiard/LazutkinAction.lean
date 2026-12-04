module

public import PaperLib.Dynamics.Billiard.LazutkinMap

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Lazutkin Action-Angle Coordinates, Exactness, and Normal Form

This module transforms the smooth near-boundary planar billiard ball map from
`PaperLib.Dynamics.Billiard.LazutkinMap` into Lazutkin coordinates `(x, y)` and symplectic
action-angle coordinates `(ξ, η) = (2π x, y²)`, verifies its symplectic exactness
`dS_act = η' dξ' - η dξ`, and derives the smooth Hadamard–Taylor normal form
`X(x, y) = x + y + y² R_X(x, y)` and `Y(x, y) = y + y³ R_Y(x, y)`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Dynamics.Billiard.exists_smooth_lazutkin_action_map`: smooth Lazutkin action-angle
  map `(T_act, S_act)` on `ℝ × (0, y₀²)`, its exactness `dS_act = η' dξ' - η dξ`, its smooth
  Hadamard–Taylor remainders `(R_X, R_Y)`, and its correspondence with billiard collision pairs.

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* 37 (1973), 186–216; English transl. *Math. USSR-Izv.* 7 (1973),
  185–214, DOI: `10.1070/im1973v007n01abeh001932`.
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library, Vol. 30, American
  Mathematical Society, 2005, ISBN 978-0-8218-3919-5, DOI: `10.1090/stml/030`, Ch. 14.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Smoothness and inverse of the Lazutkin arc-length coordinate -/

private lemma periodic_signedCurvature2D' {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    Function.Periodic (_root_.Dynamics.signedCurvature2D γ) L := by
  intro s
  have hd1 := hγ.periodic.deriv s
  have hd2 := hγ.periodic.deriv.deriv s
  simp [_root_.Dynamics.signedCurvature2D_apply, hd1, hd2]

private lemma hasDerivAt_prod_snd' (a b : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a, x)) ((0 : ℝ), (1 : ℝ)) b := by
  have h1 : HasFDerivAt (fun x : ℝ ↦ (a, x))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  simpa using h1.hasDerivAt

private lemma hasDerivAt_lazutkinArcCoord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    HasDerivAt (_root_.Dynamics.lazutkinArcCoord γ L)
      ((_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
        (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3)) s := by
  have hκ23_cont : Continuous (fun u : ℝ ↦
      (_root_.Dynamics.signedCurvature2D γ u) ^ ((2 : ℝ) / 3)) :=
    (contDiff_signedCurvature2D hγ).continuous.rpow_const fun u ↦
      Or.inl (hγ.signedCurvature2D_pos u).ne'
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hκ23_cont.intervalIntegrable 0 s)
    (hκ23_cont.stronglyMeasurableAtFilter volume (𝓝 s))
    hκ23_cont.continuousAt
  change HasDerivAt (fun y : ℝ ↦ (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
    ∫ u in (0 : ℝ)..y, (_root_.Dynamics.signedCurvature2D γ u) ^ ((2 : ℝ) / 3))
    ((_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
      (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3)) s
  exact hftc.const_mul (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹

private lemma contDiff_lazutkinArcCoord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (_root_.Dynamics.lazutkinArcCoord γ L) := by
  have hκ23_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : ℝ ↦ (_root_.Dynamics.signedCurvature2D γ u) ^ ((2 : ℝ) / 3)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (Real.contDiffAt_rpow_const_of_ne (hγ.signedCurvature2D_pos s).ne').comp s
      (contDiff_signedCurvature2D hγ).contDiffAt
  have hd : Differentiable ℝ (_root_.Dynamics.lazutkinArcCoord γ L) :=
    fun s ↦ (hasDerivAt_lazutkinArcCoord hγ s).differentiableAt
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (_root_.Dynamics.lazutkinArcCoord γ L)) := by
    have heq : deriv (_root_.Dynamics.lazutkinArcCoord γ L) = fun s ↦
        (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
          (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) :=
      funext fun s ↦ (hasDerivAt_lazutkinArcCoord hγ s).deriv
    rw [heq]
    exact contDiff_const.mul hκ23_cd
  exact contDiff_infty_iff_deriv.mpr ⟨hd, hd_cd⟩

private lemma exists_smooth_lazutkinArcCoord_inv {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ∃ s_inv : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) s_inv ∧
      StrictMono s_inv ∧
      (∀ x : ℝ, s_inv (x + 1) = s_inv x + L) ∧
      (∀ s : ℝ, s_inv (_root_.Dynamics.lazutkinArcCoord γ L s) = s) ∧
      (∀ x : ℝ, _root_.Dynamics.lazutkinArcCoord γ L (s_inv x) = x) ∧
      (∀ x : ℝ, deriv s_inv x = _root_.Dynamics.lazutkinPerimeter γ L *
        (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3)) := by
  set C_γ : ℝ := _root_.Dynamics.lazutkinPerimeter γ L
  have hC_pos : 0 < C_γ := _root_.Dynamics.lazutkinPerimeter_pos hγ
  have hx_cd : ContDiff ℝ (⊤ : ℕ∞) (_root_.Dynamics.lazutkinArcCoord γ L) :=
    contDiff_lazutkinArcCoord hγ
  have hx_strict : StrictMono (_root_.Dynamics.lazutkinArcCoord γ L) :=
    _root_.Dynamics.strictMono_lazutkinArcCoord hγ
  have hx_surj : Function.Surjective (_root_.Dynamics.lazutkinArcCoord γ L) := by
    intro x
    have hadd_int : ∀ k : ℤ, _root_.Dynamics.lazutkinArcCoord γ L ((k : ℝ) * L) = k := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have harg : ((n + 1 : ℤ) : ℝ) * L = ((n : ℤ) : ℝ) * L + L := by push_cast; ring
        rw [harg, _root_.Dynamics.lazutkinArcCoord_add_period hγ, ih]
        push_cast; ring
      | pred n ih =>
        have harg : ((-(n : ℤ) - 1 : ℤ) : ℝ) * L + L = ((-(n : ℤ) : ℤ) : ℝ) * L := by
          push_cast; ring
        have h1 := _root_.Dynamics.lazutkinArcCoord_add_period hγ
          (((-(n : ℤ) - 1 : ℤ) : ℝ) * L)
        rw [harg, ih] at h1
        push_cast at h1 ⊢
        linarith
    set k : ℤ := ⌊x⌋
    have hk_le : _root_.Dynamics.lazutkinArcCoord γ L ((k : ℝ) * L) ≤ x := by
      rw [hadd_int k]; exact Int.floor_le x
    have hk_ge : x ≤ _root_.Dynamics.lazutkinArcCoord γ L (((k + 1 : ℤ) : ℝ) * L) := by
      rw [hadd_int (k + 1)]; push_cast; exact (Int.lt_floor_add_one x).le
    have hle : (k : ℝ) * L ≤ ((k + 1 : ℤ) : ℝ) * L := by
      push_cast; linarith [hγ.period_pos]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hx_cd.continuous.continuousOn ⟨hk_le, hk_ge⟩
    exact ⟨s, hs⟩
  let e := Equiv.ofBijective (_root_.Dynamics.lazutkinArcCoord γ L) ⟨hx_strict.injective, hx_surj⟩
  let s_inv : ℝ → ℝ := e.symm
  have hleft : ∀ s, s_inv (_root_.Dynamics.lazutkinArcCoord γ L s) = s := e.symm_apply_apply
  have hright : ∀ x, _root_.Dynamics.lazutkinArcCoord γ L (s_inv x) = x := e.apply_symm_apply
  have hs_strict : StrictMono s_inv := by
    intro x₁ x₂ hx
    by_contra hle
    have := hx_strict.monotone (not_lt.mp hle)
    rw [hright, hright] at this
    linarith
  have hs_per : ∀ x : ℝ, s_inv (x + 1) = s_inv x + L := by
    intro x
    apply hx_strict.injective
    rw [hright, _root_.Dynamics.lazutkinArcCoord_add_period hγ, hright]
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s_inv := by
    rw [contDiff_iff_contDiffAt]
    intro x
    set s := s_inv x
    set c : ℝ := C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3)
    have hc_pos : 0 < c :=
      mul_pos (inv_pos.mpr hC_pos) (Real.rpow_pos_of_pos (hγ.signedCurvature2D_pos s) _)
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun u ↦ by simp [inv_mul_cancel_left₀ hc_pos.ne'])
      (fun u ↦ by simp [mul_inv_cancel_left₀ hc_pos.ne'])
    have hf' : HasFDerivAt (_root_.Dynamics.lazutkinArcCoord γ L) (f' : ℝ →L[ℝ] ℝ) s := by
      refine (hasDerivAt_lazutkinArcCoord hγ s).hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext_ring
      simp [f', c, C_γ]
    have hcdAt : ContDiffAt ℝ (⊤ : ℕ∞) (_root_.Dynamics.lazutkinArcCoord γ L) s := hx_cd.contDiffAt
    set g := hcdAt.localInverse hf' (by simp)
    have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (_root_.Dynamics.lazutkinArcCoord γ L s) :=
      hcdAt.to_localInverse hf' (by simp)
    have hev_ri : ∀ᶠ y in 𝓝 (_root_.Dynamics.lazutkinArcCoord γ L s),
        _root_.Dynamics.lazutkinArcCoord γ L (g y) = y :=
      (hcdAt.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse
    rw [hright x] at hg_cd hev_ri
    have hev : g =ᶠ[𝓝 x] s_inv := by
      filter_upwards [hev_ri] with y hy
      exact hx_strict.injective (hy.trans (hright y).symm)
    exact hg_cd.congr_of_eventuallyEq hev.symm
  have hs_deriv : ∀ x : ℝ, deriv s_inv x =
      C_γ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3) := by
    intro x
    have hcomp := (hasDerivAt_lazutkinArcCoord hγ (s_inv x)).comp x
      (hs_cd.differentiable (by simp) x).hasDerivAt
    have h1 := hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hright u).symm)
    have hmul : C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3) *
        deriv s_inv x = 1 := by
      have := h1.deriv
      rw [deriv_id''] at this
      exact this.symm
    have hκ_pos := hγ.signedCurvature2D_pos (s_inv x)
    have hrpow : (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3) *
        (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hκ_pos]; norm_num
    have hne : C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hC_pos.ne') (Real.rpow_pos_of_pos hκ_pos _).ne'
    have hcalc : (C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3)) *
        (C_γ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3)) = 1 := by
      calc (C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3)) *
            (C_γ * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3))
          = (C_γ⁻¹ * C_γ) * ((_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((2 : ℝ) / 3) *
              (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(2 : ℝ) / 3)) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hC_pos.ne', hrpow]
        _ = 1 := mul_one 1
    exact mul_left_cancel₀ hne (hmul.trans hcalc.symm)
  exact ⟨s_inv, hs_cd, hs_strict, hs_per, hleft, hright, hs_deriv⟩

/-! ### Iterated Hadamard–Taylor factorizations in the second variable -/

private lemma hadamard_order_one {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r))
    (hf0 : ∀ x : ℝ, f (x, 0) = 0) :
    ∃ g : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) g ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) ∧
      (∀ x y : ℝ, |y| < r → f (x, y) = y * g (x, y)) ∧
      (∀ x : ℝ, g (x, 0) = deriv (fun y ↦ f (x, y)) 0) ∧
      (∀ p : ℝ, (∀ x y : ℝ, f (x + p, y) = f (x, y)) →
        ∀ x y : ℝ, |y| < r → g (x + p, y) = g (x, y)) := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) := isOpen_univ.prod isOpen_Ioo
  let df : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ f z ((0 : ℝ), (1 : ℝ))
  have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞) df ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) := by
    intro z hz
    have h1 := (hf_cd.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (h1.clm_apply contDiffAt_const).contDiffWithinAt
  have hdf_eq : ∀ x y : ℝ, |y| < r → df (x, y) = deriv (fun u ↦ f (x, u)) y := by
    intro x y hy
    have hmem : (x, y) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r := ⟨trivial, abs_lt.mp hy⟩
    have hfd := ((hf_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    simpa [df, Function.comp_def] using
      (hfd.comp_hasDerivAt y (hasDerivAt_prod_snd' x y)).deriv.symm
  let g : ℝ × ℝ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1, df (z.1, t * z.2)
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) := by
    refine ContDiffOn.parametric_intervalIntegral (μ := volume) hopen
      (f := fun z t ↦ df (z.1, t * z.2)) ?_
    have hmap_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2))
        (((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) ×ˢ Set.uIcc (0 : ℝ) 1) :=
      ((contDiffOn_fst.comp contDiffOn_fst (Set.mapsTo_univ _ _)).prodMk
        (contDiffOn_snd.mul (contDiffOn_snd.comp contDiffOn_fst (Set.mapsTo_univ _ _))))
    refine hdf_cd.comp hmap_cd ?_
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨_, hy⟩, ht⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine ⟨trivial, abs_lt.mp ?_⟩
    rw [abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg y) ht.2) (abs_lt.mpr hy)
  refine ⟨g, hg_cd, fun x y hy ↦ ?_, fun x ↦ ?_, fun p hper x y hy ↦ ?_⟩
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ f (x, u * y)) (y * df (x, t * y)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hty : |t * y| < r := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg y) ht.2) hy
      have hmem : (x, t * y) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r := ⟨trivial, abs_lt.mp hty⟩
      have hfd := ((hf_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hlin : HasDerivAt (fun u : ℝ ↦ (x, u * y)) ((0 : ℝ), y) t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have h := (hasDerivAt_const t x).hasFDerivAt.prodMk
          ((hasDerivAt_id' t).mul_const y).hasFDerivAt
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
      have hc := hfd.comp_hasDerivAt t hlin
      refine hc.congr_deriv ?_
      have hvec : ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hvec, map_smul, smul_eq_mul]
    have hcont : ContinuousOn (fun t : ℝ ↦ y * df (x, t * y)) (Set.uIcc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ (x, t * y)) (Set.uIcc (0 : ℝ) 1) := by fun_prop
      refine continuousOn_const.mul (hdf_cd.continuousOn.comp h1 ?_)
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine ⟨trivial, abs_lt.mp ?_⟩
      rw [abs_mul, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg y) ht.2) hy
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa [g, hf0 x] using hftc.symm
  · dsimp only [g]
    simp only [mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact hdf_eq x 0 (by simpa using hr)
  · dsimp only [g]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hty : |t * y| < r := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg y) ht.2) hy
    rw [hdf_eq (x + p) (t * y) hty, hdf_eq x (t * y) hty]
    congr 1
    ext u
    exact hper x u

private lemma hadamard_order_two {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r))
    (hf0 : ∀ x : ℝ, f (x, 0) = 0)
    (hf1 : ∀ x : ℝ, deriv (fun y ↦ f (x, y)) 0 = 0) :
    ∃ R : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) R ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) ∧
      (∀ x y : ℝ, |y| < r → f (x, y) = y ^ 2 * R (x, y)) ∧
      (∀ p : ℝ, (∀ x y : ℝ, f (x + p, y) = f (x, y)) →
        ∀ x y : ℝ, |y| < r → R (x + p, y) = R (x, y)) := by
  obtain ⟨g, hg_cd, hg_eq, hg0, hg_per⟩ := hadamard_order_one hr hf_cd hf0
  obtain ⟨R, hR_cd, hR_eq, _, _⟩ := hadamard_order_one hr hg_cd
    (fun x ↦ (hg0 x).trans (hf1 x))
  refine ⟨R, hR_cd, fun x y hy ↦ ?_, fun p hper x y hy ↦ ?_⟩
  · rw [hg_eq x y hy, hR_eq x y hy]; ring
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) := isOpen_univ.prod isOpen_Ioo
    have hR_val : ∀ x' y' : ℝ, |y'| < r → y' ≠ 0 → R (x', y') = f (x', y') / y' ^ 2 := by
      intro x' y' hy' hne
      have h1 : f (x', y') = y' ^ 2 * R (x', y') := by rw [hg_eq x' y' hy', hR_eq x' y' hy']; ring
      field_simp [hne]; linarith
    by_cases hne : y = 0
    · subst hne
      have hR_cont_L : ContinuousAt (fun u ↦ R (x + p, u)) 0 :=
        ((hR_cd.contDiffAt (hopen.mem_nhds ⟨trivial, by dsimp; linarith, hr⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := x + p)).prodMk contDiffAt_id)).continuousAt
      have hR_cont_R : ContinuousAt (fun u ↦ R (x, u)) 0 :=
        ((hR_cd.contDiffAt (hopen.mem_nhds ⟨trivial, by dsimp; linarith, hr⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := x)).prodMk contDiffAt_id)).continuousAt
      have hlim : Filter.Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Filter.Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0))
      have heq_seq : ∀ n : ℕ, R (x + p, r / ((n : ℝ) + 2)) = R (x, r / ((n : ℝ) + 2)) := by
        intro n
        have hpos : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
        have hlt : |r / ((n : ℝ) + 2)| < r := by
          rw [abs_of_pos hpos, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith
        rw [hR_val (x + p) _ hlt hpos.ne', hR_val x _ hlt hpos.ne', hper]
      exact tendsto_nhds_unique ((hR_cont_L.tendsto.comp hlim).congr fun n ↦ heq_seq n)
        (hR_cont_R.tendsto.comp hlim)
    · rw [hR_val (x + p) y hy hne, hR_val x y hy hne, hper]

private lemma hadamard_order_three {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r))
    (hf0 : ∀ x : ℝ, f (x, 0) = 0)
    (hf1 : ∀ x : ℝ, deriv (fun y ↦ f (x, y)) 0 = 0)
    (hf2 : ∀ x : ℝ, deriv (deriv (fun y ↦ f (x, y))) 0 = 0) :
    ∃ R : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) R ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) ∧
      (∀ x y : ℝ, |y| < r → f (x, y) = y ^ 3 * R (x, y)) ∧
      (∀ p : ℝ, (∀ x y : ℝ, f (x + p, y) = f (x, y)) →
        ∀ x y : ℝ, |y| < r → R (x + p, y) = R (x, y)) := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-r) r) := isOpen_univ.prod isOpen_Ioo
  obtain ⟨g, hg_cd, hg_eq, hg0, _⟩ := hadamard_order_one hr hf_cd hf0
  have hg1 : ∀ x : ℝ, deriv (fun y ↦ g (x, y)) 0 = 0 := by
    intro x
    have hIoo : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩
    have hg_slice : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ g (x, y)) (Set.Ioo (-r) r) :=
      hg_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨trivial, hy⟩
    have hev_d1 : deriv (fun y ↦ f (x, y)) =ᶠ[𝓝 0]
        fun y ↦ g (x, y) + y * deriv (fun u ↦ g (x, u)) y := by
      filter_upwards [hIoo] with y hy
      have hgd := ((hg_slice.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
        (by simp)).hasDerivAt
      have hmul := (hasDerivAt_id' y).fun_mul hgd
      have hev_y : (fun u ↦ f (x, u)) =ᶠ[𝓝 y] fun u ↦ u * g (x, u) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
        exact hg_eq x u (abs_lt.mpr hu)
      have h1 := (hmul.congr_of_eventuallyEq hev_y).deriv
      simpa [add_comm] using h1
    have hdg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun u ↦ g (x, u))) (Set.Ioo (-r) r) := by
      intro y hy
      have h1 := (hg_slice.contDiffAt (isOpen_Ioo.mem_nhds hy)).fderiv_right (m := (⊤ : ℕ∞))
        (by simp)
      have heq : deriv (fun u ↦ g (x, u)) = fun v ↦ fderiv ℝ (fun u ↦ g (x, u)) v 1 := rfl
      rw [heq]
      exact (h1.clm_apply contDiffAt_const).contDiffWithinAt
    have hgd0 := ((hg_slice.contDiffAt hIoo).differentiableAt (by simp)).hasDerivAt
    have hgd1 := ((hdg_cd.contDiffAt hIoo).differentiableAt (by simp)).hasDerivAt
    have htot := hgd0.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul hgd1)
    have hd2 := (htot.congr_of_eventuallyEq hev_d1).deriv
    rw [hf2 x] at hd2
    simp only [zero_mul, one_mul, add_zero] at hd2
    linarith
  obtain ⟨R, hR_cd, hR_eq, _⟩ := hadamard_order_two hr hg_cd (fun x ↦ (hg0 x).trans (hf1 x)) hg1
  refine ⟨R, hR_cd, fun x y hy ↦ ?_, fun p hper x y hy ↦ ?_⟩
  · rw [hg_eq x y hy, hR_eq x y hy]; ring
  · have hR_val : ∀ x' y' : ℝ, |y'| < r → y' ≠ 0 → R (x', y') = f (x', y') / y' ^ 3 := by
      intro x' y' hy' hne
      have h1 : f (x', y') = y' ^ 3 * R (x', y') := by
        rw [hg_eq x' y' hy', hR_eq x' y' hy']; ring
      field_simp [hne]; linarith
    by_cases hne : y = 0
    · subst hne
      have hR_cont_L : ContinuousAt (fun u ↦ R (x + p, u)) 0 :=
        ((hR_cd.contDiffAt (hopen.mem_nhds ⟨trivial, by dsimp; linarith, hr⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := x + p)).prodMk contDiffAt_id)).continuousAt
      have hR_cont_R : ContinuousAt (fun u ↦ R (x, u)) 0 :=
        ((hR_cd.contDiffAt (hopen.mem_nhds ⟨trivial, by dsimp; linarith, hr⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := x)).prodMk contDiffAt_id)).continuousAt
      have hlim : Filter.Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Filter.Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0))
      have heq_seq : ∀ n : ℕ, R (x + p, r / ((n : ℝ) + 2)) = R (x, r / ((n : ℝ) + 2)) := by
        intro n
        have hpos : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
        have hlt : |r / ((n : ℝ) + 2)| < r := by
          rw [abs_of_pos hpos, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith
        rw [hR_val (x + p) _ hlt hpos.ne', hR_val x _ hlt hpos.ne', hper]
      exact tendsto_nhds_unique ((hR_cont_L.tendsto.comp hlim).congr fun n ↦ heq_seq n)
        (hR_cont_R.tendsto.comp hlim)
    · rw [hR_val (x + p) y hy hne, hR_val x y hy hne, hper]

/-! ### Lazutkin height jets and symplectic exactness helpers -/

private lemma lazutkin_height_theta_jets {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L θ₀ : ℝ}
    {hfun θ'fun : ℝ × ℝ → ℝ} (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L)
    (hθ₀_pos : 0 < θ₀)
    (hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀))
    (hθ'_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ'fun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀))
    (hzero : ∀ s : ℝ, hfun (s, 0) = 0 ∧ θ'fun (s, 0) = 0)
    (hh_d1 : ∀ s : ℝ, deriv (fun θ : ℝ ↦ hfun (s, θ)) 0 = 2 / _root_.Dynamics.signedCurvature2D γ s)
    (hθ'_d : ∀ s : ℝ,
      deriv (fun θ : ℝ ↦ θ'fun (s, θ)) 0 = 1 ∧
      deriv (deriv (fun θ : ℝ ↦ θ'fun (s, θ))) 0 =
        (4 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
          (_root_.Dynamics.signedCurvature2D γ s) ^ 2)
    (s : ℝ) :
    let g : ℝ → ℝ := fun θ ↦
      (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^ (-(1 : ℝ) / 3) *
        Real.sin (θ'fun (s, θ) / 2)
    ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioo (-θ₀) θ₀) ∧
    deriv g 0 = (1 / 2 : ℝ) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) ∧
    deriv (deriv g) 0 = 0 := by
  intro g
  have hκ_pos := hγ.signedCurvature2D_pos s
  have hIoo_θ : Set.Ioo (-θ₀) θ₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hθ₀_pos⟩
  have hopen_θ : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) := isOpen_univ.prod isOpen_Ioo
  have hA_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun θ ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^ (-(1 : ℝ) / 3))
      (Set.Ioo (-θ₀) θ₀) := by
    intro θ hθ
    have hhAt := (hh_cd.contDiffAt (hopen_θ.mem_nhds ⟨trivial, hθ⟩)).comp θ
      ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
    have hκAt := (contDiff_signedCurvature2D hγ).contDiffAt.comp θ
      ((contDiffAt_const (c := s)).add hhAt)
    exact ((Real.contDiffAt_rpow_const_of_ne
      (hγ.signedCurvature2D_pos (s + hfun (s, θ))).ne').comp θ hκAt).contDiffWithinAt
  have hB_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ ↦ Real.sin (θ'fun (s, θ) / 2)) (Set.Ioo (-θ₀) θ₀) := by
    intro θ hθ
    have hθ'At := (hθ'_cd.contDiffAt (hopen_θ.mem_nhds ⟨trivial, hθ⟩)).comp θ
      ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
    exact (Real.contDiff_sin.contDiffAt.comp θ (hθ'At.div_const 2)).contDiffWithinAt
  have hA_d1 : deriv (fun θ ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^
      (-(1 : ℝ) / 3)) 0 =
      (-(2 / 3 : ℝ)) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) *
        (deriv (_root_.Dynamics.signedCurvature2D γ) s /
          (_root_.Dynamics.signedCurvature2D γ s) ^ 2) := by
    have hhd : HasDerivAt (fun θ ↦ hfun (s, θ)) (2 / _root_.Dynamics.signedCurvature2D γ s) 0 := by
      rw [← hh_d1 s]
      exact (((hh_cd.contDiffAt (hopen_θ.mem_nhds ⟨trivial, by dsimp; linarith, hθ₀_pos⟩)).comp
        (0 : ℝ) ((contDiffAt_const (c := s)).prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt
    have hadd : HasDerivAt (fun θ ↦ s + hfun (s, θ))
        (2 / _root_.Dynamics.signedCurvature2D γ s) 0 := hhd.const_add s
    have hκd : HasDerivAt (fun θ ↦ _root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ)))
        (deriv (_root_.Dynamics.signedCurvature2D γ) s *
          (2 / _root_.Dynamics.signedCurvature2D γ s)) 0 := by
      have h1 := ((contDiff_signedCurvature2D hγ).differentiable (by simp)
        (s + hfun (s, 0))).hasDerivAt
      simpa [Function.comp_def, (hzero s).1] using h1.comp (0 : ℝ) hadd
    have hrp : HasDerivAt
        (fun θ ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^ (-(1 : ℝ) / 3))
        ((-(1 : ℝ) / 3) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3 - 1) *
          (deriv (_root_.Dynamics.signedCurvature2D γ) s *
            (2 / _root_.Dynamics.signedCurvature2D γ s))) 0 := by
      have h1 := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3)
        (x := _root_.Dynamics.signedCurvature2D γ (s + hfun (s, 0)))
        (Or.inl (by rw [(hzero s).1, add_zero]; exact hκ_pos.ne'))
      simpa [Function.comp_def, (hzero s).1] using h1.comp (0 : ℝ) hκd
    rw [hrp.deriv]
    have hpow_sub : (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3 - 1) =
        (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) /
          _root_.Dynamics.signedCurvature2D γ s := by
      rw [Real.rpow_sub hκ_pos, Real.rpow_one]
    rw [hpow_sub]
    field_simp [hκ_pos.ne']
  have hB_d1 : deriv (fun θ ↦ Real.sin (θ'fun (s, θ) / 2)) 0 = 1 / 2 := by
    have hθ'd : HasDerivAt (fun θ ↦ θ'fun (s, θ)) 1 0 := by
      rw [← (hθ'_d s).1]
      exact (((hθ'_cd.contDiffAt (hopen_θ.mem_nhds ⟨trivial, by dsimp; linarith, hθ₀_pos⟩)).comp
        (0 : ℝ) ((contDiffAt_const (c := s)).prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt
    have hs1 := (Real.hasDerivAt_sin (θ'fun (s, 0) / 2)).comp (0 : ℝ) (hθ'd.div_const 2)
    simpa [Function.comp_def, (hzero s).2] using hs1.deriv
  have hB_d2 : deriv (deriv (fun θ ↦ Real.sin (θ'fun (s, θ) / 2))) 0 =
      (2 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
        (_root_.Dynamics.signedCurvature2D γ s) ^ 2 := by
    have hθ'cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ ↦ θ'fun (s, θ)) (Set.Ioo (-θ₀) θ₀) :=
      hθ'_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun θ hθ ↦ ⟨trivial, hθ⟩
    have hev : deriv (fun θ ↦ Real.sin (θ'fun (s, θ) / 2)) =ᶠ[𝓝 0]
        fun θ ↦ Real.cos (θ'fun (s, θ) / 2) * (deriv (fun u ↦ θ'fun (s, u)) θ / 2) := by
      filter_upwards [hIoo_θ] with θ hθ
      have hd :=
        ((hθ'cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
      exact ((Real.hasDerivAt_sin _).comp θ (hd.div_const 2)).deriv
    have hcos_d : HasDerivAt (fun θ ↦ Real.cos (θ'fun (s, θ) / 2)) 0 0 := by
      have hd := ((hθ'cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
      simpa [Function.comp_def, (hzero s).2] using (Real.hasDerivAt_cos _).comp (0 : ℝ)
        (hd.div_const 2)
    have hd2_d : HasDerivAt (fun θ ↦ deriv (fun u ↦ θ'fun (s, u)) θ / 2)
        (((4 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
          (_root_.Dynamics.signedCurvature2D γ s) ^ 2) / 2) 0 := by
      rw [← (hθ'_d s).2]
      have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun u ↦ θ'fun (s, u))) (Set.Ioo (-θ₀) θ₀) := by
        intro θ hθ
        have hcd := (hθ'cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞))
          (by simp)
        have heq : deriv (fun u ↦ θ'fun (s, u)) = fun v ↦ fderiv ℝ (fun u ↦ θ'fun (s, u)) v 1 := rfl
        rw [heq]
        exact (hcd.clm_apply contDiffAt_const).contDiffWithinAt
      exact (((hcd1.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt).div_const 2
    rw [((hcos_d.fun_mul hd2_d).congr_of_eventuallyEq hev).deriv]
    simp only [(hzero s).2, zero_div, Real.cos_zero, zero_mul, one_mul]
    ring
  have hg_d1 : deriv g 0 =
      (1 / 2 : ℝ) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3) := by
    have hAd := ((hA_cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
    have hBd := ((hB_cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
    rw [(hAd.fun_mul hBd).deriv, hB_d1]
    simp [(hzero s).1, (hzero s).2, mul_comm]
  refine ⟨hA_cd.mul hB_cd, hg_d1, ?_⟩
  have hev : deriv g =ᶠ[𝓝 0] fun θ ↦
      deriv (fun u ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, u))) ^ (-(1 : ℝ) / 3)) θ *
        Real.sin (θ'fun (s, θ) / 2) +
      (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^ (-(1 : ℝ) / 3) *
        deriv (fun u ↦ Real.sin (θ'fun (s, u) / 2)) θ := by
    filter_upwards [hIoo_θ] with θ hθ
    have hAd := ((hA_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
    have hBd := ((hB_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
    exact (hAd.fun_mul hBd).deriv
  have hA_d1_diff : DifferentiableAt ℝ
      (deriv (fun u ↦
        (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, u))) ^ (-(1 : ℝ) / 3))) 0 := by
    have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (deriv (fun u ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, u))) ^ (-(1 : ℝ) / 3)))
        (Set.Ioo (-θ₀) θ₀) := by
      intro θ hθ
      have hcd :=
        (hA_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have heq : deriv (fun u ↦ (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, u))) ^
          (-(1 : ℝ) / 3)) = fun v ↦ fderiv ℝ _ v 1 := rfl
      rw [heq]
      exact (hcd.clm_apply contDiffAt_const).contDiffWithinAt
    exact (hcd1.contDiffAt hIoo_θ).differentiableAt (by simp)
  have hB_d1_diff : DifferentiableAt ℝ (deriv (fun u ↦ Real.sin (θ'fun (s, u) / 2))) 0 := by
    have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (deriv (fun u ↦ Real.sin (θ'fun (s, u) / 2))) (Set.Ioo (-θ₀) θ₀) := by
      intro θ hθ
      have hcd :=
        (hB_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have heq : deriv (fun u ↦ Real.sin (θ'fun (s, u) / 2)) = fun v ↦ fderiv ℝ _ v 1 := rfl
      rw [heq]
      exact (hcd.clm_apply contDiffAt_const).contDiffWithinAt
    exact (hcd1.contDiffAt hIoo_θ).differentiableAt (by simp)
  have hAd0 := ((hA_cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
  have hBd0 := ((hB_cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
  rw [(((hA_d1_diff.hasDerivAt.fun_mul hBd0).fun_add
    (hAd0.fun_mul hB_d1_diff.hasDerivAt)).congr_of_eventuallyEq hev).deriv]
  simp only [(hzero s).1, (hzero s).2, add_zero, zero_div, Real.sin_zero, mul_zero, zero_add,
    hA_d1, hB_d1, hB_d2]
  ring

private lemma hasFDerivAt_billiardChordGen_pair {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) {s θ s' θ' : ℝ}
    (hcol : _root_.Dynamics.IsBilliardCollisionPair γ s θ s' θ') :
    HasFDerivAt (fun p : ℝ × ℝ ↦ _root_.Dynamics.billiardChordGen γ p.1 p.2)
      (Real.cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        Real.cos θ' • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, s') := by
  have hγs := (hγ.contDiff_curve.differentiable (by simp) s).hasDerivAt
  have hγs' := (hγ.contDiff_curve.differentiable (by simp) s').hasDerivAt
  have hdiff_p : HasFDerivAt (fun p : ℝ × ℝ ↦ γ p.2 - γ p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s')).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) -
       (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (s, s') :=
    (hγs'.hasFDerivAt.comp (s, s') hasFDerivAt_snd).sub
      (hγs.hasFDerivAt.comp (s, s') hasFDerivAt_fst)
  have hne_v : γ s' - γ s ≠ 0 := sub_ne_zero.mpr hcol.2.2.1.symm
  have hnorm_pos : 0 < ‖γ s' - γ s‖ := norm_pos_iff.mpr hne_v
  have hnorm_p : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ -‖v‖)
      (-(innerSL ℝ (_root_.Dynamics.billiardUnitChord γ s s'))) (γ s' - γ s) := by
    have hsq := (hasStrictFDerivAt_norm_sq (γ s' - γ s)).hasFDerivAt
    have hrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).comp_hasFDerivAt
      (γ s' - γ s) hsq
    have heq_fn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) =
        (fun x : ℝ ↦ √x) ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) := by
      ext v; exact (Real.sqrt_sq (norm_nonneg v)).symm
    have hn : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖)
        ((1 / (2 * √(‖γ s' - γ s‖ ^ 2))) • (2 • innerSL ℝ (γ s' - γ s))) (γ s' - γ s) := by
      rw [heq_fn]; exact hrt
    refine hn.neg.congr_fderiv ?_
    ext1 v
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Real.sqrt_sq hnorm_pos.le, _root_.Dynamics.billiardUnitChord_apply,
      real_inner_smul_left]
    field_simp [hnorm_pos.ne']
  have hcomp := hnorm_p.comp (s, s') hdiff_p
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u₁, u₂⟩
  simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul,
    inner_sub_right, real_inner_smul_right,
    real_inner_comm (deriv γ s) (_root_.Dynamics.billiardUnitChord γ s s'),
    real_inner_comm (deriv γ s') (_root_.Dynamics.billiardUnitChord γ s s'),
    hcol.2.2.2.1, hcol.2.2.2.2]
  ring

/-! ### Lazutkin Hadamard–Taylor normal-form remainders -/

private lemma exists_lazutkin_normal_form_remainders {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L)
    {θ₀ y₀ : ℝ} {s_inv : ℝ → ℝ} {hfun θ'fun : ℝ × ℝ → ℝ}
    (hθ₀_pos : 0 < θ₀) (hy₀_pos : 0 < y₀)
    (hs_cd : ContDiff ℝ (⊤ : ℕ∞) s_inv)
    (hs_per : ∀ x : ℝ, s_inv (x + 1) = s_inv x + L)
    (hs_right : ∀ x : ℝ, _root_.Dynamics.lazutkinArcCoord γ L (s_inv x) = x)
    (hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀))
    (hθ'_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ'fun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀))
    (hh_per : ∀ s θ : ℝ, hfun (s + L, θ) = hfun (s, θ))
    (hθ'_per : ∀ s θ : ℝ, θ'fun (s + L, θ) = θ'fun (s, θ))
    (hzero : ∀ s : ℝ, hfun (s, 0) = 0 ∧ θ'fun (s, 0) = 0)
    (hh_d : ∀ s : ℝ, deriv (fun θ ↦ hfun (s, θ)) 0 =
        2 / _root_.Dynamics.signedCurvature2D γ s)
    (hθ'_d : ∀ s : ℝ, deriv (fun θ ↦ θ'fun (s, θ)) 0 = 1 ∧
        deriv (deriv (fun θ ↦ θ'fun (s, θ))) 0 =
          (4 / 3) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
            (_root_.Dynamics.signedCurvature2D γ s) ^ 2)
    (harg_lt : ∀ x y : ℝ, |y| < y₀ →
      |(_root_.Dynamics.lazutkinPerimeter γ L / 4) *
        (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3) * y| <
        min (Real.sin (θ₀ / 2)) (1 / 2) / 2)
    (hθ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ 2 * Real.arcsin
        ((_root_.Dynamics.lazutkinPerimeter γ L / 4) *
          (_root_.Dynamics.signedCurvature2D γ (s_inv p.1)) ^ ((1 : ℝ) / 3) * p.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀))
    (hθ_inv_mem : ∀ x y : ℝ, |y| < y₀ →
      |2 * Real.arcsin ((_root_.Dynamics.lazutkinPerimeter γ L / 4) *
        (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3) * y)| < θ₀) :
    let α_κ : ℝ → ℝ := fun x ↦
      (_root_.Dynamics.lazutkinPerimeter γ L / 4) *
        (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3)
    let θ_inv : ℝ → ℝ → ℝ := fun x y ↦ 2 * Real.arcsin (α_κ x * y)
    let X_L : ℝ × ℝ → ℝ := fun p ↦
      _root_.Dynamics.lazutkinArcCoord γ L (s_inv p.1 + hfun (s_inv p.1, θ_inv p.1 p.2))
    let Y_L : ℝ × ℝ → ℝ := fun p ↦
      _root_.Dynamics.lazutkinHeight γ L (s_inv p.1 + hfun (s_inv p.1, θ_inv p.1 p.2))
        (θ'fun (s_inv p.1, θ_inv p.1 p.2))
    ContDiffOn ℝ (⊤ : ℕ∞) X_L ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Y_L ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
    (∀ x y : ℝ, X_L (x + 1, y) - (x + 1 + y) = X_L (x, y) - (x + y)) ∧
    (∀ x y : ℝ, Y_L (x + 1, y) - y = Y_L (x, y) - y) ∧
    ∃ R_X R_Y : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
      (∀ x y : ℝ, |y| < y₀ → X_L (x, y) - (x + y) = y ^ 2 * R_X (x, y)) ∧
      (∀ x y : ℝ, |y| < y₀ → Y_L (x, y) - y = y ^ 3 * R_Y (x, y)) ∧
      (∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y)) := by
  intro α_κ θ_inv X_L Y_L
  set C_γ : ℝ := _root_.Dynamics.lazutkinPerimeter γ L
  have hC_pos : 0 < C_γ := _root_.Dynamics.lazutkinPerimeter_pos hγ
  have hθ_inv_per : ∀ x y, θ_inv (x + 1) y = θ_inv x y := fun x y ↦ by
    dsimp only [θ_inv, α_κ]
    rw [hs_per x, (periodic_signedCurvature2D' hγ) (s_inv x)]
  have hmaps_θ : Set.MapsTo (fun p : ℝ × ℝ ↦ (s_inv p.1, θ_inv p.1 p.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    exact ⟨trivial, abs_lt.mp (hθ_inv_mem x y (abs_lt.mpr hy))⟩
  have hs'_L_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ s_inv p.1 + hfun (s_inv p.1, θ_inv p.1 p.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) :=
    (hs_cd.comp contDiff_fst).contDiffOn.add
      (hh_cd.comp ((hs_cd.comp contDiff_fst).contDiffOn.prodMk hθ_inv_cd) hmaps_θ)
  have hXL_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_L ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) :=
    (contDiff_lazutkinArcCoord hγ).contDiffOn.comp hs'_L_cd (Set.mapsTo_univ _ _)
  have hYL_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y_L ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) := by
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ θ'fun (s_inv p.1, θ_inv p.1 p.2))
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) :=
      hθ'_cd.comp ((hs_cd.comp contDiff_fst).contDiffOn.prodMk hθ_inv_cd) hmaps_θ
    have hκ_rpow : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3)) := by
      rw [contDiff_iff_contDiffAt]
      intro s
      exact (Real.contDiffAt_rpow_const_of_ne (hγ.signedCurvature2D_pos s).ne').comp s
        (contDiff_signedCurvature2D hγ).contDiffAt
    exact (contDiffOn_const.mul (hκ_rpow.contDiffOn.comp hs'_L_cd (Set.mapsTo_univ _ _))).mul
      (Real.contDiff_sin.contDiffOn.comp (h2.div_const 2) (Set.mapsTo_univ _ _))
  have hθ_inv_jets : ∀ x : ℝ,
      θ_inv x 0 = 0 ∧ deriv (fun y ↦ θ_inv x y) 0 = 2 * α_κ x ∧
      deriv (deriv (fun y ↦ θ_inv x y)) 0 = 0 := by
    intro x
    have hIoo_y : Set.Ioo (-y₀) y₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hy₀_pos⟩
    have hd_all : ∀ y ∈ Set.Ioo (-y₀) y₀,
        HasDerivAt (fun u ↦ θ_inv x u) (2 * ((1 / √(1 - (α_κ x * y) ^ 2)) * α_κ x)) y := by
      intro y hy
      have hlt := harg_lt x y (abs_lt.mpr hy)
      have hmin : min (Real.sin (θ₀ / 2)) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
      have hlt1 : |α_κ x * y| < 1 := lt_of_lt_of_le hlt (by linarith)
      have harc := Real.hasDerivAt_arcsin (x := α_κ x * y)
        (by linarith [(abs_lt.mp hlt1).1]) (by linarith [(abs_lt.mp hlt1).2])
      have hlin : HasDerivAt (fun u ↦ α_κ x * u) (α_κ x) y := by
        simpa using (hasDerivAt_id' y).const_mul (α_κ x)
      simpa [θ_inv, Function.comp_def] using (harc.comp y hlin).const_mul 2
    refine ⟨by simp [θ_inv], by rw [(hd_all 0 ⟨by linarith, hy₀_pos⟩).deriv]; simp, ?_⟩
    have hev : deriv (fun u ↦ θ_inv x u) =ᶠ[𝓝 0]
        fun y ↦ 2 * ((1 / √(1 - (α_κ x * y) ^ 2)) * α_κ x) := by
      filter_upwards [hIoo_y] with y hy
      exact (hd_all y hy).deriv
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 - (α_κ x * y) ^ 2) 0 (0 : ℝ) := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α_κ x * y) (α_κ x) (0 : ℝ) := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (α_κ x)
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hlin.pow 2)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ 1 / √(1 - (α_κ x * y) ^ 2)) 0 (0 : ℝ) := by
      have hs1 : HasDerivAt (fun y : ℝ ↦ √(1 - (α_κ x * y) ^ 2)) 0 (0 : ℝ) := by
        have hcomp := (Real.hasDerivAt_sqrt
          (by norm_num : (1 : ℝ) - (α_κ x * 0) ^ 2 ≠ 0)).comp (0 : ℝ) hsq
        simpa [Function.comp_def] using hcomp
      have hs2 := hs1.fun_inv (by norm_num : √(1 - (α_κ x * 0) ^ 2) ≠ 0)
      have heq_inv : (fun y : ℝ ↦ 1 / √(1 - (α_κ x * y) ^ 2)) =
          fun y : ℝ ↦ (√(1 - (α_κ x * y) ^ 2))⁻¹ := by ext y; exact one_div _
      rw [heq_inv]
      refine hs2.congr_deriv ?_; simp
    simpa using (((hsqrt.mul_const (α_κ x)).const_mul 2).congr_of_eventuallyEq hev).deriv
  have hXL_jets : ∀ x : ℝ,
      X_L (x, 0) - (x + 0) = 0 ∧ deriv (fun y ↦ X_L (x, y) - (x + y)) 0 = 0 := by
    intro x
    set s := s_inv x
    have hκ_pos := hγ.signedCurvature2D_pos s
    refine ⟨?_, ?_⟩
    · dsimp only [X_L]
      rw [(hθ_inv_jets x).1, (hzero (s_inv x)).1, add_zero, hs_right x, add_zero, sub_self]
    · have hθd : HasDerivAt (fun y ↦ θ_inv x y) (2 * α_κ x) (0 : ℝ) := by
        rw [← (hθ_inv_jets x).2.1]
        exact (((hθ_inv_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨trivial, by dsimp; linarith, hy₀_pos⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := x)).prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasDerivAt
      have hhd : HasDerivAt (fun θ ↦ hfun (s, θ))
          (2 / _root_.Dynamics.signedCurvature2D γ s) (0 : ℝ) := by
        rw [← hh_d s]
        exact (((hh_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨trivial, by dsimp; linarith, hθ₀_pos⟩)).comp (0 : ℝ)
          ((contDiffAt_const (c := s)).prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasDerivAt
      have hcomp1 : HasDerivAt (fun y ↦ hfun (s, θ_inv x y))
          (2 / _root_.Dynamics.signedCurvature2D γ s * (2 * α_κ x)) (0 : ℝ) := by
        have hhd' : HasDerivAt (fun θ ↦ hfun (s, θ))
            (2 / _root_.Dynamics.signedCurvature2D γ s) (θ_inv x 0) := by
          rw [(hθ_inv_jets x).1]; exact hhd
        exact hhd'.comp (0 : ℝ) hθd
      have hcomp2 : HasDerivAt (fun y ↦ X_L (x, y))
          (C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
            (2 / _root_.Dynamics.signedCurvature2D γ s * (2 * α_κ x))) (0 : ℝ) := by
        have hlc' : HasDerivAt (_root_.Dynamics.lazutkinArcCoord γ L)
            (C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3))
            (s + hfun (s, θ_inv x 0)) := by
          rw [(hθ_inv_jets x).1, (hzero s).1, add_zero]
          exact hasDerivAt_lazutkinArcCoord hγ s
        have hc := hlc'.comp (0 : ℝ) (hcomp1.const_add s)
        exact hc
      have hsub := hcomp2.fun_sub ((hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id' (0 : ℝ)))
      rw [hsub.deriv]
      have hrpow : (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
          (_root_.Dynamics.signedCurvature2D γ s) ^ ((1 : ℝ) / 3) =
          _root_.Dynamics.signedCurvature2D γ s := by
        rw [← Real.rpow_add hκ_pos]; norm_num
      have hα_eq : α_κ x = (C_γ / 4) * (_root_.Dynamics.signedCurvature2D γ s) ^ ((1 : ℝ) / 3) :=
        rfl
      have hmul : C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
          (2 / _root_.Dynamics.signedCurvature2D γ s * (2 * α_κ x)) = 1 := by
        rw [hα_eq]
        calc C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
              (2 / _root_.Dynamics.signedCurvature2D γ s *
                (2 * (C_γ / 4 * (_root_.Dynamics.signedCurvature2D γ s) ^ ((1 : ℝ) / 3))))
            = (C_γ⁻¹ * C_γ) *
              (((_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
                (_root_.Dynamics.signedCurvature2D γ s) ^ ((1 : ℝ) / 3)) /
                _root_.Dynamics.signedCurvature2D γ s) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hC_pos.ne', hrpow, div_self hκ_pos.ne']
          _ = 1 := mul_one 1
      linarith
  have hYL_jets : ∀ x : ℝ,
      Y_L (x, 0) - 0 = 0 ∧ deriv (fun y ↦ Y_L (x, y) - y) 0 = 0 ∧
      deriv (deriv (fun y ↦ Y_L (x, y) - y)) 0 = 0 := by
    intro x
    set s := s_inv x
    have hκ_pos := hγ.signedCurvature2D_pos s
    obtain ⟨hg_cd, hg_d1, hg_d2⟩ := lazutkin_height_theta_jets hγ hθ₀_pos hh_cd hθ'_cd hzero
      hh_d hθ'_d s
    set g : ℝ → ℝ := fun θ ↦
      (_root_.Dynamics.signedCurvature2D γ (s + hfun (s, θ))) ^ (-(1 : ℝ) / 3) *
        Real.sin (θ'fun (s, θ) / 2)
    have hIoo_θ : Set.Ioo (-θ₀) θ₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hθ₀_pos⟩
    have hIoo_y : Set.Ioo (-y₀) y₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hy₀_pos⟩
    have hθ_cd_x : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ θ_inv x y) (Set.Ioo (-y₀) y₀) := by
      have h1 := hθ_inv_cd.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id)
        fun y hy ↦ ⟨trivial, hy⟩
      exact h1
    have hYL_eq : (fun y ↦ Y_L (x, y)) = fun y ↦ (4 * C_γ⁻¹) * g (θ_inv x y) := by
      ext y
      dsimp only [Y_L, g, s, C_γ]
      rw [_root_.Dynamics.lazutkinHeight_apply]
      ring
    have hYL_d1_ev : deriv (fun y ↦ Y_L (x, y) - y) =ᶠ[𝓝 0]
        fun y ↦ (4 * C_γ⁻¹) * (deriv g (θ_inv x y) * deriv (fun u ↦ θ_inv x u) y) - 1 := by
      filter_upwards [hIoo_y] with y hy
      have hmem : θ_inv x y ∈ Set.Ioo (-θ₀) θ₀ := abs_lt.mp (hθ_inv_mem x y (abs_lt.mpr hy))
      have hgd := ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt
        (by simp)).hasDerivAt
      have hθd := ((hθ_cd_x.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
        (by simp)).hasDerivAt
      have hcomp := (((hgd.comp y hθd).const_mul (4 * C_γ⁻¹)).fun_sub (hasDerivAt_id' y))
      have hsub_eq : (fun u ↦ Y_L (x, u) - u) = fun u ↦ (4 * C_γ⁻¹) * g (θ_inv x u) - u := by
        ext u; exact congrArg (· - u) (congrFun hYL_eq u)
      rw [hsub_eq]
      exact hcomp.deriv
    have hprod_one : (4 * C_γ⁻¹) * (((1 / 2 : ℝ) *
        (_root_.Dynamics.signedCurvature2D γ s) ^ (-(1 : ℝ) / 3)) * (2 * α_κ x)) = 1 := by
      dsimp only [α_κ, s]
      have hrpow : (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(1 : ℝ) / 3) *
          (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hκ_pos]; norm_num
      calc (4 * C_γ⁻¹) * (((1 / 2 : ℝ) *
            (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(1 : ℝ) / 3)) *
            (2 * (C_γ / 4 * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3))))
          = (C_γ⁻¹ * C_γ) * ((_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ (-(1 : ℝ) / 3) *
              (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3)) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hC_pos.ne', hrpow]
        _ = 1 := mul_one 1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Y_L]
      rw [_root_.Dynamics.lazutkinHeight_apply, (hθ_inv_jets x).1, (hzero (s_inv x)).2]
      simp
    · rw [hYL_d1_ev.self_of_nhds]
      dsimp only
      rw [(hθ_inv_jets x).1, hg_d1, (hθ_inv_jets x).2.1, hprod_one, sub_self]
    · have hdg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) (Set.Ioo (-θ₀) θ₀) := by
        intro θ hθ
        have hcd := (hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞))
          (by simp)
        have heq : deriv g = fun v ↦ fderiv ℝ g v 1 := rfl
        rw [heq]; exact (hcd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).contDiffWithinAt
      have hdθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun u ↦ θ_inv x u)) (Set.Ioo (-y₀) y₀) := by
        intro y hy
        have hcd := (hθ_cd_x.contDiffAt (isOpen_Ioo.mem_nhds hy)).fderiv_right (m := (⊤ : ℕ∞))
          (by simp)
        have heq : deriv (fun u ↦ θ_inv x u) = fun v ↦ fderiv ℝ (fun u ↦ θ_inv x u) v 1 := rfl
        rw [heq]; exact (hcd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).contDiffWithinAt
      have hd1_comp : HasDerivAt (fun y ↦ deriv g (θ_inv x y)) 0 (0 : ℝ) := by
        have h1 := ((hdg_cd.contDiffAt hIoo_θ).differentiableAt (by simp)).hasDerivAt
        have h2 := ((hθ_cd_x.contDiffAt hIoo_y).differentiableAt (by simp)).hasDerivAt
        have h1' : HasDerivAt (deriv g) (deriv (deriv g) (θ_inv x 0)) (θ_inv x 0) := by
          rw [(hθ_inv_jets x).1]; exact h1
        have hcomp := h1'.comp (0 : ℝ) h2
        rw [(hθ_inv_jets x).1, hg_d2, zero_mul] at hcomp
        exact hcomp
      have hd2_θ : HasDerivAt (deriv (fun u ↦ θ_inv x u)) 0 (0 : ℝ) := by
        have h := ((hdθ_cd.contDiffAt hIoo_y).differentiableAt (by simp)).hasDerivAt
        rwa [(hθ_inv_jets x).2.2] at h
      have htot := (((hd1_comp.fun_mul hd2_θ).const_mul (4 * C_γ⁻¹)).fun_sub
        (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_of_eventuallyEq hYL_d1_ev
      simpa using htot.deriv
  have hXL_per : ∀ x y : ℝ, X_L (x + 1, y) - (x + 1 + y) = X_L (x, y) - (x + y) := by
    intro x y
    dsimp only [X_L]
    rw [hs_per x, hθ_inv_per x y, hh_per]
    have harg : s_inv x + L + hfun (s_inv x, θ_inv x y) =
        (s_inv x + hfun (s_inv x, θ_inv x y)) + L := by ring
    rw [harg, _root_.Dynamics.lazutkinArcCoord_add_period hγ]; ring
  have hYL_per : ∀ x y : ℝ, Y_L (x + 1, y) - y = Y_L (x, y) - y := by
    intro x y
    dsimp only [Y_L]
    rw [_root_.Dynamics.lazutkinHeight_apply, _root_.Dynamics.lazutkinHeight_apply,
      hs_per x, hθ_inv_per x y, hh_per, hθ'_per]
    have harg : s_inv x + L + hfun (s_inv x, θ_inv x y) =
        (s_inv x + hfun (s_inv x, θ_inv x y)) + L := by ring
    rw [harg, (periodic_signedCurvature2D' hγ) _]
  obtain ⟨R_X, hRX_cd, hRX_eq, hRX_per⟩ := hadamard_order_two hy₀_pos
    (hXL_cd.sub (contDiffOn_fst.add contDiffOn_snd))
    (fun x ↦ by simpa using (hXL_jets x).1) (fun x ↦ (hXL_jets x).2)
  obtain ⟨R_Y, hRY_cd, hRY_eq, hRY_per⟩ := hadamard_order_three hy₀_pos
    (hYL_cd.sub contDiffOn_snd)
    (fun x ↦ by simpa using (hYL_jets x).1) (fun x ↦ (hYL_jets x).2.1) (fun x ↦ (hYL_jets x).2.2)
  exact ⟨hXL_cd, hYL_cd, hXL_per, hYL_per, R_X, R_Y, hRX_cd, hRY_cd, hRX_eq, hRY_eq,
    fun x y hy ↦ ⟨hRX_per 1 hXL_per x y hy, hRY_per 1 hYL_per x y hy⟩⟩

/-! ### Main Lazutkin action-angle normal form theorem -/

/-- **Smooth Lazutkin action-angle map, exactness, and normal form.** For every strictly convex
`C^∞` planar billiard curve `γ` of period `L > 0`, there exist:
- the global `C^∞` strictly increasing inverse `s_inv` of `lazutkinArcCoord γ L`,
- a threshold `y₀ > 0` and linear grazing-angle constant `C_θ > 0`,
- the smooth grazing-angle pullback `θ_inv : ℝ → ℝ → ℝ`,
- smooth `1`-periodic Hadamard–Taylor remainder functions `R_X, R_Y` on `ℝ × (-y₀, y₀)`,
- and the smooth action-angle billiard map `(T_act, S_act)` on `ℝ × (0, y₀²)`
satisfying the Lazutkin normal form, `2π`-equivariance, exactness `dS_act = η' dξ' - η dξ`, and
direct correspondence with `Dynamics.IsBilliardCollisionPair`. -/
theorem exists_smooth_lazutkin_action_map {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ∃ (s_inv : ℝ → ℝ) (y₀ C_θ : ℝ) (θ_inv : ℝ → ℝ → ℝ) (R_X R_Y : ℝ × ℝ → ℝ)
      (T_act : ℝ × ℝ → ℝ × ℝ) (S_act : ℝ × ℝ → ℝ),
      0 < y₀ ∧ 0 < C_θ ∧
      ContDiff ℝ (⊤ : ℕ∞) s_inv ∧
      StrictMono s_inv ∧
      (∀ x : ℝ, s_inv (x + 1) = s_inv x + L) ∧
      (∀ s : ℝ, s_inv (_root_.Dynamics.lazutkinArcCoord γ L s) = s) ∧
      (∀ x : ℝ, _root_.Dynamics.lazutkinArcCoord γ L (s_inv x) = x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ θ_inv p.1 p.2)
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
      (∀ x y : ℝ, θ_inv (x + 1) y = θ_inv x y) ∧
      (∀ x : ℝ, ∀ y ∈ Set.Ioo 0 y₀,
        0 < θ_inv x y ∧ θ_inv x y < Real.pi ∧ θ_inv x y ≤ C_θ * y) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) R_X ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) R_Y ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) ∧
      (∀ x y : ℝ, |y| < y₀ → R_X (x + 1, y) = R_X (x, y) ∧ R_Y (x + 1, y) = R_Y (x, y)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) ∧
      (∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
        T_act (ξ, η) =
          (ξ + 2 * Real.pi * √η + 2 * Real.pi * η * R_X (ξ / (2 * Real.pi), √η),
            (√η + η * √η * R_Y (ξ / (2 * Real.pi), √η)) ^ 2)) ∧
      (∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
        (T_act (ξ + 2 * Real.pi, η)).1 = (T_act (ξ, η)).1 + 2 * Real.pi ∧
        (T_act (ξ + 2 * Real.pi, η)).2 = (T_act (ξ, η)).2 ∧
        S_act (ξ + 2 * Real.pi, η) = S_act (ξ, η)) ∧
      (∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
        fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1) ∧
      (∀ ξ : ℝ, ∀ η ∈ Set.Ioo 0 (y₀ ^ 2),
        0 < √η + η * √η * R_Y (ξ / (2 * Real.pi), √η) ∧
        _root_.Dynamics.IsBilliardCollisionPair γ
          (s_inv (ξ / (2 * Real.pi)))
          (θ_inv (ξ / (2 * Real.pi)) √η)
          (s_inv ((T_act (ξ, η)).1 / (2 * Real.pi)))
          (θ_inv ((T_act (ξ, η)).1 / (2 * Real.pi)) √((T_act (ξ, η)).2))) := by
  obtain ⟨θ₀, hfun, θ'fun, hθ₀_pos, hθ₀_lt, hh_cd, hθ'_cd, hh_per, hθ'_per, hzero, hh_d, hθ'_d,
    hpair⟩ := exists_smooth_billiard_map hγ
  obtain ⟨s_inv, hs_cd, hs_strict, hs_per, hs_left, hs_right, hs_deriv⟩ :=
    exists_smooth_lazutkinArcCoord_inv hγ
  obtain ⟨κ_min, κ_max, hκ_min, hκ_bounds⟩ := exists_bounds_signedCurvature2D hγ
  set C_γ : ℝ := _root_.Dynamics.lazutkinPerimeter γ L
  have hC_pos : 0 < C_γ := _root_.Dynamics.lazutkinPerimeter_pos hγ
  have hκ_max_pos : 0 < κ_max := lt_of_lt_of_le hκ_min ((hκ_bounds 0).1.trans (hκ_bounds 0).2)
  set M_κ : ℝ := (C_γ / 4) * κ_max ^ ((1 : ℝ) / 3)
  have hM_κ_pos : 0 < M_κ := mul_pos (by positivity) (Real.rpow_pos_of_pos hκ_max_pos _)
  set s_lim : ℝ := min (Real.sin (θ₀ / 2)) (1 / 2)
  have hs_lim_pos : 0 < s_lim := lt_min (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀_pos)
    (by linarith [Real.pi_pos])) (by norm_num)
  set y₀ : ℝ := s_lim / (2 * M_κ)
  have hy₀_pos : 0 < y₀ := div_pos hs_lim_pos (by positivity)
  set C_θ : ℝ := 4 * M_κ
  have hC_θ_pos : 0 < C_θ := by positivity
  let α_κ : ℝ → ℝ := fun x ↦
    (C_γ / 4) * (_root_.Dynamics.signedCurvature2D γ (s_inv x)) ^ ((1 : ℝ) / 3)
  let θ_inv : ℝ → ℝ → ℝ := fun x y ↦ 2 * Real.arcsin (α_κ x * y)
  have hα_pos : ∀ x, 0 < α_κ x := fun x ↦
    mul_pos (by positivity) (Real.rpow_pos_of_pos (hγ.signedCurvature2D_pos _) _)
  have hα_le : ∀ x, α_κ x ≤ M_κ := fun x ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hγ.signedCurvature2D_pos _).le (hκ_bounds _).2 (by positivity))
    (by positivity)
  have hα_cd : ContDiff ℝ (⊤ : ℕ∞) α_κ := by
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ _root_.Dynamics.signedCurvature2D γ (s_inv t)) :=
      (contDiff_signedCurvature2D hγ).comp hs_cd
    have hrpow : ContDiff ℝ (⊤ : ℕ∞)
        (fun t ↦ (_root_.Dynamics.signedCurvature2D γ (s_inv t)) ^ ((1 : ℝ) / 3)) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      exact (Real.contDiffAt_rpow_const_of_ne (hγ.signedCurvature2D_pos (s_inv x)).ne').comp
        x hcomp.contDiffAt
    have h := (contDiff_const (c := C_γ / 4)).mul hrpow
    exact h
  have hα_per : ∀ x, α_κ (x + 1) = α_κ x := fun x ↦ by
    dsimp only [α_κ]
    rw [hs_per x, (periodic_signedCurvature2D' hγ) (s_inv x)]
  have harg_lt : ∀ x y : ℝ, |y| < y₀ → |α_κ x * y| < s_lim / 2 := by
    intro x y hy
    rw [abs_mul, abs_of_pos (hα_pos x)]
    calc α_κ x * |y| ≤ M_κ * |y| := mul_le_mul_of_nonneg_right (hα_le x) (abs_nonneg y)
      _ < M_κ * y₀ := mul_lt_mul_of_pos_left hy hM_κ_pos
      _ = s_lim / 2 := by dsimp only [y₀]; field_simp [hM_κ_pos.ne']
  have hθ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ θ_inv p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) := by
    intro p hp
    have hlt := harg_lt p.1 p.2 (abs_lt.mpr hp.2)
    have hs_le : s_lim ≤ 1 / 2 := min_le_right _ _
    have hlt1 : |α_κ p.1 * p.2| < 1 := lt_of_lt_of_le hlt (by linarith)
    have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ α_κ q.1 * q.2) p :=
      (hα_cd.comp contDiff_fst).contDiffAt.mul contDiffAt_snd
    have h := (contDiffAt_const (c := (2 : ℝ))).mul
      ((Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hlt1).1])
        (by linarith [(abs_lt.mp hlt1).2])).comp p hinner)
    exact h.contDiffWithinAt
  have hθ_inv_per : ∀ x y, θ_inv (x + 1) y = θ_inv x y := fun x y ↦ by simp [θ_inv, hα_per x]
  have hθ_inv_mem : ∀ x y : ℝ, |y| < y₀ → |θ_inv x y| < θ₀ := by
    intro x y hy
    have hlt := harg_lt x y hy
    have hsin_lt : |α_κ x * y| < Real.sin (θ₀ / 2) :=
      lt_of_lt_of_le hlt (by linarith [min_le_left (Real.sin (θ₀ / 2)) (1 / 2 : ℝ), hs_lim_pos])
    have habs_arcsin : |Real.arcsin (α_κ x * y)| < θ₀ / 2 := by
      have hsin_le : Real.sin (θ₀ / 2) ≤ 1 := Real.sin_le_one _
      have hneg_sin : -(Real.sin (θ₀ / 2)) = Real.sin (-(θ₀ / 2)) := (Real.sin_neg _).symm
      rw [abs_lt] at hsin_lt ⊢
      refine ⟨?_, ?_⟩
      · have h1 : Real.sin (-(θ₀ / 2)) < α_κ x * y := by linarith
        have hlt_arc := Real.strictMonoOn_arcsin
          ⟨Real.neg_one_le_sin (-(θ₀ / 2)), Real.sin_le_one (-(θ₀ / 2))⟩
          ⟨by linarith, by linarith⟩ h1
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at hlt_arc
      · have hlt_arc := Real.strictMonoOn_arcsin
          ⟨by linarith, by linarith⟩
          ⟨Real.neg_one_le_sin (θ₀ / 2), Real.sin_le_one (θ₀ / 2)⟩ hsin_lt.2
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at hlt_arc
    rw [show θ_inv x y = 2 * Real.arcsin (α_κ x * y) from rfl, abs_mul, abs_of_pos two_pos]
    linarith
  have hθ_inv_pos_bound : ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 y₀,
      0 < θ_inv x y ∧ θ_inv x y < θ₀ ∧ θ_inv x y ≤ C_θ * y := by
    intro x y hy
    have hpos_arg : 0 < α_κ x * y := mul_pos (hα_pos x) hy.1
    have hpos : 0 < θ_inv x y := mul_pos two_pos (Real.arcsin_pos.mpr hpos_arg)
    have hlt_θ0 : θ_inv x y < θ₀ := by
      have := hθ_inv_mem x y (by rw [abs_of_pos hy.1]; exact hy.2)
      rwa [abs_of_pos hpos] at this
    have harg_half : α_κ x * y ≤ 1 / 2 := by
      have h1 := (abs_lt.mp (harg_lt x y (by rw [abs_of_pos hy.1]; exact hy.2))).2
      have h2 : s_lim ≤ 1 / 2 := min_le_right _ _
      linarith
    have harcsin_le : Real.arcsin (α_κ x * y) ≤ 2 * (α_κ x * y) := by
      have hmv := exists_hasDerivAt_eq_slope Real.arcsin (fun t ↦ 1 / √(1 - t ^ 2)) hpos_arg
        Real.continuous_arcsin.continuousOn
        (fun t ht ↦ Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))
      obtain ⟨c, hc, hslope⟩ := hmv
      rw [Real.arcsin_zero, sub_zero, sub_zero, eq_div_iff hpos_arg.ne'] at hslope
      have hsq : (1 / 4 : ℝ) ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
      have hsqrt : (1 / 2 : ℝ) ≤ √(1 - c ^ 2) := by
        have h1 : √(1 / 4 : ℝ) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt hsq
        have h2 : √(1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hinv : 1 / √(1 - c ^ 2) ≤ 2 := by
        rw [one_div, inv_le_comm₀ (by linarith) two_pos]; linarith
      nlinarith
    refine ⟨hpos, hlt_θ0, ?_⟩
    calc θ_inv x y = 2 * Real.arcsin (α_κ x * y) := rfl
      _ ≤ 4 * (α_κ x * y) := by linarith
      _ ≤ 4 * (M_κ * y) := by nlinarith [hα_le x, hy.1]
      _ = C_θ * y := by dsimp only [C_θ]; ring
  have hmaps_θ : Set.MapsTo (fun p : ℝ × ℝ ↦ (s_inv p.1, θ_inv p.1 p.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    exact ⟨trivial, abs_lt.mp (hθ_inv_mem x y (abs_lt.mpr hy))⟩
  obtain ⟨hXL_cd, hYL_cd, hXL_per, hYL_per, R_X, R_Y, hRX_cd, hRY_cd, hRX_eq, hRY_eq, hR_per⟩ :=
    exists_lazutkin_normal_form_remainders hγ hθ₀_pos hy₀_pos hs_cd hs_per hs_right hh_cd hθ'_cd
      hh_per hθ'_per hzero (fun t ↦ (hh_d t).1) hθ'_d harg_lt hθ_inv_cd hθ_inv_mem
  let X_L : ℝ × ℝ → ℝ := fun p ↦
    _root_.Dynamics.lazutkinArcCoord γ L (s_inv p.1 + hfun (s_inv p.1, θ_inv p.1 p.2))
  let Y_L : ℝ × ℝ → ℝ := fun p ↦
    _root_.Dynamics.lazutkinHeight γ L (s_inv p.1 + hfun (s_inv p.1, θ_inv p.1 p.2))
      (θ'fun (s_inv p.1, θ_inv p.1 p.2))
  let s_of_ξ : ℝ → ℝ := fun ξ ↦ s_inv (ξ / (2 * Real.pi))
  let θ_of_ξη : ℝ × ℝ → ℝ := fun z ↦ θ_inv (z.1 / (2 * Real.pi)) √z.2
  let s'_of_ξη : ℝ × ℝ → ℝ := fun z ↦ s_of_ξ z.1 + hfun (s_of_ξ z.1, θ_of_ξη z)
  let T_act : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (2 * Real.pi * X_L (z.1 / (2 * Real.pi), √z.2), (Y_L (z.1 / (2 * Real.pi), √z.2)) ^ 2)
  let S_act : ℝ × ℝ → ℝ := fun z ↦
    (16 * Real.pi / C_γ ^ 3) *
      (_root_.Dynamics.billiardChordGen γ (s_of_ξ z.1) (s'_of_ξη z) + (s'_of_ξη z - s_of_ξ z.1))
  have hmaps_act : Set.MapsTo (fun z : ℝ × ℝ ↦ (z.1 / (2 * Real.pi), √z.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-y₀) y₀) := by
    rintro ⟨ξ, η⟩ ⟨_, hη⟩
    have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη.1
    have hsqrt_lt : √η < y₀ := by
      rw [← Real.sqrt_sq hy₀_pos.le]; exact Real.sqrt_lt_sqrt hη.1.le hη.2
    exact ⟨trivial, by linarith, hsqrt_lt⟩
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ (z.1 / (2 * Real.pi), √z.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := fun z hz ↦
    ((contDiffAt_fst.div_const (2 * Real.pi)).prodMk
      ((Real.contDiffAt_sqrt hz.2.1.ne').comp z contDiffAt_snd)).contDiffWithinAt
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := by
    have h1 := (contDiffOn_const (c := 2 * Real.pi)).mul (hXL_cd.comp hsqrt_cd hmaps_act)
    have h2 := (hYL_cd.comp hsqrt_cd hmaps_act).pow 2
    exact h1.prodMk h2
  have hs_ξ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ s_of_ξ z.1)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) :=
    (hs_cd.comp (contDiff_fst.div_const (2 * Real.pi))).contDiffOn
  have hs'_cd : ContDiffOn ℝ (⊤ : ℕ∞) s'_of_ξη ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := by
    have h1 := hs_ξ_cd.add (hh_cd.comp (hs_ξ_cd.prodMk (hθ_inv_cd.comp hsqrt_cd hmaps_act))
      fun z hz ↦ hmaps_θ (hmaps_act hz))
    exact h1
  have hopen_act : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := isOpen_univ.prod isOpen_Ioo
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_act ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2)) := by
    intro z hz
    have hsqrt_pos : 0 < √z.2 := Real.sqrt_pos.mpr hz.2.1
    have hsqrt_lt : √z.2 < y₀ := by
      rw [← Real.sqrt_sq hy₀_pos.le]; exact Real.sqrt_lt_sqrt hz.2.1.le hz.2.2
    have hθ_in : θ_of_ξη z ∈ Set.Ioo 0 θ₀ :=
      ⟨(hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).1,
       (hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).2.1⟩
    have hne : γ (s'_of_ξη z) - γ (s_of_ξ z.1) ≠ 0 :=
      sub_ne_zero.mpr (hpair (s_of_ξ z.1) (θ_of_ξη z) hθ_in).2.2.2.2.2.2.1.symm
    have hdiff_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ γ (s'_of_ξη w) - γ (s_of_ξ w.1)) z :=
      (hγ.contDiff_curve.contDiffAt.comp z (hs'_cd.contDiffAt (hopen_act.mem_nhds hz))).sub
        (hγ.contDiff_curve.contDiffAt.comp z (hs_ξ_cd.contDiffAt (hopen_act.mem_nhds hz)))
    have h := (contDiffAt_const (c := 16 * Real.pi / C_γ ^ 3)).mul ((hdiff_cd.norm ℝ hne).neg.add
      ((hs'_cd.contDiffAt (hopen_act.mem_nhds hz)).sub
        (hs_ξ_cd.contDiffAt (hopen_act.mem_nhds hz))))
    exact h.contDiffWithinAt
  have hS_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 (y₀ ^ 2), ∀ dz : ℝ × ℝ,
      fderiv ℝ S_act z dz = (T_act z).2 * fderiv ℝ (Prod.fst ∘ T_act) z dz - z.2 * dz.1 := by
    intro z hz dz
    have hsqrt_pos : 0 < √z.2 := Real.sqrt_pos.mpr hz.2.1
    have hsqrt_lt : √z.2 < y₀ := by
      rw [← Real.sqrt_sq hy₀_pos.le]; exact Real.sqrt_lt_sqrt hz.2.1.le hz.2.2
    have hθ_in : θ_of_ξη z ∈ Set.Ioo 0 θ₀ :=
      ⟨(hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).1,
       (hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).2.1⟩
    set s := s_of_ξ z.1
    set θ := θ_of_ξη z
    set s' := s'_of_ξη z
    set θ' := θ'fun (s, θ)
    have hcol_pair : _root_.Dynamics.IsBilliardCollisionPair γ s θ s' θ' :=
      (hpair s θ hθ_in).2.2.2.2
    have hs_fd := ((hs_ξ_cd.contDiffAt (hopen_act.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have hs'_fd := ((hs'_cd.contDiffAt (hopen_act.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have hchord_fderiv : HasFDerivAt
        (fun w : ℝ × ℝ ↦ _root_.Dynamics.billiardChordGen γ (s_of_ξ w.1) (s'_of_ξη w))
        (Real.cos θ • fderiv ℝ (fun w : ℝ × ℝ ↦ s_of_ξ w.1) z -
          Real.cos θ' • fderiv ℝ s'_of_ξη z) z := by
      simpa [Function.comp_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.fst_comp_prod, ContinuousLinearMap.snd_comp_prod] using
        (hasFDerivAt_billiardChordGen_pair hγ hcol_pair).comp z (hs_fd.prodMk hs'_fd)
    have hS_fd : HasFDerivAt S_act
        ((16 * Real.pi / C_γ ^ 3) •
          ((1 - Real.cos θ') • fderiv ℝ s'_of_ξη z -
            (1 - Real.cos θ) • fderiv ℝ (fun w : ℝ × ℝ ↦ s_of_ξ w.1) z)) z := by
      refine ((hchord_fderiv.add (hs'_fd.sub hs_fd)).const_smul
        (16 * Real.pi / C_γ ^ 3)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
      ring
    rw [hS_fd.fderiv]
    have h1mcos_θ : 1 - Real.cos θ =
        (C_γ ^ 2 / 8) * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) * z.2 := by
      have hsin_val : Real.sin (θ / 2) = α_κ (z.1 / (2 * Real.pi)) * √z.2 := by
        have hlt := harg_lt (z.1 / (2 * Real.pi)) √z.2
          (by rw [abs_of_pos hsqrt_pos]; exact hsqrt_lt)
        have hlt1 : |α_κ (z.1 / (2 * Real.pi)) * √z.2| < 1 :=
          lt_of_lt_of_le hlt (by linarith [min_le_right (Real.sin (θ₀ / 2)) (1 / 2 : ℝ)])
        have hhalf : θ / 2 = Real.arcsin (α_κ (z.1 / (2 * Real.pi)) * √z.2) := by
          dsimp only [θ, θ_of_ξη, θ_inv]; ring
        rw [hhalf, Real.sin_arcsin (by linarith [(abs_lt.mp hlt1).1])
          (by linarith [(abs_lt.mp hlt1).2])]
      have hdouble : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h1
        linear_combination -h1 - 2 * Real.sin_sq_add_cos_sq (θ / 2)
      rw [hdouble, hsin_val]
      dsimp only [α_κ]
      rw [mul_pow, mul_pow, Real.sq_sqrt hz.2.1.le,
        ← Real.rpow_natCast ((_root_.Dynamics.signedCurvature2D γ s) ^ ((1 : ℝ) / 3)) 2,
        ← Real.rpow_mul (hγ.signedCurvature2D_pos s).le]
      norm_num; ring
    have h1mcos_θ' : 1 - Real.cos θ' =
        (C_γ ^ 2 / 8) * (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) * (T_act z).2 := by
      have hdouble : 1 - Real.cos θ' = 2 * Real.sin (θ' / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ' / 2)
        have h2 : 2 * (θ' / 2) = θ' := by ring
        rw [h2] at h1
        linear_combination -h1 - 2 * Real.sin_sq_add_cos_sq (θ' / 2)
      have hY_def : (T_act z).2 = (4 * C_γ⁻¹ *
          (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3) *
          Real.sin (θ' / 2)) ^ 2 := rfl
      rw [hdouble, hY_def]
      have hκ'_pos := hγ.signedCurvature2D_pos s'
      have hrpow : (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) *
          ((_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast ((_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3)) 2,
          ← Real.rpow_mul hκ'_pos.le, ← Real.rpow_add hκ'_pos]; norm_num
      calc 2 * Real.sin (θ' / 2) ^ 2
          = 2 * (C_γ ^ 2 * (C_γ⁻¹) ^ 2) *
            ((_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) *
              ((_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3)) ^ 2) *
            Real.sin (θ' / 2) ^ 2 := by
              rw [← mul_pow, mul_inv_cancel₀ hC_pos.ne', one_pow, hrpow]; ring
        _ = C_γ ^ 2 / 8 * (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) *
            (4 * C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3) *
              Real.sin (θ' / 2)) ^ 2 := by ring
    have hds_val : fderiv ℝ (fun w : ℝ × ℝ ↦ s_of_ξ w.1) z dz =
        (C_γ / (2 * Real.pi)) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(2 : ℝ) / 3) *
          dz.1 := by
      have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ s_of_ξ w.1)
          ((deriv s_inv (z.1 / (2 * Real.pi)) / (2 * Real.pi)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
        have hs1 := (((hs_cd.differentiable (by simp)
          (z.1 / (2 * Real.pi))).hasDerivAt).comp z.1
          ((hasDerivAt_id z.1).div_const (2 * Real.pi))).comp_hasFDerivAt z
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
        refine hs1.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        rintro ⟨u₁, u₂⟩
        simp [div_eq_mul_inv]
      rw [h1.fderiv, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, hs_deriv]
      dsimp only [s, s_of_ξ]; ring
    have hds'_val : fderiv ℝ (Prod.fst ∘ T_act) z dz =
        (2 * Real.pi * C_γ⁻¹) * (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) *
          fderiv ℝ s'_of_ξη z dz := by
      have hcomp := ((hasDerivAt_lazutkinArcCoord hγ s').const_mul (2 * Real.pi)).comp_hasFDerivAt
        z hs'_fd
      have heq : Prod.fst ∘ T_act =
          (fun y ↦ 2 * Real.pi * _root_.Dynamics.lazutkinArcCoord γ L y) ∘ s'_of_ξη := rfl
      rw [heq, hcomp.fderiv]
      simp only [smul_apply, smul_eq_mul]; ring
    have hrpow_s : (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
        (_root_.Dynamics.signedCurvature2D γ s) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (hγ.signedCurvature2D_pos s)]; norm_num
    simp only [smul_apply, sub_apply, smul_eq_mul, h1mcos_θ, h1mcos_θ', hds_val, hds'_val]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hC3 : C_γ ^ 3 ≠ 0 := pow_ne_zero 3 hC_pos.ne'
    have hterm1 : (16 * Real.pi / C_γ ^ 3) *
        (C_γ ^ 2 / 8 * (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) *
          (T_act z).2 * fderiv ℝ s'_of_ξη z dz) =
        (T_act z).2 * (2 * Real.pi * C_γ⁻¹ *
          (_root_.Dynamics.signedCurvature2D γ s') ^ ((2 : ℝ) / 3) * fderiv ℝ s'_of_ξη z dz) := by
      field_simp [hC_pos.ne', hC3]; ring
    have hterm2 : (16 * Real.pi / C_γ ^ 3) *
        (C_γ ^ 2 / 8 * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) * z.2 *
          (C_γ / (2 * Real.pi) * (_root_.Dynamics.signedCurvature2D γ s) ^ (-(2 : ℝ) / 3) *
            dz.1)) =
        z.2 * dz.1 := by
      calc (16 * Real.pi / C_γ ^ 3) *
            (C_γ ^ 2 / 8 * (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) * z.2 *
              (C_γ / (2 * Real.pi) *
                (_root_.Dynamics.signedCurvature2D γ s) ^ (-(2 : ℝ) / 3) * dz.1))
          = ((16 * Real.pi / C_γ ^ 3) * (C_γ ^ 2 / 8) * (C_γ / (2 * Real.pi))) *
            ((_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) *
              (_root_.Dynamics.signedCurvature2D γ s) ^ (-(2 : ℝ) / 3)) * (z.2 * dz.1) := by ring
        _ = 1 * 1 * (z.2 * dz.1) := by
              rw [hrpow_s]; congr 2; field_simp [hpi_ne, hC_pos.ne', hC3]; ring
        _ = z.2 * dz.1 := by ring
    linear_combination hterm1 - hterm2
  refine ⟨s_inv, y₀, C_θ, θ_inv, R_X, R_Y, T_act, S_act,
    hy₀_pos, hC_θ_pos, hs_cd, hs_strict, hs_per, hs_left, hs_right,
    hθ_inv_cd, hθ_inv_per,
    fun x y hy ↦ ⟨(hθ_inv_pos_bound x y hy).1,
      lt_trans (hθ_inv_pos_bound x y hy).2.1 (lt_trans hθ₀_lt (by linarith [Real.pi_pos])),
      (hθ_inv_pos_bound x y hy).2.2⟩,
    hRX_cd, hRY_cd, hR_per, hT_cd, hS_cd, ?_, ?_, hS_exact, ?_⟩
  · intro ξ η hη
    have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη.1
    have hsqrt_lt : √η < y₀ := by
      rw [← Real.sqrt_sq hy₀_pos.le]; exact Real.sqrt_lt_sqrt hη.1.le hη.2
    have habs : |√η| < y₀ := by rwa [abs_of_pos hsqrt_pos]
    have h1 := hRX_eq (ξ / (2 * Real.pi)) √η habs
    have h2 := hRY_eq (ξ / (2 * Real.pi)) √η habs
    have hX : X_L (ξ / (2 * Real.pi), √η) =
        ξ / (2 * Real.pi) + √η + η * R_X (ξ / (2 * Real.pi), √η) := by
      rw [Real.sq_sqrt hη.1.le] at h1; linarith
    have hY : Y_L (ξ / (2 * Real.pi), √η) = √η + η * √η * R_Y (ξ / (2 * Real.pi), √η) := by
      have hpow : (√η) ^ 3 = η * √η := by rw [pow_succ, Real.sq_sqrt hη.1.le]
      rw [hpow] at h2; linarith
    ext
    · dsimp only [T_act]; rw [hX]; field_simp [Real.pi_pos.ne']
    · dsimp only [T_act]; rw [hY]
  · intro ξ η _
    have hdiv : (ξ + 2 * Real.pi) / (2 * Real.pi) = ξ / (2 * Real.pi) + 1 := by
      field_simp [Real.pi_pos.ne']
    have hs_shift : s_of_ξ (ξ + 2 * Real.pi) = s_of_ξ ξ + L := by
      dsimp only [s_of_ξ]; rw [hdiv, hs_per]
    have hθ_shift : θ_of_ξη (ξ + 2 * Real.pi, η) = θ_of_ξη (ξ, η) := by
      dsimp only [θ_of_ξη]; rw [hdiv, hθ_inv_per]
    have hs'_shift : s'_of_ξη (ξ + 2 * Real.pi, η) = s'_of_ξη (ξ, η) + L := by
      dsimp only [s'_of_ξη]; rw [hs_shift, hθ_shift, hh_per]; ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [T_act]
      have h1 : X_L (ξ / (2 * Real.pi) + 1, √η) - (ξ / (2 * Real.pi) + 1 + √η) =
          X_L (ξ / (2 * Real.pi), √η) - (ξ / (2 * Real.pi) + √η) :=
        hXL_per (ξ / (2 * Real.pi)) √η
      rw [hdiv]; linear_combination 2 * Real.pi * h1
    · dsimp only [T_act]
      have h2 : Y_L (ξ / (2 * Real.pi) + 1, √η) - √η = Y_L (ξ / (2 * Real.pi), √η) - √η :=
        hYL_per (ξ / (2 * Real.pi)) √η
      rw [hdiv]
      have : Y_L (ξ / (2 * Real.pi) + 1, √η) = Y_L (ξ / (2 * Real.pi), √η) := by linarith
      rw [this]
    · dsimp only [S_act]
      rw [hs_shift, hs'_shift, _root_.Dynamics.billiardChordGen_add_period hγ.periodic]; ring
  · intro ξ η hη
    have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη.1
    have hsqrt_lt : √η < y₀ := by
      rw [← Real.sqrt_sq hy₀_pos.le]; exact Real.sqrt_lt_sqrt hη.1.le hη.2
    have habs : |√η| < y₀ := by rwa [abs_of_pos hsqrt_pos]
    have hθ_in : θ_of_ξη (ξ, η) ∈ Set.Ioo 0 θ₀ :=
      ⟨(hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).1,
       (hθ_inv_pos_bound _ _ ⟨hsqrt_pos, hsqrt_lt⟩).2.1⟩
    have hcol := hpair (s_of_ξ ξ) (θ_of_ξη (ξ, η)) hθ_in
    have hY_pos : 0 < Y_L (ξ / (2 * Real.pi), √η) := by
      dsimp only [Y_L, _root_.Dynamics.lazutkinHeight_apply]
      have hsin_pos : 0 < Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hcol.2.2.1) (by linarith [hcol.2.2.2.1])
      exact mul_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hC_pos))
        (Real.rpow_pos_of_pos (hγ.signedCurvature2D_pos _) _)) hsin_pos
    have hY_eq : Y_L (ξ / (2 * Real.pi), √η) = √η + η * √η * R_Y (ξ / (2 * Real.pi), √η) := by
      have h2 := hRY_eq (ξ / (2 * Real.pi)) √η habs
      have hpow : (√η) ^ 3 = η * √η := by rw [pow_succ, Real.sq_sqrt hη.1.le]
      rw [hpow] at h2; linarith
    refine ⟨by rwa [← hY_eq], ?_⟩
    have hs'_eq : s_inv ((T_act (ξ, η)).1 / (2 * Real.pi)) =
        s_of_ξ ξ + hfun (s_of_ξ ξ, θ_of_ξη (ξ, η)) := by
      dsimp only [T_act, X_L, s_of_ξ, θ_of_ξη]
      rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', hs_left]
    have hθ'_eq : θ_inv ((T_act (ξ, η)).1 / (2 * Real.pi)) √((T_act (ξ, η)).2) =
        θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) := by
      dsimp only [T_act]
      rw [Real.sqrt_sq hY_pos.le]
      dsimp only [θ_inv, α_κ, Y_L, _root_.Dynamics.lazutkinHeight_apply]
      rw [hs'_eq]
      set s' := s_of_ξ ξ + hfun (s_of_ξ ξ, θ_of_ξη (ξ, η))
      have hκ'_pos := hγ.signedCurvature2D_pos s'
      have hrpow : (_root_.Dynamics.signedCurvature2D γ s') ^ ((1 : ℝ) / 3) *
          (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hκ'_pos]; norm_num
      have harg_eq : C_γ / 4 * (_root_.Dynamics.signedCurvature2D γ s') ^ ((1 : ℝ) / 3) *
          (4 * C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3) *
            Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2)) =
          Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2) := by
        calc C_γ / 4 * (_root_.Dynamics.signedCurvature2D γ s') ^ ((1 : ℝ) / 3) *
              (4 * C_γ⁻¹ * (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3) *
                Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2))
            = (C_γ * C_γ⁻¹) * ((_root_.Dynamics.signedCurvature2D γ s') ^ ((1 : ℝ) / 3) *
                (_root_.Dynamics.signedCurvature2D γ s') ^ (-(1 : ℝ) / 3)) *
              Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2) := by ring
          _ = 1 * 1 * Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2) := by
                rw [mul_inv_cancel₀ hC_pos.ne', hrpow]
          _ = Real.sin (θ'fun (s_of_ξ ξ, θ_of_ξη (ξ, η)) / 2) := by ring
      rw [harg_eq, Real.arcsin_sin (by linarith [hcol.2.2.1, Real.pi_pos])
        (by linarith [hcol.2.2.2.1, Real.pi_pos])]
      ring
    rw [hs'_eq, hθ'_eq]
    exact hcol.2.2.2.2

end PaperLib.Dynamics.Billiard

end
