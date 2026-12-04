module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# 1D Focusing Nonlinear Schrödinger ODE Theory: Solitons, Energy, Compactness, Maximum Principle

This module develops the one-dimensional focusing nonlinear Schrödinger (NLS) ordinary differential
equation theory for `-u'' + λ u = ρ u ^ (p - 1)` with `p > 2`, `ρ > 0`, and `λ ≥ 0` on compact
intervals, half-lines, and `ℝ`:

1. **Hamiltonian energy first integral**: `ODE.nlsEnergy` and constancy on compact intervals,
   half-lines, and `ℝ` (`ODE.nlsEnergy_const_on_Icc`, `ODE.nlsEnergy_const_on_Ici`,
   `ODE.nlsEnergy_const_univ`).
2. **Non-existence of positive solutions for `λ = 0`**: `ODE.not_exists_pos_sol_zero_lambda_Ici`
   and `ODE.not_exists_pos_sol_zero_lambda_univ`.
3. **Explicit soliton and uniqueness**: `ODE.nlsSoliton`, its regularity, ODE, zero energy,
   exponential decay, `L^q`/`H^1` membership, uniqueness on `ℝ`
   (`ODE.eq_nlsSoliton_of_ode_of_tendsto_zero`), and zero-energy half-line classification
   (`ODE.eq_nlsSoliton_shift_of_energy_zero_Ici`).
4. **1D elliptic `C^2_loc` compactness, comparison principle, and strong maximum principle**:
   `ODE.exists_subseq_c2_tendsto_Ici`, `ODE.exists_subseq_c2_tendsto_univ`,
   `ODE.nonpos_of_second_deriv_ge_mul_on_Icc`, `ODE.nonpos_of_second_deriv_ge_mul_on_Ici`,
   `ODE.eq_zero_or_pos_of_nls_ode_Icc`, and `ODE.eq_zero_or_pos_of_nls_ode_Ici`.

The Esposito–Petralla stability-outside-compact decay theorem
`ODE.tendsto_zero_and_memLp_of_stable_outside` lives in `PaperLib.Analysis.ODE.SublinearNLSLine`.

## Main declarations

- `ODE.nlsEnergy`, `ODE.nlsEnergy_def`, `ODE.nlsEnergy_const_on_Icc`,
  `ODE.nlsEnergy_const_on_Ici`, `ODE.nlsEnergy_const_univ`
- `ODE.not_exists_pos_sol_zero_lambda_Ici`, `ODE.not_exists_pos_sol_zero_lambda_univ`
- `ODE.nlsSoliton`, `ODE.nlsSoliton_def`, `ODE.nlsSoliton_pos`, `ODE.nlsSoliton_even`,
  `ODE.nlsSoliton_zero`, `ODE.nlsSoliton_le_zero`, `ODE.strictAntiOn_nlsSoliton_Ici`,
  `ODE.contDiff_nlsSoliton`, `ODE.nlsSoliton_ode`, `ODE.nlsSoliton_energy_zero`,
  `ODE.nlsSoliton_le_exp_decay`, `ODE.tendsto_nlsSoliton_atTop`, `ODE.tendsto_nlsSoliton_atBot`,
  `ODE.integrable_nlsSoliton_rpow`, `ODE.memLp_nlsSoliton_two`, `ODE.memLp_deriv_nlsSoliton_two`,
  `ODE.eq_nlsSoliton_of_ode_of_tendsto_zero`, `ODE.eq_nlsSoliton_shift_of_energy_zero_Ici`
- `ODE.exists_subseq_c2_tendsto_Ici`, `ODE.exists_subseq_c2_tendsto_univ`,
  `ODE.nonpos_of_second_deriv_ge_mul_on_Icc`, `ODE.nonpos_of_second_deriv_ge_mul_on_Ici`,
  `ODE.eq_zero_or_pos_of_nls_ode_Icc`, `ODE.eq_zero_or_pos_of_nls_ode_Ici`
- `ODE.exists_nlsSoliton_witness`

## Source correspondence

- Chang--Jeanjean--Soave, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 711--740, Section
  4 (`\label{sec:blow-up}`,
  `\label{lem:dec_fmi}`, `\label{thm:blow-up-1}`, `\label{thm:blow-up-2}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace ODE

section Helpers

private lemma rpow_sub_one_eq_mul {y p : ℝ} (hy : 0 < y) :
    y ^ (p - 1) = y * y ^ (p - 2) := by
  have h : p - 1 = 1 + (p - 2) := by ring
  conv_lhs => rw [h]
  rw [Real.rpow_add hy, Real.rpow_one]

private lemma rpow_eq_sq_mul {y p : ℝ} (hy : 0 < y) :
    y ^ p = y ^ 2 * y ^ (p - 2) := by
  have h : p = 2 + (p - 2) := by ring
  conv_lhs => rw [h]
  rw [Real.rpow_add hy, Real.rpow_two]

private lemma eq_rpow_inv_of_rpow_eq {y c p : ℝ} (hy : 0 ≤ y) (hp : p ≠ 0) (h : y ^ p = c) :
    y = c ^ (1 / p) := by
  rw [← h, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

private lemma hasDerivAt_deriv_of_contDiffOn_mem_interior {u : ℝ → ℝ} {s : Set ℝ}
    (hc2 : ContDiffOn ℝ 2 u s) {x : ℝ} (hx : x ∈ interior s) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x := by
  have hcs : ContDiffAt ℝ 2 u x := hc2.contDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have hd2 : DifferentiableAt ℝ (deriv u) x :=
    ((hc2.mono interior_subset).deriv_of_isOpen isOpen_interior (by norm_num)
      |>.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
  exact ⟨(hcs.differentiableAt (by norm_num)).hasDerivAt, hd2.hasDerivAt⟩

private lemma linear_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Ioo a b, c ≤ f' x) :
    f a + c * (b - a) ≤ f b := by
  have hderiv : ∀ x ∈ interior (Icc a b), c ≤ deriv f x := fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hf x (Ioo_subset_Icc_self hx)).deriv]; exact hc x hx
  linarith [(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun x hx ↦
      (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    hderiv a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab]

private lemma linear_upper_of_deriv_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Ioo a b, f' x ≤ c) :
    f b ≤ f a + c * (b - a) := by
  have h := linear_lower_of_deriv_ge (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) (c := -c) hab
    (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ neg_le_neg (hc x hx))
  linarith

private lemma exists_gt_of_deriv_ge {f f' : ℝ → ℝ} {T δ : ℝ} (hδ : 0 < δ) (B : ℝ)
    (hf : ∀ x ≥ T, HasDerivAt f (f' x) x) (hc : ∀ x ≥ T, δ ≤ f' x) :
    ∃ x ≥ T, B < f x := by
  let x : ℝ := max T (T + (B + 1 - f T) / δ)
  have hxT : T ≤ x := le_max_left _ _
  have hge : T + (B + 1 - f T) / δ ≤ x := le_max_right _ _
  have hlow := linear_lower_of_deriv_ge hxT (fun y hy ↦ hf y hy.1) (fun y hy ↦ hc y hy.1.le)
  have hmul : B + 1 - f T ≤ δ * (x - T) := by
    calc B + 1 - f T = δ * ((B + 1 - f T) / δ) := by field_simp [hδ.ne']
      _ ≤ δ * (x - T) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  exact ⟨x, hxT, by linarith⟩

private lemma exists_lt_of_deriv_le {f f' : ℝ → ℝ} {T δ : ℝ} (hδ : 0 < δ) (B : ℝ)
    (hf : ∀ x ≥ T, HasDerivAt f (f' x) x) (hc : ∀ x ≥ T, f' x ≤ -δ) :
    ∃ x ≥ T, f x < B := by
  obtain ⟨x, hx, hlt⟩ := exists_gt_of_deriv_ge (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) hδ (-B)
    (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ by linarith [hc t ht])
  exact ⟨x, hx, by linarith⟩

private lemma tendsto_of_monotoneOn_Ici_bddAbove {u : ℝ → ℝ} {T M : ℝ}
    (hm : MonotoneOn u (Ici T)) (hbd : ∀ x ≥ T, u x ≤ M) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ u T ≤ L ∧ L ≤ M := by
  have hm' : Monotone fun x ↦ u (max x T) :=
    fun x y hxy ↦ hm (le_max_right _ _) (le_max_right _ _) (max_le_max hxy le_rfl)
  have hbdd : BddAbove (range fun x ↦ u (max x T)) :=
    ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hbd (max x T) (le_max_right _ _)⟩
  refine ⟨⨆ x, u (max x T), (tendsto_atTop_ciSup hm' hbdd).congr'
    (eventually_ge_atTop T |>.mono fun x hx ↦ by simp [max_eq_left hx]),
    (le_ciSup hbdd T).trans_eq' (by simp), ciSup_le fun x ↦ hbd (max x T) (le_max_right _ _)⟩

private lemma tendsto_of_antitoneOn_Ici_bddBelow {u : ℝ → ℝ} {T m : ℝ}
    (ha : AntitoneOn u (Ici T)) (hbd : ∀ x ≥ T, m ≤ u x) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ m ≤ L ∧ L ≤ u T := by
  obtain ⟨L, ht, h1, h2⟩ := tendsto_of_monotoneOn_Ici_bddAbove (u := fun x ↦ -u x) (T := T)
    (M := -m) (fun x hx y hy hxy ↦ neg_le_neg (ha hx hy hxy)) (fun x hx ↦ neg_le_neg (hbd x hx))
  exact ⟨-L, by simpa using ht.neg, by linarith, by linarith⟩

end Helpers

/-! ### 1. Hamiltonian Energy First Integral -/

section Energy

/-- Hamiltonian energy functional `v^2 - λ y^2 + (2 ρ / p) y^p` for the focusing 1D NLS ODE
`-u'' + λ u = ρ u^(p - 1)`. -/
noncomputable def nlsEnergy (lam rho p y v : ℝ) : ℝ :=
  v ^ 2 - lam * y ^ 2 + (2 * rho / p) * y ^ p

/-- Definitional unfolding of `ODE.nlsEnergy`. -/
theorem nlsEnergy_def (lam rho p y v : ℝ) :
    nlsEnergy lam rho p y v = v ^ 2 - lam * y ^ 2 + (2 * rho / p) * y ^ p := rfl

/-- `ODE.nlsEnergy` is invariant under negating the velocity `v`. -/
@[simp]
theorem nlsEnergy_neg_vel (lam rho p y v : ℝ) :
    nlsEnergy lam rho p y (-v) = nlsEnergy lam rho p y v := by simp [nlsEnergy]

/-- `ODE.nlsEnergy` evaluated at zero velocity `v = 0`. -/
@[simp]
theorem nlsEnergy_zero_vel (lam rho p y : ℝ) :
    nlsEnergy lam rho p y 0 = -lam * y ^ 2 + (2 * rho / p) * y ^ p := by simp [nlsEnergy]

/-- `ODE.nlsEnergy` evaluated at position `y = 0` when `p ≠ 0`. -/
@[simp]
theorem nlsEnergy_zero_pos (lam rho p v : ℝ) (hp : p ≠ 0) :
    nlsEnergy lam rho p 0 v = v ^ 2 := by simp [nlsEnergy, Real.zero_rpow hp]

private lemma hasDerivWithinAt_nlsEnergy {lam rho p : ℝ} (hp : p ≠ 0) {u u' : ℝ → ℝ}
    {s : Set ℝ} {x : ℝ} (hu_pos : 0 < u x) (hd1 : HasDerivWithinAt u (u' x) s x)
    (hd2 : HasDerivWithinAt u' (lam * u x - rho * (u x) ^ (p - 1)) s x) :
    HasDerivWithinAt (fun t ↦ nlsEnergy lam rho p (u t) (u' t)) 0 s x := by
  have h1 : HasDerivWithinAt (fun t ↦ u' t ^ 2)
      (2 * u' x * (lam * u x - rho * (u x) ^ (p - 1))) s x := by
    convert (hd2.pow 2).congr_deriv ?_ using 1; ring
  have h2 : HasDerivWithinAt (fun t ↦ lam * u t ^ 2) (2 * lam * u x * u' x) s x := by
    convert ((hd1.pow 2).const_mul lam).congr_deriv ?_ using 1; ring
  have h3 : HasDerivWithinAt (fun t ↦ (2 * rho / p) * u t ^ p)
      (2 * rho * (u x) ^ (p - 1) * u' x) s x := by
    refine ((hd1.rpow_const (p := p) (Or.inl hu_pos.ne')).const_mul (2 * rho / p)).congr_deriv ?_
    field_simp [hp]
  simp only [nlsEnergy_def]; convert (h1.sub h2).add h3 using 1; ring

private lemma nlsEnergy_const_on_convex {lam rho p : ℝ} (hp : 2 < p) {I : Set ℝ}
    (hI : Convex ℝ I) {u u' : ℝ → ℝ} (hcont : ContinuousOn u' I)
    (hpos : ∀ x ∈ I, 0 < u x) (hd1 : ∀ x ∈ I, HasDerivWithinAt u (u' x) I x)
    (hd2 : ∀ x ∈ interior I, HasDerivAt u' (lam * u x - rho * (u x) ^ (p - 1)) x) :
    ∀ x ∈ I, ∀ y ∈ I, nlsEnergy lam rho p (u x) (u' x) = nlsEnergy lam rho p (u y) (u' y) := by
  let E : ℝ → ℝ := fun t ↦ nlsEnergy lam rho p (u t) (u' t)
  have hu_cont : ContinuousOn u I := fun x hx ↦ (hd1 x hx).continuousWithinAt
  have hE_cont : ContinuousOn E I :=
    ((hcont.pow 2).sub (continuousOn_const.mul (hu_cont.pow 2))).add
      (continuousOn_const.mul (hu_cont.rpow_const fun x hx ↦ Or.inl (hpos x hx).ne'))
  have hE_d : ∀ x ∈ interior I, HasDerivAt E 0 x := fun x hx ↦ by
    have hxI : x ∈ I := interior_subset hx
    have hd1x : HasDerivAt u (u' x) x := (hd1 x hxI).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
    simpa only [hasDerivWithinAt_univ] using hasDerivWithinAt_nlsEnergy (s := univ) (by linarith)
      (hpos x hxI) hd1x.hasDerivWithinAt (hd2 x hx).hasDerivWithinAt
  have hmono := monotoneOn_of_deriv_nonneg hI hE_cont
    (fun x hx ↦ (hE_d x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ (hE_d x hx).deriv.ge
  have hanti := antitoneOn_of_deriv_nonpos hI hE_cont
    (fun x hx ↦ (hE_d x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ (hE_d x hx).deriv.le
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact (le_antisymm (hmono hy hx hyx) (hanti hy hx hyx)).symm

/-- **Hamiltonian energy first integral on a compact interval `[a, b]`**. -/
theorem nlsEnergy_const_on_Icc {lam rho p a b : ℝ} {u : ℝ → ℝ} (hp : 2 < p)
    (hc2 : ContDiffOn ℝ 2 u (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < u x)
    (hode : ∀ x ∈ Ioo a b, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      nlsEnergy lam rho p (u x) (derivWithin u (Icc a b) x) =
        nlsEnergy lam rho p (u y) (derivWithin u (Icc a b) y) := by
  rcases lt_or_ge a b with hab | hba
  · refine nlsEnergy_const_on_convex hp (convex_Icc a b)
      (hc2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)) hpos
      (fun x hx ↦ (hc2.differentiableOn (by norm_num) x hx).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hcongr : derivWithin u (Icc a b) =ᶠ[𝓝 x] deriv u :=
      eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    exact ((hasDerivAt_deriv_of_contDiffOn_mem_interior hc2
      (by rwa [interior_Icc])).2.congr_of_eventuallyEq hcongr).congr_deriv (by linarith [hode x hx])
  · exact fun x hx y hy ↦ by rw [subsingleton_Icc_of_ge hba hx hy]

/-- **Hamiltonian energy first integral on an open interval `(a, b)`**. -/
theorem nlsEnergy_const_on_Ioo {lam rho p a b : ℝ} {u : ℝ → ℝ} (hp : 2 < p)
    (hc2 : ContDiffOn ℝ 2 u (Ioo a b)) (hpos : ∀ x ∈ Ioo a b, 0 < u x)
    (hode : ∀ x ∈ Ioo a b, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      nlsEnergy lam rho p (u x) (deriv u x) = nlsEnergy lam rho p (u y) (deriv u y) := by
  refine nlsEnergy_const_on_convex hp (convex_Ioo a b)
    (hc2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)) hpos
    (fun x hx ↦ ((hc2.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt.hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  exact (hasDerivAt_deriv_of_contDiffOn_mem_interior hc2
    (by rwa [interior_Ioo])).2.congr_deriv (by linarith [hode x hx])

/-- **Hamiltonian energy first integral on a half-line `[a, ∞)`**. -/
theorem nlsEnergy_const_on_Ici {lam rho p a : ℝ} {u : ℝ → ℝ} (hp : 2 < p)
    (hc2 : ContDiffOn ℝ 2 u (Ici a)) (hpos : ∀ x ∈ Ici a, 0 < u x)
    (hode : ∀ x ∈ Ioi a, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    ∀ x ∈ Ici a, ∀ y ∈ Ici a,
      nlsEnergy lam rho p (u x) (derivWithin u (Ici a) x) =
        nlsEnergy lam rho p (u y) (derivWithin u (Ici a) y) := by
  refine nlsEnergy_const_on_convex hp (convex_Ici a)
    (hc2.continuousOn_derivWithin (uniqueDiffOn_Ici a) (by norm_num)) hpos
    (fun x hx ↦ (hc2.differentiableOn (by norm_num) x hx).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hcongr : derivWithin u (Ici a) =ᶠ[𝓝 x] deriv u :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
  exact ((hasDerivAt_deriv_of_contDiffOn_mem_interior hc2
    (by rwa [interior_Ici])).2.congr_of_eventuallyEq hcongr).congr_deriv (by linarith [hode x hx])

/-- **Hamiltonian energy first integral on `ℝ`**. -/
theorem nlsEnergy_const_univ {lam rho p : ℝ} {u : ℝ → ℝ} (hp : 2 < p)
    (hc2 : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)
    (hode : ∀ x, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    ∀ x y, nlsEnergy lam rho p (u x) (deriv u x) = nlsEnergy lam rho p (u y) (deriv u y) := by
  intro x y
  simpa only [derivWithin_univ] using nlsEnergy_const_on_convex hp convex_univ
    (hc2.contDiffOn.continuousOn_deriv_of_isOpen isOpen_univ (by norm_num)) (fun z _ ↦ hpos z)
    (fun z _ ↦ (hc2.differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ (hasDerivAt_deriv_of_contDiffOn_mem_interior hc2.contDiffOn
      (by rw [interior_univ]; exact mem_univ z)).2.congr_deriv (by linarith [hode z]))
    x (mem_univ x) y (mem_univ y)

end Energy

/-! ### 2. Non-Existence of Positive Solutions when `λ = 0` -/

section ZeroLambda

private lemma not_exists_pos_sol_zero_lambda_Ioi {p rho : ℝ} (hp : 2 < p) (hrho : 0 < rho)
    {u u' : ℝ → ℝ} (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < u x)
    (hd1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x)
    (hd2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u' (-rho * (u x) ^ (p - 1)) x) :
    False := by
  have hanti_u' : StrictAntiOn u' (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ioi] at hx; rw [(hd2 x hx).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hrho) (Real.rpow_pos_of_pos (hpos x hx) _)
  have hnonneg_u' : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ u' x := fun x₀ hx₀ ↦ by
    have hx₀_pos : 0 < x₀ := mem_Ioi.mp hx₀
    by_contra hx₀_neg; rw [not_le] at hx₀_neg
    obtain ⟨x₁, hx₁, hlt⟩ := exists_lt_of_deriv_le (f := u) (f' := u') (T := x₀)
      (neg_pos.mpr hx₀_neg) 0 (fun x hx ↦ hd1 x (hx₀_pos.trans_le hx))
      fun x hx ↦ by simpa only [neg_neg] using hanti_u'.antitoneOn hx₀ (hx₀_pos.trans_le hx) hx
    linarith [hpos x₁ (hx₀_pos.trans_le hx₁)]
  have hmono_u : MonotoneOn u (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun x hx ↦ (hd1 x (zero_lt_one.trans_le (mem_Ici.mp hx))).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd1 x (zero_lt_one.trans (by
      rw [interior_Ici] at hx; exact mem_Ioi.mp hx))).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Ici] at hx; have hgt := mem_Ioi.mp hx
      rw [(hd1 x (zero_lt_one.trans hgt)).deriv]; exact hnonneg_u' x (zero_lt_one.trans hgt)
  let c : ℝ := rho * (u 1) ^ (p - 1)
  have hc_pos : 0 < c := mul_pos hrho (Real.rpow_pos_of_pos (hpos 1 zero_lt_one) _)
  obtain ⟨x₂, hx₂, hlt2⟩ := exists_lt_of_deriv_le (f := u') (f' := fun t ↦ -rho * (u t) ^ (p - 1))
    (T := 1) hc_pos 0 (fun t ht ↦ hd2 t (zero_lt_one.trans_le ht)) fun t ht ↦ by
      have hpow : (u 1) ^ (p - 1) ≤ (u t) ^ (p - 1) :=
        Real.rpow_le_rpow (hpos 1 zero_lt_one).le (hmono_u le_rfl ht ht) (by linarith)
      dsimp only [c]; nlinarith [hrho]
  linarith [hnonneg_u' x₂ (zero_lt_one.trans_le hx₂)]

/-- **Non-existence of positive solutions on `[0, ∞)` when `λ = 0`**. -/
theorem not_exists_pos_sol_zero_lambda_Ici {p rho : ℝ} (hp : 2 < p) (hrho : 0 < rho)
    {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Ici 0)) (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x = rho * (u x) ^ (p - 1)) : False :=
  not_exists_pos_sol_zero_lambda_Ioi hp hrho (fun x hx ↦ hpos x hx.le)
    (fun x hx ↦ (hasDerivAt_deriv_of_contDiffOn_mem_interior hc2 (by rwa [interior_Ici])).1)
    fun x hx ↦ (hasDerivAt_deriv_of_contDiffOn_mem_interior hc2
      (by rwa [interior_Ici])).2.congr_deriv (by linarith [hode x hx])

/-- **Non-existence of positive solutions on `[0, ∞)` when `λ = 0` (`HasDerivAt` form)**. -/
theorem not_exists_pos_sol_zero_lambda_Ici_of_hasDerivAt {p rho : ℝ} (hp : 2 < p) (hrho : 0 < rho)
    {u u' : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt u (u' x) x ∧ HasDerivAt u' (-rho * (u x) ^ (p - 1)) x) : False :=
  not_exists_pos_sol_zero_lambda_Ioi hp hrho (fun x hx ↦ hpos x hx.le)
    (fun x hx ↦ (hderiv x hx.le).1) (fun x hx ↦ (hderiv x hx.le).2)

/-- **Non-existence of positive global solutions on `ℝ` when `λ = 0`**. -/
theorem not_exists_pos_sol_zero_lambda_univ {p rho : ℝ} (hp : 2 < p) (hrho : 0 < rho)
    {u : ℝ → ℝ} (hc2 : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)
    (hode : ∀ x, -deriv (deriv u) x = rho * (u x) ^ (p - 1)) : False :=
  not_exists_pos_sol_zero_lambda_Ici hp hrho hc2.contDiffOn (fun x _ ↦ hpos x) fun x _ ↦ hode x

end ZeroLambda

/-! ### 3. Cauchy Uniqueness, Explicit Soliton `nlsSoliton`, and Uniqueness on `ℝ` and `[0, ∞)` -/

section CauchyUniqueness

private lemma abs_rpow_sub_rpow_le {p M y₁ y₂ : ℝ} (hp : 2 < p)
    (hy₁ : y₁ ∈ Icc 0 M) (hy₂ : y₂ ∈ Icc 0 M) :
    |y₁ ^ (p - 1) - y₂ ^ (p - 1)| ≤ (p - 1) * M ^ (p - 2) * |y₁ - y₂| := by
  have hderiv : ∀ y ∈ Icc (0 : ℝ) M,
      HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * y ^ (p - 2)) y := fun y _ ↦
    (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring])
  have hbound : ∀ y ∈ Icc (0 : ℝ) M, ‖deriv (fun t : ℝ ↦ t ^ (p - 1)) y‖ ≤
      (p - 1) * M ^ (p - 2) := fun y hy ↦ by
    rw [(hderiv y hy).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using (convex_Icc 0 M).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hderiv y hy).differentiableAt) hbound hy₂ hy₁

private lemma eqOn_Icc_of_nls_ode {p lam rho a b x₀ : ℝ} (hp : 2 < p) (hab : a < b)
    {u v : ℝ → ℝ} (hu_nn : ∀ x ∈ Icc a b, 0 ≤ u x) (hv_nn : ∀ x ∈ Icc a b, 0 ≤ v x)
    (hu_c2 : ContDiffOn ℝ 2 u (Icc a b)) (hv_c2 : ContDiffOn ℝ 2 v (Icc a b))
    (hu_ode : ∀ x ∈ Ioo a b, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hv_ode : ∀ x ∈ Ioo a b, -deriv (deriv v) x + lam * v x = rho * (v x) ^ (p - 1))
    (hx₀ : x₀ ∈ Icc a b) (hu0 : u x₀ = v x₀)
    (hdu0 : derivWithin u (Icc a b) x₀ = derivWithin v (Icc a b) x₀) : EqOn u v (Icc a b) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c2.continuousOn
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_c2.continuousOn
  let M : ℝ := max (max Mu Mv) 0 + 1
  have hbd_M : ∀ {w : ℝ → ℝ} {Mw : ℝ}, (∀ x ∈ Icc a b, ‖w x‖ ≤ Mw) →
      Mw ≤ max (max Mu Mv) 0 → ∀ x ∈ Icc a b, w x ≤ M := fun hMw hle x hx ↦ by
    have := (le_abs_self _).trans (hMw x hx); dsimp [M]; linarith
  have hu_M := hbd_M hMu ((le_max_left Mu Mv).trans (le_max_left _ 0))
  have hv_M := hbd_M hMv ((le_max_right Mu Mv).trans (le_max_left _ 0))
  let Kval : ℝ := max 1 (|lam| + |rho| * (p - 1) * M ^ (p - 2))
  let K : NNReal := ⟨Kval, by dsimp [Kval]; positivity⟩
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ z ↦ (z.2, lam * z.1 - rho * z.1 ^ (p - 1))
  have hF_lip : ∀ t, LipschitzOnWith K (F t) (Icc 0 M ×ˢ univ) := fun _ ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨(show dist z₁.2 z₂.2 ≤ dist z₁ z₂ from by
        rw [Prod.dist_eq]; exact le_max_right _ _).trans
      (le_mul_of_one_le_left dist_nonneg (show (1 : ℝ) ≤ Kval from le_max_left _ _)), ?_⟩
    have hpow := abs_rpow_sub_rpow_le hp hz₁.1 hz₂.1
    have h1 : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hK_ge : |lam| + |rho| * (p - 1) * M ^ (p - 2) ≤ K :=
      show |lam| + |rho| * (p - 1) * M ^ (p - 2) ≤ Kval from le_max_right _ _
    have hdiff : (lam * z₁.1 - rho * z₁.1 ^ (p - 1)) - (lam * z₂.1 - rho * z₂.1 ^ (p - 1)) =
        lam * (z₁.1 - z₂.1) - rho * (z₁.1 ^ (p - 1) - z₂.1 ^ (p - 1)) := by ring
    rw [Real.dist_eq, hdiff]
    calc |lam * (z₁.1 - z₂.1) - rho * (z₁.1 ^ (p - 1) - z₂.1 ^ (p - 1))|
        ≤ |lam * (z₁.1 - z₂.1)| + |rho * (z₁.1 ^ (p - 1) - z₂.1 ^ (p - 1))| := abs_sub _ _
      _ = |lam| * |z₁.1 - z₂.1| + |rho| * |z₁.1 ^ (p - 1) - z₂.1 ^ (p - 1)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |lam| * |z₁.1 - z₂.1| + |rho| * ((p - 1) * M ^ (p - 2) * |z₁.1 - z₂.1|) := by gcongr
      _ = (|lam| + |rho| * (p - 1) * M ^ (p - 2)) * |z₁.1 - z₂.1| := by ring
      _ ≤ K * dist z₁ z₂ := by gcongr
  have hsol : ∀ {w : ℝ → ℝ}, ContDiffOn ℝ 2 w (Icc a b) →
      (∀ x ∈ Ioo a b, -deriv (deriv w) x + lam * w x = rho * (w x) ^ (p - 1)) →
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun x ↦ (w x, derivWithin w (Icc a b) x))
        (F t (w t, derivWithin w (Icc a b) t)) (Icc a b) t := by
    intro w hw_c2 hw_ode t ht
    have hcont_rhs : ContinuousOn (fun x ↦ lam * w x - rho * (w x) ^ (p - 1)) (Icc a b) :=
      (continuousOn_const.mul hw_c2.continuousOn).sub
        (continuousOn_const.mul (hw_c2.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    have hd_Ioo : ∀ x ∈ Ioo a b,
        HasDerivAt (derivWithin w (Icc a b)) (lam * w x - rho * (w x) ^ (p - 1)) x := fun x hx ↦ by
      have hcongr : derivWithin w (Icc a b) =ᶠ[𝓝 x] deriv w :=
        eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact ((hasDerivAt_deriv_of_contDiffOn_mem_interior hw_c2
        (by rwa [interior_Icc])).2.congr_of_eventuallyEq hcongr).congr_deriv
        (by linarith [hw_ode x hx])
    exact (hw_c2.differentiableOn (by norm_num) t ht).hasDerivWithinAt.prodMk
      (TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        (hw_c2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)) hcont_rhs hd_Ioo ht)
  let f : ℝ → ℝ × ℝ := fun x ↦ (u x, derivWithin u (Icc a b) x)
  let g : ℝ → ℝ × ℝ := fun x ↦ (v x, derivWithin v (Icc a b) x)
  have hf_c : ContinuousOn f (Icc a b) := hu_c2.continuousOn.prodMk
    (hu_c2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num))
  have hg_c : ContinuousOn g (Icc a b) := hv_c2.continuousOn.prodMk
    (hv_c2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num))
  have hleft := ODE_solution_unique_of_mem_Icc_left (fun t _ ↦ hF_lip t)
    (hf_c.mono (Icc_subset_Icc_right hx₀.2))
    (fun t ht ↦ (hsol hu_c2 hu_ode t ⟨ht.1.le, ht.2.trans hx₀.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioo a (t + 1), isOpen_Ioo, ⟨ht.1, lt_add_one t⟩,
        fun _ hy ↦ ⟨hy.1.1.le, hy.2.trans (ht.2.trans hx₀.2)⟩⟩))
    (fun t ht ↦ ⟨⟨hu_nn t ⟨ht.1.le, ht.2.trans hx₀.2⟩,
      hu_M t ⟨ht.1.le, ht.2.trans hx₀.2⟩⟩, mem_univ _⟩)
    (hg_c.mono (Icc_subset_Icc_right hx₀.2))
    (fun t ht ↦ (hsol hv_c2 hv_ode t ⟨ht.1.le, ht.2.trans hx₀.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioo a (t + 1), isOpen_Ioo, ⟨ht.1, lt_add_one t⟩,
        fun _ hy ↦ ⟨hy.1.1.le, hy.2.trans (ht.2.trans hx₀.2)⟩⟩))
    (fun t ht ↦ ⟨⟨hv_nn t ⟨ht.1.le, ht.2.trans hx₀.2⟩,
      hv_M t ⟨ht.1.le, ht.2.trans hx₀.2⟩⟩, mem_univ _⟩) (Prod.ext hu0 hdu0)
  have hright := ODE_solution_unique_of_mem_Icc_right (fun t _ ↦ hF_lip t)
    (hf_c.mono (Icc_subset_Icc_left hx₀.1))
    (fun t ht ↦ (hsol hu_c2 hu_ode t ⟨hx₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioo (t - 1) b, isOpen_Ioo, ⟨sub_one_lt t, ht.2⟩,
        fun _ hy ↦ ⟨(hx₀.1.trans ht.1).trans hy.2, hy.1.2.le⟩⟩))
    (fun t ht ↦ ⟨⟨hu_nn t ⟨hx₀.1.trans ht.1, ht.2.le⟩,
      hu_M t ⟨hx₀.1.trans ht.1, ht.2.le⟩⟩, mem_univ _⟩)
    (hg_c.mono (Icc_subset_Icc_left hx₀.1))
    (fun t ht ↦ (hsol hv_c2 hv_ode t ⟨hx₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioo (t - 1) b, isOpen_Ioo, ⟨sub_one_lt t, ht.2⟩,
        fun _ hy ↦ ⟨(hx₀.1.trans ht.1).trans hy.2, hy.1.2.le⟩⟩))
    (fun t ht ↦ ⟨⟨hv_nn t ⟨hx₀.1.trans ht.1, ht.2.le⟩,
      hv_M t ⟨hx₀.1.trans ht.1, ht.2.le⟩⟩, mem_univ _⟩) (Prod.ext hu0 hdu0)
  intro x hx
  rcases le_total x x₀ with hxl | hxr
  · exact congrArg Prod.fst (hleft ⟨hx.1, hxl⟩)
  · exact congrArg Prod.fst (hright ⟨hxr, hx.2⟩)

end CauchyUniqueness

section Soliton

/-- Explicit solitary-wave ground state `nlsSoliton λ ρ p x` solving
`-w'' + λ w = ρ w^(p - 1)` on `ℝ` with `w(x) > 0`, `w'(0) = 0`, and `w(x) → 0` as `|x| → ∞`. -/
noncomputable def nlsSoliton (lam rho p x : ℝ) : ℝ :=
  (p * lam / (2 * rho)) ^ (1 / (p - 2)) *
    (Real.cosh ((p - 2) / 2 * Real.sqrt lam * x)) ^ (-(2 / (p - 2)))

/-- Definitional unfolding of `ODE.nlsSoliton`. -/
theorem nlsSoliton_def (lam rho p x : ℝ) :
    nlsSoliton lam rho p x =
      (p * lam / (2 * rho)) ^ (1 / (p - 2)) *
        (Real.cosh ((p - 2) / 2 * Real.sqrt lam * x)) ^ (-(2 / (p - 2))) := rfl

/-- Value of `ODE.nlsSoliton` at the origin `x = 0`. -/
@[simp]
theorem nlsSoliton_zero (lam rho p : ℝ) :
    nlsSoliton lam rho p 0 = (p * lam / (2 * rho)) ^ (1 / (p - 2)) := by simp [nlsSoliton]

/-- `ODE.nlsSoliton` is even in `x`. -/
@[simp]
theorem nlsSoliton_even (lam rho p x : ℝ) :
    nlsSoliton lam rho p (-x) = nlsSoliton lam rho p x := by
  simp [nlsSoliton, mul_neg, Real.cosh_neg]

/-- `ODE.nlsSoliton` is strictly positive everywhere when `p > 2`, `λ > 0`, and `ρ > 0`. -/
theorem nlsSoliton_pos {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) (x : ℝ) :
    0 < nlsSoliton lam rho p x := by
  unfold nlsSoliton
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

/-- `ODE.nlsSoliton` attains its global maximum at `x = 0`. -/
theorem nlsSoliton_le_zero {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho)
    (x : ℝ) : nlsSoliton lam rho p x ≤ nlsSoliton lam rho p 0 := by
  rw [nlsSoliton_zero, nlsSoliton_def]
  have hpow : (Real.cosh ((p - 2) / 2 * Real.sqrt lam * x)) ^ (-(2 / (p - 2))) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one (Real.one_le_cosh _)
      (neg_nonpos.mpr (div_nonneg zero_le_two (by linarith)))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity)

/-- `ODE.nlsSoliton` is strictly decreasing on `[0, ∞)` when `p > 2`, `λ > 0`, and `ρ > 0`. -/
theorem strictAntiOn_nlsSoliton_Ici {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) : StrictAntiOn (nlsSoliton lam rho p) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hbeta : 0 < (p - 2) / 2 * Real.sqrt lam := by positivity
  have hcosh := Real.cosh_strictMonoOn (mul_nonneg hbeta.le (mem_Ici.mp hx₁))
    (mul_nonneg hbeta.le (mem_Ici.mp hx₂)) (mul_lt_mul_of_pos_left hlt hbeta)
  have hpow := Real.rpow_lt_rpow_of_neg (Real.cosh_pos _) hcosh
    (neg_lt_zero.mpr (div_pos zero_lt_two (by linarith : 0 < p - 2)))
  simpa only [nlsSoliton_def] using
    mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos (by positivity) _)

/-- `ODE.nlsSoliton` is `C^∞` on `ℝ`. -/
theorem contDiff_nlsSoliton (lam rho p : ℝ) : ContDiff ℝ ⊤ (nlsSoliton lam rho p) := by
  unfold nlsSoliton
  exact contDiff_const.mul ((Real.contDiff_cosh.comp
    (contDiff_const.mul contDiff_id)).rpow_const_of_ne fun x ↦ (Real.cosh_pos _).ne')

/-- Explicit derivative formula for `ODE.nlsSoliton`:
`w'(x) = -√λ tanh(((p - 2) / 2) √λ x) w(x)`. -/
theorem hasDerivAt_nlsSoliton {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (nlsSoliton lam rho p)
      (-Real.sqrt lam * Real.tanh ((p - 2) / 2 * Real.sqrt lam * x) *
        nlsSoliton lam rho p x) x := by
  let β : ℝ := (p - 2) / 2 * Real.sqrt lam
  let γ : ℝ := -(2 / (p - 2))
  let α : ℝ := (p * lam / (2 * rho)) ^ (1 / (p - 2))
  have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul β
  have harg : HasDerivAt (fun t : ℝ ↦ Real.cosh (β * t)) (Real.sinh (β * x) * β) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh (β * x)).comp x hlin
  simp only [nlsSoliton_def]
  refine ((harg.rpow_const (p := γ) (Or.inl (Real.cosh_pos _).ne')).const_mul α).congr_deriv ?_
  have hβγ : β * γ = -Real.sqrt lam := by dsimp [β, γ]; field_simp [(by linarith : p - 2 ≠ 0)]
  rw [Real.rpow_sub (Real.cosh_pos _), Real.rpow_one, Real.tanh_eq_sinh_div_cosh]
  calc α * (Real.sinh (β * x) * β * γ * ((Real.cosh (β * x)) ^ γ / Real.cosh (β * x)))
      = (β * γ) * (Real.sinh (β * x) / Real.cosh (β * x)) * (α * (Real.cosh (β * x)) ^ γ) := by
        ring
    _ = _ := by rw [hβγ]

/-- Derivative of `ODE.nlsSoliton` at `x = 0` vanishes. -/
@[simp]
theorem deriv_nlsSoliton_zero {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) :
    deriv (nlsSoliton lam rho p) 0 = 0 := by
  simpa using (hasDerivAt_nlsSoliton (rho := rho) hp hlam 0).deriv

private lemma nlsSoliton_rpow_sub_two {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) (x : ℝ) :
    (nlsSoliton lam rho p x) ^ (p - 2) =
      (p * lam / (2 * rho)) / Real.cosh ((p - 2) / 2 * Real.sqrt lam * x) ^ 2 := by
  have hp2 : p - 2 ≠ 0 := by linarith
  have h1 : 0 ≤ p * lam / (2 * rho) := by positivity
  have h2 : 0 ≤ Real.cosh ((p - 2) / 2 * Real.sqrt lam * x) := (Real.cosh_pos _).le
  rw [nlsSoliton_def, Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _),
    ← Real.rpow_mul h1, ← Real.rpow_mul h2,
    show 1 / (p - 2) * (p - 2) = 1 by field_simp [hp2],
    show -(2 / (p - 2)) * (p - 2) = -2 by field_simp [hp2],
    Real.rpow_one, Real.rpow_neg h2, Real.rpow_two, div_eq_mul_inv]
  ring

/-- `ODE.nlsSoliton` solves `-w'' + λ w = ρ w^(p - 1)` everywhere on `ℝ`. -/
theorem nlsSoliton_ode {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) (x : ℝ) :
    -deriv (deriv (nlsSoliton lam rho p)) x + lam * nlsSoliton lam rho p x =
      rho * (nlsSoliton lam rho p x) ^ (p - 1) := by
  let w : ℝ → ℝ := nlsSoliton lam rho p
  let β : ℝ := (p - 2) / 2 * Real.sqrt lam
  have hd_eq : deriv w = fun t ↦ -Real.sqrt lam * Real.tanh (β * t) * w t :=
    funext fun t ↦ (hasDerivAt_nlsSoliton hp hlam t).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul β
  have hd2 : HasDerivAt (deriv w)
      ((-Real.sqrt lam * (1 / Real.cosh (β * x) ^ 2 * β)) * w x +
        (-Real.sqrt lam * Real.tanh (β * x)) * (-Real.sqrt lam * Real.tanh (β * x) * w x)) x := by
    have hmul := (((Real.hasDerivAt_tanh (β * x)).comp x hlin).const_mul (-Real.sqrt lam)).mul
      (hasDerivAt_nlsSoliton (rho := rho) hp hlam x)
    rw [hd_eq]
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have htanh_sq : Real.tanh (β * x) ^ 2 = 1 - 1 / Real.cosh (β * x) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (β * x)]
  have hβ_sqrt : Real.sqrt lam * β = (p - 2) / 2 * lam := by
    dsimp [β]; calc Real.sqrt lam * ((p - 2) / 2 * Real.sqrt lam)
      _ = (p - 2) / 2 * Real.sqrt lam ^ 2 := by ring
      _ = (p - 2) / 2 * lam := by rw [hsq_lam]
  have hLHS : -deriv (deriv w) x + lam * w x = (p / 2) * lam * w x / Real.cosh (β * x) ^ 2 := by
    rw [hd2.deriv]
    have hcalc : -((-Real.sqrt lam * (1 / Real.cosh (β * x) ^ 2 * β)) * w x +
        (-Real.sqrt lam * Real.tanh (β * x)) * (-Real.sqrt lam * Real.tanh (β * x) * w x)) +
        lam * w x = ((Real.sqrt lam * β) / Real.cosh (β * x) ^ 2 +
          lam - (Real.sqrt lam ^ 2) * Real.tanh (β * x) ^ 2) * w x := by ring
    rw [hcalc, hsq_lam, htanh_sq, hβ_sqrt]; ring
  have hRHS : rho * (w x) ^ (p - 1) = (p / 2) * lam * w x / Real.cosh (β * x) ^ 2 := by
    rw [rpow_sub_one_eq_mul (nlsSoliton_pos hp hlam hrho x), nlsSoliton_rpow_sub_two hp hlam hrho x]
    dsimp only [w, β]; field_simp [hrho.ne']
  exact hLHS.trans hRHS.symm

/-- `ODE.nlsSoliton` has identically zero Hamiltonian energy. -/
theorem nlsSoliton_energy_zero {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho)
    (x : ℝ) :
    nlsEnergy lam rho p (nlsSoliton lam rho p x) (deriv (nlsSoliton lam rho p) x) = 0 := by
  let w : ℝ := nlsSoliton lam rho p x
  let β : ℝ := (p - 2) / 2 * Real.sqrt lam
  have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have htanh_sq : Real.tanh (β * x) ^ 2 = 1 - 1 / Real.cosh (β * x) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (β * x)]
  rw [nlsEnergy_def, (hasDerivAt_nlsSoliton hp hlam x).deriv,
    rpow_eq_sq_mul (nlsSoliton_pos hp hlam hrho x), nlsSoliton_rpow_sub_two hp hlam hrho x]
  have h1 : (-Real.sqrt lam * Real.tanh (β * x) * w) ^ 2 =
      Real.sqrt lam ^ 2 * Real.tanh (β * x) ^ 2 * w ^ 2 := by ring
  rw [h1, hsq_lam, htanh_sq]
  have hcosh_ne : Real.cosh (β * x) ≠ 0 := (Real.cosh_pos _).ne'
  dsimp only [w, β] at hcosh_ne ⊢
  field_simp [(by linarith : p ≠ 0), hcosh_ne]; ring

/-- Explicit exponential decay bound for `ODE.nlsSoliton`. -/
theorem nlsSoliton_le_exp_decay {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho)
    (x : ℝ) :
    nlsSoliton lam rho p x ≤
      2 ^ (2 / (p - 2)) * nlsSoliton lam rho p 0 * Real.exp (-Real.sqrt lam * |x|) := by
  have hnonneg : ∀ t ≥ (0 : ℝ), nlsSoliton lam rho p t ≤
      2 ^ (2 / (p - 2)) * nlsSoliton lam rho p 0 * Real.exp (-Real.sqrt lam * t) := fun t _ ↦ by
    let β : ℝ := (p - 2) / 2 * Real.sqrt lam
    let γ : ℝ := -(2 / (p - 2))
    have hexp_le : Real.exp (β * t) / 2 ≤ Real.cosh (β * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(β * t))]
    have hrpow_le := Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos _) two_pos) hexp_le
      (neg_nonpos.mpr (div_nonneg zero_le_two (by linarith : 0 ≤ p - 2)))
    have hrpow_eq : (Real.exp (β * t) / 2) ^ γ =
        2 ^ (2 / (p - 2)) * Real.exp (-Real.sqrt lam * t) := by
      rw [Real.div_rpow (Real.exp_pos _).le two_pos.le,
        ← Real.exp_mul (β * t) γ, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
        show β * t * γ = -Real.sqrt lam * t by dsimp [β, γ]; field_simp [(by linarith : p - 2 ≠ 0)],
        show -γ = 2 / (p - 2) by dsimp [γ]; ring, mul_comm]
    rw [nlsSoliton_def, nlsSoliton_zero]
    calc (p * lam / (2 * rho)) ^ (1 / (p - 2)) * (Real.cosh (β * t)) ^ γ
        ≤ (p * lam / (2 * rho)) ^ (1 / (p - 2)) * (Real.exp (β * t) / 2) ^ γ :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 2 ^ (2 / (p - 2)) * (p * lam / (2 * rho)) ^ (1 / (p - 2)) *
            Real.exp (-Real.sqrt lam * t) := by rw [hrpow_eq]; ring
  rcases le_total 0 x with hx | hx
  · simpa only [abs_of_nonneg hx] using hnonneg x hx
  · simpa only [nlsSoliton_even, abs_of_nonpos hx] using hnonneg (-x) (neg_nonneg.mpr hx)

/-- `ODE.nlsSoliton` decays to `0` as `x → +∞`. -/
theorem tendsto_nlsSoliton_atTop {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) :
    Tendsto (nlsSoliton lam rho p) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ 2 ^ (2 / (p - 2)) * nlsSoliton lam rho p 0 *
      Real.exp (-Real.sqrt lam * |x|)) atTop (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ ↦ -Real.sqrt lam * |x|) atTop atBot := by
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop (Real.sqrt_pos.mpr hlam))
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul
      (2 ^ (2 / (p - 2)) * nlsSoliton lam rho p 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun x ↦ (nlsSoliton_pos hp hlam hrho x).le) (nlsSoliton_le_exp_decay hp hlam hrho)

/-- `ODE.nlsSoliton` decays to `0` as `x → -∞`. -/
theorem tendsto_nlsSoliton_atBot {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) :
    Tendsto (nlsSoliton lam rho p) atBot (𝓝 0) := by
  simpa only [Function.comp_def, nlsSoliton_even] using
    (tendsto_nlsSoliton_atTop hp hlam hrho).comp tendsto_neg_atBot_atTop

/-- `ODE.nlsSoliton` raised to any power `q ≥ 1` is integrable on `ℝ`. -/
theorem integrable_nlsSoliton_rpow {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun x ↦ (nlsSoliton lam rho p x) ^ q) volume := by
  have hq_pos : 0 < q := by linarith
  let C : ℝ := 2 ^ (2 / (p - 2)) * nlsSoliton lam rho p 0
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (nlsSoliton_pos hp hlam hrho 0)
  let c : ℝ := q * Real.sqrt lam
  have hc_pos : 0 < c := mul_pos hq_pos (Real.sqrt_pos.mpr hlam)
  have hint_exp : Integrable (fun x : ℝ ↦ C ^ q * Real.exp (-c * |x|)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0).congr_fun
        (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Iic 0) volume :=
      (integrableOn_exp_mul_Iic hc_pos 0).congr_fun
        (fun x hx ↦ by simp [abs_of_nonpos (mem_Iic.mp hx), neg_mul, mul_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (h2.union h1).const_mul (C ^ q)
  refine hint_exp.mono (((contDiff_nlsSoliton lam rho p).continuous.rpow_const fun x ↦
    Or.inl (nlsSoliton_pos hp hlam hrho x).ne').aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have hbd : (nlsSoliton lam rho p x) ^ q ≤ C ^ q * Real.exp (-c * |x|) := by
    calc (nlsSoliton lam rho p x) ^ q
        ≤ (C * Real.exp (-Real.sqrt lam * |x|)) ^ q :=
          Real.rpow_le_rpow (nlsSoliton_pos hp hlam hrho x).le
            (nlsSoliton_le_exp_decay hp hlam hrho x) hq_pos.le
      _ = C ^ q * (Real.exp (-Real.sqrt lam * |x|)) ^ q :=
          Real.mul_rpow hC_pos.le (Real.exp_pos _).le
      _ = C ^ q * Real.exp (-c * |x|) := by rw [← Real.exp_mul]; congr 2; dsimp [c]; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (nlsSoliton_pos hp hlam hrho x).le _),
    Real.norm_of_nonneg (by positivity)]
  exact hbd

/-- `ODE.nlsSoliton` belongs to `L^2(ℝ)`. -/
theorem memLp_nlsSoliton_two {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) :
    MemLp (nlsSoliton lam rho p) 2 volume := by
  refine (integrable_norm_rpow_iff
    (contDiff_nlsSoliton lam rho p).continuous.aestronglyMeasurable
    (by norm_num) (by norm_num)).mp ?_
  refine (integrable_nlsSoliton_rpow hp hlam hrho (q := 2) (by norm_num)).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_of_nonneg (nlsSoliton_pos hp hlam hrho x).le]

/-- `deriv (ODE.nlsSoliton)` belongs to `L^2(ℝ)`. -/
theorem memLp_deriv_nlsSoliton_two {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) : MemLp (deriv (nlsSoliton lam rho p)) 2 volume := by
  refine ((memLp_nlsSoliton_two hp hlam hrho).const_mul (Real.sqrt lam)).mono'
    ((contDiff_nlsSoliton lam rho p).continuous_deriv (by norm_num)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [(hasDerivAt_nlsSoliton hp hlam x).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (nlsSoliton_pos hp hlam hrho x)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩))
    (nlsSoliton_pos hp hlam hrho x).le

private lemma nlsEnergy_eq_zero_of_tendsto_zero {lam rho p a : ℝ} (hp : 2 < p)
    {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Ici a)) (hpos : ∀ x ∈ Ici a, 0 < u x)
    (hode : ∀ x ∈ Ioi a, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (htend : Tendsto u atTop (𝓝 0)) :
    nlsEnergy lam rho p (u a) (derivWithin u (Ici a) a) = 0 := by
  let E : ℝ := nlsEnergy lam rho p (u a) (derivWithin u (Ici a) a)
  have htend_sq : Tendsto (fun x ↦ deriv u x ^ 2) atTop (𝓝 E) := by
    have ht := (Real.continuous_rpow_const (by linarith : 0 ≤ p)).tendsto 0
    rw [Real.zero_rpow (by linarith : p ≠ 0)] at ht
    have h0 : Tendsto (fun x ↦ E + lam * u x ^ 2 - (2 * rho / p) * u x ^ p) atTop (𝓝 E) := by
      simpa using (tendsto_const_nhds.add ((htend.pow 2).const_mul lam)).sub
        ((ht.comp htend).const_mul (2 * rho / p))
    refine h0.congr' (eventually_gt_atTop a |>.mono fun x hx ↦ ?_)
    have heq := nlsEnergy_const_on_Ici hp hc2 hpos hode x hx.le a le_rfl
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), nlsEnergy_def] at heq; linarith
  have hE_nn : 0 ≤ E := ge_of_tendsto htend_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  by_contra hE_ne
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE_ne)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop a).and
    (htend_sq.eventually (le_mem_nhds (by linarith : E / 2 < E))))
  have hderiv_ne : ∀ x ≥ T, deriv u x ≠ 0 := fun x hx h0 ↦ by
    have := (hT x hx).2; rw [h0, sq, mul_zero] at this; linarith
  have hderiv_cont : ContinuousOn (deriv u) (Ici T) :=
    ((hc2.mono Ioi_subset_Ici_self).deriv_of_isOpen (m := 1) isOpen_Ioi
      (by norm_num)).continuousOn.mono fun x hx ↦ (hT x (mem_Ici.mp hx)).1
  let δ : ℝ := Real.sqrt (E / 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hdiff : ∀ x ≥ T, HasDerivAt u (deriv u x) x := fun x hx ↦
    (hasDerivAt_deriv_of_contDiffOn_mem_interior hc2 (by rw [interior_Ici]; exact (hT x hx).1)).1
  have hsq_abs : ∀ x ≥ T, δ ≤ |deriv u x| := fun x hx ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hT x hx).2
  rcases lt_or_gt_of_ne (hderiv_ne T le_rfl) with hT_neg | hT_pos
  · obtain ⟨x₁, hx₁, hlt⟩ := exists_lt_of_deriv_le hδ_pos 0 hdiff fun x hx ↦ by
      have hneg : deriv u x < 0 := by
        by_contra hge; rw [not_lt] at hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx (hderiv_cont.mono Icc_subset_Ici_self)
          ⟨hT_neg.le, hge⟩
        exact hderiv_ne c hc.1 hce
      linarith [abs_of_neg hneg ▸ hsq_abs x hx]
    linarith [hpos x₁ (hT x₁ hx₁).1.le]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨x₂, hx₂, hgt2⟩ := exists_gt_of_deriv_ge hδ_pos 1
      (fun x hx ↦ hdiff x (le_trans (le_max_left T N) hx))
      fun x hx ↦ by
        have hpos_dx : 0 < deriv u x := by
          by_contra hle; rw [not_lt] at hle
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc'
            (le_trans (le_max_left T N) hx) (hderiv_cont.mono Icc_subset_Ici_self) ⟨hle, hT_pos.le⟩
          exact hderiv_ne c hc.1 hce
        exact (abs_of_pos hpos_dx ▸ hsq_abs x (le_trans (le_max_left T N) hx))
    linarith [hN x₂ (le_trans (le_max_right T N) hx₂)]

/-- **Uniqueness of the positive decaying soliton on `ℝ`**. -/
theorem eq_nlsSoliton_of_ode_of_tendsto_zero {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {u : ℝ → ℝ} (hc2 : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)
    (hode : ∀ x, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (htend : Tendsto u atTop (𝓝 0)) (hzero : deriv u 0 = 0) :
    u = nlsSoliton lam rho p := by
  have hE0 := nlsEnergy_eq_zero_of_tendsto_zero (a := 0) hp hc2.contDiffOn
    (fun x _ ↦ hpos x) (fun x _ ↦ hode x) htend
  have hdw0 : derivWithin u (Ici 0) 0 = deriv u 0 :=
    (hc2.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  rw [hdw0, hzero, nlsEnergy_zero_vel] at hE0
  have hu0_pos : 0 < u 0 := hpos 0
  have hpow : (u 0) ^ (p - 2) = p * lam / (2 * rho) := by
    rw [rpow_eq_sq_mul hu0_pos] at hE0
    have hfac : (u 0) ^ 2 * ((2 * rho / p) * (u 0) ^ (p - 2) - lam) = 0 := by linarith
    have h2 : (2 * rho / p) * (u 0) ^ (p - 2) - lam = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hu0_pos.ne')
    field_simp [(by linarith : p ≠ 0), hrho.ne'] at h2 ⊢; linarith
  have hu0_eq : u 0 = nlsSoliton lam rho p 0 := by
    rw [nlsSoliton_zero]; exact eq_rpow_inv_of_rpow_eq hu0_pos.le (by linarith) hpow
  ext x
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  exact (eqOn_Icc_of_nls_ode (a := -R) (b := R) (x₀ := 0) hp (by linarith)
    (fun t _ ↦ (hpos t).le) (fun t _ ↦ (nlsSoliton_pos hp hlam hrho t).le)
    hc2.contDiffOn ((contDiff_nlsSoliton lam rho p).of_le le_top).contDiffOn
    (fun t _ ↦ hode t) (fun t _ ↦ nlsSoliton_ode hp hlam hrho t) ⟨by linarith, by linarith⟩ hu0_eq
    (by rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hR_pos),
      derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hR_pos), hzero,
      deriv_nlsSoliton_zero hp hlam])) ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- **Zero-energy classification on `[0, ∞)`**. -/
theorem eq_nlsSoliton_shift_of_energy_zero_Ici {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hE : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) = 0) :
    ∃ t₀ : ℝ, ∀ x ≥ 0, u x = nlsSoliton lam rho p (x - t₀) := by
  let v0 : ℝ := derivWithin u (Ici 0) 0
  have hu0_pos : 0 < u 0 := hpos 0 le_rfl
  have hp0 : p ≠ 0 := by linarith
  have hu0_le : u 0 ≤ nlsSoliton lam rho p 0 := by
    have hv0_sq : v0 ^ 2 = lam * (u 0) ^ 2 - (2 * rho / p) * (u 0) ^ p := by
      have hE' := hE; rw [nlsEnergy_def] at hE'; linarith
    have hnonneg : 0 ≤ lam * (u 0) ^ 2 - (2 * rho / p) * (u 0) ^ p := by
      rw [← hv0_sq]; exact sq_nonneg _
    rw [rpow_eq_sq_mul hu0_pos] at hnonneg
    have hfac : 0 ≤ lam - (2 * rho / p) * (u 0) ^ (p - 2) :=
      nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hu0_pos)
    have hle_pow : (u 0) ^ (p - 2) ≤ p * lam / (2 * rho) := by
      rw [le_div_iff₀ (by positivity)]
      calc (u 0) ^ (p - 2) * (2 * rho)
          = p * ((2 * rho / p) * (u 0) ^ (p - 2)) := by field_simp [hp0]
        _ ≤ p * lam := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [nlsSoliton_zero, eq_rpow_inv_of_rpow_eq hu0_pos.le (p := p - 2) (by linarith) rfl]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hu0_pos.le _) hle_pow (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_nlsSoliton_atTop hp hlam hrho).eventually (gt_mem_nhds hu0_pos)))
  obtain ⟨s₀, _, hs₀_eq⟩ := intermediate_value_Icc' (hR R le_rfl).1.le
    (contDiff_nlsSoliton lam rho p).continuous.continuousOn ⟨(hR R le_rfl).2.le, hu0_le⟩
  let w0 : ℝ := deriv (nlsSoliton lam rho p) s₀
  have hw0_sq : w0 ^ 2 = v0 ^ 2 := by
    have hEw := nlsSoliton_energy_zero hp hlam hrho s₀
    have hE' := hE; rw [nlsEnergy_def, hs₀_eq] at hEw; rw [nlsEnergy_def] at hE'; linarith
  have hderiv_neg : deriv (nlsSoliton lam rho p) (-s₀) = -w0 := by
    have hrev : (fun t ↦ nlsSoliton lam rho p (-t)) = nlsSoliton lam rho p :=
      funext (nlsSoliton_even lam rho p)
    have h1 := ((contDiff_nlsSoliton lam rho p).differentiable (by simp) (-s₀)).hasDerivAt.comp
      s₀ (hasDerivAt_neg s₀)
    rw [Function.comp_def] at h1
    have h3 : HasDerivAt (nlsSoliton lam rho p) (-deriv (nlsSoliton lam rho p) (-s₀)) s₀ := by
      simpa only [hrev, mul_neg_one] using h1
    linarith [h3.deriv]
  have hs : ∃ s : ℝ, nlsSoliton lam rho p s = u 0 ∧ deriv (nlsSoliton lam rho p) s = v0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw0_sq with h1 | h2
    · exact ⟨s₀, hs₀_eq, h1⟩
    · exact ⟨-s₀, by rw [nlsSoliton_even, hs₀_eq], by rw [hderiv_neg]; linarith⟩
  obtain ⟨s, hs_val, hs_deriv⟩ := hs
  refine ⟨-s, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ nlsSoliton lam rho p (t - (-s))
  have hg_c2 : ContDiff ℝ 2 g :=
    ((contDiff_nlsSoliton lam rho p).of_le le_top).comp (contDiff_id.sub contDiff_const)
  have hg_deriv : ∀ t, deriv g t = deriv (nlsSoliton lam rho p) (t - (-s)) := fun t ↦ by
    simpa only [Function.comp_def, mul_one, id_eq] using
      ((((contDiff_nlsSoliton lam rho p).differentiable (by simp) (t - (-s))).hasDerivAt).comp
        t ((hasDerivAt_id t).sub_const (-s))).deriv
  have hg_ode : ∀ t, -deriv (deriv g) t + lam * g t = rho * (g t) ^ (p - 1) := fun t ↦ by
    have h2 : HasDerivAt (deriv g) (deriv (deriv (nlsSoliton lam rho p)) (t - (-s))) t := by
      rw [show deriv g = fun r ↦ deriv (nlsSoliton lam rho p) (r - (-s)) from funext hg_deriv]
      have hd1 := (((contDiff_nlsSoliton lam rho p).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).deriv' (n := 1)).differentiable one_ne_zero
      simpa only [Function.comp_def, mul_one, id_eq] using
        ((hd1 (t - (-s))).hasDerivAt.comp t ((hasDerivAt_id t).sub_const (-s)))
    rw [h2.deriv]; exact nlsSoliton_ode hp hlam hrho (t - (-s))
  let B : ℝ := max x 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact (eqOn_Icc_of_nls_ode (a := 0) (b := B) (x₀ := 0) hp hB_pos
    (fun t ht ↦ (hpos t ht.1).le) (fun t _ ↦ (nlsSoliton_pos hp hlam hrho _).le)
    (hc2.mono Icc_subset_Ici_self) hg_c2.contDiffOn
    (fun t ht ↦ hode t ht.1) (fun t _ ↦ hg_ode t) (left_mem_Icc.mpr hB_pos.le)
    (by simp [hs_val]) (by
      have hd_u : derivWithin u (Icc 0 B) 0 = v0 :=
        ((hc2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt.mono
          Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hB_pos 0 (left_mem_Icc.mpr hB_pos.le))
      have hd_g : derivWithin g (Icc 0 B) 0 = deriv g 0 :=
        (hg_c2.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hB_pos 0 (left_mem_Icc.mpr hB_pos.le))
      rw [hd_u, hd_g, hg_deriv, zero_sub, neg_neg, hs_deriv])) ⟨hx, le_max_left _ _⟩

/-- Zero-energy positive solutions on `[0, ∞)` decay to `0` together with their derivatives and
belong to `H^1(Ioi 0)`. -/
theorem tendsto_zero_and_memLp_of_energy_zero_Ici {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hE : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) = 0) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      MemLp u 2 (volume.restrict (Ioi 0)) ∧ MemLp (deriv u) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨t₀, ht₀⟩ := eq_nlsSoliton_shift_of_energy_zero_Ici hp hlam hrho hc2 hpos hode hE
  let w : ℝ → ℝ := fun x ↦ nlsSoliton lam rho p (x - t₀)
  have hw_deriv_eq : EqOn (deriv u) (deriv w) (Ioi 0) := fun x hx ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ht₀ y hy.le)
  have hw_deriv_val : ∀ x, deriv w x = deriv (nlsSoliton lam rho p) (x - t₀) := fun x ↦ by
    simpa only [Function.comp_def, mul_one, id_eq] using
      (((contDiff_nlsSoliton lam rho p).differentiable (by simp) (x - t₀)).hasDerivAt.comp
        x ((hasDerivAt_id x).sub_const t₀)).deriv
  have hshift : Tendsto (fun x : ℝ ↦ x - t₀) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀))
  have htend_u : Tendsto u atTop (𝓝 0) :=
    ((tendsto_nlsSoliton_atTop hp hlam hrho).comp hshift).congr'
      (eventually_ge_atTop 0 |>.mono fun x hx ↦ (ht₀ x hx).symm)
  have htend_du : Tendsto (deriv u) atTop (𝓝 0) := by
    have htend_dw : Tendsto (deriv (nlsSoliton lam rho p)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds
        (by simpa using (tendsto_nlsSoliton_atTop hp hlam hrho).const_mul (Real.sqrt lam))
        (fun _ ↦ norm_nonneg _) fun x ↦ ?_)
      rw [Real.norm_eq_abs, (hasDerivAt_nlsSoliton hp hlam x).deriv, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (nlsSoliton_pos hp hlam hrho x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩))
        (nlsSoliton_pos hp hlam hrho x).le
    refine (htend_dw.comp hshift).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Function.comp_def]; rw [← hw_deriv_val x, ← hw_deriv_eq hx]
  have hmem_w : MemLp w 2 volume :=
    (memLp_nlsSoliton_two hp hlam hrho).comp_measurePreserving
      (measurePreserving_sub_right volume t₀)
  have hmem_dw : MemLp (deriv w) 2 volume :=
    ((memLp_deriv_nlsSoliton_two hp hlam hrho).comp_measurePreserving
      (measurePreserving_sub_right volume t₀)).ae_eq (ae_of_all _ fun x ↦ (hw_deriv_val x).symm)
  exact ⟨htend_u, htend_du,
    (hmem_w.restrict (s := Ioi 0)).ae_eq
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (ht₀ x hx.le).symm),
    (hmem_dw.restrict (s := Ioi 0)).ae_eq
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hw_deriv_eq hx).symm)⟩

end Soliton


/-! ### 5. 1D Elliptic `C^2_loc` Compactness, Comparison Principle, and Strong Maximum Principle -/

section CompactnessAndMaximumPrinciple

private lemma abs_deriv_le_of_second_deriv_bound {f f' f'' : ℝ → ℝ} {a b M₀ M₂ : ℝ} (hab : a < b)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hb0 : ∀ x ∈ Icc a b, |f x| ≤ M₀) (hb2 : ∀ x ∈ Icc a b, |f'' x| ≤ M₂) :
    ∀ x ∈ Icc a b, |f' x| ≤ 2 * M₀ / (b - a) + M₂ * (b - a) := by
  intro x hx
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht ↦ (h1 t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ h1 t (Ioo_subset_Icc_self ht)
  have hfc : |f' c| ≤ 2 * M₀ / (b - a) := by
    rw [hce, abs_div, abs_of_pos (sub_pos.mpr hab)]
    have hsub : |f b - f a| ≤ 2 * M₀ := by
      have hb1 := hb0 b (right_mem_Icc.mpr hab.le)
      have hb2' := hb0 a (left_mem_Icc.mpr hab.le)
      exact (abs_sub (f b) (f a)).trans (by linarith)
    exact div_le_div_of_nonneg_right hsub (sub_pos.mpr hab).le
  have hdiff : |f' x - f' c| ≤ M₂ * (b - a) := by
    have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans (hb2 a (left_mem_Icc.mpr hab.le))
    have hbd : ∀ t ∈ Icc a b, ‖deriv f' t‖ ≤ M₂ := fun t ht ↦ by
      rw [(h2 t ht).deriv, Real.norm_eq_abs]; exact hb2 t ht
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (h2 t ht).differentiableAt) hbd (Ioo_subset_Icc_self hc) hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hxc : |x - c| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left hxc hM2)
  have htri : |f' x| ≤ |f' c| + |f' x - f' c| := by
    simpa [add_sub_cancel] using abs_add_le (f' c) (f' x - f' c)
  linarith

private lemma tendsto_c2_of_compact_converge {s : Set ℝ} (hs : IsOpen s)
    {u u' u'' : ℕ → ℝ → ℝ} {v v' v'' : ℝ → ℝ} (hv_cont : ContinuousOn v'' s)
    (h1 : ∀ n, ∀ x ∈ s, HasDerivAt (u n) (u' n x) x)
    (h2 : ∀ n, ∀ x ∈ s, HasDerivAt (u' n) (u'' n x) x)
    (hu0 : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn u v atTop K)
    (hu1 : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn u' v' atTop K)
    (hu2 : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn u'' v'' atTop K) :
    ContDiffOn ℝ 2 v s ∧ (∀ x ∈ s, deriv v x = v' x) ∧ (∀ x ∈ s, deriv (deriv v) x = v'' x) := by
  have hloc1 : TendstoLocallyUniformlyOn u' v' atTop s :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mpr fun K hKs hK ↦ hu1 K hKs hK
  have hloc2 : TendstoLocallyUniformlyOn u'' v'' atTop s :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mpr fun K hKs hK ↦ hu2 K hKs hK
  have hdv : ∀ x ∈ s, HasDerivAt v (v' x) x := fun x hx ↦
    hasDerivAt_of_tendstoLocallyUniformlyOn hs hloc1 (Eventually.of_forall h1)
      (fun y hy ↦ (hu0 {y} (singleton_subset_iff.mpr hy) isCompact_singleton).tendsto_at
        (mem_singleton y)) hx
  have hdv' : ∀ x ∈ s, HasDerivAt v' (v'' x) x := fun x hx ↦
    hasDerivAt_of_tendstoLocallyUniformlyOn hs hloc2 (Eventually.of_forall h2)
      (fun y hy ↦ (hu1 {y} (singleton_subset_iff.mpr hy) isCompact_singleton).tendsto_at
        (mem_singleton y)) hx
  have hderiv_v : ∀ x ∈ s, deriv v x = v' x := fun x hx ↦ (hdv x hx).deriv
  have hderiv2_v : ∀ x ∈ s, deriv (deriv v) x = v'' x := fun x hx ↦ by
    have h_ev : deriv v =ᶠ[𝓝 x] v' := eventually_of_mem (hs.mem_nhds hx) hderiv_v
    rw [h_ev.deriv_eq, (hdv' x hx).deriv]
  have hc2 : ContDiffOn ℝ 2 v s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (hdv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ ?_, fun h ↦ absurd h (by decide), by
      rw [contDiffOn_zero]; exact hv_cont.congr fun x hx ↦ hderiv2_v x hx⟩
    exact (((hdv' x hx).congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx)
      fun y hy ↦ hderiv_v y hy)).differentiableAt).differentiableWithinAt
  exact ⟨hc2, hderiv_v, hderiv2_v⟩

private lemma deriv_bound_Icc {u u' f : ℕ → ℝ → ℝ} {a b M₀ M₂ : ℝ} (hab : a < b)
    (hc : ∀ n, ContinuousOn (u n) (Icc a b))
    (h1 : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (u n) (u' n x) x)
    (h2 : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (u' n) (-f n x) (Icc a b) x)
    (hb0 : ∀ n, ∀ x ∈ Icc a b, |u n x| ≤ M₀) (hb2 : ∀ n, ∀ x ∈ Icc a b, |f n x| ≤ M₂) :
    ∀ n, ∀ x ∈ Icc a b, |u' n x| ≤ 2 * M₀ / (b - a) + M₂ * (b - a) := by
  intro n x hx
  obtain ⟨c, hc_mem, hce⟩ := exists_hasDerivAt_eq_slope (u n) (u' n) hab (hc n) (h1 n)
  have hfc : |u' n c| ≤ 2 * M₀ / (b - a) := by
    rw [hce, abs_div, abs_of_pos (sub_pos.mpr hab)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      linarith [hb0 n b (right_mem_Icc.mpr hab.le), hb0 n a (left_mem_Icc.mpr hab.le)]))
      (sub_pos.mpr hab).le
  have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans (hb2 n a (left_mem_Icc.mpr hab.le))
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (h2 n)
    (fun t ht ↦ by rw [Real.norm_eq_abs, abs_neg]; exact hb2 n t ht)
    (Ioo_subset_Icc_self hc_mem) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hxc : |x - c| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hx.1, hc_mem.2], by linarith [hx.2, hc_mem.1]⟩
  have htri : |u' n x| ≤ |u' n c| + |u' n x - u' n c| := by
    simpa [add_sub_cancel] using abs_add_le (u' n c) (u' n x - u' n c)
  linarith [hmvt.trans (mul_le_mul_of_nonneg_left hxc hM2)]

private lemma lip_lt_eps_of_bound {M₁ M₂ ε δ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂) (hε : 0 < ε)
    (hδ : δ ≤ ε / (max M₁ M₂ + 1)) {a b d : ℝ} (hd : d < δ) (hbd : |a - b| ≤ M₁ * d) :
    |a - b| < ε := by
  have hlt : d < ε / (max M₁ M₂ + 1) := hd.trans_le hδ
  have hm : M₁ < max M₁ M₂ + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  rcases eq_or_lt_of_le hM₁ with rfl | hM₁_pos
  · rw [zero_mul] at hbd; exact hbd.trans_lt hε
  · have hd_nn : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg (a - b)).trans hbd) hM₁_pos
    have hmul : M₁ * d < (max M₁ M₂ + 1) * (ε / (max M₁ M₂ + 1)) := by
      rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
      · rw [mul_zero]; positivity
      · exact mul_lt_mul'' hm hlt hM₁ hd_nn
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    exact hbd.trans_lt hmul

/-- **1D elliptic `C^2_loc` compactness on `ℝ`**. -/
theorem exists_subseq_c2_tendsto_univ {u : ℕ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hc2 : ∀ n, ContDiff ℝ 2 (u n)) (hode : ∀ n x, -deriv (deriv (u n)) x = f n x)
    (hbound_u : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc (-R) R, |u n x| ≤ M)
    (hbound_f : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc (-R) R, |f n x| ≤ M)
    (hcont_f : ∀ n, Continuous (f n))
    (hequi_f : ∀ R > 0, EquicontinuousOn f (Icc (-R) R)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧ ContDiff ℝ 2 v ∧
      ∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop K ∧
        TendstoUniformlyOn (fun k ↦ deriv (u (φ k))) (deriv v) atTop K ∧
        TendstoUniformlyOn (fun k ↦ deriv (deriv (u (φ k)))) (deriv (deriv v)) atTop K := by
  let U : ℕ → C(ℝ, ℝ × ℝ × ℝ) := fun n ↦
    ⟨fun x ↦ (u n x, deriv (u n) x, -f n x),
      (hc2 n).continuous.prodMk
        (((hc2 n).continuous_deriv (by norm_num)).prodMk (hcont_f n).neg)⟩
  have hbdd_du : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc (-R) R, |deriv (u n) x| ≤ M := fun R hR ↦ by
    obtain ⟨M₀, hM₀⟩ := hbound_u R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    refine ⟨2 * M₀ / (R - -R) + M₂ * (R - -R),
      deriv_bound_Icc (by linarith) (fun n ↦ (hc2 n).continuous.continuousOn)
        (fun n t _ ↦ ((hc2 n).differentiable (by norm_num) t).hasDerivAt)
        (fun n t _ ↦ ((((hc2 n).deriv' (n := 1)).differentiable
          one_ne_zero t).hasDerivAt.hasDerivWithinAt).congr_deriv (by linarith [hode n t]))
        hM₀ hM₂⟩
  have h_equi : Equicontinuous (fun n (x : ℝ) ↦ U n x) := fun x ↦ by
    let R : ℝ := |x| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨M₁, hM₁⟩ := hbdd_du R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 0 ⟨by linarith, by linarith⟩)
    have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 0 ⟨by linarith, by linarith⟩)
    have hx_Icc : x ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [neg_abs_le x],
      by dsimp [R]; linarith [le_abs_self x]⟩
    have hf_eq := hequi_f R hR x hx_Icc
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δf, hδf_pos, hδf⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hf_eq {p | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε))
    let δ : ℝ := min 1 (min δf (ε / (max M₁ M₂ + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (lt_min hδf_pos (div_pos hε (by positivity)))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    refine eventually_of_mem (Metric.ball_mem_nhds x hδ_pos) fun y hy n ↦ ?_
    have hy_dist : |y - x| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hy_Icc : y ∈ Icc (-R) R :=
      ⟨by dsimp [R]; linarith [(abs_lt.mp hy_dist).1, neg_abs_le x],
       by dsimp [R]; linarith [(abs_lt.mp hy_dist).2, le_abs_self x]⟩
    have h1_lt : |u n y - u n x| < ε := by
      have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hc2 n).differentiable (by norm_num) t)
        (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM₁ n t ht) hx_Icc hy_Icc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact lip_lt_eps_of_bound hM1_nn hM2_nn hε
        ((min_le_right _ _).trans (min_le_right _ _)) hy_dist hmvt
    have h2_lt : |deriv (u n) y - deriv (u n) x| < ε := by
      have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ ((hc2 n).deriv' (n := 1)).differentiable one_ne_zero t)
        (fun t ht ↦ by rw [Real.norm_eq_abs, show deriv (deriv (u n)) t = -f n t by
          linarith [hode n t], abs_neg]; exact hM₂ n t ht) hx_Icc hy_Icc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact lip_lt_eps_of_bound hM2_nn hM1_nn hε
        ((min_le_right _ _).trans ((min_le_right _ _).trans_eq (by rw [max_comm]))) hy_dist hmvt
    have h3_lt : |-f n y - -f n x| < ε := by
      have hy_ball : y ∈ Metric.ball x δf ∩ Icc (-R) R :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq]
            exact hy_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hy_Icc⟩
      have h : |f n x - f n y| < ε := by simpa [Real.dist_eq] using hδf hy_ball n
      rw [show |-f n y - -f n x| = |f n x - f n y| by rw [neg_sub_neg]]
      exact h
    dsimp only [U, ContinuousMap.coe_mk]
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ⟨by rwa [abs_sub_comm], ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩
  have h_pt : ∀ x : ℝ, IsCompact (closure (range fun n ↦ U n x)) := fun x ↦ by
    let R : ℝ := |x| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hx : x ∈ Icc (-R) R := ⟨by dsimp [R]; linarith [neg_abs_le x],
      by dsimp [R]; linarith [le_abs_self x]⟩
    obtain ⟨M₀, hM₀⟩ := hbound_u R hR
    obtain ⟨M₁, hM₁⟩ := hbdd_du R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    let M : ℝ := max (max (max M₀ M₁) M₂) 0
    refine (isCompact_closedBall (0 : ℝ × ℝ × ℝ) M).of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.mpr fun n ↦ ?_) Metric.isClosed_closedBall)
    dsimp only [U, ContinuousMap.coe_mk]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Prod.norm_def,
      max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    exact ⟨(hM₀ n x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))), ⟨(hM₁ n x hx).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))),
      (hM₂ n x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  obtain ⟨φ, hφ, W, hlim⟩ := PaperLib.ContinuousMap.exists_subseq_tendsto_of_equicontinuousOn
    (u := U) (fun K _ ↦ h_equi.equicontinuousOn K) h_pt
  have hcomp : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun k x ↦ u (φ k) x) (fun x ↦ (W x).1) atTop K ∧
      TendstoUniformlyOn (fun k x ↦ deriv (u (φ k)) x) (fun x ↦ (W x).2.1) atTop K ∧
      TendstoUniformlyOn (fun k x ↦ -f (φ k) x) (fun x ↦ (W x).2.2) atTop K := fun K hK ↦ by
    have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim) K hK
    refine ⟨?_, ?_, ?_⟩
    · exact uniformContinuous_fst.comp_tendstoUniformlyOn hU
    · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformlyOn hU
    · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformlyOn hU
  obtain ⟨hc2_v, hdv, hddv⟩ := tendsto_c2_of_compact_converge isOpen_univ
    (continuous_snd.comp (continuous_snd.comp W.continuous)).continuousOn
    (fun k x _ ↦ ((hc2 (φ k)).differentiable (by norm_num) x).hasDerivAt)
    (fun k x _ ↦ (((hc2 (φ k)).deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt.congr_deriv
      (by linarith [hode (φ k) x]))
    (fun K _ hK ↦ (hcomp K hK).1) (fun K _ hK ↦ (hcomp K hK).2.1) (fun K _ hK ↦ (hcomp K hK).2.2)
  refine ⟨φ, fun x ↦ (W x).1, hφ, contDiffOn_univ.mp hc2_v, fun K hK ↦ ?_⟩
  exact ⟨(hcomp K hK).1, (hcomp K hK).2.1.congr_right fun x _ ↦ (hdv x (mem_univ x)).symm,
    ((hcomp K hK).2.2.congr_right fun x _ ↦ (hddv x (mem_univ x)).symm).congr
      (Eventually.of_forall fun k x _ ↦ by linarith [hode (φ k) x])⟩

/-- **1D elliptic `C^2_loc` compactness on `(0, ∞)`**. -/
theorem exists_subseq_c2_tendsto_Ici {u : ℕ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hc2 : ∀ n, ContDiffOn ℝ 2 (u n) (Ici 0))
    (hode : ∀ n, ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv (u n)) x = f n x)
    (hbound_u : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc 0 R, |u n x| ≤ M)
    (hbound_f : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc 0 R, |f n x| ≤ M)
    (hcont_f : ∀ n, ContinuousOn (f n) (Ici 0))
    (hequi_f : ∀ R > 0, EquicontinuousOn f (Icc 0 R)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧ ContDiffOn ℝ 2 v (Ici 0) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Ici 0 →
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop K ∧
        TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Ici 0))
          (derivWithin v (Ici 0)) atTop K ∧
        TendstoUniformlyOn (fun k ↦ -f (φ k)) (fun x ↦ derivWithin
          (derivWithin v (Ici 0)) (Ici 0) x) atTop K := by
  let u' : ℕ → ℝ → ℝ := fun n ↦ derivWithin (u n) (Ici 0)
  let U : ℕ → C(Ici (0 : ℝ), ℝ × ℝ × ℝ) := fun n ↦
    ⟨fun x ↦ (u n x, u' n x, -f n x), by
      refine Continuous.prodMk ((hc2 n).continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ x.2) ?_
      refine Continuous.prodMk (((hc2 n).continuousOn_derivWithin (uniqueDiffOn_Ici 0)
        (by norm_num)).comp_continuous continuous_subtype_val fun x ↦ x.2) ?_
      exact ((hcont_f n).comp_continuous continuous_subtype_val fun x ↦ x.2).neg⟩
  have hu_d1 : ∀ n, ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (u n) (u' n x) (Ici 0) x := fun n x hx ↦
    ((hc2 n).differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hu_d2 : ∀ n, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (u' n) (-f n x) x := fun n x hx ↦ by
    have hcongr : u' n =ᶠ[𝓝 x] deriv (u n) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
    exact ((hasDerivAt_deriv_of_contDiffOn_mem_interior (hc2 n)
      (by rwa [interior_Ici])).2.congr_of_eventuallyEq hcongr).congr_deriv
      (by linarith [hode n x hx])
  have hu_d2_Icc : ∀ n, ∀ R > 0, ∀ x ∈ Icc 0 R, HasDerivWithinAt (u' n) (-f n x) (Icc 0 R) x :=
    fun n R hR x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (((hc2 n).continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).mono
        Icc_subset_Ici_self)
      ((hcont_f n).mono Icc_subset_Ici_self).neg (fun y hy ↦ hu_d2 n y hy.1) hx
  have hbdd_du : ∀ R > 0, ∃ M, ∀ n, ∀ x ∈ Icc 0 R, |u' n x| ≤ M := fun R hR ↦ by
    obtain ⟨M₀, hM₀⟩ := hbound_u R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    refine ⟨2 * M₀ / (R - 0) + M₂ * (R - 0),
      deriv_bound_Icc hR (fun n ↦ (hc2 n).continuousOn.mono Icc_subset_Ici_self)
        (fun n t ht ↦ (hu_d1 n t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
        (fun n ↦ hu_d2_Icc n R hR) hM₀ hM₂⟩
  have h_equi : Equicontinuous (fun n (x : Ici (0 : ℝ)) ↦ U n x) := fun ⟨x, hx0⟩ ↦ by
    let R : ℝ := x + 1
    have hR : 0 < R := by dsimp [R]; linarith [mem_Ici.mp hx0]
    obtain ⟨M₁, hM₁⟩ := hbdd_du R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 0 ⟨le_rfl, hR.le⟩)
    have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 0 ⟨le_rfl, hR.le⟩)
    have hx_Icc : x ∈ Icc 0 R := ⟨hx0, by dsimp [R]; linarith⟩
    have hf_eq := hequi_f R hR x hx_Icc
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δf, hδf_pos, hδf⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hf_eq {p | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε))
    let δ : ℝ := min 1 (min δf (ε / (max M₁ M₂ + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (lt_min hδf_pos (div_pos hε (by positivity)))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    refine eventually_of_mem (Metric.ball_mem_nhds (⟨x, hx0⟩ : Ici (0 : ℝ)) hδ_pos)
      fun ⟨y, hy0⟩ hy n ↦ ?_
    have hy_dist : |y - x| < δ := by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
    have hy_Icc : y ∈ Icc 0 R := ⟨hy0, by dsimp [R]; linarith [(abs_lt.mp hy_dist).2]⟩
    have h1_lt : |u n y - u n x| < ε := by
      have hmvt := (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hu_d1 n t (mem_Ici.mpr (mem_Icc.mp ht).1)).mono Icc_subset_Ici_self)
        (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM₁ n t ht) hx_Icc hy_Icc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact lip_lt_eps_of_bound hM1_nn hM2_nn hε
        ((min_le_right _ _).trans (min_le_right _ _)) hy_dist hmvt
    have h2_lt : |u' n y - u' n x| < ε := by
      have hmvt := (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ hu_d2_Icc n R hR t ht)
        (fun t ht ↦ by rw [Real.norm_eq_abs, abs_neg]; exact hM₂ n t ht) hx_Icc hy_Icc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact lip_lt_eps_of_bound hM2_nn hM1_nn hε
        ((min_le_right _ _).trans ((min_le_right _ _).trans_eq (by rw [max_comm]))) hy_dist hmvt
    have h3_lt : |-f n y - -f n x| < ε := by
      have hy_ball : y ∈ Metric.ball x δf ∩ Icc 0 R :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq]
            exact hy_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hy_Icc⟩
      have h : |f n x - f n y| < ε := by simpa [Real.dist_eq] using hδf hy_ball n
      rw [show |-f n y - -f n x| = |f n x - f n y| by rw [neg_sub_neg]]
      exact h
    dsimp only [U, ContinuousMap.coe_mk]
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ⟨by rwa [abs_sub_comm], ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩
  have h_pt : ∀ x : Ici (0 : ℝ), IsCompact (closure (range fun n ↦ U n x)) := fun ⟨x, hx0⟩ ↦ by
    let R : ℝ := x + 1
    have hR : 0 < R := by dsimp [R]; linarith [mem_Ici.mp hx0]
    have hx : x ∈ Icc 0 R := ⟨hx0, by dsimp [R]; linarith⟩
    obtain ⟨M₀, hM₀⟩ := hbound_u R hR
    obtain ⟨M₁, hM₁⟩ := hbdd_du R hR
    obtain ⟨M₂, hM₂⟩ := hbound_f R hR
    let M : ℝ := max (max (max M₀ M₁) M₂) 0
    refine (isCompact_closedBall (0 : ℝ × ℝ × ℝ) M).of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.mpr fun n ↦ ?_) Metric.isClosed_closedBall)
    dsimp only [U, ContinuousMap.coe_mk]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Prod.norm_def,
      max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    exact ⟨(hM₀ n x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))), ⟨(hM₁ n x hx).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))),
      (hM₂ n x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  let _ : HemicompactSpace (Ici (0 : ℝ)) := isClosed_Ici.hemicompactSpace
  obtain ⟨φ, hφ, W, hlim⟩ := PaperLib.ContinuousMap.exists_subseq_tendsto_of_equicontinuousOn
    (u := U) (fun K _ ↦ h_equi.equicontinuousOn K) h_pt
  let v : ℝ → ℝ := fun x ↦ (W ⟨max x 0, le_max_right _ _⟩).1
  let v₁ : ℝ → ℝ := fun x ↦ (W ⟨max x 0, le_max_right _ _⟩).2.1
  let v₂ : ℝ → ℝ := fun x ↦ (W ⟨max x 0, le_max_right _ _⟩).2.2
  have hv_cont : Continuous v :=
    continuous_fst.comp (W.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))
  have hv₁_cont : Continuous v₁ := continuous_fst.comp
    (continuous_snd.comp (W.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)))
  have hv₂_cont : Continuous v₂ := continuous_snd.comp
    (continuous_snd.comp (W.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)))
  have hcomp : ∀ K : Set ℝ, IsCompact K → K ⊆ Ici 0 →
      TendstoUniformlyOn (fun k x ↦ u (φ k) x) v atTop K ∧
      TendstoUniformlyOn (fun k x ↦ u' (φ k) x) v₁ atTop K ∧
      TendstoUniformlyOn (fun k x ↦ -f (φ k) x) v₂ atTop K := fun K hK hK0 ↦ by
    let K' : Set (Ici (0 : ℝ)) := Subtype.val ⁻¹' K
    have hK'_comp : IsCompact K' :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage hK
    have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim) K' hK'_comp
    have hpull : ∀ {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
        (hsub : TendstoUniformlyOn (fun k (z : Ici (0 : ℝ)) ↦ G k z.1)
          (fun z ↦ g z.1) atTop K'), TendstoUniformlyOn G g atTop K := fun hsub ↦ by
      rw [Metric.tendstoUniformlyOn_iff] at hsub ⊢
      intro ε hε
      filter_upwards [hsub ε hε] with k hk x hx using hk ⟨x, hK0 hx⟩ hx
    refine ⟨hpull ?_, hpull ?_, hpull ?_⟩
    · refine (uniformContinuous_fst.comp_tendstoUniformlyOn hU).congr_right fun z _ ↦ ?_
      dsimp only [Function.comp_def, v]
      exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.1) (congrArg W (Subtype.ext (max_eq_left z.2).symm))
    · refine ((uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformlyOn
        hU).congr_right fun z _ ↦ ?_
      dsimp only [Function.comp_def, v₁]
      exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (congrArg W (Subtype.ext (max_eq_left z.2).symm))
    · refine ((uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformlyOn
        hU).congr_right fun z _ ↦ ?_
      dsimp only [Function.comp_def, v₂]
      exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (congrArg W (Subtype.ext (max_eq_left z.2).symm))
  obtain ⟨hc2_Ioi, hdv_Ioi, _⟩ := tendsto_c2_of_compact_converge isOpen_Ioi hv₂_cont.continuousOn
    (fun k x hx ↦ (hu_d1 (φ k) x hx.le).hasDerivAt (Ici_mem_nhds hx))
    (fun k x hx ↦ hu_d2 (φ k) x hx)
    (fun K hK hKc ↦ (hcomp K hKc (hK.trans Ioi_subset_Ici_self)).1)
    (fun K hK hKc ↦ (hcomp K hKc (hK.trans Ioi_subset_Ici_self)).2.1)
    (fun K hK hKc ↦ (hcomp K hKc (hK.trans Ioi_subset_Ici_self)).2.2)
  have hloc2 : TendstoLocallyUniformlyOn (fun k ↦ u' (φ k)) v₁ atTop (Ioi 0) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr
      fun K hKc hKs ↦ (hcomp K hKs (hKc.trans Ioi_subset_Ici_self)).2.1
  have hloc3 : TendstoLocallyUniformlyOn (fun k ↦ -f (φ k)) v₂ atTop (Ioi 0) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr
      fun K hKc hKs ↦ (hcomp K hKs (hKc.trans Ioi_subset_Ici_self)).2.2
  have hd1_Ici : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt v (v₁ x) (Ici 0) x := fun x hx ↦ by
    let R : ℝ := x + 1
    have hxR : x < R := by dsimp [R]; linarith
    have hd_Icc := TauCeti.hasDerivWithinAt_Icc_of_continuousOn (a := 0) (b := R)
      hv_cont.continuousOn hv₁_cont.continuousOn
      (fun y hy ↦ (hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi hloc2
        (Eventually.of_forall fun k z hz ↦ (hu_d1 (φ k) z hz.le).hasDerivAt (Ici_mem_nhds hz))
        (fun z hz ↦ ((hcomp {z} isCompact_singleton
          (singleton_subset_iff.mpr hz.le)).1).tendsto_at (mem_singleton z)) hy.1))
      ⟨hx, hxR.le⟩
    exact hd_Icc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio R, isOpen_Iio, hxR, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  have hd2_Ici : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt v₁ (v₂ x) (Ici 0) x := fun x hx ↦ by
    let R : ℝ := x + 1
    have hxR : x < R := by dsimp [R]; linarith
    have hd_Icc := TauCeti.hasDerivWithinAt_Icc_of_continuousOn (a := 0) (b := R)
      hv₁_cont.continuousOn hv₂_cont.continuousOn
      (fun y hy ↦ hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi hloc3
        (Eventually.of_forall fun k z hz ↦ hu_d2 (φ k) z hz)
        (fun z hz ↦ ((hcomp {z} isCompact_singleton
          (singleton_subset_iff.mpr hz.le)).2.1).tendsto_at (mem_singleton z)) hy.1)
      ⟨hx, hxR.le⟩
    exact hd_Icc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio R, isOpen_Iio, hxR, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  have hdv_eq : ∀ x ∈ Ici (0 : ℝ), derivWithin v (Ici 0) x = v₁ x := fun x hx ↦
    (hd1_Ici x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hddv_eq : ∀ x ∈ Ici (0 : ℝ), derivWithin (derivWithin v (Ici 0)) (Ici 0) x = v₂ x :=
    fun x hx ↦ ((hd2_Ici x hx).congr (fun y hy ↦ hdv_eq y hy) (hdv_eq x hx)).derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  have hc2_v : ContDiffOn ℝ 2 v (Ici 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun x hx ↦ (hd1_Ici x hx).differentiableWithinAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun x hx ↦ ((hd2_Ici x hx).congr hdv_eq (hdv_eq x hx)).differentiableWithinAt,
      hv₂_cont.continuousOn.congr hddv_eq⟩
  exact ⟨φ, v, hφ, hc2_v, fun K hK hK0 ↦ ⟨(hcomp K hK hK0).1,
    (hcomp K hK hK0).2.1.congr_right fun x hx ↦ (hdv_eq x (hK0 hx)).symm,
    (hcomp K hK hK0).2.2.congr_right fun x hx ↦ (hddv_eq x (hK0 hx)).symm⟩⟩

/-- **1D maximum / comparison principle on `[a, b]`**. -/
theorem nonpos_of_second_deriv_ge_mul_on_Icc {a b : ℝ} {w c : ℝ → ℝ} (hab : a ≤ b)
    (hc2 : ContDiffOn ℝ 2 w (Icc a b))
    (hc_pos : ∀ x ∈ Ioo a b, 0 < c x)
    (hineq : ∀ x ∈ Ioo a b, c x * w x ≤ deriv (deriv w) x)
    (ha : w a ≤ 0) (hb : w b ≤ 0) : ∀ x ∈ Icc a b, w x ≤ 0 := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc2.continuousOn
  intro x hx
  have hle : w x ≤ w x₀ := hmax hx
  by_cases hbd : x₀ = a ∨ x₀ = b
  · rcases hbd with rfl | rfl <;> linarith
  · push Not at hbd
    have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀.1 hbd.1.symm, lt_of_le_of_ne hx₀.2 hbd.2⟩
    have hloc : IsLocalMax w x₀ :=
      eventually_of_mem (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2) fun y hy ↦ hmax hy
    have hdd : deriv (deriv w) x₀ ≤ 0 :=
      TauCeti.deriv_deriv_nonpos_of_isLocalMax (hc2.continuousOn.continuousAt
        (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)) hloc
    have hcw : c x₀ * w x₀ ≤ 0 := (hineq x₀ hx₀_Ioo).trans hdd
    have hw0 : w x₀ ≤ 0 := nonpos_of_mul_nonpos_right hcw (hc_pos x₀ hx₀_Ioo)
    linarith

/-- **1D comparison principle on `[0, ∞)`**. -/
theorem nonpos_of_second_deriv_ge_mul_on_Ici {w c : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 w (Ici 0))
    (hc_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < c x)
    (hineq : ∀ x ∈ Ioi (0 : ℝ), c x * w x ≤ deriv (deriv w) x)
    (h0 : w 0 ≤ 0) (htop : ∀ ε > 0, ∀ᶠ x in atTop, w x ≤ ε) :
    ∀ x ∈ Ici (0 : ℝ), w x ≤ 0 := by
  intro x hx
  by_contra hpos; rw [not_le] at hpos
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_gt_atTop x).and (htop (w x / 2) (by linarith)))
  have hR_pos : 0 ≤ R := hx.trans (hR R le_rfl).1.le
  have hsub := nonpos_of_second_deriv_ge_mul_on_Icc (w := fun t ↦ w t - w x / 2) (c := c) hR_pos
    (hc2.mono Icc_subset_Ici_self |>.sub contDiffOn_const) (fun t ht ↦ hc_pos t ht.1)
    (fun t ht ↦ by
      have hd_eq : deriv (deriv (fun r ↦ w r - w x / 2)) t = deriv (deriv w) t := by
        have h1 : deriv (fun r ↦ w r - w x / 2) = deriv w := by ext r; simp
        rw [h1]
      rw [hd_eq]; linarith [hineq t ht.1, mul_pos (hc_pos t ht.1) (by linarith : 0 < w x / 2)])
    (by linarith) (by linarith [(hR R le_rfl).2]) x ⟨hx, (hR R le_rfl).1.le⟩
  linarith

/-- **Strong maximum principle for `-u'' + λ u = ρ u^(p - 1)` on `[a, b]`**. -/
theorem eq_zero_or_pos_of_nls_ode_Icc {p lam rho a b : ℝ} (hp : 2 < p) (hab : a < b)
    {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ u x)
    (hode : ∀ x ∈ Ioo a b, -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    (∀ x ∈ Icc a b, u x = 0) ∨ (∀ x ∈ Ioo a b, 0 < u x) := by
  by_cases hex : ∃ x₀ ∈ Ioo a b, u x₀ = 0
  · left
    obtain ⟨x₀, hx₀, hu0⟩ := hex
    have hmin : IsLocalMin u x₀ :=
      eventually_of_mem (Icc_mem_nhds hx₀.1 hx₀.2) fun y hy ↦ hu0.symm ▸ hnn y hy
    have hdu0 : derivWithin u (Icc a b) x₀ = 0 := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2)]; exact hmin.deriv_eq_zero
    have h0_d : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x₀ = 0 :=
      (hasDerivWithinAt_const x₀ (Icc a b) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc hab x₀ (Ioo_subset_Icc_self hx₀))
    have heq := eqOn_Icc_of_nls_ode hp hab hnn (fun _ _ ↦ le_rfl) hc2 contDiffOn_const hode
      (fun _ _ ↦ by simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]) (Ioo_subset_Icc_self hx₀)
      hu0 (by rw [hdu0, h0_d])
    exact fun x hx ↦ heq hx
  · right; push Not at hex
    exact fun x hx ↦ lt_of_le_of_ne (hnn x (Ioo_subset_Icc_self hx)) (Ne.symm (hex x hx))

/-- **Strong maximum principle for `-u'' + λ u = ρ u^(p - 1)` on `[0, ∞)`**. -/
theorem eq_zero_or_pos_of_nls_ode_Ici {p lam rho : ℝ} (hp : 2 < p)
    {u : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 u (Ici 0)) (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ u x)
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1)) :
    (∀ x ∈ Ici (0 : ℝ), u x = 0) ∨ (∀ x ∈ Ioi (0 : ℝ), 0 < u x) := by
  by_cases hex : ∃ x₀ ∈ Ioi (0 : ℝ), u x₀ = 0
  · left
    obtain ⟨x₀, hx₀, hu0⟩ := hex
    intro x hx
    let B : ℝ := max x (x₀ + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le (by linarith [mem_Ioi.mp hx₀]) (le_max_right _ _)
    rcases eq_zero_or_pos_of_nls_ode_Icc (a := 0) (b := B) hp hB_pos
        (hc2.mono Icc_subset_Ici_self) (fun t ht ↦ hnn t ht.1) (fun t ht ↦ hode t ht.1) with
      hzero | hpos
    · exact hzero x ⟨hx, le_max_left _ _⟩
    · exact absurd hu0 (hpos x₀ ⟨hx₀, lt_of_lt_of_le (lt_add_one x₀) (le_max_right _ _)⟩).ne'
  · right; push Not at hex
    exact fun x hx ↦ lt_of_le_of_ne (hnn x hx.le) (Ne.symm (hex x hx))

/-- Nontrivial witness: for `p = 4`, `λ = 1`, `ρ = 1`, `ODE.nlsSoliton 1 1 4` is a `C^2` strictly
positive, exponentially decaying, zero-energy `H^1(ℝ)` solution of `-u'' + u = u^3` with
`u'(0) = 0`. -/
theorem exists_nlsSoliton_witness :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧
      (∀ x, -deriv (deriv u) x + 1 * u x = 1 * (u x) ^ ((4 : ℝ) - 1)) ∧
      Tendsto u atTop (𝓝 0) ∧ deriv u 0 = 0 ∧
      nlsEnergy 1 1 4 (u 0) (deriv u 0) = 0 ∧
      MemLp u 2 volume ∧ MemLp (deriv u) 2 volume :=
  ⟨nlsSoliton 1 1 4, (contDiff_nlsSoliton 1 1 4).of_le le_top,
    nlsSoliton_pos (by norm_num) one_pos one_pos,
    nlsSoliton_ode (by norm_num) one_pos one_pos,
    tendsto_nlsSoliton_atTop (by norm_num) one_pos one_pos,
    deriv_nlsSoliton_zero (by norm_num) one_pos,
    nlsSoliton_energy_zero (by norm_num) one_pos one_pos 0,
    memLp_nlsSoliton_two (by norm_num) one_pos one_pos,
    memLp_deriv_nlsSoliton_two (by norm_num) one_pos one_pos⟩

end CompactnessAndMaximumPrinciple

end ODE
