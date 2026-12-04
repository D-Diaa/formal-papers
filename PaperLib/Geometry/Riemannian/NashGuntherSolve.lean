/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.NashGuntherEst
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Günther Elliptic-Perturbation Solver for Spherical Isometric Deformations

This file proves the core nonlinear PDE step of Günther's (1989) simplification of Nash's smooth
isometric embedding theorem: given a smooth bounded free map `u₀ : E → ℝ^{q₀}` with smooth
bounded right-inverse fields `(E₁, E₂)` and an extra positive constant coordinate `c₀ > 0`, any
sufficiently `C^{n + 5}`-small symmetric smooth metric perturbation `h` supported in the unit
closed ball admits a smooth `C^1`-small perturbation `v : E → ℝ^{q₀ + 1}` solving both the exact
spherical constraint `‖(u₀, c₀) + v‖² = ‖(u₀, c₀)‖²` and the exact induced-metric equation
`⟨∂_i((u₀, c₀) + v), ∂_j((u₀, c₀) + v)⟩ = ⟨∂_i u₀, ∂_j u₀⟩ + h_{ij}`.

## Main declarations

* `exists_gunther_spherical_perturbation`: main Günther spherical isometric perturbation theorem.
-/

public section
noncomputable section

namespace TauCeti

open MeasureTheory Filter Module Topology ContinuousLinearMap TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace FourierTransform LineDeriv Laplacian
open scoped Real ContDiff

section PrivateUtilities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def smulBdd (s : ℕ) {f : E → ℝ} (hf : BoundedSmooth f) :
    H^{(s : ℝ)}(E, ℂ) →L[ℂ] H^{(s : ℝ)}(E, ℂ) :=
  smulSmoothH s hf.hasTemperateGrowth_ofReal (hf.iteratedFDeriv_ofReal_bdd s)

private theorem toDistr_smulBdd (s : ℕ) {f : E → ℝ} (hf : BoundedSmooth f)
    (u : H^{(s : ℝ)}(E, ℂ)) :
    (smulBdd s hf u).toDistr =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (f x : ℂ)) u.toDistr :=
  toDistr_smulSmoothH s hf.hasTemperateGrowth_ofReal (hf.iteratedFDeriv_ofReal_bdd s) u

private theorem toDistr_copy' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    (f.copy t h).toDistr = f.toDistr := by
  subst h; exact BesselPotentialSpace.toDistr_copy f rfl

private theorem toDistr_sum_H {ι : Type*} {s : ℝ} (t : Finset ι) (f : ι → H^{s}(E, ℂ)) :
    (∑ i ∈ t, f i).toDistr = ∑ i ∈ t, (f i).toDistr := by
  classical
  induction t using Finset.induction with
  | empty => simp [BesselPotentialSpace.toDistr_zero]
  | @insert a t ha ih => simp [Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih]

private theorem lp_eq_of_toDistr_eq {f g : Lp ℂ 2 (volume : Measure E)}
    (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g := by
  have h' : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm f =
      (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm g :=
    BesselPotentialSpace.ext (by
      simpa [BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply] using h)
  exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm.injective h'

private theorem toLpZeroH_zero (u : H^{0}(E, ℂ)) : toLpZeroH le_rfl u = u.toLp := by
  refine lp_eq_of_toDistr_eq ?_
  rw [toDistr_toLpZeroH]; simp

private theorem toLpZeroH_eq_inc_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    toLpZeroH hs u = (BesselPotentialSpace.inclusion (r := 0) hs u).toLp := by
  rw [← toLpZeroH_zero]; exact toLpZeroH_eq_of_toDistr_eq hs le_rfl (by simp)

private theorem le_of_ae_le_of_continuous {f : E → ℝ} {B : ℝ} (hf : Continuous f)
    (hae : ∀ᵐ x ∂(volume : Measure E), f x ≤ B) : ∀ x : E, f x ≤ B := by
  intro x; by_contra! hx
  have hpos : 0 < (volume : Measure E) {y : E | B < f y} :=
    (isOpen_lt continuous_const hf).measure_pos volume ⟨x, hx⟩
  have hzero : (volume : Measure E) {y : E | B < f y} = 0 := by
    simpa using ae_iff.mp (hae.mono fun y hy ↦ not_lt.mpr hy)
  exact hpos.ne' hzero

private theorem eq_of_ae_eq_of_continuous {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[volume] g) : ∀ x : E, f x = g x := by
  intro x
  have hle : |f x - g x| ≤ 0 :=
    le_of_ae_le_of_continuous (hf.sub hg).abs (hae.mono fun y hy ↦ by simp [hy]) x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private theorem norm_mulH_sub_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    {C : ℝ} (hC : ∀ u v : H^{s}(E, ℂ), ‖mulH hs u v‖ ≤ C * ‖u‖ * ‖v‖)
    (a b a' b' : H^{s}(E, ℂ)) :
    ‖mulH hs a b - mulH hs a' b'‖ ≤ C * ‖a - a'‖ * ‖b‖ + C * ‖a'‖ * ‖b - b'‖ := by
  have heq : mulH hs a b - mulH hs a' b' = mulH hs (a - a') b + mulH hs a' (b - b') := by
    rw [mulH_sub_left, mulH_sub_right]; abel
  rw [heq]; exact (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))

private theorem norm_lineDerivH_basis_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (s : ℝ) (i : Fin n) (u : H^{s}(E, ℂ)) :
    ‖lineDerivH s (b i) u‖ ≤ 2 * π * ‖u‖ := by
  simpa [b.orthonormal.1 i] using norm_lineDerivH_le s (b i) u

private theorem smulBdd_zero_ae {s0 : ℕ} {g : E → ℝ} (hg : BoundedSmooth g)
    {w : H^{(s0 : ℝ)}(E, ℂ)} {fw : E → ℝ}
    (hfw : ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) w).toLp : E → ℂ)
      =ᵐ[volume] fun x ↦ (fw x : ℂ)) :
    ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
        (smulBdd s0 hg w)).toLp : E → ℂ) =ᵐ[volume] fun x ↦ ((g x * fw x : ℝ) : ℂ) := by
  let w0 : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) w
  have hEq : BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) (smulBdd s0 hg w) =
      (smulBdd 0 hg (w0.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp) :=
    BesselPotentialSpace.ext (by simp [w0, toDistr_smulBdd])
  rw [hEq]
  filter_upwards [toLp_smulSmoothH_zero_ae hg.hasTemperateGrowth_ofReal
    (hg.iteratedFDeriv_ofReal_bdd 0) w0, hfw] with x hx hfx
  dsimp only [smulBdd]; rw [hx, hfx, Complex.ofReal_mul]

private theorem sum_toLp_ae {ι : Type*} (t : Finset ι) (u : ι → H^{0}(E, ℂ)) (f : ι → E → ℂ)
    (hf : ∀ k ∈ t, ((u k).toLp : E → ℂ) =ᵐ[volume] f k) :
    (((∑ k ∈ t, u k).toLp : E → ℂ)) =ᵐ[volume] fun x ↦ ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction with
  | empty =>
    exact (Lp.coeFn_zero ℂ 2 (volume : Measure E)).mono fun x hx ↦ by
      rw [Finset.sum_empty, BesselPotentialSpace.toLp_zero]; exact hx.trans (by simp)
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, BesselPotentialSpace.toLp_add]
    filter_upwards [Lp.coeFn_add (u k).toLp (∑ m ∈ t, u m).toLp,
      hf k (Finset.mem_insert_self k t),
      ih (fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))] with x hadd hk' ht'
    simp only [Pi.add_apply, Finset.sum_insert hk] at hadd ⊢; rw [hadd, hk', ht']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_fderiv_apply_symm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have h1 : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y ↦
    (hg.differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hev : ∀ p q : E, fderiv ℝ (fun y ↦ fderiv ℝ g y q) x p = fderiv ℝ (fderiv ℝ g) x p q :=
    fun p q ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L p)
      ((ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x h2).fderiv
  rw [hev v w, hev w v, second_derivative_symmetric h1 h2 v w]

end PrivateUtilities

/-! ### Fixed Point, `C^∞` Bootstrap, and Classical Perturbation Solver -/

section GuntherSolver

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First `q₀` coordinates of the Günther fixed-point map at Sobolev order `s ≥ finrank E + 5`. -/
private def guntherOldStep {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    (s : ℕ) (hs5 : Module.finrank ℝ E + 5 ≤ s)
    (hH : Fin n → Fin n → H^{(s : ℝ)}(E, ℂ))
    (v : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ)) (a : Fin q₀) : H^{(s : ℝ)}(E, ℂ) :=
  (∑ j : Fin n,
      smulBdd s (hE₁ j a)
        (-guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s)) j v)) +
    ∑ i : Fin n, ∑ j : Fin n,
      smulBdd s (hE₂ i j a)
        (((1 / 2 : ℝ) : ℂ) •
          (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s)) i j v -
            hH i j))

/-- Last (spherical) coordinate of the Günther fixed-point map at order `s ≥ finrank E + 5`. -/
private def guntherLastStep {q₀ : ℕ} (u₀ : E → Fin q₀ → ℝ)
    (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a)) (c₀ : ℝ)
    (s : ℕ) (hs5 : Module.finrank ℝ E + 5 ≤ s)
    (vOld : Fin q₀ → H^{(s : ℝ)}(E, ℂ))
    (v : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ)) : H^{(s : ℝ)}(E, ℂ) :=
  -((((c₀⁻¹ : ℝ) : ℂ)) •
    ((∑ a : Fin q₀, smulBdd s (hu₀ a) (vOld a)) +
      (((1 / 2 : ℝ) : ℂ)) •
        ∑ a : Fin (q₀ + 1),
          mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s)) (v a) (v a)))

/-- Full Gauss–Seidel Günther fixed-point map on `H^s(E, ℂ)^{q₀ + 1}`. -/
private def guntherMap {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a)) (c₀ : ℝ)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    (s : ℕ) (hs5 : Module.finrank ℝ E + 5 ≤ s)
    (hH : Fin n → Fin n → H^{(s : ℝ)}(E, ℂ))
    (v : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ)) : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ) :=
  let vOld := guntherOldStep b E₁ E₂ hE₁ hE₂ s hs5 hH v
  Fin.snoc vOld (guntherLastStep u₀ hu₀ c₀ s hs5 vOld v)

private theorem toDistr_guntherOldStep_congr {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    {s₁ s₂ : ℕ} (hs₁ : Module.finrank ℝ E + 5 ≤ s₁) (hs₂ : Module.finrank ℝ E + 5 ≤ s₂)
    {hH₁ : Fin n → Fin n → H^{(s₁ : ℝ)}(E, ℂ)} {hH₂ : Fin n → Fin n → H^{(s₂ : ℝ)}(E, ℂ)}
    (hh : ∀ i j, (hH₁ i j).toDistr = (hH₂ i j).toDistr)
    {v₁ : Fin (q₀ + 1) → H^{(s₁ : ℝ)}(E, ℂ)} {v₂ : Fin (q₀ + 1) → H^{(s₂ : ℝ)}(E, ℂ)}
    (hv : ∀ a, (v₁ a).toDistr = (v₂ a).toDistr) (a : Fin q₀) :
    (guntherOldStep b E₁ E₂ hE₁ hE₂ s₁ hs₁ hH₁ v₁ a).toDistr =
      (guntherOldStep b E₁ E₂ hE₁ hE₂ s₂ hs₂ hH₂ v₂ a).toDistr := by
  unfold guntherOldStep
  simp only [BesselPotentialSpace.toDistr_add, toDistr_sum_H, toDistr_smulBdd,
    BesselPotentialSpace.toDistr_neg, BesselPotentialSpace.toDistr_smul,
    BesselPotentialSpace.toDistr_sub]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toDistr_guntherPhi_congr b _ _ j hv]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toDistr_guntherR_congr b _ _ i j hv, hh i j]

private theorem toDistr_guntherMap_congr {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a)) (c₀ : ℝ)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    {s₁ s₂ : ℕ} (hs₁ : Module.finrank ℝ E + 5 ≤ s₁) (hs₂ : Module.finrank ℝ E + 5 ≤ s₂)
    {hH₁ : Fin n → Fin n → H^{(s₁ : ℝ)}(E, ℂ)} {hH₂ : Fin n → Fin n → H^{(s₂ : ℝ)}(E, ℂ)}
    (hh : ∀ i j, (hH₁ i j).toDistr = (hH₂ i j).toDistr)
    {v₁ : Fin (q₀ + 1) → H^{(s₁ : ℝ)}(E, ℂ)} {v₂ : Fin (q₀ + 1) → H^{(s₂ : ℝ)}(E, ℂ)}
    (hv : ∀ a, (v₁ a).toDistr = (v₂ a).toDistr) (a : Fin (q₀ + 1)) :
    (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s₁ hs₁ hH₁ v₁ a).toDistr =
      (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s₂ hs₂ hH₂ v₂ a).toDistr := by
  refine Fin.lastCases ?_ ?_ a
  · simp only [guntherMap, Fin.snoc_last]
    unfold guntherLastStep
    simp only [BesselPotentialSpace.toDistr_neg, BesselPotentialSpace.toDistr_smul,
      BesselPotentialSpace.toDistr_add, toDistr_sum_H, toDistr_smulBdd]
    refine congrArg Neg.neg (congrArg ((((c₀⁻¹ : ℝ) : ℂ)) • ·) (congrArg₂ HAdd.hAdd ?_ ?_))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toDistr_guntherOldStep_congr b E₁ E₂ hE₁ hE₂ hs₁ hs₂ hh hv k]
    · refine congrArg ((((1 / 2 : ℝ) : ℂ)) • ·) ?_
      exact Finset.sum_congr rfl fun k _ ↦ toDistr_mulH_congr _ _ (hv k) (hv k)
  · intro a'
    simp only [guntherMap, Fin.snoc_castSucc]
    exact toDistr_guntherOldStep_congr b E₁ E₂ hE₁ hE₂ hs₁ hs₂ hh hv a'

private theorem isRealDistr_guntherMap {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a)) (c₀ : ℝ)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    (s : ℕ) (hs5 : Module.finrank ℝ E + 5 ≤ s)
    {hH : Fin n → Fin n → H^{(s : ℝ)}(E, ℂ)} (hh : ∀ i j, IsRealDistr (hH i j).toDistr)
    {v : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ)} (hv : ∀ a, IsRealDistr (v a).toDistr) :
    ∀ a, IsRealDistr (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s hs5 hH v a).toDistr := by
  have hold : ∀ a : Fin q₀, IsRealDistr (guntherOldStep b E₁ E₂ hE₁ hE₂ s hs5 hH v a).toDistr := by
    intro a
    unfold guntherOldStep
    rw [BesselPotentialSpace.toDistr_add, toDistr_sum_H, toDistr_sum_H]
    refine IsRealDistr.add (isRealDistr_sum _ fun j _ ↦ ?_) (isRealDistr_sum _ fun i _ ↦ ?_)
    · rw [toDistr_smulBdd, BesselPotentialSpace.toDistr_neg]
      exact (isRealDistr_guntherPhi b _ j hv).neg.smulLeftCLM_ofReal (hE₁ j a).hasTemperateGrowth
    · rw [toDistr_sum_H]
      refine isRealDistr_sum _ fun j _ ↦ ?_
      rw [toDistr_smulBdd, BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_sub]
      exact (((isRealDistr_guntherR b _ i j hv).sub (hh i j)).ofReal_smul _).smulLeftCLM_ofReal
        (hE₂ i j a).hasTemperateGrowth
  intro a
  refine Fin.lastCases ?_ (fun a' ↦ by simp only [guntherMap, Fin.snoc_castSucc]; exact hold a') a
  simp only [guntherMap, Fin.snoc_last]
  unfold guntherLastStep
  rw [BesselPotentialSpace.toDistr_neg, BesselPotentialSpace.toDistr_smul,
    BesselPotentialSpace.toDistr_add, toDistr_sum_H, BesselPotentialSpace.toDistr_smul,
    toDistr_sum_H]
  refine ((IsRealDistr.add (isRealDistr_sum _ fun k _ ↦ ?_)
    ((isRealDistr_sum _ fun k _ ↦ (hv k).mulH _ (hv k)).ofReal_smul _)).ofReal_smul _).neg
  rw [toDistr_smulBdd]
  exact (hold k).smulLeftCLM_ofReal (hu₀ k).hasTemperateGrowth

/-- One order-independent `H^s → H^{s+1}` bootstrap step for a fixed point of `guntherMap`. -/
private theorem bootstrap_step {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    {Mu0 : Fin q₀ → ℝ} (hMu0_nn : ∀ a, 0 ≤ Mu0 a) (hMu0 : ∀ a x, ‖(u₀ x a : ℂ)‖ ≤ Mu0 a)
    {ME1 : Fin n → Fin q₀ → ℝ} (hME1_nn : ∀ j a, 0 ≤ ME1 j a)
    (hME1 : ∀ j a x, ‖(E₁ j x a : ℂ)‖ ≤ ME1 j a)
    {ME2 : Fin n → Fin n → Fin q₀ → ℝ} (hME2_nn : ∀ i j a, 0 ≤ ME2 i j a)
    (hME2 : ∀ i j a x, ‖(E₂ i j x a : ℂ)‖ ≤ ME2 i j a)
    {D : ℝ} (hD : 0 ≤ D)
    (hsmall : (((1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a) *
        ((∑ a : Fin q₀, ∑ j : Fin n, ME1 j a) * Real.sqrt n +
          (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ME2 i j a) * (1 / 2 : ℝ) *
            (2 * (1 + Real.sqrt n) + 4 * (n : ℝ))) + c₀⁻¹) * D) ≤ 1 / 2)
    {s : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s)
    (hH_s : Fin n → Fin n → H^{(s : ℝ)}(E, ℂ))
    (hH_succ : Fin n → Fin n → H^{((s + 1 : ℕ) : ℝ)}(E, ℂ))
    (hh_eq : ∀ i j, (hH_s i j).toDistr = (hH_succ i j).toDistr)
    (v : Fin (q₀ + 1) → H^{(s : ℝ)}(E, ℂ))
    (hfix : guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s hs5 hH_s v = v)
    (hv_ae : ∀ a, ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg s) (v a) x‖ ≤ D)
    (hlap_ae : ∀ a, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (laplacianH (s : ℝ) (v a)) x‖ ≤ D)
    (hd1_ae : ∀ a p, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        (BesselPotentialSpace.inclusion (by linarith : (s : ℝ) - 2 ≤ (s : ℝ) - 1)
          (lineDerivH (s : ℝ) (b p) (v a))) x‖ ≤ D)
    (hd2_ae : ∀ a p r, ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ s)))
        ((lineDerivH ((s : ℝ) - 1) (b p) (lineDerivH (s : ℝ) (b r) (v a))).copy ((s : ℝ) - 2)
          (by ring)) x‖ ≤ D) :
    ∀ a : Fin (q₀ + 1), MemSobolev ((s + 1 : ℕ) : ℝ) 2 (v a).toDistr := by
  have hs3 : Module.finrank ℝ E + 3 ≤ s := by omega
  have hs : Module.finrank ℝ E + 4 < 2 * (s : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s)
  have hs_alg : Module.finrank ℝ E < 2 * (s : ℝ) := by linarith
  have hhs_inc : ∀ i j, hH_s i j =
      BesselPotentialSpace.inclusion (by push_cast; linarith) (hH_succ i j) := fun i j ↦
    BesselPotentialSpace.ext (by simp [hh_eq i j])
  have hderiv : ∀ (p : Fin n) (a : Fin (q₀ + 1)),
      MemSobolev (s : ℝ) 2 (∂_{b p} (v a).toDistr) := by
    intro p
    let e : E := b p
    let Mall : ℝ → ℝ := fun τ ↦ ∑ a : Fin (q₀ + 1), topNorm b s (diffQuotH (s : ℝ) τ e (v a))
    let Mold : ℝ → ℝ := fun τ ↦
      ∑ a : Fin q₀, topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.castSucc a)))
    have hMall_split : ∀ τ,
        Mall τ = Mold τ + topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.last q₀))) :=
      fun τ ↦ Fin.sum_univ_castSucc _
    have hphi_bd : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (guntherPhi b hs j v)) ≤
          Real.sqrt n * D * Mall τ + C := fun j ↦
      exists_topNorm_diffQuotH_guntherPhi_le b hs5 hD j e v hlap_ae (fun a ↦ hd1_ae a j)
    choose Cphi hCphi_nn hCphi_le using hphi_bd
    have hR_bd : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (guntherR b hs i j v)) ≤
          (2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D * Mall τ + C := fun i j ↦
      exists_topNorm_diffQuotH_guntherR_le b hs5 hD i j e v hlap_ae hd1_ae hd2_ae
    choose CR hCR_nn hCR_le using hR_bd
    have hh_bd : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (hH_s i j)) ≤ C := fun i j ↦ by
      rw [hhs_inc i j]
      exact exists_topNorm_diffQuotH_le_of_succ b s e (hH_succ i j)
    choose Ch hCh_nn hCh_le using hh_bd
    have hold_a : ∀ a : Fin q₀, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.castSucc a))) ≤
          ((∑ j : Fin n, ME1 j a) * Real.sqrt n +
            (∑ i : Fin n, ∑ j : Fin n, ME2 i j a) * (1 / 2 : ℝ) *
              (2 * (1 + Real.sqrt n) + 4 * (n : ℝ))) * D * Mall τ + Ca := by
      intro a
      have h1j : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
          topNorm b s (diffQuotH (s : ℝ) τ e (smulBdd s (hE₁ j a) (-guntherPhi b hs j v))) ≤
            ME1 j a * (Real.sqrt n * D * Mall τ) + C := fun j ↦ by
        obtain ⟨Csm, hCsm, hle⟩ := exists_topNorm_diffQuotH_smulSmoothH_le b s (hE₁ j a)
          (hME1_nn j a) (hME1 j a) e (-guntherPhi b hs j v)
        refine ⟨ME1 j a * Cphi j + Csm,
          add_nonneg (mul_nonneg (hME1_nn j a) (hCphi_nn j)) hCsm, fun τ ↦ ?_⟩
        have hneg : topNorm b s (diffQuotH (s : ℝ) τ e (-guntherPhi b hs j v)) =
            topNorm b s (diffQuotH (s : ℝ) τ e (guntherPhi b hs j v)) := by
          rw [map_neg, topNorm_neg]
        have hstep : topNorm b s (diffQuotH (s : ℝ) τ e
            (smulBdd s (hE₁ j a) (-guntherPhi b hs j v))) ≤
            ME1 j a * topNorm b s (diffQuotH (s : ℝ) τ e (guntherPhi b hs j v)) + Csm := by
          simpa [smulBdd, hneg] using hle τ
        have hmul := mul_le_mul_of_nonneg_left (hCphi_le j τ) (hME1_nn j a)
        linarith
      choose C1j hC1j_nn hC1j_le using h1j
      have h2ij : ∀ i j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
          topNorm b s (diffQuotH (s : ℝ) τ e
            (smulBdd s (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j)))) ≤
            ME2 i j a * ((1 / 2 : ℝ) * ((2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D * Mall τ)) +
              C := by
        intro i j
        obtain ⟨Csm, hCsm, hle⟩ := exists_topNorm_diffQuotH_smulSmoothH_le b s (hE₂ i j a)
          (hME2_nn i j a) (hME2 i j a) e
          (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j))
        refine ⟨ME2 i j a * ((1 / 2 : ℝ) * (CR i j + Ch i j)) + Csm,
          add_nonneg (mul_nonneg (hME2_nn i j a)
            (mul_nonneg (by norm_num) (add_nonneg (hCR_nn i j) (hCh_nn i j)))) hCsm, fun τ ↦ ?_⟩
        have hsc : topNorm b s (diffQuotH (s : ℝ) τ e
            (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j))) ≤
            (1 / 2 : ℝ) *
              ((2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D * Mall τ + CR i j + Ch i j) := by
          rw [map_smul, map_sub, topNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine mul_le_mul_of_nonneg_left ((topNorm_sub_le b s _ _).trans ?_) (by norm_num)
          have := hCR_le i j τ; have := hCh_le i j τ; linarith
        have hstep := hle τ
        have hmul := mul_le_mul_of_nonneg_left hsc (hME2_nn i j a)
        change topNorm b s (diffQuotH (s : ℝ) τ e
          (smulSmoothH s (hE₂ i j a).hasTemperateGrowth_ofReal
            ((hE₂ i j a).iteratedFDeriv_ofReal_bdd s)
            (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j)))) ≤ _
        linarith
      choose C2ij hC2ij_nn hC2ij_le using h2ij
      refine ⟨(∑ j : Fin n, C1j j) + ∑ i : Fin n, ∑ j : Fin n, C2ij i j,
        add_nonneg (Finset.sum_nonneg fun j _ ↦ hC1j_nn j)
          (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC2ij_nn i j), fun τ ↦ ?_⟩
      have hfix_a : v (Fin.castSucc a) = guntherOldStep b E₁ E₂ hE₁ hE₂ s hs5 hH_s v a := by
        have := congrFun hfix (Fin.castSucc a)
        simpa [guntherMap, Fin.snoc_castSucc] using this.symm
      rw [hfix_a]
      unfold guntherOldStep
      rw [map_add, map_sum, map_sum]
      have h1 : topNorm b s (∑ j : Fin n, diffQuotH (s : ℝ) τ e
          (smulBdd s (hE₁ j a) (-guntherPhi b hs j v))) ≤
          (∑ j : Fin n, ME1 j a) * (Real.sqrt n * D * Mall τ) + ∑ j : Fin n, C1j j := by
        refine (topNorm_sum_le b s Finset.univ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hC1j_le j τ).trans (le_of_eq ?_))
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      have h2 : topNorm b s (∑ i : Fin n, diffQuotH (s : ℝ) τ e
          (∑ j : Fin n, smulBdd s (hE₂ i j a)
            (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j)))) ≤
          (∑ i : Fin n, ∑ j : Fin n, ME2 i j a) *
            ((1 / 2 : ℝ) * ((2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D * Mall τ)) +
          ∑ i : Fin n, ∑ j : Fin n, C2ij i j := by
        refine (topNorm_sum_le b s Finset.univ _).trans ?_
        have hi : ∀ i : Fin n, topNorm b s (diffQuotH (s : ℝ) τ e
            (∑ j : Fin n, smulBdd s (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) • (guntherR b hs i j v - hH_s i j)))) ≤
            (∑ j : Fin n, ME2 i j a) *
              ((1 / 2 : ℝ) * ((2 * (1 + Real.sqrt n) + 4 * (n : ℝ)) * D * Mall τ)) +
            ∑ j : Fin n, C2ij i j := fun i ↦ by
          rw [map_sum]
          refine (topNorm_sum_le b s Finset.univ _).trans
            ((Finset.sum_le_sum fun j _ ↦ hC2ij_le i j τ).trans (le_of_eq ?_))
          rw [Finset.sum_add_distrib, Finset.sum_mul]
        refine (Finset.sum_le_sum fun i _ ↦ hi i).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      have htri := (topNorm_add_le b s _ _).trans (add_le_add h1 h2)
      linarith
    choose Cold_a hCold_a_nn hCold_a_le using hold_a
    let Cold : ℝ := ∑ a : Fin q₀, Cold_a a
    have hCold_nn : 0 ≤ Cold := Finset.sum_nonneg fun a _ ↦ hCold_a_nn a
    have hMold_le : ∀ τ : ℝ, Mold τ ≤
        ((∑ a : Fin q₀, ∑ j : Fin n, ME1 j a) * Real.sqrt n +
          (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ME2 i j a) * (1 / 2 : ℝ) *
            (2 * (1 + Real.sqrt n) + 4 * (n : ℝ))) * D * Mall τ + Cold := fun τ ↦ by
      refine (Finset.sum_le_sum fun a _ ↦ hCold_a_le a τ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hu0_a : ∀ a : Fin q₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (smulBdd s (hu₀ a) (v (Fin.castSucc a)))) ≤
          Mu0 a * topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.castSucc a))) + C := fun a ↦
      exists_topNorm_diffQuotH_smulSmoothH_le b s (hu₀ a) (hMu0_nn a) (hMu0 a) e
        (v (Fin.castSucc a))
    choose Cu0 hCu0_nn hCu0_le using hu0_a
    have hsq_a : ∀ a : Fin (q₀ + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
        topNorm b s (diffQuotH (s : ℝ) τ e (mulH hs_alg (v a) (v a))) ≤
          2 * D * topNorm b s (diffQuotH (s : ℝ) τ e (v a)) + C := fun a ↦ by
      obtain ⟨C, hC, hle⟩ :=
        exists_topNorm_diffQuotH_mulH_le b hs3 hD hD (v a) (v a) (hv_ae a) (hv_ae a) e
      exact ⟨C, hC, fun τ ↦ by have := hle τ; linarith⟩
    choose Csq hCsq_nn hCsq_le using hsq_a
    let Clast : ℝ := c₀⁻¹ * ((∑ a : Fin q₀, Cu0 a) + (1 / 2 : ℝ) * ∑ a : Fin (q₀ + 1), Csq a)
    have hClast_nn : 0 ≤ Clast := by
      have h1 : 0 ≤ ∑ a : Fin q₀, Cu0 a := Finset.sum_nonneg fun a _ ↦ hCu0_nn a
      have h2 : 0 ≤ ∑ a : Fin (q₀ + 1), Csq a := Finset.sum_nonneg fun a _ ↦ hCsq_nn a
      positivity
    have hlast_le : ∀ τ : ℝ, topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.last q₀))) ≤
        c₀⁻¹ * ((∑ a : Fin q₀, Mu0 a) * Mold τ + D * Mall τ) + Clast := by
      intro τ
      have hfix_last : v (Fin.last q₀) =
          guntherLastStep u₀ hu₀ c₀ s hs5 (fun a ↦ v (Fin.castSucc a)) v := by
        have h1 := congrFun hfix (Fin.last q₀)
        have hold_eq : guntherOldStep b E₁ E₂ hE₁ hE₂ s hs5 hH_s v =
            fun a ↦ v (Fin.castSucc a) := by
          funext a
          have ha := congrFun hfix (Fin.castSucc a)
          simpa [guntherMap, Fin.snoc_castSucc] using ha
        simpa [guntherMap, Fin.snoc_last, hold_eq] using h1.symm
      rw [hfix_last]
      unfold guntherLastStep
      rw [map_neg, map_smul, map_add, map_sum, map_smul, map_sum, topNorm_neg, topNorm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
      have h1 : topNorm b s (∑ a : Fin q₀, diffQuotH (s : ℝ) τ e
          (smulBdd s (hu₀ a) (v (Fin.castSucc a)))) ≤
          (∑ a : Fin q₀, Mu0 a) * Mold τ + ∑ a : Fin q₀, Cu0 a := by
        refine (topNorm_sum_le b s Finset.univ _).trans ?_
        refine (Finset.sum_le_sum fun a _ ↦ hCu0_le a τ).trans ?_
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ le_rfl
        have hterm : ∀ a : Fin q₀,
            Mu0 a * topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.castSucc a))) ≤
              Mu0 a * Mold τ := fun a ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k : Fin q₀ ↦
              topNorm b s (diffQuotH (s : ℝ) τ e (v (Fin.castSucc k))))
              (fun k _ ↦ topNorm_nonneg b s _) (Finset.mem_univ a))
            (hMu0_nn a)
        exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
      have h2 : topNorm b s ((((1 / 2 : ℝ) : ℂ)) • ∑ a : Fin (q₀ + 1), diffQuotH (s : ℝ) τ e
          (mulH hs_alg (v a) (v a))) ≤
          D * Mall τ + (1 / 2 : ℝ) * ∑ a : Fin (q₀ + 1), Csq a := by
        rw [topNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hs' : topNorm b s (∑ a : Fin (q₀ + 1), diffQuotH (s : ℝ) τ e
            (mulH hs_alg (v a) (v a))) ≤
            2 * D * Mall τ + ∑ a : Fin (q₀ + 1), Csq a := by
          refine (topNorm_sum_le b s Finset.univ _).trans
            ((Finset.sum_le_sum fun a _ ↦ hCsq_le a τ).trans (le_of_eq ?_))
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        linarith
      have htri := (topNorm_add_le b s _ _).trans (add_le_add h1 h2)
      have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hc₀.le)
      dsimp only [Clast]
      linarith
    let Ctot : ℝ := (1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a) * Cold + Clast
    have hCtot_nn : 0 ≤ Ctot := by
      have hMu_nn : 0 ≤ ∑ a : Fin q₀, Mu0 a := Finset.sum_nonneg fun a _ ↦ hMu0_nn a
      positivity
    have hMall_bdd : ∀ τ : ℝ, Mall τ ≤ 2 * Ctot := by
      intro τ
      have hMu_nn : 0 ≤ ∑ a : Fin q₀, Mu0 a := Finset.sum_nonneg fun a _ ↦ hMu0_nn a
      have h1 : Mall τ ≤ (1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a) * Mold τ +
          c₀⁻¹ * D * Mall τ + Clast := by
        have := hMall_split τ; have := hlast_le τ; linarith
      have h2 := mul_le_mul_of_nonneg_left (hMold_le τ)
        (by positivity : (0 : ℝ) ≤ 1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a)
      have hMall_nn : 0 ≤ Mall τ := Finset.sum_nonneg fun a _ ↦ topNorm_nonneg b s _
      have h3 := mul_le_mul_of_nonneg_right hsmall hMall_nn
      dsimp only [Ctot] at *
      linarith
    intro a
    obtain ⟨Ca_dq, _, hnorm_dq⟩ := exists_norm_diffQuotH_le_of_topNorm b s e (v a)
    refine memSobolev_lineDerivOp_of_diffQuotH_bounded (s : ℝ) e (v a)
      (B := Ca_dq + ((2 * π) ^ s)⁻¹ * (2 * Ctot)) fun τ _ _ ↦ ?_
    refine (hnorm_dq τ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact (Finset.single_le_sum (f := fun k : Fin (q₀ + 1) ↦
      topNorm b s (diffQuotH (s : ℝ) τ e (v k)))
      (fun k _ ↦ topNorm_nonneg b s _) (Finset.mem_univ a)).trans (hMall_bdd τ)
  intro a
  simpa [Nat.cast_add, Nat.cast_one] using
    memSobolev_add_one_of_lineDerivOp b (v a) (fun p ↦ hderiv p a)

/-- Self-map and `1 / 2`-contraction properties of `guntherMap` on the real closed ball of
radius `δ` in `H^{s0}`. -/
private theorem guntherMap_mapsTo_and_contracting {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    {s0 : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s0)
    {Kphi KR Cm0 Mh δ : ℝ} (hKphi : 0 ≤ Kphi) (hKR : 0 ≤ KR) (hCm0 : 0 ≤ Cm0)
    (hMh_nn : 0 ≤ Mh) (hδ : 0 ≤ δ)
    (hPhi_bd : ∀ j (v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ)), (∀ a, ‖v a‖ ≤ δ) →
      ‖guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) j v‖ ≤
        Kphi * δ ^ 2)
    (hPhi_lip : ∀ j (d : ℝ), 0 ≤ d → ∀ u w : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ),
      (∀ a, ‖u a‖ ≤ δ) → (∀ a, ‖w a‖ ≤ δ) → (∀ a, ‖u a - w a‖ ≤ d) →
      ‖guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) j u -
        guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) j w‖ ≤
        Kphi * δ * d)
    (hR_bd : ∀ i j (v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ)), (∀ a, ‖v a‖ ≤ δ) →
      ‖guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) i j v‖ ≤
        KR * δ ^ 2)
    (hR_lip : ∀ i j (d : ℝ), 0 ≤ d → ∀ u w : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ),
      (∀ a, ‖u a‖ ≤ δ) → (∀ a, ‖w a‖ ≤ δ) → (∀ a, ‖u a - w a‖ ≤ d) →
      ‖guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) i j u -
        guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) i j w‖ ≤
        KR * δ * d)
    (hmul0 : ∀ u w : H^{(s0 : ℝ)}(E, ℂ),
      ‖mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) u w‖ ≤
        Cm0 * ‖u‖ * ‖w‖)
    {hH0 : Fin n → Fin n → H^{(s0 : ℝ)}(E, ℂ)}
    (hh_real : ∀ i j, IsRealDistr (hH0 i j).toDistr) (hh_norm : ∀ i j, ‖hH0 i j‖ ≤ Mh)
    (hδ_le_quad :
      ((1 + c₀⁻¹ * ∑ a : Fin q₀, ‖smulBdd s0 (hu₀ a)‖) *
        ((∑ a : Fin q₀, ∑ j : Fin n, ‖smulBdd s0 (hE₁ j a)‖) * Kphi +
          (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖) *
            (1 / 2 : ℝ) * KR) +
        c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ ≤ 1 / 2)
    (hbound_tot :
      (1 + c₀⁻¹ * ∑ a : Fin q₀, ‖smulBdd s0 (hu₀ a)‖) *
        ((∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖) *
          (1 / 2 : ℝ)) * Mh +
      ((1 + c₀⁻¹ * ∑ a : Fin q₀, ‖smulBdd s0 (hu₀ a)‖) *
        ((∑ a : Fin q₀, ∑ j : Fin n, ‖smulBdd s0 (hE₁ j a)‖) * Kphi +
          (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖) *
            (1 / 2 : ℝ) * KR) +
        c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ ^ 2 ≤ δ) :
    ∃ hmaps : Set.MapsTo (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0)
        {v | (∀ a, ‖v a‖ ≤ δ) ∧ (∀ a, IsRealDistr (v a).toDistr)}
        {v | (∀ a, ‖v a‖ ≤ δ) ∧ (∀ a, IsRealDistr (v a).toDistr)},
      ContractingWith (1 / 2 : ℝ≥0)
        (hmaps.restrict (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0) _ _) := by
  let BE1 : ℝ := ∑ a : Fin q₀, ∑ j : Fin n, ‖smulBdd s0 (hE₁ j a)‖
  let BE2 : ℝ := ∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖
  let Bu0 : ℝ := ∑ a : Fin q₀, ‖smulBdd s0 (hu₀ a)‖
  have hBE1_nn : 0 ≤ BE1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBE2_nn : 0 ≤ BE2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBu0_nn : 0 ≤ Bu0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle_BE1 : ∀ a : Fin q₀, ∑ j : Fin n, ‖smulBdd s0 (hE₁ j a)‖ ≤ BE1 := fun a ↦
    Finset.single_le_sum (f := fun k : Fin q₀ ↦ ∑ j : Fin n, ‖smulBdd s0 (hE₁ j k)‖)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
  have hle_BE2 : ∀ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖ ≤ BE2 := fun a ↦
    Finset.single_le_sum
      (f := fun k : Fin q₀ ↦ ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j k)‖)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a)
  have hmaps : Set.MapsTo (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0)
      {v | (∀ a, ‖v a‖ ≤ δ) ∧ (∀ a, IsRealDistr (v a).toDistr)}
      {v | (∀ a, ‖v a‖ ≤ δ) ∧ (∀ a, IsRealDistr (v a).toDistr)} := by
    intro v ⟨hv_norm, hv_real⟩
    refine ⟨?_, isRealDistr_guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hh_real hv_real⟩
    have hold_le : ∀ a : Fin q₀,
        ‖guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 v a‖ ≤
          BE1 * Kphi * δ ^ 2 + BE2 * (1 / 2 : ℝ) * (KR * δ ^ 2 + Mh) := by
      intro a
      unfold guntherOldStep
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ j : Fin n,
            ‖smulBdd s0 (hE₁ j a)
              (-guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                j v)‖ ≤ ‖smulBdd s0 (hE₁ j a)‖ * (Kphi * δ ^ 2) := fun j ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            rw [norm_neg]
            exact mul_le_mul_of_nonneg_left (hPhi_bd j v hv_norm) (norm_nonneg _))
        refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (hle_BE1 a) (by positivity)).trans (le_of_eq (by ring))
      · refine (norm_sum_le _ _).trans ?_
        have h2 : ∀ i : Fin n,
            ‖∑ j : Fin n, smulBdd s0 (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) •
                (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) i j v -
                  hH0 i j))‖ ≤
              (∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖) * ((1 / 2 : ℝ) * (KR * δ ^ 2 + Mh)) := by
          intro i
          refine (norm_sum_le _ _).trans ?_
          have h2j : ∀ j : Fin n,
              ‖smulBdd s0 (hE₂ i j a)
                (((1 / 2 : ℝ) : ℂ) •
                  (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                    i j v - hH0 i j))‖ ≤
                ‖smulBdd s0 (hE₂ i j a)‖ * ((1 / 2 : ℝ) * (KR * δ ^ 2 + Mh)) := fun j ↦ by
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (hR_bd i j v hv_norm) (hh_norm i j))) (by norm_num)
          exact (Finset.sum_le_sum fun j _ ↦ h2j j).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
        refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (hle_BE2 a) (by positivity)).trans (le_of_eq (by ring))
    intro a
    refine Fin.lastCases ?_ ?_ a
    · simp only [guntherMap, Fin.snoc_last]
      unfold guntherLastStep
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
      have h1 : ‖∑ k : Fin q₀, smulBdd s0 (hu₀ k)
          (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 v k)‖ ≤
          Bu0 * (BE1 * Kphi * δ ^ 2 + BE2 * (1 / 2 : ℝ) * (KR * δ ^ 2 + Mh)) := by
        refine (norm_sum_le _ _).trans ?_
        have hk : ∀ k : Fin q₀,
            ‖smulBdd s0 (hu₀ k) (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 v k)‖ ≤
              ‖smulBdd s0 (hu₀ k)‖ *
                (BE1 * Kphi * δ ^ 2 + BE2 * (1 / 2 : ℝ) * (KR * δ ^ 2 + Mh)) := fun k ↦
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hold_le k) (norm_nonneg _))
        exact (Finset.sum_le_sum fun k _ ↦ hk k).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
      have h2 : ‖(((1 / 2 : ℝ) : ℂ)) • ∑ k : Fin (q₀ + 1),
          mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (v k) (v k)‖ ≤
          ((q₀ + 1 : ℕ) : ℝ) * Cm0 * δ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hs' : ‖∑ k : Fin (q₀ + 1),
            mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (v k) (v k)‖ ≤
            ((q₀ + 1 : ℕ) : ℝ) * (Cm0 * δ * δ) := by
          refine (norm_sum_le _ _).trans
            ((Finset.sum_le_sum (g := fun _ ↦ Cm0 * δ * δ) fun k _ ↦ ?_).trans (by simp))
          exact (hmul0 _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hv_norm k) hCm0)
            (hv_norm k) (norm_nonneg _) (by positivity))
        have hnn : 0 ≤ ((q₀ + 1 : ℕ) : ℝ) * Cm0 * δ ^ 2 := by positivity
        nlinarith
      have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
      have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hc₀.le)
      have hnn1 : 0 ≤ BE1 * Kphi * δ ^ 2 + BE2 * (1 / 2 : ℝ) * (KR * δ ^ 2 + Mh) := by positivity
      change (1 + c₀⁻¹ * Bu0) * (BE2 * (1 / 2 : ℝ)) * Mh +
        ((1 + c₀⁻¹ * Bu0) * (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) +
          c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ ^ 2 ≤ δ at hbound_tot
      nlinarith
    · intro a'
      simp only [guntherMap, Fin.snoc_castSucc]
      have hnn_extra : 0 ≤ c₀⁻¹ * Bu0 * (BE1 * Kphi * δ ^ 2 +
          BE2 * (1 / 2 : ℝ) * (KR * δ ^ 2 + Mh)) +
          c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0 * δ ^ 2 := by positivity
      change (1 + c₀⁻¹ * Bu0) * (BE2 * (1 / 2 : ℝ)) * Mh +
        ((1 + c₀⁻¹ * Bu0) * (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) +
          c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ ^ 2 ≤ δ at hbound_tot
      linarith [hold_le a']
  refine ⟨hmaps, by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro ⟨u, hu_norm, _⟩ ⟨w, hw_norm, _⟩
  set d : ℝ := dist u w
  have hd_nn : 0 ≤ d := dist_nonneg
  have huw : ∀ a, ‖u a - w a‖ ≤ d := fun a ↦ by
    rw [← dist_eq_norm]; exact dist_le_pi_dist u w a
  have hold_diff : ∀ a : Fin q₀,
      ‖guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 u a -
        guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 w a‖ ≤
        (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) * δ * d := by
    intro a
    unfold guntherOldStep
    have hsplit : ∀ x1 x2 y1 y2 : H^{(s0 : ℝ)}(E, ℂ),
        (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := fun _ _ _ _ ↦ by abel
    rw [hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (norm_add_le _ _).trans
      ((add_le_add (b := BE1 * (Kphi * δ * d))
          (d := BE2 * ((1 / 2 : ℝ) * (KR * δ * d))) ?_ ?_).trans
        (le_of_eq (by ring)))
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ j : Fin n,
          ‖smulBdd s0 (hE₁ j a)
            (-guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)) j u) -
           smulBdd s0 (hE₁ j a)
            (-guntherPhi b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
              j w)‖ ≤ ‖smulBdd s0 (hE₁ j a)‖ * (Kphi * δ * d) := fun j ↦ by
        rw [← map_sub, neg_sub_neg]
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [norm_sub_rev]
        exact hPhi_lip j d hd_nn u w hu_norm hw_norm huw
      refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hle_BE1 a) (by positivity)
    · refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ i : Fin n,
          ‖(∑ j : Fin n, smulBdd s0 (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) •
                (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                  i j u - hH0 i j))) -
            (∑ j : Fin n, smulBdd s0 (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) •
                (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                  i j w - hH0 i j)))‖ ≤
            (∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖) * ((1 / 2 : ℝ) * (KR * δ * d)) := by
        intro i
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have h2j : ∀ j : Fin n,
            ‖smulBdd s0 (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) •
                (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                  i j u - hH0 i j)) -
             smulBdd s0 (hE₂ i j a)
              (((1 / 2 : ℝ) : ℂ) •
                (guntherR b (by exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0))
                  i j w - hH0 i j))‖ ≤
              ‖smulBdd s0 (hE₂ i j a)‖ * ((1 / 2 : ℝ) * (KR * δ * d)) := fun j ↦ by
          rw [← map_sub, ← smul_sub, sub_sub_sub_cancel_right]
          refine (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_left
            (hR_lip i j d hd_nn u w hu_norm hw_norm huw) (by norm_num)
        exact (Finset.sum_le_sum fun j _ ↦ h2j j).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
      refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hle_BE2 a) (by positivity)
  change dist (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0 u)
      (guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0 w) ≤ ((1 / 2 : ℝ≥0) : ℝ) * d
  rw [dist_pi_le_iff (by positivity)]
  intro a
  rw [dist_eq_norm]
  have hhalf : ((1 + c₀⁻¹ * Bu0) * (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) +
      c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ * d ≤ ((1 / 2 : ℝ≥0) : ℝ) * d := by
    have : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right hδ_le_quad hd_nn
  refine Fin.lastCases ?_ ?_ a
  · simp only [guntherMap, Fin.snoc_last]
    unfold guntherLastStep
    rw [neg_sub_neg, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le), norm_sub_rev]
    have hsplit : ∀ x1 x2 y1 y2 : H^{(s0 : ℝ)}(E, ℂ),
        (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := fun _ _ _ _ ↦ by abel
    rw [hsplit, ← Finset.sum_sub_distrib, ← smul_sub, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ k : Fin q₀, (smulBdd s0 (hu₀ k)
          (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 u k) -
        smulBdd s0 (hu₀ k) (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 w k))‖ ≤
        Bu0 * ((BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) * δ * d) := by
      refine (norm_sum_le _ _).trans ?_
      have hk : ∀ k : Fin q₀,
          ‖smulBdd s0 (hu₀ k) (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 u k) -
           smulBdd s0 (hu₀ k) (guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 w k)‖ ≤
            ‖smulBdd s0 (hu₀ k)‖ * ((BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) * δ * d) := fun k ↦ by
        rw [← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hold_diff k) (norm_nonneg _))
      exact (Finset.sum_le_sum fun k _ ↦ hk k).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
    have h2 : ‖(((1 / 2 : ℝ) : ℂ)) • ∑ k : Fin (q₀ + 1),
        (mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (u k) (u k) -
          mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (w k) (w k))‖ ≤
        ((q₀ + 1 : ℕ) : ℝ) * Cm0 * δ * d := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hs' : ‖∑ k : Fin (q₀ + 1),
          (mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (u k) (u k) -
            mulH (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * s0)) (w k) (w k))‖ ≤
          ((q₀ + 1 : ℕ) : ℝ) * (2 * Cm0 * δ * d) := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ 2 * Cm0 * δ * d) fun k _ ↦ ?_).trans ?_)
        · refine (norm_mulH_sub_le _ hmul0 _ _ _ _).trans ?_
          have hA := mul_le_mul (mul_le_mul_of_nonneg_left (huw k) hCm0) (hu_norm k)
            (norm_nonneg _) (by positivity)
          have hB := mul_le_mul (mul_le_mul_of_nonneg_left (hw_norm k) hCm0) (huw k)
            (norm_nonneg _) (by positivity)
          linarith
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact le_rfl
      linarith
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hc₀.le)
    have hnn1 : 0 ≤ (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) * δ * d := by positivity
    linarith
  · intro a'
    simp only [guntherMap, Fin.snoc_castSucc]
    have hnn_extra : 0 ≤ (c₀⁻¹ * Bu0 * (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) +
        c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0) * δ * d := by positivity
    linarith [hold_diff a']

/-- Extract smooth real representatives `(v_rep, φ_rep, R_rep)` and pointwise classical equations
from a bootstrapped fixed point of `guntherMap`. -/
private theorem gunther_fixedPoint_classical_eqs {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, BoundedSmooth (fun x ↦ u₀ x a)) (c₀ : ℝ)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    {s0 : ℕ} (hs5 : Module.finrank ℝ E + 5 ≤ s0)
    (h : Fin n → Fin n → E → ℝ) (hh_cd : ∀ i j, ContDiff ℝ ∞ (h i j))
    (hH0 : Fin n → Fin n → H^{(s0 : ℝ)}(E, ℂ))
    (hh_toLp : ∀ i j,
      ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) (hH0 i j)).toLp : E → ℂ)
        =ᵐ[volume] fun x ↦ (h i j x : ℂ))
    (v0 : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ))
    (hv0_real : ∀ a, IsRealDistr (v0 a).toDistr)
    (hv0_fix : guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 hs5 hH0 v0 = v0)
    (hboot : ∀ m : ℕ, ∃ vm : Fin (q₀ + 1) → H^{((s0 + m : ℕ) : ℝ)}(E, ℂ),
      ∀ a, (vm a).toDistr = (v0 a).toDistr) :
    ∃ (v_rep : Fin (q₀ + 1) → E → ℝ) (φ_rep : Fin n → E → ℝ) (R_rep : Fin n → Fin n → E → ℝ),
      (∀ a, ContDiff ℝ ∞ (v_rep a)) ∧
      (∀ a, ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) (v0 a)).toLp : E → ℂ)
        =ᵐ[volume] fun x ↦ (v_rep a x : ℂ)) ∧
      (∀ a (m : E) (du : H^{0}(E, ℂ)), du.toDistr = ∂_{m} (v0 a).toDistr →
        (du.toLp : E → ℂ) =ᵐ[volume] fun x ↦ (fderiv ℝ (v_rep a) x m : ℂ)) ∧
      (∀ j, ContDiff ℝ ∞ (φ_rep j)) ∧
      (∀ i j x, R_rep i j x = R_rep j i x) ∧
      (∀ i j x, fderiv ℝ (φ_rep j) x (b i) + fderiv ℝ (φ_rep i) x (b j) + R_rep i j x =
        ∑ a : Fin (q₀ + 1), fderiv ℝ (v_rep a) x (b i) * fderiv ℝ (v_rep a) x (b j)) ∧
      (∀ a x, v_rep (Fin.castSucc a) x =
        (∑ j : Fin n, E₁ j x a * (-φ_rep j x)) +
          ∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * ((1 / 2 : ℝ) * (R_rep i j x - h i j x))) ∧
      (∀ x, v_rep (Fin.last q₀) x =
        -c₀⁻¹ * ((∑ a : Fin q₀, u₀ x a * v_rep (Fin.castSucc a) x) +
          (1 / 2 : ℝ) * ∑ a : Fin (q₀ + 1), (v_rep a x) ^ 2)) := by
  have hs0 : Module.finrank ℝ E + 4 < 2 * (s0 : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)
  have hs0_alg : Module.finrank ℝ E < 2 * (s0 : ℝ) := by linarith
  have hs0_3 : (3 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast (by omega : 3 ≤ s0)
  have hsmooth_ex : ∀ (w : H^{(s0 : ℝ)}(E, ℂ)), IsRealDistr w.toDistr →
      (∀ k : ℕ, MemSobolev (k : ℝ) 2 w.toDistr) →
      ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
        ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) w).toLp : E → ℂ)
          =ᵐ[volume] (fun x ↦ (f x : ℂ)) ∧
        (∀ (m : E) (du : H^{0}(E, ℂ)), du.toDistr = ∂_{m} w.toDistr →
          (du.toLp : E → ℂ) =ᵐ[volume] fun x ↦ (fderiv ℝ f x m : ℂ)) := fun w hw_r hw_m ↦ by
    obtain ⟨f, hcd, hae, hd1, -⟩ := exists_contDiff_real_of_memSobolev_all
      (BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) w)
      (by simpa using hw_r) (fun k ↦ by simpa using hw_m k)
    exact ⟨f, hcd, hae, fun m du hdu ↦ hd1 m du (by simpa using hdu)⟩
  choose v_rep hv_cd hv_ae hv_d1 using fun a ↦ hsmooth_ex (v0 a) (hv0_real a) (fun k ↦ by
    obtain ⟨vk, hvk⟩ := hboot k
    rw [← hvk a]
    exact (vk a).memSobolev_toDistr.mono (by exact_mod_cast (by omega : k ≤ s0 + k)))
  choose φ_rep hφ_cd hφ_ae hφ_d1 using fun j ↦
    hsmooth_ex (guntherPhi b hs0 j v0) (isRealDistr_guntherPhi b hs0 j hv0_real) (fun k ↦ by
      obtain ⟨vk, hvk⟩ := hboot k
      have hsk : Module.finrank ℝ E + 4 < 2 * ((s0 + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * (s0 + k))
      rw [← toDistr_guntherPhi_congr b hsk hs0 j hvk]
      exact (guntherPhi b hsk j vk).memSobolev_toDistr.mono
        (by exact_mod_cast (by omega : k ≤ s0 + k)))
  choose R_rep hR_cd hR_ae _ using fun i j ↦
    hsmooth_ex (guntherR b hs0 i j v0) (isRealDistr_guntherR b hs0 i j hv0_real) (fun k ↦ by
      obtain ⟨vk, hvk⟩ := hboot k
      have hsk : Module.finrank ℝ E + 4 < 2 * ((s0 + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * (s0 + k))
      rw [← toDistr_guntherR_congr b hsk hs0 i j hvk]
      exact (guntherR b hsk i j vk).memSobolev_toDistr.mono
        (by exact_mod_cast (by omega : k ≤ s0 + k)))
  have hR_symm : ∀ i j x, R_rep i j x = R_rep j i x := fun i j ↦
    eq_of_ae_eq_of_continuous (hR_cd i j).continuous (hR_cd j i).continuous (by
      filter_upwards [hR_ae i j, hR_ae j i] with x hx hy
      rw [guntherR_symm b hs0 i j v0] at hx
      exact Complex.ofReal_injective (hx.symm.trans hy))
  have hpde_pt : ∀ i j x,
      fderiv ℝ (φ_rep j) x (b i) + fderiv ℝ (φ_rep i) x (b j) + R_rep i j x =
        ∑ a : Fin (q₀ + 1), fderiv ℝ (v_rep a) x (b i) * fderiv ℝ (v_rep a) x (b j) := by
    intro i j
    refine eq_of_ae_eq_of_continuous
      (((((hφ_cd j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.add
        ((((hφ_cd i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)).add
        (hR_cd i j).continuous)
      (continuous_finsetSum _ fun a _ ↦
        (((hv_cd a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.mul
          (((hv_cd a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous) ?_
    let dφ_ij : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion (r := 0) (by linarith [hs0_3])
      (lineDerivH (s0 : ℝ) (b i) (guntherPhi b hs0 j v0))
    let dφ_ji : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion (r := 0) (by linarith [hs0_3])
      (lineDerivH (s0 : ℝ) (b j) (guntherPhi b hs0 i v0))
    let R0 : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
      (guntherR b hs0 i j v0)
    let rhsH : Fin (q₀ + 1) → H^{0}(E, ℂ) := fun a ↦
      BesselPotentialSpace.inclusion (r := 0) (by linarith [hs0_3])
        (mulH (by linarith : Module.finrank ℝ E < 2 * ((s0 : ℝ) - 1))
          (lineDerivH (s0 : ℝ) (b i) (v0 a)) (lineDerivH (s0 : ℝ) (b j) (v0 a)))
    have hH_eq : dφ_ij + dφ_ji + R0 = ∑ a : Fin (q₀ + 1), rhsH a := by
      refine BesselPotentialSpace.ext ?_
      simp only [dφ_ij, dφ_ji, R0, rhsH, BesselPotentialSpace.toDistr_add, toDistr_sum_H,
        BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH]
      exact gunther_pde_identity b hs0 hs0_3 i j v0
    have hdφ1 := hφ_d1 j (b i) dφ_ij (by simp [dφ_ij])
    have hdφ2 := hφ_d1 i (b j) dφ_ji (by simp [dφ_ji])
    have hrhs_a : ∀ a : Fin (q₀ + 1), ((rhsH a).toLp : E → ℂ) =ᵐ[volume]
        fun x ↦ ((fderiv ℝ (v_rep a) x (b i) * fderiv ℝ (v_rep a) x (b j) : ℝ) : ℂ) := by
      intro a
      have h1 : (rhsH a).toLp = toLpZeroH (by linarith [hs0_3])
          (mulH (by linarith : Module.finrank ℝ E < 2 * ((s0 : ℝ) - 1))
            (lineDerivH (s0 : ℝ) (b i) (v0 a)) (lineDerivH (s0 : ℝ) (b j) (v0 a))) :=
        (toLpZeroH_eq_inc_toLp _ _).symm
      rw [h1]
      have hdi : (toLpZeroH (by linarith [hs0_3])
          (lineDerivH (s0 : ℝ) (b i) (v0 a)) : E → ℂ) =ᵐ[volume]
          fun x ↦ (fderiv ℝ (v_rep a) x (b i) : ℂ) := by
        rw [toLpZeroH_eq_inc_toLp]
        exact hv_d1 a (b i) _ (by simp)
      have hdj : (toLpZeroH (by linarith [hs0_3])
          (lineDerivH (s0 : ℝ) (b j) (v0 a)) : E → ℂ) =ᵐ[volume]
          fun x ↦ (fderiv ℝ (v_rep a) x (b j) : ℂ) := by
        rw [toLpZeroH_eq_inc_toLp]
        exact hv_d1 a (b j) _ (by simp)
      filter_upwards [toLpZeroH_mulH_ae (by linarith) (lineDerivH (s0 : ℝ) (b i) (v0 a))
        (lineDerivH (s0 : ℝ) (b j) (v0 a)), hdi, hdj] with x hmul hi hj
      rw [hmul, hi, hj, Complex.ofReal_mul]
    have hrhs_sum := sum_toLp_ae Finset.univ rhsH _ (fun a _ ↦ hrhs_a a)
    have hL_ae : (((dφ_ij + dφ_ji + R0).toLp : E → ℂ)) =ᵐ[volume]
        fun x ↦ ((fderiv ℝ (φ_rep j) x (b i) + fderiv ℝ (φ_rep i) x (b j) +
          R_rep i j x : ℝ) : ℂ) := by
      rw [BesselPotentialSpace.toLp_add, BesselPotentialSpace.toLp_add]
      filter_upwards [Lp.coeFn_add (dφ_ij.toLp + dφ_ji.toLp) R0.toLp,
        Lp.coeFn_add dφ_ij.toLp dφ_ji.toLp, hdφ1, hdφ2, hR_ae i j] with x h1 h2 h3 h4 h5
      simp only [Pi.add_apply] at h1 h2
      rw [h1, h2, h3, h4, h5]
      push_cast; rfl
    filter_upwards [hL_ae, hrhs_sum,
      Filter.EventuallyEq.of_eq (congrArg (fun u : H^{0}(E, ℂ) ↦ (u.toLp : E → ℂ)) hH_eq)]
      with x hL hR heq
    apply Complex.ofReal_injective
    rw [← hL, heq, hR, Complex.ofReal_sum]
  have hv_old_pt : ∀ a x,
      v_rep (Fin.castSucc a) x =
        (∑ j : Fin n, E₁ j x a * (-φ_rep j x)) +
          ∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * ((1 / 2 : ℝ) * (R_rep i j x - h i j x)) := by
    intro a
    refine eq_of_ae_eq_of_continuous (hv_cd (Fin.castSucc a)).continuous
      ((continuous_finsetSum _ fun j _ ↦ (hE₁ j a).1.continuous.mul (hφ_cd j).continuous.neg).add
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (hE₂ i j a).1.continuous.mul (continuous_const.mul
            ((hR_cd i j).continuous.sub (hh_cd i j).continuous)))) ?_
    have hfix_a : BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (v0 (Fin.castSucc a)) =
        (∑ j : Fin n, BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (smulBdd s0 (hE₁ j a) (-guntherPhi b hs0 j v0))) +
        ∑ i : Fin n, ∑ j : Fin n, BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (smulBdd s0 (hE₂ i j a)
            (((1 / 2 : ℝ) : ℂ) • (guntherR b hs0 i j v0 - hH0 i j))) := by
      have ha := congrFun hv0_fix (Fin.castSucc a)
      simp only [guntherMap, Fin.snoc_castSucc] at ha
      rw [← ha]
      unfold guntherOldStep
      simp only [map_add, map_sum]
    have h1_ae : ∀ j : Fin n,
        ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (smulBdd s0 (hE₁ j a) (-guntherPhi b hs0 j v0))).toLp : E → ℂ)
        =ᵐ[volume] fun x ↦ ((E₁ j x a * (-φ_rep j x) : ℝ) : ℂ) := fun j ↦
      smulBdd_zero_ae (hE₁ j a) (by
        rw [map_neg, BesselPotentialSpace.toLp_neg]
        filter_upwards [Lp.coeFn_neg
          (BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
            (guntherPhi b hs0 j v0)).toLp, hφ_ae j] with x hneg hφ
        simp only [Pi.neg_apply] at hneg
        rw [hneg, hφ, Complex.ofReal_neg])
    have h2_ae : ∀ i j : Fin n,
        ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (smulBdd s0 (hE₂ i j a)
            (((1 / 2 : ℝ) : ℂ) • (guntherR b hs0 i j v0 - hH0 i j)))).toLp : E → ℂ)
        =ᵐ[volume] fun x ↦ ((E₂ i j x a * ((1 / 2 : ℝ) * (R_rep i j x - h i j x)) : ℝ) : ℂ) := by
      intro i j
      refine smulBdd_zero_ae (hE₂ i j a) ?_
      rw [map_smul, map_sub, BesselPotentialSpace.toLp_smul, BesselPotentialSpace.toLp_sub]
      filter_upwards [Lp.coeFn_smul (((1 / 2 : ℝ) : ℂ))
        ((BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
            (guntherR b hs0 i j v0)).toLp -
          (BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) (hH0 i j)).toLp),
        Lp.coeFn_sub
          (BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
            (guntherR b hs0 i j v0)).toLp
          (BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0) (hH0 i j)).toLp,
        hR_ae i j, hh_toLp i j] with x hsm hsub hR hh'
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hsm hsub
      rw [hsm, hsub, hR, hh']
      push_cast; rfl
    let u1 : H^{0}(E, ℂ) := ∑ j : Fin n, BesselPotentialSpace.inclusion (r := 0)
      (Nat.cast_nonneg s0) (smulBdd s0 (hE₁ j a) (-guntherPhi b hs0 j v0))
    let u2 : H^{0}(E, ℂ) := ∑ i : Fin n, ∑ j : Fin n, BesselPotentialSpace.inclusion (r := 0)
      (Nat.cast_nonneg s0) (smulBdd s0 (hE₂ i j a) (((1 / 2 : ℝ) : ℂ) •
        (guntherR b hs0 i j v0 - hH0 i j)))
    have hsum1 := sum_toLp_ae Finset.univ _ _ (fun j _ ↦ h1_ae j)
    have hsum2 := sum_toLp_ae Finset.univ _ _ (fun i _ ↦
      sum_toLp_ae Finset.univ _ _ (fun j _ ↦ h2_ae i j))
    have hcomb := Filter.EventuallyEq.of_eq (l := ae volume)
      (congrArg (fun u : H^{0}(E, ℂ) ↦ (u.toLp : E → ℂ)) hfix_a)
    rw [BesselPotentialSpace.toLp_add] at hcomb
    filter_upwards [hv_ae (Fin.castSucc a), hcomb, Lp.coeFn_add u1.toLp u2.toLp, hsum1, hsum2]
      with x hvx hEq hadd hs1 hs2
    simp only [Pi.add_apply] at hadd
    apply Complex.ofReal_injective
    rw [← hvx, hEq, hadd, hs1, hs2]
    push_cast; rfl
  have hv_last_pt : ∀ x,
      v_rep (Fin.last q₀) x =
        -c₀⁻¹ * ((∑ a : Fin q₀, u₀ x a * v_rep (Fin.castSucc a) x) +
          (1 / 2 : ℝ) * ∑ a : Fin (q₀ + 1), (v_rep a x) ^ 2) := by
    refine eq_of_ae_eq_of_continuous (hv_cd (Fin.last q₀)).continuous
      (continuous_const.mul ((continuous_finsetSum _ fun a _ ↦
        (hu₀ a).1.continuous.mul (hv_cd (Fin.castSucc a)).continuous).add
        (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
          (hv_cd a).continuous.pow 2)))) ?_
    have hfix_last : BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
          (v0 (Fin.last q₀)) =
        -((((c₀⁻¹ : ℝ) : ℂ)) •
          ((∑ a : Fin q₀, BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
            (smulBdd s0 (hu₀ a) (v0 (Fin.castSucc a)))) +
          (((1 / 2 : ℝ) : ℂ)) • ∑ a : Fin (q₀ + 1),
            BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
              (mulH hs0_alg (v0 a) (v0 a)))) := by
      have hl := congrFun hv0_fix (Fin.last q₀)
      have hold_eq : guntherOldStep b E₁ E₂ hE₁ hE₂ s0 hs5 hH0 v0 =
          fun a ↦ v0 (Fin.castSucc a) := by
        funext a; have ha := congrFun hv0_fix (Fin.castSucc a)
        simpa [guntherMap, Fin.snoc_castSucc] using ha
      simp only [guntherMap, Fin.snoc_last, hold_eq] at hl
      rw [← hl]
      unfold guntherLastStep
      simp only [map_neg, map_smul, map_add, map_sum]
    have h1_ae := sum_toLp_ae Finset.univ _ _ (fun a _ ↦
      smulBdd_zero_ae (hu₀ a) (hv_ae (Fin.castSucc a)))
    have h2_ae := sum_toLp_ae Finset.univ
      (fun a : Fin (q₀ + 1) ↦ BesselPotentialSpace.inclusion (r := 0) (Nat.cast_nonneg s0)
        (mulH hs0_alg (v0 a) (v0 a)))
      (fun a x ↦ (((v_rep a x) ^ 2 : ℝ) : ℂ)) (fun a _ ↦ by
        rw [← toLpZeroH_eq_inc_toLp]
        filter_upwards [toLpZeroH_mulH_ae hs0_alg (v0 a) (v0 a), hv_ae a] with x hmul hvx
        rw [hmul, toLpZeroH_eq_inc_toLp, hvx, ← Complex.ofReal_mul, ← sq])
    let w1 : H^{0}(E, ℂ) := ∑ a : Fin q₀, BesselPotentialSpace.inclusion (r := 0)
      (Nat.cast_nonneg s0) (smulBdd s0 (hu₀ a) (v0 (Fin.castSucc a)))
    let w2 : H^{0}(E, ℂ) := ∑ a : Fin (q₀ + 1), BesselPotentialSpace.inclusion (r := 0)
      (Nat.cast_nonneg s0) (mulH hs0_alg (v0 a) (v0 a))
    have hcomb := Filter.EventuallyEq.of_eq (l := ae volume)
      (congrArg (fun u : H^{0}(E, ℂ) ↦ (u.toLp : E → ℂ)) hfix_last)
    rw [BesselPotentialSpace.toLp_neg, BesselPotentialSpace.toLp_smul,
      BesselPotentialSpace.toLp_add, BesselPotentialSpace.toLp_smul] at hcomb
    filter_upwards [hv_ae (Fin.last q₀), hcomb,
      Lp.coeFn_neg (((c₀⁻¹ : ℝ) : ℂ) • (w1.toLp + (((1 / 2 : ℝ) : ℂ) • w2.toLp))),
      Lp.coeFn_smul ((c₀⁻¹ : ℝ) : ℂ) (w1.toLp + (((1 / 2 : ℝ) : ℂ) • w2.toLp)),
      Lp.coeFn_add w1.toLp (((1 / 2 : ℝ) : ℂ) • w2.toLp),
      Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) w2.toLp, h1_ae, h2_ae]
      with x hvx hEq hneg hsm1 hadd hsm2 hs1 hs2
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hneg hsm1 hadd hsm2
    apply Complex.ofReal_injective
    rw [← hvx, hEq, hneg, hsm1, hadd, hsm2, hs1, hs2]; push_cast; ring
  exact ⟨v_rep, φ_rep, R_rep, hv_cd, hv_ae, hv_d1, hφ_cd, hR_symm, hpde_pt, hv_old_pt, hv_last_pt⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Algebraic verification of the spherical constraint and induced-metric equation from the
pointwise Günther classical identities. -/
private theorem gunther_classical_algebra {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a, ContDiff ℝ ∞ (fun x ↦ u₀ x a))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (h11 : ∀ x p j, ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b p) * E₁ j x a =
      if p = j then 1 else 0)
    (h12 : ∀ x p i j, ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b p) * E₂ i j x a = 0)
    (h21 : ∀ x p q j, ∑ a : Fin q₀,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) * E₁ j x a = 0)
    (h22 : ∀ x (g : Fin n → Fin n → ℝ), (∀ i j, g i j = g j i) → ∀ p q,
      ∑ a : Fin q₀, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) *
        (∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * g i j) = g p q)
    (h : Fin n → Fin n → E → ℝ) (hh_symm : ∀ i j x, h i j x = h j i x)
    (v_rep : Fin (q₀ + 1) → E → ℝ) (φ_rep : Fin n → E → ℝ) (R_rep : Fin n → Fin n → E → ℝ)
    (hv_cd : ∀ a, ContDiff ℝ ∞ (v_rep a)) (hφ_cd : ∀ j, ContDiff ℝ ∞ (φ_rep j))
    (hR_symm : ∀ i j x, R_rep i j x = R_rep j i x)
    (hpde_pt : ∀ i j x, fderiv ℝ (φ_rep j) x (b i) + fderiv ℝ (φ_rep i) x (b j) + R_rep i j x =
      ∑ a : Fin (q₀ + 1), fderiv ℝ (v_rep a) x (b i) * fderiv ℝ (v_rep a) x (b j))
    (hv_old_pt : ∀ a x, v_rep (Fin.castSucc a) x =
      (∑ j : Fin n, E₁ j x a * (-φ_rep j x)) +
        ∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * ((1 / 2 : ℝ) * (R_rep i j x - h i j x)))
    (hv_last_pt : ∀ x, v_rep (Fin.last q₀) x =
      -c₀⁻¹ * ((∑ a : Fin q₀, u₀ x a * v_rep (Fin.castSucc a) x) +
        (1 / 2 : ℝ) * ∑ a : Fin (q₀ + 1), (v_rep a x) ^ 2)) :
    (∀ x, ∑ a : Fin (q₀ + 1), (Fin.snoc (α := fun _ ↦ ℝ) (u₀ x) c₀ a + v_rep a x) ^ 2 =
      ∑ a : Fin (q₀ + 1), (Fin.snoc (α := fun _ ↦ ℝ) (u₀ x) c₀ a) ^ 2) ∧
    (∀ x i j,
      ∑ a : Fin (q₀ + 1),
        fderiv ℝ (fun y ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ y) c₀ a + v_rep a y) x (b i) *
          fderiv ℝ (fun y ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ y) c₀ a + v_rep a y) x (b j) =
      (∑ a : Fin q₀,
        fderiv ℝ (fun y ↦ u₀ y a) x (b i) * fderiv ℝ (fun y ↦ u₀ y a) x (b j)) +
        h i j x) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsq_split : ∑ a : Fin (q₀ + 1), (v_rep a x) ^ 2 =
        (∑ a : Fin q₀, (v_rep (Fin.castSucc a) x) ^ 2) + (v_rep (Fin.last q₀) x) ^ 2 :=
      Fin.sum_univ_castSucc _
    have h2c : 2 * c₀ * v_rep (Fin.last q₀) x =
        -(2 * ∑ a : Fin q₀, u₀ x a * v_rep (Fin.castSucc a) x) -
          ((∑ a : Fin q₀, (v_rep (Fin.castSucc a) x) ^ 2) + (v_rep (Fin.last q₀) x) ^ 2) := by
      conv_lhs => rw [hv_last_pt x, hsq_split]
      have hcne : c₀ ≠ 0 := hc₀.ne'
      field_simp [hcne]; ring
    have hexp : ∑ a : Fin q₀, (u₀ x a + v_rep (Fin.castSucc a) x) ^ 2 =
        (∑ a : Fin q₀, (u₀ x a) ^ 2) + 2 * (∑ a : Fin q₀, u₀ x a * v_rep (Fin.castSucc a) x) +
          ∑ a : Fin q₀, (v_rep (Fin.castSucc a) x) ^ 2 := by
      have hterm : ∀ a : Fin q₀, (u₀ x a + v_rep (Fin.castSucc a) x) ^ 2 =
          (u₀ x a) ^ 2 + 2 * (u₀ x a * v_rep (Fin.castSucc a) x) +
            (v_rep (Fin.castSucc a) x) ^ 2 := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    linarith [show (c₀ + v_rep (Fin.last q₀) x) ^ 2 =
      c₀ ^ 2 + 2 * c₀ * v_rep (Fin.last q₀) x + (v_rep (Fin.last q₀) x) ^ 2 by ring]
  · intro x i j
    have hlin1 : ∀ (y : E) (p : Fin n),
        ∑ a : Fin q₀, fderiv ℝ (fun z ↦ u₀ z a) y (b p) * v_rep (Fin.castSucc a) y =
          -φ_rep p y := by
      intro y p
      simp_rw [hv_old_pt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hA : ∑ a : Fin q₀, ∑ k : Fin n,
          fderiv ℝ (fun z ↦ u₀ z a) y (b p) * (E₁ k y a * (-φ_rep k y)) = -φ_rep p y := by
        rw [Finset.sum_comm]
        have hk : ∀ k : Fin n,
            ∑ a : Fin q₀, fderiv ℝ (fun z ↦ u₀ z a) y (b p) * (E₁ k y a * (-φ_rep k y)) =
              (if p = k then 1 else 0) * (-φ_rep k y) := fun k ↦ by
          simp_rw [← mul_assoc, ← Finset.sum_mul, h11 y p k]
        simp_rw [hk]; simp
      have hB : ∑ a : Fin q₀, ∑ r : Fin n, ∑ t : Fin n,
          fderiv ℝ (fun z ↦ u₀ z a) y (b p) *
            (E₂ r t y a * ((1 / 2 : ℝ) * (R_rep r t y - h r t y))) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul, h12 y p r t, zero_mul]
      rw [hA, hB, add_zero]
    have hlin2 : ∀ p q : Fin n,
        ∑ a : Fin q₀, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) *
            v_rep (Fin.castSucc a) x =
          (1 / 2 : ℝ) * (R_rep p q x - h p q x) := by
      intro p q
      simp_rw [hv_old_pt, mul_add, Finset.sum_add_distrib]
      have hA : ∑ a : Fin q₀, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) *
          (∑ k : Fin n, E₁ k x a * (-φ_rep k x)) = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul, h21 x p q k, zero_mul]
      have hB := h22 x (fun r t ↦ (1 / 2 : ℝ) * (R_rep r t x - h r t x))
        (fun r t ↦ by rw [hR_symm r t x, hh_symm r t x]) p q
      rw [hA, zero_add, hB]
    have hdiff_lin1 : ∀ p q : Fin n,
        (∑ a : Fin q₀, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b p)) x (b q) *
            v_rep (Fin.castSucc a) x) +
        (∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b p) *
            fderiv ℝ (v_rep (Fin.castSucc a)) x (b q)) =
          -fderiv ℝ (φ_rep p) x (b q) := by
      intro p q
      have hfun : (fun y : E ↦ ∑ a : Fin q₀,
          fderiv ℝ (fun z ↦ u₀ z a) y (b p) * v_rep (Fin.castSucc a) y) =
          fun y : E ↦ -φ_rep p y := funext fun y ↦ hlin1 y p
      have hd_lhs : HasFDerivAt (fun y : E ↦ ∑ a : Fin q₀,
          fderiv ℝ (fun z ↦ u₀ z a) y (b p) * v_rep (Fin.castSucc a) y)
          (∑ a : Fin q₀, (fderiv ℝ (fun z ↦ u₀ z a) x (b p) • fderiv ℝ (v_rep (Fin.castSucc a)) x +
            v_rep (Fin.castSucc a) x •
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b p)) x)) x :=
        HasFDerivAt.fun_sum fun a _ ↦
          ((((hu₀ a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
            (by simp) x).hasFDerivAt.fun_mul
            (((hv_cd (Fin.castSucc a)).differentiable (by simp) x).hasFDerivAt)
      have hd_rhs : HasFDerivAt (fun y : E ↦ -φ_rep p y) (-(fderiv ℝ (φ_rep p) x)) x :=
        ((hφ_cd p).differentiable (by simp) x).hasFDerivAt.neg
      rw [hfun] at hd_lhs
      have hEq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b q)) (hd_lhs.unique hd_rhs)
      simp only [sum_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
        Finset.sum_add_distrib] at hEq
      have hcomm : ∑ a : Fin q₀,
            v_rep (Fin.castSucc a) x *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b p)) x (b q) =
          ∑ a : Fin q₀,
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b p)) x (b q) *
              v_rep (Fin.castSucc a) x :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      linarith
    have hfd_add : ∀ (a : Fin (q₀ + 1)) (p : Fin n),
        fderiv ℝ (fun y ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ y) c₀ a + v_rep a y) x (b p) =
          (Fin.lastCases (0 : ℝ) (fun a' ↦ fderiv ℝ (fun y ↦ u₀ y a') x (b p)) a) +
            fderiv ℝ (v_rep a) x (b p) := by
      intro a p
      refine Fin.lastCases ?_ ?_ a
      · simp [fderiv_const_add]
      · intro a'
        simp only [Fin.snoc_castSucc, Fin.lastCases_castSucc]
        have hd := (((hu₀ a').differentiable (by simp) x).hasFDerivAt.fun_add
          ((hv_cd (Fin.castSucc a')).differentiable (by simp) x).hasFDerivAt).fderiv
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b p)) hd
    simp_rw [hfd_add]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_add]
    have hexp : ∑ a : Fin q₀,
        (fderiv ℝ (fun y ↦ u₀ y a) x (b i) + fderiv ℝ (v_rep (Fin.castSucc a)) x (b i)) *
        (fderiv ℝ (fun y ↦ u₀ y a) x (b j) + fderiv ℝ (v_rep (Fin.castSucc a)) x (b j)) =
        (∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b i) * fderiv ℝ (fun y ↦ u₀ y a) x (b j)) +
        (∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b i) *
          fderiv ℝ (v_rep (Fin.castSucc a)) x (b j)) +
        (∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b j) *
          fderiv ℝ (v_rep (Fin.castSucc a)) x (b i)) +
        (∑ a : Fin q₀, fderiv ℝ (v_rep (Fin.castSucc a)) x (b i) *
          fderiv ℝ (v_rep (Fin.castSucc a)) x (b j)) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      have hcomm : ∑ a : Fin q₀, fderiv ℝ (v_rep (Fin.castSucc a)) x (b i) *
            fderiv ℝ (fun y ↦ u₀ y a) x (b j) =
          ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b j) *
            fderiv ℝ (v_rep (Fin.castSucc a)) x (b i) :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      linarith
    rw [hexp]
    have hquad_sum : (∑ a : Fin q₀, fderiv ℝ (v_rep (Fin.castSucc a)) x (b i) *
          fderiv ℝ (v_rep (Fin.castSucc a)) x (b j)) +
        fderiv ℝ (v_rep (Fin.last q₀)) x (b i) * fderiv ℝ (v_rep (Fin.last q₀)) x (b j) =
        fderiv ℝ (φ_rep j) x (b i) + fderiv ℝ (φ_rep i) x (b j) + R_rep i j x := by
      rw [← Fin.sum_univ_castSucc (fun a : Fin (q₀ + 1) ↦
        fderiv ℝ (v_rep a) x (b i) * fderiv ℝ (v_rep a) x (b j)), ← hpde_pt i j x]
    have hd_ij := hdiff_lin1 i j; have hd_ji := hdiff_lin1 j i
    have hsymm_u0 : ∑ a : Fin q₀,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b i)) x (b j) * v_rep (Fin.castSucc a) x =
        ∑ a : Fin q₀,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b j)) x (b i) * v_rep (Fin.castSucc a) x :=
      Finset.sum_congr rfl fun a _ ↦ by rw [fderiv_fderiv_apply_symm (hu₀ a) x (b j) (b i)]
    have hl2 := hlin2 i j; linarith

/-- **Günther spherical isometric perturbation theorem**: given a smooth bounded free map
`u₀ : E → ℝ^{q₀}` with smooth bounded right-inverse fields `(E₁, E₂)` and an extra positive
constant coordinate `c₀ > 0`, for every `ε > 0` there exists `η > 0` such that any symmetric
smooth metric perturbation `h` supported in `closedBall 0 1` with `C^{finrank E + 5}` norm at most
`η` admits a smooth perturbation `v : E → ℝ^{q₀ + 1}` with `|v x a| ≤ ε`,
`‖fderiv ℝ (fun y ↦ v y a) x‖ ≤ ε`, exact spherical constraint `‖(u₀, c₀) + v‖² = ‖(u₀, c₀)‖²`,
and exact induced-metric equation
`⟨∂_i((u₀, c₀) + v), ∂_j((u₀, c₀) + v)⟩ = ⟨∂_i u₀, ∂_j u₀⟩ + h_{ij}`. -/
theorem exists_gunther_spherical_perturbation {n q₀ : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (u₀ : E → Fin q₀ → ℝ) (hu₀ : ∀ a : Fin q₀, BoundedSmooth (fun x ↦ u₀ x a))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (E₁ : Fin n → E → Fin q₀ → ℝ) (E₂ : Fin n → Fin n → E → Fin q₀ → ℝ)
    (hE₁ : ∀ j a, BoundedSmooth (fun x ↦ E₁ j x a))
    (hE₂ : ∀ i j a, BoundedSmooth (fun x ↦ E₂ i j x a))
    (h11 : ∀ x p j, ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b p) * E₁ j x a =
      if p = j then 1 else 0)
    (h12 : ∀ x p i j, ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b p) * E₂ i j x a = 0)
    (h21 : ∀ x p q j, ∑ a : Fin q₀,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) * E₁ j x a = 0)
    (h22 : ∀ x (g : Fin n → Fin n → ℝ), (∀ i j, g i j = g j i) → ∀ p q,
      ∑ a : Fin q₀, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z a) y (b q)) x (b p) *
        (∑ i : Fin n, ∑ j : Fin n, E₂ i j x a * g i j) = g p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (h : Fin n → Fin n → E → ℝ),
      (∀ i j, ContDiff ℝ ∞ (h i j)) →
      (∀ i j x, h i j x = h j i x) →
      (∀ i j, tsupport (h i j) ⊆ Metric.closedBall 0 1) →
      (∀ i j, ∀ k ≤ Module.finrank ℝ E + 5, ∀ x, ‖iteratedFDeriv ℝ k (h i j) x‖ ≤ η) →
      ∃ v : E → Fin (q₀ + 1) → ℝ,
        (∀ a, ContDiff ℝ ∞ (fun x ↦ v x a)) ∧
        (∀ x, ∑ a : Fin (q₀ + 1), (Fin.snoc (α := fun _ ↦ ℝ) (u₀ x) c₀ a + v x a) ^ 2 =
          ∑ a : Fin (q₀ + 1), (Fin.snoc (α := fun _ ↦ ℝ) (u₀ x) c₀ a) ^ 2) ∧
        (∀ x i j,
          ∑ a : Fin (q₀ + 1),
            fderiv ℝ (fun y ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ y) c₀ a + v y a) x (b i) *
              fderiv ℝ (fun y ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ y) c₀ a + v y a) x (b j) =
          (∑ a : Fin q₀,
            fderiv ℝ (fun y ↦ u₀ y a) x (b i) * fderiv ℝ (fun y ↦ u₀ y a) x (b j)) +
            h i j x) ∧
        (∀ x a, |v x a| ≤ ε) ∧
        (∀ x a, ‖fderiv ℝ (fun y ↦ v y a) x‖ ≤ ε) := by
  let s0 : ℕ := Module.finrank ℝ E + 5
  have hs0 : Module.finrank ℝ E + 4 < 2 * (s0 : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E + 4 < 2 * s0)
  have hs0_alg : Module.finrank ℝ E < 2 * (s0 : ℝ) := by linarith
  have hs0_3 : (3 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast (by omega : 3 ≤ s0)
  have hs3_alg : Module.finrank ℝ E < 2 * ((Module.finrank ℝ E + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E < 2 * (Module.finrank ℝ E + 3))
  have hs4_alg : Module.finrank ℝ E < 2 * ((s0 : ℝ) - 1) := by
    have : (Module.finrank ℝ E : ℝ) + 2 < 2 * (s0 : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E + 2 < 2 * s0)
    linarith
  choose Mu0 hMu0_nn hMu0 using fun a ↦ (hu₀ a).exists_norm_le
  choose ME1 hME1_nn hME1 using fun j a ↦ (hE₁ j a).exists_norm_le
  choose ME2 hME2_nn hME2 using fun i j a ↦ (hE₂ i j a).exists_norm_le
  obtain ⟨Kphi, hKphi_nn, hPhi_bd, hPhi_lip⟩ := exists_guntherPhi_lip (q := q₀ + 1) b hs0
  obtain ⟨KR, hKR_nn, hR_bd, hR_lip⟩ := exists_guntherR_lip (q := q₀ + 1) b hs0
  obtain ⟨Cm0, hCm0_nn, hmul0⟩ := exists_norm_mulH_le (E := E) hs0_alg
  obtain ⟨Cinf3, hCinf3_nn, hlinf3⟩ := exists_ae_norm_toLpZeroH_le (E := E) hs3_alg
  obtain ⟨Cinf0, hCinf0_nn, hlinf0⟩ := exists_ae_norm_toLpZeroH_le (E := E) hs0_alg
  obtain ⟨Cinf1, hCinf1_nn, hlinf1⟩ := exists_ae_norm_toLpZeroH_le (E := E) hs4_alg
  obtain ⟨Ch_sobolev, hCh_sobolev_nn, hmem_all⟩ :=
    exists_memSobolev_all_of_tsupport_subset_closedBall (E := E) s0
  let BE1 : ℝ := ∑ a : Fin q₀, ∑ j : Fin n, ‖smulBdd s0 (hE₁ j a)‖
  let BE2 : ℝ := ∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ‖smulBdd s0 (hE₂ i j a)‖
  let Bu0 : ℝ := ∑ a : Fin q₀, ‖smulBdd s0 (hu₀ a)‖
  have hBE1_nn : 0 ≤ BE1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBE2_nn : 0 ≤ BE2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBu0_nn : 0 ≤ Bu0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let Lquad : ℝ := (1 + c₀⁻¹ * Bu0) * (BE1 * Kphi + BE2 * (1 / 2 : ℝ) * KR) +
    c₀⁻¹ * ((q₀ + 1 : ℕ) : ℝ) * Cm0
  let Llin : ℝ := (1 + c₀⁻¹ * Bu0) * (BE2 * (1 / 2 : ℝ))
  let Dcoeff : ℝ := Cinf3 * ((2 * π) ^ 2 + 2 * π + 1)
  let Kboot : ℝ := ((1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a) *
      ((∑ a : Fin q₀, ∑ j : Fin n, ME1 j a) * Real.sqrt n +
        (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ME2 i j a) * (1 / 2 : ℝ) *
          (2 * (1 + Real.sqrt n) + 4 * (n : ℝ))) + c₀⁻¹) * Dcoeff
  let Kc1 : ℝ := Cinf0 + (n : ℝ) * Cinf1 * (2 * π)
  have hMu0_sum_nn : 0 ≤ ∑ a : Fin q₀, Mu0 a := Finset.sum_nonneg fun a _ ↦ hMu0_nn a
  have hME1_sum_nn : 0 ≤ ∑ a : Fin q₀, ∑ j : Fin n, ME1 j a :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun j _ ↦ hME1_nn j a
  have hME2_sum_nn : 0 ≤ ∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ME2 i j a :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hME2_nn i j a
  have hLquad_nn : 0 ≤ Lquad := by positivity
  have hLlin_nn : 0 ≤ Llin := by positivity
  have hKboot_nn : 0 ≤ Kboot := by positivity
  have hKc1_nn : 0 ≤ Kc1 := by positivity
  obtain ⟨δ, hδ_pos, hδ_le_quad, hδ_le_boot, hδ_le_c1⟩ :
      ∃ δ : ℝ, 0 < δ ∧ Lquad * δ ≤ 1 / 2 ∧ Kboot * δ ≤ 1 / 2 ∧ Kc1 * δ ≤ ε := by
    refine ⟨min (1 / (2 * (Lquad + Kboot + 1))) (ε / (Kc1 + 1)),
      lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
    · exact (mul_le_mul (b := Lquad + Kboot + 1) (by linarith) (min_le_left _ _) (by positivity)
        (by positivity)).trans (le_of_eq (by field_simp [show Lquad + Kboot + 1 ≠ 0 by positivity]))
    · exact (mul_le_mul (b := Lquad + Kboot + 1) (by linarith) (min_le_left _ _) (by positivity)
        (by positivity)).trans (le_of_eq (by field_simp [show Lquad + Kboot + 1 ≠ 0 by positivity]))
    · exact (mul_le_mul (b := Kc1 + 1) (by linarith) (min_le_right _ _) (by positivity)
        (by positivity)).trans (le_of_eq (by field_simp [show Kc1 + 1 ≠ 0 by positivity]))
  obtain ⟨η, hη_pos, hMh⟩ :
      ∃ η : ℝ, 0 < η ∧ Llin * (Ch_sobolev * η) ≤ δ / 2 := by
    refine ⟨δ / (2 * (Llin * Ch_sobolev + 1)), by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right
      (show Llin * Ch_sobolev ≤ Llin * Ch_sobolev + 1 by linarith)
      (by positivity : 0 ≤ δ / (2 * (Llin * Ch_sobolev + 1)))
    have h2 : (Llin * Ch_sobolev + 1) * (δ / (2 * (Llin * Ch_sobolev + 1))) = δ / 2 := by
      field_simp [show Llin * Ch_sobolev + 1 ≠ 0 by positivity]
    exact (le_of_eq (by ring)).trans (h1.trans h2.le)
  have hD_nn : 0 ≤ Cinf3 * ((2 * π) ^ 2 + 2 * π + 1) * δ :=
    mul_nonneg (mul_nonneg hCinf3_nn (by positivity)) hδ_pos.le
  have hboot_small : (((1 + c₀⁻¹ * ∑ a : Fin q₀, Mu0 a) *
      ((∑ a : Fin q₀, ∑ j : Fin n, ME1 j a) * Real.sqrt n +
        (∑ a : Fin q₀, ∑ i : Fin n, ∑ j : Fin n, ME2 i j a) * (1 / 2 : ℝ) *
          (2 * (1 + Real.sqrt n) + 4 * (n : ℝ))) + c₀⁻¹) *
      (Cinf3 * ((2 * π) ^ 2 + 2 * π + 1) * δ)) ≤ 1 / 2 :=
    (le_of_eq (by dsimp only [Kboot, Dcoeff]; ring)).trans hδ_le_boot
  refine ⟨η, hη_pos, fun h hh_cd hh_symm hh_supp hh_bd ↦ ?_⟩
  choose hH hh_toLp hh_coher hh_real hh_norm using fun i j ↦
    hmem_all (h i j) (hh_cd i j) (hh_supp i j) η hη_pos.le (hh_bd i j)
  let hH0 : Fin n → Fin n → H^{(s0 : ℝ)}(E, ℂ) := fun i j ↦ hH i j s0
  let S : Set (Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ)) :=
    {v | (∀ a, ‖v a‖ ≤ δ) ∧ (∀ a, IsRealDistr (v a).toDistr)}
  have hbound_tot : Llin * (Ch_sobolev * η) + Lquad * δ ^ 2 ≤ δ :=
    (add_le_add hMh ((le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right hδ_le_quad hδ_pos.le).trans
        (le_of_eq (by ring))))).trans (le_of_eq (add_halves δ))
  obtain ⟨hmaps, hcontract⟩ :=
    guntherMap_mapsTo_and_contracting b u₀ hu₀ hc₀ E₁ E₂ hE₁ hE₂ (s0 := s0) le_rfl
      (Mh := Ch_sobolev * η) (δ := δ) hKphi_nn hKR_nn hCm0_nn
      (mul_nonneg hCh_sobolev_nn hη_pos.le) hδ_pos.le (fun j v hv ↦ hPhi_bd j δ hδ_pos.le v hv)
      (fun j d hd u w hu hw huw ↦ hPhi_lip j δ d hδ_pos.le hd u w hu hw huw)
      (fun i j v hv ↦ hR_bd i j δ hδ_pos.le v hv)
      (fun i j d hd u w hu hw huw ↦ hR_lip i j δ d hδ_pos.le hd u w hu hw huw)
      hmul0 (fun i j ↦ hh_real i j s0) hh_norm hδ_le_quad hbound_tot
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) | ∀ a, ‖v a‖ ≤ δ} := by
      rw [show {v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) | ∀ a, ‖v a‖ ≤ δ} =
          ⋂ a, {v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) | ‖v a‖ ≤ δ} by ext v; simp]
      exact isClosed_iInter fun a ↦ isClosed_le (continuous_apply a).norm continuous_const
    have h2 : IsClosed {v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) |
        ∀ a, IsRealDistr (v a).toDistr} := by
      rw [show {v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) | ∀ a, IsRealDistr (v a).toDistr} =
          ⋂ a, (fun v : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ) ↦ v a) ⁻¹' {u | IsRealDistr u.toDistr} by
        ext v; simp]
      exact isClosed_iInter fun a ↦
        (isClosed_isRealDistr_H (Nat.cast_nonneg s0)).preimage (continuous_apply a)
    exact h1.inter h2
  have h0_mem : (0 : Fin (q₀ + 1) → H^{(s0 : ℝ)}(E, ℂ)) ∈ S :=
    ⟨fun _ ↦ by simpa using hδ_pos.le, fun _ ↦ by simp [isRealDistr_zero]⟩
  obtain ⟨v0, ⟨hv0_norm, hv0_real⟩, hv0_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hS_closed.isComplete hmaps h0_mem (edist_ne_top _ _)
  have hboot : ∀ m : ℕ, ∃ vm : Fin (q₀ + 1) → H^{((s0 + m : ℕ) : ℝ)}(E, ℂ),
      ∀ a, (vm a).toDistr = (v0 a).toDistr := by
    intro m; induction m with
    | zero => exact ⟨v0, fun _ ↦ rfl⟩
    | succ m ih =>
      obtain ⟨vm, hvm⟩ := ih
      have hs5m : Module.finrank ℝ E + 5 ≤ s0 + m := by omega
      have hfix_m : guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ (s0 + m) hs5m
          (fun i j ↦ hH i j (s0 + m)) vm = vm := by
        funext a; refine BesselPotentialSpace.ext ?_
        rw [toDistr_guntherMap_congr b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ hs5m le_rfl
          (fun i j ↦ hh_coher i j (s0 + m) s0) hvm a]
        have hfix_eq : guntherMap b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ s0 le_rfl hH0 v0 = v0 := hv0_fix.eq
        rw [congrFun hfix_eq a, hvm a]
      have hae := ae_bounds_of_s0_bound b hCinf3_nn hlinf3 hδ_pos.le v0 hv0_norm hs5m vm hvm
      have hsucc := bootstrap_step b u₀ hu₀ hc₀ E₁ E₂ hE₁ hE₂ hMu0_nn hMu0 hME1_nn hME1
        hME2_nn hME2 hD_nn hboot_small hs5m (fun i j ↦ hH i j (s0 + m))
        (fun i j ↦ hH i j (s0 + m + 1)) (fun i j ↦ hh_coher i j (s0 + m) (s0 + m + 1))
        vm hfix_m hae.1 hae.2.1 hae.2.2.1 hae.2.2.2
      exact ⟨fun a ↦ (hsucc a).toBesselPotentialSpace,
        fun a ↦ (MemSobolev.toBesselPotentialSpace_toDistr _).trans (hvm a)⟩
  obtain ⟨v_rep, φ_rep, R_rep, hv_cd, hv_ae, hv_d1, hφ_cd, hR_symm, hpde_pt, hv_old_pt,
      hv_last_pt⟩ :=
    gunther_fixedPoint_classical_eqs b u₀ hu₀ c₀ E₁ E₂ hE₁ hE₂ le_rfl h hh_cd hH0
      (fun i j ↦ hh_toLp i j s0) v0 hv0_real hv0_fix hboot
  obtain ⟨hsphere, hmetric⟩ :=
    gunther_classical_algebra b u₀ (fun a ↦ (hu₀ a).1) hc₀ E₁ E₂ h11 h12 h21 h22 h hh_symm
      v_rep φ_rep R_rep hv_cd hφ_cd hR_symm hpde_pt hv_old_pt hv_last_pt
  refine ⟨fun x a ↦ v_rep a x, hv_cd, hsphere, hmetric, ?_, ?_⟩
  · intro x a
    have hae : ∀ᵐ y ∂(volume : Measure E), |v_rep a y| ≤ Cinf0 * δ := by
      filter_upwards [hlinf0 (v0 a), hv_ae a] with y hy hv
      rw [toLpZeroH_eq_inc_toLp, hv, Complex.norm_real, Real.norm_eq_abs] at hy
      exact hy.trans (mul_le_mul_of_nonneg_left (hv0_norm a) hCinf0_nn)
    have hkc : Cinf0 ≤ Kc1 := by
      dsimp only [Kc1]; linarith [show 0 ≤ (n : ℝ) * Cinf1 * (2 * π) by positivity]
    exact (le_of_ae_le_of_continuous (hv_cd a).continuous.abs hae x).trans
      ((mul_le_mul_of_nonneg_right hkc hδ_pos.le).trans hδ_le_c1)
  · intro x a
    have hcomp : ∀ i : Fin n, |fderiv ℝ (v_rep a) x (b i)| ≤ Cinf1 * (2 * π) * δ := fun i ↦ by
      have hae : ∀ᵐ y ∂(volume : Measure E),
          |fderiv ℝ (v_rep a) y (b i)| ≤ Cinf1 * (2 * π) * δ := by
        let du : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion (r := 0) (by linarith [hs0_3])
          (lineDerivH (s0 : ℝ) (b i) (v0 a))
        filter_upwards [hlinf1 (lineDerivH (s0 : ℝ) (b i) (v0 a)),
          hv_d1 a (b i) du (by simp [du])] with y hy hdu
        rw [toLpZeroH_eq_inc_toLp, hdu, Complex.norm_real, Real.norm_eq_abs] at hy
        exact hy.trans ((mul_le_mul_of_nonneg_left
          ((norm_lineDerivH_basis_le b (s0 : ℝ) i (v0 a)).trans
            (mul_le_mul_of_nonneg_left (hv0_norm a) (by positivity))) hCinf1_nn).trans
          (le_of_eq (by ring)))
      exact le_of_ae_le_of_continuous
        (((hv_cd a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.abs hae x
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ ?_
    have hev : fderiv ℝ (v_rep a) x w =
        ∑ i : Fin n, inner ℝ (b i) w * fderiv ℝ (v_rep a) x (b i) := by
      conv_lhs => rw [← b.sum_repr' w]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hev, Real.norm_eq_abs]
    calc |∑ i : Fin n, inner ℝ (b i) w * fderiv ℝ (v_rep a) x (b i)|
        ≤ ∑ i : Fin n, |inner ℝ (b i) w * fderiv ℝ (v_rep a) x (b i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ‖w‖ * (Cinf1 * (2 * π) * δ) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) w)
            (hcomp i) (abs_nonneg _) (norm_nonneg w)
      _ = ((n : ℝ) * Cinf1 * (2 * π) * δ) * ‖w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (by dsimp only [Kc1]; linarith) hδ_pos.le).trans hδ_le_c1)
          (norm_nonneg w)

end GuntherSolver
end TauCeti
end
