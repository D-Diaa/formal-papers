/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.TorusSmooth
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Schwartz–Bruhat Spaces on Elementary Abelian Lie Groups

This module constructs the Fréchet Schwartz–Bruhat space `ElemAbelianSchwartz m n r F` on
`ElemAbelianModel m n r F := (Fin m → ℝ) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F`
(`m n r : ℕ`, `[Fintype F]`), proves its Fréchet structure (`ElemAbelianSchwartz.isFrechetSpace`),
identifies the pure-torus and pure-Euclidean cases with `SmoothTorus (Fin n)` and
`𝓢(Fin m → ℝ, ℂ)`, and builds evaluation, translation, and Gaussian witnesses.

## Main declarations

- `ElemAbelianModel`, `ElemAbelianSchwartz`, `ElemAbelianSchwartz.weight`,
  `ElemAbelianSchwartz.liftFun`, `ElemAbelianSchwartz.lift`, `ElemAbelianSchwartz.DecayBound`,
  `ElemAbelianSchwartz.continuous`.
- `ElemAbelianSchwartz.seminorm`, `ElemAbelianSchwartz.seminormFamily`,
  `ElemAbelianSchwartz.withSeminorms`, `ElemAbelianSchwartz.withSeminorms_diag`,
  `ElemAbelianSchwartz.instCompleteSpace`, `ElemAbelianSchwartz.isFrechetSpace`.
- `ElemAbelianSchwartz.evalCLM`, `ElemAbelianSchwartz.translateCLM`,
  `ElemAbelianSchwartz.finZeroTorusEquiv`, `ElemAbelianSchwartz.schwartzEquivElem`,
  `ElemAbelianSchwartz.embedSchwartzCLM`, `ElemAbelianSchwartz.gaussianWitness`,
  `ElemAbelianSchwartz.nontrivial`.

## Source correspondence

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal SchwartzMap Uniformity

namespace SchwartzBruhat

/-- The model elementary abelian Lie group `ℝ^m × 𝕋^n × ℤ^r × F`. -/
abbrev ElemAbelianModel (m n r : ℕ) (F : Type*) :=
  (Fin m → ℝ) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F

namespace ElemAbelianSchwartz

/-! ### Weight, lift, and decay bounds -/

/-- The rapid-decay weight `1 + ‖x‖ + ‖ν‖` on `(Fin m → ℝ) × (Fin r → ℤ)`. -/
@[expose] def weight {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) : ℝ :=
  1 + ‖x‖ + ‖fun i : Fin r ↦ (ν i : ℝ)‖

theorem weight_def {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) :
    weight x ν = 1 + ‖x‖ + ‖fun i : Fin r ↦ (ν i : ℝ)‖ := rfl

theorem one_le_weight {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) : 1 ≤ weight x ν := by
  have := norm_nonneg x; have := norm_nonneg (fun i : Fin r ↦ (ν i : ℝ)); rw [weight_def]; linarith

theorem weight_pos {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) : 0 < weight x ν :=
  lt_of_lt_of_le zero_lt_one (one_le_weight x ν)

theorem weight_nonneg {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) : 0 ≤ weight x ν :=
  (weight_pos x ν).le

@[simp, grind =] theorem weight_neg {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) :
    weight (-x) (-ν) = weight x ν := by
  have hν : (fun i : Fin r ↦ ((-ν) i : ℝ)) = -fun i : Fin r ↦ (ν i : ℝ) := funext fun _ ↦ by simp
  rw [weight_def, weight_def, norm_neg, hν, norm_neg]

theorem weight_add_le {m r : ℕ} (x x₀ : Fin m → ℝ) (ν ν₀ : Fin r → ℤ) :
    weight (x + x₀) (ν + ν₀) ≤ weight x₀ ν₀ * weight x ν := by
  have hx := norm_add_le x x₀
  have hν : ‖fun i : Fin r ↦ ((ν + ν₀) i : ℝ)‖ ≤
      ‖fun i : Fin r ↦ (ν i : ℝ)‖ + ‖fun i : Fin r ↦ (ν₀ i : ℝ)‖ :=
    (show (fun i : Fin r ↦ ((ν + ν₀) i : ℝ)) =
      (fun i : Fin r ↦ (ν i : ℝ)) + (fun i : Fin r ↦ (ν₀ i : ℝ)) from funext fun _ ↦ by simp) ▸
      norm_add_le _ _
  have := norm_nonneg x; have := norm_nonneg x₀
  have := norm_nonneg (fun i : Fin r ↦ (ν i : ℝ)); have := norm_nonneg (fun i : Fin r ↦ (ν₀ i : ℝ))
  rw [weight_def, weight_def, weight_def]; nlinarith

theorem weight_le_mul_add {m r : ℕ} (x x₀ : Fin m → ℝ) (ν ν₀ : Fin r → ℤ) :
    weight x ν ≤ weight x₀ ν₀ * weight (x₀ + x) (ν₀ + ν) := by
  simpa [add_comm, add_left_comm, weight_neg] using weight_add_le (x₀ + x) (-x₀) (ν₀ + ν) (-ν₀)

@[simp] theorem weight_zero_right {m : ℕ} (x : Fin m → ℝ) (ν : Fin 0 → ℤ) :
    weight x ν = 1 + ‖x‖ := by
  simp [weight_def, Subsingleton.elim (fun i : Fin 0 ↦ (ν i : ℝ)) 0]

theorem weight_zero_zero (x : Fin 0 → ℝ) (ν : Fin 0 → ℤ) : weight x ν = 1 := by
  simp [weight_zero_right, Subsingleton.elim x 0]

private lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ (2 : ℝ) ^ k * (1 + a ^ k) :=
  (add_pow_le zero_le_one ha k).trans <|
    by rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1]

/-- Lift of `f : ElemAbelianModel m n r F → ℂ` on fiber `(ν, a)` to `(Fin m → ℝ) × (Fin n → ℝ)`. -/
@[expose] def liftFun {m n r : ℕ} {F : Type*} (f : ElemAbelianModel m n r F → ℂ) (ν : Fin r → ℤ)
    (a : F) (p : (Fin m → ℝ) × (Fin n → ℝ)) : ℂ :=
  f (p.1, (fun i ↦ (p.2 i : UnitAddCircle)), ν, a)

theorem liftFun_def {m n r : ℕ} {F : Type*} (f : ElemAbelianModel m n r F → ℂ) (ν : Fin r → ℤ)
    (a : F) : liftFun f ν a = fun p ↦ f (p.1, (fun i ↦ (p.2 i : UnitAddCircle)), ν, a) := rfl

@[simp, grind =] theorem liftFun_apply {m n r : ℕ} {F : Type*} (f : ElemAbelianModel m n r F → ℂ)
    (ν : Fin r → ℤ) (a : F) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    liftFun f ν a p = f (p.1, (fun i ↦ (p.2 i : UnitAddCircle)), ν, a) := rfl

theorem periodic_liftFun {m n r : ℕ} {F : Type*} (f : ElemAbelianModel m n r F → ℂ) (ν : Fin r → ℤ)
    (a : F) (k : Fin n → ℤ) :
    Function.Periodic (liftFun f ν a) ((0 : Fin m → ℝ), fun i ↦ (k i : ℝ)) := fun ⟨x, θ⟩ ↦ by
  have hθ : (fun i : Fin n ↦ ((θ i + k i : ℝ) : UnitAddCircle)) =
      fun i : Fin n ↦ (θ i : UnitAddCircle) :=
    (TauCeti.UnitAddTorus.coe_eq_coe_iff.2 ⟨k, rfl⟩).symm
  change f (x + 0, (fun i ↦ ((θ i + k i : ℝ) : UnitAddCircle)), ν, a) =
    f (x, (fun i ↦ (θ i : UnitAddCircle)), ν, a)
  rw [add_zero, hθ]

/-- Rapid-decay `C^N` derivative bound `(weight x ν) ^ k * ‖D^j (liftFun f ν a) (x, θ)‖ ≤ C`. -/
def DecayBound {m n r : ℕ} {F : Type*} (k N : ℕ) (C : ℝ) (f : ElemAbelianModel m n r F → ℂ) :
    Prop :=
  0 ≤ C ∧ ∀ (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F), ∀ j ≤ N,
    (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ)‖ ≤ C

theorem decayBound_iff {m n r : ℕ} {F : Type*} {k N : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} :
    DecayBound k N C f ↔ 0 ≤ C ∧ ∀ (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F),
      ∀ j ≤ N, (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ)‖ ≤ C := Iff.rfl

theorem DecayBound.nonneg {m n r : ℕ} {F : Type*} {k N : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (h : DecayBound k N C f) : 0 ≤ C := h.1

theorem DecayBound.bound {m n r : ℕ} {F : Type*} {k N : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (h : DecayBound k N C f) (x : Fin m → ℝ) (θ : Fin n → ℝ)
    (ν : Fin r → ℤ) (a : F) {j : ℕ} (hj : j ≤ N) :
    (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ)‖ ≤ C := h.2 x θ ν a j hj

theorem DecayBound.mono {m n r : ℕ} {F : Type*} {k N : ℕ} {C C' : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (h : DecayBound k N C f) (hC : C ≤ C') :
    DecayBound k N C' f := ⟨h.1.trans hC, fun x θ ν a j hj ↦ (h.2 x θ ν a j hj).trans hC⟩

theorem DecayBound.of_le {m n r : ℕ} {F : Type*} {k k' N N' : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (h : DecayBound k N C f) (hk : k' ≤ k) (hN : N' ≤ N) :
    DecayBound k' N' C f :=
  ⟨h.1, fun x θ ν a j hj ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_weight x ν) hk) (norm_nonneg _)).trans
      (h.2 x θ ν a j (hj.trans hN))⟩

theorem decayBound_zero {m n r : ℕ} {F : Type*} (k N : ℕ) :
    DecayBound k N 0 (0 : ElemAbelianModel m n r F → ℂ) :=
  ⟨le_rfl, fun x θ ν a j _ ↦ by
    have h0 : liftFun (0 : ElemAbelianModel m n r F → ℂ) ν a = 0 := rfl; simp [h0]⟩

theorem DecayBound.neg {m n r : ℕ} {F : Type*} {k N : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (h : DecayBound k N C f) : DecayBound k N C (-f) :=
  ⟨h.1, fun x θ ν a j hj ↦ by
    have hneg : liftFun (-f) ν a = -liftFun f ν a := rfl
    rw [hneg, iteratedFDeriv_neg_apply, norm_neg]; exact h.2 x θ ν a j hj⟩

theorem DecayBound.add {m n r : ℕ} {F : Type*} {k N : ℕ} {C₁ C₂ : ℝ}
    {f g : ElemAbelianModel m n r F → ℂ}
    (hf : ∀ ν a, ContDiff ℝ ∞ (liftFun f ν a)) (hg : ∀ ν a, ContDiff ℝ ∞ (liftFun g ν a))
    (h₁ : DecayBound k N C₁ f) (h₂ : DecayBound k N C₂ g) : DecayBound k N (C₁ + C₂) (f + g) :=
  ⟨add_nonneg h₁.1 h₂.1, fun x θ ν a j hj ↦ by
    have hadd : liftFun (f + g) ν a = liftFun f ν a + liftFun g ν a := rfl
    rw [hadd, iteratedFDeriv_add_apply ((hf ν a).contDiffAt.of_le (mod_cast le_top))
      ((hg ν a).contDiffAt.of_le (mod_cast le_top))]
    exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (weight_nonneg x ν) k)).trans_eq
      (mul_add _ _ _)).trans (add_le_add (h₁.2 x θ ν a j hj) (h₂.2 x θ ν a j hj))⟩

theorem DecayBound.const_smul {m n r : ℕ} {F : Type*} {k N : ℕ} {C : ℝ}
    {f : ElemAbelianModel m n r F → ℂ} (hf : ∀ ν a, ContDiff ℝ ∞ (liftFun f ν a))
    (h : DecayBound k N C f) (c : ℂ) : DecayBound k N (‖c‖ * C) (c • f) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, fun x θ ν a j hj ↦ by
    have hsmul : liftFun (c • f) ν a = c • liftFun f ν a := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply ((hf ν a).contDiffAt.of_le (mod_cast le_top)),
      norm_smul, ← mul_assoc, mul_comm ((weight x ν) ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 x θ ν a j hj) (norm_nonneg c)⟩

private lemma decayBound_mul {m n r : ℕ} {F : Type*} {k₁ k₂ N : ℕ} {C₁ C₂ : ℝ}
    {f g : ElemAbelianModel m n r F → ℂ}
    (hf : ∀ ν a, ContDiff ℝ ∞ (liftFun f ν a)) (hg : ∀ ν a, ContDiff ℝ ∞ (liftFun g ν a))
    (h₁ : DecayBound k₁ N C₁ f) (h₂ : DecayBound k₂ N C₂ g) :
    DecayBound (k₁ + k₂) N ((2 : ℝ) ^ N * (C₁ * C₂)) (f * g) := by
  refine ⟨by positivity [h₁.1, h₂.1], fun x θ ν a j hj ↦ ?_⟩
  have hmul : liftFun (f * g) ν a = fun p ↦ liftFun f ν a p * liftFun g ν a p := rfl
  rw [hmul]
  calc _ ≤ (weight x ν) ^ (k₁ + k₂) * _ :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_mul_le (hf ν a) (hg ν a) (x, θ) (n := j) (mod_cast le_top))
          (pow_nonneg (weight_nonneg x ν) _)
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (((weight x ν) ^ k₁ * ‖iteratedFDeriv ℝ i (liftFun f ν a) (x, θ)‖) *
            ((weight x ν) ^ k₂ * ‖iteratedFDeriv ℝ (j - i) (liftFun g ν a) (x, θ)‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C₁ * C₂) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul (h₁.2 x θ ν a i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj))
            (h₂.2 x θ ν a (j - i) ((Nat.sub_le j i).trans hj))
            (mul_nonneg (pow_nonneg (weight_nonneg x ν) k₂) (norm_nonneg _)) h₁.1)
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (C₁ * C₂) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ N * (C₁ * C₂) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg h₁.1 h₂.1)

end ElemAbelianSchwartz

/-! ### The Schwartz–Bruhat space `ElemAbelianSchwartz m n r F` -/

/-- The Fréchet Schwartz–Bruhat space `𝓢(ℝ^m × 𝕋^n × ℤ^r × F, ℂ)` on `ElemAbelianModel m n r F`. -/
structure ElemAbelianSchwartz (m n r : ℕ) (F : Type*) [Fintype F] where
  /-- The underlying complex-valued function on `ElemAbelianModel m n r F`. -/
  toFun : ElemAbelianModel m n r F → ℂ
  /-- Smoothness of the lift on each fiber `(ν, a)` to `(Fin m → ℝ) × (Fin n → ℝ)`. -/
  smooth' : ∀ (ν : Fin r → ℤ) (a : F), ContDiff ℝ ∞ (ElemAbelianSchwartz.liftFun toFun ν a)
  /-- Rapid decay of all iterated derivatives against polynomial powers of `weight`. -/
  decay' : ∀ k N : ℕ, ∃ C : ℝ, ∀ (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F),
    ∀ j ≤ N, (ElemAbelianSchwartz.weight x ν) ^ k *
      ‖iteratedFDeriv ℝ j (ElemAbelianSchwartz.liftFun toFun ν a) (x, θ)‖ ≤ C

namespace ElemAbelianSchwartz

variable {m n r : ℕ} {F : Type*} [Fintype F]

/-! ### Coercions, lifts, continuity, and algebraic structure -/

instance instFunLike : FunLike (ElemAbelianSchwartz m n r F) (ElemAbelianModel m n r F) ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : ElemAbelianSchwartz m n r F} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : ElemAbelianModel m n r F → ℂ)
    (hs : ∀ ν a, ContDiff ℝ ∞ (liftFun f ν a))
    (hd : ∀ k N : ℕ, ∃ C : ℝ, ∀ x θ ν a, ∀ j ≤ N,
      (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ)‖ ≤ C) :
    ⇑(⟨f, hs, hd⟩ : ElemAbelianSchwartz m n r F) = f := rfl

/-- The lift of `f` on fiber `(ν, a)` to `(Fin m → ℝ) × (Fin n → ℝ)`. -/
@[expose] def lift (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) : ℂ := liftFun f ν a p

theorem lift_def (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F) :
    f.lift ν a = liftFun f ν a := rfl

@[simp, grind =] theorem lift_apply (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    f.lift ν a p = f (p.1, (fun i ↦ (p.2 i : UnitAddCircle)), ν, a) := rfl

@[fun_prop] theorem contDiff_lift (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (f.lift ν a) := f.smooth' ν a

@[continuity, fun_prop]
protected theorem continuous [TopologicalSpace F] [DiscreteTopology F]
    (f : ElemAbelianSchwartz m n r F) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro ⟨x₀, θ₀, ν₀, a₀⟩
  have hfiber : Continuous fun q : (Fin m → ℝ) × UnitAddTorus (Fin n) ↦ f (q.1, q.2, ν₀, a₀) := by
    have hq : IsOpenQuotientMap (Prod.map (id : (Fin m → ℝ) → (Fin m → ℝ))
        (fun θ : Fin n → ℝ ↦ fun i ↦ (θ i : UnitAddCircle))) :=
      ⟨Function.Surjective.prodMap Function.surjective_id TauCeti.UnitAddTorus.surjective_coe,
        continuous_id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous,
        IsOpenMap.id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap⟩
    exact hq.isQuotientMap.continuous_iff.2 (f.contDiff_lift ν₀ a₀).continuous
  let U : Set (ElemAbelianModel m n r F) := Set.univ ×ˢ (Set.univ ×ˢ ({ν₀} ×ˢ {a₀}))
  have hopen : IsOpen U :=
    isOpen_univ.prod (isOpen_univ.prod ((isOpen_discrete {ν₀}).prod (isOpen_discrete {a₀})))
  refine (hfiber.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds (by simp [U] : (x₀, θ₀, ν₀, a₀) ∈ U)] with ⟨x, θ, ν, a⟩ hp
  rcases hp with ⟨-, -, hν, ha⟩; simp only [Set.mem_singleton_iff] at hν ha; subst hν; subst ha; rfl

theorem exists_decayBound (f : ElemAbelianSchwartz m n r F) (k N : ℕ) :
    ∃ C : ℝ, DecayBound k N C f := by
  obtain ⟨C, hC⟩ := f.decay' k N
  exact ⟨max C 0, le_max_right C 0, fun x θ ν a j hj ↦ (hC x θ ν a j hj).trans (le_max_left C 0)⟩

instance instZero : Zero (ElemAbelianSchwartz m n r F) :=
  ⟨⟨0, fun _ _ ↦ contDiff_const,
    fun k N ↦ ⟨0, fun x θ ν a _ hj ↦ (decayBound_zero k N).bound x θ ν a hj⟩⟩⟩

instance instInhabited : Inhabited (ElemAbelianSchwartz m n r F) := ⟨0⟩

instance instAdd : Add (ElemAbelianSchwartz m n r F) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, fun ν a ↦ (f.smooth' ν a).add (g.smooth' ν a), fun k N ↦ by
    obtain ⟨C₁, hC₁⟩ := f.exists_decayBound k N; obtain ⟨C₂, hC₂⟩ := g.exists_decayBound k N
    exact ⟨C₁ + C₂, fun x θ ν a _ hj ↦ (hC₁.add f.smooth' g.smooth' hC₂).bound x θ ν a hj⟩⟩⟩

instance instNeg : Neg (ElemAbelianSchwartz m n r F) :=
  ⟨fun f ↦ ⟨-⇑f, fun ν a ↦ (f.smooth' ν a).neg, fun k N ↦ by
    obtain ⟨C, hC⟩ := f.exists_decayBound k N
    exact ⟨C, fun x θ ν a _ hj ↦ hC.neg.bound x θ ν a hj⟩⟩⟩

instance instSub : Sub (ElemAbelianSchwartz m n r F) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, fun ν a ↦ (f.smooth' ν a).sub (g.smooth' ν a), fun k N ↦ by
    obtain ⟨C₁, hC₁⟩ := f.exists_decayBound k N; obtain ⟨C₂, hC₂⟩ := g.exists_decayBound k N
    have hgn : ∀ ν a, ContDiff ℝ ∞ (liftFun (-⇑g) ν a) := fun ν a ↦ (g.smooth' ν a).neg
    refine ⟨C₁ + C₂, fun x θ ν a _ hj ↦ ?_⟩; rw [sub_eq_add_neg]
    exact (hC₁.add f.smooth' hgn hC₂.neg).bound x θ ν a hj⟩⟩

instance instSMul : SMul ℂ (ElemAbelianSchwartz m n r F) :=
  ⟨fun c f ↦ ⟨c • ⇑f, fun ν a ↦ (f.smooth' ν a).const_smul c, fun k N ↦ by
    obtain ⟨C, hC⟩ := f.exists_decayBound k N
    exact ⟨‖c‖ * C, fun x θ ν a _ hj ↦ (hC.const_smul f.smooth' c).bound x θ ν a hj⟩⟩⟩

instance instNSMul : SMul ℕ (ElemAbelianSchwartz m n r F) :=
  ⟨fun c f ↦ ⟨c • ⇑f, fun ν a ↦
      (show liftFun (c • ⇑f) ν a = (c : ℂ) • liftFun f ν a from funext fun _ ↦ by simp [liftFun]) ▸
        (f.smooth' ν a).const_smul (c : ℂ), fun k N ↦ by
      obtain ⟨C, hC⟩ := f.exists_decayBound k N
      exact ⟨‖(c : ℂ)‖ * C, fun x θ ν a _ hj ↦
        (show c • (f : ElemAbelianModel m n r F → ℂ) = (c : ℂ) • ⇑f from funext fun _ ↦ by simp) ▸
          (hC.const_smul f.smooth' (c : ℂ)).bound x θ ν a hj⟩⟩⟩

instance instZSMul : SMul ℤ (ElemAbelianSchwartz m n r F) :=
  ⟨fun c f ↦ ⟨c • ⇑f, fun ν a ↦
      (show liftFun (c • ⇑f) ν a = (c : ℂ) • liftFun f ν a from funext fun _ ↦ by simp [liftFun]) ▸
        (f.smooth' ν a).const_smul (c : ℂ), fun k N ↦ by
      obtain ⟨C, hC⟩ := f.exists_decayBound k N
      exact ⟨‖(c : ℂ)‖ * C, fun x θ ν a _ hj ↦
        (show c • (f : ElemAbelianModel m n r F → ℂ) = (c : ℂ) • ⇑f from funext fun _ ↦ by simp) ▸
          (hC.const_smul f.smooth' (c : ℂ)).bound x θ ν a hj⟩⟩⟩

noncomputable instance instSMulReal : SMul ℝ (ElemAbelianSchwartz m n r F) :=
  ⟨fun c f ↦ ⟨c • ⇑f, fun ν a ↦
      (show liftFun (c • ⇑f) ν a = (c : ℂ) • liftFun f ν a from funext fun _ ↦ Complex.real_smul) ▸
        (f.smooth' ν a).const_smul (c : ℂ), fun k N ↦ by
      obtain ⟨C, hC⟩ := f.exists_decayBound k N
      exact ⟨‖(c : ℂ)‖ * C, fun x θ ν a _ hj ↦
        (show c • (f : ElemAbelianModel m n r F → ℂ) = (c : ℂ) • ⇑f from
          funext fun _ ↦ Complex.real_smul) ▸
          (hC.const_smul f.smooth' (c : ℂ)).bound x θ ν a hj⟩⟩⟩

instance instAddCommGroup : AddCommGroup (ElemAbelianSchwartz m n r F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℂ (ElemAbelianSchwartz m n r F) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

noncomputable instance instModuleReal : Module ℝ (ElemAbelianSchwartz m n r F) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

instance instIsScalarTower : IsScalarTower ℝ ℂ (ElemAbelianSchwartz m n r F) where
  smul_assoc r c f := by ext p; exact smul_assoc r c (f p)

instance instSMulCommClass : SMulCommClass ℝ ℂ (ElemAbelianSchwartz m n r F) where
  smul_comm r c f := by ext p; exact smul_comm r c (f p)

instance instMul : Mul (ElemAbelianSchwartz m n r F) :=
  ⟨fun f g ↦ ⟨⇑f * ⇑g, fun ν a ↦ (f.smooth' ν a).mul (g.smooth' ν a), fun k N ↦ by
    obtain ⟨C₁, hC₁⟩ := f.exists_decayBound k N; obtain ⟨C₂, hC₂⟩ := g.exists_decayBound 0 N
    have hmul := decayBound_mul f.smooth' g.smooth' hC₁ hC₂
    rw [add_zero] at hmul; exact ⟨_, fun x θ ν a _ hj ↦ hmul.bound x θ ν a hj⟩⟩⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : ElemAbelianSchwartz m n r F) = 0 := rfl

@[simp, grind =] theorem coe_add (f g : ElemAbelianSchwartz m n r F) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp, grind =] theorem coe_neg (f : ElemAbelianSchwartz m n r F) : ⇑(-f) = -⇑f := rfl

@[simp, grind =] theorem coe_sub (f g : ElemAbelianSchwartz m n r F) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp, grind =] theorem coe_smul (c : ℂ) (f : ElemAbelianSchwartz m n r F) :
    ⇑(c • f) = c • ⇑f := rfl

@[simp, grind =] theorem coe_real_smul (c : ℝ) (f : ElemAbelianSchwartz m n r F) :
    ⇑(c • f) = c • ⇑f := rfl

@[simp, grind =] theorem coe_mul (f g : ElemAbelianSchwartz m n r F) : ⇑(f * g) = ⇑f * ⇑g := rfl

@[simp, grind =] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ElemAbelianSchwartz m n r F) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ :
    ElemAbelianSchwartz m n r F →+ (ElemAbelianModel m n r F → ℂ)) f s

/-! ### Canonical rapid-decay `C^N` seminorms -/

private noncomputable def seminormFun (k N : ℕ) (f : ElemAbelianSchwartz m n r F) : ℝ :=
  sInf {C : ℝ | DecayBound k N C f}

private lemma decayBound_seminormFun (k N : ℕ) (f : ElemAbelianSchwartz m n r F) :
    DecayBound k N (seminormFun k N f) f :=
  ⟨le_csInf (f.exists_decayBound k N) fun _ hC ↦ hC.nonneg,
    fun x θ ν a j hj ↦ le_csInf (f.exists_decayBound k N) fun _ hC ↦ hC.2 x θ ν a j hj⟩

private lemma seminormFun_le_iff {k N : ℕ} {f : ElemAbelianSchwartz m n r F} {C : ℝ} :
    seminormFun k N f ≤ C ↔ DecayBound k N C f :=
  ⟨fun h ↦ (decayBound_seminormFun k N f).mono h,
    fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.nonneg⟩ h⟩

private lemma seminormFun_smul (k N : ℕ) (c : ℂ) (f : ElemAbelianSchwartz m n r F) :
    seminormFun k N (c • f) = ‖c‖ * seminormFun k N f := by
  refine le_antisymm
    (seminormFun_le_iff.2 ((decayBound_seminormFun k N f).const_smul f.smooth' c)) ?_
  by_cases hc : c = 0
  · subst hc; rw [norm_zero, zero_mul]; exact (decayBound_seminormFun k N _).nonneg
  · have h2 : seminormFun k N (c⁻¹ • (c • f)) ≤ ‖c⁻¹‖ * seminormFun k N (c • f) :=
      seminormFun_le_iff.2 ((decayBound_seminormFun k N (c • f)).const_smul (c • f).smooth' c⁻¹)
    rw [inv_smul_smul₀ hc, norm_inv] at h2
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    exact (mul_le_mul_of_nonneg_left h2 hcpos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul])

/-- The canonical rapid-decay `C^N` seminorm on `ElemAbelianSchwartz m n r F`. -/
noncomputable def seminorm (k N : ℕ) : Seminorm ℂ (ElemAbelianSchwartz m n r F) where
  toFun := seminormFun k N
  map_zero' := le_antisymm (seminormFun_le_iff.2 (decayBound_zero k N))
    (decayBound_seminormFun k N 0).nonneg
  add_le' f g := seminormFun_le_iff.2 <|
    (decayBound_seminormFun k N f).add f.smooth' g.smooth' (decayBound_seminormFun k N g)
  neg' f := le_antisymm (seminormFun_le_iff.2 (decayBound_seminormFun k N f).neg)
    (seminormFun_le_iff.2 (by
      simpa only [coe_neg, neg_neg] using (decayBound_seminormFun k N (-f)).neg))
  smul' := seminormFun_smul k N

theorem seminorm_def (k N : ℕ) (f : ElemAbelianSchwartz m n r F) :
    seminorm k N f = sInf {C : ℝ | DecayBound k N C f} := (rfl)

theorem decayBound_seminorm (k N : ℕ) (f : ElemAbelianSchwartz m n r F) :
    DecayBound k N (seminorm k N f) f := decayBound_seminormFun k N f

theorem seminorm_le_iff {k N : ℕ} {f : ElemAbelianSchwartz m n r F} {C : ℝ} :
    seminorm k N f ≤ C ↔ DecayBound k N C f := seminormFun_le_iff

theorem weight_pow_mul_norm_iteratedFDeriv_le_seminorm (k N j : ℕ) (hj : j ≤ N)
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F) :
    (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (f.lift ν a) (x, θ)‖ ≤ seminorm k N f :=
  (decayBound_seminorm k N f).bound x θ ν a hj

theorem norm_iteratedFDeriv_le_seminorm (k N j : ℕ) (hj : j ≤ N)
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F) :
    ‖iteratedFDeriv ℝ j (f.lift ν a) (x, θ)‖ ≤ seminorm k N f :=
  ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_weight x ν))
    (norm_nonneg _))).trans (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x θ ν a)

theorem weight_pow_mul_norm_apply_le_seminorm (k N : ℕ) (f : ElemAbelianSchwartz m n r F)
    (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F) :
    (weight x ν) ^ k * ‖f (x, θ, ν, a)‖ ≤ seminorm k N f := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
  simpa [lift_apply, norm_iteratedFDeriv_zero] using
    weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N 0 (Nat.zero_le N) f x y ν a

theorem norm_apply_le_seminorm (k N : ℕ) (f : ElemAbelianSchwartz m n r F)
    (p : ElemAbelianModel m n r F) : ‖f p‖ ≤ seminorm k N f := by
  rcases p with ⟨x, θ, ν, a⟩
  exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_weight x ν))
    (norm_nonneg _))).trans (weight_pow_mul_norm_apply_le_seminorm k N f x θ ν a)

theorem seminorm_mono {k₁ k₂ N₁ N₂ : ℕ} (hk : k₁ ≤ k₂) (hN : N₁ ≤ N₂) :
    seminorm (m := m) (n := n) (r := r) (F := F) k₁ N₁ ≤ seminorm k₂ N₂ := fun f ↦
  seminorm_le_iff.2 ((decayBound_seminorm k₂ N₂ f).of_le hk hN)

theorem seminorm_mul_le (k₁ k₂ N : ℕ) (f g : ElemAbelianSchwartz m n r F) :
    seminorm (k₁ + k₂) N (f * g) ≤ (2 : ℝ) ^ N * (seminorm k₁ N f * seminorm k₂ N g) :=
  seminorm_le_iff.2 <|
    decayBound_mul f.smooth' g.smooth' (decayBound_seminorm k₁ N f) (decayBound_seminorm k₂ N g)

/-- The `ℕ × ℕ`-indexed family of canonical Schwartz–Bruhat seminorms. -/
noncomputable def seminormFamily : SeminormFamily ℂ (ElemAbelianSchwartz m n r F) (ℕ × ℕ) :=
  fun p ↦ seminorm p.1 p.2

@[simp, grind =] theorem seminormFamily_apply (k N : ℕ) (f : ElemAbelianSchwartz m n r F) :
    seminormFamily (m := m) (n := n) (r := r) (F := F) (k, N) f = seminorm k N f := (rfl)

theorem monotone_seminorm_diag :
    Monotone (fun k : ℕ ↦ seminorm (m := m) (n := n) (r := r) (F := F) k k) :=
  fun _ _ h ↦ seminorm_mono h h

/-! ### Locally convex, uniform, and Fréchet space structure -/

noncomputable instance instTopologicalSpace : TopologicalSpace (ElemAbelianSchwartz m n r F) :=
  (SeminormFamily.moduleFilterBasis (seminormFamily (m := m) (n := n) (r := r) (F := F))).topology'

theorem withSeminorms : WithSeminorms (seminormFamily (m := m) (n := n) (r := r) (F := F)) := ⟨rfl⟩

theorem withSeminorms_diag :
    WithSeminorms (fun k : ℕ ↦ seminorm (m := m) (n := n) (r := r) (F := F) k k) := by
  refine (withSeminorms (m := m) (n := n) (r := r) (F := F)).congr
    (fun k ↦ ⟨{(k, k)}, 1, fun f ↦ by simp⟩) fun ⟨k, N⟩ ↦ ⟨{max k N}, 1, fun f ↦ ?_⟩
  rw [Finset.sup_singleton, one_smul]; exact seminorm_mono (le_max_left k N) (le_max_right k N) f

instance instContinuousSMul : ContinuousSMul ℂ (ElemAbelianSchwartz m n r F) :=
  (SeminormFamily.moduleFilterBasis
    (seminormFamily (m := m) (n := n) (r := r) (F := F))).continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (ElemAbelianSchwartz m n r F) where
  continuous_smul := by
    have h : (fun p : ℝ × ElemAbelianSchwartz m n r F ↦ p.1 • p.2) = fun p ↦ (p.1 : ℂ) • p.2 :=
      funext fun ⟨c, f⟩ ↦ by ext q; exact Complex.real_smul
    rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ElemAbelianSchwartz m n r F) :=
  (SeminormFamily.addGroupFilterBasis
    (seminormFamily (m := m) (n := n) (r := r) (F := F))).isTopologicalAddGroup

noncomputable instance instUniformSpace : UniformSpace (ElemAbelianSchwartz m n r F) :=
  fast_instance%
    (SeminormFamily.addGroupFilterBasis
      (seminormFamily (m := m) (n := n) (r := r) (F := F))).uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (ElemAbelianSchwartz m n r F) :=
  (SeminormFamily.addGroupFilterBasis
    (seminormFamily (m := m) (n := n) (r := r) (F := F))).isUniformAddGroup

instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul ℂ (ElemAbelianSchwartz m n r F) where
  uniformContinuous_const_smul c := uniformContinuous_of_continuousAt_zero
    (LinearMap.lsmul ℂ (ElemAbelianSchwartz m n r F) c).toAddMonoidHom
    (continuous_const_smul c).continuousAt

instance instUniformContinuousConstSMulReal :
    UniformContinuousConstSMul ℝ (ElemAbelianSchwartz m n r F) where
  uniformContinuous_const_smul c := uniformContinuous_of_continuousAt_zero
    (LinearMap.lsmul ℝ (ElemAbelianSchwartz m n r F) c).toAddMonoidHom
    (continuous_const_smul c).continuousAt

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ElemAbelianSchwartz m n r F) :=
  withSeminorms.toLocallyConvexSpace

instance instPolynormableSpace : PolynormableSpace ℂ (ElemAbelianSchwartz m n r F) :=
  withSeminorms.toPolynormableSpace

instance instFirstCountableTopology : FirstCountableTopology (ElemAbelianSchwartz m n r F) :=
  withSeminorms.firstCountableTopology

private lemma continuous_of_norm_le_seminorm {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (T : ElemAbelianSchwartz m n r F →ₗ[ℂ] G) (k N : ℕ) (C : ℝ≥0)
    (hT : ∀ f : ElemAbelianSchwartz m n r F, ‖T f‖ ≤ (C : ℝ) * seminorm k N f) : Continuous T :=
  WithSeminorms.continuous_normedSpace_rng G withSeminorms T ⟨{(k, N)}, C, fun f ↦ by
    simpa only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
      FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def, smul_eq_mul, seminormFamily_apply] using
      hT f⟩

instance instT2Space : T2Space (ElemAbelianSchwartz m n r F) :=
  T2Space.of_injective_continuous DFunLike.coe_injective <| continuous_pi fun p ↦
    continuous_of_norm_le_seminorm ⟨⟨fun f ↦ f p, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 0 0 1 fun f ↦ by
      simpa using norm_apply_le_seminorm 0 0 f p

section Completeness

private local instance instFactOneLeTopElemSchwartz : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

private abbrev JetIdx (m n r : ℕ) (F : Type*) := ((Fin m → ℝ) × (Fin n → ℝ)) × (Fin r → ℤ) × F

private abbrev JetSpace (m n j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin m → ℝ) × (Fin n → ℝ)) ℂ

private noncomputable abbrev JetLInf (m n r : ℕ) (F : Type*) (j : ℕ) :=
  lp (fun _ : JetIdx m n r F ↦ JetSpace m n j) (⊤ : ENNReal)

private noncomputable def weightedJet (k j : ℕ) (f : ElemAbelianSchwartz m n r F) :
    JetLInf m n r F j :=
  ⟨fun q ↦ ((weight q.1.1 q.2.1) ^ k : ℝ) • iteratedFDeriv ℝ j (f.lift q.2.1 q.2.2) q.1,
    memℓp_infty ⟨seminorm k j f, by
      rintro _ ⟨⟨⟨x, θ⟩, ν, a⟩, rfl⟩
      change ‖((weight x ν) ^ k : ℝ) • iteratedFDeriv ℝ j (f.lift ν a) (x, θ)‖ ≤ seminorm k j f
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (weight_nonneg x ν) k)]
      exact weight_pow_mul_norm_iteratedFDeriv_le_seminorm k j j le_rfl f x θ ν a⟩⟩

private lemma norm_weightedJet_le (k N j : ℕ) (hj : j ≤ N) (f : ElemAbelianSchwartz m n r F) :
    ‖weightedJet k j f‖ ≤ seminorm k N f :=
  lp.norm_le_of_forall_le (apply_nonneg _ _) fun ⟨⟨x, θ⟩, ν, a⟩ ↦ by
    change ‖((weight x ν) ^ k : ℝ) • iteratedFDeriv ℝ j (f.lift ν a) (x, θ)‖ ≤ seminorm k N f
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (weight_nonneg x ν) k)]
    exact weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x θ ν a

private noncomputable def weightedJetPiLM :
    ElemAbelianSchwartz m n r F →ₗ[ℂ] ∀ kj : ℕ × ℕ, JetLInf m n r F kj.2 where
  toFun f kj := weightedJet kj.1 kj.2 f
  map_add' f g := funext fun ⟨k, j⟩ ↦ by
    ext ⟨⟨x, θ⟩, ν, a⟩ v
    have hadd := iteratedFDeriv_add_apply ((f.contDiff_lift ν a).contDiffAt.of_le (mod_cast le_top))
      ((g.contDiff_lift ν a).contDiffAt.of_le (mod_cast le_top)) (x := (x, θ)) (i := j)
    change (((weight x ν) ^ k : ℝ) • iteratedFDeriv ℝ j (f.lift ν a + g.lift ν a) (x, θ)) v = _
    rw [hadd, smul_add, add_apply]; rfl
  map_smul' c f := funext fun ⟨k, j⟩ ↦ by
    ext ⟨⟨x, θ⟩, ν, a⟩ v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.contDiff_lift ν a).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := (x, θ)) (i := j)
    change (((weight x ν) ^ k : ℝ) • iteratedFDeriv ℝ j (c • f.lift ν a) (x, θ)) v = _
    rw [hsmul, smul_comm, smul_apply]; rfl

private lemma seminorm_eq_finsetSup_norm_weightedJet (k N : ℕ) :
    seminorm (m := m) (n := n) (r := r) (F := F) k N =
      (Finset.range (N + 1)).sup (fun j ↦ (normSeminorm ℂ _).comp
        ((LinearMap.proj (k, j)).comp
          (weightedJetPiLM (m := m) (n := n) (r := r) (F := F)))) := by
  ext f; apply le_antisymm
  · rw [seminorm_le_iff, decayBound_iff]
    refine ⟨apply_nonneg _ _, fun x θ ν a j hj ↦ ?_⟩
    have hle := Finset.le_sup (f := fun i ↦ (normSeminorm ℂ _).comp
      ((LinearMap.proj (k, i)).comp (weightedJetPiLM (m := m) (n := n) (r := r) (F := F))))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) f
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedJet k j f) ((x, θ), ν, a)
    change ‖((weight x ν) ^ k : ℝ) • iteratedFDeriv ℝ j (f.lift ν a) (x, θ)‖ ≤ _ at hpt
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (weight_nonneg x ν) k)] at hpt
    exact hpt.trans hle
  · exact (Finset.sup_le fun j hj ↦ show ((normSeminorm ℂ _).comp
        ((LinearMap.proj (k, j)).comp (weightedJetPiLM (m := m) (n := n) (r := r) (F := F)))) ≤
          seminorm k N from
      fun g ↦ norm_weightedJet_le k N j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) g) f

private lemma isUniformInducing_weightedJetPiLM :
    IsUniformInducing (weightedJetPiLM (m := m) (n := n) (r := r) (F := F)) := by
  let q : SeminormFamily ℂ (ElemAbelianSchwartz m n r F) (ℕ × ℕ) :=
    fun kj ↦ (normSeminorm ℂ _).comp ((LinearMap.proj kj).comp weightedJetPiLM)
  have hpi := (withSeminorms_pi (𝕜 := ℂ) (E := fun kj : ℕ × ℕ ↦ JetLInf m n r F kj.2)
    fun kj ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hnhds : 𝓝 (0 : ElemAbelianSchwartz m n r F) =
      (𝓝 (0 : ∀ kj : ℕ × ℕ, JetLInf m n r F kj.2)).comap weightedJetPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 withSeminorms,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    trans (⨅ kj : ℕ × ℕ, Filter.comap (q kj) (𝓝 0))
    · refine le_antisymm (le_iInf fun ⟨k, j⟩ ↦ (iInf_le _ (k, j)).trans fun U hU ↦ ?_)
        (le_iInf fun ⟨k, N⟩ U hU ↦ ?_)
      · rw [Filter.mem_comap] at hU ⊢; obtain ⟨V, hV, hVU⟩ := hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
        refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun f hf ↦ hVU (hball ?_)⟩
        rw [Set.mem_preimage] at hf
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (apply_nonneg _ _)] at hf ⊢
        exact (norm_weightedJet_le k j j le_rfl f).trans_lt hf
      · rw [Filter.mem_comap] at hU; obtain ⟨V, hV, hVU⟩ := hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
        have hmem : (⋂ j ∈ Finset.range (N + 1), q (k, j) ⁻¹' Metric.ball 0 ε) ∈
            ⨅ kj : ℕ × ℕ, Filter.comap (q kj) (𝓝 0) :=
          Filter.biInter_finset_mem (Finset.range (N + 1)) |>.2 fun j _ ↦
            Filter.mem_iInf_of_mem (k, j) ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, Subset.rfl⟩
        refine Filter.mem_of_superset hmem fun f hf ↦ hVU (hball ?_)
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (apply_nonneg _ _),
          seminormFamily_apply, seminorm_eq_finsetSup_norm_weightedJet k N]
        refine Seminorm.finset_sup_apply_lt hε fun j hj ↦ ?_
        have hfj := Set.mem_iInter₂.1 hf j hj
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
          Real.norm_of_nonneg (apply_nonneg _ _)] at hfj; exact hfj
    · exact iInf_congr fun kj ↦ by rw [Filter.comap_comap]; rfl
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map weightedJetPiLM weightedJetPiLM) (𝓤 _) = _
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨f, g⟩; exact (map_sub weightedJetPiLM g f).symm

instance instCompleteSpace : CompleteSpace (ElemAbelianSchwartz m n r F) := by
  refine ⟨fun {l} hl ↦ ?_⟩; have := hl.1
  have huni := isUniformInducing_weightedJetPiLM (m := m) (n := n) (r := r) (F := F)
  have hcoord_ex (kj : ℕ × ℕ) : ∃ y, Tendsto (fun f ↦ weightedJet kj.1 kj.2 f) l (𝓝 y) :=
    @CompleteSpace.complete _ _ (lp.completeSpace (E := fun _ : JetIdx m n r F ↦ JetSpace m n kj.2))
      _ ((hl.map huni.uniformContinuous).map (Pi.uniformContinuous_proj _ kj))
  choose g hg_coord using hcoord_ex
  have hg : Tendsto (weightedJetPiLM (m := m) (n := n) (r := r) (F := F)) l (𝓝 g) :=
    tendsto_pi_nhds.2 hg_coord
  have hpt_tendsto (k j : ℕ) (q : JetIdx m n r F) :
      Tendsto (fun f ↦ (weightedJet k j f) q) l (𝓝 (g (k, j) q)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hg_coord (k, j))) ε hε] with f hf
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedJet k j f - g (k, j)) q
    rw [lp.coeFn_sub, Pi.sub_apply, ← dist_eq_norm] at hpt
    exact hpt.trans_lt (by simpa [dist_eq_norm] using hf)
  have hunif (ν : Fin r → ℤ) (a : F) (j : ℕ) :
      TendstoUniformly (fun f : ElemAbelianSchwartz m n r F ↦ iteratedFDeriv ℝ j (f.lift ν a))
        (fun p ↦ g (0, j) (p, ν, a)) l := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hg_coord (0, j))) ε hε] with f hf p
    rw [dist_comm]
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedJet 0 j f - g (0, j)) (p, ν, a)
    have h0 : (weightedJet 0 j f) (p, ν, a) = iteratedFDeriv ℝ j (f.lift ν a) p := by
      simp [weightedJet]
    rw [lp.coeFn_sub, Pi.sub_apply, h0, ← dist_eq_norm] at hpt
    exact hpt.trans_lt (by simpa [dist_eq_norm] using hf)
  let h (ν : Fin r → ℤ) (a : F) (p : (Fin m → ℝ) × (Fin n → ℝ)) : ℂ :=
    (g (0, 0) (p, ν, a)).curry0
  have hlim (ν : Fin r → ℤ) (a : F) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
      Tendsto (fun f : ElemAbelianSchwartz m n r F ↦ f.lift ν a p) l (𝓝 (h ν a p)) := by
    simpa [Function.comp_def, h] using
      ((continuousMultilinearCurryFin0 ℝ ((Fin m → ℝ) × (Fin n → ℝ)) ℂ).continuous.tendsto _).comp
        ((hunif ν a 0).tendsto_at p)
  have hp (ν : Fin r → ℤ) (a : F) :
      HasFTaylorSeriesUpTo (⊤ : ℕ∞) (h ν a) fun p j ↦ g (0, j) (p, ν, a) :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.contDiff_lift ν a).ftaylorSeries)
      (fun j _ ↦ (hunif ν a j).tendstoLocallyUniformly) (hlim ν a)
  have hper (ν : Fin r → ℤ) (a : F) (k : Fin n → ℤ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
      h ν a (p.1, p.2 + fun i ↦ (k i : ℝ)) = h ν a p := by
    rcases p with ⟨x, θ⟩
    have heq : (fun f : ElemAbelianSchwartz m n r F ↦ f.lift ν a (x, θ + fun i ↦ (k i : ℝ))) =
        fun f ↦ f.lift ν a (x, θ) := funext fun f ↦ by
      simpa only [lift_def, Prod.mk_add_mk, add_zero] using periodic_liftFun f ν a k (x, θ)
    exact tendsto_nhds_unique (hlim ν a (x, θ + fun i ↦ (k i : ℝ))) (heq ▸ hlim ν a (x, θ))
  let f₀_fun : ElemAbelianModel m n r F → ℂ :=
    fun q ↦ h q.2.2.1 q.2.2.2 (q.1, fun i ↦ (q.2.1 i).out)
  have hf₀_lift (ν : Fin r → ℤ) (a : F) : liftFun f₀_fun ν a = h ν a := funext fun ⟨x, θ⟩ ↦ by
    obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1
      (funext fun i : Fin n ↦ by simp :
        (fun i ↦ (θ i : UnitAddCircle)) = fun i ↦ (((θ i : UnitAddCircle).out : ℝ) : UnitAddCircle))
    change h ν a (x, fun i ↦ (θ i : UnitAddCircle).out) = h ν a (x, θ)
    rw [hk]; exact hper ν a k (x, θ)
  have hg_eq (k j : ℕ) (q : JetIdx m n r F) :
      g (k, j) q =
        ((weight q.1.1 q.2.1) ^ k : ℝ) • iteratedFDeriv ℝ j (liftFun f₀_fun q.2.1 q.2.2) q.1 := by
    rcases q with ⟨⟨x, θ⟩, ν, a⟩
    have heq : g (k, j) ((x, θ), ν, a) = ((weight x ν) ^ k : ℝ) • g (0, j) ((x, θ), ν, a) :=
      tendsto_nhds_unique (hpt_tendsto k j ((x, θ), ν, a))
        (((hunif ν a j).tendsto_at (x, θ)).const_smul ((weight x ν) ^ k : ℝ))
    rw [heq, hf₀_lift, ← (hp ν a).eq_iteratedFDeriv (mod_cast le_top) (x, θ)]
  let f₀ : ElemAbelianSchwartz m n r F :=
    ⟨f₀_fun, fun ν a ↦ hf₀_lift ν a ▸ (hp ν a).contDiff, fun k N ↦
      ⟨∑ j ∈ Finset.range (N + 1), ‖g (k, j)‖, fun x θ ν a j hj ↦ by
        have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (g (k, j)) ((x, θ), ν, a)
        rw [hg_eq k j ((x, θ), ν, a), norm_smul,
          Real.norm_of_nonneg (pow_nonneg (weight_nonneg x ν) k)] at hpt
        exact hpt.trans (Finset.single_le_sum (fun i _ ↦ norm_nonneg (g (k, i)))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩⟩
  have hf₀ : weightedJetPiLM f₀ = g := funext fun ⟨k, j⟩ ↦ by
    apply Subtype.ext; funext q; exact (hg_eq k j q).symm
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

end Completeness

/-- `ElemAbelianSchwartz m n r F` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace : IsFrechetSpace ℂ (ElemAbelianSchwartz m n r F) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-! ### Continuous evaluation, translation, and canonical identifications -/

/-- Continuous point evaluation `f ↦ f p` on `ElemAbelianSchwartz m n r F`. -/
noncomputable def evalCLM (p : ElemAbelianModel m n r F) :
    ElemAbelianSchwartz m n r F →L[ℂ] ℂ where
  toFun f := f p; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_of_norm_le_seminorm ⟨⟨fun f ↦ f p, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 0 0 1
    fun f ↦ by simpa using norm_apply_le_seminorm 0 0 f p

@[simp, grind =] theorem evalCLM_apply (p : ElemAbelianModel m n r F)
    (f : ElemAbelianSchwartz m n r F) : evalCLM p f = f p := (rfl)

theorem norm_evalCLM_le (p : ElemAbelianModel m n r F) (f : ElemAbelianSchwartz m n r F) :
    ‖evalCLM p f‖ ≤ seminorm 0 0 f := norm_apply_le_seminorm 0 0 f p

section Translation

variable [AddCommGroup F]

private lemma translate_lift_eq (x₀ : Fin m → ℝ) (y₀ : Fin n → ℝ) (ν₀ : Fin r → ℤ) (a₀ : F)
    (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F) :
    liftFun (fun p ↦ f ((x₀, (fun i ↦ (y₀ i : UnitAddCircle)), ν₀, a₀) + p)) ν a =
      fun p ↦ f.lift (ν₀ + ν) (a₀ + a) ((x₀, y₀) + p) := funext fun ⟨x, θ⟩ ↦ by
  change f (x₀ + x, (fun i ↦ (y₀ i : UnitAddCircle)) + (fun i ↦ (θ i : UnitAddCircle)),
    ν₀ + ν, a₀ + a) = _; congr 2

private lemma decayBound_translate (g : ElemAbelianModel m n r F)
    (f : ElemAbelianSchwartz m n r F) (k N : ℕ) :
    DecayBound k N ((weight g.1 g.2.2.1) ^ k * seminorm k N f) (fun p ↦ f (g + p)) := by
  rcases g with ⟨x₀, θ₀, ν₀, a₀⟩; obtain ⟨y₀, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₀
  refine ⟨mul_nonneg (pow_nonneg (weight_nonneg x₀ ν₀) k) (apply_nonneg _ _),
    fun x θ ν a j hj ↦ ?_⟩
  rw [translate_lift_eq, iteratedFDeriv_comp_add_left j (x₀, y₀) (x, θ)]
  have hw : (weight x ν) ^ k ≤ (weight x₀ ν₀) ^ k * (weight (x₀ + x) (ν₀ + ν)) ^ k :=
    (pow_le_pow_left₀ (weight_nonneg x ν) (weight_le_mul_add x x₀ ν ν₀) k).trans_eq
      (mul_pow (weight x₀ ν₀) (weight (x₀ + x) (ν₀ + ν)) k)
  exact ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
    (mul_le_mul_of_nonneg_left (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f
      (x₀ + x) (y₀ + θ) (ν₀ + ν) (a₀ + a)) (pow_nonneg (weight_nonneg x₀ ν₀) k))

/-- Continuous translation operator `f ↦ (p ↦ f (g + p))` on `ElemAbelianSchwartz m n r F`. -/
noncomputable def translateCLM (g : ElemAbelianModel m n r F) :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r F :=
  let toLM : ElemAbelianSchwartz m n r F →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun f ↦ ⟨fun p ↦ f (g + p), fun ν a ↦ by
          rcases g with ⟨x₀, θ₀, ν₀, a₀⟩; obtain ⟨y₀, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₀
          rw [translate_lift_eq]
          exact (f.contDiff_lift (ν₀ + ν) (a₀ + a)).comp (contDiff_const.add contDiff_id),
        fun k N ↦ ⟨(weight g.1 g.2.2.1) ^ k * seminorm k N f,
          fun x θ ν a _ hj ↦ (decayBound_translate g f k N).bound x θ ν a hj⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦ ⟨{(k, N)}, ⟨(weight g.1 g.2.2.1) ^ k, pow_nonneg (weight_nonneg _ _) k⟩,
        fun f ↦ by
          rw [Finset.sup_singleton]; exact seminorm_le_iff.2 (decayBound_translate g f k N)⟩ }

@[simp, grind =] theorem translateCLM_apply (g : ElemAbelianModel m n r F)
    (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F) :
    translateCLM g f p = f (g + p) := (rfl)

@[simp] theorem translateCLM_zero (f : ElemAbelianSchwartz m n r F) : translateCLM 0 f = f := by
  ext p; simp

theorem translateCLM_add (g₁ g₂ : ElemAbelianModel m n r F) (f : ElemAbelianSchwartz m n r F) :
    translateCLM (g₁ + g₂) f = translateCLM g₁ (translateCLM g₂ f) := by
  ext p; simp [add_assoc, add_left_comm]

theorem seminorm_translateCLM_le (g : ElemAbelianModel m n r F) (k N : ℕ)
    (f : ElemAbelianSchwartz m n r F) :
    seminorm k N (translateCLM g f) ≤ (weight g.1 g.2.2.1) ^ k * seminorm k N f :=
  seminorm_le_iff.2 (decayBound_translate g f k N)

end Translation

section CanonicalIdentifications

private def sndZeroLIE (n : ℕ) : ((Fin 0 → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin n → ℝ) where
  toFun p := p.2; invFun θ := (0, θ)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' p := by
    have h0 : ‖p.1‖ = 0 := by rw [Subsingleton.elim p.1 0, norm_zero]
    change ‖p.2‖ = ‖p‖; rw [Prod.norm_def, h0, max_eq_right (norm_nonneg p.2)]

private def fstZeroLIE (m : ℕ) : ((Fin m → ℝ) × (Fin 0 → ℝ)) ≃ₗᵢ[ℝ] (Fin m → ℝ) where
  toFun p := p.1; invFun x := (x, 0)
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _); right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' p := by
    have h0 : ‖p.2‖ = 0 := by rw [Subsingleton.elim p.2 0, norm_zero]
    change ‖p.1‖ = ‖p‖; rw [Prod.norm_def, h0, max_eq_left (norm_nonneg p.1)]

/-- Canonical Fréchet isomorphism `ElemAbelianSchwartz 0 n 0 PUnit ≃L[ℂ] SmoothTorus (Fin n)`. -/
noncomputable def finZeroTorusEquiv (n : ℕ) :
    ElemAbelianSchwartz 0 n 0 PUnit ≃L[ℂ] SmoothTorus (Fin n) := by
  let toLM : ElemAbelianSchwartz 0 n 0 PUnit →ₗ[ℂ] SmoothTorus (Fin n) :=
    { toFun := fun f ↦ ⟨fun θ ↦ f (0, θ, 0, PUnit.unit),
        TauCeti.UnitAddTorus.mem_smoothFunctions.2
          ((f.contDiff_lift 0 PUnit.unit).comp (sndZeroLIE n).symm.contDiff)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinv_bd (g : SmoothTorus (Fin n)) (k N : ℕ) :
      DecayBound (m := 0) (n := n) (r := 0) (F := PUnit) k N (SmoothTorus.derivSeminorm N g)
        (fun p ↦ g p.2.1) :=
    ⟨apply_nonneg _ _, fun x θ ν a j hj ↦ by
      have heq : liftFun (fun p : ElemAbelianModel 0 n 0 PUnit ↦ g p.2.1) ν a =
          g.lift ∘ sndZeroLIE n := rfl
      rw [heq, weight_zero_zero, one_pow, one_mul,
        (sndZeroLIE n).norm_iteratedFDeriv_comp_right g.lift (x, θ) j]
      exact SmoothTorus.norm_iteratedFDeriv_lift_le_derivSeminorm N j hj g θ⟩
  let invLM : SmoothTorus (Fin n) →ₗ[ℂ] ElemAbelianSchwartz 0 n 0 PUnit :=
    { toFun := fun g ↦ ⟨fun p ↦ g p.2.1, fun _ _ ↦ g.contDiff_lift.comp (sndZeroLIE n).contDiff,
        fun k N ↦ ⟨_, fun x θ ν a _ hj ↦ (hinv_bd g k N).bound x θ ν a hj⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact
    { toLinearMap := toLM, invFun := invLM
      left_inv := fun f ↦ by
        ext ⟨x, θ, ν, a⟩; rw [Subsingleton.elim x 0, Subsingleton.elim ν 0]; cases a; rfl
      right_inv := fun g ↦ by ext θ; rfl
      continuous_toFun := WithSeminorms.continuous_of_isBounded withSeminorms
        SmoothTorus.withSeminorms toLM fun N ↦ ⟨{(0, N)}, 1, fun f ↦ by
          rw [Finset.sup_singleton, one_smul]
          change SmoothTorus.derivSeminorm N (toLM f) ≤ seminorm 0 N f
          rw [SmoothTorus.derivSeminorm_le_iff, TauCeti.UnitAddTorus.derivBound_iff]
          intro j hj θ
          have heq : (fun y : Fin n → ℝ ↦ (toLM f) fun i ↦ (y i : UnitAddCircle)) =
              (f.lift 0 PUnit.unit) ∘ (sndZeroLIE n).symm := rfl
          rw [heq, (sndZeroLIE n).symm.norm_iteratedFDeriv_comp_right (f.lift 0 PUnit.unit) θ j]
          exact norm_iteratedFDeriv_le_seminorm 0 N j hj f 0 θ 0 PUnit.unit⟩
      continuous_invFun := WithSeminorms.continuous_of_isBounded SmoothTorus.withSeminorms
        withSeminorms invLM fun ⟨k, N⟩ ↦ ⟨{N}, 1, fun g ↦ by
          rw [Finset.sup_singleton, one_smul]; exact seminorm_le_iff.2 (hinv_bd g k N)⟩ }

@[simp, grind =] theorem finZeroTorusEquiv_apply (n : ℕ) (f : ElemAbelianSchwartz 0 n 0 PUnit)
    (θ : UnitAddTorus (Fin n)) : finZeroTorusEquiv n f θ = f (0, θ, 0, PUnit.unit) := (rfl)

@[simp, grind =] theorem finZeroTorusEquiv_symm_apply (n : ℕ) (g : SmoothTorus (Fin n))
    (p : ElemAbelianModel 0 n 0 PUnit) : (finZeroTorusEquiv n).symm g p = g p.2.1 := (rfl)

private noncomputable def embedSchwartzFun {m n r : ℕ} {F : Type*} (a₀ : F) (φ : 𝓢(Fin m → ℝ, ℂ)) :
    ElemAbelianModel m n r F → ℂ :=
  fun p ↦ @ite ℂ (p.2.2.1 = 0 ∧ p.2.2.2 = a₀) (Classical.propDecidable _) (φ p.1) 0

private lemma decayBound_embedSchwartz {m n r : ℕ} {F : Type*} (a₀ : F) (φ : 𝓢(Fin m → ℝ, ℂ))
    (k N : ℕ) :
    DecayBound (m := m) (n := n) (r := r) k N ((2 : ℝ) ^ (k + 1) *
        ((Finset.Iic (k, N)).sup (schwartzSeminormFamily ℂ (Fin m → ℝ) ℂ) φ))
      (embedSchwartzFun a₀ φ) := by
  let projX : (Fin m → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.fst ℝ _ _
  set S := (Finset.Iic (k, N)).sup (schwartzSeminormFamily ℂ (Fin m → ℝ) ℂ) φ
  refine ⟨mul_nonneg (by positivity) (apply_nonneg _ _), fun x θ ν a j hj ↦ ?_⟩
  by_cases hνa : ν = 0 ∧ a = a₀
  · rcases hνa with ⟨hν, ha⟩; subst hν; subst ha
    have hlift : liftFun (embedSchwartzFun (n := n) (r := r) a φ) 0 a = (⇑φ) ∘ projX :=
      funext fun ⟨_, _⟩ ↦ by simp [liftFun_apply, embedSchwartzFun, projX]
    rw [hlift, projX.iteratedFDeriv_comp_right (φ.smooth (⊤ : ℕ∞)) (x, θ) (mod_cast le_top)]
    have hnorm : ‖(iteratedFDeriv ℝ j (⇑φ) x).compContinuousLinearMap fun _ : Fin j ↦ projX‖ ≤
        ‖iteratedFDeriv ℝ j (⇑φ) x‖ :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans <|
        mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
              simpa [projX] using norm_fst_le p)
    have h0 : ‖iteratedFDeriv ℝ j φ x‖ ≤ S :=
      (by simpa using SchwartzMap.le_seminorm ℂ 0 j φ x : _ ≤ _).trans
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin m → ℝ) ℂ)
          (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨Nat.zero_le k, hj⟩)) φ)
    have hk : ‖x‖ ^ k * ‖iteratedFDeriv ℝ j φ x‖ ≤ S :=
      (SchwartzMap.le_seminorm ℂ k j φ x).trans
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin m → ℝ) ℂ)
          (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨le_rfl, hj⟩)) φ)
    have hw0 : weight x (0 : Fin r → ℤ) = 1 + ‖x‖ := by
      have hz : (fun i : Fin r ↦ ((0 : Fin r → ℤ) i : ℝ)) = 0 := funext fun _ ↦ by simp
      rw [weight_def, hz, norm_zero, add_zero]
    rw [hw0]
    calc _ ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ j φ x‖ :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j φ x‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow_mul (norm_nonneg x) k) (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ j φ x‖ + ‖x‖ ^ k * ‖iteratedFDeriv ℝ j φ x‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (S + S) := mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * S := by ring
  · have hlift : liftFun (embedSchwartzFun (n := n) (r := r) a₀ φ) ν a = 0 :=
      funext fun ⟨_, _⟩ ↦ by simp [liftFun_apply, embedSchwartzFun, hνa]
    rw [hlift, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)

/-- Embed `φ : 𝓢(Fin m → ℝ, ℂ)` into `ElemAbelianSchwartz m n r F` on fiber `(0, a₀)`. -/
noncomputable def embedSchwartzCLM (a₀ : F) :
    𝓢(Fin m → ℝ, ℂ) →L[ℂ] ElemAbelianSchwartz m n r F := by
  let projX : (Fin m → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let toLM : 𝓢(Fin m → ℝ, ℂ) →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun φ ↦
        ⟨embedSchwartzFun a₀ φ, fun ν a ↦ by
          by_cases hνa : ν = 0 ∧ a = a₀
          · rcases hνa with ⟨hν, ha⟩; subst hν; subst ha
            have hlift : liftFun (embedSchwartzFun (n := n) (r := r) a φ) 0 a = (⇑φ) ∘ projX :=
              funext fun ⟨_, _⟩ ↦ by simp [liftFun_apply, embedSchwartzFun, projX]
            exact hlift ▸ (φ.smooth (⊤ : ℕ∞)).comp projX.contDiff
          · have hlift : liftFun (embedSchwartzFun (n := n) (r := r) a₀ φ) ν a = 0 :=
              funext fun ⟨_, _⟩ ↦ by simp [liftFun_apply, embedSchwartzFun, hνa]
            exact hlift ▸ contDiff_const,
          fun k N ↦ ⟨_, fun x θ ν a _ hj ↦
            (decayBound_embedSchwartz a₀ φ k N).bound x θ ν a hj⟩⟩
      map_add' := fun φ ψ ↦ by
        ext ⟨x, θ, ν, a⟩; by_cases h : ν = 0 ∧ a = a₀ <;> simp [embedSchwartzFun, h]
      map_smul' := fun c φ ↦ by
        ext ⟨x, θ, ν, a⟩; by_cases h : ν = 0 ∧ a = a₀ <;> simp [embedSchwartzFun, h] }
  exact
    { toLinearMap := toLM
      cont := WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin m → ℝ) ℂ)
        withSeminorms toLM fun ⟨k, N⟩ ↦ ⟨Finset.Iic (k, N), (2 : ℝ≥0) ^ (k + 1), fun φ ↦ by
          change seminorm k N (toLM φ) ≤
            (2 : ℝ) ^ (k + 1) * (Finset.Iic (k, N)).sup (schwartzSeminormFamily ℂ (Fin m → ℝ) ℂ) φ
          exact seminorm_le_iff.2 (decayBound_embedSchwartz a₀ φ k N)⟩ }

theorem embedSchwartzCLM_apply (a₀ : F) (φ : 𝓢(Fin m → ℝ, ℂ))
    (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F) :
    embedSchwartzCLM (n := n) (r := r) a₀ φ (x, θ, ν, a) =
      @ite ℂ (ν = 0 ∧ a = a₀) (Classical.propDecidable _) (φ x) 0 := (rfl)

@[simp] theorem embedSchwartzCLM_apply_zero_self (a₀ : F) (φ : 𝓢(Fin m → ℝ, ℂ))
    (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) :
    embedSchwartzCLM (n := n) (r := r) a₀ φ (x, θ, 0, a₀) = φ x := by
  rw [embedSchwartzCLM_apply]; simp

/-- Canonical Fréchet isomorphism `𝓢(Fin m → ℝ, ℂ) ≃L[ℂ] ElemAbelianSchwartz m 0 0 PUnit`. -/
noncomputable def schwartzEquivElem (m : ℕ) :
    𝓢(Fin m → ℝ, ℂ) ≃L[ℂ] ElemAbelianSchwartz m 0 0 PUnit := by
  have hcomp (f : ElemAbelianSchwartz m 0 0 PUnit) :
      (fun x : Fin m → ℝ ↦ f (x, 0, 0, PUnit.unit)) = (f.lift 0 PUnit.unit) ∘ (fstZeroLIE m).symm :=
    funext fun x ↦ by
      change f (x, 0, 0, PUnit.unit) = f (x, (fun i ↦ ((0 : Fin 0 → ℝ) i : UnitAddCircle)), 0, _)
      rw [Subsingleton.elim (0 : UnitAddTorus (Fin 0))
        (fun i ↦ ((0 : Fin 0 → ℝ) i : UnitAddCircle))]
  have hbd (f : ElemAbelianSchwartz m 0 0 PUnit) (k j : ℕ) (x : Fin m → ℝ) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y ↦ f (y, 0, 0, PUnit.unit)) x‖ ≤ seminorm k j f := by
    rw [hcomp f, (fstZeroLIE m).symm.norm_iteratedFDeriv_comp_right (f.lift 0 PUnit.unit) x j]
    have hxk : ‖x‖ ^ k ≤ (weight x (0 : Fin 0 → ℤ)) ^ k := by
      rw [weight_zero_right]; exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    exact (mul_le_mul_of_nonneg_right hxk (norm_nonneg _)).trans
      (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k j j le_rfl f x 0 0 PUnit.unit)
  let invLM : ElemAbelianSchwartz m 0 0 PUnit →ₗ[ℂ] 𝓢(Fin m → ℝ, ℂ) :=
    { toFun := fun f ↦ ⟨fun x ↦ f (x, 0, 0, PUnit.unit),
        hcomp f ▸ (f.contDiff_lift 0 PUnit.unit).comp (fstZeroLIE m).symm.contDiff,
        fun k j ↦ ⟨seminorm k j f, hbd f k j⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact
    { toLinearMap := (embedSchwartzCLM (m := m) (n := 0) (r := 0) PUnit.unit).toLinearMap
      invFun := invLM
      left_inv := fun φ ↦ by ext x; exact embedSchwartzCLM_apply_zero_self PUnit.unit φ x 0
      right_inv := fun f ↦ by
        ext ⟨x, θ, ν, a⟩; rw [Subsingleton.elim θ 0, Subsingleton.elim ν 0]; cases a
        exact embedSchwartzCLM_apply_zero_self PUnit.unit (invLM f) x 0
      continuous_toFun := (embedSchwartzCLM PUnit.unit).continuous
      continuous_invFun := WithSeminorms.continuous_of_isBounded withSeminorms
        (schwartz_withSeminorms ℂ (Fin m → ℝ) ℂ) invLM fun ⟨k, j⟩ ↦ ⟨{(k, j)}, 1, fun f ↦ by
          rw [Finset.sup_singleton, one_smul]
          exact SchwartzMap.seminorm_le_bound ℂ k j (invLM f) (apply_nonneg _ _) (hbd f k j)⟩ }

@[simp, grind =] theorem schwartzEquivElem_apply (m : ℕ) (φ : 𝓢(Fin m → ℝ, ℂ))
    (p : ElemAbelianModel m 0 0 PUnit) : schwartzEquivElem m φ p = φ p.1 := by
  rcases p with ⟨x, θ, ν, a⟩; rw [Subsingleton.elim ν 0]; cases a
  exact embedSchwartzCLM_apply_zero_self PUnit.unit φ x θ

@[simp, grind =] theorem schwartzEquivElem_symm_apply (m : ℕ) (f : ElemAbelianSchwartz m 0 0 PUnit)
    (x : Fin m → ℝ) : (schwartzEquivElem m).symm f x = f (x, 0, 0, PUnit.unit) := (rfl)

/-- Concrete Gaussian witness in `ElemAbelianSchwartz m n r F` supported on `(0, a₀)`. -/
noncomputable def gaussianWitness (a₀ : F) : ElemAbelianSchwartz m n r F :=
  embedSchwartzCLM a₀
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (Fin m) ℝ).symm
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin m)) (b := 1) (by simp)))

@[simp] theorem gaussianWitness_apply_zero (a₀ : F) :
    gaussianWitness (m := m) (n := n) (r := r) a₀ (0, 0, 0, a₀) = 1 := by simp [gaussianWitness]

theorem gaussianWitness_ne_zero (a₀ : F) :
    gaussianWitness (m := m) (n := n) (r := r) a₀ ≠ 0 := fun h ↦ by
  have h0 := DFunLike.congr_fun h (0, 0, 0, a₀); simp at h0

instance instNontrivial [Nonempty F] : Nontrivial (ElemAbelianSchwartz m n r F) :=
  let a₀ : F := Classical.arbitrary F; ⟨⟨gaussianWitness a₀, 0, gaussianWitness_ne_zero a₀⟩⟩

theorem nontrivial [Nonempty F] : Nontrivial (ElemAbelianSchwartz m n r F) := instNontrivial

end CanonicalIdentifications

end ElemAbelianSchwartz

end SchwartzBruhat
