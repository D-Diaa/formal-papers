/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.BartijnStrooker
public import PaperLib.RingTheory.BigCohenMacaulay.MixedConductor
public import PaperLib.RingTheory.BigCohenMacaulay.ModificationExtract
public import PaperLib.RingTheory.BigCohenMacaulay.ResiduePerfection

import PaperLib.RingTheory.BigCohenMacaulay.Basic
import PaperLib.RingTheory.BigCohenMacaulay.CohenDomain
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Balanced Big Cohen–Macaulay Algebras in Mixed Characteristic

This module proves André's Balanced Big Cohen–Macaulay Algebra Existence Theorem for every
complete Noetherian local domain `(R, 𝔪)` of mixed characteristic `(0, p)`:

1. **Perfect residue field case (`not_exists_modWitness_perfectResidueField`)**:
   - By mixed-characteristic Cohen normalization
     (`exists_injective_moduleFinite_wittMvPowerSeries`),
     `R₁` is finite over a regular complete local power-series ring
     `A₀ = MvPowerSeries (Fin d) (WittVector p k)` along an injective `φ : A₀ →+* R₁`
     taking `x_A = (p, X₀, …, X_{d-1})` to a list system of parameters `x_R₁` of `R₁`.
   - Choose a primitive element conductor `p^a * g` (`MixedSplitting`) and lift `A₀` to a
     `p`-completely faithfully flat integral perfectoid algebra `B₀` splitting `minpoly A₀ θ`
     and tilting `g` cleanly (`PerfectoidTower`, `AndreLemma`, `MonicSplitting`).
   - For any putative `ModWitness w` for `(R₁, x_R₁)` and any `r ≥ 1`,
     `conductor_denominator_clear` and `scaledEval` force `π_r ^ N_w ∈ Ideal.ofList x_B`,
     where `N_w` depends only on `w`.
   - Raising to the `p ^ r`-th power, `((p : A₀) * g) ^ N_w` descends modulo `p ^ (p ^ r)` to
     `(maximalIdeal A₀) ^ (p ^ r)`, contradicting Krull's intersection theorem.
   - Hence `ColimMod R₁ x_R₁ R₁` is big Cohen–Macaulay for `x_R₁`, and its adic
     completion is balanced big Cohen–Macaulay
     (`BartijnStrooker.adicCompletion_isBalancedBigCohenMacaulay`).
2. **Arbitrary residue field case (`exists_balancedBigCohenMacaulay_algebra`)**:
   - Pass from `R` to a faithfully flat complete Noetherian local algebra `R'` with perfect
     residue field of characteristic `p` (`exists_faithfullyFlat_perfectResidueField_of_local`).
   - Pick a prime `P ⊂ R'` with `ringKrullDim (R' ⧸ P) = ringKrullDim R'`. By Going-Down,
     `P ∩ R = ⊥`, so `R' ⧸ P` is a complete Noetherian local domain of characteristic `0` with
     perfect residue field and maximal ideal `𝔪_R (R' ⧸ P)` and dimension `ringKrullDim R`.
   - Restriction of scalars transfers any balanced big Cohen–Macaulay `(R' ⧸ P)`-algebra back to
     `R`.
-/

@[expose] public section

open Ideal IsLocalRing RingTheory.Sequence AlgebraModification
open scoped nonZeroDivisors TensorProduct Pointwise

universe u v w

namespace BigCohenMacaulay

namespace MixedBcm

section PowerSeriesCompleteness

private lemma isAdicComplete_maximalIdeal_of_ringEquiv {R S : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) :
    IsAdicComplete (maximalIdeal S) S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have hfin : Module.Finite R S :=
    Module.Finite.of_surjective (Algebra.linearMap R S) e.surjective
  have hcomp : IsAdicComplete (maximalIdeal R) S := IsAdicComplete.of_finite (maximalIdeal R) S
  have hmax : maximalIdeal S = (maximalIdeal R).map (algebraMap R S) :=
    (IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm
  rw [hmax]
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) S).mpr hcomp

private theorem isAdicComplete_wittVector (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] :
    IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
  have hdvr : IsDiscreteValuationRing (WittVector p k) := WittVector.isDiscreteValuationRing
  have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  have hmax : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : WittVector p k)).mp hirr
  rw [hmax]
  exact WittVector.isAdicCompleteIdealSpanP

private theorem isAdicComplete_maximalIdeal_mvPowerSeries_fin (W : Type u) [CommRing W]
    [IsLocalRing W] [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) W)) (MvPowerSeries (Fin d) W) := by
  induction d with
  | zero =>
    exact isAdicComplete_maximalIdeal_of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) W).symm.toRingEquiv
  | succ n ih =>
    have : IsNoetherianRing (MvPowerSeries (Fin n) W) := inferInstance
    have : IsAdicComplete (maximalIdeal (PowerSeries (MvPowerSeries (Fin n) W)))
        (PowerSeries (MvPowerSeries (Fin n) W)) := PowerSeries.isAdicComplete_maximalIdeal
    exact isAdicComplete_maximalIdeal_of_ringEquiv
      (MvPowerSeries.finSuccEquiv W n).symm.toRingEquiv

private noncomputable def wittMvPowerSeriesResidueEquiv (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] (d : ℕ) :
    ResidueField (MvPowerSeries (Fin d) (WittVector p k)) ≃+* k := by
  let A₀ := MvPowerSeries (Fin d) (WittVector p k)
  let q : A₀ →+* k :=
    (WittVector.constantCoeff (p := p) (R := k)).comp MvPowerSeries.constantCoeff
  have hq_surj : Function.Surjective q := fun c ↦
    ⟨MvPowerSeries.C (WittVector.teichmuller p c), by
      change (WittVector.teichmuller p c).coeff 0 = c
      exact WittVector.teichmuller_coeff_zero p c⟩
  have hq_ker : RingHom.ker q = maximalIdeal A₀ := by
    have hmax : (RingHom.ker q).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField (Field.toIsField k)
    exact IsLocalRing.eq_maximalIdeal hmax
  exact (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)

end PowerSeriesCompleteness

section ScaledWitness

private noncomputable def scaledEval {R₁ B₀ : Type u} [CommRing R₁] [CommRing B₀]
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (π : B₀) (clear : R₁ → B₀)
    (wt : ℕ → ℕ) {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) : B₀ :=
  ∑ α ∈ P.support,
    clear (P.coeff α) * π ^ (D - 1 - wdegMono wt α) * α.prod fun v e ↦ (y v) ^ e

private lemma scaledEval_spec {R₁ B₀ L₀ : Type u}
    [CommRing R₁] [CommRing B₀] [CommRing L₀] [Algebra B₀ L₀]
    (ψ₀ : R₁ →+* L₀) {π : B₀} {u_π : L₀ˣ}
    (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π) (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s)
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) (hD : wdegPoly wt P + 1 ≤ D) :
    algebraMap B₀ L₀ (scaledEval π clear wt hk y D P) =
      (algebraMap B₀ L₀ π) ^ D *
        MvPolynomial.eval₂ ψ₀
          (fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val) P := by
  classical
  let yL : VarIdx idx k hk → L₀ :=
    fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
  have heval_sum : MvPolynomial.eval₂ ψ₀ yL P =
      ∑ α ∈ P.support, ψ₀ (P.coeff α) * α.prod fun v e ↦ (yL v) ^ e := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial]
  rw [scaledEval, map_sum, heval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hD' : wdegPoly wt P ≤ D - 1 := by omega
  have hwα : wdegMono wt α + 1 ≤ D := by
    have hα_le : wdegMono wt α ≤ wdegPoly wt P := Finset.le_sup (f := wdegMono wt) hα
    omega
  rw [map_mul, map_mul, hclear, map_pow, map_finsuppProd]
  simp_rw [map_pow]
  have hprod_eq : (α.prod fun v e ↦ (algebraMap B₀ L₀ (y v)) ^ e) =
      (u_π : L₀) ^ (wdegMono wt α) * (α.prod fun v e ↦ (yL v) ^ e) := by
    have hpow_wdeg : (u_π : L₀) ^ (wdegMono wt α) =
        α.prod fun v e ↦ ((u_π : L₀) ^ wt v.1.val) ^ e := by
      rw [wdegMono_eq_sum, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_comm (α v), pow_mul]
    rw [hpow_wdeg, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun v _ ↦ ?_
    dsimp only [yL]
    rw [← mul_pow, mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hexp : 1 + (D - 1 - wdegMono wt α) + wdegMono wt α = D := by omega
  calc (algebraMap B₀ L₀ π * ψ₀ (P.coeff α)) *
        (algebraMap B₀ L₀ π) ^ (D - 1 - wdegMono wt α) *
        (α.prod fun v e ↦ (algebraMap B₀ L₀ (y v)) ^ e)
      = ((u_π : L₀) * ψ₀ (P.coeff α)) * (u_π : L₀) ^ (D - 1 - wdegMono wt α) *
          ((u_π : L₀) ^ (wdegMono wt α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [← hu_π, hprod_eq]
    _ = ((u_π : L₀) ^ (1 + (D - 1 - wdegMono wt α) + wdegMono wt α)) *
          (ψ₀ (P.coeff α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [pow_add, pow_add, pow_one]; ring
    _ = (algebraMap B₀ L₀ π) ^ D *
          (ψ₀ (P.coeff α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [hexp, hu_π]

private lemma scaledEval_spec' {R₁ B₀ L₀ : Type u}
    [CommRing R₁] [CommRing B₀] [CommRing L₀] [Algebra B₀ L₀]
    (ψ₀ : R₁ →+* L₀) {π : B₀} {u_π : L₀ˣ}
    (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π) (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s)
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) (hD : wdegPoly wt P + 1 ≤ D) :
    algebraMap B₀ L₀ (scaledEval π clear wt hk y D P) =
      (u_π : L₀) ^ D *
        MvPolynomial.eval₂ ψ₀
          (fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val) P :=
  (scaledEval_spec ψ₀ hu_π clear hclear wt hk y D P hD).trans (by rw [hu_π])

/-- Uniform denominator-clearing bound for a `ModWitness` pushed to `L₀` along `ψ₀`:
if every `R₁`-scalar can be cleared into `B₀` by a fixed `π` unit in `L₀` and `x_B` is weakly
regular on `B₀`, then `π ^ max 1 (w.witnessWeight + 1) ∈ Ideal.ofList x_B`. -/
private theorem modWitness_clear_denom_pow {A₀ R₁ B₀ L₀ : Type u}
    [CommRing A₀] [CommRing R₁] [Algebra A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀] [CommRing L₀] [Algebra B₀ L₀]
    (hL₀_inj : Function.Injective (algebraMap B₀ L₀))
    (ψ₀ : R₁ →+* L₀)
    (hψ₀ : ∀ x : A₀,
      ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x))
    {x_A : List A₀}
    (hweak : IsWeaklyRegular B₀ (x_A.map (algebraMap A₀ B₀)))
    (w : ModWitness R₁ (x_A.map (algebraMap A₀ R₁)) R₁)
    (π : B₀) (u_π : L₀ˣ) (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π)
    (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s) :
    π ^ max 1 (w.witnessWeight + 1) ∈ (Ideal.ofList x_A).map (algebraMap A₀ B₀) := by
  let x_R₁ : List R₁ := x_A.map (algebraMap A₀ R₁)
  let x_B : List B₀ := x_A.map (algebraMap A₀ B₀)
  let _ : Algebra B₀ B₀ := Algebra.id B₀
  have hsyz := (isWeaklyRegular_iff_syzygy (R := B₀) x_B).mp hweak
  let wt : ℕ → ℕ := stepWtUpTo w w.len
  have hwt_step : ∀ (t : Fin w.len),
      wt t.val =
        max (wdegPoly wt (w.stepA t))
          (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
    intro t
    have heq1 : wt t.val = stepWtUpTo w (t.val + 1) t.val :=
      stepWtUpTo_agree w t.isLt (Nat.lt_succ_self t.val)
    rw [heq1, stepWtUpTo_succ_of_lt w t.isLt]
    have hagree : ∀ s < t.val, stepWtUpTo w t.val s = wt s := fun s hs ↦
      stepWtUpTo_agree w hs (lt_trans hs t.isLt)
    congr 1
    refine congrArg₂ max (wdegPoly_rename_varLift_eq _ _ hagree _) (congrArg₂ max ?_ ?_)
    · refine Finset.sup_congr rfl fun j _ ↦ wdegPoly_rename_varLift_eq _ _ hagree _
    · refine Finset.sup_congr rfl fun s _ ↦ ?_
      rw [wdegPoly_rename_varLift_eq _ _ hagree _, hagree s.val s.isLt]
  have hx_eq : ∀ (k : Fin x_R₁.length), ψ₀ x_R₁[k] =
      algebraMap B₀ L₀ (x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt)) := by
    intro k
    simp only [x_R₁, x_B, Fin.getElem_fin, List.getElem_map, hψ₀]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ y : VarIdx w.idx k hk → B₀,
        ∀ s : Fin k,
          let yS : VarIdx w.idx s.val (le_of_lt (lt_of_lt_of_le s.isLt hk)) → B₀ :=
            fun v ↦ y (varLift w.idx (ht := hk) (le_of_lt s.isLt) v)
          let t : Fin w.len := ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
          scaledEval π clear wt (le_of_lt t.isLt) yS (wt s.val) (w.stepA t) =
            ∑ j : Fin (w.idx t).val,
              x_B[j.val]'(by
                have hj : j.val < x_R₁.length := lt_trans j.isLt (w.idx t).isLt
                simpa [x_B, x_R₁] using hj) * y ⟨⟨s.val, s.isLt⟩, j⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun ⟨s, _⟩ ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hk
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin w.len := ⟨k, hk⟩
      let yL₀ : VarIdx w.idx k (le_of_lt t.isLt) → L₀ :=
        fun v ↦ algebraMap B₀ L₀ (y₀ v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
      have hdA : wdegPoly wt (w.stepA t) + 1 ≤ wt k := by
        change wdegPoly wt (w.stepA t) + 1 ≤ wt t.val
        rw [hwt_step t]
        omega
      have hdR : ∀ j : Fin (w.idx t).val, wdegPoly wt (w.stepR t j) + 1 ≤ wt k := fun j ↦ by
        change wdegPoly wt (w.stepR t j) + 1 ≤ wt t.val
        have hj : wdegPoly wt (w.stepR t j) ≤
            Finset.univ.sup (fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j)) :=
          Finset.le_sup (f := fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.mem_univ j)
        rw [hwt_step t]
        omega
      let aVal : B₀ := scaledEval π clear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepA t)
      let rVal : Fin (w.idx t).val → B₀ :=
        fun j ↦ scaledEval π clear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepR t j)
      have ha_L : algebraMap B₀ L₀ aVal =
          (u_π : L₀) ^ wt k * MvPolynomial.eval₂ ψ₀ yL₀ (w.stepA t) :=
        scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepA t) hdA
      have hr_L : ∀ j : Fin (w.idx t).val,
          algebraMap B₀ L₀ (rVal j) =
            (u_π : L₀) ^ wt k * MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) :=
        fun j ↦ scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) y₀ (wt k)
          (w.stepR t j) (hdR j)
      have hev_stepEq : MvPolynomial.eval₂ ψ₀ yL₀
          (MvPolynomial.C (algebraMap R₁ R₁ x_R₁[w.idx t]) * w.stepA t -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C
                  (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                w.stepR t j) = 0 := by
        have heq := congrArg (MvPolynomial.eval₂ ψ₀ yL₀) (w.stepEq t)
        rw [heq, MvPolynomial.eval₂_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hy_s := hy₀ s
        have hy_sL := congrArg (algebraMap B₀ L₀) hy_s
        let s' : Fin w.len := ⟨s.val, lt_trans s.isLt hk⟩
        have hsA : wdegPoly wt (w.stepA s') + 1 ≤ wt s.val := by
          change wdegPoly wt (w.stepA s') + 1 ≤ wt s'.val
          rw [hwt_step s']
          omega
        let yS := fun v ↦
          y₀ (varLift w.idx (hs := le_of_lt s'.isLt) (ht := Nat.le_of_succ_le hk)
            (le_of_lt s.isLt) v)
        have hstep_sL : algebraMap B₀ L₀
            (scaledEval π clear wt (le_of_lt s'.isLt) yS (wt s.val) (w.stepA s')) =
            (u_π : L₀) ^ wt s.val *
              MvPolynomial.eval₂ ψ₀
                (yL₀ ∘ varLift w.idx (hs := le_of_lt s'.isLt) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (w.stepA s') := by
          have h := scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt s'.isLt) yS (wt s.val)
            (w.stepA s') hsA
          exact h.trans rfl
        rw [hstep_sL, map_sum] at hy_sL
        have hsum_L : (∑ j : Fin (w.idx s').val, algebraMap B₀ L₀
            (x_B[j.val]'(by
              have hj := lt_trans j.isLt (w.idx s').isLt
              simpa [x_B, x_R₁] using hj) * y₀ ⟨⟨s.val, s.isLt⟩, j⟩)) =
            (u_π : L₀) ^ wt s.val *
              ∑ j : Fin (w.idx s').val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) *
                  yL₀ ⟨s, j⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_B : j.val < x_B.length := by
            have hj := lt_trans j.isLt (w.idx s').isLt
            simpa [x_B, x_R₁] using hj
          have hxj : ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) =
              algebraMap B₀ L₀ (x_B[j.val]'hj_B) := by
            simpa [List.get_eq_getElem] using hx_eq ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩
          rw [map_mul, hxj]
          dsimp only [yL₀]
          have hcoeff_pow : (u_π : L₀) ^ wt s.val *
              ((algebraMap B₀ L₀ (x_B[j.val]'hj_B)) *
                (algebraMap B₀ L₀ (y₀ ⟨s, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt s.val)) =
              algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y₀ ⟨s, j⟩) := by
            calc (u_π : L₀) ^ wt s.val *
                  ((algebraMap B₀ L₀ (x_B[j.val]'hj_B)) *
                    (algebraMap B₀ L₀ (y₀ ⟨s, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt s.val))
                = (algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                      algebraMap B₀ L₀ (y₀ ⟨s, j⟩)) *
                    (((u_π : L₀) * (u_π⁻¹ : L₀ˣ)) ^ wt s.val) := by rw [mul_pow]; ring
              _ = algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                    algebraMap B₀ L₀ (y₀ ⟨s, j⟩) := by
                    rw [Units.mul_inv, one_pow, mul_one]
          exact hcoeff_pow.symm
        rw [hsum_L] at hy_sL
        have hdiff_zero : MvPolynomial.eval₂ ψ₀ yL₀
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt s'.isLt) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C
                    (algebraMap R₁ R₁
                      (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) = 0 := by
          rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_sum]
          have hren_sum : (∑ j : Fin (w.idx s').val,
              MvPolynomial.eval₂ ψ₀ yL₀
                (MvPolynomial.C
                    (algebraMap R₁ R₁
                      (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩)) =
              ∑ j : Fin (w.idx s').val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) *
                  yL₀ ⟨s, j⟩ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
              Algebra.algebraMap_self, RingHom.id_apply]
          rw [hren_sum]
          exact sub_eq_zero.mpr ((u_π.isUnit.pow (wt s.val)).mul_left_cancel hy_sL)
        rw [MvPolynomial.eval₂_mul, hdiff_zero, mul_zero]
      have hsyz_B₀ : algebraMap B₀ B₀ (x_B[(w.idx t).val]'(by
            have ht_idx := (w.idx t).isLt
            simpa [x_B, x_R₁] using ht_idx)) * aVal =
          ∑ j : Fin (w.idx t).val,
            algebraMap B₀ B₀ (x_B.get ⟨j.val, by
              have hj := lt_trans j.isLt (w.idx t).isLt
              simpa [x_B, x_R₁] using hj⟩) * rVal j := by
        apply hL₀_inj
        apply sub_eq_zero.mp
        rw [← map_sub]
        have heq_mul : algebraMap B₀ L₀
            ((x_B[(w.idx t).val]'(by
                have ht_idx := (w.idx t).isLt
                simpa [x_B, x_R₁] using ht_idx)) * aVal -
              ∑ j : Fin (w.idx t).val,
                (x_B[j.val]'(by
                  have hj := lt_trans j.isLt (w.idx t).isLt
                  simpa [x_B, x_R₁] using hj)) * rVal j) = 0 := by
          rw [map_sub, map_mul, map_sum, ha_L, ← hx_eq (w.idx t)]
          have hsum_R : (∑ j : Fin (w.idx t).val,
              algebraMap B₀ L₀ ((x_B[j.val]'(by
                have hj := lt_trans j.isLt (w.idx t).isLt
                simpa [x_B, x_R₁] using hj)) * rVal j)) =
              (u_π : L₀) ^ wt k *
                ∑ j : Fin (w.idx t).val,
                  ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                    MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, hr_L j, ← hx_eq ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩]
            simp only [List.get_eq_getElem, Fin.getElem_fin]
            ring
          rw [hsum_R]
          have hev' := congrArg ((u_π : L₀) ^ wt k * ·) hev_stepEq
          rw [mul_zero] at hev'
          simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_sum, Algebra.algebraMap_self, RingHom.id_apply] at hev'
          rw [mul_sub, ← mul_assoc, mul_comm ((u_π : L₀) ^ wt k) (ψ₀ x_R₁[w.idx t]),
            mul_assoc, Finset.mul_sum] at hev'
          have hrew : (∑ j : Fin (w.idx t).val,
              (u_π : L₀) ^ wt k *
                (ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j))) =
              (u_π : L₀) ^ wt k * ∑ j : Fin (w.idx t).val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) := (Finset.mul_sum _ _ _).symm
          rw [hrew] at hev'
          exact hev'
        simpa [Algebra.algebraMap_self] using heq_mul
      let idxFin : Fin x_B.length := ⟨(w.idx t).val, by
        have ht_idx := (w.idx t).isLt
        simpa [x_B, x_R₁] using ht_idx⟩
      obtain ⟨yk, hyk⟩ := hsyz idxFin aVal rVal hsyz_B₀
      let y₁ : VarIdx w.idx (k + 1) hk → B₀ := fun ⟨s, j⟩ ↦
        if hs : s.val < k then y₀ ⟨⟨s.val, hs⟩, j⟩
        else yk (Fin.cast (by
          have hs_lt := s.isLt
          have : s.val = k := by omega
          congr 2; exact Fin.ext this) j)
      refine ⟨y₁, fun s ↦ ?_⟩
      by_cases hs : s.val < k
      · have hcast :
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt (lt_of_lt_of_le s.isLt hk))
              (ht := hk) (le_of_lt s.isLt) v)) =
            fun v ↦ y₀ (varLift w.idx
              (hs := le_of_lt (lt_of_lt_of_le hs (Nat.le_of_succ_le hk)))
              (ht := Nat.le_of_succ_le hk) (le_of_lt hs) v) := by
          ext ⟨u, ju⟩
          simp [y₁, varLift_apply, lt_trans u.isLt hs]
        have hstep_eq : scaledEval π clear wt (le_of_lt (lt_of_lt_of_le s.isLt hk))
            (fun v ↦ y₁ (varLift w.idx (ht := hk) (le_of_lt s.isLt) v))
            (wt s.val) (w.stepA ⟨s.val, lt_of_lt_of_le s.isLt hk⟩) =
            scaledEval π clear wt (le_of_lt (lt_of_lt_of_le hs (Nat.le_of_succ_le hk)))
            (fun v ↦ y₀ (varLift w.idx (ht := Nat.le_of_succ_le hk) (le_of_lt hs) v))
            (wt s.val) (w.stepA ⟨s.val, lt_of_lt_of_le hs (Nat.le_of_succ_le hk)⟩) := by
          simp_rw [hcast]
        dsimp only
        rw [hstep_eq, hy₀ ⟨s.val, hs⟩]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, hs]
      · have hs_lt := s.isLt
        have hsk : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        subst hsk
        dsimp only
        have hcast :
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt t.isLt) (ht := hk)
              (Nat.le_succ k) v)) = y₀ := by
          ext ⟨u, ju⟩
          simp only [y₁, varLift_apply]
          split_ifs with hu
          · rfl
          · exact absurd (u.isLt : u.val < k) hu
        have heval_eq : scaledEval π clear wt (le_of_lt t.isLt)
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt t.isLt) (ht := hk)
              (Nat.le_succ k) v)) (wt k) (w.stepA t) =
            aVal := by
          dsimp only [aVal]
          simp_rw [hcast]
        rw [heval_eq, hyk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, Algebra.algebraMap_self]
  obtain ⟨y, hy⟩ := hbuild w.len (le_refl w.len)
  let N := max 1 (w.witnessWeight + 1)
  let yL : VarIdx w.idx w.len (le_refl w.len) → L₀ :=
    fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
  have hsol_zero : MvPolynomial.eval₂ ψ₀ yL
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) R₁) -
        ∑ k : Fin x_R₁.length,
          MvPolynomial.C (algebraMap R₁ R₁ x_R₁[k]) * w.solQ k) = 0 := by
    have heq := congrArg (MvPolynomial.eval₂ ψ₀ yL) w.solEq
    rw [heq, MvPolynomial.eval₂_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht := congrArg (algebraMap B₀ L₀) (hy t)
    have htA : wdegPoly wt (w.stepA t) + 1 ≤ wt t.val := by
      have ht_eq := hwt_step t
      omega
    let yT := fun v ↦ y (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
      (le_of_lt t.isLt) v)
    have hstep_tL : algebraMap B₀ L₀
        (scaledEval π clear wt (le_of_lt t.isLt) yT (wt t.val) (w.stepA t)) =
        (u_π : L₀) ^ wt t.val *
          MvPolynomial.eval₂ ψ₀
            (yL ∘ varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) :=
      scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) yT (wt t.val) (w.stepA t) htA
    rw [hstep_tL, map_sum] at ht
    have hsum_L : (∑ j : Fin (w.idx t).val, algebraMap B₀ L₀
        (x_B[j.val]'(by
          have hj := lt_trans j.isLt (w.idx t).isLt
          simpa [x_B, x_R₁] using hj) * y ⟨t, j⟩)) =
        (u_π : L₀) ^ wt t.val *
          ∑ j : Fin (w.idx t).val,
            ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * yL ⟨t, j⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_B : j.val < x_B.length := by
        have hj := lt_trans j.isLt (w.idx t).isLt
        simpa [x_B, x_R₁] using hj
      have hxj : ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) =
          algebraMap B₀ L₀ (x_B[j.val]'hj_B) := by
        simpa [List.get_eq_getElem] using hx_eq ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩
      rw [map_mul, hxj]
      dsimp only [yL]
      calc algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y ⟨t, j⟩)
          = algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y ⟨t, j⟩) *
              (((u_π : L₀) * (u_π⁻¹ : L₀ˣ)) ^ wt t.val) := by
              rw [Units.mul_inv, one_pow, mul_one]
        _ = (u_π : L₀) ^ wt t.val *
              (algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                (algebraMap B₀ L₀ (y ⟨t, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt t.val)) := by
              rw [mul_pow]; ring
    rw [hsum_L] at ht
    have hdiff_zero : MvPolynomial.eval₂ ψ₀ yL
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C
                (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) = 0 := by
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_sum]
      have hren_sum : (∑ j : Fin (w.idx t).val,
          MvPolynomial.eval₂ ψ₀ yL
            (MvPolynomial.C
                (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩)) =
          ∑ j : Fin (w.idx t).val,
            ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * yL ⟨t, j⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hren_sum]
      exact sub_eq_zero.mpr ((u_π.isUnit.pow (wt t.val)).mul_left_cancel ht)
    rw [MvPolynomial.eval₂_mul, hdiff_zero, mul_zero]
  have hdQ : ∀ k : Fin x_R₁.length, wdegPoly wt (w.solQ k) + 1 ≤ N := fun k ↦ by
    have hk12 : wdegPoly wt (w.solQ k) ≤ w.witnessWeight :=
      le_trans (Finset.le_sup (f := fun k ↦ wdegPoly wt (w.solQ k)) (Finset.mem_univ k))
        (le_max_left _ _)
    dsimp only [N]
    omega
  have hsol_B₀ : π ^ N =
      ∑ k : Fin x_R₁.length,
        x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt) *
          scaledEval π clear wt (le_refl w.len) y N (w.solQ k) := by
    apply hL₀_inj
    apply sub_eq_zero.mp
    rw [map_pow, map_sum, ← hu_π]
    have hsum_Q : (∑ k : Fin x_R₁.length, algebraMap B₀ L₀
        (x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt) *
          scaledEval π clear wt (le_refl w.len) y N (w.solQ k))) =
        (u_π : L₀) ^ N *
          ∑ k : Fin x_R₁.length,
            ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← hx_eq k,
        scaledEval_spec' ψ₀ hu_π clear hclear wt (le_refl w.len) y N (w.solQ k) (hdQ k)]
      ring
    rw [hsum_Q]
    have hev' := congrArg ((u_π : L₀) ^ N * ·) hsol_zero
    rw [mul_zero] at hev'
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hev'
    rw [mul_sub, mul_one, Finset.mul_sum] at hev'
    have hrew : (∑ k : Fin x_R₁.length, (u_π : L₀) ^ N *
        (ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k))) =
        (u_π : L₀) ^ N * ∑ k : Fin x_R₁.length,
          ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k) := (Finset.mul_sum _ _ _).symm
    rw [hrew] at hev'
    exact hev'
  have hmem_xB : π ^ N ∈ Ideal.ofList x_B := by
    have h1 := (mem_ofList_smul_top_iff (R := B₀) x_B (π ^ N)).mpr
      ⟨fun k ↦ scaledEval π clear wt (le_refl w.len) y N
        (w.solQ ⟨k.val, by simpa [x_B, x_R₁] using k.isLt⟩), by
        rw [hsol_B₀]
        let eFin : Fin x_R₁.length ≃ Fin x_B.length :=
          Fin.castOrderIso (by simp [x_B, x_R₁]) |>.toEquiv
        refine (Fintype.sum_equiv eFin _ _ fun k ↦ ?_)
        simp [eFin, Algebra.algebraMap_self]⟩
    rwa [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self] at h1
  rwa [Ideal.map_ofList]

end ScaledWitness

section PerfectResidueFieldCase

/-- No `ModWitness` can exist over a complete Noetherian local domain `(R₁, 𝔪)` of mixed
characteristic `(0, p)` with perfect residue field, with respect to the Cohen-normalization
list system of parameters. -/
theorem exists_isListSystemOfParameters_not_modWitness_perfectResidueField
    (R₁ : Type u) [CommRing R₁] [IsLocalRing R₁] [IsNoetherianRing R₁] [IsDomain R₁]
    [IsAdicComplete (maximalIdeal R₁) R₁] [CharZero R₁]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R₁) p] [PerfectRing (ResidueField R₁) p] :
    ∃ x : List R₁,
      IsLocalRing.IsListSystemOfParameters R₁ x ∧ ¬ Nonempty (ModWitness R₁ x R₁) := by
  classical
  let k := ResidueField R₁
  let W := WittVector p k
  obtain ⟨d, x_sop, s, φ, hdim, hx_sop, hφ_C, hφ_X, hinj_φ, hfin_φ⟩ :=
    exists_injective_moduleFinite_wittMvPowerSeries (R := R₁) p
  let A := MvPowerSeries (Fin d) W
  let _ : Algebra A R₁ := φ.toAlgebra
  have hfin_AR₁ : Module.Finite A R₁ := hfin_φ
  have hinj_AR₁ : Function.Injective (algebraMap A R₁) := hinj_φ
  have hW_reg : IsRegularLocalRing W :=
    (_root_.DirectSummand.wittVector_isRegularLocalRing_and_dim p k).1
  have : IsDiscreteValuationRing W := WittVector.isDiscreteValuationRing
  have : IsNoetherianRing W := inferInstance
  have hA_reg : IsRegularLocalRing A := MvPowerSeries.isRegularLocalRing_fin d W
  have hA_char0 : CharZero A := ⟨fun a b h ↦ Nat.cast_injective (R := R₁) (by
    rw [← map_natCast (algebraMap A R₁), ← map_natCast (algebraMap A R₁), h])⟩
  have hW_comp : IsAdicComplete (maximalIdeal W) W := isAdicComplete_wittVector p k
  have hA_comp : IsAdicComplete (maximalIdeal A) A :=
    isAdicComplete_maximalIdeal_mvPowerSeries_fin W d
  let eRes : ResidueField A ≃+* k := wittMvPowerSeriesResidueEquiv p k d
  have hA_charP : CharP (ResidueField A) p :=
    (RingHom.charP_iff_charP eRes.toRingHom p).mpr inferInstance
  have hA_perf : PerfectRing (ResidueField A) p := by
    refine PerfectRing.ofSurjective (ResidueField A) p fun y ↦ ?_
    obtain ⟨w₀, hw₀⟩ := (inferInstance : PerfectRing k p).bijective_frobenius.2 (eRes y)
    refine ⟨eRes.symm w₀, ?_⟩
    apply eRes.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw₀
  let x_A : List A := (p : A) :: List.ofFn (MvPowerSeries.X (R := W) (σ := Fin d))
  let x_R₁ : List R₁ := x_A.map (algebraMap A R₁)
  have hx_list_eq : x_R₁ = List.ofFn (Fin.cons (p : R₁) x_sop) := by
    dsimp only [x_R₁, x_A]
    rw [List.map_cons, map_natCast, List.map_ofFn, List.ofFn_succ]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    exact hφ_X i
  have hx_list : IsLocalRing.IsListSystemOfParameters R₁ x_R₁ := by
    rw [hx_list_eq, IsLocalRing.isListSystemOfParameters_iff_ofList]
    refine ⟨hx_sop.1, ?_, ?_⟩
    · have hof : Ideal.ofList (List.ofFn (Fin.cons (p : R₁) x_sop)) =
          Ideal.span (Set.range (Fin.cons (p : R₁) x_sop)) := by
        rw [Ideal.ofList]
        congr 1
        ext z
        simp
      rw [hof]
      exact hx_sop.2.1
    · simpa using hx_sop.2.2
  refine ⟨x_R₁, hx_list, fun ⟨w⟩ ↦ ?_⟩
  -- Step 1: Primitive element conductor `(p^a * g)` for `A ↪ R₁`.
  obtain ⟨θ, g, a, hF_monic, hF_deg, hF_ker, hg_reg_modp, hg_ne, hcond⟩ :=
    _root_.DirectSummand.exists_primitive_minpoly_conductor p hinj_AR₁
  -- Step 2: Build the integral perfectoid tower `A → A' → A'' → B₀`.
  obtain ⟨A', _, hA'_nt, _, hA'_perf, hA'_notUnit, hA'p, _, hA'_ff⟩ :=
    _root_.DirectSummand.exists_perfectoidTower_of_perfectResidueField (R := A) (p := p)
  obtain ⟨A'', _, hA''_nt, _, hA''_perf, hA''_notUnit, hA''p,
      ⟨f_tilt1, hf_tilt1⟩, ⟨g_tilt1, hg_tilt1⟩, hA''_ff⟩ :=
    _root_.DirectSummand.exists_perfectoid_roots_of_mem hA'p (algebraMap A A' g)
  obtain ⟨B₀, _, hB₀_nt, _, hB₀_perf, hB₀_notUnit, hB₀p,
      ⟨f_tilt2, hf_tilt2⟩, ⟨α, hα_A''⟩, hB₀_ff⟩ :=
    _root_.DirectSummand.exists_perfectoid_root_of_monic (p := p) hA''p
      ((hF_monic.map (algebraMap A A')).map (algebraMap A' A''))
      (by rw [(hF_monic.map (algebraMap A A')).natDegree_map,
        hF_monic.natDegree_map]; exact hF_deg)
  let _ : Algebra A A'' := ((algebraMap A' A'').comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' A'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra A' B₀ := ((algebraMap A'' B₀).comp (algebraMap A' A'')).toAlgebra
  have : IsScalarTower A' A'' B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra A B₀ := ((algebraMap A'' B₀).comp (algebraMap A A'')).toAlgebra
  have : IsScalarTower A A' B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A'' B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hα : Polynomial.aeval α (minpoly A θ) = 0 := by
    have hmap : ((minpoly A θ).map (algebraMap A A')).map (algebraMap A' A'') =
        (minpoly A θ).map (algebraMap A A'') := by
      rw [Polynomial.map_map]
      rfl
    rw [hmap, Polynomial.aeval_map_algebraMap] at hα_A''
    exact hα_A''
  let g_tilt : PreTilt B₀ p := f_tilt2 g_tilt1
  have hg_tilt : g_tilt.untilt = algebraMap A B₀ g := by
    dsimp only [g_tilt]
    rw [hf_tilt2, hg_tilt1, ← IsScalarTower.algebraMap_apply A A' A'',
      ← IsScalarTower.algebraMap_apply A A'' B₀]
  have hAA''_ff : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (A'' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'')) :=
    MixedConductor.faithfullyFlat_mod_p_pow_trans hA'_ff hA''_ff
  have hAB₀_ff : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀)) :=
    MixedConductor.faithfullyFlat_mod_p_pow_trans hAA''_ff hB₀_ff
  -- Step 3: Transfer `g`-regularity to `B₀ ⧸ (p ^ K)`,
  -- `PreTilt B₀ p ⧸ (ξ.coeff 0)`, and `B₀`.
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := B₀)
  obtain ⟨_, hξ_dist, eB₀, heB₀_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let _ : Algebra (A ⧸ Ideal.span {(p : A)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A B₀) fun r hr ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
  have hff1' :
      Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)}) (B₀ ⧸ Ideal.span {(p : B₀)}) := by
    have h1A : Ideal.span {(p : A) ^ 1} = Ideal.span {(p : A)} := by rw [pow_one]
    have h1B : (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀) = Ideal.span {(p : B₀)} := by
      rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast]
    refine _root_.DirectSummand.faithfullyFlat_of_ringEquiv
      (Ideal.quotEquivOfEq h1A) (Ideal.quotEquivOfEq h1B) (fun r ↦ ?_) (hAB₀_ff 1)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : algebraMap (A ⧸ Ideal.span {(p : A) ^ 1})
        (B₀ ⧸ (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀)) (Ideal.Quotient.mk _ z) =
        Ideal.Quotient.mk _ (algebraMap A B₀ z) := by
      rw [← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A (A ⧸ Ideal.span {(p : A) ^ 1}),
        IsScalarTower.algebraMap_apply A B₀, Ideal.Quotient.algebraMap_eq]
    rw [h1]
    exact (Ideal.quotEquivOfEq_mk h1B _).trans (by rw [Ideal.quotEquivOfEq_mk h1A]; rfl)
  have hg_reg_B₀_modp : IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀)})
      (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g)) := by
    have hg_A : IsSMulRegular (A ⧸ Ideal.span {(p : A)})
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) g) := fun a₁ a₂ ha ↦ hg_reg_modp (by
      obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
      obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
      exact ha)
    exact MixedConductor.isSMulRegular_algebraMap_of_flat
      (A := A ⧸ Ideal.span {(p : A)}) (B := B₀ ⧸ Ideal.span {(p : B₀)}) hg_A
  have hg_reg_pow : ∀ K : ℕ,
      IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀) ^ K}) (algebraMap A B₀ g) :=
    fun K a₁ a₂ ha ↦
    MixedConductor.isSMulRegular_mod_p_pow_of_isSMulRegular_mod_p hB₀p (fun x₁ x₂ hx ↦ by
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      exact hg_reg_B₀_modp hx) K ha
  have hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt) := by
    let eMod :
        (B₀ ⧸ Ideal.span {(p : B₀)}) ≃+* (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0}) :=
      (Ideal.quotientEquiv _ _ eB₀.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans hξ_dist.modPQuotientEquiv
    have heMod_g : eMod (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g)) =
        Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt := by
      have h1 : eB₀.symm (algebraMap A B₀ g) =
          Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) := by
        apply eB₀.injective
        rw [eB₀.apply_symm_apply, heB₀_mk, WittVector.fontaineTheta_teichmuller, hg_tilt]
      change hξ_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (PreTilt B₀ p) ⧸ Ideal.span {ξ})})
          (eB₀.symm (algebraMap A B₀ g))) = _
      rw [h1]
      exact (hξ_dist.modPQuotientEquiv_mk_mk (WittVector.teichmuller p g_tilt)).trans (by
        rw [WittVector.teichmuller_coeff_zero])
    intro a₁ a₂ ha
    apply eMod.symm.injective
    apply hg_reg_B₀_modp
    apply eMod.injective
    change eMod
        (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g) * eMod.symm a₁) =
      eMod (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g) * eMod.symm a₂)
    rw [map_mul, map_mul, heMod_g, eMod.apply_symm_apply, eMod.apply_symm_apply]
    exact ha
  have hg_reg_B₀ : IsSMulRegular B₀ (algebraMap A B₀ g) :=
    MixedConductor.isSMulRegular_of_isSMulRegular_mod_p_pow
      (p := p) inferInstance hg_reg_pow
  have hpg_reg_B₀ : IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) := by
    rw [map_mul, map_natCast]
    exact hB₀p.mul hg_reg_B₀
  have hweak_B₀ : IsWeaklyRegular B₀ (x_A.map (algebraMap A B₀)) :=
    MixedConductor.isWeaklyRegular_cons_p_mvPowerSeries hB₀p inferInstance
  -- Step 4: Clear `w` uniformly for every `r ≥ 1` so `((p * g) ^ N_w) ∈ 𝔪_A ^ (p ^ r)`.
  let N_w := max 1 (w.witnessWeight + 1)
  let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
  have hL₀_inj : Function.Injective (algebraMap B₀ L₀) :=
    IsLocalization.injective (M := Submonoid.powers (algebraMap A B₀ ((p : A) * g))) L₀
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff.mpr ⟨
        fun b hb ↦ hpg_reg_B₀ (by
          dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hb),
        fun b hb ↦ hpg_reg_B₀ (by
          dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_comm]; exact hb)⟩))
  have hp_mem_max : (p : A) ∈ maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hx_le_max : Ideal.ofList x_A ≤ maximalIdeal A := by
    rw [Ideal.ofList, Ideal.span_le]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzX
    · exact hp_mem_max
    · rw [List.mem_ofFn] at hzX
      obtain ⟨i, rfl⟩ := hzX
      exact MvPowerSeries.X_mem_maximalIdeal W i
  have hpg_pow : ∀ r : ℕ, 1 ≤ r → ((p : A) * g) ^ N_w ∈ (maximalIdeal A) ^ (p ^ r) := by
    intro r hr
    obtain ⟨π_r, u_pg, ψ₀, hπ_pow, hψ₀_alg, hclear_exists⟩ :=
      MixedConductor.conductor_denominator_clear hB₀p hg_reg_pow hF_ker hcond hα hξ
        hg_tilt hg_mod hr
    choose clear hclear using hclear_exists
    have hπ_unit : IsUnit (algebraMap B₀ L₀ π_r) := by
      have hpow_u : IsUnit ((algebraMap B₀ L₀ π_r) ^ (p ^ r)) := by
        rw [← map_pow, hπ_pow]
        have hm : algebraMap B₀ L₀ ((u_pg : B₀) * algebraMap A B₀ ((p : A) * g)) =
            algebraMap B₀ L₀ (u_pg : B₀) *
              algebraMap B₀ L₀ (algebraMap A B₀ ((p : A) * g)) :=
          map_mul _ _ _
        rw [hm]
        exact (u_pg.isUnit.map (algebraMap B₀ L₀)).mul (IsLocalization.Away.algebraMap_isUnit _)
      have hsucc : p ^ r = (p ^ r - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_pow r p (Fact.out : p.Prime).pos)).symm
      rw [hsucc, pow_succ] at hpow_u
      exact (IsUnit.mul_iff.mp hpow_u).2
    obtain ⟨u_π, hu_π⟩ := hπ_unit
    have hπN_xA : π_r ^ N_w ∈ (Ideal.ofList x_A).map (algebraMap A B₀) :=
      modWitness_clear_denom_pow hL₀_inj ψ₀ hψ₀_alg hweak_B₀ w π_r u_π hu_π clear
        hclear
    have hπN_max : π_r ^ N_w ∈ (maximalIdeal A).map (algebraMap A B₀) :=
      Ideal.map_mono hx_le_max hπN_xA
    have hpow_mem : algebraMap A B₀ (((p : A) * g) ^ N_w) ∈
        ((maximalIdeal A) ^ (p ^ r)).map (algebraMap A B₀) := by
      have h1 :
          (π_r ^ N_w) ^ (p ^ r) ∈ ((maximalIdeal A) ^ (p ^ r)).map (algebraMap A B₀) := by
        rw [Ideal.map_pow]
        exact Ideal.pow_mem_pow hπN_max (p ^ r)
      have h2 : (π_r ^ N_w) ^ (p ^ r) =
          ((u_pg : B₀) ^ N_w) * algebraMap A B₀ (((p : A) * g) ^ N_w) := by
        rw [← pow_mul, mul_comm N_w, pow_mul, hπ_pow, mul_pow, map_pow]
      rw [h2] at h1
      have h3 := Ideal.mul_mem_left _ ((u_pg⁻¹ : B₀ˣ) ^ N_w : B₀) h1
      rwa [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at h3
    let M := p ^ r
    let pMA : Ideal A := Ideal.span {(p : A) ^ M}
    let pMB₀ : Ideal B₀ := pMA.map (algebraMap A B₀)
    have hffM : Module.FaithfullyFlat (A ⧸ pMA) (B₀ ⧸ pMB₀) := hAB₀_ff M
    have hpMA_le : pMA ≤ (maximalIdeal A) ^ M :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hp_mem_max M)
    let IM_mod : Ideal (A ⧸ pMA) := ((maximalIdeal A) ^ M).map (Ideal.Quotient.mk pMA)
    have hmem_mod_B₀ : algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)
        (Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w)) ∈
        IM_mod.map (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)) := by
      have hmap_I : IM_mod.map (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)) =
          (((maximalIdeal A) ^ M).map (algebraMap A B₀)).map (Ideal.Quotient.mk pMB₀) := by
        dsimp only [IM_mod]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)).comp (Ideal.Quotient.mk pMA) =
            (Ideal.Quotient.mk pMB₀).comp (algebraMap A B₀) := RingHom.ext fun c ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply A (A ⧸ pMA), IsScalarTower.algebraMap_apply A B₀,
            Ideal.Quotient.algebraMap_eq]
        rw [hcomp]
      rw [hmap_I]
      have halg : algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)
          (Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w)) =
          Ideal.Quotient.mk pMB₀ (algebraMap A B₀ (((p : A) * g) ^ N_w)) := by
        rw [← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply A (A ⧸ pMA), IsScalarTower.algebraMap_apply A B₀,
          Ideal.Quotient.algebraMap_eq]
      rw [halg]
      exact Ideal.mem_map_of_mem _ hpow_mem
    have hmem_mod_A : Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w) ∈ IM_mod := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B₀ ⧸ pMB₀) IM_mod]
      exact hmem_mod_B₀
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod_A
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod_A
    have hdiff : ((p : A) * g) ^ N_w - w₀ ∈ pMA :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
    have heq : ((p : A) * g) ^ N_w = w₀ + (((p : A) * g) ^ N_w - w₀) := by ring
    rw [heq]
    exact Ideal.add_mem _ hw₀_mem (hpMA_le hdiff)
  have hpg_all : ((p : A) * g) ^ N_w ∈ ⨅ n : ℕ, (maximalIdeal A) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    let r := max 1 n
    have hr : 1 ≤ r := le_max_left 1 n
    have hnr : n ≤ p ^ r := le_trans (le_max_right 1 n)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r))
    exact Ideal.pow_le_pow_right hnr (hpg_pow r hr)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (Ideal.IsMaximal.ne_top inferInstance), Ideal.mem_bot] at hpg_all
  have hp_ne : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero N_w (mul_ne_zero hp_ne hg_ne) hpg_all

/-- **Existence of Balanced Big Cohen–Macaulay Algebras (mixed char, perfect residue field)**:
every complete Noetherian local integral domain `(R₁, 𝔪)` of characteristic `0` whose residue
field is perfect of prime characteristic `p` admits a commutative balanced big Cohen–Macaulay
`R₁`-algebra `B` in the same universe. -/
theorem exists_balancedBigCohenMacaulay_algebra_perfectResidueField
    (R₁ : Type u) [CommRing R₁] [IsLocalRing R₁] [IsNoetherianRing R₁] [IsDomain R₁]
    [IsAdicComplete (maximalIdeal R₁) R₁] [CharZero R₁]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R₁) p] [PerfectRing (ResidueField R₁) p] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R₁ B),
      Module.IsBalancedBigCohenMacaulay R₁ B := by
  obtain ⟨x, hx, hnotW⟩ :=
    exists_isListSystemOfParameters_not_modWitness_perfectResidueField R₁ p
  let _ : Algebra R₁ (ColimMod R₁ x R₁) := colimModAlgebra R₁ x R₁
  have hweak : IsWeaklyRegular (ColimMod R₁ x R₁) x := isWeaklyRegular_colimMod R₁ x R₁
  have hnot1 : (1 : ColimMod R₁ x R₁) ∉
      (Ideal.ofList x • (⊤ : Submodule R₁ (ColimMod R₁ x R₁))) := fun h1 ↦ by
    obtain ⟨w⟩ := exists_modWitness_of_one_mem_colimMod (R := R₁) (x := x) (B₀ := R₁) h1
    exact hnotW ⟨w⟩
  have hne_top :
      (Ideal.ofList x • (⊤ : Submodule R₁ (ColimMod R₁ x R₁))) ≠ ⊤ := fun htop ↦
    hnot1 (by rw [htop]; trivial)
  have hreg : IsRegular (ColimMod R₁ x R₁) x :=
    (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
  have hbcm : Module.IsBigCohenMacaulay R₁ (ColimMod R₁ x R₁) x := ⟨hx, hreg⟩
  exact ⟨AdicCompletion ((maximalIdeal R₁).map (algebraMap R₁ (ColimMod R₁ x R₁)))
      (ColimMod R₁ x R₁),
    inferInstance, inferInstance,
    BartijnStrooker.adicCompletion_isBalancedBigCohenMacaulay hbcm⟩

end PerfectResidueFieldCase

section GeneralMixedChar

private theorem exists_prime_ringKrullDim_quotient_eq (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ P : Ideal R, P.IsPrime ∧ ringKrullDim (R ⧸ P) = ringKrullDim R := by
  obtain ⟨x, hx⟩ := IsLocalRing.exists_isListSystemOfParameters R
  have hle : (x.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) := by
    rw [← ringKrullDim, hx.length_eq_ringKrullDim]
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hle
  refine ⟨l.head.asIdeal, l.head.isPrime, le_antisymm (ringKrullDim_quotient_le _) ?_⟩
  rw [← hx.length_eq_ringKrullDim, ← hl, ringKrullDim_quotient]
  let l' : LTSeries (PrimeSpectrum.zeroLocus (l.head.asIdeal : Set R)) :=
    .mk l.length (fun i ↦ ⟨l i, l.head_le i⟩)
      fun _ _ hij ↦ Subtype.mk_lt_mk.mpr (l.strictMono hij)
  exact Order.LTSeries.length_le_krullDim l'

private theorem isAdicComplete_quotient_of_isAdicComplete {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (P : Ideal R) (hP : P ≠ ⊤) :
    have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
    have : IsLocalRing (R ⧸ P) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  have : IsLocalRing (R ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite R (R ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R P).toLinearMap Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal R) (R ⧸ P) :=
    IsAdicComplete.of_finite (maximalIdeal R) (R ⧸ P)
  have hmax : maximalIdeal (R ⧸ P) = (maximalIdeal R).map (algebraMap R (R ⧸ P)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective).symm
  dsimp only
  rw [hmax]
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) (R ⧸ P)).mpr inferInstance

private theorem of_map_maximalIdeal_eq_of_ringKrullDim_eq
    {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (hmax : maximalIdeal A = (maximalIdeal R).map (algebraMap R A))
    (hdim : ringKrullDim A = ringKrullDim R)
    (hM : Module.IsBalancedBigCohenMacaulay A M) :
    Module.IsBalancedBigCohenMacaulay R M := by
  rw [Module.isBalancedBigCohenMacaulay_iff_isWeaklyRegular]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro htop
    apply hM.maximalIdeal_smul_top_ne_top
    rw [← Submodule.restrictScalars_inj R A, hmax, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top, htop]
  · have hradA : (Ideal.ofList (x.map (algebraMap R A))).radical = maximalIdeal A := by
      rw [← Ideal.map_ofList]
      refine le_antisymm ?_ ?_
      · rw [(maximalIdeal.isMaximal A).isPrime.isRadical.radical_le_iff, hmax]
        exact Ideal.map_mono hx.ofList_le_maximalIdeal
      · obtain ⟨n, hn⟩ :=
          (Ideal.ofList x).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
        rw [hx.radical_ofList_eq_maximalIdeal] at hn
        intro a ha
        refine ⟨n, ?_⟩
        have hpow : maximalIdeal A ^ n ≤ (Ideal.ofList x).map (algebraMap R A) := by
          rw [hmax, ← Ideal.map_pow]
          exact Ideal.map_mono hn
        exact hpow (Ideal.pow_mem_pow ha n)
    have hlenA : ((x.map (algebraMap R A)).length : WithBot ℕ∞) = ringKrullDim A := by
      rw [List.length_map, hx.length_eq_ringKrullDim, hdim]
    have hxA : IsLocalRing.IsListSystemOfParameters A (x.map (algebraMap R A)) :=
      (IsLocalRing.isListSystemOfParameters_iff_ofList _).mpr ⟨inferInstance, hradA, hlenA⟩
    exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff A M x).mp
      (hM.isRegular_of_isListSystemOfParameters hxA).toIsWeaklyRegular

/-- **Existence of Balanced Big Cohen–Macaulay Algebras (mixed characteristic)**:
every Noetherian local integral domain `(R, 𝔪)` of characteristic `0` whose residue
field has prime characteristic `p` admits a commutative balanced big Cohen–Macaulay `R`-algebra
`B` in the same universe. -/
theorem exists_balancedBigCohenMacaulay_algebra (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [CharZero R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B := by
  obtain ⟨R', _, _, _, _, _, _, _, hPerf, hmax_R'⟩ :=
    _root_.DirectSummand.exists_faithfullyFlat_perfectResidueField_of_local (R := R) p
  obtain ⟨P, hP_prime, hdimP⟩ := exists_prime_ringKrullDim_quotient_eq R'
  have : Algebra.HasGoingDown R R' := Algebra.HasGoingDown.of_flat
  have hP_comap : P.comap (algebraMap R R') = ⊥ := by
    by_contra hne
    have hlt_comap : (⊥ : Ideal R) < P.comap (algebraMap R R') :=
      lt_of_le_of_ne bot_le (Ne.symm hne)
    have : P.IsPrime := hP_prime
    obtain ⟨P₀, hP₀_le, hP₀_prime, hP₀_over⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (p := (⊥ : Ideal R)) (Q := P) hlt_comap
    have hP₀_lt : P₀ < P := lt_of_le_of_ne hP₀_le fun heq ↦ by
      rw [heq] at hP₀_over
      exact hne hP₀_over.over.symm
    obtain ⟨y, hy⟩ := IsLocalRing.exists_isListSystemOfParameters R'
    have hfin_dim : ringKrullDim R' = (y.length : WithBot ℕ∞) := hy.length_eq_ringKrullDim.symm
    have hle_strict : (Order.krullDim (PrimeSpectrum (R' ⧸ P)) : WithBot ℕ∞) + 1 ≤
        Order.krullDim (PrimeSpectrum R') := by
      have : Nonempty (LTSeries (PrimeSpectrum (R' ⧸ P))) :=
        ⟨RelSeries.singleton _ ⟨⊥, Ideal.isPrime_bot⟩⟩
      rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length,
        show (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add,
        WithBot.coe_le_coe, ENat.iSup_add]
      refine iSup_le fun l ↦ ?_
      let f := PrimeSpectrum.comap (Ideal.Quotient.mk P)
      have hf_strict : StrictMono f := fun a b hab ↦ by
        change Ideal.comap (Ideal.Quotient.mk P) a.asIdeal <
          Ideal.comap (Ideal.Quotient.mk P) b.asIdeal
        refine lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq ↦ hab.ne ?_
        ext z
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact Set.ext_iff.mp (congrArg SetLike.coe heq) q
      let l' : LTSeries (PrimeSpectrum R') := l.map f hf_strict
      have hP_le : P ≤ (l'.head).asIdeal := fun q hq ↦ by
        change Ideal.Quotient.mk P q ∈ (l.head).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
        exact zero_mem _
      have hP₀_head : (⟨P₀, hP₀_prime⟩ : PrimeSpectrum R') < l'.head := by
        change P₀ < l'.head.asIdeal
        exact lt_of_lt_of_le hP₀_lt hP_le
      let l'' : LTSeries (PrimeSpectrum R') := l'.cons ⟨P₀, hP₀_prime⟩ hP₀_head
      have hlen : l''.length = l.length + 1 := by simp [l'', l']
      have hle_l'' : (l''.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R') :=
        Order.LTSeries.length_le_krullDim l''
      rw [Order.krullDim_eq_iSup_length] at hle_l''
      change ((l''.length : ℕ∞) : WithBot ℕ∞) ≤ _ at hle_l''
      rw [WithBot.coe_le_coe, hlen, Nat.cast_add, Nat.cast_one] at hle_l''
      exact hle_l''
    change ringKrullDim (R' ⧸ P) + 1 ≤ ringKrullDim R' at hle_strict
    rw [hdimP, hfin_dim] at hle_strict
    norm_cast at hle_strict
    omega
  let R₁ := R' ⧸ P
  have : P.IsPrime := hP_prime
  have : Nontrivial R₁ := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
  have : IsLocalRing R₁ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal R₁) R₁ :=
    isAdicComplete_quotient_of_isAdicComplete P hP_prime.ne_top
  have hinj_R₁ : Function.Injective (algebraMap R R₁) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro r hr
    change Ideal.Quotient.mk P (algebraMap R R' r) = 0 at hr
    rw [Ideal.Quotient.eq_zero_iff_mem] at hr
    change r ∈ P.comap (algebraMap R R') at hr
    rwa [hP_comap, Ideal.mem_bot] at hr
  have : CharZero R₁ := charZero_of_injective_algebraMap hinj_R₁
  let eRes : ResidueField R₁ ≃+* ResidueField R' := by
    let q : R' →+* ResidueField R₁ := (IsLocalRing.residue R₁).comp (Ideal.Quotient.mk P)
    have hq_surj : Function.Surjective q :=
      (Ideal.Quotient.mk_surjective).comp Ideal.Quotient.mk_surjective
    have hq_ker : RingHom.ker q = maximalIdeal R' := by
      have hmax : (RingHom.ker q).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
          (Field.toIsField (ResidueField R₁))
      exact IsLocalRing.eq_maximalIdeal hmax
    exact ((Ideal.quotEquivOfEq hq_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hq_surj)).symm
  have : CharP (ResidueField R₁) p := (RingHom.charP_iff_charP eRes.toRingHom p).mpr inferInstance
  have : PerfectRing (ResidueField R₁) p := by
    refine PerfectRing.ofSurjective (ResidueField R₁) p fun y ↦ ?_
    obtain ⟨w₀, hw₀⟩ := hPerf.bijective_frobenius.2 (eRes y)
    refine ⟨eRes.symm w₀, ?_⟩
    apply eRes.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw₀
  obtain ⟨B, _, _, hB⟩ := exists_balancedBigCohenMacaulay_algebra_perfectResidueField R₁ p
  let _ : Algebra R B := ((algebraMap R₁ B).comp (algebraMap R R₁)).toAlgebra
  have : IsScalarTower R R₁ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmax_RR₁ : maximalIdeal R₁ = (maximalIdeal R).map (algebraMap R R₁) := by
    rw [IsScalarTower.algebraMap_eq R R' R₁, ← Ideal.map_map, hmax_R',
      Ideal.Quotient.algebraMap_eq]
    exact (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective).symm
  have hdim_RR₁ : ringKrullDim R₁ = ringKrullDim R :=
    hdimP.trans (TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax_R')
  exact ⟨B, inferInstance, inferInstance,
    of_map_maximalIdeal_eq_of_ringKrullDim_eq hmax_RR₁ hdim_RR₁ hB⟩

end GeneralMixedChar

end MixedBcm

end BigCohenMacaulay
