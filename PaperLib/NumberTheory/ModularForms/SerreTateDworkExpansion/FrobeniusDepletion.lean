module

public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates
public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.TorusThetaIdentity
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Weight

import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.NumberTheory.Padics.Division
import TauCeti.NumberTheory.Padics.Measure.Moments
import TauCeti.NumberTheory.Padics.Measure.Multiples
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Frobenius Substitution `V_p`, Serre–Tate `U_p`, and `p`-Depletion in `W⟦t⟧`

This module constructs and develops the Frobenius, trace, and `p`-depletion operators in
multiplicative Serre–Tate coordinate rings `W⟦t⟧` (`q = 1 + t`):

1. **Frobenius substitution `PaperLib.SerreTate.serreTateVp`** (`V_p : R⟦X⟧ →ₐ[R] R⟦X⟧`): sends
   `t ↦ (1 + t) ^ p - 1`, i.e., `q ↦ q ^ p`, over an arbitrary commutative ring `R`, with
   exact differential intertwining `ϑ (V_p F) = p • V_p (ϑ F)`.
2. **Continuous `U_p` operator `PaperLib.SerreTate.serreTateUp`**: lifts `TauCeti.psiSeries p` from
   `ℤ_[p]⟦X⟧` via `I`-adic approximation to any `I`-adically complete `ℤ_[p]`-algebra `(W, I)`
   satisfying `(p : W) ∈ I` (including `WittVector p k` for perfect `k` via
   `PaperLib.SerreTate.serreTateUpWitt`), satisfying `U_p ∘ V_p = id`, action on `q ^ n` and
   binomial
   series, functoriality under `I`-adic morphisms, and `U_p (ϑ F) = p • ϑ (U_p F)`.
3. **`p`-depletion projector `PaperLib.SerreTate.pDeplete`** (`F^[p] := F - V_p (U_p F)`):
idempotent
   projection onto `ker U_p` annihilating `im V_p`, commuting identically with every iterate of
   the torus differential operator `PaperLib.SerreTate.torusTheta`:
   `ϑ^[k] (pDeplete F) = pDeplete (ϑ^[k] F)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SerreTate.serreTateVp`: Frobenius substitution `t ↦ (1 + t)^p - 1` (`q ↦ q^p`).
* `PaperLib.SerreTate.serreTateUp`, `PaperLib.SerreTate.serreTateUpWitt`: continuous `U_p` lift
  from `TauCeti.psiSeries p` to `I`-adically complete `ℤ_[p]`-algebras with `p ∈ I`.
* `PaperLib.SerreTate.pDeplete`, `PaperLib.SerreTate.pDepleteWitt`: `p`-depletion projector
  `F^[p] = (1 - V_p U_p) F`.

## Main results

* `PaperLib.SerreTate.torusTheta_serreTateVp`, `PaperLib.SerreTate.serreTateUp_torusTheta`,
  `PaperLib.SerreTate.iterate_torusTheta_pDeplete`: `ϑ ∘ V_p = p V_p ∘ ϑ`, `U_p ∘ ϑ = p ϑ ∘ U_p`,
  and exact commutation `ϑ^[n] ∘ pDeplete = pDeplete ∘ ϑ^[n]`.
* `PaperLib.SerreTate.serreTateUp_serreTateVp`, `PaperLib.SerreTate.pDeplete_idem`,
  `PaperLib.SerreTate.pDeplete_eq_self_iff_serreTateUp_eq_zero`: projector and splitting laws.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

open PowerSeries

section FrobeniusVp

private theorem constantCoeff_one_add_X_pow_sub_one (R : Type*) [CommRing R] (p : ℕ) :
    PowerSeries.constantCoeff ((1 + X : R⟦X⟧) ^ p - 1) = 0 := by
  simp

/-- Frobenius / Verschiebung substitution `V_p : R⟦X⟧ →ₐ[R] R⟦X⟧` in Serre–Tate coordinates,
sending `t ↦ (1 + t) ^ p - 1` (equivalently `q = 1 + t ↦ q ^ p`). -/
def serreTateVp (R : Type*) [CommRing R] (p : ℕ) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.substAlgHom
    (HasSubst.of_constantCoeff_zero (constantCoeff_one_add_X_pow_sub_one R p))

variable {R : Type*} [CommRing R] (p : ℕ)

/-- Explicit substitution formula for `PaperLib.SerreTate.serreTateVp`. -/
theorem serreTateVp_apply (F : R⟦X⟧) :
    serreTateVp R p F = F.subst ((1 + X : R⟦X⟧) ^ p - 1) := by
  simp [serreTateVp, PowerSeries.coe_substAlgHom]

/-- `PaperLib.SerreTate.serreTateVp` sends `X` to `(1 + X) ^ p - 1 = serreTateQ R ^ p - 1`. -/
@[simp, grind =]
theorem serreTateVp_X : serreTateVp R p X = serreTateQ R ^ p - 1 := by
  rw [serreTateVp_apply, PowerSeries.subst_X
    (HasSubst.of_constantCoeff_zero (constantCoeff_one_add_X_pow_sub_one R p)), serreTateQ_def]

/-- `PaperLib.SerreTate.serreTateVp` sends `q = 1 + t` to `q ^ p`. -/
@[simp, grind =]
theorem serreTateVp_serreTateQ :
    serreTateVp R p (serreTateQ R) = serreTateQ R ^ p := by
  rw [serreTateQ_def, map_add, map_one, serreTateVp_X, serreTateQ_def]
  ring

/-- `PaperLib.SerreTate.serreTateVp` sends `q ^ m` to `q ^ (p * m)`. -/
@[simp, grind =]
theorem serreTateVp_serreTateQ_pow (m : ℕ) :
    serreTateVp R p (serreTateQ R ^ m) = serreTateQ R ^ (p * m) := by
  rw [map_pow, serreTateVp_serreTateQ, ← pow_mul]

/-- `PaperLib.SerreTate.serreTateVp` preserves constant coefficients. -/
@[simp, grind =]
theorem constantCoeff_serreTateVp (F : R⟦X⟧) :
    PowerSeries.constantCoeff (serreTateVp R p F) = PowerSeries.constantCoeff F := by
  have ha := constantCoeff_one_add_X_pow_sub_one R p
  rw [serreTateVp_apply]
  erw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha F]
  simp

/-- Base change along any ring homomorphism commutes with `PaperLib.SerreTate.serreTateVp`. -/
theorem map_serreTateVp {S : Type*} [CommRing S] (f : R →+* S) (F : R⟦X⟧) :
    PowerSeries.map f (serreTateVp R p F) = serreTateVp S p (PowerSeries.map f F) := by
  have ha := HasSubst.of_constantCoeff_zero (constantCoeff_one_add_X_pow_sub_one R p)
  rw [serreTateVp_apply, serreTateVp_apply]
  erw [PowerSeries.map_subst ha F]
  congr 1
  simp only [map_sub, map_pow, map_add, map_one]
  erw [PowerSeries.map_X]

private theorem coeff_pow_eq_zero_of_constantCoeff_zero {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) :
    ∀ d m, m < d → coeff m (a ^ d) = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | d + 1, m, hm => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases eq_or_ne ij.1 0 with h0 | _
    · rw [h0, coeff_zero_eq_constantCoeff_apply, ha, zero_mul]
    · have hij2 : ij.2 < d := by omega
      rw [coeff_pow_eq_zero_of_constantCoeff_zero ha d ij.2 hij2, mul_zero]

/-- If all coefficients of `F` below degree `N` vanish, then all coefficients of
`PaperLib.SerreTate.serreTateVp R p F` below degree `N` also vanish. -/
theorem coeff_lt_serreTateVp_eq_zero {F : R⟦X⟧} {N : ℕ}
    (hF : ∀ d < N, coeff d F = 0) {m : ℕ} (hm : m < N) :
    coeff m (serreTateVp R p F) = 0 := by
  have ha := constantCoeff_one_add_X_pow_sub_one R p
  rw [serreTateVp_apply,
    PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero ha) F m]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd : d < N
  · rw [hF d hd, zero_smul]
  · rw [coeff_pow_eq_zero_of_constantCoeff_zero ha d m (by omega), smul_zero]

private theorem derivative_one_add_X_pow_sub_one (p : ℕ) :
    d⁄dX ((1 + X : R⟦X⟧) ^ p - 1) = (p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ (p - 1) := by
  rw [Derivation.map_sub, Derivation.map_one_eq_zero, sub_zero, PowerSeries.derivative_pow]
  have h1 : d⁄dX (1 + X : R⟦X⟧) = 1 := by
    rw [Derivation.map_add, Derivation.map_one_eq_zero, derivative_X, zero_add]
  rw [h1, mul_one]

/-- **Differential intertwining for `V_p`**: `ϑ (V_p F) = p • V_p (ϑ F)` over any
commutative ring `R`. -/
@[simp, grind =]
theorem torusTheta_serreTateVp (F : R⟦X⟧) :
    torusTheta R (serreTateVp R p F) = (p : R) • serreTateVp R p (torusTheta R F) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hconst : serreTateVp R 0 F = C (PowerSeries.constantCoeff F) := by
      rw [serreTateVp_apply, pow_zero, sub_self, PowerSeries.subst_zero_eq_C_constantCoeff]
      simp [PowerSeries.C_apply]
    rw [hconst, torusTheta_C, Nat.cast_zero, zero_smul]
  · have hsub := HasSubst.of_constantCoeff_zero (constantCoeff_one_add_X_pow_sub_one R p)
    have hq : serreTateVp R p (1 + X : R⟦X⟧) = (1 + X : R⟦X⟧) ^ p := by
      rw [map_add, map_one, serreTateVp_X, serreTateQ_def]
      ring
    have hder : serreTateVp R p (d⁄dX F) = (d⁄dX F).subst ((1 + X : R⟦X⟧) ^ p - 1) :=
      serreTateVp_apply p (d⁄dX F)
    rw [torusTheta_apply, torusTheta_apply, map_mul (serreTateVp R p), hq,
      serreTateVp_apply p F, PowerSeries.derivative_subst hsub,
      derivative_one_add_X_pow_sub_one p, ← hder]
    have hp1 : (1 + X : R⟦X⟧) * ((p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ (p - 1)) =
        (p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ p := by
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp]
    rw [Algebra.smul_def, algebraMap_eq, map_natCast]
    calc
      (1 + X : R⟦X⟧) * (serreTateVp R p (d⁄dX F) * ((p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ (p - 1)))
          = serreTateVp R p (d⁄dX F) *
              ((1 + X : R⟦X⟧) * ((p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ (p - 1))) := by ring
      _ = serreTateVp R p (d⁄dX F) * ((p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ p) := by rw [hp1]
      _ = (p : R⟦X⟧) * ((1 + X : R⟦X⟧) ^ p * serreTateVp R p (d⁄dX F)) := by ring

end FrobeniusVp

section MeasureIntertwining

open AbstractMeasure

variable {p : ℕ} [hp : Fact p.Prime]

/-- Measure-theoretic intertwining on `ℤ_[p]`: `ψ (x · μ) = p • (x · ψ μ)`. -/
theorem psiMeasure_weight_id (μ : D(ℤ_[p], ℤ_[p])) :
    psiMeasure (weight (ContinuousMap.id ℤ_[p]) μ) =
      (p : ℤ_[p]) • weight (ContinuousMap.id ℤ_[p]) (psiMeasure μ) := by
  refine AbstractMeasure.ext fun f ↦ ?_
  rw [psiMeasure_apply, weight_apply]
  have hsm :
      ((p : ℤ_[p]) • weight (ContinuousMap.id ℤ_[p]) (psiMeasure μ)) f =
        (p : ℤ_[p]) • (weight (ContinuousMap.id ℤ_[p]) (psiMeasure μ) f) := rfl
  rw [hsm, weight_apply, psiMeasure_apply, ← map_smul]
  congr 1
  refine ContinuousMap.ext fun x ↦ ?_
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.id_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  by_cases hx : (p : ℤ_[p]) ∣ x
  · rw [pMultiplesIndicator_eq_one hx, one_mul, one_mul]
    calc
      x * f (PadicInt.divideByP p x)
          = ((p : ℤ_[p]) * PadicInt.divideByP p x) * f (PadicInt.divideByP p x) := by
            rw [PadicInt.mul_divideByP p hx]
      _ = (p : ℤ_[p]) * (PadicInt.divideByP p x * f (PadicInt.divideByP p x)) := by ring
  · rw [pMultiplesIndicator_eq_zero hx, zero_mul, zero_mul, mul_zero, mul_zero]

/-- **Differential intertwining for `TauCeti.psiSeries`**:
`ψ (ϑ F) = p • ϑ (ψ F)` for all `F : ℤ_[p]⟦X⟧`. -/
theorem psiSeries_torusTheta (F : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (torusTheta ℤ_[p] F) =
      (p : ℤ_[p]) • torusTheta ℤ_[p] (TauCeti.psiSeries p F) := by
  obtain ⟨μ, rfl⟩ := (amiceTransformEquiv (p := p)).surjective F
  rw [amiceTransformEquiv_apply, torusTheta_def, ← amiceTransform_weight_id μ,
    TauCeti.psiSeries_amiceTransform, psiMeasure_weight_id, map_smul,
    amiceTransform_weight_id, ← TauCeti.psiSeries_amiceTransform, ← torusTheta_def]

/-- Action of `PaperLib.SerreTate.serreTateVp` on binomial series over any `ℤ_[p]`-algebra `W`:
`V_p ((1 + t)^x) = (1 + t)^(p * x)`. -/
@[simp, grind =]
theorem serreTateVp_binomialSeries {W : Type*} [CommRing W] [Algebra ℤ_[p] W] (x : ℤ_[p]) :
    serreTateVp W p (PowerSeries.binomialSeries W x) =
      PowerSeries.binomialSeries W ((p : ℤ_[p]) * x) := by
  have hmap (y : ℤ_[p]) :
      PowerSeries.map (algebraMap ℤ_[p] W) (PowerSeries.binomialSeries ℤ_[p] y) =
        PowerSeries.binomialSeries W y := by
    ext n
    rw [coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
      Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
    simp
  have hZp : serreTateVp ℤ_[p] p (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) * x) := by
    rw [← amiceTransform_dirac (p := p) (R := ℤ_[p]) x, serreTateVp_apply,
      ← amiceTransform_phiMeasure, phiMeasure_dirac, amiceTransform_dirac]
  have h := congrArg (PowerSeries.map (algebraMap ℤ_[p] W)) hZp
  rwa [map_serreTateVp, hmap x, hmap ((p : ℤ_[p]) * x)] at h

end MeasureIntertwining

section SerreTateUpLift

open scoped PowerSeries.WithPiTopology

variable (p : ℕ) [hp : Fact p.Prime]

private theorem tendsto_coeff_psiSeries_X_pow (d : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))
      Filter.atTop (nhds 0) := by
  have hX : Filter.Tendsto (fun m : ℕ ↦ (X ^ m : ℤ_[p]⟦X⟧)) Filter.atTop (nhds 0) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    rw [map_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with m hm
    rw [coeff_X_pow]
    simp [Nat.ne_of_lt hm]
  have hcont : Continuous fun G : ℤ_[p]⟦X⟧ ↦ coeff d (TauCeti.psiSeries p G) :=
    (PowerSeries.WithPiTopology.continuous_coeff ℤ_[p] d).comp TauCeti.continuous_psiSeries
  have h0 : coeff d (TauCeti.psiSeries p (0 : ℤ_[p]⟦X⟧)) = 0 := by
    rw [map_zero, map_zero]
  simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hX

private theorem exists_cutoff_dvd_coeff_psiSeries (d e : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M,
      (p : ℤ_[p]) ^ e ∣ coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)) := by
  have ht := tendsto_coeff_psiSeries_X_pow p d
  have hmem : {z : ℤ_[p] | (p : ℤ_[p]) ^ e ∣ z} ∈ nhds (0 : ℤ_[p]) := by
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-e : ℤ), zpow_pos (Nat.cast_pos.mpr hp.out.pos) _,
      fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow z e).mp hz.le)
  exact Filter.eventually_atTop.mp (ht.eventually hmem)

private def rawUpCutoff (d e : ℕ) : ℕ :=
  Classical.choose (exists_cutoff_dvd_coeff_psiSeries p d e)

private theorem dvd_coeff_psiSeries_of_ge_rawUpCutoff {d e m : ℕ} (hm : rawUpCutoff p d e ≤ m) :
    (p : ℤ_[p]) ^ e ∣ coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)) :=
  Classical.choose_spec (exists_cutoff_dvd_coeff_psiSeries p d e) m hm

private def upCutoff (d : ℕ) : ℕ → ℕ
  | 0 => rawUpCutoff p d 0
  | e + 1 => max (upCutoff d e) (rawUpCutoff p d (e + 1))

private theorem rawUpCutoff_le_upCutoff (d e : ℕ) : rawUpCutoff p d e ≤ upCutoff p d e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact le_max_right _ _

private theorem upCutoff_mono (d : ℕ) : Monotone (upCutoff p d) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem dvd_coeff_psiSeries_of_ge_upCutoff {d e m : ℕ} (hm : upCutoff p d e ≤ m) :
    (p : ℤ_[p]) ^ e ∣ coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)) :=
  dvd_coeff_psiSeries_of_ge_rawUpCutoff p (le_trans (rawUpCutoff_le_upCutoff p d e) hm)

private def upApproxLin (d N : ℕ) (W : Type*) [CommRing W] [Algebra ℤ_[p] W] : W⟦X⟧ →ₗ[W] W where
  toFun F := ∑ m ∈ Finset.range N,
    F.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))
  map_add' F G := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' w F := by
    simp only [coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

private theorem upApproxLin_sub_mem_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} (hpI : (p : W) ∈ I) (d e N M : ℕ)
    (hN : upCutoff p d e ≤ N) (hNM : N ≤ M) (F : W⟦X⟧) :
    upApproxLin p d M W F - upApproxLin p d N W F ∈ I ^ e := by
  have hdiff :
      upApproxLin p d M W F - upApproxLin p d N W F =
        ∑ m ∈ Finset.Ico N M,
          F.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧))) := by
    simp only [upApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  rw [hdiff]
  refine Ideal.sum_mem (I ^ e) fun m hm ↦ ?_
  have hmN : upCutoff p d e ≤ m := le_trans hN (Finset.mem_Ico.mp hm).1
  obtain ⟨z, hz⟩ := dvd_coeff_psiSeries_of_ge_upCutoff p hmN
  rw [hz, map_mul, map_pow, map_natCast, ← mul_assoc]
  exact Ideal.mul_mem_right _ (I ^ e) (Ideal.mul_mem_left (I ^ e) _ (Ideal.pow_mem_pow hpI e))

private theorem upApproxLin_compat {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} (hpI : (p : W) ∈ I) (d : ℕ) {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) :
    Submodule.factorPow I W hle ∘ₗ
        ((I ^ e₂ • (⊤ : Submodule W W)).mkQ ∘ₗ upApproxLin p d (upCutoff p d e₂) W) =
      (I ^ e₁ • (⊤ : Submodule W W)).mkQ ∘ₗ upApproxLin p d (upCutoff p d e₁) W := by
  ext F
  change Submodule.Quotient.mk (upApproxLin p d (upCutoff p d e₂) W F) =
    (Submodule.Quotient.mk (upApproxLin p d (upCutoff p d e₁) W F) :
      W ⧸ (I ^ e₁ • (⊤ : Submodule W W)))
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top]
  exact upApproxLin_sub_mem_pow p hpI d e₁ (upCutoff p d e₁) (upCutoff p d e₂) le_rfl
    (upCutoff_mono p d hle) F

private def serreTateUpCoeff (W : Type*) [CommRing W] [Algebra ℤ_[p] W]
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) (d : ℕ) : W⟦X⟧ →ₗ[W] W :=
  IsAdicComplete.lift I
    (fun e ↦ (I ^ e • (⊤ : Submodule W W)).mkQ ∘ₗ upApproxLin p d (upCutoff p d e) W)
    fun {_ _} hle ↦ upApproxLin_compat p hpI d hle

/-- **The Serre–Tate / Katz `U_p` operator** on `W⟦X⟧` for any `I`-adically complete
`ℤ_[p]`-algebra `(W, I)` with `(p : W) ∈ I`. Lifts `TauCeti.psiSeries p` canonically from
`ℤ_[p]⟦X⟧` by `I`-adic approximation on polynomial truncations. -/
def serreTateUp {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) : W⟦X⟧ →ₗ[W] W⟦X⟧ where
  toFun F := PowerSeries.mk fun d ↦ serreTateUpCoeff p W I hpI d F
  map_add' F G := by
    ext d
    simp only [coeff_mk, map_add]
  map_smul' w F := by
    ext d
    simp only [coeff_mk, map_smul, RingHom.id_apply]

variable {p}

private theorem coeff_serreTateUp_sub_upApproxLin_mem_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) (d e N : ℕ)
    (hN : upCutoff p d e ≤ N) :
    coeff d (serreTateUp p I hpI F) - upApproxLin p d N W F ∈ I ^ e := by
  have hcoeff : coeff d (serreTateUp p I hpI F) = serreTateUpCoeff p W I hpI d F := by
    simp [serreTateUp]
  have hmk :
      (Submodule.Quotient.mk (coeff d (serreTateUp p I hpI F)) :
          W ⧸ (I ^ e • (⊤ : Submodule W W))) =
        Submodule.Quotient.mk (upApproxLin p d (upCutoff p d e) W F) := by
    rw [hcoeff]
    exact IsAdicComplete.mk_lift (I := I)
      (fun {_ _} hle ↦ upApproxLin_compat p hpI d hle) e F
  rw [Submodule.Quotient.eq (p := (I ^ e • (⊤ : Submodule W W)))] at hmk
  rw [smul_eq_mul, Ideal.mul_top] at hmk
  have hmem2 := upApproxLin_sub_mem_pow p hpI d e (upCutoff p d e) N le_rfl hN F
  simpa [sub_sub_sub_cancel_right] using (I ^ e).sub_mem hmk hmem2

/-- Coefficientwise `I ^ e`-adic congruence for `PaperLib.SerreTate.serreTateUp`:
there exists `N` such that for all `(W, I)` and `F : W⟦X⟧`, `coeff d (serreTateUp p I hpI F)`
agrees modulo `I ^ e` with the finite partial sum over `Finset.range M` for every `M ≥ N`. -/
theorem serreTateUp_smodEq_eventually (d e : ℕ) :
    ∃ N : ℕ, ∀ {W : Type*} [CommRing W] [Algebra ℤ_[p] W] {I : Ideal W} [IsAdicComplete I W]
      (hpI : (p : W) ∈ I) (F : W⟦X⟧) (M : ℕ), N ≤ M →
      coeff d (serreTateUp p I hpI F) ≡
        ∑ m ∈ Finset.range M,
          F.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))
        [SMOD (I ^ e • (⊤ : Submodule W W))] := by
  refine ⟨upCutoff p d e, fun hpI F M hM ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact coeff_serreTateUp_sub_upApproxLin_mem_pow hpI F d e M hM

private theorem coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero {W : Type*} [CommRing W]
    [Algebra ℤ_[p] W] {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I)
    {F : W⟦X⟧} {d e : ℕ} (hF : ∀ m < upCutoff p d e, coeff m F = 0) :
    coeff d (serreTateUp p I hpI F) ∈ I ^ e := by
  have hsum : upApproxLin p d (upCutoff p d e) W F = 0 := by
    simp only [upApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hF m (Finset.mem_range.mp hm), zero_mul]
  have hmem := coeff_serreTateUp_sub_upApproxLin_mem_pow hpI F d e (upCutoff p d e) le_rfl
  rwa [hsum, sub_zero] at hmem

private theorem eq_of_sub_mem_pow_forall {W : Type*} [CommRing W] (I : Ideal W) [IsHausdorff I W]
    {x y : W} (h : ∀ e : ℕ, x - y ∈ I ^ e) : x = y := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun e ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact h e

/-- Action of `PaperLib.SerreTate.serreTateUp` on monomials `X ^ m`: agrees with the base-changed
`TauCeti.psiSeries p (X ^ m)`. -/
@[simp, grind =]
theorem serreTateUp_X_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (m : ℕ) :
    serreTateUp p I hpI (X ^ m) =
      PowerSeries.map (algebraMap ℤ_[p] W) (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)) := by
  ext d
  refine eq_of_sub_mem_pow_forall I fun e ↦ ?_
  have hN : upCutoff p d e ≤ max (m + 1) (upCutoff p d e) := le_max_right _ _
  have hm : m ∈ Finset.range (max (m + 1) (upCutoff p d e)) :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _))
  have hsum :
      upApproxLin p d (max (m + 1) (upCutoff p d e)) W (X ^ m) =
        algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧))) := by
    simp only [upApproxLin, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm]
    · intro hnot
      exact absurd hm hnot
  have hmem := coeff_serreTateUp_sub_upApproxLin_mem_pow hpI (X ^ m) d e
    (max (m + 1) (upCutoff p d e)) hN
  simpa [hsum, coeff_map] using hmem

private theorem trunc_toPowerSeries_eq_sum (K : ℕ) {S : Type*} [CommRing S] (G : S⟦X⟧) :
    (PowerSeries.trunc K G : S⟦X⟧) = ∑ m ∈ Finset.range K, C (G.coeff m) * (X : S⟦X⟧) ^ m := by
  ext n
  rw [map_sum, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  simp only [coeff_C_mul_X_pow]
  simp [Finset.sum_ite_eq]

/-- **Compatibility with `TauCeti.psiSeries`**: for every `G : ℤ_[p]⟦X⟧`, lifting `G` to
`W⟦X⟧` and applying `PaperLib.SerreTate.serreTateUp` equals lifting `TauCeti.psiSeries p G` from
`ℤ_[p]⟦X⟧`. -/
theorem serreTateUp_map_padicInt {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (G : ℤ_[p]⟦X⟧) :
    serreTateUp p I hpI (PowerSeries.map (algebraMap ℤ_[p] W) G) =
      PowerSeries.map (algebraMap ℤ_[p] W) (TauCeti.psiSeries p G) := by
  ext d
  refine eq_of_sub_mem_pow_forall I fun e ↦ ?_
  have ht : Filter.Tendsto
      (fun K : ℕ ↦ coeff d (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)) -
        coeff d (TauCeti.psiSeries p G))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous fun H : ℤ_[p]⟦X⟧ ↦ coeff d (TauCeti.psiSeries p H) :=
      (PowerSeries.WithPiTopology.continuous_coeff ℤ_[p] d).comp TauCeti.continuous_psiSeries
    have ht1 : Filter.Tendsto
        (fun K : ℕ ↦ coeff d (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)))
        Filter.atTop (nhds (coeff d (TauCeti.psiSeries p G))) :=
      (hcont.tendsto G).comp (PowerSeries.WithPiTopology.tendsto_trunc_atTop ℤ_[p] G)
    simpa [Function.comp_def, sub_self] using ht1.sub_const (coeff d (TauCeti.psiSeries p G))
  have hmem0 : {z : ℤ_[p] | (p : ℤ_[p]) ^ e ∣ z} ∈ nhds (0 : ℤ_[p]) := by
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-e : ℤ), zpow_pos (Nat.cast_pos.mpr hp.out.pos) _,
      fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow z e).mp hz.le)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (ht.eventually hmem0)
  let K : ℕ := max K₁ (upCutoff p d e)
  have hKdiv : (p : ℤ_[p]) ^ e ∣
      coeff d (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)) -
        coeff d (TauCeti.psiSeries p G) := hK₁ K (le_max_left _ _)
  have htrunc :
      serreTateUp p I hpI
          (PowerSeries.map (algebraMap ℤ_[p] W) (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)) =
        PowerSeries.map (algebraMap ℤ_[p] W)
          (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)) := by
    rw [trunc_toPowerSeries_eq_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul (PowerSeries.map (algebraMap ℤ_[p] W)),
      map_pow (PowerSeries.map (algebraMap ℤ_[p] W)), PowerSeries.map_C, PowerSeries.map_X,
      ← PowerSeries.smul_eq_C_mul, map_smul, serreTateUp_X_pow hpI]
    have hsmul :
        PowerSeries.map (algebraMap ℤ_[p] W)
            ((TauCeti.psiSeries p) (C (G.coeff m) * (X : ℤ_[p]⟦X⟧) ^ m)) =
          algebraMap ℤ_[p] W (G.coeff m) •
            PowerSeries.map (algebraMap ℤ_[p] W) ((TauCeti.psiSeries p) (X ^ m)) := by
      rw [← PowerSeries.smul_eq_C_mul, map_smul]
      ext n
      simp [coeff_map, Algebra.smul_def]
    exact hsmul.symm
  have htail : ∀ m < upCutoff p d e,
      coeff m (PowerSeries.map (algebraMap ℤ_[p] W)
        (G - (PowerSeries.trunc K G : ℤ_[p]⟦X⟧))) = 0 := by
    intro m hm
    have hmK : m < K := lt_of_lt_of_le hm (le_max_right _ _)
    rw [coeff_map, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hmK]
  have hmemA :
      coeff d (serreTateUp p I hpI
        (PowerSeries.map (algebraMap ℤ_[p] W)
          (G - (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)))) ∈ I ^ e :=
    coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI htail
  have hmemB :
      coeff d (PowerSeries.map (algebraMap ℤ_[p] W)
          (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧))) -
        coeff d (PowerSeries.map (algebraMap ℤ_[p] W) (TauCeti.psiSeries p G)) ∈ I ^ e := by
    rw [coeff_map, coeff_map, ← map_sub]
    obtain ⟨z, hz⟩ := hKdiv
    rw [hz, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ (I ^ e) (Ideal.pow_mem_pow hpI e)
  have hsplit :
      G = (G - (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)) + (PowerSeries.trunc K G : ℤ_[p]⟦X⟧) := by
    ring
  have hLHS :
      coeff d (serreTateUp p I hpI (PowerSeries.map (algebraMap ℤ_[p] W) G)) =
        coeff d (serreTateUp p I hpI
          (PowerSeries.map (algebraMap ℤ_[p] W) (G - (PowerSeries.trunc K G : ℤ_[p]⟦X⟧)))) +
          coeff d (PowerSeries.map (algebraMap ℤ_[p] W)
            (TauCeti.psiSeries p (PowerSeries.trunc K G : ℤ_[p]⟦X⟧))) := by
    conv_lhs =>
      rw [hsplit, map_add (PowerSeries.map _), map_add (serreTateUp _ _ _),
        map_add (coeff d), htrunc]
  rw [hLHS, add_sub_assoc]
  exact (I ^ e).add_mem hmemA hmemB

/-- Over `ℤ_[p]` with its maximal ideal, `PaperLib.SerreTate.serreTateUp` coincides identically with
`TauCeti.psiSeries p`. -/
@[simp, grind =]
theorem serreTateUp_padicInt :
    serreTateUp p (IsLocalRing.maximalIdeal ℤ_[p])
      ((PadicInt.maximalIdeal_eq_span_p (p := p)) ▸ Ideal.mem_span_singleton_self _) =
      TauCeti.psiSeries p := by
  refine LinearMap.ext fun G ↦ PowerSeries.ext fun d ↦ ?_
  have h := congrArg (coeff d)
    (serreTateUp_map_padicInt (p := p) (W := ℤ_[p]) (I := IsLocalRing.maximalIdeal ℤ_[p])
      ((PadicInt.maximalIdeal_eq_span_p (p := p)) ▸ Ideal.mem_span_singleton_self _) G)
  simpa [PowerSeries.map_id] using h

/-- `PaperLib.SerreTate.serreTateUp` fixes `1`. -/
@[simp, grind =]
theorem serreTateUp_one {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) :
    serreTateUp p I hpI (1 : W⟦X⟧) = 1 := by
  have h := serreTateUp_map_padicInt hpI (1 : ℤ_[p]⟦X⟧)
  simpa [TauCeti.psiSeries_one] using h

/-- `PaperLib.SerreTate.serreTateUp` annihilates `serreTateQ W = 1 + t`. -/
@[simp, grind =]
theorem serreTateUp_serreTateQ {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) :
    serreTateUp p I hpI (serreTateQ W) = 0 := by
  have h := serreTateUp_map_padicInt hpI (1 + X : ℤ_[p]⟦X⟧)
  have hq : PowerSeries.map (algebraMap ℤ_[p] W) (1 + X : ℤ_[p]⟦X⟧) = serreTateQ W := by
    rw [map_add, map_one, PowerSeries.map_X, serreTateQ_def]
  rw [hq, TauCeti.psiSeries_one_add_X, map_zero] at h
  exact h

/-- Action of `PaperLib.SerreTate.serreTateUp` on powers `q ^ n`: equals `q ^ (n / p)` when `p ∣ n`,
and `0` otherwise. -/
@[simp, grind =]
theorem serreTateUp_serreTateQ_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (n : ℕ) :
    serreTateUp p I hpI (serreTateQ W ^ n) = if p ∣ n then serreTateQ W ^ (n / p) else 0 := by
  have h := serreTateUp_map_padicInt hpI ((1 + X : ℤ_[p]⟦X⟧) ^ n)
  have hq (m : ℕ) :
      PowerSeries.map (algebraMap ℤ_[p] W) ((1 + X : ℤ_[p]⟦X⟧) ^ m) = serreTateQ W ^ m := by
    rw [map_pow, map_add, map_one, PowerSeries.map_X, serreTateQ_def]
  rw [hq n, TauCeti.psiSeries_one_add_X_pow] at h
  split_ifs at h ⊢ with hdvd
  · rwa [hq (n / p)] at h
  · rwa [map_zero] at h

/-- **Left-inverse identity `U_p (V_p F) = F`** for every `F : W⟦X⟧`. -/
@[simp, grind =]
theorem serreTateUp_serreTateVp {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    serreTateUp p I hpI (serreTateVp W p F) = F := by
  ext d
  refine eq_of_sub_mem_pow_forall I fun e ↦ ?_
  let K : ℕ := max (d + 1) (upCutoff p d e)
  have htrunc :
      serreTateUp p I hpI (serreTateVp W p (PowerSeries.trunc K F : W⟦X⟧)) =
        (PowerSeries.trunc K F : W⟦X⟧) := by
    rw [trunc_toPowerSeries_eq_sum]
    simp only [map_sum, ← PowerSeries.smul_eq_C_mul, map_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hm : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ m : ℤ_[p]⟦X⟧) = (X ^ m : W⟦X⟧) := by
      rw [map_pow, PowerSeries.map_X]
    rw [← hm, ← map_serreTateVp, serreTateUp_map_padicInt hpI, serreTateVp_apply,
      TauCeti.psiSeries_phi, hm]
  have htail : ∀ m < upCutoff p d e,
      coeff m (serreTateVp W p (F - (PowerSeries.trunc K F : W⟦X⟧))) = 0 := by
    refine fun m hm ↦ coeff_lt_serreTateVp_eq_zero p (fun j hj ↦ ?_) hm
    have hjK : j < K := lt_of_lt_of_le hj (le_max_right _ _)
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hjK]
  have hmem := coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI htail
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have hd_trunc : coeff d (PowerSeries.trunc K F : W⟦X⟧) = coeff d F := by
    have hdK : d < K := lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_left _ _)
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hdK]
  have hLHS :
      coeff d (serreTateUp p I hpI (serreTateVp W p F)) =
        coeff d (serreTateUp p I hpI (serreTateVp W p (F - (PowerSeries.trunc K F : W⟦X⟧)))) +
          coeff d F := by
    conv_lhs =>
      rw [hsplit, map_add (serreTateVp W p), map_add (serreTateUp _ _ _),
        map_add (coeff d), htrunc, hd_trunc]
  rwa [hLHS, add_sub_cancel_right]

private theorem map_binomialSeries_padicInt {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    (x : ℤ_[p]) :
    PowerSeries.map (algebraMap ℤ_[p] W) (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries W x := by
  ext n
  rw [coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
    Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
  simp

/-- Action of `PaperLib.SerreTate.serreTateUp` on binomial eigenfunctions at `p * x`:
`U_p ((1 + t) ^ (p * x)) = (1 + t) ^ x`. -/
@[simp, grind =]
theorem serreTateUp_binomialSeries_mul {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (x : ℤ_[p]) :
    serreTateUp p I hpI (PowerSeries.binomialSeries W ((p : ℤ_[p]) * x)) =
      PowerSeries.binomialSeries W x := by
  have h := serreTateUp_map_padicInt hpI (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) * x))
  rw [map_binomialSeries_padicInt, TauCeti.psiSeries_binomialSeries_mul,
    map_binomialSeries_padicInt] at h
  exact h

/-- `PaperLib.SerreTate.serreTateUp` annihilates binomial eigenfunctions `(1 + t) ^ x` whenever `¬ p
∣ x`. -/
theorem serreTateUp_binomialSeries_of_not_dvd {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) {x : ℤ_[p]}
    (hx : ¬ (p : ℤ_[p]) ∣ x) :
    serreTateUp p I hpI (PowerSeries.binomialSeries W x) = 0 := by
  have h := serreTateUp_map_padicInt hpI (PowerSeries.binomialSeries ℤ_[p] x)
  rw [map_binomialSeries_padicInt, TauCeti.psiSeries_binomialSeries_of_not_dvd hx, map_zero] at h
  exact h

/-- **Differential intertwining for `U_p`**:
`U_p (ϑ F) = p • ϑ (U_p F)` over every `I`-adically complete `ℤ_[p]`-algebra `(W, I)` with
`(p : W) ∈ I`. -/
@[simp, grind =]
theorem serreTateUp_torusTheta {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    serreTateUp p I hpI (torusTheta W F) = (p : W) • torusTheta W (serreTateUp p I hpI F) := by
  ext d
  refine eq_of_sub_mem_pow_forall I fun e ↦ ?_
  let K : ℕ := max (upCutoff p d e) (upCutoff p (d + 1) e) + 1
  have htrunc :
      serreTateUp p I hpI (torusTheta W (PowerSeries.trunc K F : W⟦X⟧)) =
        (p : W) • torusTheta W (serreTateUp p I hpI (PowerSeries.trunc K F : W⟦X⟧)) := by
    rw [trunc_toPowerSeries_eq_sum]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← PowerSeries.smul_eq_C_mul, Derivation.map_smul, map_smul, map_smul,
      Derivation.map_smul]
    have hm : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ m : ℤ_[p]⟦X⟧) = (X ^ m : W⟦X⟧) := by
      rw [map_pow, PowerSeries.map_X]
    have hX :
        serreTateUp p I hpI (torusTheta W (X ^ m : W⟦X⟧)) =
          (p : W) • torusTheta W (serreTateUp p I hpI (X ^ m : W⟦X⟧)) := by
      rw [← hm, ← map_torusTheta, serreTateUp_map_padicInt hpI, psiSeries_torusTheta]
      have hsmul :
          PowerSeries.map (algebraMap ℤ_[p] W)
              ((p : ℤ_[p]) • torusTheta ℤ_[p] (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧))) =
            (p : W) • PowerSeries.map (algebraMap ℤ_[p] W)
              (torusTheta ℤ_[p] (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧))) := by
        ext n
        simp [coeff_map]
      rw [hsmul, map_torusTheta, serreTateUp_map_padicInt hpI]
    rw [hX, smul_comm]
  have htail_F : ∀ m < K,
      coeff m (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hm]
  have htail_theta : ∀ m < upCutoff p d e,
      coeff m (torusTheta W (F - (PowerSeries.trunc K F : W⟦X⟧))) = 0 := by
    intro m hm
    rw [coeff_torusTheta, htail_F (m + 1) (by omega), htail_F m (by omega), mul_zero, mul_zero,
      add_zero]
  have hmemA :
      coeff d (serreTateUp p I hpI (torusTheta W (F - (PowerSeries.trunc K F : W⟦X⟧)))) ∈ I ^ e :=
    coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI htail_theta
  have hmemB1 :
      coeff (d + 1) (serreTateUp p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ e :=
    coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI fun m hm ↦ htail_F m (by omega)
  have hmemB0 :
      coeff d (serreTateUp p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ e :=
    coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI fun m hm ↦ htail_F m (by omega)
  have hmemB :
      coeff d ((p : W) • torusTheta W (serreTateUp p I hpI
        (F - (PowerSeries.trunc K F : W⟦X⟧)))) ∈ I ^ e := by
    rw [coeff_smul, smul_eq_mul, coeff_torusTheta]
    exact Ideal.mul_mem_left (I ^ e) _
      ((I ^ e).add_mem (Ideal.mul_mem_left (I ^ e) _ hmemB1)
        (Ideal.mul_mem_left (I ^ e) _ hmemB0))
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have hLHS :
      serreTateUp p I hpI (torusTheta W F) =
        serreTateUp p I hpI (torusTheta W (F - (PowerSeries.trunc K F : W⟦X⟧))) +
          serreTateUp p I hpI (torusTheta W (PowerSeries.trunc K F : W⟦X⟧)) := by
    conv_lhs => rw [hsplit, Derivation.map_add, map_add]
  have hRHS :
      (p : W) • torusTheta W (serreTateUp p I hpI F) =
        (p : W) • torusTheta W (serreTateUp p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) +
          (p : W) • torusTheta W (serreTateUp p I hpI (PowerSeries.trunc K F : W⟦X⟧)) := by
    conv_lhs => rw [hsplit, map_add, Derivation.map_add, smul_add]
  rw [hLHS, hRHS, map_add, map_add, htrunc]
  have hcancel :
      coeff d (serreTateUp p I hpI (torusTheta W (F - (PowerSeries.trunc K F : W⟦X⟧)))) +
          coeff d ((p : W) • torusTheta W (serreTateUp p I hpI (PowerSeries.trunc K F : W⟦X⟧))) -
        (coeff d ((p : W) • torusTheta W (serreTateUp p I hpI
            (F - (PowerSeries.trunc K F : W⟦X⟧)))) +
          coeff d ((p : W) • torusTheta W (serreTateUp p I hpI
            (PowerSeries.trunc K F : W⟦X⟧)))) =
      coeff d (serreTateUp p I hpI (torusTheta W (F - (PowerSeries.trunc K F : W⟦X⟧)))) -
        coeff d ((p : W) • torusTheta W (serreTateUp p I hpI
          (F - (PowerSeries.trunc K F : W⟦X⟧)))) := by
    ring
  rw [hcancel]
  exact (I ^ e).sub_mem hmemA hmemB

private theorem ideal_pow_mem_of_le_comap {W₁ W₂ : Type*} [CommRing W₁] [CommRing W₂]
    {I₁ : Ideal W₁} {I₂ : Ideal W₂} {f : W₁ →+* W₂} (hf : I₁ ≤ I₂.comap f) :
    ∀ (e : ℕ) {x : W₁}, x ∈ I₁ ^ e → f x ∈ I₂ ^ e
  | 0, x, _ => by
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | e + 1, x, hx => by
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_comap.mp (hf ha)) (ideal_pow_mem_of_le_comap hf e hb)
    · intro u v hu hv
      rw [map_add]
      exact Ideal.add_mem _ hu hv

/-- **Functoriality of `PaperLib.SerreTate.serreTateUp`**: any continuous (`I₁ ≤ I₂.comap f`) ring
homomorphism `f : W₁ →+* W₂` between `Iᵢ`-adically complete `ℤ_[p]`-algebras with `(p : Wᵢ) ∈ Iᵢ`
automatically commutes with `PaperLib.SerreTate.serreTateUp`. -/
theorem map_serreTateUp {W₁ W₂ : Type*} [CommRing W₁] [Algebra ℤ_[p] W₁] [CommRing W₂]
    [Algebra ℤ_[p] W₂] {I₁ : Ideal W₁} {I₂ : Ideal W₂} [IsAdicComplete I₁ W₁]
    [IsAdicComplete I₂ W₂] (hpI₁ : (p : W₁) ∈ I₁) (hpI₂ : (p : W₂) ∈ I₂)
    (f : W₁ →+* W₂) (hf : I₁ ≤ I₂.comap f) (F : W₁⟦X⟧) :
    PowerSeries.map f (serreTateUp p I₁ hpI₁ F) =
      serreTateUp p I₂ hpI₂ (PowerSeries.map f F) := by
  have hfZp : f.comp (algebraMap ℤ_[p] W₁) = algebraMap ℤ_[p] W₂ :=
    eq_of_ringHom_padicInt p hpI₂ (f.comp (algebraMap ℤ_[p] W₁)) (algebraMap ℤ_[p] W₂)
  ext d
  refine eq_of_sub_mem_pow_forall I₂ fun e ↦ ?_
  let K : ℕ := upCutoff p d e
  have htrunc :
      PowerSeries.map f (serreTateUp p I₁ hpI₁ (PowerSeries.trunc K F : W₁⟦X⟧)) =
        serreTateUp p I₂ hpI₂ (PowerSeries.map f (PowerSeries.trunc K F : W₁⟦X⟧)) := by
    rw [trunc_toPowerSeries_eq_sum]
    simp only [map_sum, ← PowerSeries.smul_eq_C_mul, map_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsmul1 :
        PowerSeries.map f (F.coeff m • serreTateUp p I₁ hpI₁ (X ^ m)) =
          f (F.coeff m) • PowerSeries.map f (serreTateUp p I₁ hpI₁ (X ^ m)) := by
      ext n
      simp
    have hsmul2 :
        PowerSeries.map f (F.coeff m • (X : W₁⟦X⟧) ^ m) =
          f (F.coeff m) • (X : W₂⟦X⟧) ^ m := by
      ext n
      simp only [coeff_map, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    rw [hsmul1, hsmul2, map_smul]
    congr 1
    rw [serreTateUp_X_pow hpI₁, serreTateUp_X_pow hpI₂]
    ext n
    rw [coeff_map, coeff_map, coeff_map, ← RingHom.comp_apply, hfZp]
  have htail₁ : ∀ m < upCutoff p d e, coeff m (F - (PowerSeries.trunc K F : W₁⟦X⟧)) = 0 := by
    intro m hm
    have hmK : m < K := hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hmK]
  have hmemA :
      coeff d (PowerSeries.map f (serreTateUp p I₁ hpI₁
        (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) ∈ I₂ ^ e := by
    rw [coeff_map]
    exact ideal_pow_mem_of_le_comap hf e
      (coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI₁ htail₁)
  have htail₂ : ∀ m < upCutoff p d e,
      coeff m (PowerSeries.map f (F - (PowerSeries.trunc K F : W₁⟦X⟧))) = 0 := by
    intro m hm
    rw [coeff_map, htail₁ m hm, map_zero]
  have hmemB :
      coeff d (serreTateUp p I₂ hpI₂
        (PowerSeries.map f (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) ∈ I₂ ^ e :=
    coeff_serreTateUp_mem_pow_of_coeff_lt_eq_zero hpI₂ htail₂
  have hsplit : F = (F - (PowerSeries.trunc K F : W₁⟦X⟧)) + (PowerSeries.trunc K F : W₁⟦X⟧) := by
    ring
  have hLHS :
      PowerSeries.map f (serreTateUp p I₁ hpI₁ F) =
        PowerSeries.map f (serreTateUp p I₁ hpI₁ (F - (PowerSeries.trunc K F : W₁⟦X⟧))) +
          PowerSeries.map f (serreTateUp p I₁ hpI₁ (PowerSeries.trunc K F : W₁⟦X⟧)) := by
    conv_lhs => rw [hsplit, map_add, map_add]
  have hRHS :
      serreTateUp p I₂ hpI₂ (PowerSeries.map f F) =
        serreTateUp p I₂ hpI₂ (PowerSeries.map f (F - (PowerSeries.trunc K F : W₁⟦X⟧))) +
          serreTateUp p I₂ hpI₂ (PowerSeries.map f (PowerSeries.trunc K F : W₁⟦X⟧)) := by
    conv_lhs => rw [hsplit, map_add, map_add]
  rw [hLHS, hRHS, map_add, map_add, htrunc]
  have hcancel :
      coeff d (PowerSeries.map f (serreTateUp p I₁ hpI₁ (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) +
          coeff d (serreTateUp p I₂ hpI₂ (PowerSeries.map f (PowerSeries.trunc K F : W₁⟦X⟧))) -
        (coeff d (serreTateUp p I₂ hpI₂ (PowerSeries.map f (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) +
          coeff d (serreTateUp p I₂ hpI₂ (PowerSeries.map f (PowerSeries.trunc K F : W₁⟦X⟧)))) =
      coeff d (PowerSeries.map f (serreTateUp p I₁ hpI₁ (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) -
        coeff d (serreTateUp p I₂ hpI₂
          (PowerSeries.map f (F - (PowerSeries.trunc K F : W₁⟦X⟧)))) := by
    ring
  rw [hcancel]
  exact (I₂ ^ e).sub_mem hmemA hmemB

end SerreTateUpLift

section PDepletion

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Katz's `p`-depletion operator `F^[p] := (1 - V_p ∘ U_p)(F)`** on `W⟦X⟧`, projecting
idempotently onto `ker U_p` along `im V_p`. -/
def pDeplete {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) : W⟦X⟧ →ₗ[W] W⟦X⟧ :=
  LinearMap.id - (serreTateVp W p).toLinearMap ∘ₗ serreTateUp p I hpI

variable {p}

/-- Explicit formula
`PaperLib.SerreTate.pDeplete p I hpI F = F - serreTateVp W p (serreTateUp p I hpI F)`. -/
theorem pDeplete_apply {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    pDeplete p I hpI F = F - serreTateVp W p (serreTateUp p I hpI F) := by
  rfl

/-- `U_p` annihilates every `p`-depleted series: `U_p (pDeplete F) = 0`. -/
@[simp, grind =]
theorem serreTateUp_pDeplete {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    serreTateUp p I hpI (pDeplete p I hpI F) = 0 := by
  rw [pDeplete_apply, map_sub, serreTateUp_serreTateVp, sub_self]

/-- `p`-depletion annihilates the image of Frobenius substitution `V_p`:
`pDeplete (V_p F) = 0`. -/
@[simp, grind =]
theorem pDeplete_serreTateVp {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    pDeplete p I hpI (serreTateVp W p F) = 0 := by
  rw [pDeplete_apply, serreTateUp_serreTateVp, sub_self]

/-- Idempotence of `PaperLib.SerreTate.pDeplete`: `(F^[p])^[p] = F^[p]`. -/
@[simp, grind =]
theorem pDeplete_idem {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    pDeplete p I hpI (pDeplete p I hpI F) = pDeplete p I hpI F := by
  rw [pDeplete_apply (F := pDeplete p I hpI F), serreTateUp_pDeplete, map_zero, sub_zero]

/-- `F` is fixed by `PaperLib.SerreTate.pDeplete` if and only if `U_p F = 0`. -/
theorem pDeplete_eq_self_iff_serreTateUp_eq_zero {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    pDeplete p I hpI F = F ↔ serreTateUp p I hpI F = 0 := by
  constructor
  · intro h
    rw [← h, serreTateUp_pDeplete]
  · intro h
    rw [pDeplete_apply, h, map_zero, sub_zero]

/-- `pDeplete F = 0` if and only if `F` lies in the image of `V_p`. -/
theorem pDeplete_eq_zero_iff_exists_serreTateVp {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    pDeplete p I hpI F = 0 ↔ ∃ G : W⟦X⟧, serreTateVp W p G = F := by
  constructor
  · intro h
    refine ⟨serreTateUp p I hpI F, ?_⟩
    rw [pDeplete_apply, sub_eq_zero] at h
    exact h.symm
  · rintro ⟨G, rfl⟩
    exact pDeplete_serreTateVp hpI G

/-- Action of `p`-depletion on `q ^ n`: `0` when `p ∣ n`, and `q ^ n` otherwise. -/
@[simp, grind =]
theorem pDeplete_serreTateQ_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (n : ℕ) :
    pDeplete p I hpI (serreTateQ W ^ n) = if p ∣ n then 0 else serreTateQ W ^ n := by
  rw [pDeplete_apply, serreTateUp_serreTateQ_pow]
  split_ifs with hdvd
  · rw [serreTateVp_serreTateQ_pow, Nat.mul_div_cancel' hdvd, sub_self]
  · rw [map_zero, sub_zero]

/-- `p`-depletion annihilates `(1 + t) ^ (p * x)`. -/
@[simp, grind =]
theorem pDeplete_binomialSeries_mul {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (x : ℤ_[p]) :
    pDeplete p I hpI (PowerSeries.binomialSeries W ((p : ℤ_[p]) * x)) = 0 := by
  rw [pDeplete_apply, serreTateUp_binomialSeries_mul, serreTateVp_binomialSeries, sub_self]

/-- `p`-depletion fixes `(1 + t) ^ x` whenever `¬ p ∣ x`. -/
theorem pDeplete_binomialSeries_of_not_dvd {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) {x : ℤ_[p]}
    (hx : ¬ (p : ℤ_[p]) ∣ x) :
    pDeplete p I hpI (PowerSeries.binomialSeries W x) = PowerSeries.binomialSeries W x := by
  rw [pDeplete_apply, serreTateUp_binomialSeries_of_not_dvd hpI hx, map_zero, sub_zero]

/-- **Commutation of `ϑ` with `p`-depletion**:
`ϑ (pDeplete F) = pDeplete (ϑ F)` identically over any `I`-adically complete `ℤ_[p]`-algebra
`(W, I)` with `(p : W) ∈ I`. -/
@[simp, grind =]
theorem torusTheta_pDeplete {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) :
    torusTheta W (pDeplete p I hpI F) = pDeplete p I hpI (torusTheta W F) := by
  rw [pDeplete_apply, pDeplete_apply, Derivation.map_sub, torusTheta_serreTateVp,
    serreTateUp_torusTheta, map_smul]

/-- **Iterated commutation of `ϑ^[k]` with `p`-depletion**:
`ϑ^[k] (pDeplete F) = pDeplete (ϑ^[k] F)` for every `k : ℕ`. -/
@[simp, grind =]
theorem iterate_torusTheta_pDeplete {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (k : ℕ) (F : W⟦X⟧) :
    (torusTheta W)^[k] (pDeplete p I hpI F) = pDeplete p I hpI ((torusTheta W)^[k] F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, torusTheta_pDeplete]

/-- Base change commutes with `PaperLib.SerreTate.pDeplete`. -/
theorem map_pDeplete {W₁ W₂ : Type*} [CommRing W₁] [Algebra ℤ_[p] W₁] [CommRing W₂]
    [Algebra ℤ_[p] W₂] {I₁ : Ideal W₁} {I₂ : Ideal W₂} [IsAdicComplete I₁ W₁]
    [IsAdicComplete I₂ W₂] (hpI₁ : (p : W₁) ∈ I₁) (hpI₂ : (p : W₂) ∈ I₂)
    (f : W₁ →+* W₂) (hf : I₁ ≤ I₂.comap f) (F : W₁⟦X⟧) :
    PowerSeries.map f (pDeplete p I₁ hpI₁ F) =
      pDeplete p I₂ hpI₂ (PowerSeries.map f F) := by
  rw [pDeplete_apply, pDeplete_apply, map_sub, map_serreTateVp, map_serreTateUp hpI₁ hpI₂ f hf]

end PDepletion

section WittSpecialization

/-- Specialization of `PaperLib.SerreTate.serreTateUp` to Witt vectors `WittVector p k` over any
perfect ring `k` of characteristic `p`. -/
def serreTateUpWitt (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] :
    (WittVector p k)⟦X⟧ →ₗ[WittVector p k] (WittVector p k)⟦X⟧ :=
  serreTateUp p (Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl)

/-- Defining formula for `PaperLib.SerreTate.serreTateUpWitt`. -/
theorem serreTateUpWitt_def (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] :
    serreTateUpWitt p k =
      serreTateUp p (Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl) := by
  rfl

/-- Specialization of `PaperLib.SerreTate.pDeplete` to Witt vectors `WittVector p k` over any
perfect ring `k` of characteristic `p`. -/
def pDepleteWitt (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] :
    (WittVector p k)⟦X⟧ →ₗ[WittVector p k] (WittVector p k)⟦X⟧ :=
  pDeplete p (Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl)

/-- Defining formula for `PaperLib.SerreTate.pDepleteWitt`. -/
theorem pDepleteWitt_def (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] :
    pDepleteWitt p k = pDeplete p (Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl) := by
  rfl

/-- `PaperLib.SerreTate.pDepleteWitt` commutes with every iterate of `PaperLib.SerreTate.torusTheta`
on
`(WittVector p k)⟦X⟧`. -/
@[simp, grind =]
theorem iterate_torusTheta_pDepleteWitt (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] (n : ℕ) (F : (WittVector p k)⟦X⟧) :
    (torusTheta (WittVector p k))^[n] (pDepleteWitt p k F) =
      pDepleteWitt p k ((torusTheta (WittVector p k))^[n] F) :=
  iterate_torusTheta_pDeplete (p := p) (W := WittVector p k)
    (I := Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl) n F

end WittSpecialization

section Witnesses

/-- Non-degenerate concrete verification over `ℤ_[3]` for `F = q + q ^ 3` (`q = 1 + t`):
`pDeplete` kills `q ^ 3`, preserves `q`, and commutes with `torusTheta` to yield `q ≠ 0`. -/
private theorem pDeplete_torusTheta_witness :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hp3 : (3 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
      (PadicInt.maximalIdeal_eq_span_p (p := 3)) ▸ Ideal.mem_span_singleton_self _
    let F : ℤ_[3]⟦X⟧ := serreTateQ ℤ_[3] + serreTateQ ℤ_[3] ^ 3
    let D := pDeplete 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3
    D F = serreTateQ ℤ_[3] ∧
      torusTheta ℤ_[3] (D F) = D (torusTheta ℤ_[3] F) ∧
      D (torusTheta ℤ_[3] F) ≠ 0 := by
  intro _inst hp3 F D
  have hDF : D F = serreTateQ ℤ_[3] := by
    dsimp only [F, D]
    rw [map_add]
    have h1 := pDeplete_serreTateQ_pow
      (p := 3) (W := ℤ_[3]) (I := IsLocalRing.maximalIdeal ℤ_[3]) hp3 1
    have h3 := pDeplete_serreTateQ_pow
      (p := 3) (W := ℤ_[3]) (I := IsLocalRing.maximalIdeal ℤ_[3]) hp3 3
    simp only [pow_one, show ¬ 3 ∣ 1 by decide, show 3 ∣ 3 by decide, ↓reduceIte] at h1 h3
    rw [h1, h3, add_zero]
  refine ⟨hDF, ?_, ?_⟩
  · dsimp only [D]
    exact torusTheta_pDeplete hp3 F
  · dsimp only [D] at hDF ⊢
    rw [← torusTheta_pDeplete hp3 F, hDF, torusTheta_serreTateQ]
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [constantCoeff_serreTateQ, map_zero] at hc
    exact one_ne_zero hc

end Witnesses

end PaperLib.SerreTate
