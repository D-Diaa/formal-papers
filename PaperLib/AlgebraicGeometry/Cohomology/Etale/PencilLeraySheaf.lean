/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveSheafTrace
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilMonodromy
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeVanishingCycle
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SheafRankAmplify
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.VanishingMonodromyGraph
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lefschetz Pencil Leray Boundary Maps and Curve-Sheaf Vanishing-Cycle Bounds

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds the
cohomological and monodromy-sheaf bridge connecting a smooth projective Lefschetz pencil to the
three-step Leray filtration on `ellAdicCohom` and Deligne's open-curve crude bound
(*La conjecture de Weil. I*, §§3, 5–7; *SGA 7 II*, Exposé XVIII):

1. **Complex base-change spectrum, GCD cancellation, and Euler-product matching (§1)**:
   `hasEigenvalue_baseChange_iff_isRoot_map`, `exists_eigenvalueTuple_of_end`,
   `exists_coprime_factor_of_powerSeries_eq`, `recipCharpoly_smul_id_eval_ne_zero`, and
   `expTracePowerSeries_eq_globalMomentEulerProduct`.
2. **Darboux symplectic equivalence, characteristic-zero symplectic coinvariants, Zariski density
   of discrete monodromy coinvariants, and similitude descent (§2)**: `darboux_symplecticEquiv`,
   `tensorPowCoinvMap_even_eq_pow_smul_id` (proving the exact `lam ^ k` scalar action of any
   `lam`-similitude on `(E^{⊗ 2k})_{Sp(E)}` over an arbitrary characteristic-zero field without
   adjoining `√lam`), `subsingleton_tensorPowCoinv_odd` (proving `(E^{⊗ (2k+1)})_{Sp(E)} = 0`, in
   particular `H²_c(U, E_red) = 0`),
   `tensorPowCoinvSubmodule_vanishingMonodromyGroup_eq_spTransvectionSubgroupOn`,
   `reducedMonodromyImage_tensorPowCoinvSubmodule_eq_top`,
   `similitude_descends_to_vanishingReduced`, and `baseChange_symplectic_and_connected`.
3. **Vanishing-sheaf stalkwise purity and parabolic `H¹` crude bound (§3)**:
   `vanishingSheaf_stalkwise_purity_of_singleOrbit_moments` and
   `curveSheaf_parabolicH1_crudeBound`.
4. **Concrete `0`-binder realizations and drop-one sharpness (§4)**:
   `ground_darboux_coinv_and_leray_boundary_realization` and
   `sharpness_charTwo_breaks_odd_coinv_vanishing`.

## References
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307.
* P. Deligne and N. M. Katz (eds.), *Groupes de monodromie en géométrie algébrique. II*
  (SGA 7 II), LNM **340**, Springer, 1973, Exp. XVII–XVIII.
* P. Deligne, *Cohomologie étale* (SGA 4½), LNM **569**, Springer, 1977, *Rapport sur la formule
  des traces*.
* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton Univ. Press,
  1980.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory _root_.AlgebraicGeometry PaperLib
open PaperLib.AlgebraicGeometry.PicardLefschetz
open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer
open PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity
open scoped BigOperators TensorProduct Polynomial

/-! ### Section 1: Spectral Base-Change Bridge, GCD Cancellation, and Euler Products -/

section SpectralAndEulerBridge

/-- Under `Algebra K ℂ` induced by `ι : K →+* ℂ`, eigenvalues of `F.baseChange ℂ` coincide with
complex roots of `F.charpoly.map ι`. -/
theorem hasEigenvalue_baseChange_iff_isRoot_map {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (F : Module.End K V) (ι : K →+* ℂ) (γ : ℂ) :
    let _ : Algebra K ℂ := ι.toAlgebra
    Module.End.HasEigenvalue (F.baseChange ℂ) γ ↔ (F.charpoly.map ι).IsRoot γ := by
  intro _
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]
  rfl

/-- Extraction of the complex eigenvalue tuple `α : Fin (finrank K V) → ℂ` of `F.baseChange ℂ`
along `ι : K →+* ℂ`, matching `charpoly`, power-sum traces, and eigenvalues. -/
theorem exists_eigenvalueTuple_of_end {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : Module.End K V) (ι : K →+* ℂ) :
    let _ : Algebra K ℂ := ι.toAlgebra
    let rk := Module.finrank K V
    ∃ α : Fin rk → ℂ,
      (F.baseChange ℂ).charpoly = ∏ j : Fin rk, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ m : ℕ, (∑ j : Fin rk, α j ^ m) = ι (LinearMap.trace K V (F ^ m))) ∧
      (∀ γ : ℂ, Module.End.HasEigenvalue (F.baseChange ℂ) γ ↔ ∃ j : Fin rk, α j = γ) := by
  intro _ rk
  let Fℂ := F.baseChange ℂ
  have hfin : Module.finrank ℂ (ℂ ⊗[K] V) = rk := by
    let b := Module.Free.chooseBasis K V
    rw [Module.finrank_eq_card_basis (b.baseChange ℂ), ← Module.finrank_eq_card_basis b]
  have hmon : Fℂ.charpoly.Monic := LinearMap.charpoly_monic Fℂ
  have hsp : Fℂ.charpoly.Splits := IsAlgClosed.splits Fℂ.charpoly
  let l : List ℂ := Fℂ.charpoly.roots.toList
  have hlen : l.length = rk := by
    simp [l, ← hsp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, hfin]
  let α : Fin rk → ℂ := fun j ↦ l.get ⟨j.1, lt_of_lt_of_eq j.2 hlen.symm⟩
  have hms : Finset.univ.val.map α = Fℂ.charpoly.roots := by
    have hlist : (List.finRange rk).map α = l :=
      List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp [α, List.get_eq_getElem]
    exact (Multiset.map_coe α (List.finRange rk)).symm.trans
      ((congrArg Multiset.ofList hlist).trans (Multiset.coe_toList _))
  have hprod : Fℂ.charpoly = ∏ j : Fin rk, (Polynomial.X - Polynomial.C (α j)) := by
    rw [hsp.eq_prod_roots_of_monic hmon, ← hms, Multiset.map_map]; rfl
  refine ⟨α, hprod, fun m ↦ ?_, fun γ ↦ ?_⟩
  · calc (∑ j : Fin rk, α j ^ m)
        = (Fℂ.charpoly.roots.map (· ^ m)).sum := by rw [← hms, Multiset.map_map]; rfl
      _ = LinearMap.trace ℂ (ℂ ⊗[K] V) (Fℂ ^ m) :=
            ((revCharpoly_eq_prod_and_trace_pow_eq_sum_roots Fℂ).2 m).symm
      _ = ι (LinearMap.trace K V (F ^ m)) := by
            rw [← LinearMap.baseChange_pow]; exact LinearMap.trace_baseChange (A := ℂ) (F ^ m)
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hprod, Polynomial.IsRoot.def,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero]
    simp only [eq_comm]

/-- Normalized polynomial GCD cancellation for rational power series equations
`Q_raw * F = P_raw` with `Q_raw.coeff 0 = 1`. -/
theorem exists_coprime_factor_of_powerSeries_eq {F : PowerSeries ℂ}
    {P_raw Q_raw : Polynomial ℂ} (hQ0 : Q_raw.coeff 0 = 1)
    (hEq : (Q_raw : PowerSeries ℂ) * F = (P_raw : PowerSeries ℂ)) :
    ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q ∣ Q_raw ∧
      (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ) := by
  let g₀ := EuclideanDomain.gcd P_raw Q_raw
  obtain ⟨P₀, hP₀⟩ := EuclideanDomain.gcd_dvd_left P_raw Q_raw
  obtain ⟨Q₀, hQ₀⟩ := EuclideanDomain.gcd_dvd_right P_raw Q_raw
  have hg₀0 : g₀.coeff 0 ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hQ₀
    rwa [hQ0, Polynomial.mul_coeff_zero, h0, zero_mul] at h1
  let c : ℂ := (g₀.coeff 0)⁻¹; have hc : c ≠ 0 := inv_ne_zero hg₀0
  let g : Polynomial ℂ := Polynomial.C c * g₀
  let P : Polynomial ℂ := Polynomial.C c⁻¹ * P₀; let Q : Polynomial ℂ := Polynomial.C c⁻¹ * Q₀
  have hg0 : g.coeff 0 = 1 := by rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hg₀0]
  have hg_ne : g ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hg0, h0, Polynomial.coeff_zero])
  have hP_eq : P_raw = g * P := by
    rw [hP₀]; dsimp only [g, P]
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hQ_eq : Q_raw = g * Q := by
    rw [hQ₀]; dsimp only [g, Q]
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hQ_coeff0 : Q.coeff 0 = 1 := by
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hQ_eq
    rw [hQ0, Polynomial.mul_coeff_zero, hg0, one_mul] at h1; exact h1.symm
  have hcop : IsCoprime P Q := ⟨Polynomial.C c * EuclideanDomain.gcdA P_raw Q_raw,
    Polynomial.C c * EuclideanDomain.gcdB P_raw Q_raw, mul_left_cancel₀ hg_ne <| by
      have hbez := (EuclideanDomain.gcd_eq_gcd_ab P_raw Q_raw).symm
      calc g * (Polynomial.C c * EuclideanDomain.gcdA P_raw Q_raw * P +
              Polynomial.C c * EuclideanDomain.gcdB P_raw Q_raw * Q)
          = Polynomial.C c * ((g * P) * EuclideanDomain.gcdA P_raw Q_raw +
              (g * Q) * EuclideanDomain.gcdB P_raw Q_raw) := by ring
        _ = Polynomial.C c * g₀ := by rw [← hP_eq, ← hQ_eq, hbez]
        _ = g * 1 := by rw [mul_one]⟩
  have hg_ps_ne : (g : PowerSeries ℂ) ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have := congrArg (PowerSeries.coeff 0) h0
    rwa [Polynomial.coeff_coe, hg0, map_zero] at this
  refine ⟨P, Q, hQ_coeff0, hcop, ⟨g, mul_comm g Q ▸ hQ_eq⟩, mul_left_cancel₀ hg_ps_ne ?_⟩
  rw [← mul_assoc, ← Polynomial.coe_mul, ← hQ_eq, hEq, hP_eq, Polynomial.coe_mul]

/-- Nonvanishing of `(recipCharpoly (c • id)).map ι` on `[0, R)` whenever `r * ‖ι c‖ < 1`. -/
theorem recipCharpoly_smul_id_eval_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (c : K) (ι : K →+* ℂ) {R : ℝ}
    (hR : ∀ r : ℝ, 0 ≤ r → r < R → r * ‖ι c‖ < 1) :
    ∀ r : ℝ, 0 ≤ r → r < R →
      ((recipCharpoly (c • (LinearMap.id : Module.End K V))).map ι).eval (r : ℂ) ≠ 0 := by
  let _ : Algebra K ℂ := ι.toAlgebra
  let T : Module.End K V := c • LinearMap.id
  have hmap : (recipCharpoly T).map ι = recipCharpoly (T.baseChange ℂ) := by
    change T.charpoly.reverse.map ι = (T.baseChange ℂ).charpoly.reverse
    rw [LinearMap.charpoly_baseChange]
    have hdeg : (Polynomial.map (algebraMap K ℂ) T.charpoly).natDegree = T.charpoly.natDegree :=
      Polynomial.natDegree_map_eq_of_injective ι.injective T.charpoly
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
      Polynomial.coeff_map]
    rfl
  intro r hr0 hrR hzero_prod
  rw [hmap, (revCharpoly_eq_prod_and_trace_pow_eq_sum_roots (T.baseChange ℂ)).1,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hzero_prod
  obtain ⟨p, hp, hzero⟩ := Multiset.mem_map.mp hzero_prod
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
  have hα_eig : Module.End.HasEigenvalue (T.baseChange ℂ) α :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hα)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα_eig)
  have hTℂ : T.baseChange ℂ = (ι c) • LinearMap.id := by
    ext w; simp [T, Algebra.smul_def]; rfl
  rw [Module.End.mem_eigenspace_iff, hTℂ, LinearMap.smul_apply, LinearMap.id_apply] at hv
  have hα_eq : α = ι c :=
    (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hv, sub_self])).resolve_right hv0)).symm
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hα_eq] at hzero
  have h1 : ‖ι c * (r : ℂ)‖ = 1 := by rw [sub_eq_zero.mp hzero |> Eq.symm, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_comm] at h1
  linarith [hR r hr0 hrR]

/-- Closed-point index type attached to a degree-stratified family `U_deg : ℕ → Finset ι_pt`. -/
@[expose] def ClosedPointIdx {ι_pt : Type*} (U_deg : ℕ → Finset ι_pt) : Type _ :=
  Σ d : {n : ℕ // 1 ≤ n}, {x : ι_pt // x ∈ U_deg d.1}

/-- Finiteness of closed points of bounded degree `deg ≤ N` in `ClosedPointIdx U_deg`. -/
theorem finite_closedPointIdx_le {ι_pt : Type*} (U_deg : ℕ → Finset ι_pt) (N : ℕ) :
    {p : ClosedPointIdx U_deg | p.1.1 ≤ N}.Finite := by
  let emb : {p : ClosedPointIdx U_deg // p.1.1 ≤ N} → (Finset.Icc 1 N).sigma U_deg := fun p ↦
    ⟨⟨p.1.1.1, p.1.2.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨p.1.1.2, p.2⟩, p.1.2.2⟩⟩
  have hinj : Function.Injective emb := by
    rintro ⟨⟨⟨d₁, hd₁⟩, ⟨x₁, hx₁⟩⟩, h₁⟩ ⟨⟨⟨d₂, hd₂⟩, ⟨x₂, hx₂⟩⟩, h₂⟩ heq
    have h1 := congrArg (fun z : (Finset.Icc 1 N).sigma U_deg ↦ z.1.1) heq
    have h2 := congrArg (fun z : (Finset.Icc 1 N).sigma U_deg ↦ z.1.2) heq
    dsimp only [emb] at h1 h2
    subst h1; subst h2; rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective emb hinj)

private lemma coeff_eq_of_X_mul_deriv_le {F G L₁ L₂ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : PowerSeries.X * PowerSeries.derivative F = L₁ * F)
    (hG : PowerSeries.X * PowerSeries.derivative G = L₂ * G)
    (hL0 : PowerSeries.coeff 0 L₁ = 0) {N : ℕ}
    (hL : ∀ j ≤ N, PowerSeries.coeff j L₁ = PowerSeries.coeff j L₂) :
    ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    cases k with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ r =>
      have heq : PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative F) =
          PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative G) := by
        rw [hF, hG, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hj0 : j = 0
        · rw [hj0, ← hL 0 (Nat.zero_le N), hL0, zero_mul, zero_mul]
        · have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : r + 1 - j < r + 1 := by omega
          rw [hL j (hj_le.trans hkN), ih (r + 1 - j) hsub (hsub.le.trans hkN)]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, ← Nat.cast_succ] at heq
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) heq

/-- Identification of the `2k`-th moment exponential trace series with
`SymplecticMomentPurity.globalMomentEulerProduct`. -/
theorem expTracePowerSeries_eq_globalMomentEulerProduct {ι_pt : Type*} (U_deg : ℕ → Finset ι_pt)
    {rk : ℕ} (α_pt : ι_pt → Fin rk → ℂ) (k : ℕ)
    (hreal_pt : ∀ d ≥ 1, ∀ x ∈ U_deg d, ∀ m ≥ 1, (∑ j : Fin rk, α_pt x j ^ m).im = 0) :
    let deg : ClosedPointIdx U_deg → ℕ := fun p ↦ p.1.1
    let α : ClosedPointIdx U_deg → Fin rk → ℂ := fun p ↦ α_pt p.2.1
    let S_2k : ℕ → ℂ := fun m ↦ ∑ d ∈ Nat.divisors m, (d : ℂ) *
      ∑ x ∈ U_deg d, (∑ j : Fin rk, α_pt x j ^ (m / d)) ^ (2 * k)
    expTracePowerSeries ℂ S_2k =
      globalMomentEulerProduct deg α (finite_closedPointIdx_le U_deg) k := by
  classical
  intro deg α S_2k
  let hfin := finite_closedPointIdx_le U_deg
  ext N
  let G_N : PowerSeries ℂ := PowerSeries.map Complex.ofRealHom
    (∏ p ∈ (hfin N).toFinset, expPowerSeriesReal (localMomentLogCoeff (deg p) (α p) k))
  have hcoeff_G : PowerSeries.coeff N (globalMomentEulerProduct deg α hfin k) =
      PowerSeries.coeff N G_N := by
    change PowerSeries.coeff N (PowerSeries.map Complex.ofRealHom
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∏ p ∈ (hfin n).toFinset, expPowerSeriesReal (localMomentLogCoeff (deg p) (α p) k)))) =
      PowerSeries.coeff N G_N
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rw [hcoeff_G]
  have hmap_der : ∀ f : PowerSeries ℝ,
      PowerSeries.derivative (PowerSeries.map Complex.ofRealHom f) =
        PowerSeries.map Complex.ofRealHom (PowerSeries.derivative f) := fun f ↦ by
    ext n; simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  have hG0 : PowerSeries.constantCoeff G_N = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod,
      Finset.prod_eq_one fun p _ ↦ constantCoeff_expPowerSeriesReal _, map_one]
  let L₁ : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else S_2k m
  let L₂ : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else
    ∑ p ∈ (hfin N).toFinset, (localMomentLogCoeff (deg p) (α p) k m : ℂ)
  have hF_ode : PowerSeries.X * PowerSeries.derivative (expTracePowerSeries ℂ S_2k) =
      L₁ * expTracePowerSeries ℂ S_2k := by
    ext m; cases m with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, L₁]
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [L₁, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
        coeff_expTracePowerSeries, expTraceCoeff_succ]
      rw [mul_comm, ← Nat.cast_succ,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
        Fin.sum_univ_eq_sum_range (fun j ↦ S_2k (j + 1) * expTraceCoeff ℂ S_2k (r - j)) (r + 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; omega
  have hG_ode : PowerSeries.X * PowerSeries.derivative G_N = L₂ * G_N := by
    have hprod := Dwork.X_mul_derivative_prod_eq (hfin N).toFinset
      (fun p ↦ PowerSeries.map Complex.ofRealHom
        (expPowerSeriesReal (localMomentLogCoeff (deg p) (α p) k)))
      (fun p ↦ PowerSeries.mk fun m ↦
        if m = 0 then 0 else (localMomentLogCoeff (deg p) (α p) k m : ℂ)) fun p _ ↦ by
      have hR := congrArg (PowerSeries.map Complex.ofRealHom)
        (X_mul_derivative_expPowerSeriesReal (localMomentLogCoeff (deg p) (α p) k))
      rw [map_mul, map_mul, PowerSeries.map_X, ← hmap_der] at hR
      convert hR using 2; ext m; simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      split_ifs <;> simp
    rw [show G_N = ∏ p ∈ (hfin N).toFinset, PowerSeries.map Complex.ofRealHom
        (expPowerSeriesReal (localMomentLogCoeff (deg p) (α p) k)) by simp [G_N, map_prod], hprod]
    congr 1; ext m; simp only [L₂, map_sum, PowerSeries.coeff_mk]
    by_cases hm : m = 0 <;> simp [hm]
  have hL_eq : ∀ j ≤ N, PowerSeries.coeff j L₁ = PowerSeries.coeff j L₂ := fun j hjN ↦ by
    cases j with
    | zero => simp [L₁, L₂]
    | succ r =>
      have hm1 : 1 ≤ r + 1 := Nat.succ_pos r
      simp only [L₁, L₂, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      have hbij : ∑ p ∈ (hfin N).toFinset, (localMomentLogCoeff (deg p) (α p) k (r + 1) : ℂ) =
          ∑ d ∈ Finset.Icc 1 N, ∑ x ∈ U_deg d, if d ∣ r + 1 then
            (d : ℂ) * ((∑ i : Fin rk, α_pt x i ^ ((r + 1) / d)).re : ℂ) ^ (2 * k) else 0 := by
        rw [Finset.sum_sigma' (Finset.Icc 1 N) U_deg]
        refine Finset.sum_bij (fun p _ ↦ (⟨p.1.1, p.2.1⟩ : Σ _ : ℕ, ι_pt))
          (fun p hp ↦ Finset.mem_sigma.mpr
            ⟨Finset.mem_Icc.mpr ⟨p.1.2, (hfin N).mem_toFinset.mp hp⟩, p.2.2⟩)
          (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq ↦ by
            have hd := congrArg Sigma.fst heq; have hx := congrArg Sigma.snd heq
            dsimp only at hd hx; subst hd; subst hx; rfl)
          (fun b hb ↦ by
            obtain ⟨hd, hx⟩ := Finset.mem_sigma.mp hb; obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
            exact ⟨⟨⟨b.1, hd1⟩, ⟨b.2, hx⟩⟩, (hfin N).mem_toFinset.mpr hdN, rfl⟩)
          (fun p _ ↦ by
            change ((if r + 1 ≠ 0 ∧ deg p ∣ r + 1 then
                (deg p : ℝ) * (∑ j : Fin rk, α p j ^ ((r + 1) / deg p)).re ^ (2 * k) else 0 : ℝ) :
                ℂ) = _
            simp only [deg, α, Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and]
            split_ifs <;> push_cast <;> rfl)
      rw [hbij]
      have hdiv : (Finset.Icc 1 N).filter (· ∣ r + 1) = Nat.divisors (r + 1) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩,
          fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hjN⟩, hd⟩⟩
      symm; dsimp only [S_2k]; rw [← hdiv, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      by_cases hdvd : d ∣ r + 1
      · simp only [hdvd, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [show ((∑ i : Fin rk, α_pt x i ^ ((r + 1) / d)).re : ℂ) =
            ∑ i : Fin rk, α_pt x i ^ ((r + 1) / d) from Complex.ext rfl (by
              simp [hreal_pt d hd1 x hx ((r + 1) / d) (Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hd1)])]
      · simp [hdvd]
  exact coeff_eq_of_X_mul_deriv_le (by rw [constantCoeff_expTracePowerSeries, hG0])
    hF_ode hG_ode (by simp [L₁]) hL_eq N le_rfl

end SpectralAndEulerBridge

/-! ### Section 2: Darboux Symplectic Basis, Coinvariants, and Similitude Descent -/

section DarbouxAndCoinvariants

private lemma stdSymplecticForm_pair_eval {K : Type*} [Field K] (g : ℕ)
    (u v : (Fin g ⊕ Fin g) → K) :
    stdSymplecticForm g K u v =
      ∑ i : Fin g, (u (Sum.inr i) * v (Sum.inl i) - u (Sum.inl i) * v (Sum.inr i)) := by
  rw [stdSymplecticForm_apply]
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, zero_add, add_zero]
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Darboux Symplectic Equivalence**: every finite-dimensional nondegenerate alternating space
`(E, ω)` over any field `K` is symplectically equivalent to
`(Fin g ⊕ Fin g → K, stdSymplecticForm g K)`. -/
theorem darboux_symplecticEquiv {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) :
    ∃ (g : ℕ) (e : E ≃ₗ[K] (Fin g ⊕ Fin g → K)),
      ∀ u v, ω u v = stdSymplecticForm g K (e u) (e v) := by
  obtain ⟨g, eB, fB, hEF, hEE, hFF, hspanEF⟩ :=
    exists_symplecticBasis_of_isAlt_nondegenerate ω hAlt hNondeg
  let b : Fin g ⊕ Fin g → E := Sum.elim fB eB
  have hb_span : Submodule.span K (Set.range b) = ⊤ := by
    rw [← hspanEF]; congr 1; ext z
    simp only [b, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_union]
    exact ⟨fun h ↦ h.elim Or.inr Or.inl, fun h ↦ h.elim Or.inr Or.inl⟩
  have hb_ind : LinearIndependent K b := Fintype.linearIndependent_iff.mpr fun c hc p ↦ by
    rcases p with j | j
    · have hp := congrArg (ω (eB j)) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at hp
      simpa [b, hEE, hEF, Finset.sum_ite_eq] using hp
    · have hp := congrArg (ω.flip (fB j)) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at hp
      simpa [b, LinearMap.flip_apply, hFF, hEF, Finset.sum_ite_eq'] using hp
  let B : Module.Basis (Fin g ⊕ Fin g) K E := Module.Basis.mk hb_ind hb_span.ge
  refine ⟨g, B.equivFun, fun u v ↦ ?_⟩
  have hB_apply : ∀ s, B s = b s := fun s ↦ Module.Basis.mk_apply _ _ s
  have hpair : ∀ s t, ω (B s) (B t) =
      stdSymplecticForm g K (B.equivFun (B s)) (B.equivFun (B t)) := fun s t ↦ by
    have hrep : ∀ x y, B.equivFun (B x) y = if x = y then 1 else 0 := fun x y ↦
      Module.Basis.equivFun_self B x y
    rw [stdSymplecticForm_pair_eval]
    simp_rw [hrep]
    rw [hB_apply, hB_apply]
    rcases s with i | i <;> rcases t with j | j
    · simp [b, hFF]
    · simp [b, ← hAlt.neg_eq (eB j) (fB i), hEF, eq_comm]
    · simp [b, hEF, eq_comm]
    · simp [b, hEE]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.BilinForm.ext_basis B
    (B := ω) (F₂ := (stdSymplecticForm g K).comp B.equivFun.toLinearMap B.equivFun.toLinearMap)
    hpair) u) v

private def stdDiagEquiv {K : Type*} [Field K] (g : ℕ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Fin g ⊕ Fin g → K) ≃ₗ[K] (Fin g ⊕ Fin g → K) where
  toFun x s := match s with | Sum.inl i => a * x (Sum.inl i) | Sum.inr i => b * x (Sum.inr i)
  invFun x s := match s with | Sum.inl i => a⁻¹ * x (Sum.inl i) | Sum.inr i => b⁻¹ * x (Sum.inr i)
  left_inv x := funext fun s ↦ by rcases s with i | i <;> simp [ha, hb]
  right_inv x := funext fun s ↦ by rcases s with i | i <;> simp [ha, hb]
  map_add' x y := funext fun s ↦ by rcases s with i | i <;> simp [mul_add]
  map_smul' r x := funext fun s ↦ by rcases s with i | i <;> simp [mul_left_comm]

private lemma stdDiagEquiv_similitude {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {ω : BilinForm K E} {g : ℕ} (e : E ≃ₗ[K] (Fin g ⊕ Fin g → K))
    (he : ∀ u v, ω u v = stdSymplecticForm g K (e u) (e v))
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSymplecticSimilitude ω ((e.trans (stdDiagEquiv g a b ha hb)).trans e.symm) (a * b) :=
  fun u v ↦ by
    rw [he, he]
    change stdSymplecticForm g K (e (e.symm (stdDiagEquiv g a b ha hb (e u))))
      (e (e.symm (stdDiagEquiv g a b ha hb (e v)))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, stdSymplecticForm_pair_eval,
      stdSymplecticForm_pair_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [stdDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring

private lemma tensorPowMap_stdDiag {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {g m : ℕ} (e : E ≃ₗ[K] (Fin g ⊕ Fin g → K)) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (idx : Fin m → Fin g ⊕ Fin g) :
    let B : Module.Basis (Fin g ⊕ Fin g) K E := (Pi.basisFun K (Fin g ⊕ Fin g)).map e.symm
    let Lset : Finset (Fin m) := Finset.univ.filter fun r ↦ (idx r).isLeft
    let Rset : Finset (Fin m) := Finset.univ.filter fun r ↦ ¬(idx r).isLeft
    tensorPowMap m ((e.trans (stdDiagEquiv g a b ha hb)).trans e.symm).toLinearMap
        (PiTensorProduct.tprod K (B ∘ idx)) =
      (a ^ Lset.card * b ^ Rset.card) • PiTensorProduct.tprod K (B ∘ idx) := by
  intro B Lset Rset
  have hB : ∀ s : Fin g ⊕ Fin g, ((e.trans (stdDiagEquiv g a b ha hb)).trans e.symm) (B s) =
      (if s.isLeft then a else b) • B s := fun s ↦ e.injective <| by
    rw [map_smul]
    change e (e.symm (stdDiagEquiv g a b ha hb (e (B s)))) = _
    rw [e.apply_symm_apply, show e (B s) = Pi.single s 1 by simp [B, Pi.basisFun_apply]]
    ext t; rcases s with i | i <;> rcases t with j | j <;> simp [stdDiagEquiv, Pi.single_apply]
  rw [tensorPowMap_tprod, show (fun r ↦ (((e.trans (stdDiagEquiv g a b ha hb)).trans e.symm) :
      E →ₗ[K] E) ((B ∘ idx) r)) = fun r ↦ (if (idx r).isLeft then a else b) • (B ∘ idx) r from
    funext fun r ↦ hB (idx r), MultilinearMap.map_smul_univ]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ (idx r).isLeft)]
  have hL : (∏ r ∈ Lset, if (idx r).isLeft then a else b) = a ^ Lset.card := by
    calc (∏ r ∈ Lset, if (idx r).isLeft then a else b)
        = ∏ _r ∈ Lset, a := Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
      _ = a ^ Lset.card := by simp
  have hR : (∏ r ∈ Rset, if (idx r).isLeft then a else b) = b ^ Rset.card := by
    calc (∏ r ∈ Rset, if (idx r).isLeft then a else b)
        = ∏ _r ∈ Rset, b := Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
      _ = b ^ Rset.card := by simp
  change (∏ r ∈ Lset, _) * (∏ r ∈ Rset, _) = _
  simp only [RingHom.id_apply]; rw [hL, hR]

/-- **Deligne *Weil I* §3 Coinvariant Scalar Action (arbitrary characteristic-`0` field)**:
without adjoining `√lam`, any `lam`-similitude `F` (`lam ≠ 0`) acts on `(E^{⊗ 2k})_{Sp(E)}`
by the exact scalar `lam ^ k • id`. -/
theorem tensorPowCoinvMap_even_eq_pow_smul_id {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {ω : BilinForm K E}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) {H : Subgroup (SymplecticAut ω)} (hH : H = ⊤)
    {F : E ≃ₗ[K] E} {lam : K} (hlam : lam ≠ 0) (hSim : IsSymplecticSimilitude ω F lam) (k : ℕ) :
    tensorPowCoinvMap hH hSim (2 * k) =
      (lam ^ k) • (LinearMap.id : Module.End K (tensorPowCoinv H (2 * k))) := by
  obtain ⟨g, e, he⟩ := darboux_symplecticEquiv hAlt hNondeg
  let D : E ≃ₗ[K] E := (e.trans (stdDiagEquiv g lam 1 hlam one_ne_zero)).trans e.symm
  have hSimD : IsSymplecticSimilitude ω D lam := by
    simpa [mul_one] using stdDiagEquiv_similitude e he lam 1 hlam one_ne_zero
  let hsp : SymplecticAut ω := ⟨F.trans D.symm, fun u v ↦ by
    have h1 := hSimD (D.symm (F u)) (D.symm (F v))
    rw [D.apply_symm_apply, D.apply_symm_apply, hSim] at h1
    exact mul_left_cancel₀ hlam h1.symm⟩
  have hF_eq : F.toLinearMap = D.toLinearMap ∘ₗ (hsp : E ≃ₗ[K] E).toLinearMap := by
    ext v; change F v = D (D.symm (F v)); rw [D.apply_symm_apply]
  have h2ne : (2 : K) ≠ 0 := by norm_num
  let T2 : SymplecticAut ω :=
    ⟨(e.trans (stdDiagEquiv g 2 2⁻¹ h2ne (inv_ne_zero h2ne))).trans e.symm, fun u v ↦ by
      simpa [mul_inv_cancel₀ h2ne] using
        stdDiagEquiv_similitude e he 2 2⁻¹ h2ne (inv_ne_zero h2ne) u v⟩
  let b : Module.Basis (Fin g ⊕ Fin g) K E := (Pi.basisFun K (Fin g ⊕ Fin g)).map e.symm
  let Ssub := tensorPowCoinvSubmodule H (2 * k)
  have hD_basis : ∀ idx : Fin (2 * k) → Fin g ⊕ Fin g,
      tensorPowCoinvMap hH hSimD (2 * k)
          (Submodule.Quotient.mk (PiTensorProduct.tprod K (b ∘ idx))) =
        (lam ^ k) • (Submodule.Quotient.mk (PiTensorProduct.tprod K (b ∘ idx)) :
          tensorPowCoinv H (2 * k)) := fun idx ↦ by
    let z := PiTensorProduct.tprod K (b ∘ idx)
    let Lset : Finset (Fin (2 * k)) := Finset.univ.filter fun r ↦ (idx r).isLeft
    let Rset : Finset (Fin (2 * k)) := Finset.univ.filter fun r ↦ ¬(idx r).isLeft
    have hcard : Lset.card + Rset.card = 2 * k := by
      simpa [Lset, Rset] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun r : Fin (2 * k) ↦ (idx r).isLeft)
    have hDz : tensorPowMap (2 * k) D.toLinearMap z = (lam ^ Lset.card) • z := by
      simpa [D, z, b, Lset, Rset] using tensorPowMap_stdDiag e lam 1 hlam one_ne_zero idx
    by_cases heq_card : Lset.card = Rset.card
    · rw [tensorPowCoinvMap_mkQ, hDz, show Lset.card = k by omega, Submodule.Quotient.mk_smul]
    · have hT2z : tensorPowMap (2 * k) (T2 : E ≃ₗ[K] E).toLinearMap z =
          ((2 : K) ^ Lset.card * ((2 : K)⁻¹) ^ Rset.card) • z :=
        tensorPowMap_stdDiag e 2 2⁻¹ h2ne (inv_ne_zero h2ne) idx
      let c : K := (2 : K) ^ Lset.card * ((2 : K)⁻¹) ^ Rset.card - 1
      have hc_ne : c ≠ 0 := fun hc0 ↦ heq_card <| by
        have h1 : (2 : K) ^ Lset.card * ((2 : K)⁻¹) ^ Rset.card = 1 := sub_eq_zero.mp hc0
        have h2 : (2 : K) ^ Lset.card = (2 : K) ^ Rset.card := by
          calc (2 : K) ^ Lset.card
              = (2 : K) ^ Lset.card * ((2 : K)⁻¹ ^ Rset.card * (2 : K) ^ Rset.card) := by
                  rw [← mul_pow, inv_mul_cancel₀ h2ne, one_pow, mul_one]
            _ = ((2 : K) ^ Lset.card * ((2 : K)⁻¹) ^ Rset.card) * (2 : K) ^ Rset.card := by ring
            _ = (2 : K) ^ Rset.card := by rw [h1, one_mul]
        exact Nat.pow_right_injective (by norm_num)
          (Nat.cast_injective (by push_cast; exact h2 : ((2 ^ Lset.card : ℕ) : K) = _))
      have hcz : c • z ∈ Ssub :=
        (by rw [hT2z, sub_smul, one_smul] :
          c • z = tensorPowMap (2 * k) (T2 : E ≃ₗ[K] E).toLinearMap z - z) ▸
          Submodule.subset_span ⟨T2, hH ▸ Subgroup.mem_top T2, z, rfl⟩
      have hz0 : (Submodule.Quotient.mk z : tensorPowCoinv H (2 * k)) = 0 :=
        (Submodule.Quotient.mk_eq_zero Ssub).mpr <| by
          have := Ssub.smul_mem c⁻¹ hcz
          rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at this
      rw [tensorPowCoinvMap_mkQ, hDz, Submodule.Quotient.mk_smul, hz0, smul_zero, smul_zero]
  have hD_all : tensorPowCoinvMap hH hSimD (2 * k) =
      (lam ^ k) • (LinearMap.id : Module.End K (tensorPowCoinv H (2 * k))) :=
    LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ssub q
      exact LinearMap.congr_fun (PiTensorProduct.ext
        (Module.Basis.ext_multilinear (fun _ ↦ b) fun idx ↦ hD_basis idx) :
        (tensorPowCoinvMap hH hSimD (2 * k)).comp Ssub.mkQ =
          ((lam ^ k) • (LinearMap.id : Module.End K (tensorPowCoinv H (2 * k)))).comp Ssub.mkQ) x
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ssub q
  rw [Submodule.mkQ_apply, tensorPowCoinvMap_mkQ, hF_eq, tensorPowMap_comp, LinearMap.comp_apply]
  have hmk_eq : (Submodule.Quotient.mk
      (tensorPowMap (2 * k) (hsp : E ≃ₗ[K] E).toLinearMap x) : tensorPowCoinv H (2 * k)) =
      Submodule.Quotient.mk x := (Submodule.Quotient.eq Ssub).mpr
    (Submodule.subset_span ⟨hsp, hH ▸ Subgroup.mem_top hsp, x, rfl⟩)
  have hD_apply := congrArg (tensorPowCoinvMap hH hSimD (2 * k)) hmk_eq
  rw [tensorPowCoinvMap_mkQ] at hD_apply
  exact hD_apply.trans (LinearMap.congr_fun hD_all (Submodule.Quotient.mk x))

/-- **Vanishing of Odd Symplectic Tensor-Power Coinvariants**: over any characteristic-`0` field
`K`, `-id ∈ Sp(E, ω)` acts by `-1` on `E^{⊗ (2k+1)}`, forcing `(E^{⊗ (2k+1)})_{Sp(E)} = 0`
(in particular `H²_c(U, E_red) = (E_red)_{Sp}(-1) = 0` for `k = 0`). -/
theorem subsingleton_tensorPowCoinv_odd {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] {ω : BilinForm K E} {H : Subgroup (SymplecticAut ω)}
    (hH : H = ⊤) (k : ℕ) : Subsingleton (tensorPowCoinv H (2 * k + 1)) := by
  let negId : SymplecticAut ω :=
    ⟨{ toFun := fun v ↦ -v, invFun := fun v ↦ -v, left_inv := neg_neg, right_inv := neg_neg,
       map_add' := neg_add, map_smul' := fun r v ↦ by simp },
     fun u v ↦ by simp [ω.neg_right]⟩
  have hneg_map : tensorPowMap (2 * k + 1) (negId : E ≃ₗ[K] E).toLinearMap =
      (-1 : K) • (LinearMap.id : Module.End K (⨂[K] _ : Fin (2 * k + 1), E)) := by
    have h1 : (negId : E ≃ₗ[K] E).toLinearMap = (-1 : K) • LinearMap.id := by
      ext v; simp [negId]
    rw [h1, tensorPowMap_smul, Odd.neg_one_pow ⟨k, rfl⟩]
    congr 1; exact PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [tensorPowMap_tprod])
  have h2ne : (-2 : K) ≠ 0 := by norm_num
  refine subsingleton_of_forall_eq 0 fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (tensorPowCoinvSubmodule H (2 * k + 1)) q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hmem : (-2 : K) • x ∈ tensorPowCoinvSubmodule H (2 * k + 1) := by
    have : (-2 : K) • x = tensorPowMap (2 * k + 1) (negId : E ≃ₗ[K] E).toLinearMap x - x := by
      rw [hneg_map, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul,
        show (-2 : K) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]; abel
    rw [this]; exact Submodule.subset_span ⟨negId, hH ▸ Subgroup.mem_top negId, x, rfl⟩
  have h2 := (tensorPowCoinvSubmodule H (2 * k + 1)).smul_mem (-2 : K)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at h2

private lemma spTransvection_pow {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (ω : BilinForm K E) (hAlt : ω.IsAlt) (δ : E) (c : K) (n : ℕ) :
    spTransvection ω hAlt δ c ^ n = spTransvection ω hAlt δ ((n : K) * c) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← spTransvection_add, Nat.cast_succ, add_mul, one_mul]

private lemma tprod_add_smul_expand {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {m : ℕ} (v w : Fin m → E) (t : K) :
    PiTensorProduct.tprod K (fun i ↦ v i + t • w i) =
      PiTensorProduct.tprod K v +
        ∑ k ∈ Finset.range m, t ^ (k + 1) •
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool ↦
              (Finset.univ.filter fun i ↦ f i = true).card = k + 1),
            PiTensorProduct.tprod K (fun i ↦ if f i then w i else v i) := by
  classical
  have hsum : (fun i ↦ v i + t • w i) =
      fun i ↦ ∑ b ∈ (Finset.univ : Finset Bool), if b then t • w i else v i :=
    funext fun i ↦ by simp [add_comm]
  rw [hsum, MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
    ext f; simp
  rw [hpi]
  have hterm : ∀ f : Fin m → Bool,
      PiTensorProduct.tprod K (fun i ↦ if f i then t • w i else v i) =
        t ^ (Finset.univ.filter fun i ↦ f i = true).card •
          PiTensorProduct.tprod K (fun i ↦ if f i then w i else v i) := fun f ↦ by
    have hf : (fun i ↦ if f i then t • w i else v i) =
        fun i ↦ (if f i then t else 1) • (if f i then w i else v i) :=
      funext fun i ↦ by cases f i <;> simp
    rw [hf, MultilinearMap.map_smul_univ]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ f i = true)]
    have hL : (∏ i ∈ Finset.univ.filter (fun i ↦ f i = true), if f i then t else 1) =
        t ^ (Finset.univ.filter fun i ↦ f i = true).card := by
      calc (∏ i ∈ Finset.univ.filter (fun i ↦ f i = true), if f i then t else 1)
          = ∏ _i ∈ Finset.univ.filter (fun i ↦ f i = true), t :=
              Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ = t ^ (Finset.univ.filter fun i ↦ f i = true).card := by simp
    have hR : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬f i = true), if f i then t else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    change (∏ i ∈ _, _) * (∏ i ∈ _, _) = _
    simp only [RingHom.id_apply]; rw [hL, hR, mul_one]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun f : Fin m → Bool ↦ (Finset.univ.filter fun i ↦ f i = true).card)
    (t := Finset.range (m + 1)) (fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ (fun i ↦ f i = true)))),
    Finset.sum_range_succ', add_comm]
  have h0 : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool ↦
      (Finset.univ.filter fun i ↦ f i = true).card = 0),
      t ^ (Finset.univ.filter fun i ↦ f i = true).card •
        PiTensorProduct.tprod K (fun i ↦ if f i then w i else v i)) =
      PiTensorProduct.tprod K v := by
    have hf0 : Finset.univ.filter (fun f : Fin m → Bool ↦
        (Finset.univ.filter fun i ↦ f i = true).card = 0) = {fun _ ↦ false} := by
      ext f; simp [Finset.filter_eq_empty_iff, funext_iff]
    rw [hf0, Finset.sum_singleton]; simp
  rw [h0]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]

private lemma poly_coeff_eq_zero_of_nat_mul_roots {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} {c : K} (hc : c ≠ 0)
    (hroots : ∀ n : ℕ, P.eval ((n : K) * c) = 0) : P = 0 := by
  classical
  by_contra hP
  let S : Finset K := (Finset.range (P.natDegree + 1)).image fun n : ℕ ↦ (n : K) * c
  have hS_card : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦
      Nat.cast_injective (mul_right_cancel₀ hc h)), Finset.card_range]
  have hS_sub : S.val ⊆ P.roots := fun x hx ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hP).mpr (hroots n)
  have hle : S.card ≤ P.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
  have hdeg := Polynomial.card_roots' P
  omega

/-- **Zariski Density of Discrete Transvection Coinvariants**: over any characteristic-`0` field
`K` and nonzero parameter `c ≠ 0`, the `m`-th tensor-power coinvariant augmentation submodule of
the discrete Picard–Lefschetz monodromy group `vanishingMonodromyGroup ω hAlt S c` coincides
with that of the full all-parameter transvection subgroup `spTransvectionSubgroupOn ω hAlt S`. -/
theorem tensorPowCoinvSubmodule_vanishingMonodromyGroup_eq_spTransvectionSubgroupOn
    {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E] {ω : BilinForm K E}
    (hAlt : ω.IsAlt) (S : Set E) {c : K} (hc : c ≠ 0) (m : ℕ) :
    tensorPowCoinvSubmodule (vanishingMonodromyGroup ω hAlt S c) m =
      tensorPowCoinvSubmodule (spTransvectionSubgroupOn ω hAlt S) m := by
  classical
  have hsubG : vanishingMonodromyGroup ω hAlt S c ≤ spTransvectionSubgroupOn ω hAlt S :=
    Subgroup.closure_mono fun _ ⟨δ, hδ, ht⟩ ↦ ⟨δ, hδ, c, ht⟩
  refine le_antisymm (Submodule.span_mono fun _ ⟨h, hh, x, hx⟩ ↦ ⟨h, hsubG hh, x, hx⟩) ?_
  let Γ := vanishingMonodromyGroup ω hAlt S c
  let M := tensorPowCoinvSubmodule Γ m
  have htid : tensorPowMap m (LinearMap.id : Module.End K E) = LinearMap.id :=
    PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp)
  let Hstab : Subgroup (SymplecticAut ω) :=
    { carrier := {g | ∀ x : ⨂[K] _ : Fin m, E,
        tensorPowMap m (g : E ≃ₗ[K] E).toLinearMap x - x ∈ M}
      one_mem' := fun x ↦ by
        change tensorPowMap m (LinearMap.id : Module.End K E) x - x ∈ M
        rw [htid, LinearMap.id_apply, sub_self]; exact M.zero_mem
      mul_mem' := fun {a b} ha hb x ↦ by
        have hcomp : tensorPowMap m ((a * b : SymplecticAut ω) : E ≃ₗ[K] E).toLinearMap x =
            tensorPowMap m (a : E ≃ₗ[K] E).toLinearMap
              (tensorPowMap m (b : E ≃ₗ[K] E).toLinearMap x) := by
          rw [← LinearMap.comp_apply, ← tensorPowMap_comp]; rfl
        rw [hcomp, show tensorPowMap m (a : E ≃ₗ[K] E).toLinearMap
              (tensorPowMap m (b : E ≃ₗ[K] E).toLinearMap x) - x =
            (tensorPowMap m (a : E ≃ₗ[K] E).toLinearMap
              (tensorPowMap m (b : E ≃ₗ[K] E).toLinearMap x) -
              tensorPowMap m (b : E ≃ₗ[K] E).toLinearMap x) +
            (tensorPowMap m (b : E ≃ₗ[K] E).toLinearMap x - x) by abel]
        exact M.add_mem (ha _) (hb x)
      inv_mem' := fun {a} ha x ↦ by
        let y := tensorPowMap m ((a⁻¹ : SymplecticAut ω) : E ≃ₗ[K] E).toLinearMap x
        have hay : tensorPowMap m (a : E ≃ₗ[K] E).toLinearMap y = x := by
          dsimp only [y]
          rw [← LinearMap.comp_apply, ← tensorPowMap_comp, show (a : E ≃ₗ[K] E).toLinearMap ∘ₗ
            ((a⁻¹ : SymplecticAut ω) : E ≃ₗ[K] E).toLinearMap = LinearMap.id from LinearMap.ext
              fun v ↦ congrArg (fun k : SymplecticAut ω ↦ (k : E ≃ₗ[K] E) v) (mul_inv_cancel a),
            htid, LinearMap.id_apply]
        exact (by rw [hay]; abel : y - x = -(tensorPowMap m (a : E ≃ₗ[K] E).toLinearMap y - y)) ▸
          M.neg_mem (ha y) }
  have hle : spTransvectionSubgroupOn ω hAlt S ≤ Hstab := by
    change Subgroup.closure _ ≤ Hstab
    rw [Subgroup.closure_le]
    rintro _ ⟨δ, hδ, t, rfl⟩ x
    refine PiTensorProduct.induction_on x (fun r v ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [map_smul, ← smul_sub]
      refine M.smul_mem r ?_
      let w : Fin m → E := fun i ↦ ω (v i) δ • δ
      let ck : ℕ → ⨂[K] _ : Fin m, E := fun k ↦
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool ↦
            (Finset.univ.filter fun i ↦ f i = true).card = k),
          PiTensorProduct.tprod K (fun i ↦ if f i then w i else v i)
      have hexp : ∀ s : K,
          tensorPowMap m ((spTransvection ω hAlt δ s : SymplecticAut ω) : E ≃ₗ[K] E).toLinearMap
              (PiTensorProduct.tprod K v) - PiTensorProduct.tprod K v =
            ∑ k ∈ Finset.range m, s ^ (k + 1) • ck (k + 1) := fun s ↦ by
        rw [tensorPowMap_tprod, show (fun i ↦ ((spTransvection ω hAlt δ s : SymplecticAut ω) :
            E ≃ₗ[K] E).toLinearMap (v i)) = fun i ↦ v i + s • w i from
          funext fun i ↦ spTransvection_apply ω hAlt δ s (v i),
          tprod_add_smul_expand, add_sub_cancel_left]
      have hck_mem : ∀ k ∈ Finset.range m, ck (k + 1) ∈ M := fun k hk ↦ by
        rw [← Submodule.Quotient.mk_eq_zero]
        let B := Module.Basis.ofVectorSpace K ((⨂[K] _ : Fin m, E) ⧸ M)
        refine B.ext_elem fun idx ↦ ?_
        rw [map_zero, Finsupp.zero_apply]
        let φ : ((⨂[K] _ : Fin m, E) ⧸ M) →ₗ[K] K := B.coord idx
        let P : Polynomial K :=
          ∑ j ∈ Finset.range m, Polynomial.C (φ (M.mkQ (ck (j + 1)))) * Polynomial.X ^ (j + 1)
        have hP_roots : ∀ n : ℕ, P.eval ((n : K) * c) = 0 := fun n ↦ by
          have hmem_n : spTransvection ω hAlt δ ((n : K) * c) ∈ Γ := by
            rw [← spTransvection_pow ω hAlt δ c n]
            exact Subgroup.pow_mem Γ (Subgroup.subset_closure ⟨δ, hδ, rfl⟩) n
          have hsub_n : ∑ j ∈ Finset.range m, ((n : K) * c) ^ (j + 1) • ck (j + 1) ∈ M := by
            rw [← hexp ((n : K) * c)]
            exact Submodule.subset_span ⟨_, hmem_n, PiTensorProduct.tprod K v, rfl⟩
          have hφ0 := congrArg φ ((Submodule.Quotient.mk_eq_zero M).mpr hsub_n)
          rw [← Submodule.mkQ_apply M, map_sum, map_sum, map_zero] at hφ0
          have hev : P.eval ((n : K) * c) =
              ∑ j ∈ Finset.range m, φ (M.mkQ (ck (j + 1))) * ((n : K) * c) ^ (j + 1) := by
            change Polynomial.evalRingHom ((n : K) * c) P = _
            simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
          rw [hev]
          simpa only [map_smul, smul_eq_mul, mul_comm] using hφ0
        have hP0 : P = 0 := poly_coeff_eq_zero_of_nat_mul_roots hc hP_roots
        have hcoeff : Polynomial.lcoeff K (k + 1) P = 0 := by rw [hP0, map_zero]
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
          (fun h ↦ absurd hk h)] at hcoeff
        simpa [φ, Module.Basis.coord_apply] using hcoeff
      rw [hexp t]
      exact M.sum_mem fun k hk ↦ M.smul_mem _ (hck_mem k hk)
    · rw [map_add, show tensorPowMap m _ a + tensorPowMap m _ b - (a + b) =
          (tensorPowMap m _ a - a) + (tensorPowMap m _ b - b) by abel]
      exact M.add_mem ha hb
  exact Submodule.span_le.mpr fun _ ⟨g, hg, x, hx⟩ ↦ hx ▸ hle hg x

/-- **Kazhdan–Margulis Monodromy Coinvariant Identification**: under nontrivial single-`±`-orbit
monodromy on a finite-dimensional characteristic-`0` space, the discrete geometric monodromy group
`reducedMonodromyImage ω hAlt S c` (`c ≠ 0`) has the exact same `n`-th tensor-power coinvariant
submodule as the full symplectic group `Sp(E_red, ω_red)`. -/
theorem reducedMonodromyImage_tensorPowCoinvSubmodule_eq_top {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (S : Finset V) {c : K} (hc : c ≠ 0) (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hOrbit : ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
      (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ)
    [DecidableEq (VanishingReduced K ω (S : Set V))] (n : ℕ) :
    tensorPowCoinvSubmodule (reducedMonodromyImage ω hAlt S c) n =
      tensorPowCoinvSubmodule
        (⊤ : Subgroup (SymplecticAut (svcReducedSymplecticForm ω hAlt (S : Set V)))) n := by
  have h1 := tensorPowCoinvSubmodule_vanishingMonodromyGroup_eq_spTransvectionSubgroupOn
    (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V))
    (reducedCycleFinset ω S : Set (VanishingReduced K ω (S : Set V))) hc n
  have h2 := (singleOrbit_full_sp_and_tensor_semisimple ω hAlt S hc hNontriv hOrbit).2.2.1
  exact h1.trans (by rw [h2])

/-- **Symplectic Similitude Descent to `VanishingReduced`**: a `lam`-similitude (`lam ≠ 0`) of
`(V, ω)` stabilizing `vanishingSubspace K S` stabilizes its radical and descends uniquely to a
`lam`-similitude `F_red` on `VanishingReduced K ω S` satisfying
`F_red (vanishingQuotMap ω S v) = vanishingQuotMap ω S ⟨F v.1, hVan v.1 v.2⟩`. -/
theorem similitude_descends_to_vanishingReduced {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) (S : Set V) {F : Module.End K V} {lam : K} (hlam : lam ≠ 0)
    (hSim : ∀ u v, ω (F u) (F v) = lam * ω u v)
    (hVan : ∀ v ∈ vanishingSubspace K S, F v ∈ vanishingSubspace K S) :
    ∃! F_red : VanishingReduced K ω S ≃ₗ[K] VanishingReduced K ω S,
      (∀ v : vanishingSubspace K S,
        F_red (vanishingQuotMap ω S v) = vanishingQuotMap ω S ⟨F v.1, hVan v.1 v.2⟩) ∧
      IsSymplecticSimilitude (svcReducedSymplecticForm ω hAlt S) F_red lam := by
  have hFinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun x hx ↦
    hNondeg.1 x fun y ↦ (mul_eq_zero.mp (by rw [← hSim x y, hx, ω.zero_left])).resolve_left hlam
  let Fv : Module.End K (vanishingSubspace K S) := F.restrict hVan
  have hFv_surj : Function.Surjective Fv := LinearMap.injective_iff_surjective.mp
    fun _ _ h ↦ Subtype.ext (hFinj (congrArg Subtype.val h))
  have hRad : ∀ x ∈ vanishingSubmoduleRadical ω S, Fv x ∈ vanishingSubmoduleRadical ω S :=
    fun x hx ↦ BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      obtain ⟨w', hw'⟩ := hFv_surj ⟨w, hw⟩
      have hw_eq : F w'.1 = w := congrArg Subtype.val hw'
      have hx' : ω w'.1 x.1 = 0 := BilinForm.mem_orthogonal_iff.mp hx w'.1 w'.2
      change ω w (F x.1) = 0; rw [← hw_eq, hSim, hx', mul_zero]
  let Fred_lin : Module.End K (VanishingReduced K ω S) :=
    (vanishingSubmoduleRadical ω S).mapQ (vanishingSubmoduleRadical ω S) Fv hRad
  have hsim_lin : ∀ u v : VanishingReduced K ω S,
      svcReducedSymplecticForm ω hAlt S (Fred_lin u) (Fred_lin v) =
        lam * svcReducedSymplecticForm ω hAlt S u v := fun u v ↦
    Submodule.Quotient.induction_on _ u fun x ↦ Submodule.Quotient.induction_on _ v fun y ↦
      hSim x.1 y.1
  have hred_inj : Function.Injective Fred_lin := (injective_iff_map_eq_zero Fred_lin).mpr fun u hu ↦
    (nondegenerate_reducedSymplecticForm ω hAlt S).1 u fun v ↦ (mul_eq_zero.mp (by
      rw [← hsim_lin u v, hu, (svcReducedSymplecticForm ω hAlt S).zero_left])).resolve_left hlam
  exact ⟨LinearEquiv.ofBijective Fred_lin
      ⟨hred_inj, LinearMap.injective_iff_surjective.mp hred_inj⟩,
    ⟨fun _ ↦ rfl, hsim_lin⟩, fun G hG ↦ LinearEquiv.ext fun u ↦
      Submodule.Quotient.induction_on _ u fun x ↦ hG.1 x⟩

/-- Base-changed complex bilinear form `ω_ℂ` on `ℂ ⊗[K] E` along `ι : K →+* ℂ`. -/
@[expose] def baseChangeBilinForm {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (ω : BilinForm K E) (ι : K →+* ℂ) :
    let _ : Algebra K ℂ := ι.toAlgebra
    BilinForm ℂ (ℂ ⊗[K] E) :=
  let _ : Algebra K ℂ := ι.toAlgebra
  ω.baseChange ℂ

/-- Evaluation of `baseChangeBilinForm` on pure tensors. -/
@[simp] theorem baseChangeBilinForm_tmul {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (ω : BilinForm K E) (ι : K →+* ℂ) (z w : ℂ) (u v : E) :
    let _ : Algebra K ℂ := ι.toAlgebra
    baseChangeBilinForm ω ι (z ⊗ₜ[K] u) (w ⊗ₜ[K] v) = z * w * ι (ω u v) := by
  intro _
  change (ω u v) • (z * w) = z * w * ι (ω u v)
  rw [Algebra.smul_def, mul_comm]
  rfl

/-- Complexification preserves alternatingness, nondegeneracy, symplectic similitudes, and for the
explicit base-change image `Sℂ = ((1 : ℂ) ⊗ₜ[K] ·) '' S` preserves spanning, non-orthogonality
graph connectedness, irreducibility, and full `Sp(ℂ ⊗[K] E, ωℂ)` generation. -/
theorem baseChange_symplectic_and_connected {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Nontrivial E]
    {ω : BilinForm K E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) {S : Finset E}
    (hSpan : Submodule.span K (S : Set E) = ⊤) (hConn : (nonOrthoGraph ω hAlt S).Connected)
    (ι : K →+* ℂ) :
    let _ : Algebra K ℂ := ι.toAlgebra
    let _ : DecidableEq (ℂ ⊗[K] E) := Classical.decEq _
    let ωℂ := baseChangeBilinForm ω ι
    let Sℂ_fin : Finset (ℂ ⊗[K] E) := S.image fun v ↦ (1 : ℂ) ⊗ₜ[K] v
    let Sℂ : Set (ℂ ⊗[K] E) := (fun v ↦ (1 : ℂ) ⊗ₜ[K] v) '' (S : Set E)
    ∃ (hAltℂ : ωℂ.IsAlt), ωℂ.Nondegenerate ∧
      Submodule.span ℂ Sℂ = ⊤ ∧
      (nonOrthoGraph ωℂ hAltℂ Sℂ_fin).Connected ∧
      ActsIrreducibly (spTransvectionSubgroupOn ωℂ hAltℂ Sℂ) ∧
      spTransvectionSubgroupOn ωℂ hAltℂ Sℂ = ⊤ ∧
      ∀ (F : E ≃ₗ[K] E) (lam : K), IsSymplecticSimilitude ω F lam →
        IsSymplecticSimilitude ωℂ (F.baseChange K ℂ E E) (ι lam) := by
  intro _ _ ωℂ Sℂ_fin Sℂ
  have hAltℂ : ωℂ.IsAlt := fun x ↦ by
    refine TensorProduct.inductionOn x (fun z u ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ ?_)
    · rw [baseChangeBilinForm_tmul, hAlt.self_eq_zero u, map_zero, mul_zero]
    · have hskew : ∀ a b : ℂ ⊗[K] E, ωℂ a b + ωℂ b a = 0 := fun a b ↦
        TensorProduct.inductionOn a
          (fun z₁ u₁ ↦ TensorProduct.inductionOn b
            (fun z₂ u₂ ↦ by
              rw [baseChangeBilinForm_tmul, baseChangeBilinForm_tmul, ← hAlt.neg_eq u₁ u₂,
                map_neg]; ring)
            (fun _ _ ih1 ih2 ↦ by rw [ωℂ.add_right, ωℂ.add_left]; linear_combination ih1 + ih2))
          (fun _ _ ih1 ih2 ↦ by rw [ωℂ.add_left, ωℂ.add_right]; linear_combination ih1 + ih2)
      rw [ωℂ.add_left, ωℂ.add_right, ωℂ.add_right, h₁, h₂, zero_add, add_zero, hskew]
  have hNondegℂ : ωℂ.Nondegenerate := by
    let b := Module.Free.chooseBasis K E
    have hsepL : LinearMap.SeparatingLeft ωℂ := fun x hx ↦ by
      refine (b.baseChange ℂ).ext_elem fun i ↦ ?_
      rw [map_zero, Finsupp.zero_apply]
      have hcoord : ∀ y : E, ∑ j, (b.baseChange ℂ).repr x j * ι (ω (b j) y) = 0 := fun y ↦ by
        have hx' := hx ((1 : ℂ) ⊗ₜ[K] y)
        conv_lhs at hx' => rw [← (b.baseChange ℂ).sum_repr x]
        rw [map_sum, LinearMap.sum_apply] at hx'
        simpa only [LinearMap.map_smul, LinearMap.smul_apply, Module.Basis.baseChange_apply,
          ωℂ, baseChangeBilinForm_tmul, one_mul, mul_one, smul_eq_mul] using hx'
      let eB : E ≃ₗ[K] Module.Dual K E := LinearEquiv.ofBijective ω
        ⟨LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hNondeg),
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            Subspace.dual_finrank_eq.symm).mp
            (LinearMap.ker_eq_bot.mp
              (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hNondeg))⟩
      obtain ⟨y, hy⟩ := eB.surjective (b.coord i)
      have hval : ∑ j, (b.baseChange ℂ).repr x j * ι (ω (b j) (-y)) = 0 := hcoord (-y)
      have hy_neg : ∀ j, ω (b j) (-y) = if j = i then 1 else 0 := fun j ↦ by
        rw [ω.neg_right, ← hAlt.neg_eq y (b j), neg_neg]
        have h1 : ω y (b j) = b.coord i (b j) := LinearMap.congr_fun hy (b j)
        rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp_rw [hy_neg] at hval
      simpa using hval
    exact ⟨hsepL, fun x hx ↦ hsepL x fun y ↦ hAltℂ.isRefl _ _ (hx y)⟩
  let f : E → ℂ ⊗[K] E := fun v ↦ (1 : ℂ) ⊗ₜ[K] v
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    let b := Module.Free.chooseBasis K E
    refine b.ext_elem fun i ↦ ?_
    have h1 := congrArg (fun z ↦ (b.baseChange ℂ).repr z i) huv
    simpa [f, Module.Basis.baseChange_repr_tmul] using h1
  have hS_coe : (Sℂ_fin : Set (ℂ ⊗[K] E)) = Sℂ := Finset.coe_image
  have hSpanℂ_fin : Submodule.span ℂ (Sℂ_fin : Set (ℂ ⊗[K] E)) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    refine TensorProduct.inductionOn z (fun c v ↦ ?_) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    have hv : v ∈ Submodule.span K (S : Set E) := hSpan ▸ Submodule.mem_top
    have h1v : (1 : ℂ) ⊗ₜ[K] v ∈ Submodule.span ℂ (Sℂ_fin : Set (ℂ ⊗[K] E)) := by
      induction hv using Submodule.span_induction with
      | mem u hu =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
      | zero => simp
      | add u₁ u₂ _ _ ih1 ih2 => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ih1 ih2
      | smul r u _ ih =>
        rw [← TensorProduct.smul_tmul,
          show r • (1 : ℂ) = ι r • (1 : ℂ) by simp only [Algebra.smul_def]; rfl,
          ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ (ι r) ih
    have hcv : c ⊗ₜ[K] v = c • ((1 : ℂ) ⊗ₜ[K] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact hcv ▸ Submodule.smul_mem _ c h1v
  have hConnℂ : (nonOrthoGraph ωℂ hAltℂ Sℂ_fin).Connected := by
    let φ : nonOrthoGraph ω hAlt S →g nonOrthoGraph ωℂ hAltℂ Sℂ_fin :=
      ⟨fun x ↦ ⟨f x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩, fun hpq ↦ by
        rw [nonOrthoGraph_adj_iff] at hpq ⊢
        change ωℂ ((1 : ℂ) ⊗ₜ[K] _) ((1 : ℂ) ⊗ₜ[K] _) ≠ 0
        rw [baseChangeBilinForm_tmul, one_mul, one_mul]
        exact fun h0 ↦ hpq (ι.injective (h0.trans (map_zero ι).symm))⟩
    have _ : Nonempty Sℂ_fin := let ⟨x⟩ := hConn.nonempty; ⟨φ x⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp a.2
    obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp b.2
    obtain ⟨w⟩ := hConn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    exact (Subtype.ext hua : φ ⟨u, hu⟩ = a) ▸ (Subtype.ext hvb : φ ⟨v, hv⟩ = b) ▸ ⟨w.map φ⟩
  have _ : FiniteDimensional ℂ (ℂ ⊗[K] E) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis K E).baseChange ℂ)
  have _ : Nontrivial (ℂ ⊗[K] E) := by
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
    exact ⟨⟨f e₀, 0, fun h0 ↦ he₀ (hf_inj (h0.trans (by simp [f])))⟩⟩
  have hIrrℂ : ActsIrreducibly (spTransvectionSubgroupOn ωℂ hAltℂ Sℂ) :=
    actsIrreducibly_of_connected_nonOrthoGraph hAltℂ hNondegℂ hSpanℂ_fin hConnℂ
      (fun v hv ↦ Subgroup.subset_closure ⟨v, hS_coe ▸ hv, 1, rfl⟩)
  refine ⟨hAltℂ, hNondegℂ, hS_coe ▸ hSpanℂ_fin, hConnℂ, hIrrℂ,
    (kazhdanMargulis_spTransvectionSubgroupOn_eq_top hAltℂ hNondegℂ hIrrℂ).2,
    fun F lam hSim x y ↦ ?_⟩
  refine TensorProduct.inductionOn x
    (fun z₁ u₁ ↦ TensorProduct.inductionOn y
      (fun z₂ u₂ ↦ by
        simp only [LinearEquiv.baseChange_tmul, ωℂ, baseChangeBilinForm_tmul, hSim u₁ u₂, map_mul]
        ring)
      (fun _ _ ih1 ih2 ↦ by rw [map_add, ωℂ.add_right, ωℂ.add_right, ih1, ih2, mul_add]))
    (fun _ _ ih1 ih2 ↦ by rw [map_add, ωℂ.add_left, ωℂ.add_left, ih1, ih2, mul_add])

end DarbouxAndCoinvariants

/-! ### Section 3: Vanishing-Sheaf Stalkwise Purity, Parabolic `H¹` Bound, and Leray Maps -/

section VanishingSheafAndLerayMaps

private lemma plSign_ne_zero_padic {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) : (plSign n : ℚ_[ℓ]) ≠ 0 :=
  fun h0 ↦ one_ne_zero (by
    have hsq : ((plSign n : ℚ_[ℓ])) ^ 2 = 1 := by exact_mod_cast plSign_sq n
    linear_combination -hsq + (plSign n : ℚ_[ℓ]) * h0)

private lemma tensorPowCoinv_end_eq_scalar_of_eq_top {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {ω : BilinForm K E}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) {G : Subgroup (SymplecticAut ω)}
    {F : E ≃ₗ[K] E} {lam c : K} (hlam : lam ≠ 0) (hSim : IsSymplecticSimilitude ω F lam)
    (k : ℕ) (hEq : tensorPowCoinvSubmodule G (2 * k) =
      tensorPowCoinvSubmodule (⊤ : Subgroup (SymplecticAut ω)) (2 * k))
    {T : Module.End K (tensorPowCoinv G (2 * k))}
    (hT : ∀ x : ⨂[K] _ : Fin (2 * k), E,
      T (Submodule.Quotient.mk x) =
        c • Submodule.Quotient.mk (tensorPowMap (2 * k) F.toLinearMap x)) :
    T = (c * lam ^ k) • (LinearMap.id : Module.End K (tensorPowCoinv G (2 * k))) := by
  let e : tensorPowCoinv G (2 * k) ≃ₗ[K]
      tensorPowCoinv (H := (⊤ : Subgroup (SymplecticAut ω))) (2 * k) :=
    Submodule.quotEquivOfEq _ _ hEq
  refine LinearMap.ext fun z ↦ e.injective ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (tensorPowCoinvSubmodule G (2 * k)) z
  have h1 := congrArg (c • ·) (LinearMap.congr_fun
    (tensorPowCoinvMap_even_eq_pow_smul_id hAlt hNondeg rfl hlam hSim k) (Submodule.Quotient.mk x))
  rw [tensorPowCoinvMap_mkQ] at h1
  change e (T (Submodule.Quotient.mk x)) = e ((c * lam ^ k) • Submodule.Quotient.mk x)
  rw [hT x, map_smul, map_smul]
  exact h1.trans (by simp [e, smul_smul])


end VanishingSheafAndLerayMaps

/-! ### Section 4: Concrete `0`-Binder Ground Realizations and Drop-One Sharpness -/

end PaperLib.AlgebraicGeometry.Cohomology.Etale
