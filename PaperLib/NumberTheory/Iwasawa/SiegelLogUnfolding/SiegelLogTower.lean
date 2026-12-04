/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.SyntomicLogDifferential
public import PaperLib.NumberTheory.Iwasawa.SyntomicExplicitReciprocity
public import PaperLib.NumberTheory.PadicHodge.SyntomicModularDifferential

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genuine $q$-Expansion Siegel–Eisenstein Towers and Coleman Logarithmic Differentials

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module constructs
genuine pro-$p$ Siegel–Eisenstein syntomic towers over formal $q$-expansion filtered Frobenius
modules with nontrivial Hecke $U_p$ operators ($a_m \mapsto a_{pm}$), avoiding Kronecker-delta cusp
indicators and degenerate $U_p = \mathrm{id}$ towers (K. Kato, *Astérisque* **295**, 2004,
§§5–6, Thm. 6.6; R. F. Coleman, *Invent. Math.* **53**, 1979; T. Tsuji, *Invent. Math.* **137**,
1999):

1. **Formal $q$-series $U_p$ operators and $q$-expansion filtered Frobenius modules**: defines
   `heckeUpLinearMap` and `modularTraceUpLinearMap`, certifies non-degeneracy (`≠ c • id` for all
   scalars $c$), builds `qExpansionEigenformModule`, `qExpansionSourceModule`,
   `qExpansionCupPairing`, `qExpansionCuspResidueCupPairing`, and functorial projections
   `qExpansionToEigenformHom`.
2. **Cyclotomic, Steinberg, and Bernoulli $q$-expansion `SiegelEisensteinTower`s**: constructs
   `cyclotomicQExpansionSiegelTower` (with `trace_siegelLogDiff` from
   `heckeUp_sum_smoothedEisensteinTwo` and diamond equivariance from
   `map_smoothedEisensteinTwo_eq_diamond`), `steinbergQExpansionSiegelTower` (from
   `heckeUp_sum_tateCuspSteinbergDlog_smoothedSiegel`), `bernoulliQExpansionSiegelTower`, and
   `eigenformCuspResidueSiegelTower` (landing in 2D `eigenformFilteredModule` over any
   characteristic-zero field), together with the exact nonzero Bernoulli unit-sum formula
   `sum_towerBernoulliDist_units`.
3. **Coleman–Siegel logarithmic differential bridge**: proves
   `formalColemanLog_eq_colemanLogIntegral` and `qDeriv_formalColemanLog_eq_qLogDerivUnit`,
   connecting `smoothedSiegelUnitSeries` / `smoothedSiegelTateUnit` directly to
   `SyntomicExplicitReciprocity.formalColemanLog`, `colemanLogDSeries`, and
   `evalTwist_circularColemanLog_bernoulli`.
-/

public section
noncomputable section

open NumberTheory.SiegelLogResidue NumberTheory.SiegelLogDifferential
open NumberTheory.SyntomicLogKernel NumberTheory.SyntomicModularDifferential
open NumberTheory.Iwasawa.SyntomicExplicitReciprocity
open NumberTheory.Iwasawa.KatoSyntomic.ColemanLogDerivative
open PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta
open scoped BigOperators NumberTheory.SiegelLogResidue.SmoothingPair
open scoped NumberTheory.SiegelLogDifferential NumberTheory.SyntomicLogKernel
open scoped NumberTheory.SyntomicModularDifferential

namespace PaperLib.NumberTheory.Iwasawa.SiegelLogUnfolding

/-! ### 1. Formal $q$-Series $U_p$ Operators and Non-Degeneracy -/

section HeckeUpLinear

/-- $E$-linear Hecke $U_p$ operator $\sum_m a_m q^m \mapsto \sum_m a_{p m} q^m$ on
`PowerSeries E`. -/
@[expose] def heckeUpLinearMap (E : Type*) [Field E] (p : ℕ) :
    PowerSeries E →ₗ[E] PowerSeries E where
  toFun := heckeUp p
  map_add' F G := by
    ext m
    simp only [map_add, coeff_heckeUp]
  map_smul' c F := by
    ext m
    simp only [map_smul, coeff_heckeUp, RingHom.id_apply]

/-- Normalized $E$-linear trace operator $\frac{1}{p} U_p$ on `PowerSeries E`. -/
@[expose] def modularTraceUpLinearMap (E : Type*) [Field E] (p : ℕ) :
    PowerSeries E →ₗ[E] PowerSeries E :=
  (p : E)⁻¹ • heckeUpLinearMap E p

/-- Evaluation of `heckeUpLinearMap` equals `SiegelLogDifferential.heckeUp`. -/
@[simp] theorem heckeUpLinearMap_apply {E : Type*} [Field E] (p : ℕ) (F : PowerSeries E) :
    heckeUpLinearMap E p F = heckeUp p F := rfl

/-- Evaluation of `modularTraceUpLinearMap` equals `SiegelLogDifferential.modularTraceUp`. -/
@[simp] theorem modularTraceUpLinearMap_apply {E : Type*} [Field E] (p : ℕ) (F : PowerSeries E) :
    modularTraceUpLinearMap E p F = modularTraceUp p F := rfl

/-- $m$-th Fourier coefficient of `heckeUpLinearMap E p F` is `coeff (p * m) F`. -/
theorem coeff_heckeUpLinearMap {E : Type*} [Field E] (p : ℕ) (F : PowerSeries E) (m : ℕ) :
    PowerSeries.coeff m (heckeUpLinearMap E p F) = PowerSeries.coeff (p * m) F :=
  coeff_heckeUp p F m

/-- Constant coefficient ($m = 0$) is preserved by `heckeUpLinearMap`. -/
theorem constantCoeff_heckeUpLinearMap {E : Type*} [Field E] (p : ℕ) (F : PowerSeries E) :
    PowerSeries.constantCoeff (heckeUpLinearMap E p F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_heckeUpLinearMap, mul_zero]

/-- Constant coefficient ($m = 0$) is scaled by $p^{-1}$ under `modularTraceUpLinearMap`. -/
theorem constantCoeff_modularTraceUpLinearMap {E : Type*} [Field E] (p : ℕ)
    (F : PowerSeries E) :
    PowerSeries.constantCoeff (modularTraceUpLinearMap E p F) =
      (p : E)⁻¹ * PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, modularTraceUpLinearMap, LinearMap.smul_apply,
    map_smul, smul_eq_mul, coeff_heckeUpLinearMap, mul_zero]

/-- Iterated $r$-fold `heckeUpLinearMap` extracts the $p^r m$-th Fourier coefficient. -/
theorem coeff_iterate_heckeUpLinearMap {E : Type*} [Field E] (p r : ℕ) (F : PowerSeries E)
    (m : ℕ) :
    PowerSeries.coeff m (((heckeUpLinearMap E p)^[r]) F) = PowerSeries.coeff (p ^ r * m) F := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_heckeUpLinearMap, ih]
    congr 1
    ring_nf

/-- Constant coefficient is preserved by every iterate `(heckeUpLinearMap E p)^[r]`. -/
@[simp] theorem constantCoeff_iterate_heckeUpLinearMap {E : Type*} [Field E] (p r : ℕ)
    (F : PowerSeries E) :
    PowerSeries.constantCoeff (((heckeUpLinearMap E p)^[r]) F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_iterate_heckeUpLinearMap, mul_zero]

/-- Action of $U_p$ on the monomial $q^p$: $U_p(q^p) = q$ whenever $1 \le p$. -/
theorem heckeUpLinearMap_X_pow {E : Type*} [Field E] {p : ℕ} (hp : 1 ≤ p) :
    heckeUpLinearMap E p ((PowerSeries.X : PowerSeries E) ^ p) = PowerSeries.X := by
  ext m
  rw [coeff_heckeUpLinearMap, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hiff : p * m = p ↔ m = 1 :=
    ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hp_pos (by simpa using h), fun h ↦ by simp [h]⟩
  simp [hiff]

/-- **Non-Degeneracy of $U_p$**: for every $p \ge 2$ and every scalar $c \in E$,
`heckeUpLinearMap E p ≠ c • LinearMap.id` (and in particular `≠ LinearMap.id`). -/
theorem heckeUpLinearMap_ne_scalar {E : Type*} [Field E] {p : ℕ} (hp : 2 ≤ p) (c : E) :
    heckeUpLinearMap E p ≠ c • LinearMap.id := by
  intro h
  have happ := congrArg (fun f : PowerSeries E →ₗ[E] PowerSeries E ↦
    PowerSeries.coeff 1 (f ((PowerSeries.X : PowerSeries E) ^ p))) h
  rw [heckeUpLinearMap_X_pow (by omega), PowerSeries.coeff_one_X, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, PowerSeries.coeff_X_pow, ite_eq_right (by omega : 1 ≠ p),
    smul_zero] at happ
  exact one_ne_zero happ

/-- **Non-Degeneracy of $\frac{1}{p} U_p$**: in characteristic zero, for every $p \ge 2$ and every
scalar $c \in E$, `modularTraceUpLinearMap E p ≠ c • LinearMap.id`. -/
theorem modularTraceUpLinearMap_ne_scalar {E : Type*} [Field E] [CharZero E] {p : ℕ} (hp : 2 ≤ p)
    (c : E) :
    modularTraceUpLinearMap E p ≠ c • LinearMap.id := by
  intro h
  have happ := congrArg (fun f : PowerSeries E →ₗ[E] PowerSeries E ↦
    PowerSeries.coeff 1 (f ((PowerSeries.X : PowerSeries E) ^ p))) h
  rw [modularTraceUpLinearMap, LinearMap.smul_apply, heckeUpLinearMap_X_pow (by omega),
    map_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, PowerSeries.coeff_X_pow, ite_eq_right (by omega : 1 ≠ p),
    smul_zero] at happ
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)) happ

end HeckeUpLinear

/-! ### 2. $q$-Expansion Filtered Frobenius Modules and Syntomic Cup Pairings -/

section QExpansionFilteredModules

variable (E : Type*) [Field E] [CharZero E]

/-- Target weight-$k$ formal $q$-expansion filtered Frobenius module on
`PowerSeries E × PowerSeries E` with companion Frobenius
$\varphi_2(F_0, F_1) = (-\varepsilon_p p^{k - 1} F_1, F_0 + a_p F_1)$ and holomorphic Hodge
filtration $\mathrm{Fil}^1 = \dots = \mathrm{Fil}^{k - 1} = E[[q]] \times \{0\}$. -/
@[expose] def qExpansionEigenformModule (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    FilteredFrobeniusModule E (PowerSeries E × PowerSeries E) p k where
  frob :=
    let c : E := eps_p * (p : E) ^ (k - 1)
    { toFun := fun v ↦ ((-c) • v.2, v.1 + a_p • v.2)
      map_add' := fun v w ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]; abel)
      map_smul' := fun s v ↦ Prod.ext
        (by
          change (-c) • (s • v.2) = s • ((-c) • v.2)
          rw [smul_smul, smul_smul, mul_comm])
        (by
          change s • v.1 + a_p • (s • v.2) = s • (v.1 + a_p • v.2)
          rw [smul_add, smul_smul, smul_smul, mul_comm a_p s])
      invFun := fun w ↦ (w.2 + (a_p * c⁻¹) • w.1, (-c⁻¹) • w.1)
      left_inv := fun v ↦ by
        have hc : c ≠ 0 :=
          mul_ne_zero heps (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr (NeZero.ne p)))
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [smul_smul, show a_p * c⁻¹ * -c = -a_p by field_simp [hc], neg_smul,
            add_neg_cancel_right]
        · dsimp only
          rw [smul_smul, show -c⁻¹ * -c = 1 by field_simp [hc], one_smul]
      right_inv := fun w ↦ by
        have hc : c ≠ 0 :=
          mul_ne_zero heps (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr (NeZero.ne p)))
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [smul_smul, show -c * -c⁻¹ = 1 by field_simp [hc], one_smul]
        · dsimp only
          rw [smul_smul, show a_p * -c⁻¹ = -(a_p * c⁻¹) by ring, neg_smul,
            add_neg_cancel_right] }
  fil := twoStepFil (LinearMap.ker (LinearMap.snd E (PowerSeries E) (PowerSeries E))) k
  fil_antitone := twoStepFil_antitone _ k
  hodgeProj :=
    { toFun := fun v ↦ (v.1, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm }
  hodgeProj_mem_fil _ := (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr rfl
  hodgeProj_eq_self {x} hx := by
    have hx' : x.2 = 0 := (mem_twoStepFil_iff _ k (by omega) (by omega) x).mp hx
    exact Prod.ext rfl hx'.symm

/-- Eichler–Shimura quadratic relation $\varphi_2^2 - a_p \varphi_2 + \varepsilon_p p^{k - 1} = 0$
on the entire infinite-dimensional $q$-expansion module `qExpansionEigenformModule`. -/
theorem qExpansionEigenformModule_quad_hecke (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (v : PowerSeries E × PowerSeries E) :
    let M := qExpansionEigenformModule E p k hk a_p eps_p heps
    M.frob (M.frob v) - a_p • M.frob v + (eps_p * (p : E) ^ (k - 1)) • v = 0 := by
  intro M
  set c : E := eps_p * (p : E) ^ (k - 1)
  refine Prod.ext ?_ ?_
  · change (-c) • (v.1 + a_p • v.2) - a_p • ((-c) • v.2) + c • v.1 = 0
    rw [smul_add, smul_smul, smul_smul, neg_smul, mul_comm (-c) a_p]
    abel
  · change ((-c) • v.2 + a_p • (v.1 + a_p • v.2)) - a_p • (v.1 + a_p • v.2) + c • v.2 = 0
    rw [neg_smul]
    abel

/-- Automatic syntomic invertibility on `qExpansionEigenformModule` whenever the local crystalline
Euler polynomial $p^{2 j} - a_p p^j + \varepsilon_p p^{k - 1} \ne 0$. -/
theorem isSyntomicInvertible_qExpansionEigenformModule (p k j : ℕ) [NeZero p] (hk : 2 ≤ k)
    (a_p eps_p : E) (heps : eps_p ≠ 0)
    (h_euler : (p : E) ^ (2 * j) - a_p * (p : E) ^ j + eps_p * (p : E) ^ (k - 1) ≠ 0) :
    IsSyntomicInvertible (qExpansionEigenformModule E p k hk a_p eps_p heps) j :=
  isSyntomicInvertible_of_quad_hecke _ j a_p eps_p
    (qExpansionEigenformModule_quad_hecke E p k hk a_p eps_p heps) h_euler

/-- Explicit action of `hodgeProj ∘ crisEulerOp` on holomorphic $q$-series differentials
$(F_0, 0) \in \mathrm{Fil}^1 M_2^{(q)}$: multiplication by the crystalline Euler eigenvalue
$1 - a_p (\varepsilon_p p^{k - 1})^{-1} p^{j - 1}$. -/
theorem qExpansionEigenformModule_hodgeProj_crisEulerOp (p k j : ℕ) [NeZero p] (hk : 2 ≤ k)
    (a_p eps_p : E) (heps : eps_p ≠ 0) (F₀ : PowerSeries E) :
    let M := qExpansionEigenformModule E p k hk a_p eps_p heps
    let detF : E := eps_p * (p : E) ^ (k - 1)
    M.hodgeProj (crisEulerOp M j (F₀, 0)) =
      (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) • (F₀, (0 : PowerSeries E)) := by
  intro M detF
  refine Prod.ext ?_ (by simp [M, qExpansionEigenformModule])
  change F₀ - (p : E) ^ (j - 1) • ((0 : PowerSeries E) + (a_p * detF⁻¹) • F₀) =
    (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) • F₀
  rw [zero_add, smul_smul, sub_smul, one_smul, mul_comm ((p : E) ^ (j - 1))]

/-- Multi-channel weight-$2$ $q$-expansion source module on
`Fin (k - 1) → PowerSeries E × PowerSeries E` with twisted Frobenius
$\varphi_1(g)_i = p^{-i} \varphi_2(g_i)$. -/
@[expose] def qExpansionSourceModule (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    FilteredFrobeniusModule E (Fin (k - 1) → PowerSeries E × PowerSeries E) p 2 where
  frob :=
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    let hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    { toFun := fun g i ↦ ((p : E) ^ i.val)⁻¹ • M₂.frob (g i)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [smul_add]
      map_smul' := fun c _ ↦ funext fun _ ↦ by simp [smul_comm c]
      invFun := fun g i ↦ ((p : E) ^ i.val) • M₂.frob.symm (g i)
      left_inv := fun _ ↦ funext fun i ↦ by simp [smul_smul, pow_ne_zero i.val hpE]
      right_inv := fun _ ↦ funext fun i ↦ by simp [smul_smul, pow_ne_zero i.val hpE] }
  fil :=
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    twoStepFil (Submodule.pi Set.univ fun _ : Fin (k - 1) ↦ M₂.fil ((k : ℤ) - 1)) 2
  fil_antitone := twoStepFil_antitone _ 2
  hodgeProj := (qExpansionEigenformModule E p k hk a_p eps_p heps).hodgeProj.compLeft (Fin (k - 1))
  hodgeProj_mem_fil g :=
    (mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mpr fun i _ ↦
      (qExpansionEigenformModule E p k hk a_p eps_p heps).hodgeProj_mem_fil (g i)
  hodgeProj_eq_self {g} hg :=
    funext fun i ↦ (qExpansionEigenformModule E p k hk a_p eps_p heps).hodgeProj_eq_self
      ((qExpansionEigenformModule E p k hk a_p eps_p heps).fil_antitone (by omega)
        ((mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mp hg i trivial))

/-- Diagonal symmetric-power Frobenius $\varphi_W(w)_i = p^i w_i$ on `Fin (k - 1) → E`. -/
@[expose] def qExpansionWeightFrob (p k : ℕ) : (Fin (k - 1) → E) →ₗ[E] (Fin (k - 1) → E) where
  toFun w i := (p : E) ^ i.val * w i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Genuine $q$-expansion syntomic cup pairing
`qExpansionSourceModule × (Fin (k - 1) → E) → qExpansionEigenformModule`. -/
@[expose] def qExpansionCupPairing (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    SyntomicCupPairing (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps) (qExpansionWeightFrob E p k) where
  cup := LinearMap.mk₂ E (fun g w ↦ ∑ i : Fin (k - 1), w i • g i)
    (fun _ _ _ ↦ by simp [smul_add, Finset.sum_add_distrib])
    (fun c _ _ ↦ by simp [smul_smul, mul_comm c, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_smul, Finset.smul_sum])
  frob_cup g w := by
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    change M₂.frob (∑ i, w i • g i) =
      ∑ i, ((p : E) ^ i.val * w i) • (((p : E) ^ i.val)⁻¹ • M₂.frob (g i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_smul, mul_comm ((p : E) ^ i.val) (w i), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero i.val (Nat.cast_ne_zero.mpr (NeZero.ne p))), mul_one]
  fil_cup {g} w hg := by
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    change ∑ i, w i • g i ∈ M₂.fil ((k : ℤ) - 1)
    exact (M₂.fil _).sum_mem fun i _ ↦ (M₂.fil _).smul_mem (w i)
      ((mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mp hg i trivial)

/-- Functorial `FilteredFrobeniusHom` pushing `qExpansionEigenformModule` down to the
2-dimensional companion `eigenformFilteredModule` along any $E$-linear $q$-series functional
$\psi : E[[q]] \to_E E$. -/
@[expose] def qExpansionToEigenformHom (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (evalQ : PowerSeries E →ₗ[E] E) :
    FilteredFrobeniusHom (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (eigenformFilteredModule E p k hk a_p eps_p heps) where
  toLinearMap :=
    { toFun := fun v ↦ ![evalQ v.1, evalQ v.2]
      map_add' := fun v w ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun s v ↦ by
        ext i
        fin_cases i <;> simp }
  comm_frob v := by
    ext i
    fin_cases i
    · change evalQ ((-(eps_p * (p : E) ^ (k - 1))) • v.2) =
        -(eps_p * (p : E) ^ (k - 1)) * evalQ v.2
      rw [map_smul, smul_eq_mul]
    · change evalQ (v.1 + a_p • v.2) = evalQ v.1 + a_p * evalQ v.2
      rw [map_add, map_smul, smul_eq_mul]
  map_fil i {v} hv := by
    change v ∈ (if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then
        LinearMap.ker (LinearMap.snd E (PowerSeries E) (PowerSeries E)) else ⊥) at hv
    change (![evalQ v.1, evalQ v.2] : Fin 2 → E) ∈ (if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then
        LinearMap.ker (LinearMap.proj (R := E) (φ := fun _ : Fin 2 ↦ E) 1) else ⊥)
    by_cases hi0 : i ≤ 0
    · simp [hi0]
    · by_cases hik : i ≤ (k : ℤ) - 1
      · simp only [hi0, hik, ↓reduceIte, LinearMap.mem_ker, LinearMap.snd_apply] at hv
        simp only [hi0, hik, ↓reduceIte, LinearMap.mem_ker, LinearMap.proj_apply]
        change evalQ v.2 = 0
        rw [hv, map_zero]
      · simp only [hi0, hik, ↓reduceIte, Submodule.mem_bot] at hv
        subst hv
        simp [hi0, hik]
  comm_hodgeProj v := by
    ext i
    fin_cases i
    · rfl
    · change evalQ 0 = 0
      exact map_zero evalQ

/-- Cusp-residue $q$-series functional $\mathrm{coeff}_0 : E[[q]] \to_E E$ as an $E$-linear map. -/
@[expose] def cuspResidueLinearMap : PowerSeries E →ₗ[E] E :=
  PowerSeries.coeff 0

/-- Cusp-residue syntomic cup pairing `qExpansionSourceModule × W → eigenformFilteredModule`
pairing genuine $q$-expansion channels into the 2-dimensional companion eigenform module via
$\mathrm{coeff}_0$. -/
@[expose] def qExpansionCuspResidueCupPairing (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    SyntomicCupPairing (qExpansionSourceModule E p k hk a_p eps_p heps)
      (eigenformFilteredModule E p k hk a_p eps_p heps) (qExpansionWeightFrob E p k) where
  cup := LinearMap.mk₂ E
    (fun g w ↦ (qExpansionToEigenformHom E p k hk a_p eps_p heps
      (cuspResidueLinearMap E)).toLinearMap
        ((qExpansionCupPairing E p k hk a_p eps_p heps).cup g w))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
  frob_cup g w := by
    let φ := qExpansionToEigenformHom E p k hk a_p eps_p heps (cuspResidueLinearMap E)
    let P := qExpansionCupPairing E p k hk a_p eps_p heps
    change (eigenformFilteredModule E p k hk a_p eps_p heps).frob (φ.toLinearMap (P.cup g w)) =
      φ.toLinearMap (P.cup ((qExpansionSourceModule E p k hk a_p eps_p heps).frob g)
        (qExpansionWeightFrob E p k w))
    rw [← φ.comm_frob, P.frob_cup]
  fil_cup {g} w hg :=
    (qExpansionToEigenformHom E p k hk a_p eps_p heps (cuspResidueLinearMap E)).map_fil
      ((k : ℤ) - 1) ((qExpansionCupPairing E p k hk a_p eps_p heps).fil_cup w hg)

/-- Lifting any $E$-linear endomorphism $T$ of `PowerSeries E` componentwise to a
`FilteredFrobeniusHom` on `qExpansionEigenformModule`. -/
@[expose] def qExpansionTargetLiftHom (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (T : PowerSeries E →ₗ[E] PowerSeries E) :
    FilteredFrobeniusHom (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps) where
  toLinearMap := LinearMap.prodMap T T
  comm_frob v := Prod.ext (by simp [qExpansionEigenformModule, map_smul])
    (by simp [qExpansionEigenformModule, map_add, map_smul])
  map_fil i {v} hv := by
    change v ∈ (if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then
        LinearMap.ker (LinearMap.snd E (PowerSeries E) (PowerSeries E)) else ⊥) at hv
    change (T v.1, T v.2) ∈ (if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then
        LinearMap.ker (LinearMap.snd E (PowerSeries E) (PowerSeries E)) else ⊥)
    by_cases hi0 : i ≤ 0
    · simp [hi0]
    · by_cases hik : i ≤ (k : ℤ) - 1
      · simp only [hi0, hik, ↓reduceIte, LinearMap.mem_ker, LinearMap.snd_apply] at hv ⊢
        rw [hv, map_zero]
      · simp only [hi0, hik, ↓reduceIte, Submodule.mem_bot] at hv ⊢
        subst hv
        exact Prod.ext (map_zero T) (map_zero T)
  comm_hodgeProj v := Prod.ext rfl (map_zero T)

/-- Lifting any $E$-linear endomorphism $T$ of `PowerSeries E` channel-and-componentwise to a
`FilteredFrobeniusHom` on `qExpansionSourceModule`. -/
@[expose] def qExpansionSourceLiftHom (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (T : PowerSeries E →ₗ[E] PowerSeries E) :
    FilteredFrobeniusHom (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionSourceModule E p k hk a_p eps_p heps) where
  toLinearMap := (LinearMap.prodMap T T).compLeft (Fin (k - 1))
  comm_frob g := funext fun i ↦ by
    let T₂ := qExpansionTargetLiftHom E p k hk a_p eps_p heps T
    change T₂.toLinearMap (((p : E) ^ i.val)⁻¹ •
        (qExpansionEigenformModule E p k hk a_p eps_p heps).frob (g i)) =
      ((p : E) ^ i.val)⁻¹ •
        (qExpansionEigenformModule E p k hk a_p eps_p heps).frob (T₂.toLinearMap (g i))
    rw [map_smul, T₂.comm_frob]
  map_fil i {g} hg := by
    let T₂ := qExpansionTargetLiftHom E p k hk a_p eps_p heps T
    let S := Submodule.pi Set.univ fun _ : Fin (k - 1) ↦
      (qExpansionEigenformModule E p k hk a_p eps_p heps).fil ((k : ℤ) - 1)
    change g ∈ (if i ≤ 0 then ⊤ else if i ≤ ((2 : ℕ) : ℤ) - 1 then S else ⊥) at hg
    change (fun idx ↦ T₂.toLinearMap (g idx)) ∈
      (if i ≤ 0 then ⊤ else if i ≤ ((2 : ℕ) : ℤ) - 1 then S else ⊥)
    by_cases hi0 : i ≤ 0
    · simp [hi0]
    · by_cases hi1 : i ≤ ((2 : ℕ) : ℤ) - 1
      · simp only [hi0, hi1, ↓reduceIte, S, Submodule.mem_pi, Set.mem_univ, forall_true_left]
          at hg ⊢
        intro idx
        exact T₂.map_fil ((k : ℤ) - 1) (hg idx)
      · simp only [hi0, hi1, ↓reduceIte, Submodule.mem_bot] at hg ⊢
        subst hg
        funext _
        exact Prod.ext (map_zero T) (map_zero T)
  comm_hodgeProj g := funext fun i ↦
    (qExpansionTargetLiftHom E p k hk a_p eps_p heps T).comm_hodgeProj (g i)

/-- Genuine $U_p$ operator on the target $q$-expansion module `qExpansionEigenformModule`. -/
@[expose] def qExpansionHeckeUpTarget (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    FilteredFrobeniusHom (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps) :=
  qExpansionTargetLiftHom E p k hk a_p eps_p heps (heckeUpLinearMap E p)

/-- Genuine $U_p$ operator on the weight-$2$ source $q$-expansion module
`qExpansionSourceModule`. -/
@[expose] def qExpansionHeckeUpSource (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    FilteredFrobeniusHom (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionSourceModule E p k hk a_p eps_p heps) :=
  qExpansionSourceLiftHom E p k hk a_p eps_p heps (heckeUpLinearMap E p)

/-- Normalized trace operator $\frac{1}{p} U_p$ on `qExpansionSourceModule`. -/
@[expose] def qExpansionModularTraceUpSource (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    FilteredFrobeniusHom (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionSourceModule E p k hk a_p eps_p heps) :=
  qExpansionSourceLiftHom E p k hk a_p eps_p heps (modularTraceUpLinearMap E p)

/-- **Non-Degeneracy of Source and Target $U_p$ Morphisms**: for every $p \ge 2$ and $k \ge 2$,
`qExpansionHeckeUpSource ≠ id`, `qExpansionHeckeUpTarget ≠ id`, and
`qExpansionModularTraceUpSource ≠ id` (in fact none equals any scalar multiple of `id`). -/
theorem qExpansionHeckeUp_ne_id {p k : ℕ} [NeZero p] (hp : 2 ≤ p) (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) :
    qExpansionHeckeUpSource E p k hk a_p eps_p heps ≠ FilteredFrobeniusHom.id _ ∧
      qExpansionHeckeUpTarget E p k hk a_p eps_p heps ≠ FilteredFrobeniusHom.id _ ∧
      qExpansionModularTraceUpSource E p k hk a_p eps_p heps ≠ FilteredFrobeniusHom.id _ ∧
      scalarFilteredHom (eigenformFilteredModule E p k hk a_p eps_p heps) (p : E)⁻¹ ≠
        FilteredFrobeniusHom.id _ := by
  let idx0 : Fin (k - 1) := ⟨0, by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlin := congrArg (fun φ ↦
      PowerSeries.coeff 1
        ((φ.toLinearMap (fun _ ↦ ((PowerSeries.X : PowerSeries E) ^ p, 0)) idx0).1)) h
    change PowerSeries.coeff 1 (heckeUpLinearMap E p ((PowerSeries.X : PowerSeries E) ^ p)) =
      PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries E) ^ p) at hlin
    rw [heckeUpLinearMap_X_pow (by omega), PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega : 1 ≠ p)] at hlin
    exact one_ne_zero hlin
  · have hlin := congrArg (fun φ ↦
      PowerSeries.coeff 1 ((φ.toLinearMap (((PowerSeries.X : PowerSeries E) ^ p, 0))).1)) h
    change PowerSeries.coeff 1 (heckeUpLinearMap E p ((PowerSeries.X : PowerSeries E) ^ p)) =
      PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries E) ^ p) at hlin
    rw [heckeUpLinearMap_X_pow (by omega), PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega : 1 ≠ p)] at hlin
    exact one_ne_zero hlin
  · have hlin := congrArg (fun φ ↦
      PowerSeries.coeff 1
        ((φ.toLinearMap (fun _ ↦ ((PowerSeries.X : PowerSeries E) ^ p, 0)) idx0).1)) h
    change PowerSeries.coeff 1 (modularTraceUpLinearMap E p ((PowerSeries.X : PowerSeries E) ^ p)) =
      PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries E) ^ p) at hlin
    rw [modularTraceUpLinearMap, LinearMap.smul_apply, heckeUpLinearMap_X_pow (by omega),
      map_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega : 1 ≠ p)] at hlin
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlin
  · have hlin := congrArg (fun φ ↦ φ.toLinearMap ![1, 0] 0) h
    change (p : E)⁻¹ * 1 = 1 at hlin
    rw [mul_one, inv_eq_one] at hlin
    have hp1 : p = 1 := Nat.cast_injective (hlin.trans Nat.cast_one.symm)
    omega

end QExpansionFilteredModules

/-! ### 3. Fiber Reduction Bridges, Coherent Root Towers, and Cyclotomic/Steinberg Towers -/

section CyclotomicAndSteinbergTowers

/-- Canonical level-$n$ smoothing pair obtained by lifting a base `SmoothingPair N p 1` to any
depth $n \ge 1$. -/
@[expose] def smoothingPairAtLevel {N p : ℕ} (S₁ : SmoothingPair N p 1) :
    ∀ (n : ℕ), 1 ≤ n → SmoothingPair N p n
  | 0, hn => absurd hn (by omega)
  | 1, _ => S₁
  | n + 2, _ => (smoothingPairAtLevel S₁ (n + 1) (Nat.le_add_left 1 n)).liftSucc

/-- One-step lifting identity for `smoothingPairAtLevel`. -/
theorem smoothingPairAtLevel_succ {N p : ℕ} (S₁ : SmoothingPair N p 1) {n : ℕ} (hn : 1 ≤ n) :
    smoothingPairAtLevel S₁ (n + 1) (by omega) = (smoothingPairAtLevel S₁ n hn).liftSucc := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Invariance of `c`, `d`, and `valuationShift` along `smoothingPairAtLevel`. -/
theorem smoothingPairAtLevel_invariants {N p : ℕ} (S₁ : SmoothingPair N p 1) {n : ℕ} (hn : 1 ≤ n) :
    (smoothingPairAtLevel S₁ n hn).c = S₁.c ∧
      (smoothingPairAtLevel S₁ n hn).d = S₁.d ∧
      (smoothingPairAtLevel S₁ n hn).valuationShift = S₁.valuationShift := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m' =>
      have hprev := ih (Nat.le_add_left 1 m')
      rw [smoothingPairAtLevel_succ S₁ (Nat.le_add_left 1 m')]
      exact ⟨hprev.1, hprev.2.1, hprev.2.2⟩

/-- Coherent system of primitive $N p^n$-th roots of unity $(\zeta_n)_{n \ge 0}$ in $E^\times$
satisfying $\zeta_{n + 1}^p = \zeta_n$ across all pro-$p$ tower levels. -/
structure CoherentRootTower (E : Type*) [CommRing E] (N p : ℕ) where
  /-- Primitive $(N p^n)$-th root of unity $\zeta_n \in E^\times$. -/
  zeta : ℕ → Eˣ
  /-- Exact primitivity of $\zeta_n$ of order `towerModulus N p n`. -/
  isPrimitive : ∀ n : ℕ, IsPrimitiveRoot (zeta n : E) (towerModulus N p n)
  /-- Pro-$p$ norm coherence $\zeta_{n + 1}^p = \zeta_n$. -/
  coherent : ∀ n : ℕ, zeta (n + 1) ^ (p : ℤ) = zeta n

/-- Every `CoherentRootTower` satisfies $\zeta_n^{N p^n} = 1$ in $E^\times$. -/
theorem CoherentRootTower.pow_towerModulus_eq_one {E : Type*} [CommRing E] {N p : ℕ}
    (R : CoherentRootTower E N p) (n : ℕ) :
    R.zeta n ^ towerModulus N p n = 1 := by
  ext
  push_cast
  exact (R.isPrimitive n).pow_eq_one

/-- Analytic realization of `CoherentRootTower ℂ N p` via $\zeta_n = \exp(2\pi i / (N p^n))$. -/
@[expose] def complexCoherentRootTower {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    CoherentRootTower ℂ N p where
  zeta n :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (towerModulus N p n : ℂ)))
      (Complex.exp_ne_zero _)
  isPrimitive n := by
    change IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / (towerModulus N p n : ℂ)))
      (towerModulus N p n)
    exact Complex.isPrimitiveRoot_exp _ (towerModulus_pos hN hp n).ne'
  coherent n := by
    apply Units.ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change Complex.exp (2 * Real.pi * Complex.I /
        (towerModulus N p (n + 1) : ℂ)) ^ p =
      Complex.exp (2 * Real.pi * Complex.I / (towerModulus N p n : ℂ))
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [towerModulus_succ]
    push_cast
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hMC : (towerModulus N p n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (towerModulus_pos hN hp n).ne'
    field_simp [hpC, hMC]

/-- Exact integer representative of `diamondStepLift hn v j` modulo $N p^{n + 1}$: since
`v.val + j * (N * p ^ n) < N * p ^ (n + 1)`, no modular wrap occurs. -/
theorem val_diamondStepLift_eq {N p n : ℕ} [NeZero N] [NeZero p] (hn : 1 ≤ n)
    (v : DiamondUnits N p n) (j : Fin p) :
    (((diamondStepLift hn v j : DiamondUnits N p (n + 1)) : ZMod (N * p ^ (n + 1))).val : ℤ) =
      ((v : ZMod (N * p ^ n)).val : ℤ) +
        (j.val : ℤ) * (towerModulus N p n : ℤ) := by
  have hv_lt : (v : ZMod (N * p ^ n)).val < N * p ^ n := ZMod.val_lt (v : ZMod (N * p ^ n))
  have hlt : (v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n) < N * p ^ (n + 1) := by
    calc (v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n)
        < N * p ^ n + j.val * (N * p ^ n) := Nat.add_lt_add_right hv_lt _
      _ = (j.val + 1) * (N * p ^ n) := by ring
      _ ≤ p * (N * p ^ n) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      _ = N * p ^ (n + 1) := by ring
  change (((ZMod.unitOfCoprime ((v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n))
    (coprime_shift_succ_of_one_le hn (ZMod.val_coe_unit_coprime v)) :
      DiamondUnits N p (n + 1)) : ZMod (N * p ^ (n + 1))).val : ℤ) =
    ((v : ZMod (N * p ^ n)).val : ℤ) + (j.val : ℤ) * ((N * p ^ n : ℕ) : ℤ)
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  push_cast
  rfl

/-- Exact bridge reindexing sums over `diamondStepFiber N p n v` as `Finset.range p` sums over
`b + j * N p^n` for any function of the canonical integer representative of $u$. -/
theorem sum_diamondStepFiber_eq_range {M : Type*} [AddCommMonoid M] {N p n : ℕ}
    [NeZero N] [NeZero p] (hn : 1 ≤ n) (v : DiamondUnits N p n) (g : ℤ → M) :
    (∑ u ∈ diamondStepFiber N p n v,
        g (((u : ZMod (N * p ^ (n + 1))).val : ℤ))) =
      ∑ j ∈ Finset.range p,
        g (((v : ZMod (N * p ^ n)).val : ℤ) +
          (j : ℤ) * (towerModulus N p n : ℤ)) := by
  have hfiber : diamondStepFiber N p n v = Finset.univ.image (diamondStepLift hn v) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      have hcard := card_diamondStepFiber_eq N p n hn v
      have hu_mem := (mem_diamondStepFiber_iff N p n v u).mp hu
      let m := (u : ZMod (N * p ^ (n + 1))).val
      have hm_lt : m < (N * p ^ n) * p := by
        have h1 : m < N * p ^ (n + 1) := ZMod.val_lt (u : ZMod (N * p ^ (n + 1)))
        have h2 : N * p ^ (n + 1) = (N * p ^ n) * p := by ring
        omega
      let q := m / (N * p ^ n)
      refine Finset.mem_image.mpr ⟨⟨q, Nat.div_lt_of_lt_mul hm_lt⟩, Finset.mem_univ _, ?_⟩
      have hu_cast : ((diamondStepHom N p n u : DiamondUnits N p n) : ZMod (N * p ^ n)) =
          (v : ZMod (N * p ^ n)) := congrArg Units.val hu_mem
      have hm_cast : (m : ZMod (N * p ^ n)) = (v : ZMod (N * p ^ n)) := by
        have h_u_nat : ((m : ℕ) : ZMod (N * p ^ (n + 1))) = (u : ZMod (N * p ^ (n + 1))) :=
          ZMod.natCast_zmod_val (u : ZMod (N * p ^ (n + 1)))
        have h_hom :
            ZMod.castHom (Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow p (Nat.le_succ n)))
              (ZMod (N * p ^ n)) (u : ZMod (N * p ^ (n + 1))) = (v : ZMod (N * p ^ n)) := hu_cast
        rw [← h_u_nat, map_natCast] at h_hom
        exact h_hom
      have hm_decomp : (v : ZMod (N * p ^ n)).val + q * (N * p ^ n) = m := by
        have hm_mod : m % (N * p ^ n) = (v : ZMod (N * p ^ n)).val := by
          rw [← ZMod.val_natCast (N * p ^ n) m, hm_cast]
        have h_div := Nat.div_add_mod m (N * p ^ n)
        rw [hm_mod, mul_comm (N * p ^ n) q] at h_div
        linarith
      apply Units.ext
      change ((ZMod.unitOfCoprime ((v : ZMod (N * p ^ n)).val + q * (N * p ^ n))
        (coprime_shift_succ_of_one_le hn (ZMod.val_coe_unit_coprime v)) :
          DiamondUnits N p (n + 1)) : ZMod (N * p ^ (n + 1))) = (u : ZMod (N * p ^ (n + 1)))
      rw [ZMod.coe_unitOfCoprime, hm_decomp]
      exact ZMod.natCast_zmod_val (u : ZMod (N * p ^ (n + 1)))
    · rw [Finset.card_image_of_injective _ (diamondStepLift_injective hn v), Finset.card_fin,
        card_diamondStepFiber_eq N p n hn v]
  rw [hfiber, Finset.sum_image (fun _ _ _ _ h ↦ diamondStepLift_injective hn v h)]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    g (((v : ZMod (N * p ^ n)).val : ℤ) + (j : ℤ) * (towerModulus N p n : ℤ)))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [val_diamondStepLift_eq hn v j]

private lemma traceTowerFil_val_apply {E D : Type*} [Field E] [AddCommGroup D] [Module E D]
    {p k : ℕ} (M : FilteredFrobeniusModule E D p k) (N n : ℕ) [NeZero N] [NeZero p]
    (i : ℤ) (η : TowerFil M N (n + 1) i) (v : DiamondUnits N p n) :
    (traceTowerFil M N n i η : TowerSpace D N p n) v =
      ∑ u ∈ diamondStepFiber N p n v, η.1 u := rfl

private lemma diamondTowerFil_val_apply {E D : Type*} [Field E] [AddCommGroup D] [Module E D]
    {p k : ℕ} (M : FilteredFrobeniusModule E D p k) (N n : ℕ) (i : ℤ)
    (a : DiamondUnits N p n) (η : TowerFil M N n i) (v : DiamondUnits N p n) :
    (diamondTowerFil M N n i a η : TowerSpace D N p n) v = η.1 (a⁻¹ * v) := rfl

private lemma iterate_heckeUp_sum {E : Type*} [Field E] (p r : ℕ) (s : Finset ℕ)
    (f : ℕ → PowerSeries E) :
    ∑ j ∈ s, ((heckeUpLinearMap E p)^[r]) (f j) =
      ((heckeUpLinearMap E p)^[r]) (∑ j ∈ s, f j) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ← map_sum, ih]

private lemma iterate_heckeUp_smul {E : Type*} [Field E] (p r : ℕ) (c : E) (F : PowerSeries E) :
    ((heckeUpLinearMap E p)^[r]) (c • F) = c • ((heckeUpLinearMap E p)^[r]) F := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_smul]

/-- **Cyclotomic $q$-Expansion Siegel–Eisenstein Tower**: genuine pro-$p$ `SiegelEisensteinTower`
carrying $p^{-n} U_p^{[2n]}(d\log({}_{c, d} g_{0, v / (N p^n)}))$ across all diamond units
$v \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$, with genuine $U_p \ne \mathrm{id}$ and
`trace_siegelLogDiff` proved directly from `heckeUp_sum_smoothedEisensteinTwo`. -/
@[expose] def cyclotomicQExpansionSiegelTower {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (R : CoherentRootTower E N p) (S₁ : SmoothingPair N p 1) :
    SiegelEisensteinTower (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (qExpansionCupPairing E p k hk a_p eps_p heps) N where
  heckeUpSource := qExpansionHeckeUpSource E p k hk a_p eps_p heps
  heckeUp := qExpansionHeckeUpTarget E p k hk a_p eps_p heps
  siegelLogDiff n :=
    if hn : 1 ≤ n then
      ⟨fun v _ ↦
        (((p : E) ^ n)⁻¹ •
          (((heckeUpLinearMap E p)^[2 * n])
            (tateCuspDlog E (Additive.ofMul
              (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
                ((v : ZMod (N * p ^ n)).val : ℤ))))), 0),
       fun v ↦ (mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mpr fun _ _ ↦
         (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr rfl⟩
    else 0
  trace_siegelLogDiff n hn := by
    have hn1 : 1 ≤ n + 1 := by omega
    apply Subtype.ext
    funext v i
    rw [traceTowerFil_val_apply, mapTowerFil_val_apply, Finset.sum_apply]
    simp only [hn1, hn, ↓reduceDIte]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ u ∈ diamondStepFiber N p n v,
        ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
          (tateCuspDlog E (Additive.ofMul
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
              ((u : ZMod (N * p ^ (n + 1))).val : ℤ)))))) =
        heckeUpLinearMap E p (((p : E) ^ n)⁻¹ • (((heckeUpLinearMap E p)^[2 * n])
          (tateCuspDlog E (Additive.ofMul
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
              ((v : ZMod (N * p ^ n)).val : ℤ))))))
      rw [sum_diamondStepFiber_eq_range hn v (fun b ↦
        ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
          (tateCuspDlog E (Additive.ofMul
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1)) b)))))]
      have hterm : ∀ j ∈ Finset.range p,
          ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
              (tateCuspDlog E (Additive.ofMul
                (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
                  (((v : ZMod (N * p ^ n)).val : ℤ) +
                    (j : ℤ) * (towerModulus N p n : ℤ)))))) =
            ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * n + 1])
              (heckeUp p (smoothedEisensteinTwo (smoothingPairAtLevel S₁ n hn).liftSucc
                (R.zeta (n + 1)) (((v : ZMod (N * p ^ n)).val : ℤ) +
                  (j : ℤ) * (towerModulus N p n : ℤ))))) := by
        intro j _
        rw [smoothingPairAtLevel_succ S₁ hn, (tateCuspDlog_smoothedSiegelTateUnit _ _ _).1,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply]
        rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, iterate_heckeUp_sum,
        heckeUp_sum_smoothedEisensteinTwo (smoothingPairAtLevel S₁ n hn) (R.isPrimitive (n + 1)),
        R.coherent n, iterate_heckeUp_smul, smul_smul,
        show ((p : E) ^ (n + 1))⁻¹ * (p : E) = ((p : E) ^ n)⁻¹ by
          have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
          rw [pow_succ, mul_inv_rev, mul_assoc, mul_comm ((p : E) ^ n)⁻¹, ← mul_assoc,
            inv_mul_cancel₀ hp_ne, one_mul],
        Function.iterate_succ_apply', map_smul, (tateCuspDlog_smoothedSiegelTateUnit _ _ _).1]
    · rw [Prod.snd_sum]
      change (∑ _ ∈ diamondStepFiber N p n v, (0 : PowerSeries E)) = heckeUpLinearMap E p 0
      simp
  eisensteinSym r i := if i.val = r - 1 then 1 else 0
  frob_eisensteinSym r _ _ := funext fun i ↦ by
    change (p : E) ^ i.val * (if i.val = r - 1 then 1 else 0) = (p : E) ^ (r - 1) * _
    by_cases hi : i.val = r - 1 <;> simp [hi]
  heckeUp_cup g r := by
    change (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap
        (∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) • g i) =
      ∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) •
        (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap (g i)
    simp only [map_sum, map_smul]

/-- **Galois–Diamond Equivariance of `cyclotomicQExpansionSiegelTower`** across all units
$a \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ and $n \ge 1$, induced by
`map_smoothedEisensteinTwo_eq_diamond` and `smoothedEisensteinTwo_congr`. -/
theorem cyclotomicQExpansionSiegelTower_diamond_equivariance {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (R : CoherentRootTower E N p) (S₁ : SmoothingPair N p 1) {n : ℕ} (hn : 1 ≤ n)
    (a : DiamondUnits N p n) (σ : E →+* E)
    (hσ_pos : σ (R.zeta n : E) = ((R.zeta n ^ ((a : ZMod (N * p ^ n)).val : ℤ) : Eˣ) : E))
    (v : DiamondUnits N p n) (i : Fin (k - 1)) :
    let T := cyclotomicQExpansionSiegelTower hk a_p eps_p heps R S₁
    PowerSeries.map σ (((T.siegelLogDiff n).1 v i).1) =
      ((diamondTowerFil (qExpansionSourceModule E p k hk a_p eps_p heps) N n 1 a⁻¹
        (T.siegelLogDiff n)).1 v i).1 := by
  intro T
  have hσ_neg : σ (↑(R.zeta n)⁻¹ : E) =
      (↑((R.zeta n ^ ((a : ZMod (N * p ^ n)).val : ℤ))⁻¹ : Eˣ) : E) := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, hσ_pos]
  have hmap_up : ∀ (r : ℕ) (F : PowerSeries E),
      PowerSeries.map σ (((heckeUpLinearMap E p)^[r]) F) =
        ((heckeUpLinearMap E p)^[r]) (PowerSeries.map σ F) := by
    intro r F
    ext m
    rw [PowerSeries.coeff_map, coeff_iterate_heckeUpLinearMap, coeff_iterate_heckeUpLinearMap,
      PowerSeries.coeff_map]
  have hσ_p : σ (((p : E) ^ n)⁻¹) = ((p : E) ^ n)⁻¹ := by
    rw [map_inv₀, map_pow, map_natCast]
  have hmod_eq : (((a : ZMod (N * p ^ n)).val : ℤ) * ((v : ZMod (N * p ^ n)).val : ℤ)) ≡
      (((a * v : DiamondUnits N p n) : ZMod (N * p ^ n)).val : ℤ)
      [ZMOD (towerModulus N p n : ℤ)] := by
    change _ ≡ _ [ZMOD ((N * p ^ n : ℕ) : ℤ)]
    rw [Units.val_mul, ZMod.val_mul]
    rw [← Nat.cast_mul]
    exact_mod_cast (Nat.mod_modEq _ (N * p ^ n)).symm
  rw [diamondTowerFil_val_apply, inv_inv]
  dsimp only [T, cyclotomicQExpansionSiegelTower]
  simp only [hn, ↓reduceDIte, (tateCuspDlog_smoothedSiegelTateUnit _ _ _).1]
  have hsmul_map : ∀ (c : E) (F : PowerSeries E),
      PowerSeries.map σ (c • F) = σ c • PowerSeries.map σ F := fun c F ↦ by
    ext m
    simp only [PowerSeries.coeff_map, map_smul, smul_eq_mul, map_mul]
  rw [hsmul_map, hσ_p, hmap_up,
    map_smoothedEisensteinTwo_eq_diamond (smoothingPairAtLevel S₁ n hn) (R.zeta n) a σ
      hσ_pos hσ_neg ((v : ZMod (N * p ^ n)).val : ℤ)]
  congr 2
  exact smoothedEisensteinTwo_congr (smoothingPairAtLevel S₁ n hn) (R.pow_towerModulus_eq_one n)
    hmod_eq

/-- **Steinberg $K_2$ $q$-Expansion Siegel–Eisenstein Tower**: genuine pro-$p$
`SiegelEisensteinTower` carrying the Tsuji–Kato Steinberg wedge $d\log$ symbol
$p^{-n} U_p^{[2n]}\{ {}_{c,d} g_{0, v / (N p^n)}, {}_{c,d} g_{0, (v + b_0) / (N p^n)} \}$,
with `trace_siegelLogDiff` proved directly from
`SyntomicLogDifferential.heckeUp_sum_tateCuspSteinbergDlog_smoothedSiegel`. -/
@[expose] def steinbergQExpansionSiegelTower {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (R : CoherentRootTower E N p) (S₁ : SmoothingPair N p 1) (b₀ : ℤ) :
    SiegelEisensteinTower (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (qExpansionCupPairing E p k hk a_p eps_p heps) N where
  heckeUpSource := qExpansionHeckeUpSource E p k hk a_p eps_p heps
  heckeUp := qExpansionHeckeUpTarget E p k hk a_p eps_p heps
  siegelLogDiff n :=
    if hn : 1 ≤ n then
      ⟨fun v _ ↦
        (((p : E) ^ n)⁻¹ •
          (((heckeUpLinearMap E p)^[2 * n])
            (tateCuspSteinbergDlog
              (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
                ((v : ZMod (N * p ^ n)).val : ℤ))
              (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
                (((v : ZMod (N * p ^ n)).val : ℤ) + b₀)))), 0),
       fun v ↦ (mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mpr fun _ _ ↦
         (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr rfl⟩
    else 0
  trace_siegelLogDiff n hn := by
    have hn1 : 1 ≤ n + 1 := by omega
    apply Subtype.ext
    funext v i
    rw [traceTowerFil_val_apply, mapTowerFil_val_apply, Finset.sum_apply]
    simp only [hn1, hn, ↓reduceDIte]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ u ∈ diamondStepFiber N p n v,
        ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
          (tateCuspSteinbergDlog
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
              ((u : ZMod (N * p ^ (n + 1))).val : ℤ))
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
              (((u : ZMod (N * p ^ (n + 1))).val : ℤ) + b₀))))) =
        heckeUpLinearMap E p (((p : E) ^ n)⁻¹ • (((heckeUpLinearMap E p)^[2 * n])
          (tateCuspSteinbergDlog
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
              ((v : ZMod (N * p ^ n)).val : ℤ))
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn) (R.zeta n)
              (((v : ZMod (N * p ^ n)).val : ℤ) + b₀)))))
      rw [sum_diamondStepFiber_eq_range hn v (fun b ↦
        ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
          (tateCuspSteinbergDlog
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1)) b)
            (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
              (b + b₀)))))]
      have hterm : ∀ j ∈ Finset.range p,
          ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * (n + 1)])
              (tateCuspSteinbergDlog
                (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
                  (((v : ZMod (N * p ^ n)).val : ℤ) +
                    (j : ℤ) * (towerModulus N p n : ℤ)))
                (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ (n + 1) hn1) (R.zeta (n + 1))
                  ((((v : ZMod (N * p ^ n)).val : ℤ) +
                    (j : ℤ) * (towerModulus N p n : ℤ)) + b₀)))) =
            ((p : E) ^ (n + 1))⁻¹ • (((heckeUpLinearMap E p)^[2 * n + 1])
              (heckeUp p (tateCuspSteinbergDlog
                (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn).liftSucc (R.zeta (n + 1))
                  (((v : ZMod (N * p ^ n)).val : ℤ) +
                    (j : ℤ) * (towerModulus N p n : ℤ)))
                (smoothedSiegelTateUnit (smoothingPairAtLevel S₁ n hn).liftSucc (R.zeta (n + 1))
                  ((((v : ZMod (N * p ^ n)).val : ℤ) + b₀) +
                    (j : ℤ) * (towerModulus N p n : ℤ)))))) := by
        intro j _
        rw [smoothingPairAtLevel_succ S₁ hn, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Function.iterate_succ_apply,
          show ((v : ZMod (N * p ^ n)).val : ℤ) +
              (j : ℤ) * (towerModulus N p n : ℤ) + b₀ =
            (((v : ZMod (N * p ^ n)).val : ℤ) + b₀) +
              (j : ℤ) * (towerModulus N p n : ℤ) by ring]
        rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, iterate_heckeUp_sum,
        heckeUp_sum_tateCuspSteinbergDlog_smoothedSiegel (smoothingPairAtLevel S₁ n hn)
          (R.isPrimitive (n + 1)),
        R.coherent n, iterate_heckeUp_smul, smul_smul,
        show ((p : E) ^ (n + 1))⁻¹ * (p : E) = ((p : E) ^ n)⁻¹ by
          have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
          rw [pow_succ, mul_inv_rev, mul_assoc, mul_comm ((p : E) ^ n)⁻¹, ← mul_assoc,
            inv_mul_cancel₀ hp_ne, one_mul],
        Function.iterate_succ_apply', map_smul]
    · rw [Prod.snd_sum]
      change (∑ _ ∈ diamondStepFiber N p n v, (0 : PowerSeries E)) = heckeUpLinearMap E p 0
      simp
  eisensteinSym r i := if i.val = r - 1 then 1 else 0
  frob_eisensteinSym r _ _ := funext fun i ↦ by
    change (p : E) ^ i.val * (if i.val = r - 1 then 1 else 0) = (p : E) ^ (r - 1) * _
    by_cases hi : i.val = r - 1 <;> simp [hi]
  heckeUp_cup g r := by
    change (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap
        (∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) • g i) =
      ∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) •
        (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap (g i)
    simp only [map_sum, map_smul]

end CyclotomicAndSteinbergTowers

/-! ### 4. Bernoulli Unit-Sum Nonvanishing and Arbitrary-Field $q$-Expansion Towers -/

section BernoulliAndCuspResidueTowers

private lemma sum_periodicBernoulliPoly_two_div {m : ℕ} (hm : 1 ≤ m) :
    (m : ℚ) * ∑ j ∈ Finset.range m, periodicBernoulliPoly 2 ((j : ℚ) / (m : ℚ)) = 1 / 6 := by
  have h := periodicBernoulliPoly_distribution (k := 2) (m := m) (by decide) hm 0
  have h0 : periodicBernoulliPoly 2 (0 : ℚ) = 1 / 6 := by
    change Polynomial.eval (Int.fract (0 : ℚ)) (Polynomial.bernoulli 2) = 1 / 6
    simp only [Int.fract_zero, Polynomial.bernoulli_eval_zero, bernoulli_two]
    norm_num
  rw [h0] at h
  simp only [Nat.reduceSub, pow_one, zero_add] at h
  rwa [Finset.mul_sum]

private lemma sum_moebius_mul_id_eq_prod {M : ℕ} (hM : M ≠ 0) :
    ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (d : ℚ) =
      ∏ q ∈ M.primeFactors, (1 - (q : ℚ)) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (ArithmeticFunction.id : ArithmeticFunction ℚ)
    (ArithmeticFunction.isMultiplicative_id.natCast) hM
  simpa [ArithmeticFunction.id_apply] using h.symm

/-- **Exact Bernoulli Unit-Sum Formula**: summing `towerBernoulliDist N p n 2` over all units
$u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ yields
$\frac{1}{6} \prod_{q \in (N p^n).\mathrm{primeFactors}} (1 - q)$. -/
theorem sum_towerBernoulliDist_units {N p n : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) :
    ∑ u : DiamondUnits N p n,
        towerBernoulliDist N p n 2 ((u : ZMod (N * p ^ n)).val : ℤ) =
      (1 / 6 : ℚ) * ∏ q ∈ (N * p ^ n).primeFactors, (1 - (q : ℚ)) := by
  let M : ℕ := N * p ^ n
  have hM_pos : 0 < M := Nat.mul_pos (NeZero.pos N) (pow_pos hp.pos n)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hM_eq : towerModulus N p n = M := rfl
  let f : ℕ → ℚ := fun a ↦ (M : ℚ) * periodicBernoulliPoly 2 ((a : ℚ) / (M : ℚ))
  have h_units_eq_filter :
      ∑ u : DiamondUnits N p n, towerBernoulliDist N p n 2 ((u : ZMod M).val : ℤ) =
        ∑ a ∈ (Finset.range M).filter (fun a ↦ Nat.Coprime a M), f a := by
    refine Finset.sum_bij (fun u _ ↦ (u : ZMod M).val) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        ZMod.val_coe_unit_coprime u⟩
    · intro u₁ _ u₂ _ h
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (u₁ : ZMod M), ← ZMod.natCast_zmod_val (u₂ : ZMod M), h]
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_lt, ha_cop⟩
      refine ⟨ZMod.unitOfCoprime a ha_cop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha_lt)]
    · intro u _
      change (M : ℚ) ^ (2 - 1) * periodicBernoulliPoly 2 ((((u : ZMod M).val : ℤ) : ℚ) / (M : ℚ)) =
        (M : ℚ) * periodicBernoulliPoly 2 (((u : ZMod M).val : ℚ) / (M : ℚ))
      simp only [Nat.reduceSub, pow_one, Int.cast_natCast]
  have h_moebius_expand :
      ∑ a ∈ (Finset.range M).filter (fun a ↦ Nat.Coprime a M), f a =
        ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
          ∑ a ∈ (Finset.range M).filter (fun a ↦ d ∣ a), f a := by
    have hcop_ind : ∀ a ∈ Finset.range M,
        (if Nat.Coprime a M then f a else 0) =
          ∑ d ∈ M.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℚ) * f a else 0 := by
      intro a _
      have hgcd_div : ∀ d : ℕ, d ∈ M.divisors ∧ d ∣ a ↔ d ∈ (Nat.gcd a M).divisors := by
        intro d
        rw [Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hgcd_ne : Nat.gcd a M ≠ 0 := by
          intro h0
          exact hM_ne (Nat.eq_zero_of_gcd_eq_zero_right h0)
        tauto
      rw [← Finset.sum_filter,
        show M.divisors.filter (fun d ↦ d ∣ a) = (Nat.gcd a M).divisors by
          ext d
          rw [Finset.mem_filter]
          exact hgcd_div d,
        ← Finset.sum_mul]
      have hsum_mu : ∑ d ∈ (Nat.gcd a M).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) =
          if Nat.gcd a M = 1 then 1 else 0 := by
        have hZ : (∑ d ∈ (Nat.gcd a M).divisors, ArithmeticFunction.moebius d : ℤ) =
            if Nat.gcd a M = 1 then 1 else 0 := by
          have hm := congrArg (fun g : ArithmeticFunction ℤ ↦ g (Nat.gcd a M))
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
          exact hm
        exact_mod_cast hZ
      rw [hsum_mu]
      change (if Nat.gcd a M = 1 then f a else 0) = _
      split_ifs <;> simp
    rw [Finset.sum_filter, Finset.sum_congr rfl hcop_ind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have h_div_sum : ∀ d ∈ M.divisors,
      ∑ a ∈ (Finset.range M).filter (fun a ↦ d ∣ a), f a = (1 / 6 : ℚ) * (d : ℚ) := by
    intro d hd
    have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    let q := M / d
    have hq_mul : d * q = M := Nat.mul_div_cancel' hd_dvd
    have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hq_mul.symm ▸ hM_pos)
    have hbij : ∑ a ∈ (Finset.range M).filter (fun a ↦ d ∣ a), f a =
        ∑ j ∈ Finset.range q, f (d * j) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d j⟩
        rw [← hq_mul]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd_pos
      · intro j₁ _ j₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_lt, ⟨j, rfl⟩⟩
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        have hlt : d * j < d * q := hq_mul.symm ▸ Finset.mem_range.mp ha_lt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · intro _ _
        rfl
    rw [hbij]
    have hterm : ∀ j ∈ Finset.range q,
        f (d * j) = (d : ℚ) * ((q : ℚ) * periodicBernoulliPoly 2 ((j : ℚ) / (q : ℚ))) := by
      intro j _
      dsimp only [f]
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hMQ : (M : ℚ) = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq_mul.symm
      rw [hMQ, Nat.cast_mul, mul_div_mul_left _ _ hdQ, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_periodicBernoulliPoly_two_div hq_pos]
    ring
  rw [h_units_eq_filter, h_moebius_expand,
    Finset.sum_congr rfl (fun d hd ↦ by rw [h_div_sum d hd]),
    show ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) * ((1 / 6 : ℚ) * (d : ℚ)) =
      (1 / 6 : ℚ) * ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (d : ℚ) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_moebius_mul_id_eq_prod hM_ne]

/-- **Universal Nonvanishing of the Bernoulli Unit Sum**: for every $N \ge 1$, every prime $p$, and
every depth $n$, $\sum_{u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times}
\mathrm{towerBernoulliDist}\,N\,p\,n\,2\,u \ne 0$. -/
theorem sum_towerBernoulliDist_units_ne_zero {N p n : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) :
    ∑ u : DiamondUnits N p n,
        towerBernoulliDist N p n 2 ((u : ZMod (N * p ^ n)).val : ℤ) ≠ 0 := by
  rw [sum_towerBernoulliDist_units hp]
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_)
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  linarith

/-- **Arbitrary-Field Bernoulli–Siegel $q$-Expansion Tower**: genuine pro-$p$
`SiegelEisensteinTower` over ANY characteristic-zero field $E$ (including $\mathbb{Q}$ and
$p$-adic eigenform fields $K_{f, \mathfrak{p}}$), with pure $U_p \ne \mathrm{id}$ on both source
and target, supported across all units via `towerBernoulliDist N p n 2` and carrying
$U_p^{[n]}(d\log({}_{c, d} g_{0, 1/(N p)}))$. -/
@[expose] def bernoulliQExpansionSiegelTower {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (S₁ : SmoothingPair N p 1) :
    SiegelEisensteinTower (qExpansionSourceModule E p k hk a_p eps_p heps)
      (qExpansionEigenformModule E p k hk a_p eps_p heps)
      (qExpansionCupPairing E p k hk a_p eps_p heps) N where
  heckeUpSource := qExpansionHeckeUpSource E p k hk a_p eps_p heps
  heckeUp := qExpansionHeckeUpTarget E p k hk a_p eps_p heps
  siegelLogDiff n :=
    if 1 ≤ n then
      ⟨fun v _ ↦
        (algebraMap ℚ E (towerBernoulliDist N p n 2 ((v : ZMod (N * p ^ n)).val : ℤ)) •
          (((heckeUpLinearMap E p)^[n])
            (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1)))), 0),
       fun _ ↦ (mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mpr fun _ _ ↦
         (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr rfl⟩
    else 0
  trace_siegelLogDiff n hn := by
    have hn1 : 1 ≤ n + 1 := by omega
    apply Subtype.ext
    funext v i
    rw [traceTowerFil_val_apply, mapTowerFil_val_apply, Finset.sum_apply]
    simp only [hn1, hn, ↓reduceIte]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ u ∈ diamondStepFiber N p n v,
        algebraMap ℚ E (towerBernoulliDist N p (n + 1) 2 ((u : ZMod (N * p ^ (n + 1))).val : ℤ)) •
          (((heckeUpLinearMap E p)^[n + 1])
            (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1))))) =
        heckeUpLinearMap E p
          (algebraMap ℚ E (towerBernoulliDist N p n 2 ((v : ZMod (N * p ^ n)).val : ℤ)) •
            (((heckeUpLinearMap E p)^[n])
              (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1)))))
      rw [sum_diamondStepFiber_eq_range hn v (fun b ↦
        algebraMap ℚ E (towerBernoulliDist N p (n + 1) 2 b) •
          (((heckeUpLinearMap E p)^[n + 1])
            (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1))))),
        ← Finset.sum_smul, ← map_sum,
        towerBernoulliDist_step S₁.level_pos S₁.prime_p (by decide : 1 ≤ 2),
        Function.iterate_succ_apply', map_smul]
    · rw [Prod.snd_sum]
      change (∑ _ ∈ diamondStepFiber N p n v, (0 : PowerSeries E)) = heckeUpLinearMap E p 0
      simp
  eisensteinSym r i := if i.val = r - 1 then 1 else 0
  frob_eisensteinSym r _ _ := funext fun i ↦ by
    change (p : E) ^ i.val * (if i.val = r - 1 then 1 else 0) = (p : E) ^ (r - 1) * _
    by_cases hi : i.val = r - 1 <;> simp [hi]
  heckeUp_cup g r := by
    change (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap
        (∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) • g i) =
      ∑ i : Fin (k - 1), (if i.val = r - 1 then (1 : E) else 0) •
        (qExpansionHeckeUpTarget E p k hk a_p eps_p heps).toLinearMap (g i)
    simp only [map_sum, map_smul]

/-- **Eigenform Cusp-Residue Siegel–Eisenstein Tower**: genuine $q$-expansion source module
`qExpansionSourceModule` with nontrivial `heckeUpSource = (1/p) U_p ≠ id` paired via cusp residue
`coeff_0` into the 2-dimensional companion `eigenformFilteredModule` (with nontrivial
`heckeUp = p⁻¹ • id ≠ id`), ready to wire directly into `EtaleSyntomicBridge`. -/
@[expose] def eigenformCuspResidueSiegelTower {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (S₁ : SmoothingPair N p 1) :
    SiegelEisensteinTower (qExpansionSourceModule E p k hk a_p eps_p heps)
      (eigenformFilteredModule E p k hk a_p eps_p heps)
      (qExpansionCuspResidueCupPairing E p k hk a_p eps_p heps) N where
  heckeUpSource := qExpansionModularTraceUpSource E p k hk a_p eps_p heps
  heckeUp := scalarFilteredHom (eigenformFilteredModule E p k hk a_p eps_p heps) (p : E)⁻¹
  siegelLogDiff n :=
    if 1 ≤ n then
      ⟨fun v _ ↦
        ((((p : E) ^ n)⁻¹ *
          algebraMap ℚ E (towerBernoulliDist N p n 2 ((v : ZMod (N * p ^ n)).val : ℤ))) •
            (((heckeUpLinearMap E p)^[n])
              (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1)))), 0),
       fun _ ↦ (mem_twoStepFil_iff _ 2 (by omega) (by omega) _).mpr fun _ _ ↦
         (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr rfl⟩
    else 0
  trace_siegelLogDiff n hn := by
    have hn1 : 1 ≤ n + 1 := by omega
    apply Subtype.ext
    funext v i
    rw [traceTowerFil_val_apply, mapTowerFil_val_apply, Finset.sum_apply]
    simp only [hn1, hn, ↓reduceIte]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ u ∈ diamondStepFiber N p n v,
        (((p : E) ^ (n + 1))⁻¹ *
          algebraMap ℚ E
            (towerBernoulliDist N p (n + 1) 2 ((u : ZMod (N * p ^ (n + 1))).val : ℤ))) •
            (((heckeUpLinearMap E p)^[n + 1])
              (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1))))) =
        modularTraceUpLinearMap E p
          ((((p : E) ^ n)⁻¹ *
            algebraMap ℚ E (towerBernoulliDist N p n 2 ((v : ZMod (N * p ^ n)).val : ℤ))) •
              (((heckeUpLinearMap E p)^[n])
                (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1)))))
      rw [sum_diamondStepFiber_eq_range hn v (fun b ↦
        (((p : E) ^ (n + 1))⁻¹ * algebraMap ℚ E (towerBernoulliDist N p (n + 1) 2 b)) •
          (((heckeUpLinearMap E p)^[n + 1])
            (tateCuspDlog E (Additive.ofMul (smoothedSiegelTateUnit S₁ 1 1))))),
        ← Finset.sum_smul, ← Finset.mul_sum, ← map_sum,
        towerBernoulliDist_step S₁.level_pos S₁.prime_p (by decide : 1 ≤ 2),
        modularTraceUpLinearMap, LinearMap.smul_apply, map_smul, Function.iterate_succ_apply',
        smul_smul, pow_succ, mul_inv_rev]
      congr 1
      ring
    · rw [Prod.snd_sum]
      change (∑ _ ∈ diamondStepFiber N p n v, (0 : PowerSeries E)) = modularTraceUpLinearMap E p 0
      rw [Finset.sum_const_zero, map_zero]
  eisensteinSym r i := if i.val = r - 1 then 1 else 0
  frob_eisensteinSym r _ _ := funext fun i ↦ by
    change (p : E) ^ i.val * (if i.val = r - 1 then 1 else 0) = (p : E) ^ (r - 1) * _
    by_cases hi : i.val = r - 1 <;> simp [hi]
  heckeUp_cup g r := by
    let w : Fin (k - 1) → E := fun i ↦ if i.val = r - 1 then 1 else 0
    change (p : E)⁻¹ •
        (qExpansionToEigenformHom E p k hk a_p eps_p heps (cuspResidueLinearMap E)).toLinearMap
          (∑ i : Fin (k - 1), w i • g i) =
      (qExpansionToEigenformHom E p k hk a_p eps_p heps (cuspResidueLinearMap E)).toLinearMap
        (∑ i : Fin (k - 1), w i •
          (qExpansionModularTraceUpSource E p k hk a_p eps_p heps).toLinearMap g i)
    rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_comm (p : E)⁻¹ (w i)]
    congr 1
    ext idx
    fin_cases idx
    · change (p : E)⁻¹ * PowerSeries.coeff 0 (g i).1 =
        PowerSeries.coeff 0 (modularTraceUpLinearMap E p (g i).1)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_modularTraceUpLinearMap]
    · change (p : E)⁻¹ * PowerSeries.coeff 0 (g i).2 =
        PowerSeries.coeff 0 (modularTraceUpLinearMap E p (g i).2)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_modularTraceUpLinearMap]

/-- **Exact Nonzero Cusp-Trace Sum of `eigenformCuspResidueSiegelTower`**: summing the holomorphic
coordinate over all units $u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ equals
$p^{-n} \cdot \nu_{c, d} \cdot \frac{1}{6}\prod_{q \mid N p^n}(1 - q) \ne 0$. -/
theorem eigenformCuspResidueSiegelTower_cuspTrace_sum {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (S₁ : SmoothingPair N p 1) {n j : ℕ} (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    let T := eigenformCuspResidueSiegelTower hk a_p eps_p heps S₁
    let P := qExpansionCuspResidueCupPairing E p k hk a_p eps_p heps
    (∑ u : DiamondUnits N p n, (P.cup ((T.siegelLogDiff n).1 u) (T.eisensteinSym j)) 0) =
        ((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) *
          algebraMap ℚ E ((1 / 6 : ℚ) * ∏ q ∈ (N * p ^ n).primeFactors, (1 - (q : ℚ))) ∧
      (∑ u : DiamondUnits N p n, (P.cup ((T.siegelLogDiff n).1 u) (T.eisensteinSym j)) 0) ≠ 0 := by
  intro T P
  let idx : Fin (k - 1) := ⟨j - 1, by omega⟩
  have hterm : ∀ u : DiamondUnits N p n,
      (P.cup ((T.siegelLogDiff n).1 u) (T.eisensteinSym j)) 0 =
        ((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) *
          algebraMap ℚ E (towerBernoulliDist N p n 2 ((u : ZMod (N * p ^ n)).val : ℤ)) := by
    intro u
    dsimp only [T, P, eigenformCuspResidueSiegelTower, qExpansionCuspResidueCupPairing,
      qExpansionToEigenformHom, qExpansionCupPairing, cuspResidueLinearMap]
    change PowerSeries.coeff 0 (∑ i : Fin (k - 1),
        (if i.val = j - 1 then (1 : E) else 0) •
          ((eigenformCuspResidueSiegelTower hk a_p eps_p heps S₁).siegelLogDiff n).1 u i).1 = _
    rw [Finset.sum_eq_single idx]
    · simp only [idx, ↓reduceIte, one_smul]
      dsimp only [eigenformCuspResidueSiegelTower]
      simp only [hn, ↓reduceIte, map_smul, smul_eq_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_iterate_heckeUpLinearMap, (tateCuspDlog_smoothedSiegelTateUnit S₁ 1 1).1,
        constantCoeff_smoothedEisensteinTwo]
      ring
    · intro i _ hi
      have hne : i.val ≠ j - 1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ idx) h
  have hsum :
      (∑ u : DiamondUnits N p n, (P.cup ((T.siegelLogDiff n).1 u) (T.eisensteinSym j)) 0) =
        ((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) *
          algebraMap ℚ E ((1 / 6 : ℚ) * ∏ q ∈ (N * p ^ n).primeFactors, (1 - (q : ℚ))) := by
    rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), ← Finset.mul_sum, ← map_sum,
      sum_towerBernoulliDist_units S₁.prime_p]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hp_ne : ((p : E) ^ n)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  have hval_ne : (S₁.valuationShift : E) ≠ 0 := Int.cast_ne_zero.mpr S₁.valuationShift_pos.ne'
  have hprod_ne : algebraMap ℚ E
      ((1 / 6 : ℚ) * ∏ q ∈ (N * p ^ n).primeFactors, (1 - (q : ℚ))) ≠ 0 := by
    rw [← sum_towerBernoulliDist_units S₁.prime_p]
    exact (map_ne_zero_iff (algebraMap ℚ E) (algebraMap ℚ E).injective).mpr
      (sum_towerBernoulliDist_units_ne_zero S₁.prime_p)
  exact mul_ne_zero (mul_ne_zero hp_ne hval_ne) hprod_ne

end BernoulliAndCuspResidueTowers

/-! ### 5. Coleman–Siegel Logarithmic Differential Bridge to `SyntomicExplicitReciprocity` -/

section ColemanSiegelBridge

/-- Exact equality between `SiegelLogDifferential.qLogDerivUnit` and
`PowerSeries.X * colemanDlog` on every unit $U \in R[[q]]^\times$. -/
theorem qLogDerivUnit_eq_X_mul_colemanDlog {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) :
    qLogDerivUnit U = PowerSeries.X * colemanDlog U := by
  change (↑U⁻¹ : PowerSeries R) * (PowerSeries.X * PowerSeries.derivative (↑U : PowerSeries R)) =
    PowerSeries.X * ((↑U⁻¹ : PowerSeries R) * PowerSeries.derivative (↑U : PowerSeries R))
  ring

/-- **Formal Coleman Logarithm equals Formal Coleman Integral of $q\frac{d}{dq}\log U$**:
for every $U \in \mathbb{Q}[[q]]^\times$, `formalColemanLog (Additive.ofMul U)` coincides
identically with `colemanLogIntegral (qLogDerivUnit U)`. -/
theorem formalColemanLog_eq_colemanLogIntegral (U : (PowerSeries ℚ)ˣ) :
    formalColemanLog (Additive.ofMul U) = colemanLogIntegral (qLogDerivUnit U) := by
  ext m
  rw [coeff_formalColemanLog, coeff_colemanLogIntegral]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [qLogDerivUnit_eq_X_mul_colemanDlog, PowerSeries.coeff_succ_X_mul]

/-- **Fundamental Differential Recovery**: applying $q \frac{d}{dq}$ to `formalColemanLog` recovers
`qLogDerivUnit U` identically on every unit $U \in \mathbb{Q}[[q]]^\times$. -/
theorem qDeriv_formalColemanLog_eq_qLogDerivUnit (U : (PowerSeries ℚ)ˣ) :
    qDeriv (formalColemanLog (Additive.ofMul U)) = qLogDerivUnit U := by
  rw [formalColemanLog_eq_colemanLogIntegral]
  exact qDeriv_colemanLogIntegral_of_constantCoeff_zero (constantCoeff_qLogDerivUnit U)

/-- **Siegel–Tate–Coleman Logarithmic Differential Compatibility**: on any $(c, d)$-smoothed
Siegel unit over $\mathbb{Q}$, $q\frac{d}{dq}(\log_{\mathrm{Col}}(U_{c, d})) + \nu_{c, d}$
simultaneously matches `tateCuspDlog` of `smoothedSiegelTateUnit`, `smoothedEisensteinTwo`, and
the Coleman $D$-series / circular Bernoulli moments of `SyntomicExplicitReciprocity`. -/
theorem siegelUnit_tateCuspDlog_colemanLog_compat {N p n : ℕ} (S : SmoothingPair N p n)
    (ζ : ℚˣ) (b : ℤ) {D : Type*} [AddCommGroup D] [Module ℚ D] (v : D)
    {j : ℕ} (hj : 1 ≤ j) (c : ℕ) [NeZero c] :
    PowerSeries.C (S.valuationShift : ℚ) +
        qDeriv (formalColemanLog (Additive.ofMul (smoothedSiegelUnitSeries S ζ b))) =
      tateCuspDlog ℚ (Additive.ofMul (smoothedSiegelTateUnit S ζ b)) ∧
    PowerSeries.C (S.valuationShift : ℚ) +
        qDeriv (formalColemanLog (Additive.ofMul (smoothedSiegelUnitSeries S ζ b))) =
      smoothedEisensteinTwo S ζ b ∧
    NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries.evalTwist ℚ D j
        (colemanLogDSeries D (smoothedSiegelUnitSeries S ζ b) v) =
      coatesWilesHom ℚ j (Additive.ofMul (smoothedSiegelUnitSeries S ζ b)) • v ∧
    NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries.evalTwist ℚ D 1
        (colemanLogDSeries D (circularColemanUnit c) v) =
      (-NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep.katoBernoulli1 c (0 : ZMod N)) •
        v ∧
    NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries.evalTwist ℚ D 2
        (colemanLogDSeries D (circularColemanUnit c) v) =
      ((1 / 2 : ℚ) *
        NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep.katoSiegelBernoulli2 c
          (0 : ZMod N)) • v := by
  have hdlog : PowerSeries.C (S.valuationShift : ℚ) +
      qDeriv (formalColemanLog (Additive.ofMul (smoothedSiegelUnitSeries S ζ b))) =
      tateCuspDlog ℚ (Additive.ofMul (smoothedSiegelTateUnit S ζ b)) := by
    rw [qDeriv_formalColemanLog_eq_qLogDerivUnit]
    rfl
  obtain ⟨hcirc1, hcirc2, _⟩ := evalTwist_circularColemanLog_bernoulli c N v
  exact ⟨hdlog, hdlog.trans (tateCuspDlog_smoothedSiegelTateUnit S ζ b).1,
    evalTwist_colemanLogDSeries hj (smoothedSiegelUnitSeries S ζ b) v, hcirc1, hcirc2⟩

end ColemanSiegelBridge

end PaperLib.NumberTheory.Iwasawa.SiegelLogUnfolding
