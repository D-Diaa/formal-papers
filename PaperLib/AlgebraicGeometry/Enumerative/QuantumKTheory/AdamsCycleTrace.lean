/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import Mathlib.Algebra.DualNumber
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Adams Operations, Filtered λ-Algebras, Cycle-Index Traces, and Unipotent Horn Expansions

Reusable algebraic infrastructure for Adams operations on commutative $\mathbb{Q}$-algebras,
filtered convergent $\lambda$-algebras, symmetric-group cycle-index traces, and unipotent
elementary fraction expansions, proved `sorry`-free under standard Lean axioms:

1. **Wilkerson-type equivalence**: `PaperLib.PreLambdaRing.ofAdams` constructs a `PreLambdaRing R`
   from a family $\psi : \mathbb{N} \to (R \to+* R)$ with $\psi_1 = \mathrm{id}_R$, recovering
   $\psi_n$ as `adamsOp n` ($n \ge 1$) and `IsAdamsLambdaRing R` when
   $\psi_m \circ \psi_n = \psi_{m n}$. Canonical instances are provided on $\mathbb{Q}$, Novikov
   power series $\Lambda\llbracket Q \rrbracket$ (specializing to $\mathbb{Q}\llbracket t
   \rrbracket$), and completed symmetric functions `MvPowerSeries ℕ+ ℚ`
   ($\mathbb{Q}\llbracket p_1, p_2, \dots \rrbracket$).
2. **Filtered $\lambda$-algebras, nilpotent exponentials, and Möbius inversion**: predicates
   `PaperLib.Ideal.IsMultIdealFiltration`, `PaperLib.Ideal.IsAdamsFiltered`, and
   `PaperLib.Ideal.IsAdamsConvergent`, a graded sufficiency theorem verified on
   `PaperLib.Ideal.powerSeriesOrder` and `PaperLib.Ideal.weightedIdeal`, separation witnesses,
   mutually inverse `PaperLib.Ideal.nilpExp` / `PaperLib.Ideal.nilpLog` on nilpotent ideals, and
   cutoff-independent Dirichlet–Möbius inversion and Adams shift identity for
   `PaperLib.PreLambdaRing.adamsDivisorSum`.
3. **Symmetric-group cycle-index trace & Pólya–Plethystic identity**:
   `PaperLib.Equiv.Perm.adamsCycleTrace` via `Equiv.Perm.fullCycleType` (without `[DecidableEq α]`),
   proved via an explicit cycle-decomposition bijection on `Equiv.Perm (Fin (n + 1))` to have
   generating series equal to `PowerSeries.plethysticExpWith`.
4. **Unipotent elementary fraction expansion**: `PaperLib.AlgebraicGeometry.unipotentHornSeries`
   inverts $1 - q \zeta L$ over any commutative ring when $(1 - q \zeta)\,\mathrm{inv} = 1$ and
   $(L - 1)^N = 0$.

## Main definitions

- `PaperLib.PreLambdaRing.ofAdams`, `PaperLib.PreLambdaRing.novikovAdamsHom`,
  `PaperLib.PreLambdaRing.instPreLambdaRingRat`,
  `PaperLib.PreLambdaRing.instPreLambdaRingPowerSeries`,
  `PaperLib.PreLambdaRing.symmAdamsHom`,
  `PaperLib.PreLambdaRing.instPreLambdaRingMvPowerSeriesPNat`
- `PaperLib.Ideal.IsMultIdealFiltration`, `PaperLib.Ideal.IsAdamsFiltered`,
  `PaperLib.Ideal.IsAdamsConvergent`, `PaperLib.Ideal.powerSeriesOrder`,
  `PaperLib.Ideal.pnatWeight`, `PaperLib.Ideal.weightedIdeal`, `PaperLib.Ideal.nilpExp`,
  `PaperLib.Ideal.nilpLog`, `PaperLib.PreLambdaRing.adamsDivisorSum`,
  `PaperLib.PreLambdaRing.adamsMoebiusSum`
- `PaperLib.Equiv.Perm.adamsCycleTrace`
- `PaperLib.AlgebraicGeometry.unipotentHornSeries`

## Main results

- `PaperLib.PreLambdaRing.adamsOp_ofAdams`, `PaperLib.PreLambdaRing.isAdamsLambdaRing_ofAdams`,
  `PaperLib.PreLambdaRing.instIsAdamsLambdaRingRat`,
  `PaperLib.PreLambdaRing.instIsAdamsLambdaRingPowerSeries`,
  `PaperLib.PreLambdaRing.instIsAdamsLambdaRingMvPowerSeriesPNat`
- `PaperLib.Ideal.isAdamsConvergent_of_graded`,
  `PaperLib.Ideal.isAdamsConvergent_powerSeriesOrder`,
  `PaperLib.Ideal.isAdamsConvergent_weightedIdeal`, `PaperLib.Ideal.nilpExp_add`,
  `PaperLib.Ideal.nilpLog_nilpExp`, `PaperLib.Ideal.nilpExp_nilpLog`,
  `PaperLib.PreLambdaRing.exists_cutoff_adamsDivisorSum_inv`,
  `PaperLib.PreLambdaRing.inv_natCast_smul_adamsOp_adamsDivisorSum`
- `PaperLib.Equiv.Perm.fullCycleType_sumCongr`, `PaperLib.Equiv.Perm.cycleIndex_eq_subst_exp`,
  `PaperLib.Equiv.Perm.adamsCycleTrace_generatingSeries_eq_plethysticExpWith`
- `PaperLib.AlgebraicGeometry.one_sub_mul_unipotentHornSeries`,
  `PaperLib.AlgebraicGeometry.one_sub_mul_unipotentHornSeries_eq_one`,
  `PaperLib.AlgebraicGeometry.isUnit_one_sub_mul_of_unipotent`,
  `PaperLib.AlgebraicGeometry.unipotentHornSeries_eq_of_le`

## References

- M. F. Atiyah and D. O. Tall, *Group representations, $\lambda$-rings and the $J$-homomorphism*,
  Topology **8** (1969), 253–297, DOI:10.1016/0040-9383(69)90015-9.
- T. Coates and A. Givental, *Quantum Riemann–Roch, Lefschetz and Serre*,
  Ann. of Math. (2) **165** (2007), 15–53, DOI:10.4007/annals.2007.165.15.
- D. Knutson, *$\lambda$-Rings and the Representation Theory of the Symmetric Group*,
  Lecture Notes in Mathematics **308**, Springer, 1973.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
  Oxford University Press, 1995, DOI:10.1093/oso/9780198534891.001.0001.
- C. Wilkerson, *Lambda-rings, binomial domains, and vector bundles over $\mathbb{C}P(\infty)$*,
  Comm. Algebra **10** (1982), 311–328, DOI:10.1080/00927878208822717.

## Tags

lambda-ring, Adams operations, ideal filtration, nilpotent exponential, cycle index, plethystic
exponential, quantum K-theory
-/

public section

open scoped PowerSeries

/-! ## Section 1: Wilkerson-Type Equivalence and Canonical Adams λ-Rings -/

namespace PaperLib.PreLambdaRing

open _root_.PreLambdaRing

section OfAdams
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Logarithmic generating series $\sum_{k \ge 1} \frac{(-1)^{k - 1}}{k}\psi_k(x) t^k$. -/
noncomputable def adamsLogSeries (ψ : ℕ → R →+* R) (x : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else
    ((-1 : R) ^ (k - 1) * algebraMap ℚ R (1 / (k : ℚ))) * ψ k x
@[simp, grind =] theorem coeff_adamsLogSeries (ψ : ℕ → R →+* R) (x : R) (k : ℕ) :
    PowerSeries.coeff k (adamsLogSeries ψ x) = if k = 0 then 0 else
      ((-1 : R) ^ (k - 1) * algebraMap ℚ R (1 / (k : ℚ))) * ψ k x := PowerSeries.coeff_mk k _
@[simp, grind =] theorem constantCoeff_adamsLogSeries (ψ : ℕ → R →+* R) (x : R) :
    PowerSeries.constantCoeff (adamsLogSeries ψ x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_adamsLogSeries, ite_eq_left rfl]
theorem adamsLogSeries_add (ψ : ℕ → R →+* R) (x y : R) :
    adamsLogSeries ψ (x + y) = adamsLogSeries ψ x + adamsLogSeries ψ y := by
  ext k; simp only [map_add, coeff_adamsLogSeries]; split_ifs <;> simp [mul_add]

/-- Construct a `PreLambdaRing` on a commutative $\mathbb{Q}$-algebra from a family
$\psi : \mathbb{N} \to (R \to+* R)$ with $\psi_1 = \mathrm{id}_R$ via
$\lambda_t(x) = \exp\bigl(\sum_{k \ge 1} \frac{(-1)^{k - 1}}{k} \psi_k(x) t^k\bigr)$. -/
@[expose, instance_reducible]
noncomputable def ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R) : PreLambdaRing R where
  lambda n x := PowerSeries.coeff n ((PowerSeries.exp R).subst (adamsLogSeries ψ x))
  lambda_zero x := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_subst_exp (constantCoeff_adamsLogSeries ψ x)]
  lambda_one x := by
    rw [PowerSeries.coeff_one_subst (constantCoeff_adamsLogSeries ψ x), PowerSeries.coeff_exp]
    simp [h1]
  lambda_add n x y := by
    rw [adamsLogSeries_add, PowerSeries.subst_exp_add (constantCoeff_adamsLogSeries ψ x)
      (constantCoeff_adamsLogSeries ψ y), PowerSeries.coeff_mul]
/-- Explicit $\lambda$-operation formula for `PaperLib.PreLambdaRing.ofAdams ψ h1`. -/
theorem lambda_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R) (n : ℕ) (x : R) :
    @lambda R _ (ofAdams ψ h1) n x =
      PowerSeries.coeff n ((PowerSeries.exp R).subst (adamsLogSeries ψ x)) := rfl
/-- Total $\lambda$-series of `PaperLib.PreLambdaRing.ofAdams ψ h1`. -/
theorem lambdaSeries_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R) (x : R) :
    @lambdaSeries R _ (ofAdams ψ h1) x = (PowerSeries.exp R).subst (adamsLogSeries ψ x) := by
  ext n; rw [@coeff_lambdaSeries R _ (ofAdams ψ h1)]; rfl
/-- Signed $\lambda$-series of `ofAdams ψ h1`:
$\tilde{\lambda}_t(x) = \exp\bigl(-\sum_{k \ge 1} \frac{\psi_k(x)}{k} t^k\bigr)$. -/
theorem signedLambdaSeries_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R) (x : R) :
    @signedLambdaSeries R _ (ofAdams ψ h1) x =
      (PowerSeries.exp R).subst (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (-ψ k x)) := by
  have hsubst : PowerSeries.HasSubst (adamsLogSeries ψ x) :=
    .of_constantCoeff_zero' (constantCoeff_adamsLogSeries ψ x)
  have hneg : PowerSeries.HasSubst ((-1 : R) • (PowerSeries.X : PowerSeries R)) :=
    .of_constantCoeff_zero' (by rw [neg_one_smul, map_neg, PowerSeries.constantCoeff_X, neg_zero])
  have hinner : PowerSeries.rescale (-1 : R) (adamsLogSeries ψ x) =
      PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (-ψ k x) := by
    ext k; rw [PowerSeries.coeff_rescale, coeff_adamsLogSeries, PowerSeries.coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hsign : (-1 : R) ^ (m + 1) * (-1 : R) ^ m = -1 := by
        rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [ite_eq_right hk, Nat.add_sub_cancel, Algebra.smul_def, one_div]
      linear_combination algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * ψ (m + 1) x * hsign
  have hs : @signedLambdaSeries R _ (ofAdams ψ h1) x =
      PowerSeries.rescale (-1 : R) (@lambdaSeries R _ (ofAdams ψ h1) x) := by
    ext n; rw [@coeff_signedLambdaSeries R _ (ofAdams ψ h1), PowerSeries.coeff_rescale,
      @coeff_lambdaSeries R _ (ofAdams ψ h1)]
  rw [hs, lambdaSeries_ofAdams, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hsubst hneg, ← PowerSeries.rescale_eq_subst, hinner]
/-- Adams generating series of `ofAdams ψ h1` recovers $\sum_{k \ge 1} \psi_k(x) t^k$. -/
theorem adamsSeries_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R) (x : R) :
    @adamsSeries R _ (ofAdams ψ h1) x = PowerSeries.mk fun k ↦ if k = 0 then 0 else ψ k x := by
  let h : PowerSeries R := PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (-ψ k x)
  have hh0 : PowerSeries.constantCoeff h = 0 := by simp [h]
  have hsl : @signedLambdaSeries R _ (ofAdams ψ h1) x = (PowerSeries.exp R).subst h :=
    signedLambdaSeries_ofAdams ψ h1 x
  have hld : PowerSeries.logDeriv (@signedLambdaSeries R _ (ofAdams ψ h1) x) =
      PowerSeries.mk fun k ↦ -ψ (k + 1) x := by
    rw [PowerSeries.logDeriv_def, hsl, PowerSeries.logOf_subst_exp hh0]
    exact PowerSeries.derivative_mk_inv_smul (fun k ↦ -ψ k x)
  have hmul : @signedLambdaSeries R _ (ofAdams ψ h1) x * @adamsSeries R _ (ofAdams ψ h1) x =
      @signedLambdaSeries R _ (ofAdams ψ h1) x *
        (-PowerSeries.X * PowerSeries.logDeriv (@signedLambdaSeries R _ (ofAdams ψ h1) x)) := by
    rw [@signedLambdaSeries_mul_adamsSeries R _ (ofAdams ψ h1) x]
    have hlm := PowerSeries.logDeriv_mul (@signedLambdaSeries R _ (ofAdams ψ h1) x)
      (@constantCoeff_signedLambdaSeries R _ (ofAdams ψ h1) x)
    linear_combination PowerSeries.X * hlm
  rw [(@isUnit_signedLambdaSeries R _ (ofAdams ψ h1) x).mul_left_cancel hmul, hld]
  ext (_ | n) <;> simp [neg_mul, PowerSeries.coeff_succ_X_mul]
/-- The $n$-th Adams operation of `ofAdams ψ h1` equals $\psi_n$ for every $n \ge 1$. -/
theorem adamsOp_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R)
    {n : ℕ} (hn : 1 ≤ n) (x : R) : @adamsOp R _ (ofAdams ψ h1) n x = ψ n x := by
  rw [@adamsOp_def R _ (ofAdams ψ h1), adamsSeries_ofAdams, PowerSeries.coeff_mk,
    ite_eq_right (by omega)]
/-- Wilkerson-type equivalence: if $\psi_1 = \mathrm{id}_R$ and $\psi_m \circ \psi_n = \psi_{m n}$
for all $m, n \ge 1$, then `PaperLib.PreLambdaRing.ofAdams ψ h1` satisfies `IsAdamsLambdaRing R`.
-/
theorem isAdamsLambdaRing_ofAdams (ψ : ℕ → R →+* R) (h1 : ψ 1 = RingHom.id R)
    (hmul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (ψ m).comp (ψ n) = ψ (m * n)) :
    @IsAdamsLambdaRing R _ (ofAdams ψ h1) :=
  @IsAdamsLambdaRing.mk R _ (ofAdams ψ h1)
    (fun hn ↦ by rw [adamsOp_ofAdams ψ h1 hn, map_one])
    (fun hn x y ↦ by simp only [adamsOp_ofAdams ψ h1 hn, map_mul])
    (fun hm hn x ↦ by
      rw [adamsOp_ofAdams ψ h1 hn, adamsOp_ofAdams ψ h1 hm,
        adamsOp_ofAdams ψ h1 (Nat.mul_pos hm hn)]
      exact DFunLike.congr_fun (hmul hm hn) x)
end OfAdams

/-! ### Canonical Models: `ℚ`, Novikov Power Series `Λ⟦X⟧`, and `MvPowerSeries ℕ+ ℚ` -/

section Models
/-- Canonical `PreLambdaRing` on $\mathbb{Q}$ with $\psi^r = \mathrm{id}_{\mathbb{Q}}$. -/
noncomputable instance instPreLambdaRingRat : PreLambdaRing ℚ := ofAdams (fun _ ↦ RingHom.id ℚ) rfl
/-- $\mathbb{Q}$ with trivial Adams operations is an `IsAdamsLambdaRing`. -/
instance instIsAdamsLambdaRingRat : IsAdamsLambdaRing ℚ :=
  isAdamsLambdaRing_ofAdams (fun _ ↦ RingHom.id ℚ) rfl (fun _ _ ↦ rfl)
@[simp, grind =] theorem adamsOp_rat {n : ℕ} (hn : 1 ≤ n) (q : ℚ) : adamsOp n q = q :=
  adamsOp_ofAdams (fun _ ↦ RingHom.id ℚ) rfl hn q

section NovikovHom
variable {Λ : Type*} [CommRing Λ] [PreLambdaRing Λ] [IsAdamsLambdaRing Λ]
/-- The $r$-th Novikov Adams endomorphism $\sum a_d Q^d \mapsto \sum \psi^r(a_d) Q^{r d}$ on
$\Lambda\llbracket Q \rrbracket$ ($r \ge 1$, identity for $r = 0$). -/
noncomputable def novikovAdamsHom (r : ℕ) : PowerSeries Λ →+* PowerSeries Λ :=
  if hr : r = 0 then RingHom.id (PowerSeries Λ)
  else (PowerSeries.expand r hr).toRingHom.comp
    (PowerSeries.map (adamsRingHom (Nat.pos_of_ne_zero hr)))
theorem novikovAdamsHom_eq_of_pos {r : ℕ} (hr : r ≠ 0) :
    novikovAdamsHom (Λ := Λ) r = (PowerSeries.expand r hr).toRingHom.comp
      (PowerSeries.map (adamsRingHom (Nat.pos_of_ne_zero hr))) := dite_eq_right hr
@[simp, grind =] theorem coeff_novikovAdamsHom {r : ℕ} (hr : 1 ≤ r) (f : PowerSeries Λ) (n : ℕ) :
    PowerSeries.coeff n (novikovAdamsHom r f) =
      if r ∣ n then adamsOp r (PowerSeries.coeff (n / r) f) else 0 := by
  rw [novikovAdamsHom_eq_of_pos (by omega), RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coeff_expand]; split_ifs <;> simp [PowerSeries.coeff_map]
@[simp, grind =] theorem novikovAdamsHom_one :
    novikovAdamsHom (Λ := Λ) 1 = RingHom.id (PowerSeries Λ) := by ext f n; simp
@[simp, grind =] theorem novikovAdamsHom_X {r : ℕ} (hr : 1 ≤ r) :
    novikovAdamsHom (Λ := Λ) r PowerSeries.X = PowerSeries.X ^ r := by
  rw [novikovAdamsHom_eq_of_pos (by omega), RingHom.comp_apply, PowerSeries.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.expand_X]
/-- Composition law for `novikovAdamsHom`: $\Psi^m \circ \Psi^n = \Psi^{m n}$ for $m, n \ge 1$. -/
theorem novikovAdamsHom_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (novikovAdamsHom (Λ := Λ) m).comp (novikovAdamsHom n) = novikovAdamsHom (m * n) := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  ext f k
  rw [RingHom.comp_apply, novikovAdamsHom_eq_of_pos hm0, novikovAdamsHom_eq_of_pos hn0,
    novikovAdamsHom_eq_of_pos (mul_ne_zero hm0 hn0)]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [PowerSeries.map_expand, ← PowerSeries.expand_mul m hm0 n hn0,
    ← RingHom.comp_apply (PowerSeries.map _), ← PowerSeries.map_comp, adamsRingHom_comp hm hn]
end NovikovHom

section NovikovInst
variable {Λ : Type*} [CommRing Λ] [Algebra ℚ Λ] [PreLambdaRing Λ] [IsAdamsLambdaRing Λ]
/-- Canonical Novikov `PreLambdaRing` extension on $\Lambda\llbracket Q \rrbracket$. -/
noncomputable instance instPreLambdaRingPowerSeries : PreLambdaRing (PowerSeries Λ) :=
  ofAdams (novikovAdamsHom (Λ := Λ)) novikovAdamsHom_one
/-- Novikov power series over an `IsAdamsLambdaRing` form an `IsAdamsLambdaRing`. -/
instance instIsAdamsLambdaRingPowerSeries : IsAdamsLambdaRing (PowerSeries Λ) :=
  isAdamsLambdaRing_ofAdams (novikovAdamsHom (Λ := Λ)) novikovAdamsHom_one
    (fun hm hn ↦ novikovAdamsHom_comp hm hn)
@[simp, grind =] theorem coeff_adamsOp_powerSeries {r : ℕ} (hr : 1 ≤ r) (f : PowerSeries Λ)
    (n : ℕ) : PowerSeries.coeff n (adamsOp r f) =
      if r ∣ n then adamsOp r (PowerSeries.coeff (n / r) f) else 0 := by
  rw [show adamsOp r f = novikovAdamsHom r f from adamsOp_ofAdams _ novikovAdamsHom_one hr f,
    coeff_novikovAdamsHom hr]
@[simp, grind =] theorem adamsOp_powerSeries_X {r : ℕ} (hr : 1 ≤ r) :
    adamsOp r (PowerSeries.X : PowerSeries Λ) = PowerSeries.X ^ r := by
  rw [show adamsOp r (PowerSeries.X : PowerSeries Λ) = novikovAdamsHom r PowerSeries.X from
    adamsOp_ofAdams _ novikovAdamsHom_one hr _, novikovAdamsHom_X hr]
end NovikovInst

/-- On $\mathbb{Q}\llbracket t \rrbracket$, $[t^n]\psi^r(f) = [t^{n/r}] f$ if $r \mid n$, else $0$.
-/
theorem coeff_adamsOp_powerSeries_rat {r : ℕ} (hr : 1 ≤ r) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (adamsOp r f) = if r ∣ n then PowerSeries.coeff (n / r) f else 0 := by
  rw [coeff_adamsOp_powerSeries hr]; split_ifs <;> simp [adamsOp_rat hr]
/-- Injective scaling embedding $k \mapsto r \cdot k$ on $\mathbb{N}_+$ for $r \ge 1$. -/
@[expose]
def pnatScaleEmb {r : ℕ} (hr : 1 ≤ r) : ℕ+ ↪ ℕ+ where
  toFun k := ⟨r * k.1, Nat.mul_pos hr k.2⟩
  inj' _ _ h := Subtype.ext (Nat.eq_of_mul_eq_mul_left hr (congrArg Subtype.val h))
@[simp, grind =] theorem coe_pnatScaleEmb {r : ℕ} (hr : 1 ≤ r) (k : ℕ+) :
    ((pnatScaleEmb hr k : ℕ+) : ℕ) = r * k.1 := rfl
/-- The $r$-th Adams endomorphism on $\mathbb{Q}\llbracket p_1, p_2, \dots \rrbracket$, sending
$p_k \mapsto p_{r k}$ for $r \ge 1$. -/
noncomputable def symmAdamsHom (r : ℕ) : MvPowerSeries ℕ+ ℚ →+* MvPowerSeries ℕ+ ℚ :=
  if hr : 1 ≤ r then (MvPowerSeries.rename (R := ℚ) (pnatScaleEmb hr)).toRingHom
  else RingHom.id (MvPowerSeries ℕ+ ℚ)
theorem symmAdamsHom_eq_rename {r : ℕ} (hr : 1 ≤ r) :
    symmAdamsHom r = (MvPowerSeries.rename (R := ℚ) (pnatScaleEmb hr)).toRingHom := dite_eq_left hr
@[simp, grind =] theorem symmAdamsHom_one :
    symmAdamsHom 1 = RingHom.id (MvPowerSeries ℕ+ ℚ) := by
  rw [symmAdamsHom_eq_rename le_rfl]
  have hid : (pnatScaleEmb (le_rfl : 1 ≤ 1) : ℕ+ → ℕ+) = id :=
    funext fun k ↦ Subtype.ext (one_mul k.1)
  ext f d; simp [hid]
@[simp, grind =] theorem symmAdamsHom_X {r : ℕ} (hr : 1 ≤ r) (k : ℕ+) :
    symmAdamsHom r (MvPowerSeries.X k : MvPowerSeries ℕ+ ℚ) =
      MvPowerSeries.X (pnatScaleEmb hr k) := by
  rw [symmAdamsHom_eq_rename hr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.rename_X]
/-- Composition law for `symmAdamsHom`: $\psi^m \circ \psi^n = \psi^{m n}$ for $m, n \ge 1$. -/
theorem symmAdamsHom_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (symmAdamsHom m).comp (symmAdamsHom n) = symmAdamsHom (m * n) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  rw [symmAdamsHom_eq_rename hm, symmAdamsHom_eq_rename hn, symmAdamsHom_eq_rename hmn]
  have hcomp : (pnatScaleEmb hm : ℕ+ → ℕ+) ∘ (pnatScaleEmb hn : ℕ+ → ℕ+) =
      (pnatScaleEmb hmn : ℕ+ → ℕ+) :=
    funext fun k ↦ Subtype.ext (mul_assoc m n k.1).symm
  ext f d; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.rename_rename]; congr!
/-- Canonical `PreLambdaRing` on completed symmetric functions `MvPowerSeries ℕ+ ℚ`. -/
noncomputable instance instPreLambdaRingMvPowerSeriesPNat : PreLambdaRing (MvPowerSeries ℕ+ ℚ) :=
  ofAdams symmAdamsHom symmAdamsHom_one
/-- Completed symmetric functions `MvPowerSeries ℕ+ ℚ` form an `IsAdamsLambdaRing`. -/
instance instIsAdamsLambdaRingMvPowerSeriesPNat : IsAdamsLambdaRing (MvPowerSeries ℕ+ ℚ) :=
  isAdamsLambdaRing_ofAdams symmAdamsHom symmAdamsHom_one (fun hm hn ↦ symmAdamsHom_comp hm hn)
@[simp, grind =] theorem adamsOp_mvPowerSeriesPNat_X {r : ℕ} (hr : 1 ≤ r) (k : ℕ+) :
    adamsOp r (MvPowerSeries.X k : MvPowerSeries ℕ+ ℚ) =
      MvPowerSeries.X (pnatScaleEmb hr k) := by
  rw [show adamsOp r (MvPowerSeries.X k : MvPowerSeries ℕ+ ℚ) =
      symmAdamsHom r (MvPowerSeries.X k) from adamsOp_ofAdams _ symmAdamsHom_one hr _,
    symmAdamsHom_X hr]
/-- Concrete witness that `adamsOp 2` is nontrivial on `PowerSeries ℚ`. -/
theorem adamsOp_two_X_ne_X_powerSeries_rat :
    adamsOp 2 (PowerSeries.X : PowerSeries ℚ) ≠ PowerSeries.X := by
  rw [adamsOp_powerSeries_X (by omega)]
  intro h; have hc := congrArg (PowerSeries.coeff 1) h; simp [PowerSeries.coeff_X_pow] at hc
/-- Concrete witness that `adamsOp 2` is nontrivial on `MvPowerSeries ℕ+ ℚ`. -/
theorem adamsOp_two_X_one_ne_X_one :
    adamsOp 2 (MvPowerSeries.X (1 : ℕ+) : MvPowerSeries ℕ+ ℚ) ≠ MvPowerSeries.X (1 : ℕ+) := by
  rw [adamsOp_mvPowerSeriesPNat_X (by omega)]
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 1)) h
  simp only [MvPowerSeries.coeff_X] at hc
  have hne : pnatScaleEmb (by omega : 1 ≤ 2) (1 : ℕ+) ≠ (1 : ℕ+) := fun e ↦ by
    have hval : (2 : ℕ) * 1 = 1 := congrArg Subtype.val e; omega
  have hneq : Finsupp.single (1 : ℕ+) 1 ≠
      Finsupp.single (pnatScaleEmb (by omega : 1 ≤ 2) (1 : ℕ+)) 1 := by
    simp [Finsupp.single_eq_single_iff, hne.symm]
  rw [ite_eq_right hneq] at hc; simp at hc
end Models

end PaperLib.PreLambdaRing

/-! ## Section 2: Filtered λ-Algebras, Nilpotent Exponentials, and Möbius Inversion -/

namespace PaperLib.Ideal

section Filtrations
variable {Λ : Type*} [CommRing Λ]
/-- Multiplicative ideal filtration: $I_0 = \top$, $I$ antitone, and $I_a \cdot I_b \le I_{a + b}$.
-/
class IsMultIdealFiltration (I : ℕ → Ideal Λ) : Prop where
  /-- Degree zero equals the whole ring. -/
  zero_eq_top : I 0 = ⊤
  /-- Antitonicity $m \le n \implies I_n \le I_m$. -/
  antitone : Antitone I
  /-- Multiplicative compatibility $I_a \cdot I_b \le I_{a + b}$. -/
  mul_le : ∀ a b : ℕ, I a * I b ≤ I (a + b)
/-- Characterization of `PaperLib.Ideal.IsMultIdealFiltration`. -/
theorem isMultIdealFiltration_iff (I : ℕ → Ideal Λ) :
    IsMultIdealFiltration I ↔ I 0 = ⊤ ∧ Antitone I ∧ ∀ a b : ℕ, I a * I b ≤ I (a + b) :=
  ⟨fun h ↦ ⟨h.zero_eq_top, h.antitone, h.mul_le⟩, fun ⟨h0, ha, hm⟩ ↦ ⟨h0, ha, hm⟩⟩
/-- Ideal powers in a multiplicative filtration satisfy $I_n^k \le I_{k n}$. -/
theorem IsMultIdealFiltration.pow_le {I : ℕ → Ideal Λ} (hI : IsMultIdealFiltration I) (n k : ℕ) :
    I n ^ k ≤ I (k * n) := by
  induction k with
  | zero => simp [hI.zero_eq_top]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (Ideal.mul_mono_left ih).trans (hI.mul_le _ n)
/-- Specialization of `IsMultIdealFiltration.pow_le` to $n = 1$: $I_1^k \le I_k$. -/
theorem IsMultIdealFiltration.pow_one_le {I : ℕ → Ideal Λ} (hI : IsMultIdealFiltration I) (k : ℕ) :
    I 1 ^ k ≤ I k := by simpa using hI.pow_le 1 k

variable [PreLambdaRing Λ]
/-- Adams-filtered ideal sequence: multiplicative filtration preserved by all $\psi^r$ ($r \ge 1$)
and strictly deepened on positive degrees by $\psi^r$ ($r > 1$). -/
class IsAdamsFiltered (I : ℕ → Ideal Λ) : Prop extends IsMultIdealFiltration I where
  /-- Every $\psi^r$ ($r \ge 1$) preserves $I_n$. -/
  adamsOp_mem : ∀ {r : ℕ}, 1 ≤ r → ∀ (n : ℕ) {x : Λ}, x ∈ I n → PreLambdaRing.adamsOp r x ∈ I n
  /-- Every $\psi^r$ ($r > 1$) deepens positive degrees $I_n \to I_{n + 1}$. -/
  adamsOp_mem_succ : ∀ {r : ℕ}, 1 < r → ∀ {n : ℕ}, 1 ≤ n → ∀ {x : Λ}, x ∈ I n →
    PreLambdaRing.adamsOp r x ∈ I (n + 1)
/-- Characterization of `PaperLib.Ideal.IsAdamsFiltered`. -/
theorem isAdamsFiltered_iff (I : ℕ → Ideal Λ) :
    IsAdamsFiltered I ↔ IsMultIdealFiltration I ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ (n : ℕ) {x : Λ}, x ∈ I n → PreLambdaRing.adamsOp r x ∈ I n) ∧
      (∀ {r : ℕ}, 1 < r → ∀ {n : ℕ}, 1 ≤ n → ∀ {x : Λ}, x ∈ I n →
        PreLambdaRing.adamsOp r x ∈ I (n + 1)) :=
  ⟨fun h ↦ ⟨h.toIsMultIdealFiltration, h.adamsOp_mem, h.adamsOp_mem_succ⟩,
    fun ⟨hm, h1, h2⟩ ↦ @IsAdamsFiltered.mk _ _ _ I hm h1 h2⟩
/-- Adams-convergent filtration: `IsAdamsFiltered` with uniform convergence
$\psi^r(I_1) \subseteq I_N$ for sufficiently large $r$. -/
class IsAdamsConvergent (I : ℕ → Ideal Λ) : Prop extends IsAdamsFiltered I where
  /-- Uniform Adams vanishing on $I_1$ modulo $I_N$ for large indices $r$. -/
  eventually_adamsOp_mem : ∀ N : ℕ, ∃ R : ℕ, ∀ {r : ℕ}, R ≤ r → ∀ {x : Λ}, x ∈ I 1 →
    PreLambdaRing.adamsOp r x ∈ I N
/-- Characterization of `PaperLib.Ideal.IsAdamsConvergent`. -/
theorem isAdamsConvergent_iff (I : ℕ → Ideal Λ) :
    IsAdamsConvergent I ↔ IsAdamsFiltered I ∧
      (∀ N : ℕ, ∃ R : ℕ, ∀ {r : ℕ}, R ≤ r → ∀ {x : Λ}, x ∈ I 1 →
        PreLambdaRing.adamsOp r x ∈ I N) :=
  ⟨fun h ↦ ⟨h.toIsAdamsFiltered, h.eventually_adamsOp_mem⟩,
    fun ⟨hf, hc⟩ ↦ @IsAdamsConvergent.mk _ _ _ I hf hc⟩
/-- Graded sufficiency criterion: $\psi^r(I_n) \subseteq I_{r n}$ ($r \ge 1$) implies both
`IsAdamsFiltered` and `IsAdamsConvergent`. -/
theorem isAdamsConvergent_of_graded {I : ℕ → Ideal Λ} (hI : IsMultIdealFiltration I)
    (hgr : ∀ {r : ℕ}, 1 ≤ r → ∀ (n : ℕ) {x : Λ}, x ∈ I n → PreLambdaRing.adamsOp r x ∈ I (r * n)) :
    IsAdamsConvergent I :=
  @IsAdamsConvergent.mk _ _ _ I
    (@IsAdamsFiltered.mk _ _ _ I hI
      (fun {r} hr n {x} hx ↦ hI.antitone (Nat.le_mul_of_pos_left n hr) (hgr hr n hx))
      (fun {r} hr {n} hn {x} hx ↦
        have hle : n + 1 ≤ r * n := calc
          n + 1 ≤ 2 * n := by omega
          _ ≤ r * n := Nat.mul_le_mul_right n hr
        hI.antitone hle (hgr (by omega) n hx)))
    (fun N ↦ ⟨max 1 N, fun {r} hr {x} hx ↦
      hI.antitone (by simpa using le_trans (le_max_right 1 N) hr)
        (hgr (le_trans (le_max_left 1 N) hr) 1 hx)⟩)
end Filtrations

/-! ### Concrete Filtrations: `PowerSeries` Order and Weighted `MvPowerSeries ℕ+ ℚ` -/

section ConcreteFiltrations
/-- Order filtration ideal on `PowerSeries R`: series whose coefficients of degree `< n` vanish. -/
def powerSeriesOrder (R : Type*) [CommRing R] (n : ℕ) : Ideal (PowerSeries R) where
  carrier := {f | ∀ k < n, PowerSeries.coeff k f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {f g} hf hg k hk := by rw [map_add, hf k hk, hg k hk, add_zero]
  smul_mem' g {f} hf k hk := by
    change PowerSeries.coeff k (g * f) = 0; rw [PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have := Finset.mem_antidiagonal.mp hp; rw [hf p.2 (by omega), mul_zero]
@[grind =] theorem mem_powerSeriesOrder_iff {R : Type*} [CommRing R] {n : ℕ}
    {f : PowerSeries R} : f ∈ powerSeriesOrder R n ↔ ∀ k < n, PowerSeries.coeff k f = 0 := Iff.rfl
/-- `PaperLib.Ideal.powerSeriesOrder R n` equals `Ideal.span {PowerSeries.X ^ n}`. -/
theorem powerSeriesOrder_eq_span_X_pow (R : Type*) [CommRing R] (n : ℕ) :
    powerSeriesOrder R n = Ideal.span {PowerSeries.X ^ n} := by
  ext f; rw [mem_powerSeriesOrder_iff, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
/-- `PaperLib.Ideal.powerSeriesOrder R` is a multiplicative ideal filtration on `PowerSeries R`. -/
theorem isMultIdealFiltration_powerSeriesOrder (R : Type*) [CommRing R] :
    IsMultIdealFiltration (powerSeriesOrder R) where
  zero_eq_top := by ext f; simp [mem_powerSeriesOrder_iff]
  antitone _ _ hmn _ hf k hk := hf k (lt_of_lt_of_le hk hmn)
  mul_le a b := Ideal.mul_le.mpr fun f hf g hg k hk ↦ by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < a
    · rw [hf p.1 h1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
/-- On any Novikov ring $\Lambda\llbracket Q \rrbracket$ over an `IsAdamsLambdaRing`, the order
filtration is `IsAdamsConvergent`. -/
theorem isAdamsConvergent_powerSeriesOrder {Λ : Type*} [CommRing Λ] [Algebra ℚ Λ]
    [PreLambdaRing Λ] [IsAdamsLambdaRing Λ] : IsAdamsConvergent (powerSeriesOrder Λ) :=
  isAdamsConvergent_of_graded (isMultIdealFiltration_powerSeriesOrder Λ) fun {r} hr n {f} hf k hk ↦
    by
      rw [PreLambdaRing.coeff_adamsOp_powerSeries hr]; split_ifs
      · rw [hf (k / r) (Nat.div_lt_of_lt_mul (mul_comm r n ▸ hk)), PreLambdaRing.adamsOp_zero_right]
      · rfl
/-- Weighted degree $\sum k \cdot e(k)$ of an exponent vector `d : ℕ+ →₀ ℕ`. -/
def pnatWeight (d : ℕ+ →₀ ℕ) : ℕ := d.sum fun k e ↦ k.1 * e
@[simp, grind =] theorem pnatWeight_zero : pnatWeight 0 = 0 := by simp [pnatWeight]
@[simp, grind =] theorem pnatWeight_add (d₁ d₂ : ℕ+ →₀ ℕ) :
    pnatWeight (d₁ + d₂) = pnatWeight d₁ + pnatWeight d₂ := by
  classical exact Finsupp.sum_add_index' (fun k ↦ mul_zero k.1) (fun k a b ↦ mul_add k.1 a b)
@[simp, grind =] theorem pnatWeight_single (k : ℕ+) (e : ℕ) :
    pnatWeight (Finsupp.single k e) = k.1 * e := by simp [pnatWeight]
@[simp, grind =] theorem pnatWeight_embDomain {r : ℕ} (hr : 1 ≤ r) (d : ℕ+ →₀ ℕ) :
    pnatWeight (Finsupp.embDomain (PreLambdaRing.pnatScaleEmb hr) d) = r * pnatWeight d := by
  classical
  simp only [pnatWeight, Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun k ↦ mul_zero k.1) (fun k a b ↦ mul_add k.1 a b),
    Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc r k.1 (d k)
/-- Weighted-degree filtration ideal on `MvPowerSeries ℕ+ ℚ` where $\deg(p_k) = k$. -/
def weightedIdeal (n : ℕ) : Ideal (MvPowerSeries ℕ+ ℚ) where
  carrier := {f | ∀ d : ℕ+ →₀ ℕ, pnatWeight d < n → MvPowerSeries.coeff d f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {f g} hf hg d hd := by rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' g {f} hf d hd := by
    classical
    change MvPowerSeries.coeff d (g * f) = 0; rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hle : pnatWeight p.2 ≤ pnatWeight d := by
      rw [← Finset.mem_antidiagonal.mp hp, pnatWeight_add]; exact Nat.le_add_left _ _
    rw [hf p.2 (lt_of_le_of_lt hle hd), mul_zero]
@[grind =] theorem mem_weightedIdeal_iff {n : ℕ} {f : MvPowerSeries ℕ+ ℚ} :
    f ∈ weightedIdeal n ↔ ∀ d : ℕ+ →₀ ℕ, pnatWeight d < n → MvPowerSeries.coeff d f = 0 := Iff.rfl
/-- `PaperLib.Ideal.weightedIdeal` is a multiplicative ideal filtration on `MvPowerSeries ℕ+ ℚ`. -/
theorem isMultIdealFiltration_weightedIdeal : IsMultIdealFiltration weightedIdeal where
  zero_eq_top := by ext f; simp [mem_weightedIdeal_iff]
  antitone _ _ hmn _ hf d hd := hf d (lt_of_lt_of_le hd hmn)
  mul_le a b := Ideal.mul_le.mpr fun f hf g hg d hd ↦ by
    classical rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : pnatWeight p.1 + pnatWeight p.2 = pnatWeight d := by
      rw [← pnatWeight_add, Finset.mem_antidiagonal.mp hp]
    by_cases h1 : pnatWeight p.1 < a
    · rw [hf p.1 h1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
/-- The weighted-degree filtration on `MvPowerSeries ℕ+ ℚ` is `IsAdamsConvergent`. -/
theorem isAdamsConvergent_weightedIdeal : IsAdamsConvergent weightedIdeal :=
  isAdamsConvergent_of_graded isMultIdealFiltration_weightedIdeal fun {r} hr n {f} hf d hd ↦ by
    have heq : PreLambdaRing.adamsOp r f =
        MvPowerSeries.rename (R := ℚ) (PreLambdaRing.pnatScaleEmb hr) f := by
      rw [show PreLambdaRing.adamsOp r f = PreLambdaRing.symmAdamsHom r f from
        PreLambdaRing.adamsOp_ofAdams _ PreLambdaRing.symmAdamsHom_one hr f,
        PreLambdaRing.symmAdamsHom_eq_rename hr]; rfl
    rw [heq]
    by_cases hmem : d ∈ Set.range (Finsupp.mapDomain (PreLambdaRing.pnatScaleEmb hr))
    · obtain ⟨d', rfl⟩ := hmem
      rw [← Finsupp.embDomain_eq_mapDomain] at hd ⊢
      rw [MvPowerSeries.coeff_embDomain_rename]; rw [pnatWeight_embDomain hr] at hd
      exact hf d' (Nat.lt_of_mul_lt_mul_left hd)
    · exact MvPowerSeries.coeff_rename_eq_zero _ f hmem
/-- Negative witness separating weighted degree from naive ideal powers:
$p_2 \in \mathrm{weightedIdeal}\;2$ yet $p_2 \notin (\ker \mathrm{constantCoeff})^2$. -/
theorem X_two_mem_weightedIdeal_two_and_not_mem_ker_sq :
    (MvPowerSeries.X (2 : ℕ+) : MvPowerSeries ℕ+ ℚ) ∈ weightedIdeal 2 ∧
      (MvPowerSeries.X (2 : ℕ+) : MvPowerSeries ℕ+ ℚ) ∉
        (RingHom.ker (MvPowerSeries.constantCoeff (σ := ℕ+) (R := ℚ))) ^ 2 := by
  refine ⟨fun d hd ↦ ?_, fun hmem ↦ ?_⟩
  · rw [MvPowerSeries.coeff_X]
    exact ite_eq_right fun h ↦ by rw [h, pnatWeight_single] at hd; exact absurd hd (by decide)
  · have hvan : ∀ h ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := ℕ+) (R := ℚ))) ^ 2,
        MvPowerSeries.coeff (Finsupp.single (2 : ℕ+) 1) h = 0 := fun h hh ↦ by
      rw [sq] at hh
      refine Submodule.mul_induction_on hh (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦ by
        rw [map_add, hx, hy, add_zero])
      classical rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hdeg : p.1.degree + p.2.degree = 1 := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp, Finsupp.degree_single]
      rcases (show p.1.degree = 0 ∨ p.2.degree = 0 by omega) with h0 | h0
      · rw [(Finsupp.degree_eq_zero_iff p.1).mp h0,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.mem_ker.mp ha, zero_mul]
      · rw [(Finsupp.degree_eq_zero_iff p.2).mp h0,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.mem_ker.mp hb, mul_zero]
    have h0 := hvan _ hmem; rw [MvPowerSeries.coeff_X, ite_eq_left rfl] at h0; exact one_ne_zero h0
/-- Negative witness for `IsMultIdealFiltration`: the constant `⊥` family on `ℚ` fails `I 0 = ⊤`.
-/
theorem not_isMultIdealFiltration_const_bot :
    ¬ IsMultIdealFiltration (fun _ : ℕ ↦ (⊥ : Ideal ℚ)) := fun h ↦ by
  have h1 : (1 : ℚ) ∈ (fun _ : ℕ ↦ (⊥ : Ideal ℚ)) 0 := by rw [h.zero_eq_top]; trivial
  exact one_ne_zero (Ideal.mem_bot.mp h1)
/-- Negative witness separating `IsMultIdealFiltration` from `IsAdamsFiltered` on `DualNumber ℚ`
with trivial Adams operations $\psi^r = \mathrm{id}$. -/
theorem exists_multIdealFiltration_not_isAdamsFiltered_dualNumber :
    let inst := PreLambdaRing.ofAdams (fun _ ↦ RingHom.id (DualNumber ℚ)) rfl
    ∃ I : ℕ → Ideal (DualNumber ℚ),
      IsMultIdealFiltration I ∧ ¬ @IsAdamsFiltered (DualNumber ℚ) _ inst I := by
  let inst := PreLambdaRing.ofAdams (fun _ ↦ RingHom.id (DualNumber ℚ)) rfl
  let J : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  let I : ℕ → Ideal (DualNumber ℚ) := fun n ↦ if n = 0 then ⊤ else if n = 1 then J else ⊥
  have hJ2 : J * J = ⊥ := by
    rw [Ideal.span_mul_span, Set.singleton_mul_singleton, DualNumber.eps_mul_eps,
      Ideal.span_singleton_eq_bot]
  have hmult : IsMultIdealFiltration I :=
    ⟨by simp [I], fun m n hmn ↦ by rcases m with _ | _ | m <;> rcases n with _ | _ | n <;>
      simp [I] at hmn ⊢,
     fun a b ↦ by rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [I, hJ2]⟩
  refine ⟨I, hmult, fun hfilt ↦ ?_⟩
  have hmem := @IsAdamsFiltered.adamsOp_mem_succ _ _ inst _ hfilt 2 (by omega) 1 le_rfl _
    (by simp [I, J] : (DualNumber.eps : DualNumber ℚ) ∈ I 1)
  rw [PreLambdaRing.adamsOp_ofAdams _ rfl (by omega : 1 ≤ 2)] at hmem
  simp only [RingHom.id_apply, I, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_false, Ideal.mem_bot] at hmem
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hmem)
end ConcreteFiltrations

/-! ### Nilpotent Ideal Exponential and Logarithm -/

section NilpExpLog
variable {A : Type*} [CommRing A] [Algebra ℚ A]
/-- Truncated exponential $\sum_{k = 0}^{N - 1} \frac{1}{k!} x^k$ for nilpotent elements. -/
@[expose]
noncomputable def nilpExp (N : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range N, algebraMap ℚ A (1 / (k.factorial : ℚ)) * x ^ k
theorem nilpExp_def (N : ℕ) (x : A) :
    nilpExp N x = ∑ k ∈ Finset.range N, algebraMap ℚ A (1 / (k.factorial : ℚ)) * x ^ k := rfl
/-- Truncated logarithm $\sum_{k = 1}^{N - 1} \frac{(-1)^{k - 1}}{k} (u - 1)^k$. -/
@[expose]
noncomputable def nilpLog (N : ℕ) (u : A) : A :=
  ∑ k ∈ Finset.Ico 1 N, algebraMap ℚ A ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (u - 1) ^ k
theorem nilpLog_def (N : ℕ) (u : A) : nilpLog N u =
    ∑ k ∈ Finset.Ico 1 N, algebraMap ℚ A ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (u - 1) ^ k := rfl
@[simp, grind =] theorem nilpExp_zero_index (x : A) : nilpExp 0 x = 0 := by simp [nilpExp_def]
@[simp, grind =] theorem nilpLog_zero_index (u : A) : nilpLog 0 u = 0 := by simp [nilpLog_def]
@[simp, grind =] theorem nilpExp_zero {N : ℕ} (hN : 1 ≤ N) : nilpExp N (0 : A) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [nilpExp_def, Finset.sum_range_succ']; simp
@[simp, grind =] theorem nilpLog_one (N : ℕ) : nilpLog N (1 : A) = 0 := by
  rw [nilpLog_def]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have := (Finset.mem_Ico.mp hk).1; rw [sub_self, zero_pow (by omega), mul_zero]
@[simp, grind =] theorem map_nilpExp {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (N : ℕ) (x : A) : f (nilpExp N x) = nilpExp N (f x) := by
  rw [nilpExp_def, nilpExp_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_pow, RingHom.map_rat_algebraMap]
@[simp, grind =] theorem map_nilpLog {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (N : ℕ) (u : A) : f (nilpLog N u) = nilpLog N (f u) := by
  rw [nilpLog_def, nilpLog_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, map_pow, map_sub, map_one, RingHom.map_rat_algebraMap]
/-- Truncation independence of `nilpExp` once $x^M = 0$. -/
theorem nilpExp_eq_of_le {M N : ℕ} (hMN : M ≤ N) {x : A} (hx : x ^ M = 0) :
    nilpExp N x = nilpExp M x := by
  rw [nilpExp_def, nilpExp_def]; symm
  refine Finset.sum_subset (Finset.range_mono hMN) fun k hk hnot ↦ ?_
  have hge : M ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
  rw [← Nat.add_sub_of_le hge, pow_add, hx, zero_mul, mul_zero]
/-- Truncation independence of `nilpLog` once $(u - 1)^M = 0$. -/
theorem nilpLog_eq_of_le {M N : ℕ} (hMN : M ≤ N) {u : A} (hu : (u - 1) ^ M = 0) :
    nilpLog N u = nilpLog M u := by
  rw [nilpLog_def, nilpLog_def]; symm
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right hMN) fun k hk hnot ↦ ?_
  have hge : M ≤ k := by simp only [Finset.mem_Ico] at hk hnot; omega
  rw [← Nat.add_sub_of_le hge, pow_add, hu, zero_mul, mul_zero]
/-- Congruence preservation: if $x - y \in I$, then `nilpExp N x - nilpExp N y ∈ I`. -/
theorem nilpExp_mod_eq {I : Ideal A} (N : ℕ) {x y : A} (hxy : x - y ∈ I) :
    nilpExp N x - nilpExp N y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_nilpExp, map_nilpExp]
  exact congrArg (nilpExp N) (Ideal.Quotient.eq.mpr hxy)
/-- If $x \in J$ and $N \ge 1$, then `nilpExp N x - 1 ∈ J`. -/
theorem nilpExp_sub_one_mem {J : Ideal A} {N : ℕ} (hN : 1 ≤ N) {x : A} (hx : x ∈ J) :
    nilpExp N x - 1 ∈ J := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [nilpExp_def, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one,
    add_sub_cancel_right]
  exact J.sum_mem fun _ _ ↦ J.mul_mem_left _ (by rw [pow_succ]; exact J.mul_mem_left _ hx)
/-- Exponential addition law: if $J^N = \bot$ and $x, y \in J$, then
`nilpExp N (x + y) = nilpExp N x * nilpExp N y`. -/
theorem nilpExp_add {J : Ideal A} {N : ℕ} (hJ : J ^ N = ⊥) {x y : A} (hx : x ∈ J) (hy : y ∈ J) :
    nilpExp N (x + y) = nilpExp N x * nilpExp N y := by
  rw [nilpExp_def, nilpExp_def, nilpExp_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm (k : ℕ) : algebraMap ℚ A (1 / (k.factorial : ℚ)) * (x + y) ^ k =
      ∑ p ∈ Finset.antidiagonal k, (algebraMap ℚ A (1 / (p.1.factorial : ℚ)) * x ^ p.1) *
        (algebraMap ℚ A (1 / (p.2.factorial : ℚ)) * y ^ p.2) := by
    have hc := congrArg (PowerSeries.coeff k) (PowerSeries.exp_mul_exp_eq_exp_add x y)
    simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      mul_comm] using hc.symm
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_subset ?_ ?_
    · intro p hp; obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
      have := Finset.mem_range.mp hk; have := Finset.mem_antidiagonal.mp hpk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    · intro p _ hnot
      have hge : N ≤ p.1 + p.2 := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr hlt,
          Finset.mem_antidiagonal.mpr rfl⟩)
      have h0 : x ^ p.1 * y ^ p.2 = 0 := Ideal.mem_bot.mp <| hJ ▸ Ideal.pow_le_pow_right hge <| by
        rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx p.1) (Ideal.pow_mem_pow hy p.2)
      linear_combination algebraMap ℚ A (1 / (p.1.factorial : ℚ)) *
        algebraMap ℚ A (1 / (p.2.factorial : ℚ)) * h0
  · intro _ _ _ _ hne
    exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne (by rw [← Finset.mem_antidiagonal.mp h1, Finset.mem_antidiagonal.mp h2])
/-- Inverse law: if $x^N = 0$, then `nilpExp N x * nilpExp N (-x) = 1`. -/
theorem nilpExp_neg_mul {N : ℕ} {x : A} (hx : x ^ N = 0) : nilpExp N x * nilpExp N (-x) = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h10 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm; exact Subsingleton.elim _ _
  · let J : Ideal A := Ideal.span {x}
    have hJ : J ^ N = ⊥ := by rw [Ideal.span_singleton_pow, hx, Ideal.span_singleton_eq_bot]
    rw [← nilpExp_add hJ (Ideal.subset_span rfl) (J.neg_mem (Ideal.subset_span rfl)),
      add_neg_cancel, nilpExp_zero (Nat.pos_of_ne_zero hN)]
/-- If $x^N = 0$, then `nilpExp N x` is a unit. -/
theorem isUnit_nilpExp {N : ℕ} {x : A} (hx : x ^ N = 0) : IsUnit (nilpExp N x) :=
  IsUnit.of_mul_eq_one _ (nilpExp_neg_mul hx)
private lemma subst_C_exp (N : ℕ) {x : A} (hx : x ^ N = 0) :
    PowerSeries.subst (PowerSeries.C x) (PowerSeries.exp A) = PowerSeries.C (nilpExp N x) := by
  rw [PowerSeries.subst_C_eq_C_aeval_trunc hx]; congr 1
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, nilpExp_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
private lemma subst_C_log (N : ℕ) {u : A} (hu : (u - 1) ^ N = 0) :
    PowerSeries.subst (PowerSeries.C (u - 1)) (PowerSeries.log A) = PowerSeries.C (nilpLog N u) :=
  by
    rw [PowerSeries.subst_C_eq_C_aeval_trunc hu]; congr 1
    rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, nilpLog_def]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)]
      simp only [PowerSeries.coeff_log, ite_true, map_zero, pow_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [ite_eq_right (by omega), Algebra.algebraMap_self, RingHom.id_apply]
      congr 2; rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
/-- Left inverse law: if $x^N = 0$, then `nilpLog N (nilpExp N x) = x`. -/
theorem nilpLog_nilpExp {N : ℕ} {x : A} (hx : x ^ N = 0) : nilpLog N (nilpExp N x) = x := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h10 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm; exact Subsingleton.elim _ _
  · have hexp_pow : (nilpExp N x - 1) ^ N = 0 := by
      have hp := Ideal.pow_mem_pow (nilpExp_sub_one_mem (Nat.pos_of_ne_zero hN)
        (Ideal.subset_span rfl : x ∈ Ideal.span {x})) N
      rwa [Ideal.span_singleton_pow, hx, Ideal.span_singleton_zero, Ideal.mem_bot] at hp
    have hsub : PowerSeries.HasSubst (PowerSeries.C x) := PowerSeries.HasSubst.C ⟨N, hx⟩
    exact PowerSeries.C_injective <| calc
      PowerSeries.C (nilpLog N (nilpExp N x))
          = PowerSeries.subst (PowerSeries.C (nilpExp N x - 1)) (PowerSeries.log A) :=
            (subst_C_log N hexp_pow).symm
      _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.C x) (PowerSeries.exp A - 1))
            (PowerSeries.log A) := by
          rw [PowerSeries.subst_sub hsub, subst_C_exp N hx, PowerSeries.subst_one, map_sub, map_one]
      _ = PowerSeries.subst (PowerSeries.C x)
            (PowerSeries.subst (PowerSeries.exp A - 1) (PowerSeries.log A)) :=
          (PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub _).symm
      _ = PowerSeries.C x := by rw [PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hsub]
/-- Right inverse law: if $(u - 1)^N = 0$, then `nilpExp N (nilpLog N u) = u`. -/
theorem nilpExp_nilpLog {N : ℕ} {u : A} (hu : (u - 1) ^ N = 0) : nilpExp N (nilpLog N u) = u := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h10 : (1 : A) = 0 := by simpa using hu
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm; exact Subsingleton.elim _ _
  · have hlog_pow : (nilpLog N u) ^ N = 0 := by
      have hmem : nilpLog N u ∈ Ideal.span {u - 1} := by
        rw [nilpLog_def]; exact Ideal.sum_mem _ fun k hk ↦ Ideal.mul_mem_left _ _ <| by
          rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1, pow_add, pow_one]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hp := Ideal.pow_mem_pow hmem N
      rwa [Ideal.span_singleton_pow, hu, Ideal.span_singleton_zero, Ideal.mem_bot] at hp
    have hsub : PowerSeries.HasSubst (PowerSeries.C (u - 1)) := PowerSeries.HasSubst.C ⟨N, hu⟩
    exact PowerSeries.C_injective <| calc
      PowerSeries.C (nilpExp N (nilpLog N u))
          = PowerSeries.subst (PowerSeries.C (nilpLog N u)) (PowerSeries.exp A) :=
            (subst_C_exp N hlog_pow).symm
      _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.C (u - 1)) (PowerSeries.log A))
            (PowerSeries.exp A) := by rw [subst_C_log N hu]
      _ = PowerSeries.subst (PowerSeries.C (u - 1))
            (PowerSeries.subst (PowerSeries.log A) (PowerSeries.exp A)) :=
          (PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub _).symm
      _ = 1 + PowerSeries.C (u - 1) := by
          rw [PowerSeries.subst_exp_log, PowerSeries.subst_add hsub, PowerSeries.subst_one,
            PowerSeries.subst_X hsub]
      _ = PowerSeries.C u := by rw [map_sub, map_one]; ring
/-- Logarithmic multiplication law on principal units $1 + J$ when $J^N = \bot$. -/
theorem nilpLog_mul {J : Ideal A} {N : ℕ} (hJ : J ^ N = ⊥) {u v : A}
    (hu : u - 1 ∈ J) (hv : v - 1 ∈ J) : nilpLog N (u * v) = nilpLog N u + nilpLog N v := by
  have hlog_mem (w : A) (hw : w - 1 ∈ J) : nilpLog N w ∈ J := by
    rw [nilpLog_def]; exact J.sum_mem fun k hk ↦ J.mul_mem_left _ <| by
      rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1, pow_add, pow_one]
      exact J.mul_mem_left _ hw
  have hx := hlog_mem u hu; have hy := hlog_mem v hv
  have hpow (z : A) (hz : z ∈ J) : z ^ N = 0 := Ideal.mem_bot.mp (hJ ▸ Ideal.pow_mem_pow hz N)
  rw [show u * v = nilpExp N (nilpLog N u + nilpLog N v) by
    rw [nilpExp_add hJ hx hy, nilpExp_nilpLog (hpow _ hu), nilpExp_nilpLog (hpow _ hv)],
    nilpLog_nilpExp (hpow _ (J.add_mem hx hy))]
end NilpExpLog

end PaperLib.Ideal

/-! ### Dirichlet–Möbius Inversion and Adams Shift Identity -/

namespace PaperLib.PreLambdaRing

open _root_.PreLambdaRing

section AdamsDivisorSum
variable {Λ : Type*} [CommRing Λ] [Algebra ℚ Λ] [PreLambdaRing Λ]
/-- Truncated Adams divisor sum $\tau_R(\nu) = \sum_{k = 1}^R \frac{1}{k^2} \psi^k(\nu)$. -/
@[expose]
noncomputable def adamsDivisorSum (R : ℕ) (ν : Λ) : Λ :=
  ∑ k ∈ Finset.Icc 1 R, algebraMap ℚ Λ (1 / ((k : ℚ) ^ 2)) * adamsOp k ν
theorem adamsDivisorSum_def (R : ℕ) (ν : Λ) : adamsDivisorSum R ν =
    ∑ k ∈ Finset.Icc 1 R, algebraMap ℚ Λ (1 / ((k : ℚ) ^ 2)) * adamsOp k ν := rfl
/-- Truncated Adams Möbius inverse sum $\sum_{k = 1}^R \frac{\mu(k)}{k^2} \psi^k(\tau)$. -/
@[expose]
noncomputable def adamsMoebiusSum (R : ℕ) (τ : Λ) : Λ :=
  ∑ k ∈ Finset.Icc 1 R,
    algebraMap ℚ Λ ((ArithmeticFunction.moebius k : ℚ) / ((k : ℚ) ^ 2)) * adamsOp k τ
theorem adamsMoebiusSum_def (R : ℕ) (τ : Λ) : adamsMoebiusSum R τ = ∑ k ∈ Finset.Icc 1 R,
    algebraMap ℚ Λ ((ArithmeticFunction.moebius k : ℚ) / ((k : ℚ) ^ 2)) * adamsOp k τ := rfl
@[simp, grind =] theorem adamsDivisorSum_zero_index (ν : Λ) : adamsDivisorSum 0 ν = 0 := by
  simp [adamsDivisorSum_def]
@[simp, grind =] theorem adamsMoebiusSum_zero_index (τ : Λ) : adamsMoebiusSum 0 τ = 0 := by
  simp [adamsMoebiusSum_def]
@[simp, grind =] theorem adamsDivisorSum_zero (R : ℕ) : adamsDivisorSum R (0 : Λ) = 0 := by
  simp [adamsDivisorSum_def]
@[simp, grind =] theorem adamsMoebiusSum_zero (R : ℕ) : adamsMoebiusSum R (0 : Λ) = 0 := by
  simp [adamsMoebiusSum_def]
/-- Cutoff independence of `adamsDivisorSum` modulo an ideal $K$. -/
theorem adamsDivisorSum_sub_mem_of_le {K : Ideal Λ} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {ν : Λ}
    (hcut : ∀ k, R₁ < k → adamsOp k ν ∈ K) : adamsDivisorSum R₂ ν - adamsDivisorSum R₁ ν ∈ K := by
  rw [adamsDivisorSum_def, adamsDivisorSum_def,
    ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hR), add_sub_cancel_right]
  refine K.sum_mem fun k hk ↦ K.mul_mem_left _ (hcut k ?_)
  have := Finset.mem_sdiff.mp hk; simp only [Finset.mem_Icc] at this; omega
/-- Cutoff independence of `adamsMoebiusSum` modulo an ideal $K$. -/
theorem adamsMoebiusSum_sub_mem_of_le {K : Ideal Λ} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {τ : Λ}
    (hcut : ∀ k, R₁ < k → adamsOp k τ ∈ K) : adamsMoebiusSum R₂ τ - adamsMoebiusSum R₁ τ ∈ K := by
  rw [adamsMoebiusSum_def, adamsMoebiusSum_def,
    ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hR), add_sub_cancel_right]
  refine K.sum_mem fun k hk ↦ K.mul_mem_left _ (hcut k ?_)
  have := Finset.mem_sdiff.mp hk; simp only [Finset.mem_Icc] at this; omega

variable [IsAdamsLambdaRing Λ]
private lemma sum_divisors_moebius_rat (m : ℕ) :
    (∑ a ∈ m.divisors, (ArithmeticFunction.moebius a : ℚ)) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f m : ℚ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at h
  simpa using h
private lemma adams_dirichlet_double_sum_mod {K : Ideal Λ} {R : ℕ} (hR : 1 ≤ R)
    (w₁ w₂ : ℕ → ℚ) {x : Λ} (hcut : ∀ k, R < k → adamsOp k x ∈ K)
    (hconv : ∀ m ∈ Finset.Icc 1 R,
      (∑ d ∈ m.divisors, w₁ d * w₂ (m / d)) = if m = 1 then 1 else 0) :
    (∑ j ∈ Finset.Icc 1 R, algebraMap ℚ Λ (w₁ j) *
      adamsOp j (∑ k ∈ Finset.Icc 1 R, algebraMap ℚ Λ (w₂ k) * adamsOp k x)) - x ∈ K := by
  have hexp : (∑ j ∈ Finset.Icc 1 R, algebraMap ℚ Λ (w₁ j) *
      adamsOp j (∑ k ∈ Finset.Icc 1 R, algebraMap ℚ Λ (w₂ k) * adamsOp k x)) =
      ∑ p ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R,
        algebraMap ℚ Λ (w₁ p.1 * w₂ p.2) * adamsOp (p.1 * p.2) x := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [adamsOp_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [adamsOp_mul hj1, ← adamsRingHom_apply hj1 (algebraMap ℚ Λ (w₂ k)),
        RingHom.map_rat_algebraMap, adamsOp_comp hj1 (Finset.mem_Icc.mp hk).1, ← mul_assoc,
        ← map_mul]
  let S := Finset.Icc 1 R ×ˢ Finset.Icc 1 R
  have hlow : (∑ p ∈ S.filter (fun p ↦ p.1 * p.2 ≤ R),
      algebraMap ℚ Λ (w₁ p.1 * w₂ p.2) * adamsOp (p.1 * p.2) x) = x := by
    have hbij : (∑ p ∈ S.filter (fun p ↦ p.1 * p.2 ≤ R),
        algebraMap ℚ Λ (w₁ p.1 * w₂ p.2) * adamsOp (p.1 * p.2) x) =
        ∑ q ∈ (Finset.Icc 1 R).sigma (fun m ↦ m.divisors),
          algebraMap ℚ Λ (w₁ q.2 * w₂ (q.1 / q.2)) * adamsOp q.1 x := by
      refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ (q.2, q.1 / q.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp
        have hpos : 0 < p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hp.2⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hpos.ne'⟩⟩
      · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
        obtain ⟨⟨hm1, hmR⟩, hdvd, _⟩ := hq
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hmR⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, (Nat.div_le_self m d).trans hmR⟩⟩,
          by dsimp only; rw [Nat.mul_div_cancel' hdvd]; exact hmR⟩
      · intro p hp; simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp
        exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 hp.1.1.1)
      · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
        exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
      · intro p hp; simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp
        dsimp only; rw [Nat.mul_div_cancel_left p.2 hp.1.1.1]
    rw [hbij, Finset.sum_sigma]
    have hc : ∀ m ∈ Finset.Icc 1 R,
        (∑ d ∈ m.divisors, algebraMap ℚ Λ (w₁ d * w₂ (m / d)) * adamsOp m x) =
          if m = 1 then x else 0 := fun m hm ↦ by
      rw [← Finset.sum_mul, ← map_sum, hconv m hm]; split_ifs with hm1 <;> simp [hm1]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']; simp [Finset.mem_Icc.mpr ⟨le_rfl, hR⟩]
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 * p.2 ≤ R), hlow,
    add_sub_cancel_left]
  refine K.sum_mem fun p hp ↦ K.mul_mem_left _ (hcut (p.1 * p.2) ?_)
  have := (Finset.mem_filter.mp hp).2; omega
/-- Left Dirichlet–Möbius inversion of `adamsDivisorSum` modulo an ideal $K$. -/
theorem adamsMoebiusSum_adamsDivisorSum_sub_mem {K : Ideal Λ} {R : ℕ} (hR : 1 ≤ R) {ν : Λ}
    (hcut : ∀ k, R < k → adamsOp k ν ∈ K) : adamsMoebiusSum R (adamsDivisorSum R ν) - ν ∈ K := by
  rw [adamsMoebiusSum_def, adamsDivisorSum_def]
  refine adams_dirichlet_double_sum_mod hR
    (fun j ↦ (ArithmeticFunction.moebius j : ℚ) / (j : ℚ) ^ 2)
    (fun k ↦ 1 / (k : ℚ) ^ 2) hcut fun m _ ↦ ?_
  have hinner : ∀ d ∈ m.divisors,
      ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ) ^ 2) * (1 / ((m / d : ℕ) : ℚ) ^ 2) =
        (ArithmeticFunction.moebius d : ℚ) / (m : ℚ) ^ 2 := fun d hd ↦ by
    have hm : (m : ℚ) = (d : ℚ) * ((m / d : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    rw [hm]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, sum_divisors_moebius_rat]
  split_ifs with hm1 <;> simp [hm1]
/-- Right Dirichlet–Möbius inversion of `adamsDivisorSum` modulo an ideal $K$. -/
theorem adamsDivisorSum_adamsMoebiusSum_sub_mem {K : Ideal Λ} {R : ℕ} (hR : 1 ≤ R) {τ : Λ}
    (hcut : ∀ k, R < k → adamsOp k τ ∈ K) : adamsDivisorSum R (adamsMoebiusSum R τ) - τ ∈ K := by
  rw [adamsDivisorSum_def, adamsMoebiusSum_def]
  refine adams_dirichlet_double_sum_mod hR (fun j ↦ 1 / (j : ℚ) ^ 2)
    (fun k ↦ (ArithmeticFunction.moebius k : ℚ) / (k : ℚ) ^ 2) hcut fun m _ ↦ ?_
  have hinner : ∀ d ∈ m.divisors,
      (1 / (d : ℚ) ^ 2) * ((ArithmeticFunction.moebius (m / d) : ℚ) / ((m / d : ℕ) : ℚ) ^ 2) =
        (ArithmeticFunction.moebius (m / d) : ℚ) / (m : ℚ) ^ 2 := fun d hd ↦ by
    have hm : (m : ℚ) = (d : ℚ) * ((m / d : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    rw [hm]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div,
    Nat.sum_div_divisors m (fun b ↦ (ArithmeticFunction.moebius b : ℚ)), sum_divisors_moebius_rat]
  split_ifs with hm1 <;> simp [hm1]
/-- Left Möbius inversion on an ideal filtration `I` modulo $I_N$. -/
theorem adamsMoebiusSum_adamsDivisorSum_mod_filtration {I : ℕ → Ideal Λ} {N R : ℕ} (hR : 1 ≤ R)
    (hcut : ∀ {k : ℕ}, R < k → ∀ {x : Λ}, x ∈ I 1 → adamsOp k x ∈ I N) {ν : Λ} (hν : ν ∈ I 1) :
    adamsMoebiusSum R (adamsDivisorSum R ν) - ν ∈ I N :=
  adamsMoebiusSum_adamsDivisorSum_sub_mem hR fun _ hk ↦ hcut hk hν
/-- Right Möbius inversion on an ideal filtration `I` modulo $I_N$. -/
theorem adamsDivisorSum_adamsMoebiusSum_mod_filtration {I : ℕ → Ideal Λ} {N R : ℕ} (hR : 1 ≤ R)
    (hcut : ∀ {k : ℕ}, R < k → ∀ {x : Λ}, x ∈ I 1 → adamsOp k x ∈ I N) {τ : Λ} (hτ : τ ∈ I 1) :
    adamsDivisorSum R (adamsMoebiusSum R τ) - τ ∈ I N :=
  adamsDivisorSum_adamsMoebiusSum_sub_mem hR fun _ hk ↦ hcut hk hτ
/-- For any Adams-convergent filtration `I`, every modulus $I_N$ admits a uniform cutoff $R \ge 1$
beyond which `adamsDivisorSum` and `adamsMoebiusSum` are mutually inverse and cutoff-independent
on $I_1$ modulo $I_N$. -/
theorem exists_cutoff_adamsDivisorSum_inv {I : ℕ → Ideal Λ} [hI : Ideal.IsAdamsConvergent I]
    (N : ℕ) : ∃ R : ℕ, 1 ≤ R ∧ ∀ {R₁ : ℕ}, R ≤ R₁ → ∀ {x : Λ}, x ∈ I 1 →
      adamsMoebiusSum R₁ (adamsDivisorSum R₁ x) - x ∈ I N ∧
      adamsDivisorSum R₁ (adamsMoebiusSum R₁ x) - x ∈ I N ∧
      adamsDivisorSum R₁ x - adamsDivisorSum R x ∈ I N ∧
      adamsMoebiusSum R₁ x - adamsMoebiusSum R x ∈ I N := by
  obtain ⟨R₀, hR₀⟩ := hI.eventually_adamsOp_mem N
  refine ⟨max 1 R₀, le_max_left 1 R₀, fun {R₁} hR₁ {x} hx ↦ ?_⟩
  have hcut1 : ∀ k, R₁ < k → adamsOp k x ∈ I N :=
    fun k hk ↦ hR₀ ((le_max_right 1 R₀).trans (hR₁.trans hk.le)) hx
  have hcut0 : ∀ k, max 1 R₀ < k → adamsOp k x ∈ I N :=
    fun k hk ↦ hR₀ ((le_max_right 1 R₀).trans hk.le) hx
  exact ⟨adamsMoebiusSum_adamsDivisorSum_sub_mem ((le_max_left 1 R₀).trans hR₁) hcut1,
    adamsDivisorSum_adamsMoebiusSum_sub_mem ((le_max_left 1 R₀).trans hR₁) hcut1,
    adamsDivisorSum_sub_mem_of_le hR₁ hcut0, adamsMoebiusSum_sub_mem_of_le hR₁ hcut0⟩
/-- Key Adams shift identity: for $m \ge 1$,
$\frac{1}{m} \psi^m\bigl(\sum_{l = 1}^R \frac{\psi^l(\nu)}{l^2}\bigr) =
\sum_{l = 1}^R \frac{\psi^{m l}(\nu)}{m l^2}$. -/
theorem inv_natCast_smul_adamsOp_adamsDivisorSum {m : ℕ} (hm : 1 ≤ m) (R : ℕ) (ν : Λ) :
    (1 / (m : ℚ)) • adamsOp m (adamsDivisorSum R ν) =
      ∑ l ∈ Finset.Icc 1 R,
        algebraMap ℚ Λ (1 / ((m : ℚ) * (l : ℚ) ^ 2)) * adamsOp (m * l) ν := by
  rw [adamsDivisorSum_def, adamsOp_sum, Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [adamsOp_mul hm, ← adamsRingHom_apply hm (algebraMap ℚ Λ _), RingHom.map_rat_algebraMap,
    adamsOp_comp hm (Finset.mem_Icc.mp hl).1, ← mul_assoc, ← map_mul]
  congr 2; ring
end AdamsDivisorSum

end PaperLib.PreLambdaRing

/-! ## Section 3: Symmetric-Group Cycle-Index Adams Trace & Pólya–Plethystic Identity -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section CycleTrace
variable {α β : Type*} [Fintype α] [Fintype β] {R : Type*} [CommRing R] [PreLambdaRing R]
/-- Cycle-index Adams trace $\mathrm{tr}_h(x^{\otimes |\alpha|}) :=
\prod_{r \in \mathrm{fullCycleType}(h)} \psi^r(x)$, without requiring `[DecidableEq α]`. -/
noncomputable def adamsCycleTrace (h : Equiv.Perm α) (x : R) : R := by
  classical exact (h.fullCycleType.map fun r ↦ PreLambdaRing.adamsOp r x).prod
theorem adamsCycleTrace_eq_prod [DecidableEq α] (h : Equiv.Perm α) (x : R) :
    adamsCycleTrace h x = (h.fullCycleType.map fun r ↦ PreLambdaRing.adamsOp r x).prod := by
  unfold adamsCycleTrace; congr!
private lemma multiset_sum_eq_sum_mul_count (s : Finset ℕ) (m : Multiset ℕ)
    (hm : ∀ r ∈ m, r ∈ s) : ∑ r ∈ s, r * m.count r = m.sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a ∈ s := hm a (Multiset.mem_cons_self a t)
    simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib,
      ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr), Multiset.sum_cons]
    have hite : (∑ r ∈ s, r * if r = a then 1 else 0) = a := by
      have h : (∑ r ∈ s, r * if r = a then 1 else 0) = ∑ r ∈ s, if r = a then a else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by split_ifs with hr <;> simp [hr]
      rw [h, Finset.sum_ite_eq', ite_eq_left ha]
    rw [hite, add_comm]
private lemma multiset_prod_map_eq_prod_pow {S : Type*} [CommMonoid S] (f : ℕ → S)
    (s : Finset ℕ) (m : Multiset ℕ) (hm : ∀ r ∈ m, r ∈ s) :
    (m.map f).prod = ∏ r ∈ s, f r ^ m.count r := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a ∈ s := hm a (Multiset.mem_cons_self a t)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr)]
    symm; rw [← Finset.mul_prod_erase s _ ha, ← Finset.mul_prod_erase s _ ha,
      Multiset.count_cons_self, pow_succ', mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun _ hr ↦ by
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hr)]
/-- Weighted sum of cycle multiplicities: $\sum_{r = 1}^{|\alpha|} r \cdot c_r(h) = |\alpha|$. -/
theorem sum_Icc_mul_cycleCount [DecidableEq α] (h : Equiv.Perm α) :
    ∑ r ∈ Finset.Icc 1 (Fintype.card α), r * h.fullCycleType.count r = Fintype.card α := by
  rw [← h.sum_fullCycleType]
  exact multiset_sum_eq_sum_mul_count _ _ fun _ hr ↦
    Finset.mem_Icc.mpr ⟨pos_of_mem_fullCycleType hr,
      h.sum_fullCycleType ▸ Multiset.le_sum_of_mem hr⟩
/-- Multiplicity-power formula:
$\mathrm{tr}_h(x^{\otimes |\alpha|}) = \prod_{r = 1}^{|\alpha|} \psi^r(x)^{c_r(h)}$. -/
theorem adamsCycleTrace_eq_prod_pow [DecidableEq α] (h : Equiv.Perm α) (x : R) :
    adamsCycleTrace h x = ∏ r ∈ Finset.Icc 1 (Fintype.card α),
      PreLambdaRing.adamsOp r x ^ h.fullCycleType.count r := by
  rw [adamsCycleTrace_eq_prod]
  exact multiset_prod_map_eq_prod_pow _ _ _ fun _ hr ↦
    Finset.mem_Icc.mpr ⟨pos_of_mem_fullCycleType hr,
      h.sum_fullCycleType ▸ Multiset.le_sum_of_mem hr⟩
@[simp, grind =] theorem adamsCycleTrace_one (x : R) :
    adamsCycleTrace (1 : Equiv.Perm α) x = x ^ Fintype.card α := by
  classical
  rw [adamsCycleTrace_eq_prod, fullCycleType_one, Multiset.map_replicate,
    PreLambdaRing.adamsOp_one, Multiset.prod_replicate]
/-- Trace of a single cycle moving $k = |h.\mathrm{support}|$ points:
$\mathrm{tr}_h(x^{\otimes n}) = \psi^k(x) \cdot x^{n - k}$. -/
theorem adamsCycleTrace_of_isCycle [DecidableEq α] {h : Equiv.Perm α} (hh : h.IsCycle) (x : R) :
    adamsCycleTrace h x =
      PreLambdaRing.adamsOp h.support.card x * x ^ (Fintype.card α - h.support.card) := by
  rw [adamsCycleTrace_eq_prod, fullCycleType_def, parts_partition_of_isCycle hh,
    Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
    PreLambdaRing.adamsOp_one, Multiset.prod_replicate]
/-- Trace of a transitive (single-cycle) permutation on $\alpha$:
$\mathrm{tr}_h(x^{\otimes |\alpha|}) = \psi^{|\alpha|}(x)$. -/
theorem adamsCycleTrace_of_forall_sameCycle {h : Equiv.Perm α} {a : α}
    (ha : ∀ y, h.SameCycle a y) (x : R) :
    adamsCycleTrace h x = PreLambdaRing.adamsOp (Fintype.card α) x := by
  classical
  rw [adamsCycleTrace_eq_prod, fullCycleType_of_forall_sameCycle h ha,
    Multiset.map_singleton, Multiset.prod_singleton]
@[simp, grind =] theorem adamsCycleTrace_conj (g h : Equiv.Perm α) (x : R) :
    adamsCycleTrace (g * h * g⁻¹) x = adamsCycleTrace h x := by
  classical rw [adamsCycleTrace_eq_prod, adamsCycleTrace_eq_prod, fullCycleType_conj]
@[simp, grind =] theorem adamsCycleTrace_permCongr (e : α ≃ β) (h : Equiv.Perm α) (x : R) :
    adamsCycleTrace (e.permCongr h) x = adamsCycleTrace h x := by
  classical rw [adamsCycleTrace_eq_prod, adamsCycleTrace_eq_prod, fullCycleType_permCongr]
@[simp, grind =] theorem adamsCycleTrace_one_right [IsAdamsLambdaRing R] (h : Equiv.Perm α) :
    adamsCycleTrace h (1 : R) = 1 := by
  classical
  rw [adamsCycleTrace_eq_prod]
  refine Multiset.prod_eq_one fun _ hy ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact PreLambdaRing.adamsOp_one_right (pos_of_mem_fullCycleType hr)
@[simp, grind =] theorem adamsCycleTrace_mul [IsAdamsLambdaRing R] (h : Equiv.Perm α) (x y : R) :
    adamsCycleTrace h (x * y) = adamsCycleTrace h x * adamsCycleTrace h y := by
  classical
  rw [adamsCycleTrace_eq_prod, adamsCycleTrace_eq_prod, adamsCycleTrace_eq_prod]
  have hmap : h.fullCycleType.map (fun r ↦ PreLambdaRing.adamsOp r (x * y)) =
      h.fullCycleType.map (fun r ↦ PreLambdaRing.adamsOp r x * PreLambdaRing.adamsOp r y) :=
    Multiset.map_congr rfl fun r hr ↦ PreLambdaRing.adamsOp_mul (pos_of_mem_fullCycleType hr) x y
  rw [hmap, Multiset.prod_map_mul]
/-- Full cycle type of a disjoint sum permutation `Equiv.sumCongr σ τ`. -/
theorem fullCycleType_sumCongr [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    fullCycleType (Equiv.sumCongr σ τ : Equiv.Perm (α ⊕ β)) =
      σ.fullCycleType + τ.fullCycleType := by
  have hp : ∀ x : α ⊕ β, (Equiv.sumCongr σ τ x).isLeft = true ↔ x.isLeft = true := by
    rintro (a | b) <;> simp
  rw [fullCycleType_eq_add_subtypePerm (Equiv.sumCongr σ τ : Equiv.Perm (α ⊕ β))
    (fun x ↦ x.isLeft = true) hp]
  congr 1
  · let eL : {x : α ⊕ β // x.isLeft = true} ≃ α :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl a, _ => a | Sum.inr _, h => by simp at h
        invFun := fun a ↦ ⟨Sum.inl a, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp at hx
        right_inv := fun _ ↦ rfl }
    rw [← fullCycleType_permCongr eL]; congr 1
  · let eR : {x : α ⊕ β // ¬ x.isLeft = true} ≃ β :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr b, _ => b | Sum.inl _, h => by simp at h
        invFun := fun b ↦ ⟨Sum.inr b, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => simp at hx | inr _ => rfl
        right_inv := fun _ ↦ rfl }
    rw [← fullCycleType_permCongr eR]; congr 1
end CycleTrace

/-! ### Pólya–Plethystic Cycle-Index Theorem -/

section PolyaPlethystic
private def cycleEmb {n : ℕ} {j : Fin (n + 1)} (e : Fin j.1 ↪ Fin n) :
    Fin (j.1 + 1) ↪ Fin (n + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  inj' a b hab := by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => rfl
      | succ _ => exact absurd hab (Fin.succ_ne_zero _).symm
    | succ a => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.succ_ne_zero _)
      | succ b => exact congrArg Fin.succ (e.injective (Fin.succ_inj.mp hab))
private lemma card_compl_cycleEmb {n : ℕ} {j : Fin (n + 1)} (e : Fin j.1 ↪ Fin n) :
    Fintype.card {x : Fin (n + 1) // x ∉ Set.range (cycleEmb e)} = n - j.1 := by
  classical
  have hcr : Fintype.card (Set.range (cycleEmb e)) = j.1 + 1 := by
    rw [Set.card_range_of_injective (cycleEmb e).injective, Fintype.card_fin]
  have hsum := Fintype.card_congr (Equiv.Set.sumCompl (Set.range (cycleEmb e)))
  rw [Fintype.card_sum, Fintype.card_fin, hcr] at hsum
  change j.1 + 1 + Fintype.card {x : Fin (n + 1) // x ∉ Set.range (cycleEmb e)} = n + 1 at hsum
  omega
private noncomputable def complEquiv {n : ℕ} {j : Fin (n + 1)} (e : Fin j.1 ↪ Fin n) :
    {x : Fin (n + 1) // x ∉ Set.range (cycleEmb e)} ≃ Fin (n - j.1) :=
  Fintype.equivFinOfCardEq (card_compl_cycleEmb e)
private noncomputable def splitEquiv {n : ℕ} {j : Fin (n + 1)} (e : Fin j.1 ↪ Fin n) :
    Fin (j.1 + 1) ⊕ Fin (n - j.1) ≃ Fin (n + 1) :=
  ((Equiv.ofInjective (cycleEmb e) (cycleEmb e).injective).sumCongr (complEquiv e).symm).trans
    (Equiv.Set.sumCompl (Set.range (cycleEmb e)))
private lemma finRotate_pow_zero {m k : ℕ} (hk : k < m + 1) :
    (finRotate (m + 1) ^ k) 0 = ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]
private lemma finRotate_pow_self (m : ℕ) : (finRotate (m + 1) ^ (m + 1)) 0 = 0 := by
  rw [pow_succ', Perm.mul_apply, finRotate_pow_zero (by omega), finRotate_last']; exact Fin.ext rfl
private lemma fullCycleType_finRotate (m : ℕ) : (finRotate (m + 1)).fullCycleType = {m + 1} := by
  rw [fullCycleType_of_forall_sameCycle _ (x := 0)]
  · simp
  · intro y; exact ⟨(y.1 : ℤ), by rw [zpow_natCast, finRotate_pow_zero y.2]⟩
private lemma sumCongr_pow_inl {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) (a : α)
    (k : ℕ) :
    ((Equiv.sumCongr σ τ : Equiv.Perm (α ⊕ β)) ^ k) (Sum.inl a) = Sum.inl ((σ ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, Equiv.sumCongr_apply, Sum.map_inl, pow_succ', Perm.mul_apply]
private noncomputable def permFinSuccBack {n : ℕ} :
    (Σ j : Fin (n + 1), (Fin j.1 ↪ Fin n) × Equiv.Perm (Fin (n - j.1))) →
      Equiv.Perm (Fin (n + 1)) :=
  fun ⟨j, e, τ⟩ ↦ (splitEquiv e).permCongr (Equiv.sumCongr (finRotate (j.1 + 1)) τ)
private lemma permFinSuccBack_pow_zero {n : ℕ} (j : Fin (n + 1)) (e : Fin j.1 ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j.1))) (k : ℕ) :
    (permFinSuccBack ⟨j, e, τ⟩ ^ k) 0 = cycleEmb e ((finRotate (j.1 + 1) ^ k) 0) := by
  have h0 : (0 : Fin (n + 1)) = splitEquiv e (Sum.inl 0) := rfl
  have hpow : (splitEquiv e).permCongr
      (Equiv.sumCongr (finRotate (j.1 + 1)) τ : Equiv.Perm (Fin (j.1 + 1) ⊕ Fin (n - j.1))) ^ k =
      (splitEquiv e).permCongr
        ((Equiv.sumCongr (finRotate (j.1 + 1)) τ :
          Equiv.Perm (Fin (j.1 + 1) ⊕ Fin (n - j.1))) ^ k) := by
    have := (map_pow (splitEquiv e).permCongrHom
      (Equiv.sumCongr (finRotate (j.1 + 1)) τ :
        Equiv.Perm (Fin (j.1 + 1) ⊕ Fin (n - j.1))) k).symm
    simpa [Equiv.permCongrHom_coe] using this
  rw [permFinSuccBack, hpow, h0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    sumCongr_pow_inl]; rfl
private lemma permFinSuccBack_injective {n : ℕ} : Function.Injective (permFinSuccBack (n := n)) :=
  by
    rintro ⟨j₁, e₁, τ₁⟩ ⟨j₂, e₂, τ₂⟩ h
    have hmp : ∀ (j : Fin (n + 1)) (e : Fin j.1 ↪ Fin n) (τ : Equiv.Perm (Fin (n - j.1))),
        Function.minimalPeriod (permFinSuccBack ⟨j, e, τ⟩) 0 = j.1 + 1 := fun j e τ ↦ by
      have hper : Function.IsPeriodicPt (permFinSuccBack ⟨j, e, τ⟩) (j.1 + 1) 0 := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, permFinSuccBack_pow_zero,
          finRotate_pow_self]; rfl
      refine le_antisymm (hper.minimalPeriod_le (by omega)) ?_
      by_contra hlt; push Not at hlt
      set p := Function.minimalPeriod (permFinSuccBack ⟨j, e, τ⟩) 0
      have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts ⟨j.1 + 1, by omega, hper⟩
      have hfix : cycleEmb e ⟨p, hlt⟩ = cycleEmb e 0 := by
        have := Function.iterate_minimalPeriod (f := permFinSuccBack ⟨j, e, τ⟩) (x := 0)
        rwa [← Perm.coe_pow, permFinSuccBack_pow_zero, finRotate_pow_zero hlt] at this
      have hval := congrArg Fin.val ((cycleEmb e).injective hfix); simp at hval; omega
    have hj : j₁ = j₂ := by
      have h1 := hmp j₁ e₁ τ₁; rw [h, hmp j₂ e₂ τ₂] at h1; exact Fin.ext (by omega)
    subst hj
    have he : e₁ = e₂ := by
      ext i
      have hpow := congrArg (fun σ : Perm (Fin (n + 1)) ↦ (σ ^ (i.1 + 1)) 0) h
      rw [permFinSuccBack_pow_zero, permFinSuccBack_pow_zero,
        finRotate_pow_zero (Nat.succ_lt_succ i.2)] at hpow
      change (e₁ i).succ = (e₂ i).succ at hpow
      exact congrArg Fin.val (Fin.succ_inj.mp hpow)
    subst he
    have hτ : τ₁ = τ₂ := by
      have hsc := (splitEquiv e₁).permCongr.injective h
      ext y
      have hy : (Sum.inr (τ₁ y) : Fin (j₁.1 + 1) ⊕ Fin (n - j₁.1)) = Sum.inr (τ₂ y) :=
        congrArg (fun ρ : Fin (j₁.1 + 1) ⊕ Fin (n - j₁.1) ≃ _ ↦ ρ (Sum.inr y)) hsc
      exact congrArg Fin.val (Sum.inr.inj hy)
    rw [hτ]
private lemma card_permFinSucc_sigma (n : ℕ) :
    Fintype.card (Σ j : Fin (n + 1), (Fin j.1 ↪ Fin n) × Equiv.Perm (Fin (n - j.1))) =
      (n + 1).factorial := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm, Fintype.card_fin]
  have hterm : ∀ j : Fin (n + 1), n.descFactorial j.1 * (n - j.1).factorial = n.factorial :=
    fun j ↦ by
      rw [Nat.descFactorial_eq_div (Nat.lt_succ_iff.mp j.2)]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.factorial_succ]
private lemma permFinSuccBack_bijective (n : ℕ) : Function.Bijective (permFinSuccBack (n := n)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨permFinSuccBack_injective, by
    rw [card_permFinSucc_sigma, Fintype.card_perm, Fintype.card_fin]⟩
private lemma fullCycleType_permFinSuccBack {n : ℕ} (j : Fin (n + 1)) (e : Fin j.1 ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j.1))) :
    (permFinSuccBack ⟨j, e, τ⟩).fullCycleType = (j.1 + 1) ::ₘ τ.fullCycleType := by
  rw [permFinSuccBack, fullCycleType_permCongr, fullCycleType_sumCongr, fullCycleType_finRotate,
    Multiset.singleton_add]
/-- **General exponential formula for symmetric-group cycle indices**: for any sequence
`a : ℕ → R` in a commutative $\mathbb{Q}$-algebra $R$,
$$\sum_{n = 0}^\infty \frac{1}{n!} \left(\sum_{h \in S_n}
\prod_{r \in \mathrm{fullCycleType}(h)} a(r)\right) X^n =
\exp\!\left(\sum_{r = 1}^\infty \frac{a(r)}{r} X^r\right).$$ -/
theorem cycleIndex_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ∑ h : Equiv.Perm (Fin n), (h.fullCycleType.map a).prod) =
      (PowerSeries.exp R).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n) := by
  set F : PowerSeries R := PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
    ∑ h : Equiv.Perm (Fin n), (h.fullCycleType.map a).prod
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [F, fullCycleType_of_isEmpty]
  suffices hlog : PowerSeries.logOf F = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n by
    rw [← hlog, PowerSeries.subst_exp_logOf hF0]
  rw [PowerSeries.logOf_eq_mk_iff hF0]
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hrec : (∑ h : Equiv.Perm (Fin (n + 1)), (h.fullCycleType.map a).prod) =
      ∑ j : Fin (n + 1), (n.descFactorial j.1 : R) * a (j.1 + 1) *
        ∑ τ : Equiv.Perm (Fin (n - j.1)), (τ.fullCycleType.map a).prod := by
    rw [← Fintype.sum_bijective _ (permFinSuccBack_bijective n) _ _ (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp_rw [fullCycleType_permFinSuccBack, Multiset.map_cons, Multiset.prod_cons,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hrhs : PowerSeries.coeff (n + 1) F * ((n : R) + 1) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ h : Equiv.Perm (Fin (n + 1)), (h.fullCycleType.map a).prod := by
    simp only [F, PowerSeries.coeff_mk]
    have hnat : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by simp
    rw [mul_right_comm, hnat, ← map_mul]; congr 2; rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rw [hrhs, hrec, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [F, PowerSeries.coeff_mk]
  have hrat : (1 / (n.factorial : ℚ)) * (n.descFactorial j.1 : ℚ) =
      1 / ((n - j.1).factorial : ℚ) := by
    have hmul : (n.descFactorial j.1 : ℚ) * ((n - j.1).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_div (Nat.lt_succ_iff.mp j.2)]
                         exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega)))
    have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n - j.1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; linarith
  have hcast : algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.descFactorial j.1 : R) =
      algebraMap ℚ R (1 / ((n - j.1).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, hrat]
  linear_combination -(a (j.1 + 1) *
    ∑ τ : Equiv.Perm (Fin (n - j.1)), (τ.fullCycleType.map a).prod) * hcast
/-- **Pólya–Plethystic Cycle-Index Theorem**: in `PowerSeries R` over any commutative
$\mathbb{Q}$-algebra pre-$\lambda$-ring $R$, the cycle-index generating series of
`PaperLib.Equiv.Perm.adamsCycleTrace` equals
`PowerSeries.plethysticExpWith (fun r ↦ PreLambdaRing.adamsAddHom r) (C x * X)`. -/
theorem adamsCycleTrace_generatingSeries_eq_plethysticExpWith
    {R : Type*} [CommRing R] [Algebra ℚ R] [PreLambdaRing R] (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ∑ h : Equiv.Perm (Fin n), adamsCycleTrace h x) =
      PowerSeries.plethysticExpWith (fun r ↦ PreLambdaRing.adamsAddHom r)
        (PowerSeries.C x * PowerSeries.X) := by
  rw [PowerSeries.plethysticExpWith_def]
  have hdiv : PowerSeries.plethysticDivisorTransform (fun r ↦ PreLambdaRing.adamsAddHom r)
      (PowerSeries.C x * PowerSeries.X) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • PreLambdaRing.adamsOp n x := by
    ext n; rw [PowerSeries.coeff_plethysticDivisorTransform, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, Finset.sum_eq_single n]
      · rw [Nat.div_self (Nat.pos_of_ne_zero hn), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          ite_eq_left rfl, mul_one, PreLambdaRing.adamsAddHom_apply, Algebra.smul_def, one_div]
      · intro d hd hdn
        have hnd : n / d ≠ 1 := fun h1 ↦ hdn <| by
          have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd); rwa [h1, one_mul] at this
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hnd, mul_zero,
          map_zero, mul_zero]
      · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩) hnot
  rw [hdiv, ← cycleIndex_eq_subst_exp (fun r ↦ PreLambdaRing.adamsOp r x)]
  ext n; simp only [PowerSeries.coeff_mk]; congr 1
  exact Finset.sum_congr rfl fun h _ ↦ adamsCycleTrace_eq_prod h x
/-- Concrete witness on `Equiv.Perm (Fin 3)` acting on $p_1 \in \mathbb{Q}\llbracket p_1, p_2,
\dots \rrbracket$: identity, transposition, and 3-cycle yield pairwise distinct monomials
$p_1^3$, $p_2 p_1$, and $p_3$. -/
private theorem adamsCycleTrace_fin3_witness :
    let p₁ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (1 : ℕ+)
    let p₂ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (2 : ℕ+)
    let p₃ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (3 : ℕ+)
    adamsCycleTrace (1 : Equiv.Perm (Fin 3)) p₁ = p₁ ^ 3 ∧
      adamsCycleTrace (Equiv.swap (0 : Fin 3) 1) p₁ = p₂ * p₁ ∧
      adamsCycleTrace (finRotate 3) p₁ = p₃ ∧ p₁ ^ 3 ≠ p₂ * p₁ ∧ p₂ * p₁ ≠ p₃ := by
  let p₁ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (1 : ℕ+)
  let p₂ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (2 : ℕ+)
  let p₃ : MvPowerSeries ℕ+ ℚ := MvPowerSeries.X (3 : ℕ+)
  have hmul : p₂ * p₁ =
      MvPowerSeries.monomial (Finsupp.single (2 : ℕ+) 1 + Finsupp.single (1 : ℕ+) 1) 1 := by
    simp [p₂, p₁, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [adamsCycleTrace_of_isCycle (isCycle_swap (by decide)),
      card_support_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp only [Fintype.card_fin, Nat.reduceSub, pow_one]
    rw [PreLambdaRing.adamsOp_mvPowerSeriesPNat_X (by omega)]; rfl
  · rw [adamsCycleTrace_of_forall_sameCycle (a := 0) (fun y ↦ ⟨(y.1 : ℤ), by
      rw [zpow_natCast, finRotate_pow_zero y.2]⟩)]
    simp only [Fintype.card_fin]
    rw [PreLambdaRing.adamsOp_mvPowerSeriesPNat_X (by omega)]; rfl
  · intro h
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 3)) h
    have h1 : MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 3) (p₁ ^ 3) = 1 := by
      simp [p₁, MvPowerSeries.X_pow_eq]
    have h2 : MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 3) (p₂ * p₁) = 0 := by
      rw [hmul, MvPowerSeries.coeff_monomial, ite_eq_right]; intro heq
      have hval := congrArg (fun f : ℕ+ →₀ ℕ ↦ f (1 : ℕ+)) heq; simp at hval
    rw [h1, h2] at hc; exact one_ne_zero hc
  · intro h
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (3 : ℕ+) 1)) h
    have h1 : MvPowerSeries.coeff (Finsupp.single (3 : ℕ+) 1) p₃ = 1 := by simp [p₃]
    have h2 : MvPowerSeries.coeff (Finsupp.single (3 : ℕ+) 1) (p₂ * p₁) = 0 := by
      rw [hmul, MvPowerSeries.coeff_monomial, ite_eq_right]; intro heq
      have hval := congrArg (fun f : ℕ+ →₀ ℕ ↦ f (3 : ℕ+)) heq; simp at hval
    rw [h1, h2] at hc; exact zero_ne_one hc
end PolyaPlethystic

end PaperLib.Equiv.Perm

/-! ## Section 4: Unipotent Elementary Fraction Expansion -/

namespace PaperLib.AlgebraicGeometry

section UnipotentHorn
variable {R : Type*} [CommRing R]
/-- Truncated unipotent elementary fraction series
$\sum_{k = 0}^{N - 1} (q \zeta)^k (L - 1)^k \mathrm{inv}^{k + 1}$. -/
@[expose]
def unipotentHornSeries (q ζ L inv : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range N, (q * ζ) ^ k * (L - 1) ^ k * inv ^ (k + 1)
theorem unipotentHornSeries_def (q ζ L inv : R) (N : ℕ) : unipotentHornSeries q ζ L inv N =
    ∑ k ∈ Finset.range N, (q * ζ) ^ k * (L - 1) ^ k * inv ^ (k + 1) := rfl
@[simp, grind =] theorem unipotentHornSeries_zero (q ζ L inv : R) :
    unipotentHornSeries q ζ L inv 0 = 0 := by simp [unipotentHornSeries_def]
@[simp, grind =] theorem unipotentHornSeries_succ (q ζ L inv : R) (N : ℕ) :
    unipotentHornSeries q ζ L inv (N + 1) =
      unipotentHornSeries q ζ L inv N + (q * ζ) ^ N * (L - 1) ^ N * inv ^ (N + 1) :=
  Finset.sum_range_succ _ N
@[grind =] theorem unipotentHornSeries_one (q ζ L inv : R) :
    unipotentHornSeries q ζ L inv 1 = inv := by simp [unipotentHornSeries_def]
@[simp, grind =] theorem map_unipotentHornSeries {S : Type*} [CommRing S] (f : R →+* S)
    (q ζ L inv : R) (N : ℕ) :
    f (unipotentHornSeries q ζ L inv N) = unipotentHornSeries (f q) (f ζ) (f L) (f inv) N := by
  rw [unipotentHornSeries_def, unipotentHornSeries_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul, map_pow, map_sub, map_one]
/-- Exact telescoping remainder identity: when $(1 - q \zeta)\,\mathrm{inv} = 1$,
$(1 - q \zeta L)\,\mathrm{unipotentHornSeries}(q, \zeta, L, \mathrm{inv}, N) =
1 - (q \zeta)^N (L - 1)^N \mathrm{inv}^N$. -/
theorem one_sub_mul_unipotentHornSeries {q ζ L inv : R} (hinv : (1 - q * ζ) * inv = 1) (N : ℕ) :
    (1 - q * ζ * L) * unipotentHornSeries q ζ L inv N =
      1 - (q * ζ) ^ N * (L - 1) ^ N * inv ^ N := by
  let u : R := q * ζ * (L - 1) * inv
  have hterm (k : ℕ) :
      (1 - q * ζ * L) * ((q * ζ) ^ k * (L - 1) ^ k * inv ^ (k + 1)) = u ^ k - u ^ (k + 1) := by
    have hsplit : 1 - q * ζ * L = (1 - q * ζ) - q * ζ * (L - 1) := by ring
    have hp1 : (1 - q * ζ) * ((q * ζ) ^ k * (L - 1) ^ k * inv ^ (k + 1)) = u ^ k := by
      have : (1 - q * ζ) * ((q * ζ) ^ k * (L - 1) ^ k * inv ^ (k + 1)) =
          ((1 - q * ζ) * inv) * ((q * ζ) ^ k * (L - 1) ^ k * inv ^ k) := by rw [pow_succ]; ring
      rw [this, hinv, one_mul]; simp only [u, mul_pow]
    rw [hsplit, sub_mul, hp1]; simp only [u, mul_pow, pow_succ]; ring
  rw [unipotentHornSeries_def, Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_range_sub']
  simp only [u, pow_zero, mul_pow]
/-- **Unipotent elementary fraction expansion**: if $(1 - q \zeta)\,\mathrm{inv} = 1$ and
$(L - 1)^N = 0$, then $(1 - q \zeta L) \cdot \mathrm{unipotentHornSeries} = 1$. -/
theorem one_sub_mul_unipotentHornSeries_eq_one {q ζ L inv : R}
    (hinv : (1 - q * ζ) * inv = 1) {N : ℕ} (hL : (L - 1) ^ N = 0) :
    (1 - q * ζ * L) * unipotentHornSeries q ζ L inv N = 1 := by
  rw [one_sub_mul_unipotentHornSeries hinv, hL, mul_zero, zero_mul, sub_zero]
/-- If $(1 - q \zeta)\,\mathrm{inv} = 1$ and $(L - 1)^N = 0$, then $1 - q \zeta L$ is a unit. -/
theorem isUnit_one_sub_mul_of_unipotent {q ζ L inv : R}
    (hinv : (1 - q * ζ) * inv = 1) {N : ℕ} (hL : (L - 1) ^ N = 0) : IsUnit (1 - q * ζ * L) :=
  IsUnit.of_mul_eq_one (unipotentHornSeries q ζ L inv N)
    (one_sub_mul_unipotentHornSeries_eq_one hinv hL)
/-- Truncation independence of `unipotentHornSeries` once $(L - 1)^M = 0$. -/
theorem unipotentHornSeries_eq_of_le (q ζ L inv : R) {M N : ℕ} (hMN : M ≤ N)
    (hL : (L - 1) ^ M = 0) : unipotentHornSeries q ζ L inv N = unipotentHornSeries q ζ L inv M := by
  rw [unipotentHornSeries_def, unipotentHornSeries_def]; symm
  refine Finset.sum_subset (Finset.range_mono hMN) fun k hk hnot ↦ ?_
  have hge : M ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
  have hpow : (L - 1) ^ k = 0 := by rw [← Nat.add_sub_of_le hge, pow_add, hL, zero_mul]
  rw [hpow, mul_zero, zero_mul]
/-- Positive and negative witnesses on `DualNumber ℚ`: `nilpExp 2 ε = 1 + ε`, `nilpLog 2 (1 + ε) =
ε`, and `unipotentHornSeries` inverts $1 - 2(1 + \varepsilon)$ at $N = 2$ but fails at $N = 1$. -/
private theorem dualNumber_witnesses :
    let ε : DualNumber ℚ := DualNumber.eps
    Ideal.nilpExp 2 ε = 1 + ε ∧ Ideal.nilpLog 2 (1 + ε) = ε ∧
      (1 - (2 : DualNumber ℚ) * 1 * (1 + ε)) *
        unipotentHornSeries (2 : DualNumber ℚ) 1 (1 + ε) (-1) 2 = 1 ∧
      (1 - (2 : DualNumber ℚ) * 1 * (1 + ε)) *
        unipotentHornSeries (2 : DualNumber ℚ) 1 (1 + ε) (-1) 1 ≠ 1 := by
  let ε : DualNumber ℚ := DualNumber.eps
  have hε2 : ε ^ 2 = 0 := by rw [sq]; exact DualNumber.eps_mul_eps
  have hinv : (1 - (2 : DualNumber ℚ) * 1) * (-1) = 1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ideal.nilpExp_def, Finset.sum_range_succ, Finset.sum_range_one]; simp
  · rw [show (1 + ε : DualNumber ℚ) = Ideal.nilpExp 2 ε by
        rw [Ideal.nilpExp_def, Finset.sum_range_succ, Finset.sum_range_one]; simp]
    exact Ideal.nilpLog_nilpExp hε2
  · exact one_sub_mul_unipotentHornSeries_eq_one hinv (by simp)
  · intro h
    rw [unipotentHornSeries_one] at h
    have h2 : (1 - (2 : DualNumber ℚ) * 1 * (1 + ε)) * (-1) = 1 + 2 * ε := by ring
    rw [h2] at h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simp [TrivSqZeroExt.snd_mul, show (2 : DualNumber ℚ) = TrivSqZeroExt.inl 2 from rfl, ε] at hsnd
end UnipotentHorn

end PaperLib.AlgebraicGeometry
