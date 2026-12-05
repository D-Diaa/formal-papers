module

public import PaperLib.Dynamics.Hamiltonian.AblowitzLadik.MiwaBacklund
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Antidifference Tau Lifting and Two-Step Cocycle Commutativity for Ablowitz--Ladik

This module develops the single-step Miwa Bäcklund tau-function lifting theory for the
Ablowitz--Ladik hierarchy over an arbitrary commutative difference `ℚ`-algebra `(R, Λ)` equipped
with an additive antidifference `J : R →+ R` (`Λ (J x) - J x = x`), under standard Lean axioms:

1. Coefficientwise antidifference extensions `AblowitzLadik.psAntidiff` and
   `AblowitzLadik.mvAntidiff` on `PowerSeries R` and `MvPowerSeries σ R`, together with the
   negative-shift antidifference `AblowitzLadik.antidiffNeg`.
2. Univariate formal exponential and logarithm bridges (`AblowitzLadik.formalExp1`,
   `AblowitzLadik.formalLog1`) compatible with `AblowitzLadik.psEquiv01` and
   `AblowitzLadik.psEquiv10`.
3. Single-step positive and negative Miwa Bäcklund tau lifts (`AblowitzLadik.miwaPosTau`,
   `AblowitzLadik.miwaPosSigma`, `AblowitzLadik.miwaPosRho`, `AblowitzLadik.miwaNegTau`,
   `AblowitzLadik.miwaNegSigma`, `AblowitzLadik.miwaNegRho`), their single-step Hirota bilinear
   identities (`AblowitzLadik.miwaPosTau_hirota`, `AblowitzLadik.miwaNegTau_hirota`), and
   pairwise two-step tau cocycle commutativity (`AblowitzLadik.miwaPos_tau_cocycle`,
   `AblowitzLadik.miwaNeg_tau_cocycle`, `AblowitzLadik.miwaPos_miwaNeg_tau_cocycle`).
4. Concrete antidifference realizations for integer-lattice shifts (`ℤ → S`), torsion-free
   additive translation shifts (`G → S`), and nonzero complex translations (`ℂ → ℂ`).

## Main declarations

* `AblowitzLadik.IsDifferenceAntidiff`, `AblowitzLadik.antidiffNeg`,
  `AblowitzLadik.psAntidiff`, `AblowitzLadik.mvAntidiff`, `AblowitzLadik.mvShift`.
* `AblowitzLadik.formalExp1`, `AblowitzLadik.formalLog1`,
  `AblowitzLadik.psEquiv01_formalExp`, `AblowitzLadik.psEquiv10_formalExp`,
  `AblowitzLadik.psEquiv01_formalLog`, `AblowitzLadik.psEquiv10_formalLog`.
* `AblowitzLadik.miwaPosTau`, `AblowitzLadik.miwaPosSigma`, `AblowitzLadik.miwaPosRho`,
  `AblowitzLadik.miwaNegTau`, `AblowitzLadik.miwaNegSigma`, `AblowitzLadik.miwaNegRho`.
* `AblowitzLadik.map_miwaPosTau`, `AblowitzLadik.map_miwaPosSigma`,
  `AblowitzLadik.map_miwaPosRho`, `AblowitzLadik.map_miwaNeg`.
* `AblowitzLadik.miwaPosTau_hirota`, `AblowitzLadik.miwaNegTau_hirota`,
  `AblowitzLadik.miwaPos_tau_cocycle`, `AblowitzLadik.miwaNeg_tau_cocycle`,
  `AblowitzLadik.miwaPos_miwaNeg_tau_cocycle`.
* `AblowitzLadik.shiftInt`, `AblowitzLadik.antidiffInt`,
  `AblowitzLadik.isDifferenceAntidiff_antidiffInt`, `AblowitzLadik.addShift`,
  `AblowitzLadik.addAntidiff`, `AblowitzLadik.isDifferenceAntidiff_addAntidiff`,
  `AblowitzLadik.shiftComplex`, `AblowitzLadik.antidiffComplex`,
  `AblowitzLadik.isDifferenceAntidiff_antidiffComplex`.
-/

public section

noncomputable section

namespace AblowitzLadik

/-! ### 1. Antidifference Difference Rings and Single-Step Tau Lifting -/

section Antidifference

/-- Predicate expressing that `J : R →+ R` satisfies `Λ (J x) - J x = x` on `(R, Λ)`. -/
def IsDifferenceAntidiff {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) : Prop :=
  ∀ x : R, Λ (J x) - J x = x

theorem isDifferenceAntidiff_def {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) :
    IsDifferenceAntidiff Λ J = ∀ x : R, Λ (J x) - J x = x := (rfl)

theorem isDifferenceAntidiff_iff {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) :
    IsDifferenceAntidiff Λ J ↔ ∀ x : R, Λ (J x) - J x = x := Iff.rfl

theorem IsDifferenceAntidiff.shift_sub {R : Type*} [Ring R] {Λ : R ≃+* R} {J : R →+ R}
    (hJ : IsDifferenceAntidiff Λ J) (x : R) : Λ (J x) - J x = x := hJ x

/-- Negative-shift antidifference `x ↦ J (-(Λ x))` associated to `(Λ, J)`. -/
def antidiffNeg {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) : R →+ R where
  toFun x := J (-(Λ x))
  map_zero' := by simp
  map_add' x y := by rw [map_add, neg_add, map_add]

theorem antidiffNeg_def {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) :
    (antidiffNeg Λ J : R → R) = fun x ↦ J (-(Λ x)) := (rfl)

@[simp, grind =]
theorem antidiffNeg_apply {R : Type*} [Ring R] (Λ : R ≃+* R) (J : R →+ R) (x : R) :
    antidiffNeg Λ J x = J (-(Λ x)) := (rfl)

/-- `antidiffNeg Λ J` is an antidifference for `Λ.symm`. -/
theorem IsDifferenceAntidiff.neg_symm {R : Type*} [Ring R] {Λ : R ≃+* R} {J : R →+ R}
    (hJ : IsDifferenceAntidiff Λ J) : IsDifferenceAntidiff Λ.symm (antidiffNeg Λ J) := by
  intro x; rw [antidiffNeg_apply]
  have h := congrArg Λ.symm (hJ (-(Λ x)))
  rw [map_sub, Λ.symm_apply_apply] at h
  have h2 : Λ.symm (-(Λ x)) = -x := by rw [map_neg, Λ.symm_apply_apply]
  rw [h2] at h; rw [← neg_sub, h, neg_neg]

/-- Coefficientwise antidifference `psAntidiff J : PowerSeries R →+ PowerSeries R`. -/
def psAntidiff {R : Type*} [CommRing R] (J : R →+ R) : PowerSeries R →+ PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ J (PowerSeries.coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem psAntidiff_apply {R : Type*} [CommRing R] (J : R →+ R) (f : PowerSeries R) :
    psAntidiff J f = PowerSeries.mk fun n ↦ J (PowerSeries.coeff n f) := (rfl)

@[simp, grind =]
theorem coeff_psAntidiff {R : Type*} [CommRing R] (J : R →+ R) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psAntidiff J f) = J (PowerSeries.coeff n f) := by
  rw [psAntidiff_apply, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_psAntidiff {R : Type*} [CommRing R] (J : R →+ R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (psAntidiff J f) = J (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psAntidiff]

theorem isDifferenceAntidiff_psAntidiff {R : Type*} [CommRing R] {Λ : R ≃+* R} {J : R →+ R}
    (hJ : IsDifferenceAntidiff Λ J) : IsDifferenceAntidiff (psShift Λ) (psAntidiff J) := by
  intro f; ext n; rw [map_sub, psShift_apply, PowerSeries.coeff_map, coeff_psAntidiff]
  exact hJ (PowerSeries.coeff n f)

theorem psAntidiff_antidiffNeg {R : Type*} [CommRing R] (Λ : R ≃+* R) (J : R →+ R) :
    psAntidiff (antidiffNeg Λ J) = antidiffNeg (psShift Λ) (psAntidiff J) := by
  ext f n; simp [psShift_apply]

/-- Coefficientwise antidifference `mvAntidiff J : MvPowerSeries σ R →+ MvPowerSeries σ R`. -/
def mvAntidiff {σ R : Type*} [CommRing R] (J : R →+ R) :
    MvPowerSeries σ R →+ MvPowerSeries σ R where
  toFun f := fun d ↦ J (MvPowerSeries.coeff d f)
  map_zero' := by ext d; simp; rfl
  map_add' f g := by ext d; simp; rfl

theorem mvAntidiff_apply {σ R : Type*} [CommRing R] (J : R →+ R) (f : MvPowerSeries σ R) :
    mvAntidiff J f = fun d ↦ J (MvPowerSeries.coeff d f) := (rfl)

@[simp, grind =]
theorem coeff_mvAntidiff {σ R : Type*} [CommRing R] (J : R →+ R) (f : MvPowerSeries σ R)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (mvAntidiff J f) = J (MvPowerSeries.coeff d f) := (rfl)

@[simp, grind =]
theorem constantCoeff_mvAntidiff {σ R : Type*} [CommRing R] (J : R →+ R)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (mvAntidiff J f) = J (MvPowerSeries.constantCoeff f) := (rfl)

/-- Ring automorphism on `MvPowerSeries σ R` induced coefficientwise by `Λ : R ≃+* R`. -/
def mvShift (σ : Type*) {R : Type*} [CommRing R] (Λ : R ≃+* R) :
    MvPowerSeries σ R ≃+* MvPowerSeries σ R where
  toFun := MvPowerSeries.map (Λ : R →+* R)
  invFun := MvPowerSeries.map (Λ.symm : R →+* R)
  left_inv f := by ext d; simp
  right_inv f := by ext d; simp
  map_mul' := map_mul _
  map_add' := map_add _

theorem mvShift_def (σ : Type*) {R : Type*} [CommRing R] (Λ : R ≃+* R) :
    (mvShift σ Λ : MvPowerSeries σ R →+* MvPowerSeries σ R) =
      MvPowerSeries.map (Λ : R →+* R) := RingHom.ext fun _ ↦ (rfl)

@[simp] theorem mvShift_apply (σ : Type*) {R : Type*} [CommRing R] (Λ : R ≃+* R)
    (f : MvPowerSeries σ R) : mvShift σ Λ f = MvPowerSeries.map (Λ : R →+* R) f := (rfl)

@[simp] theorem mvShift_symm (σ : Type*) {R : Type*} [CommRing R] (Λ : R ≃+* R) :
    (mvShift σ Λ).symm = mvShift σ Λ.symm := RingEquiv.ext fun _ ↦ (rfl)

theorem isDifferenceAntidiff_mvAntidiff {σ R : Type*} [CommRing R] {Λ : R ≃+* R} {J : R →+ R}
    (hJ : IsDifferenceAntidiff Λ J) :
    IsDifferenceAntidiff (mvShift σ Λ) (mvAntidiff (σ := σ) J) := by
  intro f; ext d; rw [map_sub, mvShift_apply, MvPowerSeries.coeff_map, coeff_mvAntidiff]
  exact hJ (MvPowerSeries.coeff d f)

end Antidifference

section UnivariateExpLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Univariate formal exponential series on `PowerSeries R`. -/
def formalExp1 (f : PowerSeries R) : PowerSeries R := MvPowerSeries.formalExp f

theorem formalExp1_def (f : PowerSeries R) : formalExp1 f = MvPowerSeries.formalExp f := (rfl)

/-- Univariate formal logarithm series on `PowerSeries R`. -/
def formalLog1 (u : PowerSeries R) : PowerSeries R := MvPowerSeries.formalLog u

theorem formalLog1_def (u : PowerSeries R) : formalLog1 u = MvPowerSeries.formalLog u := (rfl)

@[simp] theorem constantCoeff_formalExp1 {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.constantCoeff (formalExp1 f) = 1 :=
  MvPowerSeries.constantCoeff_formalExp hf

theorem isUnit_formalExp1 {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) :
    IsUnit (formalExp1 f) := MvPowerSeries.isUnit_formalExp hf

@[simp] theorem constantCoeff_formalLog1 {u : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = 1) : PowerSeries.constantCoeff (formalLog1 u) = 0 :=
  MvPowerSeries.constantCoeff_formalLog hu

@[simp] theorem formalLog1_formalExp1 {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) : formalLog1 (formalExp1 f) = f :=
  MvPowerSeries.formalLog_formalExp hf

@[simp] theorem formalExp1_formalLog1 {u : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = 1) : formalExp1 (formalLog1 u) = u :=
  MvPowerSeries.formalExp_formalLog hu

theorem formalExp1_add {f g : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) : formalExp1 (f + g) = formalExp1 f * formalExp1 g :=
  MvPowerSeries.formalExp_add hf hg

theorem formalLog1_mul {u v : PowerSeries R} (hu : PowerSeries.constantCoeff u = 1)
    (hv : PowerSeries.constantCoeff v = 1) : formalLog1 (u * v) = formalLog1 u + formalLog1 v :=
  MvPowerSeries.formalLog_mul hu hv

theorem map_formalExp1 {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.map φ (formalExp1 f) = formalExp1 (PowerSeries.map φ f) :=
  MvPowerSeries.map_formalExp (hf ▸ IsNilpotent.zero) φ

theorem map_formalLog1 {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    {u : PowerSeries R} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map φ (formalLog1 u) = formalLog1 (PowerSeries.map φ u) := by
  have hu0 : MvPowerSeries.constantCoeff (u - 1) = 0 := by
    change PowerSeries.constantCoeff (u - 1) = 0; simp [hu]
  exact MvPowerSeries.map_formalLog (hu0 ▸ IsNilpotent.zero) φ

theorem toMvPowerSeries_formalExp1 {σ : Type*} (i : σ) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) :
    (formalExp1 f).toMvPowerSeries i = MvPowerSeries.formalExp (f.toMvPowerSeries i) := by
  rw [formalExp1_def, MvPowerSeries.formalExp_def, MvPowerSeries.formalExp_def,
    PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hf) (PowerSeries.HasSubst.X i)]

theorem toMvPowerSeries_formalLog1 {σ : Type*} (i : σ) {u : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = 1) :
    (formalLog1 u).toMvPowerSeries i = MvPowerSeries.formalLog (u.toMvPowerSeries i) := by
  have hu0 : PowerSeries.constantCoeff (u - 1) = 0 := by simp [hu]
  rw [formalLog1_def, MvPowerSeries.formalLog_def, MvPowerSeries.formalLog_def,
    PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hu0) (PowerSeries.HasSubst.X i),
    PowerSeries.subst_sub (PowerSeries.HasSubst.X i),
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X i), map_one]

private lemma X_pow_eq_monomial_single {σ S : Type*} [CommSemiring S] (i : σ) (k : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries σ S) ^ k =
      MvPowerSeries.monomial (Finsupp.single i k) (1 : S) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private lemma coeff_X_pow_mul_lt {σ S : Type*} [CommRing S] (i : σ) (k : ℕ)
    (p : MvPowerSeries σ S) {d : σ →₀ ℕ} (hd : d i < k) :
    MvPowerSeries.coeff d (MvPowerSeries.X i ^ k * p) = 0 := by
  rw [X_pow_eq_monomial_single, MvPowerSeries.coeff_monomial_mul]
  exact ite_eq_right fun h ↦ by have := h i; simp at this; omega

private lemma coe_trunc_eq_sum {S : Type*} [CommRing S] (f : PowerSeries S) (N : ℕ) :
    ((f.trunc N : Polynomial S) : PowerSeries S) =
      ∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k := by
  ext k
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  by_cases hk : k < N
  · rw [ite_eq_left (Finset.mem_range.mpr hk), PowerSeries.coeff_coe_trunc_of_lt hk]
  · rw [ite_eq_right (by simpa [Finset.mem_range] using hk)]
    cases N with
    | zero => simp [PowerSeries.trunc_zero']
    | succ m =>
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt]
      have := PowerSeries.natDegree_trunc_lt f m; omega

omit [Algebra ℚ R] in
private lemma coeff_psEquiv_aux {i j : Fin 2} (hij : i ≠ j)
    (ψ : PowerSeries (PowerSeries R) →+* MvPowerSeries (Fin 2) R)
    (hC : ∀ g, ψ (PowerSeries.C g) = g.toMvPowerSeries i)
    (hX : ψ PowerSeries.X = MvPowerSeries.X j)
    (f : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (ψ f) = PowerSeries.coeff (d i) (PowerSeries.coeff (d j) f) := by
  set N := d j + 1
  have hdecomp := PowerSeries.eq_X_pow_mul_shift_add_trunc N f
  conv_lhs => rw [hdecomp, map_add, map_mul, map_pow, hX, add_comm]
  rw [map_add, coeff_X_pow_mul_lt j N _ (Nat.lt_succ_self (d j)), add_zero, coe_trunc_eq_sum,
    map_sum, map_sum]
  have hterm : ∀ k, MvPowerSeries.coeff d (ψ (PowerSeries.C (PowerSeries.coeff k f) *
      PowerSeries.X ^ k)) =
      if k = d j then PowerSeries.coeff (d i) (PowerSeries.coeff k f) else 0 := fun k ↦ by
    rw [map_mul, hC, map_pow, hX, mul_comm, X_pow_eq_monomial_single,
      MvPowerSeries.coeff_monomial_mul, one_mul, PowerSeries.coeff_toMvPowerSeries]
    by_cases hle : Finsupp.single j k ≤ d
    · have hkj : k ≤ d j := by simpa using hle j
      have heq : d - Finsupp.single j k = Finsupp.single i (d i) ↔ k = d j :=
        ⟨fun h ↦ by have hj := DFunLike.congr_fun h j; simp [hij.symm] at hj; omega,
         fun h ↦ by subst h; ext s; fin_cases s <;> fin_cases i <;> fin_cases j <;> simp_all⟩
      rw [ite_eq_left hle, show (d - Finsupp.single j k) i = d i from by simp [hij]]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (heq.mp h1) h2
      · exact absurd (heq.mpr h2) h1
      · rfl
    · have hne : k ≠ d j := fun h ↦ hle fun s ↦ by
        subst h; simp only [Finsupp.single_apply]; split_ifs with hs <;> [subst hs; skip] <;> omega
      rw [ite_eq_right hle, ite_eq_right hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  exact ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self (d j)))

omit [Algebra ℚ R] in
private lemma coeff_psEquiv01_eq (f : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (psEquiv01 R f) = PowerSeries.coeff (d 0) (PowerSeries.coeff (d 1) f) :=
  coeff_psEquiv_aux (by decide) (psEquiv01 R).toRingHom psEquiv01_C psEquiv01_X f d

omit [Algebra ℚ R] in
private lemma coeff_psEquiv10_eq (f : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (psEquiv10 R f) = PowerSeries.coeff (d 1) (PowerSeries.coeff (d 0) f) :=
  coeff_psEquiv_aux (by decide) (psEquiv10 R).toRingHom psEquiv10_C psEquiv10_X f d

omit [Algebra ℚ R] in
theorem rename_swap_psEquiv01 (f : PowerSeries (PowerSeries R)) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (psEquiv01 R f) = psEquiv10 R f := by
  ext d
  have hd : d = (d.equivMapDomain (Equiv.swap (0 : Fin 2) 1)).equivMapDomain
      (Equiv.swap (0 : Fin 2) 1) := by ext s; fin_cases s <;> simp
  conv_lhs => rw [hd]
  rw [MvPowerSeries.coeff_equivMapDomain_rename, coeff_psEquiv01_eq, coeff_psEquiv10_eq]; simp

omit [Algebra ℚ R] in
theorem psEquiv01_psAntidiff (J : R →+ R) (f : PowerSeries (PowerSeries R)) :
    psEquiv01 R (psAntidiff (psAntidiff J) f) = mvAntidiff J (psEquiv01 R f) := by
  ext d; simp [coeff_psEquiv01_eq]

omit [Algebra ℚ R] in
theorem psEquiv10_psAntidiff (J : R →+ R) (f : PowerSeries (PowerSeries R)) :
    psEquiv10 R (psAntidiff (psAntidiff J) f) = mvAntidiff J (psEquiv10 R f) := by
  ext d; simp [coeff_psEquiv10_eq]

omit [Algebra ℚ R] in
theorem toMvPowerSeries_psAntidiff {σ : Type*} (J : R →+ R) (i : σ) (f : PowerSeries R) :
    (psAntidiff J f).toMvPowerSeries i = mvAntidiff J (f.toMvPowerSeries i) := by
  classical
  ext d; rw [PowerSeries.coeff_toMvPowerSeries, coeff_mvAntidiff, PowerSeries.coeff_toMvPowerSeries]
  split_ifs <;> simp

omit [Algebra ℚ R] in
private lemma algHom_subst_eq_subst {σ : Type*}
    (ψ : PowerSeries (PowerSeries R) →ₐ[R] MvPowerSeries σ R) (i : σ)
    (hX : ψ PowerSeries.X = MvPowerSeries.X i) (h : PowerSeries R)
    {f : PowerSeries (PowerSeries R)} (hf : PowerSeries.constantCoeff f = 0) :
    ψ (PowerSeries.subst f (PowerSeries.map PowerSeries.C h)) = PowerSeries.subst (ψ f) h := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hf
  have hfX : PowerSeries.constantCoeff (PowerSeries.X * g) = 0 := by simp
  have hfg : MvPowerSeries.constantCoeff (ψ (PowerSeries.X * g)) = 0 := by
    rw [map_mul, hX, ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.X,
      MvPowerSeries.coeff_monomial_mul]
    simp [show ¬ Finsupp.single i 1 ≤ 0 from fun h ↦ by simpa using h i]
  have hsub1 := PowerSeries.HasSubst.of_constantCoeff_zero' hfX
  have hsub2 := PowerSeries.HasSubst.of_constantCoeff_zero hfg
  ext d; set N := d i + 1
  have hdecomp' : h =
      (∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff k h) * PowerSeries.X ^ k) +
        PowerSeries.X ^ N * PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) h := by
    rw [← coe_trunc_eq_sum, add_comm]; exact PowerSeries.eq_X_pow_mul_shift_add_trunc N h
  have hdecompC : PowerSeries.map PowerSeries.C h =
      (∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.C (PowerSeries.coeff k h)) *
        PowerSeries.X ^ k) +
        PowerSeries.X ^ N * PowerSeries.map PowerSeries.C
          (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) h) := by
    conv_lhs => rw [hdecomp', map_add, map_mul, map_pow, PowerSeries.map_X]
    simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
  have hpow : (ψ (PowerSeries.X * g)) ^ N = MvPowerSeries.X i ^ N * (ψ g) ^ N := by
    rw [map_mul, hX, mul_pow]
  rw [hdecompC, PowerSeries.subst_add hsub1, PowerSeries.subst_mul hsub1,
    PowerSeries.subst_pow hsub1, PowerSeries.subst_X hsub1, map_add, map_mul, map_pow, hpow,
    mul_assoc, map_add, coeff_X_pow_mul_lt i N _ (Nat.lt_succ_self (d i)), add_zero]
  conv_rhs =>
    rw [hdecomp', PowerSeries.subst_add hsub2, PowerSeries.subst_mul hsub2,
      PowerSeries.subst_pow hsub2, PowerSeries.subst_X hsub2, map_add, hpow, mul_assoc,
      coeff_X_pow_mul_lt i N _ (Nat.lt_succ_self (d i)), add_zero]
  congr 1
  rw [← PowerSeries.coe_substAlgHom hsub1, ← PowerSeries.coe_substAlgHom hsub2, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ψ (PowerSeries.substAlgHom hsub1
      (PowerSeries.C (PowerSeries.C (PowerSeries.coeff k h)) * PowerSeries.X ^ k)) =
      MvPowerSeries.C (PowerSeries.coeff k h) * (ψ (PowerSeries.X * g)) ^ k := by
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_mul hsub1, PowerSeries.subst_C,
      PowerSeries.subst_pow hsub1, PowerSeries.subst_X hsub1, map_mul, map_pow]
    congr 1
    simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes (PowerSeries.coeff k h)
  have h2 : PowerSeries.substAlgHom hsub2
      (PowerSeries.C (PowerSeries.coeff k h) * PowerSeries.X ^ k) =
      MvPowerSeries.C (PowerSeries.coeff k h) * (ψ (PowerSeries.X * g)) ^ k := by
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_mul hsub2, PowerSeries.subst_C,
      PowerSeries.subst_pow hsub2, PowerSeries.subst_X hsub2]
  rw [h1, h2]

theorem psEquiv01_formalExp {f : PowerSeries (PowerSeries R)}
    (hf : PowerSeries.constantCoeff f = 0) :
    psEquiv01 R (formalExp1 f) = MvPowerSeries.formalExp (psEquiv01 R f) := by
  rw [formalExp1_def, MvPowerSeries.formalExp_def, MvPowerSeries.formalExp_def]
  conv_lhs => rw [← PowerSeries.map_exp (PowerSeries.C : R →+* PowerSeries R)]
  exact algHom_subst_eq_subst (psEquiv01 R).toAlgHom 1 psEquiv01_X (PowerSeries.exp R) hf

theorem psEquiv10_formalExp {f : PowerSeries (PowerSeries R)}
    (hf : PowerSeries.constantCoeff f = 0) :
    psEquiv10 R (formalExp1 f) = MvPowerSeries.formalExp (psEquiv10 R f) := by
  rw [formalExp1_def, MvPowerSeries.formalExp_def, MvPowerSeries.formalExp_def]
  conv_lhs => rw [← PowerSeries.map_exp (PowerSeries.C : R →+* PowerSeries R)]
  exact algHom_subst_eq_subst (psEquiv10 R).toAlgHom 0 psEquiv10_X (PowerSeries.exp R) hf

theorem psEquiv01_formalLog {u : PowerSeries (PowerSeries R)}
    (hu : PowerSeries.constantCoeff u = 1) :
    psEquiv01 R (formalLog1 u) = MvPowerSeries.formalLog (psEquiv01 R u) := by
  have hu0 : PowerSeries.constantCoeff (u - 1) = 0 := by simp [hu]
  rw [formalLog1_def, MvPowerSeries.formalLog_def, MvPowerSeries.formalLog_def]
  conv_lhs => rw [← PowerSeries.map_log (PowerSeries.C : R →+* PowerSeries R)]
  change (psEquiv01 R).toAlgHom (PowerSeries.subst (u - 1)
    (PowerSeries.map PowerSeries.C (PowerSeries.log R))) =
    PowerSeries.subst ((psEquiv01 R).toAlgHom u - 1) (PowerSeries.log R)
  rw [algHom_subst_eq_subst (psEquiv01 R).toAlgHom 1 psEquiv01_X (PowerSeries.log R) hu0,
    map_sub, map_one]

theorem psEquiv10_formalLog {u : PowerSeries (PowerSeries R)}
    (hu : PowerSeries.constantCoeff u = 1) :
    psEquiv10 R (formalLog1 u) = MvPowerSeries.formalLog (psEquiv10 R u) := by
  have hu0 : PowerSeries.constantCoeff (u - 1) = 0 := by simp [hu]
  rw [formalLog1_def, MvPowerSeries.formalLog_def, MvPowerSeries.formalLog_def]
  conv_lhs => rw [← PowerSeries.map_log (PowerSeries.C : R →+* PowerSeries R)]
  change (psEquiv10 R).toAlgHom (PowerSeries.subst (u - 1)
    (PowerSeries.map PowerSeries.C (PowerSeries.log R))) =
    PowerSeries.subst ((psEquiv10 R).toAlgHom u - 1) (PowerSeries.log R)
  rw [algHom_subst_eq_subst (psEquiv10 R).toAlgHom 0 psEquiv10_X (PowerSeries.log R) hu0,
    map_sub, map_one]

end UnivariateExpLog

section SingleStepTauLift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Single-step positive Miwa Bäcklund tau lift `τ₁ ∈ PowerSeries R` over `(R, Λ, J)`. -/
def miwaPosTau (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  let a₀ := σ₀ * Ring.inverse τ₀; let b₀ := ρ₀ * Ring.inverse τ₀; let q₀ := 1 - a₀ * b₀
  PowerSeries.C τ₀ *
    formalExp1 (psAntidiff J (formalLog1 (miwaPosQ Λ a₀ b₀ * PowerSeries.C (Ring.inverse q₀))))

theorem miwaPosTau_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaPosTau Λ J τ₀ σ₀ ρ₀ =
      PowerSeries.C τ₀ * formalExp1 (psAntidiff J (formalLog1
        (miwaPosQ Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) *
          PowerSeries.C (Ring.inverse
            (1 - (σ₀ * Ring.inverse τ₀) * (ρ₀ * Ring.inverse τ₀)))))) := (rfl)

/-- Single-step positive Miwa Bäcklund `σ`-lift `σ₁ := miwaPosA Λ a₀ b₀ * τ₁`. -/
def miwaPosSigma (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  miwaPosA Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) * miwaPosTau Λ J τ₀ σ₀ ρ₀

theorem miwaPosSigma_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaPosSigma Λ J τ₀ σ₀ ρ₀ =
      miwaPosA Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) * miwaPosTau Λ J τ₀ σ₀ ρ₀ := (rfl)

/-- Single-step positive Miwa Bäcklund `ρ`-lift `ρ₁ := miwaPosB Λ a₀ b₀ * τ₁`. -/
def miwaPosRho (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  miwaPosB Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) * miwaPosTau Λ J τ₀ σ₀ ρ₀

theorem miwaPosRho_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaPosRho Λ J τ₀ σ₀ ρ₀ =
      miwaPosB Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) * miwaPosTau Λ J τ₀ σ₀ ρ₀ := (rfl)

/-- Single-step negative Miwa Bäcklund tau lift `τ̃₁ ∈ PowerSeries R` over `(R, Λ, J)`. -/
def miwaNegTau (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  miwaPosTau Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀

theorem miwaNegTau_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaNegTau Λ J τ₀ σ₀ ρ₀ = miwaPosTau Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀ := (rfl)

/-- Single-step negative Miwa Bäcklund `σ`-lift `σ̃₁ := miwaNegA Λ a₀ b₀ * τ̃₁`. -/
def miwaNegSigma (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  miwaPosSigma Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀

theorem miwaNegSigma_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaNegSigma Λ J τ₀ σ₀ ρ₀ = miwaPosSigma Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀ := (rfl)

/-- Single-step negative Miwa Bäcklund `ρ`-lift `ρ̃₁ := miwaNegB Λ a₀ b₀ * τ̃₁`. -/
def miwaNegRho (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) : PowerSeries R :=
  miwaPosRho Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀

theorem miwaNegRho_def (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    miwaNegRho Λ J τ₀ σ₀ ρ₀ = miwaPosRho Λ.symm (antidiffNeg Λ J) τ₀ σ₀ ρ₀ := (rfl)

private lemma map_ringInverse {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {x : A} (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have h1 : φ x * φ (Ring.inverse x) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
  calc φ (Ring.inverse x) = Ring.inverse (φ x) * (φ x * φ (Ring.inverse x)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (hx.map φ), one_mul]
    _ = Ring.inverse (φ x) := by rw [h1, mul_one]

omit [Algebra ℚ R] in
private lemma isUnit_one_sub_ratio {Λ : R ≃+* R} {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    IsUnit (1 - (σ₀ * Ring.inverse τ₀) * (ρ₀ * Ring.inverse τ₀)) := by
  have hm : τ₀ * Ring.inverse τ₀ = 1 := Ring.mul_inverse_cancel τ₀ hτ
  have h1 : τ₀ ^ 2 * (1 - (σ₀ * Ring.inverse τ₀) * (ρ₀ * Ring.inverse τ₀)) =
      Λ τ₀ * Λ.symm τ₀ := by
    calc τ₀ ^ 2 * (1 - σ₀ * Ring.inverse τ₀ * (ρ₀ * Ring.inverse τ₀))
        = τ₀ ^ 2 - σ₀ * ρ₀ * (τ₀ * Ring.inverse τ₀) ^ 2 := by ring
      _ = Λ τ₀ * Λ.symm τ₀ := by rw [hm, one_pow, mul_one, hrel]
  have h2 := congrArg (· * Ring.inverse τ₀ ^ 2) h1
  have hinv2 : τ₀ ^ 2 * Ring.inverse τ₀ ^ 2 = 1 := by rw [← mul_pow, hm, one_pow]
  have heq : 1 - (σ₀ * Ring.inverse τ₀) * (ρ₀ * Ring.inverse τ₀) =
      Λ τ₀ * Λ.symm τ₀ * Ring.inverse τ₀ ^ 2 := by
    linear_combination -((1 - σ₀ * Ring.inverse τ₀ * (ρ₀ * Ring.inverse τ₀)) * hinv2) + h2
  rw [heq]
  exact ((hτ.map (Λ : R →+* R)).mul (hτ.map (Λ.symm : R →+* R))).mul (hτ.ringInverse.pow 2)

omit [Algebra ℚ R] in
private lemma log_factor_constantCoeff {Λ : R ≃+* R} {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff
      (miwaPosQ Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) *
        PowerSeries.C (Ring.inverse (1 - (σ₀ * Ring.inverse τ₀) * (ρ₀ * Ring.inverse τ₀)))) =
      1 := by
  simp only [map_mul, constantCoeff_miwaPosQ, PowerSeries.constantCoeff_C]
  exact Ring.mul_inverse_cancel _ (isUnit_one_sub_ratio hτ hrel)

@[simp] theorem constantCoeff_miwaPosTau (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaPosTau Λ J τ₀ σ₀ ρ₀) = τ₀ := by
  rw [miwaPosTau_def, map_mul, PowerSeries.constantCoeff_C, constantCoeff_formalExp1, mul_one]
  rw [constantCoeff_psAntidiff, constantCoeff_formalLog1 (log_factor_constantCoeff hτ hrel),
    map_zero]

@[simp] theorem constantCoeff_miwaPosSigma (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaPosSigma Λ J τ₀ σ₀ ρ₀) = σ₀ := by
  rw [miwaPosSigma_def, map_mul, constantCoeff_miwaPosA, constantCoeff_miwaPosTau Λ J hτ hrel,
    mul_assoc, Ring.inverse_mul_cancel τ₀ hτ, mul_one]

@[simp] theorem constantCoeff_miwaPosRho (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaPosRho Λ J τ₀ σ₀ ρ₀) = ρ₀ := by
  rw [miwaPosRho_def, map_mul, constantCoeff_miwaPosB, constantCoeff_miwaPosTau Λ J hτ hrel,
    mul_assoc, Ring.inverse_mul_cancel τ₀ hτ, mul_one]

@[simp] theorem constantCoeff_miwaNegTau (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaNegTau Λ J τ₀ σ₀ ρ₀) = τ₀ :=
  constantCoeff_miwaPosTau Λ.symm (antidiffNeg Λ J) hτ (by rw [mul_comm]; exact hrel)

@[simp] theorem constantCoeff_miwaNegSigma (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaNegSigma Λ J τ₀ σ₀ ρ₀) = σ₀ :=
  constantCoeff_miwaPosSigma Λ.symm (antidiffNeg Λ J) hτ (by rw [mul_comm]; exact hrel)

@[simp] theorem constantCoeff_miwaNegRho (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.constantCoeff (miwaNegRho Λ J τ₀ σ₀ ρ₀) = ρ₀ :=
  constantCoeff_miwaPosRho Λ.symm (antidiffNeg Λ J) hτ (by rw [mul_comm]; exact hrel)

theorem isUnit_miwaPosTau (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    IsUnit (miwaPosTau Λ J τ₀ σ₀ ρ₀) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_miwaPosTau Λ J hτ hrel]; exact hτ

theorem isUnit_miwaNegTau (Λ : R ≃+* R) (J : R →+ R) {τ₀ σ₀ ρ₀ : R}
    (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    IsUnit (miwaNegTau Λ J τ₀ σ₀ ρ₀) :=
  isUnit_miwaPosTau Λ.symm (antidiffNeg Λ J) hτ (by rw [mul_comm]; exact hrel)

/-- Naturality of `miwaPosTau` under difference-antidifference ring homomorphisms. -/
theorem map_miwaPosTau {S : Type*} [CommRing S] [Algebra ℚ S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    {J : R →+ R} {J' : S →+ S} (φ : R →+* S) (hΛ : ∀ x, φ (Λ x) = Λ' (φ x))
    (hJ : ∀ x, φ (J x) = J' (φ x)) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.map φ (miwaPosTau Λ J τ₀ σ₀ ρ₀) = miwaPosTau Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) := by
  have hQ : PowerSeries.map φ (miwaPosQ Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀)) =
      miwaPosQ Λ' (φ σ₀ * Ring.inverse (φ τ₀)) (φ ρ₀ * Ring.inverse (φ τ₀)) := by
    rw [map_miwaPosQ φ hΛ, map_mul, map_mul, map_ringInverse φ hτ]
  have harg : PowerSeries.map φ (miwaPosQ Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) *
      PowerSeries.C (Ring.inverse (1 - σ₀ * Ring.inverse τ₀ * (ρ₀ * Ring.inverse τ₀)))) =
      miwaPosQ Λ' (φ σ₀ * Ring.inverse (φ τ₀)) (φ ρ₀ * Ring.inverse (φ τ₀)) *
        PowerSeries.C (Ring.inverse
          (1 - φ σ₀ * Ring.inverse (φ τ₀) * (φ ρ₀ * Ring.inverse (φ τ₀)))) := by
    rw [map_mul, hQ, PowerSeries.map_C, map_ringInverse φ (isUnit_one_sub_ratio hτ hrel)]
    simp [map_ringInverse φ hτ]
  set qarg := miwaPosQ Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) *
    PowerSeries.C (Ring.inverse (1 - σ₀ * Ring.inverse τ₀ * (ρ₀ * Ring.inverse τ₀)))
  have hL : PowerSeries.constantCoeff (formalLog1 qarg) = 0 :=
    constantCoeff_formalLog1 (log_factor_constantCoeff hτ hrel)
  have hJL : PowerSeries.constantCoeff (psAntidiff J (formalLog1 qarg)) = 0 := by
    rw [constantCoeff_psAntidiff, hL, map_zero]
  have hps : ∀ g : PowerSeries R,
      PowerSeries.map φ (psAntidiff J g) = psAntidiff J' (PowerSeries.map φ g) := fun g ↦ by
    ext n; simp [hJ]
  rw [miwaPosTau_def, miwaPosTau_def, map_mul, PowerSeries.map_C, map_formalExp1 φ hJL, hps,
    map_formalLog1 φ (log_factor_constantCoeff hτ hrel), harg]

theorem map_miwaPosSigma {S : Type*} [CommRing S] [Algebra ℚ S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    {J : R →+ R} {J' : S →+ S} (φ : R →+* S) (hΛ : ∀ x, φ (Λ x) = Λ' (φ x))
    (hJ : ∀ x, φ (J x) = J' (φ x)) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.map φ (miwaPosSigma Λ J τ₀ σ₀ ρ₀) =
      miwaPosSigma Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) := by
  rw [miwaPosSigma_def, miwaPosSigma_def, map_mul, map_miwaPosA φ hΛ,
    map_miwaPosTau φ hΛ hJ hτ hrel, map_mul, map_mul, map_ringInverse φ hτ]

theorem map_miwaPosRho {S : Type*} [CommRing S] [Algebra ℚ S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    {J : R →+ R} {J' : S →+ S} (φ : R →+* S) (hΛ : ∀ x, φ (Λ x) = Λ' (φ x))
    (hJ : ∀ x, φ (J x) = J' (φ x)) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.map φ (miwaPosRho Λ J τ₀ σ₀ ρ₀) = miwaPosRho Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) := by
  rw [miwaPosRho_def, miwaPosRho_def, map_mul, map_miwaPosB φ hΛ,
    map_miwaPosTau φ hΛ hJ hτ hrel, map_mul, map_mul, map_ringInverse φ hτ]

theorem map_miwaNeg {S : Type*} [CommRing S] [Algebra ℚ S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    {J : R →+ R} {J' : S →+ S} (φ : R →+* S) (hΛ : ∀ x, φ (Λ x) = Λ' (φ x))
    (hJ : ∀ x, φ (J x) = J' (φ x)) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.map φ (miwaNegTau Λ J τ₀ σ₀ ρ₀) = miwaNegTau Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) ∧
    PowerSeries.map φ (miwaNegSigma Λ J τ₀ σ₀ ρ₀) = miwaNegSigma Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) ∧
    PowerSeries.map φ (miwaNegRho Λ J τ₀ σ₀ ρ₀) = miwaNegRho Λ' J' (φ τ₀) (φ σ₀) (φ ρ₀) := by
  have hΛs : ∀ x, φ (Λ.symm x) = Λ'.symm (φ x) := fun x ↦ by
    apply Λ'.injective; rw [← hΛ, Λ.apply_symm_apply, Λ'.apply_symm_apply]
  have hJn : ∀ x, φ (antidiffNeg Λ J x) = antidiffNeg Λ' J' (φ x) := fun x ↦ by simp [hJ, hΛ]
  have hrel' : Λ.symm τ₀ * Λ.symm.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀ := by rw [mul_comm]; exact hrel
  exact ⟨map_miwaPosTau φ hΛs hJn hτ hrel', map_miwaPosSigma φ hΛs hJn hτ hrel',
    map_miwaPosRho φ hΛs hJn hτ hrel'⟩

/-- Single-step positive Miwa Bäcklund tau lift satisfies `(Ha)`, `(Hb)`, `(Hc)` and preserves
the bilinear invariant `psShift Λ τ₁ * psShift Λ.symm τ₁ = τ₁ ^ 2 - σ₁ * ρ₁`. -/
theorem miwaPosTau_hirota {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁ := miwaPosTau Λ J τ₀ σ₀ ρ₀
    let σ₁ := miwaPosSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁ := miwaPosRho Λ J τ₀ σ₀ ρ₀
    (PowerSeries.C τ₀ * τ₁ - PowerSeries.C ρ₀ * σ₁ =
      PowerSeries.C (Λ.symm τ₀) * psShift Λ τ₁) ∧
    (PowerSeries.C τ₀ * σ₁ - PowerSeries.C σ₀ * τ₁ =
      PowerSeries.X * PowerSeries.C (Λ.symm τ₀) * psShift Λ σ₁) ∧
    (PowerSeries.C ρ₀ * τ₁ - PowerSeries.C τ₀ * ρ₁ =
      PowerSeries.X * PowerSeries.C (Λ.symm ρ₀) * psShift Λ τ₁) ∧
    (psShift Λ τ₁ * psShift Λ.symm τ₁ = τ₁ ^ 2 - σ₁ * ρ₁) := by
  intro τ₁ σ₁ ρ₁
  set a₀ := σ₀ * Ring.inverse τ₀; set b₀ := ρ₀ * Ring.inverse τ₀; set q₀ := 1 - a₀ * b₀
  set q₁ := miwaPosQ Λ a₀ b₀; set a₁ := miwaPosA Λ a₀ b₀; set b₁ := miwaPosB Λ a₀ b₀
  set L₁ := formalLog1 (q₁ * PowerSeries.C (Ring.inverse q₀))
  set u₁ := formalExp1 (psAntidiff J L₁)
  have hτinv : τ₀ * Ring.inverse τ₀ = 1 := Ring.mul_inverse_cancel τ₀ hτ
  have hq₀u : IsUnit q₀ := isUnit_one_sub_ratio hτ hrel
  have ha₀ : a₀ * τ₀ = σ₀ := by
    dsimp only [a₀]; rw [mul_assoc, Ring.inverse_mul_cancel τ₀ hτ, mul_one]
  have hb₀ : b₀ * τ₀ = ρ₀ := by
    dsimp only [b₀]; rw [mul_assoc, Ring.inverse_mul_cancel τ₀ hτ, mul_one]
  have hτq₀ : τ₀ ^ 2 * q₀ = Λ τ₀ * Λ.symm τ₀ := by
    calc τ₀ ^ 2 * (1 - σ₀ * Ring.inverse τ₀ * (ρ₀ * Ring.inverse τ₀))
        = τ₀ ^ 2 - σ₀ * ρ₀ * (τ₀ * Ring.inverse τ₀) ^ 2 := by ring
      _ = Λ τ₀ * Λ.symm τ₀ := by rw [hτinv, one_pow, mul_one, hrel]
  have hqL := log_factor_constantCoeff (Λ := Λ) hτ hrel
  have hL₀ : PowerSeries.constantCoeff L₁ = 0 := constantCoeff_formalLog1 hqL
  have hJL₀ : PowerSeries.constantCoeff (psAntidiff J L₁) = 0 := by simp [hL₀]
  have hpsJ : psShift Λ (psAntidiff J L₁) = psAntidiff J L₁ + L₁ := by
    linear_combination isDifferenceAntidiff_psAntidiff hJ L₁
  have hu₁_shift : psShift Λ u₁ = u₁ * (q₁ * PowerSeries.C (Ring.inverse q₀)) := by
    dsimp only [u₁]
    rw [psShift_apply, map_formalExp1 (Λ : R →+* R) hJL₀, ← psShift_apply, hpsJ,
      formalExp1_add hJL₀ hL₀, formalExp1_formalLog1 hqL]
  have hqu₁ : u₁ * q₁ = PowerSeries.C q₀ * psShift Λ u₁ := by
    have hq₀C : PowerSeries.C (Ring.inverse q₀) * PowerSeries.C q₀ = (1 : PowerSeries R) := by
      rw [← map_mul, Ring.inverse_mul_cancel q₀ hq₀u, map_one]
    calc u₁ * q₁ = u₁ * q₁ * (PowerSeries.C (Ring.inverse q₀) * PowerSeries.C q₀) := by
          rw [hq₀C, mul_one]
      _ = (u₁ * (q₁ * PowerSeries.C (Ring.inverse q₀))) * PowerSeries.C q₀ := by ring
      _ = PowerSeries.C q₀ * psShift Λ u₁ := by rw [← hu₁_shift, mul_comm]
  have hτ₁ : τ₁ = PowerSeries.C τ₀ * u₁ := (rfl)
  have hσ₁ : σ₁ = a₁ * τ₁ := (rfl)
  have hρ₁ : ρ₁ = b₁ * τ₁ := (rfl)
  have hτ₁_shift : psShift Λ τ₁ = PowerSeries.C (Λ τ₀) * psShift Λ u₁ := by
    rw [hτ₁, psShift_apply, map_mul, PowerSeries.map_C]; rfl
  have hCτ₁ : PowerSeries.C τ₀ * (q₁ * τ₁) = PowerSeries.C (Λ.symm τ₀) * psShift Λ τ₁ := by
    conv_lhs => rw [hτ₁]
    conv_rhs => rw [hτ₁_shift]
    calc PowerSeries.C τ₀ * (q₁ * (PowerSeries.C τ₀ * u₁))
        = PowerSeries.C (τ₀ ^ 2) * (u₁ * q₁) := by rw [map_pow]; ring
      _ = PowerSeries.C (τ₀ ^ 2 * q₀) * psShift Λ u₁ := by rw [hqu₁, ← mul_assoc, ← map_mul]
      _ = PowerSeries.C (Λ.symm τ₀) * (PowerSeries.C (Λ τ₀) * psShift Λ u₁) := by
          rw [hτq₀, map_mul]; ring
  have hCσ₀ : PowerSeries.C σ₀ = PowerSeries.C a₀ * PowerSeries.C τ₀ := by rw [← map_mul, ha₀]
  have hCρ₀ : PowerSeries.C ρ₀ = PowerSeries.C b₀ * PowerSeries.C τ₀ := by rw [← map_mul, hb₀]
  have hHa : PowerSeries.C τ₀ * τ₁ - PowerSeries.C ρ₀ * σ₁ =
      PowerSeries.C (Λ.symm τ₀) * psShift Λ τ₁ := by
    rw [hσ₁, hCρ₀]; have hq₁ : q₁ = 1 - PowerSeries.C b₀ * a₁ := miwaPosQ_def Λ a₀ b₀
    linear_combination hCτ₁ - PowerSeries.C τ₀ * τ₁ * hq₁
  have hHb : PowerSeries.C τ₀ * σ₁ - PowerSeries.C σ₀ * τ₁ =
      PowerSeries.X * PowerSeries.C (Λ.symm τ₀) * psShift Λ σ₁ := by
    have ha₁eq : a₁ - PowerSeries.C a₀ = PowerSeries.X * q₁ * psShift Λ a₁ := by
      rw [psShift_apply]; linear_combination miwaPosA_eq Λ a₀ b₀
    have hpsσ : psShift Λ σ₁ = psShift Λ a₁ * psShift Λ τ₁ := by rw [hσ₁, map_mul]
    rw [hpsσ, hσ₁, hCσ₀]
    calc PowerSeries.C τ₀ * (a₁ * τ₁) - PowerSeries.C a₀ * PowerSeries.C τ₀ * τ₁
        = PowerSeries.C τ₀ * (a₁ - PowerSeries.C a₀) * τ₁ := by ring
      _ = PowerSeries.X * (PowerSeries.C τ₀ * (q₁ * τ₁)) * psShift Λ a₁ := by rw [ha₁eq]; ring
      _ = PowerSeries.X * PowerSeries.C (Λ.symm τ₀) * (psShift Λ a₁ * psShift Λ τ₁) := by
          rw [hCτ₁]; ring
  have hHc : PowerSeries.C ρ₀ * τ₁ - PowerSeries.C τ₀ * ρ₁ =
      PowerSeries.X * PowerSeries.C (Λ.symm ρ₀) * psShift Λ τ₁ := by
    have hb₁eq : PowerSeries.C b₀ - b₁ = PowerSeries.X * PowerSeries.C (Λ.symm b₀) * q₁ := by
      linear_combination -(miwaPosB_def Λ a₀ b₀)
    have hCLρ : PowerSeries.C (Λ.symm b₀) * PowerSeries.C (Λ.symm τ₀) =
        PowerSeries.C (Λ.symm ρ₀) := by rw [← map_mul, ← map_mul, hb₀]
    rw [hρ₁, hCρ₀]
    calc PowerSeries.C b₀ * PowerSeries.C τ₀ * τ₁ - PowerSeries.C τ₀ * (b₁ * τ₁)
        = PowerSeries.C τ₀ * (PowerSeries.C b₀ - b₁) * τ₁ := by ring
      _ = PowerSeries.X * PowerSeries.C (Λ.symm b₀) * (PowerSeries.C τ₀ * (q₁ * τ₁)) := by
          rw [hb₁eq]; ring
      _ = PowerSeries.X * (PowerSeries.C (Λ.symm b₀) * PowerSeries.C (Λ.symm τ₀)) *
          psShift Λ τ₁ := by rw [hCτ₁]; ring
      _ = PowerSeries.X * PowerSeries.C (Λ.symm ρ₀) * psShift Λ τ₁ := by rw [hCLρ]
  have hshift : psShift Λ τ₁ * psShift Λ.symm τ₁ = τ₁ ^ 2 - σ₁ * ρ₁ := by
    have hqu₁_symm := congrArg (psShift Λ.symm) hqu₁
    simp only [map_mul, psShift_apply, PowerSeries.map_C, RingEquiv.coe_toRingHom] at hqu₁_symm
    have hls : PowerSeries.map (Λ.symm : R →+* R) (PowerSeries.map (Λ : R →+* R) u₁) = u₁ := by
      ext n; simp
    rw [hls] at hqu₁_symm
    have htel := miwaPosQ_mul_C_symm_one_sub Λ a₀ b₀
    have hq₁_unit : IsUnit (PowerSeries.map (Λ.symm : R →+* R) q₁) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_miwaPosQ]
      exact hq₀u.map (Λ.symm : R →+* R)
    have hprod_u : PowerSeries.C q₀ * (psShift Λ u₁ * psShift Λ.symm u₁) *
        PowerSeries.map (Λ.symm : R →+* R) q₁ =
        u₁ ^ 2 * (1 - a₁ * b₁) * PowerSeries.map (Λ.symm : R →+* R) q₁ := by
      calc PowerSeries.C q₀ * (psShift Λ u₁ * psShift Λ.symm u₁) *
            PowerSeries.map (Λ.symm : R →+* R) q₁
          = (PowerSeries.C q₀ * psShift Λ u₁) *
              (PowerSeries.map (Λ.symm : R →+* R) u₁ *
                PowerSeries.map (Λ.symm : R →+* R) q₁) := by rw [psShift_apply Λ.symm]; ring
        _ = (u₁ * q₁) * (PowerSeries.C (Λ.symm q₀) * u₁) := by rw [← hqu₁, ← hqu₁_symm]
        _ = u₁ ^ 2 * (q₁ * PowerSeries.C (Λ.symm q₀)) := by ring
        _ = u₁ ^ 2 * (1 - a₁ * b₁) * PowerSeries.map (Λ.symm : R →+* R) q₁ := by rw [htel]; ring
    have hprod_τ := congrArg (PowerSeries.C (τ₀ ^ 2) * ·) (hq₁_unit.mul_right_cancel hprod_u)
    have hτr : psShift Λ.symm τ₁ = PowerSeries.C (Λ.symm τ₀) * psShift Λ.symm u₁ := by
      rw [hτ₁, psShift_apply, map_mul, PowerSeries.map_C]; rfl
    rw [hτ₁_shift, hτr, hσ₁, hρ₁, hτ₁]
    calc (PowerSeries.C (Λ τ₀) * psShift Λ u₁) * (PowerSeries.C (Λ.symm τ₀) * psShift Λ.symm u₁)
        = PowerSeries.C (Λ τ₀ * Λ.symm τ₀) * (psShift Λ u₁ * psShift Λ.symm u₁) := by
            rw [map_mul]; ring
      _ = PowerSeries.C (τ₀ ^ 2) * (PowerSeries.C q₀ * (psShift Λ u₁ * psShift Λ.symm u₁)) := by
            rw [← hτq₀, map_mul, mul_assoc]
      _ = PowerSeries.C (τ₀ ^ 2) * (u₁ ^ 2 * (1 - a₁ * b₁)) := hprod_τ
      _ = (PowerSeries.C τ₀ * u₁) ^ 2 - a₁ * (PowerSeries.C τ₀ * u₁) *
            (b₁ * (PowerSeries.C τ₀ * u₁)) := by rw [map_pow]; ring
  exact ⟨hHa, hHb, hHc, hshift⟩

theorem miwaNegTau_hirota {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁' := miwaNegTau Λ J τ₀ σ₀ ρ₀
    let σ₁' := miwaNegSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁' := miwaNegRho Λ J τ₀ σ₀ ρ₀
    (PowerSeries.C τ₀ * τ₁' - PowerSeries.C ρ₀ * σ₁' =
      PowerSeries.C (Λ τ₀) * psShift Λ.symm τ₁') ∧
    (PowerSeries.C τ₀ * σ₁' - PowerSeries.C σ₀ * τ₁' =
      PowerSeries.X * PowerSeries.C (Λ τ₀) * psShift Λ.symm σ₁') ∧
    (PowerSeries.C ρ₀ * τ₁' - PowerSeries.C τ₀ * ρ₁' =
      PowerSeries.X * PowerSeries.C (Λ ρ₀) * psShift Λ.symm τ₁') ∧
    (psShift Λ τ₁' * psShift Λ.symm τ₁' = τ₁' ^ 2 - σ₁' * ρ₁') := by
  have hrel' : Λ.symm τ₀ * Λ.symm.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀ := by
    rw [RingEquiv.symm_symm, mul_comm]; exact hrel
  have h := miwaPosTau_hirota hJ.neg_symm hτ hrel'
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [mul_comm]; exact h.2.2.2

private lemma ratio_mul_inv {S : Type*} [CommRing S] (x y : S) (hy : IsUnit y) :
    (x * y) * Ring.inverse y = x := by rw [mul_assoc, Ring.mul_inverse_cancel y hy, mul_one]

omit [Algebra ℚ R] in
private lemma constCoeff_psEquiv01_one {u : PowerSeries (PowerSeries R)}
    (hu : PowerSeries.constantCoeff u = 1) : MvPowerSeries.constantCoeff (psEquiv01 R u) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_psEquiv01_eq]
  change PowerSeries.coeff 0 (PowerSeries.coeff 0 u) = 1
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hu,
    PowerSeries.constantCoeff_one]

omit [Algebra ℚ R] in
private lemma constCoeff_psEquiv10_one {u : PowerSeries (PowerSeries R)}
    (hu : PowerSeries.constantCoeff u = 1) : MvPowerSeries.constantCoeff (psEquiv10 R u) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_psEquiv10_eq]
  change PowerSeries.coeff 0 (PowerSeries.coeff 0 u) = 1
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hu,
    PowerSeries.constantCoeff_one]

omit [Algebra ℚ R] in
private lemma constCoeff_psEquiv01_zero {f : PowerSeries (PowerSeries R)}
    (hf : PowerSeries.constantCoeff f = 0) : MvPowerSeries.constantCoeff (psEquiv01 R f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_psEquiv01_eq]
  change PowerSeries.coeff 0 (PowerSeries.coeff 0 f) = 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hf,
    PowerSeries.constantCoeff_zero]

omit [Algebra ℚ R] in
private lemma constCoeff_psEquiv10_zero {f : PowerSeries (PowerSeries R)}
    (hf : PowerSeries.constantCoeff f = 0) : MvPowerSeries.constantCoeff (psEquiv10 R f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_psEquiv10_eq]
  change PowerSeries.coeff 0 (PowerSeries.coeff 0 f) = 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hf,
    PowerSeries.constantCoeff_zero]

omit [Algebra ℚ R] in
private lemma constCoeff_toMv_eq {i : Fin 2} {u : PowerSeries R} :
    MvPowerSeries.constantCoeff (u.toMvPowerSeries i) = PowerSeries.constantCoeff u := by
  rw [PowerSeries.toMvPowerSeries_apply]; exact MvPowerSeries.constantCoeff_rename _ u

omit [Algebra ℚ R] in
private lemma rename_swap_mvAntidiff (J : R →+ R) (g : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (mvAntidiff J g) =
      mvAntidiff J (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) g) := by
  ext d
  have hd : d = (d.equivMapDomain (Equiv.swap (0 : Fin 2) 1)).equivMapDomain
      (Equiv.swap (0 : Fin 2) 1) := by ext s; fin_cases s <;> simp
  conv_lhs => rw [hd]
  conv_rhs => rw [coeff_mvAntidiff, hd]
  rw [MvPowerSeries.coeff_equivMapDomain_rename, coeff_mvAntidiff,
    MvPowerSeries.coeff_equivMapDomain_rename]

private lemma rename_formalExp (e : Fin 2 ≃ Fin 2) {g : MvPowerSeries (Fin 2) R}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.rename e (MvPowerSeries.formalExp g) =
      MvPowerSeries.formalExp (MvPowerSeries.rename e g) := by
  rw [MvPowerSeries.formalExp_def, MvPowerSeries.formalExp_def, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_powerSeriesSubst (MvPowerSeries.HasSubst.X_comp e)
      (PowerSeries.HasSubst.of_constantCoeff_zero hg),
    ← MvPowerSeries.rename_eq_subst]

private lemma miwaPos_tau_cocycle_aux {Λ : R ≃+* R} {J : R →+ R}
    (hJ : IsDifferenceAntidiff Λ J) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁ := miwaPosTau Λ J τ₀ σ₀ ρ₀
    let σ₁ := miwaPosSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁ := miwaPosRho Λ J τ₀ σ₀ ρ₀
    psEquiv01 R (miwaPosTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁) =
      psEquiv10 R (miwaPosTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁) := by
  intro τ₁ σ₁ ρ₁
  set a₀ := σ₀ * Ring.inverse τ₀; set b₀ := ρ₀ * Ring.inverse τ₀; set q₀ := 1 - a₀ * b₀
  set a₁ := miwaPosA Λ a₀ b₀; set b₁ := miwaPosB Λ a₀ b₀; set q₁ := miwaPosQ Λ a₀ b₀
  have hτ₁u : IsUnit τ₁ := isUnit_miwaPosTau Λ J hτ hrel
  have hq₀u : IsUnit q₀ := isUnit_one_sub_ratio hτ hrel
  have ha₁_eq : σ₁ * Ring.inverse τ₁ = a₁ := ratio_mul_inv a₁ τ₁ hτ₁u
  have hb₁_eq : ρ₁ * Ring.inverse τ₁ = b₁ := ratio_mul_inv b₁ τ₁ hτ₁u
  have hrel₁ := (miwaPosTau_hirota hJ hτ hrel).2.2.2
  have hq₁_u : IsUnit (1 - a₁ * b₁) := by
    rw [← ha₁_eq, ← hb₁_eq]; exact isUnit_one_sub_ratio hτ₁u hrel₁
  set L₁ := formalLog1 (q₁ * PowerSeries.C (Ring.inverse q₀))
  set L₁₂ := formalLog1 (miwaPosQ (psShift Λ) a₁ b₁ * PowerSeries.C (Ring.inverse (1 - a₁ * b₁)))
  have hL₁_c := log_factor_constantCoeff (Λ := Λ) hτ hrel
  have hL₁₂_c : PowerSeries.constantCoeff
      (miwaPosQ (psShift Λ) a₁ b₁ * PowerSeries.C (Ring.inverse (1 - a₁ * b₁))) = 1 := by
    have h := log_factor_constantCoeff (Λ := psShift Λ) hτ₁u hrel₁; rwa [ha₁_eq, hb₁_eq] at h
  have hL₁_0 : PowerSeries.constantCoeff L₁ = 0 := constantCoeff_formalLog1 hL₁_c
  have hL₁₂_0 : PowerSeries.constantCoeff L₁₂ = 0 := constantCoeff_formalLog1 hL₁₂_c
  have h01 : psEquiv01 R (miwaPosTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁) =
      MvPowerSeries.C τ₀ * MvPowerSeries.formalExp
        (mvAntidiff J (L₁.toMvPowerSeries 0 + psEquiv01 R L₁₂)) := by
    rw [miwaPosTau_def, ha₁_eq, hb₁_eq]
    change psEquiv01 R (PowerSeries.C τ₁ * formalExp1 (psAntidiff (psAntidiff J) L₁₂)) = _
    rw [map_mul, psEquiv01_C, psEquiv01_formalExp (by simp [hL₁₂_0]), psEquiv01_psAntidiff]
    have hτ₁_to : τ₁.toMvPowerSeries (0 : Fin 2) =
        MvPowerSeries.C τ₀ * MvPowerSeries.formalExp (mvAntidiff J (L₁.toMvPowerSeries 0)) := by
      change (PowerSeries.C τ₀ * formalExp1 (psAntidiff J L₁)).toMvPowerSeries 0 = _
      rw [map_mul, PowerSeries.toMvPowerSeries_C, toMvPowerSeries_formalExp1 0 (by simp [hL₁_0]),
        toMvPowerSeries_psAntidiff]
    rw [hτ₁_to, mul_assoc, ← MvPowerSeries.formalExp_add (by simp [constCoeff_toMv_eq, hL₁_0])
      (by simp [constCoeff_psEquiv01_zero hL₁₂_0]), ← map_add]
  have h10 : psEquiv10 R (miwaPosTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁) =
      MvPowerSeries.C τ₀ * MvPowerSeries.formalExp
        (mvAntidiff J (L₁.toMvPowerSeries 1 + psEquiv10 R L₁₂)) := by
    have hsw := congrArg (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)) h01
    rw [rename_swap_psEquiv01, map_mul, MvPowerSeries.rename_C, rename_formalExp _
      (by simp [constCoeff_toMv_eq, hL₁_0, constCoeff_psEquiv01_zero hL₁₂_0]),
      rename_swap_mvAntidiff, map_add, rename_swap_psEquiv01,
      show MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (L₁.toMvPowerSeries 0) =
        L₁.toMvPowerSeries 1 from by rw [MvPowerSeries.rename_toMvPowerSeries]; rfl] at hsw
    exact hsw
  rw [h01, h10]; congr 3
  set q₁_0 := q₁.toMvPowerSeries (0 : Fin 2); set q₂_1 := q₁.toMvPowerSeries (1 : Fin 2)
  set q₁₂_01 := psEquiv01 R (miwaPosQ (psShift Λ) a₁ b₁)
  set q₂₁_10 := psEquiv10 R (miwaPosQ (psShift Λ) a₁ b₁)
  have hto : ∀ i : Fin 2, MvPowerSeries.constantCoeff
      (q₁.toMvPowerSeries i * MvPowerSeries.C (Ring.inverse q₀)) = 1 := fun i ↦ by
    rw [map_mul, constCoeff_toMv_eq, constantCoeff_miwaPosQ, MvPowerSeries.constantCoeff_C]
    exact Ring.mul_inverse_cancel q₀ hq₀u
  have h01c : MvPowerSeries.constantCoeff
      (q₁₂_01 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries 0) = 1 := by
    rw [← psEquiv01_C, ← map_mul]; exact constCoeff_psEquiv01_one hL₁₂_c
  have h10c : MvPowerSeries.constantCoeff
      (q₂₁_10 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries 1) = 1 := by
    rw [← psEquiv10_C, ← map_mul]; exact constCoeff_psEquiv10_one hL₁₂_c
  have hL₁_to : ∀ i : Fin 2, L₁.toMvPowerSeries i =
      MvPowerSeries.formalLog (q₁.toMvPowerSeries i * MvPowerSeries.C (Ring.inverse q₀)) :=
    fun i ↦ by rw [toMvPowerSeries_formalLog1 i hL₁_c, map_mul, PowerSeries.toMvPowerSeries_C]
  rw [hL₁_to 0, hL₁_to 1, psEquiv01_formalLog hL₁₂_c, map_mul, psEquiv01_C,
    psEquiv10_formalLog hL₁₂_c, map_mul, psEquiv10_C,
    ← MvPowerSeries.formalLog_mul (hto 0) h01c, ← MvPowerSeries.formalLog_mul (hto 1) h10c]
  congr 1
  have htel : q₁ * PowerSeries.C (Λ.symm q₀) =
      (1 - a₁ * b₁) * PowerSeries.map (Λ.symm : R →+* R) q₁ :=
    miwaPosQ_mul_C_symm_one_sub Λ a₀ b₀
  have htel0 : q₁_0 * MvPowerSeries.C (Λ.symm q₀) =
      (1 - a₁ * b₁).toMvPowerSeries 0 * MvPowerSeries.map (Λ.symm : R →+* R) q₁_0 := by
    have h := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) htel
    simpa only [map_mul, PowerSeries.toMvPowerSeries_C, ← PowerSeries.map_toMvPowerSeries] using h
  have htel1 : q₂_1 * MvPowerSeries.C (Λ.symm q₀) =
      (1 - a₁ * b₁).toMvPowerSeries 1 * MvPowerSeries.map (Λ.symm : R →+* R) q₂_1 := by
    have h := congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) htel
    simpa only [map_mul, PowerSeries.toMvPowerSeries_C, ← PowerSeries.map_toMvPowerSeries] using h
  have hinv_0 : (1 - a₁ * b₁).toMvPowerSeries 0 *
      (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hq₁_u, map_one]
  have hinv_1 : (1 - a₁ * b₁).toMvPowerSeries 1 *
      (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hq₁_u, map_one]
  have hΛq₀_0 : (MvPowerSeries.C (σ := Fin 2) (Λ.symm q₀)) *
      MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) = 1 := by
    have h : Λ.symm q₀ * Ring.inverse (Λ.symm q₀) = 1 :=
      Ring.mul_inverse_cancel _ (hq₀u.map (Λ.symm : R →+* R))
    calc (MvPowerSeries.C (σ := Fin 2) (Λ.symm q₀)) * MvPowerSeries.C (Ring.inverse (Λ.symm q₀))
        = MvPowerSeries.C (Λ.symm q₀ * Ring.inverse (Λ.symm q₀)) := (map_mul _ _ _).symm
      _ = 1 := by rw [h, map_one]
  have he0 : (q₁_0 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2) :
      MvPowerSeries (Fin 2) R) =
      MvPowerSeries.map (Λ.symm : R →+* R) q₁_0 * MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) := by
    linear_combination (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2) *
      MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) * htel0 -
      (q₁_0 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) * hΛq₀_0 +
      (MvPowerSeries.map (Λ.symm : R →+* R) q₁_0 * MvPowerSeries.C (Ring.inverse (Λ.symm q₀))) *
        hinv_0
  have he1 : (q₂_1 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2) :
      MvPowerSeries (Fin 2) R) =
      MvPowerSeries.map (Λ.symm : R →+* R) q₂_1 * MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) := by
    linear_combination (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2) *
      MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) * htel1 -
      (q₂_1 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2)) * hΛq₀_0 +
      (MvPowerSeries.map (Λ.symm : R →+* R) q₂_1 * MvPowerSeries.C (Ring.inverse (Λ.symm q₀))) *
        hinv_1
  calc (q₁_0 * MvPowerSeries.C (Ring.inverse q₀)) *
        (q₁₂_01 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2))
      = (q₁_0 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) * q₁₂_01 *
          MvPowerSeries.C (Ring.inverse q₀) := by ring
    _ = (MvPowerSeries.map (Λ.symm : R →+* R) q₁_0 * q₁₂_01) *
          MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) * MvPowerSeries.C (Ring.inverse q₀) := by
          rw [he0]; ring
    _ = (MvPowerSeries.map (Λ.symm : R →+* R) q₂_1 * q₂₁_10) *
          MvPowerSeries.C (Ring.inverse (Λ.symm q₀)) * MvPowerSeries.C (Ring.inverse q₀) := by
          rw [miwaPos_q_cocycle Λ hq₀u]
    _ = (q₂_1 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2)) * q₂₁_10 *
          MvPowerSeries.C (Ring.inverse q₀) := by rw [he1]; ring
    _ = (q₂_1 * MvPowerSeries.C (Ring.inverse q₀)) *
          (q₂₁_10 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (1 : Fin 2)) := by ring

/-- **Positive--positive two-step tau cocycle commutativity**. -/
theorem miwaPos_tau_cocycle {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁ := miwaPosTau Λ J τ₀ σ₀ ρ₀
    let σ₁ := miwaPosSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁ := miwaPosRho Λ J τ₀ σ₀ ρ₀
    let τ₁₂ := miwaPosTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    let σ₁₂ := miwaPosSigma (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    let ρ₁₂ := miwaPosRho (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    psEquiv01 R τ₁₂ = psEquiv10 R τ₁₂ ∧
      psEquiv01 R σ₁₂ = psEquiv10 R σ₁₂ ∧ psEquiv01 R ρ₁₂ = psEquiv10 R ρ₁₂ := by
  intro τ₁ σ₁ ρ₁ τ₁₂ σ₁₂ ρ₁₂
  have hτ₁u : IsUnit τ₁ := isUnit_miwaPosTau Λ J hτ hrel
  have ha₁_eq : σ₁ * Ring.inverse τ₁ = miwaPosA Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) :=
    ratio_mul_inv _ τ₁ hτ₁u
  have hb₁_eq : ρ₁ * Ring.inverse τ₁ = miwaPosB Λ (σ₀ * Ring.inverse τ₀) (ρ₀ * Ring.inverse τ₀) :=
    ratio_mul_inv _ τ₁ hτ₁u
  have hτ_eq : psEquiv01 R τ₁₂ = psEquiv10 R τ₁₂ := miwaPos_tau_cocycle_aux hJ hτ hrel
  have hcomm := miwaPos_comm Λ (isUnit_one_sub_ratio hτ hrel)
  refine ⟨hτ_eq, ?_, ?_⟩
  · dsimp only [σ₁₂]; rw [miwaPosSigma_def, ha₁_eq, hb₁_eq, map_mul, map_mul, hτ_eq, hcomm.1]
  · dsimp only [ρ₁₂]; rw [miwaPosRho_def, ha₁_eq, hb₁_eq, map_mul, map_mul, hτ_eq, hcomm.2]

/-- **Negative--negative two-step tau cocycle commutativity**. -/
theorem miwaNeg_tau_cocycle {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁' := miwaNegTau Λ J τ₀ σ₀ ρ₀
    let σ₁' := miwaNegSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁' := miwaNegRho Λ J τ₀ σ₀ ρ₀
    let τ₁₂' := miwaNegTau (psShift Λ) (psAntidiff J) τ₁' σ₁' ρ₁'
    let σ₁₂' := miwaNegSigma (psShift Λ) (psAntidiff J) τ₁' σ₁' ρ₁'
    let ρ₁₂' := miwaNegRho (psShift Λ) (psAntidiff J) τ₁' σ₁' ρ₁'
    psEquiv01 R τ₁₂' = psEquiv10 R τ₁₂' ∧
      psEquiv01 R σ₁₂' = psEquiv10 R σ₁₂' ∧ psEquiv01 R ρ₁₂' = psEquiv10 R ρ₁₂' := by
  simpa only [miwaNegTau_def, miwaNegSigma_def, miwaNegRho_def, psShift_symm,
    psAntidiff_antidiffNeg] using miwaPos_tau_cocycle hJ.neg_symm hτ (by rw [mul_comm]; exact hrel)

/-- **Positive--negative two-step tau cocycle commutativity**. -/
theorem miwaPos_miwaNeg_tau_cocycle {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    let τ₁ := miwaPosTau Λ J τ₀ σ₀ ρ₀
    let σ₁ := miwaPosSigma Λ J τ₀ σ₀ ρ₀
    let ρ₁ := miwaPosRho Λ J τ₀ σ₀ ρ₀
    let τ₂' := miwaNegTau Λ J τ₀ σ₀ ρ₀
    let σ₂' := miwaNegSigma Λ J τ₀ σ₀ ρ₀
    let ρ₂' := miwaNegRho Λ J τ₀ σ₀ ρ₀
    let τ₁₂ := miwaNegTau (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    let σ₁₂ := miwaNegSigma (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    let ρ₁₂ := miwaNegRho (psShift Λ) (psAntidiff J) τ₁ σ₁ ρ₁
    let τ₂₁ := miwaPosTau (psShift Λ) (psAntidiff J) τ₂' σ₂' ρ₂'
    let σ₂₁ := miwaPosSigma (psShift Λ) (psAntidiff J) τ₂' σ₂' ρ₂'
    let ρ₂₁ := miwaPosRho (psShift Λ) (psAntidiff J) τ₂' σ₂' ρ₂'
    psEquiv01 R τ₁₂ = psEquiv10 R τ₂₁ ∧
      psEquiv01 R σ₁₂ = psEquiv10 R σ₂₁ ∧ psEquiv01 R ρ₁₂ = psEquiv10 R ρ₂₁ := by
  intro τ₁ σ₁ ρ₁ τ₂' σ₂' ρ₂' τ₁₂ σ₁₂ ρ₁₂ τ₂₁ σ₂₁ ρ₂₁
  set a₀ := σ₀ * Ring.inverse τ₀; set b₀ := ρ₀ * Ring.inverse τ₀; set q₀ := 1 - a₀ * b₀
  set a₁ := miwaPosA Λ a₀ b₀; set b₁ := miwaPosB Λ a₀ b₀; set q₁ := miwaPosQ Λ a₀ b₀
  set a₂' := miwaNegA Λ a₀ b₀; set b₂' := miwaNegB Λ a₀ b₀; set q₂' := miwaNegQ Λ a₀ b₀
  have hτ₁u : IsUnit τ₁ := isUnit_miwaPosTau Λ J hτ hrel
  have hτ₂u : IsUnit τ₂' := isUnit_miwaNegTau Λ J hτ hrel
  have hq₀u : IsUnit q₀ := isUnit_one_sub_ratio hτ hrel
  have ha₁_eq : σ₁ * Ring.inverse τ₁ = a₁ := ratio_mul_inv _ τ₁ hτ₁u
  have hb₁_eq : ρ₁ * Ring.inverse τ₁ = b₁ := ratio_mul_inv _ τ₁ hτ₁u
  have ha₂_eq : σ₂' * Ring.inverse τ₂' = a₂' := ratio_mul_inv _ τ₂' hτ₂u
  have hb₂_eq : ρ₂' * Ring.inverse τ₂' = b₂' := ratio_mul_inv _ τ₂' hτ₂u
  have hrel₁ := (miwaPosTau_hirota hJ hτ hrel).2.2.2
  have hrel₂ := (miwaNegTau_hirota hJ hτ hrel).2.2.2
  have hq₁_u : IsUnit (1 - a₁ * b₁) := by
    rw [← ha₁_eq, ← hb₁_eq]; exact isUnit_one_sub_ratio hτ₁u hrel₁
  have hq₂'_u : IsUnit (1 - a₂' * b₂') := by
    rw [← ha₂_eq, ← hb₂_eq]; exact isUnit_one_sub_ratio hτ₂u hrel₂
  set L₁ := formalLog1 (q₁ * PowerSeries.C (Ring.inverse q₀))
  set L₂' := formalLog1 (q₂' * PowerSeries.C (Ring.inverse q₀))
  set L₁₂ := formalLog1 (miwaNegQ (psShift Λ) a₁ b₁ * PowerSeries.C (Ring.inverse (1 - a₁ * b₁)))
  set L₂₁ :=
    formalLog1 (miwaPosQ (psShift Λ) a₂' b₂' * PowerSeries.C (Ring.inverse (1 - a₂' * b₂')))
  have hL₁_c := log_factor_constantCoeff (Λ := Λ) hτ hrel
  have hrel_s : Λ.symm τ₀ * Λ.symm.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀ := by
    rw [RingEquiv.symm_symm, mul_comm]; exact hrel
  have hL₂'_c : PowerSeries.constantCoeff (q₂' * PowerSeries.C (Ring.inverse q₀)) = 1 := by
    simpa only [← miwaNegQ_def] using log_factor_constantCoeff (Λ := Λ.symm) hτ hrel_s
  have hL₁₂_c : PowerSeries.constantCoeff
      (miwaNegQ (psShift Λ) a₁ b₁ * PowerSeries.C (Ring.inverse (1 - a₁ * b₁))) = 1 := by
    have hrel₁_s : (psShift Λ).symm τ₁ * (psShift Λ).symm.symm τ₁ = τ₁ ^ 2 - σ₁ * ρ₁ := by
      rw [RingEquiv.symm_symm, psShift_symm, mul_comm]; exact hrel₁
    have h := log_factor_constantCoeff (Λ := (psShift Λ).symm) hτ₁u hrel₁_s
    rwa [ha₁_eq, hb₁_eq, ← miwaNegQ_def] at h
  have hL₂₁_c : PowerSeries.constantCoeff
      (miwaPosQ (psShift Λ) a₂' b₂' * PowerSeries.C (Ring.inverse (1 - a₂' * b₂'))) = 1 := by
    have h := log_factor_constantCoeff (Λ := psShift Λ) hτ₂u hrel₂; rwa [ha₂_eq, hb₂_eq] at h
  have hL₁_0 : PowerSeries.constantCoeff L₁ = 0 := constantCoeff_formalLog1 hL₁_c
  have hL₂'_0 : PowerSeries.constantCoeff L₂' = 0 := constantCoeff_formalLog1 hL₂'_c
  have hL₁₂_0 : PowerSeries.constantCoeff L₁₂ = 0 := constantCoeff_formalLog1 hL₁₂_c
  have hL₂₁_0 : PowerSeries.constantCoeff L₂₁ = 0 := constantCoeff_formalLog1 hL₂₁_c
  have hneg_ps : ∀ f : PowerSeries (PowerSeries R),
      psEquiv01 R (psAntidiff (antidiffNeg (psShift Λ) (psAntidiff J)) f) =
        mvAntidiff J (-(MvPowerSeries.map (Λ : R →+* R) (psEquiv01 R f))) := fun f ↦ by
    rw [← psAntidiff_antidiffNeg, psEquiv01_psAntidiff]; ext d
    simp [coeff_mvAntidiff, MvPowerSeries.coeff_map, antidiffNeg_apply]
  have hneg_to : ∀ (i : Fin 2) (f : PowerSeries R),
      (psAntidiff (antidiffNeg Λ J) f).toMvPowerSeries i =
        mvAntidiff J (-(MvPowerSeries.map (Λ : R →+* R) (f.toMvPowerSeries i))) := fun i f ↦ by
    classical
    rw [toMvPowerSeries_psAntidiff]; ext d
    rw [coeff_mvAntidiff, coeff_mvAntidiff, map_neg, MvPowerSeries.coeff_map,
      PowerSeries.coeff_toMvPowerSeries]
    rfl
  have hτ₁₂_01 : psEquiv01 R τ₁₂ =
      MvPowerSeries.C τ₀ * MvPowerSeries.formalExp (mvAntidiff J
        (L₁.toMvPowerSeries 0 - MvPowerSeries.map (Λ : R →+* R) (psEquiv01 R L₁₂))) := by
    dsimp only [τ₁₂]; rw [miwaNegTau_def, miwaPosTau_def, ha₁_eq, hb₁_eq]
    change psEquiv01 R (PowerSeries.C τ₁ *
      formalExp1 (psAntidiff (antidiffNeg (psShift Λ) (psAntidiff J)) L₁₂)) = _
    rw [map_mul, psEquiv01_C, psEquiv01_formalExp (by simp [hL₁₂_0]), hneg_ps]
    have hτ₁_to : τ₁.toMvPowerSeries (0 : Fin 2) =
        MvPowerSeries.C τ₀ * MvPowerSeries.formalExp (mvAntidiff J (L₁.toMvPowerSeries 0)) := by
      change (PowerSeries.C τ₀ * formalExp1 (psAntidiff J L₁)).toMvPowerSeries 0 = _
      rw [map_mul, PowerSeries.toMvPowerSeries_C, toMvPowerSeries_formalExp1 0 (by simp [hL₁_0]),
        toMvPowerSeries_psAntidiff]
    rw [hτ₁_to, mul_assoc, ← MvPowerSeries.formalExp_add (by simp [constCoeff_toMv_eq, hL₁_0])
      (by simp [constCoeff_psEquiv01_zero hL₁₂_0]), ← map_add, sub_eq_add_neg]
  have hτ₂₁_10 : psEquiv10 R τ₂₁ =
      MvPowerSeries.C τ₀ * MvPowerSeries.formalExp (mvAntidiff J
        (-MvPowerSeries.map (Λ : R →+* R) (L₂'.toMvPowerSeries 1) + psEquiv10 R L₂₁)) := by
    dsimp only [τ₂₁]; rw [miwaPosTau_def, ha₂_eq, hb₂_eq]
    change psEquiv10 R (PowerSeries.C τ₂' * formalExp1 (psAntidiff (psAntidiff J) L₂₁)) = _
    rw [map_mul, psEquiv10_C, psEquiv10_formalExp (by simp [hL₂₁_0]), psEquiv10_psAntidiff]
    have hτ₂_to : τ₂'.toMvPowerSeries (1 : Fin 2) =
        MvPowerSeries.C τ₀ * MvPowerSeries.formalExp
          (mvAntidiff J (-(MvPowerSeries.map (Λ : R →+* R) (L₂'.toMvPowerSeries 1)))) := by
      change
        (PowerSeries.C τ₀ * formalExp1 (psAntidiff (antidiffNeg Λ J) L₂')).toMvPowerSeries 1 = _
      rw [map_mul, PowerSeries.toMvPowerSeries_C, toMvPowerSeries_formalExp1 1 (by simp [hL₂'_0]),
        hneg_to]
    have hneg_c0 : MvPowerSeries.constantCoeff
        (mvAntidiff J (-MvPowerSeries.map (Λ : R →+* R) (L₂'.toMvPowerSeries (1 : Fin 2)))) =
        0 := by
      rw [constantCoeff_mvAntidiff, map_neg, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
        MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff, constCoeff_toMv_eq,
        hL₂'_0, map_zero, neg_zero, map_zero]
    rw [hτ₂_to, mul_assoc, ← MvPowerSeries.formalExp_add hneg_c0
      (by simp [constCoeff_psEquiv10_zero hL₂₁_0]), ← map_add]
  have hlog_eq : L₁.toMvPowerSeries 0 - MvPowerSeries.map (Λ : R →+* R) (psEquiv01 R L₁₂) =
      -MvPowerSeries.map (Λ : R →+* R) (L₂'.toMvPowerSeries 1) + psEquiv10 R L₂₁ := by
    set q₁_0 := q₁.toMvPowerSeries (0 : Fin 2); set q₂'_1 := q₂'.toMvPowerSeries (1 : Fin 2)
    set q₁₂_01 := psEquiv01 R (miwaNegQ (psShift Λ) a₁ b₁)
    set q₂₁_10 := psEquiv10 R (miwaPosQ (psShift Λ) a₂' b₂')
    set L := MvPowerSeries.map (σ := Fin 2) (Λ : R →+* R)
    have h1c : MvPowerSeries.constantCoeff (q₁_0 * MvPowerSeries.C (Ring.inverse q₀)) = 1 := by
      rw [map_mul, constCoeff_toMv_eq, constantCoeff_miwaPosQ, MvPowerSeries.constantCoeff_C]
      exact Ring.mul_inverse_cancel q₀ hq₀u
    have h2c : MvPowerSeries.constantCoeff (L (q₂'_1 * MvPowerSeries.C (Ring.inverse q₀))) = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, MvPowerSeries.constantCoeff_C,
        constCoeff_toMv_eq, constantCoeff_miwaNegQ, Ring.mul_inverse_cancel q₀ hq₀u, map_one]
    have h3c : MvPowerSeries.constantCoeff
        (L (q₁₂_01 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries 0)) = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff, ← psEquiv01_C, ← map_mul,
        constCoeff_psEquiv01_one hL₁₂_c, map_one]
    have h4c : MvPowerSeries.constantCoeff
        (q₂₁_10 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries 1) = 1 := by
      rw [← psEquiv10_C, ← map_mul]; exact constCoeff_psEquiv10_one hL₂₁_c
    have hL₁_eq : L₁.toMvPowerSeries 0 =
        MvPowerSeries.formalLog (q₁_0 * MvPowerSeries.C (Ring.inverse q₀)) := by
      rw [toMvPowerSeries_formalLog1 0 hL₁_c, map_mul, PowerSeries.toMvPowerSeries_C]
    have hL₂'_eq : L (L₂'.toMvPowerSeries 1) =
        MvPowerSeries.formalLog (L (q₂'_1 * MvPowerSeries.C (Ring.inverse q₀))) := by
      rw [toMvPowerSeries_formalLog1 1 hL₂'_c, map_mul, PowerSeries.toMvPowerSeries_C,
        MvPowerSeries.map_formalLog]
      rw [map_sub, map_one, map_mul, constCoeff_toMv_eq, constantCoeff_miwaNegQ,
        MvPowerSeries.constantCoeff_C, Ring.mul_inverse_cancel q₀ hq₀u, sub_self]
      exact IsNilpotent.zero
    have hL₁₂_eq : L (psEquiv01 R L₁₂) =
        MvPowerSeries.formalLog (L (q₁₂_01 * (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries 0)) := by
      rw [psEquiv01_formalLog hL₁₂_c, map_mul, psEquiv01_C, MvPowerSeries.map_formalLog]
      rw [map_sub, map_one, ← psEquiv01_C, ← map_mul, constCoeff_psEquiv01_one hL₁₂_c, sub_self]
      exact IsNilpotent.zero
    have hL₂₁_eq : psEquiv10 R L₂₁ =
        MvPowerSeries.formalLog (q₂₁_10 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries 1) := by
      rw [psEquiv10_formalLog hL₂₁_c, map_mul, psEquiv10_C]
    suffices L₁.toMvPowerSeries 0 + L (L₂'.toMvPowerSeries 1) =
        L (psEquiv01 R L₁₂) + psEquiv10 R L₂₁ by linear_combination this
    rw [hL₁_eq, hL₂'_eq, hL₁₂_eq, hL₂₁_eq, ← MvPowerSeries.formalLog_mul h1c h2c,
      ← MvPowerSeries.formalLog_mul h3c h4c]
    congr 1
    have hLLi : (Λ : R →+* R).comp (Λ.symm : R →+* R) = RingHom.id R :=
      RingHom.ext fun x ↦ Λ.apply_symm_apply x
    have htel1 : L q₁_0 * MvPowerSeries.C q₀ = L ((1 - a₁ * b₁).toMvPowerSeries 0) * q₁_0 := by
      have h0 : q₁ * PowerSeries.C (Λ.symm q₀) =
          (1 - a₁ * b₁) * PowerSeries.map (Λ.symm : R →+* R) q₁ :=
        miwaPosQ_mul_C_symm_one_sub Λ a₀ b₀
      have h := congrArg (MvPowerSeries.map (Λ : R →+* R))
        (congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) h0)
      simpa only [map_mul, PowerSeries.toMvPowerSeries_C, ← PowerSeries.map_toMvPowerSeries,
        MvPowerSeries.map_map, MvPowerSeries.map_C, hLLi, MvPowerSeries.map_id, RingHom.id_apply,
        RingEquiv.coe_toRingHom, Λ.apply_symm_apply] using h
    have htel2 : q₂'_1 * MvPowerSeries.C (Λ q₀) =
        (1 - a₂' * b₂').toMvPowerSeries 1 * L q₂'_1 := by
      have h0 : q₂' * PowerSeries.C (Λ q₀) = (1 - a₂' * b₂') * PowerSeries.map (Λ : R →+* R) q₂' :=
        miwaPosQ_mul_C_symm_one_sub Λ.symm a₀ b₀
      have h := congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) h0
      simpa only [map_mul, PowerSeries.toMvPowerSeries_C, ← PowerSeries.map_toMvPowerSeries] using h
    have hq₁_inv : (1 - a₁ * b₁).toMvPowerSeries 0 *
        (Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hq₁_u, map_one]
    have hq₂_inv : (1 - a₂' * b₂').toMvPowerSeries 1 *
        (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hq₂'_u, map_one]
    have hL_q₁_inv : L ((1 - a₁ * b₁).toMvPowerSeries 0) *
        L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) = 1 := by
      rw [← map_mul, hq₁_inv, map_one]
    have hq₀i : MvPowerSeries.C (σ := Fin 2) q₀ * MvPowerSeries.C (Ring.inverse q₀) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel q₀ hq₀u, map_one]
    have hΛq₀i : MvPowerSeries.C (σ := Fin 2) (Λ q₀) *
        MvPowerSeries.C (Ring.inverse (Λ q₀)) = 1 := by
      have h : Λ q₀ * Ring.inverse (Λ q₀) = 1 :=
        Ring.mul_inverse_cancel _ (hq₀u.map (Λ : R →+* R))
      calc (MvPowerSeries.C (σ := Fin 2) (Λ q₀)) * MvPowerSeries.C (Ring.inverse (Λ q₀))
          = MvPowerSeries.C (Λ q₀ * Ring.inverse (Λ q₀)) := (map_mul _ _ _).symm
        _ = 1 := by rw [h, map_one]
    have he1 : (q₁_0 * MvPowerSeries.C (Ring.inverse q₀) : MvPowerSeries (Fin 2) R) =
        L q₁_0 * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) := by
      linear_combination -(L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) *
        MvPowerSeries.C (Ring.inverse q₀)) * htel1 -
        (q₁_0 * MvPowerSeries.C (Ring.inverse q₀)) * hL_q₁_inv +
        (L q₁_0 * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2))) * hq₀i
    have he2 : (L (q₂'_1 * MvPowerSeries.C (Ring.inverse q₀)) : MvPowerSeries (Fin 2) R) =
        q₂'_1 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2) := by
      rw [map_mul, MvPowerSeries.map_C, map_ringInverse (Λ : R →+* R) hq₀u]
      change L q₂'_1 * MvPowerSeries.C (Ring.inverse (Λ q₀)) = _
      linear_combination -((Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2) *
        MvPowerSeries.C (Ring.inverse (Λ q₀))) * htel2 -
        (L q₂'_1 * MvPowerSeries.C (Ring.inverse (Λ q₀))) * hq₂_inv +
        (q₂'_1 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2)) * hΛq₀i
    have hcoc := congrArg L (miwaPos_miwaNeg_q_cocycle Λ a₀ b₀)
    simp only [L, map_mul, MvPowerSeries.map_map, hLLi, MvPowerSeries.map_id,
      RingHom.id_apply] at hcoc
    rw [he1, he2, map_mul]
    calc L q₁_0 * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) *
          (q₂'_1 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2))
        = (L q₁_0 * q₂'_1) * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) *
            (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2) := by ring
      _ = (L q₁₂_01 * q₂₁_10) * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) *
            (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2) := by rw [← hcoc]
      _ = L q₁₂_01 * L ((Ring.inverse (1 - a₁ * b₁)).toMvPowerSeries (0 : Fin 2)) *
            (q₂₁_10 * (Ring.inverse (1 - a₂' * b₂')).toMvPowerSeries (1 : Fin 2)) := by ring
  have hτ_eq : psEquiv01 R τ₁₂ = psEquiv10 R τ₂₁ := by rw [hτ₁₂_01, hτ₂₁_10, hlog_eq]
  have hcomm := miwaPos_miwaNeg_comm Λ a₀ b₀
  refine ⟨hτ_eq, ?_, ?_⟩
  · dsimp only [σ₁₂, σ₂₁]
    rw [miwaNegSigma_def, miwaPosSigma_def, miwaPosSigma_def, ← miwaNegTau_def, ha₁_eq, hb₁_eq,
      ha₂_eq, hb₂_eq, map_mul, map_mul, hτ_eq, ← miwaNegA_def, hcomm.1]
  · dsimp only [ρ₁₂, ρ₂₁]
    rw [miwaNegRho_def, miwaPosRho_def, miwaPosRho_def, ← miwaNegTau_def, ha₁_eq, hb₁_eq,
      ha₂_eq, hb₂_eq, map_mul, map_mul, hτ_eq, ← miwaNegB_def, hcomm.2]

end SingleStepTauLift

/-! ### 4. Concrete Antidifference Realizations -/

section ConcreteAntidifference

/-- Unit forward shift automorphism `(shiftInt S f) n = f (n + 1)` on lattice functions `ℤ → S`. -/
def shiftInt (S : Type*) [Ring S] : (ℤ → S) ≃+* (ℤ → S) where
  toFun f n := f (n + 1)
  invFun f n := f (n - 1)
  left_inv f := funext fun n ↦ by simp
  right_inv f := funext fun n ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem shiftInt_apply {S : Type*} [Ring S] (f : ℤ → S) (n : ℤ) :
    shiftInt S f n = f (n + 1) := (rfl)

@[simp] theorem shiftInt_symm_apply {S : Type*} [Ring S] (f : ℤ → S) (n : ℤ) :
    (shiftInt S).symm f n = f (n - 1) := (rfl)

private def antidiffIntFun {S : Type*} [AddCommGroup S] (f : ℤ → S) : ℤ → S
  | Int.ofNat n => ∑ i ∈ Finset.range n, f i
  | Int.negSucc n => -(∑ i ∈ Finset.range (n + 1), f (-(i + 1 : ℤ)))

/-- Canonical additive antidifference `antidiffInt S : (ℤ → S) →+ (ℤ → S)` satisfying
`antidiffInt S f (n + 1) - antidiffInt S f n = f n`. -/
def antidiffInt (S : Type*) [AddCommGroup S] : (ℤ → S) →+ (ℤ → S) where
  toFun := antidiffIntFun
  map_zero' := funext fun k ↦ by cases k <;> simp [antidiffIntFun]
  map_add' f g := funext fun k ↦ by
    cases k <;> simp [antidiffIntFun, Finset.sum_add_distrib]
    abel

theorem isDifferenceAntidiff_antidiffInt (S : Type*) [Ring S] :
    IsDifferenceAntidiff (shiftInt S) (antidiffInt S) := by
  rw [isDifferenceAntidiff_iff]; intro f; funext k
  cases k with
  | ofNat n =>
    change antidiffIntFun f (Int.ofNat (n + 1)) - antidiffIntFun f (Int.ofNat n) = f n
    simp [antidiffIntFun, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change antidiffIntFun f (Int.ofNat 0) - antidiffIntFun f (Int.negSucc 0) = f (-1)
      simp [antidiffIntFun]
    | succ n =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      change antidiffIntFun f (Int.negSucc (n + 1) + 1) -
        antidiffIntFun f (Int.negSucc (n + 1)) = f (Int.negSucc (n + 1))
      rw [hsucc]; simp only [antidiffIntFun, sub_neg_eq_add, Finset.sum_range_succ]
      have hidx : -((n + 1 : ℕ) + 1 : ℤ) = Int.negSucc (n + 1) := by omega
      rw [hidx]; abel

/-- Translation shift automorphism `(addShift h S f) x = f (x + h)` on `G → S`. -/
def addShift {G : Type*} [AddCommGroup G] (h : G) (S : Type*) [Ring S] : (G → S) ≃+* (G → S) where
  toFun f x := f (x + h)
  invFun f x := f (x - h)
  left_inv f := funext fun x ↦ by simp
  right_inv f := funext fun x ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addShift_apply {G S : Type*} [AddCommGroup G] [Ring S] (h : G) (f : G → S)
    (x : G) : addShift h S f x = f (x + h) := (rfl)

@[simp] theorem addShift_symm_apply {G S : Type*} [AddCommGroup G] [Ring S] (h : G) (f : G → S)
    (x : G) : (addShift h S).symm f x = f (x - h) := (rfl)

private def cosetBase {G : Type*} [AddCommGroup G] (h : G) (x : G) : G :=
  Quotient.out (QuotientAddGroup.mk' (AddSubgroup.zmultiples h) x)

private lemma exists_unique_cosetCoord {G : Type*} [AddCommGroup G] {h : G}
    (hh : ∀ k : ℤ, k • h = 0 → k = 0) (x : G) :
    ∃! k : ℤ, cosetBase h x + k • h = x := by
  have hmem : -cosetBase h x + x ∈ AddSubgroup.zmultiples h :=
    QuotientAddGroup.eq.mp (Quotient.out_eq (QuotientAddGroup.mk' (AddSubgroup.zmultiples h) x))
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  refine ⟨k, by dsimp; rw [hk]; abel, fun k' hk' ↦ ?_⟩
  have hsub : (k' - k) • h = 0 := by rw [sub_zsmul, hk, eq_sub_of_add_eq' hk']; abel
  exact sub_eq_zero.mp (hh _ hsub)

private def cosetCoord {G : Type*} [AddCommGroup G] {h : G}
    (hh : ∀ k : ℤ, k • h = 0 → k = 0) (x : G) : ℤ :=
  (exists_unique_cosetCoord hh x).choose

/-- Additive antidifference for translation by a torsion-free step `h` on an additive group `G`. -/
def addAntidiff {G : Type*} [AddCommGroup G] {h : G} (hh : ∀ k : ℤ, k • h = 0 → k = 0)
    (S : Type*) [AddCommGroup S] : (G → S) →+ (G → S) where
  toFun f x := antidiffInt S (fun k ↦ f (cosetBase h x + k • h)) (cosetCoord hh x)
  map_zero' := funext fun x ↦ by
    change antidiffInt S 0 (cosetCoord hh x) = 0; rw [map_zero]; rfl
  map_add' f g := funext fun x ↦ by
    change antidiffInt S ((fun k ↦ f (cosetBase h x + k • h)) +
      fun k ↦ g (cosetBase h x + k • h)) (cosetCoord hh x) = _
    rw [map_add]; rfl

theorem isDifferenceAntidiff_addAntidiff {G : Type*} [AddCommGroup G] {h : G}
    (hh : ∀ k : ℤ, k • h = 0 → k = 0) (S : Type*) [Ring S] :
    IsDifferenceAntidiff (addShift h S) (addAntidiff hh S) := by
  rw [isDifferenceAntidiff_iff]; intro f; funext x
  have hq : QuotientAddGroup.mk' (AddSubgroup.zmultiples h) (x + h) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples h) x := by
    rw [map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff h).mpr (AddSubgroup.mem_zmultiples h), add_zero]
  have hbase : cosetBase h (x + h) = cosetBase h x := congrArg Quotient.out hq
  have hspec : cosetBase h x + cosetCoord hh x • h = x :=
    (exists_unique_cosetCoord hh x).choose_spec.1
  have hcoord : cosetCoord hh (x + h) = cosetCoord hh x + 1 :=
    ((exists_unique_cosetCoord hh (x + h)).choose_spec.2 (cosetCoord hh x + 1) (by
      dsimp; rw [hbase, add_zsmul, one_zsmul, ← add_assoc, hspec])).symm
  change antidiffInt S (fun k ↦ f (cosetBase h (x + h) + k • h)) (cosetCoord hh (x + h)) -
    antidiffInt S (fun k ↦ f (cosetBase h x + k • h)) (cosetCoord hh x) = f x
  rw [hbase, hcoord]
  have hd := congrFun (isDifferenceAntidiff_antidiffInt S (fun k ↦ f (cosetBase h x + k • h)))
    (cosetCoord hh x)
  simpa only [Pi.sub_apply, shiftInt_apply, hspec] using hd

private lemma complex_zsmul_eq_zero {h : ℂ} (hh : h ≠ 0) (k : ℤ) (hk : k • h = 0) : k = 0 := by
  rw [zsmul_eq_mul] at hk; exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hh)

/-- Complex-argument translation automorphism `(shiftComplex h f) x = f (x + h)` on `ℂ → ℂ`. -/
def shiftComplex (h : ℂ) : (ℂ → ℂ) ≃+* (ℂ → ℂ) := addShift h ℂ

@[simp] theorem shiftComplex_apply (h : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    shiftComplex h f x = f (x + h) := (rfl)

/-- Additive antidifference for a nonzero complex translation `h ≠ 0` on `ℂ → ℂ`. -/
def antidiffComplex {h : ℂ} (hh : h ≠ 0) : (ℂ → ℂ) →+ (ℂ → ℂ) :=
  addAntidiff (complex_zsmul_eq_zero hh) ℂ

theorem isDifferenceAntidiff_antidiffComplex {h : ℂ} (hh : h ≠ 0) :
    IsDifferenceAntidiff (shiftComplex h) (antidiffComplex hh) :=
  isDifferenceAntidiff_addAntidiff (complex_zsmul_eq_zero hh) ℂ

end ConcreteAntidifference

end AblowitzLadik
