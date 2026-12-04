module

public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import PaperLib.AlgebraicGeometry.Singularity.FoliationIndex.Halphen
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

import TauCeti.AlgebraicGeometry.Frobenius.Product

/-!
# Partial Frobenius Endomorphisms, Branch Intersection Stabilization, and Scheme Factorizations

On a fiber product `X₁ ×_S X₂` over a characteristic-`p` base `S` with trivial (or iterated-trivial)
absolute Frobenius, the absolute Frobenius splits into commuting partial Frobenius endomorphisms. In
formal local coordinates `(X₀, X₁)`, pulling back curve germs along iterated partial Frobenius maps
is governed by the formal partial `q`-th power `R`-algebra endomorphisms `X_i ↦ X_i ^ q`,
`X_{otherCoord i} ↦ X_{otherCoord i}` on `MvPowerSeries (Fin 2) R`.

## Main declarations

* `MvPowerSeries.otherCoord`, `MvPowerSeries.partialPowVec`, `MvPowerSeries.partialPowAlgHom`:
  coordinate swap on `Fin 2` and formal partial `q`-th power `R`-algebra endomorphisms.
* `MvPowerSeries.evalZeroCoordVec`, `MvPowerSeries.evalZeroCoord`,
  `MvPowerSeries.exists_eq_evalZeroCoord_add_X_mul`,
  `MvPowerSeries.X_dvd_iff_evalZeroCoord_eq_zero`: coordinate-axis evaluation, remainder
  decomposition, and divisibility criterion.
* `PowerSeries.subst_ne_zero`, `PowerSeries.order_subst_eq_mul`, `PowerSeries.order_toNat_subst`:
  non-vanishing and `t`-adic order multiplicativity under univariate power-series substitution.
* `MvPowerSeries.branchIntersectionMult`,
  `MvPowerSeries.branchIntersectionMult_partialPow_eq_of_lt`,
  `MvPowerSeries.branchIntersectionMult_partialPow_eventually_eq`,
  `MvPowerSeries.bddAbove_range_branchIntersectionMult_partialPow`,
  `MvPowerSeries.branchIntersectionMult_partialPow_of_coord_eq_zero`,
  `MvPowerSeries.tendsto_branchIntersectionMult_partialPow_atTop`: branch intersection multiplicity,
  Halphen bridge, transverse stabilization, uniform boundedness, and coordinate-axis linear growth.
* `AlgebraicGeometry.Scheme.IsPartialFrobeniusFactorization`,
  `AlgebraicGeometry.Scheme.pullbackFrobeniusLeft`,
  `AlgebraicGeometry.Scheme.pullbackFrobeniusRight`,
  `AlgebraicGeometry.Scheme.IsPartialFrobeniusFactorization.prod_of_frobenius_eq_id`,
  `AlgebraicGeometry.Scheme.IsPartialFrobeniusFactorization.prod_over_spec_zmod`: scheme-level
  partial Frobenius factorizations, universal homeomorphism/bijectivity consequences, fiber-product
  realizations, and `[Nontrivial]` witnesses on `𝔸²_{𝔽_p}` and `𝔸¹_{𝔽_p}`.
-/

@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

/-! ### 1. Formal partial power endomorphisms and coordinate evaluations on `R⟦X₀, X₁⟧` -/

namespace MvPowerSeries

/-- The complementary coordinate index on `Fin 2`, swapping `0` and `1`. -/
def otherCoord (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem otherCoord_def (i : Fin 2) : otherCoord i = if i = 0 then 1 else 0 := rfl
@[simp, grind =] theorem otherCoord_zero : otherCoord 0 = 1 := rfl
@[simp, grind =] theorem otherCoord_one : otherCoord 1 = 0 := rfl
@[simp, grind =] theorem otherCoord_otherCoord (i : Fin 2) : otherCoord (otherCoord i) = i := by
  fin_cases i <;> rfl
@[simp] theorem otherCoord_ne_self (i : Fin 2) : otherCoord i ≠ i := by fin_cases i <;> decide

/-- Every index `j : Fin 2` equals either `i` or `otherCoord i`. -/
theorem eq_or_eq_otherCoord (i j : Fin 2) : j = i ∨ j = otherCoord i := by
  fin_cases i <;> fin_cases j <;> decide

section Semiring

variable {R : Type*} [Semiring R]

/-- Formal substitution tuple raising `X i` to `(X i) ^ q` and fixing `X (otherCoord i)`. -/
noncomputable def partialPowVec (i : Fin 2) (q : ℕ) : Fin 2 → MvPowerSeries (Fin 2) R :=
  fun j ↦ if j = i then (X j) ^ q else X j

theorem partialPowVec_def (i : Fin 2) (q : ℕ) :
    partialPowVec (R := R) i q = fun j ↦ if j = i then (X j) ^ q else X j := rfl
@[simp, grind =] theorem partialPowVec_self (i : Fin 2) (q : ℕ) :
    partialPowVec (R := R) i q i = (X i) ^ q := by rw [partialPowVec_def]; exact ite_eq_left rfl
@[simp, grind =] theorem partialPowVec_other (i : Fin 2) (q : ℕ) :
    partialPowVec (R := R) i q (otherCoord i) = X (otherCoord i) := by
  rw [partialPowVec_def]; exact ite_eq_right (otherCoord_ne_self i)

/-- On any coordinate `j ≠ i`, `partialPowVec i q j` equals `X j`. -/
theorem partialPowVec_of_ne {i j : Fin 2} (q : ℕ) (h : j ≠ i) :
    partialPowVec (R := R) i q j = X j := by rw [partialPowVec_def]; exact ite_eq_right h

@[simp, grind =] theorem partialPowVec_one (i : Fin 2) : partialPowVec (R := R) i 1 = X := by
  ext j d; by_cases hj : j = i; · subst hj; simp
  · rw [partialPowVec_of_ne 1 hj]

/-- For `q ≠ 0`, both entries of `partialPowVec i q` have zero constant coefficient. -/
theorem constantCoeff_partialPowVec {i : Fin 2} {q : ℕ} (hq : q ≠ 0) (j : Fin 2) :
    constantCoeff (partialPowVec (R := R) i q j) = 0 := by
  by_cases hj : j = i
  · subst hj; rw [partialPowVec_self, map_pow, constantCoeff_X, zero_pow hq]
  · rw [partialPowVec_of_ne q hj, constantCoeff_X]

/-- Coordinate-axis evaluation tuple sending `i ↦ 0` and `j ≠ i` to `PowerSeries.X`. -/
noncomputable def evalZeroCoordVec (i : Fin 2) : Fin 2 → PowerSeries R :=
  fun j ↦ if j = i then 0 else PowerSeries.X

theorem evalZeroCoordVec_def (i : Fin 2) :
    evalZeroCoordVec (R := R) i = fun j ↦ if j = i then 0 else PowerSeries.X := rfl
@[simp, grind =] theorem evalZeroCoordVec_self (i : Fin 2) :
    evalZeroCoordVec (R := R) i i = 0 := by rw [evalZeroCoordVec_def]; exact ite_eq_left rfl
@[simp, grind =] theorem evalZeroCoordVec_other (i : Fin 2) :
    evalZeroCoordVec (R := R) i (otherCoord i) = PowerSeries.X := by
  rw [evalZeroCoordVec_def]; exact ite_eq_right (otherCoord_ne_self i)

/-- On any coordinate `j ≠ i`, `evalZeroCoordVec i j` equals `PowerSeries.X`. -/
theorem evalZeroCoordVec_of_ne {i j : Fin 2} (h : j ≠ i) :
    evalZeroCoordVec (R := R) i j = PowerSeries.X := by
  rw [evalZeroCoordVec_def]; exact ite_eq_right h

/-- Every coordinate of `evalZeroCoordVec i` has zero constant coefficient in `PowerSeries R`. -/
theorem constantCoeff_evalZeroCoordVec (i : Fin 2) :
    ∀ j, PowerSeries.constantCoeff (evalZeroCoordVec (R := R) i j) = 0 := fun j ↦ by
  by_cases hj : j = i; · subst hj; simp
  · rw [evalZeroCoordVec_of_ne hj, PowerSeries.constantCoeff_X]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

private lemma substAlgHom_powerSeries_subst {τ : Type*} {a : Fin 2 → MvPowerSeries τ R}
    (ha : HasSubst a) {b : MvPowerSeries (Fin 2) R} (hb : PowerSeries.HasSubst b)
    (φ : PowerSeries R) : substAlgHom ha (φ.subst b) = φ.subst (substAlgHom ha b) := by
  rw [substAlgHom_apply, PowerSeries.subst_def, subst_comp_subst_apply hb.const ha,
    PowerSeries.subst_def]
  exact congrArg (subst (S := R) · φ) (funext fun _ ↦ (substAlgHom_apply ha b).symm)

/-- For `q ≠ 0`, `partialPowVec i q` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_partialPowVec {i : Fin 2} {q : ℕ} (hq : q ≠ 0) :
    HasSubst (partialPowVec (R := R) i q) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_partialPowVec hq)

/-- The `i`-th formal partial `q`-th power `R`-algebra endomorphism (`X i ↦ (X i) ^ q`,
`X (otherCoord i) ↦ X (otherCoord i)`, `q ≠ 0`). -/
noncomputable def partialPowAlgHom (i : Fin 2) (q : ℕ) (hq : q ≠ 0) :
    MvPowerSeries (Fin 2) R →ₐ[R] MvPowerSeries (Fin 2) R :=
  substAlgHom (hasSubst_partialPowVec (R := R) (i := i) hq)

theorem partialPowAlgHom_def (i : Fin 2) (q : ℕ) (hq : q ≠ 0) :
    partialPowAlgHom (R := R) i q hq =
      substAlgHom (hasSubst_partialPowVec (R := R) (i := i) hq) := rfl
theorem partialPowAlgHom_apply (i : Fin 2) (q : ℕ) (hq : q ≠ 0) (f : MvPowerSeries (Fin 2) R) :
    partialPowAlgHom i q hq f = subst (partialPowVec i q) f :=
  substAlgHom_apply (hasSubst_partialPowVec (R := R) (i := i) hq) f
@[simp, grind =] theorem partialPowAlgHom_X_self (i : Fin 2) (q : ℕ) (hq : q ≠ 0) :
    partialPowAlgHom (R := R) i q hq (X i) = (X i) ^ q := by
  rw [partialPowAlgHom_def, substAlgHom_X, partialPowVec_self]
@[simp, grind =] theorem partialPowAlgHom_X_other (i : Fin 2) (q : ℕ) (hq : q ≠ 0) :
    partialPowAlgHom (R := R) i q hq (X (otherCoord i)) = X (otherCoord i) := by
  rw [partialPowAlgHom_def, substAlgHom_X, partialPowVec_other]
@[simp] theorem partialPowAlgHom_C (i : Fin 2) (q : ℕ) (hq : q ≠ 0) (r : R) :
    partialPowAlgHom i q hq (C r) = C r := by rw [partialPowAlgHom_apply, subst_C]

private lemma constantCoeff_subst_of_forall_zero {σ τ : Type*} {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨s, hs⟩ : ∃ s : σ, d s ≠ 0 := by by_contra! hc; exact hd (Finsupp.ext hc)
    have hprod : constantCoeff (d.prod fun j e ↦ (a j) ^ e) = 0 := by
      rw [d.prod_of_support_subset Finset.Subset.rfl _ (fun _ _ ↦ pow_zero _), map_prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs)
        (by rw [map_pow, ha0 s, zero_pow hs])
    rw [hprod, smul_zero]

@[simp] theorem constantCoeff_partialPowAlgHom (i : Fin 2) (q : ℕ) (hq : q ≠ 0)
    (f : MvPowerSeries (Fin 2) R) :
    constantCoeff (partialPowAlgHom i q hq f) = constantCoeff f :=
  (congrArg constantCoeff (partialPowAlgHom_apply i q hq f)).trans <|
    constantCoeff_subst_of_forall_zero (hasSubst_partialPowVec (i := i) hq)
      (constantCoeff_partialPowVec hq) f

/-- At exponent `1`, `partialPowAlgHom i 1` is the identity `R`-algebra endomorphism. -/
@[simp] theorem partialPowAlgHom_one (i : Fin 2) :
    partialPowAlgHom (R := R) i 1 one_ne_zero = AlgHom.id R (MvPowerSeries (Fin 2) R) := by
  ext f; rw [partialPowAlgHom_apply, partialPowVec_one, subst_self, id_eq, AlgHom.id_apply]

/-- Composing two partial power endomorphisms in coordinate `i` multiplies exponents (`q₁ * q₂`). -/
theorem partialPowAlgHom_comp_same (i : Fin 2) {q₁ q₂ : ℕ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (partialPowAlgHom (R := R) i q₂ hq₂).comp (partialPowAlgHom i q₁ hq₁) =
      partialPowAlgHom i (q₁ * q₂) (mul_ne_zero hq₁ hq₂) := by
  ext1 f
  rw [AlgHom.comp_apply, partialPowAlgHom_def, partialPowAlgHom_def,
    substAlgHom_comp_substAlgHom_apply, substAlgHom_apply, partialPowAlgHom_apply]
  refine congrArg (fun g : Fin 2 → MvPowerSeries (Fin 2) R ↦ subst g f) (funext fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj
    rw [partialPowVec_self, partialPowVec_self, map_pow, substAlgHom_X, partialPowVec_self,
      ← pow_mul, mul_comm]
  · rw [partialPowVec_of_ne _ hj, partialPowVec_of_ne _ hj, substAlgHom_X, partialPowVec_of_ne _ hj]

/-- Partial power endomorphisms in coordinates `0` and `1` commute for all `q₀, q₁ ≠ 0`. -/
theorem partialPowAlgHom_comm {q₀ q₁ : ℕ} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) :
    (partialPowAlgHom (R := R) 0 q₀ hq₀).comp (partialPowAlgHom 1 q₁ hq₁) =
      (partialPowAlgHom 1 q₁ hq₁).comp (partialPowAlgHom 0 q₀ hq₀) := by
  ext1 f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, partialPowAlgHom_def, partialPowAlgHom_def,
    substAlgHom_comp_substAlgHom_apply, substAlgHom_comp_substAlgHom_apply,
    substAlgHom_apply, substAlgHom_apply]
  refine congrArg (fun g : Fin 2 → MvPowerSeries (Fin 2) R ↦ subst g f) (funext fun j ↦ ?_)
  rcases eq_or_eq_otherCoord 0 j with rfl | rfl
  · rw [partialPowVec_of_ne q₁ (by decide), substAlgHom_X, partialPowVec_self, map_pow,
      substAlgHom_X, partialPowVec_of_ne q₁ (by decide)]
  · rw [otherCoord_zero, partialPowVec_self, map_pow, substAlgHom_X,
      partialPowVec_of_ne q₀ (by decide), substAlgHom_X, partialPowVec_self]

/-- Composing `partialPowAlgHom 0 q` and `partialPowAlgHom 1 q` gives `substAlgHom` (`X ↦ X ^ q`).
-/
theorem partialPowAlgHom_zero_comp_one {q : ℕ} (hq : q ≠ 0) :
    (partialPowAlgHom (R := R) 0 q hq).comp (partialPowAlgHom 1 q hq) =
      substAlgHom (HasSubst.X_pow hq) := by
  ext1 f
  rw [AlgHom.comp_apply, partialPowAlgHom_def, partialPowAlgHom_def,
    substAlgHom_comp_substAlgHom_apply, substAlgHom_apply, substAlgHom_apply]
  refine congrArg (fun g : Fin 2 → MvPowerSeries (Fin 2) R ↦ subst g f) (funext fun j ↦ ?_)
  rcases eq_or_eq_otherCoord 0 j with rfl | rfl
  · rw [partialPowVec_of_ne q (by decide), substAlgHom_X, partialPowVec_self]
  · rw [otherCoord_zero, partialPowVec_self, map_pow, substAlgHom_X,
      partialPowVec_of_ne q (by decide)]

/-- `(partialPowAlgHom 0 q hq).comp (partialPowAlgHom 1 q hq)` sends `X j` to `(X j) ^ q`. -/
@[simp] theorem partialPowAlgHom_zero_comp_one_X {q : ℕ} (hq : q ≠ 0) (j : Fin 2) :
    ((partialPowAlgHom (R := R) 0 q hq).comp (partialPowAlgHom 1 q hq)) (X j) = (X j) ^ q := by
  rw [partialPowAlgHom_zero_comp_one hq, substAlgHom_X]

/-- The coordinate-axis tuple `evalZeroCoordVec i` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_evalZeroCoordVec (i : Fin 2) : HasSubst (evalZeroCoordVec (R := R) i) :=
  hasSubst_of_branchParam (constantCoeff_evalZeroCoordVec i)

/-- Coordinate-axis evaluation `R`-algebra homomorphism (`X i ↦ 0`, `X (otherCoord i) ↦ X`). -/
noncomputable def evalZeroCoord (i : Fin 2) : MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries R :=
  substAlgHom (hasSubst_evalZeroCoordVec i)

theorem evalZeroCoord_def (i : Fin 2) :
    evalZeroCoord (R := R) i = substAlgHom (hasSubst_evalZeroCoordVec i) := rfl
theorem evalZeroCoord_apply (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    evalZeroCoord i f = subst (evalZeroCoordVec i) f :=
  substAlgHom_apply (hasSubst_evalZeroCoordVec i) f
@[simp, grind =] theorem evalZeroCoord_X_self (i : Fin 2) : evalZeroCoord (R := R) i (X i) = 0 := by
  rw [evalZeroCoord_def, substAlgHom_X, evalZeroCoordVec_self]
@[simp, grind =] theorem evalZeroCoord_X_other (i : Fin 2) :
    evalZeroCoord (R := R) i (X (otherCoord i)) = PowerSeries.X := by
  rw [evalZeroCoord_def, substAlgHom_X, evalZeroCoordVec_other]
@[simp] theorem evalZeroCoord_C (i : Fin 2) (r : R) : evalZeroCoord i (C r) = PowerSeries.C r := by
  rw [evalZeroCoord_apply, subst_C]; rfl

private lemma eq_single_otherCoord_of_apply_eq_zero {i : Fin 2} {d : Fin 2 →₀ ℕ} (hd : d i = 0) :
    d = Finsupp.single (otherCoord i) (d (otherCoord i)) := by
  ext j; rcases eq_or_eq_otherCoord i j with hj | hj <;> subst hj
  · rw [hd, Finsupp.single_eq_of_ne (otherCoord_ne_self j).symm]
  · rw [Finsupp.single_eq_same]

/-- Coefficient `n` of `evalZeroCoord i f` equals `coeff (Finsupp.single (otherCoord i) n) f`. -/
@[simp] theorem coeff_evalZeroCoord (i : Fin 2) (f : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (evalZeroCoord i f) = coeff (Finsupp.single (otherCoord i) n) f := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries, evalZeroCoord_apply,
    coeff_subst (hasSubst_evalZeroCoordVec i), finsum_eq_single _ (Finsupp.single (otherCoord i) n)]
  · rw [Finsupp.prod_single_index (by simp), evalZeroCoordVec_other,
      PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hdi : d i = 0
    · have hd_eq := eq_single_otherCoord_of_apply_eq_zero hdi
      have hne : d (otherCoord i) ≠ n := fun h ↦ hd (hd_eq.trans (h ▸ rfl))
      rw [hd_eq, Finsupp.prod_single_index (by simp), evalZeroCoordVec_other,
        PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow, ite_eq_right hne.symm,
        smul_zero]
    · have hprod : (d.prod fun s e ↦ (evalZeroCoordVec (R := R) i s) ^ e) = 0 := by
        rw [d.prod_of_support_subset Finset.Subset.rfl _ (fun _ _ ↦ pow_zero _)]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi)
          (by rw [evalZeroCoordVec_self, zero_pow hdi])
      rw [hprod, map_zero, smul_zero]

/-- Evaluating `f` at `X i = 0` preserves the constant coefficient. -/
@[simp] theorem constantCoeff_evalZeroCoord (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    PowerSeries.constantCoeff (evalZeroCoord i f) = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalZeroCoord, Finsupp.single_zero,
    coeff_zero_eq_constantCoeff_apply]

/-- **Coordinate decomposition**: `f = (evalZeroCoord i f).subst (X (otherCoord i)) + X i * h`. -/
theorem exists_eq_evalZeroCoord_add_X_mul (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    ∃ h : MvPowerSeries (Fin 2) R, f = (evalZeroCoord i f).subst (X (otherCoord i)) + X i * h := by
  have hdvd : X i ∣ f - (evalZeroCoord i f).subst (X (otherCoord i)) := by
    rw [X_dvd_iff]; intro m hm
    have hm_eq := eq_single_otherCoord_of_apply_eq_zero hm
    rw [map_sub, PowerSeries.coeff_subst_single, ite_eq_left hm_eq, coeff_evalZeroCoord, ← hm_eq,
      sub_self]
  exact hdvd.imp fun _ hh ↦ eq_add_of_sub_eq' hh

/-- `X i` divides `f` in `MvPowerSeries (Fin 2) R` if and only if `evalZeroCoord i f = 0`. -/
theorem X_dvd_iff_evalZeroCoord_eq_zero (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    X i ∣ f ↔ evalZeroCoord i f = 0 := by
  rw [X_dvd_iff, PowerSeries.ext_iff]
  refine ⟨fun h n ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [coeff_evalZeroCoord, map_zero]
    exact h _ (Finsupp.single_eq_of_ne (otherCoord_ne_self i).symm)
  · have hm_eq := eq_single_otherCoord_of_apply_eq_zero hm
    have hn := h (m (otherCoord i)); rwa [coeff_evalZeroCoord, map_zero, ← hm_eq] at hn

/-- Evaluating at `X i = 0` after `partialPowAlgHom i q hq` leaves `evalZeroCoord i f` unchanged. -/
@[simp] theorem evalZeroCoord_partialPowAlgHom_self (i : Fin 2) {q : ℕ} (hq : q ≠ 0)
    (f : MvPowerSeries (Fin 2) R) :
    evalZeroCoord i (partialPowAlgHom i q hq f) = evalZeroCoord i f := by
  rw [evalZeroCoord_def, partialPowAlgHom_def, substAlgHom_comp_substAlgHom_apply,
    substAlgHom_apply, substAlgHom_apply]
  refine congrArg (fun g : Fin 2 → PowerSeries R ↦ subst g f) (funext fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj
    rw [partialPowVec_self, evalZeroCoordVec_self, map_pow, substAlgHom_X, evalZeroCoordVec_self,
      zero_pow hq]
  · rw [partialPowVec_of_ne q hj, substAlgHom_X]

/-- Evaluating at `X (otherCoord i) = 0` after `partialPowAlgHom i q hq` substitutes `X ^ q`. -/
theorem evalZeroCoord_partialPowAlgHom_other (i : Fin 2) {q : ℕ} (hq : q ≠ 0)
    (f : MvPowerSeries (Fin 2) R) :
    evalZeroCoord (otherCoord i) (partialPowAlgHom i q hq f) =
      (evalZeroCoord (otherCoord i) f).subst (PowerSeries.X ^ q) := by
  obtain ⟨h, hf⟩ := exists_eq_evalZeroCoord_add_X_mul (otherCoord i) f
  rw [otherCoord_otherCoord] at hf
  have hpow : PowerSeries.HasSubst ((X (R := R) i) ^ q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_pow, constantCoeff_X, zero_pow hq])
  conv_lhs => rw [hf]
  rw [map_add, map_mul, map_add, map_mul, partialPowAlgHom_X_other, evalZeroCoord_X_self,
    zero_mul, add_zero, partialPowAlgHom_def,
    substAlgHom_powerSeries_subst _ (PowerSeries.HasSubst.X i), substAlgHom_X, partialPowVec_self,
    evalZeroCoord_def, substAlgHom_powerSeries_subst _ hpow, map_pow, substAlgHom_X,
    evalZeroCoordVec_of_ne (otherCoord_ne_self i).symm]

end CommRing

end MvPowerSeries

/-! ### 2. Univariate substitution order, branch intersection multiplicity, and asymptotics -/

namespace PowerSeries

section Domain

variable {R : Type*} [CommRing R]

private lemma subst_eq_pow_mul_divXPowOrder {φ ψ : PowerSeries R} (hψ0 : ψ.constantCoeff = 0)
    (hφ : φ ≠ 0) :
    (φ.subst ψ : PowerSeries R) = ψ ^ φ.order.toNat * (φ.divXPowOrder.subst ψ) ∧
      PowerSeries.constantCoeff (φ.divXPowOrder.subst ψ : PowerSeries R) ≠ 0 := by
  have hsub : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := φ)]
    rw [subst_mul hsub, subst_pow hsub, subst_X hsub]
  · rw [PowerSeries.constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hψ0 φ.divXPowOrder,
      Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_divXPowOrder]
    exact coeff_order hφ

variable [IsDomain R]

/-- Over an integral domain `R`, `φ.subst ψ ≠ 0` when `ψ.constantCoeff = 0` and `φ, ψ ≠ 0`. -/
theorem subst_ne_zero {φ ψ : PowerSeries R} (hψ0 : ψ.constantCoeff = 0) (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) : (φ.subst ψ : PowerSeries R) ≠ 0 := by
  obtain ⟨hdecomp, hc⟩ := subst_eq_pow_mul_divXPowOrder hψ0 hφ; rw [hdecomp]
  exact mul_ne_zero (pow_ne_zero _ hψ) fun h0 ↦ hc (by rw [h0, map_zero])

/-- Over an integral domain `R`, `order (φ.subst ψ) = φ.order * ψ.order` when `φ ≠ 0` and
`ψ.constantCoeff = 0`. -/
theorem order_subst_eq_mul {φ ψ : PowerSeries R} (hψ0 : ψ.constantCoeff = 0) (hφ : φ ≠ 0) :
    PowerSeries.order (φ.subst ψ : PowerSeries R) = φ.order * ψ.order := by
  obtain ⟨hdecomp, hc⟩ := subst_eq_pow_mul_divXPowOrder hψ0 hφ
  have hord : PowerSeries.order (φ.divXPowOrder.subst ψ : PowerSeries R) = 0 :=
    not_ne_iff.mp (mt order_ne_zero_iff_constCoeff_eq_zero.mp hc)
  rw [hdecomp, order_mul, order_pow, hord, add_zero, nsmul_eq_mul, coe_toNat_order hφ]

/-- Over an integral domain `R`, `(order (φ.subst ψ)).toNat = φ.order.toNat * ψ.order.toNat` when
`ψ.constantCoeff = 0` and `φ, ψ ≠ 0`. -/
theorem order_toNat_subst {φ ψ : PowerSeries R} (hψ0 : ψ.constantCoeff = 0) (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) :
    (PowerSeries.order (φ.subst ψ : PowerSeries R)).toNat = φ.order.toNat * ψ.order.toNat := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_toNat_order (subst_ne_zero hψ0 hφ hψ),
    order_subst_eq_mul hψ0 hφ, Nat.cast_mul, coe_toNat_order hφ, coe_toNat_order hψ]

end Domain

end PowerSeries

namespace MvPowerSeries

section Field

variable {k : Type*} [Field k]

/-- Branch pullback intersection multiplicity `dim_k(k⟦t⟧ / ⟨γ*(f)⟩) ∈ ℕ` along `γ` (`γ(0) = 0`). -/
noncomputable def branchIntersectionMult (f : MvPowerSeries (Fin 2) k)
    {γ : Fin 2 → PowerSeries k} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) : ℕ :=
  Module.finrank k (PowerSeries k ⧸ Ideal.span {branchPullbackAlgHom hγ f})

theorem branchIntersectionMult_def (f : MvPowerSeries (Fin 2) k) {γ : Fin 2 → PowerSeries k}
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    branchIntersectionMult f hγ =
      Module.finrank k (PowerSeries k ⧸ Ideal.span {branchPullbackAlgHom hγ f}) := rfl

/-- Whenever `branchPullbackAlgHom hγ f ≠ 0`, `k⟦t⟧ / ⟨γ*(f)⟩` is finite-dimensional over `k`. -/
theorem finiteDimensional_quotient_branchPullback {f : MvPowerSeries (Fin 2) k}
    {γ : Fin 2 → PowerSeries k} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (hf : branchPullbackAlgHom hγ f ≠ 0) :
    FiniteDimensional k (PowerSeries k ⧸ Ideal.span {branchPullbackAlgHom hγ f}) :=
  PowerSeries.finiteDimensional_quotient_span_singleton hf

/-- Whenever `branchPullbackAlgHom hγ f ≠ 0`, `branchIntersectionMult f hγ` equals
`(branchPullbackAlgHom hγ f).order.toNat`. -/
theorem branchIntersectionMult_eq_order_toNat {f : MvPowerSeries (Fin 2) k}
    {γ : Fin 2 → PowerSeries k} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (hf : branchPullbackAlgHom hγ f ≠ 0) :
    branchIntersectionMult f hγ = (PowerSeries.order (branchPullbackAlgHom hγ f)).toNat :=
  PowerSeries.finrank_quotient_span_singleton hf

/-- **Halphen bridge**: for a primitive branch parametrization `γ` of `g` and `f` with `γ*(f) ≠ 0`,
`branchIntersectionMult f = dim_k(k⟦X₀, X₁⟧ / ⟨g, f⟩)`. -/
theorem IsPrimitiveBranchParam.branchIntersectionMult_eq_finrank_quotient_span_pair
    {g f : MvPowerSeries (Fin 2) k} {γ : Fin 2 → PowerSeries k}
    (hγ : IsPrimitiveBranchParam g γ) (hf : branchPullbackAlgHom hγ.constantCoeff_zero f ≠ 0) :
    branchIntersectionMult f hγ.constantCoeff_zero =
      Module.finrank k (MvPowerSeries (Fin 2) k ⧸ Ideal.span {g, f}) := by
  have hsub : subst γ f ≠ 0 := by
    rwa [← substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) f]
  rw [branchIntersectionMult_eq_order_toNat hγ.constantCoeff_zero hf,
    substAlgHom_apply (hasSubst_of_branchParam hγ.constantCoeff_zero) f,
    hγ.finrank_quotient_span_pair hsub]

private lemma one_le_order_toNat_of_constCoeff_zero {φ : PowerSeries k}
    (h0 : φ.constantCoeff = 0) (hne : φ ≠ 0) : 1 ≤ φ.order.toNat := by
  have h1 : (1 : ℕ∞) ≤ φ.order := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr h0
  rw [← PowerSeries.coe_toNat_order hne] at h1; exact Nat.cast_le.mp h1

section BranchAsymptotics

variable {f : MvPowerSeries (Fin 2) k} {i : Fin 2} {γ : Fin 2 → PowerSeries k}

private lemma order_branchPullback_partialPow_eq_of_lt
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hlt : (PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat < q * (PowerSeries.order (γ i)).toNat) :
    PowerSeries.order (branchPullbackAlgHom hγ (partialPowAlgHom i q hq f)) =
      (((PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat : ℕ) : ℕ∞) := by
  obtain ⟨h, hf⟩ := exists_eq_evalZeroCoord_add_X_mul i f
  let t₁ : PowerSeries k := (evalZeroCoord i f).subst (γ (otherCoord i))
  let t₂ : PowerSeries k := (γ i) ^ q * branchPullbackAlgHom hγ (partialPowAlgHom i q hq h)
  have hpull : branchPullbackAlgHom hγ (partialPowAlgHom i q hq f) = t₁ + t₂ := by
    conv_lhs => rw [hf]
    rw [map_add, map_mul, map_add, map_mul, partialPowAlgHom_X_self, map_pow,
      substAlgHom_X (hasSubst_of_branchParam hγ) i, partialPowAlgHom_def,
      substAlgHom_powerSeries_subst _ (PowerSeries.HasSubst.X (S := k) (otherCoord i)),
      substAlgHom_X, partialPowVec_other,
      substAlgHom_powerSeries_subst (hasSubst_of_branchParam hγ)
        (PowerSeries.HasSubst.X (S := k) (otherCoord i)),
      substAlgHom_X (hasSubst_of_branchParam hγ) (otherCoord i), ← partialPowAlgHom_def]
  have hφ : evalZeroCoord i f ≠ 0 := mt (X_dvd_iff_evalZeroCoord_eq_zero i f).mpr hndvd
  have ht₁_ord : PowerSeries.order t₁ =
      (((PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat : ℕ) : ℕ∞) := by
    rw [← PowerSeries.coe_toNat_order (PowerSeries.subst_ne_zero (hγ (otherCoord i)) hφ hγ_other),
      PowerSeries.order_toNat_subst (hγ (otherCoord i)) hφ hγ_other]
  have ht₂_ord : ((q * (PowerSeries.order (γ i)).toNat : ℕ) : ℕ∞) ≤ PowerSeries.order t₂ := by
    calc ((q * (PowerSeries.order (γ i)).toNat : ℕ) : ℕ∞)
        = q • PowerSeries.order (γ i) := by
          rw [nsmul_eq_mul, Nat.cast_mul, PowerSeries.coe_toNat_order hγ_self]
      _ = PowerSeries.order ((γ i) ^ q) := (PowerSeries.order_pow (γ i) q).symm
      _ ≤ PowerSeries.order ((γ i) ^ q) + PowerSeries.order _ := le_self_add
      _ ≤ PowerSeries.order t₂ := PowerSeries.le_order_mul _ _
  have hlt_enat : PowerSeries.order t₁ < PowerSeries.order t₂ :=
    ht₁_ord ▸ lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ht₂_ord
  rw [hpull, PowerSeries.order_add_of_order_ne t₁ t₂ hlt_enat.ne, inf_eq_left.mpr hlt_enat.le,
    ht₁_ord]

/-- **Transverse Stabilization (non-vanishing)**: `branchPullbackAlgHom` is nonzero whenever
`ord(evalZeroCoord i f) * ord(γ (otherCoord i)) < q * ord(γ i)`. -/
theorem branchPullbackAlgHom_partialPow_ne_zero_of_lt
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hlt : (PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat < q * (PowerSeries.order (γ i)).toNat) :
    branchPullbackAlgHom hγ (partialPowAlgHom i q hq f) ≠ 0 :=
  PowerSeries.order_eq_top.not.mp <| by
    rw [order_branchPullback_partialPow_eq_of_lt hγ hndvd hγ_self hγ_other hq hlt]
    exact ENat.natCast_ne_top _

/-- **Stabilization Theorem (transverse branch)**: when `¬ (X i ∣ f)` and `γ i, γ (otherCoord i)`
are nonzero, `branchIntersectionMult = ord(evalZeroCoord i f) * ord(γ (otherCoord i))` for all `q`
with `ord(evalZeroCoord i f) * ord(γ (otherCoord i)) < q * ord(γ i)`. -/
theorem branchIntersectionMult_partialPow_eq_of_lt
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hlt : (PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat < q * (PowerSeries.order (γ i)).toNat) :
    branchIntersectionMult (partialPowAlgHom i q hq f) hγ =
      (PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat := by
  rw [branchIntersectionMult_eq_order_toNat hγ
      (branchPullbackAlgHom_partialPow_ne_zero_of_lt hγ hndvd hγ_self hγ_other hq hlt),
    order_branchPullback_partialPow_eq_of_lt hγ hndvd hγ_self hγ_other hq hlt, ENat.toNat_natCast]

/-- **Eventual constancy of transverse branch intersection multiplicity** as `q → ∞`. -/
theorem branchIntersectionMult_partialPow_eventually_eq
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ hq : q ≠ 0,
      branchIntersectionMult (partialPowAlgHom i q hq f) hγ =
        (PowerSeries.order (evalZeroCoord i f)).toNat *
          (PowerSeries.order (γ (otherCoord i))).toNat := by
  have hk_pos := one_le_order_toNat_of_constCoeff_zero (hγ i) hγ_self
  let N := (PowerSeries.order (evalZeroCoord i f)).toNat *
      (PowerSeries.order (γ (otherCoord i))).toNat + 1
  refine Filter.eventually_atTop.mpr ⟨N, fun q hqN hq ↦
    branchIntersectionMult_partialPow_eq_of_lt hγ hndvd hγ_self hγ_other hq ?_⟩
  calc (PowerSeries.order (evalZeroCoord i f)).toNat *
        (PowerSeries.order (γ (otherCoord i))).toNat < N := Nat.lt_succ_self _
    _ ≤ q := hqN
    _ = q * 1 := (Nat.mul_one q).symm
    _ ≤ q * (PowerSeries.order (γ i)).toNat := Nat.mul_le_mul_left q hk_pos

/-- **Eventual constancy along any diverging exponent sequence** `q : ℕ → ℕ` (`∀ n, q n ≠ 0`). -/
theorem branchIntersectionMult_partialPow_seq_eventually_eq
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) {q : ℕ → ℕ} (hq : ∀ n, q n ≠ 0)
    (htend : Filter.Tendsto q Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      branchIntersectionMult (partialPowAlgHom i (q n) (hq n) f) hγ =
        (PowerSeries.order (evalZeroCoord i f)).toNat *
          (PowerSeries.order (γ (otherCoord i))).toNat :=
  (htend.eventually
    (branchIntersectionMult_partialPow_eventually_eq hγ hndvd hγ_self hγ_other)).mono
    fun n hn ↦ hn (hq n)

/-- **Uniform boundedness over all `q ≥ 1` (transverse branch)**. -/
theorem bddAbove_range_branchIntersectionMult_partialPow
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) :
    BddAbove (Set.range fun n : ℕ ↦
      branchIntersectionMult (partialPowAlgHom i (n + 1) (Nat.succ_ne_zero n) f) hγ) := by
  let g : ℕ → ℕ := fun n ↦
    branchIntersectionMult (partialPowAlgHom i (n + 1) (Nat.succ_ne_zero n) f) hγ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    branchIntersectionMult_partialPow_seq_eventually_eq hγ hndvd hγ_self hγ_other
      (q := fun n ↦ n + 1) (fun n ↦ Nat.succ_ne_zero n) (Filter.tendsto_add_atTop_nat 1)
  let S : Finset ℕ := insert ((PowerSeries.order (evalZeroCoord i f)).toNat *
      (PowerSeries.order (γ (otherCoord i))).toNat) ((Finset.range N).image g)
  refine ⟨S.sup id, ?_⟩; rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Finset.le_sup (f := id)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_range.mpr hn)))
  · change g n ≤ S.sup id; rw [show g n = _ from hN n (le_of_not_gt hn)]
    exact Finset.le_sup (f := id) (Finset.mem_insert_self _ _)

/-- **Uniform boundedness along any nonzero sequence** `q : ℕ → ℕ` (`∀ n, q n ≠ 0`). -/
theorem bddAbove_range_branchIntersectionMult_partialPow_seq
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X i ∣ f) (hγ_self : γ i ≠ 0)
    (hγ_other : γ (otherCoord i) ≠ 0) {q : ℕ → ℕ} (hq : ∀ n, q n ≠ 0) :
    BddAbove (Set.range fun n : ℕ ↦
      branchIntersectionMult (partialPowAlgHom i (q n) (hq n) f) hγ) := by
  refine (bddAbove_range_branchIntersectionMult_partialPow hγ hndvd hγ_self hγ_other).mono ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hq n); exact ⟨m, by simp only [hm]⟩

private lemma branchPullback_partialPow_eq_subst_of_coord_eq_zero {q : ℕ} (hq : q ≠ 0)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hγ_zero : γ (otherCoord i) = 0) :
    branchPullbackAlgHom hγ (partialPowAlgHom i q hq f) =
      ((evalZeroCoord (otherCoord i) f).subst ((γ i) ^ q) : PowerSeries k) := by
  obtain ⟨h, hf⟩ := exists_eq_evalZeroCoord_add_X_mul (otherCoord i) f
  rw [otherCoord_otherCoord] at hf
  have hpow : PowerSeries.HasSubst ((X (R := k) i) ^ q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_pow, constantCoeff_X, zero_pow hq])
  conv_lhs => rw [hf]
  rw [map_add, map_mul, map_add, map_mul, partialPowAlgHom_X_other,
    substAlgHom_X (hasSubst_of_branchParam hγ) (otherCoord i), hγ_zero, zero_mul, add_zero,
    partialPowAlgHom_def, substAlgHom_powerSeries_subst _ (PowerSeries.HasSubst.X (S := k) i),
    substAlgHom_X, partialPowVec_self,
    substAlgHom_powerSeries_subst (hasSubst_of_branchParam hγ) hpow, map_pow,
    substAlgHom_X (hasSubst_of_branchParam hγ) i]

/-- **Coordinate-Axis Pullback (non-vanishing)** when `¬ (X (otherCoord i) ∣ f)`,
`γ (otherCoord i) = 0`, and `γ i ≠ 0`. -/
theorem branchPullbackAlgHom_partialPow_ne_zero_of_coord_eq_zero
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X (otherCoord i) ∣ f)
    (hγ_zero : γ (otherCoord i) = 0) (hγ_ne : γ i ≠ 0) {q : ℕ} (hq : q ≠ 0) :
    branchPullbackAlgHom hγ (partialPowAlgHom i q hq f) ≠ 0 := by
  rw [branchPullback_partialPow_eq_subst_of_coord_eq_zero hq hγ hγ_zero]
  exact PowerSeries.subst_ne_zero (by rw [map_pow, hγ i, zero_pow hq])
    (mt (X_dvd_iff_evalZeroCoord_eq_zero (otherCoord i) f).mpr hndvd) (pow_ne_zero q hγ_ne)

/-- **Linear Divergence Theorem (exact formula)**: when `¬ (X (otherCoord i) ∣ f)`,
`γ (otherCoord i) = 0`, and `γ i ≠ 0`, `branchIntersectionMult = q * ord(evalZeroCoord) * ord(γ i)`.
-/
theorem branchIntersectionMult_partialPow_of_coord_eq_zero
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X (otherCoord i) ∣ f)
    (hγ_zero : γ (otherCoord i) = 0) (hγ_ne : γ i ≠ 0) {q : ℕ} (hq : q ≠ 0) :
    branchIntersectionMult (partialPowAlgHom i q hq f) hγ =
      q * (PowerSeries.order (evalZeroCoord (otherCoord i) f)).toNat *
        (PowerSeries.order (γ i)).toNat := by
  have hne := branchPullbackAlgHom_partialPow_ne_zero_of_coord_eq_zero hγ hndvd hγ_zero hγ_ne hq
  have hφ := mt (X_dvd_iff_evalZeroCoord_eq_zero (otherCoord i) f).mpr hndvd
  have hψ0 : PowerSeries.constantCoeff ((γ i) ^ q) = 0 := by rw [map_pow, hγ i, zero_pow hq]
  rw [branchIntersectionMult_eq_order_toNat hγ hne,
    branchPullback_partialPow_eq_subst_of_coord_eq_zero hq hγ hγ_zero,
    PowerSeries.order_toNat_subst hψ0 hφ (pow_ne_zero q hγ_ne), PowerSeries.order_pow,
    nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast]; ring

/-- **Linear Divergence Theorem (asymptotic divergence)**: when `f.constantCoeff = 0`,
`¬ (X (otherCoord i) ∣ f)`, `γ (otherCoord i) = 0`, and `γ i ≠ 0`, `branchIntersectionMult`
diverges to `∞` along any `q : ℕ → ℕ` (`∀ n, q n ≠ 0`) tending to `∞`. -/
theorem tendsto_branchIntersectionMult_partialPow_atTop
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hndvd : ¬ X (otherCoord i) ∣ f)
    (hγ_zero : γ (otherCoord i) = 0) (hγ_ne : γ i ≠ 0) (hf0 : f.constantCoeff = 0)
    {q : ℕ → ℕ} (hq : ∀ n, q n ≠ 0) (htend : Filter.Tendsto q Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ branchIntersectionMult (partialPowAlgHom i (q n) (hq n) f) hγ)
      Filter.atTop Filter.atTop := by
  have hφ := mt (X_dvd_iff_evalZeroCoord_eq_zero (otherCoord i) f).mpr hndvd
  have hφ0 : PowerSeries.constantCoeff (evalZeroCoord (otherCoord i) f) = 0 := by
    rw [constantCoeff_evalZeroCoord, hf0]
  have he_pos := one_le_order_toNat_of_constCoeff_zero hφ0 hφ
  have hk_pos := one_le_order_toNat_of_constCoeff_zero (hγ i) hγ_ne
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) htend
  rw [branchIntersectionMult_partialPow_of_coord_eq_zero hγ hndvd hγ_zero hγ_ne (hq n)]
  calc q n = q n * 1 * 1 := by ring
    _ ≤ q n * (PowerSeries.order (evalZeroCoord (otherCoord i) f)).toNat *
          (PowerSeries.order (γ i)).toNat :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (q n) he_pos) hk_pos

end BranchAsymptotics

/-- Along `evalZeroCoordVec i` (`X_i = 0`), if `¬ (X i ∣ f)`, `branchIntersectionMult` equals
`(evalZeroCoord i f).order.toNat`. -/
theorem branchIntersectionMult_evalZeroCoordVec_eq_order_toNat {f : MvPowerSeries (Fin 2) k}
    {i : Fin 2} (hndvd : ¬ X i ∣ f) :
    branchIntersectionMult f (constantCoeff_evalZeroCoordVec i) =
      (PowerSeries.order (evalZeroCoord i f)).toNat :=
  branchIntersectionMult_eq_order_toNat (constantCoeff_evalZeroCoordVec i)
    (mt (X_dvd_iff_evalZeroCoord_eq_zero i f).mpr hndvd)

/-- **Exact Coordinate-Axis Invariance**: along `evalZeroCoordVec i`, `partialPowAlgHom i q hq`
preserves `branchIntersectionMult`. -/
@[simp] theorem branchIntersectionMult_partialPow_evalZeroCoordVec_self
    (f : MvPowerSeries (Fin 2) k) (i : Fin 2) {q : ℕ} (hq : q ≠ 0) :
    branchIntersectionMult (partialPowAlgHom i q hq f) (constantCoeff_evalZeroCoordVec i) =
      branchIntersectionMult f (constantCoeff_evalZeroCoordVec i) := by
  rw [branchIntersectionMult_def, branchIntersectionMult_def]
  change Module.finrank k (PowerSeries k ⧸ Ideal.span {evalZeroCoord i (partialPowAlgHom i q hq f)})
    = Module.finrank k (PowerSeries k ⧸ Ideal.span {evalZeroCoord i f})
  rw [evalZeroCoord_partialPowAlgHom_self i hq f]

/-- **Exact Coordinate-Axis Scaling**: along `evalZeroCoordVec (otherCoord i)`, if
`¬ (X (otherCoord i) ∣ f)`, `partialPowAlgHom i q hq` multiplies `branchIntersectionMult` by `q`. -/
theorem branchIntersectionMult_partialPow_evalZeroCoordVec_other {f : MvPowerSeries (Fin 2) k}
    {i : Fin 2} (hndvd : ¬ X (otherCoord i) ∣ f) {q : ℕ} (hq : q ≠ 0) :
    branchIntersectionMult (partialPowAlgHom i q hq f)
        (constantCoeff_evalZeroCoordVec (otherCoord i)) =
      q * branchIntersectionMult f (constantCoeff_evalZeroCoordVec (otherCoord i)) := by
  have hX : evalZeroCoordVec (R := k) (otherCoord i) i = PowerSeries.X :=
    evalZeroCoordVec_of_ne (otherCoord_ne_self i).symm
  rw [branchIntersectionMult_partialPow_of_coord_eq_zero
      (constantCoeff_evalZeroCoordVec (otherCoord i)) hndvd (evalZeroCoordVec_self _)
      (hX ▸ PowerSeries.X_ne_zero) hq,
    hX, PowerSeries.order_X, ENat.toNat_one, mul_one,
    branchIntersectionMult_evalZeroCoordVec_eq_order_toNat hndvd]

/-- **Concrete `[Nontrivial]` witness over `ZMod p`**: for `f = X 0 + X 1` over `ZMod p`, under
`partialPowAlgHom 0 q hq`, `branchIntersectionMult` stabilizes at `1` along `![X, X]` (`q ≥ 2`),
stays `1` along `![0, X]`, and equals `q` along `![X, 0]`. -/
theorem exists_partialPow_stabilization_and_divergence_zmod (p : ℕ) [Fact p.Prime] :
    let f : MvPowerSeries (Fin 2) (ZMod p) := X 0 + X 1
    let γ_diag : Fin 2 → PowerSeries (ZMod p) := ![PowerSeries.X, PowerSeries.X]
    ∃ hγ_diag : ∀ j, PowerSeries.constantCoeff (γ_diag j) = 0,
      Nontrivial (MvPowerSeries (Fin 2) (ZMod p)) ∧
      (∀ (q : ℕ) (hq : q ≠ 0), 2 ≤ q →
        branchIntersectionMult (partialPowAlgHom 0 q hq f) hγ_diag = 1) ∧
      (∀ (q : ℕ) (hq : q ≠ 0), branchIntersectionMult (partialPowAlgHom 0 q hq f)
        (constantCoeff_evalZeroCoordVec 0) = 1) ∧
      (∀ (q : ℕ) (hq : q ≠ 0), branchIntersectionMult (partialPowAlgHom 0 q hq f)
        (constantCoeff_evalZeroCoordVec 1) = q) := by
  intro f γ_diag
  have hγ_diag : ∀ j, PowerSeries.constantCoeff (γ_diag j) = 0 := fun j ↦ by
    fin_cases j <;> simp [γ_diag]
  have hev0 : evalZeroCoord 0 f = PowerSeries.X := by
    change evalZeroCoord 0 (X 0 + X (otherCoord 0)) = PowerSeries.X
    rw [map_add, evalZeroCoord_X_self, evalZeroCoord_X_other, zero_add]
  have hev1 : evalZeroCoord 1 f = PowerSeries.X := by
    change evalZeroCoord 1 (X (otherCoord 1) + X 1) = PowerSeries.X
    rw [map_add, evalZeroCoord_X_other, evalZeroCoord_X_self, add_zero]
  have hndvd0 : ¬ X 0 ∣ f := by
    rw [X_dvd_iff_evalZeroCoord_eq_zero, hev0]; exact PowerSeries.X_ne_zero
  have hndvd1 : ¬ X 1 ∣ f := by
    rw [X_dvd_iff_evalZeroCoord_eq_zero, hev1]; exact PowerSeries.X_ne_zero
  refine ⟨hγ_diag, inferInstance, fun q hq hq2 ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hlt : (PowerSeries.order (evalZeroCoord 0 f)).toNat *
        (PowerSeries.order (γ_diag (otherCoord 0))).toNat <
        q * (PowerSeries.order (γ_diag 0)).toNat := by simp [hev0, γ_diag]; omega
    simpa [hev0, γ_diag] using branchIntersectionMult_partialPow_eq_of_lt hγ_diag hndvd0
      (by simp [γ_diag]) (by simp [γ_diag]) hq hlt
  · rw [branchIntersectionMult_partialPow_evalZeroCoordVec_self f 0 hq,
      branchIntersectionMult_evalZeroCoordVec_eq_order_toNat hndvd0, hev0, PowerSeries.order_X,
      ENat.toNat_one]
  · simpa [otherCoord_zero, branchIntersectionMult_evalZeroCoordVec_eq_order_toNat hndvd1, hev1]
      using branchIntersectionMult_partialPow_evalZeroCoordVec_other (i := 0) hndvd1 hq

end Field

end MvPowerSeries

/-! ### 3. Scheme-level partial Frobenius factorizations and fiber-product realizations -/

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {X : Scheme.{u}}

/-- Iterates of commuting scheme endomorphisms commute. -/
theorem iterateHom_comm {f g : X ⟶ X} (hcomm : f ≫ g = g ≫ f) (m n : ℕ) :
    f.iterateHom m ≫ g.iterateHom n = g.iterateHom n ≫ f.iterateHom m :=
  have hc : Commute (End.of g) (End.of f) := End.ext hcomm
  congrArg End.asHom (hc.pow_pow n m)

/-- If `f ≫ g = g ≫ f`, then `(f ≫ g).iterateHom n = f.iterateHom n ≫ g.iterateHom n`. -/
theorem comp_iterateHom_of_comm {f g : X ⟶ X} (hcomm : f ≫ g = g ≫ f) (n : ℕ) :
    (f ≫ g).iterateHom n = f.iterateHom n ≫ g.iterateHom n :=
  have hc : Commute (End.of g) (End.of f) := End.ext hcomm
  congrArg End.asHom (hc.mul_pow n)

end Hom

section PartialFrobenius

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- The `n`-th categorical iterate of `X.iterateFrobenius p hX a` is
`X.iterateFrobenius p hX (a * n)`. -/
@[simp] theorem iterateFrobenius_iterateHom (hX : (p : Γ(X, ⊤)) = 0) (a n : ℕ) :
    (X.iterateFrobenius p hX a).iterateHom n = X.iterateFrobenius p hX (a * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Hom.iterateHom_succ, ih, ← iterateFrobenius_add, Nat.mul_succ]

/-- Two endomorphisms `π₁, π₂ : X ⟶ X` form an **order-`a` partial Frobenius factorization** on `X`
(`hX : (p : Γ(X, ⊤)) = 0`) if `π₁ ≫ π₂ = X.iterateFrobenius p hX a` and
`π₂ ≫ π₁ = X.iterateFrobenius p hX a`. -/
def IsPartialFrobeniusFactorization (hX : (p : Γ(X, ⊤)) = 0) (a : ℕ) (π₁ π₂ : X ⟶ X) : Prop :=
  π₁ ≫ π₂ = X.iterateFrobenius p hX a ∧ π₂ ≫ π₁ = X.iterateFrobenius p hX a

theorem isPartialFrobeniusFactorization_def (hX : (p : Γ(X, ⊤)) = 0) (a : ℕ) (π₁ π₂ : X ⟶ X) :
    IsPartialFrobeniusFactorization hX a π₁ π₂ =
      (π₁ ≫ π₂ = X.iterateFrobenius p hX a ∧ π₂ ≫ π₁ = X.iterateFrobenius p hX a) := rfl
@[simp, grind =]
theorem isPartialFrobeniusFactorization_iff {hX : (p : Γ(X, ⊤)) = 0} {a : ℕ} {π₁ π₂ : X ⟶ X} :
    IsPartialFrobeniusFactorization hX a π₁ π₂ ↔
      π₁ ≫ π₂ = X.iterateFrobenius p hX a ∧ π₂ ≫ π₁ = X.iterateFrobenius p hX a := Iff.rfl

namespace IsPartialFrobeniusFactorization

variable {hX : (p : Γ(X, ⊤)) = 0} {a : ℕ} {π₁ π₂ : X ⟶ X}

/-- Symmetry of partial Frobenius factorizations. -/
theorem symm (h : IsPartialFrobeniusFactorization hX a π₁ π₂) :
    IsPartialFrobeniusFactorization hX a π₂ π₁ := ⟨h.2, h.1⟩

/-- The two factors of a partial Frobenius factorization commute (`π₁ ≫ π₂ = π₂ ≫ π₁`). -/
theorem comm (h : IsPartialFrobeniusFactorization hX a π₁ π₂) : π₁ ≫ π₂ = π₂ ≫ π₁ :=
  h.1.trans h.2.symm

/-- `(π₁.iterateHom n, π₂.iterateHom n)` is an order-`(a * n)` partial Frobenius factorization. -/
theorem iterate (h : IsPartialFrobeniusFactorization hX a π₁ π₂) (n : ℕ) :
    IsPartialFrobeniusFactorization hX (a * n) (π₁.iterateHom n) (π₂.iterateHom n) :=
  ⟨by rw [← Hom.comp_iterateHom_of_comm h.comm n, h.1, iterateFrobenius_iterateHom],
   by rw [← Hom.comp_iterateHom_of_comm h.comm.symm n, h.2, iterateFrobenius_iterateHom]⟩

/-- The left factor `π₁` is an integral universal homeomorphism. -/
theorem isUniversalHomeomorphism_left (h : IsPartialFrobeniusFactorization hX a π₁ π₂) :
    IsUniversalHomeomorphism π₁ :=
  isUniversalHomeomorphism_of_comp_eq_iterateFrobenius π₂ hX a h.1 h.2

/-- The right factor `π₂` is an integral universal homeomorphism. -/
theorem isUniversalHomeomorphism_right (h : IsPartialFrobeniusFactorization hX a π₁ π₂) :
    IsUniversalHomeomorphism π₂ := h.symm.isUniversalHomeomorphism_left

/-- Every iterate `π₁.iterateHom n` is an integral universal homeomorphism. -/
theorem isUniversalHomeomorphism_iterate_left (h : IsPartialFrobeniusFactorization hX a π₁ π₂)
    (n : ℕ) : IsUniversalHomeomorphism (π₁.iterateHom n) :=
  (h.iterate n).isUniversalHomeomorphism_left

/-- Every iterate `π₂.iterateHom n` is an integral universal homeomorphism. -/
theorem isUniversalHomeomorphism_iterate_right (h : IsPartialFrobeniusFactorization hX a π₁ π₂)
    (n : ℕ) : IsUniversalHomeomorphism (π₂.iterateHom n) :=
  (h.iterate n).isUniversalHomeomorphism_right

@[simp] theorem apply_right_left (h : IsPartialFrobeniusFactorization hX a π₁ π₂) (x : X) :
    π₂ (π₁ x) = x := by rw [← Hom.comp_apply, h.1, iterateFrobenius_apply]
@[simp] theorem apply_left_right (h : IsPartialFrobeniusFactorization hX a π₁ π₂) (x : X) :
    π₁ (π₂ x) = x := h.symm.apply_right_left x

/-- The left factor `π₁` induces a bijection on the underlying topological points of `X`. -/
theorem bijective_left (h : IsPartialFrobeniusFactorization hX a π₁ π₂) :
    Function.Bijective (⇑π₁ : X → X) :=
  Function.bijective_iff_has_inverse.mpr ⟨⇑π₂, h.apply_right_left, h.apply_left_right⟩

/-- The right factor `π₂` induces a bijection on the underlying topological points of `X`. -/
theorem bijective_right (h : IsPartialFrobeniusFactorization hX a π₁ π₂) :
    Function.Bijective (⇑π₂ : X → X) := h.symm.bijective_left

/-- Every iterate `π₁.iterateHom n` induces a bijection on the underlying points of `X`. -/
theorem bijective_iterate_left (h : IsPartialFrobeniusFactorization hX a π₁ π₂) (n : ℕ) :
    Function.Bijective (⇑(π₁.iterateHom n) : X → X) := (h.iterate n).bijective_left

/-- Every iterate `π₂.iterateHom n` induces a bijection on the underlying points of `X`. -/
theorem bijective_iterate_right (h : IsPartialFrobeniusFactorization hX a π₁ π₂) (n : ℕ) :
    Function.Bijective (⇑(π₂.iterateHom n) : X → X) := (h.iterate n).bijective_right

end IsPartialFrobeniusFactorization

end PartialFrobenius

section FiberProduct

variable {X₁ X₂ S : Scheme.{u}}

section PullbackMaps

variable (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) (p : ℕ) [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0}

/-- Canonical left order-`a` partial Frobenius `F_{X₁}^a ×_{𝟙 S} 𝟙 X₂` on `pullback f₁ f₂`. -/
noncomputable def pullbackIterateFrobeniusLeft {a : ℕ} (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullback f₁ f₂ ⟶ pullback f₁ f₂ :=
  pullback.map f₁ f₂ f₁ f₂ (X₁.iterateFrobenius p (natCast_eq_zero_of_hom f₁ hS) a) (𝟙 X₂) (𝟙 S)
    (by rw [iterateFrobenius_naturality _ hS f₁ a, hF]) (by simp)

theorem pullbackIterateFrobeniusLeft_def {a : ℕ} (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusLeft f₁ f₂ p hF =
      pullback.map f₁ f₂ f₁ f₂
        (X₁.iterateFrobenius p (natCast_eq_zero_of_hom f₁ hS) a) (𝟙 X₂) (𝟙 S)
        (by rw [iterateFrobenius_naturality _ hS f₁ a, hF]) (by simp) := rfl
@[reassoc (attr := simp)] theorem pullbackIterateFrobeniusLeft_fst {a : ℕ}
    (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusLeft f₁ f₂ p hF ≫ pullback.fst f₁ f₂ =
      pullback.fst f₁ f₂ ≫ X₁.iterateFrobenius p (natCast_eq_zero_of_hom f₁ hS) a :=
  pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem pullbackIterateFrobeniusLeft_snd {a : ℕ}
    (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusLeft f₁ f₂ p hF ≫ pullback.snd f₁ f₂ = pullback.snd f₁ f₂ := by
  simp [pullbackIterateFrobeniusLeft]

/-- Canonical right order-`a` partial Frobenius `𝟙 X₁ ×_{𝟙 S} F_{X₂}^a` on `pullback f₁ f₂`. -/
noncomputable def pullbackIterateFrobeniusRight {a : ℕ} (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullback f₁ f₂ ⟶ pullback f₁ f₂ :=
  pullback.map f₁ f₂ f₁ f₂ (𝟙 X₁) (X₂.iterateFrobenius p (natCast_eq_zero_of_hom f₂ hS) a) (𝟙 S)
    (by simp) (by rw [iterateFrobenius_naturality _ hS f₂ a, hF])

theorem pullbackIterateFrobeniusRight_def {a : ℕ} (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusRight f₁ f₂ p hF =
      pullback.map f₁ f₂ f₁ f₂ (𝟙 X₁)
        (X₂.iterateFrobenius p (natCast_eq_zero_of_hom f₂ hS) a) (𝟙 S)
        (by simp) (by rw [iterateFrobenius_naturality _ hS f₂ a, hF]) := rfl
@[reassoc (attr := simp)] theorem pullbackIterateFrobeniusRight_fst {a : ℕ}
    (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusRight f₁ f₂ p hF ≫ pullback.fst f₁ f₂ = pullback.fst f₁ f₂ := by
  simp [pullbackIterateFrobeniusRight]
@[reassoc (attr := simp)] theorem pullbackIterateFrobeniusRight_snd {a : ℕ}
    (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    pullbackIterateFrobeniusRight f₁ f₂ p hF ≫ pullback.snd f₁ f₂ =
      pullback.snd f₁ f₂ ≫ X₂.iterateFrobenius p (natCast_eq_zero_of_hom f₂ hS) a :=
  pullback.lift_snd _ _ _

/-- Canonical left partial Frobenius `F_{X₁} ×_{𝟙 S} 𝟙 X₂` on `pullback f₁ f₂`. -/
noncomputable def pullbackFrobeniusLeft (hF : S.frobenius p hS = 𝟙 S) :
    pullback f₁ f₂ ⟶ pullback f₁ f₂ :=
  pullback.map f₁ f₂ f₁ f₂ (X₁.frobenius p (natCast_eq_zero_of_hom f₁ hS)) (𝟙 X₂) (𝟙 S)
    (by rw [frobenius_naturality _ hS f₁, hF]) (by simp)

theorem pullbackFrobeniusLeft_def (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusLeft f₁ f₂ p hF =
      pullback.map f₁ f₂ f₁ f₂ (X₁.frobenius p (natCast_eq_zero_of_hom f₁ hS)) (𝟙 X₂) (𝟙 S)
        (by rw [frobenius_naturality _ hS f₁, hF]) (by simp) := rfl
@[reassoc (attr := simp)] theorem pullbackFrobeniusLeft_fst (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusLeft f₁ f₂ p hF ≫ pullback.fst f₁ f₂ =
      pullback.fst f₁ f₂ ≫ X₁.frobenius p (natCast_eq_zero_of_hom f₁ hS) :=
  pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem pullbackFrobeniusLeft_snd (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusLeft f₁ f₂ p hF ≫ pullback.snd f₁ f₂ = pullback.snd f₁ f₂ := by
  simp [pullbackFrobeniusLeft]

/-- Canonical right partial Frobenius `𝟙 X₁ ×_{𝟙 S} F_{X₂}` on `pullback f₁ f₂`. -/
noncomputable def pullbackFrobeniusRight (hF : S.frobenius p hS = 𝟙 S) :
    pullback f₁ f₂ ⟶ pullback f₁ f₂ :=
  pullback.map f₁ f₂ f₁ f₂ (𝟙 X₁) (X₂.frobenius p (natCast_eq_zero_of_hom f₂ hS)) (𝟙 S)
    (by simp) (by rw [frobenius_naturality _ hS f₂, hF])

theorem pullbackFrobeniusRight_def (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusRight f₁ f₂ p hF =
      pullback.map f₁ f₂ f₁ f₂ (𝟙 X₁) (X₂.frobenius p (natCast_eq_zero_of_hom f₂ hS)) (𝟙 S)
        (by simp) (by rw [frobenius_naturality _ hS f₂, hF]) := rfl
@[reassoc (attr := simp)] theorem pullbackFrobeniusRight_fst (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusRight f₁ f₂ p hF ≫ pullback.fst f₁ f₂ = pullback.fst f₁ f₂ := by
  simp [pullbackFrobeniusRight]
@[reassoc (attr := simp)] theorem pullbackFrobeniusRight_snd (hF : S.frobenius p hS = 𝟙 S) :
    pullbackFrobeniusRight f₁ f₂ p hF ≫ pullback.snd f₁ f₂ =
      pullback.snd f₁ f₂ ≫ X₂.frobenius p (natCast_eq_zero_of_hom f₂ hS) :=
  pullback.lift_snd _ _ _

end PullbackMaps

/-- **Fiber-product partial Frobenius factorization (general `a`-th iterate)** over `S`. -/
theorem IsPartialFrobeniusFactorization.prod_of_iterateFrobenius_eq_id
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {a : ℕ}
    (hF : S.iterateFrobenius p hS a = 𝟙 S) :
    IsPartialFrobeniusFactorization (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁) hS) a
      (pullbackIterateFrobeniusLeft f₁ f₂ p hF) (pullbackIterateFrobeniusRight f₁ f₂ p hF) := by
  refine ⟨?_, ?_⟩ <;> apply pullback.hom_ext <;>
    simp [iterateFrobenius_pullback f₁ f₂ p hS a]

/-- **Fiber-product partial Frobenius factorization (`a = 1`)** when `S.frobenius p hS = 𝟙 S`. -/
theorem IsPartialFrobeniusFactorization.prod_of_frobenius_eq_id
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0}
    (hF : S.frobenius p hS = 𝟙 S) :
    IsPartialFrobeniusFactorization (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁) hS) 1
      (pullbackFrobeniusLeft f₁ f₂ p hF) (pullbackFrobeniusRight f₁ f₂ p hF) := by
  have hF1 : S.iterateFrobenius p hS 1 = 𝟙 S := by rw [iterateFrobenius_one, hF]
  have hL : pullbackFrobeniusLeft f₁ f₂ p hF = pullbackIterateFrobeniusLeft f₁ f₂ p hF1 := by
    apply pullback.hom_ext <;> simp
  have hR : pullbackFrobeniusRight f₁ f₂ p hF = pullbackIterateFrobeniusRight f₁ f₂ p hF1 := by
    apply pullback.hom_ext <;> simp
  rw [hL, hR]; exact IsPartialFrobeniusFactorization.prod_of_iterateFrobenius_eq_id f₁ f₂ hF1

/-- Over `Spec (.of k)` (`Nat.card k = p ^ a`), `pullback f₁ f₂` admits an order-`a` factorization.
-/
theorem IsPartialFrobeniusFactorization.prod_over_spec_finiteField
    (k : Type u) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a) (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k)) :
    IsPartialFrobeniusFactorization
      (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁) (natCast_spec_eq_zero (.of k))) a
      (pullbackIterateFrobeniusLeft f₁ f₂ p (iterateFrobenius_spec_eq_id k a ha))
      (pullbackIterateFrobeniusRight f₁ f₂ p (iterateFrobenius_spec_eq_id k a ha)) :=
  IsPartialFrobeniusFactorization.prod_of_iterateFrobenius_eq_id f₁ f₂
    (iterateFrobenius_spec_eq_id k a ha)

/-- Over `Spec (.of (ULift.{u} (ZMod p)))`, `pullback f₁ f₂` admits an order-`1` factorization. -/
theorem IsPartialFrobeniusFactorization.prod_over_spec_ulift_zmod {p : ℕ} [Fact p.Prime]
    (f₁ : X₁ ⟶ Spec (.of (ULift.{u} (ZMod p)))) (f₂ : X₂ ⟶ Spec (.of (ULift.{u} (ZMod p)))) :
    IsPartialFrobeniusFactorization
      (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁)
        (natCast_spec_eq_zero (p := p) (.of (ULift.{u} (ZMod p))))) 1
      (pullbackFrobeniusLeft f₁ f₂ p frobenius_spec_zmod)
      (pullbackFrobeniusRight f₁ f₂ p frobenius_spec_zmod) :=
  IsPartialFrobeniusFactorization.prod_of_frobenius_eq_id f₁ f₂ frobenius_spec_zmod

/-- The absolute Frobenius of `Spec (.of (ZMod p))` in `Scheme.{0}` is `𝟙 _`. -/
theorem frobenius_spec_zmod_zero (p : ℕ) [Fact p.Prime] :
    (Spec (.of (ZMod p))).frobenius p (natCast_spec_eq_zero (p := p) (.of (ZMod p))) = 𝟙 _ := by
  simpa using iterateFrobenius_spec_eq_id (ZMod p) 1 (by simp [ZMod.card])

/-- Over `Spec (.of (ZMod p))` in `Scheme.{0}`, `pullback f₁ f₂` admits an order-`1` factorization.
-/
theorem IsPartialFrobeniusFactorization.prod_over_spec_zmod
    {Y₁ Y₂ : Scheme.{0}} {p : ℕ} [Fact p.Prime]
    (f₁ : Y₁ ⟶ Spec (.of (ZMod p))) (f₂ : Y₂ ⟶ Spec (.of (ZMod p))) :
    IsPartialFrobeniusFactorization
      (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁)
        (natCast_spec_eq_zero (p := p) (.of (ZMod p)))) 1
      (pullbackFrobeniusLeft f₁ f₂ p (frobenius_spec_zmod_zero p))
      (pullbackFrobeniusRight f₁ f₂ p (frobenius_spec_zmod_zero p)) :=
  IsPartialFrobeniusFactorization.prod_of_frobenius_eq_id f₁ f₂ (frobenius_spec_zmod_zero p)

end FiberProduct

section Witnesses

/-- On `𝔸¹_{𝔽_p} = Spec (.of (Polynomial (ZMod p)))`, the absolute Frobenius is not `𝟙 _`. -/
theorem frobenius_spec_polynomial_zmod_ne_id (p : ℕ) [hp : Fact p.Prime] :
    (Spec (.of (Polynomial (ZMod p)))).frobenius p
      (natCast_spec_eq_zero (p := p) (.of (Polynomial (ZMod p)))) ≠ 𝟙 _ := by
  intro hF
  rw [← Spec_map_powRingHom (.of (Polynomial (ZMod p)))
      (CharP.cast_eq_zero (Polynomial (ZMod p)) p),
    ← Spec.map_id (.of (Polynomial (ZMod p)))] at hF
  have hX : (Polynomial.X : Polynomial (ZMod p)) ^ p = Polynomial.X := by
    simpa [TauCeti.powRingHom_apply] using congr($(Spec.map_injective hF).hom Polynomial.X)
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff 1) hX
  rw [Polynomial.coeff_X_pow, ite_eq_right hp.out.ne_one.symm, Polynomial.coeff_X_one] at hcoeff
  exact zero_ne_one hcoeff

/-- **Negative `[Nontrivial]` witness**: `(𝟙 X, 𝟙 X)` fails order-`1` factorization on `𝔸¹_{𝔽_p}`.
-/
theorem not_isPartialFrobeniusFactorization_id_spec_polynomial_zmod (p : ℕ) [Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (Polynomial (ZMod p)))
    Nontrivial X ∧
      ¬ IsPartialFrobeniusFactorization
          (natCast_spec_eq_zero (p := p) (.of (Polynomial (ZMod p)))) 1 (𝟙 X) (𝟙 X) := by
  intro X
  refine ⟨⟨⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩,
    fun h ↦ ?_⟩⟩, ?_⟩
  · have hX : (Polynomial.X : Polynomial (ZMod p)) ∈ (⊥ : Ideal (Polynomial (ZMod p))) :=
      (congrArg (fun pt : X ↦ Polynomial.X ∈ pt.asIdeal) h).mpr (Ideal.subset_span rfl)
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
  · rw [isPartialFrobeniusFactorization_iff, Category.id_comp, iterateFrobenius_one]
    rintro ⟨h1, -⟩; exact frobenius_spec_polynomial_zmod_ne_id p h1.symm

/-- **Positive `[Nontrivial]` witness**: on `𝔸²_{𝔽_p}`, the canonical partial Frobenii form a
non-identity asymmetric order-`1` factorization (`π₁ ≠ 𝟙 P`, `π₂ ≠ 𝟙 P`, `π₁ ≠ π₂`). -/
theorem exists_nontrivial_isPartialFrobeniusFactorization_affinePlane_zmod
    (p : ℕ) [Fact p.Prime] :
    let S : Scheme.{0} := Spec (.of (ZMod p))
    let A1 : Scheme.{0} := Spec (.of (Polynomial (ZMod p)))
    let f : A1 ⟶ S := Spec.map (CommRingCat.ofHom Polynomial.C)
    let P : Scheme.{0} := pullback f f
    let hP : (p : Γ(P, ⊤)) = 0 :=
      natCast_eq_zero_of_hom (pullback.fst f f ≫ f) (natCast_spec_eq_zero (p := p) (.of (ZMod p)))
    ∃ π₁ π₂ : P ⟶ P, Nontrivial P ∧ IsPartialFrobeniusFactorization hP 1 π₁ π₂ ∧
      π₁ ≠ 𝟙 P ∧ π₂ ≠ 𝟙 P ∧ π₁ ≠ π₂ := by
  intro S A1 f P hP
  let hF := frobenius_spec_zmod_zero p
  let π₁ : P ⟶ P := pullbackFrobeniusLeft f f p hF
  let π₂ : P ⟶ P := pullbackFrobeniusRight f f p hF
  let z : S ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  have hzf : z ≫ f = 𝟙 S := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext r; simp
  let ι₁ : A1 ⟶ P := pullback.lift (𝟙 A1) (f ≫ z) (by simp [hzf])
  let ι₂ : A1 ⟶ P := pullback.lift (f ≫ z) (𝟙 A1) (by simp [hzf])
  have hP_nt : Nontrivial P := by
    obtain ⟨x, y, hxy⟩ := (not_isPartialFrobeniusFactorization_id_spec_polynomial_zmod p).1
    refine ⟨⟨ι₁ x, ι₁ y, fun h ↦ hxy ?_⟩⟩
    have hcomp := congrArg (pullback.fst f f) h
    rw [← Hom.comp_apply, ← Hom.comp_apply, pullback.lift_fst] at hcomp; simpa using hcomp
  have hF_ne := frobenius_spec_polynomial_zmod_ne_id p
  refine ⟨π₁, π₂, hP_nt, IsPartialFrobeniusFactorization.prod_over_spec_zmod f f,
    fun h1 ↦ hF_ne ?_, fun h2 ↦ hF_ne ?_, fun h12 ↦ hF_ne ?_⟩
  · simpa [ι₁, π₁] using congr(ι₁ ≫ $h1 ≫ pullback.fst f f)
  · simpa [ι₂, π₂] using congr(ι₂ ≫ $h2 ≫ pullback.snd f f)
  · simpa [ι₁, π₁, π₂] using congr(ι₁ ≫ $h12 ≫ pullback.fst f f)

end Witnesses

end AlgebraicGeometry.Scheme
