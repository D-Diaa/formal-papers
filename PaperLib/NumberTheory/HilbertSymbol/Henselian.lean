module

public import PaperLib.NumberTheory.HilbertSymbol.KaplanskyRadical
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.NumberTheory.HilbertSymbol.RealClosed
import PaperLib.NumberTheory.HilbertSymbol.TameSymbol
import TauCeti.RingTheory.Henselian.Basic

/-!
# Good-Reduction Specialization, Springer--Hensel Residue Formulas, and Semireal Valuations

Over a Henselian local ring $R$ in which $2 \in R^\times$ with residue field $\kappa$, Hensel's
lemma lifts residue solutions of binary norm equations to $R$ and hence along any ring homomorphism
$\varphi : R \to K$ into a field (`TauCeti.hilbertSymbol_units_map_ringHom_eq_one_of_residue`).
Conversely, over any discrete valuation ring $R$ in which $2 \in R^\times$ with fraction field $K$
and residue field $\kappa$, good reduction descends unit Hilbert symbols from $K$ to $\kappa$
(`TauCeti.hilbertSymbol_residue_eq_one_of_units_map`). Combining both directions with Milnor's tame
symbol `TauCeti.tameSymbol` over a Henselian discrete valuation ring yields Springer's explicit
unit--unit, unit--uniformizer, uniformizer--uniformizer, and algebraically-closed-residue formulas
for `TauCeti.hilbertSymbol`. Finally, we establish Baer--Krull semireality lifting from the residue
field of any discrete valuation ring to its fraction field
(`TauCeti.isSemireal_of_dvr_residueField`), proving that the resulting Hilbert symbol necessarily
fails right multiplicativity at $-1$, so
neither `TauCeti.IsHilbertBimultiplicative` nor `TauCeti.IsHilbertField` can hold — instantiated
concretely on formal Laurent series $\mathbb{R}((X))$ over $\mathbb{R}[[X]]$.

## Main declarations

- `TauCeti.hilbertSymbol_units_map_ringHom_eq_one_of_residue`,
  `TauCeti.hilbertSymbol_units_map_eq_one_of_residue`: Henselian local lifting of unit Hilbert
  symbols from the residue field.
- `TauCeti.hilbertSymbol_residue_eq_one_of_units_map`: good-reduction DVR specialization of unit
  Hilbert symbols to the residue field when $2 \in R^\times$.
- `TauCeti.hilbertSymbol_units_map_eq_residue`,
  `TauCeti.hilbertSymbol_unit_irreducible_eq_one_iff`,
  `TauCeti.hilbertSymbol_unit_irreducible_eq_ite`,
  `TauCeti.hilbertSymbol_irreducible_self`,
  `TauCeti.hilbertSymbol_irreducible_self_eq_one_iff`,
  `TauCeti.hilbertSymbol_irreducible_self_eq_ite`,
  `TauCeti.hilbertSymbol_eq_one_of_isAlgClosed_residueField`: Springer--Hensel residue formulas over
  a Henselian discrete valuation ring with $2 \in R^\times$.
- `TauCeti.isSemireal_of_dvr_residueField`,
  `TauCeti.hilbertSymbol_neg_one_self_of_dvr_residueField`,
  `TauCeti.hilbertSymbol_neg_one_irreducible`,
  `TauCeti.hilbertSymbol_neg_one_neg_irreducible`,
  `TauCeti.hilbertSymbol_neg_one_mul_irreducible_ne`,
  `TauCeti.not_quadraticNormSubgroup_neg_one_index_dvd_two`,
  `TauCeti.not_isHilbertBimultiplicative_of_dvr_residueField`,
  `TauCeti.not_isHilbertField_of_dvr_residueField`: Baer--Krull semireality lifting and failure of
  Hilbert-symbol bimultiplicativity and the Hilbert-field property over semireal-residue DVRs.
- `TauCeti.instIsSemirealResidueFieldPowerSeries`, `TauCeti.instIsSemirealLaurentSeries`,
  `TauCeti.isSemireal_laurentSeries_real`, `TauCeti.laurentSeriesUnitX`,
  `TauCeti.hilbertSymbol_laurentSeries_real_neg_one_self`,
  `TauCeti.hilbertSymbol_laurentSeries_real_neg_one_X`,
  `TauCeti.hilbertSymbol_laurentSeries_real_neg_one_neg_X`,
  `TauCeti.hilbertSymbol_laurentSeries_real_neg_one_mul_X_ne`,
  `TauCeti.not_quadraticNormSubgroup_neg_one_index_dvd_two_laurentSeries_real`,
  `TauCeti.not_isHilbertBimultiplicative_laurentSeries_real`,
  `TauCeti.not_isHilbertField_laurentSeries_real`: semireality instances for $F[[X]]$ and $F((X))$
  and concrete Hilbert-symbol obstructions on $\mathbb{R}((X))$.
-/

public section

open scoped PowerSeries LaurentSeries

namespace TauCeti

/-! ### Discrete Valuation Helpers -/

section DiscreteValuationHelpers

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma exists_min_pow_clear_denom {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) {m : ℕ} (f : Fin m → K) :
    ∃ (k : ℕ) (r : Fin m → R),
      (∀ i, algebraMap R K (r i) = f i * algebraMap R K ϖ ^ k) ∧
      (0 < k → ∃ j, IsLocalRing.residue R (r j) ≠ 0) := by
  classical
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hex_each : ∀ i : Fin m, ∃ n : ℕ, ∃ r : R,
      algebraMap R K r = f i * algebraMap R K ϖ ^ n := fun i ↦ by
    by_cases hfi : f i = 0
    · exact ⟨0, 0, by simp [hfi]⟩
    · obtain ⟨α, u, hau⟩ :=
        IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hfi
      let n : ℕ := (-α).toNat
      let p : ℕ := (α + n).toNat
      have hp : (p : ℤ) = α + n := Int.toNat_of_nonneg (by omega)
      refine ⟨n, (u : R) * ϖ ^ p, ?_⟩
      rw [map_mul, map_pow, ← zpow_natCast, hp, zpow_add₀ hπ, zpow_natCast, hau,
        Units.smul_def, Algebra.smul_def, mul_assoc]
  choose n_of r_of hr_of using hex_each
  have hex : ∃ k : ℕ, ∀ i : Fin m, ∃ r : R, algebraMap R K r = f i * algebraMap R K ϖ ^ k := by
    refine ⟨Finset.univ.sup n_of, fun i ↦ ?_⟩
    have hle : n_of i ≤ Finset.univ.sup n_of := Finset.le_sup (Finset.mem_univ i)
    refine ⟨r_of i * ϖ ^ (Finset.univ.sup n_of - n_of i), ?_⟩
    rw [map_mul, hr_of i, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  let k : ℕ := Nat.find hex
  choose r hr using Nat.find_spec hex
  refine ⟨k, r, hr, fun hk0 ↦ ?_⟩
  by_contra! hall
  choose s hs using fun i ↦ Ideal.mem_span_singleton.mp
    (hϖ.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff (r i)).mp (hall i))
  have hprev : ∀ i : Fin m, ∃ t : R, algebraMap R K t = f i * algebraMap R K ϖ ^ (k - 1) :=
    fun i ↦ ⟨s i, mul_right_cancel₀ hπ <| by
      calc
        algebraMap R K (s i) * algebraMap R K ϖ = algebraMap R K (r i) := by
          rw [hs i, map_mul, mul_comm]
        _ = f i * algebraMap R K ϖ ^ k := hr i
        _ = f i * algebraMap R K ϖ ^ (k - 1) * algebraMap R K ϖ := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk0]⟩
  exact Nat.find_min hex (Nat.sub_lt hk0 Nat.zero_lt_one) hprev

end DiscreteValuationHelpers

/-! ### Good-Reduction Specialization and Springer--Hensel Residue Formulas -/

section HenselianLocalLifting

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

private lemma isSquare_of_isSquare_residue (h2 : IsUnit (2 : R)) {u : Rˣ}
    (hu : IsSquare (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)) :
    IsSquare u := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨x₀, hx₀_res⟩ := IsLocalRing.residue_surjective (s : IsLocalRing.ResidueField R)
  have hx₀ : IsUnit x₀ :=
    (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp (hx₀_res.symm ▸ s.ne_zero)
  have hpow_res : IsLocalRing.residue R x₀ ^ 2 = IsLocalRing.residue R u := by
    have hs_val : IsLocalRing.residue R u = (s : IsLocalRing.ResidueField R) * s := by
      simpa using congrArg Units.val hs
    rw [hx₀_res, sq, hs_val]
  obtain ⟨x, hx, -⟩ :=
    HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (n := 2) (by simpa using h2) hx₀ hpow_res
  have hx_unit : IsUnit x := isUnit_of_mul_isUnit_left (y := x) (by rw [← sq, hx]; exact u.isUnit)
  exact ⟨hx_unit.unit, Units.ext (by simpa [sq] using hx.symm)⟩

private lemma exists_eq_sq_sub_mul_sq_of_residue (h2 : IsUnit (2 : R)) {u w : Rˣ}
    (h : hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) = 1) :
    ∃ x y : R, (w : R) = x ^ 2 - u * y ^ 2 := by
  obtain ⟨s, t, hst⟩ := (hilbertSymbol_eq_one_iff _ _).mp h
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hst
  obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective s
  obtain ⟨y₀, rfl⟩ := IsLocalRing.residue_surjective t
  by_cases hs0 : IsLocalRing.residue R x₀ = 0
  · rw [hs0, zero_pow two_ne_zero, zero_sub] at hst
    have ht0 : IsLocalRing.residue R y₀ ≠ 0 := fun ht0 ↦ by
      rw [ht0, zero_pow two_ne_zero, mul_zero, neg_zero] at hst
      exact (w.isUnit.map (IsLocalRing.residue R)).ne_zero hst
    have hy₀ : IsUnit y₀ := (IsLocalRing.residue_ne_zero_iff_isUnit y₀).mp ht0
    have hu_inv : IsLocalRing.residue R (↑u⁻¹ : R) * IsLocalRing.residue R u = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hy_res : IsLocalRing.residue R y₀ ^ 2 = IsLocalRing.residue R (-(↑u⁻¹ : R) * w) := by
      simp only [map_mul, map_neg]
      linear_combination IsLocalRing.residue R (↑u⁻¹ : R) * hst -
        IsLocalRing.residue R y₀ ^ 2 * hu_inv
    obtain ⟨y, hy, -⟩ :=
      HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (n := 2) (by simpa using h2) hy₀ hy_res
    exact ⟨0, y, by linear_combination (u : R) * hy - (w : R) * u.mul_inv⟩
  · have hx₀ : IsUnit x₀ := (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp hs0
    have hx_res : IsLocalRing.residue R x₀ ^ 2 = IsLocalRing.residue R ((w : R) + u * y₀ ^ 2) := by
      simp only [map_add, map_mul, map_pow]; linear_combination -hst
    obtain ⟨x, hx, -⟩ :=
      HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (n := 2) (by simpa using h2) hx₀ hx_res
    exact ⟨x, y₀, by linear_combination -hx⟩

/-- **Henselian local lifting** along any ring homomorphism $\varphi : R \to K$ from a Henselian
local ring $R$ into a field $K$: if $2 \in R^\times$ and $(\bar{u}, \bar{w})_\kappa = 1$ in the
residue field $\kappa$, then $(\varphi^\times(u), \varphi^\times(w))_K = 1$. -/
theorem hilbertSymbol_units_map_ringHom_eq_one_of_residue {K : Type*} [Field K] (φ : R →+* K)
    (h2 : IsUnit (2 : R)) {u w : Rˣ}
    (h : hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) = 1) :
    hilbertSymbol (Units.map (φ : R →* K) u) (Units.map (φ : R →* K) w) = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_eq_sq_sub_mul_sq_of_residue h2 h
  exact (hilbertSymbol_eq_one_iff _ _).mpr
    ⟨φ x, φ y, by simpa [map_sub, map_mul, map_pow] using congrArg φ hxy⟩

/-- **Henselian local lifting** from a Henselian local ring $R$ to any $R$-algebra field $K$: if
$2 \in R^\times$ and $(\bar{u}, \bar{w})_\kappa = 1$, then
$(\iota^\times(u), \iota^\times(w))_K = 1$. -/
theorem hilbertSymbol_units_map_eq_one_of_residue {K : Type*} [Field K] [Algebra R K]
    (h2 : IsUnit (2 : R)) {u w : Rˣ}
    (h : hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) = 1) :
    hilbertSymbol (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) w) = 1 :=
  hilbertSymbol_units_map_ringHom_eq_one_of_residue (algebraMap R K) h2 h

end HenselianLocalLifting

section GoodReductionDVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Good-reduction DVR specialization**: over any discrete valuation ring $R$ with
$2 \in R^\times$ and fraction field $K$, $(\iota^\times(u), \iota^\times(w))_K = 1$ implies
$(\bar{u}, \bar{w})_\kappa = 1$ in the residue field $\kappa$. -/
theorem hilbertSymbol_residue_eq_one_of_units_map (h2 : IsUnit (2 : R)) {u w : Rˣ}
    (h : hilbertSymbol (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) w) = 1) :
    hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff _ _).mp h
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hxy
  obtain ⟨k, r, hr, hmin⟩ := exists_min_pow_clear_denom (K := K) hϖ ![x, y]
  have hr0 : algebraMap R K (r 0) = x * algebraMap R K ϖ ^ k := hr 0
  have hr1 : algebraMap R K (r 1) = y * algebraMap R K ϖ ^ k := hr 1
  have hR_eq : (w : R) * ϖ ^ (2 * k) = r 0 ^ 2 - (u : R) * r 1 ^ 2 := by
    apply IsFractionRing.injective R K
    simp only [map_mul, map_pow, map_sub, hr0, hr1]; rw [hxy]; ring
  by_cases hk0 : k = 0
  · subst hk0
    refine (hilbertSymbol_eq_one_iff _ _).mpr
      ⟨IsLocalRing.residue R (r 0), IsLocalRing.residue R (r 1), ?_⟩
    simpa [map_sub, map_mul, map_pow] using congrArg (IsLocalRing.residue R) hR_eq
  · obtain ⟨j, hj⟩ := hmin (Nat.pos_of_ne_zero hk0)
    have hres_zero : IsLocalRing.residue R (r 0) ^ 2 -
        IsLocalRing.residue R u * IsLocalRing.residue R (r 1) ^ 2 = 0 := by
      have hpow0 : IsLocalRing.residue R (ϖ ^ (2 * k)) = 0 := by
        rw [map_pow,
          (IsLocalRing.residue_eq_zero_iff ϖ).mpr
            ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit),
          zero_pow (by omega)]
      simpa [map_mul, map_sub, map_pow, hpow0] using (congrArg (IsLocalRing.residue R) hR_eq).symm
    have hr1_ne : IsLocalRing.residue R (r 1) ≠ 0 := fun hr1_0 ↦ by
      have hr0_sq : IsLocalRing.residue R (r 0) ^ 2 = 0 := by
        rw [hr1_0, zero_pow two_ne_zero, mul_zero, sub_zero] at hres_zero; exact hres_zero
      have hr0_0 : IsLocalRing.residue R (r 0) = 0 := (pow_eq_zero_iff two_ne_zero).mp hr0_sq
      fin_cases j
      · exact hj hr0_0
      · exact hj hr1_0
    have hu_sq :
        IsSquare (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) := by
      let z : (IsLocalRing.ResidueField R)ˣ :=
        Units.mk0 (IsLocalRing.residue R (r 0) * (IsLocalRing.residue R (r 1))⁻¹) (fun hz ↦ by
          have hr0_0 : IsLocalRing.residue R (r 0) = 0 :=
            (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hr1_ne)
          have hu0 : IsLocalRing.residue R u * IsLocalRing.residue R (r 1) ^ 2 = 0 := by
            simpa [hr0_0] using hres_zero
          exact (u.isUnit.map (IsLocalRing.residue R)).ne_zero
            ((mul_eq_zero.mp hu0).resolve_right (pow_ne_zero 2 hr1_ne)))
      refine ⟨z, Units.ext ?_⟩
      simp only [z, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, Units.val_mk0]
      field_simp [hr1_ne]; linear_combination -hres_zero
    let _ : Invertible (2 : IsLocalRing.ResidueField R) :=
      invertibleOfNonzero (by simpa only [map_ofNat] using (h2.map (IsLocalRing.residue R)).ne_zero)
    exact hilbertSymbol_eq_one_of_isSquare_left hu_sq _

end GoodReductionDVR

section IrreducibleSelfGeneral

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- **Diagonal identity on nonzero ring elements**: over any commutative ring $R$ and $R$-algebra
field $K$, if $2 \in R^\times$ and $\iota(\varpi) \neq 0$ in $K$, then
$(\iota(\varpi), \iota(\varpi))_K = (-1, \iota(\varpi))_K$. -/
theorem hilbertSymbol_irreducible_self (h2 : IsUnit (2 : R)) {ϖ : R} (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (Units.mk0 (algebraMap R K ϖ) hπ) (Units.mk0 (algebraMap R K ϖ) hπ) =
      hilbertSymbol (-1 : Kˣ) (Units.mk0 (algebraMap R K ϖ) hπ) := by
  let _ : Invertible (2 : K) :=
    invertibleOfNonzero (by simpa only [map_ofNat] using (h2.map (algebraMap R K)).ne_zero)
  rw [hilbertSymbol_self, hilbertSymbol_comm]

private lemma eq_sq_or_irreducible_mul_sq {ϖ : R} (hπ : algebraMap R K ϖ ≠ 0) {u : Rˣ}
    (hu : IsSquare u) (α : ℤ) :
    ∃ c : Kˣ,
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ α = c ^ 2 ∨
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ α =
        Units.mk0 (algebraMap R K ϖ) hπ * c ^ 2 := by
  obtain ⟨v, rfl⟩ := hu
  set π : Kˣ := Units.mk0 (algebraMap R K ϖ) hπ
  set vK : Kˣ := Units.map (algebraMap R K : R →* K) v
  rcases Int.even_or_odd α with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨vK * π ^ q, Or.inl ?_⟩
    rw [map_mul, ← sq vK, mul_pow, ← zpow_natCast (π ^ q) 2, ← zpow_mul,
      show q * (2 : ℕ) = q + q by ring]
  · refine ⟨vK * π ^ q, Or.inr ?_⟩
    rw [map_mul, ← sq vK, mul_pow, ← zpow_natCast (π ^ q) 2, ← zpow_mul, zpow_add, zpow_one,
      show 2 * q = q * (2 : ℕ) by ring]
    simp only [mul_assoc, mul_comm]

end IrreducibleSelfGeneral

section SpringerHenselDVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Springer--Hensel unit--unit formula**: over a Henselian discrete valuation ring $R$ with
$2 \in R^\times$ and fraction field $K$,
$(\iota^\times(u), \iota^\times(w))_K = (\bar{u}, \bar{w})_\kappa$ for all $u, w \in R^\times$. -/
theorem hilbertSymbol_units_map_eq_residue (h2 : IsUnit (2 : R)) (u w : Rˣ) :
    hilbertSymbol (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) w) =
    hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
      (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) := by
  have hiff :
      hilbertSymbol (Units.map (algebraMap R K : R →* K) u)
        (Units.map (algebraMap R K : R →* K) w) = 1 ↔
      hilbertSymbol (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)
        (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w) = 1 :=
    ⟨hilbertSymbol_residue_eq_one_of_units_map h2, hilbertSymbol_units_map_eq_one_of_residue h2⟩
  by_cases hL :
      hilbertSymbol (Units.map (algebraMap R K : R →* K) u)
        (Units.map (algebraMap R K : R →* K) w) = 1
  · rw [hL, hiff.mp hL]
  · rw [Int.units_ne_iff_eq_neg.mp hL, Int.units_ne_iff_eq_neg.mp (mt hiff.mpr hL)]

/-- **Springer--Hensel unit--uniformizer criterion**: over a Henselian discrete valuation ring $R$
with $2 \in R^\times$ and fraction field $K$, $(\iota^\times(u), \iota(\varpi))_K = 1$ for a unit
$u \in R^\times$ and uniformizer $\varpi \in R$ if and only if $\bar{u}$ is a square in
$\kappa^\times$. -/
theorem hilbertSymbol_unit_irreducible_eq_one_iff (h2 : IsUnit (2 : R)) (u : Rˣ) {ϖ : R}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (Units.map (algebraMap R K : R →* K) u) (Units.mk0 (algebraMap R K ϖ) hπ) = 1 ↔
      IsSquare (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) := by
  constructor
  · intro h
    simpa [tameSymbol_unit_irreducible R K u hϖ hπ] using
      isSquare_tameSymbol_of_hilbertSymbol_eq_one (R := R) h
  · intro hu_sq
    have hu_K : IsSquare (Units.map (algebraMap R K : R →* K) u) :=
      (isSquare_of_isSquare_residue h2 hu_sq).map _
    let _ : Invertible (2 : K) :=
      invertibleOfNonzero (by simpa only [map_ofNat] using (h2.map (algebraMap R K)).ne_zero)
    exact hilbertSymbol_eq_one_of_isSquare_left hu_K _

/-- Closed piecewise formula for the unit--uniformizer Hilbert symbol
$(\iota^\times(u), \iota(\varpi))_K$ over a Henselian discrete valuation ring $R$ with
$2 \in R^\times$ and fraction field $K$. -/
theorem hilbertSymbol_unit_irreducible_eq_ite (h2 : IsUnit (2 : R)) (u : Rˣ) {ϖ : R}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    [Decidable (IsSquare (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u))] :
    hilbertSymbol (Units.map (algebraMap R K : R →* K) u) (Units.mk0 (algebraMap R K ϖ) hπ) =
      if IsSquare (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) then 1
      else -1 := by
  split_ifs with hsq
  · exact (hilbertSymbol_unit_irreducible_eq_one_iff h2 u hϖ hπ).mpr hsq
  · exact Int.units_ne_iff_eq_neg.mp
      (mt (hilbertSymbol_unit_irreducible_eq_one_iff h2 u hϖ hπ).mp hsq)

/-- Over a Henselian discrete valuation ring $R$ with $2 \in R^\times$ and fraction field $K$, for
any uniformizer $\varpi \in R$, $(\iota(\varpi), \iota(\varpi))_K = 1$ if and only if $-1$ is a
square in $\kappa^\times$. -/
theorem hilbertSymbol_irreducible_self_eq_one_iff (h2 : IsUnit (2 : R)) {ϖ : R}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (Units.mk0 (algebraMap R K ϖ) hπ) (Units.mk0 (algebraMap R K ϖ) hπ) = 1 ↔
      IsSquare (-1 : (IsLocalRing.ResidueField R)ˣ) := by
  rw [hilbertSymbol_irreducible_self h2 hπ,
    show (-1 : Kˣ) = Units.map (algebraMap R K : R →* K) (-1 : Rˣ) from Units.ext (by simp),
    hilbertSymbol_unit_irreducible_eq_one_iff h2 (-1 : Rˣ) hϖ hπ,
    show Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) (-1 : Rˣ) = -1 from
      Units.ext (by simp)]

/-- Closed piecewise formula for $(\iota(\varpi), \iota(\varpi))_K$ over a Henselian discrete
valuation ring $R$ with $2 \in R^\times$ and fraction field $K$. -/
theorem hilbertSymbol_irreducible_self_eq_ite (h2 : IsUnit (2 : R)) {ϖ : R}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    [Decidable (IsSquare (-1 : (IsLocalRing.ResidueField R)ˣ))] :
    hilbertSymbol (Units.mk0 (algebraMap R K ϖ) hπ) (Units.mk0 (algebraMap R K ϖ) hπ) =
      if IsSquare (-1 : (IsLocalRing.ResidueField R)ˣ) then 1 else -1 := by
  split_ifs with hsq
  · exact (hilbertSymbol_irreducible_self_eq_one_iff h2 hϖ hπ).mpr hsq
  · exact Int.units_ne_iff_eq_neg.mp
      (mt (hilbertSymbol_irreducible_self_eq_one_iff h2 hϖ hπ).mp hsq)

/-- Over a Henselian discrete valuation ring $R$ with $2 \in R^\times$ and algebraically closed
residue field $\kappa$, the Hilbert symbol on the fraction field $K$ is identically $1$. -/
theorem hilbertSymbol_eq_one_of_isAlgClosed_residueField
    [IsAlgClosed (IsLocalRing.ResidueField R)] (h2 : IsUnit (2 : R)) (a b : Kˣ) :
    hilbertSymbol a b = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hex (c : Kˣ) : ∃ (γ : ℤ) (v : Rˣ),
      c = Units.map (algebraMap R K : R →* K) v * Units.mk0 (algebraMap R K ϖ) hπ ^ γ := by
    obtain ⟨γ, v, hc⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ c.ne_zero
    exact ⟨γ, v, Units.ext (by simpa [Units.smul_def, Algebra.smul_def] using hc)⟩
  obtain ⟨α, u, rfl⟩ := hex a
  obtain ⟨β, w, rfl⟩ := hex b
  have hu : IsSquare u :=
    isSquare_of_isSquare_residue h2 (Units.isSquare_coe_iff.mp (IsAlgClosed.isSquare _))
  have hw : IsSquare w :=
    isSquare_of_isSquare_residue h2 (Units.isSquare_coe_iff.mp (IsAlgClosed.isSquare _))
  obtain ⟨c, hc | hc⟩ := eq_sq_or_irreducible_mul_sq hπ hu α
  · let _ : Invertible (2 : K) :=
      invertibleOfNonzero (by simpa only [map_ofNat] using (h2.map (algebraMap R K)).ne_zero)
    rw [hc]; exact hilbertSymbol_eq_one_of_isSquare_left ⟨c, sq c⟩ _
  · obtain ⟨d, hd | hd⟩ := eq_sq_or_irreducible_mul_sq hπ hw β
    · rw [hd]; exact hilbertSymbol_eq_one_of_isSquare_right _ ⟨d, sq d⟩
    · rw [hc, hd, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
      exact (hilbertSymbol_irreducible_self_eq_one_iff h2 hϖ hπ).mpr
        (Units.isSquare_coe_iff.mp (IsAlgClosed.isSquare _))

end SpringerHenselDVR

/-! ### Baer--Krull Semireality Lifting and Failure of Bimultiplicativity -/

section SemirealHelpers

private lemma exists_fin_sum_sq_of_isSumSq {A : Type*} [CommSemiring A] {s : A} (hs : IsSumSq s) :
    ∃ (m : ℕ) (f : Fin m → A), ∑ i, f i ^ 2 = s := by
  induction hs with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨m, f, rfl⟩ := ih
    exact ⟨m + 1, Fin.cons a f, by rw [Fin.sum_univ_succ]; simp [sq]⟩

private lemma isSemireal_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [IsSemireal B]
    (φ : A →+* B) : IsSemireal A := by
  refine IsSemireal.of_not_isSumSq_neg_one fun h ↦ ?_
  obtain ⟨m, f, hf⟩ := exists_fin_sum_sq_of_isSumSq h
  have hB : ∑ i : Fin m, (φ (f i)) ^ 2 = -1 := by simpa [map_sum, map_pow] using congrArg φ hf
  exact IsSemireal.not_isSumSq_neg_one B (hB ▸ IsSumSq.sum_sq Finset.univ (fun i ↦ φ (f i)))

end SemirealHelpers

section SemirealDVRObstruction

/-- **Baer--Krull semireality lifting** over a discrete valuation ring: if the residue field
$\kappa = R / \mathfrak{m}$ is semireal, then the fraction field $K$ of $R$ is also semireal. -/
theorem isSemireal_of_dvr_residueField (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsSemireal (IsLocalRing.ResidueField R)] : IsSemireal K := by
  refine IsSemireal.of_not_isSumSq_neg_one fun hsum ↦ ?_
  obtain ⟨m, f, hf⟩ := exists_fin_sum_sq_of_isSumSq hsum
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, r, hr, hmin⟩ := exists_min_pow_clear_denom (K := K) hϖ f
  have hR_eq : ∑ i : Fin m, r i ^ 2 = -(ϖ ^ (2 * k)) := by
    apply IsFractionRing.injective R K
    simp only [map_sum, map_pow, map_neg, hr]
    calc
      ∑ x : Fin m, (f x * algebraMap R K ϖ ^ k) ^ 2
        = (∑ x : Fin m, f x ^ 2) * algebraMap R K ϖ ^ (2 * k) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -(algebraMap R K ϖ ^ (2 * k)) := by rw [hf, neg_one_mul]
  by_cases hk0 : k = 0
  · subst hk0
    have hres : ∑ i : Fin m, (IsLocalRing.residue R (r i)) ^ 2 = -1 := by
      simpa [map_sum, map_pow] using congrArg (IsLocalRing.residue R) hR_eq
    exact IsSemireal.not_isSumSq_neg_one (IsLocalRing.ResidueField R)
      (hres ▸ IsSumSq.sum_sq Finset.univ (fun i ↦ IsLocalRing.residue R (r i)))
  · obtain ⟨j, hj⟩ := hmin (Nat.pos_of_ne_zero hk0)
    have hres_zero : ∑ i : Fin m, (IsLocalRing.residue R (r i)) ^ 2 = 0 := by
      have hpow0 : IsLocalRing.residue R (ϖ ^ (2 * k)) = 0 := by
        rw [map_pow,
          (IsLocalRing.residue_eq_zero_iff ϖ).mpr
            ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit),
          zero_pow (by omega)]
      simpa [map_sum, map_pow, hpow0] using congrArg (IsLocalRing.residue R) hR_eq
    have herase : (IsLocalRing.residue R (r j)) ^ 2 +
        ∑ i ∈ Finset.univ.erase j, (IsLocalRing.residue R (r i)) ^ 2 = 0 := by
      simpa [add_comm] using
        (Finset.add_sum_erase Finset.univ (fun i ↦ (IsLocalRing.residue R (r i)) ^ 2)
          (Finset.mem_univ j)).trans hres_zero
    have hquot : ∑ i ∈ Finset.univ.erase j,
        (IsLocalRing.residue R (r i) / IsLocalRing.residue R (r j)) ^ 2 = -1 := by
      have hsq_ne : (IsLocalRing.residue R (r j)) ^ 2 ≠ 0 := pow_ne_zero 2 hj
      apply mul_right_cancel₀ hsq_ne
      rw [Finset.sum_mul, neg_one_mul]
      have hsum_eq : ∑ i ∈ Finset.univ.erase j,
          (IsLocalRing.residue R (r i) / IsLocalRing.residue R (r j)) ^ 2 *
            IsLocalRing.residue R (r j) ^ 2 =
          ∑ i ∈ Finset.univ.erase j, (IsLocalRing.residue R (r i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, div_mul_cancel₀ _ hsq_ne]
      rw [hsum_eq]; linear_combination herase
    exact IsSemireal.not_isSumSq_neg_one (IsLocalRing.ResidueField R)
      (hquot ▸ IsSumSq.sum_sq (Finset.univ.erase j)
        (fun i ↦ IsLocalRing.residue R (r i) / IsLocalRing.residue R (r j)))

/-- Over a discrete valuation ring $R$ with semireal residue field, $(-1, -1)_K = -1$ in its
fraction field $K$. -/
theorem hilbertSymbol_neg_one_self_of_dvr_residueField (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsSemireal (IsLocalRing.ResidueField R)] :
    hilbertSymbol (-1 : Kˣ) (-1 : Kˣ) = -1 := by
  have : IsSemireal K := isSemireal_of_dvr_residueField R
  exact hilbertSymbol_neg_one_neg_one_of_isSemireal

section WithFixedDVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [IsSemireal (IsLocalRing.ResidueField R)]

/-- Over a discrete valuation ring $R$ with semireal residue field and fraction field $K$,
$(-1, \iota(\varpi))_K = -1$ for every uniformizer $\varpi \in R$. -/
theorem hilbertSymbol_neg_one_irreducible {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (-1 : Kˣ) (Units.mk0 (algebraMap R K ϖ) hπ) = -1 := by
  refine hilbertSymbol_eq_neg_one_of_not_isSquare_tameSymbol (R := R) ?_
  have htame : tameSymbol R K (-1 : Kˣ) (Units.mk0 (algebraMap R K ϖ) hπ) = -1 := by
    rw [show (-1 : Kˣ) = Units.map (algebraMap R K : R →* K) (-1 : Rˣ) from Units.ext (by simp),
      tameSymbol_unit_irreducible R K (-1 : Rˣ) hϖ hπ]
    ext; simp
  rw [htame]
  exact not_isSquare_neg_one_of_isSemireal

/-- Over a discrete valuation ring $R$ with semireal residue field and fraction field $K$,
$(-1, -\iota(\varpi))_K = -1$ for every uniformizer $\varpi \in R$. -/
theorem hilbertSymbol_neg_one_neg_irreducible {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (-1 : Kˣ) (-Units.mk0 (algebraMap R K ϖ) hπ) = -1 := by
  have hassoc : Associated ϖ (-ϖ) := ⟨-1, by simp⟩
  have hϖ' : Irreducible (-ϖ) := hassoc.irreducible hϖ
  have hπ' : algebraMap R K (-ϖ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ'.ne_zero
  rw [show -Units.mk0 (algebraMap R K ϖ) hπ = Units.mk0 (algebraMap R K (-ϖ)) hπ' from
    Units.ext (by simp)]
  exact hilbertSymbol_neg_one_irreducible hϖ' hπ'

/-- Failure of right multiplicativity of the Hilbert symbol at $-1$ over the fraction field $K$ of
any discrete valuation ring $R$ with semireal residue field:
$(-1, (-1) \cdot \iota(\varpi))_K \neq (-1, -1)_K (-1, \iota(\varpi))_K$. -/
theorem hilbertSymbol_neg_one_mul_irreducible_ne {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) :
    hilbertSymbol (-1 : Kˣ) ((-1 : Kˣ) * Units.mk0 (algebraMap R K ϖ) hπ) ≠
      hilbertSymbol (-1 : Kˣ) (-1 : Kˣ) *
        hilbertSymbol (-1 : Kˣ) (Units.mk0 (algebraMap R K ϖ) hπ) := by
  rw [show (-1 : Kˣ) * Units.mk0 (algebraMap R K ϖ) hπ = -Units.mk0 (algebraMap R K ϖ) hπ from
      Units.ext (by simp),
    hilbertSymbol_neg_one_neg_irreducible hϖ hπ,
    hilbertSymbol_neg_one_self_of_dvr_residueField R,
    hilbertSymbol_neg_one_irreducible hϖ hπ]
  decide

end WithFixedDVR

/-- Over the fraction field $K$ of any discrete valuation ring $R$ with semireal residue field,
$[K^\times : N_K(-1)] \nmid 2$. -/
theorem not_quadraticNormSubgroup_neg_one_index_dvd_two (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsSemireal (IsLocalRing.ResidueField R)] :
    ¬ (quadraticNormSubgroup (-1 : K)).index ∣ 2 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  intro hdvd
  have hmul :=
    (hilbertSymbol_mul_iff_quadraticNormSubgroup_index_dvd_two (-1 : Kˣ)).mpr (by simpa using hdvd)
  exact hilbertSymbol_neg_one_mul_irreducible_ne hϖ hπ
    (hmul (-1 : Kˣ) (Units.mk0 (algebraMap R K ϖ) hπ))

/-- Over the fraction field $K$ of any discrete valuation ring $R$ with semireal residue field,
the Hilbert symbol fails to be bimultiplicative (`¬ IsHilbertBimultiplicative K`). -/
theorem not_isHilbertBimultiplicative_of_dvr_residueField (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsSemireal (IsLocalRing.ResidueField R)] :
    ¬ IsHilbertBimultiplicative K := by
  rw [isHilbertBimultiplicative_iff_forall_index_dvd_two]
  intro hall
  exact not_quadraticNormSubgroup_neg_one_index_dvd_two R (K := K) (by simpa using hall (-1 : Kˣ))

/-- Over the fraction field $K$ of any discrete valuation ring $R$ with semireal residue field,
$K$ is not a Kaplansky--Fröhlich Hilbert field (`¬ IsHilbertField K`). -/
theorem not_isHilbertField_of_dvr_residueField (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsSemireal (IsLocalRing.ResidueField R)] :
    ¬ IsHilbertField K := by
  have : IsSemireal K := isSemireal_of_dvr_residueField R
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  intro _
  exact not_isHilbertBimultiplicative_of_dvr_residueField R (K := K) inferInstance

end SemirealDVRObstruction

section RealLaurentSeries

/-- Over any semireal field $F$, the residue field of the formal power series ring $F[[X]]$ is
semireal. -/
instance instIsSemirealResidueFieldPowerSeries {F : Type*} [Field F] [IsSemireal F] :
    IsSemireal (IsLocalRing.ResidueField F⟦X⟧) :=
  isSemireal_of_ringHom (PowerSeries.residueFieldOfPowerSeries (k := F)).toRingHom

/-- Over any semireal field $F$, the formal Laurent series field $F((X))$ is semireal. -/
instance instIsSemirealLaurentSeries {F : Type*} [Field F] [IsSemireal F] :
    IsSemireal F⸨X⸩ :=
  isSemireal_of_dvr_residueField F⟦X⟧

/-- The real formal Laurent series field $\mathbb{R}((X))$ is semireal. -/
theorem isSemireal_laurentSeries_real : IsSemireal ℝ⸨X⸩ := inferInstance

/-- The canonical uniformizer unit $X \in F((X))^\times$ of the formal Laurent series field over a
field $F$. -/
noncomputable def laurentSeriesUnitX (F : Type*) [Field F] : F⸨X⸩ˣ :=
  Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero)

/-- Explicit `Units.mk0` presentation of `TauCeti.laurentSeriesUnitX`. -/
theorem laurentSeriesUnitX_def (F : Type*) [Field F] :
    laurentSeriesUnitX F =
      Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero) := by
  rfl

/-- Coercing `TauCeti.laurentSeriesUnitX F` to $F((X))$ gives the degree-$1$ monomial
`HahnSeries.single 1 1`. -/
@[simp, grind =]
theorem val_laurentSeriesUnitX (F : Type*) [Field F] :
    ((laurentSeriesUnitX F : F⸨X⸩ˣ) : F⸨X⸩) = HahnSeries.single 1 1 := by
  simp [laurentSeriesUnitX_def]

/-- Over a field $F$, `TauCeti.laurentSeriesUnitX F` agrees with any `Units.mk0` lift of the formal
power series uniformizer `PowerSeries.X`. -/
theorem laurentSeriesUnitX_eq_mk0_algebraMap_X (F : Type*) [Field F]
    (hX : algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X ≠ 0) :
    laurentSeriesUnitX F = Units.mk0 (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X) hX := by
  ext
  rw [val_laurentSeriesUnitX, Units.val_mk0, LaurentSeries.coe_algebraMap, PowerSeries.coe_X]

private lemma algebraMap_powerSeries_X_ne_zero (F : Type*) [Field F] :
    algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X ≠ 0 :=
  (map_ne_zero_iff (algebraMap F⟦X⟧ F⸨X⸩) (IsFractionRing.injective F⟦X⟧ F⸨X⸩)).mpr
    PowerSeries.irreducible_X.ne_zero

/-- Over $\mathbb{R}((X))$, $(-1, -1)_{\mathbb{R}((X))} = -1$. -/
theorem hilbertSymbol_laurentSeries_real_neg_one_self :
    hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (-1 : ℝ⸨X⸩ˣ) = -1 :=
  hilbertSymbol_neg_one_self_of_dvr_residueField ℝ⟦X⟧

/-- Over $\mathbb{R}((X))$, $(-1, X)_{\mathbb{R}((X))} = -1$ for the canonical uniformizer unit
`laurentSeriesUnitX ℝ`. -/
theorem hilbertSymbol_laurentSeries_real_neg_one_X :
    hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (laurentSeriesUnitX ℝ) = -1 := by
  rw [laurentSeriesUnitX_eq_mk0_algebraMap_X ℝ (algebraMap_powerSeries_X_ne_zero ℝ)]
  exact hilbertSymbol_neg_one_irreducible PowerSeries.irreducible_X
    (algebraMap_powerSeries_X_ne_zero ℝ)

/-- Over $\mathbb{R}((X))$, $(-1, -X)_{\mathbb{R}((X))} = -1$ for the canonical uniformizer unit
`laurentSeriesUnitX ℝ`. -/
theorem hilbertSymbol_laurentSeries_real_neg_one_neg_X :
    hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (-laurentSeriesUnitX ℝ) = -1 := by
  rw [laurentSeriesUnitX_eq_mk0_algebraMap_X ℝ (algebraMap_powerSeries_X_ne_zero ℝ)]
  exact hilbertSymbol_neg_one_neg_irreducible PowerSeries.irreducible_X
    (algebraMap_powerSeries_X_ne_zero ℝ)

/-- Concrete failure of right multiplicativity of the Hilbert symbol at $-1$ over
$\mathbb{R}((X))$:
$(-1, (-1) \cdot X)_{\mathbb{R}((X))} \neq (-1, -1)_{\mathbb{R}((X))} (-1, X)_{\mathbb{R}((X))}$. -/
theorem hilbertSymbol_laurentSeries_real_neg_one_mul_X_ne :
    hilbertSymbol (-1 : ℝ⸨X⸩ˣ) ((-1 : ℝ⸨X⸩ˣ) * laurentSeriesUnitX ℝ) ≠
      hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (-1 : ℝ⸨X⸩ˣ) *
        hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (laurentSeriesUnitX ℝ) := by
  rw [laurentSeriesUnitX_eq_mk0_algebraMap_X ℝ (algebraMap_powerSeries_X_ne_zero ℝ)]
  exact hilbertSymbol_neg_one_mul_irreducible_ne PowerSeries.irreducible_X
    (algebraMap_powerSeries_X_ne_zero ℝ)

/-- Over $\mathbb{R}((X))$, $[\mathbb{R}((X))^\times : N_{\mathbb{R}((X))}(-1)] \nmid 2$. -/
theorem not_quadraticNormSubgroup_neg_one_index_dvd_two_laurentSeries_real :
    ¬ (quadraticNormSubgroup (-1 : ℝ⸨X⸩)).index ∣ 2 :=
  not_quadraticNormSubgroup_neg_one_index_dvd_two ℝ⟦X⟧

/-- The formal Laurent series field $\mathbb{R}((X))$ does not have bimultiplicative Hilbert
symbol (`¬ IsHilbertBimultiplicative ℝ⸨X⸩`). -/
theorem not_isHilbertBimultiplicative_laurentSeries_real :
    ¬ IsHilbertBimultiplicative ℝ⸨X⸩ :=
  not_isHilbertBimultiplicative_of_dvr_residueField ℝ⟦X⟧

/-- The formal Laurent series field $\mathbb{R}((X))$ is not a Kaplansky--Fröhlich Hilbert field
(`¬ IsHilbertField ℝ⸨X⸩`). -/
theorem not_isHilbertField_laurentSeries_real :
    ¬ IsHilbertField ℝ⸨X⸩ :=
  not_isHilbertField_of_dvr_residueField ℝ⟦X⟧

end RealLaurentSeries

end TauCeti
