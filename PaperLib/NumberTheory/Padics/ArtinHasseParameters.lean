module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Multiplicity

/-!
# Integral Artin–Hasse Parameters, Mod-`p` Congruences, and Gauss Valuations

This module develops (under standard Lean axioms) the `p`-adic integral theory of the Artin–Hasse
exponential series `E_p(U) ∈ 1 + U ℤ_[p]⟦U⟧`, its compositional inverse parameter `π_0(T)` and
higher level parameters `π_j(T) = π_0((1 + T)^{p^j} - 1) ∈ T ℤ_[p]⟦T⟧` satisfying
`E_p(π_j(T)) = (1 + T)^{p^j}`, their mod-`p` congruence `π_j(T) ≡ π_0(T)^{p^j} (mod p)` and
reduced `T`-adic order `p^j`, the Gauss valuation `w_u` on `ℤ_[p]⟦T⟧`, the exact formula
`w_u(π_i(T)) = min_{0 ≤ r ≤ i} (r + p^{i - r} u)` for `u > 0` with `w_u(π_i(T)) → ∞`, and the
subadditive concave degree-weight lower bound `g_u(x) = inf_{r ≥ 0} (r + u x / (δ p^r))`.

## Main definitions

* `PadicInt.artinHasseCoeffZp`, `PadicInt.artinHasseZp`: `p`-adic integral Artin–Hasse
  coefficients and formal power series in `ℤ_[p]⟦X⟧`.
* `PadicInt.artinHasseInvParamZero`, `PadicInt.binomShiftZp`, `PadicInt.artinHasseParam`,
  `PadicInt.artinHasseUnit`: universal Dwork–Artin–Hasse parameters `π_0(T)`, `(1 + T)^{p^j} - 1`,
  `π_j(T)`, and their leading-unit quotients in `1 + T ℤ_[p]⟦T⟧`.
* `PadicInt.padicIntRealValuation`, `PadicInt.gaussValuation`: normalized real `p`-adic additive
  valuation on `ℤ_[p]` and Gauss valuation `w_u` on `ℤ_[p]⟦X⟧`.
* `PadicInt.concaveDegreeWeight`: subadditive concave degree-weight function
  `g_u(x) = inf_{r ≥ 0} (r + u x / (δ p^r))` controlling parameter valuations uniformly in level.

## Main results

* `PadicInt.subst_artinHasseParam`, `PadicInt.eq_artinHasseParam_of_subst_eq`: defining identity
  `E_p(π_j(T)) = (1 + T)^{p^j}` and uniqueness in `T ℤ_[p]⟦T⟧`.
* `PadicInt.artinHasseParam_eq_binomShiftZp_mul_unit`: factorization
  `π_j(T) = ((1 + T)^{p^j} - 1) u_j(T)` with `u_j(0) = 1`.
* `PadicInt.map_toZMod_artinHasseParam`, `PadicInt.order_map_toZMod_artinHasseParam`: mod-`p`
  congruence `π̄_j(T) = π̄_0(T)^{p^j}` in `(ZMod p)⟦T⟧` and reduced `T`-adic order `p^j`.
* `PadicInt.gaussValuation_artinHasseParam`, `PadicInt.tendsto_gaussValuation_artinHasseParam`:
  exact Gauss valuation `w_u(π_i(T)) = min_{0 ≤ r ≤ i} (r + p^{i - r} u)` and divergence as
  `i → ∞`.
* `PadicInt.concaveDegreeWeight_add_le`, `PadicInt.concaveDegreeWeight_mul_p_sub`,
  `PadicInt.le_gaussValuation_artinHasseParam_of_le`: subadditivity, `p`-scaling increment
  `min((p - 1) u x / δ, 1)`, and uniform lower bound `g_u(ℓ) ≤ w_u(π_i(T))` when `ℓ ≤ δ p^i`.
-/

@[expose] public section

noncomputable section

namespace PadicInt

open scoped BigOperators

section IntegralArtinHasse

variable (p : ℕ) [hp : Fact p.Prime]

/-- Every rational Artin–Hasse coefficient `Dwork.artinHasseCoeff p k` has `p`-adic norm at most
`1` in `ℚ_[p]`. -/
theorem norm_artinHasseCoeff_padic_le_one (k : ℕ) :
    ‖(Dwork.artinHasseCoeff p k : ℚ_[p])‖ ≤ 1 := by
  rw [← Dwork.norm_ratCast_padicComplex (p := p)]
  exact Dwork.norm_artinHasseCoeff_le_one (p := p) k

/-- `p`-adic integral Artin–Hasse coefficient `e_k ∈ ℤ_[p]` lifted from `Dwork.artinHasseCoeff`. -/
def artinHasseCoeffZp (k : ℕ) : ℤ_[p] :=
  ⟨(Dwork.artinHasseCoeff p k : ℚ_[p]), norm_artinHasseCoeff_padic_le_one p k⟩

/-- Unfolding equation for `PadicInt.artinHasseCoeffZp`. -/
theorem artinHasseCoeffZp_def (k : ℕ) :
    artinHasseCoeffZp p k =
      ⟨(Dwork.artinHasseCoeff p k : ℚ_[p]), norm_artinHasseCoeff_padic_le_one p k⟩ := rfl

@[simp]
theorem coe_artinHasseCoeffZp (k : ℕ) :
    ((artinHasseCoeffZp p k : ℤ_[p]) : ℚ_[p]) = (Dwork.artinHasseCoeff p k : ℚ_[p]) := rfl

@[simp]
theorem artinHasseCoeffZp_zero : artinHasseCoeffZp p 0 = 1 := by
  apply PadicInt.coe_inj.mp
  simp [artinHasseCoeffZp]

@[simp]
theorem artinHasseCoeffZp_one : artinHasseCoeffZp p 1 = 1 := by
  apply PadicInt.coe_inj.mp
  have hp1 : 1 < p := hp.out.one_lt
  rw [coe_artinHasseCoeffZp, PadicInt.coe_one, Dwork.artinHasseCoeff_succ hp1 0,
    Finset.sum_range_succ, Finset.sum_range_one, zero_add, pow_zero, pow_one,
    ite_eq_left (le_refl 1), ite_eq_right (by omega : ¬ p ≤ 1)]
  simp

/-- Integral recurrence `k e_k = ∑_{m : p^m ≤ k} e_{k - p^m}` in `ℤ_[p]` for all `k ≥ 0`. -/
theorem mul_artinHasseCoeffZp_eq (k : ℕ) :
    (k : ℤ_[p]) * artinHasseCoeffZp p k =
      ∑ m ∈ Finset.range (k + 1),
        if p ^ m ≤ k then artinHasseCoeffZp p (k - p ^ m) else 0 := by
  rcases k with _ | k
  · rw [Nat.cast_zero, zero_mul, Finset.sum_range_one, pow_zero,
      ite_eq_right (by omega : ¬ 1 ≤ 0)]
  · apply PadicInt.coe_inj.mp
    have hp1 : 1 < p := hp.out.one_lt
    have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hmul_q : (((k + 1 : ℕ) : ℚ)) * Dwork.artinHasseCoeff p (k + 1) =
        ∑ m ∈ Finset.range (k + 2),
          if p ^ m ≤ k + 1 then Dwork.artinHasseCoeff p (k + 1 - p ^ m) else 0 := by
      rw [Dwork.artinHasseCoeff_succ hp1 k, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hk_ne]
    have hmul_qp : (((k + 1 : ℕ) : ℚ_[p])) * (Dwork.artinHasseCoeff p (k + 1) : ℚ_[p]) =
        ∑ m ∈ Finset.range (k + 2),
          if p ^ m ≤ k + 1 then (Dwork.artinHasseCoeff p (k + 1 - p ^ m) : ℚ_[p]) else 0 := by
      have hc := congrArg ((↑) : ℚ → ℚ_[p]) hmul_q
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum] at hc
      refine hc.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      split_ifs <;> simp
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_artinHasseCoeffZp,
      show ((∑ m ∈ Finset.range (k + 2),
        if p ^ m ≤ k + 1 then artinHasseCoeffZp p (k + 1 - p ^ m) else 0 : ℤ_[p]) : ℚ_[p]) =
        ∑ m ∈ Finset.range (k + 2),
          ((if p ^ m ≤ k + 1 then artinHasseCoeffZp p (k + 1 - p ^ m) else 0 : ℤ_[p]) : ℚ_[p])
      from map_sum (algebraMap ℤ_[p] ℚ_[p]) _ _]
    refine hmul_qp.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    split_ifs
    · exact (coe_artinHasseCoeffZp p _).symm
    · exact PadicInt.coe_zero.symm

/-- Integral Artin–Hasse exponential series `E_p(X) = ∑_{k ≥ 0} e_k X^k ∈ ℤ_[p]⟦X⟧`. -/
def artinHasseZp : PowerSeries ℤ_[p] :=
  PowerSeries.mk (artinHasseCoeffZp p)

/-- Unfolding equation for `PadicInt.artinHasseZp`. -/
theorem artinHasseZp_def :
    artinHasseZp p = PowerSeries.mk (artinHasseCoeffZp p) := rfl

@[simp]
theorem coeff_artinHasseZp (k : ℕ) :
    PowerSeries.coeff k (artinHasseZp p) = artinHasseCoeffZp p k := by
  simp [artinHasseZp]

@[simp]
theorem constantCoeff_artinHasseZp :
    PowerSeries.constantCoeff (artinHasseZp p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_artinHasseZp, artinHasseCoeffZp_zero]

theorem coeff_one_artinHasseZp :
    PowerSeries.coeff 1 (artinHasseZp p) = 1 := by
  rw [coeff_artinHasseZp, artinHasseCoeffZp_one]

/-- Shifted integral Artin–Hasse series `E_p(X) - 1 = X + O(X^2) ∈ X ℤ_[p]⟦X⟧`. -/
def artinHasseSubOneZp : PowerSeries ℤ_[p] :=
  artinHasseZp p - 1

/-- Unfolding equation for `PadicInt.artinHasseSubOneZp`. -/
theorem artinHasseSubOneZp_def :
    artinHasseSubOneZp p = artinHasseZp p - 1 := rfl

@[simp]
theorem constantCoeff_artinHasseSubOneZp :
    PowerSeries.constantCoeff (artinHasseSubOneZp p) = 0 := by
  simp [artinHasseSubOneZp]

@[simp]
theorem coeff_one_artinHasseSubOneZp :
    PowerSeries.coeff 1 (artinHasseSubOneZp p) = 1 := by
  simp [artinHasseSubOneZp]

theorem isUnit_coeff_one_artinHasseSubOneZp :
    IsUnit (PowerSeries.coeff 1 (artinHasseSubOneZp p)) := by
  rw [coeff_one_artinHasseSubOneZp]
  exact isUnit_one

end IntegralArtinHasse

section ArtinHasseParameters

variable (p : ℕ) [hp : Fact p.Prime]

/-- Base Artin–Hasse inverse parameter `π_0(T) ∈ T ℤ_[p]⟦T⟧` defined as the compositional inverse
of `E_p(U) - 1`, so that `E_p(π_0(T)) = 1 + T`. -/
def artinHasseInvParamZero : PowerSeries ℤ_[p] :=
  (artinHasseSubOneZp p).substInvOfIsUnit (isUnit_coeff_one_artinHasseSubOneZp p)

/-- Unfolding equation for `PadicInt.artinHasseInvParamZero`. -/
theorem artinHasseInvParamZero_def :
    artinHasseInvParamZero p =
      (artinHasseSubOneZp p).substInvOfIsUnit (isUnit_coeff_one_artinHasseSubOneZp p) := rfl

@[simp]
theorem constantCoeff_artinHasseInvParamZero :
    PowerSeries.constantCoeff (artinHasseInvParamZero p) = 0 := by
  rw [artinHasseInvParamZero]
  exact PowerSeries.constantCoeff_substInvOfIsUnit _ _

theorem hasSubst_artinHasseInvParamZero :
    PowerSeries.HasSubst (artinHasseInvParamZero p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseInvParamZero p)

@[simp]
theorem coeff_one_artinHasseInvParamZero :
    PowerSeries.coeff 1 (artinHasseInvParamZero p) = 1 := by
  rw [artinHasseInvParamZero, PowerSeries.coeff_one_substInvOfIsUnit]
  have hu : (isUnit_coeff_one_artinHasseSubOneZp p).unit = 1 := by
    ext
    simp [coeff_one_artinHasseSubOneZp]
  rw [hu, inv_one, Units.val_one]

/-- Defining compositional identity `E_p(π_0(T)) = 1 + T` in `ℤ_[p]⟦T⟧`. -/
theorem subst_artinHasseInvParamZero :
    (artinHasseZp p).subst (artinHasseInvParamZero p) = 1 + PowerSeries.X := by
  have hsub : (artinHasseSubOneZp p).subst (artinHasseInvParamZero p) = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right (artinHasseSubOneZp p)
      (constantCoeff_artinHasseSubOneZp p) (isUnit_coeff_one_artinHasseSubOneZp p)
  have halg : (artinHasseSubOneZp p).subst (artinHasseInvParamZero p) =
      (artinHasseZp p).subst (artinHasseInvParamZero p) - 1 := by
    rw [artinHasseSubOneZp, ← PowerSeries.coe_substAlgHom (hasSubst_artinHasseInvParamZero p),
      map_sub, map_one]
  rw [halg, sub_eq_iff_eq_add] at hsub
  rw [hsub, add_comm]

/-- Binomial shift series `(1 + T)^{p^j} - 1 ∈ T ℤ_[p]⟦T⟧` at Witt level `j`. -/
def binomShiftZp (j : ℕ) : PowerSeries ℤ_[p] :=
  (1 + PowerSeries.X) ^ (p ^ j) - 1

/-- Unfolding equation for `PadicInt.binomShiftZp`. -/
theorem binomShiftZp_def (j : ℕ) :
    binomShiftZp p j = (1 + PowerSeries.X) ^ (p ^ j) - 1 := rfl

@[simp]
theorem binomShiftZp_zero : binomShiftZp p 0 = PowerSeries.X := by
  rw [binomShiftZp, pow_zero, pow_one, add_sub_cancel_left]

@[simp]
theorem constantCoeff_binomShiftZp (j : ℕ) :
    PowerSeries.constantCoeff (binomShiftZp p j) = 0 := by
  simp [binomShiftZp]

theorem hasSubst_binomShiftZp (j : ℕ) :
    PowerSeries.HasSubst (binomShiftZp p j) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_binomShiftZp p j)

/-- Exact binomial coefficients of `(1 + T)^{p^j} - 1`: for `k ≥ 1`, its `k`-th coefficient is
`((p^j).choose k : ℤ_[p])`. -/
theorem coeff_binomShiftZp_of_ne_zero (j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k (binomShiftZp p j) = ((Nat.choose (p ^ j) k : ℕ) : ℤ_[p]) := by
  rw [binomShiftZp, map_sub, PowerSeries.coeff_one, ite_eq_right hk, sub_zero,
    add_comm (1 : PowerSeries ℤ_[p]) PowerSeries.X, add_pow, map_sum]
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff k
        ((PowerSeries.X : PowerSeries ℤ_[p]) ^ m * 1 ^ (p ^ j - m) *
          (Nat.choose (p ^ j) m : PowerSeries ℤ_[p])) =
        if k = m then ((Nat.choose (p ^ j) m : ℕ) : ℤ_[p]) else 0 := by
    intro m
    rw [one_pow, mul_one, ← map_natCast PowerSeries.C (Nat.choose (p ^ j) m),
      mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hle : k ≤ p ^ j
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      exact ite_eq_right hmk.symm
    · intro hk_mem
      exact absurd (Finset.mem_range.mpr (by omega)) hk_mem
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ite_eq_right (by omega)

/-- Artin–Hasse parameter `π_j(T) = π_0((1 + T)^{p^j} - 1) ∈ T ℤ_[p]⟦T⟧` at Witt level `j`. -/
def artinHasseParam (j : ℕ) : PowerSeries ℤ_[p] :=
  (artinHasseInvParamZero p).subst (binomShiftZp p j)

/-- Unfolding equation for `PadicInt.artinHasseParam`. -/
theorem artinHasseParam_def (j : ℕ) :
    artinHasseParam p j = (artinHasseInvParamZero p).subst (binomShiftZp p j) := rfl

@[simp]
theorem artinHasseParam_zero :
    artinHasseParam p 0 = artinHasseInvParamZero p := by
  rw [artinHasseParam, binomShiftZp_zero, PowerSeries.X_subst]

@[simp]
theorem constantCoeff_artinHasseParam (j : ℕ) :
    PowerSeries.constantCoeff (artinHasseParam p j) = 0 := by
  rw [artinHasseParam, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst' (hasSubst_binomShiftZp p j)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_artinHasseInvParamZero, zero_smul]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_binomShiftZp,
      zero_pow hd, smul_zero]

theorem hasSubst_artinHasseParam (j : ℕ) :
    PowerSeries.HasSubst (artinHasseParam p j) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseParam p j)

/-- **Defining identity of the Artin–Hasse parameters**: `E_p(π_j(T)) = (1 + T)^{p^j}` in
`ℤ_[p]⟦T⟧` for every `j ≥ 0`. -/
theorem subst_artinHasseParam (j : ℕ) :
    (artinHasseZp p).subst (artinHasseParam p j) = (1 + PowerSeries.X) ^ (p ^ j) := by
  rw [artinHasseParam,
    ← PowerSeries.subst_comp_subst_apply (hasSubst_artinHasseInvParamZero p)
      (hasSubst_binomShiftZp p j) (artinHasseZp p),
    subst_artinHasseInvParamZero,
    ← PowerSeries.coe_substAlgHom (hasSubst_binomShiftZp p j),
    map_add, map_one, PowerSeries.substAlgHom_X, binomShiftZp, add_sub_cancel]

private lemma eq_subst_of_left_inv {R : Type*} [CommRing R]
    {P P_inv B Q : PowerSeries R}
    (hP : PowerSeries.HasSubst P) (hQ : PowerSeries.HasSubst Q)
    (hleft : PowerSeries.subst (R := R) (S := R) P P_inv = PowerSeries.X)
    (hPQ : PowerSeries.subst (R := R) (S := R) Q P = B) :
    Q = PowerSeries.subst (R := R) (S := R) B P_inv := by
  calc
    Q = PowerSeries.subst (R := R) (S := R) Q (PowerSeries.X : PowerSeries R) :=
      (PowerSeries.subst_X (R := R) (S := R) hQ).symm
    _ = PowerSeries.subst (R := R) (S := R) Q (PowerSeries.subst (R := R) (S := R) P P_inv) := by
      rw [hleft]
    _ = PowerSeries.subst (R := R) (S := R)
          (PowerSeries.subst (R := R) (S := R) Q P) P_inv :=
      PowerSeries.subst_comp_subst_apply (R := R) (S := R) (T := R) (υ := Unit) hP hQ P_inv
    _ = PowerSeries.subst (R := R) (S := R) B P_inv := by rw [hPQ]

/-- **Uniqueness of the Artin–Hasse parameters**: any power series `Q ∈ T ℤ_[p]⟦T⟧` satisfying
`E_p(Q(T)) = (1 + T)^{p^j}` equals `artinHasseParam p j`. -/
theorem eq_artinHasseParam_of_subst_eq (j : ℕ) {Q : PowerSeries ℤ_[p]}
    (hQ : PowerSeries.HasSubst Q)
    (hEQ : (artinHasseZp p).subst Q = (1 + PowerSeries.X) ^ (p ^ j)) :
    Q = artinHasseParam p j := by
  have hsub : (artinHasseSubOneZp p).subst Q = binomShiftZp p j := by
    rw [artinHasseSubOneZp, ← PowerSeries.coe_substAlgHom hQ, map_sub, map_one,
      PowerSeries.coe_substAlgHom, hEQ, binomShiftZp]
  have hleft : (artinHasseInvParamZero p).subst (artinHasseSubOneZp p) = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left (artinHasseSubOneZp p)
      (constantCoeff_artinHasseSubOneZp p) (isUnit_coeff_one_artinHasseSubOneZp p)
  exact eq_subst_of_left_inv
    (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseSubOneZp p))
    hQ hleft hsub

/-- Unit quotient `u_0(T) = π_0(T) / T ∈ 1 + T ℤ_[p]⟦T⟧` at level `0`. -/
def artinHasseUnitZero : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (artinHasseInvParamZero p)

/-- Unfolding equation for `PadicInt.artinHasseUnitZero`. -/
theorem artinHasseUnitZero_def :
    artinHasseUnitZero p =
      PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (artinHasseInvParamZero p) := rfl

@[simp]
theorem constantCoeff_artinHasseUnitZero :
    PowerSeries.constantCoeff (artinHasseUnitZero p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, artinHasseUnitZero, PowerSeries.coeff_mk,
    zero_add, coeff_one_artinHasseInvParamZero]

theorem artinHasseInvParamZero_eq_X_mul_unit :
    artinHasseInvParamZero p = PowerSeries.X * artinHasseUnitZero p := by
  ext k
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_artinHasseInvParamZero]
  · rw [PowerSeries.coeff_succ_X_mul, artinHasseUnitZero, PowerSeries.coeff_mk]

/-- Unit quotient `u_j(T) = u_0((1 + T)^{p^j} - 1) ∈ 1 + T ℤ_[p]⟦T⟧` satisfying
`π_j(T) = ((1 + T)^{p^j} - 1) u_j(T)`. -/
def artinHasseUnit (j : ℕ) : PowerSeries ℤ_[p] :=
  (artinHasseUnitZero p).subst (binomShiftZp p j)

/-- Unfolding equation for `PadicInt.artinHasseUnit`. -/
theorem artinHasseUnit_def (j : ℕ) :
    artinHasseUnit p j = (artinHasseUnitZero p).subst (binomShiftZp p j) := rfl

@[simp]
theorem constantCoeff_artinHasseUnit (j : ℕ) :
    PowerSeries.constantCoeff (artinHasseUnit p j) = 1 := by
  rw [artinHasseUnit, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst' (hasSubst_binomShiftZp p j),
    finsum_eq_single _ 0]
  · rw [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one,
      constantCoeff_artinHasseUnitZero, smul_eq_mul, mul_one]
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_binomShiftZp,
      zero_pow hd, smul_zero]

theorem isUnit_artinHasseUnit (j : ℕ) :
    IsUnit (artinHasseUnit p j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_artinHasseUnit]
  exact isUnit_one

/-- **Leading-unit factorization**: `π_j(T) = ((1 + T)^{p^j} - 1) u_j(T)` with `u_j(0) = 1`. -/
theorem artinHasseParam_eq_binomShiftZp_mul_unit (j : ℕ) :
    artinHasseParam p j = binomShiftZp p j * artinHasseUnit p j := by
  rw [artinHasseParam, artinHasseInvParamZero_eq_X_mul_unit,
    PowerSeries.subst_mul (hasSubst_binomShiftZp p j),
    PowerSeries.subst_X (hasSubst_binomShiftZp p j), artinHasseUnit]

end ArtinHasseParameters

section ModPCongruence

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {b : PowerSeries R}
    (hb : PowerSeries.constantCoeff b = 0) :
    ∀ {d e : ℕ}, e < d → PowerSeries.coeff e (b ^ d) = 0
  | 0, e, he => absurd he (Nat.not_lt_zero e)
  | d + 1, 0, _ => by rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hb, zero_pow (by omega)]
  | d + 1, e + 1, he => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases eq_or_ne ij.1 0 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hb, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hb (d := d) (e := ij.2) (by omega), mul_zero]

private lemma powerSeries_map_subst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {b : PowerSeries R} (hb0 : PowerSeries.constantCoeff b = 0) (f : PowerSeries R) :
    PowerSeries.map φ (f.subst b) = (PowerSeries.map φ f).subst (PowerSeries.map φ b) := by
  have hb : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb0
  have hb_map0 : PowerSeries.constantCoeff (PowerSeries.map φ b) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hb0, map_zero]
  have hb_map : PowerSeries.HasSubst (PowerSeries.map φ b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hb_map0
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hb, PowerSeries.coeff_subst' hb_map]
  have hsub1 : Function.support
      (fun d : ℕ ↦ PowerSeries.coeff d f • PowerSeries.coeff n (b ^ d)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hb0 (by omega), smul_zero])
  have hsub2 : Function.support
      (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.map φ f) •
        PowerSeries.coeff n ((PowerSeries.map φ b) ^ d)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hb_map0 (by omega), smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

private lemma charP_powerSeries_zmod (p : ℕ) : CharP (PowerSeries (ZMod p)) p where
  cast_eq_zero_iff n := by
    rw [← map_natCast PowerSeries.C n]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := congrArg PowerSeries.constantCoeff h
      simpa using (CharP.cast_eq_zero_iff (ZMod p) p n).mp hc
    · rw [(CharP.cast_eq_zero_iff (ZMod p) p n).mpr h, map_zero]

private lemma zmod_powerSeries_add_pow_char_pow (p : ℕ) [hp : Fact p.Prime] (j : ℕ)
    (x y : PowerSeries (ZMod p)) :
    (x + y) ^ (p ^ j) = x ^ (p ^ j) + y ^ (p ^ j) :=
  @add_pow_char_pow (PowerSeries (ZMod p)) _ x y p j hp (charP_powerSeries_zmod p)

private lemma zmod_powerSeries_sum_pow_char_pow {ι : Type*} (p : ℕ) [Fact p.Prime] (j : ℕ)
    (s : Finset ι) (f : ι → PowerSeries (ZMod p)) :
    (∑ i ∈ s, f i) ^ (p ^ j) = ∑ i ∈ s, (f i) ^ (p ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zmod_powerSeries_add_pow_char_pow, ih]

private lemma zmod_pow_card_pow (p : ℕ) [Fact p.Prime] (j : ℕ) (c : ZMod p) :
    c ^ (p ^ j) = c := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma subst_X_pow_char_pow_zmod (p : ℕ) [hp : Fact p.Prime] (j : ℕ)
    (g : PowerSeries (ZMod p)) :
    g.subst ((PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ j)) = g ^ (p ^ j) := by
  have hpj_ne : p ^ j ≠ 0 := pow_ne_zero j hp.out.ne_zero
  have hpj_pos : 1 ≤ p ^ j := Nat.pow_pos hp.out.pos
  ext n
  rw [PowerSeries.coeff_subst_X_pow hpj_ne, Algebra.algebraMap_self, RingHom.id_apply]
  set P : PowerSeries (ZMod p) :=
    ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m g) * PowerSeries.X ^ m
  set R : PowerSeries (ZMod p) :=
    PowerSeries.mk fun m ↦ if m ≤ n then 0 else PowerSeries.coeff m g
  have hg_eq : g = P + R := by
    ext m
    rw [map_add, map_sum, PowerSeries.coeff_mk]
    have hterm : ∀ r : ℕ,
        PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff r g) * PowerSeries.X ^ r) =
          if m = r then PowerSeries.coeff r g else 0 := by
      intro r
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hle : m ≤ n
    · rw [ite_eq_left hle, add_zero, Finset.sum_eq_single m]
      · simp
      · intro r _ hmr; exact ite_eq_right hmr.symm
      · intro hm_mem; exact absurd (Finset.mem_range.mpr (by omega)) hm_mem
    · rw [ite_eq_right hle, Finset.sum_eq_zero, zero_add]
      intro r hr
      rw [Finset.mem_range] at hr
      exact ite_eq_right (by omega)
  have hR_ord : ((n + 1 : ℕ) : ℕ∞) ≤ R.order := by
    apply PowerSeries.nat_le_order
    intro i hi
    simp [R, show i ≤ n by omega]
  have hRpow_zero : PowerSeries.coeff n (R ^ (p ^ j)) = 0 := by
    apply PowerSeries.coeff_of_lt_order
    rw [PowerSeries.order_pow]
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (p ^ j) • R.order := by
      calc ((n + 1 : ℕ) : ℕ∞)
          = 1 • ((n + 1 : ℕ) : ℕ∞) := (one_smul ℕ _).symm
        _ ≤ (p ^ j) • ((n + 1 : ℕ) : ℕ∞) := nsmul_le_nsmul_left (by simp) hpj_pos
        _ ≤ (p ^ j) • R.order := nsmul_le_nsmul_right hR_ord (p ^ j)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h1
  have hg_pow : g ^ (p ^ j) = P ^ (p ^ j) + R ^ (p ^ j) := by
    rw [hg_eq, zmod_powerSeries_add_pow_char_pow]
  have hP_pow : P ^ (p ^ j) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (PowerSeries.coeff m g) * PowerSeries.X ^ (m * p ^ j) := by
    dsimp only [P]
    rw [zmod_powerSeries_sum_pow_char_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← map_pow, zmod_pow_card_pow, ← pow_mul]
  rw [hg_pow, map_add, hRpow_zero, add_zero, hP_pow, map_sum]
  have hterm2 : ∀ m : ℕ,
      PowerSeries.coeff n
        (PowerSeries.C (PowerSeries.coeff m g) * PowerSeries.X ^ (m * p ^ j)) =
        if n = m * p ^ j then PowerSeries.coeff m g else 0 := by
    intro m
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm2]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq_le : q ≤ n := by
      have hmul : q * 1 ≤ q * p ^ j := Nat.mul_le_mul_left q hpj_pos
      rw [mul_one, mul_comm] at hmul
      omega
    rw [show n / p ^ j = q by rw [hq, mul_comm, Nat.mul_div_cancel _ (by omega)]]
    symm
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left (by rw [hq, mul_comm])]
    · intro m _ hmq
      refine ite_eq_right fun hnm ↦ hmq ?_
      have heq : m * p ^ j = q * p ^ j := by rw [← hnm, hq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right (by omega) heq
    · intro hq_mem
      exact absurd (Finset.mem_range.mpr (by omega)) hq_mem
  · symm
    refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hnm ↦ hdvd ⟨m, ?_⟩
    rw [hnm, mul_comm]

variable (p : ℕ) [hp : Fact p.Prime]

/-- Mod-`p` reduction of `(1 + T)^{p^j} - 1` equals `T^{p^j}` in `(ZMod p)⟦T⟧`. -/
theorem map_toZMod_binomShiftZp (j : ℕ) :
    PowerSeries.map (PadicInt.toZMod (p := p)) (binomShiftZp p j) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ j) := by
  rw [binomShiftZp, map_sub, map_pow, map_add, map_one, PowerSeries.map_X,
    zmod_powerSeries_add_pow_char_pow, one_pow, add_sub_cancel_left]

/-- **Mod-`p` congruence of Artin–Hasse parameters**: `π̄_j(T) = π̄_0(T)^{p^j}` in `(ZMod p)⟦T⟧`
for every `j ≥ 0`. -/
theorem map_toZMod_artinHasseParam (j : ℕ) :
    PowerSeries.map (PadicInt.toZMod (p := p)) (artinHasseParam p j) =
      (PowerSeries.map (PadicInt.toZMod (p := p)) (artinHasseInvParamZero p)) ^ (p ^ j) := by
  rw [artinHasseParam, powerSeries_map_subst _ (constantCoeff_binomShiftZp p j),
    map_toZMod_binomShiftZp, subst_X_pow_char_pow_zmod]

/-- Every coefficient of `π_j(T) - π_0(T)^{p^j}` is divisible by `p` in `ℤ_[p]`. -/
theorem dvd_coeff_artinHasseParam_sub_pow (j k : ℕ) :
    (p : ℤ_[p]) ∣
      PowerSeries.coeff k (artinHasseParam p j - (artinHasseInvParamZero p) ^ (p ^ j)) := by
  rw [← PadicInt.toZMod_eq_zero_iff_dvd, ← PowerSeries.coeff_map, map_sub, map_pow,
    map_toZMod_artinHasseParam, sub_self, map_zero]

/-- The mod-`p` reduction of `π_0(T)` has `T`-adic order `1` in `(ZMod p)⟦T⟧`. -/
@[simp]
theorem order_map_toZMod_artinHasseInvParamZero :
    (PowerSeries.map (PadicInt.toZMod (p := p)) (artinHasseInvParamZero p)).order = 1 := by
  apply le_antisymm
  · refine PowerSeries.order_le 1 ?_
    rw [PowerSeries.coeff_map, coeff_one_artinHasseInvParamZero, map_one]
    exact one_ne_zero
  · refine PowerSeries.nat_le_order _ 1 fun i hi ↦ ?_
    have hi0 : i = 0 := by omega
    subst hi0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_artinHasseInvParamZero, map_zero]

/-- **Reduced `T`-adic order of Artin–Hasse parameters**: the mod-`p` reduction of `π_j(T)` has
exact `T`-adic order `p^j` in `(ZMod p)⟦T⟧`. -/
theorem order_map_toZMod_artinHasseParam (j : ℕ) :
    (PowerSeries.map (PadicInt.toZMod (p := p)) (artinHasseParam p j)).order =
      ((p ^ j : ℕ) : ℕ∞) := by
  rw [map_toZMod_artinHasseParam, PowerSeries.order_pow,
    order_map_toZMod_artinHasseInvParamZero, nsmul_one]

end ModPCongruence

section GaussValuation

variable (p : ℕ) [hp : Fact p.Prime]

/-- Normalized real `p`-adic additive valuation `v_p : AddValuation ℤ_[p] (WithTop ℝ)` with
`v_p(p) = 1`, obtained by restricting `TauCeti.padicRealValuation p` along `ℤ_[p] →+* ℚ_[p]`. -/
def padicIntRealValuation : AddValuation ℤ_[p] (WithTop ℝ) :=
  (TauCeti.padicRealValuation p).comap (algebraMap ℤ_[p] ℚ_[p])

/-- Unfolding equation for `PadicInt.padicIntRealValuation`. -/
theorem padicIntRealValuation_def :
    padicIntRealValuation p =
      (TauCeti.padicRealValuation p).comap (algebraMap ℤ_[p] ℚ_[p]) := rfl

theorem padicIntRealValuation_zero : padicIntRealValuation p 0 = ⊤ :=
  (padicIntRealValuation p).map_zero

theorem padicIntRealValuation_one : padicIntRealValuation p 1 = 0 :=
  (padicIntRealValuation p).map_one

@[simp]
theorem padicIntRealValuation_p : padicIntRealValuation p (p : ℤ_[p]) = 1 := by
  change TauCeti.padicRealValuation p (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) = 1
  simp

theorem padicIntRealValuation_of_ne_zero {x : ℤ_[p]} (hx : x ≠ 0) :
    padicIntRealValuation p x = ((x.valuation : ℝ) : WithTop ℝ) := by
  have hx_coe : (x : ℚ_[p]) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  change TauCeti.padicRealValuation p (x : ℚ_[p]) = ((x.valuation : ℝ) : WithTop ℝ)
  rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hx_coe, WithTop.map_coe,
    PadicInt.valuation_coe, Int.cast_natCast]

theorem zero_le_padicIntRealValuation (x : ℤ_[p]) :
    (0 : WithTop ℝ) ≤ padicIntRealValuation p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padicIntRealValuation_of_ne_zero p hx]
    exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)

/-- Gauss valuation `w_u(b(T)) = inf_k (v_p(c_k) + k u) ∈ WithTop ℝ` on `ℤ_[p]⟦T⟧` at weight
parameter `u : ℝ` (with `w_u(0) = ⊤`). -/
def gaussValuation (u : ℝ) (b : PowerSeries ℤ_[p]) : WithTop ℝ := by
  classical
  exact if b = 0 then ⊤
  else ((sInf { x : ℝ | ∃ k : ℕ, PowerSeries.coeff k b ≠ 0 ∧
    x = ((PowerSeries.coeff k b).valuation : ℝ) + (k : ℝ) * u } : ℝ) : WithTop ℝ)

@[simp]
theorem gaussValuation_zero (u : ℝ) : gaussValuation p u 0 = ⊤ := by
  classical
  simp [gaussValuation]

/-- Unfolding equation for `PadicInt.gaussValuation` on nonzero power series. -/
theorem gaussValuation_of_ne_zero (u : ℝ) {b : PowerSeries ℤ_[p]} (hb : b ≠ 0) :
    gaussValuation p u b =
      ((sInf { x : ℝ | ∃ k : ℕ, PowerSeries.coeff k b ≠ 0 ∧
        x = ((PowerSeries.coeff k b).valuation : ℝ) + (k : ℝ) * u } : ℝ) : WithTop ℝ) := by
  classical
  simp [gaussValuation, hb]

private lemma bddBelow_gaussSet {u : ℝ} (hu : 0 ≤ u) (b : PowerSeries ℤ_[p]) :
    BddBelow { x : ℝ | ∃ k : ℕ, PowerSeries.coeff k b ≠ 0 ∧
      x = ((PowerSeries.coeff k b).valuation : ℝ) + (k : ℝ) * u } := by
  refine ⟨0, ?_⟩
  rintro x ⟨k, _, rfl⟩
  positivity

/-- Every coefficient index `k` bounds the Gauss valuation above when `u ≥ 0`. -/
theorem gaussValuation_le_coeff {u : ℝ} (hu : 0 ≤ u) (b : PowerSeries ℤ_[p]) (k : ℕ) :
    gaussValuation p u b ≤
      padicIntRealValuation p (PowerSeries.coeff k b) + (((k : ℝ) * u : ℝ) : WithTop ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rcases eq_or_ne (PowerSeries.coeff k b) 0 with hk0 | hk
    · simp [hk0]
    · rw [gaussValuation_of_ne_zero p u hb, padicIntRealValuation_of_ne_zero p hk,
        ← WithTop.coe_add, WithTop.coe_le_coe]
      exact csInf_le (bddBelow_gaussSet p hu b) ⟨k, hk, rfl⟩

/-- **Universal lower-bound characterization of `gaussValuation`**: for `u ≥ 0`, `c ≤ w_u(b)` holds
if and only if `c ≤ v_p(b_k) + k u` for every `k ≥ 0`. -/
theorem le_gaussValuation_iff {u : ℝ} (hu : 0 ≤ u) {c : WithTop ℝ} {b : PowerSeries ℤ_[p]} :
    c ≤ gaussValuation p u b ↔
      ∀ k : ℕ, c ≤
        padicIntRealValuation p (PowerSeries.coeff k b) + (((k : ℝ) * u : ℝ) : WithTop ℝ) := by
  refine ⟨fun h k ↦ le_trans h (gaussValuation_le_coeff p hu b k), fun h ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · obtain ⟨k₀, hk₀⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hb
    cases c with
    | top =>
      have hk := h k₀
      rw [padicIntRealValuation_of_ne_zero p hk₀, ← WithTop.coe_add, top_le_iff] at hk
      exact absurd hk WithTop.coe_ne_top
    | coe r =>
      rw [gaussValuation_of_ne_zero p u hb, WithTop.coe_le_coe]
      refine le_csInf ⟨_, k₀, hk₀, rfl⟩ ?_
      rintro x ⟨k, hk, rfl⟩
      have h_k := h k
      rw [padicIntRealValuation_of_ne_zero p hk, ← WithTop.coe_add, WithTop.coe_le_coe] at h_k
      exact h_k

theorem zero_le_gaussValuation {u : ℝ} (hu : 0 ≤ u) (b : PowerSeries ℤ_[p]) :
    (0 : WithTop ℝ) ≤ gaussValuation p u b := by
  rw [le_gaussValuation_iff p hu]
  intro k
  calc (0 : WithTop ℝ)
      = 0 + 0 := (add_zero 0).symm
    _ ≤ padicIntRealValuation p (PowerSeries.coeff k b) + (((k : ℝ) * u : ℝ) : WithTop ℝ) :=
      add_le_add (zero_le_padicIntRealValuation p _)
        (WithTop.coe_le_coe.mpr (by positivity))

/-- Any integral power series with unit constant term has Gauss valuation `0` for `u ≥ 0`. -/
theorem gaussValuation_eq_zero_of_isUnit_constantCoeff {u : ℝ} (hu : 0 ≤ u)
    {b : PowerSeries ℤ_[p]} (hb : IsUnit b.constantCoeff) :
    gaussValuation p u b = 0 := by
  apply le_antisymm
  · have h0 := gaussValuation_le_coeff p hu b 0
    have hne : PowerSeries.coeff 0 b ≠ 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact hb.ne_zero
    have hval0 : (PowerSeries.coeff 0 b).valuation = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact PadicInt.valuation_eq_zero_of_isUnit hb
    rw [padicIntRealValuation_of_ne_zero p hne, hval0, Nat.cast_zero, zero_mul,
      WithTop.coe_zero, add_zero] at h0
    exact h0
  · exact zero_le_gaussValuation p hu b

@[simp]
theorem gaussValuation_one {u : ℝ} (hu : 0 ≤ u) :
    gaussValuation p u 1 = 0 :=
  gaussValuation_eq_zero_of_isUnit_constantCoeff p hu (by simp)

/-- Ultrametric inequality `min(w_u(f), w_u(g)) ≤ w_u(f + g)` for `u ≥ 0`. -/
theorem min_le_gaussValuation_add {u : ℝ} (hu : 0 ≤ u) (f g : PowerSeries ℤ_[p]) :
    min (gaussValuation p u f) (gaussValuation p u g) ≤ gaussValuation p u (f + g) := by
  rw [le_gaussValuation_iff p hu]
  intro k
  rw [map_add]
  have hadd := (padicIntRealValuation p).map_add (PowerSeries.coeff k f) (PowerSeries.coeff k g)
  rcases le_total (padicIntRealValuation p (PowerSeries.coeff k f))
      (padicIntRealValuation p (PowerSeries.coeff k g)) with hfg | hgf
  · rw [min_eq_left hfg] at hadd
    exact le_trans (min_le_left _ _)
      (le_trans (gaussValuation_le_coeff p hu f k) (add_le_add hadd le_rfl))
  · rw [min_eq_right hgf] at hadd
    exact le_trans (min_le_right _ _)
      (le_trans (gaussValuation_le_coeff p hu g k) (add_le_add hadd le_rfl))

private lemma le_padicIntRealValuation_sum {ι : Type*} (s : Finset ι) (t : ι → ℤ_[p])
    {c : WithTop ℝ} (hc : ∀ i ∈ s, c ≤ padicIntRealValuation p (t i)) :
    c ≤ padicIntRealValuation p (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : c ≤ padicIntRealValuation p (t a) := hc a (Finset.mem_insert_self a s)
    have h2 : c ≤ padicIntRealValuation p (∑ i ∈ s, t i) :=
      ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    exact le_trans (le_min h1 h2) ((padicIntRealValuation p).map_add _ _)

/-- Superadditivity `w_u(f) + w_u(g) ≤ w_u(f * g)` for `u ≥ 0`. -/
theorem add_gaussValuation_le_mul {u : ℝ} (hu : 0 ≤ u) (f g : PowerSeries ℤ_[p]) :
    gaussValuation p u f + gaussValuation p u g ≤ gaussValuation p u (f * g) := by
  classical
  rw [le_gaussValuation_iff p hu]
  intro n
  rw [PowerSeries.coeff_mul]
  rcases eq_top_or_lt_top (gaussValuation p u f + gaussValuation p u g) with htop | hlt
  · rw [htop, top_le_iff]
    rw [WithTop.add_eq_top] at htop
    rcases htop with hf | hg
    · have hf0 : f = 0 := by
        by_contra hne
        rw [gaussValuation_of_ne_zero p u hne] at hf
        exact WithTop.coe_ne_top hf
      subst hf0
      simp
    · have hg0 : g = 0 := by
        by_contra hne
        rw [gaussValuation_of_ne_zero p u hne] at hg
        exact WithTop.coe_ne_top hg
      subst hg0
      simp
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    rw [← hr]
    have hsum : ((r - (n : ℝ) * u : ℝ) : WithTop ℝ) ≤
        padicIntRealValuation p
          (∑ ij ∈ Finset.antidiagonal n,
            PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g) := by
      refine le_padicIntRealValuation_sum p _ _ fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [(padicIntRealValuation p).map_mul]
      have h1 := gaussValuation_le_coeff p hu f ij.1
      have h2 := gaussValuation_le_coeff p hu g ij.2
      have h12 : ((r : WithTop ℝ)) ≤
          (padicIntRealValuation p (PowerSeries.coeff ij.1 f) +
            padicIntRealValuation p (PowerSeries.coeff ij.2 g)) +
          ((((n : ℝ) * u : ℝ) : WithTop ℝ)) := by
        have hku : (((ij.1 : ℝ) * u : ℝ) : WithTop ℝ) + (((ij.2 : ℝ) * u : ℝ) : WithTop ℝ) =
            (((n : ℝ) * u : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add, ← add_mul, ← Nat.cast_add, hij]
        calc (r : WithTop ℝ)
            = gaussValuation p u f + gaussValuation p u g := hr
          _ ≤ (padicIntRealValuation p (PowerSeries.coeff ij.1 f) +
                (((ij.1 : ℝ) * u : ℝ) : WithTop ℝ)) +
              (padicIntRealValuation p (PowerSeries.coeff ij.2 g) +
                (((ij.2 : ℝ) * u : ℝ) : WithTop ℝ)) := add_le_add h1 h2
          _ = (padicIntRealValuation p (PowerSeries.coeff ij.1 f) +
                padicIntRealValuation p (PowerSeries.coeff ij.2 g)) +
              ((((ij.1 : ℝ) * u : ℝ) : WithTop ℝ) + (((ij.2 : ℝ) * u : ℝ) : WithTop ℝ)) :=
            add_add_add_comm _ _ _ _
          _ = (padicIntRealValuation p (PowerSeries.coeff ij.1 f) +
                padicIntRealValuation p (PowerSeries.coeff ij.2 g)) +
              (((n : ℝ) * u : ℝ) : WithTop ℝ) := by rw [hku]
      cases hval : padicIntRealValuation p (PowerSeries.coeff ij.1 f) +
          padicIntRealValuation p (PowerSeries.coeff ij.2 g) with
      | top => exact le_top
      | coe v =>
        rw [hval, ← WithTop.coe_add, WithTop.coe_le_coe] at h12
        rw [WithTop.coe_le_coe]
        linarith
    calc (r : WithTop ℝ)
        = ((r - (n : ℝ) * u : ℝ) : WithTop ℝ) + (((n : ℝ) * u : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add, sub_add_cancel]
      _ ≤ padicIntRealValuation p _ + (((n : ℝ) * u : ℝ) : WithTop ℝ) :=
          add_le_add hsum le_rfl

/-- Multiplying by a unit in `ℤ_[p]⟦T⟧` leaves the Gauss valuation unchanged for `u ≥ 0`. -/
theorem gaussValuation_mul_of_isUnit {u : ℝ} (hu : 0 ≤ u) (f : PowerSeries ℤ_[p])
    {U : PowerSeries ℤ_[p]} (hU : IsUnit U) :
    gaussValuation p u (f * U) = gaussValuation p u f := by
  obtain ⟨u₀, rfl⟩ := hU
  have h0_u : gaussValuation p u (u₀ : PowerSeries ℤ_[p]) = 0 :=
    gaussValuation_eq_zero_of_isUnit_constantCoeff p hu
      (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit)
  have h0_inv : gaussValuation p u (↑u₀⁻¹ : PowerSeries ℤ_[p]) = 0 :=
    gaussValuation_eq_zero_of_isUnit_constantCoeff p hu
      (PowerSeries.isUnit_iff_constantCoeff.mp u₀⁻¹.isUnit)
  apply le_antisymm
  · calc gaussValuation p u (f * ↑u₀)
        = gaussValuation p u (f * ↑u₀) + gaussValuation p u (↑u₀⁻¹ : PowerSeries ℤ_[p]) := by
          rw [h0_inv, add_zero]
      _ ≤ gaussValuation p u (f * ↑u₀ * ↑u₀⁻¹) := add_gaussValuation_le_mul p hu _ _
      _ = gaussValuation p u f := by rw [mul_assoc, Units.mul_inv, mul_one]
  · calc gaussValuation p u f
        = gaussValuation p u f + gaussValuation p u (u₀ : PowerSeries ℤ_[p]) := by
          rw [h0_u, add_zero]
      _ ≤ gaussValuation p u (f * ↑u₀) := add_gaussValuation_le_mul p hu _ _

private lemma padicValNat_choose_prime_pow (i : ℕ) {k : ℕ} (hk0 : k ≠ 0) (hki : k ≤ p ^ i) :
    padicValNat p (Nat.choose (p ^ i) k) = i - padicValNat p k := by
  have hem := congrArg ENat.toNat (hp.out.emultiplicity_choose_prime_pow hki hk0)
  simpa only [Nat.toNat_emultiplicity, ENat.toNat_natCast, ← Nat.padicValNat_def] using hem

/-- **Exact Gauss valuation of Artin–Hasse parameters**: for every `i ≥ 0` and `u > 0`,
`w_u(π_i(T)) = min_{0 ≤ r ≤ i} (r + p^{i - r} u)`. -/
theorem gaussValuation_artinHasseParam (i : ℕ) {u : ℝ} (hu : 0 < u) :
    gaussValuation p u (artinHasseParam p i) =
      (((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r ↦ (r : ℝ) + (p : ℝ) ^ (i - r) * u) : ℝ) : WithTop ℝ) := by
  have hu0 : 0 ≤ u := hu.le
  rw [artinHasseParam_eq_binomShiftZp_mul_unit,
    gaussValuation_mul_of_isUnit p hu0 _ (isUnit_artinHasseUnit p i)]
  apply le_antisymm
  · obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.range (i + 1)) Finset.nonempty_range_add_one
      (fun r ↦ (r : ℝ) + (p : ℝ) ^ (i - r) * u)
    rw [hr₀_eq]
    rw [Finset.mem_range] at hr₀_mem
    set k : ℕ := p ^ (i - r₀)
    have hk0 : k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    have hki : k ≤ p ^ i := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hchoose_pos : 0 < Nat.choose (p ^ i) k := Nat.choose_pos hki
    have hcoeff_ne : PowerSeries.coeff k (binomShiftZp p i) ≠ 0 := by
      rw [coeff_binomShiftZp_of_ne_zero p i hk0]
      exact Nat.cast_ne_zero.mpr hchoose_pos.ne'
    have hval : (PowerSeries.coeff k (binomShiftZp p i)).valuation = r₀ := by
      rw [coeff_binomShiftZp_of_ne_zero p i hk0, PadicInt.valuation_natCast,
        padicValNat_choose_prime_pow p i hk0 hki]
      have hpk : padicValNat p k = i - r₀ := by
        dsimp only [k]
        rw [Nat.padicValNat_def]
        exact Nat.multiplicity_prime_pow (i - r₀)
      rw [hpk]
      omega
    have hle := gaussValuation_le_coeff p hu0 (binomShiftZp p i) k
    rw [padicIntRealValuation_of_ne_zero p hcoeff_ne, hval, ← WithTop.coe_add] at hle
    simpa [k] using hle
  · rw [le_gaussValuation_iff p hu0]
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_binomShiftZp]
      simp
    · by_cases hki : k ≤ p ^ i
      · have hchoose_pos : 0 < Nat.choose (p ^ i) k := Nat.choose_pos hki
        have hcoeff_ne : PowerSeries.coeff k (binomShiftZp p i) ≠ 0 := by
          rw [coeff_binomShiftZp_of_ne_zero p i hk0]
          exact Nat.cast_ne_zero.mpr hchoose_pos.ne'
        rw [padicIntRealValuation_of_ne_zero p hcoeff_ne, ← WithTop.coe_add, WithTop.coe_le_coe]
        rw [coeff_binomShiftZp_of_ne_zero p i hk0, PadicInt.valuation_natCast,
          padicValNat_choose_prime_pow p i hk0 hki]
        set s : ℕ := padicValNat p k
        have hdvd : p ^ s ∣ k := by
          dsimp only [s]
          rw [Nat.padicValNat_def]
          exact pow_multiplicity_dvd p k
        have hps_le_k : p ^ s ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
        have hs_le_i : s ≤ i :=
          (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (le_trans hps_le_k hki)
        have hr_mem : i - s ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
        have hinf : (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
            (fun r ↦ (r : ℝ) + (p : ℝ) ^ (i - r) * u) ≤
            ((i - s : ℕ) : ℝ) + (p : ℝ) ^ (i - (i - s)) * u :=
          Finset.inf'_le _ hr_mem
        have hsub : i - (i - s) = s := by omega
        have hk_real : (p : ℝ) ^ s ≤ (k : ℝ) := by exact_mod_cast hps_le_k
        have hmul_le : (p : ℝ) ^ s * u ≤ (k : ℝ) * u :=
          mul_le_mul_of_nonneg_right hk_real hu0
        linarith [hinf, show (p : ℝ) ^ (i - (i - s)) * u = (p : ℝ) ^ s * u by rw [hsub]]
      · have hzero : PowerSeries.coeff k (binomShiftZp p i) = 0 := by
          rw [coeff_binomShiftZp_of_ne_zero p i hk0, Nat.choose_eq_zero_of_lt (by omega),
            Nat.cast_zero]
        simp [hzero]

/-- **Divergence of the parameter Gauss valuation**: for every fixed weight `u > 0` and real bound
`B`, `w_u(π_i(T)) ≥ B` for all sufficiently large Witt levels `i`. -/
theorem tendsto_gaussValuation_artinHasseParam {u : ℝ} (hu : 0 < u) (B : ℝ) :
    ∃ I : ℕ, ∀ i ≥ I, (B : WithTop ℝ) ≤ gaussValuation p u (artinHasseParam p i) := by
  set R₀ : ℕ := Nat.ceil (max B 0) + 1
  set M : ℕ := Nat.ceil (max B 0 / u) + 1
  refine ⟨R₀ + M, fun i hi ↦ ?_⟩
  rw [gaussValuation_artinHasseParam p i hu, WithTop.coe_le_coe, Finset.le_inf'_iff]
  intro r hr
  by_cases hrR : R₀ ≤ r
  · have hB_le : B ≤ (R₀ : ℝ) :=
      le_trans (le_max_left B 0) (le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _))
    have hr_ge : (R₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR
    have hpos : 0 ≤ (p : ℝ) ^ (i - r) * u := by positivity
    linarith
  · have hir : M ≤ i - r := by omega
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have hM_le_pow : (M : ℝ) ≤ (p : ℝ) ^ (i - r) := by
      have h1 : (1 : ℝ) + (i - r : ℕ) * 1 ≤ (2 : ℝ) ^ (i - r) := by
        simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using
          (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (i - r))
      have h2 : (2 : ℝ) ^ (i - r) ≤ (p : ℝ) ^ (i - r) :=
        pow_le_pow_left₀ (by norm_num) hp2 (i - r)
      have h3 : (M : ℝ) ≤ 1 + (i - r : ℕ) * 1 := by
        have : (M : ℝ) ≤ (i - r : ℕ) := by exact_mod_cast hir
        linarith
      linarith
    have hBu : max B 0 ≤ (M : ℝ) * u := by
      have hceil : max B 0 / u ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ hu).mp hceil
    have hpow_u : (M : ℝ) * u ≤ (p : ℝ) ^ (i - r) * u :=
      mul_le_mul_of_nonneg_right hM_le_pow hu.le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith [le_max_left B 0]

end GaussValuation

section ConcaveDegreeWeight

/-- Concave level-independent degree weight `g_u(x) = inf_{r ≥ 0} (r + u x / (δ p^r))`. -/
def concaveDegreeWeight (p : ℕ) (δ u x : ℝ) : ℝ :=
  sInf (Set.range fun r : ℕ ↦ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r))

/-- Unfolding equation for `PadicInt.concaveDegreeWeight`. -/
theorem concaveDegreeWeight_def (p : ℕ) (δ u x : ℝ) :
    concaveDegreeWeight p δ u x =
      sInf (Set.range fun r : ℕ ↦ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) := rfl

private lemma bddBelow_concaveRange {p : ℕ} (hp : 1 ≤ p) {δ u x : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    BddBelow (Set.range fun r : ℕ ↦ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, rfl⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

theorem concaveDegreeWeight_le_term {p : ℕ} (hp : 1 ≤ p) {δ u x : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) (r : ℕ) :
    concaveDegreeWeight p δ u x ≤ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r) :=
  csInf_le (bddBelow_concaveRange hp hδ hu hx) ⟨r, rfl⟩

theorem le_concaveDegreeWeight_iff {p : ℕ} (hp : 1 ≤ p) {δ u x c : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    c ≤ concaveDegreeWeight p δ u x ↔
      ∀ r : ℕ, c ≤ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r) := by
  rw [concaveDegreeWeight]
  exact ⟨fun h r ↦ le_trans h (csInf_le (bddBelow_concaveRange hp hδ hu hx) ⟨r, rfl⟩),
    fun h ↦ le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨r, rfl⟩; exact h r)⟩

@[simp]
theorem concaveDegreeWeight_zero {p : ℕ} (hp : 1 ≤ p) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    concaveDegreeWeight p δ u 0 = 0 := by
  apply le_antisymm
  · have h0 := concaveDegreeWeight_le_term hp hδ hu le_rfl 0
    simpa using h0
  · rw [le_concaveDegreeWeight_iff hp hδ hu le_rfl]
    intro r
    simp

theorem concaveDegreeWeight_mono {p : ℕ} (hp : 1 ≤ p) {δ u x y : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hxy : x ≤ y) :
    concaveDegreeWeight p δ u x ≤ concaveDegreeWeight p δ u y := by
  have hy : 0 ≤ y := le_trans hx hxy
  rw [le_concaveDegreeWeight_iff hp hδ hu hy]
  intro r
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hden : 0 < δ * (p : ℝ) ^ r := by positivity
  calc concaveDegreeWeight p δ u x
      ≤ (r : ℝ) + u * x / (δ * (p : ℝ) ^ r) := concaveDegreeWeight_le_term hp hδ hu hx r
    _ ≤ (r : ℝ) + u * y / (δ * (p : ℝ) ^ r) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hu) hden.le)

/-- Concavity inequality `θ g_u(x) + (1 - θ) g_u(y) ≤ g_u(θ x + (1 - θ) y)` on `x, y ≥ 0`. -/
theorem concaveDegreeWeight_concave {p : ℕ} (hp : 1 ≤ p) {δ u x y θ : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * concaveDegreeWeight p δ u x + (1 - θ) * concaveDegreeWeight p δ u y ≤
      concaveDegreeWeight p δ u (θ * x + (1 - θ) * y) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hcomb : 0 ≤ θ * x + (1 - θ) * y := by positivity
  rw [le_concaveDegreeWeight_iff hp hδ hu hcomb]
  intro r
  have hx_le := mul_le_mul_of_nonneg_left (concaveDegreeWeight_le_term hp hδ hu hx r) hθ0
  have hy_le := mul_le_mul_of_nonneg_left (concaveDegreeWeight_le_term hp hδ hu hy r) h1θ
  have hlin : θ * ((r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) +
      (1 - θ) * ((r : ℝ) + u * y / (δ * (p : ℝ) ^ r)) =
      (r : ℝ) + u * (θ * x + (1 - θ) * y) / (δ * (p : ℝ) ^ r) := by ring
  linarith

/-- **Subadditivity of `concaveDegreeWeight`**: `g_u(x + y) ≤ g_u(x) + g_u(y)` for `x, y ≥ 0`. -/
theorem concaveDegreeWeight_add_le {p : ℕ} (hp : 1 ≤ p) {δ u x y : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    concaveDegreeWeight p δ u (x + y) ≤
      concaveDegreeWeight p δ u x + concaveDegreeWeight p δ u y := by
  by_cases hxy0 : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    simp [concaveDegreeWeight_zero hp hδ hu]
  · have hxy_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy0)
    have hθx0 : 0 ≤ x / (x + y) := div_nonneg hx hxy_pos.le
    have hθx1 : x / (x + y) ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
    have hθy0 : 0 ≤ y / (x + y) := div_nonneg hy hxy_pos.le
    have hθy1 : y / (x + y) ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
    have hcx := concaveDegreeWeight_concave hp hδ hu hxy_pos.le le_rfl hθx0 hθx1
    have hcy := concaveDegreeWeight_concave hp hδ hu hxy_pos.le le_rfl hθy0 hθy1
    simp only [concaveDegreeWeight_zero hp hδ hu, mul_zero, add_zero,
      div_mul_cancel₀ _ hxy_pos.ne'] at hcx hcy
    have hsum : x / (x + y) + y / (x + y) = 1 := by
      rw [← add_div, div_self hxy_pos.ne']
    calc concaveDegreeWeight p δ u (x + y)
        = (x / (x + y) + y / (x + y)) * concaveDegreeWeight p δ u (x + y) := by
          rw [hsum, one_mul]
      _ = (x / (x + y)) * concaveDegreeWeight p δ u (x + y) +
          (y / (x + y)) * concaveDegreeWeight p δ u (x + y) := add_mul _ _ _
      _ ≤ concaveDegreeWeight p δ u x + concaveDegreeWeight p δ u y := add_le_add hcx hcy

/-- **Exact `p`-scaling increment**: `g_u(p x) - g_u(x) = min((p - 1) u x / δ, 1)` for `x ≥ 0`. -/
theorem concaveDegreeWeight_mul_p_sub {p : ℕ} (hp : 2 ≤ p) {δ u x : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    concaveDegreeWeight p δ u ((p : ℝ) * x) - concaveDegreeWeight p δ u x =
      min (((p : ℝ) - 1) * u * x / δ) 1 := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hpx : 0 ≤ (p : ℝ) * x := by positivity
  have hscale : concaveDegreeWeight p δ u ((p : ℝ) * x) =
      min (u * ((p : ℝ) * x) / δ) (1 + concaveDegreeWeight p δ u x) := by
    apply le_antisymm
    · refine le_min ?_ ?_
      · simpa using concaveDegreeWeight_le_term hp1 hδ hu hpx 0
      · have hle : concaveDegreeWeight p δ u ((p : ℝ) * x) - 1 ≤
            concaveDegreeWeight p δ u x := by
          rw [le_concaveDegreeWeight_iff hp1 hδ hu hx]
          intro r
          have ht := concaveDegreeWeight_le_term hp1 hδ hu hpx (r + 1)
          have hsimp : ((r + 1 : ℕ) : ℝ) + u * ((p : ℝ) * x) / (δ * (p : ℝ) ^ (r + 1)) =
              1 + ((r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) := by
            rw [Nat.cast_add, Nat.cast_one, pow_succ']
            field_simp [hδ.ne', hp_pos.ne', (pow_pos hp_pos r).ne']
            ring
          linarith
        linarith
    · rw [le_concaveDegreeWeight_iff hp1 hδ hu hpx]
      rintro (_ | r)
      · simp
      · have hsimp : ((r + 1 : ℕ) : ℝ) + u * ((p : ℝ) * x) / (δ * (p : ℝ) ^ (r + 1)) =
            1 + ((r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ']
          field_simp [hδ.ne', hp_pos.ne', (pow_pos hp_pos r).ne']
          ring
        rw [hsimp]
        exact le_trans (min_le_right _ _)
          (add_le_add le_rfl (concaveDegreeWeight_le_term hp1 hδ hu hx r))
  have hg_le0 : concaveDegreeWeight p δ u x ≤ u * x / δ := by
    simpa using concaveDegreeWeight_le_term hp1 hδ hu hx 0
  by_cases hcase : ((p : ℝ) - 1) * u * x / δ ≤ 1
  · have hg_eq0 : concaveDegreeWeight p δ u x = u * x / δ := by
      apply le_antisymm hg_le0
      rw [le_concaveDegreeWeight_iff hp1 hδ hu hx]
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hpr_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (r + 1) :=
          one_le_pow₀ (by exact_mod_cast hp1)
        have hstep : (((p : ℝ) - 1) * u * x / δ) / (p : ℝ) ^ (r + 1) ≤ 1 := by
          have hnn : 0 ≤ ((p : ℝ) - 1) * u * x / δ := by
            have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hu) hx) hδ.le
          exact le_trans (div_le_self hnn hpr_ge1) hcase
        have hdiff : ((r + 1 : ℕ) : ℝ) + u * x / (δ * (p : ℝ) ^ (r + 1)) -
            ((r : ℝ) + u * x / (δ * (p : ℝ) ^ r)) =
            1 - (((p : ℝ) - 1) * u * x / δ) / (p : ℝ) ^ (r + 1) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ']
          field_simp [hδ.ne', hp_pos.ne', (pow_pos hp_pos r).ne']
          ring
        linarith
    have hsplit : u * ((p : ℝ) * x) / δ = u * x / δ + ((p : ℝ) - 1) * u * x / δ := by
      field_simp [hδ.ne']
      ring
    rw [hscale, hg_eq0, min_eq_left hcase, min_eq_left (by linarith [hsplit, hcase])]
    linarith [hsplit]
  · have hcase' : 1 < ((p : ℝ) - 1) * u * x / δ := lt_of_not_ge hcase
    have hmin_r : 1 + concaveDegreeWeight p δ u x ≤ u * ((p : ℝ) * x) / δ := by
      have : u * ((p : ℝ) * x) / δ = u * x / δ + ((p : ℝ) - 1) * u * x / δ := by
        field_simp [hδ.ne']
        ring
      linarith
    rw [hscale, min_eq_right hmin_r, min_eq_right hcase'.le]
    ring

/-- **Uniform parameter Gauss lower bound**: whenever `0 ≤ x ≤ δ p^i` and `u > 0`,
`g_u(x) ≤ w_u(π_i(T))`. -/
theorem le_gaussValuation_artinHasseParam_of_le (p : ℕ) [hp : Fact p.Prime] (i : ℕ)
    {δ u x : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hx : 0 ≤ x) (hbound : x ≤ δ * (p : ℝ) ^ i) :
    (concaveDegreeWeight p δ u x : WithTop ℝ) ≤ gaussValuation p u (artinHasseParam p i) := by
  rw [gaussValuation_artinHasseParam p i hu, WithTop.coe_le_coe, Finset.le_inf'_iff]
  intro r hr
  rw [Finset.mem_range] at hr
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hterm := concaveDegreeWeight_le_term hp1 hδ hu.le hx r
  have hpow : (p : ℝ) ^ i = (p : ℝ) ^ (i - r) * (p : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hfrac : u * x / (δ * (p : ℝ) ^ r) ≤ (p : ℝ) ^ (i - r) * u := by
    have hden : 0 < δ * (p : ℝ) ^ r := by positivity
    rw [div_le_iff₀ hden]
    calc u * x
        ≤ u * (δ * (p : ℝ) ^ i) := mul_le_mul_of_nonneg_left hbound hu.le
      _ = (p : ℝ) ^ (i - r) * u * (δ * (p : ℝ) ^ r) := by rw [hpow]; ring
  linarith

end ConcaveDegreeWeight

end PadicInt
