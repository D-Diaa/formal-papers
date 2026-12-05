module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Derivation.Coordinates
public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Differential-Operator Derivative Ideals and Characteristic-Zero Order Drop

This module develops Grothendieck differential-operator derivative ideals (`derivIdeal R k I`),
coordinate multi-index partial-derivative ideals on polynomial algebras (`coordDerivIdeal K k I`),
local vanishing-order drop inequalities at arbitrary prime ideals, exact characteristic-zero
vanishing-order drop and partial-derivative criteria at rational maximal ideals, marked polynomial
ideals (`MarkedPolyIdeal σ K`) with rational singular-locus invariance, concrete witnesses over `ℚ`
(the semicubical cusp and Whitney umbrella), and Kollár's characteristic-`p` sharpness
counterexample `X₀ ^ p ∈ (ℤ/pℤ)[X₀]`.

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal.derivIdeal`,
  `derivIdeal_derivIdeal_le`, `derivIdeal_pow_le`, `derivIdeal_one_mul_le`: Grothendieck
  differential-operator derivative ideals, filtration, tower composition, and Leibniz ideal-power
  and product containments.
* `AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal.pderiv_comm_end`,
  `pderivMultiIndex`,
  `coordDerivIdeal`, `coordDerivIdeal_coordDerivIdeal`, `coordDerivIdeal_mul_le`,
  `coordDerivIdeal_eq_derivIdeal`: coordinate multi-index partial-derivative ideals, exact tower
  composition, graded Leibniz product containment, and coincidence with `derivIdeal` in
  characteristic zero.
* `AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal.orderAt_le_orderAt_derivIdeal_add`,
  `pointMaximalIdeal`, `pointPrime`, `mem_pointMaximalIdeal_pow_iff_forall_pderivMultiIndex`,
  `natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le`, `orderAt_coordDerivIdeal_pointPrime`:
  local vanishing-order drop at arbitrary primes and exact characteristic-zero order drop at
  rational points.
* `AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal.MarkedPolyIdeal`,
  `MarkedPolyIdeal.singularSet_subset_deriv`, `MarkedPolyIdeal.rationalSingularSet_deriv_eq`:
  marked polynomial ideals, marked derivative lowering, and rational singular-locus invariance.
* `AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal.cuspMarked`, `whitneyMarked`,
  `charPCounterexampleIdeal`, `orderAt_coordDerivIdeal_one_charPCounterexample_ne`,
  `charPCounterexample_deriv_criterion_fails`: semicubical cusp and Whitney umbrella witnesses
  over `ℚ`, and prime-characteristic failure of order drop over `ZMod p`.
-/

@[expose] public section
noncomputable section

open Finset MvPolynomial
open scoped Nat

namespace AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal

/-! ### 1. Grothendieck Differential-Operator Derivative Ideals -/
section GrothendieckDerivIdeal
variable (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- The `k`-th Grothendieck differential-operator derivative ideal `𝒟_R^{≤ k}(I)` of `I : Ideal A`
(`\label{def:mcb_deriv_grothendieck}`). -/
def derivIdeal (k : ℕ) (I : Ideal A) : Ideal A :=
  Ideal.span {y : A | ∃ D ∈ TauCeti.differentialOperators R A A A k, ∃ f ∈ I, D f = y}

/-- Definitional unfolding of `derivIdeal R k I` (`\label{def:mcb_deriv_grothendieck}`). -/
theorem derivIdeal_def (k : ℕ) (I : Ideal A) :
    derivIdeal R k I =
      Ideal.span {y : A | ∃ D ∈ TauCeti.differentialOperators R A A A k, ∃ f ∈ I, D f = y} := rfl

variable {R} in
/-- Every operator in `differentialOperators R A A A k` maps `I` into `derivIdeal R k I`
(`\label{def:mcb_deriv_grothendieck}`). -/
theorem apply_mem_derivIdeal {k : ℕ} {D : A →ₗ[R] A}
    (hD : D ∈ TauCeti.differentialOperators R A A A k) {I : Ideal A} {f : A} (hf : f ∈ I) :
    D f ∈ derivIdeal R k I :=
  Ideal.subset_span ⟨D, hD, f, hf, rfl⟩

variable {R} in
/-- Every `R`-derivation maps `I` into `derivIdeal R 1 I`. -/
theorem derivation_apply_mem_derivIdeal_one (δ : Derivation R A A) {I : Ideal A} {f : A}
    (hf : f ∈ I) : δ f ∈ derivIdeal R 1 I :=
  apply_mem_derivIdeal δ.mem_differentialOperators_one hf

/-- `I ≤ derivIdeal R k I` (`\label{prop:mcb_deriv_calculus}`). -/
theorem le_derivIdeal (k : ℕ) (I : Ideal A) : I ≤ derivIdeal R k I := fun _ hf ↦
  apply_mem_derivIdeal (TauCeti.differentialOperators_mono (Nat.zero_le k)
    (LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id : A →ₗ[A] A))) hf

/-- `derivIdeal R 0 I = I` (`\label{prop:mcb_deriv_calculus}`). -/
@[simp] theorem derivIdeal_zero (I : Ideal A) : derivIdeal R 0 I = I := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (le_derivIdeal R 0 I)
  rintro _ ⟨D, hD, f, hf, rfl⟩
  have hlin := TauCeti.mem_differentialOperators_zero_iff.mp hD f 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at hlin
  exact hlin ▸ I.mul_mem_right (D 1) hf

/-- Monotonicity of `derivIdeal R k I` in `k` (`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_mono_order {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : Ideal A) :
    derivIdeal R k₁ I ≤ derivIdeal R k₂ I :=
  Ideal.span_mono fun _ ⟨D, hD, f, hf, hy⟩ ↦
    ⟨D, TauCeti.differentialOperators_mono hk hD, f, hf, hy⟩

/-- Monotonicity of `derivIdeal R k I` in `I` (`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_mono_ideal (k : ℕ) {I J : Ideal A} (hIJ : I ≤ J) :
    derivIdeal R k I ≤ derivIdeal R k J :=
  Ideal.span_mono fun _ ⟨D, hD, f, hf, hy⟩ ↦ ⟨D, hD, f, hIJ hf, hy⟩

/-- Joint monotonicity of `derivIdeal` (`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I J : Ideal A} (hIJ : I ≤ J) :
    derivIdeal R k₁ I ≤ derivIdeal R k₂ J :=
  (derivIdeal_mono_order R hk I).trans (derivIdeal_mono_ideal R k₂ hIJ)

/-- `derivIdeal` commutes with binary suprema (`\label{prop:mcb_deriv_calculus}`). -/
@[simp] theorem derivIdeal_sup (k : ℕ) (I J : Ideal A) :
    derivIdeal R k (I ⊔ J) = derivIdeal R k I ⊔ derivIdeal R k J := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (sup_le (derivIdeal_mono_ideal R k le_sup_left) (derivIdeal_mono_ideal R k le_sup_right))
  rintro _ ⟨D, hD, x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (apply_mem_derivIdeal hD ha) (apply_mem_derivIdeal hD hb)

/-- `derivIdeal R k ⊥ = ⊥` (`\label{prop:mcb_deriv_calculus}`). -/
@[simp] theorem derivIdeal_bot (k : ℕ) : derivIdeal R k (⊥ : Ideal A) = ⊥ := by
  rw [eq_bot_iff, derivIdeal_def, Ideal.span_le]
  rintro _ ⟨D, _, f, hf, rfl⟩
  rw [Ideal.mem_bot.mp hf, map_zero, SetLike.mem_coe, Ideal.mem_bot]

/-- `derivIdeal R k ⊤ = ⊤` (`\label{prop:mcb_deriv_calculus}`). -/
@[simp] theorem derivIdeal_top (k : ℕ) : derivIdeal R k (⊤ : Ideal A) = ⊤ :=
  top_unique (le_derivIdeal R k ⊤)

private lemma smulCommutator_mem_self {j : ℕ} {P : A →ₗ[R] A}
    (hP : P ∈ TauCeti.differentialOperators R A A A j) (a : A) :
    TauCeti.smulCommutator R a P ∈ TauCeti.differentialOperators R A A A j := by
  rcases j with _ | j
  · rw [TauCeti.smulCommutator_eq_zero_of_mem_differentialOperators_zero hP a]
    exact zero_mem _
  · exact TauCeti.differentialOperators_le_succ j
      (TauCeti.smulCommutator_mem_differentialOperators hP a)

/-- **Composition tower inequality**: `derivIdeal R j (derivIdeal R k I) ≤ derivIdeal R (j + k) I`
(`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_derivIdeal_le (j k : ℕ) (I : Ideal A) :
    derivIdeal R j (derivIdeal R k I) ≤ derivIdeal R (j + k) I := by
  rw [derivIdeal_def, Ideal.span_le]
  rintro _ ⟨P, hP, x, hx, rfl⟩
  suffices ∀ Q ∈ TauCeti.differentialOperators R A A A j, Q x ∈ derivIdeal R (j + k) I from
    this P hP
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, f, hf, rfl⟩ := hy
    exact fun Q hQ ↦ apply_mem_derivIdeal (TauCeti.comp_mem_differentialOperators hQ hD) hf
  | zero =>
    intro Q _
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ ihy ihz =>
    intro Q hQ
    rw [map_add]
    exact add_mem (ihy Q hQ) (ihz Q hQ)
  | smul a y _ ihy =>
    intro Q hQ
    rw [TauCeti.apply_smul_eq_smulCommutator_add]
    exact add_mem (ihy _ (smulCommutator_mem_self R hQ a))
      ((derivIdeal R (j + k) I).mul_mem_left a (ihy Q hQ))

variable {R} in
/-- **Global Leibniz ideal-power rule**: `D ∈ differentialOperators R A A A k` maps `I ^ (n + k)`
into `I ^ n` (`\label{prop:mcb_deriv_calculus}`). -/
theorem apply_mem_pow_of_mem_pow_add {k n : ℕ} {D : A →ₗ[R] A}
    (hD : D ∈ TauCeti.differentialOperators R A A A k) (I : Ideal A) {x : A}
    (hx : x ∈ I ^ (n + k)) : D x ∈ I ^ n := by
  induction k generalizing n D x with
  | zero =>
    rw [add_zero] at hx
    have hlin := TauCeti.mem_differentialOperators_zero_iff.mp hD x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hlin
    exact hlin ▸ (I ^ n).mul_mem_right (D 1) hx
  | succ k ihk =>
    induction n generalizing x with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ihn =>
      have hpow : n + 1 + (k + 1) = 1 + (n + 1 + k) := by omega
      rw [hpow, pow_add, pow_one] at hx
      refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) fun y z hy hz ↦ ?_
      · rw [show a * y = a • y from (smul_eq_mul a y).symm,
          TauCeti.apply_smul_eq_smulCommutator_add, smul_eq_mul]
        have h1 := ihk (TauCeti.smulCommutator_mem_differentialOperators hD a) hy
        have hy' : y ∈ I ^ (n + (k + 1)) := by
          have heq : n + 1 + k = n + (k + 1) := by omega
          rwa [heq] at hy
        exact add_mem h1 (pow_succ' I n ▸ Ideal.mul_mem_mul ha (ihn hy'))
      · rw [map_add]
        exact add_mem hy hz

/-- `derivIdeal R k (I ^ (n + k)) ≤ I ^ n` (`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_pow_add_le (k n : ℕ) (I : Ideal A) :
    derivIdeal R k (I ^ (n + k)) ≤ I ^ n := by
  rw [derivIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, x, hx, rfl⟩
  exact apply_mem_pow_of_mem_pow_add hD I hx

/-- **Leibniz ideal-power containment**: for `k ≤ m`, `derivIdeal R k (I ^ m) ≤ I ^ (m - k)`
(`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_pow_le {k m : ℕ} (hk : k ≤ m) (I : Ideal A) :
    derivIdeal R k (I ^ m) ≤ I ^ (m - k) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk]
  exact derivIdeal_pow_add_le R k (m - k) I

/-- Product containment into `derivIdeal R k I ⊓ derivIdeal R k J`
(`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_mul_le_inf (k : ℕ) (I J : Ideal A) :
    derivIdeal R k (I * J) ≤ derivIdeal R k I ⊓ derivIdeal R k J :=
  le_inf (derivIdeal_mono_ideal R k Ideal.mul_le_left)
    (derivIdeal_mono_ideal R k Ideal.mul_le_right)

/-- **First-order Leibniz product rule**: `derivIdeal R 1 (I * J) ≤ I * derivIdeal R 1 J ⊔
derivIdeal R 1 I * J` (`\label{prop:mcb_deriv_calculus}`). -/
theorem derivIdeal_one_mul_le (I J : Ideal A) :
    derivIdeal R 1 (I * J) ≤ I * derivIdeal R 1 J ⊔ derivIdeal R 1 I * J := by
  rw [derivIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, x, hx, rfl⟩
  obtain ⟨δ, hδ⟩ := TauCeti.mem_differentialOperators_one_iff.mp hD
  refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun y z hy hz ↦ ?_
  · rw [hδ (a * b), δ.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 := Ideal.mul_mem_mul ha (derivation_apply_mem_derivIdeal_one δ hb)
    have h2 : b * δ a ∈ derivIdeal R 1 I * J :=
      mul_comm b (δ a) ▸ Ideal.mul_mem_mul (derivation_apply_mem_derivIdeal_one δ ha) hb
    have h3 : a * b * D 1 ∈ I * derivIdeal R 1 J :=
      mul_assoc a b (D 1) ▸ Ideal.mul_mem_mul ha (le_derivIdeal R 1 J (J.mul_mem_right (D 1) hb))
    exact add_mem (Submodule.add_mem_sup h1 h2) (Submodule.mem_sup_left h3)
  · rw [map_add]
    exact add_mem hy hz
end GrothendieckDerivIdeal

/-! ### 2. Rational Point Augmentation Ideals & Coordinate Multi-Index Derivative Ideals -/
section PointMaximalCommRing
variable {σ : Type*} (K : Type*) [CommRing K]
/-- The augmentation ideal `𝔪_a = ker(eval a)` of `MvPolynomial σ K` at `a : σ → K`
(`\label{thm:mcb_deriv_char_zero}`). -/
def pointMaximalIdeal (a : σ → K) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (MvPolynomial.eval a)

@[simp] theorem mem_pointMaximalIdeal_iff (a : σ → K) (f : MvPolynomial σ K) :
    f ∈ pointMaximalIdeal K a ↔ MvPolynomial.eval a f = 0 := RingHom.mem_ker

/-- `pointMaximalIdeal K a` is generated by the shifted coordinates `X i - C (a i)`. -/
theorem pointMaximalIdeal_eq_span (a : σ → K) :
    pointMaximalIdeal K a = Ideal.span (Set.range fun i : σ ↦ X i - C (a i)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    rw [mem_pointMaximalIdeal_iff] at hf
    have htaylor : MvPolynomial.taylor a f ∈ MvPolynomial.idealOfVars σ K := by
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_taylor]
      exact hf
    have himg := Ideal.mem_map_of_mem (MvPolynomial.aeval fun i : σ ↦ X i - C (a i)) htaylor
    have hneg : (MvPolynomial.aeval fun i : σ ↦ X i - C (a i)) = MvPolynomial.taylor (-a) := by
      ext i
      simp [MvPolynomial.taylor_X, sub_eq_add_neg]
    rwa [hneg, MvPolynomial.taylor_neg_taylor, ← hneg, MvPolynomial.map_aeval_idealOfVars] at himg
  · rintro _ ⟨i, rfl⟩
    simp [mem_pointMaximalIdeal_iff]

/-- `f ∈ pointMaximalIdeal K a ^ b` iff `taylor a f ∈ idealOfVars σ K ^ b`. -/
theorem mem_pointMaximalIdeal_pow_iff_taylor (a : σ → K) (b : ℕ) (f : MvPolynomial σ K) :
    f ∈ pointMaximalIdeal K a ^ b ↔ MvPolynomial.taylor a f ∈ MvPolynomial.idealOfVars σ K ^ b := by
  let ψ : MvPolynomial σ K →+* MvPolynomial σ K := (MvPolynomial.taylor (-a)).toRingHom
  have hsurj : Function.Surjective ψ :=
    fun p ↦ ⟨MvPolynomial.taylor a p, MvPolynomial.taylor_neg_taylor a p⟩
  have hmap : pointMaximalIdeal K a = (MvPolynomial.idealOfVars σ K).map ψ := by
    ext g
    rw [mem_pointMaximalIdeal_iff, Ideal.mem_map_iff_of_surjective ψ hsurj]
    refine ⟨fun hg ↦ ⟨MvPolynomial.taylor a g, ?_, MvPolynomial.taylor_neg_taylor a g⟩, ?_⟩
    · rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_taylor]
      exact hg
    · rintro ⟨q, hq, rfl⟩
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker] at hq
      have hq' : MvPolynomial.taylor a (ψ q) = q := by
        simpa [ψ] using MvPolynomial.taylor_neg_taylor (-a) q
      rw [← MvPolynomial.constantCoeff_taylor, hq', hq]
  rw [hmap, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective ψ hsurj]
  refine ⟨?_, fun hf ↦ ⟨MvPolynomial.taylor a f, hf, MvPolynomial.taylor_neg_taylor a f⟩⟩
  rintro ⟨q, hq, hqf⟩
  have heq : MvPolynomial.taylor a f = q := by
    rw [← hqf]
    simpa [ψ] using MvPolynomial.taylor_neg_taylor (-a) q
  exact heq.symm ▸ hq

/-- `f ∈ pointMaximalIdeal K a ^ b` iff `(b : ℕ∞) ≤ f.orderAt a`. -/
theorem mem_pointMaximalIdeal_pow_iff_le_orderAt (a : σ → K) (b : ℕ) (f : MvPolynomial σ K) :
    f ∈ pointMaximalIdeal K a ^ b ↔ (b : ℕ∞) ≤ f.orderAt a := by
  rw [mem_pointMaximalIdeal_pow_iff_taylor, MvPolynomial.mem_pow_idealOfVars_iff',
    MvPolynomial.le_orderAt_iff]
  exact forall_congr' fun d ↦ by rw [Nat.cast_lt]

/-- Pairwise commutativity of coordinate partial derivations (`\label{def:mcb_deriv_coord}`). -/
theorem pderiv_comm_end (i j : σ) :
    Commute (MvPolynomial.pderiv (R := K) i : Module.End K (MvPolynomial σ K))
      (MvPolynomial.pderiv (R := K) j) :=
  LinearMap.ext fun q ↦ MvPolynomial.pderiv_comm i j q
end PointMaximalCommRing
section CoordDerivIdeal
variable {σ : Type*} [Fintype σ] (K : Type*) [CommRing K]
/-- The multi-index partial-derivative operator `∂^α = ∏ᵢ ∂ᵢ^{αᵢ}` on `MvPolynomial σ K`
(`\label{def:mcb_deriv_coord}`). -/
def pderivMultiIndex (α : σ → ℕ) : Module.End K (MvPolynomial σ K) :=
  TauCeti.multiIndexDeriv (fun i ↦ MvPolynomial.pderiv i) (pderiv_comm_end K) α

@[simp] theorem pderivMultiIndex_zero : pderivMultiIndex K (0 : σ → ℕ) = 1 :=
  TauCeti.multiIndexDeriv_zero _ _

theorem pderivMultiIndex_add (α β : σ → ℕ) :
    pderivMultiIndex K (α + β) = pderivMultiIndex K α * pderivMultiIndex K β :=
  TauCeti.multiIndexDeriv_add _ _ α β

@[simp] theorem pderivMultiIndex_single [DecidableEq σ] (i : σ) (m : ℕ) :
    pderivMultiIndex K (Pi.single i m) =
      (MvPolynomial.pderiv (R := K) i : Module.End K (MvPolynomial σ K)) ^ m :=
  TauCeti.multiIndexDeriv_single _ _ i m

theorem pderivMultiIndex_mem_differentialOperators (α : σ → ℕ) :
    pderivMultiIndex K α ∈
      TauCeti.differentialOperators K (MvPolynomial σ K) (MvPolynomial σ K) (MvPolynomial σ K)
        (∑ i, α i) :=
  TauCeti.multiIndexDeriv_mem_differentialOperators _ _ α

/-- The `k`-th coordinate multi-index partial-derivative ideal `𝒟_{coord, K}^{≤ k}(I)` on
`MvPolynomial σ K` (`\label{def:mcb_deriv_coord}`). -/
def coordDerivIdeal (k : ℕ) (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span {y : MvPolynomial σ K |
    ∃ α : σ → ℕ, (∑ i, α i) ≤ k ∧ ∃ f ∈ I, pderivMultiIndex K α f = y}

/-- Definitional unfolding of `coordDerivIdeal K k I` (`\label{def:mcb_deriv_coord}`). -/
theorem coordDerivIdeal_def (k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k I = Ideal.span {y : MvPolynomial σ K |
      ∃ α : σ → ℕ, (∑ i, α i) ≤ k ∧ ∃ f ∈ I, pderivMultiIndex K α f = y} := rfl

variable {K} in
/-- `∂^α f ∈ coordDerivIdeal K k I` when `∑ i, α i ≤ k` and `f ∈ I`
(`\label{def:mcb_deriv_coord}`). -/
theorem pderivMultiIndex_mem_coordDerivIdeal {k : ℕ} {α : σ → ℕ} (hα : (∑ i, α i) ≤ k)
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} (hf : f ∈ I) :
    pderivMultiIndex K α f ∈ coordDerivIdeal K k I :=
  Ideal.subset_span ⟨α, hα, f, hf, rfl⟩

variable {K} in
/-- Every first partial derivative `pderiv i f` of `f ∈ I` lies in `coordDerivIdeal K 1 I`. -/
theorem pderiv_mem_coordDerivIdeal_one (i : σ) {I : Ideal (MvPolynomial σ K)}
    {f : MvPolynomial σ K} (hf : f ∈ I) :
    MvPolynomial.pderiv i f ∈ coordDerivIdeal K 1 I := by
  classical
  have hsum : (∑ j : σ, (Pi.single i 1 : σ → ℕ) j) ≤ 1 := by simp
  have hmem := pderivMultiIndex_mem_coordDerivIdeal (K := K) hsum hf
  rwa [pderivMultiIndex_single, pow_one, Derivation.coeFn_coe] at hmem

/-- `I ≤ coordDerivIdeal K k I` (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem le_coordDerivIdeal (k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    I ≤ coordDerivIdeal K k I := fun _ hf ↦ by
  simpa using pderivMultiIndex_mem_coordDerivIdeal (K := K) (α := 0) (k := k) (by simp) hf

/-- `coordDerivIdeal K 0 I = I` (`\label{thm:mcb_deriv_coord_eq}`). -/
@[simp] theorem coordDerivIdeal_zero (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K 0 I = I := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (le_coordDerivIdeal K 0 I)
  rintro _ ⟨α, hα, f, hf, rfl⟩
  have hzero : α = 0 := funext fun i ↦
    Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hα)
  subst hzero
  simpa using hf

/-- Monotonicity of `coordDerivIdeal K k I` in `k` (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_mono_order {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k₁ I ≤ coordDerivIdeal K k₂ I :=
  Ideal.span_mono fun _ ⟨α, hα, f, hf, hy⟩ ↦ ⟨α, hα.trans hk, f, hf, hy⟩

/-- Monotonicity of `coordDerivIdeal K k I` in `I` (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_mono_ideal (k : ℕ) {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) :
    coordDerivIdeal K k I ≤ coordDerivIdeal K k J :=
  Ideal.span_mono fun _ ⟨α, hα, f, hf, hy⟩ ↦ ⟨α, hα, f, hIJ hf, hy⟩

/-- `coordDerivIdeal` commutes with binary suprema (`\label{thm:mcb_deriv_coord_eq}`). -/
@[simp] theorem coordDerivIdeal_sup (k : ℕ) (I J : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k (I ⊔ J) = coordDerivIdeal K k I ⊔ coordDerivIdeal K k J := by
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (sup_le (coordDerivIdeal_mono_ideal K k le_sup_left)
      (coordDerivIdeal_mono_ideal K k le_sup_right))
  rintro _ ⟨α, hα, x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (pderivMultiIndex_mem_coordDerivIdeal hα ha)
    (pderivMultiIndex_mem_coordDerivIdeal hα hb)

/-- `coordDerivIdeal K k ⊥ = ⊥` (`\label{thm:mcb_deriv_coord_eq}`). -/
@[simp] theorem coordDerivIdeal_bot (k : ℕ) :
    coordDerivIdeal K k (⊥ : Ideal (MvPolynomial σ K)) = ⊥ := by
  rw [eq_bot_iff, coordDerivIdeal_def, Ideal.span_le]
  rintro _ ⟨α, _, f, hf, rfl⟩
  rw [Ideal.mem_bot.mp hf, map_zero, SetLike.mem_coe, Ideal.mem_bot]

/-- `coordDerivIdeal K k ⊤ = ⊤` (`\label{thm:mcb_deriv_coord_eq}`). -/
@[simp] theorem coordDerivIdeal_top (k : ℕ) :
    coordDerivIdeal K k (⊤ : Ideal (MvPolynomial σ K)) = ⊤ :=
  top_unique (le_coordDerivIdeal K k ⊤)

private lemma exists_peel_single [DecidableEq σ] {α : σ → ℕ} (h : ∑ i, α i ≠ 0) :
    ∃ (i₀ : σ) (α' : σ → ℕ), α = Pi.single i₀ 1 + α' ∧ (∑ i, α i) = (∑ i, α' i) + 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, α i₀ ≠ 0 := by
    by_contra! hc
    exact h (by simp [hc])
  have hle : Pi.single i₀ 1 ≤ α := fun l ↦ by
    rcases eq_or_ne l i₀ with rfl | hne
    · simpa using Nat.one_le_iff_ne_zero.mpr hi₀
    · simp [hne]
  refine ⟨i₀, α - Pi.single i₀ 1, ?_, ?_⟩
  · rw [add_comm]
    exact (tsub_add_cancel_of_le hle).symm
  · have h1 : α = Pi.single i₀ 1 + (α - Pi.single i₀ 1) :=
      add_comm (α - Pi.single i₀ 1) _ ▸ (tsub_add_cancel_of_le hle).symm
    conv_lhs => rw [h1]
    simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
    omega

/-- Explicit generator formula for `coordDerivIdeal K 1 (Ideal.span {f})`
(`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_one_span_singleton (f : MvPolynomial σ K) :
    coordDerivIdeal K 1 (Ideal.span {f}) =
      Ideal.span (insert f (Set.range fun i : σ ↦ MvPolynomial.pderiv i f)) := by
  classical
  let J := Ideal.span (insert f (Set.range fun i : σ ↦ MvPolynomial.pderiv i f))
  have hsub : Ideal.span {f} ≤ J :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨α, hα, g, hg, rfl⟩
    by_cases h0 : (∑ i, α i) = 0
    · have hα0 : α = 0 := funext fun i ↦
        Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans h0.le)
      subst hα0
      simpa using hsub hg
    · obtain ⟨i₀, α', hαeq, hsum⟩ := exists_peel_single h0
      have hα'0 : α' = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
        ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (by omega))
      rw [hαeq, hα'0, add_zero, pderivMultiIndex_single, pow_one, Derivation.coeFn_coe]
      induction hg using Submodule.span_induction with
      | mem z hz =>
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i₀, rfl⟩)
      | zero => simp
      | add u v _ _ ihu ihv =>
        rw [map_add]
        exact add_mem ihu ihv
      | smul a u hu ihu =>
        rw [smul_eq_mul, MvPolynomial.pderiv_mul]
        exact add_mem (J.mul_mem_left _ (hsub hu)) (J.mul_mem_left a ihu)
  · rintro g (hg | ⟨i, rfl⟩)
    · subst hg
      exact le_coordDerivIdeal K 1 _ (Ideal.subset_span (Set.mem_singleton g))
    · exact pderiv_mem_coordDerivIdeal_one i (Ideal.subset_span (Set.mem_singleton f))

private lemma pderiv_mem_coordDerivIdeal_succ (i : σ) (m : ℕ) (I : Ideal (MvPolynomial σ K))
    {x : MvPolynomial σ K} (hx : x ∈ coordDerivIdeal K m I) :
    MvPolynomial.pderiv i x ∈ coordDerivIdeal K (m + 1) I := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, f, hf, rfl⟩ := hy
    have hsum : (∑ l : σ, ((Pi.single i 1 : σ → ℕ) + β) l) ≤ m + 1 := by
      simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
      omega
    have hmem := pderivMultiIndex_mem_coordDerivIdeal (K := K) hsum hf
    rwa [pderivMultiIndex_add, pderivMultiIndex_single, pow_one, mul_apply_eq_comp,
      Derivation.coeFn_coe] at hmem
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact add_mem ihy ihz
  | smul a y hy ihy =>
    rw [smul_eq_mul, MvPolynomial.pderiv_mul]
    exact add_mem ((coordDerivIdeal K (m + 1) I).mul_mem_left _
      (coordDerivIdeal_mono_order K (Nat.le_succ m) I hy))
      ((coordDerivIdeal K (m + 1) I).mul_mem_left a ihy)

private lemma pderivMultiIndex_mem_coordDerivIdeal_add {j k : ℕ} {α : σ → ℕ}
    (hα : (∑ i, α i) ≤ j) (I : Ideal (MvPolynomial σ K)) {x : MvPolynomial σ K}
    (hx : x ∈ coordDerivIdeal K k I) :
    pderivMultiIndex K α x ∈ coordDerivIdeal K (j + k) I := by
  classical
  suffices ∀ n : ℕ, ∀ β : σ → ℕ, (∑ i, β i) = n →
      pderivMultiIndex K β x ∈ coordDerivIdeal K (n + k) I from
    coordDerivIdeal_mono_order K (Nat.add_le_add_right hα k) I (this (∑ i, α i) α rfl)
  intro n
  induction n with
  | zero =>
    intro β hβ
    have hzero : β = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hβ.le)
    subst hzero
    simpa using hx
  | succ n ih =>
    intro β hβ
    obtain ⟨i₀, β', hβeq, hsum⟩ := exists_peel_single (by omega : ∑ i, β i ≠ 0)
    rw [hβeq, pderivMultiIndex_add, pderivMultiIndex_single, pow_one, mul_apply_eq_comp,
      Derivation.coeFn_coe]
    have hstep := pderiv_mem_coordDerivIdeal_succ K i₀ (n + k) I (ih β' (by omega))
    have hadd : n + k + 1 = n + 1 + k := by omega
    rwa [hadd] at hstep

private lemma exists_add_eq_of_sum_le_add {γ : σ → ℕ} {j k : ℕ} (h : (∑ i, γ i) ≤ j + k) :
    ∃ α β : σ → ℕ, γ = α + β ∧ (∑ i, α i) ≤ j ∧ (∑ i, β i) ≤ k := by
  classical
  induction j generalizing γ with
  | zero =>
    rw [zero_add] at h
    exact ⟨0, γ, (zero_add γ).symm, by simp, h⟩
  | succ j ih =>
    by_cases hle : (∑ i, γ i) ≤ k
    · exact ⟨0, γ, (zero_add γ).symm, by simp, hle⟩
    · rw [not_le] at hle
      obtain ⟨i₀, γ', hγeq, hsum⟩ := exists_peel_single (by omega : ∑ i, γ i ≠ 0)
      obtain ⟨α', β, hsplit, hα', hβ⟩ := ih (by omega : ∑ i, γ' i ≤ j + k)
      refine ⟨Pi.single i₀ 1 + α', β, by rw [hγeq, hsplit, add_assoc], ?_, hβ⟩
      simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
      omega

/-- **Exact tower composition for coordinate derivative ideals**:
`coordDerivIdeal K j (coordDerivIdeal K k I) = coordDerivIdeal K (j + k) I`
(`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_coordDerivIdeal (j k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K j (coordDerivIdeal K k I) = coordDerivIdeal K (j + k) I := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨α, hα, x, hx, rfl⟩
    exact pderivMultiIndex_mem_coordDerivIdeal_add K hα I hx
  · rintro _ ⟨γ, hγ, f, hf, rfl⟩
    obtain ⟨α, β, rfl, hα, hβ⟩ := exists_add_eq_of_sum_le_add hγ
    rw [pderivMultiIndex_add, mul_apply_eq_comp]
    exact pderivMultiIndex_mem_coordDerivIdeal hα (pderivMultiIndex_mem_coordDerivIdeal hβ hf)

/-- **Graded Leibniz product inclusion** for coordinate derivative ideals
(`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_mul_le (k : ℕ) (I J : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k (I * J) ≤
      ⨆ m : Fin (k + 1), coordDerivIdeal K m.1 I * coordDerivIdeal K (k - m.1) J := by
  classical
  induction k generalizing I J with
  | zero =>
    rw [coordDerivIdeal_zero]
    refine le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ ?_
    simp only [Nat.sub_zero, coordDerivIdeal_zero, le_rfl]
  | succ k ih =>
    rw [coordDerivIdeal_def, Ideal.span_le]
    rintro _ ⟨α, hα, x, hx, rfl⟩
    refine Submodule.mul_induction_on hx (fun f hf g hg ↦ ?_) fun y z hy hz ↦ ?_
    · by_cases hzero : (∑ i, α i) = 0
      · have hα0 : α = 0 := funext fun i ↦
          Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (mem_univ i)).trans hzero.le)
        subst hα0
        rw [pderivMultiIndex_zero, one_apply_eq_self]
        refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem ⟨0, Nat.zero_lt_succ _⟩ ?_)
        simp only [Nat.sub_zero, coordDerivIdeal_zero]
        exact Ideal.mul_mem_mul hf (le_coordDerivIdeal K (k + 1) J hg)
      · obtain ⟨i₀, α', hαeq, hsum⟩ := exists_peel_single hzero
        have hα'sum : (∑ l, α' l) ≤ k := by omega
        rw [add_comm] at hαeq
        rw [hαeq, pderivMultiIndex_add, pderivMultiIndex_single, pow_one, mul_apply_eq_comp,
          Derivation.coeFn_coe, MvPolynomial.pderiv_mul, map_add]
        have hterm1 : pderivMultiIndex K α' (MvPolynomial.pderiv i₀ f * g) ∈
            ⨆ m : Fin (k + 1 + 1), coordDerivIdeal K m.1 I * coordDerivIdeal K (k + 1 - m.1) J := by
          have hmem1 := ih (coordDerivIdeal K 1 I) J (pderivMultiIndex_mem_coordDerivIdeal hα'sum
            (Ideal.mul_mem_mul (pderiv_mem_coordDerivIdeal_one i₀ hf) hg))
          refine IsConcreteLE.le_iff.mp (iSup_le fun m ↦ ?_) hmem1
          refine le_iSup_of_le ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ ?_
          rw [coordDerivIdeal_coordDerivIdeal, Nat.succ_sub_succ_eq_sub]
        have hterm2 : pderivMultiIndex K α' (f * MvPolynomial.pderiv i₀ g) ∈
            ⨆ m : Fin (k + 1 + 1), coordDerivIdeal K m.1 I * coordDerivIdeal K (k + 1 - m.1) J := by
          have hmem2 := ih I (coordDerivIdeal K 1 J) (pderivMultiIndex_mem_coordDerivIdeal hα'sum
            (Ideal.mul_mem_mul hf (pderiv_mem_coordDerivIdeal_one i₀ hg)))
          refine IsConcreteLE.le_iff.mp (iSup_le fun m ↦ ?_) hmem2
          refine le_iSup_of_le ⟨m.1, Nat.lt_succ_of_lt m.2⟩ ?_
          have hsub : k - m.1 + 1 = k + 1 - m.1 := by omega
          rw [coordDerivIdeal_coordDerivIdeal, hsub]
        exact add_mem hterm1 hterm2
    · rw [map_add]
      exact add_mem hy hz

/-- **Centered monomial action**: at `a : σ → K`, `∂^α (∏ i, (X i - C (a i)) ^ β i)` evaluates to
`∏ i, (β i)!` if `α = β` and `0` otherwise (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem eval_pderivMultiIndex_prod_sub_pow (a : σ → K) (α β : σ → ℕ) :
    MvPolynomial.eval a (pderivMultiIndex K α (∏ i : σ, (X i - C (a i)) ^ β i)) =
      if α = β then ((∏ i : σ, (β i)! : ℕ) : K) else 0 := by
  classical
  let χ : MvPolynomial σ K →ₐ[K] K := MvPolynomial.aeval a
  have hχ : ∀ p : MvPolynomial σ K, χ p = MvPolynomial.eval a p := fun p ↦ by simp [χ]
  rw [← hχ]
  refine TauCeti.apply_multiIndexDeriv_prod_pow (fun i ↦ MvPolynomial.pderiv i)
    (pderiv_comm_end K) χ (fun i j ↦ ?_) (fun j ↦ ?_) α β
  · rcases eq_or_ne j i with rfl | hne
    · simp
    · simp [MvPolynomial.pderiv_X_of_ne hne, hne]
  · simp [χ]

/-- **Taylor–derivative identity**: evaluating `∂^α f` at `a` multiplies the `α`-th Taylor
coefficient of `f` at `a` by `∏ i, (α i)!` (`\label{thm:mcb_deriv_char_zero}`). -/
theorem eval_pderivMultiIndex_eq_factorial_mul_coeff_taylor (a : σ → K) (f : MvPolynomial σ K)
    (α : σ → ℕ) :
    MvPolynomial.eval a (pderivMultiIndex K α f) =
      ((∏ i : σ, (α i)! : ℕ) : K) *
        (MvPolynomial.taylor a f).coeff (Finsupp.equivFunOnFinite.symm α) := by
  classical
  set g := MvPolynomial.taylor a f
  have hf : f = MvPolynomial.aeval (fun j : σ ↦ X j - C (a j)) g := by
    have hneg : (MvPolynomial.aeval fun j : σ ↦ X j - C (a j)) = MvPolynomial.taylor (-a) := by
      ext j
      simp [MvPolynomial.taylor_X, sub_eq_add_neg]
    rw [hneg]
    exact (MvPolynomial.taylor_neg_taylor a f).symm
  have hgsum : g = ∑ d ∈ g.support, C (g.coeff d) * ∏ j : σ, X j ^ d j := by
    calc
      g = ∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d) := MvPolynomial.as_sum g
      _ = ∑ d ∈ g.support, C (g.coeff d) * ∏ j : σ, X j ^ d j := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.monomial_eq]
        congr 1
        exact Finsupp.prod_of_support_subset d (subset_univ d.support) _ fun i _ ↦ pow_zero (X i)
  have hfsum : f = ∑ d ∈ g.support, g.coeff d • ∏ j : σ, (X j - C (a j)) ^ d j := by
    calc
      f = MvPolynomial.aeval (fun j : σ ↦ X j - C (a j))
            (∑ d ∈ g.support, C (g.coeff d) * ∏ j : σ, X j ^ d j) :=
        hf.trans (congrArg (MvPolynomial.aeval fun j : σ ↦ X j - C (a j)) hgsum)
      _ = ∑ d ∈ g.support, g.coeff d • ∏ j : σ, (X j - C (a j)) ^ d j := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_mul, aeval_C, Algebra.smul_def, algebraMap_eq, map_prod]
        congr 1
        exact prod_congr rfl fun j _ ↦ by rw [map_pow, aeval_X]
  rw [hfsum, map_sum, map_sum]
  have hterm : ∀ d : σ →₀ ℕ,
      MvPolynomial.eval a (pderivMultiIndex K α (g.coeff d • ∏ j : σ, (X j - C (a j)) ^ d j)) =
        if d = Finsupp.equivFunOnFinite.symm α then
          ((∏ i : σ, (α i)! : ℕ) : K) * g.coeff d
        else 0 := by
    intro d
    rw [LinearMap.map_smul, ← MvPolynomial.C_mul', map_mul, eval_C,
      eval_pderivMultiIndex_prod_sub_pow]
    have hiff : (α = ⇑d) ↔ d = Finsupp.equivFunOnFinite.symm α := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h
        exact (Finsupp.equivFunOnFinite.symm_apply_apply d).symm
      · subst h
        exact (Finsupp.equivFunOnFinite.apply_symm_apply α).symm
    split_ifs with h1 h2 h2
    · have hd : (⇑d : σ → ℕ) = α := h1.symm
      rw [hd, mul_comm]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [mul_zero]
  simp_rw [hterm]
  rw [sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]

/-- Over any commutative ring `K`, `coordDerivIdeal K k I ≤ derivIdeal K k I`
(`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_le_derivIdeal (k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k I ≤ derivIdeal K k I := by
  rw [coordDerivIdeal_def, Ideal.span_le]
  rintro _ ⟨α, hα, f, hf, rfl⟩
  exact apply_mem_derivIdeal
    (TauCeti.differentialOperators_mono hα (pderivMultiIndex_mem_differentialOperators K α)) hf
end CoordDerivIdeal
section CoordEqCharZero
variable {σ : Type*} (K : Type*) [Field K] [CharZero K]
/-- **Characteristic-zero coincidence**: over a field `K` of characteristic zero,
`coordDerivIdeal K k I = derivIdeal K k I` (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem coordDerivIdeal_eq_derivIdeal [Fintype σ] (k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    coordDerivIdeal K k I = derivIdeal K k I := by
  classical
  refine le_antisymm (coordDerivIdeal_le_derivIdeal K k I) (Ideal.span_le.mpr ?_)
  rintro _ ⟨D, hD, f, hf, rfl⟩
  have hdu : ∀ i j : σ, MvPolynomial.pderiv i (X j : MvPolynomial σ K) = if j = i then 1 else 0 :=
    fun i j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [MvPolynomial.pderiv_X_of_ne hne, hne]
  let ev : (σ → K) → MvPolynomial σ K →ₐ[K] K := MvPolynomial.aeval
  have hker : ∀ x : σ → K, RingHom.ker (ev x) ≤
      Ideal.span (Set.range fun i : σ ↦ X i - algebraMap K (MvPolynomial σ K) (ev x (X i))) := by
    intro x p hp
    have hp' : p ∈ pointMaximalIdeal K x := by simpa [ev, mem_pointMaximalIdeal_iff] using hp
    rw [pointMaximalIdeal_eq_span] at hp'
    simpa [ev] using hp'
  have hsep : ∀ y : MvPolynomial σ K,
      (∀ x : σ → K, y ∈ RingHom.ker (ev x) • (⊤ : Submodule (MvPolynomial σ K) _)) → y = 0 := by
    intro y hy
    refine MvPolynomial.funext fun x ↦ ?_
    have hx := hy x
    rw [Ideal.smul_eq_mul, Ideal.mul_top, RingHom.mem_ker] at hx
    simpa [ev] using hx
  have happly := LinearMap.congr_fun (TauCeti.eq_coordinateOperator_coordinateCoeff
    (fun i : σ ↦ MvPolynomial.pderiv i) (pderiv_comm_end K) hdu ev hker hsep hD) f
  rw [TauCeti.coordinateOperator_apply] at happly
  rw [happly]
  refine sum_mem fun m hm ↦ sum_mem fun α hα ↦ ?_
  rw [mem_piAntidiag] at hα
  have hαle : (∑ i, α i) ≤ k := hα.1.trans_le (Nat.lt_succ_iff.mp (mem_range.mp hm))
  rw [smul_eq_mul]
  exact (coordDerivIdeal K k I).mul_mem_right _ (pderivMultiIndex_mem_coordDerivIdeal hαle hf)

/-- On `MvPolynomial σ K` over a field of characteristic zero (`[Finite σ]`), Grothendieck
derivative ideals compose with exact equality (`\label{thm:mcb_deriv_coord_eq}`). -/
theorem derivIdeal_derivIdeal_mvPolynomial [Finite σ] (j k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    derivIdeal K j (derivIdeal K k I) = derivIdeal K (j + k) I := by
  cases nonempty_fintype σ
  simp only [← coordDerivIdeal_eq_derivIdeal, coordDerivIdeal_coordDerivIdeal]
end CoordEqCharZero

/-! ### 3. Local Vanishing Order Drop at Arbitrary Primes -/
section OrderDrop
variable (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {R} in
/-- **Localized commutator order drop**: at any prime `p : PrimeSpectrum A`, an operator
`D ∈ TauCeti.differentialOperators R A A A k` sends elements lying in the `(m + k)`-th power of
the localized maximal ideal into its `m`-th power (`\label{thm:mcb_deriv_order_drop}`). -/
theorem algebraMap_apply_mem_maximalIdeal_pow {k m : ℕ} {D : A →ₗ[R] A}
    (hD : D ∈ TauCeti.differentialOperators R A A A k) (p : PrimeSpectrum A) {x : A}
    (hx : algebraMap A (Localization.AtPrime p.asIdeal) x ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) ^ (m + k)) :
    algebraMap A (Localization.AtPrime p.asIdeal) (D x) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) ^ m := by
  let L := Localization.AtPrime p.asIdeal
  let alMap := algebraMap A L
  induction k generalizing m D x with
  | zero =>
    rw [add_zero] at hx
    have hlin := TauCeti.mem_differentialOperators_zero_iff.mp hD x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hlin
    rw [hlin, map_mul]
    exact (IsLocalRing.maximalIdeal L ^ m).mul_mem_right (alMap (D 1)) hx
  | succ k ih =>
    have hmax : IsLocalRing.maximalIdeal L = p.asIdeal.map alMap :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    have hxmap : alMap x ∈ (p.asIdeal ^ (m + (k + 1))).map alMap := by
      rwa [Ideal.map_pow, ← hmax]
    obtain ⟨s, hs, hsx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl L _ x).mp hxmap
    have hDsx : alMap (D (s * x)) ∈ IsLocalRing.maximalIdeal L ^ m := by
      rw [hmax, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem alMap (apply_mem_pow_of_mem_pow_add hD p.asIdeal hsx)
    have hcomm_mem : alMap (TauCeti.smulCommutator R s D x) ∈ IsLocalRing.maximalIdeal L ^ m :=
      ih (TauCeti.smulCommutator_mem_differentialOperators hD s)
        (Ideal.pow_le_pow_right (Nat.le_succ (m + k)) hx)
    have hrel : s * D x = D (s * x) - TauCeti.smulCommutator R s D x := by
      rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, smul_eq_mul, sub_sub_cancel]
    have hsDx : alMap s * alMap (D x) ∈ IsLocalRing.maximalIdeal L ^ m := by
      rw [← map_mul, hrel, map_sub]
      exact sub_mem hDsx hcomm_mem
    obtain ⟨u, hu⟩ := IsLocalization.map_units L ⟨s, hs⟩
    have hu' : (u : L) = alMap s := hu
    rw [← hu'] at hsDx
    have hinv := (IsLocalRing.maximalIdeal L ^ m).mul_mem_left (↑u⁻¹ : L) hsDx
    rwa [Units.inv_mul_cancel_left] at hinv

/-- If `((m + k : ℕ) : ℕ∞) ≤ I.orderAt p`, then `(m : ℕ∞) ≤ (derivIdeal R k I).orderAt p`
(`\label{thm:mcb_deriv_order_drop}`). -/
theorem add_natCast_le_orderAt_imp_le_orderAt_derivIdeal {k m : ℕ} {I : Ideal A}
    {p : PrimeSpectrum A} (h : ((m + k : ℕ) : ℕ∞) ≤ I.orderAt p) :
    (m : ℕ∞) ≤ (derivIdeal R k I).orderAt p := by
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap] at h ⊢
  rw [derivIdeal_def, Ideal.span_le]
  rintro _ ⟨D, hD, f, hf, rfl⟩
  exact algebraMap_apply_mem_maximalIdeal_pow hD p (h hf)

/-- **Fundamental vanishing-order drop inequality**: at any prime ideal `p : PrimeSpectrum A`,
`I.orderAt p ≤ (derivIdeal R k I).orderAt p + k` (`\label{thm:mcb_deriv_order_drop}`). -/
theorem orderAt_le_orderAt_derivIdeal_add (k : ℕ) (I : Ideal A) (p : PrimeSpectrum A) :
    I.orderAt p ≤ (derivIdeal R k I).orderAt p + (k : ℕ∞) := by
  cases hord : (derivIdeal R k I).orderAt p with
  | top => simp
  | coe n =>
    rw [← Nat.cast_add]
    by_contra hlt
    rw [not_le] at hlt
    have hle : ((n + 1 + k : ℕ) : ℕ∞) ≤ I.orderAt p := by
      have hsucc : ((n + k : ℕ) : ℕ∞) + 1 ≤ I.orderAt p := Order.add_one_le_of_lt hlt
      have heq : ((n + k : ℕ) : ℕ∞) + 1 = ((n + 1 + k : ℕ) : ℕ∞) := by
        push_cast
        ring
      rwa [heq] at hsucc
    have hcon := add_natCast_le_orderAt_imp_le_orderAt_derivIdeal R hle
    rw [hord, Nat.cast_le] at hcon
    omega

/-- Truncated-subtraction form of local order drop at an arbitrary prime
(`\label{thm:mcb_deriv_order_drop}`). -/
theorem tsub_le_orderAt_derivIdeal (k : ℕ) (I : Ideal A) (p : PrimeSpectrum A) :
    I.orderAt p - (k : ℕ∞) ≤ (derivIdeal R k I).orderAt p :=
  tsub_le_iff_right.mpr (orderAt_le_orderAt_derivIdeal_add R k I p)
end OrderDrop
section CoordOrderDrop
variable {σ : Type*} [Fintype σ] (K : Type*) [CommRing K]
/-- Local order drop for coordinate derivative ideals at any prime of `MvPolynomial σ K`
(`\label{thm:mcb_deriv_order_drop}`). -/
theorem orderAt_le_orderAt_coordDerivIdeal_add (k : ℕ) (I : Ideal (MvPolynomial σ K))
    (p : PrimeSpectrum (MvPolynomial σ K)) :
    I.orderAt p ≤ (coordDerivIdeal K k I).orderAt p + (k : ℕ∞) :=
  (orderAt_le_orderAt_derivIdeal_add K k I p).trans
    (add_le_add (Ideal.orderAt_anti (coordDerivIdeal_le_derivIdeal K k I) p) le_rfl)
end CoordOrderDrop

/-! ### 4. Characteristic-Zero Derivative Criterion & Exact Order Drop at Rational Points -/
section PointMaximalField
variable {σ : Type*} (K : Type*) [Field K]
/-- Over a field `K`, `pointMaximalIdeal K a` is a maximal ideal of `MvPolynomial σ K`. -/
theorem instIsMaximalPointMaximalIdeal (a : σ → K) : (pointMaximalIdeal K a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval a) fun c ↦ ⟨C c, eval_C c⟩
attribute [local instance] instIsMaximalPointMaximalIdeal
/-- The `K`-rational point `⟨pointMaximalIdeal K a, _⟩` in `PrimeSpectrum (MvPolynomial σ K)`
(`\label{thm:mcb_deriv_char_zero}`). -/
def pointPrime (a : σ → K) : PrimeSpectrum (MvPolynomial σ K) :=
  ⟨pointMaximalIdeal K a, inferInstance⟩

@[simp] theorem pointPrime_asIdeal (a : σ → K) :
    (pointPrime K a).asIdeal = pointMaximalIdeal K a := rfl

/-- Over a field `K`, `(b : ℕ∞) ≤ I.orderAt (pointPrime K a)` iff `I ≤ pointMaximalIdeal K a ^ b`.
-/
theorem natCast_le_orderAt_pointPrime_iff (a : σ → K) (I : Ideal (MvPolynomial σ K)) (b : ℕ) :
    (b : ℕ∞) ≤ I.orderAt (pointPrime K a) ↔ I ≤ pointMaximalIdeal K a ^ b := by
  have hmax : (pointPrime K a).asIdeal.IsMaximal := instIsMaximalPointMaximalIdeal K a
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap]
  change I ≤ (IsLocalRing.maximalIdeal _ ^ b).under (MvPolynomial σ K) ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow (pointPrime K a).asIdeal
    (Localization.AtPrime (pointPrime K a).asIdeal) b]
  rfl
end PointMaximalField
attribute [local instance] instIsMaximalPointMaximalIdeal
section CharZeroOrderCriterion
variable {σ : Type*} (K : Type*) [Field K] [CharZero K]
/-- **Characteristic-zero partial-derivative criterion**: `f ∈ pointMaximalIdeal K a ^ b` iff all
multi-index partial derivatives of total order `< b` vanish at `a`
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem mem_pointMaximalIdeal_pow_iff_forall_pderivMultiIndex [Fintype σ] (a : σ → K) (b : ℕ)
    (f : MvPolynomial σ K) :
    f ∈ pointMaximalIdeal K a ^ b ↔
      ∀ α : σ → ℕ, (∑ i, α i) < b → MvPolynomial.eval a (pderivMultiIndex K α f) = 0 := by
  rw [mem_pointMaximalIdeal_pow_iff_taylor, MvPolynomial.mem_pow_idealOfVars_iff']
  refine ⟨fun h α hα ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [eval_pderivMultiIndex_eq_factorial_mul_coeff_taylor]
    have hdeg : Finsupp.degree (Finsupp.equivFunOnFinite.symm α) = ∑ i, α i := by
      simp [Finsupp.degree_eq_sum]
    rw [h _ (hdeg.trans_lt hα), mul_zero]
  · let α : σ → ℕ := d
    have hα : (∑ i, α i) < b := by
      have hdeg : Finsupp.degree d = ∑ i, α i := Finsupp.degree_eq_sum d
      omega
    have hev := h α hα
    have hsymm : Finsupp.equivFunOnFinite.symm α = d := by
      ext i
      rfl
    rw [eval_pderivMultiIndex_eq_factorial_mul_coeff_taylor, hsymm] at hev
    have hfac_pos : 0 < ∏ i : σ, (α i)! := prod_pos fun i _ ↦ Nat.factorial_pos (α i)
    have hfac_ne : ((∏ i : σ, (α i)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hfac_pos.ne'
    exact (mul_eq_zero.mp hev).resolve_left hfac_ne

/-- **Characteristic-zero derivative-ideal threshold criterion**: for `1 ≤ b`,
`(b : ℕ∞) ≤ I.orderAt (pointPrime K a)` iff `coordDerivIdeal K (b - 1) I ≤ pointMaximalIdeal K a`
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le [Fintype σ] (a : σ → K)
    (I : Ideal (MvPolynomial σ K)) {b : ℕ} (hb : 1 ≤ b) :
    (b : ℕ∞) ≤ I.orderAt (pointPrime K a) ↔
      coordDerivIdeal K (b - 1) I ≤ pointMaximalIdeal K a := by
  rw [natCast_le_orderAt_pointPrime_iff, coordDerivIdeal_def, Ideal.span_le]
  refine ⟨fun h ↦ ?_, fun h f hf ↦ ?_⟩
  · rintro _ ⟨α, hα, f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_pointMaximalIdeal_iff]
    exact (mem_pointMaximalIdeal_pow_iff_forall_pderivMultiIndex K a b f).mp (h hf) α (by omega)
  · rw [mem_pointMaximalIdeal_pow_iff_forall_pderivMultiIndex]
    intro α hα
    have hα' : (∑ i, α i) ≤ b - 1 := by omega
    have hgen : pderivMultiIndex K α f ∈
        {y | ∃ β : σ → ℕ, (∑ i, β i) ≤ b - 1 ∧ ∃ g ∈ I, pderivMultiIndex K β g = y} :=
      ⟨α, hα', f, hf, rfl⟩
    exact (mem_pointMaximalIdeal_iff K a _).mp (h hgen)

/-- Threshold criterion for `derivIdeal` in characteristic zero (`[Finite σ]`)
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem natCast_le_orderAt_pointPrime_iff_derivIdeal_le [Finite σ] (a : σ → K)
    (I : Ideal (MvPolynomial σ K)) {b : ℕ} (hb : 1 ≤ b) :
    (b : ℕ∞) ≤ I.orderAt (pointPrime K a) ↔
      derivIdeal K (b - 1) I ≤ pointMaximalIdeal K a := by
  cases nonempty_fintype σ
  rw [← coordDerivIdeal_eq_derivIdeal]
  exact natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le K a I hb

/-- **Exact vanishing-order drop in characteristic zero**:
`(coordDerivIdeal K k I).orderAt (pointPrime K a) = I.orderAt (pointPrime K a) - k`
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem orderAt_coordDerivIdeal_pointPrime [Fintype σ] (a : σ → K) (k : ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    (coordDerivIdeal K k I).orderAt (pointPrime K a) =
      I.orderAt (pointPrime K a) - (k : ℕ∞) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rcases n with _ | n
  · simp
  · have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le K a _ hn1]
    simp only [Nat.add_sub_cancel, coordDerivIdeal_coordDerivIdeal]
    have hpos : 1 ≤ n + 1 + k := by omega
    have hsub : n + 1 + k - 1 = n + k := by omega
    have hiff := natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le K a I hpos
    rw [hsub] at hiff
    rw [← hiff]
    cases I.orderAt (pointPrime K a) with
    | top => simp
    | coe m =>
      have hsub_m : ((m : ℕ) : ℕ∞) - (k : ℕ∞) = ((m - k : ℕ) : ℕ∞) := rfl
      rw [hsub_m, Nat.cast_le, Nat.cast_le]
      omega

/-- Additive exact order-drop identity when `(k : ℕ∞) ≤ I.orderAt (pointPrime K a)`
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem orderAt_coordDerivIdeal_add_eq_of_le [Fintype σ] (a : σ → K) {k : ℕ}
    {I : Ideal (MvPolynomial σ K)} (hk : (k : ℕ∞) ≤ I.orderAt (pointPrime K a)) :
    (coordDerivIdeal K k I).orderAt (pointPrime K a) + (k : ℕ∞) =
      I.orderAt (pointPrime K a) := by
  rw [orderAt_coordDerivIdeal_pointPrime]
  exact tsub_add_cancel_of_le hk

/-- Exact vanishing-order drop for `derivIdeal K k I` at `pointPrime K a` (`[Finite σ]`)
(`\label{thm:mcb_deriv_char_zero}`). -/
theorem orderAt_derivIdeal_pointPrime [Finite σ] (a : σ → K) (k : ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    (derivIdeal K k I).orderAt (pointPrime K a) = I.orderAt (pointPrime K a) - (k : ℕ∞) := by
  cases nonempty_fintype σ
  rw [← coordDerivIdeal_eq_derivIdeal]
  exact orderAt_coordDerivIdeal_pointPrime K a k I
end CharZeroOrderCriterion

/-! ### 5. Marked Polynomial Ideals and Singular-Locus Invariance -/
/-- A *marked polynomial ideal* `(I, b)` over `MvPolynomial σ K` with marking multiplicity `b : ℕ`
(`\label{def:mcb_deriv_marked}`). -/
@[ext] structure MarkedPolyIdeal (σ K : Type*) [CommRing K] where
  /-- The underlying ideal in `MvPolynomial σ K`. -/
  ideal : Ideal (MvPolynomial σ K)
  /-- The marking multiplicity threshold in `ℕ`. -/
  mult : ℕ

namespace MarkedPolyIdeal
section CommRing
variable {σ K : Type*} [CommRing K]
/-- The prime-spectrum singular locus `{p | b ≤ I.orderAt p}` (`\label{def:mcb_deriv_marked}`). -/
def singularSet (M : MarkedPolyIdeal σ K) : Set (PrimeSpectrum (MvPolynomial σ K)) :=
  {p | (M.mult : ℕ∞) ≤ M.ideal.orderAt p}

@[simp] theorem mem_singularSet_iff (M : MarkedPolyIdeal σ K)
    (p : PrimeSpectrum (MvPolynomial σ K)) :
    p ∈ M.singularSet ↔ (M.mult : ℕ∞) ≤ M.ideal.orderAt p := Iff.rfl

/-- `M` is *resolved* when its prime-spectrum singular locus is empty
(`\label{def:mcb_deriv_marked}`). -/
def IsResolved (M : MarkedPolyIdeal σ K) : Prop := M.singularSet = ∅

@[simp] theorem isResolved_iff (M : MarkedPolyIdeal σ K) : M.IsResolved ↔ M.singularSet = ∅ :=
  Iff.rfl

/-- The `k`-th Grothendieck marked derivative `(derivIdeal K k I, b - k)`
(`\label{def:mcb_deriv_marked}`). -/
def grothendieckDeriv (k : ℕ) (M : MarkedPolyIdeal σ K) : MarkedPolyIdeal σ K :=
  ⟨derivIdeal K k M.ideal, M.mult - k⟩

/-- The `k`-th coordinate marked derivative `(coordDerivIdeal K k I, b - k)`
(`\label{def:mcb_deriv_marked}`). -/
def deriv [Fintype σ] (k : ℕ) (M : MarkedPolyIdeal σ K) : MarkedPolyIdeal σ K :=
  ⟨coordDerivIdeal K k M.ideal, M.mult - k⟩

/-- Unconditional singular-locus inclusion `Sing(I, b) ⊆ Sing(𝒟^{≤ k}(I), b - k)`
(`\label{prop:mcb_deriv_marked_sing}`). -/
theorem singularSet_subset_grothendieckDeriv (k : ℕ) (M : MarkedPolyIdeal σ K) :
    M.singularSet ⊆ (M.grothendieckDeriv k).singularSet := by
  intro p hp
  rw [mem_singularSet_iff] at hp ⊢
  change ((M.mult - k : ℕ) : ℕ∞) ≤ (derivIdeal K k M.ideal).orderAt p
  by_cases hle : M.mult ≤ k
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    exact zero_le
  · rw [not_le] at hle
    have hadd : ((M.mult - k + k : ℕ) : ℕ∞) ≤ M.ideal.orderAt p := by
      rwa [Nat.sub_add_cancel hle.le]
    exact add_natCast_le_orderAt_imp_le_orderAt_derivIdeal K hadd

/-- Unconditional singular-locus inclusion `Sing(I, b) ⊆ Sing(𝒟_{coord}^{≤ k}(I), b - k)`
(`\label{prop:mcb_deriv_marked_sing}`). -/
theorem singularSet_subset_deriv [Fintype σ] (k : ℕ) (M : MarkedPolyIdeal σ K) :
    M.singularSet ⊆ (M.deriv k).singularSet := fun p hp ↦
  (singularSet_subset_grothendieckDeriv k M hp).trans
    (Ideal.orderAt_anti (coordDerivIdeal_le_derivIdeal K k M.ideal) p)
end CommRing
section Field
variable {σ K : Type*} [Field K]
/-- The `K`-rational singular locus `{a : σ → K | b ≤ I.orderAt (pointPrime K a)}`
(`\label{def:mcb_deriv_marked}`). -/
def rationalSingularSet (M : MarkedPolyIdeal σ K) : Set (σ → K) :=
  {a | (M.mult : ℕ∞) ≤ M.ideal.orderAt (pointPrime K a)}

@[simp] theorem mem_rationalSingularSet_iff (M : MarkedPolyIdeal σ K) (a : σ → K) :
    a ∈ M.rationalSingularSet ↔ (M.mult : ℕ∞) ≤ M.ideal.orderAt (pointPrime K a) := Iff.rfl

/-- Over any field, `Sing_K(I, b) ⊆ Sing_K(𝒟_{coord}^{≤ k}(I), b - k)`
(`\label{prop:mcb_deriv_marked_sing}`). -/
theorem rationalSingularSet_subset_deriv [Fintype σ] (k : ℕ) (M : MarkedPolyIdeal σ K) :
    M.rationalSingularSet ⊆ (M.deriv k).rationalSingularSet :=
  fun _ ha ↦ singularSet_subset_deriv k M ha

/-- Over a field of characteristic zero, Grothendieck and coordinate marked derivatives coincide
(`\label{prop:mcb_deriv_marked_sing}`). -/
theorem grothendieckDeriv_eq_deriv [CharZero K] [Fintype σ] (k : ℕ) (M : MarkedPolyIdeal σ K) :
    M.grothendieckDeriv k = M.deriv k := by
  ext : 1
  · exact (coordDerivIdeal_eq_derivIdeal K k M.ideal).symm
  · rfl

/-- **Exact rational singular-locus invariance in characteristic zero**: for `k < M.mult`,
`(M.deriv k).rationalSingularSet = M.rationalSingularSet` (`\label{prop:mcb_deriv_marked_sing}`). -/
theorem rationalSingularSet_deriv_eq [CharZero K] [Fintype σ] {k : ℕ} {M : MarkedPolyIdeal σ K}
    (hk : k < M.mult) :
    (M.deriv k).rationalSingularSet = M.rationalSingularSet := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ rationalSingularSet_subset_deriv k M ha⟩
  rw [mem_rationalSingularSet_iff] at ha ⊢
  change ((M.mult - k : ℕ) : ℕ∞) ≤ (coordDerivIdeal K k M.ideal).orderAt (pointPrime K a) at ha
  rw [orderAt_coordDerivIdeal_pointPrime] at ha
  cases hord : M.ideal.orderAt (pointPrime K a) with
  | top => simp
  | coe m =>
    rw [hord] at ha
    have hle : M.mult - k ≤ m - k := Nat.cast_le.mp ha
    rw [Nat.cast_le]
    omega
end Field
end MarkedPolyIdeal

/-! ### 6. Concrete Non-Vacuity Witnesses Over `ℚ` & Characteristic-`p` Counterexample -/
section CuspWitness
/-- The semicubical cusp polynomial `X₀ ^ 2 - X₁ ^ 3 ∈ ℚ[X₀, X₁]`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def cuspPoly : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 - X 1 ^ 3

/-- The semicubical cusp ideal `⟨X₀ ^ 2 - X₁ ^ 3⟩`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def cuspIdeal : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {cuspPoly}

/-- The marked cusp ideal `(⟨X₀ ^ 2 - X₁ ^ 3⟩, 2)`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def cuspMarked : MarkedPolyIdeal (Fin 2) ℚ := ⟨cuspIdeal, 2⟩

private lemma pderiv_zero_cuspPoly : MvPolynomial.pderiv 0 cuspPoly = 2 * X 0 := by
  unfold cuspPoly
  rw [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private lemma pderiv_one_cuspPoly : MvPolynomial.pderiv 1 cuspPoly = -3 * X 1 ^ 2 := by
  unfold cuspPoly
  rw [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- `coordDerivIdeal ℚ 1 cuspIdeal = Ideal.span {X 0, X 1 ^ 2}`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem coordDerivIdeal_one_cuspIdeal :
    coordDerivIdeal ℚ 1 cuspIdeal = Ideal.span {X 0, X 1 ^ 2} := by
  unfold cuspIdeal
  rw [coordDerivIdeal_one_span_singleton]
  let S : Set (MvPolynomial (Fin 2) ℚ) :=
    insert cuspPoly (Set.range fun i : Fin 2 ↦ MvPolynomial.pderiv i cuspPoly)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro g (rfl | ⟨i, rfl⟩)
    · unfold cuspPoly
      have hx0 : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ Ideal.span {X 0, X 1 ^ 2} := by
        rw [sq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hx1 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 ∈ Ideal.span {X 0, X 1 ^ 2} := by
        have hpow : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 = X 1 * X 1 ^ 2 := by ring
        rw [hpow]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      exact sub_mem hx0 hx1
    · fin_cases i
      · dsimp
        rw [pderiv_zero_cuspPoly]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · dsimp
        rw [pderiv_one_cuspPoly]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rintro g (rfl | rfl)
    · have hmem : 2 * (X 0 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span S :=
        pderiv_zero_cuspPoly ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      have hscale := (Ideal.span S).mul_mem_left (C (2⁻¹ : ℚ)) hmem
      have heq : C (2⁻¹ : ℚ) * (2 * (X 0 : MvPolynomial (Fin 2) ℚ)) = X 0 := by
        rw [← mul_assoc, ← map_ofNat C 2, ← map_mul, show (2⁻¹ : ℚ) * 2 = 1 by norm_num, map_one,
          one_mul]
      rwa [heq] at hscale
    · have hmem : -3 * (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ Ideal.span S :=
        pderiv_one_cuspPoly ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
      have hscale := (Ideal.span S).mul_mem_left (C (-3⁻¹ : ℚ)) hmem
      have hc : (-3 : MvPolynomial (Fin 2) ℚ) = C (-3 : ℚ) := by rw [← map_ofNat C 3, ← map_neg]
      have heq : C (-3⁻¹ : ℚ) * (-3 * (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2) = X 1 ^ 2 := by
        rw [hc, ← mul_assoc, ← map_mul, show (-3⁻¹ : ℚ) * (-3) = 1 by norm_num, map_one, one_mul]
      rwa [heq] at hscale

/-- `coordDerivIdeal ℚ 2 cuspIdeal = ⊤` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem coordDerivIdeal_two_cuspIdeal : coordDerivIdeal ℚ 2 cuspIdeal = ⊤ := by
  change coordDerivIdeal ℚ (1 + 1) cuspIdeal = ⊤
  rw [← coordDerivIdeal_coordDerivIdeal, coordDerivIdeal_one_cuspIdeal, Ideal.eq_top_iff_one]
  exact pderiv_X_self (R := ℚ) (0 : Fin 2) ▸
    pderiv_mem_coordDerivIdeal_one 0 (Ideal.subset_span (by simp))

/-- The semicubical cusp ideal has exact local vanishing order `2` at the origin
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem orderAt_cuspIdeal_origin :
    cuspIdeal.orderAt (pointPrime ℚ (0 : Fin 2 → ℚ)) = 2 := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have h3 : ((3 : ℕ) : ℕ∞) ≤ cuspIdeal.orderAt (pointPrime ℚ 0) := Order.add_one_le_of_lt hlt
    rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le ℚ 0 cuspIdeal (by decide),
      show 3 - 1 = 2 from rfl, coordDerivIdeal_two_cuspIdeal, top_le_iff] at h3
    exact (Ideal.IsMaximal.ne_top inferInstance) h3
  · change ((2 : ℕ) : ℕ∞) ≤ cuspIdeal.orderAt (pointPrime ℚ 0)
    rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le ℚ 0 cuspIdeal (by decide),
      show 2 - 1 = 1 from rfl, coordDerivIdeal_one_cuspIdeal, Ideal.span_le]
    rintro g (rfl | rfl)
    · simp [mem_pointMaximalIdeal_iff]
    · simp [mem_pointMaximalIdeal_iff]

/-- First coordinate derivative drops the vanishing order of `cuspIdeal` at the origin from `2` to
`1` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem orderAt_deriv_one_cuspIdeal_origin :
    (coordDerivIdeal ℚ 1 cuspIdeal).orderAt (pointPrime ℚ (0 : Fin 2 → ℚ)) = 1 := by
  rw [orderAt_coordDerivIdeal_pointPrime, orderAt_cuspIdeal_origin]
  rfl

/-- `cuspMarked` is NOT resolved, since the origin belongs to its singular locus
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem not_isResolved_cuspMarked : ¬ cuspMarked.IsResolved := by
  intro hres
  have hmem : pointPrime ℚ 0 ∈ cuspMarked.singularSet := by
    rw [MarkedPolyIdeal.mem_singularSet_iff]
    dsimp [cuspMarked]
    rw [orderAt_cuspIdeal_origin]
  rw [MarkedPolyIdeal.isResolved_iff] at hres
  rw [hres] at hmem
  exact hmem

/-- Applying `deriv 2` to `(cuspIdeal, 3)` yields `(⊤, 1)`, which is globally resolved on all of
`PrimeSpectrum` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem isResolved_cuspMarked_three_deriv_two :
    ((⟨cuspIdeal, 3⟩ : MarkedPolyIdeal (Fin 2) ℚ).deriv 2).IsResolved := by
  rw [MarkedPolyIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [MarkedPolyIdeal.mem_singularSet_iff] at hp
  dsimp [MarkedPolyIdeal.deriv] at hp
  rw [coordDerivIdeal_two_cuspIdeal, Ideal.orderAt_top] at hp
  exact absurd hp (by decide)
end CuspWitness
section WhitneyWitness
/-- The Whitney umbrella polynomial `X₀ ^ 2 - X₁ ^ 2 * X₂ ∈ ℚ[X₀, X₁, X₂]`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def whitneyPoly : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 - X 1 ^ 2 * X 2

/-- The Whitney umbrella ideal `⟨X₀ ^ 2 - X₁ ^ 2 * X₂⟩`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def whitneyIdeal : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {whitneyPoly}

/-- The marked Whitney umbrella ideal `(⟨X₀ ^ 2 - X₁ ^ 2 * X₂⟩, 2)`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def whitneyMarked : MarkedPolyIdeal (Fin 3) ℚ := ⟨whitneyIdeal, 2⟩

private lemma pderiv_zero_whitneyPoly : MvPolynomial.pderiv 0 whitneyPoly = 2 * X 0 := by
  unfold whitneyPoly
  rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  ring

private lemma pderiv_one_whitneyPoly : MvPolynomial.pderiv 1 whitneyPoly = -2 * (X 1 * X 2) := by
  unfold whitneyPoly
  rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma pderiv_two_whitneyPoly : MvPolynomial.pderiv 2 whitneyPoly = -(X 1 ^ 2) := by
  unfold whitneyPoly
  rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- `coordDerivIdeal ℚ 1 whitneyIdeal = Ideal.span {X 0, X 1 * X 2, X 1 ^ 2}`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem coordDerivIdeal_one_whitneyIdeal :
    coordDerivIdeal ℚ 1 whitneyIdeal = Ideal.span {X 0, X 1 * X 2, X 1 ^ 2} := by
  unfold whitneyIdeal
  rw [coordDerivIdeal_one_span_singleton]
  let S : Set (MvPolynomial (Fin 3) ℚ) :=
    insert whitneyPoly (Set.range fun i : Fin 3 ↦ MvPolynomial.pderiv i whitneyPoly)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro g (rfl | ⟨i, rfl⟩)
    · unfold whitneyPoly
      have h0 : (X 0 : MvPolynomial (Fin 3) ℚ) ^ 2 ∈ Ideal.span {X 0, X 1 * X 2, X 1 ^ 2} := by
        rw [sq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have h1 : (X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 * X 2 ∈
          Ideal.span {X 0, X 1 * X 2, X 1 ^ 2} :=
        Ideal.mul_mem_right (X 2) _ (Ideal.subset_span (by simp))
      exact sub_mem h0 h1
    · fin_cases i
      · dsimp
        rw [pderiv_zero_whitneyPoly]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · dsimp
        rw [pderiv_one_whitneyPoly]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · dsimp
        rw [pderiv_two_whitneyPoly]
        exact neg_mem (Ideal.subset_span (by simp))
  · rintro g (rfl | rfl | rfl)
    · have hmem : 2 * (X 0 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span S :=
        pderiv_zero_whitneyPoly ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      have hscale := (Ideal.span S).mul_mem_left (C (2⁻¹ : ℚ)) hmem
      have heq : C (2⁻¹ : ℚ) * (2 * (X 0 : MvPolynomial (Fin 3) ℚ)) = X 0 := by
        rw [← mul_assoc, ← map_ofNat C 2, ← map_mul, show (2⁻¹ : ℚ) * 2 = 1 by norm_num, map_one,
          one_mul]
      rwa [heq] at hscale
    · have hmem : -2 * ((X 1 : MvPolynomial (Fin 3) ℚ) * X 2) ∈ Ideal.span S :=
        pderiv_one_whitneyPoly ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
      have hscale := (Ideal.span S).mul_mem_left (C (-2⁻¹ : ℚ)) hmem
      have hc : (-2 : MvPolynomial (Fin 3) ℚ) = C (-2 : ℚ) := by rw [← map_ofNat C 2, ← map_neg]
      have heq : C (-2⁻¹ : ℚ) * (-2 * ((X 1 : MvPolynomial (Fin 3) ℚ) * X 2)) = X 1 * X 2 := by
        rw [hc, ← mul_assoc, ← map_mul, show (-2⁻¹ : ℚ) * (-2) = 1 by norm_num, map_one, one_mul]
      rwa [heq] at hscale
    · have hmem : -((X 1 : MvPolynomial (Fin 3) ℚ) ^ 2) ∈ Ideal.span S :=
        pderiv_two_whitneyPoly ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
      exact neg_mem_iff.mp hmem

/-- `coordDerivIdeal ℚ 2 whitneyIdeal = ⊤` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem coordDerivIdeal_two_whitneyIdeal : coordDerivIdeal ℚ 2 whitneyIdeal = ⊤ := by
  change coordDerivIdeal ℚ (1 + 1) whitneyIdeal = ⊤
  rw [← coordDerivIdeal_coordDerivIdeal, coordDerivIdeal_one_whitneyIdeal, Ideal.eq_top_iff_one]
  exact pderiv_X_self (R := ℚ) (0 : Fin 3) ▸
    pderiv_mem_coordDerivIdeal_one 0 (Ideal.subset_span (by simp))

/-- Applying `deriv 2` to `(whitneyIdeal, 3)` yields `(⊤, 1)`, which is globally resolved on all of
`PrimeSpectrum` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem isResolved_whitneyMarked_three_deriv_two :
    ((⟨whitneyIdeal, 3⟩ : MarkedPolyIdeal (Fin 3) ℚ).deriv 2).IsResolved := by
  rw [MarkedPolyIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [MarkedPolyIdeal.mem_singularSet_iff] at hp
  dsimp [MarkedPolyIdeal.deriv] at hp
  rw [coordDerivIdeal_two_whitneyIdeal, Ideal.orderAt_top] at hp
  exact absurd hp (by decide)

/-- Along the entire `X₂`-axis `![0, 0, t]`, `whitneyIdeal` has vanishing order `2`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem orderAt_whitneyIdeal_handle (t : ℚ) :
    whitneyIdeal.orderAt (pointPrime ℚ ![0, 0, t]) = 2 := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have h3 : ((3 : ℕ) : ℕ∞) ≤ whitneyIdeal.orderAt (pointPrime ℚ ![0, 0, t]) :=
      Order.add_one_le_of_lt hlt
    rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le ℚ ![0, 0, t] whitneyIdeal (by decide),
      show 3 - 1 = 2 from rfl, coordDerivIdeal_two_whitneyIdeal, top_le_iff] at h3
    exact (Ideal.IsMaximal.ne_top inferInstance) h3
  · change ((2 : ℕ) : ℕ∞) ≤ whitneyIdeal.orderAt (pointPrime ℚ ![0, 0, t])
    rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le ℚ ![0, 0, t] whitneyIdeal (by decide),
      show 2 - 1 = 1 from rfl, coordDerivIdeal_one_whitneyIdeal, Ideal.span_le]
    rintro g (rfl | rfl | rfl)
    · simp [mem_pointMaximalIdeal_iff]
    · simp [mem_pointMaximalIdeal_iff]
    · simp [mem_pointMaximalIdeal_iff]

/-- The smooth surface point `![1, 1, 1]` lies on `V(whitneyPoly)` yet outside
`whitneyMarked.rationalSingularSet` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem notMem_rationalSingularSet_whitneyMarked_smooth :
    MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℚ) whitneyPoly = 0 ∧
      (![1, 1, 1] : Fin 3 → ℚ) ∉ whitneyMarked.rationalSingularSet := by
  refine ⟨by simp [whitneyPoly], ?_⟩
  rw [MarkedPolyIdeal.mem_rationalSingularSet_iff]
  change ¬ ((2 : ℕ) : ℕ∞) ≤ whitneyIdeal.orderAt (pointPrime ℚ ![1, 1, 1])
  rw [natCast_le_orderAt_pointPrime_iff_coordDerivIdeal_le ℚ ![1, 1, 1] whitneyIdeal (by decide),
    show 2 - 1 = 1 from rfl, coordDerivIdeal_one_whitneyIdeal]
  intro hle
  have hx0 : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ pointMaximalIdeal ℚ ![1, 1, 1] :=
    hle (Ideal.subset_span (by simp))
  rw [mem_pointMaximalIdeal_iff, eval_X] at hx0
  exact one_ne_zero hx0
end WhitneyWitness
section CharPCounterexample
/-- Kollár's characteristic-`p` counterexample polynomial `X₀ ^ p ∈ (ZMod p)[X₀]`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`, Kollár 2007 Example 3.45). -/
def charPCounterexamplePoly (p : ℕ) : MvPolynomial (Fin 1) (ZMod p) := X 0 ^ p

/-- The principal ideal `⟨X₀ ^ p⟩` in `MvPolynomial (Fin 1) (ZMod p)`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
def charPCounterexampleIdeal (p : ℕ) : Ideal (MvPolynomial (Fin 1) (ZMod p)) :=
  Ideal.span {charPCounterexamplePoly p}

private lemma pderiv_charPCounterexamplePoly (p : ℕ) (i : Fin 1) :
    MvPolynomial.pderiv i (charPCounterexamplePoly p) = 0 := by
  unfold charPCounterexamplePoly
  rw [MvPolynomial.pderiv_pow, CharP.cast_eq_zero (MvPolynomial (Fin 1) (ZMod p)) p, zero_mul,
    zero_mul]

/-- Every multi-index partial derivative of order `≥ 1` of `X₀ ^ p` over `ZMod p` vanishes
identically (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem pderivMultiIndex_charPCounterexamplePoly_of_pos (p : ℕ) {α : Fin 1 → ℕ}
    (hα : 1 ≤ ∑ i : Fin 1, α i) :
    pderivMultiIndex (ZMod p) α (charPCounterexamplePoly p) = 0 := by
  rw [Fin.sum_univ_one] at hα
  have hsingle : α = Pi.single 0 (α 0) := by
    ext j
    fin_cases j
    simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
  rw [hsingle, hm, pderivMultiIndex_single, pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe,
    pderiv_charPCounterexamplePoly, map_zero]

/-- For EVERY `k : ℕ`, `coordDerivIdeal (ZMod p) k ⟨X₀ ^ p⟩ = ⟨X₀ ^ p⟩`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem coordDerivIdeal_charPCounterexampleIdeal_eq_self (p : ℕ) (k : ℕ) :
    coordDerivIdeal (ZMod p) k (charPCounterexampleIdeal p) = charPCounterexampleIdeal p := by
  have hone : coordDerivIdeal (ZMod p) 1 (charPCounterexampleIdeal p) =
      charPCounterexampleIdeal p := by
    unfold charPCounterexampleIdeal
    rw [coordDerivIdeal_one_span_singleton]
    refine le_antisymm (Ideal.span_le.mpr ?_)
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    rintro g (rfl | ⟨i, rfl⟩)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · dsimp
      rw [pderiv_charPCounterexamplePoly]
      exact zero_mem _
  induction k with
  | zero => exact coordDerivIdeal_zero (ZMod p) _
  | succ k ih => rw [← coordDerivIdeal_coordDerivIdeal (ZMod p) k 1, hone, ih]

/-- `⟨X₀ ^ p⟩` has exact local vanishing order `p` at the origin of `MvPolynomial (Fin 1) (ZMod p)`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem orderAt_charPCounterexampleIdeal_origin (p : ℕ) [Fact p.Prime] :
    (charPCounterexampleIdeal p).orderAt (pointPrime (ZMod p) (0 : Fin 1 → ZMod p)) =
      (p : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have hle : ((p + 1 : ℕ) : ℕ∞) ≤ (charPCounterexampleIdeal p).orderAt (pointPrime (ZMod p) 0) :=
      Order.add_one_le_of_lt hlt
    rw [natCast_le_orderAt_pointPrime_iff] at hle
    have hmem : charPCounterexamplePoly p ∈ pointMaximalIdeal (ZMod p) 0 ^ (p + 1) :=
      hle (Ideal.subset_span (Set.mem_singleton _))
    rw [mem_pointMaximalIdeal_pow_iff_taylor, MvPolynomial.taylor_zero,
      MvPolynomial.mem_pow_idealOfVars_iff'] at hmem
    have hcoeff := hmem (Finsupp.single 0 p) (by simp)
    have hone : (charPCounterexamplePoly p).coeff (Finsupp.single 0 p) = 1 := by
      unfold charPCounterexamplePoly
      simp [MvPolynomial.X_pow_eq_monomial]
    exact one_ne_zero (hone ▸ hcoeff)
  · rw [natCast_le_orderAt_pointPrime_iff]
    unfold charPCounterexampleIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_pointMaximalIdeal_pow_iff_taylor, MvPolynomial.taylor_zero,
      MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    unfold charPCounterexamplePoly
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    rintro rfl
    simp at hd

/-- **Sharpness 1 (Failure of order drop in characteristic `p`)**:
`(coordDerivIdeal (ZMod p) 1 ⟨X₀ ^ p⟩).orderAt (pointPrime (ZMod p) 0) = p ≠ p - 1`
(`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem orderAt_coordDerivIdeal_one_charPCounterexample_ne (p : ℕ) [Fact p.Prime] :
    (coordDerivIdeal (ZMod p) 1 (charPCounterexampleIdeal p)).orderAt
        (pointPrime (ZMod p) (0 : Fin 1 → ZMod p)) = (p : ℕ∞) ∧
      (coordDerivIdeal (ZMod p) 1 (charPCounterexampleIdeal p)).orderAt
        (pointPrime (ZMod p) (0 : Fin 1 → ZMod p)) ≠ ((p - 1 : ℕ) : ℕ∞) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [coordDerivIdeal_charPCounterexampleIdeal_eq_self, orderAt_charPCounterexampleIdeal_origin]
  refine ⟨rfl, fun heq ↦ ?_⟩
  rw [Nat.cast_inj] at heq
  omega

/-- **Sharpness 2 (Failure of partial-derivative criterion in characteristic `p`)**:
`coordDerivIdeal (ZMod p) p ⟨X₀ ^ p⟩ ≤ pointMaximalIdeal (ZMod p) 0`, yet
`X₀ ^ p ∉ pointMaximalIdeal (ZMod p) 0 ^ (p + 1)` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem charPCounterexample_deriv_criterion_fails (p : ℕ) [Fact p.Prime] :
    coordDerivIdeal (ZMod p) p (charPCounterexampleIdeal p) ≤ pointMaximalIdeal (ZMod p) 0 ∧
      charPCounterexamplePoly p ∉ pointMaximalIdeal (ZMod p) 0 ^ (p + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · rw [coordDerivIdeal_charPCounterexampleIdeal_eq_self]
    unfold charPCounterexampleIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_pointMaximalIdeal_iff]
    unfold charPCounterexamplePoly
    simp [zero_pow hp_pos.ne']
  · intro hmem
    have hle : ((p + 1 : ℕ) : ℕ∞) ≤ (charPCounterexampleIdeal p).orderAt (pointPrime (ZMod p) 0) :=
      (natCast_le_orderAt_pointPrime_iff (ZMod p) 0 (charPCounterexampleIdeal p) (p + 1)).mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    rw [orderAt_charPCounterexampleIdeal_origin, Nat.cast_le] at hle
    omega

/-- **Sharpness 3 (Failure of marked rational singular-locus invariance in characteristic `p`)**:
for `M = (⟨X₀ ^ p⟩, p + 1)` and `k = p < p + 1`, `0 ∉ M.rationalSingularSet` yet
`0 ∈ (M.deriv p).rationalSingularSet` (`\label{rem:mcb_deriv_witnesses_and_char_p}`). -/
theorem charPCounterexample_rationalSingularSet_deriv_ne (p : ℕ) [Fact p.Prime] :
    let M : MarkedPolyIdeal (Fin 1) (ZMod p) := ⟨charPCounterexampleIdeal p, p + 1⟩
    (0 : Fin 1 → ZMod p) ∉ M.rationalSingularSet ∧
      (0 : Fin 1 → ZMod p) ∈ (M.deriv p).rationalSingularSet := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · rw [MarkedPolyIdeal.mem_rationalSingularSet_iff]
    dsimp
    rw [orderAt_charPCounterexampleIdeal_origin, Nat.cast_le]
    omega
  · rw [MarkedPolyIdeal.mem_rationalSingularSet_iff]
    change ((p + 1 - p : ℕ) : ℕ∞) ≤
      (coordDerivIdeal (ZMod p) p (charPCounterexampleIdeal p)).orderAt (pointPrime (ZMod p) 0)
    rw [coordDerivIdeal_charPCounterexampleIdeal_eq_self, orderAt_charPCounterexampleIdeal_origin,
      Nat.add_sub_cancel_left, Nat.cast_le]
    exact hp_pos
end CharPCounterexample
end AlgebraicGeometry.MaximalContactBlowup.DerivativeIdeal
