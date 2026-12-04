module

public import PaperLib.NumberTheory.ExponentialSum.LaurentPolyPrime

import PaperLib.Data.ZMod.CongruenceRootBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Prime-Power Stationary Phase, Composite Bounds, and Equidistribution for Laurent Polynomials

This module develops the unconditional equidistribution theory for multivariate integer Laurent
polynomials $f \in \mathbb{Z}[x_1^{\pm 1}, \dots, x_m^{\pm 1}]$ satisfying Condition `(H)`:

1. Formal partial derivatives `AddMonoidAlgebra.laurentDeriv` and square-zero prime-power Taylor
   expansions modulo $p^{2\beta}$ and $p^{2\beta+1}$.
2. Prime-power stationary phase: additive orthogonality eliminates non-critical fibers along the
   Condition-`(H)` coordinate, and `Polynomial.card_unitCongrRootsFinset_le_rpow` combined with
   `ExponentialSum.exists_pos_norm_laurentTwistedExpSum_prime_le` yields
   $\|K(a f, p^\alpha)\| \le C_2 (p^\alpha)^{m - 1/(3d)}$ for $p \nmid D$, $\alpha \ge 1$,
   $p \nmid a$.
3. Composite bounds via twisted CRT multiplicativity (`Nat.recOnPrimeCoprime`), smooth-part
   factorization $q = \chi_D(q) \cdot (q / \chi_D(q))$, the average bound
   $\sum_{1 \le q < X} \chi_D(q)^\theta \ll X$, and partial sums of $\|K(k f, q)\|$.
4. Coprime-tuple index set $I_{m+1}(x)$ (`ExponentialSum.coprimeTupleSet`), exact totient-power
   count (with the $q = 1$ counterexample), lower bound `# I_{m+1}(x) ≫_ε x^{m + 1 - ε}`, and
   unconditional Weyl equidistribution under Condition `(H)`.
-/

@[expose] public section

open Finset Filter Topology

/-! ### 1. Formal partial derivatives of multivariate integer Laurent polynomials -/

namespace AddMonoidAlgebra

section LaurentDeriv

variable {m : ℕ}

/-- Formal partial derivative $\partial_i f$ of a multivariate integer Laurent polynomial
`f : AddMonoidAlgebra ℤ (Fin m → ℤ)` in coordinate `i : Fin m`. -/
noncomputable def laurentDeriv (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    AddMonoidAlgebra ℤ (Fin m → ℤ) :=
  f.coeff.sum fun e c ↦ single (Function.update e i (e i - 1)) (e i * c)

/-- Definitional expansion of `AddMonoidAlgebra.laurentDeriv`. -/
theorem laurentDeriv_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    f.laurentDeriv i =
      f.coeff.sum fun e c ↦ single (Function.update e i (e i - 1)) (e i * c) := rfl

@[simp, grind =]
theorem laurentDeriv_zero (i : Fin m) :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).laurentDeriv i = 0 := by simp [laurentDeriv_def]

@[simp, grind =]
theorem laurentDeriv_single (e : Fin m → ℤ) (c : ℤ) (i : Fin m) :
    (single e c).laurentDeriv i = single (Function.update e i (e i - 1)) (e i * c) := by
  rw [laurentDeriv_def, coeff_single, Finsupp.sum_single_index (by simp)]

@[simp, grind =]
theorem laurentDeriv_add (f g : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    (f + g).laurentDeriv i = f.laurentDeriv i + g.laurentDeriv i := by
  rw [laurentDeriv_def, laurentDeriv_def, laurentDeriv_def, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add]; simp)

theorem laurentDeriv_smul (a : ℤ) (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    (a • f).laurentDeriv i = a • f.laurentDeriv i := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [smul_add, laurentDeriv_add, laurentDeriv_add, smul_add, h₁, h₂]
  | single e c =>
    rw [smul_single, laurentDeriv_single, laurentDeriv_single, smul_single, smul_eq_mul,
      smul_eq_mul]
    congr 1; ring

/-- Exact coefficient formula for `AddMonoidAlgebra.laurentDeriv`. -/
theorem coeff_laurentDeriv (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) (e : Fin m → ℤ) :
    (f.laurentDeriv i).coeff e = (e i + 1) * f.coeff (Function.update e i (e i + 1)) := by
  classical
  rw [laurentDeriv_def, Finsupp.sum, coeff_sum, Finset.sum_apply']
  let e' : Fin m → ℤ := Function.update e i (e i + 1)
  have hup : Function.update e' i (e' i - 1) = e := by
    funext j; by_cases h : j = i <;> simp [e', h]
  have hterm : ∀ d, (single (Function.update d i (d i - 1)) (d i * f.coeff d)).coeff e =
      if d = e' then (e i + 1) * f.coeff e' else 0 := fun d ↦ by
    rw [coeff_single, Finsupp.single_apply]
    by_cases hd : d = e'
    · subst hd; simp [e']
    · have hne : Function.update d i (d i - 1) ≠ e := fun h ↦ hd <| by
        funext j; have hj := congrFun (h.trans hup.symm) j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at hj; omega
        · simpa [Function.update_of_ne hji] using hj
      simp [hd, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

/-- Evaluating `f.laurentDeriv i` at a unit tuple `x` sums
`e_i c_e x_i^{e_i - 1} ∏_{j ≠ i} x_j^{e_j}`. -/
theorem evalUnits_laurentDeriv {R : Type*} [CommRing R] (f : AddMonoidAlgebra ℤ (Fin m → ℤ))
    (i : Fin m) (x : Fin m → Rˣ) :
    (f.laurentDeriv i).evalUnits x =
      f.coeff.sum fun e c ↦
        ((e i * c : ℤ) : R) * ((x i ^ (e i - 1) : Rˣ) : R) *
          ∏ j ∈ Finset.univ.erase i, ((x j ^ e j : Rˣ) : R) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [laurentDeriv_add, evalUnits_add, h₁, h₂, coeff_add]
    exact (Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [mul_add, Int.cast_add, add_mul, add_mul])).symm
  | single e c =>
    rw [laurentDeriv_single, evalUnits_single, coeff_single, Finsupp.sum_single_index (by simp),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end LaurentDeriv

end AddMonoidAlgebra

/-! ### 2. Prime-power unit Taylor expansions and additive orthogonality -/

namespace ExponentialSum

section PrimePowerTaylor

private lemma zpow_add_sq_zero {R : Type*} [CommRing R] (x : Rˣ) {h : R} (hh : h ^ 2 = 0) (e : ℤ) :
    ∃ u : Rˣ, (u : R) = (x : R) + h ∧
      ((u ^ e : Rˣ) : R) = ((x ^ e : Rˣ) : R) + (e : R) * ((x ^ (e - 1) : Rˣ) : R) * h := by
  let invVal : R := ((x⁻¹ : Rˣ) : R) - ((x⁻¹ : Rˣ) : R) ^ 2 * h
  have hmul : ((x : R) + h) * invVal = 1 := by
    linear_combination (1 - ((x⁻¹ : Rˣ) : R) * h) * (Units.mul_inv x) - ((x⁻¹ : Rˣ) : R) ^ 2 * hh
  let u : Rˣ := ⟨(x : R) + h, invVal, hmul, by rw [mul_comm]; exact hmul⟩
  refine ⟨u, rfl, ?_⟩
  have hnat : ∀ n : ℕ, ((u ^ n : Rˣ) : R) =
      ((x ^ n : Rˣ) : R) + (n : R) * ((x ^ ((n : ℤ) - 1) : Rˣ) : R) * h := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, pow_succ, Units.val_mul, ih,
        show (u : R) = (x : R) + h from rfl, zpow_natCast]
      have hxmul : ((x ^ ((n : ℤ) - 1) : Rˣ) : R) * (x : R) = ((x ^ n : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, zpow_natCast]
      rw [pow_succ, Units.val_mul, Nat.cast_add, Nat.cast_one]
      linear_combination (n : R) * h * hxmul + (n : R) * ((x ^ ((n : ℤ) - 1) : Rˣ) : R) * hh
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat n
  · have hprod : ((u ^ (n : ℤ) : Rˣ) : R) *
        (((x ^ (-(n : ℤ)) : Rˣ) : R) + (-(n : ℤ) : R) * ((x ^ (-(n : ℤ) - 1) : Rˣ) : R) * h) =
        1 := by
      rw [zpow_natCast, hnat n, Int.cast_natCast]
      have h1 : ((x ^ n : Rˣ) : R) * ((x ^ (-(n : ℤ)) : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      have h2 : ((x ^ n : Rˣ) : R) * ((x ^ (-(n : ℤ) - 1) : Rˣ) : R) = ((x⁻¹ : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_natCast, ← zpow_add,
          show (n : ℤ) + (-(n : ℤ) - 1) = -1 by ring, zpow_neg_one]
      have h3 : ((x ^ ((n : ℤ) - 1) : Rˣ) : R) * ((x ^ (-(n : ℤ)) : Rˣ) : R) =
          ((x⁻¹ : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add, show (n : ℤ) - 1 + -(n : ℤ) = -1 by ring, zpow_neg_one]
      linear_combination h1 + (n : R) * h * (h3 - h2) -
        (n : R) ^ 2 * ((x ^ ((n : ℤ) - 1) : Rˣ) : R) * ((x ^ (-(n : ℤ) - 1) : Rˣ) : R) * hh
    have hinv_u : ((u ^ (-(n : ℤ)) : Rˣ) : R) * ((u ^ (n : ℤ) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hgoal := congrArg (((u ^ (-(n : ℤ)) : Rˣ) : R) * ·) hprod
    rw [mul_one, ← mul_assoc, hinv_u, one_mul] at hgoal
    simpa [Int.cast_neg, Int.cast_natCast] using hgoal.symm

private lemma evalUnits_add_sq_zero {m : ℕ} {R : Type*} [CommRing R]
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) (x : Fin m → Rˣ) {h : R} (hh : h ^ 2 = 0)
    (u : Rˣ) (hu : (u : R) = (x i : R) + h) :
    f.evalUnits (Function.update x i u) =
      f.evalUnits x + h * (f.laurentDeriv i).evalUnits x := by
  rw [AddMonoidAlgebra.evalUnits_laurentDeriv, AddMonoidAlgebra.evalUnits_def,
    AddMonoidAlgebra.evalUnits_def, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨u', hu', hpow⟩ := zpow_add_sq_zero (x i) hh (e i)
  rw [Units.ext (hu.trans hu'.symm), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
    hpow, Int.cast_mul]
  ring

/-- First-order prime-power unit Taylor expansion modulo $p^{2\beta}$. -/
theorem zpow_add_prime_pow_mul_mod_two_mul {p β : ℕ} (x : (ZMod (p ^ (2 * β)))ˣ) (y e : ℤ) :
    ∃ u : (ZMod (p ^ (2 * β)))ˣ,
      (u : ZMod (p ^ (2 * β))) =
        (x : ZMod (p ^ (2 * β))) + (p : ZMod (p ^ (2 * β))) ^ β * y ∧
      ((u ^ e : (ZMod (p ^ (2 * β)))ˣ) : ZMod (p ^ (2 * β))) =
        ((x ^ e : (ZMod (p ^ (2 * β)))ˣ) : ZMod (p ^ (2 * β))) +
          (e : ZMod (p ^ (2 * β))) *
            ((x ^ (e - 1) : (ZMod (p ^ (2 * β)))ˣ) : ZMod (p ^ (2 * β))) *
            ((p : ZMod (p ^ (2 * β))) ^ β * y) := by
  refine zpow_add_sq_zero x ?_ e
  rw [mul_pow, ← pow_mul, mul_comm β 2, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- First-order coordinate Taylor expansion for `AddMonoidAlgebra.evalUnits` modulo
$p^{2\beta}$. -/
theorem evalUnits_add_prime_pow_mod_two_mul {m p β : ℕ} (f : AddMonoidAlgebra ℤ (Fin m → ℤ))
    (i : Fin m) (x : Fin m → (ZMod (p ^ (2 * β)))ˣ) (y : ℤ) (u : (ZMod (p ^ (2 * β)))ˣ)
    (hu : (u : ZMod (p ^ (2 * β))) =
      (x i : ZMod (p ^ (2 * β))) + (p : ZMod (p ^ (2 * β))) ^ β * y) :
    f.evalUnits (Function.update x i u) =
      f.evalUnits x + (p : ZMod (p ^ (2 * β))) ^ β * y * (f.laurentDeriv i).evalUnits x := by
  refine evalUnits_add_sq_zero f i x ?_ u hu
  rw [mul_pow, ← pow_mul, mul_comm β 2, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- Linear-shift coordinate Taylor expansion for `AddMonoidAlgebra.evalUnits` modulo
$p^{2\beta+1}$. -/
theorem evalUnits_add_prime_pow_mod_two_mul_add_one {m p β : ℕ}
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) (x : Fin m → (ZMod (p ^ (2 * β + 1)))ˣ)
    (z : ℤ) (u : (ZMod (p ^ (2 * β + 1)))ˣ)
    (hu : (u : ZMod (p ^ (2 * β + 1))) =
      (x i : ZMod (p ^ (2 * β + 1))) + (p : ZMod (p ^ (2 * β + 1))) ^ (β + 1) * z) :
    f.evalUnits (Function.update x i u) =
      f.evalUnits x + (p : ZMod (p ^ (2 * β + 1))) ^ (β + 1) * z *
        (f.laurentDeriv i).evalUnits x := by
  refine evalUnits_add_sq_zero f i x ?_ u hu
  have hp0 : ((p : ZMod (p ^ (2 * β + 1))) ^ (β + 1)) ^ 2 = 0 := by
    rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact Nat.pow_dvd_pow p (by omega)
  rw [mul_pow, hp0, zero_mul]

private lemma coprime_shift_prime_pow {p a b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (v : (ZMod (p ^ b))ˣ) (y : ℕ) : Nat.Coprime (v.val.val + p ^ b * y) (p ^ a) := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hcop_v : Nat.Coprime v.val.val (p ^ b) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
  have hndvd : ¬ p ∣ v.val.val := fun hd ↦ hp.not_dvd_one <|
    hcop_v.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega))
  exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd
    ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)).mp hd)).symm.pow_right a

private lemma sum_units_prime_pow_shift {p a b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (hba : b ≤ a)
    (F : (ZMod (p ^ a))ˣ → ℂ) :
    ∑ u : (ZMod (p ^ a))ˣ, F u =
      ∑ v : (ZMod (p ^ b))ˣ, ∑ y : ZMod (p ^ (a - b)),
        F (ZMod.unitOfCoprime (v.val.val + p ^ b * y.val)
          (coprime_shift_prime_pow Fact.out hb v y.val)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have : NeZero (p ^ (a - b)) := ⟨pow_ne_zero (a - b) hp.ne_zero⟩
  let φ : (ZMod (p ^ b))ˣ × ZMod (p ^ (a - b)) → (ZMod (p ^ a))ˣ := fun ⟨v, y⟩ ↦
    ZMod.unitOfCoprime (v.val.val + p ^ b * y.val) (coprime_shift_prime_pow hp hb v y.val)
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, ?_⟩
  · rw [← Fintype.sum_prod_type']; exact (Fintype.sum_bijective φ hbij _ _ fun _ ↦ rfl).symm
  · intro ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ heq
    have hval := congrArg Units.val heq
    simp only [φ, ZMod.coe_unitOfCoprime] at hval
    have hlt : ∀ (v : (ZMod (p ^ b))ˣ) (y : ZMod (p ^ (a - b))),
        v.val.val + p ^ b * y.val < p ^ a := fun v y ↦ by
      have := ZMod.val_lt v.val
      have hmul : p ^ b * y.val + p ^ b ≤ p ^ a := by
        calc p ^ b * y.val + p ^ b = p ^ b * (y.val + 1) := by ring
          _ ≤ p ^ b * p ^ (a - b) := Nat.mul_le_mul_left _ (ZMod.val_lt _)
          _ = p ^ a := by rw [← pow_add, Nat.add_sub_of_le hba]
      omega
    have hnat : v₁.val.val + p ^ b * y₁.val = v₂.val.val + p ^ b * y₂.val := by
      have h1 := congrArg ZMod.val hval
      rwa [ZMod.val_natCast_of_lt (hlt v₁ y₁), ZMod.val_natCast_of_lt (hlt v₂ y₂)] at h1
    have hmod : v₁.val.val = v₂.val.val := by
      have h1 := congrArg (· % p ^ b) hnat
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
    have hdiv : y₁.val = y₂.val := Nat.mul_left_cancel (pow_pos hp.pos b) (by omega)
    exact Prod.ext (Units.ext (ZMod.val_injective _ hmod)) (ZMod.val_injective _ hdiv)
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega),
      show p ^ (a - 1) = p ^ (b - 1) * p ^ (a - b) by rw [← pow_add]; congr 1; omega]
    ring

end PrimePowerTaylor

/-! ### 3. Prime-power stationary phase bound -/

section PrimePowerBound

private lemma card_critical_fiber_le {m p β : ℕ} [Fact p.Prime] (hβ : 1 ≤ β)
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} {i : Fin m} {e₀ : Fin m → ℤ}
    (he₀ : e₀ ∈ f.coeff.support) (huniq : ∀ e ∈ f.coeff.support, e i = e₀ i → e = e₀)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hp_e0 : ¬ (p : ℤ) ∣ e₀ i)
    (hp_c0 : ¬ (p : ℤ) ∣ f.coeff e₀) (y : Fin m → (ZMod (p ^ β))ˣ) :
    (#(Finset.univ.filter fun u : (ZMod (p ^ β))ˣ ↦
        (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits (Function.update y i u) = 0) : ℝ) ≤
      ((max 1 (f.laurentWidth i) : ℕ) : ℝ) *
        ((p ^ β : ℝ) ^ ((1 : ℝ) - 1 / ((max 1 (f.laurentWidth i) : ℕ) : ℝ))) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ β) := ⟨pow_ne_zero β hp.ne_zero⟩
  set N : ℕ := f.negPoleOrder i + 1; set d : ℕ := max 1 (f.laurentWidth i)
  let cLift : (Fin m → ℤ) → ℤ := fun e ↦ a * (e i * f.coeff e) *
    ∏ j ∈ Finset.univ.erase i, (((y j ^ e j : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)).val : ℤ)
  let P : Polynomial ℤ :=
    ∑ e ∈ f.coeff.support, Polynomial.monomial (e i - 1 + N).toNat (cLift e)
  have hshift_nonneg : ∀ e ∈ f.coeff.support, 0 ≤ e i - 1 + (N : ℤ) := fun e he ↦ by
    have := AddMonoidAlgebra.neg_negPoleOrder_le_of_mem_support he i; omega
  have hshift_le : ∀ e ∈ f.coeff.support, (e i - 1 + (N : ℤ)).toNat ≤ f.laurentWidth i :=
    fun e he ↦ by
      have := AddMonoidAlgebra.le_posPoleOrder_of_mem_support he i
      have := AddMonoidAlgebra.neg_negPoleOrder_le_of_mem_support he i
      rw [AddMonoidAlgebra.laurentWidth_def]; omega
  have heval_P : ∀ u : (ZMod (p ^ β))ˣ, Polynomial.aeval (u : ZMod (p ^ β)) P =
      ((u ^ (N : ℤ) : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)) *
        ((a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits (Function.update y i u)) := fun u ↦ by
    rw [map_sum, AddMonoidAlgebra.evalUnits_laurentDeriv, Finsupp.sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [Polynomial.aeval_monomial]
    have hcast_c : algebraMap ℤ (ZMod (p ^ β)) (cLift e) =
        (a : ZMod (p ^ β)) * ((e i * f.coeff e : ℤ) : ZMod (p ^ β)) *
          ∏ j ∈ Finset.univ.erase i, ((y j ^ e j : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)) := by
      change (cLift e : ZMod (p ^ β)) = _; dsimp only [cLift]; push_cast; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ ZMod.natCast_zmod_val _
    have hpow_u : (u : ZMod (p ^ β)) ^ (e i - 1 + (N : ℤ)).toNat =
        ((u ^ (N : ℤ) : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)) *
          ((u ^ (e i - 1) : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      congr 2; have := hshift_nonneg e he; omega
    have hprod_eq :
        ∏ j ∈ Finset.univ.erase i, (((Function.update y i u j) ^ e j : (ZMod (p ^ β))ˣ) :
          ZMod (p ^ β)) =
        ∏ j ∈ Finset.univ.erase i, ((y j ^ e j : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcast_c, hpow_u, Function.update_self, hprod_eq]; ring
  have hfilt_eq :
      (Finset.univ.filter fun u : (ZMod (p ^ β))ˣ ↦
        (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits (Function.update y i u) = 0) =
      P.unitCongrRootsFinset p β := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Polynomial.mem_unitCongrRootsFinset_iff, heval_P]
    exact (Units.isUnit (u ^ (N : ℤ))).mul_right_eq_zero.symm
  have hP_prim : P.isPrimitiveModPrime p := by
    set k₀ : ℕ := (e₀ i - 1 + (N : ℤ)).toNat
    refine Polynomial.isPrimitiveModPrime_of_not_dvd_coeff (k := k₀) ?_
    have hcoeff_k0 : P.coeff k₀ = cLift e₀ := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
      have hfilt : f.coeff.support.filter (fun e ↦ (e i - 1 + (N : ℤ)).toNat = k₀) = {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨he, hEq⟩ ↦ huniq e he ?_, fun hEq ↦ hEq ▸ ⟨he₀, rfl⟩⟩
        have := hshift_nonneg e he; have := hshift_nonneg e₀ he₀; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    rw [hcoeff_k0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [cLift]; push_cast
    refine mul_ne_zero (mul_ne_zero (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])
      (mul_ne_zero (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])
        (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])))
      (Finset.prod_ne_zero_iff.mpr fun j _ hzero ↦ hp.not_dvd_one ?_)
    have hcop : Nat.Coprime ((y j ^ e₀ j : (ZMod (p ^ β))ˣ) : ZMod (p ^ β)).val (p ^ β) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact (y j ^ e₀ j).isUnit)
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      (dvd_pow_self p (by omega : β ≠ 0))
  have hP_deg : (P.map (Int.castRingHom (ZMod p))).natDegree ≤ d :=
    Polynomial.natDegree_map_le.trans <| (Polynomial.natDegree_sum_le _ _).trans <|
      Finset.sup_le fun e he ↦
        (Polynomial.natDegree_monomial_le _).trans ((hshift_le e he).trans (le_max_right 1 _))
  rw [hfilt_eq]
  exact Polynomial.card_unitCongrRootsFinset_le_rpow hP_prim (le_max_left 1 _) hP_deg

private lemma sum_shift_orthogonality_zero {p a b c : ℕ} [Fact p.Prime] (hsub : a - b = c)
    (hdiv : a = b + c) {Dval : ZMod (p ^ a)} {Dred : ZMod (p ^ c)}
    (hred : ZMod.castHom (Nat.pow_dvd_pow p (by omega : c ≤ a)) (ZMod (p ^ c)) Dval = Dred)
    (hDred : Dred ≠ 0) (base : ZMod (p ^ a)) :
    ∑ t : ZMod (p ^ (a - b)),
      (ZMod.stdAddChar (base + (p : ZMod (p ^ a)) ^ b * ((t.val : ℤ) : ZMod (p ^ a)) * Dval) :
        ℂ) = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  have hterm : ∀ t : ZMod (p ^ (a - b)),
      (ZMod.stdAddChar (base + (p : ZMod (p ^ a)) ^ b * ((t.val : ℤ) : ZMod (p ^ a)) * Dval) :
        ℂ) =
      (ZMod.stdAddChar base : ℂ) * (ZMod.stdAddChar ((t.val : ZMod (p ^ c)) * Dred) : ℂ) := by
    intro t; rw [AddChar.map_add_eq_mul]; congr 1
    have harg : (p : ZMod (p ^ a)) ^ b * ((t.val : ℤ) : ZMod (p ^ a)) * Dval =
        (((p ^ b : ℕ) * ((t.val : ℤ) * (Dval.val : ℤ)) : ℤ) : ZMod (p ^ a)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    have hred_val : (t.val : ZMod (p ^ c)) * Dred =
        (((t.val : ℤ) * (Dval.val : ℤ) : ℤ) : ZMod (p ^ c)) := by
      push_cast; congr 1; rw [← hred, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hpowC : ((p ^ a : ℕ) : ℂ) = ((p ^ b : ℕ) : ℂ) * ((p ^ c : ℕ) : ℂ) := by
      exact_mod_cast (show p ^ a = p ^ b * p ^ c by rw [← pow_add, hdiv])
    rw [harg, hred_val, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hpowC]
    have : ((p : ℂ) ^ b) ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hp.ne_zero)
    have : ((p : ℂ) ^ c) ≠ 0 := pow_ne_zero c (Nat.cast_ne_zero.mpr hp.ne_zero)
    congr 1; push_cast; field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  let eZ : ZMod (p ^ (a - b)) ≃ ZMod (p ^ c) :=
    (ZMod.ringEquivCongr (congrArg (p ^ ·) hsub)).toEquiv
  have hbi : ∑ t : ZMod (p ^ (a - b)), (ZMod.stdAddChar ((t.val : ZMod (p ^ c)) * Dred) : ℂ) =
      ∑ w : ZMod (p ^ c), (ZMod.stdAddChar (w * Dred) : ℂ) :=
    Fintype.sum_equiv eZ _ _ fun t ↦ by
      have htv : (t.val : ZMod (p ^ c)) = eZ t := by
        rw [← ZMod.ringEquivCongr_val (congrArg (p ^ ·) hsub) t]; exact ZMod.natCast_zmod_val _
      rw [htv]
  rw [hbi, show ∑ w : ZMod (p ^ c), (ZMod.stdAddChar (w * Dred) : ℂ) = 0 by
    simpa [hDred] using AddChar.sum_mulShift Dred (ZMod.isPrimitive_stdAddChar (p ^ c)), mul_zero]

private lemma norm_laurentTwistedExpSum_prime_pow_of_ge_two {m p β k : ℕ} [Fact p.Prime]
    (hβ : 1 ≤ β) (hk : k ≤ 1) {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} {i : Fin m} {e₀ : Fin m → ℤ}
    (he₀ : e₀ ∈ f.coeff.support) (huniq : ∀ e ∈ f.coeff.support, e i = e₀ i → e = e₀)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hp_e0 : ¬ (p : ℤ) ∣ e₀ i)
    (hp_c0 : ¬ (p : ℤ) ∣ f.coeff e₀) :
    let d : ℕ := max 1 (f.laurentWidth i)
    ‖laurentTwistedExpSum f a (p ^ (2 * β + k))‖ ≤
      (d : ℝ) * ((p ^ (2 * β + k) : ℕ) : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))) := by
  classical
  intro d
  have hp : p.Prime := Fact.out
  set A := 2 * β + k; set B := β + k
  have : NeZero (p ^ A) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ B) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ β) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let redHom : ZMod (p ^ A) →+* ZMod (p ^ β) :=
    ZMod.castHom (Nat.pow_dvd_pow p (by omega : β ≤ A)) (ZMod (p ^ β))
  let red1 : ZMod (p ^ B) →+* ZMod (p ^ β) :=
    ZMod.castHom (Nat.pow_dvd_pow p (by omega : β ≤ B)) (ZMod (p ^ β))
  have hfiber : ∀ y : {j : Fin m // j ≠ i} → (ZMod (p ^ A))ˣ,
      ‖∑ u : (ZMod (p ^ A))ˣ, (ZMod.stdAddChar ((a : ZMod (p ^ A)) * f.evalUnits
          (Function.update (fun j ↦ if h : j = i then 1 else y ⟨j, h⟩) i u)) : ℂ)‖ ≤
        (p ^ B : ℝ) * ((d : ℝ) * ((p ^ β : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ)))) := by
    intro y
    let xBase : Fin m → (ZMod (p ^ A))ˣ := fun j ↦ if h : j = i then 1 else y ⟨j, h⟩
    let yRed : Fin m → (ZMod (p ^ β))ˣ := fun j ↦ Units.map redHom.toMonoidHom (xBase j)
    rw [sum_units_prime_pow_shift (p := p) (a := A) (b := B) (by omega) (by omega)]
    have hinner : ∀ v : (ZMod (p ^ B))ˣ,
        ‖∑ t : ZMod (p ^ (A - B)), (ZMod.stdAddChar ((a : ZMod (p ^ A)) * f.evalUnits
            (Function.update xBase i (ZMod.unitOfCoprime (v.val.val + p ^ B * t.val)
              (coprime_shift_prime_pow hp (by omega) v t.val)))) : ℂ)‖ ≤
          if (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits
              (Function.update yRed i (Units.map red1.toMonoidHom v)) = 0
          then (p ^ β : ℝ) else 0 := by
      intro v
      let vLift : (ZMod (p ^ A))ˣ := ZMod.unitOfCoprime v.val.val
        (by simpa using coprime_shift_prime_pow (a := A) hp (by omega) v 0)
      let xv : Fin m → (ZMod (p ^ A))ˣ := Function.update xBase i vLift
      set Dval : ZMod (p ^ A) := (a : ZMod (p ^ A)) * (f.laurentDeriv i).evalUnits xv
      have hred_v : Units.map redHom.toMonoidHom vLift = Units.map red1.toMonoidHom v := by
        apply Units.ext; change redHom (v.val.val : ZMod (p ^ A)) = red1 (v : ZMod (p ^ B))
        rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]
      have hred_D : redHom Dval = (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits
          (Function.update yRed i (Units.map red1.toMonoidHom v)) := by
        dsimp only [Dval]; rw [map_mul, map_intCast, AddMonoidAlgebra.evalUnits_map]
        congr 2; funext j; by_cases hj : j = i
        · subst hj; simpa [xv] using hred_v
        · simp [xv, yRed, hj]
      split_ifs with hcrit
      · refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
          fun _ _ ↦ by simp)).trans ?_
        simp [show A - B = β by omega]
      · have hsq0 : ∀ t : ZMod (p ^ (A - B)),
            ((p : ZMod (p ^ A)) ^ B * ((t.val : ℤ) : ZMod (p ^ A))) ^ 2 = 0 := fun t ↦ by
          have hp0 : ((p : ZMod (p ^ A)) ^ B) ^ 2 = 0 := by
            rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by omega)
          rw [mul_pow, hp0, zero_mul]
        have hrew : ∀ t : ZMod (p ^ (A - B)),
            (a : ZMod (p ^ A)) * f.evalUnits (Function.update xBase i
              (ZMod.unitOfCoprime (v.val.val + p ^ B * t.val)
                (coprime_shift_prime_pow hp (by omega) v t.val))) =
            (a : ZMod (p ^ A)) * f.evalUnits xv +
              (p : ZMod (p ^ A)) ^ B * ((t.val : ℤ) : ZMod (p ^ A)) * Dval := fun t ↦ by
          have hup : ∀ u, Function.update xBase i u = Function.update xv i u := fun u ↦ by
            funext j; by_cases hj : j = i <;> simp [xv, hj]
          rw [hup, evalUnits_add_sq_zero f i xv (hsq0 t) _ (by
            simp only [ZMod.coe_unitOfCoprime, xv, vLift, Function.update_self, Nat.cast_add,
              Nat.cast_mul, Nat.cast_pow, Int.cast_natCast])]
          dsimp only [Dval]; ring
        simp_rw [hrew]
        rw [sum_shift_orthogonality_zero (p := p) (a := A) (b := B) (c := β) (by omega) (by omega)
          hred_D hcrit ((a : ZMod (p ^ A)) * f.evalUnits xv), norm_zero]
    have hlift_sum : ∑ v : (ZMod (p ^ B))ˣ, (if (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits
            (Function.update yRed i (Units.map red1.toMonoidHom v)) = 0 then (p ^ β : ℝ) else 0) =
        (p ^ B : ℝ) * (#(Finset.univ.filter fun u : (ZMod (p ^ β))ˣ ↦
            (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits (Function.update yRed i u) = 0) :
              ℝ) := by
      have hre := congrArg Complex.re <| sum_units_prime_pow_shift (p := p) (a := B) (b := β) hβ
        (by omega) (fun v ↦ ((if (a : ZMod (p ^ β)) * (f.laurentDeriv i).evalUnits
          (Function.update yRed i (Units.map red1.toMonoidHom v)) = 0 then (p ^ β : ℝ) else 0 :
            ℝ) : ℂ))
      simp only [Complex.re_sum, Complex.ofReal_re] at hre; rw [hre]
      have hred_shift : ∀ (u : (ZMod (p ^ β))ˣ) (w : ZMod (p ^ (B - β))) (hcop),
          Units.map red1.toMonoidHom
            (ZMod.unitOfCoprime (u.val.val + p ^ β * w.val) hcop : (ZMod (p ^ B))ˣ) = u := by
        intro u w hcop; apply Units.ext
        change red1 ((u.val.val + p ^ β * w.val : ℕ) : ZMod (p ^ B)) = (u : ZMod (p ^ β))
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val]
      simp_rw [hred_shift, Finset.sum_const, Finset.card_univ, ZMod.card,
        show B - β = k by omega, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        show B = β + k by rfl, pow_add, Nat.cast_pow]; ring
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun v _ ↦ hinner v).trans <|
      hlift_sum ▸ mul_le_mul_of_nonneg_left
        (card_critical_fiber_le hβ he₀ huniq ha hp_e0 hp_c0 yRed) (by positivity)
  have hm_pos : 0 < m := Fin.pos i
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hexp_bound : (((p ^ A : ℕ) : ℝ) ^ (m - 1)) *
      ((p ^ B : ℝ) * ((p ^ β : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ)))) ≤
      ((p ^ A : ℕ) : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))) := by
    have hlhs : (((p ^ A : ℕ) : ℝ) ^ (m - 1)) *
        ((p ^ B : ℝ) * ((p ^ β : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ)))) =
        (p : ℝ) ^ ((A : ℝ) * ((m - 1 : ℕ) : ℝ) + (B : ℝ) + (β : ℝ) * (1 - 1 / (d : ℝ))) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ _),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast (p : ℝ) B, ← Real.rpow_natCast (p : ℝ) β,
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; ring_nf
    rw [hlhs, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; dsimp only [A, B]; push_cast
    have hdiff : (2 * (β : ℝ) + (k : ℝ)) * ((m : ℝ) - 1 / (3 * (d : ℝ))) -
        ((2 * (β : ℝ) + (k : ℝ)) * ((m : ℝ) - 1) + ((β : ℝ) + (k : ℝ)) +
          (β : ℝ) * (1 - 1 / (d : ℝ))) = ((β : ℝ) - (k : ℝ)) / (3 * (d : ℝ)) := by field_simp; ring
    have hbk : (k : ℝ) ≤ (β : ℝ) := by exact_mod_cast hk.trans hβ
    linarith [div_nonneg (sub_nonneg.mpr hbk) (show (0 : ℝ) ≤ 3 * (d : ℝ) by positivity)]
  let eFin : (Fin m → (ZMod (p ^ A))ˣ) ≃
      (ZMod (p ^ A))ˣ × ({j : Fin m // j ≠ i} → (ZMod (p ^ A))ˣ) :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun p' j ↦ if h : j = i then p'.1 else p'.2 ⟨j, h⟩
      left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨u, y⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  have hsplit : laurentTwistedExpSum f a (p ^ A) =
      ∑ y : {j : Fin m // j ≠ i} → (ZMod (p ^ A))ˣ, ∑ u : (ZMod (p ^ A))ˣ,
        (ZMod.stdAddChar ((a : ZMod (p ^ A)) * f.evalUnits
          (Function.update (fun j ↦ if h : j = i then 1 else y ⟨j, h⟩) i u)) : ℂ) := by
    rw [laurentTwistedExpSum_def, Fintype.sum_equiv eFin _ (fun p' ↦ (ZMod.stdAddChar
        ((a : ZMod (p ^ A)) * f.evalUnits (eFin.symm p')) : ℂ)) (fun _ ↦ by simp),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    congr 3; ext j; by_cases h : j = i <;> simp [eFin, h]
  have hcard_other : Fintype.card ({j : Fin m // j ≠ i} → (ZMod (p ^ A))ˣ) ≤ (p ^ A) ^ (m - 1) := by
    have hsub : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {j : Fin m // j = i} = 1 := Fintype.card_unique; omega
    have hu : Fintype.card (ZMod (p ^ A))ˣ ≤ p ^ A := by
      simpa [ZMod.card] using Fintype.card_le_of_injective
        (Units.val : (ZMod (p ^ A))ˣ → ZMod (p ^ A)) Units.val_injective
    rw [Fintype.card_fun, hsub]; exact Nat.pow_le_pow_left hu _
  rw [hsplit]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun y _ ↦ hfiber y).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_other) (by positivity)).trans <|
    (show (((p ^ A : ℕ) : ℝ) ^ (m - 1)) * ((p ^ B : ℝ) * ((d : ℝ) * ((p ^ β : ℝ) ^
        ((1 : ℝ) - 1 / (d : ℝ))))) = (d : ℝ) * ((((p ^ A : ℕ) : ℝ) ^ (m - 1)) *
        ((p ^ B : ℝ) * ((p ^ β : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))))) by ring) ▸
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)

/-- **Unconditional prime-power stationary-phase bound under Condition `(H)`**: for any
multivariate integer Laurent polynomial $f \in \mathbb{Z}[x_1^{\pm 1}, \dots, x_m^{\pm 1}]$
satisfying Condition `(H)`, there exist $C_2 \ge 1$ and $d, D \ge 1$ depending only on $f$ such
that for every prime $p \nmid D$, every $\alpha \ge 1$, and every $a \in \mathbb{Z}$ with
$p \nmid a$, $\|K(a f, p^\alpha)\| \le C_2 \, (p^\alpha)^{m - 1/(3d)}$. -/
theorem exists_prime_pow_bound_of_satisfiesConditionH {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) :
    ∃ (C₂ : ℝ) (d D : ℕ), 1 ≤ C₂ ∧ 1 ≤ d ∧ 1 ≤ D ∧
      ∀ (p α : ℕ) [Fact p.Prime], ¬ p ∣ D → 1 ≤ α → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
        ‖laurentTwistedExpSum f a (p ^ α)‖ ≤
          C₂ * ((p ^ α : ℕ) : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))) := by
  obtain ⟨C₁, hC₁, hprime⟩ := exists_pos_norm_laurentTwistedExpSum_prime_le hf
  obtain ⟨i, e₀, he₀, he₀_ne, -, huniq⟩ := hf
  set d : ℕ := max 1 (f.laurentWidth i); set D : ℕ := (e₀ i).natAbs * (f.coeff e₀).natAbs
  set C₂ : ℝ := max (max 1 C₁) (d : ℝ)
  refine ⟨C₂, d, D, le_trans (le_max_left 1 C₁) (le_max_left _ _), le_max_left 1 _,
    Nat.mul_pos (Int.natAbs_pos.mpr he₀_ne) (Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp he₀)),
    fun p α _ hpD hα a ha ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp_e0 : ¬ (p : ℤ) ∣ e₀ i := fun hd ↦ hpD (dvd_mul_of_dvd_left (Int.natCast_dvd.mp hd) _)
  have hp_c0 : ¬ (p : ℤ) ∣ f.coeff e₀ :=
    fun hd ↦ hpD (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hd) _)
  rcases eq_or_lt_of_le hα with rfl | hα2
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 1 (f.laurentWidth i)
    have hdiv : 1 / (3 * (d : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    simpa only [pow_one] using (hprime p a ha).trans (mul_le_mul
      (le_trans (le_max_right 1 C₁) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith))
      (by positivity) (by positivity))
  · rcases Nat.even_or_odd α with ⟨β, hβ_eq⟩ | ⟨β, hβ_eq⟩
    · have hα_eq : α = 2 * β + 0 := by omega
      subst hα_eq
      exact (norm_laurentTwistedExpSum_prime_pow_of_ge_two (p := p) (β := β) (k := 0) (by omega)
        (by omega) he₀ huniq ha hp_e0 hp_c0).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · subst hβ_eq
      exact (norm_laurentTwistedExpSum_prime_pow_of_ge_two (p := p) (β := β) (k := 1) (by omega)
        (by omega) he₀ huniq ha hp_e0 hp_c0).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end PrimePowerBound

/-! ### 4. Composite modulus bounds and elementary divisor bound -/

section CompositeBound

private lemma exists_crt_twist_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) :
    ∃ q₂s q₁s : ℤ,
      (q₂s : ZMod q₁) * (q₂ : ZMod q₁) = 1 ∧ (q₁s : ZMod q₂) * (q₁ : ZMod q₂) = 1 ∧
      Nat.Coprime q₂s.natAbs q₁ ∧ Nat.Coprime q₁s.natAbs q₂ := by
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  refine ⟨(((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁).val : ℤ), (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂).val : ℤ),
    ?_, ?_, ?_, ?_⟩
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.inv_mul u₂
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.inv_mul u₁
  · exact (ZMod.isUnit_iff_coprime _ _).mp <| by
      rw [Int.natAbs_natCast, ZMod.natCast_zmod_val]; exact u₂⁻¹.isUnit
  · exact (ZMod.isUnit_iff_coprime _ _).mp <| by
      rw [Int.natAbs_natCast, ZMod.natCast_zmod_val]; exact u₁⁻¹.isUnit

/-- **Composite modulus bound in terms of $\omega(q)$**: twisted CRT multiplicativity extends a
prime-power bound $\|K(a f, p^\alpha)\| \le C_2 (p^\alpha)^{m - 1/(3d)}$ ($p \nmid D$, $p \nmid a$)
to $\|K(a f, q)\| \le C_2^{\omega(q)} q^{m - 1/(3d)}$ for all positive $q$ coprime to $D$ and
$|a|$. -/
theorem norm_laurentTwistedExpSum_le_pow_omega {m : ℕ} {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    {C₂ : ℝ} {d D : ℕ} (hC₂ : 1 ≤ C₂)
    (hprime_pow : ∀ (p α : ℕ) [Fact p.Prime], ¬ p ∣ D → 1 ≤ α → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
      ‖laurentTwistedExpSum f a (p ^ α)‖ ≤
        C₂ * ((p ^ α : ℕ) : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))))
    {q : ℕ} [NeZero q] (hqD : q.Coprime D) {a : ℤ} (haq : Nat.Coprime a.natAbs q) :
    ‖laurentTwistedExpSum f a q‖ ≤
      C₂ ^ q.primeFactors.card * (q : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))) := by
  have haux : ∀ (n : ℕ) [NeZero n], n.Coprime D → ∀ b : ℤ, Nat.Coprime b.natAbs n →
      ‖laurentTwistedExpSum f b n‖ ≤
        C₂ ^ n.primeFactors.card * (n : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ))) := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro _; exact (NeZero.ne (0 : ℕ) rfl).elim
    | prime_pow p α hp =>
      intro _ hcopD b hcopb
      rcases Nat.eq_zero_or_pos α with rfl | hα
      · simpa using norm_laurentTwistedExpSum_le_pow f b 1
      · have : Fact p.Prime := ⟨hp⟩
        have hpD : ¬ p ∣ D := fun hd ↦ hp.not_dvd_one <|
          hcopD.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) hd
        have hpb : ¬ (p : ℤ) ∣ b := fun hd ↦ hp.not_dvd_one <|
          hcopb.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) (dvd_pow_self p (by omega))
        rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.card_singleton, pow_one]
        exact hprime_pow p α hpD hα b hpb
    | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
      intro _ hcopD b hcopb
      have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
      obtain ⟨q₂s, q₁s, hq₂_inv, hq₁_inv, hcop_q₂s, hcop_q₁s⟩ := exists_crt_twist_coprime hcop
      have hb₁ : Nat.Coprime (b * q₂s).natAbs q₁ := by
        rw [Int.natAbs_mul]; exact (hcopb.coprime_dvd_right (dvd_mul_right q₁ q₂)).mul_left hcop_q₂s
      have hb₂ : Nat.Coprime (b * q₁s).natAbs q₂ := by
        rw [Int.natAbs_mul]; exact (hcopb.coprime_dvd_right (dvd_mul_left q₂ q₁)).mul_left hcop_q₁s
      rw [laurentTwistedExpSum_mul_of_coprime f b hcop hq₂_inv hq₁_inv, norm_mul,
        Nat.primeFactors_mul (by omega) (by omega),
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂)]
      have h1 := ih₁ (hcopD.coprime_dvd_left (dvd_mul_right q₁ q₂)) (b * q₂s) hb₁
      have h2 := ih₂ (hcopD.coprime_dvd_left (dvd_mul_left q₂ q₁)) (b * q₁s) hb₂
      have hmul := mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC₂) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      linarith
  exact haux q hqD a haq

/-- **Elementary divisor bound for $C^{\omega(q)}$**: for every $C \ge 1$ and $\varepsilon > 0$,
there exists $A > 0$ such that $C^{\omega(q)} \le A \, q^\varepsilon$ for all $q \ge 1$. -/
theorem exists_pos_pow_omega_le_rpow {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {q : ℕ}, 1 ≤ q → C ^ q.primeFactors.card ≤ A * (q : ℝ) ^ ε := by
  let P : ℕ := Nat.ceil (C ^ (1 / ε))
  refine ⟨C ^ P, by positivity, fun {q} hq ↦ ?_⟩
  set S₁ := q.primeFactors.filter (· < P); set S₂ := q.primeFactors.filter (fun p ↦ ¬ p < P)
  have hcard_split : q.primeFactors.card = S₁.card + S₂.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq]
  have hS₁ : C ^ S₁.card ≤ C ^ P := pow_le_pow_right₀ hC <| by
    simpa using Finset.card_le_card (show S₁ ⊆ Finset.range P from
      fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hS₂ : C ^ S₂.card ≤ (q : ℝ) ^ ε := by
    have hterm : ∀ p ∈ S₂, C ≤ (p : ℝ) ^ ε := fun p hp ↦ by
      have h := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp (Finset.mem_filter.mp hp).2))) hε.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h
    have hprod_le : (∏ p ∈ S₂, (p : ℝ)) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr <| Nat.le_of_dvd (by omega) <|
        (Finset.prod_dvd_prod_of_subset S₂ q.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd q)
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm).trans <|
      (Real.finsetProd_rpow S₂ (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) ε) ▸
        Real.rpow_le_rpow (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) hprod_le hε.le
  rw [hcard_split, pow_add]; exact mul_le_mul hS₁ hS₂ (by positivity) (by positivity)

/-- **Composite modulus power-saving bound under Condition `(H)`**: for any $f$ satisfying
Condition `(H)`, there exist $d, D \ge 1$ such that for every $\varepsilon > 0$ there is $A > 0$
with $\|K(a f, q)\| \le A \, q^{m - 1/(3d) + \varepsilon}$ whenever $\gcd(q, D) = \gcd(|a|, q) = 1$.
-/
theorem norm_laurentTwistedExpSum_le_rpow {m : ℕ} {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hf : f.SatisfiesConditionH) :
    ∃ d D : ℕ, 1 ≤ d ∧ 1 ≤ D ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q], q.Coprime D → ∀ a : ℤ, Nat.Coprime a.natAbs q →
        ‖laurentTwistedExpSum f a q‖ ≤ A * (q : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε) := by
  obtain ⟨C₂, d, D, hC₂, hd, hD, hpp⟩ := exists_prime_pow_bound_of_satisfiesConditionH hf
  refine ⟨d, D, hd, hD, fun {ε} hε ↦ ?_⟩
  obtain ⟨A, hA, hω⟩ := exists_pos_pow_omega_le_rpow hC₂ hε
  refine ⟨A, hA, fun q _ hqD a haq ↦ ?_⟩
  have h1 := (norm_laurentTwistedExpSum_le_pow_omega hC₂ hpp hqD haq).trans
    (mul_le_mul_of_nonneg_right (hω (NeZero.pos q)) (by positivity))
  rw [Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q))]; linarith

end CompositeBound

/-! ### 5. Smooth-part factorization $\chi_D(q)$, average bound, and partial sums -/

section SmoothPart

/-- The $D$-smooth part $\chi_D(q) = \prod_{p \mid D} p^{v_p(q)}$ of a natural number `q`. -/
noncomputable def smoothPart (D q : ℕ) : ℕ := ∏ p ∈ D.primeFactors, p ^ (q.factorization p)

/-- Definitional expansion of `ExponentialSum.smoothPart`. -/
theorem smoothPart_def (D q : ℕ) :
    smoothPart D q = ∏ p ∈ D.primeFactors, p ^ (q.factorization p) := rfl

@[simp, grind =]
theorem smoothPart_one (D : ℕ) : smoothPart D 1 = 1 := by simp [smoothPart_def]

@[simp, grind =]
theorem smoothPart_zero_left (q : ℕ) : smoothPart 0 q = 1 := by simp [smoothPart_def]

@[simp, grind =]
theorem smoothPart_one_left (q : ℕ) : smoothPart 1 q = 1 := by simp [smoothPart_def]

/-- For every `D` and `q`, `smoothPart D q` is positive. -/
theorem smoothPart_pos (D q : ℕ) : 0 < smoothPart D q :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- For every `D` and `q`, `smoothPart D q` divides `q`. -/
theorem smoothPart_dvd (D q : ℕ) : smoothPart D q ∣ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact dvd_zero _
  · rw [smoothPart_def]
    have hsub : ∏ p ∈ D.primeFactors, p ^ (q.factorization p) =
        ∏ p ∈ D.primeFactors ∩ q.primeFactors, p ^ (q.factorization p) :=
      (Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ by
        have h0 : q.factorization p = 0 := by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, (Nat.Prime.dvd_iff_one_le_factorization
              (Nat.prime_of_mem_primeFactors hp) hq).mpr (Nat.pos_of_ne_zero hne), hq⟩⟩)
        simp [h0]).symm
    rw [hsub]
    have hdvd := Finset.prod_dvd_prod_of_subset (D.primeFactors ∩ q.primeFactors) q.primeFactors
      (fun p ↦ p ^ (q.factorization p)) Finset.inter_subset_right
    rwa [(Nat.prod_primeFactors_pow_factorization hq).symm] at hdvd

/-- Factorization identity $q = \chi_D(q) \cdot (q / \chi_D(q))$. -/
theorem smoothPart_mul_div_eq (D q : ℕ) : smoothPart D q * (q / smoothPart D q) = q :=
  Nat.mul_div_cancel' (smoothPart_dvd D q)

/-- The quotient $q / \chi_D(q)$ is coprime to $D$ whenever $D \neq 0$ and $q \neq 0$. -/
theorem coprime_div_smoothPart {D q : ℕ} (hD : D ≠ 0) (hq : q ≠ 0) :
    (q / smoothPart D q).Coprime D := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpow_dvd_s : p ^ (q.factorization p) ∣ smoothPart D q :=
    Finset.dvd_prod_of_mem (fun r ↦ r ^ (q.factorization r))
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdvd (Nat.gcd_dvd_right _ _), hD⟩)
  have hsucc : p ^ (q.factorization p + 1) ∣ q := by
    rw [pow_succ]
    exact (mul_dvd_mul hpow_dvd_s (dvd_trans hdvd (Nat.gcd_dvd_left _ _))).trans
      (by rw [smoothPart_mul_div_eq])
  have := (hp.pow_dvd_iff_le_factorization hq).mp hsucc; omega

/-- The $D$-smooth part $\chi_D(q)$ and the $D$-coprime part $q / \chi_D(q)$ are coprime
whenever $D \neq 0$ and $q \neq 0$. -/
theorem coprime_smoothPart_div {D q : ℕ} (hD : D ≠ 0) (hq : q ≠ 0) :
    (smoothPart D q).Coprime (q / smoothPart D q) :=
  Nat.Coprime.prod_left fun _ hp ↦ Nat.Coprime.pow_left _
    ((coprime_div_smoothPart hD hq).coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm

private lemma factorization_smoothPart_of_mem {D q p : ℕ} (hD : D ≠ 0) (hq : q ≠ 0)
    (hp : p ∈ D.primeFactors) : (smoothPart D q).factorization p = q.factorization p := by
  have hprod := smoothPart_mul_div_eq D q
  have hq_div_ne : q / smoothPart D q ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hprod; exact hq hprod.symm
  have hfac := congrArg (fun n ↦ n.factorization p) hprod
  rw [Nat.factorization_mul (smoothPart_pos D q).ne' hq_div_ne, Finsupp.add_apply] at hfac
  have h0 : (q / smoothPart D q).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one <|
      (coprime_div_smoothPart hD hq).gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- **Smooth-part average bound**: for any $D \ge 1$, real $\theta < 1$, and $X \ge 0$,
$\sum_{1 \le q < \lceil X \rceil} \chi_D(q)^\theta \le
  X \prod_{p \in D.\mathrm{primeFactors}} (1 - p^{\theta - 1})^{-1}$. -/
theorem sum_smoothPart_rpow_le {D : ℕ} (hD : D ≠ 0) {θ : ℝ} (hθ1 : θ < 1) {X : ℝ} (hX : 0 ≤ X) :
    ∑ q ∈ Finset.Ico 1 ⌈X⌉₊, (smoothPart D q : ℝ) ^ θ ≤
      X * ∏ p ∈ D.primeFactors, (1 - (p : ℝ) ^ (θ - 1))⁻¹ := by
  classical
  set N : ℕ := ⌈X⌉₊
  have hprod_pos : ∀ p ∈ D.primeFactors, (0 : ℝ) < 1 - (p : ℝ) ^ (θ - 1) := fun p hp ↦
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt) (by linarith))
  by_cases hN1 : N ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg hX (Finset.prod_nonneg fun p hp ↦ inv_nonneg.mpr (hprod_pos p hp).le)
  · set S : Finset ℕ := (Finset.Ico 1 N).image (smoothPart D)
    have hgroup : ∑ q ∈ Finset.Ico 1 N, (smoothPart D q : ℝ) ^ θ =
        ∑ s ∈ S, (((Finset.Ico 1 N).filter fun q ↦ smoothPart D q = s).card : ℝ) * (s : ℝ) ^ θ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := smoothPart D)
        (fun q hq ↦ Finset.mem_image_of_mem _ hq)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
        Finset.sum_const, nsmul_eq_mul]
    have hfiber : ∀ s ∈ S, (((Finset.Ico 1 N).filter fun q ↦ smoothPart D q = s).card : ℝ) *
        (s : ℝ) ^ θ ≤ X * (s : ℝ) ^ (θ - 1) := by
      intro s hs; obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hs
      have hs_pos := smoothPart_pos D q₀
      have hs_posR : (0 : ℝ) < (smoothPart D q₀ : ℝ) := Nat.cast_pos.mpr hs_pos
      have hcard_le : ((Finset.Ico 1 N).filter fun q ↦ smoothPart D q = smoothPart D q₀).card ≤
          (N - 1) / smoothPart D q₀ := by
        simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn
          (s := (Finset.Ico 1 N).filter fun q ↦ smoothPart D q = smoothPart D q₀)
          (t := Finset.Icc 1 ((N - 1) / smoothPart D q₀)) (fun q ↦ q / smoothPart D q₀)
          (fun q hq ↦ by
            obtain ⟨hqI, hqs⟩ := Finset.mem_filter.mp hq; obtain ⟨hq1, hqN⟩ := Finset.mem_Ico.mp hqI
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega)
              (hqs ▸ smoothPart_dvd D q)) hs_pos, Nat.div_le_div_right (by omega)⟩)
          (fun q₁ hq₁ q₂ hq₂ heq ↦ by
            have h1 := smoothPart_mul_div_eq D q₁; have h2 := smoothPart_mul_div_eq D q₂
            rw [(Finset.mem_filter.mp hq₁).2] at h1; rw [(Finset.mem_filter.mp hq₂).2] at h2
            dsimp only at heq; rw [← h1, ← h2, heq])
      have hdiv_le : (((N - 1) / smoothPart D q₀ : ℕ) : ℝ) ≤ X / (smoothPart D q₀ : ℝ) := by
        rw [le_div_iff₀ hs_posR]
        exact le_trans (by exact_mod_cast Nat.div_mul_le_self (N - 1) (smoothPart D q₀))
          (Nat.lt_ceil.mp (by omega : N - 1 < ⌈X⌉₊)).le
      have hcard_R : (((Finset.Ico 1 N).filter fun q ↦ smoothPart D q = smoothPart D q₀).card :
          ℝ) ≤ X / (smoothPart D q₀ : ℝ) :=
        le_trans (by exact_mod_cast hcard_le) hdiv_le
      have hmul := mul_le_mul_of_nonneg_right hcard_R
        (Real.rpow_nonneg (Nat.cast_nonneg (smoothPart D q₀)) θ)
      rwa [show X / (smoothPart D q₀ : ℝ) * (smoothPart D q₀ : ℝ) ^ θ =
          X * (smoothPart D q₀ : ℝ) ^ (θ - 1) by
        rw [sub_eq_add_neg, Real.rpow_add hs_posR, Real.rpow_neg_one]; ring] at hmul
    set E : ℕ := N + 1
    let box : Finset (D.primeFactors → ℕ) := Fintype.piFinset fun _ ↦ Finset.range E
    let prodVal : (D.primeFactors → ℕ) → ℕ := fun e ↦ ∏ p : D.primeFactors, (p : ℕ) ^ (e p)
    have hS_sub : S ⊆ box.image prodVal := fun s hs ↦ by
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hq₀_pos, hq₀_lt⟩ := Finset.mem_Ico.mp hq₀
      refine Finset.mem_image.mpr ⟨fun p ↦ (smoothPart D q₀).factorization p, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro p; rw [Finset.mem_range]
        have h1 : (p : ℕ) ^ (smoothPart D q₀).factorization p ≤ q₀ :=
          Nat.le_of_dvd (by omega) (dvd_trans (Nat.ordProj_dvd _ _) (smoothPart_dvd D q₀))
        have h2 := Nat.lt_pow_self (Nat.prime_of_mem_primeFactors p.2).one_lt
          (n := (smoothPart D q₀).factorization p)
        omega
      · dsimp only [prodVal]
        rw [Finset.prod_coe_sort D.primeFactors (fun p ↦ p ^ (smoothPart D q₀).factorization p),
          Finset.prod_congr rfl fun p hp ↦ by rw [factorization_smoothPart_of_mem hD (by omega) hp],
          ← smoothPart_def]
    have hinj_box : Set.InjOn prodVal (box : Set (D.primeFactors → ℕ)) := fun e₁ _ e₂ _ heq ↦ by
      funext ⟨p, hp⟩
      have hcalc : ∀ e : D.primeFactors → ℕ, (prodVal e).factorization p = e ⟨p, hp⟩ := fun e ↦ by
        dsimp only [prodVal]
        rw [Nat.factorization_prod (fun r _ ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors r.2).ne_zero), Finset.sum_apply']
        have hterm : ∀ r : D.primeFactors,
            ((r : ℕ) ^ e r).factorization p = if r = ⟨p, hp⟩ then e r else 0 := fun r ↦ by
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors r.2), Finsupp.single_apply]
          by_cases hr : r = ⟨p, hp⟩
          · subst hr; simp
          · simp [show (r : ℕ) ≠ p from fun h ↦ hr (Subtype.ext h), hr]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simpa [hcalc] using congrArg (fun n ↦ n.factorization p) heq
    have hrew : ∀ e ∈ box, ((prodVal e : ℕ) : ℝ) ^ (θ - 1) =
        ∏ p : D.primeFactors, (((p : ℕ) : ℝ) ^ (θ - 1)) ^ (e p) := fun e _ ↦ by
      dsimp only [prodVal]
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℕ) : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (θ - 1)), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_comm]
    have hS_sum_le : ∑ s ∈ S, (s : ℝ) ^ (θ - 1) ≤
        ∏ p ∈ D.primeFactors, (1 - (p : ℝ) ^ (θ - 1))⁻¹ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image (fun a ha b hb h ↦ hinj_box ha hb h), Finset.sum_congr rfl hrew,
        Finset.sum_prod_piFinset (Finset.range E), ← Finset.prod_coe_sort D.primeFactors
          (fun p ↦ (1 - (p : ℝ) ^ (θ - 1))⁻¹)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p _ ↦ ?_
      rw [← one_div, le_div_iff₀ (hprod_pos p.1 p.2), geom_sum_mul_neg]
      linarith [pow_nonneg (show (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (θ - 1) by positivity) E]
    rw [hgroup]
    refine (Finset.sum_le_sum hfiber).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hS_sum_le hX

/-- **Arbitrary-modulus bound with smooth-part factor**: for any $f$ satisfying Condition `(H)` and
any nonzero $k \in \mathbb{Z}$, there exist $d, D' \ge 1$ such that for every $\varepsilon > 0$
there is $A > 0$ with $\|K(k f, q)\| \le A \, \chi_{D'}(q)^{1/(3d)} \, q^{m - 1/(3d) + \varepsilon}$
for all $q \ge 1$. -/
theorem norm_laurentTwistedExpSum_le_smoothPart_mul_rpow {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) {k : ℤ} (hk : k ≠ 0) :
    ∃ d D' : ℕ, 1 ≤ d ∧ 1 ≤ D' ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q],
        ‖laurentTwistedExpSum f k q‖ ≤
          A * (smoothPart D' q : ℝ) ^ (1 / (3 * (d : ℝ))) *
            (q : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε) := by
  obtain ⟨d, D, hd, hD, hbound⟩ := norm_laurentTwistedExpSum_le_rpow hf
  set D' : ℕ := D * k.natAbs
  have hD'_pos : 1 ≤ D' := Nat.mul_pos hD (Int.natAbs_pos.mpr hk)
  refine ⟨d, D', hd, hD'_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨A, hA, hA_bound⟩ := hbound hε
  refine ⟨A, hA, fun q _ ↦ ?_⟩
  set s : ℕ := smoothPart D' q; set r : ℕ := q / s
  have hq_ne : q ≠ 0 := NeZero.ne q; have hsr : s * r = q := smoothPart_mul_div_eq D' q
  have hs_pos : 0 < s := smoothPart_pos D' q
  have hr_pos : 0 < r :=
    Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hsr; exact hq_ne hsr.symm
  have : NeZero s := ⟨hs_pos.ne'⟩; have : NeZero r := ⟨hr_pos.ne'⟩
  have hcop : s.Coprime r := coprime_smoothPart_div (by omega) hq_ne
  have hrD' : r.Coprime D' := coprime_div_smoothPart (by omega) hq_ne
  obtain ⟨rs, ss, hr_inv, hs_inv, -, hcop_ss⟩ := exists_crt_twist_coprime hcop
  have hkss : Nat.Coprime (k * ss).natAbs r := by
    rw [Int.natAbs_mul]
    exact (hrD'.coprime_dvd_right (dvd_mul_left k.natAbs D)).symm.mul_left hcop_ss
  have hsplit : laurentTwistedExpSum f k q =
      laurentTwistedExpSum f (k * rs) s * laurentTwistedExpSum f (k * ss) r := by
    simpa [hsr] using laurentTwistedExpSum_mul_of_coprime f k hcop hr_inv hs_inv
  have hs_rpow : (s : ℝ) ^ m ≤ (s : ℝ) ^ (1 / (3 * (d : ℝ))) *
      (s : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.mpr hs_pos)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs_pos) (by linarith)
  rw [hsplit, norm_mul]
  have h1 := (mul_le_mul (norm_laurentTwistedExpSum_le_pow f (k * rs) s)
    (hA_bound r (hrD'.coprime_dvd_right (dvd_mul_right D k.natAbs)) (k * ss) hkss)
    (norm_nonneg _) (by positivity)).trans (mul_le_mul_of_nonneg_right hs_rpow (by positivity))
  rw [show ((s : ℝ) ^ (1 / (3 * (d : ℝ))) * (s : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε)) *
      (A * (r : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε)) =
      A * (s : ℝ) ^ (1 / (3 * (d : ℝ))) * (q : ℝ) ^ ((m : ℝ) - 1 / (3 * (d : ℝ)) + ε) by
    rw [← hsr, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg s) (Nat.cast_nonneg r)]; ring] at h1
  exact h1

/-- **Partial-sum bound for $\|K(k f, q)\|$**: for `m ≥ 1`, any `f` satisfying Condition `(H)`,
and any nonzero `k : ℤ`, there exists $d \ge 1$ such that for every $\varepsilon > 0$ there is
$B > 0$ with $\sum_{1 \le q < \lceil X \rceil} \|K(k f, q)\| \le
  B \, X^{m + 1 - 1/(3d) + \varepsilon}$ for all $X \ge 1$. -/
theorem sum_norm_laurentTwistedExpSum_le {m : ℕ} (hm : 1 ≤ m)
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) {k : ℤ} (hk : k ≠ 0) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 1 ≤ X →
        ∑ q ∈ Finset.Ico 1 ⌈X⌉₊,
          (if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; ‖laurentTwistedExpSum f k q‖ else 0) ≤
        B * X ^ ((m : ℝ) + 1 - 1 / (3 * (d : ℝ)) + ε) := by
  obtain ⟨d, D', hd, hD', hbound⟩ := norm_laurentTwistedExpSum_le_smoothPart_mul_rpow hf hk
  refine ⟨d, hd, fun {ε} hε ↦ ?_⟩
  obtain ⟨A, hA, hA_bound⟩ := hbound hε
  set θ : ℝ := 1 / (3 * (d : ℝ))
  have hθ1 : θ < 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [show θ = 1 / (3 * (d : ℝ)) from rfl, div_lt_one (by positivity)]; linarith
  set P : ℝ := ∏ p ∈ D'.primeFactors, (1 - (p : ℝ) ^ (θ - 1))⁻¹
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt) (by linarith)))
  refine ⟨A * P, mul_pos hA hP_pos, fun {X} hX ↦ ?_⟩
  have hexp_nonneg : 0 ≤ (m : ℝ) - θ + ε := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hterm : ∀ q ∈ Finset.Ico 1 ⌈X⌉₊,
      (if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; ‖laurentTwistedExpSum f k q‖ else 0) ≤
        A * X ^ ((m : ℝ) - θ + ε) * (smoothPart D' q : ℝ) ^ θ := fun q hq ↦ by
    obtain ⟨hq1, hqX⟩ := Finset.mem_Ico.mp hq
    have hq_ne : q ≠ 0 := by omega
    have : NeZero q := ⟨hq_ne⟩
    rw [dite_eq_left hq_ne]
    have h1 := (hA_bound q).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.lt_ceil.mp hqX).le hexp_nonneg) (by positivity)
    linarith
  have hsum : ∑ q ∈ Finset.Ico 1 ⌈X⌉₊,
        (if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; ‖laurentTwistedExpSum f k q‖ else 0) ≤
      A * X ^ ((m : ℝ) - θ + ε) * (X * P) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_smoothPart_rpow_le (by omega) hθ1 (by linarith))
      (by positivity)
  have hmul_X : X ^ ((m : ℝ) - θ + ε) * X = X ^ ((m : ℝ) + 1 - θ + ε) := by
    rw [show (m : ℝ) + 1 - θ + ε = ((m : ℝ) - θ + ε) + 1 by ring,
      Real.rpow_add (by linarith : (0 : ℝ) < X) ((m : ℝ) - θ + ε) 1, Real.rpow_one]
  exact hsum.trans_eq (by rw [← hmul_X]; ring)

end SmoothPart

/-! ### 6. Coprime-tuple index set $I_{m+1}(x)$ and unconditional Weyl equidistribution -/

section CoprimeTupleAndEquidistribution

/-- The finite index set $I_{m+1}(x)$ of coprime tuples $(q; p_1, \dots, p_m)$ with
$1 \le q < x$, $1 \le p_j < q$, and $\gcd(p_j, q) = 1$ for all $j \in \mathrm{Fin}\, m$. -/
noncomputable def coprimeTupleSet (m : ℕ) (x : ℝ) : Finset (ℕ × (Fin m → ℕ)) :=
  (Finset.Ico 1 ⌈x⌉₊).biUnion fun q ↦
    (Fintype.piFinset fun _ : Fin m ↦
      (Finset.Ico 1 q).filter fun p ↦ Nat.Coprime p q).image (q, ·)

/-- Definitional expansion of `ExponentialSum.coprimeTupleSet`. -/
theorem coprimeTupleSet_def (m : ℕ) (x : ℝ) :
    coprimeTupleSet m x =
      (Finset.Ico 1 ⌈x⌉₊).biUnion fun q ↦
        (Fintype.piFinset fun _ : Fin m ↦
          (Finset.Ico 1 q).filter fun p ↦ Nat.Coprime p q).image (q, ·) := rfl

/-- Membership characterization for `ExponentialSum.coprimeTupleSet`. -/
@[simp, grind =]
theorem mem_coprimeTupleSet_iff {m : ℕ} {x : ℝ} {qp : ℕ × (Fin m → ℕ)} :
    qp ∈ coprimeTupleSet m x ↔
      1 ≤ qp.1 ∧ (qp.1 : ℝ) < x ∧
        ∀ j : Fin m, 1 ≤ qp.2 j ∧ qp.2 j < qp.1 ∧ Nat.Coprime (qp.2 j) qp.1 := by
  classical
  rcases qp with ⟨q, p⟩
  simp only [coprimeTupleSet_def, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨q', ⟨hq'1, hq'x⟩, p', hp', h1, h2⟩ ↦ h1 ▸ h2 ▸
      ⟨hq'1, Nat.lt_ceil.mp hq'x, fun j ↦ ⟨(hp' j).1.1, (hp' j).1.2, (hp' j).2⟩⟩,
    fun ⟨hq1, hqx, hp⟩ ↦ ⟨q, ⟨hq1, Nat.lt_ceil.mpr hqx⟩, p,
      fun j ↦ ⟨⟨(hp j).1, (hp j).2.1⟩, (hp j).2.2⟩, rfl, rfl⟩⟩

private lemma pairwiseDisjoint_coprimeTupleFibers (m : ℕ) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint fun q ↦
      (Fintype.piFinset fun _ : Fin m ↦
        (Finset.Ico 1 q).filter fun p ↦ Nat.Coprime p q).image (q, ·) := by
  intro q₁ _ q₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]; intro qp h1 h2
  obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, -, hEq⟩ := Finset.mem_image.mp h2
  exact hne (Prod.mk.inj hEq).1.symm

/-- Exact cardinality of `ExponentialSum.coprimeTupleSet`: for $m \ge 1$,
$\# I_{m+1}(x) = \sum_{2 \le q < \lceil x \rceil} \varphi(q)^m$. -/
theorem card_coprimeTupleSet_eq_sum_totient {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (coprimeTupleSet m x).card = ∑ q ∈ Finset.Ico 2 ⌈x⌉₊, q.totient ^ m := by
  classical
  rw [coprimeTupleSet_def, Finset.card_biUnion (pairwiseDisjoint_coprimeTupleFibers m _)]
  have hterm : ∀ q ∈ Finset.Ico 1 ⌈x⌉₊,
      ((Fintype.piFinset fun _ : Fin m ↦
        (Finset.Ico 1 q).filter fun p ↦ Nat.Coprime p q).image (q, ·)).card =
        if q = 1 then 0 else q.totient ^ m := fun q hq ↦ by
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs with h1
    · subst h1; simp [zero_pow (by omega : m ≠ 0)]
    · have heq : (Finset.Ico 1 q).filter (fun p ↦ Nat.Coprime p q) =
          (Finset.range q).filter (fun p ↦ q.Coprime p) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.coprime_comm]
        refine ⟨fun ⟨⟨_, hlt⟩, hcop⟩ ↦ ⟨hlt, hcop⟩, fun ⟨hlt, hcop⟩ ↦ ⟨⟨?_, hlt⟩, hcop⟩⟩
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · rw [Nat.coprime_zero_right] at hcop; omega
        · exact hp
      rw [heq, Nat.totient_eq_card_coprime]
  rw [Finset.sum_congr rfl hterm]
  by_cases hx : ⌈x⌉₊ ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      Finset.sum_empty]
  · have hsplit : Finset.Ico 1 ⌈x⌉₊ = insert 1 (Finset.Ico 2 ⌈x⌉₊) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun q hq ↦ by
      have := (Finset.mem_Ico.mp hq).1; simp [show q ≠ 1 by omega]

/-- **Counterexample witness at $q = 1$**: for $m = 1$ and $x = 2$, the $q = 1$ fiber in
$I_2(2)$ is empty because no integer satisfies $1 \le p_1 < 1$, so
$\# I_2(2) = 0 \neq 1 = \sum_{1 \le q < 2} \varphi(q)^1$. -/
theorem card_coprimeTupleSet_one_two_ne_totient :
    (coprimeTupleSet 1 2).card = 0 ∧
      (coprimeTupleSet 1 2).card ≠ ∑ q ∈ Finset.Ico 1 ⌈(2 : ℝ)⌉₊, q.totient ^ 1 := by
  have hceil : ⌈(2 : ℝ)⌉₊ = 2 := by exact_mod_cast Nat.ceil_natCast (2 : ℕ)
  have hcard : (coprimeTupleSet 1 2).card = 0 := by
    rw [card_coprimeTupleSet_eq_sum_totient (by omega), hceil, Finset.Ico_self, Finset.sum_empty]
  refine ⟨hcard, ?_⟩
  rw [hcard, hceil]
  have hsum : ∑ q ∈ Finset.Ico 1 2, q.totient ^ 1 = 1 := by decide
  omega

private lemma exists_pos_mul_rpow_le_totient_aux {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ}, 1 ≤ q → c * (q : ℝ) ^ (1 - ε) ≤ (q.totient : ℝ) := by
  let P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  refine ⟨((1 : ℝ) / 2) ^ P, by positivity, fun {q} hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hprod_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have htot_eq : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) / (p : ℝ) := by
    have hmul := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q)
    push_cast at hmul
    rw [Finset.prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
      at hmul
    rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hprod_pos.ne']; exact hmul
  rw [htot_eq, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· < P)]
  set S₁ := q.primeFactors.filter (· < P); set S₂ := q.primeFactors.filter (fun p ↦ ¬ p < P)
  have hhalf : ∀ p ∈ q.primeFactors, (1 : ℝ) / 2 ≤ ((p : ℝ) - 1) / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hS₁ : ((1 : ℝ) / 2) ^ P ≤ ∏ p ∈ S₁, ((p : ℝ) - 1) / (p : ℝ) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      simpa using Finset.card_le_card (show S₁ ⊆ Finset.range P from
        fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2))).trans <|
      (Finset.prod_const ((1 : ℝ) / 2)).symm ▸ Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
        fun p hp ↦ hhalf p (Finset.mem_filter.mp hp).1
  have hS₂ : (q : ℝ) ^ (-ε) ≤ ∏ p ∈ S₂, ((p : ℝ) - 1) / (p : ℝ) := by
    have hterm : ∀ p ∈ S₂, (p : ℝ) ^ (-ε) ≤ ((p : ℝ) - 1) / (p : ℝ) := fun p hp ↦ by
      obtain ⟨hpf, hge⟩ := Finset.mem_filter.mp hp
      have h2 := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp hge))) hε.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
      have hinv : (p : ℝ) ^ (-ε) ≤ (1 : ℝ) / 2 := by
        rw [Real.rpow_neg (Nat.cast_nonneg p), one_div]; exact inv_anti₀ (by norm_num) h2
      exact hinv.trans (hhalf p hpf)
    have hprod_le : (∏ p ∈ S₂, (p : ℝ)) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr <| Nat.le_of_dvd hq <|
        (Finset.prod_dvd_prod_of_subset S₂ q.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd q)
    have hpos : (0 : ℝ) < ∏ p ∈ S₂, (p : ℝ) := Finset.prod_pos fun p hp ↦
      Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact (Real.rpow_le_rpow_of_nonpos hpos hprod_le (by linarith)).trans <|
      (Real.finsetProd_rpow S₂ (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) (-ε)) ▸
        Finset.prod_le_prod₀ (fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _) hterm
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hS₁ hS₂ (Real.rpow_nonneg hq_pos.le _)
    (Finset.prod_nonneg fun p hp ↦ by linarith [hhalf p (Finset.mem_filter.mp hp).1])) hq_pos.le
  rw [show (q : ℝ) ^ (1 - ε) = (q : ℝ) * (q : ℝ) ^ (-ε) by
    rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one]]
  linarith

/-- **Power lower bound for the coprime-tuple index set $I_{m+1}(x)$**: for $m \ge 1$ and every
$\varepsilon > 0$, there exist $c > 0$ and $X_0 > 0$ such that
$c \, x^{m + 1 - \varepsilon} \le \# I_{m+1}(x)$ for all $x \ge X_0$. -/
theorem exists_pos_mul_rpow_le_card_coprimeTupleSet {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ c X₀ : ℝ, 0 < c ∧ 0 < X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      c * x ^ ((m : ℝ) + 1 - ε) ≤ ((coprimeTupleSet m x).card : ℝ) := by
  set ε' : ℝ := min (1 / 2) (ε / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (div_pos hε hm_pos)
  have hmε'_le : (m : ℝ) * ε' ≤ ε := (le_div_iff₀' hm_pos).mp (min_le_right _ _)
  obtain ⟨c₀, hc₀, htot⟩ := exists_pos_mul_rpow_le_totient_aux hε'_pos
  set c : ℝ := c₀ ^ m * (1 / 4) * (1 / 2) ^ ((m : ℝ) * (1 - ε'))
  refine ⟨c, 8, by positivity, by norm_num, fun {x} hx ↦ ?_⟩
  rw [card_coprimeTupleSet_eq_sum_totient hm x, Nat.cast_sum]
  set N : ℕ := ⌈x⌉₊; set L : ℕ := ⌈x / 2⌉₊
  have hx_pos : (0 : ℝ) < x := by linarith
  have hL_ge2 : 2 ≤ L := by exact_mod_cast (show (2 : ℝ) ≤ x / 2 by linarith).trans (Nat.le_ceil _)
  have hsub : Finset.Ico L N ⊆ Finset.Ico 2 N := fun q hq ↦
    Finset.mem_Ico.mpr ⟨le_trans hL_ge2 (Finset.mem_Ico.mp hq).1, (Finset.mem_Ico.mp hq).2⟩
  have hcount : x / 4 ≤ ((Finset.Ico L N).card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith))]
    linarith [Nat.le_ceil x, Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x / 2 by linarith)]
  have hterm : ∀ q ∈ Finset.Ico L N,
      c₀ ^ m * (x / 2) ^ ((m : ℝ) * (1 - ε')) ≤ ((q.totient ^ m : ℕ) : ℝ) := fun q hq ↦ by
    obtain ⟨hqL, -⟩ := Finset.mem_Ico.mp hq
    have hε'_le1 : ε' ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmono : (x / 2) ^ ((m : ℝ) * (1 - ε')) ≤ (q : ℝ) ^ ((m : ℝ) * (1 - ε')) :=
      Real.rpow_le_rpow (by linarith) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hqL))
        (mul_nonneg (Nat.cast_nonneg m) (by linarith))
    rw [Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans ?_
    have hpow_q : ((q : ℝ) ^ (1 - ε')) ^ m = (q : ℝ) ^ ((m : ℝ) * (1 - ε')) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm]
    rw [← hpow_q, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (htot (by omega)) m
  have hx_rpow_le : x ^ ((m : ℝ) + 1 - ε) ≤ x * x ^ ((m : ℝ) * (1 - ε')) := by
    rw [show x * x ^ ((m : ℝ) * (1 - ε')) = x ^ (1 + (m : ℝ) * (1 - ε')) by
      rw [Real.rpow_add hx_pos, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hstep : c * (x * x ^ ((m : ℝ) * (1 - ε'))) =
      (x / 4) * (c₀ ^ m * (x / 2) ^ ((m : ℝ) * (1 - ε'))) := by
    rw [show x / 2 = (1 / 2) * x by ring, Real.mul_rpow (by norm_num) hx_pos.le]
    dsimp only [c]; ring
  have hsum_const : ((Finset.Ico L N).card : ℝ) * (c₀ ^ m * (x / 2) ^ ((m : ℝ) * (1 - ε'))) =
      ∑ _q ∈ Finset.Ico L N, c₀ ^ m * (x / 2) ^ ((m : ℝ) * (1 - ε')) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity)).trans <|
    hstep ▸ (mul_le_mul_of_nonneg_right hcount (by positivity)).trans <|
      hsum_const ▸ (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)

private lemma sum_fiber_coprimeTupleSet_eq_laurentTwistedExpSum {m : ℕ}
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (k : ℤ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∑ p ∈ (Fintype.piFinset fun _ : Fin m ↦ (Finset.Ico 1 q).filter fun r ↦ Nat.Coprime r q),
      (if hp : ∀ j : Fin m, Nat.Coprime (p j) q then
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((f.evalUnits fun j ↦ ZMod.unitOfCoprime (p j) (hp j)).val : ℂ) / (q : ℂ))
      else 0) = laurentTwistedExpSum f k q := by
  classical
  set U := Fintype.piFinset fun _ : Fin m ↦ (Finset.Ico 1 q).filter fun r ↦ Nat.Coprime r q
  let toUnits : (Fin m → ℕ) → (Fin m → (ZMod q)ˣ) := fun p j ↦
    if h : Nat.Coprime (p j) q then ZMod.unitOfCoprime (p j) h else 1
  rw [laurentTwistedExpSum_def]
  refine Finset.sum_bij (fun p _ ↦ toUnits p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun p hp ↦ ?_
  · intro p₁ hp₁ p₂ hp₂ heq; funext j
    have h1 := Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hp₁) j)
    have h2 := Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hp₂) j)
    have h' := congrArg Units.val (congrFun heq j)
    dsimp only [toUnits] at h'
    rw [dite_eq_left h1.2, dite_eq_left h2.2, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime] at h'
    have hv := congrArg ZMod.val h'
    rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp h1.1).2,
      ZMod.val_natCast_of_lt (Finset.mem_Ico.mp h2.1).2] at hv
  · intro x _
    let p : Fin m → ℕ := fun j ↦ (x j : ZMod q).val
    have hp_mem : p ∈ U := Fintype.mem_piFinset.mpr fun j ↦ by
      have hcop : Nat.Coprime (p j) q :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact (x j).isUnit)
      have hpos : 1 ≤ p j := by
        rcases Nat.eq_zero_or_pos (p j) with hp0 | hp0
        · rw [hp0, Nat.coprime_zero_left] at hcop; omega
        · exact hp0
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩, hcop⟩
    refine ⟨p, hp_mem, funext fun j ↦ Units.ext ?_⟩
    have hcop := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hp_mem) j)).2
    change (if h : Nat.Coprime (p j) q then ZMod.unitOfCoprime (p j) h else 1 : (ZMod q)ˣ).val = _
    rw [dite_eq_left hcop, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · have hcop : ∀ j, Nat.Coprime (p j) q := fun j ↦
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hp) j)).2
    rw [dite_eq_left hcop, show toUnits p = fun j ↦ ZMod.unitOfCoprime (p j) (hcop j) by
      funext j; dsimp only [toUnits]; rw [dite_eq_left (hcop j)]]
    set z : ZMod q := f.evalUnits (fun j ↦ ZMod.unitOfCoprime (p j) (hcop j))
    rw [show (k : ZMod q) * z = (((k * (z.val : ℤ)) : ℤ) : ZMod q) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
    push_cast; congr 1; ring

/-- **Unconditional Weyl equidistribution under Condition `(H)`**: for `m ≥ 1`, any multivariate
integer Laurent polynomial $f \in \mathbb{Z}[x_1^{\pm 1}, \dots, x_m^{\pm 1}]$ satisfying
Condition `(H)`, and any nonzero integer $k$,
$$
  \lim_{x \to \infty} \frac{1}{|I_{m+1}(x)|}
    \sum_{(q, p) \in I_{m+1}(x)}
      \exp\!\left(\frac{2\pi i k}{q} \, f\bigl(p \bmod q\bigr)\right) = 0.
$$ -/
theorem tendsto_laurentPoly_weylSum_zero {m : ℕ} (hm : 1 ≤ m)
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) {k : ℤ} (hk : k ≠ 0) :
    Tendsto
      (fun x : ℝ ↦
        ((coprimeTupleSet m x).card : ℂ)⁻¹ *
          ∑ qp ∈ coprimeTupleSet m x,
            if hq : qp.1 ≠ 0 then
              let : NeZero qp.1 := ⟨hq⟩
              if hp : ∀ j : Fin m, Nat.Coprime (qp.2 j) qp.1 then
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                  ((f.evalUnits fun j ↦ ZMod.unitOfCoprime (qp.2 j) (hp j)).val : ℂ) /
                    (qp.1 : ℂ))
              else 0
            else 0)
      atTop (𝓝 0) := by
  classical
  obtain ⟨d, hd, hnum⟩ := sum_norm_laurentTwistedExpSum_le hm hf hk
  set ε : ℝ := 1 / (9 * (d : ℝ)); have hε : 0 < ε := by positivity
  obtain ⟨B, hB, hB_bound⟩ := hnum hε
  obtain ⟨c, X₀, hc, hX₀, hden⟩ := exists_pos_mul_rpow_le_card_coprimeTupleSet hm hε
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hlim : Tendsto (fun x : ℝ ↦ (B / c) * x ^ (-ε)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hε).const_mul (B / c)
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine ⟨max (max 2 X₀) X₁, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_trans (le_max_left 2 X₀) (le_max_left _ _)) hx
  have hx0 : X₀ ≤ x := le_trans (le_trans (le_max_right 2 X₀) (le_max_left _ _)) hx
  have hx1 : X₁ ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hsum_eq :
      ∑ qp ∈ coprimeTupleSet m x,
        (if hq : qp.1 ≠ 0 then
          let : NeZero qp.1 := ⟨hq⟩
          if hp : ∀ j : Fin m, Nat.Coprime (qp.2 j) qp.1 then
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
              ((f.evalUnits fun j ↦ ZMod.unitOfCoprime (qp.2 j) (hp j)).val : ℂ) / (qp.1 : ℂ))
          else 0
        else 0) =
      ∑ q ∈ Finset.Ico 2 ⌈x⌉₊,
        if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; laurentTwistedExpSum f k q else 0 := by
    rw [coprimeTupleSet_def, Finset.sum_biUnion (pairwiseDisjoint_coprimeTupleFibers m _)]
    have h1_eq : Finset.Ico 1 ⌈x⌉₊ = insert 1 (Finset.Ico 2 ⌈x⌉₊) := by
      have : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx2.trans (Nat.le_ceil x)
      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hemp1 : (Fintype.piFinset fun _ : Fin m ↦
        (Finset.Ico 1 1).filter fun r ↦ Nat.Coprime r 1) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have h0 := (Fintype.mem_piFinset.mp hp) ⟨0, hm⟩; simp at h0
    rw [h1_eq, Finset.sum_insert (by simp), hemp1, Finset.image_empty, Finset.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq2 : 2 ≤ q := (Finset.mem_Ico.mp hq).1; have hq_ne : q ≠ 0 := by omega
    have : NeZero q := ⟨hq_ne⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), dite_eq_left hq_ne]
    simpa only [dite_eq_left hq_ne] using
      sum_fiber_coprimeTupleSet_eq_laurentTwistedExpSum f k hq2
  rw [dist_zero_right, hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hnum_le :
      ‖∑ q ∈ Finset.Ico 2 ⌈x⌉₊,
        if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; laurentTwistedExpSum f k q else 0‖ ≤
      B * x ^ ((m : ℝ) + 1 - 1 / (3 * (d : ℝ)) + ε) := by
    have hsub : Finset.Ico 2 ⌈x⌉₊ ⊆ Finset.Ico 1 ⌈x⌉₊ := fun q hq ↦
      Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hq).1; omega, (Finset.mem_Ico.mp hq).2⟩
    refine (norm_sum_le _ _).trans <|
      (Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp).le.trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ by split_ifs <;> simp).trans
        (hB_bound (by linarith))
  have hratio : ((coprimeTupleSet m x).card : ℝ)⁻¹ *
      ‖∑ q ∈ Finset.Ico 2 ⌈x⌉₊,
        if hq : q ≠ 0 then let : NeZero q := ⟨hq⟩; laurentTwistedExpSum f k q else 0‖ ≤
      (B / c) * x ^ (-ε) := by
    refine (mul_le_mul (inv_anti₀ (by positivity) (hden hx0)) hnum_le (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show (c * x ^ ((m : ℝ) + 1 - ε))⁻¹ * (B * x ^ ((m : ℝ) + 1 - 1 / (3 * (d : ℝ)) + ε)) =
        (B / c) * (x ^ ((m : ℝ) + 1 - 1 / (3 * (d : ℝ)) + ε) / x ^ ((m : ℝ) + 1 - ε)) by
      field_simp, ← Real.rpow_sub hx_pos]
    congr 2; dsimp only [ε]; field_simp; ring
  have hlt : (B / c) * x ^ (-ε) < δ := by
    have h1 := hX₁ x hx1; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact lt_of_le_of_lt hratio hlt

end CoprimeTupleAndEquidistribution

end ExponentialSum
