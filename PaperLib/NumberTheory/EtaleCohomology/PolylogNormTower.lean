module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Polylogarithm Norm Towers and the Huber-Kings-Soule Comparison
This module formalizes the cyclotomic polylogarithm distribution tower of Beilinson (1984) and
Huber and Kings (1999, Ann. Sci. Ec. Norm. Super. 32, Theorem 1.2.1, and 2003, Duke Math. J. 119,
Theorem 0.2.1 and Corollary 1.2.4) over rational, finite Kummer-Tate, and p-adic integer rings,
establishing Galois equivariance, ramified and unramified Euler-system norm compatibility, and the
explicit invertible factorial comparison with Soule's twisted circular-unit classes (Soule 1979,
Invent. Math. 55, and 1981, Math. Ann. 268).
-/

@[expose] public section

namespace NumberTheory.EtaleCohomology.PolylogNormTower

open PowerSeries
/-! ### 1. Cyclotomic Galois and Kummer-Tate Module Actions -/
/-- Scoped primality witness for $\ell = 3$ used in concrete ground evaluations. -/
scoped instance instFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Scoped primality witness for $\ell = 5$ used in concrete ground evaluations. -/
scoped instance instFactFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Cyclotomic Galois translation equivalence on functions $\mathbb{Z}/N\mathbb{Z} \to R$. -/
def galMap (N : ℕ) (R : Type*) [CommRing R] (g : (ZMod N)ˣ) : (ZMod N → R) ≃ₗ[R] (ZMod N → R) where
  toFun f a := f (g.val * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f a := f (g.inv * a)
  left_inv f := funext fun a => congrArg f (by rw [← mul_assoc, g.val_inv, one_mul])
  right_inv f := funext fun a => congrArg f (by rw [← mul_assoc, g.inv_val, one_mul])
/-- Pointwise evaluation of the cyclotomic Galois translation equivalence on functions. -/
@[scoped simp] theorem galMap_apply (N : ℕ) (R : Type*) [CommRing R] (g : (ZMod N)ˣ)
    (f : ZMod N → R) (a : ZMod N) : galMap N R g f a = f ((g : ZMod N) * a) := rfl
/-- Multiplicative composition law for cyclotomic Galois translation across units. -/
theorem galMap_mul (N : ℕ) (R : Type*) [CommRing R] (g h : (ZMod N)ˣ) (f : ZMod N → R) :
    galMap N R (g * h) f = galMap N R g (galMap N R h f) := funext fun a =>
  congrArg f (by rw [Units.val_mul, mul_assoc, mul_left_comm ((g : ZMod N)) ((h : ZMod N)) a])
/-- Cyclotomic Galois translation equivalence on primitive unit-supported functions. -/
def unitGalMap (N : ℕ) (R : Type*) [CommRing R] (g : (ZMod N)ˣ) :
    ((ZMod N)ˣ → R) ≃ₗ[R] ((ZMod N)ˣ → R) where
  toFun f u := f (g * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f u := f (⟨g.inv, g.val, g.inv_val, g.val_inv⟩ * u)
  left_inv f := funext fun u => congrArg f (mul_inv_cancel_left g u)
  right_inv f := funext fun u => congrArg f (inv_mul_cancel_left g u)
/-- Pointwise evaluation of the Galois action on unit-supported functions. -/
@[scoped simp] theorem unitGalMap_apply (N : ℕ) (R : Type*) [CommRing R] (g : (ZMod N)ˣ)
    (f : (ZMod N)ˣ → R) (u : (ZMod N)ˣ) : unitGalMap N R g f u = f (g * u) := rfl
/-- Finite Kummer-Tate $i$-twisted Galois equivalence at conductor $M$ divisible by $\ell^r$. -/
def tateMap (l r M : ℕ) (hdiv : l ^ r ∣ M) (i : ℕ) (g : (ZMod M)ˣ) :
    (ZMod M → ZMod (l ^ r)) ≃ₗ[ZMod (l ^ r)] (ZMod M → ZMod (l ^ r)) where
  toFun f b := (ZMod.castHom hdiv (ZMod (l ^ r)) g.val) ^ i * f (g.val * b)
  map_add' f₁ f₂ := funext fun b => mul_add _ (f₁ _) (f₂ _)
  map_smul' c f := funext fun b => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
  invFun f b := (ZMod.castHom hdiv (ZMod (l ^ r)) g.inv) ^ i * f (g.inv * b)
  left_inv f := funext fun b => by
    change (ZMod.castHom hdiv (ZMod (l ^ r)) g.inv) ^ i *
      ((ZMod.castHom hdiv (ZMod (l ^ r)) g.val) ^ i * f (g.val * (g.inv * b))) = f b
    rw [← mul_assoc, ← mul_pow, ← map_mul, g.inv_val, map_one, one_pow, one_mul,
      ← mul_assoc, g.val_inv, one_mul]
  right_inv f := funext fun b => by
    change (ZMod.castHom hdiv (ZMod (l ^ r)) g.val) ^ i *
      ((ZMod.castHom hdiv (ZMod (l ^ r)) g.inv) ^ i * f (g.inv * (g.val * b))) = f b
    rw [← mul_assoc, ← mul_pow, ← map_mul, g.val_inv, map_one, one_pow, one_mul,
      ← mul_assoc, g.inv_val, one_mul]
/-- Pointwise evaluation of the finite Kummer-Tate $i$-twisted Galois action. -/
@[scoped simp] theorem tateMap_apply (l r M : ℕ) (hdiv : l ^ r ∣ M) (i : ℕ) (g : (ZMod M)ˣ)
    (f : ZMod M → ZMod (l ^ r)) (b : ZMod M) : tateMap l r M hdiv i g f b =
      (ZMod.castHom hdiv (ZMod (l ^ r)) (g : ZMod M)) ^ i * f ((g : ZMod M) * b) := rfl
/-- Cyclotomic character twist decomposition and group law for the Kummer-Tate action. -/
theorem galMap_smul_tateMap (l r M : ℕ) (hdiv : l ^ r ∣ M) (i : ℕ) (g h : (ZMod M)ˣ)
    (f : ZMod M → ZMod (l ^ r)) : (ZMod.castHom hdiv (ZMod (l ^ r)) (g : ZMod M)) ^ i •
      galMap M (ZMod (l ^ r)) g (tateMap l r M hdiv i h f) = tateMap l r M hdiv i (g * h) f := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul, galMap_apply, tateMap_apply, Units.val_mul, map_mul,
    mul_pow]
  rw [show (g : ZMod M) * (h : ZMod M) * b = (h : ZMod M) * ((g : ZMod M) * b) by ring]
  ring
/-- Predicate asserting $(\mathbb{Z}/N\mathbb{Z})^\times$-equivariance on functions. -/
def IsGalEquiv {N : ℕ} {R : Type*} [CommRing R] (L : (ZMod N → R) →ₗ[R] (ZMod N → R)) : Prop :=
  ∀ (g : (ZMod N)ˣ) (f : ZMod N → R), L (galMap N R g f) = galMap N R g (L f)
/-- Predicate asserting $(\mathbb{Z}/N\mathbb{Z})^\times$-equivariance on primitive classes. -/
def IsPrimEquiv {N : ℕ} {R : Type*} [CommRing R]
    (L : ((ZMod N)ˣ → R) →ₗ[R] ((ZMod N)ˣ → R)) : Prop :=
  ∀ (g : (ZMod N)ˣ) (f : (ZMod N)ˣ → R), L (unitGalMap N R g f) = unitGalMap N R g (L f)
/-! ### 2. Formal Exponential Series and Raabe's Multiplication Theorem -/
private noncomputable def hurwitz (f : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n f
private theorem hurwitz_sub (f g : PowerSeries ℚ) (n : ℕ) :
    hurwitz (f - g) n = hurwitz f n - hurwitz g n := by simp only [hurwitz, map_sub, mul_sub]
private theorem hurwitz_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (n : ℕ) :
    hurwitz (∑ j ∈ s, f j) n = ∑ j ∈ s, hurwitz (f j) n := by
  simp only [hurwitz, map_sum, Finset.mul_sum]
private theorem hurwitz_mul (f g : PowerSeries ℚ) (n : ℕ) : hurwitz (f * g) n =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * hurwitz f k * hurwitz g (n - k) := by
  rw [hurwitz, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfac : (n.factorial : ℚ) = (n.choose k : ℚ) * k.factorial * (n - k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)).symm
  dsimp only
  rw [hurwitz, hurwitz, hfac]
  ring
private theorem hurwitz_rescale_exp (t : ℚ) (n : ℕ) : hurwitz (rescale t (exp ℚ)) n = t ^ n := by
  rw [hurwitz, coeff_rescale, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]
private theorem rescale_pow_eq (s : ℚ) (k : ℕ) :
    (rescale s (exp ℚ)) ^ k = rescale ((k : ℚ) * s) (exp ℚ) := by
  have h := congrArg (rescale s) (exp_pow_eq_rescale_exp (A := ℚ) k)
  rw [map_pow] at h
  refine h.trans ?_
  ext n
  simp only [coeff_rescale, mul_pow]
  ring
private theorem bernoulli_gen_scaled (s t : ℚ) :
    (PowerSeries.mk fun n => s ^ n * (Polynomial.bernoulli n).eval t / (n.factorial : ℚ)) *
      (rescale s (exp ℚ) - 1) = s • (PowerSeries.X * rescale (s * t) (exp ℚ)) := by
  have hbase := congrArg (rescale s) (Polynomial.bernoulli_generating_function (A := ℚ) t)
  rw [map_mul, map_sub, map_one] at hbase
  convert hbase using 1
  · congr 1
    ext n
    simp only [coeff_mk, coeff_rescale, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_smul, Algebra.algebraMap_self, Polynomial.map_id, Polynomial.eval_smul,
      smul_eq_mul, RingHom.id_apply]
    ring
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [PowerSeries.coeff_smul, coeff_succ_X_mul, coeff_rescale, smul_eq_mul]
      ring
private theorem exp_sub_one_ne_zero {s : ℚ} (hs : s ≠ 0) : rescale s (exp ℚ) - 1 ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [map_sub, coeff_rescale, coeff_exp, PowerSeries.coeff_one, map_zero] at hc
  simp only [Nat.factorial_one, Nat.cast_one, div_one, Algebra.algebraMap_self, RingHom.id_apply,
    pow_one, mul_one, one_ne_zero, ↓reduceIte, sub_zero] at hc
  exact hs hc
/-- Raabe's multiplication theorem for Bernoulli polynomials over $\mathbb{Q}$. -/
theorem bernoulli_raabe_rat (i q : ℕ) (hq : 1 ≤ q) (x : ℚ) :
    (q : ℚ) ^ i * ∑ k ∈ Finset.range q, (Polynomial.bernoulli i).eval (x + (k : ℚ) / (q : ℚ)) =
      (q : ℚ) * (Polynomial.bernoulli i).eval ((q : ℚ) * x) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : PowerSeries ℚ := ∑ k ∈ Finset.range q, PowerSeries.mk fun n =>
    (q : ℚ) ^ n * (Polynomial.bernoulli n).eval (x + (k : ℚ) / (q : ℚ)) / (n.factorial : ℚ)
  let G : PowerSeries ℚ := (q : ℚ) • PowerSeries.mk fun n =>
    (Polynomial.bernoulli n).eval ((q : ℚ) * x) / (n.factorial : ℚ)
  have hsum : F * (rescale (q : ℚ) (exp ℚ) - 1) = (q : ℚ) •
      (PowerSeries.X * rescale ((q : ℚ) * x) (exp ℚ) * ∑ k ∈ Finset.range q, (exp ℚ) ^ k) := by
    dsimp only [F]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bernoulli_gen_scaled (q : ℚ) (x + (k : ℚ) / (q : ℚ)),
      show (q : ℚ) * (x + (k : ℚ) / (q : ℚ)) = (q : ℚ) * x + (k : ℚ) by field_simp [hq0],
      ← exp_mul_exp_eq_exp_add, ← exp_pow_eq_rescale_exp, mul_assoc]
  have hgeom : (∑ k ∈ Finset.range q, (exp ℚ) ^ k) * (rescale 1 (exp ℚ) - 1) =
      rescale (q : ℚ) (exp ℚ) - 1 := by
    rw [rescale_one, RingHom.id_apply, geom_sum_mul, exp_pow_eq_rescale_exp]
  have hG : G * (rescale 1 (exp ℚ) - 1) =
      (q : ℚ) • (PowerSeries.X * rescale ((q : ℚ) * x) (exp ℚ)) := by
    have hb1 := bernoulli_gen_scaled 1 ((q : ℚ) * x)
    simp only [one_pow, one_mul, one_smul] at hb1
    dsimp only [G]
    rw [smul_mul_assoc, hb1]
  have hFG : F * (rescale (q : ℚ) (exp ℚ) - 1) = G * (rescale (q : ℚ) (exp ℚ) - 1) := by
    apply mul_right_cancel₀ (exp_sub_one_ne_zero one_ne_zero)
    rw [hsum, smul_mul_assoc, mul_assoc, hgeom, ← smul_mul_assoc, ← hG]
    ring
  have hcoeff := congrArg (fun S => hurwitz S i) (mul_right_cancel₀ (exp_sub_one_ne_zero hq0) hFG)
  have hfac : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  dsimp only [F, G, hurwitz] at hcoeff
  rw [map_sum, PowerSeries.coeff_smul, smul_eq_mul, coeff_mk, Finset.mul_sum] at hcoeff
  calc (q : ℚ) ^ i * ∑ k ∈ Finset.range q, (Polynomial.bernoulli i).eval (x + (k : ℚ) / (q : ℚ))
      = ∑ k ∈ Finset.range q, (i.factorial : ℚ) * PowerSeries.coeff i (PowerSeries.mk fun n =>
          (q : ℚ) ^ n * (Polynomial.bernoulli n).eval (x + (k : ℚ) / (q : ℚ)) /
            (n.factorial : ℚ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [coeff_mk]
          field_simp [hfac]
    _ = (q : ℚ) * (Polynomial.bernoulli i).eval ((q : ℚ) * x) := by
        rw [hcoeff]
        field_simp [hfac]
/-! ### 3. Kubert-Beilinson Polylogarithm Distribution Tower over Q -/
/-- Rational degree-$i$ Kubert-Beilinson cyclotomic polylogarithm distribution at conductor $N$. -/
noncomputable def ratPolylog (N i : ℕ) : ZMod N → ℚ := fun a => if 1 ≤ N ∧ 1 ≤ i then
    ((N : ℚ) ^ (i - 1) / (Nat.factorial i : ℚ)) *
      (Polynomial.bernoulli i).eval ((a.val : ℚ) / (N : ℚ))
  else 0
private theorem ratPolylog_pos (N i : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) (a : ZMod N) :
    ratPolylog N i a = ((N : ℚ) ^ (i - 1) / (Nat.factorial i : ℚ)) *
      (Polynomial.bernoulli i).eval ((a.val : ℚ) / (N : ℚ)) := ite_eq_left ⟨hN, hi⟩
/-- Explicit Bernoulli-polynomial scaling identity for the rational polylogarithm distribution. -/
theorem ratPolylog_apply (N i : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) (a : ZMod N) :
    (Nat.factorial i : ℚ) * ratPolylog N i a =
      (N : ℚ) ^ (i - 1) * (Polynomial.bernoulli i).eval ((a.val : ℚ) / (N : ℚ)) := by
  have hfac : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [ratPolylog_pos N i hN hi a]
  field_simp [hfac]
/-- Auxiliary $c$-regularization operator $\Delta_{c, i}(f)(a) = c^i f(a) - f(c \cdot a)$. -/
def regMap (N c i : ℕ) (R : Type*) [CommRing R] : (ZMod N → R) →ₗ[R] (ZMod N → R) where
  toFun f a := (c : R) ^ i * f a - f ((c : ZMod N) * a)
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, mul_add, sub_add_sub_comm]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_left_comm]
/-- Pointwise evaluation of the $c$-regularization operator on distributions. -/
@[scoped simp] theorem regMap_apply (N c i : ℕ) (R : Type*) [CommRing R] (f : ZMod N → R)
    (a : ZMod N) : regMap N c i R f a = (c : R) ^ i * f a - f ((c : ZMod N) * a) := rfl
/-- Every $c$-regularization operator is $(\mathbb{Z}/N\mathbb{Z})^\times$-equivariant. -/
theorem isGalEquiv_regMap (N c i : ℕ) (R : Type*) [CommRing R] : IsGalEquiv (regMap N c i R) :=
  fun g f => funext fun a => by
    simp only [regMap_apply, galMap_apply]
    rw [show (g : ZMod N) * ((c : ZMod N) * a) = (c : ZMod N) * ((g : ZMod N) * a) by ring]
/-- Rational $c$-regularized Kubert-Beilinson polylogarithm distribution. -/
noncomputable def ratRegPolylog (N c i : ℕ) : ZMod N → ℚ := regMap N c i ℚ (ratPolylog N i)
/-- Divided-conductor trace map summing across the $q$ canonical lifts $\langle a \rangle + kN$. -/
def traceMap (N q : ℕ) (R : Type*) [CommRing R] : (ZMod (N * q) → R) →ₗ[R] (ZMod N → R) where
  toFun F a := ∑ k : Fin q, F (((a.val + k.val * N : ℕ) : ZMod (N * q)))
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
/-- Pointwise evaluation of the divided-conductor trace operator. -/
@[scoped simp] theorem traceMap_apply (N q : ℕ) (R : Type*) [CommRing R] (F : ZMod (N * q) → R)
    (a : ZMod N) : traceMap N q R F a =
      ∑ k : Fin q, F (((a.val + k.val * N : ℕ) : ZMod (N * q))) := rfl
private theorem val_natCast_lift (N q : ℕ) [NeZero N] (a : ZMod N) (k : Fin q) :
    (((a.val + k.val * N : ℕ) : ZMod (N * q))).val = a.val + k.val * N := by
  have hlt : a.val + k.val * N < N * q :=
    calc a.val + k.val * N < (k.val + 1) * N := by linarith [ZMod.val_lt a]
      _ ≤ q * N := Nat.mul_le_mul_right N k.isLt
      _ = N * q := Nat.mul_comm q N
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
private theorem cancel_coprime_zmod {m c : ℕ} (hc : Nat.Coprime c m) {x y : ZMod m}
    (h : (c : ZMod m) * x = (c : ZMod m) * y) : x = y := by
  let u := ZMod.unitOfCoprime c hc
  have hm := congrArg (fun z => u.inv * z) h
  rwa [show (c : ZMod m) = u.val from (ZMod.coe_unitOfCoprime c hc).symm,
    ← mul_assoc, ← mul_assoc, u.inv_val, one_mul, one_mul] at hm
private theorem traceMap_mul_natCast (N q c : ℕ) [NeZero N] [NeZero q] (hcq : Nat.Coprime c q)
    (R : Type*) [CommRing R] (F : ZMod (N * q) → R) (a : ZMod N) :
    traceMap N q R (fun b => F ((c : ZMod (N * q)) * b)) a =
      traceMap N q R F ((c : ZMod N) * a) := by
  simp only [traceMap_apply]
  let ac := (c : ZMod N) * a
  let m := (c * a.val) / N
  have hca : c * a.val = ac.val + m * N := by
    have hm : (c * a.val) % N = ac.val := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    linarith [show N * m + (c * a.val) % N = c * a.val from Nat.div_add_mod (c * a.val) N,
      Nat.mul_comm N m]
  let uq := ZMod.unitOfCoprime c hcq
  let φ : Fin q → Fin q := fun k =>
    ⟨((m : ZMod q) + (uq : ZMod q) * (k.val : ZMod q)).val, ZMod.val_lt _⟩
  refine Finset.sum_bij (fun k _ => φ k) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ _ k₂ _ hEq
    have hmul := add_left_cancel (ZMod.val_injective q (congrArg Fin.val hEq))
    rw [ZMod.coe_unitOfCoprime] at hmul
    have hk_zmod := cancel_coprime_zmod hcq hmul
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt k₁.isLt, ← Nat.mod_eq_of_lt k₂.isLt,
      ← ZMod.val_natCast, ← ZMod.val_natCast, hk_zmod])
  · intro j _
    let z : ZMod q := uq.inv * ((j.val : ZMod q) - (m : ZMod q))
    refine ⟨⟨z.val, ZMod.val_lt z⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only [φ]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, uq.val_inv, one_mul, add_sub_cancel,
      ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  · intro k _
    dsimp only [φ]
    congr 1
    have hmod_q : (m + c * k.val) % q = ((m : ZMod q) + (uq : ZMod q) * (k.val : ZMod q)).val := by
      rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, ZMod.coe_unitOfCoprime]
    have h2 := congrArg (· * N) (Nat.div_add_mod (m + c * k.val) q)
    rw [hmod_q] at h2
    have htot : c * (a.val + k.val * N) = (N * q) * ((m + c * k.val) / q) +
        (ac.val + ((m : ZMod q) + (uq : ZMod q) * (k.val : ZMod q)).val * N) := by
      linarith [show c * (a.val + k.val * N) = c * a.val + c * k.val * N by ring,
        show (q * ((m + c * k.val) / q) +
          ((m : ZMod q) + (uq : ZMod q) * (k.val : ZMod q)).val) * N =
          (N * q) * ((m + c * k.val) / q) +
          ((m : ZMod q) + (uq : ZMod q) * (k.val : ZMod q)).val * N by ring]
    rw [← Nat.cast_mul, htot, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
/-- Canonical cyclotomic Galois unit projection along conductor division. -/
def unitProj (N q : ℕ) : (ZMod (N * q))ˣ →* (ZMod N)ˣ :=
  Units.map (ZMod.castHom (dvd_mul_right N q) (ZMod N)).toMonoidHom
/-- Coercion of the projected unit to the lower conductor residue ring. -/
@[scoped simp] theorem coe_unitProj (N q : ℕ) (g : (ZMod (N * q))ˣ) :
    (unitProj N q g : ZMod N) = ZMod.castHom (dvd_mul_right N q) (ZMod N) (g : ZMod (N * q)) := rfl
/-- Galois equivariance of the divided-conductor trace operator along unit projection. -/
theorem traceMap_galMap (N q : ℕ) [NeZero N] [NeZero q] (R : Type*) [CommRing R]
    (g : (ZMod (N * q))ˣ) (F : ZMod (N * q) → R) :
    traceMap N q R (galMap (N * q) R g F) = galMap N R (unitProj N q g) (traceMap N q R F) := by
  ext a
  have hcq : Nat.Coprime (g : ZMod (N * q)).val q :=
    (ZMod.val_coe_unit_coprime g).of_dvd_right (dvd_mul_left q N)
  have htop : galMap (N * q) R g F = fun b => F (((g : ZMod (N * q)).val : ZMod (N * q)) * b) := by
    ext b
    simp only [galMap_apply, ZMod.natCast_zmod_val]
  have hbot : (((g : ZMod (N * q)).val : ℕ) : ZMod N) = (unitProj N q g : ZMod N) := by
    rw [coe_unitProj, ← map_natCast (ZMod.castHom (dvd_mul_right N q) (ZMod N)),
      ZMod.natCast_zmod_val]
  rw [htop, traceMap_mul_natCast N q _ hcq R F a, galMap_apply, hbot]
/-- Full Kubert-Raabe distribution trace compatibility for the rational polylogarithm tower. -/
theorem traceMap_ratPolylog (N q i : ℕ) [NeZero N] [NeZero q] (hi : 1 ≤ i) :
    traceMap N q ℚ (ratPolylog (N * q) i) = ratPolylog N i := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext a
  rw [traceMap_apply, Fin.sum_univ_eq_sum_range
    (fun k => ratPolylog (N * q) i (((a.val + k * N : ℕ) : ZMod (N * q)))) q]
  have hterm : ∀ k ∈ Finset.range q, ratPolylog (N * q) i (((a.val + k * N : ℕ) : ZMod (N * q))) =
      (((N * q : ℕ) : ℚ) ^ (i - 1) / (Nat.factorial i : ℚ)) *
        (Polynomial.bernoulli i).eval ((a.val : ℚ) / ((N * q : ℕ) : ℚ) + (k : ℚ) / (q : ℚ)) := by
    intro k hk
    rw [ratPolylog_pos (N * q) i (Nat.mul_pos hN1 hq1) hi,
      val_natCast_lift N q a ⟨k, Finset.mem_range.mp hk⟩]
    congr 2
    push_cast
    field_simp [hN0, hq0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hraabe := bernoulli_raabe_rat i q hq1 ((a.val : ℚ) / ((N * q : ℕ) : ℚ))
  rw [show (q : ℚ) * ((a.val : ℚ) / ((N * q : ℕ) : ℚ)) = (a.val : ℚ) / (N : ℚ) by
    push_cast
    field_simp [hN0, hq0]] at hraabe
  have hqi : (q : ℚ) ^ i = (q : ℚ) * (q : ℚ) ^ (i - 1) := by
    rcases Nat.exists_eq_add_of_le' hi with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel, pow_succ']
  rw [ratPolylog_pos N i hN1 hi]
  apply mul_left_cancel₀ hq0
  push_cast at hraabe ⊢
  rw [mul_pow]
  linear_combination ((N : ℚ) ^ (i - 1) / (Nat.factorial i : ℚ)) * hraabe -
    ((N : ℚ) ^ (i - 1) / (Nat.factorial i : ℚ)) *
      (∑ x ∈ Finset.range q,
        (Polynomial.bernoulli i).eval ((a.val : ℚ) / ((N : ℚ) * (q : ℚ)) + (x : ℚ) / (q : ℚ))) * hqi
/-- Commutation of the divided-conductor trace with $c$-regularization when $\gcd(c, q) = 1$. -/
theorem traceMap_regMap (N q c i : ℕ) [NeZero N] [NeZero q] (hcq : Nat.Coprime c q)
    (R : Type*) [CommRing R] (F : ZMod (N * q) → R) :
    traceMap N q R (regMap (N * q) c i R F) = regMap N c i R (traceMap N q R F) := by
  ext a
  have hshift := traceMap_mul_natCast N q c hcq R F a
  simp only [traceMap_apply, regMap_apply, Finset.sum_sub_distrib, Finset.mul_sum] at hshift ⊢
  rw [hshift]
/-- Divided-conductor trace invariance for the $c$-regularized rational polylogarithm tower. -/
theorem traceMap_ratRegPolylog (N q c i : ℕ) [NeZero N] [NeZero q]
    (hcq : Nat.Coprime c q) (hi : 1 ≤ i) :
    traceMap N q ℚ (ratRegPolylog (N * q) c i) = ratRegPolylog N c i := by
  dsimp only [ratRegPolylog]
  rw [traceMap_regMap N q c i hcq ℚ, traceMap_ratPolylog N q i hi]
/-! ### 4. Primitive Unit-Supported Norm and Euler-Factor Compatibility -/
/-- Cyclotomic norm linear map on primitive unit-supported distributions along unit projection. -/
def unitNormMap (N q : ℕ) [NeZero N] [NeZero q] (R : Type*) [CommRing R] :
    ((ZMod (N * q))ˣ → R) →ₗ[R] ((ZMod N)ˣ → R) where
  toFun F u := ∑ v ∈ Finset.univ.filter (fun v : (ZMod (N * q))ˣ => unitProj N q v = u), F v
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
private theorem sub_one_guard (i : ℕ) : (if 1 ≤ i then i - 1 else 0) = i - 1 := by
  split_ifs with h
  · rfl
  · omega
/-- Frobenius-twisted Euler-factor operator $1 - q^{i-1} \sigma_q^{-1}$ on primitive classes. -/
def eulerMap (N q : ℕ) (hqN : Nat.Coprime q N) (i : ℕ) (R : Type*) [CommRing R] :
    ((ZMod N)ˣ → R) →ₗ[R] ((ZMod N)ˣ → R) where
  toFun f u :=
    let uq := ZMod.unitOfCoprime q hqN
    let m := if 1 ≤ i then i - 1 else 0
    f u - (q : R) ^ m * f (⟨uq.inv, uq.val, uq.inv_val, uq.val_inv⟩ * u)
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, mul_add, sub_add_sub_comm]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_left_comm]
private theorem eulerMap_eq_inv (N q : ℕ) (hqN : Nat.Coprime q N) (i : ℕ)
    (R : Type*) [CommRing R] (f : (ZMod N)ˣ → R) (u : (ZMod N)ˣ) :
    eulerMap N q hqN i R f u = f u - (q : R) ^ (i - 1) * f ((ZMod.unitOfCoprime q hqN)⁻¹ * u) := by
  dsimp only [eulerMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_one_guard]
  rfl
/-- Evaluation of the Frobenius-Euler operator on a Frobenius-shifted unit. -/
@[scoped simp] theorem eulerMap_apply_frob (N q : ℕ) (hqN : Nat.Coprime q N) (i : ℕ)
    (hi : 1 ≤ i) (R : Type*) [CommRing R] (f : (ZMod N)ˣ → R) (u : (ZMod N)ˣ) :
    eulerMap N q hqN i R f (ZMod.unitOfCoprime q hqN * u) =
      f (ZMod.unitOfCoprime q hqN * u) - (q : R) ^ (i - 1) * f u := by
  rcases Nat.exists_eq_add_of_le' hi with ⟨_, rfl⟩
  rw [eulerMap_eq_inv, inv_mul_cancel_left]
/-- Every Frobenius-Euler operator is $(\mathbb{Z}/N\mathbb{Z})^\times$-equivariant. -/
theorem isPrimEquiv_eulerMap (N q : ℕ) (hqN : Nat.Coprime q N) (i : ℕ)
    (R : Type*) [CommRing R] : IsPrimEquiv (eulerMap N q hqN i R) := fun g f => funext fun u => by
  simp only [eulerMap_eq_inv, unitGalMap_apply, mul_left_comm g ((ZMod.unitOfCoprime q hqN)⁻¹) u]
private theorem unit_fiber_sum_filter {R : Type*} [AddCommMonoid R] (N q : ℕ) [NeZero N]
    [NeZero q] (F : ZMod (N * q) → R) (u : (ZMod N)ˣ) :
    (∑ v ∈ Finset.univ.filter (fun v : (ZMod (N * q))ˣ => unitProj N q v = u),
      F (v : ZMod (N * q))) =
    ∑ k ∈ Finset.univ.filter (fun k : Fin q => Nat.Coprime ((u : ZMod N).val + k.val * N) (N * q)),
      F (((u : ZMod N).val + k.val * N : ℕ) : ZMod (N * q)) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  symm
  refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime _ (Finset.mem_filter.mp hk).2) ?_ ?_ ?_
    (fun _ _ => by simp only [ZMod.coe_unitOfCoprime])
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩
    rw [coe_unitProj, ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  · intro k₁ _ k₂ _ hEq
    have hval := congrArg (fun w : (ZMod (N * q))ˣ => (w : ZMod (N * q)).val) hEq
    simp only [ZMod.coe_unitOfCoprime, val_natCast_lift N q (u : ZMod N)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hNpos (by omega))
  · intro v hv
    have hvu := (Finset.mem_filter.mp hv).2
    have hmod : (v : ZMod (N * q)).val % N = (u : ZMod N).val := by
      rw [← ZMod.val_natCast, ← map_natCast (ZMod.castHom (dvd_mul_right N q) (ZMod N)),
        ZMod.natCast_zmod_val, ← coe_unitProj, hvu]
    let k : Fin q := ⟨(v : ZMod (N * q)).val / N,
      Nat.div_lt_of_lt_mul (ZMod.val_lt _)⟩
    have hvk : (u : ZMod N).val + k.val * N = (v : ZMod (N * q)).val := by
      dsimp only [k]
      linarith [Nat.div_add_mod (v : ZMod (N * q)).val N,
        Nat.mul_comm N ((v : ZMod (N * q)).val / N)]
    have hvc : Nat.Coprime ((u : ZMod N).val + k.val * N) (N * q) := by
      rw [hvk]
      exact ZMod.val_coe_unit_coprime v
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvc⟩,
      Units.ext (by simp only [ZMod.coe_unitOfCoprime, hvk, ZMod.natCast_zmod_val])⟩
private theorem unit_fiber_sum_ramified {R : Type*} [AddCommMonoid R] (N q : ℕ) [NeZero N]
    [NeZero q] (hdvd : q ∣ N) (F : ZMod (N * q) → R) (u : (ZMod N)ˣ) :
    (∑ v ∈ Finset.univ.filter (fun v : (ZMod (N * q))ˣ => unitProj N q v = u),
      F (v : ZMod (N * q))) =
      ∑ k : Fin q, F (((u : ZMod N).val + k.val * N : ℕ) : ZMod (N * q)) := by
  rw [unit_fiber_sum_filter, Finset.filter_true_of_mem]
  intro k _
  have h1 : Nat.Coprime ((u : ZMod N).val + k.val * N) N :=
    (Nat.coprime_add_mul_right_left ..).mpr (ZMod.val_coe_unit_coprime u)
  exact h1.mul_right (h1.of_dvd_right hdvd)
private theorem unit_fiber_sum_unramified {R : Type*} [AddCommGroup R] (N q : ℕ) [NeZero N]
    [NeZero q] (hq : Nat.Prime q) (hqN : Nat.Coprime q N) (F : ZMod (N * q) → R) (u : (ZMod N)ˣ) :
    (∑ v ∈ Finset.univ.filter (fun v : (ZMod (N * q))ˣ => unitProj N q v = u),
      F (v : ZMod (N * q))) =
      (∑ k : Fin q, F (((u : ZMod N).val + k.val * N : ℕ) : ZMod (N * q))) -
        F ((q * (((ZMod.unitOfCoprime q hqN)⁻¹ * u : (ZMod N)ˣ) : ZMod N).val : ℕ) :
          ZMod (N * q)) := by
  set v' : ℕ := (((ZMod.unitOfCoprime q hqN)⁻¹ * u : (ZMod N)ˣ) : ZMod N).val
  have hqv_mod : (q * v') % N = (u : ZMod N).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      show (q : ZMod N) = (ZMod.unitOfCoprime q hqN : ZMod N) by simp [ZMod.coe_unitOfCoprime],
      ← Units.val_mul, mul_inv_cancel_left]
  let k0 : Fin q := ⟨(q * v') / N, Nat.div_lt_of_lt_mul
    ((Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hq.pos).trans_eq (Nat.mul_comm q N))⟩
  have hk0_eq : (u : ZMod N).val + k0.val * N = q * v' := by
    dsimp only [k0]
    linarith [Nat.div_add_mod (q * v') N, Nat.mul_comm N (q * v' / N)]
  have hfilt : Finset.univ.filter
      (fun k : Fin q => Nat.Coprime ((u : ZMod N).val + k.val * N) (N * q)) =
      Finset.univ.erase k0 := by
    ext k
    have hN_cop : Nat.Coprime ((u : ZMod N).val + k.val * N) N :=
      (Nat.coprime_add_mul_right_left ..).mpr (ZMod.val_coe_unit_coprime u)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [Nat.coprime_mul_iff_right, and_iff_right hN_cop, Nat.coprime_comm, hq.coprime_iff_not_dvd]
    refine not_congr ⟨fun hdvd => ?_, fun hEq => ?_⟩
    · have hz1 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
      have hz0 := (ZMod.natCast_eq_zero_iff _ q).mpr ⟨v', hk0_eq⟩
      simp only [Nat.cast_add, Nat.cast_mul] at hz1 hz0
      have hk_eq := congrArg ZMod.val (cancel_coprime_zmod hqN.symm
        (by linear_combination hz1 - hz0 : (N : ZMod q) * k.val = (N : ZMod q) * k0.val))
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt,
        Nat.mod_eq_of_lt k0.isLt] at hk_eq
      exact Fin.ext hk_eq
    · rw [hEq, hk0_eq]
      exact dvd_mul_right q v'
  rw [unit_fiber_sum_filter, hfilt]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin q => F (((u : ZMod N).val + k.val * N : ℕ) : ZMod (N * q))) (Finset.mem_univ k0)
  rw [hk0_eq] at hsplit
  exact eq_sub_of_add_eq' hsplit
private theorem ratPolylog_mul_prime_lift (N q i : ℕ) [NeZero N] [NeZero q] (hi : 1 ≤ i)
    (a : ZMod N) : ratPolylog (N * q) i (((q * a.val : ℕ) : ZMod (N * q))) =
      (q : ℚ) ^ (i - 1) * ratPolylog N i a := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hlt : q * a.val < N * q :=
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hq1).trans_eq (Nat.mul_comm q N)
  rw [ratPolylog_pos (N * q) i (Nat.mul_pos hN1 hq1) hi, ratPolylog_pos N i hN1 hi,
    ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
    show (((q * a.val : ℕ) : ℚ) / ((N * q : ℕ) : ℚ)) = (a.val : ℚ) / (N : ℚ) by
      push_cast
      field_simp [hN0, hq0]]
  push_cast
  rw [mul_pow]
  ring
/-- Ramified primitive norm invariance for the rational polylogarithm when $q \mid N$. -/
theorem unitNormMap_ratPolylog_of_dvd (N q i : ℕ) [NeZero N] [NeZero q] (hdvd : q ∣ N)
    (hi : 1 ≤ i) :
    unitNormMap N q ℚ (fun v : (ZMod (N * q))ˣ => ratPolylog (N * q) i (v : ZMod (N * q))) =
      fun u : (ZMod N)ˣ => ratPolylog N i (u : ZMod N) := by
  ext u
  dsimp only [unitNormMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unit_fiber_sum_ramified N q hdvd, ← traceMap_apply, traceMap_ratPolylog N q i hi]
/-- Unramified prime Euler-factor norm relation over $\mathbb{Q}$ when $\gcd(q, N) = 1$. -/
theorem unitNormMap_ratPolylog_of_prime (N q i : ℕ) [NeZero N] [NeZero q] (hq : Nat.Prime q)
    (hqN : Nat.Coprime q N) (hi : 1 ≤ i) :
    unitNormMap N q ℚ (fun v : (ZMod (N * q))ˣ => ratPolylog (N * q) i (v : ZMod (N * q))) =
      eulerMap N q hqN i ℚ (fun u : (ZMod N)ˣ => ratPolylog N i (u : ZMod N)) := by
  ext u
  rw [eulerMap_eq_inv]
  dsimp only [unitNormMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unit_fiber_sum_unramified N q hq hqN, ← traceMap_apply, traceMap_ratPolylog N q i hi,
    ratPolylog_mul_prime_lift N q i hi]
private theorem coeff_sum_finset_single {G R : Type*} [DecidableEq G] [CommRing R]
    (s : Finset G) (f : G → R) (w : G) :
    (∑ u ∈ s, MonoidAlgebra.single u (f u)).coeff w = if w ∈ s then f w else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hwa : w = a
    · subst hwa
      simp [hat]
    · simp [hwa, Ne.symm hwa]
private theorem single_sum_eq_sum_single {G H R : Type*} [CommRing R] (s : Finset G) (u : H)
    (f : G → R) :
    (∑ x ∈ s, MonoidAlgebra.single u (f x)) = MonoidAlgebra.single u (∑ x ∈ s, f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, MonoidAlgebra.single_add]
/-- Group-algebra projection along unit reduction acts on coefficients via primitive norm. -/
theorem mapDomain_unitNormMap (N q : ℕ) [NeZero N] [NeZero q] (R : Type*) [CommRing R]
    (F : (ZMod (N * q))ˣ → R) : MonoidAlgebra.mapDomainRingHom R (unitProj N q)
      (∑ v : (ZMod (N * q))ˣ, MonoidAlgebra.single v (F v)) =
      ∑ u : (ZMod N)ˣ, MonoidAlgebra.single u (unitNormMap N q R F u) := by
  rw [map_sum]
  simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rw [← Finset.sum_fiberwise_of_maps_to (g := unitProj N q) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  trans ∑ x ∈ Finset.univ.filter (fun x => unitProj N q x = u), MonoidAlgebra.single u (F x)
  · exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · exact single_sum_eq_sum_single _ u F
private theorem euler_mul_sum_single {R : Type*} [CommRing R] (N q : ℕ) [NeZero N]
    (hqN : Nat.Coprime q N) (i : ℕ) (f : (ZMod N)ˣ → R) :
    (1 - (q : R) ^ (i - 1) • MonoidAlgebra.single (ZMod.unitOfCoprime q hqN) 1) *
      (∑ u : (ZMod N)ˣ, MonoidAlgebra.single u (f u)) =
      ∑ u : (ZMod N)ˣ, MonoidAlgebra.single u (eulerMap N q hqN i R f u) := by
  let uq := ZMod.unitOfCoprime q hqN
  simp_rw [eulerMap_eq_inv]
  rw [sub_mul, one_mul]
  simp only [MonoidAlgebra.single_sub, Finset.sum_sub_distrib]
  congr 1
  rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun v _ => uq * v) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hEq => mul_left_cancel hEq)
    (fun u _ => ⟨uq⁻¹ * u, Finset.mem_univ _, mul_inv_cancel_left uq u⟩) fun v _ => ?_
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul,
    inv_mul_cancel_left]
/-! ### 5. Hurwitz Integrality and the p-Adic Polylogarithm Norm Tower -/
private noncomputable def regDiff (M c b i : ℕ) : ℚ :=
  ((M : ℚ) ^ (i - 1) / (i : ℚ)) * ((c : ℚ) ^ i * (Polynomial.bernoulli i).eval ((b : ℚ) / (M : ℚ)) -
    (Polynomial.bernoulli i).eval (((c * b % M : ℕ) : ℚ) / (M : ℚ)))
private theorem regDiff_hurwitz_rec (M c b : ℕ) (hM : 1 ≤ M) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) *
      (∑ s ∈ Finset.range c, ((s * M : ℕ) : ℚ) ^ k) * regDiff M c b (m - k + 1) =
    ∑ s ∈ Finset.range c, ((∑ t ∈ Finset.range (c * b / M), ((c * b % M + t * M : ℕ) : ℚ) ^ m) -
      (∑ t ∈ Finset.range s, ((c * b % M + t * M : ℕ) : ℚ) ^ m)) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set q := c * b / M
  set r := c * b % M
  have hdiv : r + q * M = c * b := by
    linarith [show M * q + r = c * b from Nat.div_add_mod (c * b) M, Nat.mul_comm M q]
  let D : PowerSeries ℚ := PowerSeries.mk fun n => regDiff M c b (n + 1) / (n.factorial : ℚ)
  let y : PowerSeries ℚ := rescale (M : ℚ) (exp ℚ)
  let P : PowerSeries ℚ := ∑ s ∈ Finset.range c, y ^ s
  let Q : PowerSeries ℚ := rescale (r : ℚ) (exp ℚ) *
    ∑ s ∈ Finset.range c, ((∑ t ∈ Finset.range q, y ^ t) - (∑ t ∈ Finset.range s, y ^ t))
  let B1 : PowerSeries ℚ := PowerSeries.mk fun n =>
    ((c * M : ℕ) : ℚ) ^ n * (Polynomial.bernoulli n).eval ((b : ℚ) / (M : ℚ)) / (n.factorial : ℚ)
  let B2 : PowerSeries ℚ := PowerSeries.mk fun n =>
    (M : ℚ) ^ n * (Polynomial.bernoulli n).eval ((r : ℚ) / (M : ℚ)) / (n.factorial : ℚ)
  have hXD : (M : ℚ) • (PowerSeries.X * D) = B1 - B2 := by
    ext n
    cases n with
    | zero => simp only [PowerSeries.coeff_smul, coeff_zero_X_mul, smul_zero, map_sub, B1, B2,
        coeff_mk, pow_zero, Polynomial.bernoulli_zero, Polynomial.eval_one, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one, sub_self]
    | succ n =>
      simp only [PowerSeries.coeff_smul, coeff_succ_X_mul, smul_eq_mul, map_sub, B1, B2, D,
        coeff_mk, regDiff, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hM0, hn1, hnf]
      ring
  have hy_pow : ∀ k : ℕ, y ^ k = rescale ((k * M : ℕ) : ℚ) (exp ℚ) := fun k => by
    simpa only [y, Nat.cast_mul] using rescale_pow_eq (M : ℚ) k
  have hB1 : B1 * (P * (y - 1)) =
      ((c * M : ℕ) : ℚ) • (PowerSeries.X * rescale ((c * b : ℕ) : ℚ) (exp ℚ)) := by
    dsimp only [P]
    rw [geom_sum_mul, hy_pow]
    have hb := bernoulli_gen_scaled ((c * M : ℕ) : ℚ) ((b : ℚ) / (M : ℚ))
    rwa [show ((c * M : ℕ) : ℚ) * ((b : ℚ) / (M : ℚ)) = ((c * b : ℕ) : ℚ) by
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hM0, ← Nat.cast_mul]] at hb
  have hB2 : B2 * (y - 1) = (M : ℚ) • (PowerSeries.X * rescale (r : ℚ) (exp ℚ)) := by
    have hr := bernoulli_gen_scaled (M : ℚ) ((r : ℚ) / (M : ℚ))
    rwa [mul_div_cancel₀ _ hM0] at hr
  have hQ_mul : Q * (y - 1) =
      (c : ℚ) • rescale ((c * b : ℕ) : ℚ) (exp ℚ) - rescale (r : ℚ) (exp ℚ) * P := by
    dsimp only [Q, P]
    rw [mul_assoc, Finset.sum_mul, show (∑ s ∈ Finset.range c,
        ((∑ t ∈ Finset.range q, y ^ t) - (∑ t ∈ Finset.range s, y ^ t)) * (y - 1)) =
        ∑ s ∈ Finset.range c, (y ^ q - y ^ s) from Finset.sum_congr rfl fun s _ => by
          rw [sub_mul, geom_sum_mul, geom_sum_mul]
          ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, mul_sub, mul_smul_comm,
      hy_pow q, exp_mul_exp_eq_exp_add, show (r : ℚ) + ((q * M : ℕ) : ℚ) = ((c * b : ℕ) : ℚ) by
        exact_mod_cast hdiv, Nat.cast_smul_eq_nsmul]
  have hMain : (M : ℚ) • (PowerSeries.X * (P * D)) * (y - 1) =
      (M : ℚ) • (PowerSeries.X * Q) * (y - 1) := by
    have hL : (M : ℚ) • (PowerSeries.X * (P * D)) * (y - 1) =
        B1 * (P * (y - 1)) - (B2 * (y - 1)) * P := by
      rw [show PowerSeries.X * (P * D) = (PowerSeries.X * D) * P by ring, ← smul_mul_assoc,
        mul_assoc, hXD]
      ring
    rw [hL, hB1, hB2, Nat.cast_mul, mul_comm (c : ℚ) (M : ℚ), ← smul_smul, smul_mul_assoc,
      ← smul_sub, smul_mul_assoc (M : ℚ) (PowerSeries.X * Q), mul_assoc PowerSeries.X Q, hQ_mul,
      mul_sub, mul_smul_comm, ← mul_assoc]
  have hcm := congrArg (coeff (m + 1)) (mul_right_cancel₀ (exp_sub_one_ne_zero hM0) hMain)
  simp only [PowerSeries.coeff_smul, coeff_succ_X_mul, smul_eq_mul] at hcm
  have hHur : hurwitz (P * D) m = hurwitz Q m := by simp only [hurwitz, mul_left_cancel₀ hM0 hcm]
  rw [hurwitz_mul] at hHur
  have hgeom_hur : ∀ n : ℕ, hurwitz (rescale (r : ℚ) (exp ℚ) * ∑ t ∈ Finset.range n, y ^ t) m =
      ∑ t ∈ Finset.range n, ((r + t * M : ℕ) : ℚ) ^ m := fun n => by
    rw [Finset.mul_sum, hurwitz_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [hy_pow, exp_mul_exp_eq_exp_add, hurwitz_rescale_exp, ← Nat.cast_add]
  refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans (hHur.trans ?_)
  · dsimp only [P, D, hurwitz]
    rw [map_sum, Finset.mul_sum, coeff_mk]
    have hf : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ∑ s ∈ Finset.range c, (k.factorial : ℚ) * PowerSeries.coeff k (y ^ s) =
        ∑ s ∈ Finset.range c, ((s * M : ℕ) : ℚ) ^ k from
      Finset.sum_congr rfl fun s _ => by
        rw [hy_pow]
        exact hurwitz_rescale_exp _ k]
    field_simp [hf]
  · dsimp only [Q]
    rw [Finset.mul_sum, hurwitz_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_sub, hurwitz_sub, hgeom_hur, hgeom_hur]
private theorem exists_int_pow_mul_regDiff_and_mod (M c b : ℕ) (hM : 1 ≤ M) (m : ℕ) :
    ∃ z : ℤ, (c : ℚ) ^ (m + 1) * regDiff M c b (m + 1) = (z : ℚ) ∧ (2 : ZMod M) * (z : ZMod M) =
      (c : ZMod M) ^ (m + 1) * ((c : ZMod M) ^ m * (b : ZMod M) ^ m *
        (2 * ((c * b / M : ℕ) : ZMod M) - ((c - 1 : ℕ) : ZMod M))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hrec := regDiff_hurwitz_rec M c b hM m
    rw [Finset.sum_range_succ'] at hrec
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul, Nat.sub_zero] at hrec
    choose zf hzf _ using fun (k : Fin m) => ih (m - (k.val + 1)) (by omega)
    let rhsClean : ℤ := ∑ s ∈ Finset.range c,
      ((∑ t ∈ Finset.range (c * b / M), ((c * b % M + t * M : ℕ) : ℤ) ^ m) -
        (∑ t ∈ Finset.range s, ((c * b % M + t * M : ℕ) : ℤ) ^ m))
    let tailInt : ℤ := ∑ k : Fin m, (m.choose (k.val + 1) : ℤ) *
      (∑ s ∈ Finset.range c, ((s * M : ℕ) : ℤ) ^ (k.val + 1)) * (c : ℤ) ^ k.val * zf k
    refine ⟨(c : ℤ) ^ m * rhsClean - tailInt, ?_, ?_⟩
    · have hmul := congrArg (fun x : ℚ => (c : ℚ) ^ m * x) hrec
      have htailQ : (c : ℚ) ^ m * (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℚ) *
          (∑ s ∈ Finset.range c, ((s * M : ℕ) : ℚ) ^ (k + 1)) *
          regDiff M c b (m - (k + 1) + 1)) = (tailInt : ℚ) := by
        dsimp only [tailInt]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, Int.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow]
        rw [show (c : ℚ) ^ m = (c : ℚ) ^ k.val * (c : ℚ) ^ (m - (k.val + 1) + 1) by
          rw [← pow_add]
          exact congrArg ((c : ℚ) ^ ·) (by omega), ← hzf k]
        ring
      rw [show (∑ s ∈ Finset.range c,
          ((∑ t ∈ Finset.range (c * b / M), ((c * b % M + t * M : ℕ) : ℚ) ^ m) -
            (∑ t ∈ Finset.range s, ((c * b % M + t * M : ℕ) : ℚ) ^ m))) = (rhsClean : ℚ) by
        simp only [rhsClean, Int.cast_sum, Int.cast_sub, Int.cast_pow, Int.cast_natCast]] at hmul
      push_cast
      rw [pow_succ]
      linear_combination hmul - htailQ
    · have htail_zero : (tailInt : ZMod M) = 0 := by
        simp only [tailInt, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Finset.sum_eq_zero fun s _ => by
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_pow (by omega)]]
        ring
      have hrem : ((c * b % M : ℕ) : ZMod M) = (c : ZMod M) * (b : ZMod M) := by
        simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] using
          congrArg (fun n : ℕ => (n : ZMod M)) (Nat.div_add_mod (c * b) M)
      have hsub : ∀ n : ℕ, (((∑ t ∈ Finset.range n,
          ((c * b % M + t * M : ℕ) : ℤ) ^ m) : ℤ) : ZMod M) =
          (n : ZMod M) * ((c : ZMod M) * (b : ZMod M)) ^ m := fun n => by
        rw [Int.cast_sum, Finset.sum_congr rfl fun t _ => show
          ((((c * b % M + t * M : ℕ) : ℤ) ^ m : ℤ) : ZMod M) = ((c : ZMod M) * (b : ZMod M)) ^ m by
            rw [Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
              mul_zero, add_zero, hrem], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsimp : (rhsClean : ZMod M) =
          (c : ZMod M) * ((c * b / M : ℕ) : ZMod M) * ((c : ZMod M) * (b : ZMod M)) ^ m -
            ((∑ s ∈ Finset.range c, s : ℕ) : ZMod M) * ((c : ZMod M) * (b : ZMod M)) ^ m := by
        dsimp only [rhsClean]
        rw [Int.cast_sum]
        trans ∑ s ∈ Finset.range c,
          (((c * b / M : ℕ) : ZMod M) * ((c : ZMod M) * (b : ZMod M)) ^ m -
            (s : ZMod M) * ((c : ZMod M) * (b : ZMod M)) ^ m)
        · exact Finset.sum_congr rfl fun s _ => by rw [Int.cast_sub, hsub, hsub]
        · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, Nat.cast_sum, mul_assoc]
      have htri := congrArg (fun n : ℕ => (n : ZMod M)) (Finset.sum_range_id_mul_two c)
      simp only [Nat.cast_mul, Nat.cast_ofNat] at htri
      rw [Int.cast_sub, htail_zero, sub_zero, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        hsimp, pow_succ, mul_pow]
      linear_combination -(c : ZMod M) ^ m * ((c : ZMod M) * (b : ZMod M)) ^ m * htri
private theorem ratRegPolylog_eq_regDiff (M c i : ℕ) [NeZero M] (hi : 1 ≤ i)
    (b : ZMod M) : (Nat.factorial (i - 1) : ℚ) * ratRegPolylog M c i b = regDiff M c b.val i := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : (Nat.factorial (i - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (Nat.factorial i : ℚ) = (i : ℚ) * (Nat.factorial (i - 1) : ℚ) := by
    rcases Nat.exists_eq_add_of_le' hi with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  dsimp only [ratRegPolylog, regMap, LinearMap.coe_mk, AddHom.coe_mk, regDiff]
  rw [ratPolylog_pos M i hM1 hi, ratPolylog_pos M i hM1 hi, ZMod.val_mul, ZMod.val_natCast,
    Nat.mod_mul_mod, hfac]
  field_simp [hi0, hf1]
/-- Coates-Sinnott and Huber-Kings denominator-clearing integrality for $c^i (i - 1)! c_i^{[c]}$. -/
theorem exists_int_mul_ratRegPolylog (N c i : ℕ) [NeZero N] (hi : 1 ≤ i) (a : ZMod N) :
    ∃ z : ℤ, ((c : ℚ) ^ i * (Nat.factorial (i - 1) : ℚ)) * ratRegPolylog N c i a = (z : ℚ) := by
  obtain ⟨z, hz, _⟩ :=
    exists_int_pow_mul_regDiff_and_mod N c a.val (Nat.pos_of_ne_zero (NeZero.ne N)) (i - 1)
  rw [show i - 1 + 1 = i by omega] at hz
  exact ⟨z, by rw [mul_assoc, ratRegPolylog_eq_regDiff N c i hi a, hz]⟩
/-- Invertibility in $\mathbb{Z}_\ell$ of $(i - 1)!$ across the range $2 \le i \le \ell$. -/
theorem isUnit_factorial_sub_one (l i : ℕ) [hp : Fact (Nat.Prime l)] (hi2 : 2 ≤ i) (hil : i ≤ l) :
    IsUnit (((i - 1).factorial : ℕ) : ℤ_[l]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd,
    hp.out.dvd_factorial]
  omega
private theorem norm_rat_le_one_of_mul_int (l : ℕ) [Fact (Nat.Prime l)] {u : ℕ} {x : ℚ} {z : ℤ}
    (hu : Nat.Coprime l u) (hxz : (u : ℚ) * x = (z : ℚ)) : ‖(x : ℚ_[l])‖ ≤ 1 := by
  have hunorm : ‖(u : ℚ_[l])‖ = 1 := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe, PadicInt.norm_natCast_eq_one_iff]
    exact hu
  have hcast : (u : ℚ_[l]) * (x : ℚ_[l]) = (z : ℚ_[l]) := by exact_mod_cast hxz
  calc ‖(x : ℚ_[l])‖ = ‖(u : ℚ_[l])‖ * ‖(x : ℚ_[l])‖ := by rw [hunorm, one_mul]
    _ = ‖(z : ℚ_[l])‖ := by rw [← norm_mul, hcast]
    _ ≤ 1 := PadicInt.norm_le_one (z : ℤ_[l])
/-- Every $c$-regularized polylogarithm value is $\ell$-integral across $2 \le i \le \ell$. -/
theorem norm_ratRegPolylog_le_one (l N c i : ℕ) [hp : Fact (Nat.Prime l)] [NeZero N]
    (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) (a : ZMod N) :
    ‖(ratRegPolylog N c i a : ℚ_[l])‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := exists_int_mul_ratRegPolylog N c i (by omega) a
  have hcop_fac : Nat.Coprime l (i - 1).factorial := by
    rw [hp.out.coprime_iff_not_dvd, hp.out.dvd_factorial]
    omega
  exact norm_rat_le_one_of_mul_int (z := z) l ((hc.pow_right i).mul_right hcop_fac)
    (by exact_mod_cast hz)
/-- Canonical $\ell$-adic integer lift of an $\ell$-integral rational number $r \in \mathbb{Q}$. -/
noncomputable def padicRat (l : ℕ) [Fact (Nat.Prime l)] (r : ℚ) : ℤ_[l] :=
  (r.num : ℤ_[l]) * (r.den : ℤ_[l]).inv
private theorem coe_padicRat (l : ℕ) [Fact (Nat.Prime l)] {r : ℚ} (hr : ‖(r : ℚ_[l])‖ ≤ 1) :
    ((padicRat l r : ℤ_[l]) : ℚ_[l]) = (r : ℚ_[l]) := by
  have hnorm : ‖(r.den : ℤ_[l])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den r hr)
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr r.den_nz : (r.den : ℚ_[l]) ≠ 0)
  have hinv := congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) (PadicInt.inv_mul hnorm)
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at hinv
  rw [padicRat, PadicInt.coe_mul, PadicInt.coe_intCast, mul_assoc, hinv, mul_one]
  exact_mod_cast (Rat.mul_den_eq_num r).symm
/-- Huber-Kings $\ell$-adic $c$-regularized polylogarithm class on $\mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def padicPolylog (l N c i : ℕ) [Fact (Nat.Prime l)] : ZMod N → ℤ_[l] :=
  fun a => padicRat l (ratRegPolylog N c i a)
private theorem coe_padicPolylog (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) (a : ZMod N) :
    ((padicPolylog l N c i a : ℤ_[l]) : ℚ_[l]) = (ratRegPolylog N c i a : ℚ_[l]) :=
  coe_padicRat l (norm_ratRegPolylog_le_one l N c i hc hi2 hil a)
/-- Full divided-conductor trace invariance for the $\ell$-adic polylogarithm tower. -/
theorem traceMap_padicPolylog (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] [NeZero q]
    (hc : Nat.Coprime l c) (hcq : Nat.Coprime c q) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    traceMap N q ℤ_[l] (padicPolylog l (N * q) c i) = padicPolylog l N c i := by
  funext a
  apply PadicInt.ext
  rw [traceMap_apply, PadicInt.coe_sum, coe_padicPolylog l N c i hc hi2 hil a]
  simp_rw [coe_padicPolylog l (N * q) c i hc hi2 hil]
  rw [← Rat.cast_sum, ← traceMap_apply, traceMap_ratRegPolylog N q c i hcq (by omega)]
/-- Ramified primitive norm invariance in $\mathbb{Z}_\ell$ when $q \mid N$. -/
theorem unitNormMap_padicPolylog_of_dvd (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] [NeZero q]
    (hdvd : q ∣ N) (hc : Nat.Coprime l c) (hcq : Nat.Coprime c q)
    (hi2 : 2 ≤ i) (hil : i ≤ l) : unitNormMap N q ℤ_[l]
      (fun v : (ZMod (N * q))ˣ => padicPolylog l (N * q) c i (v : ZMod (N * q))) =
      fun u : (ZMod N)ˣ => padicPolylog l N c i (u : ZMod N) := by
  funext u
  dsimp only [unitNormMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unit_fiber_sum_ramified N q hdvd, ← traceMap_apply,
    traceMap_padicPolylog l N q c i hc hcq hi2 hil]
/-- Unramified prime Euler-factor norm compatibility in $\mathbb{Z}_\ell$ when $\gcd(q, N) = 1$. -/
theorem unitNormMap_padicPolylog_of_prime (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    [NeZero q] (hq : Nat.Prime q) (hqN : Nat.Coprime q N) (hc : Nat.Coprime l c)
    (hcq : Nat.Coprime c q) (hi2 : 2 ≤ i) (hil : i ≤ l) : unitNormMap N q ℤ_[l]
      (fun v : (ZMod (N * q))ˣ => padicPolylog l (N * q) c i (v : ZMod (N * q))) =
      eulerMap N q hqN i ℤ_[l] (fun u : (ZMod N)ˣ => padicPolylog l N c i (u : ZMod N)) := by
  funext u
  apply PadicInt.ext
  rw [eulerMap_eq_inv]
  dsimp only [unitNormMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unit_fiber_sum_unramified N q hq hqN, ← traceMap_apply,
    traceMap_padicPolylog l N q c i hc hcq hi2 hil]
  push_cast
  rw [coe_padicPolylog l N c i hc hi2 hil (u : ZMod N),
    coe_padicPolylog l (N * q) c i hc hi2 hil _, coe_padicPolylog l N c i hc hi2 hil _]
  congr 1
  set u' : (ZMod N)ˣ := (ZMod.unitOfCoprime q hqN)⁻¹ * u
  have hmod_c : (c * (u' : ZMod N).val) % N = ((c : ZMod N) * (u' : ZMod N)).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h1 := congrArg (q * ·) (Nat.div_add_mod (c * (u' : ZMod N).val) N).symm
  rw [hmod_c] at h1
  have hmul_c_qv : (c : ZMod (N * q)) * (((q * (u' : ZMod N).val : ℕ) : ZMod (N * q))) =
      ((q * ((c : ZMod N) * (u' : ZMod N)).val : ℕ) : ZMod (N * q)) := by
    rw [← Nat.cast_mul, show c * (q * (u' : ZMod N).val) =
      (N * q) * (c * (u' : ZMod N).val / N) + q * ((c : ZMod N) * (u' : ZMod N)).val by linarith,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hrat : ratRegPolylog (N * q) c i (((q * (u' : ZMod N).val : ℕ) : ZMod (N * q))) =
      (q : ℚ) ^ (i - 1) * ratRegPolylog N c i (u' : ZMod N) := by
    dsimp only [ratRegPolylog, regMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hmul_c_qv, ratPolylog_mul_prime_lift N q i (by omega),
      ratPolylog_mul_prime_lift N q i (by omega)]
    ring
  exact_mod_cast hrat
/-- Stickelberger-polylogarithm element in $\mathbb{Z}_\ell[(\mathbb{Z}/N\mathbb{Z})^\times]$. -/
noncomputable def padicStickel (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    MonoidAlgebra ℤ_[l] (ZMod N)ˣ :=
  ∑ u : (ZMod N)ˣ, MonoidAlgebra.single u (padicPolylog l N c i (u : ZMod N))
/-- Ramified group-algebra norm invariance for the $\ell$-adic Stickelberger-polylogarithm class. -/
theorem mapDomain_padicStickel_of_dvd (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] [NeZero q]
    (hdvd : q ∣ N) (hc : Nat.Coprime l c) (hcq : Nat.Coprime c q)
    (hi2 : 2 ≤ i) (hil : i ≤ l) :
    MonoidAlgebra.mapDomainRingHom ℤ_[l] (unitProj N q) (padicStickel l (N * q) c i) =
      padicStickel l N c i := by
  dsimp only [padicStickel]
  rw [mapDomain_unitNormMap, unitNormMap_padicPolylog_of_dvd l N q c i hdvd hc hcq hi2 hil]
/-- Unramified prime group-algebra Euler-factor compatibility for the $\ell$-adic class. -/
theorem mapDomain_padicStickel_of_prime (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] [NeZero q]
    (hq : Nat.Prime q) (hqN : Nat.Coprime q N) (hc : Nat.Coprime l c)
    (hcq : Nat.Coprime c q) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    MonoidAlgebra.mapDomainRingHom ℤ_[l] (unitProj N q) (padicStickel l (N * q) c i) =
      (1 - (q : ℤ_[l]) ^ (i - 1) • MonoidAlgebra.single (ZMod.unitOfCoprime q hqN) 1) *
        padicStickel l N c i := by
  dsimp only [padicStickel]
  rw [mapDomain_unitNormMap, unitNormMap_padicPolylog_of_prime l N q c i hq hqN hc hcq hi2 hil,
    euler_mul_sum_single]
/-- Bundled cyclotomic polylogarithm norm-tower record at $(\ell, N, c, i)$. -/
structure PolylogTower (l N c i : ℕ) [Fact (Nat.Prime l)] where
  /-- Unregularized rational Kubert-Beilinson polylogarithm on $\mathbb{Z}/N\mathbb{Z}$. -/
  ratDist : ZMod N → ℚ
  /-- Regularized $\ell$-adic Huber-Kings polylogarithm distribution on $\mathbb{Z}/N\mathbb{Z}$. -/
  padicDist : ZMod N → ℤ_[l]
  /-- Unit-supported $\ell$-adic Stickelberger-polylogarithm element in the Galois group ring. -/
  stickelElem : MonoidAlgebra ℤ_[l] (ZMod N)ˣ
/-- Componentwise extensionality for cyclotomic polylogarithm tower records. -/
@[scoped ext] theorem polylogTower_ext {l N c i : ℕ} [Fact (Nat.Prime l)]
    {A B : PolylogTower l N c i} (h1 : A.ratDist = B.ratDist) (h2 : A.padicDist = B.padicDist)
    (h3 : A.stickelElem = B.stickelElem) : A = B :=
  match A, B, h1, h2, h3 with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Scoped additive commutative group structure on cyclotomic polylogarithm tower records. -/
noncomputable scoped instance instAddTower (l N c i : ℕ) [Fact (Nat.Prime l)] :
    AddCommGroup (PolylogTower l N c i) :=
  (Equiv.mk (fun A => (A.ratDist, A.padicDist, A.stickelElem))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)).addCommGroup
/-- Canonical constructor assembling the Huber-Kings polylogarithm tower at $(\ell, N, c, i)$. -/
noncomputable def mkTower (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    PolylogTower l N c i := ⟨ratPolylog N i, padicPolylog l N c i, padicStickel l N c i⟩
/-- Divided-conductor norm-compatibility predicate relating towers at $Nq$ and $N$. -/
def IsNormTower {l N q c i : ℕ} [Fact (Nat.Prime l)]
    (top : PolylogTower l (N * q) c i) (bot : PolylogTower l N c i) : Prop :=
  traceMap N q ℚ top.ratDist = bot.ratDist ∧ traceMap N q ℤ_[l] top.padicDist = bot.padicDist ∧
    MonoidAlgebra.mapDomainRingHom ℤ_[l] (unitProj N q) top.stickelElem = bot.stickelElem
/-- Ramified divided-conductor norm compatibility for the canonical tower whenever $q \mid N$. -/
theorem isNormTower_mkTower_of_dvd (l N q c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] [NeZero q]
    (hdvd : q ∣ N) (hc : Nat.Coprime l c) (hcq : Nat.Coprime c q) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    IsNormTower (mkTower l (N * q) c i) (mkTower l N c i) :=
  ⟨traceMap_ratPolylog N q i (by omega), traceMap_padicPolylog l N q c i hc hcq hi2 hil,
    mapDomain_padicStickel_of_dvd l N q c i hdvd hc hcq hi2 hil⟩
/-! ### 6. Soule's Twisted Circular-Unit Tower and the Huber-Kings Comparison Isomorphism -/
/-- Finite Kummer-Soule twisted circular-unit regulator layer in $\mathbb{Z}/\ell^r\mathbb{Z}$. -/
def souleLayer (l r N c i : ℕ) : ZMod N → ZMod (l ^ r) := fun a => if 1 ≤ l ∧ 1 ≤ N ∧ 1 ≤ i then
    (((l ^ r + 1) / 2 : ℕ) : ZMod (l ^ r)) * ∑ k : Fin (l ^ r),
      let b := a.val + k.val * N
      (b : ZMod (l ^ r)) ^ (i - 1) *
        (2 * ((c * b / (N * l ^ r) : ℕ) : ZMod (l ^ r)) - ((c : ZMod (l ^ r)) - 1))
  else 0
private theorem two_mul_half_zmod (l r : ℕ) (hl : Odd l) :
    (2 : ZMod (l ^ r)) * (((l ^ r + 1) / 2 : ℕ) : ZMod (l ^ r)) = 1 := by
  rcases hl.pow (n := r) with ⟨m, hm⟩
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * ((l ^ r + 1) / 2) = l ^ r + 1 by omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
private theorem toZModPow_padicRat_mul (l r u : ℕ) [Fact (Nat.Prime l)] {x : ℚ} {z : ℤ}
    (hx : ‖(x : ℚ_[l])‖ ≤ 1) (hxz : (u : ℚ) * x = (z : ℚ)) :
    (u : ZMod (l ^ r)) * PadicInt.toZModPow r (padicRat l x) = (z : ZMod (l ^ r)) := by
  have hpadic : (u : ℤ_[l]) * padicRat l x = (z : ℤ_[l]) := by
    apply PadicInt.ext
    push_cast
    rw [coe_padicRat l hx]
    exact_mod_cast hxz
  simpa only [map_mul, map_natCast, map_intCast] using
    congrArg (PadicInt.toZModPow (p := l) r) hpadic
private theorem coe_padicRat_fac_reg (l M c i : ℕ) [Fact (Nat.Prime l)] [NeZero M]
    (hc : Nat.Coprime l c) (hi : 1 ≤ i) (x : ZMod M) :
    ((padicRat l ((Nat.factorial (i - 1) : ℚ) * ratRegPolylog M c i x) : ℤ_[l]) : ℚ_[l]) =
      (((Nat.factorial (i - 1) : ℚ) * ratRegPolylog M c i x : ℚ) : ℚ_[l]) := by
  obtain ⟨z, hz⟩ := exists_int_mul_ratRegPolylog M c i hi x
  exact coe_padicRat l (norm_rat_le_one_of_mul_int (u := c ^ i) (z := z) l (hc.pow_right i)
    (by rw [Nat.cast_pow, ← mul_assoc, hz]))
/-- Modulo-$\ell^r$ comparison identity between Soule's finite layer and $(i - 1)! c_i^{[c]}$. -/
theorem souleLayer_mul_pow_eq_toZModPow (l r N c i : ℕ) [hp : Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi : 1 ≤ i) (a : ZMod N) :
    (c : ZMod (l ^ r)) ^ (i - 1) * souleLayer l r N c i a =
      PadicInt.toZModPow r (padicRat l ((Nat.factorial (i - 1) : ℚ) * ratRegPolylog N c i a)) := by
  have hl_odd : Odd l := hp.out.odd_of_ne_two (by omega)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlr_pos : 1 ≤ l ^ r := Nat.one_le_pow r l hp.out.pos
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hc
    omega
  have : NeZero (l ^ r) := ⟨by omega⟩
  have hM1 : 1 ≤ N * l ^ r := Nat.mul_pos hN1 hlr_pos
  have hclr : Nat.Coprime c (l ^ r) := hc.symm.pow_right r
  have : NeZero (N * l ^ r) := ⟨by omega⟩
  rw [souleLayer, ite_eq_left ⟨by omega, hN1, hi⟩, Finset.mul_sum, Finset.mul_sum]
  trans ∑ k : Fin (l ^ r), PadicInt.toZModPow r (padicRat l ((Nat.factorial (i - 1) : ℚ) *
      ratRegPolylog (N * l ^ r) c i (((a.val + k.val * N : ℕ) : ZMod (N * l ^ r)))))
  · refine Finset.sum_congr rfl fun k _ => ?_
    set b : ℕ := a.val + k.val * N
    set xb : ℚ :=
      (Nat.factorial (i - 1) : ℚ) * ratRegPolylog (N * l ^ r) c i ((b : ℕ) : ZMod (N * l ^ r))
    obtain ⟨z, hzQ, hzMod⟩ := exists_int_pow_mul_regDiff_and_mod (N * l ^ r) c b hM1 (i - 1)
    rw [show i - 1 + 1 = i by omega] at hzQ hzMod
    have hmul_z : ((c ^ i : ℕ) : ℚ) * xb = (z : ℚ) := by
      dsimp only [xb]
      rw [Nat.cast_pow, ratRegPolylog_eq_regDiff (N * l ^ r) c i hi,
        val_natCast_lift N (l ^ r) a k, hzQ]
    have hz_lr := toZModPow_padicRat_mul l r (c ^ i)
      (norm_rat_le_one_of_mul_int (u := c ^ i) (z := z) l (hc.pow_right i) hmul_z) hmul_z
    have hcastMod := congrArg (ZMod.castHom (dvd_mul_left (l ^ r) N) (ZMod (l ^ r))) hzMod
    simp only [map_mul, map_ofNat, map_intCast, map_pow, map_natCast, map_sub] at hcastMod
    rw [Nat.cast_sub hc1, Nat.cast_one] at hcastMod
    have hcomb : ((c ^ i : ℕ) : ZMod (l ^ r)) *
        ((2 : ZMod (l ^ r)) * PadicInt.toZModPow r (padicRat l xb)) = ((c ^ i : ℕ) : ZMod (l ^ r)) *
        ((c : ZMod (l ^ r)) ^ (i - 1) * (b : ZMod (l ^ r)) ^ (i - 1) *
          (2 * ((c * b / (N * l ^ r) : ℕ) : ZMod (l ^ r)) - ((c : ZMod (l ^ r)) - 1))) := by
      rw [mul_left_comm ((c ^ i : ℕ) : ZMod (l ^ r)) (2 : ZMod (l ^ r)), hz_lr, hcastMod,
        Nat.cast_pow]
    have hhalf := congrArg (fun w => (((l ^ r + 1) / 2 : ℕ) : ZMod (l ^ r)) * w)
      (cancel_coprime_zmod (hclr.pow_left i) hcomb)
    rw [← mul_assoc, mul_comm (((l ^ r + 1) / 2 : ℕ) : ZMod (l ^ r)) 2,
      two_mul_half_zmod l r hl_odd, one_mul] at hhalf
    linear_combination -hhalf
  · rw [← map_sum]
    congr 1
    apply PadicInt.ext
    rw [PadicInt.coe_sum, coe_padicRat_fac_reg l N c i hc hi a]
    simp_rw [coe_padicRat_fac_reg l (N * l ^ r) c i hc hi]
    rw [← Rat.cast_sum, ← Finset.mul_sum, ← traceMap_apply,
      traceMap_ratRegPolylog N (l ^ r) c i hclr hi]
/-- Projective tower compatibility of Soule's finite layers across all levels $r_1 \le r_2$. -/
theorem souleLayer_cast_compat (l r₁ r₂ N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi : 1 ≤ i) (hr : r₁ ≤ r₂) (a : ZMod N) :
    ZMod.castHom (pow_dvd_pow l hr) (ZMod (l ^ r₁)) (souleLayer l r₂ N c i a) =
      souleLayer l r₁ N c i a := by
  have h2 := congrArg (ZMod.castHom (pow_dvd_pow l hr) (ZMod (l ^ r₁)))
    (souleLayer_mul_pow_eq_toZModPow l r₂ N c i hl hc hi a)
  rw [map_mul, map_pow, map_natCast] at h2
  have hproj := congrArg
    (fun φ => φ (padicRat l ((Nat.factorial (i - 1) : ℚ) * ratRegPolylog N c i a)))
    (PadicInt.zmod_cast_comp_toZModPow (p := l) r₁ r₂ hr)
  dsimp only [RingHom.comp_apply] at hproj
  rw [hproj, ← souleLayer_mul_pow_eq_toZModPow l r₁ N c i hl hc hi a, ← Nat.cast_pow] at h2
  exact cancel_coprime_zmod ((hc.symm.pow_right r₁).pow_left (i - 1)) h2
/-- Soule's $\ell$-adic twisted circular-unit limit class on $\mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def souleLim (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] : ZMod N → ℤ_[l] :=
  fun a => if h : 3 ≤ l ∧ Nat.Coprime l c ∧ 1 ≤ i then
    PadicInt.lift (f := fun r =>
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (l ^ r))) (souleLayer l r N c i a))
      (fun r₁ r₂ hr => by
        ext
        · simp
        · simpa using souleLayer_cast_compat l r₁ r₂ N c i h.1 h.2.1 h.2.2 hr a) Polynomial.X
  else 0
/-- Reduction modulo $\ell^r$ of Soule's limit class recovers the finite Kummer-Soule layer. -/
theorem toZModPow_souleLim (l r N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi : 1 ≤ i) (a : ZMod N) :
    PadicInt.toZModPow r (souleLim l N c i a) = souleLayer l r N c i a := by
  dsimp only [souleLim]
  rw [dite_eq_left ⟨hl, hc, hi⟩]
  simpa using congrArg (fun φ : Polynomial ℤ →+* ZMod (l ^ r) => φ Polynomial.X)
    (PadicInt.lift_spec (p := l) (f := fun k =>
      Polynomial.eval₂RingHom (Int.castRingHom (ZMod (l ^ k))) (souleLayer l k N c i a))
      (fun r₁ r₂ hr => by
        ext
        · simp
        · simpa using souleLayer_cast_compat l r₁ r₂ N c i hl hc hi hr a) r)
/-- Huber-Kings versus Soule $\ell$-adic comparison identity across $2 \le i \le \ell$. -/
theorem pow_mul_souleLim_eq_factorial_padicPolylog (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) (a : ZMod N) :
    (c : ℤ_[l]) ^ (i - 1) * souleLim l N c i a =
      ((Nat.factorial (i - 1) : ℕ) : ℤ_[l]) * padicPolylog l N c i a := by
  rw [← PadicInt.ext_of_toZModPow]
  intro r
  rw [map_mul, map_pow, map_natCast, toZModPow_souleLim l r N c i hl hc (by omega) a,
    souleLayer_mul_pow_eq_toZModPow l r N c i hl hc (by omega) a]
  congr 1
  apply PadicInt.ext
  rw [coe_padicRat_fac_reg l N c i hc (by omega) a, Rat.cast_mul, Rat.cast_natCast,
    PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicPolylog l N c i hc hi2 hil a]
/-- Soule circular-unit element in $\mathbb{Z}_\ell[(\mathbb{Z}/N\mathbb{Z})^\times]$. -/
noncomputable def souleStickel (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    MonoidAlgebra ℤ_[l] (ZMod N)ˣ :=
  ∑ u : (ZMod N)ˣ, MonoidAlgebra.single u (souleLim l N c i (u : ZMod N))
/-- Huber-Kings-Soule $\mathbb{Z}_\ell$-linear comparison homomorphism into the group algebra. -/
noncomputable def hkSouleMap (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    ((ZMod N)ˣ → ℤ_[l]) →ₗ[ℤ_[l]] MonoidAlgebra ℤ_[l] (ZMod N)ˣ where
  toFun f :=
    let m := if 1 ≤ i then i - 1 else 0
    ∑ u : (ZMod N)ˣ, MonoidAlgebra.single u
      ((((Nat.factorial m : ℕ) : ℤ_[l]) * ((c : ℤ_[l]) ^ m).inv) * f u)
  map_add' _ _ := by
    simp only [Pi.add_apply, mul_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul]
    exact congrArg (MonoidAlgebra.single u) (by ring)
/-- Coefficient extraction formula for the Huber-Kings-Soule comparison homomorphism. -/
theorem hkSouleMap_coeff (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] (hi : 1 ≤ i)
    (f : (ZMod N)ˣ → ℤ_[l]) (u : (ZMod N)ˣ) : (hkSouleMap l N c i f).coeff u =
      (((Nat.factorial (i - 1) : ℕ) : ℤ_[l]) * ((c : ℤ_[l]) ^ (i - 1)).inv) * f u := by
  rcases Nat.exists_eq_add_of_le' hi with ⟨_, rfl⟩
  dsimp only [hkSouleMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_one_guard, coeff_sum_finset_single]
  simp only [Finset.mem_univ, ↓reduceIte]
/-- Galois $(\mathbb{Z}/N\mathbb{Z})^\times$-equivariance of the Huber-Kings-Soule homomorphism. -/
theorem hkSouleMap_gal_equiv (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (g : (ZMod N)ˣ) (f : (ZMod N)ˣ → ℤ_[l]) :
    MonoidAlgebra.single g 1 * hkSouleMap l N c i (unitGalMap N ℤ_[l] g f) =
      hkSouleMap l N c i f := by
  dsimp only [hkSouleMap, LinearMap.coe_mk, AddHom.coe_mk, unitGalMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun u _ => g * u) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hEq => mul_left_cancel hEq)
    (fun v _ => ⟨g⁻¹ * v, Finset.mem_univ _, mul_inv_cancel_left g v⟩) fun u _ => ?_
  rw [MonoidAlgebra.single_mul_single, one_mul]
/-- The comparison homomorphism sends the primitive polylogarithm class to Soule's class. -/
theorem hkSouleMap_padicPolylog (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    hkSouleMap l N c i (fun u : (ZMod N)ˣ => padicPolylog l N c i (u : ZMod N)) =
      souleStickel l N c i := by
  have hcnorm : ‖((c : ℤ_[l]) ^ (i - 1))‖ = 1 := by
    rw [norm_pow, PadicInt.norm_natCast_eq_one_iff.mpr hc, one_pow]
  refine MonoidAlgebra.ext (Finsupp.ext fun u => ?_)
  rw [hkSouleMap_coeff l N c i (by omega)]
  dsimp only [souleStickel]
  rw [coeff_sum_finset_single]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hrel := pow_mul_souleLim_eq_factorial_padicPolylog l N c i hl hc hi2 hil (u : ZMod N)
  calc (((Nat.factorial (i - 1) : ℕ) : ℤ_[l]) * ((c : ℤ_[l]) ^ (i - 1)).inv) *
        padicPolylog l N c i (u : ZMod N)
      = (((c : ℤ_[l]) ^ (i - 1)).inv * (c : ℤ_[l]) ^ (i - 1)) * souleLim l N c i (u : ZMod N) := by
          linear_combination ((c : ℤ_[l]) ^ (i - 1)).inv * hrel.symm
    _ = souleLim l N c i (u : ZMod N) := by rw [PadicInt.inv_mul hcnorm, one_mul]
/-- Explicit $\mathbb{Z}_\ell$-linear isomorphism with the Stickelberger-Soule group algebra. -/
noncomputable def hkSouleEquiv (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    ((ZMod N)ˣ → ℤ_[l]) ≃ₗ[ℤ_[l]] MonoidAlgebra ℤ_[l] (ZMod N)ˣ :=
  have hfac := PadicInt.isUnit_iff.mp (isUnit_factorial_sub_one l i hi2 hil)
  have hcn : ‖((c : ℤ_[l]) ^ (i - 1))‖ = 1 := by
    rw [norm_pow, PadicInt.norm_natCast_eq_one_iff.mpr hc, one_pow]
  { toLinearMap := hkSouleMap l N c i
    invFun x u := ((c : ℤ_[l]) ^ (i - 1) * (((Nat.factorial (i - 1) : ℕ) : ℤ_[l]).inv)) * x.coeff u
    left_inv f := funext fun u => by
      change _ * (hkSouleMap l N c i f).coeff u = f u
      rw [hkSouleMap_coeff l N c i (by omega)]
      linear_combination (((c : ℤ_[l]) ^ (i - 1) * ((c : ℤ_[l]) ^ (i - 1)).inv) *
        PadicInt.inv_mul hfac + PadicInt.mul_inv hcn) * f u
    right_inv x := MonoidAlgebra.ext (Finsupp.ext fun u => by
      change (hkSouleMap l N c i _).coeff u = x.coeff u
      rw [hkSouleMap_coeff l N c i (by omega)]
      linear_combination (((c : ℤ_[l]) ^ (i - 1)).inv * (c : ℤ_[l]) ^ (i - 1) *
        PadicInt.mul_inv hfac + PadicInt.inv_mul hcn) * x.coeff u) }
/-- Inverse of the Huber-Kings-Soule equivalence recovers the primitive polylogarithm function. -/
theorem padicPolylog_eq_hkSouleEquiv_symm (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    (fun u : (ZMod N)ˣ => padicPolylog l N c i (u : ZMod N)) =
      (hkSouleEquiv l N c i hc hi2 hil).symm (souleStickel l N c i) := by
  apply (hkSouleEquiv l N c i hc hi2 hil).injective
  rw [LinearEquiv.apply_symm_apply]
  exact hkSouleMap_padicPolylog l N c i hl hc hi2 hil
/-- Bundled Huber-Kings versus Soule comparison record at $(\ell, N, c, i)$. -/
structure SouleComparison (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] where
  /-- First finite Kummer-Soule circular-unit layer on $\mathbb{Z}/N\mathbb{Z}$. -/
  modLayer : ZMod N → ZMod (l ^ 1)
  /-- Projective limit $\ell$-adic Soule circular-unit class on $\mathbb{Z}/N\mathbb{Z}$. -/
  limitDist : ZMod N → ℤ_[l]
  /-- Galois-equivariant $\mathbb{Z}_\ell$-linear comparison homomorphism into the group algebra. -/
  compHom : ((ZMod N)ˣ → ℤ_[l]) →ₗ[ℤ_[l]] MonoidAlgebra ℤ_[l] (ZMod N)ˣ
/-- Componentwise extensionality for Huber-Kings-Soule comparison records. -/
@[scoped ext] theorem souleComparison_ext {l N c i : ℕ} [Fact (Nat.Prime l)] [NeZero N]
    {A B : SouleComparison l N c i} (h1 : A.modLayer = B.modLayer)
    (h2 : A.limitDist = B.limitDist) (h3 : A.compHom = B.compHom) : A = B :=
  match A, B, h1, h2, h3 with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Scoped additive commutative group structure on Huber-Kings-Soule comparison records. -/
noncomputable scoped instance instAddComp (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    AddCommGroup (SouleComparison l N c i) :=
  (Equiv.mk (fun A => (A.modLayer, A.limitDist, A.compHom))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)).addCommGroup
/-- Canonical constructor assembling the Huber-Kings versus Soule comparison record. -/
noncomputable def mkComp (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    SouleComparison l N c i := ⟨souleLayer l 1 N c i, souleLim l N c i, hkSouleMap l N c i⟩
/-- Predicate certifying bijective comparison and modulo-$\ell$ layer compatibility. -/
def IsUnitComp {l N c i : ℕ} [Fact (Nat.Prime l)] [NeZero N]
    (C : SouleComparison l N c i) : Prop :=
  Function.Bijective C.compHom ∧
    (∀ u : (ZMod N)ˣ, (C.compHom (fun v => padicPolylog l N c i (v : ZMod N))).coeff u =
      C.limitDist (u : ZMod N)) ∧
    (∀ a : ZMod N, PadicInt.toZModPow 1 (C.limitDist a) = C.modLayer a)
/-- Canonical comparison record satisfies invertible unit comparison for $2 \le i \le \ell$. -/
theorem isUnitComp_mkComp (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l) :
    IsUnitComp (mkComp l N c i) := by
  dsimp only [IsUnitComp, mkComp]
  refine ⟨(hkSouleEquiv l N c i hc hi2 hil).bijective, ?_,
    fun a => toZModPow_souleLim l 1 N c i hl hc (by omega) a⟩
  intro u
  rw [hkSouleMap_padicPolylog l N c i hl hc hi2 hil]
  dsimp only [souleStickel]
  rw [coeff_sum_finset_single]
  simp only [Finset.mem_univ, ↓reduceIte]
/-! ### 7. Sharpness and Boundary Counterexamples -/
/-- Supercritical twist obstruction at $i = \ell + 1$: $(i - 1)!$ is non-unit and non-surjective. -/
theorem supercritical_twist_obstruction (l N c i : ℕ) [hp : Fact (Nat.Prime l)] [NeZero N]
    (hi2 : 2 ≤ i) (hcrit : i = l + 1) :
    ¬ IsUnit (((i - 1).factorial : ℕ) : ℤ_[l]) ∧ ¬ Function.Surjective (hkSouleMap l N c i) := by
  have hnot_unit : ¬ IsUnit (((i - 1).factorial : ℕ) : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd,
      not_not, hp.out.dvd_factorial]
    omega
  refine ⟨hnot_unit, fun hsurj => ?_⟩
  obtain ⟨f, hf⟩ := hsurj (MonoidAlgebra.single (1 : (ZMod N)ˣ) 1)
  have h1 := congrArg (fun x : MonoidAlgebra ℤ_[l] (ZMod N)ˣ => x.coeff 1) hf
  rw [hkSouleMap_coeff l N c i (by omega), MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h1
  exact hnot_unit (isUnit_iff_exists_inv.mpr
    ⟨((c : ℤ_[l]) ^ (i - 1)).inv * f 1, by linear_combination h1⟩)
/-- Split-prime Euler-factor non-invertibility when $q \equiv 1 \pmod{\ell}$ and $i \ge 2$. -/
theorem euler_factor_not_isUnit_of_modeq_one (l q i : ℕ) [Fact (Nat.Prime l)]
    (hmod : q ≡ 1 [MOD l]) (hi2 : 2 ≤ i) : ¬ IsUnit (1 - (q : ℤ_[l]) ^ (i - 1)) := by
  rcases Nat.exists_eq_add_of_le' hi2 with ⟨m, rfl⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd, show 1 - (q : ℤ_[l]) ^ (m + 1) =
    ((1 - (q : ℤ) ^ (m + 1) : ℤ) : ℤ_[l]) by simp only [Int.cast_sub, Int.cast_one, Int.cast_pow,
      Int.cast_natCast], ← pow_one (l : ℤ_[l]), PadicInt.pow_p_dvd_int_iff, pow_one]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
    (Int.natCast_modEq_iff.mpr (by simpa only [one_pow] using hmod.pow (m + 1)))
  exact ⟨k, by
    push_cast at hk
    linarith⟩
/-- Converse Euler-factor invertibility when $\ell \nmid (q^{i-1} - 1)$ in $\mathbb{Z}$. -/
theorem euler_factor_isUnit_of_not_dvd (l q i : ℕ) [Fact (Nat.Prime l)] (hi2 : 2 ≤ i)
    (hndvd : ¬ ((l : ℤ) ∣ (q : ℤ) ^ (i - 1) - 1)) : IsUnit (1 - (q : ℤ_[l]) ^ (i - 1)) := by
  rcases Nat.exists_eq_add_of_le' hi2 with ⟨m, rfl⟩
  by_contra hnu
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd, show 1 - (q : ℤ_[l]) ^ (m + 2 - 1) =
    ((1 - (q : ℤ) ^ (m + 2 - 1) : ℤ) : ℤ_[l]) by simp only [Int.cast_sub, Int.cast_one,
      Int.cast_pow, Int.cast_natCast], ← pow_one (l : ℤ_[l]), PadicInt.pow_p_dvd_int_iff,
      pow_one] at hnu
  exact hndvd (by simpa only [neg_sub] using dvd_neg.mpr hnu)
private theorem eval_bernoulli_two (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Polynomial.eval_add, Polynomial.eval_monomial]
  rw [bernoulli_zero, bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]
  norm_num
  ring
private theorem eval_bernoulli_three (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Polynomial.eval_add, Polynomial.eval_monomial]
  rw [bernoulli_zero, bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_three]
  norm_num
  ring
/-- Omitting the Euler factor breaks primitive norm invariance at $(N = 4, q = 3, i = 2)$. -/
theorem uncorrected_primitive_norm_ne_four_three :
    unitNormMap 4 3 ℚ (fun v : (ZMod (4 * 3))ˣ => ratPolylog (4 * 3) 2 (v : ZMod (4 * 3))) ≠
      fun u : (ZMod 4)ˣ => ratPolylog 4 2 (u : ZMod 4) := by
  intro hEq
  have hval := congrFun hEq 1
  rw [unitNormMap_ratPolylog_of_prime 4 3 2 (by decide) (by decide) (by decide),
    eulerMap_eq_inv] at hval
  have hinv3 : (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4))⁻¹ * (1 : (ZMod 4)ˣ) =
      ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4) := by
    rw [mul_one]
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, ZMod.coe_unitOfCoprime, Units.val_one]
    decide
  rw [hinv3] at hval
  have hrat3 : ratPolylog 4 2
      ((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4) : (ZMod 4)ˣ) : ZMod 4) = -1 / 24 := by
    rw [ratPolylog_pos 4 2 (by decide) (by decide), show
      ((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4) : (ZMod 4)ˣ) : ZMod 4).val = 3 by decide,
      show Nat.factorial 2 = 2 from rfl, eval_bernoulli_two]
    norm_num
  rw [hrat3] at hval
  linarith
/-! ### 8. Concrete Ground Producers and Field-Complete Verification -/
/-- First closed ground producer for polylogarithm towers at $(\ell=3, N=4, c=5, i=2)$. -/
noncomputable def towerThreeFour : PolylogTower 3 4 5 2 := mkTower 3 4 5 2
/-- Second closed ground producer for polylogarithm towers at $(\ell=5, N=3, c=2, i=3)$. -/
noncomputable def towerFiveThree : PolylogTower 5 3 2 3 := mkTower 5 3 2 3
/-- First closed ground producer for Huber-Kings-Soule comparisons at $(\ell=3, N=4, c=5, i=2)$. -/
noncomputable def compThreeFour : SouleComparison 3 4 5 2 := mkComp 3 4 5 2
/-- Second closed ground producer for Huber-Kings-Soule comparisons at $(\ell=5, N=3, c=2, i=3)$. -/
noncomputable def compFiveThree : SouleComparison 5 3 2 3 := mkComp 5 3 2 3
/-- Positive ground witness certifying Galois equivariance predicates at conductors $4$ and $3$. -/
theorem ground_gal_and_prim_equiv :
    IsGalEquiv (regMap 4 5 2 ℤ_[3]) ∧ IsGalEquiv (regMap 3 2 3 ℤ_[5]) ∧
      IsPrimEquiv (eulerMap 4 3 (by decide) 2 ℤ_[3]) ∧
      IsPrimEquiv (eulerMap 3 2 (by decide) 3 ℤ_[5]) :=
  ⟨isGalEquiv_regMap 4 5 2 ℤ_[3], isGalEquiv_regMap 3 2 3 ℤ_[5],
    isPrimEquiv_eulerMap 4 3 (by decide) 2 ℤ_[3], isPrimEquiv_eulerMap 3 2 (by decide) 3 ℤ_[5]⟩
/-- Positive ground witness certifying norm compatibility and invertible unit comparison. -/
theorem ground_norm_tower_and_unit_comp : IsNormTower (mkTower 3 (4 * 2) 5 2) towerThreeFour ∧
      IsNormTower (mkTower 5 (3 * 3) 2 3) towerFiveThree ∧
      IsUnitComp compThreeFour ∧ IsUnitComp compFiveThree :=
  ⟨isNormTower_mkTower_of_dvd 3 4 2 5 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    isNormTower_mkTower_of_dvd 5 3 3 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    isUnitComp_mkComp 3 4 5 2 (by decide) (by decide) (by decide) (by decide),
    isUnitComp_mkComp 5 3 2 3 (by decide) (by decide) (by decide) (by decide)⟩
private theorem mkTower_coeff_one (l N c i : ℕ) [Fact (Nat.Prime l)] [NeZero N] :
    (mkTower l N c i).stickelElem.coeff 1 = padicPolylog l N c i 1 := by
  dsimp only [mkTower, padicStickel]
  rw [coeff_sum_finset_single]
  simp only [Finset.mem_univ, ↓reduceIte, Units.val_one]
private theorem mkComp_fields_of_pow (l N c i k : ℕ) [Fact (Nat.Prime l)] [NeZero N]
    (hl : 3 ≤ l) (hc : Nat.Coprime l c) (hi2 : 2 ≤ i) (hil : i ≤ l)
    (m : ZMod (l ^ 1)) (v : ℤ_[l]) (hpow : (k : ℤ_[l]) * souleLim l N c i 1 = v)
    (hk : Nat.Coprime k (l ^ 1)) (hm : PadicInt.toZModPow 1 v = (k : ZMod (l ^ 1)) * m) :
    (mkComp l N c i).modLayer 1 = m ∧ (k : ℤ_[l]) * (mkComp l N c i).limitDist 1 = v ∧
      (k : ℤ_[l]) *
        ((mkComp l N c i).compHom (fun u => padicPolylog l N c i (u : ZMod N))).coeff 1 = v := by
  have hunit := isUnitComp_mkComp l N c i hl hc hi2 hil
  refine ⟨?_, hpow, by rwa [hunit.2.1 1]⟩
  rw [← hunit.2.2 1]
  dsimp only [mkComp]
  have hmod := congrArg (PadicInt.toZModPow (p := l) 1) hpow
  rw [map_mul, map_natCast, hm] at hmod
  exact cancel_coprime_zmod hk hmod
/-- Ground numerical evaluation exercising all three fields of the first tower producer. -/
theorem towerThreeFour_fields :
    towerThreeFour.ratDist 1 = -1 / 24 ∧ towerThreeFour.padicDist 1 = -1 ∧
      towerThreeFour.stickelElem.coeff 1 = -1 := by
  have hrat1 : ratPolylog 4 2 1 = -1 / 24 := by
    norm_num [ratPolylog, show (1 : ZMod 4).val = 1 by decide, Nat.factorial, eval_bernoulli_two]
  have hreg1 : ratRegPolylog 4 5 2 1 = -1 := by
    dsimp only [ratRegPolylog, regMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show ((5 : ℕ) : ZMod 4) * 1 = 1 by decide, hrat1]
    norm_num
  have hpad1 : padicPolylog 3 4 5 2 1 = -1 := by
    apply PadicInt.ext
    rw [coe_padicPolylog 3 4 5 2 (by decide) (by decide) (by decide) 1, hreg1]
    simp only [Rat.cast_neg, Rat.cast_one, PadicInt.coe_neg, PadicInt.coe_one]
  exact ⟨hrat1, hpad1, (mkTower_coeff_one 3 4 5 2).trans hpad1⟩
/-- Ground numerical evaluation exercising all three fields of the second tower producer. -/
theorem towerFiveThree_fields :
    towerFiveThree.ratDist 1 = 1 / 18 ∧ (2 : ℤ_[5]) * towerFiveThree.padicDist 1 = 1 ∧
      (2 : ℤ_[5]) * towerFiveThree.stickelElem.coeff 1 = 1 := by
  have hrat1 : ratPolylog 3 3 1 = 1 / 18 := by
    norm_num [ratPolylog, show (1 : ZMod 3).val = 1 by decide, Nat.factorial, eval_bernoulli_three]
  have hrat2 : ratPolylog 3 3 2 = -1 / 18 := by
    norm_num [ratPolylog, show (2 : ZMod 3).val = 2 by decide, Nat.factorial, eval_bernoulli_three]
  have hreg1 : ratRegPolylog 3 2 3 1 = 1 / 2 := by
    dsimp only [ratRegPolylog, regMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show ((2 : ℕ) : ZMod 3) * 1 = 2 by decide, hrat1, hrat2]
    norm_num
  have hpad1 : (2 : ℤ_[5]) * padicPolylog 5 3 2 3 1 = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, coe_padicPolylog 5 3 2 3 (by decide) (by decide) (by decide) 1, hreg1,
      PadicInt.coe_one]
    change ((2 : ℚ) : ℚ_[5]) * (((1 / 2 : ℚ) : ℚ_[5])) = 1
    rw [← Rat.cast_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, Rat.cast_one]
  refine ⟨hrat1, hpad1, ?_⟩
  rw [show towerFiveThree = mkTower 5 3 2 3 from rfl, mkTower_coeff_one, hpad1]
/-- Ground numerical evaluation exercising all three fields of the first comparison producer. -/
theorem compThreeFour_fields :
    compThreeFour.modLayer 1 = 1 ∧ (5 : ℤ_[3]) * compThreeFour.limitDist 1 = -1 ∧
      (5 : ℤ_[3]) * (compThreeFour.compHom (fun u => padicPolylog 3 4 5 2 (u : ZMod 4))).coeff 1 =
        -1 := by
  have hpow := pow_mul_souleLim_eq_factorial_padicPolylog 3 4 5 2
    (by decide) (by decide) (by decide) (by decide) 1
  rw [show ((5 : ℕ) : ℤ_[3]) ^ (2 - 1) = ((5 : ℕ) : ℤ_[3]) by norm_num,
    show ((Nat.factorial (2 - 1) : ℕ) : ℤ_[3]) = 1 from rfl, one_mul,
    show padicPolylog 3 4 5 2 1 = -1 from towerThreeFour_fields.2.1] at hpow
  simpa only [compThreeFour, Nat.cast_ofNat] using mkComp_fields_of_pow 3 4 5 2 5
    (by decide) (by decide) (by decide) (by decide) 1 (-1) hpow (by decide) (by
      rw [map_neg, map_one]
      decide)
/-- Ground numerical evaluation exercising all three fields of the second comparison producer. -/
theorem compFiveThree_fields :
    compFiveThree.modLayer 1 = 4 ∧ (4 : ℤ_[5]) * compFiveThree.limitDist 1 = 1 ∧
      (4 : ℤ_[5]) * (compFiveThree.compHom (fun u => padicPolylog 5 3 2 3 (u : ZMod 3))).coeff 1 =
        1 := by
  have hpow := pow_mul_souleLim_eq_factorial_padicPolylog 5 3 2 3
    (by decide) (by decide) (by decide) (by decide) 1
  rw [show ((2 : ℕ) : ℤ_[5]) ^ (3 - 1) = ((4 : ℕ) : ℤ_[5]) by norm_num,
    show ((Nat.factorial (3 - 1) : ℕ) : ℤ_[5]) = 2 from rfl,
    show (2 : ℤ_[5]) * padicPolylog 5 3 2 3 1 = 1 from towerFiveThree_fields.2.1] at hpow
  simpa only [compFiveThree, Nat.cast_ofNat] using mkComp_fields_of_pow 5 3 2 3 4
    (by decide) (by decide) (by decide) (by decide) 4 1 hpow (by decide) (by
      rw [map_one]
      decide)
/-- Ground boundary counterexamples at $(\ell=3, i=4)$, $(\ell=3, q=7)$, and $(\ell=5, q=2)$. -/
theorem ground_boundary_sharpness :
    ¬ IsUnit ((Nat.factorial 3 : ℕ) : ℤ_[3]) ∧ ¬ Function.Surjective (hkSouleMap 3 4 5 4) ∧
      ¬ IsUnit (1 - (7 : ℤ_[3]) ^ 1) ∧ IsUnit (1 - (2 : ℤ_[5]) ^ 2) :=
  ⟨(supercritical_twist_obstruction 3 4 5 4 (by decide) rfl).1,
    (supercritical_twist_obstruction 3 4 5 4 (by decide) rfl).2,
    euler_factor_not_isUnit_of_modeq_one 3 7 2 (by decide) (by decide),
    euler_factor_isUnit_of_not_dvd 5 2 3 (by decide) (by decide)⟩

end NumberTheory.EtaleCohomology.PolylogNormTower
