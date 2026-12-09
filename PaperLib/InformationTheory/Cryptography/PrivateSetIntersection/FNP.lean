module

public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Polynomial.BigOperators

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Resample

/-!
# FNP '04 private set intersection from oblivious polynomial evaluation over Paillier

Freedman, Nissim and Pinkas (EUROCRYPT 2004) compute the intersection of a client set `X` and a
server set `Y` with additively homomorphic encryption. The client encrypts the coefficients of the
root polynomial `P_X(T) = ∏_{x ∈ X} (T - x)`. For each `y ∈ Y` the server evaluates `P_X(y)`
homomorphically, and returns `Enc(r · P_X(y) + y)` for a fresh uniform `r`, in random order. The
client decrypts and keeps the plaintexts that lie in `X`.

We instantiate the scheme with Paillier encryption at a fixed modulus `N` with
`gcd(N, φ(N)) = 1` (`CslibFrontier.Crypto.Computational.Paillier.Finite`), padding `P_X` to
`nX + 1` coefficients for `|X| ≤ nX`. Over the composite ring `ZMod N` a nonzero `P_X(y)` may be a
zero divisor, and then `r · P_X(y) + y` is not uniform; the protocol's guarantees for `y ∉ X` hold
under the domain guard `fnpUnitGuard X y` (`P_X(y)` is a unit), which holds whenever all elements
are below the smallest prime factor of `N` (`fnpUnitGuard_of_lt_min_prime`).

## Main definitions

* `fnpRootPoly`, `fnpUnitGuard`: the root polynomial and the composite-modulus domain guard.
* `sampleFin`, `paillierEncryptVec`: independent sampling and coordinatewise encryption.
* `fnpClientMsg`, `fnpHomEval`, `fnpServerRespOne`, `fnpServerResp`, `fnpClientOutput`, `fnpRun`:
  the protocol.
* `fnpSim`: the ideal simulator of the client's view from `X ∩ Y` and `|Y|`.
* `fnpSlotAdversary`, `fnpHybridAdversary`: the chosen-plaintext reductions of the coefficient
  hybrid; `fnpClientAdvantage`: the client-privacy advantage of a malicious server.
* `fnpWordEncrypt`: word-level Paillier coefficient encryption.

## Main results

* `paillierDecrypt_fnpHomEval`: homomorphic evaluation decrypts to `P_X(y)`.
* `fnp_zero_false_negatives`: every run outputs a superset of `X ∩ Y`.
* `fnp_false_positive_prob_eq`, `fnp_correctness_error_le`, `fnp_correctness_error_le_real`: an
  element `y ∉ X` is a false positive with probability exactly `|X| / N`, and the output differs
  from `X ∩ Y` with probability at most `|X| · |Y \ X| / N`.
* `fnp_zero_divisor_leakage_example`, `fnp_zero_divisor_leakage_protocol`: at `N = 15`,
  `X = {1}`, `y = 4` the response always decrypts to `1 (mod 3)`, so the guard is necessary.
* `fnp_server_privacy_exact`: the client's view is exactly the simulator's output.
* `fnp_client_privacy_hybrid_eq`, `fnp_client_privacy_hybrid_le`, `fnp_client_privacy_le_dcr`:
  client privacy is exactly `nX + 1` times the CPA advantage of one Paillier reduction.
* `fnp_word_client_privacy_of_dcr`: under DCR, the coefficient encryption is left-or-right
  IND-CPA secure for `nX + 1` adaptive queries against uniform strict PPT adversaries.
* `fnp_witness_35`: a non-vacuity witness at `N = 35`, `X = {1, 2}`, `Y = {2, 3}`.

## References

* M. J. Freedman, K. Nissim, B. Pinkas, *Efficient Private Matching and Set Intersection*,
  EUROCRYPT 2004, LNCS 3027, pp. 1–19, doi:10.1007/978-3-540-24676-3_1.
* P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
  EUROCRYPT 1999, LNCS 1592, pp. 223–238, doi:10.1007/3-540-48910-X_16.
* J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., 2020, Chapter 15.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

variable {N : ℕ}

/-! ### The root polynomial -/

/-- The FNP root polynomial `P_X(T) = ∏_{x ∈ X} (T - x)` of a client set `X`. -/
@[expose] noncomputable def fnpRootPoly (X : Finset (ZMod N)) : Polynomial (ZMod N) :=
  ∏ x ∈ X, (Polynomial.X - Polynomial.C x)

/-- `P_X(y) = ∏_{x ∈ X} (y - x)`. -/
theorem fnpRootPoly_eval (X : Finset (ZMod N)) (y : ZMod N) :
    (fnpRootPoly X).eval y = ∏ x ∈ X, (y - x) := by
  simp [fnpRootPoly, Polynomial.eval_prod]

/-- Every client element is a root of `P_X`. -/
theorem fnpRootPoly_eval_eq_zero_of_mem {X : Finset (ZMod N)} {y : ZMod N} (hy : y ∈ X) :
    (fnpRootPoly X).eval y = 0 := by
  rw [fnpRootPoly_eval]
  exact Finset.prod_eq_zero hy (sub_self y)

/-- `P_X` has degree at most `|X|`. -/
theorem natDegree_fnpRootPoly_le (X : Finset (ZMod N)) : (fnpRootPoly X).natDegree ≤ X.card := by
  calc (fnpRootPoly X).natDegree
        ≤ ∑ x ∈ X, (Polynomial.X - Polynomial.C x : Polynomial (ZMod N)).natDegree :=
          Polynomial.natDegree_prod_le X fun x => Polynomial.X - Polynomial.C x
    _ ≤ ∑ _x ∈ X, (1 : ℕ) :=
          Finset.sum_le_sum fun x _ => Polynomial.natDegree_X_sub_C_le (R := ZMod N) x
    _ = X.card := by simp

/-- The padded coefficient vector of `P_X` evaluates `P_X`. -/
theorem sum_coeff_fnpRootPoly {X : Finset (ZMod N)} {nX : ℕ} (hX : X.card ≤ nX) (y : ZMod N) :
    ∑ i : Fin (nX + 1), (fnpRootPoly X).coeff i * y ^ (i : ℕ) = (fnpRootPoly X).eval y := by
  rw [Polynomial.eval_eq_sum_range' (n := nX + 1)
      (by have := natDegree_fnpRootPoly_le X; omega),
    Fin.sum_univ_eq_sum_range (fun i => (fnpRootPoly X).coeff i * y ^ i)]

/-- The composite-modulus domain guard: `P_X(y)` is a unit of `ZMod N`. -/
@[expose] def fnpUnitGuard (X : Finset (ZMod N)) (y : ZMod N) : Prop :=
  IsUnit ((fnpRootPoly X).eval y)

private theorem isUnit_natCast_of_lt_min {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) (h0 : 0 < d) (hd : d < min p q) : IsUnit (d : ZMod N) := by
  have cop : ∀ {r : ℕ}, r.Prime → d < r → d.Coprime r := fun hr hdr =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).2 fun hdvd => by
      have := Nat.le_of_dvd h0 hdvd; omega)
  subst hN
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.mul_right (cop hp (lt_of_lt_of_le hd (min_le_left _ _)))
    (cop hq (lt_of_lt_of_le hd (min_le_right _ _)))

private theorem isUnit_sub_of_lt_min [NeZero N] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) {a b : ZMod N} (ha : a.val < min p q) (hb : b.val < min p q)
    (hab : a ≠ b) : IsUnit (a - b) := by
  have hval : a.val ≠ b.val := fun h => hab (ZMod.val_injective N h)
  rcases le_or_gt b.val a.val with h | h
  · have : a - b = ((a.val - b.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [this]
    exact isUnit_natCast_of_lt_min hp hq hN (by omega) (by omega)
  · have : a - b = -((b.val - a.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sub]
    rw [this]
    exact (isUnit_natCast_of_lt_min hp hq hN (by omega) (by omega)).neg

/-- **The domain guard holds for small elements.** For `N = p * q` with `p, q` prime, if every
element of `insert y X` has least representative below `min p q` and `y ∉ X`, then `P_X(y)` is a
unit of `ZMod N`. -/
theorem fnpUnitGuard_of_lt_min_prime [NeZero N] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) {X : Finset (ZMod N)} {y : ZMod N}
    (hlt : ∀ z ∈ insert y X, z.val < min p q) (hy : y ∉ X) : fnpUnitGuard X y := by
  rw [fnpUnitGuard, fnpRootPoly_eval]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun x hx => ?_
  exact isUnit_sub_of_lt_min hp hq hN (hlt y (Finset.mem_insert_self _ _))
    (hlt x (Finset.mem_insert_of_mem hx)) fun h => hy (h ▸ hx)

/-! ### Independent sampling of finite families -/

/-- Run the programs `f 0, …, f (n - 1)` independently and collect their outputs. -/
@[expose] noncomputable def sampleFin {α : Type} : (n : ℕ) → (Fin n → ProbComp α) →
    ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
      let a ← f 0
      let rest ← sampleFin n fun i => f i.succ
      return Fin.cons a rest

/-- `sampleFin` samples the independent product of the coordinate laws. -/
theorem eval_sampleFin {α : Type} [Finite α] (n : ℕ) (f : Fin n → ProbComp α) :
    ProbComp.eval (sampleFin n f) = PMF.pi fun i => ProbComp.eval (f i) := by
  induction n with
  | zero =>
    ext x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    simp [sampleFin]
  | succ n ih =>
    rw [PMF.pi_fin_succ_dep]
    simp only [sampleFin, ProbComp.eval_bind, ProbComp.eval_pure, ih]
    rfl

theorem mem_support_sampleFin {α : Type} [Finite α] {n : ℕ} {f : Fin n → ProbComp α}
    {x : Fin n → α} :
    x ∈ (ProbComp.eval (sampleFin n f)).support ↔ ∀ i, x i ∈ (ProbComp.eval (f i)).support := by
  rw [eval_sampleFin, PMF.mem_support_pi_iff]

variable [NeZero N]

/-! ### Paillier ciphertext algebra on supports -/

private theorem one_mem_support_paillierEncrypt :
    (1 : (ZMod (N ^ 2))ˣ) ∈ (ProbComp.eval (paillierEncrypt N 0)).support :=
  mem_support_paillierEncrypt.2 ⟨1, by rw [ofAdd_zero, map_one, map_one, one_mul]⟩

private theorem mul_mem_support_paillierEncrypt {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (h₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (h₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    c₁ * c₂ ∈ (ProbComp.eval (paillierEncrypt N (m₁ + m₂))).support := by
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.1 h₁
  obtain ⟨r₂, rfl⟩ := mem_support_paillierEncrypt.1 h₂
  refine mem_support_paillierEncrypt.2 ⟨r₁ * r₂, ?_⟩
  rw [ofAdd_add, map_mul (Paillier.oneAddPowHom N), map_mul (Paillier.powSelfHom N),
    mul_mul_mul_comm]

private theorem pow_mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (h : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (k : ℕ) :
    c ^ k ∈ (ProbComp.eval (paillierEncrypt N ((k : ZMod N) * m))).support := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.1 h
  refine mem_support_paillierEncrypt.2 ⟨r ^ k, ?_⟩
  rw [mul_pow, ← map_pow (Paillier.oneAddPowHom N), ← map_pow (Paillier.powSelfHom N),
    ← ofAdd_nsmul, nsmul_eq_mul]

private theorem prod_mem_support_paillierEncrypt {ι : Type} (s : Finset ι)
    {c : ι → (ZMod (N ^ 2))ˣ} {m : ι → ZMod N}
    (h : ∀ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) :
    ∏ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (∑ i ∈ s, m i))).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_support_paillierEncrypt
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_support_paillierEncrypt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Decrypting any encryption of `m` gives `m`, as a distribution. -/
private theorem map_paillierDecrypt_paillierEncrypt (hcop : N.Coprime N.totient) (m : ZMod N) :
    (ProbComp.eval (paillierEncrypt N m)).map (paillierDecrypt N N.totient) = PMF.pure m := by
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, paillierDecrypt_oneAddPowHom_mul hcop, toAdd_ofAdd, PMF.bind_const]

/-! ### The FNP '04 protocol at a fixed modulus -/

/-- Encrypt a vector of plaintexts coordinatewise with independent Paillier randomness. -/
@[expose] noncomputable def paillierEncryptVec {n : ℕ} (a : Fin n → ZMod N) :
    ProbComp (Fin n → (ZMod (N ^ 2))ˣ) :=
  sampleFin n fun i => paillierEncrypt N (a i)

/-- **Client message**: Paillier encryptions of the `nX + 1` coefficients of `P_X`. -/
@[expose] noncomputable def fnpClientMsg (nX : ℕ) (X : Finset (ZMod N)) :
    ProbComp (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) :=
  paillierEncryptVec fun i => (fnpRootPoly X).coeff i

/-- **Homomorphic evaluation**: `Enc(P(y)) = ∏ᵢ Enc(aᵢ) ^ (yⁱ)`. -/
@[expose] def fnpHomEval {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) (y : ZMod N) : (ZMod (N ^ 2))ˣ :=
  ∏ i : Fin n, c i ^ (y ^ (i : ℕ)).val

/-- **Server response to one element `y`**: `Enc(r · P(y) + y)` for a uniform `r ∈ ZMod N`. -/
@[expose] noncomputable def fnpServerRespOne {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) (y : ZMod N) :
    ProbComp (ZMod (N ^ 2))ˣ := do
  let r ← ProbComp.uniform (ZMod N)
  let encY ← paillierEncrypt N y
  return fnpHomEval c y ^ r.val * encY

/-- **Server response**: one response per server element, in uniformly random order. -/
@[expose] noncomputable def fnpServerResp {n nY : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ)
    (ys : Fin nY → ZMod N) : ProbComp (Fin nY → (ZMod (N ^ 2))ˣ) := do
  let resp ← sampleFin nY fun j => fnpServerRespOne c (ys j)
  let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
  return resp ∘ π

/-- **Client output**: the decrypted responses that lie in `X`. -/
@[expose] noncomputable def fnpClientOutput {nY : ℕ} (X : Finset (ZMod N))
    (resp : Fin nY → (ZMod (N ^ 2))ˣ) : Finset (ZMod N) :=
  (Finset.univ.image fun j => paillierDecrypt N N.totient (resp j)).filter (· ∈ X)

/-- A full honest run of the FNP '04 protocol on client set `X` and server elements `ys`. -/
@[expose] noncomputable def fnpRun (nX : ℕ) {nY : ℕ} (X : Finset (ZMod N))
    (ys : Fin nY → ZMod N) : ProbComp (Finset (ZMod N)) := do
  let c ← fnpClientMsg nX X
  let resp ← fnpServerResp c ys
  return fnpClientOutput X resp

/-- An honest client message encrypts each coefficient of `P_X`. -/
theorem mem_support_fnpClientMsg {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} :
    c ∈ (ProbComp.eval (fnpClientMsg nX X)).support ↔
      ∀ i : Fin (nX + 1),
        c i ∈ (ProbComp.eval (paillierEncrypt N ((fnpRootPoly X).coeff i))).support :=
  mem_support_sampleFin

/-- The homomorphic evaluation of an honest client message is an encryption of `P_X(y)`. -/
theorem mem_support_fnpHomEval {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    fnpHomEval c y ∈ (ProbComp.eval (paillierEncrypt N ((fnpRootPoly X).eval y))).support := by
  rw [← sum_coeff_fnpRootPoly hX]
  have h := prod_mem_support_paillierEncrypt (Finset.univ : Finset (Fin (nX + 1)))
    (c := fun i : Fin (nX + 1) => c i ^ (y ^ (i : ℕ)).val)
    (m := fun i : Fin (nX + 1) => (((y ^ (i : ℕ)).val : ℕ) : ZMod N) * (fnpRootPoly X).coeff i)
    fun i _ => pow_mem_support_paillierEncrypt (mem_support_fnpClientMsg.1 hc i) _
  simpa only [fnpHomEval, ZMod.natCast_zmod_val, mul_comm] using h

/-- **Homomorphic polynomial evaluation decrypts to `P_X(y)`.** -/
theorem paillierDecrypt_fnpHomEval (hcop : N.Coprime N.totient) {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    paillierDecrypt N N.totient (fnpHomEval c y) = (fnpRootPoly X).eval y :=
  paillierDecrypt_of_mem_support hcop (mem_support_fnpHomEval hc hX y)

/-- The server response to `y` is a fresh encryption of `r · P_X(y) + y` for uniform `r`. -/
theorem eval_fnpServerRespOne {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    ProbComp.eval (fnpServerRespOne c y) = (PMF.uniformOfFintype (ZMod N)).bind fun r =>
      ProbComp.eval (paillierEncrypt N (r * (fnpRootPoly X).eval y + y)) := by
  simp only [fnpServerRespOne, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  congr 1 with r : 1
  have h := pow_mem_support_paillierEncrypt (mem_support_fnpHomEval hc hX y) r.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← eval_mul_paillierEncrypt h y]
  exact PMF.bind_pure_comp _ _

/-- **Zero false negatives, one element**: for `y ∈ X` the response decrypts to `y` with
probability `1`. -/
theorem map_paillierDecrypt_fnpServerRespOne_of_mem (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hy : y ∈ X) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) = PMF.pure y := by
  rw [eval_fnpServerRespOne hc hX, fnpRootPoly_eval_eq_zero_of_mem hy]
  simp only [mul_zero, zero_add, PMF.bind_const, map_paillierDecrypt_paillierEncrypt hcop]

/-- Under the domain guard, `r ↦ r · P_X(y) + y` permutes `ZMod N`. -/
private theorem uniform_bind_affine {β : Type} {u : ZMod N} (hu : IsUnit u) (y : ZMod N)
    (f : ZMod N → PMF β) :
    ((PMF.uniformOfFintype (ZMod N)).bind fun r => f (r * u + y)) =
      (PMF.uniformOfFintype (ZMod N)).bind f := by
  have hbij : Function.Bijective fun r : ZMod N => r * u + y :=
    Finite.injective_iff_bijective.1 fun a b hab =>
      hu.mul_left_injective (add_right_cancel hab)
  exact PMF.uniformOfFintype_bind_bijective hbij fun _ => rfl

/-- Under the domain guard, the response to `y` is an encryption of a uniform plaintext. -/
theorem eval_fnpServerRespOne_of_isUnit {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) {y : ZMod N} (hu : fnpUnitGuard X y) :
    ProbComp.eval (fnpServerRespOne c y) = (PMF.uniformOfFintype (ZMod N)).bind fun u =>
      ProbComp.eval (paillierEncrypt N u) := by
  rw [eval_fnpServerRespOne hc hX]
  exact uniform_bind_affine hu y fun u => ProbComp.eval (paillierEncrypt N u)

/-- Under the domain guard, the response to `y` decrypts to a uniform element of `ZMod N`. -/
theorem map_paillierDecrypt_fnpServerRespOne_of_isUnit (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hu : fnpUnitGuard X y) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) =
      PMF.uniformOfFintype (ZMod N) := by
  rw [eval_fnpServerRespOne_of_isUnit hc hX hu, PMF.map_bind]
  simp only [map_paillierDecrypt_paillierEncrypt hcop]
  exact PMF.bind_pure _

/-- **Exact false-positive probability**: for `y` satisfying the domain guard, the response to
`y` decrypts into `X` with probability exactly `|X| / N`. -/
theorem fnp_false_positive_prob_eq (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hu : fnpUnitGuard X y) :
    ((ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient)).toOuterMeasure
      (X : Set (ZMod N)) = (X.card : ℝ≥0∞) / N := by
  classical
  rw [map_paillierDecrypt_fnpServerRespOne_of_isUnit hcop hc hX hu,
    PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
  congr 2
  simp

/-! ### Correctness of the full protocol -/

omit [NeZero N] in
/-- Permuting the responses does not change the client output. -/
theorem fnpClientOutput_comp_perm {nY : ℕ} (X : Finset (ZMod N))
    (resp : Fin nY → (ZMod (N ^ 2))ˣ) (π : Equiv.Perm (Fin nY)) :
    fnpClientOutput X (resp ∘ π) = fnpClientOutput X resp := by
  ext v
  simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨j, hj⟩, hv⟩
    exact ⟨⟨π j, hj⟩, hv⟩
  · rintro ⟨⟨j, hj⟩, hv⟩
    exact ⟨⟨π.symm j, by simpa using hj⟩, hv⟩

/-- The output law of an honest run: the random order of the responses is irrelevant. -/
theorem eval_fnpRun (nX : ℕ) {nY : ℕ} (X : Finset (ZMod N)) (ys : Fin nY → ZMod N) :
    ProbComp.eval (fnpRun nX X ys) = (ProbComp.eval (fnpClientMsg nX X)).bind fun c =>
      (PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j))).map (fnpClientOutput X) := by
  simp only [fnpRun, fnpServerResp, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    eval_sampleFin, PMF.bind_bind, PMF.pure_bind, fnpClientOutput_comp_perm, PMF.bind_const]
  rfl

/-- The response to a client element always decrypts to that element. -/
private theorem paillierDecrypt_eq_of_mem_support_of_mem (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hy : y ∈ X) {ct : (ZMod (N ^ 2))ˣ}
    (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c y)).support) :
    paillierDecrypt N N.totient ct = y := by
  have h : paillierDecrypt N N.totient ct ∈
      ((ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨ct, hct, rfl⟩
  rwa [map_paillierDecrypt_fnpServerRespOne_of_mem hcop hc hX hy, PMF.support_pure] at h

/-- **Zero false negatives**: every honest run outputs a superset of `X ∩ Y`. -/
theorem fnp_zero_false_negatives (hcop : N.Coprime N.totient) {nX nY : ℕ}
    {X : Finset (ZMod N)} (hX : X.card ≤ nX) (ys : Fin nY → ZMod N) {out : Finset (ZMod N)}
    (hout : out ∈ (ProbComp.eval (fnpRun nX X ys)).support) :
    X ∩ Finset.univ.image ys ⊆ out := by
  rw [eval_fnpRun, PMF.mem_support_bind_iff] at hout
  obtain ⟨c, hc, hout⟩ := hout
  obtain ⟨resp, hresp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hout
  rw [PMF.mem_support_pi_iff] at hresp
  intro v hv
  obtain ⟨hvX, hv⟩ := Finset.mem_inter.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨j, paillierDecrypt_eq_of_mem_support_of_mem hcop hc hX hvX (hresp j)⟩, hvX⟩

/-- **Correctness error** (union bound over the server elements outside `X`): when every such
element satisfies the domain guard, an honest run outputs exactly `X ∩ Y` except with probability
at most `|X| · #{j | yⱼ ∉ X} / N`. -/
theorem fnp_correctness_error_le (hcop : N.Coprime N.totient) {nX nY : ℕ}
    {X : Finset (ZMod N)} (hX : X.card ≤ nX) (ys : Fin nY → ZMod N)
    (hguard : ∀ j, ys j ∉ X → fnpUnitGuard X (ys j)) :
    (ProbComp.eval (fnpRun nX X ys)).toOuterMeasure {out | out ≠ X ∩ Finset.univ.image ys} ≤
      (X.card * (Finset.univ.filter fun j => ys j ∉ X).card : ℝ≥0∞) / N := by
  set S := Finset.univ.filter fun j => ys j ∉ X with hS
  set ε : ℝ≥0∞ := (X.card * S.card : ℝ≥0∞) / N with hε
  have key : ∀ c ∈ (ProbComp.eval (fnpClientMsg nX X)).support,
      ((PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j))).map
        (fnpClientOutput X)).toOuterMeasure {out | out ≠ X ∩ Finset.univ.image ys} ≤ ε := by
    intro c hc
    set μ := PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j)) with hμ
    rw [PMF.toOuterMeasure_map_apply]
    calc μ.toOuterMeasure (fnpClientOutput X ⁻¹' {out | out ≠ X ∩ Finset.univ.image ys})
        ≤ μ.toOuterMeasure (⋃ j ∈ S, {resp | paillierDecrypt N N.totient (resp j) ∈ X}) := by
          refine PMF.toOuterMeasure_mono _ ?_
          rintro resp ⟨hne, hsupp⟩
          rw [hμ, PMF.mem_support_pi_iff] at hsupp
          have hdec : ∀ j, ys j ∈ X → paillierDecrypt N N.totient (resp j) = ys j := fun j hj =>
            paillierDecrypt_eq_of_mem_support_of_mem hcop hc hX hj (hsupp j)
          by_contra hcon
          apply hne
          ext v
          simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_inter]
          constructor
          · rintro ⟨⟨j, rfl⟩, hvX⟩
            by_cases hj : ys j ∈ X
            · exact ⟨hvX, j, (hdec j hj).symm⟩
            · exact absurd (Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩,
                hvX⟩) hcon
          · rintro ⟨hvX, j, rfl⟩
            exact ⟨⟨j, hdec j hvX⟩, hvX⟩
      _ ≤ ∑ j ∈ S, μ.toOuterMeasure {resp | paillierDecrypt N N.totient (resp j) ∈ X} :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ S, (X.card : ℝ≥0∞) / N := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : ys j ∉ X := (Finset.mem_filter.1 hj).2
          rw [← fnp_false_positive_prob_eq hcop hc hX (hguard j hj'),
            PMF.toOuterMeasure_map_apply, ← PMF.pi_map_eval
              (fun j => ProbComp.eval (fnpServerRespOne c (ys j))) j,
            PMF.toOuterMeasure_map_apply]
          rfl
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm]
  rw [eval_fnpRun, PMF.toOuterMeasure_bind_apply]
  calc ∑' c, (ProbComp.eval (fnpClientMsg nX X)) c *
        ((PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j))).map
          (fnpClientOutput X)).toOuterMeasure {out | out ≠ X ∩ Finset.univ.image ys}
      ≤ ∑' c, (ProbComp.eval (fnpClientMsg nX X)) c * ε := tsum_le_tsum fun c => by
        by_cases hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support
        · exact mul_le_mul_right (key c hc) _
        · rw [PMF.apply_eq_zero_iff _ _ |>.2 hc, zero_mul, zero_mul]
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [NeZero N] in
/-- For injective server inputs, the count of server elements outside `X` is `|Y \ X|`. -/
theorem card_filter_not_mem_eq_card_sdiff {nY : ℕ} {ys : Fin nY → ZMod N}
    (hys : Function.Injective ys) (X : Finset (ZMod N)) :
    (Finset.univ.filter fun j => ys j ∉ X).card = (Finset.univ.image ys \ X).card := by
  rw [Finset.sdiff_eq_filter, Finset.filter_image, Finset.card_image_of_injective _ hys]

/-- **Correctness error, real form**: for a server set `Y` of distinct elements, the output differs
from `X ∩ Y` with probability at most `|X| · |Y \ X| / N`. -/
theorem fnp_correctness_error_le_real (hcop : N.Coprime N.totient) {nX nY : ℕ}
    {X : Finset (ZMod N)} (hX : X.card ≤ nX) {ys : Fin nY → ZMod N}
    (hys : Function.Injective ys) (hguard : ∀ j, ys j ∉ X → fnpUnitGuard X (ys j)) :
    ((ProbComp.eval (fnpRun nX X ys)).toOuterMeasure
        {out | out ≠ X ∩ Finset.univ.image ys}).toReal ≤
      (X.card * (Finset.univ.image ys \ X).card : ℝ) / N := by
  have h := fnp_correctness_error_le hcop hX ys hguard
  rw [card_filter_not_mem_eq_card_sdiff hys] at h
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hfin : (X.card * (Finset.univ.image ys \ X).card : ℝ≥0∞) / N ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top _)) hN
  refine (ENNReal.toReal_mono hfin h).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_mul]
  simp

/-! ### Why the domain guard is necessary -/

/-- **Zero-divisor leakage** at `N = 15 = 3 · 5`, `X = {1}`, `y = 4`: `4 ∉ X`, but `P_X(4) = 3` is
a zero divisor, so `r · P_X(4) + 4 ≡ 1 (mod 3)` for **every** `r`. The decrypted response
therefore leaks `y mod 3`, and is not uniform. -/
theorem fnp_zero_divisor_leakage_example :
    (4 : ZMod 15) ∉ ({1} : Finset (ZMod 15)) ∧ ¬ fnpUnitGuard ({1} : Finset (ZMod 15)) 4 ∧
      ∀ r : ZMod 15, (r * (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 + 4).val % 3 = 1 := by
  have hP : (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 = 3 := by
    rw [fnpRootPoly_eval, Finset.prod_singleton]
    decide
  refine ⟨by decide, ?_, ?_⟩
  · rw [fnpUnitGuard, hP]
    intro h
    have h' : IsUnit ((3 : ℕ) : ZMod 15) := by exact_mod_cast h
    have := (ZMod.isUnit_iff_coprime 3 15).1 h'
    norm_num at this
  · rw [hP]
    decide

private theorem coprime_totient_15 : Nat.Coprime 15 (Nat.totient 15) := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_three, Nat.totient_prime Nat.prime_five]
  decide

/-- **Zero-divisor leakage in the protocol**: at `N = 15`, `X = {1}`, every response to `y = 4`
decrypts to a plaintext congruent to `1` modulo `3`. -/
theorem fnp_zero_divisor_leakage_protocol {c : Fin 2 → (ZMod (15 ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg 1 ({1} : Finset (ZMod 15)))).support)
    {ct : (ZMod (15 ^ 2))ˣ} (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c 4)).support) :
    (paillierDecrypt 15 (Nat.totient 15) ct).val % 3 = 1 := by
  rw [eval_fnpServerRespOne hc (by decide) 4, PMF.mem_support_bind_iff] at hct
  obtain ⟨r, -, hct⟩ := hct
  rw [paillierDecrypt_of_mem_support coprime_totient_15 hct]
  exact fnp_zero_divisor_leakage_example.2.2 r

/-! ### Exact server privacy -/

/-- One simulated slot: an encryption of `v` for the label `some v`, and an encryption of a
uniform plaintext for the label `none`. -/
@[expose] noncomputable def fnpSimSlot : Option (ZMod N) → ProbComp (ZMod (N ^ 2))ˣ
  | some v => paillierEncrypt N v
  | none => do
      let u ← ProbComp.uniform (ZMod N)
      paillierEncrypt N u

/-- **Ideal simulator** for the client's view, from the intersection `I = X ∩ Y` and the server set
size `nY` alone: encryptions of the elements of `I` and of uniform plaintexts in the remaining
`nY - |I|` slots, in uniformly random order. -/
@[expose] noncomputable def fnpSim (I : Finset (ZMod N)) (nY : ℕ) :
    ProbComp (Fin nY → (ZMod (N ^ 2))ˣ) := do
  let resp ← sampleFin nY fun i => fnpSimSlot I.toList[(i : ℕ)]?
  let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
  return resp ∘ π

omit [NeZero N] in
/-- Relabelling the slots of independently sampled, uniformly permuted responses does not change
their law. -/
private theorem eval_sampleFin_perm {nY : ℕ} (f g : Fin nY → ProbComp (ZMod (N ^ 2))ˣ)
    (σ : Equiv.Perm (Fin nY)) (hfg : ∀ i, ProbComp.eval (g i) = ProbComp.eval (f (σ i))) :
    ProbComp.eval (do
        let resp ← sampleFin nY g
        let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
        return resp ∘ π) =
      ProbComp.eval (do
        let resp ← sampleFin nY f
        let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
        return resp ∘ π) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, eval_sampleFin]
  have hpi : (PMF.pi fun i => ProbComp.eval (g i)) =
      (PMF.pi fun i => ProbComp.eval (f i)).map fun b k => b (σ k) := by
    rw [funext hfg]
    exact (PMF.pi_map_piCongrLeft_symm (fun i => ProbComp.eval (f i)) σ).symm
  rw [hpi, PMF.bind_map]
  congr 1 with resp : 1
  exact PMF.uniformOfFintype_bind_bijective (Equiv.mulLeft σ).bijective fun _ => rfl

/-- Two label vectors with equal fibre sizes differ by a permutation. -/
private theorem exists_perm_of_ofFn_perm {α : Type} {n : ℕ} {f g : Fin n → α}
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  classical
  have hcard : ∀ a, Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := fun a => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := h.count_eq a
    rw [List.count_ofFn, List.count_ofFn] at this
    convert this
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcard a),
    Equiv.ofFiberEquiv_map _⟩

omit [NeZero N] in
/-- The real labels (`some y` for `y ∈ X`, `none` otherwise) are a rearrangement of the simulator
labels. -/
private theorem exists_perm_labels {nY : ℕ} (X : Finset (ZMod N)) {ys : Fin nY → ZMod N}
    (hys : Function.Injective ys) :
    ∃ σ : Equiv.Perm (Fin nY), ∀ i,
      (if ys (σ i) ∈ X then some (ys (σ i)) else none) =
        (X ∩ Finset.univ.image ys).toList[(i : ℕ)]? := by
  classical
  set L := (X ∩ Finset.univ.image ys).toList with hL
  set l := List.ofFn ys with hl
  have hLle : L.length ≤ nY := by
    rw [hL, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image_le.trans (by simp))
  have hfilt : (l.filter fun y => decide (y ∈ X)).Perm L := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_ofFn.2 hys).filter _)
      (Finset.nodup_toList _)).2 fun a => ?_
    simp [List.mem_ofFn, and_comm]
  have hsplit := List.filter_append_perm (fun y => decide (y ∈ X)) l
  have hlen : (l.filter fun y => decide (y ∈ X)).length +
      (l.filter fun y => !decide (y ∈ X)).length = nY := by
    rw [← List.length_append, hsplit.length_eq, hl, List.length_ofFn]
  have hlabel : List.ofFn (fun j => if ys j ∈ X then some (ys j) else none) =
      l.map fun y => if y ∈ X then some y else none := by
    rw [hl, List.map_ofFn]
    rfl
  have hreal : (List.ofFn fun j => if ys j ∈ X then some (ys j) else none).Perm
      (L.map some ++ List.replicate (nY - L.length) none) := by
    rw [hlabel]
    refine (hsplit.map _).symm.trans ?_
    rw [List.map_append]
    refine List.Perm.append ?_ ?_
    · rw [List.map_congr_left (g := some) fun y hy => by
        simp only [List.mem_filter, decide_eq_true_eq] at hy; simp [hy.2]]
      exact hfilt.map _
    · rw [List.map_congr_left (g := fun _ => none) fun y hy => by
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
        simp [hy.2], List.map_const']
      have hlen' : (l.filter fun x => !decide (x ∈ X)).length = nY - L.length := by
        have := hfilt.length_eq
        omega
      exact hlen' ▸ List.Perm.refl _
  have hsim : List.ofFn (fun i : Fin nY => L[(i : ℕ)]?) =
      L.map some ++ List.replicate (nY - L.length) none := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    by_cases hi : i < L.length
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [hi]
  exact exists_perm_of_ofFn_perm (f := fun i : Fin nY => L[(i : ℕ)]?)
    (g := fun j => if ys j ∈ X then some (ys j) else none) (by rw [hsim]; exact hreal.symm)

/-- **Exact server privacy** (ideal simulation): when every server element outside `X` satisfies
the domain guard and the server elements are distinct, the client's view of the server response
is **exactly** the simulator's output from `X ∩ Y` and `nY` alone. -/
theorem fnp_server_privacy_exact {nX nY : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) {ys : Fin nY → ZMod N} (hys : Function.Injective ys)
    (hguard : ∀ j, ys j ∉ X → fnpUnitGuard X (ys j)) :
    ProbComp.eval (fnpServerResp c ys) = ProbComp.eval (fnpSim (X ∩ Finset.univ.image ys) nY) := by
  obtain ⟨σ, hσ⟩ := exists_perm_labels X hys
  have hslot : ∀ j, ProbComp.eval (fnpServerRespOne c (ys j)) =
      ProbComp.eval (fnpSimSlot (if ys j ∈ X then some (ys j) else none)) := fun j => by
    by_cases hj : ys j ∈ X
    · simp only [hj, ↓reduceIte]
      rw [eval_fnpServerRespOne hc hX, fnpRootPoly_eval_eq_zero_of_mem hj]
      simp only [mul_zero, zero_add, PMF.bind_const, fnpSimSlot]
    · simp only [hj, ↓reduceIte]
      rw [eval_fnpServerRespOne_of_isUnit hc hX (hguard j hj)]
      simp only [fnpSimSlot, ProbComp.eval_bind, ProbComp.eval_uniform]
  unfold fnpServerResp fnpSim
  refine (eval_sampleFin_perm (fun j => fnpServerRespOne c (ys j)) _ σ fun i => ?_).symm
  rw [hslot, hσ]

/-! ### Client privacy: the coefficient hybrid -/

/-- The `k`-th hybrid plaintext vector: `a₁` below index `k` and `a₀` from index `k` on. -/
@[expose] def fnpHybridVec {n : ℕ} (a₀ a₁ : Fin n → ZMod N) (k : ℕ) : Fin n → ZMod N :=
  fun i => if (i : ℕ) < k then a₁ i else a₀ i

/-- The `k`-th hybrid game of a distinguisher `D` on encrypted vectors. -/
@[expose] noncomputable def fnpHybridGame {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (k : ℕ) : PMF Bool :=
  ProbComp.eval (paillierEncryptVec (fnpHybridVec a₀ a₁ k) >>= D)

/-- The chosen-plaintext reduction that embeds its challenge in slot `k` of the `k`-th hybrid. -/
@[expose] noncomputable def fnpSlotAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (k : Fin n) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool Unit where
  choose _ := pure (⟨a₀ k, a₁ k⟩, ())
  guess _ ct := do
    let rest ← paillierEncryptVec (fnpHybridVec a₀ a₁ k)
    D (Function.update rest k ct)

/-- The single hybrid reduction: draw a uniform slot `k` and run `fnpSlotAdversary` at `k`. -/
@[expose] noncomputable def fnpHybridAdversary {n : ℕ} [NeZero n] (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool (Fin n) where
  choose _ := do
    let k ← ProbComp.uniform (Fin n)
    return (⟨a₀ k, a₁ k⟩, k)
  guess k ct := (fnpSlotAdversary a₀ a₁ D k).guess () ct

/-- Hybrid `0` encrypts `a₀`. -/
theorem fnpHybridGame_zero {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpHybridGame a₀ a₁ D 0 = ProbComp.eval (paillierEncryptVec a₀ >>= D) := by
  have h : fnpHybridVec a₀ a₁ 0 = a₀ := funext fun i => by simp [fnpHybridVec]
  rw [fnpHybridGame, h]

/-- Hybrid `n` encrypts `a₁`. -/
theorem fnpHybridGame_last {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpHybridGame a₀ a₁ D n = ProbComp.eval (paillierEncryptVec a₁ >>= D) := by
  have h : fnpHybridVec a₀ a₁ n = a₁ := funext fun i => by simp [fnpHybridVec, i.isLt]
  rw [fnpHybridGame, h]

/-- The reduction at slot `k` plays hybrid `k` for challenge bit `false` and hybrid `k + 1` for
challenge bit `true`. -/
theorem eval_paillierCPAExperiment_fnpSlotAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (k : Fin n) (b : Bool) :
    ProbComp.eval (paillierCPAExperiment N (fnpSlotAdversary a₀ a₁ D k) b) =
      fnpHybridGame a₀ a₁ D (k + if b then 1 else 0) := by
  simp only [paillierCPAExperiment, eval_lrExperiment, fnpSlotAdversary, ProbComp.eval_pure,
    PMF.pure_bind, ite_true, ProbComp.eval_bind, paillierEncryptVec, eval_sampleFin,
    fnpHybridGame]
  refine (PMF.bind_pi_function_update
    (fun i => ProbComp.eval (paillierEncrypt N (fnpHybridVec a₀ a₁ k i))) k _
    fun v => ProbComp.eval (D v)).trans ?_
  congr 2
  funext i
  by_cases hi : i = k
  · subst hi
    cases b <;> simp [fnpHybridVec]
  · rw [Function.update_of_ne hi]
    have hi' : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    simp only [fnpHybridVec]
    cases b
    · simp
    · simp only [↓reduceIte]
      simp only [show ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) by omega]

/-- **Hybrid bound, sum form**: the advantage of `D` in distinguishing encryptions of two vectors
is at most the sum of the chosen-plaintext advantages of the `n` slot reductions. -/
theorem advantage_paillierEncryptVec_le_sum {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (paillierEncryptVec a₀ >>= D))
        (ProbComp.eval (paillierEncryptVec a₁ >>= D)) ≤
      ∑ k : Fin n, paillierCPAAdvantage N (fnpSlotAdversary a₀ a₁ D k) := by
  rw [← fnpHybridGame_zero a₀ a₁ D, ← fnpHybridGame_last a₀ a₁ D]
  refine (Game.advantage_hybrid_le_sum _ n).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => Game.advantage (fnpHybridGame a₀ a₁ D k)
    (fnpHybridGame a₀ a₁ D (k + 1)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [paillierCPAAdvantage, Experiment.advantage,
    eval_paillierCPAExperiment_fnpSlotAdversary]
  simp

/-- **Hybrid bound, exact form**: the advantage of `D` is exactly `n` times the chosen-plaintext
advantage of the single reduction `fnpHybridAdversary`. -/
theorem advantage_paillierEncryptVec_eq {n : ℕ} [NeZero n] (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (paillierEncryptVec a₀ >>= D))
        (ProbComp.eval (paillierEncryptVec a₁ >>= D)) =
      n * paillierCPAAdvantage N (fnpHybridAdversary a₀ a₁ D) := by
  rw [← fnpHybridGame_zero a₀ a₁ D, ← fnpHybridGame_last a₀ a₁ D,
    Game.advantage_hybrid_average _ n n le_rfl]
  congr 1
  have hexp : ∀ b, ProbComp.eval (paillierCPAExperiment N (fnpHybridAdversary a₀ a₁ D) b) =
      (PMF.uniformOfFintype (Fin n)).bind fun k =>
        ProbComp.eval (paillierCPAExperiment N (fnpSlotAdversary a₀ a₁ D k) b) := fun b => by
    simp only [paillierCPAExperiment, eval_lrExperiment, fnpHybridAdversary, fnpSlotAdversary,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
  simp only [paillierCPAAdvantage, Experiment.advantage, hexp,
    eval_paillierCPAExperiment_fnpSlotAdversary, Fin.is_lt, ↓reduceIte]
  simp

/-- The client-privacy advantage of a distinguisher `D` (a malicious server) against the client
messages for two sets `X₀` and `X₁`. -/
@[expose] noncomputable def fnpClientAdvantage (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (fnpClientMsg nX X₀ >>= D))
    (ProbComp.eval (fnpClientMsg nX X₁ >>= D))

/-- **Client privacy, `(nX + 1)`-hop hybrid** (exact): distinguishing the client messages of two
sets is exactly `nX + 1` times the chosen-plaintext advantage of one Paillier reduction. The
padding to `nX + 1` coefficients hides `|X|` as long as `|X| ≤ nX`. -/
theorem fnp_client_privacy_hybrid_eq (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpClientAdvantage nX X₀ X₁ D = (nX + 1) * paillierCPAAdvantage N
      (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
        (fun i => (fnpRootPoly X₁).coeff i) D) := by
  rw [fnpClientAdvantage, fnpClientMsg, fnpClientMsg, advantage_paillierEncryptVec_eq]
  push_cast
  rfl

/-- **Client privacy, hybrid bound**: `Adv ≤ (nX + 1) · Adv_CPA(B_hyb)`. -/
theorem fnp_client_privacy_hybrid_le (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpClientAdvantage nX X₀ X₁ D ≤ (nX + 1) * paillierCPAAdvantage N
      (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
        (fun i => (fnpRootPoly X₁).coeff i) D) :=
  (fnp_client_privacy_hybrid_eq nX X₀ X₁ D).le

/-- **Client privacy from DCR at a fixed modulus**: the client-privacy advantage is at most
`(nX + 1)` times the sum of the DCR advantages of the two Paillier reductions. -/
theorem fnp_client_privacy_le_dcr (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpClientAdvantage nX X₀ X₁ D ≤ (nX + 1) *
      (dcrAdvantage N (paillierToDCR N (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
          (fun i => (fnpRootPoly X₁).coeff i) D) false) +
        dcrAdvantage N (paillierToDCR N (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
          (fun i => (fnpRootPoly X₁).coeff i) D) true)) :=
  (fnp_client_privacy_hybrid_le nX X₀ X₁ D).trans
    (mul_le_mul_right (paillierCPAAdvantage_le_dcrAdvantage _) _)

/-! ### Asymptotic client privacy under DCR -/

section Word

open Turing.MultiTapeTM BalancedModulus Encryption Paillier

/-- Word-level Paillier encryption of a coefficient, with the ciphertext cut to `c (n + 1) ^ d`
bits. On honestly generated keys the cut never bites (see `fnp_word_client_privacy_of_dcr`); it
only makes the ciphertext length polynomial on arbitrary public keys. -/
@[expose] noncomputable def fnpWordEncrypt (c d n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) :=
  (fun ct => ct.take (c * (n + 1) ^ d)) <$> Paillier.encrypt n pk m

/-- `fnpWordEncrypt` is uniform strict PPT. -/
theorem isPPTOn_fnpWordEncrypt (c d : ℕ) :
    IsPPTOn (encKeyedInput encNat) encBits fun x : ℕ × List Bool × ℕ =>
      fnpWordEncrypt c d x.1 x.2.1 x.2.2 := by
  have hb : ComputableInPolyTime (fun n : ℕ => c * (n + 1) ^ d) encUnary encUnary := by fun_prop
  have he : IsPPTOn (encKeyedInput encNat) encBits fun x : ℕ × List Bool × ℕ =>
      Paillier.encrypt x.1 x.2.1 x.2.2 := isPPTOn_encrypt
  refine IsPPTOn.map_with (f := fun x ct => ct.take (c * (x.1 + 1) ^ d))
    (program := fun x : ℕ × List Bool × ℕ => Paillier.encrypt x.1 x.2.1 x.2.2) he ?_
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.snd (encKeyedInput encNat) encBits)
    (hb.comp' ((ComputableInPolyTime.fst encUnary (encPair encBits encNat)).comp'
      (ComputableInPolyTime.fst (encKeyedInput encNat) encBits)))

omit [NeZero N] in
private theorem length_encNat_ciphertext_le {M : ℕ} (hM : 0 < M) (m r : ℕ) :
    (encNat (ciphertext M m r)).length ≤ 2 * (encNat M).length := by
  have hlt : ciphertext M m r < M ^ 2 := Nat.mod_lt _ (by positivity)
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  refine Nat.size_le.2 (hlt.trans_le ?_)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self M).le 2

omit [NeZero N] in
private theorem computableInPolyTime_validMessages :
    ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × ℕ =>
      validMessages x.1 x.2.1 x.2.2.1 x.2.2.2) (encChallengePairInput encNat) encBool := by
  have hN : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × ℕ => ofBits x.2.1)
      (encChallengePairInput encNat) encNat :=
    ComputableInPolyTime.bitsToNat.comp'
      (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encNat encNat))).fst'
  have hm := (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encNat encNat))).snd'
  have hm0 := (ComputableInPolyTime.fst encNat encNat).comp' hm
  have hm1 := (ComputableInPolyTime.snd encNat encNat).comp' hm
  simpa only [validMessages] using
    ComputableInPolyTime.decide_and (ComputableInPolyTime.binary_lt' hm0 hN)
      (ComputableInPolyTime.binary_lt' hm1 hN)

omit [NeZero N] in
/-- On honestly generated keys, the cut does not change the encryption law. -/
private theorem eval_fnpWordEncrypt_eq {c d n M m : ℕ} (hM : 1 < M)
    (hlen : 2 * (encNat M).length ≤ c * (n + 1) ^ d) :
    ProbComp.eval (fnpWordEncrypt c d n (encNat M) m) =
      ProbComp.eval (Paillier.encrypt n (encNat M) m) := by
  have htake : ∀ ct ∈ (ProbComp.eval (Paillier.encrypt n (encNat M) m)).support,
      ct.take (c * (n + 1) ^ d) = ct := fun ct hct => by
    obtain ⟨r, -, rfl⟩ := exists_of_mem_support_encrypt hct
    exact List.take_of_length_le ((length_encNat_ciphertext_le (by omega) _ r).trans hlen)
  rw [fnpWordEncrypt, ProbComp.eval_map, ← PMF.bind_pure_comp]
  calc _ = (ProbComp.eval (Paillier.encrypt n (encNat M) m)).bind PMF.pure :=
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => by
          simp only [Function.comp_apply, htake ct hct]
    _ = _ := PMF.bind_pure _

omit [NeZero N] in
/-- On honestly generated keys, cutting the ciphertexts does not change the IND-CPA games. -/
private theorem indcpaOn_fnpWordEncrypt {gen : ℕ → ProbComp Desc} (c d : ℕ)
    (hct : ∀ n, ∀ D ∈ (ProbComp.eval (gen n)).support,
      2 * (encNat D.modulus).length ≤ c * (n + 1) ^ d)
    (h : INDCPAOn validMessages encNat (keyGen gen) Paillier.encrypt) :
    INDCPAOn validMessages encNat (keyGen gen) (fnpWordEncrypt c d) := by
  intro A hA
  have heq : ∀ b n, ProbComp.eval (gameOn validMessages (keyGen gen) (fnpWordEncrypt c d) A b n) =
      ProbComp.eval (gameOn validMessages (keyGen gen) Paillier.encrypt A b n) := by
    intro b n
    rw [eval_gameOn, eval_gameOn]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
    obtain ⟨keys, hkeys, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hpk
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hkeys
    obtain ⟨D, hD, rfl⟩ := hkeys
    have hE : ∀ m, ProbComp.eval (fnpWordEncrypt c d n (encNat D.modulus) m) =
        ProbComp.eval (Paillier.encrypt n (encNat D.modulus) m) := fun _ =>
      eval_fnpWordEncrypt_eq D.one_lt_modulus (hct n D hD)
    simp only [hE]
  simpa only [heq] using h A hA

/-- **Asymptotic client privacy under DCR** ([FNP04], Section 4; [KatzLindell2020],
Theorem 15.13): if DCR is hard for the modulus generator `gen` (with `n`-bit primes and moduli of
polynomial length), then for every polynomial-time coefficient count `nX` the Paillier coefficient
encryption is left-or-right IND-CPA secure for `nX + 1` adaptive queries. The client message of
FNP '04 is exactly `nX + 1` such encryptions (of the coefficients of `P_{X₀}` or of `P_{X₁}`), so
no uniform strict PPT malicious server distinguishes the client messages of two sets of size at
most `nX` with more than negligible advantage. -/
theorem fnp_word_client_privacy_of_dcr {gen : ℕ → ProbComp Desc} (c d : ℕ)
    (hsize : ∀ n, ∀ D ∈ (ProbComp.eval (gen n)).support, n ≤ D.p.size ∧ n ≤ D.q.size)
    (hct : ∀ n, ∀ D ∈ (ProbComp.eval (gen n)).support,
      2 * (encNat D.modulus).length ≤ c * (n + 1) ^ d)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    LoRINDCPAOn validMessages encNat (keyGen gen) (fnpWordEncrypt c d) fun n => nX n + 1 :=
  (indcpaOn_fnpWordEncrypt c d hct (DCR.indcpaOn_paillier hsize hDCR)).lorINDCPAOn
    (ctBound := fun n => c * (n + 1) ^ d)
    computableInPolyTime_validMessages (isPPTOn_fnpWordEncrypt c d) (by fun_prop)
    (fun _ _ _ _ hct' => by
      simp only [fnpWordEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff] at hct'
      obtain ⟨ct, -, rfl⟩ := hct'
      exact List.length_take_le _ _)
    (by fun_prop)

end Word

/-! ### Non-vacuity at `N = 35 = 5 · 7` -/

private theorem coprime_totient_35 : Nat.Coprime 35 (Nat.totient 35) := by
  rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by decide : Nat.Prime 7)]
  decide

private theorem fnpUnitGuard_35 : fnpUnitGuard ({1, 2} : Finset (ZMod 35)) 3 :=
  fnpUnitGuard_of_lt_min_prime (p := 5) (q := 7) Nat.prime_five (by decide) rfl (by decide)
    (by decide)

/-- **Non-vacuity witness** at `N = 35 = 5 · 7` (`gcd(35, φ(35)) = gcd(35, 24) = 1`), client set
`X = {1, 2}` and server set `Y = {2, 3}` (all below `min 5 7 = 5`): `P_X(2) = 0`, `P_X(3)` is a
unit, the response to `2` always decrypts to `2`, the response to `3` decrypts into `X` with
probability exactly `2 / 35`, every run outputs a superset of `X ∩ Y = {2}`, and the output differs
from `{2}` with probability at most `2 / 35`. -/
theorem fnp_witness_35 :
    Nat.Coprime 35 (Nat.totient 35) ∧
    (fnpRootPoly ({1, 2} : Finset (ZMod 35))).eval 2 = 0 ∧
    fnpUnitGuard ({1, 2} : Finset (ZMod 35)) 3 ∧
    (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support.Nonempty ∧
    (∀ c ∈ (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support,
      (ProbComp.eval (fnpServerRespOne c 2)).map (paillierDecrypt 35 (Nat.totient 35)) =
          PMF.pure 2 ∧
        ((ProbComp.eval (fnpServerRespOne c 3)).map
          (paillierDecrypt 35 (Nat.totient 35))).toOuterMeasure
            ↑({1, 2} : Finset (ZMod 35)) = 2 / 35) ∧
    (∀ out ∈ (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).support,
      ({2} : Finset (ZMod 35)) ⊆ out) ∧
    (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).toOuterMeasure
      {out | out ≠ ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3]} ≤ 2 / 35 := by
  have hcard : ({1, 2} : Finset (ZMod 35)).card = 2 := by decide
  have hX : ({1, 2} : Finset (ZMod 35)).card ≤ 2 := hcard.le
  refine ⟨coprime_totient_35, fnpRootPoly_eval_eq_zero_of_mem (by decide), fnpUnitGuard_35,
    PMF.support_nonempty _, fun c hc => ⟨?_, ?_⟩, fun out hout => ?_, ?_⟩
  · exact map_paillierDecrypt_fnpServerRespOne_of_mem coprime_totient_35 hc hX (by decide)
  · rw [fnp_false_positive_prob_eq coprime_totient_35 hc hX fnpUnitGuard_35, hcard]
    norm_num
  · have h := fnp_zero_false_negatives coprime_totient_35 hX ![2, 3] hout
    have hI : ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3] = {2} := by decide
    rwa [hI] at h
  · have hguard : ∀ j, ![(2 : ZMod 35), 3] j ∉ ({1, 2} : Finset (ZMod 35)) →
        fnpUnitGuard ({1, 2} : Finset (ZMod 35)) (![2, 3] j) := by
      intro j hj
      fin_cases j
      · exact absurd (by decide) hj
      · exact fnpUnitGuard_35
    refine (fnp_correctness_error_le coprime_totient_35 hX ![2, 3] hguard).trans_eq ?_
    have hS : (Finset.univ.filter fun j => ![(2 : ZMod 35), 3] j ∉
        ({1, 2} : Finset (ZMod 35))).card = 1 := by decide
    rw [hS, hcard]
    norm_num

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection
