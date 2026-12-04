module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Kolyvagin Derivative Operators, Finite-Singular Comparison, and Selmer Annihilation

This module develops Kolyvagin derivative operators in cyclic tame group algebras, Galois-invariant
Kolyvagin classes modulo $p^r$, finite-singular local comparison pairings, Poitou-Tate global
reciprocity reductions, and inductive Selmer annihilation and cardinality bounds:

1. **Kolyvagin derivative and norm operators (`cyclicNormOp`, `kolyvaginDerivOp`)**:
   * `cyclicNormOp`, `kolyvaginDerivOp`, `smulSubmodule`, `sub_id_comp_kolyvaginDerivOp_general`,
     `sub_id_comp_kolyvaginDerivOp`, `kolyvaginDerivOp_comp_sub_id`: cyclic norm and Kolyvagin
     derivative operators and universal/cyclic telescoping
     $(\sigma - \mathrm{id}) \circ D_m(\sigma) = m \cdot \mathrm{id} - N_m(\sigma)$.
   * `multiKolyvaginDerivOp`, `multiCyclicNormOp`, `kolyvaginDeriv_galois_invariant_mod`,
     `multiKolyvaginDeriv_galois_invariant_mod`: squarefree multi-prime operators and Galois
     invariance modulo $p^r M$ when $p^r \mid m$.
2. **Finite-singular comparison and Poitou-Tate reciprocity (`FiniteSingularPrime`)**:
   * `FiniteSingularPrime`, `FiniteSingularPrime.quotFinEquivSing`,
     `FiniteSingularPrime.singFinDualPairing`: local finite-singular exact sequence and induced
     non-degenerate singular-to-finite-dual Tate pairing.
   * `poitouTate_single_prime_singular_eq_zero`, `poitouTate_two_place_reciprocity_transfer`,
     `poitouTate_two_place_singular_transfer`: one-prime singular annihilation and two-place
     $(p, \ell)$ reciprocity transfer.
3. **Euler-Kolyvagin Selmer bounds and sharpness (`EulerKolyvaginBound`)**:
   * `EulerKolyvaginBound`, `EulerKolyvaginBound.pow_smul_dualSelmer_eq_zero`,
     `EulerKolyvaginBound.dualSelmer_eq_bot_of_field`, `kolyvagin_chain_exponent_bound`,
     `kolyvagin_chain_annihilates_by_base_index`, `kolyvagin_chain_card_le_pow_base_index`:
     Chebotarev-Kolyvagin strict-Selmer elimination, integral $p^t$-annihilation, rational
     rank-zero vanishing, and multi-step prime-chain exponent/cardinality bounds.
   * `zmodEulerKolyvaginBound`, `ratEulerKolyvaginBound`, `intVanishingLValueBound`,
     `ratVanishingLValueBound`, `kolyvaginDeriv_not_galois_invariant_mod_three`: concrete
     hyperbolic realizations over `ZMod (p ^ r)` and `ℚ`, plus sharpness counterexamples.

## Source correspondence

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapters II, IV, and V.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), Sections 13-15.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

universe u v w z t

/-! ### 1. Kolyvagin Derivative Operators and Telescoping Identities -/

section KolyvaginOperators

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- Cyclic norm operator $N_m(\sigma) = \sum_{i=0}^{m-1} \sigma^i$ on an $R$-module $M$. -/
def cyclicNormOp (σ : M →ₗ[R] M) (m : ℕ) : M →ₗ[R] M :=
  ∑ i ∈ Finset.range m, σ ^ i

/-- Kolyvagin derivative operator $D_m(\sigma) = \sum_{i=0}^{m-1} i \cdot \sigma^i$ on $M$. -/
def kolyvaginDerivOp (σ : M →ₗ[R] M) (m : ℕ) : M →ₗ[R] M :=
  ∑ i ∈ Finset.range m, (i : R) • (σ ^ i)

/-- Scalar image $R$-submodule $c M = \mathrm{im}(c \cdot \mathrm{id}_M) \le M$. -/
def smulSubmodule (c : R) : Submodule R M :=
  LinearMap.range (c • (LinearMap.id : M →ₗ[R] M))

variable {R M}

/-- Membership in `smulSubmodule R M c` holds iff the element is a `c`-multiple. -/
lemma mem_smulSubmodule_iff (c : R) (y : M) :
    y ∈ smulSubmodule R M c ↔ ∃ x : M, c • x = y :=
  LinearMap.mem_range

@[simp]
lemma cyclicNormOp_zero (σ : M →ₗ[R] M) : cyclicNormOp R M σ 0 = 0 := by
  simp [cyclicNormOp]

@[simp]
lemma cyclicNormOp_one (σ : M →ₗ[R] M) : cyclicNormOp R M σ 1 = LinearMap.id := by
  simp [cyclicNormOp]
  rfl

/-- Step recurrence $N_{m+1}(\sigma) = N_m(\sigma) + \sigma^m$. -/
lemma cyclicNormOp_succ (σ : M →ₗ[R] M) (m : ℕ) :
    cyclicNormOp R M σ (m + 1) = cyclicNormOp R M σ m + σ ^ m := by
  simp [cyclicNormOp, Finset.sum_range_succ]

/-- Pointwise evaluation of `cyclicNormOp`. -/
lemma cyclicNormOp_apply (σ : M →ₗ[R] M) (m : ℕ) (x : M) :
    cyclicNormOp R M σ m x = ∑ i ∈ Finset.range m, (σ ^ i) x :=
  LinearMap.sum_apply (Finset.range m) (fun i ↦ σ ^ i) x

@[simp]
lemma kolyvaginDerivOp_zero (σ : M →ₗ[R] M) : kolyvaginDerivOp R M σ 0 = 0 := by
  simp [kolyvaginDerivOp]

@[simp]
lemma kolyvaginDerivOp_one (σ : M →ₗ[R] M) : kolyvaginDerivOp R M σ 1 = 0 := by
  simp [kolyvaginDerivOp]

/-- Explicit formula $D_2(\sigma) = \sigma$ at order $m = 2$. -/
lemma kolyvaginDerivOp_two (σ : M →ₗ[R] M) : kolyvaginDerivOp R M σ 2 = σ := by
  rw [kolyvaginDerivOp, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Step recurrence $D_{m+1}(\sigma) = D_m(\sigma) + m \cdot \sigma^m$. -/
lemma kolyvaginDerivOp_succ (σ : M →ₗ[R] M) (m : ℕ) :
    kolyvaginDerivOp R M σ (m + 1) = kolyvaginDerivOp R M σ m + (m : R) • (σ ^ m) := by
  simp [kolyvaginDerivOp, Finset.sum_range_succ]

/-- Equivalence of `kolyvaginDerivOp` with the sum over `1 ≤ i < m` when `1 ≤ m`. -/
lemma kolyvaginDerivOp_eq_sum_Ico (σ : M →ₗ[R] M) {m : ℕ} (hm : 1 ≤ m) :
    kolyvaginDerivOp R M σ m = ∑ i ∈ Finset.Ico 1 m, (i : R) • (σ ^ i) := by
  rw [kolyvaginDerivOp]
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert]
  · simp
  · simp

/-- Pointwise evaluation of `kolyvaginDerivOp`. -/
lemma kolyvaginDerivOp_apply (σ : M →ₗ[R] M) (m : ℕ) (x : M) :
    kolyvaginDerivOp R M σ m x = ∑ i ∈ Finset.range m, (i : R) • ((σ ^ i) x) := by
  rw [kolyvaginDerivOp, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma pow_apply_of_fixed (σ : M →ₗ[R] M) {x : M} (hx : σ x = x) :
    ∀ i : ℕ, (σ ^ i) x = x
  | 0 => rfl
  | i + 1 => by
      change (σ ^ i) (σ x) = x
      rw [hx, pow_apply_of_fixed σ hx i]

/-- On a $\sigma$-fixed vector $x$, $N_m(\sigma)(x) = m \cdot x$. -/
theorem cyclicNormOp_apply_of_fixed (σ : M →ₗ[R] M) (m : ℕ) {x : M} (hx : σ x = x) :
    cyclicNormOp R M σ m x = (m : R) • x := by
  rw [cyclicNormOp_apply]
  have hcongr : ∑ i ∈ Finset.range m, (σ ^ i) x = ∑ _i ∈ Finset.range m, x :=
    Finset.sum_congr rfl fun i _ ↦ pow_apply_of_fixed σ hx i
  rw [hcongr, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

private lemma two_mul_sum_range (m : ℕ) : 2 * (∑ i ∈ Finset.range m, i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ n =>
          simp only [Nat.add_sub_cancel]
          ring

/-- On a $\sigma$-fixed vector $x$, $2 \cdot D_m(\sigma)(x) = m(m - 1) \cdot x$. -/
theorem two_smul_kolyvaginDerivOp_apply_of_fixed (σ : M →ₗ[R] M) (m : ℕ) {x : M}
    (hx : σ x = x) :
    (2 : ℕ) • kolyvaginDerivOp R M σ m x = ((m * (m - 1) : ℕ) : R) • x := by
  rw [kolyvaginDerivOp_apply]
  have hsum :
      ∑ i ∈ Finset.range m, (i : R) • ((σ ^ i) x) = (∑ i ∈ Finset.range m, (i : R)) • x := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_apply_of_fixed σ hx i]
  have h2 : ((2 : ℕ) : R) * (∑ i ∈ Finset.range m, (i : R)) = ((m * (m - 1) : ℕ) : R) := by
    rw [← Nat.cast_sum, ← Nat.cast_mul, two_mul_sum_range]
  rw [hsum, ← Nat.cast_smul_eq_nsmul R, smul_smul, h2]

/-- Left geometric telescoping $(\sigma - \mathrm{id}) \circ N_m(\sigma) = \sigma^m - \mathrm{id}$.
-/
theorem sub_id_comp_cyclicNormOp (σ : M →ₗ[R] M) (m : ℕ) :
    (σ - LinearMap.id) ∘ₗ cyclicNormOp R M σ m = σ ^ m - LinearMap.id := by
  induction m with
  | zero =>
      simp only [cyclicNormOp_zero, LinearMap.comp_zero, pow_zero]
      exact (sub_self (1 : M →ₗ[R] M)).symm
  | succ k ih =>
      rw [cyclicNormOp_succ, LinearMap.comp_add, ih]
      have hpow : (σ - LinearMap.id) ∘ₗ (σ ^ k) = σ ^ (k + 1) - σ ^ k := by
        rw [LinearMap.sub_comp, LinearMap.id_comp, pow_succ']
        rfl
      rw [hpow]
      abel

/-- Right geometric telescoping $N_m(\sigma) \circ (\sigma - \mathrm{id}) = \sigma^m - \mathrm{id}$.
-/
theorem cyclicNormOp_comp_sub_id (σ : M →ₗ[R] M) (m : ℕ) :
    cyclicNormOp R M σ m ∘ₗ (σ - LinearMap.id) = σ ^ m - LinearMap.id := by
  induction m with
  | zero =>
      simp only [cyclicNormOp_zero, LinearMap.zero_comp, pow_zero]
      exact (sub_self (1 : M →ₗ[R] M)).symm
  | succ k ih =>
      rw [cyclicNormOp_succ, LinearMap.add_comp, ih]
      have hpow : (σ ^ k) ∘ₗ (σ - LinearMap.id) = σ ^ (k + 1) - σ ^ k := by
        rw [LinearMap.comp_sub, LinearMap.comp_id, pow_succ]
        rfl
      rw [hpow]
      abel

/-- When $\sigma^m = \mathrm{id}$, every norm value $N_m(\sigma)(x)$ is fixed by $\sigma$. -/
theorem sigma_cyclicNormOp_eq_of_pow_eq_id (σ : M →ₗ[R] M) {m : ℕ}
    (hσ : σ ^ m = LinearMap.id) (x : M) :
    σ (cyclicNormOp R M σ m x) = cyclicNormOp R M σ m x := by
  have hcomp : ((σ - LinearMap.id) ∘ₗ cyclicNormOp R M σ m) x = 0 := by
    rw [sub_id_comp_cyclicNormOp, hσ, sub_self, LinearMap.zero_apply]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at hcomp
  exact sub_eq_zero.mp hcomp

/-- Universal left Kolyvagin telescoping identity valid for every $m \in \mathbb{N}$:
$(\sigma - \mathrm{id}) \circ D_m(\sigma) = m \cdot \sigma^m - (\sigma^m - \mathrm{id}) -
N_m(\sigma)$. -/
theorem sub_id_comp_kolyvaginDerivOp_general (σ : M →ₗ[R] M) (m : ℕ) :
    (σ - LinearMap.id) ∘ₗ kolyvaginDerivOp R M σ m =
      (m : R) • (σ ^ m) - (σ ^ m - LinearMap.id) - cyclicNormOp R M σ m := by
  induction m with
  | zero =>
      simp only [kolyvaginDerivOp_zero, LinearMap.comp_zero, Nat.cast_zero, zero_smul, pow_zero,
        cyclicNormOp_zero, sub_zero, zero_sub]
      exact (neg_eq_zero.mpr (sub_self (1 : M →ₗ[R] M))).symm
  | succ k ih =>
      rw [kolyvaginDerivOp_succ, cyclicNormOp_succ, LinearMap.comp_add, LinearMap.comp_smul, ih]
      have hpow : (σ - LinearMap.id) ∘ₗ (σ ^ k) = σ ^ (k + 1) - σ ^ k := by
        rw [LinearMap.sub_comp, LinearMap.id_comp, pow_succ']
        rfl
      rw [hpow, smul_sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

/-- Universal right Kolyvagin telescoping identity valid for every $m \in \mathbb{N}$:
$D_m(\sigma) \circ (\sigma - \mathrm{id}) = m \cdot \sigma^m - (\sigma^m - \mathrm{id}) -
N_m(\sigma)$. -/
theorem kolyvaginDerivOp_comp_sub_id_general (σ : M →ₗ[R] M) (m : ℕ) :
    kolyvaginDerivOp R M σ m ∘ₗ (σ - LinearMap.id) =
      (m : R) • (σ ^ m) - (σ ^ m - LinearMap.id) - cyclicNormOp R M σ m := by
  induction m with
  | zero =>
      simp only [kolyvaginDerivOp_zero, LinearMap.zero_comp, Nat.cast_zero, zero_smul, pow_zero,
        cyclicNormOp_zero, sub_zero, zero_sub]
      exact (neg_eq_zero.mpr (sub_self (1 : M →ₗ[R] M))).symm
  | succ k ih =>
      rw [kolyvaginDerivOp_succ, cyclicNormOp_succ, LinearMap.add_comp, LinearMap.smul_comp, ih]
      have hpow : (σ ^ k) ∘ₗ (σ - LinearMap.id) = σ ^ (k + 1) - σ ^ k := by
        rw [LinearMap.comp_sub, LinearMap.comp_id, pow_succ]
        rfl
      rw [hpow, smul_sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

/-- Fundamental left Kolyvagin telescoping identity when $\sigma^m = \mathrm{id}$:
$(\sigma - \mathrm{id}) \circ D_m(\sigma) = m \cdot \mathrm{id} - N_m(\sigma)$. -/
theorem sub_id_comp_kolyvaginDerivOp (σ : M →ₗ[R] M) {m : ℕ} (hσ : σ ^ m = LinearMap.id) :
    (σ - LinearMap.id) ∘ₗ kolyvaginDerivOp R M σ m =
      (m : R) • LinearMap.id - cyclicNormOp R M σ m := by
  rw [sub_id_comp_kolyvaginDerivOp_general, hσ, sub_self, sub_zero]

/-- Fundamental right Kolyvagin telescoping identity when $\sigma^m = \mathrm{id}$:
$D_m(\sigma) \circ (\sigma - \mathrm{id}) = m \cdot \mathrm{id} - N_m(\sigma)$. -/
theorem kolyvaginDerivOp_comp_sub_id (σ : M →ₗ[R] M) {m : ℕ} (hσ : σ ^ m = LinearMap.id) :
    kolyvaginDerivOp R M σ m ∘ₗ (σ - LinearMap.id) =
      (m : R) • LinearMap.id - cyclicNormOp R M σ m := by
  rw [kolyvaginDerivOp_comp_sub_id_general, hσ, sub_self, sub_zero]

/-- Pointwise Kolyvagin telescoping identity when $\sigma^m = \mathrm{id}$:
$\sigma(D_m(\sigma)(x)) - D_m(\sigma)(x) = m \cdot x - N_m(\sigma)(x)$. -/
theorem kolyvaginDerivOp_sub_apply (σ : M →ₗ[R] M) {m : ℕ} (hσ : σ ^ m = LinearMap.id) (x : M) :
    σ (kolyvaginDerivOp R M σ m x) - kolyvaginDerivOp R M σ m x =
      (m : R) • x - cyclicNormOp R M σ m x := by
  have h := LinearMap.congr_fun (sub_id_comp_kolyvaginDerivOp σ hσ) x
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using h

/-! ### Multi-Prime Commutativity and Galois Invariance Modulo $p^r$ -/

private lemma end_commute_of_comp_eq {f g : M →ₗ[R] M} (h : f ∘ₗ g = g ∘ₗ f) : Commute f g := h

/-- If two $R$-linear endomorphisms commute, their cyclic norm operators commute. -/
theorem cyclicNormOp_comm {σ₁ σ₂ : M →ₗ[R] M} (hcomm : σ₁ ∘ₗ σ₂ = σ₂ ∘ₗ σ₁) (m₁ m₂ : ℕ) :
    cyclicNormOp R M σ₁ m₁ ∘ₗ cyclicNormOp R M σ₂ m₂ =
      cyclicNormOp R M σ₂ m₂ ∘ₗ cyclicNormOp R M σ₁ m₁ := by
  change cyclicNormOp R M σ₁ m₁ * cyclicNormOp R M σ₂ m₂ =
    cyclicNormOp R M σ₂ m₂ * cyclicNormOp R M σ₁ m₁
  exact Commute.sum_left (Finset.range m₁) _ _ fun i _ ↦
    Commute.sum_right (Finset.range m₂) _ _ fun j _ ↦
      ((end_commute_of_comp_eq hcomm).pow_left i).pow_right j

/-- If two $R$-linear endomorphisms commute, their Kolyvagin derivative operators commute. -/
theorem kolyvaginDerivOp_comm {σ₁ σ₂ : M →ₗ[R] M} (hcomm : σ₁ ∘ₗ σ₂ = σ₂ ∘ₗ σ₁) (m₁ m₂ : ℕ) :
    kolyvaginDerivOp R M σ₁ m₁ ∘ₗ kolyvaginDerivOp R M σ₂ m₂ =
      kolyvaginDerivOp R M σ₂ m₂ ∘ₗ kolyvaginDerivOp R M σ₁ m₁ := by
  change kolyvaginDerivOp R M σ₁ m₁ * kolyvaginDerivOp R M σ₂ m₂ =
    kolyvaginDerivOp R M σ₂ m₂ * kolyvaginDerivOp R M σ₁ m₁
  refine Commute.sum_left (Finset.range m₁) _ _ fun i _ ↦
    Commute.sum_right (Finset.range m₂) _ _ fun j _ ↦ ?_
  exact (((end_commute_of_comp_eq hcomm).pow_left i).pow_right j).smul_left (i : R)
    |>.smul_right (j : R)

/-- If two $R$-linear endomorphisms commute, the cyclic norm operator of the first commutes with
the Kolyvagin derivative operator of the second. -/
theorem cyclicNormOp_kolyvaginDerivOp_comm {σ₁ σ₂ : M →ₗ[R] M} (hcomm : σ₁ ∘ₗ σ₂ = σ₂ ∘ₗ σ₁)
    (m₁ m₂ : ℕ) :
    cyclicNormOp R M σ₁ m₁ ∘ₗ kolyvaginDerivOp R M σ₂ m₂ =
      kolyvaginDerivOp R M σ₂ m₂ ∘ₗ cyclicNormOp R M σ₁ m₁ := by
  change cyclicNormOp R M σ₁ m₁ * kolyvaginDerivOp R M σ₂ m₂ =
    kolyvaginDerivOp R M σ₂ m₂ * cyclicNormOp R M σ₁ m₁
  refine Commute.sum_left (Finset.range m₁) _ _ fun i _ ↦
    Commute.sum_right (Finset.range m₂) _ _ fun j _ ↦ ?_
  exact (((end_commute_of_comp_eq hcomm).pow_left i).pow_right j).smul_right (j : R)

/-- Any endomorphism $P$ commuting with $\sigma$ commutes with $D_m(\sigma)$. -/
theorem end_comp_kolyvaginDerivOp_comm {P σ : M →ₗ[R] M} (hcomm : P ∘ₗ σ = σ ∘ₗ P) (m : ℕ) :
    P ∘ₗ kolyvaginDerivOp R M σ m = kolyvaginDerivOp R M σ m ∘ₗ P := by
  change P * kolyvaginDerivOp R M σ m = kolyvaginDerivOp R M σ m * P
  exact Commute.sum_right (Finset.range m) _ _ fun j _ ↦
    ((end_commute_of_comp_eq hcomm).pow_right j).smul_right (j : R)

/-- Pairwise commutativity of $\{D_{m_q}(\sigma_q)\}_{q \in S}$ from pairwise commutativity of
$\{\sigma_q\}_{q \in S}$. -/
lemma pairwise_commute_kolyvaginDerivOp {ι : Type w} (S : Finset ι)
    (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ S, ∀ q₂ ∈ S, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    (S : Set ι).Pairwise (Function.onFun Commute fun q ↦ kolyvaginDerivOp R M (σ q) (m q)) :=
  fun q₁ hq₁ q₂ hq₂ _ ↦ kolyvaginDerivOp_comm (hcomm q₁ hq₁ q₂ hq₂) (m q₁) (m q₂)

/-- Pairwise commutativity of $\{N_{m_q}(\sigma_q)\}_{q \in S}$ from pairwise commutativity of
$\{\sigma_q\}_{q \in S}$. -/
lemma pairwise_commute_cyclicNormOp {ι : Type w} (S : Finset ι)
    (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ S, ∀ q₂ ∈ S, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    (S : Set ι).Pairwise (Function.onFun Commute fun q ↦ cyclicNormOp R M (σ q) (m q)) :=
  fun q₁ hq₁ q₂ hq₂ _ ↦ cyclicNormOp_comm (hcomm q₁ hq₁ q₂ hq₂) (m q₁) (m q₂)

end KolyvaginOperators

/-- Multi-prime squarefree Kolyvagin derivative operator $D_S = \prod_{q \in S} D_{m_q}(\sigma_q)$.
-/
def multiKolyvaginDerivOp (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {ι : Type w} (S : Finset ι) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ S, ∀ q₂ ∈ S, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) : M →ₗ[R] M :=
  S.noncommProd (fun q ↦ kolyvaginDerivOp R M (σ q) (m q))
    (pairwise_commute_kolyvaginDerivOp S σ m hcomm)

/-- Multi-prime squarefree cyclic norm operator $N_S = \prod_{q \in S} N_{m_q}(\sigma_q)$. -/
def multiCyclicNormOp (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {ι : Type w} (S : Finset ι) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ S, ∀ q₂ ∈ S, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) : M →ₗ[R] M :=
  S.noncommProd (fun q ↦ cyclicNormOp R M (σ q) (m q))
    (pairwise_commute_cyclicNormOp S σ m hcomm)

section MultiPrimeOperators

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

@[simp]
lemma multiKolyvaginDerivOp_empty {ι : Type w} (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ (∅ : Finset ι), ∀ q₂ ∈ (∅ : Finset ι), σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    multiKolyvaginDerivOp R M ∅ σ m hcomm = LinearMap.id := by
  simp [multiKolyvaginDerivOp]
  rfl

/-- On a singleton $\{q\}$, `multiKolyvaginDerivOp` agrees with $D_{m_q}(\sigma_q)$. -/
lemma multiKolyvaginDerivOp_singleton {ι : Type w} (q : ι) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ ({q} : Finset ι), ∀ q₂ ∈ ({q} : Finset ι), σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    multiKolyvaginDerivOp R M {q} σ m hcomm = kolyvaginDerivOp R M (σ q) (m q) := by
  simp [multiKolyvaginDerivOp]

/-- Any endomorphism $P$ commuting with every $\sigma_\ell$ ($\ell \in T$) commutes with $D_T$. -/
lemma end_comp_multiKolyvaginDerivOp_comm {ι : Type w} (T : Finset ι) (σ : ι → M →ₗ[R] M)
    (m : ι → ℕ) (hcomm : ∀ q₁ ∈ T, ∀ q₂ ∈ T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁)
    (P : M →ₗ[R] M) (hP : ∀ q ∈ T, P ∘ₗ σ q = σ q ∘ₗ P) :
    P ∘ₗ multiKolyvaginDerivOp R M T σ m hcomm =
      multiKolyvaginDerivOp R M T σ m hcomm ∘ₗ P := by
  change P * multiKolyvaginDerivOp R M T σ m hcomm =
    multiKolyvaginDerivOp R M T σ m hcomm * P
  exact Finset.noncommProd_commute T (fun q ↦ kolyvaginDerivOp R M (σ q) (m q))
    (pairwise_commute_kolyvaginDerivOp T σ m hcomm) P fun q hq ↦
      end_comp_kolyvaginDerivOp_comm (hP q hq) (m q)

/-- Squarefree insertion factorization $D_{\{q\} \cup T} = D_{m_q}(\sigma_q) \circ D_T = D_T \circ
D_{m_q}(\sigma_q)$ for $q \notin T$. -/
theorem multiKolyvaginDerivOp_insert {ι : Type w} [DecidableEq ι] {T : Finset ι} {q : ι}
    (hq : q ∉ T) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ insert q T, ∀ q₂ ∈ insert q T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    let hcommT : ∀ q₁ ∈ T, ∀ q₂ ∈ T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁ :=
      fun q₁ h₁ q₂ h₂ ↦ hcomm q₁ (Finset.mem_insert_of_mem h₁) q₂ (Finset.mem_insert_of_mem h₂)
    multiKolyvaginDerivOp R M (insert q T) σ m hcomm =
        kolyvaginDerivOp R M (σ q) (m q) ∘ₗ multiKolyvaginDerivOp R M T σ m hcommT ∧
      multiKolyvaginDerivOp R M (insert q T) σ m hcomm =
        multiKolyvaginDerivOp R M T σ m hcommT ∘ₗ kolyvaginDerivOp R M (σ q) (m q) := by
  intro hcommT
  have hleft :
      multiKolyvaginDerivOp R M (insert q T) σ m hcomm =
        kolyvaginDerivOp R M (σ q) (m q) ∘ₗ multiKolyvaginDerivOp R M T σ m hcommT := by
    rw [multiKolyvaginDerivOp, Finset.noncommProd_insert_of_notMem T q _ _ hq]
    rfl
  refine ⟨hleft, ?_⟩
  rw [hleft]
  exact end_comp_multiKolyvaginDerivOp_comm T σ m hcommT (kolyvaginDerivOp R M (σ q) (m q))
    fun l hl ↦ (end_comp_kolyvaginDerivOp_comm
      (hcomm l (Finset.mem_insert_of_mem hl) q (Finset.mem_insert_self q T)) (m q)).symm

/-- Squarefree insertion factorization $N_{\{q\} \cup T} = N_{m_q}(\sigma_q) \circ N_T$ for
$q \notin T$. -/
lemma multiCyclicNormOp_insert {ι : Type w} [DecidableEq ι] {T : Finset ι} {q : ι}
    (hq : q ∉ T) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ insert q T, ∀ q₂ ∈ insert q T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁) :
    multiCyclicNormOp R M (insert q T) σ m hcomm =
      cyclicNormOp R M (σ q) (m q) ∘ₗ
        multiCyclicNormOp R M T σ m
          (fun q₁ h₁ q₂ h₂ ↦
            hcomm q₁ (Finset.mem_insert_of_mem h₁) q₂ (Finset.mem_insert_of_mem h₂)) := by
  rw [multiCyclicNormOp, Finset.noncommProd_insert_of_notMem T q _ _ hq]
  rfl

/-- Multi-prime telescoping identity: for $q \notin T$ with $\sigma_q^{m_q} = \mathrm{id}$,
$(\sigma_q - \mathrm{id}) \circ D_{\{q\} \cup T} = m_q \cdot D_T - D_T \circ N_{m_q}(\sigma_q)$. -/
theorem sub_id_comp_multiKolyvaginDerivOp_insert {ι : Type w} [DecidableEq ι] {T : Finset ι}
    {q : ι} (hq : q ∉ T) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ insert q T, ∀ q₂ ∈ insert q T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁)
    (hpow : σ q ^ m q = LinearMap.id) :
    let hcommT : ∀ q₁ ∈ T, ∀ q₂ ∈ T, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁ :=
      fun q₁ h₁ q₂ h₂ ↦ hcomm q₁ (Finset.mem_insert_of_mem h₁) q₂ (Finset.mem_insert_of_mem h₂)
    (σ q - LinearMap.id) ∘ₗ multiKolyvaginDerivOp R M (insert q T) σ m hcomm =
      (m q : R) • multiKolyvaginDerivOp R M T σ m hcommT -
        multiKolyvaginDerivOp R M T σ m hcommT ∘ₗ cyclicNormOp R M (σ q) (m q) := by
  intro hcommT
  rw [(multiKolyvaginDerivOp_insert hq σ m hcomm).1, ← LinearMap.comp_assoc,
    sub_id_comp_kolyvaginDerivOp (σ q) hpow, LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.id_comp]
  have hnormComm :
      cyclicNormOp R M (σ q) (m q) ∘ₗ multiKolyvaginDerivOp R M T σ m hcommT =
        multiKolyvaginDerivOp R M T σ m hcommT ∘ₗ cyclicNormOp R M (σ q) (m q) := by
    refine end_comp_multiKolyvaginDerivOp_comm T σ m hcommT (cyclicNormOp R M (σ q) (m q))
      fun l hl ↦ ?_
    have hql := hcomm q (Finset.mem_insert_self q T) l (Finset.mem_insert_of_mem hl)
    change cyclicNormOp R M (σ q) (m q) * σ l = σ l * cyclicNormOp R M (σ q) (m q)
    exact Commute.sum_left (Finset.range (m q)) _ _ fun i _ ↦
      (end_commute_of_comp_eq hql).pow_left i
  rw [hnormComm]

/-- Galois invariance modulo $p^r M$ of $D_m(\sigma)(z_\ell)$: if $\sigma^m = \mathrm{id}$,
$p^r \mid m$, $N_m(\sigma)(z_\ell) = P_\ell(z_1)$, and $P_\ell(z_1) \in p^r M$, then
$(\sigma - \mathrm{id})(D_m(\sigma)(z_\ell)) \in p^r M$. -/
theorem kolyvaginDeriv_galois_invariant_mod (σ Pℓ : M →ₗ[R] M) {p r m : ℕ}
    (hσ : σ ^ m = LinearMap.id) (hdvd : p ^ r ∣ m) {z₁ zℓ : M}
    (hnorm : cyclicNormOp R M σ m zℓ = Pℓ z₁)
    (hcong : Pℓ z₁ ∈ smulSubmodule R M ((p : R) ^ r)) :
    (σ - LinearMap.id : M →ₗ[R] M) (kolyvaginDerivOp R M σ m zℓ) ∈
      smulSubmodule R M ((p : R) ^ r) := by
  rcases hdvd with ⟨k, rfl⟩
  rcases (mem_smulSubmodule_iff ((p : R) ^ r) (Pℓ z₁)).mp hcong with ⟨w, hw⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, kolyvaginDerivOp_sub_apply σ hσ zℓ, hnorm, ← hw,
    mem_smulSubmodule_iff]
  refine ⟨(k : R) • zℓ - w, ?_⟩
  rw [smul_sub, smul_smul, Nat.cast_mul, Nat.cast_pow]

/-- Induced Galois invariance in the quotient module $M / p^r M$. -/
theorem kolyvaginDeriv_quotient_fixed_mod (σ Pℓ : M →ₗ[R] M) {p r m : ℕ}
    (hσ : σ ^ m = LinearMap.id) (hdvd : p ^ r ∣ m) {z₁ zℓ : M}
    (hnorm : cyclicNormOp R M σ m zℓ = Pℓ z₁)
    (hcong : Pℓ z₁ ∈ smulSubmodule R M ((p : R) ^ r)) :
    Submodule.Quotient.mk (p := smulSubmodule R M ((p : R) ^ r))
        (σ (kolyvaginDerivOp R M σ m zℓ)) =
      Submodule.Quotient.mk (p := smulSubmodule R M ((p : R) ^ r))
        (kolyvaginDerivOp R M σ m zℓ) := by
  rw [Submodule.Quotient.eq]
  exact kolyvaginDeriv_galois_invariant_mod σ Pℓ hσ hdvd hnorm hcong

/-- Direct Galois invariance on a `(ZMod (p ^ r))`-module when $p^r \mid m$, $\sigma^m =
\mathrm{id}$, and $N_m(\sigma)(z_\ell) = 0$. -/
theorem kolyvaginDeriv_fixed_zmod {p r m : ℕ} {N : Type v} [AddCommGroup N]
    [Module (ZMod (p ^ r)) N] (σ : N →ₗ[ZMod (p ^ r)] N) (hσ : σ ^ m = LinearMap.id)
    (hdvd : p ^ r ∣ m) {zℓ : N} (hnorm : cyclicNormOp (ZMod (p ^ r)) N σ m zℓ = 0) :
    σ (kolyvaginDerivOp (ZMod (p ^ r)) N σ m zℓ) = kolyvaginDerivOp (ZMod (p ^ r)) N σ m zℓ := by
  have hsub := kolyvaginDerivOp_sub_apply σ hσ zℓ
  rcases hdvd with ⟨k, rfl⟩
  have hmzero : ((p ^ r * k : ℕ) : ZMod (p ^ r)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hmzero, zero_smul, hnorm, sub_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Multi-prime Euler-system Galois invariance modulo $p^r M$: for $q \in S$ and $T = S \setminus
\{q\}$, if $p^r \mid m_q$, $\sigma_q^{m_q} = \mathrm{id}$, $N_{m_q}(\sigma_q)(z_S) = P_q(z_T)$
where $P_q$ commutes with $\{\sigma_\ell\}_{\ell \in T}$, and $P_q(D_T(z_T)) \in p^r M$, then
$(\sigma_q - \mathrm{id})(D_S(z_S)) \in p^r M$. -/
theorem multiKolyvaginDeriv_galois_invariant_mod {ι : Type w} [DecidableEq ι] (S : Finset ι)
    {q : ι} (hq : q ∈ S) (σ : ι → M →ₗ[R] M) (m : ι → ℕ)
    (hcomm : ∀ q₁ ∈ S, ∀ q₂ ∈ S, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁)
    {p r : ℕ} (hdvd : p ^ r ∣ m q) (hpow : σ q ^ m q = LinearMap.id)
    (Pq : M →ₗ[R] M) (hPq : ∀ l ∈ S.erase q, Pq ∘ₗ σ l = σ l ∘ₗ Pq) (z : Finset ι → M)
    (hnorm : cyclicNormOp R M (σ q) (m q) (z S) = Pq (z (S.erase q)))
    (hcong :
      Pq (multiKolyvaginDerivOp R M (S.erase q) σ m
        (fun q₁ h₁ q₂ h₂ ↦
          hcomm q₁ (Finset.mem_of_mem_erase h₁) q₂ (Finset.mem_of_mem_erase h₂))
        (z (S.erase q))) ∈ smulSubmodule R M ((p : R) ^ r)) :
    (σ q - LinearMap.id : M →ₗ[R] M) (multiKolyvaginDerivOp R M S σ m hcomm (z S)) ∈
      smulSubmodule R M ((p : R) ^ r) := by
  have hS : insert q (S.erase q) = S := Finset.insert_erase hq
  have hnotMem : q ∉ S.erase q := Finset.notMem_erase q S
  let hcommIns :
      ∀ q₁ ∈ insert q (S.erase q), ∀ q₂ ∈ insert q (S.erase q), σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁ :=
    fun q₁ h₁ q₂ h₂ ↦ hcomm q₁ (hS ▸ h₁) q₂ (hS ▸ h₂)
  let hcommT : ∀ q₁ ∈ S.erase q, ∀ q₂ ∈ S.erase q, σ q₁ ∘ₗ σ q₂ = σ q₂ ∘ₗ σ q₁ :=
    fun q₁ h₁ q₂ h₂ ↦ hcomm q₁ (Finset.mem_of_mem_erase h₁) q₂ (Finset.mem_of_mem_erase h₂)
  have heqOp :
      multiKolyvaginDerivOp R M S σ m hcomm =
        multiKolyvaginDerivOp R M (insert q (S.erase q)) σ m hcommIns :=
    Finset.noncommProd_congr hS.symm (fun _ _ ↦ rfl)
      (pairwise_commute_kolyvaginDerivOp S σ m hcomm)
  rw [heqOp]
  have htel := LinearMap.congr_fun
    (sub_id_comp_multiKolyvaginDerivOp_insert hnotMem σ m hcommIns hpow) (z S)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply] at htel
  rw [LinearMap.sub_apply, htel, hnorm]
  have hPcomm := LinearMap.congr_fun
    (end_comp_multiKolyvaginDerivOp_comm (S.erase q) σ m hcommT Pq hPq) (z (S.erase q))
  simp only [LinearMap.comp_apply] at hPcomm
  rw [← hPcomm]
  rcases hdvd with ⟨k, hk⟩
  rcases (mem_smulSubmodule_iff ((p : R) ^ r) _).mp hcong with ⟨w, hw⟩
  rw [hk, ← hw, mem_smulSubmodule_iff]
  refine ⟨(k : R) • multiKolyvaginDerivOp R M (S.erase q) σ m hcommT (z S) - w, ?_⟩
  rw [smul_sub, smul_smul, Nat.cast_mul, Nat.cast_pow]

end MultiPrimeOperators

/-! ### 2. Finite-Singular Local Comparison and Poitou-Tate Reciprocity -/

/-- Local finite-singular comparison and Tate duality configuration at a prime $\ell$, packaging
the local short exact sequence $0 \to H_{\mathrm{fin}} \to H_{\mathrm{loc}} \to H_{\mathrm{sing}}
\to 0$, Kolyvagin's finite-singular map $\phi^{\mathrm{fs}} : H_{\mathrm{fin}} \to
H_{\mathrm{sing}}$, and a local Tate pairing orthogonal on $H_{\mathrm{fin}} \times
H_{\mathrm{fin}}^*$. -/
structure FiniteSingularPrime (R : Type u) [CommRing R] (Hloc : Type v) [AddCommGroup Hloc]
    [Module R Hloc] (HlocDual : Type w) [AddCommGroup HlocDual] [Module R HlocDual]
    (Hsing : Type z) [AddCommGroup Hsing] [Module R Hsing] (A : Type t) [AddCommGroup A]
    [Module R A] where
  /-- Unramified (finite) local $R$-submodule $H_{\mathrm{fin}} \le H_{\mathrm{loc}}$. -/
  finSubmod : Submodule R Hloc
  /-- Dual unramified (finite) local $R$-submodule $H_{\mathrm{fin}}^* \le H_{\mathrm{loc}}^*$. -/
  finDualSubmod : Submodule R HlocDual
  /-- Singular local projection $\partial_{\mathrm{sing}} : H_{\mathrm{loc}} \to H_{\mathrm{sing}}$.
  -/
  singMap : Hloc →ₗ[R] Hsing
  /-- Exactness $\ker(\partial_{\mathrm{sing}}) = H_{\mathrm{fin}}$. -/
  ker_singMap : LinearMap.ker singMap = finSubmod
  /-- Surjectivity of $\partial_{\mathrm{sing}} : H_{\mathrm{loc}} \to H_{\mathrm{sing}}$. -/
  surj_singMap : Function.Surjective singMap
  /-- Kolyvagin finite-singular comparison homomorphism $\phi^{\mathrm{fs}} : H_{\mathrm{fin}} \to
  H_{\mathrm{sing}}$. -/
  finSingMap : finSubmod →ₗ[R] Hsing
  /-- Local Tate $R$-bilinear pairing $\langle \cdot, \cdot \rangle_\ell : H_{\mathrm{loc}} \to
  H_{\mathrm{loc}}^* \to A$. -/
  localPairing : Hloc →ₗ[R] HlocDual →ₗ[R] A
  /-- Local Tate orthogonality of $H_{\mathrm{fin}}$ and $H_{\mathrm{fin}}^*$. -/
  fin_orthogonal : ∀ x ∈ finSubmod, ∀ y ∈ finDualSubmod, localPairing x y = 0

section FiniteSingularAPI

variable {R : Type u} [CommRing R] {Hloc : Type v} [AddCommGroup Hloc] [Module R Hloc]
  {HlocDual : Type w} [AddCommGroup HlocDual] [Module R HlocDual]
  {Hsing : Type z} [AddCommGroup Hsing] [Module R Hsing]
  {A : Type t} [AddCommGroup A] [Module R A]
  (P : FiniteSingularPrime R Hloc HlocDual Hsing A)

/-- The singular projection vanishes on $x \in H_{\mathrm{loc}}$ iff $x \in H_{\mathrm{fin}}$. -/
lemma FiniteSingularPrime.singMap_eq_zero_iff (x : Hloc) :
    P.singMap x = 0 ↔ x ∈ P.finSubmod := by
  rw [← P.ker_singMap, LinearMap.mem_ker]

/-- Canonical $R$-linear isomorphism $H_{\mathrm{loc}} / H_{\mathrm{fin}} \simeq_R
H_{\mathrm{sing}}$ induced by $\partial_{\mathrm{sing}}$. -/
noncomputable def FiniteSingularPrime.quotFinEquivSing : (Hloc ⧸ P.finSubmod) ≃ₗ[R] Hsing :=
  (Submodule.quotEquivOfEq P.finSubmod (LinearMap.ker P.singMap) P.ker_singMap.symm).trans
    (LinearMap.quotKerEquivOfSurjective P.singMap P.surj_singMap)

/-- Evaluation of `quotFinEquivSing` on a coset `[x]` recovers `P.singMap x`. -/
lemma FiniteSingularPrime.quotFinEquivSing_mk (x : Hloc) :
    P.quotFinEquivSing (Submodule.Quotient.mk x) = P.singMap x := rfl

/-- Quotient pairing $(H_{\mathrm{loc}} / H_{\mathrm{fin}}) \to H_{\mathrm{fin}}^* \to A$ factored
through `Submodule.liftQ`. -/
def FiniteSingularPrime.quotFinPairing : (Hloc ⧸ P.finSubmod) →ₗ[R] P.finDualSubmod →ₗ[R] A :=
  P.finSubmod.liftQ (P.localPairing.flip.domRestrict P.finDualSubmod).flip fun x hx ↦ by
    ext ⟨y, hy⟩
    exact P.fin_orthogonal x hx y hy

/-- Induced singular-to-finite-dual local Tate pairing
$\langle \cdot, \cdot \rangle_{\mathrm{sing},\ell} : H_{\mathrm{sing}} \to H_{\mathrm{fin}}^* \to
A$. -/
noncomputable def FiniteSingularPrime.singFinDualPairing : Hsing →ₗ[R] P.finDualSubmod →ₗ[R] A :=
  P.quotFinPairing ∘ₗ P.quotFinEquivSing.symm.toLinearMap

/-- Fundamental compatibility $\langle \partial_{\mathrm{sing}}(x), y \rangle_{\mathrm{sing},\ell}
= \langle x, y \rangle_\ell$ for all $x \in H_{\mathrm{loc}}$ and $y \in H_{\mathrm{fin}}^*$. -/
theorem FiniteSingularPrime.singFinDualPairing_singMap (x : Hloc) (y : P.finDualSubmod) :
    P.singFinDualPairing (P.singMap x) y = P.localPairing x (y : HlocDual) := by
  rw [← P.quotFinEquivSing_mk x]
  simp only [FiniteSingularPrime.singFinDualPairing, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- Left non-degeneracy of `singFinDualPairing` whenever $H_{\mathrm{fin}}$ is the exact left
orthogonal complement of $H_{\mathrm{fin}}^*$. -/
theorem FiniteSingularPrime.singFinDualPairing_eq_zero_left_iff
    (hleft : ∀ x : Hloc, (∀ y ∈ P.finDualSubmod, P.localPairing x y = 0) → x ∈ P.finSubmod)
    (z : Hsing) :
    (∀ y : P.finDualSubmod, P.singFinDualPairing z y = 0) ↔ z = 0 := by
  constructor
  · intro hz
    rcases P.surj_singMap z with ⟨x, rfl⟩
    refine (P.singMap_eq_zero_iff x).mpr (hleft x fun y hy ↦ ?_)
    have hzy := hz ⟨y, hy⟩
    rwa [P.singFinDualPairing_singMap] at hzy
  · rintro rfl y
    simp

/-- Right non-degeneracy of `singFinDualPairing` whenever the ambient local Tate pairing is
right-separating on $H_{\mathrm{loc}}$. -/
theorem FiniteSingularPrime.singFinDualPairing_eq_zero_right_iff
    (hright : ∀ y : HlocDual, (∀ x : Hloc, P.localPairing x y = 0) → y = 0)
    (y : P.finDualSubmod) :
    (∀ z : Hsing, P.singFinDualPairing z y = 0) ↔ y = 0 := by
  constructor
  · intro hy
    ext
    refine hright (y : HlocDual) fun x ↦ ?_
    rw [← P.singFinDualPairing_singMap x y]
    exact hy (P.singMap x)
  · rintro rfl z
    simp

/-- Kolyvagin's local comparison pairing formula: if $\partial_{\mathrm{sing}}(x_\ell) = u \cdot
\phi^{\mathrm{fs}}(x_1)$ for $x_1 \in H_{\mathrm{fin}}$, then $\langle x_\ell, y \rangle_\ell = u
\cdot \langle \phi^{\mathrm{fs}}(x_1), y \rangle_{\mathrm{sing},\ell}$. -/
theorem FiniteSingularPrime.kolyvagin_local_comparison (xℓ : Hloc) (x₁ : P.finSubmod) (u : R)
    (hcomp : P.singMap xℓ = u • P.finSingMap x₁) (y : P.finDualSubmod) :
    P.localPairing xℓ (y : HlocDual) = u • P.singFinDualPairing (P.finSingMap x₁) y := by
  rw [← P.singFinDualPairing_singMap, hcomp, map_smul, LinearMap.smul_apply]

end FiniteSingularAPI

section PoitouTateReductions

variable {R : Type u} [CommRing R] {V : Type v}
  {Hloc : V → Type w} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  {HlocDual : V → Type z} [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  {A : Type t} [AddCommGroup A] [Module R A]
  {Hglob HglobDual : Type*} [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]

/-- Global Poitou-Tate reciprocity reduction to a finite set $S$ of places. -/
theorem poitouTate_sum_finset_eq_zero (Hfin : ∀ v : V, Submodule R (Hloc v))
    (HfinDual : ∀ v : V, Submodule R (HlocDual v)) (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A)
    (horth : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, B v x y = 0)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (hrec : ∀ κ : Hglob, ∀ s : HglobDual, ∑ᶠ v : V, B v (loc v κ) (locDual v s) = 0)
    (S : Finset V) {κ : Hglob} (hκ : ∀ v : V, v ∉ S → loc v κ ∈ Hfin v)
    {s : HglobDual} (hs : ∀ v : V, locDual v s ∈ HfinDual v) :
    ∑ v ∈ S, B v (loc v κ) (locDual v s) = 0 := by
  have hsupp : Function.support (fun v : V ↦ B v (loc v κ) (locDual v s)) ⊆ (S : Set V) := by
    intro v hv
    by_contra hvS
    exact Function.mem_support.mp hv (horth v (loc v κ) (hκ v hvS) (locDual v s) (hs v))
  rw [← finsum_eq_sum_of_support_subset _ hsupp]
  exact hrec κ s

/-- Single-place Poitou-Tate local annihilation when $\kappa_\ell$ is locally finite outside
$\{\ell\}$. -/
theorem poitouTate_single_prime_eq_zero (Hfin : ∀ v : V, Submodule R (Hloc v))
    (HfinDual : ∀ v : V, Submodule R (HlocDual v)) (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A)
    (horth : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, B v x y = 0)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (hrec : ∀ κ : Hglob, ∀ s : HglobDual, ∑ᶠ v : V, B v (loc v κ) (locDual v s) = 0)
    (ℓ : V) {κℓ : Hglob} (hκ : ∀ v : V, v ≠ ℓ → loc v κℓ ∈ Hfin v)
    {s : HglobDual} (hs : ∀ v : V, locDual v s ∈ HfinDual v) :
    B ℓ (loc ℓ κℓ) (locDual ℓ s) = 0 := by
  classical
  have hsum := poitouTate_sum_finset_eq_zero Hfin HfinDual B horth loc locDual hrec {ℓ}
    (fun v hv ↦ hκ v (Finset.notMem_singleton.mp hv)) hs
  simpa only [Finset.sum_singleton] using hsum

/-- One-prime Kolyvagin singular annihilation:
$\langle \partial_{\mathrm{sing},\ell}(\mathrm{loc}_\ell(\kappa_\ell)), \mathrm{loc}_\ell^*(s)
\rangle_{\mathrm{sing},\ell} = 0$. -/
theorem poitouTate_single_prime_singular_eq_zero (Hfin : ∀ v : V, Submodule R (Hloc v))
    (HfinDual : ∀ v : V, Submodule R (HlocDual v)) (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A)
    (horth : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, B v x y = 0)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (hrec : ∀ κ : Hglob, ∀ s : HglobDual, ∑ᶠ v : V, B v (loc v κ) (locDual v s) = 0)
    (ℓ : V) {Hsing : Type*} [AddCommGroup Hsing] [Module R Hsing]
    (Pℓ : FiniteSingularPrime R (Hloc ℓ) (HlocDual ℓ) Hsing A)
    (hBℓ : Pℓ.localPairing = B ℓ) (hDualℓ : Pℓ.finDualSubmod = HfinDual ℓ)
    {κℓ : Hglob} (hκ : ∀ v : V, v ≠ ℓ → loc v κℓ ∈ Hfin v)
    {s : HglobDual} (hs : ∀ v : V, locDual v s ∈ HfinDual v) :
    Pℓ.singFinDualPairing (Pℓ.singMap (loc ℓ κℓ)) ⟨locDual ℓ s, hDualℓ ▸ hs ℓ⟩ = 0 := by
  rw [Pℓ.singFinDualPairing_singMap, hBℓ]
  exact poitouTate_single_prime_eq_zero Hfin HfinDual B horth loc locDual hrec ℓ hκ hs

/-- Two-place $(p, \ell)$ Poitou-Tate reciprocity transfer when $p \ne \ell$. -/
theorem poitouTate_two_place_reciprocity_transfer (Hfin : ∀ v : V, Submodule R (Hloc v))
    (HfinDual : ∀ v : V, Submodule R (HlocDual v)) (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A)
    (horth : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, B v x y = 0)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (hrec : ∀ κ : Hglob, ∀ s : HglobDual, ∑ᶠ v : V, B v (loc v κ) (locDual v s) = 0)
    {p ℓ : V} (hpℓ : p ≠ ℓ) {κℓ : Hglob} (hκ : ∀ v : V, v ≠ p → v ≠ ℓ → loc v κℓ ∈ Hfin v)
    {s : HglobDual} (hs : ∀ v : V, locDual v s ∈ HfinDual v) :
    B p (loc p κℓ) (locDual p s) + B ℓ (loc ℓ κℓ) (locDual ℓ s) = 0 := by
  classical
  have hsum := poitouTate_sum_finset_eq_zero Hfin HfinDual B horth loc locDual hrec {p, ℓ}
    (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hκ v hv.1 hv.2) hs
  rwa [Finset.sum_pair hpℓ] at hsum

/-- Two-place $(p, \ell)$ singular reciprocity transfer when $p \ne \ell$. -/
theorem poitouTate_two_place_singular_transfer (Hfin : ∀ v : V, Submodule R (Hloc v))
    (HfinDual : ∀ v : V, Submodule R (HlocDual v)) (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A)
    (horth : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, B v x y = 0)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (hrec : ∀ κ : Hglob, ∀ s : HglobDual, ∑ᶠ v : V, B v (loc v κ) (locDual v s) = 0)
    {p ℓ : V} (hpℓ : p ≠ ℓ) {HsingP HsingL : Type*} [AddCommGroup HsingP] [Module R HsingP]
    [AddCommGroup HsingL] [Module R HsingL]
    (Pp : FiniteSingularPrime R (Hloc p) (HlocDual p) HsingP A)
    (Pℓ : FiniteSingularPrime R (Hloc ℓ) (HlocDual ℓ) HsingL A)
    (hBp : Pp.localPairing = B p) (hDualP : Pp.finDualSubmod = HfinDual p)
    (hBℓ : Pℓ.localPairing = B ℓ) (hDualL : Pℓ.finDualSubmod = HfinDual ℓ)
    {κℓ : Hglob} (hκ : ∀ v : V, v ≠ p → v ≠ ℓ → loc v κℓ ∈ Hfin v)
    {s : HglobDual} (hs : ∀ v : V, locDual v s ∈ HfinDual v) :
    Pp.singFinDualPairing (Pp.singMap (loc p κℓ)) ⟨locDual p s, hDualP ▸ hs p⟩ =
      -Pℓ.singFinDualPairing (Pℓ.singMap (loc ℓ κℓ)) ⟨locDual ℓ s, hDualL ▸ hs ℓ⟩ := by
  rw [Pp.singFinDualPairing_singMap, Pℓ.singFinDualPairing_singMap, hBp, hBℓ]
  exact eq_neg_of_add_eq_zero_left
    (poitouTate_two_place_reciprocity_transfer Hfin HfinDual B horth loc locDual hrec hpℓ hκ hs)

end PoitouTateReductions

/-! ### 3. Inductive Euler-Kolyvagin Selmer Annihilation and Valuation Bounds -/

/-- Global Euler-Kolyvagin Selmer duality configuration over a commutative ring $R$ and set of
places $V$ with distinguished place $p_0 \in V$, packaging local modules and orthogonal finite
submodules, global localizations satisfying Poitou-Tate global reciprocity, and a base
Euler-system class $z_1$ locally finite outside $p_0$. -/
structure EulerKolyvaginBound (R : Type u) [CommRing R] (V : Type v) (p₀ : V)
    (Hloc : V → Type w) [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
    (HlocDual : V → Type z) [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
    (A : Type t) [AddCommGroup A] [Module R A]
    (Hglob HglobDual : Type*) [AddCommGroup Hglob] [Module R Hglob]
    [AddCommGroup HglobDual] [Module R HglobDual] where
  /-- Unramified (finite) local $R$-submodule $H_{\mathrm{fin}}(v) \le H_{\mathrm{loc}}(v)$. -/
  Hfin : ∀ v : V, Submodule R (Hloc v)
  /-- Dual unramified (finite) local $R$-submodule $H_{\mathrm{fin}}^*(v) \le
  H_{\mathrm{loc}}^*(v)$. -/
  HfinDual : ∀ v : V, Submodule R (HlocDual v)
  /-- Local Tate $R$-bilinear pairing $\langle \cdot, \cdot \rangle_v : H_{\mathrm{loc}}(v) \to
  H_{\mathrm{loc}}^*(v) \to A$. -/
  localPairing : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] A
  /-- Local Tate orthogonality of $H_{\mathrm{fin}}(v)$ and $H_{\mathrm{fin}}^*(v)$. -/
  fin_orthogonal : ∀ v : V, ∀ x ∈ Hfin v, ∀ y ∈ HfinDual v, localPairing v x y = 0
  /-- Global-to-local restriction homomorphism $\mathrm{loc}_v : H_{\mathrm{glob}} \to
  H_{\mathrm{loc}}(v)$. -/
  loc : ∀ v : V, Hglob →ₗ[R] Hloc v
  /-- Dual global-to-local restriction homomorphism $\mathrm{loc}_v^* : H_{\mathrm{glob}}^* \to
  H_{\mathrm{loc}}^*(v)$. -/
  locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v
  /-- Poitou-Tate global reciprocity law $\sum_{v \in V} \langle \mathrm{loc}_v(x),
  \mathrm{loc}_v^*(y) \rangle_v = 0$. -/
  global_reciprocity :
    ∀ x : Hglob, ∀ y : HglobDual, ∑ᶠ v : V, localPairing v (loc v x) (locDual v y) = 0
  /-- Base Euler-system global class $z_1 \in H_{\mathrm{glob}}$. -/
  baseClass : Hglob
  /-- Unramifiedness of $z_1$ outside $p_0$: $\mathrm{loc}_v(z_1) \in H_{\mathrm{fin}}(v)$ for all
  $v \ne p_0$. -/
  baseClass_unramified_outside_p : ∀ v : V, v ≠ p₀ → loc v baseClass ∈ Hfin v

section EulerKolyvaginTheory

variable {R : Type u} [CommRing R] {V : Type v} {p₀ : V}
  {Hloc : V → Type w} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  {HlocDual : V → Type z} [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  {A : Type t} [AddCommGroup A] [Module R A]
  {Hglob HglobDual : Type*} [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  (B : EulerKolyvaginBound R V p₀ Hloc HlocDual A Hglob HglobDual)

/-- Primal Selmer $R$-submodule $\mathrm{Sel}(\mathcal{B}) \le H_{\mathrm{glob}}$. -/
def EulerKolyvaginBound.selmerSubmodule : Submodule R Hglob :=
  ⨅ v : V, (B.Hfin v).comap (B.loc v)

/-- Dual Selmer $R$-submodule $\mathrm{Sel}^*(\mathcal{B}) \le H_{\mathrm{glob}}^*$. -/
def EulerKolyvaginBound.dualSelmerSubmodule : Submodule R HglobDual :=
  ⨅ v : V, (B.HfinDual v).comap (B.locDual v)

/-- Relaxed primal Selmer $R$-submodule $\mathrm{Sel}^S(\mathcal{B})$ outside $S \subseteq V$. -/
def EulerKolyvaginBound.relaxedSelmerSubmodule (S : Finset V) : Submodule R Hglob :=
  ⨅ (v : V) (_ : v ∉ S), (B.Hfin v).comap (B.loc v)

/-- Strict-at-$p_0$ dual Selmer $R$-submodule $\mathrm{Sel}^*_{p_0}(\mathcal{B})$. -/
def EulerKolyvaginBound.strictDualSelmerAtP : Submodule R HglobDual :=
  B.dualSelmerSubmodule ⊓ LinearMap.ker (B.locDual p₀)

/-- Membership in `selmerSubmodule` unfolds pointwise across all places $v \in V$. -/
lemma EulerKolyvaginBound.mem_selmerSubmodule_iff (x : Hglob) :
    x ∈ B.selmerSubmodule ↔ ∀ v : V, B.loc v x ∈ B.Hfin v := by
  simp [EulerKolyvaginBound.selmerSubmodule, Submodule.mem_iInf]

/-- Membership in `dualSelmerSubmodule` unfolds pointwise across all places $v \in V$. -/
lemma EulerKolyvaginBound.mem_dualSelmerSubmodule_iff (s : HglobDual) :
    s ∈ B.dualSelmerSubmodule ↔ ∀ v : V, B.locDual v s ∈ B.HfinDual v := by
  simp [EulerKolyvaginBound.dualSelmerSubmodule, Submodule.mem_iInf]

/-- Membership in `relaxedSelmerSubmodule S` unfolds to local finiteness outside $S$. -/
lemma EulerKolyvaginBound.mem_relaxedSelmerSubmodule_iff (S : Finset V) (x : Hglob) :
    x ∈ B.relaxedSelmerSubmodule S ↔ ∀ v : V, v ∉ S → B.loc v x ∈ B.Hfin v := by
  simp [EulerKolyvaginBound.relaxedSelmerSubmodule, Submodule.mem_iInf]

/-- Membership in `strictDualSelmerAtP` holds iff $s \in \mathrm{Sel}^*$ and $\mathrm{loc}_{p_0}^*
s = 0$. -/
lemma EulerKolyvaginBound.mem_strictDualSelmerAtP_iff (s : HglobDual) :
    s ∈ B.strictDualSelmerAtP ↔ s ∈ B.dualSelmerSubmodule ∧ B.locDual p₀ s = 0 := Iff.rfl

/-- Restricted $p_0$-localization homomorphism $\mathrm{Sel}^*(\mathcal{B}) \to
H_{\mathrm{fin}}^*(p_0)$. -/
def EulerKolyvaginBound.dualLocAtP : B.dualSelmerSubmodule →ₗ[R] B.HfinDual p₀ where
  toFun s := ⟨B.locDual p₀ (s : HglobDual), (B.mem_dualSelmerSubmodule_iff s).mp s.2 p₀⟩
  map_add' s₁ s₂ := Subtype.ext (map_add (B.locDual p₀) s₁.1 s₂.1)
  map_smul' c s := Subtype.ext (map_smul (B.locDual p₀) c s.1)

/-- Kernel characterization of `dualLocAtP` via `strictDualSelmerAtP`. -/
lemma EulerKolyvaginBound.dualLocAtP_eq_zero_iff (s : B.dualSelmerSubmodule) :
    B.dualLocAtP s = 0 ↔ (s : HglobDual) ∈ B.strictDualSelmerAtP := by
  rw [EulerKolyvaginBound.mem_strictDualSelmerAtP_iff]
  exact ⟨fun hs ↦ ⟨s.2, congrArg Subtype.val hs⟩, fun ⟨_, hs0⟩ ↦ Subtype.ext hs0⟩

/-- Finite-set Poitou-Tate annihilation on `relaxedSelmerSubmodule S`. -/
lemma EulerKolyvaginBound.poitouTate_relaxed_pairing_eq_zero (S : Finset V) {κ : Hglob}
    (hκ : κ ∈ B.relaxedSelmerSubmodule S) {s : HglobDual} (hs : s ∈ B.dualSelmerSubmodule) :
    ∑ v ∈ S, B.localPairing v (B.loc v κ) (B.locDual v s) = 0 :=
  poitouTate_sum_finset_eq_zero B.Hfin B.HfinDual B.localPairing B.fin_orthogonal B.loc B.locDual
    B.global_reciprocity S ((B.mem_relaxedSelmerSubmodule_iff S κ).mp hκ)
    ((B.mem_dualSelmerSubmodule_iff s).mp hs)

/-- Chebotarev-Kolyvagin elimination of strict-at-$p_0$ dual Selmer classes. -/
theorem EulerKolyvaginBound.strictDualSelmerAtP_eq_bot_of_kolyvagin_detection
    (hdetect : ∀ s ∈ B.strictDualSelmerAtP, s ≠ 0 → ∃ ℓ : V, ℓ ≠ p₀ ∧ ∃ κℓ : Hglob,
      (∀ v : V, v ≠ p₀ → v ≠ ℓ → B.loc v κℓ ∈ B.Hfin v) ∧
        B.localPairing ℓ (B.loc ℓ κℓ) (B.locDual ℓ s) ≠ 0) :
    B.strictDualSelmerAtP = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  by_contra hs0
  rcases hdetect s hs hs0 with ⟨ℓ, hℓp, κℓ, hκ, hpair⟩
  rcases (B.mem_strictDualSelmerAtP_iff s).mp hs with ⟨hsSel, hsloc0⟩
  have htwo := poitouTate_two_place_reciprocity_transfer B.Hfin B.HfinDual B.localPairing
    B.fin_orthogonal B.loc B.locDual B.global_reciprocity hℓp.symm hκ
    ((B.mem_dualSelmerSubmodule_iff s).mp hsSel)
  rw [hsloc0, map_zero, zero_add] at htwo
  exact hpair htwo

/-- Chebotarev-Kolyvagin injectivity of `dualLocAtP` from auxiliary-prime detection. -/
theorem EulerKolyvaginBound.dualLocAtP_injective_of_kolyvagin_detection
    (hdetect : ∀ s ∈ B.strictDualSelmerAtP, s ≠ 0 → ∃ ℓ : V, ℓ ≠ p₀ ∧ ∃ κℓ : Hglob,
      (∀ v : V, v ≠ p₀ → v ≠ ℓ → B.loc v κℓ ∈ B.Hfin v) ∧
        B.localPairing ℓ (B.loc ℓ κℓ) (B.locDual ℓ s) ≠ 0) :
    Function.Injective B.dualLocAtP := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro s hs
  rw [LinearMap.mem_ker, B.dualLocAtP_eq_zero_iff,
    B.strictDualSelmerAtP_eq_bot_of_kolyvagin_detection hdetect, Submodule.mem_bot] at hs
  exact Subtype.ext hs

/-- Base-step Poitou-Tate local annihilation $\langle \mathrm{loc}_{p_0}(z_1),
\mathrm{loc}_{p_0}^*(s) \rangle_{p_0} = 0$ for all $s \in \mathrm{Sel}^*(\mathcal{B})$. -/
theorem EulerKolyvaginBound.baseClass_localPairing_eq_zero {s : HglobDual}
    (hs : s ∈ B.dualSelmerSubmodule) :
    B.localPairing p₀ (B.loc p₀ B.baseClass) (B.locDual p₀ s) = 0 :=
  poitouTate_single_prime_eq_zero B.Hfin B.HfinDual B.localPairing B.fin_orthogonal B.loc B.locDual
    B.global_reciprocity p₀ B.baseClass_unramified_outside_p
    ((B.mem_dualSelmerSubmodule_iff s).mp hs)

/-- Base-step integral Selmer exponent bound $p^t \cdot s = 0$ on `dualSelmerSubmodule`. -/
theorem EulerKolyvaginBound.pow_smul_dualSelmer_eq_zero {p t : ℕ}
    (hdefect : ∀ y ∈ B.HfinDual p₀,
      B.localPairing p₀ (B.loc p₀ B.baseClass) y = 0 → (p ^ t : ℕ) • y = 0)
    (hinj : Function.Injective B.dualLocAtP) {s : HglobDual} (hs : s ∈ B.dualSelmerSubmodule) :
    (p ^ t : ℕ) • s = 0 := by
  have hy : B.locDual p₀ s ∈ B.HfinDual p₀ := (B.mem_dualSelmerSubmodule_iff s).mp hs p₀
  have hkill : (p ^ t : ℕ) • B.locDual p₀ s = 0 :=
    hdefect (B.locDual p₀ s) hy (B.baseClass_localPairing_eq_zero hs)
  let st : B.dualSelmerSubmodule :=
    ⟨(p ^ t : ℕ) • s, B.dualSelmerSubmodule.toAddSubmonoid.nsmul_mem hs (p ^ t)⟩
  have hst0 : B.dualLocAtP st = 0 := by
    ext
    change B.locDual p₀ ((p ^ t : ℕ) • s) = 0
    rwa [map_nsmul]
  exact congrArg Subtype.val (hinj (hst0.trans (map_zero B.dualLocAtP).symm))

/-- Combined Chebotarev-Kolyvagin detection and base-step $p^t$-annihilation. -/
theorem EulerKolyvaginBound.pow_smul_dualSelmer_eq_zero_of_detection {p t : ℕ}
    (hdefect : ∀ y ∈ B.HfinDual p₀,
      B.localPairing p₀ (B.loc p₀ B.baseClass) y = 0 → (p ^ t : ℕ) • y = 0)
    (hdetect : ∀ s ∈ B.strictDualSelmerAtP, s ≠ 0 → ∃ ℓ : V, ℓ ≠ p₀ ∧ ∃ κℓ : Hglob,
      (∀ v : V, v ≠ p₀ → v ≠ ℓ → B.loc v κℓ ∈ B.Hfin v) ∧
        B.localPairing ℓ (B.loc ℓ κℓ) (B.locDual ℓ s) ≠ 0)
    {s : HglobDual} (hs : s ∈ B.dualSelmerSubmodule) :
    (p ^ t : ℕ) • s = 0 :=
  B.pow_smul_dualSelmer_eq_zero hdefect (B.dualLocAtP_injective_of_kolyvagin_detection hdetect) hs

/-- Rank-one local dual generator criterion for $p^t$-annihilation on `dualSelmerSubmodule`. -/
theorem EulerKolyvaginBound.pow_smul_dualSelmer_eq_zero_of_span_generator {p t : ℕ}
    {eDual : HlocDual p₀} (hspan : Submodule.span R {eDual} = B.HfinDual p₀)
    (hval : ∀ c : R, c • B.localPairing p₀ (B.loc p₀ B.baseClass) eDual = 0 →
      ((p ^ t : ℕ) : R) * c = 0)
    (hinj : Function.Injective B.dualLocAtP) {s : HglobDual} (hs : s ∈ B.dualSelmerSubmodule) :
    (p ^ t : ℕ) • s = 0 := by
  refine B.pow_smul_dualSelmer_eq_zero (fun y hy h0 ↦ ?_) hinj hs
  rw [← hspan, Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  rw [map_smul] at h0
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, hval c h0, zero_smul]

end EulerKolyvaginTheory

section RationalRankZeroBound

variable {E : Type u} [Field E] {V : Type v} {p₀ : V}
  {Hloc : V → Type w} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module E (Hloc v)]
  {HlocDual : V → Type z} [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module E (HlocDual v)]
  {A : Type t} [AddCommGroup A] [Module E A]
  {Hglob HglobDual : Type*} [AddCommGroup Hglob] [Module E Hglob]
  [AddCommGroup HglobDual] [Module E HglobDual]

/-- Rational rank-zero Selmer vanishing over a field $E$: if $H_{\mathrm{fin}}^*(p_0) = E \cdot
e^*$ is spanned by $e^*$ with $\langle \mathrm{loc}_{p_0}(z_1), e^* \rangle_{p_0} \ne 0$ and
`dualLocAtP` is injective, then $\mathrm{Sel}^*(\mathcal{B}) = \bot$. -/
theorem EulerKolyvaginBound.dualSelmer_eq_bot_of_field
    (B : EulerKolyvaginBound E V p₀ Hloc HlocDual A Hglob HglobDual)
    {eDual : HlocDual p₀} (hspan : Submodule.span E {eDual} = B.HfinDual p₀)
    (hnonvan : B.localPairing p₀ (B.loc p₀ B.baseClass) eDual ≠ 0)
    (hinj : Function.Injective B.dualLocAtP) :
    B.dualSelmerSubmodule = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  have h1 : (1 : ℕ) • s = 0 := by
    refine B.pow_smul_dualSelmer_eq_zero_of_span_generator (p := 1) (t := 1) hspan (fun c hc ↦ ?_)
      hinj hs
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      apply hnonvan
      rw [← inv_smul_smul₀ hc0 (B.localPairing p₀ (B.loc p₀ B.baseClass) eDual), hc, smul_zero]
  simpa only [one_nsmul] using h1

end RationalRankZeroBound

/-! ### Multi-Step Kolyvagin Prime-Chain Exponent and Cardinality Induction -/

section KolyvaginChainInduction

variable {R : Type u} [CommRing R] {H : Type v} [AddCommGroup H] [Module R H]

/-- Inductive Kolyvagin prime-chain exponent bound: if $S_k = \bot$ and $p^{t_i} \cdot S_i
\subseteq S_{i+1}$ for each $0 \le i < k$, then $p^{\sum_{i=0}^{k-1} t_i} \cdot s = 0$ for every
$s \in S_0$. -/
theorem kolyvagin_chain_exponent_bound (p : ℕ) :
    ∀ (k : ℕ) (S : ℕ → Submodule R H) (t : ℕ → ℕ),
      S k = ⊥ →
      (∀ i < k, ∀ s ∈ S i, (p ^ t i : ℕ) • s ∈ S (i + 1)) →
      ∀ s ∈ S 0, (p ^ (∑ i ∈ Finset.range k, t i) : ℕ) • s = 0
  | 0, S, _, hSk, _, s, hs0 => by
      rw [hSk, Submodule.mem_bot] at hs0
      simp [hs0]
  | k + 1, S, t, hSk, hstep, s, hs0 => by
      have hs1 : (p ^ t 0 : ℕ) • s ∈ S 1 := hstep 0 (Nat.zero_lt_succ k) s hs0
      have ih := kolyvagin_chain_exponent_bound p k (fun j ↦ S (j + 1)) (fun j ↦ t (j + 1)) hSk
        (fun j hj x hx ↦ hstep (j + 1) (Nat.succ_lt_succ hj) x hx) ((p ^ t 0 : ℕ) • s) hs1
      rw [Finset.sum_range_succ', add_comm, pow_add, mul_nsmul]
      exact ih

/-- Telescoping of Kolyvagin valuation drops along $r_0 \ge r_1 \ge \dots \ge r_k$:
$\sum_{i=0}^{k-1} (r_i - r_{i+1}) = r_0 - r_k$. -/
theorem kolyvagin_valuation_drop_telescope :
    ∀ (k : ℕ) (r : ℕ → ℕ),
      (∀ i < k, r (i + 1) ≤ r i) →
      ∑ i ∈ Finset.range k, (r i - r (i + 1)) = r 0 - r k
  | 0, _, _ => by simp
  | k + 1, r, hmono => by
      rw [Finset.sum_range_succ, kolyvagin_valuation_drop_telescope k r
        (fun i hi ↦ hmono i (Nat.lt_succ_of_lt hi))]
      have h0k : r k ≤ r 0 := by
        clear kolyvagin_valuation_drop_telescope
        induction k with
        | zero => exact le_rfl
        | succ m ihm =>
            exact le_trans (hmono m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
              (ihm fun i hi ↦ hmono i (Nat.lt_succ_of_lt hi))
      have hkk1 : r (k + 1) ≤ r k := hmono k (Nat.lt_succ_self k)
      omega

/-- Kolyvagin prime-chain annihilation by the base Euler-system index $r_0$: every $s \in S_0$
satisfies both $p^{r_0 - r_k} \cdot s = 0$ and $p^{r_0} \cdot s = 0$. -/
theorem kolyvagin_chain_annihilates_by_base_index (p k : ℕ) (S : ℕ → Submodule R H) (r : ℕ → ℕ)
    (hSk : S k = ⊥) (hmono : ∀ i < k, r (i + 1) ≤ r i)
    (hstep : ∀ i < k, ∀ s ∈ S i, (p ^ (r i - r (i + 1)) : ℕ) • s ∈ S (i + 1))
    {s : H} (hs0 : s ∈ S 0) :
    (p ^ (r 0 - r k) : ℕ) • s = 0 ∧ (p ^ r 0 : ℕ) • s = 0 := by
  have hexp := kolyvagin_chain_exponent_bound p k S (fun i ↦ r i - r (i + 1)) hSk hstep s hs0
  rw [kolyvagin_valuation_drop_telescope k r hmono] at hexp
  refine ⟨hexp, ?_⟩
  have hsplit : r 0 = (r 0 - r k) + (r 0 - (r 0 - r k)) := by omega
  rw [hsplit, pow_add, mul_nsmul, hexp, nsmul_zero]

private lemma card_comap_subtype_eq {A B : Submodule R H} (hBA : B ≤ A) :
    Nat.card ↥(B.comap A.subtype) = Nat.card ↥B :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hBA y.2⟩, y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Rubin's inductive Selmer cardinality bound: if $S_0$ is finite and $[S_i : S_{i+1}] \le
p^{t_i}$ down to $S_k = \bot$, then $|S_0| \le p^{\sum_{i=0}^{k-1} t_i}$. -/
theorem kolyvagin_chain_card_bound (p : ℕ) :
    ∀ (k : ℕ) (S : ℕ → Submodule R H) (t : ℕ → ℕ),
      [Finite ↥(S 0)] →
      S k = ⊥ →
      (∀ i < k, S (i + 1) ≤ S i) →
      (∀ i < k, ((S (i + 1)).comap (S i).subtype).toAddSubgroup.index ≤ p ^ t i) →
      Nat.card ↥(S 0) ≤ p ^ (∑ i ∈ Finset.range k, t i)
  | 0, S, _, _, hSk, _, _ => by
      rw [hSk]
      simp
  | k + 1, S, t, _, hSk, hnest, hidx => by
      have h10 : S 1 ≤ S 0 := hnest 0 (Nat.zero_lt_succ k)
      let _ : Finite ↥(S 1) := Finite.of_injective (Set.inclusion h10) (Set.inclusion_injective h10)
      have ih := kolyvagin_chain_card_bound p k (fun j ↦ S (j + 1)) (fun j ↦ t (j + 1)) hSk
        (fun j hj ↦ hnest (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj ↦ hidx (j + 1) (Nat.succ_lt_succ hj))
      have hlagrange := AddSubgroup.index_mul_card ((S 1).comap (S 0).subtype).toAddSubgroup
      change ((S 1).comap (S 0).subtype).toAddSubgroup.index *
        Nat.card ↥((S 1).comap (S 0).subtype) = Nat.card ↥(S 0) at hlagrange
      rw [card_comap_subtype_eq h10] at hlagrange
      rw [← hlagrange, Finset.sum_range_succ', add_comm, pow_add]
      exact Nat.mul_le_mul (hidx 0 (Nat.zero_lt_succ k)) ih

/-- Cardinality bound by the base Kolyvagin index $p^{r_0}$: $|S_0| \le p^{r_0 - r_k} \le
p^{r_0}$. -/
theorem kolyvagin_chain_card_le_pow_base_index {p : ℕ} (hp : 1 ≤ p) (k : ℕ)
    (S : ℕ → Submodule R H) (r : ℕ → ℕ) [Finite ↥(S 0)] (hSk : S k = ⊥)
    (hnest : ∀ i < k, S (i + 1) ≤ S i) (hmono : ∀ i < k, r (i + 1) ≤ r i)
    (hidx :
      ∀ i < k, ((S (i + 1)).comap (S i).subtype).toAddSubgroup.index ≤ p ^ (r i - r (i + 1))) :
    Nat.card ↥(S 0) ≤ p ^ (r 0 - r k) ∧ Nat.card ↥(S 0) ≤ p ^ r 0 := by
  have hcard := kolyvagin_chain_card_bound p k S (fun i ↦ r i - r (i + 1)) hSk hnest hidx
  rw [kolyvagin_valuation_drop_telescope k r hmono] at hcard
  exact ⟨hcard, le_trans hcard (Nat.pow_le_pow_right hp (Nat.sub_le (r 0) (r k)))⟩

end KolyvaginChainInduction

/-! ### Concrete Hyperbolic Realizations over `ZMod (p ^ r)` and `ℚ` -/

section HyperbolicRealization

/-- Canonical unimodular hyperbolic bilinear pairing $\langle (a_1, a_2), (b_1, b_2) \rangle =
a_1 b_2 + a_2 b_1$ on $R \times R$. -/
def hyperbolicPairing (R : Type u) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R where
  toFun a :=
    { toFun := fun b ↦ a.1 * b.2 + a.2 * b.1
      map_add' := fun b₁ b₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun c b ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    change (a₁.1 + a₂.1) * b.2 + (a₁.2 + a₂.2) * b.1 =
      (a₁.1 * b.2 + a₁.2 * b.1) + (a₂.1 * b.2 + a₂.2 * b.1)
    ring
  map_smul' c a := LinearMap.ext fun b ↦ by
    change (c * a.1) * b.2 + (c * a.2) * b.1 = c * (a.1 * b.2 + a.2 * b.1)
    ring

/-- Concrete `FiniteSingularPrime` on $H_{\mathrm{loc}} = H_{\mathrm{loc}}^* = R \times R$ with
$H_{\mathrm{fin}} = H_{\mathrm{fin}}^* = R \times \{0\}$, $\partial_{\mathrm{sing}}(a_1, a_2) =
a_2$, and $\phi^{\mathrm{fs}}(a_1, 0) = a_1$. -/
def hyperbolicFiniteSingularPrime (R : Type u) [CommRing R] :
    FiniteSingularPrime R (R × R) (R × R) R R where
  finSubmod := LinearMap.ker (LinearMap.snd R R R)
  finDualSubmod := LinearMap.ker (LinearMap.snd R R R)
  singMap := LinearMap.snd R R R
  ker_singMap := rfl
  surj_singMap z := ⟨(0, z), rfl⟩
  finSingMap := (LinearMap.fst R R R).domRestrict (LinearMap.ker (LinearMap.snd R R R))
  localPairing := hyperbolicPairing R
  fin_orthogonal := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at ha hb
    subst ha hb
    change a₁ * 0 + 0 * b₁ = 0
    ring

/-- Alternating $R$-bilinear pairing $(x_0, x_1), (y_0, y_1) \mapsto x_0 y_1 - x_1 y_0$ on $R^2$. -/
def skewPlanePairing (R : Type u) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R :=
  (LinearMap.proj (0 : Fin 2)).smulRight (LinearMap.proj (1 : Fin 2) : (Fin 2 → R) →ₗ[R] R) -
    (LinearMap.proj (1 : Fin 2)).smulRight (LinearMap.proj (0 : Fin 2) : (Fin 2 → R) →ₗ[R] R)

/-- Second concrete `FiniteSingularPrime` on $H_{\mathrm{loc}} = H_{\mathrm{loc}}^* = R^2$ with
alternating pairing `skewPlanePairing R`, $H_{\mathrm{fin}} = H_{\mathrm{fin}}^* = \{0\} \times R$,
$\partial_{\mathrm{sing}}(x_0, x_1) = x_0$, and $\phi^{\mathrm{fs}}(0, x_1) = x_1$. -/
def skewPlaneFiniteSingularPrime (R : Type u) [CommRing R] :
    FiniteSingularPrime R (Fin 2 → R) (Fin 2 → R) R R where
  finSubmod := LinearMap.ker (LinearMap.proj (0 : Fin 2))
  finDualSubmod := LinearMap.ker (LinearMap.proj (0 : Fin 2))
  singMap := LinearMap.proj (0 : Fin 2)
  ker_singMap := rfl
  surj_singMap z := ⟨![z, 0], rfl⟩
  finSingMap :=
    (LinearMap.proj (1 : Fin 2)).domRestrict (LinearMap.ker (LinearMap.proj (0 : Fin 2)))
  localPairing := skewPlanePairing R
  fin_orthogonal := by
    intro x hx y hy
    have hx0 : x 0 = 0 := hx
    have hy0 : y 0 = 0 := hy
    change x 0 * y 1 - x 1 * y 0 = 0
    rw [hx0, hy0]
    ring

/-- Primal local restriction family for `hyperbolicBound R c`. -/
def hypLoc (R : Type u) [CommRing R] (c : R) (v : Fin 2) : (R × R) →ₗ[R] R × R :=
  if v = 0 then
    { toFun := fun x ↦ (x.1, c * x.2)
      map_add' := fun x y ↦ Prod.ext rfl (mul_add c x.2 y.2)
      map_smul' := fun r x ↦ Prod.ext rfl (by
        change c * (r * x.2) = r * (c * x.2)
        ring) }
  else
    { toFun := fun x ↦ (x.2, -x.1)
      map_add' := fun x y ↦ Prod.ext rfl (neg_add x.1 y.1)
      map_smul' := fun r x ↦ Prod.ext rfl (by
        change -(r * x.1) = r * -x.1
        ring) }

/-- Dual local restriction family for `hyperbolicBound R c`. -/
def hypLocDual (R : Type u) [CommRing R] (c : R) (v : Fin 2) : (R × R) →ₗ[R] R × R :=
  if v = 0 then LinearMap.id
  else
    { toFun := fun u ↦ (u.2, -(c * u.1))
      map_add' := fun u w ↦ Prod.ext rfl (by
        change -(c * (u.1 + w.1)) = -(c * u.1) + -(c * w.1)
        ring)
      map_smul' := fun r u ↦ Prod.ext rfl (by
        change -(c * (r * u.1)) = r * -(c * u.1)
        ring) }

/-- Concrete two-place hyperbolic `EulerKolyvaginBound` parameterized by $c \in R$, whose base
class $z_1 = (0, 1)$ has singular image $c$ at $p_0 = 0$ and whose dual Selmer submodule is
$\{(u, 0) \in R \times R \mid c u = 0\}$. -/
def hyperbolicBound (R : Type u) [CommRing R] (c : R) :
    EulerKolyvaginBound R (Fin 2) 0 (fun _ ↦ R × R) (fun _ ↦ R × R) R (R × R) (R × R) where
  Hfin _ := LinearMap.ker (LinearMap.snd R R R)
  HfinDual _ := LinearMap.ker (LinearMap.snd R R R)
  localPairing _ := hyperbolicPairing R
  fin_orthogonal _ := (hyperbolicFiniteSingularPrime R).fin_orthogonal
  loc := hypLoc R c
  locDual := hypLocDual R c
  global_reciprocity x u := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    change x.1 * u.2 + c * x.2 * u.1 + (x.2 * -(c * u.1) + -x.1 * u.2) = 0
    ring
  baseClass := (0, 1)
  baseClass_unramified_outside_p v hv := by
    fin_cases v
    · exact False.elim (hv rfl)
    · change -(0 : R) = 0
      exact neg_zero

/-- Exact characterization of the dual Selmer submodule of `hyperbolicBound R c`:
$(u, w) \in \mathrm{Sel}^*(\mathcal{B}_R(c)) \iff w = 0 \wedge c u = 0$. -/
lemma mem_hyperbolicBound_dualSelmer_iff {R : Type u} [CommRing R] (c : R) (s : R × R) :
    s ∈ (hyperbolicBound R c).dualSelmerSubmodule ↔ s.2 = 0 ∧ c * s.1 = 0 := by
  rw [(hyperbolicBound R c).mem_dualSelmerSubmodule_iff, Fin.forall_fin_two]
  change s.2 = 0 ∧ -(c * s.1) = 0 ↔ s.2 = 0 ∧ c * s.1 = 0
  rw [neg_eq_zero]

/-- Unconditional injectivity of `dualLocAtP` on `hyperbolicBound R c`. -/
lemma hyperbolicBound_dualLocAtP_injective (R : Type u) [CommRing R] (c : R) :
    Function.Injective (hyperbolicBound R c).dualLocAtP := by
  intro s₁ s₂ h
  have h0 : ((hyperbolicBound R c).dualLocAtP s₁).1 = ((hyperbolicBound R c).dualLocAtP s₂).1 :=
    congrArg Subtype.val h
  exact Subtype.ext h0

/-- Unconditional concrete `EulerKolyvaginBound` over `ZMod (p ^ r)` with valuation defect $p^t$. -/
def zmodEulerKolyvaginBound (p r t : ℕ) :
    EulerKolyvaginBound (ZMod (p ^ r)) (Fin 2) 0 (fun _ ↦ ZMod (p ^ r) × ZMod (p ^ r))
      (fun _ ↦ ZMod (p ^ r) × ZMod (p ^ r)) (ZMod (p ^ r))
      (ZMod (p ^ r) × ZMod (p ^ r)) (ZMod (p ^ r) × ZMod (p ^ r)) :=
  hyperbolicBound (ZMod (p ^ r)) ((p ^ t : ℕ) : ZMod (p ^ r))

/-- Every dual Selmer class of `zmodEulerKolyvaginBound p r t` is annihilated by $p^t$. -/
theorem zmodEulerKolyvaginBound_annihilates (p r t : ℕ)
    {s : ZMod (p ^ r) × ZMod (p ^ r)}
    (hs : s ∈ (zmodEulerKolyvaginBound p r t).dualSelmerSubmodule) :
    (p ^ t : ℕ) • s = 0 := by
  refine (zmodEulerKolyvaginBound p r t).pow_smul_dualSelmer_eq_zero
    (fun y hy hpair ↦ ?_)
    (hyperbolicBound_dualLocAtP_injective (ZMod (p ^ r)) ((p ^ t : ℕ) : ZMod (p ^ r))) hs
  simp only [zmodEulerKolyvaginBound, hyperbolicBound, LinearMap.mem_ker, LinearMap.snd_apply] at hy
  change (0 : ZMod (p ^ r)) * y.2 + ((p ^ t : ℕ) : ZMod (p ^ r)) * 1 * y.1 = 0 at hpair
  rw [zero_mul, zero_add, mul_one] at hpair
  ext
  · change (p ^ t : ℕ) • y.1 = 0
    rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ r)), smul_eq_mul]
  · simp [hy]

/-- Sharpness of the exponent $p^t$ in `zmodEulerKolyvaginBound p r t`: for every prime $p$ and
$1 \le t \le r$, there exists a nonzero dual Selmer class $s_0$ with $p^{t-1} \cdot s_0 \ne 0$. -/
theorem zmodEulerKolyvaginBound_sharp_exponent {p r t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t)
    (htr : t ≤ r) :
    ∃ s₀ ∈ (zmodEulerKolyvaginBound p r t).dualSelmerSubmodule,
      s₀ ≠ 0 ∧ (p ^ (t - 1) : ℕ) • s₀ ≠ 0 := by
  let s₀ : ZMod (p ^ r) × ZMod (p ^ r) := (((p ^ (r - t) : ℕ) : ZMod (p ^ r)), 0)
  have hmem : s₀ ∈ (zmodEulerKolyvaginBound p r t).dualSelmerSubmodule := by
    rw [zmodEulerKolyvaginBound, mem_hyperbolicBound_dualSelmer_iff]
    refine ⟨rfl, ?_⟩
    change ((p ^ t : ℕ) : ZMod (p ^ r)) * ((p ^ (r - t) : ℕ) : ZMod (p ^ r)) = 0
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' htr, ZMod.natCast_self]
  have hpowNe : (p ^ (t - 1) : ℕ) • s₀ ≠ 0 := by
    intro hzero
    have hfst : ((p ^ (t - 1) : ℕ) • s₀).1 = 0 := congrArg Prod.fst hzero
    change (p ^ (t - 1) : ℕ) • ((p ^ (r - t) : ℕ) : ZMod (p ^ r)) = 0 at hfst
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ r)), smul_eq_mul, ← Nat.cast_mul, ← pow_add] at hfst
    have hexp : t - 1 + (r - t) = r - 1 := by omega
    rw [hexp, ZMod.natCast_eq_zero_iff] at hfst
    have hle : p ^ r ≤ p ^ (r - 1) := Nat.le_of_dvd (pow_pos hp.pos (r - 1)) hfst
    exact not_lt_of_ge hle (Nat.pow_lt_pow_right hp.one_lt (by omega : r - 1 < r))
  refine ⟨s₀, hmem, fun hs0 ↦ hpowNe ?_, hpowNe⟩
  rw [hs0, smul_zero]

/-- Unconditional concrete `EulerKolyvaginBound` over `ℚ` at a parameter $c \in \mathbb{Q}$. -/
def ratEulerKolyvaginBound (c : ℚ) :
    EulerKolyvaginBound ℚ (Fin 2) 0 (fun _ ↦ ℚ × ℚ) (fun _ ↦ ℚ × ℚ) ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  hyperbolicBound ℚ c

/-- Over `ℚ`, for every nonzero $c \ne 0$, the dual Selmer group of `ratEulerKolyvaginBound c`
vanishes identically. -/
theorem ratEulerKolyvaginBound_dualSelmer_eq_bot {c : ℚ} (hc : c ≠ 0) :
    (ratEulerKolyvaginBound c).dualSelmerSubmodule = ⊥ := by
  have hspan : Submodule.span ℚ {(1, 0)} = (ratEulerKolyvaginBound c).HfinDual 0 := by
    ext ⟨u, w⟩
    simp only [ratEulerKolyvaginBound, hyperbolicBound, LinearMap.mem_ker, LinearMap.snd_apply,
      Submodule.mem_span_singleton]
    refine ⟨?_, fun hw ↦ ⟨u, Prod.ext (mul_one u) (by simp [hw])⟩⟩
    rintro ⟨a, ha⟩
    have hw : a * 0 = w := congrArg Prod.snd ha
    simpa using hw.symm
  refine (ratEulerKolyvaginBound c).dualSelmer_eq_bot_of_field hspan ?_
    (hyperbolicBound_dualLocAtP_injective ℚ c)
  change (0 : ℚ) * 0 + c * 1 * 1 ≠ 0
  simpa using hc

end HyperbolicRealization

/-! ### 4. Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Integral vanishing-$L$-value counterexample ($c = 0$). -/
def intVanishingLValueBound :
    EulerKolyvaginBound ℤ (Fin 2) 0 (fun _ ↦ ℤ × ℤ) (fun _ ↦ ℤ × ℤ) ℤ (ℤ × ℤ) (ℤ × ℤ) :=
  hyperbolicBound ℤ 0

/-- Linear isomorphism $\mathrm{Sel}^*(\mathcal{B}_{\mathbb{Z}}(0)) \simeq_{\mathbb{Z}} \mathbb{Z}$.
-/
def intVanishingSelmerEquiv : ↥intVanishingLValueBound.dualSelmerSubmodule ≃ₗ[ℤ] ℤ where
  toFun s := s.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ⟨(n, 0), (mem_hyperbolicBound_dualSelmer_iff 0 (n, 0)).mpr ⟨rfl, zero_mul n⟩⟩
  left_inv s :=
    Subtype.ext (Prod.ext rfl ((mem_hyperbolicBound_dualSelmer_iff 0 s.1).mp s.2).1.symm)
  right_inv _ := rfl

/-- When $c = 0$ over $\mathbb{Z}$, $\mathrm{loc}_0(z_1) \in H_{\mathrm{fin}}(0)$ and no $n \ge 1$
annihilates $\mathrm{Sel}^*(\mathcal{B}_{\mathbb{Z}}(0))$. -/
theorem intVanishingLValue_not_torsion :
    intVanishingLValueBound.loc 0 intVanishingLValueBound.baseClass ∈
        intVanishingLValueBound.Hfin 0 ∧
      Module.Free ℤ ↥intVanishingLValueBound.dualSelmerSubmodule ∧
      ∀ n : ℕ, 1 ≤ n → ∃ s ∈ intVanishingLValueBound.dualSelmerSubmodule, (n : ℕ) • s ≠ 0 := by
  refine ⟨zero_mul (1 : ℤ), Module.Free.of_equiv intVanishingSelmerEquiv.symm, fun n hn ↦ ?_⟩
  refine ⟨(1, 0), (mem_hyperbolicBound_dualSelmer_iff 0 (1, 0)).mpr ⟨rfl, zero_mul 1⟩, fun h0 ↦ ?_⟩
  have hfst : ((n : ℕ) • (1 : ℤ)) = 0 := congrArg Prod.fst h0
  rw [nsmul_one] at hfst
  omega

/-- Rational vanishing-$L$-value counterexample ($c = 0$). -/
def ratVanishingLValueBound :
    EulerKolyvaginBound ℚ (Fin 2) 0 (fun _ ↦ ℚ × ℚ) (fun _ ↦ ℚ × ℚ) ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  hyperbolicBound ℚ 0

/-- Linear isomorphism $\mathrm{Sel}^*(\mathcal{B}_{\mathbb{Q}}(0)) \simeq_{\mathbb{Q}}
\mathbb{Q}$. -/
def ratVanishingSelmerEquiv : ↥ratVanishingLValueBound.dualSelmerSubmodule ≃ₗ[ℚ] ℚ where
  toFun s := s.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨(q, 0), (mem_hyperbolicBound_dualSelmer_iff 0 (q, 0)).mpr ⟨rfl, zero_mul q⟩⟩
  left_inv s :=
    Subtype.ext (Prod.ext rfl ((mem_hyperbolicBound_dualSelmer_iff 0 s.1).mp s.2).1.symm)
  right_inv _ := rfl

/-- When $\partial_{\mathrm{sing},0}(\mathrm{loc}_0(z_1)) = 0$ over $\mathbb{Q}$, $\mathrm{Sel}^*$
is finite-dimensional of positive dimension $\dim_{\mathbb{Q}} \mathrm{Sel}^* = 1$. -/
theorem ratVanishingLValue_finrank_eq_one :
    ratVanishingLValueBound.loc 0 ratVanishingLValueBound.baseClass ∈
        ratVanishingLValueBound.Hfin 0 ∧
      (hyperbolicFiniteSingularPrime ℚ).singMap
          (ratVanishingLValueBound.loc 0 ratVanishingLValueBound.baseClass) = 0 ∧
      FiniteDimensional ℚ ↥ratVanishingLValueBound.dualSelmerSubmodule ∧
      Module.finrank ℚ ↥ratVanishingLValueBound.dualSelmerSubmodule = 1 :=
  ⟨zero_mul (1 : ℚ), zero_mul (1 : ℚ), Module.Finite.equiv ratVanishingSelmerEquiv.symm,
    ratVanishingSelmerEquiv.finrank_eq.trans (Module.finrank_self ℚ)⟩

/-- On $\sigma$-fixed elements, $(\sigma - \mathrm{id})(D_m(\sigma)(x)) = 0$ unconditionally. -/
theorem kolyvaginDerivOp_sub_eq_zero_of_fixed {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (σ : M →ₗ[R] M) {m : ℕ} (hσ : σ ^ m = LinearMap.id)
    {x : M} (hx : σ x = x) :
    (σ - LinearMap.id : M →ₗ[R] M) (kolyvaginDerivOp R M σ m x) = 0 := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, kolyvaginDerivOp_sub_apply σ hσ x,
    cyclicNormOp_apply_of_fixed σ m hx, sub_self]

/-- On the trivial $\sigma = \mathrm{id}_R$ module $R$, $(\sigma - \mathrm{id})(D_{\ell - 1}(1)) =
0$ for all $\ell \in \mathbb{N}$. -/
theorem kolyvaginDerivOp_one_invariant_eq_zero (R : Type u) [CommRing R] (ℓ : ℕ) :
    ((LinearMap.id : R →ₗ[R] R) - LinearMap.id : R →ₗ[R] R)
      (kolyvaginDerivOp R R LinearMap.id (ℓ - 1) 1) = 0 := by
  simp

/-- Coordinate-swap involution $\sigma(a, b) = (b, a)$ on $R \times R$ of cyclic order $m = 2$. -/
def swapEndo (R : Type u) [CommRing R] : (R × R) →ₗ[R] R × R :=
  LinearEquiv.prodComm R R R

/-- The swap endomorphism satisfies $\sigma^2 = \mathrm{id}$. -/
lemma swapEndo_sq_eq_id (R : Type u) [CommRing R] : swapEndo R ^ 2 = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

/-- Failure of modulo-$p^r$ Galois invariance when $p^r \nmid m$ ($p = 3, r = 1, m = 2$). -/
theorem kolyvaginDeriv_not_galois_invariant_mod_three :
    ¬ ((3 : ℕ) ^ 1 ∣ 2) ∧ swapEndo ℤ ^ 2 = LinearMap.id ∧
      cyclicNormOp ℤ (ℤ × ℤ) (swapEndo ℤ) 2 (1, -1) ∈ smulSubmodule ℤ (ℤ × ℤ) ((3 : ℤ) ^ 1) ∧
      (swapEndo ℤ - LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ)
          (kolyvaginDerivOp ℤ (ℤ × ℤ) (swapEndo ℤ) 2 (1, -1)) ∉
        smulSubmodule ℤ (ℤ × ℤ) ((3 : ℤ) ^ 1) ∧
      (swapEndo ℤ - LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ)
          (kolyvaginDerivOp ℤ (ℤ × ℤ) (swapEndo ℤ) 2 (1, 0)) ∉
        smulSubmodule ℤ (ℤ × ℤ) ((3 : ℤ) ^ 1) := by
  have hnorm0 : cyclicNormOp ℤ (ℤ × ℤ) (swapEndo ℤ) 2 (1, -1) = (0, 0) := by
    rw [cyclicNormOp_succ, cyclicNormOp_one]
    rfl
  refine ⟨by omega, swapEndo_sq_eq_id ℤ, hnorm0 ▸ Submodule.zero_mem _, ?_, ?_⟩
  · rw [kolyvaginDerivOp_two, mem_smulSubmodule_iff]
    rintro ⟨⟨u, _⟩, hu⟩
    have hu1 : (3 : ℤ) * u = 2 := congrArg Prod.fst hu
    omega
  · rw [kolyvaginDerivOp_two, mem_smulSubmodule_iff]
    rintro ⟨⟨u, _⟩, hu⟩
    have hu1 : (3 : ℤ) * u = 1 := congrArg Prod.fst hu
    omega

/-- Explicit failure over `ZMod 3` when $3^1 \nmid 2$: for $\bar{x} = (1, -1) \in
(\mathbb{Z}/3\mathbb{Z})^2$, $N_2(\sigma)(\bar{x}) = 0$, yet $\sigma(D_2(\sigma)(\bar{x})) \ne
D_2(\sigma)(\bar{x})$. -/
theorem kolyvaginDeriv_not_fixed_zmod_three :
    cyclicNormOp (ZMod 3) (ZMod 3 × ZMod 3) (swapEndo (ZMod 3)) 2 (1, -1) = 0 ∧
      swapEndo (ZMod 3)
          (kolyvaginDerivOp (ZMod 3) (ZMod 3 × ZMod 3) (swapEndo (ZMod 3)) 2 (1, -1)) ≠
        kolyvaginDerivOp (ZMod 3) (ZMod 3 × ZMod 3) (swapEndo (ZMod 3)) 2 (1, -1) := by
  refine ⟨?_, ?_⟩
  · rw [cyclicNormOp_succ, cyclicNormOp_one]
    ext
    · simp [swapEndo]
    · simp [swapEndo]
  · rw [kolyvaginDerivOp_two]
    intro heq
    have hfst : (1 : ZMod 3) = -1 := congrArg Prod.fst heq
    revert hfst
    decide

end SharpnessCounterexamples

end NumberTheory.IwasawaTheory.KatoZeta
