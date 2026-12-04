/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split Spherical Hecke Eigenvalues, Newton–Girard Traces, and Shifted Local Euler Factors

At a finite place $v$ of the maximal totally real subfield $E^+$ splitting as $v = w \bar{w}$ in a
CM number field $E$, the local unitary group $\mathrm{U}(J)(E^+_v)$ identifies via
`uHermSwapProdMulEquiv` with $\mathrm{GL}_n(E_w)$, and an unramified local
component of a definite unitary automorphic representation acts on its $K_w$-spherical line through
the normalized fundamental coweight Hecke scalars
$q_w^{k(n - k)/2} e_k(\alpha_0, \dots, \alpha_{n - 1})$ with $q_w = N(w) \ge 2$. Under
Saito–Shintani and Labesse's twisted trace comparison at split primes, matching spherical traces of
Frobenius coweight powers recovers the Satake power sums $p_m(\alpha) = \sum_{j = 0}^{n - 1}
\alpha_j^m$ ($1 \le m \le n$), which determine the local inverse Satake polynomial
$\prod_{j = 0}^{n - 1} (1 - \alpha_j X)$ and the $\mathfrak{S}_n$-orbit of $\alpha$ via the
Newton–Girard recursion, while Jacquet–Shalika shift bounds control non-vanishing of the resulting
isobaric local Euler factors.

This module establishes four unconditional pillars under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Normalized split spherical Hecke eigenvalues and Satake multiset / Weyl-orbit rigidity**:
   defines `sphericalHeckeScalar` matching `IsDefiniteUnitaryAutomorphicRep` and
   `splitSatakeMultiset`, proves $N(w) \ge 2$ (`two_le_absNorm_heightOneSpectrum`), modulus
   non-vanishing for $q \neq 0$, exact polynomial-to-multiset and $\mathfrak{S}_n$-orbit equivalence
   via root factorization of $\prod_j (X - \alpha_j)$, and Satake uniqueness from the $n$
   fundamental spherical Hecke eigenvalues.
2. **Newton–Girard power-sum recursion and Saito–Shintani unramified trace rigidity**:
   defines `satakePowerSum`, connects it to diagonal Frobenius power traces and the logarithmic
   derivative $X P'_\alpha(X)$, proves the exact Newton–Girard polynomial recursion for all
   $m \ge 1$, and deduces that equality of $p_1(\alpha), \dots, p_n(\alpha)$ uniquely determines
   both `AutomorphicForm.unramifiedSatakeInvPoly` and the Satake multiset / $\mathfrak{S}_n$-orbit.
3. **Jacquet–Shalika and Arthur–Clozel shifted local Euler factor bounds and non-vanishing**:
   establishes two-sided norm bounds $\prod_j (1 - \|\alpha_j\| \|z\|) \le \|P_\alpha(z)\| \le
   \prod_j (1 + \|\alpha_j\| \|z\|)$ and non-vanishing on $\|\alpha_j\| \|z\| < 1$, defines
   `localEulerFactorShiftedPoly`, and proves non-vanishing at $X = N(w)^{-s}$ on every shifted
   half-plane $\sigma < \mathrm{Re}(s)$ (in particular on $1 \le \mathrm{Re}(s)$ under the
   Jacquet–Shalika bound $|\sigma| < 1/2$, on $1/2 < \mathrm{Re}(s)$ when $\sigma = 0$, and across
   isobaric split-place transfers).
4. **Explicit rank-$2$ and rank-$3$ Newton–Girard formulas and hypothesis-sharpness witnesses**:
   evaluates the rank-$2$ and rank-$3$ inverse Satake polynomials in terms of power sums, proves
   that $n - 1$ power sums fail to determine unit-circle Satake tuples at $n = 2$ and $n = 3$, and
   exhibits exact boundary vanishing at $s = \sigma$ (for $\alpha = 1$) and modulus collapse at
   $q = 0$.

## Main definitions

- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.sphericalHeckeScalar`:
  Tamagawa–Satake normalized fundamental spherical Hecke eigenvalue
  $q^{k(n - k)/2} e_k(\alpha_0, \dots, \alpha_{n - 1})$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.splitSatakeMultiset`:
  unordered Satake multiset `(List.ofFn α : Multiset R)` of $\alpha : \mathrm{Fin}\,n \to R$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.satakePowerSum`:
  degree-$m$ Satake power sum $p_m(\alpha) = \sum_{j = 0}^{n - 1} \alpha_j^m$.
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.localEulerFactorShiftedPoly`:
  norm-shifted local unramified inverse Satake polynomial
  $\prod_{j = 0}^{m - 1} (1 - N(w)^{\sigma} \alpha_j X) \in \mathbb{C}[X]$.

## Main results

- Residue-norm lower bound and spherical Hecke rigidity:
  `two_le_absNorm_heightOneSpectrum`, `sphericalHeckeScalar_cpow_ne_zero`,
  `splitSatakeMultiset_eq_iff_exists_perm`,
  `splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq`,
  `sphericalHeckeScalar_unramifiedSatakeInvPoly_and_multiset_eq`,
  `sphericalHeckeScalar_heightOneSpectrum_rigidity`,
  `sphericalHeckeScalar_units_rigidity_of_coset_eq`.
- Newton–Girard recursion and power-sum rigidity:
  `satakePowerSum_eq_trace_diagonal_pow`,
  `satakePowerSum_X_mul_derivative_unramifiedSatakeInvPoly`,
  `satakePowerSum_newton_girard`, `satakePowerSum_rigidity_of_forall_Icc_eq`,
  `satakePowerSum_forall_Icc_eq_iff`.
- Local Euler factor bounds and shifted half-plane non-vanishing:
  `localEulerFactor_norm_bounds_of_norm_mul_lt_one`,
  `localEulerFactor_eval_ne_zero_of_norm_mul_lt_one`,
  `localEulerFactor_shifted_eval_ne_zero_of_lt_re`,
  `localEulerFactor_shifted_eval_ne_zero_of_abs_lt_half_of_one_le_re`,
  `localEulerFactor_unshifted_eval_ne_zero_of_half_lt_re`,
  `localEulerFactor_isobaric_split_eval_ne_zero_of_abs_lt_half`.
- Rank-$2$ / rank-$3$ evaluations and sharpness counterexamples:
  `satakePowerSum_fin_two_invPoly`, `satakePowerSum_fin_three_invPoly`,
  `satakePowerSum_sharpness_fin_two_one_power_sum`,
  `satakePowerSum_sharpness_fin_three_two_power_sums`,
  `localEulerFactor_sharpness_shifted_eval_eq_zero_at_shift`,
  `sphericalHeckeScalar_sharpness_zero_q`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton University Press (1989), ISBN
  978-0-691-08517-3, Ch. 1–2.
- L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  `doi:10.1007/s10240-008-0016-1`, §3.3.2.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), no. 3, 499–558, `doi:10.2307/2374103`, §1–2.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), ISBN
  978-2-85629-304-1, §4.4–5.1.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Mathematical
  Monographs, Clarendon Press, Oxford University Press (1995), ISBN 978-0-19-853489-1, Ch. I, §2.

## Tags

spherical Hecke algebra, Satake isomorphism, Newton-Girard identities, power sums, local Euler
factor, Jacquet-Shalika bound, definite unitary base change
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Split Spherical Hecke Eigenvalues and Satake Multiset Rigidity -/

section SphericalHeckeAndMultisetRigidity

/-- Every height-one prime ideal $w$ of the ring of integers $\mathcal{O}_F$ of a number field $F$
has absolute residue norm $N(w) \ge 2$. -/
theorem two_le_absNorm_heightOneSpectrum {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm w.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w

/-- Tamagawa–Satake normalized fundamental spherical Hecke eigenvalue
$q^{k(n - k)/2} e_k(\alpha_0, \dots, \alpha_{n - 1})$ attached to a residue cardinality $q \in
\mathbb{N}$, rank $n \in \mathbb{N}$, coweight index $k \in \mathbb{N}$, and Satake tuple
$\alpha : \mathrm{Fin}\,n \to \mathbb{C}$, matching the split-place spherical Hecke eigenvalue in
`IsDefiniteUnitaryAutomorphicRep`. -/
@[expose]
def sphericalHeckeScalar (q : ℕ) (n k : ℕ) (α : Fin n → ℂ) : ℂ :=
  (q : ℂ) ^ ((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ) *
    MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) ℂ k)

/-- For every nonzero natural number $q \neq 0$ and every complex exponent $s \in \mathbb{C}$, the
complex power $(q : \mathbb{C})^s$ is nonzero. -/
theorem sphericalHeckeScalar_cpow_ne_zero {q : ℕ} (hq : q ≠ 0) (s : ℂ) :
    (q : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hq))

/-- Non-vanishing of the Tamagawa–Satake half-sum modulus factor $q^{k(n - k)/2}$ for $q \neq 0$. -/
theorem sphericalHeckeScalar_modulus_ne_zero {q : ℕ} (hq : q ≠ 0) (n k : ℕ) :
    (q : ℂ) ^ ((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ) ≠ 0 :=
  sphericalHeckeScalar_cpow_ne_zero hq _

/-- At coweight index $k = 0$, `sphericalHeckeScalar q n 0 α = 1` unconditionally. -/
@[simp]
theorem sphericalHeckeScalar_zero (q n : ℕ) (α : Fin n → ℂ) :
    sphericalHeckeScalar q n 0 α = 1 := by
  simp [sphericalHeckeScalar]

/-- At the top determinant coweight $k = n$, the modulus exponent $n(n - n)/2$ vanishes and
`sphericalHeckeScalar q n n α` equals $\prod_{j = 0}^{n - 1} \alpha_j$. -/
theorem sphericalHeckeScalar_self (q n : ℕ) (α : Fin n → ℂ) :
    sphericalHeckeScalar q n n α = ∏ j : Fin n, α j := by
  have hcard : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    ext s
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simp [hs.2]),
      fun hs ↦ ⟨Finset.subset_univ s, by simp [hs]⟩⟩
  rw [sphericalHeckeScalar, Nat.sub_self, Nat.cast_zero, mul_zero, zero_div,
    Complex.ofReal_zero, Complex.cpow_zero, one_mul, MvPolynomial.esymm, map_sum, hcard,
    Finset.sum_singleton, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.aeval_X α j

/-- Above the rank ($n < k$), `sphericalHeckeScalar q n k α` vanishes identically. -/
theorem sphericalHeckeScalar_of_gt (q : ℕ) {n k : ℕ} (hk : n < k) (α : Fin n → ℂ) :
    sphericalHeckeScalar q n k α = 0 := by
  have hemp : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp [sphericalHeckeScalar, MvPolynomial.esymm, hemp]

/-- Expresses `sphericalHeckeScalar q n k α` in terms of the degree-$k$ coefficient of
`AutomorphicForm.unramifiedSatakeInvPoly α`. -/
theorem sphericalHeckeScalar_eq_cpow_mul_sign_coeff (q n k : ℕ) (α : Fin n → ℂ) :
    sphericalHeckeScalar q n k α =
      (q : ℂ) ^ ((((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2 : ℝ) : ℂ) *
        ((-1 : ℂ) ^ k * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff k) := by
  rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly, ← mul_assoc ((-1 : ℂ) ^ k), ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]
  rfl

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `sphericalHeckeScalar`. -/
theorem sphericalHeckeScalar_comp_perm (q n k : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    sphericalHeckeScalar q n k (α ∘ σ) = sphericalHeckeScalar q n k α := by
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly (α ∘ σ) =
      AutomorphicForm.unramifiedSatakeInvPoly α := by
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def]
    exact Equiv.prod_comp σ fun j ↦ 1 - C (α j) * X
  rw [sphericalHeckeScalar_eq_cpow_mul_sign_coeff, sphericalHeckeScalar_eq_cpow_mul_sign_coeff,
    hpoly]

/-- Unordered Satake parameter multiset $\{\!\{\alpha_0, \dots, \alpha_{n - 1}\}\!\}$ attached to a
rank-$n$ tuple $\alpha : \mathrm{Fin}\,n \to R$, defined as `(List.ofFn α : Multiset R)`. -/
@[expose]
def splitSatakeMultiset {n : ℕ} {R : Type*} (α : Fin n → R) : Multiset R :=
  (List.ofFn α : Multiset R)

/-- The Satake multiset `splitSatakeMultiset α` has cardinality $n$. -/
@[simp]
theorem splitSatakeMultiset_card {n : ℕ} {R : Type*} (α : Fin n → R) :
    (splitSatakeMultiset α).card = n := by
  simp [splitSatakeMultiset]

/-- Identification of `splitSatakeMultiset α` with `(Finset.univ : Finset (Fin n)).val.map α`. -/
theorem splitSatakeMultiset_eq_univ_val_map {n : ℕ} {R : Type*} (α : Fin n → R) :
    splitSatakeMultiset α = (Finset.univ : Finset (Fin n)).val.map α := by
  rw [splitSatakeMultiset, List.ofFn_eq_map]
  rfl

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `splitSatakeMultiset`. -/
theorem splitSatakeMultiset_comp_perm {n : ℕ} {R : Type*} (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    splitSatakeMultiset (α ∘ σ) = splitSatakeMultiset α := by
  rw [splitSatakeMultiset_eq_univ_val_map, splitSatakeMultiset_eq_univ_val_map, ← Multiset.map_map]
  have huniv : (Finset.univ : Finset (Fin n)).val.map σ = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [huniv]

private def liftPermFinSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv := Fin.cases (by simp) (fun i ↦ by simp)
  right_inv := Fin.cases (by simp) (fun i ↦ by simp)

/-- **Weyl-Orbit Characterization of `splitSatakeMultiset`**: two rank-$n$ tuples $\alpha_1,
\alpha_2 : \mathrm{Fin}\,n \to R$ have equal multisets `(List.ofFn α₁ : Multiset R) =
(List.ofFn α₂ : Multiset R)` if and only if they lie in the same $\mathfrak{S}_n$-orbit. -/
theorem splitSatakeMultiset_eq_iff_exists_perm {n : ℕ} {R : Type*} (α₁ α₂ : Fin n → R) :
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ ↔
      ∃ σ : Equiv.Perm (Fin n), α₁ = α₂ ∘ σ := by
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ splitSatakeMultiset_comp_perm α₂ σ⟩
  induction n with
  | zero =>
    intro _
    exact ⟨Equiv.refl (Fin 0), funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro hmul
    have hcons : ∀ β : Fin (n + 1) → R,
        splitSatakeMultiset β = β 0 ::ₘ splitSatakeMultiset (β ∘ Fin.succ) := fun β ↦ by
      rw [splitSatakeMultiset, List.ofFn_succ, ← Multiset.cons_coe]
      rfl
    have hmem : α₁ 0 ∈ splitSatakeMultiset α₂ := by
      rw [← hmul, hcons α₁]
      exact Multiset.mem_cons_self _ _
    rw [splitSatakeMultiset, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨j₀, hj₀⟩ := hmem
    classical
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    have hτ_mul : splitSatakeMultiset (α₂ ∘ τ) = splitSatakeMultiset α₂ :=
      splitSatakeMultiset_comp_perm α₂ τ
    have h0_eq : (α₂ ∘ τ) 0 = α₁ 0 := by
      change α₂ (Equiv.swap 0 j₀ 0) = α₁ 0
      rw [Equiv.swap_apply_left, hj₀]
    have hhead : α₁ 0 ::ₘ splitSatakeMultiset (α₁ ∘ Fin.succ) =
        α₁ 0 ::ₘ splitSatakeMultiset ((α₂ ∘ τ) ∘ Fin.succ) := by
      calc α₁ 0 ::ₘ splitSatakeMultiset (α₁ ∘ Fin.succ)
          = splitSatakeMultiset α₁ := (hcons α₁).symm
        _ = splitSatakeMultiset (α₂ ∘ τ) := hmul.trans hτ_mul.symm
        _ = (α₂ ∘ τ) 0 ::ₘ splitSatakeMultiset ((α₂ ∘ τ) ∘ Fin.succ) := hcons (α₂ ∘ τ)
        _ = α₁ 0 ::ₘ splitSatakeMultiset ((α₂ ∘ τ) ∘ Fin.succ) := by rw [h0_eq]
    obtain ⟨σ', hσ'⟩ := ih (α₁ ∘ Fin.succ) ((α₂ ∘ τ) ∘ Fin.succ)
      (Multiset.cons_inj_right (α₁ 0) |>.mp hhead)
    refine ⟨τ * liftPermFinSucc σ', funext (Fin.cases ?_ fun i ↦ ?_)⟩
    · change α₁ 0 = α₂ (τ (liftPermFinSucc σ' 0))
      have hl0 : liftPermFinSucc σ' 0 = 0 := rfl
      rw [hl0]
      exact h0_eq.symm
    · change α₁ i.succ = α₂ (τ (liftPermFinSucc σ' i.succ))
      have hli : liftPermFinSucc σ' i.succ = (σ' i).succ := rfl
      rw [hli]
      exact congrFun hσ' i

/-- Reconstructing `AutomorphicForm.unramifiedSatakeInvPoly α` directly from the unordered multiset
`splitSatakeMultiset α`. -/
theorem splitSatakeMultiset_prod_invLinear_eq_unramifiedSatakeInvPoly {n : ℕ}
    (α : Fin n → ℂ) :
    ((splitSatakeMultiset α).map (fun a ↦ 1 - C a * X)).prod =
      AutomorphicForm.unramifiedSatakeInvPoly α := by
  rw [splitSatakeMultiset, AutomorphicForm.unramifiedSatakeInvPoly_def, Multiset.map_coe,
    List.map_ofFn, Multiset.prod_coe]
  simpa [Function.comp_def] using (List.prod_ofFn (f := fun j ↦ 1 - C (α j) * X))

/-- Recovering `splitSatakeMultiset α` as the multiset of roots `Polynomial.roots` of the monic
polynomial $\prod_{j = 0}^{n - 1} (X - \alpha_j) \in \mathbb{C}[X]$. -/
theorem splitSatakeMultiset_prod_X_sub_C_roots {n : ℕ} (α : Fin n → ℂ) :
    (∏ j : Fin n, (X - C (α j))).roots = splitSatakeMultiset α := by
  have hprod : ((splitSatakeMultiset α).map (fun a ↦ X - C a)).prod =
      ∏ j : Fin n, (X - C (α j)) := by
    rw [splitSatakeMultiset, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe]
    simpa [Function.comp_def] using (List.prod_ofFn (f := fun j ↦ X - C (α j)))
  rw [← hprod, Polynomial.roots_multiset_prod_X_sub_C]

private lemma coeff_prod_X_sub_C_eq_coeff_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ)
    (m : ℕ) :
    (∏ j : Fin n, (X - C (α j))).coeff m =
      if m ≤ n then (AutomorphicForm.unramifiedSatakeInvPoly α).coeff (n - m) else 0 := by
  have hprod_neg : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (-C (α j))) = C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, ih, Finset.card_insert_of_notMem hat, Finset.prod_insert hat,
        pow_succ', ← C_neg, ← map_mul]
      congr 1
      ring
  have hexp : (∏ j : Fin n, (X - C (α j))) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) * X ^ (n - s.card) := by
    have h1 : (∏ j : Fin n, (X - C (α j))) =
        ∏ j ∈ (Finset.univ : Finset (Fin n)), (-C (α j) + X) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsdiff : ((Finset.univ : Finset (Fin n)) \ s).card = n - s.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hprod_neg s, Finset.prod_const, hsdiff]
  rw [hexp, Polynomial.finsetSum_coeff]
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) * X ^ (n - s.card)).coeff m =
          if s.card = n - m then (-1 : ℂ) ^ (n - m) * ∏ j ∈ s, α j else 0 := by
      intro s _
      have hs_le : s.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ s
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsc : s.card = n - m
      · have hsub : n - (n - m) = m := by omega
        rw [hsc, hsub]
        simp
      · have hmne : m ≠ n - s.card := by omega
        simp only [hsc, hmne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
      ← Finset.mul_sum, MvPolynomial.esymm, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  · simp only [hmn, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hmne : m ≠ n - s.card := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [hmne, ↓reduceIte, mul_zero]

/-- **Fixed-Rank Satake Multiset Rigidity**: for any two rank-$n$ complex tuples $\alpha_1, \alpha_2
: \mathrm{Fin}\,n \to \mathbb{C}$ (including tuples with zero or repeated entries), equality of
inverse Satake polynomials `unramifiedSatakeInvPoly α₁ = unramifiedSatakeInvPoly α₂` is equivalent
to equality of Satake multisets `splitSatakeMultiset α₁ = splitSatakeMultiset α₂`. -/
theorem splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq {n : ℕ}
    (α₁ α₂ : Fin n → ℂ) :
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ ↔
      AutomorphicForm.unramifiedSatakeInvPoly α₁ =
        AutomorphicForm.unramifiedSatakeInvPoly α₂ := by
  constructor
  · intro hmul
    rw [← splitSatakeMultiset_prod_invLinear_eq_unramifiedSatakeInvPoly α₁,
      ← splitSatakeMultiset_prod_invLinear_eq_unramifiedSatakeInvPoly α₂, hmul]
  · intro hpoly
    have hchar : (∏ j : Fin n, (X - C (α₁ j))) = ∏ j : Fin n, (X - C (α₂ j)) := by
      ext m
      rw [coeff_prod_X_sub_C_eq_coeff_unramifiedSatakeInvPoly,
        coeff_prod_X_sub_C_eq_coeff_unramifiedSatakeInvPoly, hpoly]
    rw [← splitSatakeMultiset_prod_X_sub_C_roots α₁,
      ← splitSatakeMultiset_prod_X_sub_C_roots α₂, hchar]

/-- **Satake Polynomial and Multiset Uniqueness from Spherical Hecke Eigenvalues**: if $q \neq 0$
and two rank-$n$ tuples $\alpha_1, \alpha_2 : \mathrm{Fin}\,n \to \mathbb{C}$ have equal normalized
fundamental spherical Hecke eigenvalues for all $1 \le k \le n$, then both their inverse Satake
polynomials and their Satake multisets coincide. -/
theorem sphericalHeckeScalar_unramifiedSatakeInvPoly_and_multiset_eq
    {q n : ℕ} (hq : q ≠ 0) {α₁ α₂ : Fin n → ℂ}
    (heig : ∀ k : Fin n,
      sphericalHeckeScalar q n (k.1 + 1) α₁ = sphericalHeckeScalar q n (k.1 + 1) α₂) :
    AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂ := by
    ext m
    rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly,
      AutomorphicForm.coeff_unramifiedSatakeInvPoly]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · by_cases hmn : m ≤ n
      · let k : Fin n := ⟨m - 1, by omega⟩
        have hk : k.1 + 1 = m := by dsimp only [k]; omega
        have hmod := sphericalHeckeScalar_modulus_ne_zero hq n (k.1 + 1)
        have hesymm := mul_left_cancel₀ hmod (heig k)
        rw [← hk, hesymm]
      · have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        simp [MvPolynomial.esymm, hemp]
  exact ⟨hpoly, (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq α₁ α₂).mpr hpoly⟩

/-- Complete equivalence between agreement of all $n$ fundamental spherical Hecke eigenvalues (for
$q \neq 0$) and equality of Satake multisets. -/
theorem sphericalHeckeScalar_forall_eq_iff {q n : ℕ} (hq : q ≠ 0) (α₁ α₂ : Fin n → ℂ) :
    (∀ k : Fin n,
      sphericalHeckeScalar q n (k.1 + 1) α₁ = sphericalHeckeScalar q n (k.1 + 1) α₂) ↔
      splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  refine ⟨fun h ↦ (sphericalHeckeScalar_unramifiedSatakeInvPoly_and_multiset_eq hq h).2, fun h ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := (splitSatakeMultiset_eq_iff_exists_perm α₁ α₂).mp h
  exact fun k ↦ sphericalHeckeScalar_comp_perm q n (k.1 + 1) α₂ σ

/-- Specialization of `sphericalHeckeScalar_unramifiedSatakeInvPoly_and_multiset_eq` to the residue
norm $q_w = N(w) \ge 2$ of any height-one prime $w$ of a number field $F$. -/
theorem sphericalHeckeScalar_heightOneSpectrum_rigidity {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (heig : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) α₁ =
        sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) α₂) :
    AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  have h2 := two_le_absNorm_heightOneSpectrum w
  exact sphericalHeckeScalar_unramifiedSatakeInvPoly_and_multiset_eq (by omega) heig

/-- **Split-Place Spherical Coset Rigidity in $\mathbb{C}^\times$**: if two unit Satake tuples
$\alpha_1, \alpha_2 : \mathrm{Fin}\,n \to \mathbb{C}^\times$ act with identical fundamental
spherical coset eigenvalues on a nonzero vector $x_0 \neq 0$ in a complex vector space $H$ at a
prime $w$ of a number field $E$ (matching the local split clause of
`IsDefiniteUnitaryAutomorphicRep`), then their inverse Satake polynomials coincide
and their unit Satake multisets `splitSatakeMultiset α₁` and `splitSatakeMultiset α₂` are equal. -/
theorem sphericalHeckeScalar_units_rigidity_of_coset_eq {E : Type*} [Field E] [NumberField E]
    {H : Type*} [AddCommGroup H] [Module ℂ H] [NoZeroSMulDivisors ℂ H]
    (w : HeightOneSpectrum (𝓞 E)) {n : ℕ} {x₀ : H} (hx₀ : x₀ ≠ 0)
    {α₁ α₂ : Fin n → ℂˣ}
    (hcoset : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) (fun j ↦ (α₁ j : ℂ)) • x₀ =
        sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) (fun j ↦ (α₂ j : ℂ)) • x₀) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  have heig : ∀ k : Fin n,
      sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) (fun j ↦ (α₁ j : ℂ)) =
        sphericalHeckeScalar (Ideal.absNorm w.asIdeal) n (k.1 + 1) (fun j ↦ (α₂ j : ℂ)) :=
    fun k ↦ smul_left_injective ℂ hx₀ (hcoset k)
  obtain ⟨hpoly, hmulC⟩ := sphericalHeckeScalar_heightOneSpectrum_rigidity w heig
  refine ⟨hpoly, ?_⟩
  have hmap : ∀ β : Fin n → ℂˣ,
      (splitSatakeMultiset β).map (Units.val : ℂˣ → ℂ) =
        splitSatakeMultiset (fun j ↦ (β j : ℂ)) := fun β ↦ by
    rw [splitSatakeMultiset, splitSatakeMultiset, Multiset.map_coe, List.map_ofFn]
    rfl
  rw [← hmap α₁, ← hmap α₂] at hmulC
  exact Multiset.map_injective Units.val_injective hmulC

end SphericalHeckeAndMultisetRigidity

/-! ### 2. Newton–Girard Power Sums and Saito–Shintani Unramified Trace Determination -/

section NewtonGirardAndPowerSumRigidity

/-- Degree-$m$ Satake power sum $p_m(\alpha) = \sum_{j = 0}^{n - 1} \alpha_j^m \in \mathbb{C}$,
representing the unramified Saito–Shintani / Frobenius-power spherical trace at a split place. -/
@[expose]
def satakePowerSum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℂ :=
  ∑ j : Fin n, (α j) ^ m

/-- At exponent $m = 0$, `satakePowerSum α 0` equals the rank $n$. -/
@[simp]
theorem satakePowerSum_zero {n : ℕ} (α : Fin n → ℂ) :
    satakePowerSum α 0 = (n : ℂ) := by
  simp [satakePowerSum]

/-- At exponent $m = 1$, `satakePowerSum α 1` is the coordinate sum
$\sum_{j = 0}^{n - 1} \alpha_j$. -/
theorem satakePowerSum_one {n : ℕ} (α : Fin n → ℂ) :
    satakePowerSum α 1 = ∑ j : Fin n, α j := by
  simp [satakePowerSum]

/-- Weyl-group $\mathfrak{S}_n$-permutation invariance of `satakePowerSum`. -/
theorem satakePowerSum_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    satakePowerSum (α ∘ σ) m = satakePowerSum α m :=
  Equiv.sum_comp σ fun j ↦ (α j) ^ m

/-- Homogeneous degree-$m$ scalar rescaling law for `satakePowerSum`. -/
theorem satakePowerSum_smul {n : ℕ} (c : ℂ) (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum (fun j ↦ c * α j) m = c ^ m * satakePowerSum α m := by
  rw [satakePowerSum, satakePowerSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_pow c (α j) m

/-- Expresses `satakePowerSum α m` as the multiset sum over `splitSatakeMultiset α`. -/
theorem satakePowerSum_eq_multiset_sum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum α m = ((splitSatakeMultiset α).map (fun z : ℂ ↦ z ^ m)).sum := by
  rw [splitSatakeMultiset_eq_univ_val_map, Multiset.map_map]
  rfl

/-- Equal Satake multisets yield identical `satakePowerSum` values at all exponents
$m \in \mathbb{N}$. -/
theorem satakePowerSum_eq_of_multiset_eq {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hmul : splitSatakeMultiset α₁ = splitSatakeMultiset α₂) (m : ℕ) :
    satakePowerSum α₁ m = satakePowerSum α₂ m := by
  rw [satakePowerSum_eq_multiset_sum, satakePowerSum_eq_multiset_sum, hmul]

/-- **Diagonal Frobenius Matrix Power Trace Identity**: `satakePowerSum α m` equals the matrix trace
$\mathrm{tr}(\mathrm{diag}(\alpha)^m)$ of the $m$-th power of the diagonal Satake matrix. -/
theorem satakePowerSum_eq_trace_diagonal_pow {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum α m = ((Matrix.diagonal α) ^ m).trace := by
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal, satakePowerSum]
  rfl

/-- **Logarithmic-Derivative Numerator Identity for `unramifiedSatakeInvPoly`**: for every rank-$n$
Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$,
$$X \cdot \frac{d}{dX}\prod_{j = 0}^{n - 1} (1 - \alpha_j X)
  = -\sum_{j = 0}^{n - 1} \alpha_j X \prod_{i \neq j} (1 - \alpha_i X).$$ -/
theorem satakePowerSum_X_mul_derivative_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ) :
    X * Polynomial.derivative (AutomorphicForm.unramifiedSatakeInvPoly α) =
      -∑ j : Fin n, C (α j) * X *
        ∏ i ∈ (Finset.univ : Finset (Fin n)).erase j, (1 - C (α i) * X) := by
  have hderiv_s : ∀ s : Finset (Fin n),
      Polynomial.derivative (∏ j ∈ s, (1 - C (α j) * X)) =
        -∑ j ∈ s, C (α j) * ∏ i ∈ s.erase j, (1 - C (α i) * X) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      have hlin : Polynomial.derivative (1 - C (α a) * X) = -C (α a) := by simp
      rw [Finset.prod_insert hat, Polynomial.derivative_mul, hlin, ih, Finset.sum_insert hat,
        Finset.erase_insert hat]
      have htail : (1 - C (α a) * X) * (-∑ j ∈ t, C (α j) * ∏ i ∈ t.erase j, (1 - C (α i) * X)) =
          -∑ j ∈ t, C (α j) * ∏ i ∈ (insert a t).erase j, (1 - C (α i) * X) := by
        rw [mul_neg, neg_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hjt ↦ ?_
        have hja : j ≠ a := fun h ↦ hat (h ▸ hjt)
        have herase : (insert a t).erase j = insert a (t.erase j) :=
          Finset.erase_insert_of_ne hja.symm
        have hat_er : a ∉ t.erase j := fun h ↦ hat (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert hat_er]
        ring
      rw [htail]
      ring
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, hderiv_s Finset.univ, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private def newtonGirardExpr {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℂ :=
  (m : ℂ) * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff m +
    ∑ r ∈ Finset.Icc 1 m,
      satakePowerSum α r * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff (m - r)

private lemma sum_Icc_one_succ_eq_range (f : ℕ → ℂ) (k : ℕ) :
    (∑ r ∈ Finset.Icc 1 (k + 1), f r) = ∑ s ∈ Finset.range (k + 1), f (s + 1) := by
  induction k with
  | zero =>
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_singleton, Finset.range_one, Finset.sum_singleton]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : (k + 2) ∉ Finset.Icc 1 (k + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotMem, ih, Finset.sum_range_succ _ (k + 1), add_comm]

private lemma coeff_one_sub_C_mul_X_mul_zero (a : ℂ) (P : ℂ[X]) :
    ((1 - C a * X) * P).coeff 0 = P.coeff 0 := by
  rw [sub_mul, one_mul, mul_assoc, mul_comm X P, ← mul_assoc, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X_zero, sub_zero]

private lemma coeff_one_sub_C_mul_X_mul_succ (a : ℂ) (P : ℂ[X]) (t : ℕ) :
    ((1 - C a * X) * P).coeff (t + 1) = P.coeff (t + 1) - a * P.coeff t := by
  rw [sub_mul, one_mul, mul_assoc, mul_comm X P, ← mul_assoc, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]

private lemma newtonGirardExpr_eq_zero {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    newtonGirardExpr α m = 0 := by
  induction n generalizing m with
  | zero =>
    have hP1 : AutomorphicForm.unramifiedSatakeInvPoly α = 1 := by
      simp [AutomorphicForm.unramifiedSatakeInvPoly_def]
    have hp0 : ∀ r, satakePowerSum α r = 0 := fun _ ↦ by simp [satakePowerSum]
    cases m with
    | zero =>
      simp [newtonGirardExpr]
    | succ k =>
      have hc0 : (1 : ℂ[X]).coeff (k + 1) = 0 := by simp [Polynomial.coeff_one]
      simp [newtonGirardExpr, hP1, hp0, hc0]
  | succ n ih =>
    cases m with
    | zero =>
      simp [newtonGirardExpr]
    | succ k =>
      set a : ℂ := α 0
      set β : Fin n → ℂ := fun i ↦ α i.succ
      set P : ℂ[X] := AutomorphicForm.unramifiedSatakeInvPoly β
      have hPα : AutomorphicForm.unramifiedSatakeInvPoly α = (1 - C a * X) * P := by
        rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_succ]
        dsimp only [a, β, P]
        rw [← AutomorphicForm.unramifiedSatakeInvPoly_def]
      have hpα : ∀ r, satakePowerSum α r = a ^ r + satakePowerSum β r := fun r ↦ by
        rw [satakePowerSum, Fin.sum_univ_succ]
        rfl
      have hstep : newtonGirardExpr α (k + 1) =
          newtonGirardExpr β (k + 1) - a * newtonGirardExpr β k := by
        rw [newtonGirardExpr, hPα, coeff_one_sub_C_mul_X_mul_succ, sum_Icc_one_succ_eq_range]
        have hconv : (∑ s ∈ Finset.range (k + 1),
              satakePowerSum α (s + 1) * ((1 - C a * X) * P).coeff (k + 1 - (s + 1))) =
            (∑ s ∈ Finset.range k,
              (a ^ (s + 1) + satakePowerSum β (s + 1)) *
                (P.coeff (k - s) - a * P.coeff (k - (s + 1)))) +
              (a ^ (k + 1) + satakePowerSum β (k + 1)) * P.coeff 0 := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsk : s < k := Finset.mem_range.mp hs
            have hsub1 : k + 1 - (s + 1) = (k - (s + 1)) + 1 := by omega
            have hsub2 : (k - (s + 1)) + 1 = k - s := by omega
            rw [hpα (s + 1), hsub1, coeff_one_sub_C_mul_X_mul_succ, hsub2]
          · rw [hpα (k + 1), Nat.sub_self, coeff_one_sub_C_mul_X_mul_zero]
        rw [hconv]
        have hsplit : (∑ s ∈ Finset.range k,
              (a ^ (s + 1) + satakePowerSum β (s + 1)) *
                (P.coeff (k - s) - a * P.coeff (k - (s + 1)))) =
            (∑ s ∈ Finset.range k,
              (a ^ (s + 1) * P.coeff (k - s) - a ^ (s + 1 + 1) * P.coeff (k - (s + 1)))) +
            ((∑ s ∈ Finset.range k, satakePowerSum β (s + 1) * P.coeff (k - s)) -
              a * ∑ s ∈ Finset.range k, satakePowerSum β (s + 1) * P.coeff (k - (s + 1))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ a (s + 1)]; ring
        rw [hsplit, Finset.sum_range_sub' (fun s ↦ a ^ (s + 1) * P.coeff (k - s)) k, pow_one,
          Nat.sub_zero, Nat.sub_self]
        have hsum_full : (∑ s ∈ Finset.range k, satakePowerSum β (s + 1) * P.coeff (k - s)) +
            satakePowerSum β (k + 1) * P.coeff 0 =
            ∑ r ∈ Finset.Icc 1 (k + 1), satakePowerSum β r * P.coeff (k + 1 - r) := by
          rw [sum_Icc_one_succ_eq_range, Finset.sum_range_succ, Nat.sub_self]
          congr 1
          exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
        have hsum_prev : ∑ s ∈ Finset.range k, satakePowerSum β (s + 1) * P.coeff (k - (s + 1)) =
            ∑ r ∈ Finset.Icc 1 k, satakePowerSum β r * P.coeff (k - r) := by
          cases k with
          | zero => simp
          | succ k' => rw [sum_Icc_one_succ_eq_range]
        rw [newtonGirardExpr, newtonGirardExpr, ← hsum_full, hsum_prev]
        push_cast
        ring
      rw [hstep, ih β (k + 1), ih β k, mul_zero, sub_zero]

/-- **Newton–Girard Polynomial Recursion for `unramifiedSatakeInvPoly`** (Macdonald 1995, Ch. I,
(2.11'); Labesse 2011, §4.4): for every Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ and
every integer $m \ge 1$, the coefficients $c_r = (-1)^r e_r(\alpha)$ of
$P_\alpha(X) = \prod_{j = 0}^{n - 1} (1 - \alpha_j X)$ satisfy
$$m c_m + \sum_{r = 1}^m p_r(\alpha) c_{m - r} = 0.$$ -/
theorem satakePowerSum_newton_girard {n : ℕ} (α : Fin n → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff m +
      ∑ r ∈ Finset.Icc 1 m,
        satakePowerSum α r * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff (m - r) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact newtonGirardExpr_eq_zero α (k + 1)

/-- Solved Newton–Girard recursion expressing the $m$-th Satake polynomial coefficient ($m \ge 1$)
as $-\frac{1}{m} \sum_{r = 1}^m p_r(\alpha) c_{m - r}$. -/
theorem satakePowerSum_coeff_eq_neg_sum_div {n : ℕ} (α : Fin n → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).coeff m =
      -(∑ r ∈ Finset.Icc 1 m,
        satakePowerSum α r * (AutomorphicForm.unramifiedSatakeInvPoly α).coeff (m - r)) /
        (m : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hm0
  rw [mul_div_cancel₀ _ hm0]
  linear_combination satakePowerSum_newton_girard α hm

/-- First Newton–Girard coefficient formula: $c_1(\alpha) = -p_1(\alpha)$ for every rank $n$. -/
theorem satakePowerSum_coeff_one {n : ℕ} (α : Fin n → ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 1 = -satakePowerSum α 1 := by
  have h1 := satakePowerSum_newton_girard α (le_rfl : 1 ≤ 1)
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hc0 : (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
  rw [hIcc, Finset.sum_singleton, Nat.sub_self, hc0, mul_one, Nat.cast_one, one_mul] at h1
  linear_combination h1

/-- Second Newton–Girard coefficient formula:
$c_2(\alpha) = \frac{1}{2}(p_1(\alpha)^2 - p_2(\alpha))$ for every rank $n$. -/
theorem satakePowerSum_coeff_two {n : ℕ} (α : Fin n → ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 2 =
      (satakePowerSum α 1 ^ 2 - satakePowerSum α 2) / 2 := by
  have h2 := satakePowerSum_newton_girard α (by omega : 1 ≤ 2)
  rw [sum_Icc_one_succ_eq_range (k := 1), Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at h2
  have hc0 : (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, satakePowerSum_coeff_one, hc0,
    Nat.cast_ofNat] at h2
  linear_combination h2 / 2

/-- Third Newton–Girard coefficient formula:
$c_3(\alpha) = \frac{1}{6}(-p_1(\alpha)^3 + 3 p_1(\alpha) p_2(\alpha) - 2 p_3(\alpha))$ for every
rank $n$. -/
theorem satakePowerSum_coeff_three {n : ℕ} (α : Fin n → ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 3 =
      (-satakePowerSum α 1 ^ 3 + 3 * satakePowerSum α 1 * satakePowerSum α 2 -
        2 * satakePowerSum α 3) / 6 := by
  have h3 := satakePowerSum_newton_girard α (by omega : 1 ≤ 3)
  rw [sum_Icc_one_succ_eq_range (k := 2), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton] at h3
  have hc0 : (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
  rw [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, show 3 - 3 = 0 from rfl,
    satakePowerSum_coeff_two, satakePowerSum_coeff_one, hc0, Nat.cast_ofNat] at h3
  linear_combination h3 / 3

/-- **Newton–Girard Power-Sum Rigidity**: if two rank-$n$ Satake tuples $\alpha_1, \alpha_2 :
\mathrm{Fin}\,n \to \mathbb{C}$ have equal power sums $p_m(\alpha_1) = p_m(\alpha_2)$ for all
$1 \le m \le n$, then both their inverse Satake polynomials and their Satake multisets coincide. -/
theorem satakePowerSum_rigidity_of_forall_Icc_eq {n : ℕ} {α₁ α₂ : Fin n → ℂ}
    (hp : ∀ m ∈ Finset.Icc 1 n, satakePowerSum α₁ m = satakePowerSum α₂ m) :
    AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
    splitSatakeMultiset α₁ = splitSatakeMultiset α₂ := by
  have hcoeff_le : ∀ m ≤ n,
      (AutomorphicForm.unramifiedSatakeInvPoly α₁).coeff m =
        (AutomorphicForm.unramifiedSatakeInvPoly α₂).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
          AutomorphicForm.eval_zero_unramifiedSatakeInvPoly,
          AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hng1 := satakePowerSum_newton_girard α₁ hm1
        have hng2 := satakePowerSum_newton_girard α₂ hm1
        have hsum_eq : (∑ r ∈ Finset.Icc 1 m,
              satakePowerSum α₁ r *
                (AutomorphicForm.unramifiedSatakeInvPoly α₁).coeff (m - r)) =
            ∑ r ∈ Finset.Icc 1 m,
              satakePowerSum α₂ r *
                (AutomorphicForm.unramifiedSatakeInvPoly α₂).coeff (m - r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          have hr_mem : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans hmn⟩
          have hlt : m - r < m := by omega
          have hle : m - r ≤ n := by omega
          rw [hp r hr_mem, ih (m - r) hlt hle]
        have hmul_eq : (m : ℂ) * (AutomorphicForm.unramifiedSatakeInvPoly α₁).coeff m =
            (m : ℂ) * (AutomorphicForm.unramifiedSatakeInvPoly α₂).coeff m := by
          linear_combination hng1 - hng2 - hsum_eq
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm0) hmul_eq
  have hpoly : AutomorphicForm.unramifiedSatakeInvPoly α₁ =
      AutomorphicForm.unramifiedSatakeInvPoly α₂ := by
    ext m
    by_cases hmn : m ≤ n
    · exact hcoeff_le m hmn
    · rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly,
        AutomorphicForm.coeff_unramifiedSatakeInvPoly]
      have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      simp [MvPolynomial.esymm, hemp]
  exact ⟨hpoly, (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq α₁ α₂).mpr hpoly⟩

/-- Complete equivalence between equality of the first $n$ power sums $p_1, \dots, p_n$ and
equality of Satake multisets (or $\mathfrak{S}_n$-orbits). -/
theorem satakePowerSum_forall_Icc_eq_iff {n : ℕ} (α₁ α₂ : Fin n → ℂ) :
    (∀ m ∈ Finset.Icc 1 n, satakePowerSum α₁ m = satakePowerSum α₂ m) ↔
      splitSatakeMultiset α₁ = splitSatakeMultiset α₂ :=
  ⟨fun hp ↦ (satakePowerSum_rigidity_of_forall_Icc_eq hp).2,
    fun hmul m _ ↦ satakePowerSum_eq_of_multiset_eq hmul m⟩

end NewtonGirardAndPowerSumRigidity

/-! ### 3. Jacquet–Shalika and Arthur–Clozel Shifted Local Euler Factor Non-Vanishing -/

section ShiftedLocalEulerFactors

/-- Point evaluation formula `(unramifiedSatakeInvPoly α).eval z = ∏ j, (1 - α j * z)`. -/
theorem localEulerFactor_eval_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).eval z = ∏ j : Fin n, (1 - α j * z) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma prod_nonneg_and_le_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (0 ≤ ∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    obtain ⟨hft, hle⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact ⟨mul_nonneg hfa hft, mul_le_mul (hfg a (Finset.mem_insert_self a t)) hle hft hga⟩

/-- Unconditional upper norm bound
$\|(\mathrm{unramifiedSatakeInvPoly}\,\alpha)(z)\| \le
\prod_{j = 0}^{n - 1} (1 + \|\alpha_j\| \|z\|)$. -/
theorem localEulerFactor_norm_eval_le_prod {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    ‖(AutomorphicForm.unramifiedSatakeInvPoly α).eval z‖ ≤
      ∏ j : Fin n, (1 + ‖α j‖ * ‖z‖) := by
  rw [localEulerFactor_eval_unramifiedSatakeInvPoly, norm_prod]
  refine (prod_nonneg_and_le_real Finset.univ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_).2
  calc ‖(1 : ℂ) - α j * z‖
      ≤ ‖(1 : ℂ)‖ + ‖α j * z‖ := norm_sub_le 1 (α j * z)
    _ = 1 + ‖α j‖ * ‖z‖ := by rw [norm_one, norm_mul]

/-- Lower norm bound
$\prod_{j = 0}^{n - 1} (1 - \|\alpha_j\| \|z\|) \le
\|(\mathrm{unramifiedSatakeInvPoly}\,\alpha)(z)\|$ whenever $\|\alpha_j\| \|z\| \le 1$ for every
$j$. -/
theorem localEulerFactor_prod_le_norm_eval_of_norm_mul_le_one {n : ℕ} {α : Fin n → ℂ} {z : ℂ}
    (h : ∀ j : Fin n, ‖α j‖ * ‖z‖ ≤ 1) :
    (∏ j : Fin n, (1 - ‖α j‖ * ‖z‖)) ≤
      ‖(AutomorphicForm.unramifiedSatakeInvPoly α).eval z‖ := by
  rw [localEulerFactor_eval_unramifiedSatakeInvPoly, norm_prod]
  refine (prod_nonneg_and_le_real Finset.univ (fun j _ ↦ sub_nonneg.mpr (h j)) fun j _ ↦ ?_).2
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - α j * z‖ + ‖α j‖ * ‖z‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖((1 : ℂ) - α j * z) + α j * z‖ := by rw [sub_add_cancel]
      _ ≤ ‖(1 : ℂ) - α j * z‖ + ‖α j * z‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) - α j * z‖ + ‖α j‖ * ‖z‖ := by rw [norm_mul]
  linarith

/-- Two-sided strict norm bounds for `AutomorphicForm.unramifiedSatakeInvPoly` inside the
convergence disk $\|\alpha_j\| \|z\| < 1$. -/
theorem localEulerFactor_norm_bounds_of_norm_mul_lt_one {n : ℕ} {α : Fin n → ℂ} {z : ℂ}
    (h : ∀ j : Fin n, ‖α j‖ * ‖z‖ < 1) :
    0 < (∏ j : Fin n, (1 - ‖α j‖ * ‖z‖)) ∧
      (∏ j : Fin n, (1 - ‖α j‖ * ‖z‖)) ≤
        ‖(AutomorphicForm.unramifiedSatakeInvPoly α).eval z‖ ∧
      ‖(AutomorphicForm.unramifiedSatakeInvPoly α).eval z‖ ≤
        ∏ j : Fin n, (1 + ‖α j‖ * ‖z‖) :=
  ⟨Finset.prod_pos fun j _ ↦ sub_pos.mpr (h j),
    localEulerFactor_prod_le_norm_eval_of_norm_mul_le_one fun j ↦ (h j).le,
    localEulerFactor_norm_eval_le_prod α z⟩

/-- **Disk Non-Vanishing of `unramifiedSatakeInvPoly`**: whenever $\|\alpha_j\| \|z\| < 1$ for all
$j \in \mathrm{Fin}\,n$, `(unramifiedSatakeInvPoly α).eval z ≠ 0`. -/
theorem localEulerFactor_eval_ne_zero_of_norm_mul_lt_one {n : ℕ} {α : Fin n → ℂ} {z : ℂ}
    (h : ∀ j : Fin n, ‖α j‖ * ‖z‖ < 1) :
    (AutomorphicForm.unramifiedSatakeInvPoly α).eval z ≠ 0 := by
  obtain ⟨hpos, hlo, -⟩ := localEulerFactor_norm_bounds_of_norm_mul_lt_one h
  exact norm_pos_iff.mp (hpos.trans_le hlo)

/-- Norm-shifted local unramified inverse Satake polynomial
$\prod_{j = 0}^{m - 1} (1 - N(w)^{\sigma} \alpha_j X) \in \mathbb{C}[X]$ attached to a height-one
prime $w$ of a number field $E$, a unit Satake tuple $\alpha : \mathrm{Fin}\,m \to
\mathbb{C}^\times$, and a real shift $\sigma \in \mathbb{R}$, evaluating at $X = N(w)^{-s}$ to
$\prod_{j = 0}^{m - 1} (1 - \alpha_j N(w)^{-(s - \sigma)})$. -/
@[expose]
def localEulerFactorShiftedPoly {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (α : Fin m → ℂˣ) (σ : ℝ) : ℂ[X] :=
  AutomorphicForm.unramifiedSatakeInvPoly
    (fun j ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ)) * (α j : ℂ))

/-- At zero shift $\sigma = 0$, `localEulerFactorShiftedPoly w α 0` reduces to
`AutomorphicForm.unramifiedSatakeInvPoly`. -/
@[simp]
theorem localEulerFactorShiftedPoly_zero {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (α : Fin m → ℂˣ) :
    localEulerFactorShiftedPoly w α 0 =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) := by
  simp [localEulerFactorShiftedPoly]

/-- At negated shift $-\sigma$, `localEulerFactorShiftedPoly w α (-σ)` coincides with the exact
shifted factor `unramifiedSatakeInvPoly (fun k ↦ N(w)^(-σ) * α_k)` appearing in
`AutomorphicForm.exists_isobaricBaseChange_of_definiteUnitary`. -/
@[simp]
theorem localEulerFactorShiftedPoly_neg {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (α : Fin m → ℂˣ) (σ : ℝ) :
    localEulerFactorShiftedPoly w α (-σ) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ : ℂ))) * (α k : ℂ)) := by
  simp [localEulerFactorShiftedPoly, Complex.ofReal_neg]

/-- Evaluating `localEulerFactorShiftedPoly w α σ` at $X = N(w)^{-s}$ gives
$\prod_{j = 0}^{m - 1} (1 - \alpha_j N(w)^{-(s - \sigma)})$. -/
theorem localEulerFactor_eval_shiftedPoly_cpow_neg {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (α : Fin m → ℂˣ) (σ : ℝ) (s : ℂ) :
    (localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) =
      ∏ j : Fin m, (1 - (α j : ℂ) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-(s - (σ : ℂ)))) := by
  have h2 := two_le_absNorm_heightOneSpectrum w
  have hq0 : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [localEulerFactorShiftedPoly, localEulerFactor_eval_unramifiedSatakeInvPoly]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmul : ((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ)) * (α j : ℂ) *
      (Ideal.absNorm w.asIdeal : ℂ) ^ (-s) =
      (α j : ℂ) * ((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ) *
        (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) := by
    ring
  have hexp : (σ : ℂ) + -s = -(s - (σ : ℂ)) := by ring
  rw [hmul, ← Complex.cpow_add (σ : ℂ) (-s) hq0, hexp]

private lemma norm_shifted_entry_mul_cpow_neg {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (u : ℂ) (σ : ℝ) (s : ℂ) :
    ‖((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ)) * u‖ *
      ‖(Ideal.absNorm w.asIdeal : ℂ) ^ (-s)‖ =
      ‖u‖ * (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOneSpectrum w
  have hq_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by linarith
  have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (σ : ℂ),
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s), Complex.ofReal_re, Complex.neg_re,
    mul_right_comm, ← Real.rpow_add hq_pos, sub_eq_add_neg, mul_comm]

/-- Explicit two-sided norm bounds on `(localEulerFactorShiftedPoly w α σ).eval (N(w)^(-s))` for a
unit-circle Satake tuple $\|\alpha_j\| = 1$ in the half-plane $\sigma < \mathrm{Re}(s)$. -/
theorem localEulerFactor_shifted_norm_bounds_of_lt_re {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    (σ : ℝ) :
    ∀ s : ℂ, σ < s.re →
      (1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re)) ^ m ≤
        ‖(localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s))‖ ∧
      ‖(localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s))‖ ≤
        (1 + (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re)) ^ m := by
  intro s hs
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOneSpectrum w
  have hq1 : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by linarith
  have hrpow_lt : (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (sub_neg.mpr hs)
  have hterm : ∀ j : Fin m,
      ‖((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ)) * (α j : ℂ)‖ *
        ‖(Ideal.absNorm w.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re) := fun j ↦ by
    rw [norm_shifted_entry_mul_cpow_neg, hα j, one_mul]
  obtain ⟨-, hlo, hhi⟩ := localEulerFactor_norm_bounds_of_norm_mul_lt_one
    (α := fun j ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (σ : ℂ)) * (α j : ℂ))
    (z := (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))
    (fun j ↦ (hterm j).trans_lt hrpow_lt)
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Shifted Local Euler Factor Non-Vanishing under $\|\alpha_j\| \le 1$**: for every number field
$E$, prime $w$ of $\mathcal{O}_E$, tuple $\alpha : \mathrm{Fin}\,m \to \mathbb{C}^\times$ with
$\|\alpha_j\| \le 1$, and real shift $\sigma < \mathrm{Re}(s)$,
`(localEulerFactorShiftedPoly w α σ).eval (N(w)^(-s)) ≠ 0`. -/
theorem localEulerFactor_shifted_eval_ne_zero_of_norm_le_one_of_lt_re
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ ≤ 1)
    (σ : ℝ) :
    ∀ s : ℂ, σ < s.re →
      (localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 := by
  intro s hs
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOneSpectrum w
  have hq_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by linarith
  have hq1 : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by linarith
  have hrpow_pos : 0 < (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re) :=
    Real.rpow_pos_of_pos hq_pos (σ - s.re)
  have hrpow_lt : (Ideal.absNorm w.asIdeal : ℝ) ^ (σ - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (sub_neg.mpr hs)
  refine localEulerFactor_eval_ne_zero_of_norm_mul_lt_one fun j ↦ ?_
  rw [norm_shifted_entry_mul_cpow_neg]
  exact (mul_le_of_le_one_left hrpow_pos.le (hα j)).trans_lt hrpow_lt

/-- **Shifted Local Euler Factor Non-Vanishing on $\sigma < \mathrm{Re}(s)$** (Jacquet–Shalika 1981,
§1–2; Arthur–Clozel 1989, Ch. 1): for every number field $E$, height-one prime $w$ of
$\mathcal{O}_E$, unit-circle Satake tuple $\alpha : \mathrm{Fin}\,m \to \mathbb{C}^\times$
($\|\alpha_j\| = 1$), and real shift $\sigma \in \mathbb{R}$,
`(localEulerFactorShiftedPoly w α σ).eval (N(w)^(-s)) ≠ 0` whenever $\sigma < \mathrm{Re}(s)$. -/
theorem localEulerFactor_shifted_eval_ne_zero_of_lt_re
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    (σ : ℝ) :
    ∀ s : ℂ, σ < s.re →
      (localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
  fun s hs ↦ localEulerFactor_shifted_eval_ne_zero_of_norm_le_one_of_lt_re w
    (fun j ↦ (hα j).le) σ s hs

/-- **Jacquet–Shalika Closed Half-Plane Non-Vanishing (`|σ| < 1 / 2`, `1 ≤ s.re`)**: under the
unitary cuspidal shift bound $|\sigma| < 1/2$ and $\|\alpha_j\| = 1$, `localEulerFactorShiftedPoly`
vanishes nowhere on the closed half-plane $1 \le \mathrm{Re}(s)$. -/
theorem localEulerFactor_shifted_eval_ne_zero_of_abs_lt_half_of_one_le_re
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    {σ : ℝ} (hσ : |σ| < 1 / 2) {s : ℂ} (hs : 1 ≤ s.re) :
    (localEulerFactorShiftedPoly w α σ).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
  localEulerFactor_shifted_eval_ne_zero_of_lt_re w hα σ s (by linarith [(abs_lt.mp hσ).2])

/-- **Tempered Zero-Shift Non-Vanishing on `1 / 2 < s.re` (`σ = 0`)**: when $\sigma = 0$ and
$\|\alpha_j\| = 1$, `localEulerFactorShiftedPoly w α 0` (and equivalently
`AutomorphicForm.unramifiedSatakeInvPoly`) is non-vanishing on $1/2 < \mathrm{Re}(s)$. -/
theorem localEulerFactor_unshifted_eval_ne_zero_of_half_lt_re
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    (localEulerFactorShiftedPoly w α 0).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
  localEulerFactor_shifted_eval_ne_zero_of_lt_re w hα 0 s (by linarith)

/-- **Tempered Zero-Shift Non-Vanishing on `0 < s.re`**: when $\sigma = 0$ and $\|\alpha_j\| = 1$,
`(unramifiedSatakeInvPoly α).eval (N(w)^(-s)) ≠ 0` throughout the entire open right half-plane
$0 < \mathrm{Re}(s)$. -/
theorem localEulerFactor_unshifted_eval_ne_zero_of_re_pos
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    (AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ))).eval
      ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 := by
  simpa using localEulerFactor_shifted_eval_ne_zero_of_lt_re w hα 0 s hs

/-- Negated-shift companion directly matching the factor
`unramifiedSatakeInvPoly (fun k ↦ N(w)^(-σ) * α_k)` in
`AutomorphicForm.exists_isobaricBaseChange_of_definiteUnitary` when $-\sigma < \mathrm{Re}(s)$. -/
theorem localEulerFactor_negShift_eval_ne_zero_of_neg_lt_re
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) {α : Fin m → ℂˣ} (hα : ∀ j : Fin m, ‖(α j : ℂ)‖ = 1)
    (σ : ℝ) :
    ∀ s : ℂ, -σ < s.re →
      (AutomorphicForm.unramifiedSatakeInvPoly
          (fun k ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ : ℂ))) * (α k : ℂ))).eval
        ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 := by
  intro s hs
  rw [← localEulerFactorShiftedPoly_neg]
  exact localEulerFactor_shifted_eval_ne_zero_of_lt_re w hα (-σ) s hs

/-- **Isobaric Split-Place Euler Factor Non-Vanishing**: if a split-place Satake tuple
$\alpha_{\mathrm{split}} : \mathrm{Fin}\,n \to \mathbb{C}^\times$ matches an $r$-summand isobaric
product $\prod_{i = 0}^{r - 1} \prod_{k = 0}^{m_i - 1} (1 - N(w)^{-\sigma_i} \alpha_{E, i, k} X)$
with $\|\alpha_{E, i, k}\| = 1$ and $|\sigma_i| < 1/2$, then its local inverse Euler factor at $w$
vanishes nowhere on $1 \le \mathrm{Re}(s)$. -/
theorem localEulerFactor_isobaric_split_eval_ne_zero_of_abs_lt_half
    {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) {r n : ℕ} {m : Fin r → ℕ}
    {σ : Fin r → ℝ} {α_E : ∀ i : Fin r, Fin (m i) → ℂˣ} {α_split : Fin n → ℂˣ}
    (hα_E : ∀ (i : Fin r) (k : Fin (m i)), ‖(α_E i k : ℂ)‖ = 1)
    (hσ : ∀ i : Fin r, |σ i| < 1 / 2)
    (htransfer :
      (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly
          (fun k ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i k : ℂ))) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_split j : ℂ)))
    {s : ℂ} (hs : 1 ≤ s.re) :
    (AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_split j : ℂ))).eval
      ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 := by
  rw [← htransfer, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  exact localEulerFactor_negShift_eval_ne_zero_of_neg_lt_re w (hα_E i) (σ i) s
    (by linarith [(abs_lt.mp (hσ i)).1])

end ShiftedLocalEulerFactors

/-! ### 4. Rank-2 / Rank-3 Newton–Girard Evaluations and Hypothesis-Sharpness Counterexamples -/

section ConcreteRankEvaluationsAndSharpness

private lemma unramifiedSatakeInvPoly_eq_sum_coeff {n : ℕ} (α : Fin n → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly α =
      ∑ m ∈ Finset.range (n + 1),
        C ((AutomorphicForm.unramifiedSatakeInvPoly α).coeff m) * X ^ m := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      (C ((AutomorphicForm.unramifiedSatakeInvPoly α).coeff k) * X ^ k).coeff m =
        if m = k then (AutomorphicForm.unramifiedSatakeInvPoly α).coeff k else 0 := fun k ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hmn : m ≤ n
  · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [Ne.symm hkm]
    · intro hm_not
      exact absurd hmem hm_not
  · rw [Finset.sum_eq_zero fun k hk ↦ ?_]
    · rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly]
      have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      simp [MvPolynomial.esymm, hemp]
    · have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hmk : m ≠ k := by omega
      simp [hmk]

/-- **Explicit Rank-$2$ Newton–Girard Polynomial Formula**: for every $\alpha : \mathrm{Fin}\,2 \to
\mathbb{C}$,
$$P_\alpha(X) = 1 - p_1(\alpha) X + \frac{p_1(\alpha)^2 - p_2(\alpha)}{2} X^2.$$ -/
theorem satakePowerSum_fin_two_invPoly (α : Fin 2 → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly α =
      1 - C (satakePowerSum α 1) * X +
        C ((satakePowerSum α 1 ^ 2 - satakePowerSum α 2) / 2) * X ^ 2 := by
  have hc0 : (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
  rw [unramifiedSatakeInvPoly_eq_sum_coeff α, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, hc0, satakePowerSum_coeff_one,
    satakePowerSum_coeff_two]
  simp only [map_one, map_neg, pow_zero, pow_one]
  ring

/-- Rank-$2$ determinant identity $\alpha_0 \alpha_1 = \frac{1}{2}(p_1(\alpha)^2 - p_2(\alpha))$. -/
theorem satakePowerSum_fin_two_prod_eq (α : Fin 2 → ℂ) :
    α 0 * α 1 = (satakePowerSum α 1 ^ 2 - satakePowerSum α 2) / 2 := by
  have h1 : satakePowerSum α 1 = α 0 + α 1 := by
    rw [satakePowerSum, Fin.sum_univ_two]
    simp
  have h2 : satakePowerSum α 2 = α 0 ^ 2 + α 1 ^ 2 := by
    rw [satakePowerSum, Fin.sum_univ_two]
  rw [h1, h2]
  ring

/-- **Explicit Rank-$3$ Newton–Girard Polynomial Formula**: for every $\alpha : \mathrm{Fin}\,3 \to
\mathbb{C}$,
$$P_\alpha(X) = 1 - p_1(\alpha) X + \frac{p_1(\alpha)^2 - p_2(\alpha)}{2} X^2
  + \frac{-p_1(\alpha)^3 + 3 p_1(\alpha) p_2(\alpha) - 2 p_3(\alpha)}{6} X^3.$$ -/
theorem satakePowerSum_fin_three_invPoly (α : Fin 3 → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly α =
      1 - C (satakePowerSum α 1) * X +
        C ((satakePowerSum α 1 ^ 2 - satakePowerSum α 2) / 2) * X ^ 2 +
        C ((-satakePowerSum α 1 ^ 3 + 3 * satakePowerSum α 1 * satakePowerSum α 2 -
          2 * satakePowerSum α 3) / 6) * X ^ 3 := by
  have hc0 : (AutomorphicForm.unramifiedSatakeInvPoly α).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, AutomorphicForm.eval_zero_unramifiedSatakeInvPoly]
  rw [unramifiedSatakeInvPoly_eq_sum_coeff α, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hc0,
    satakePowerSum_coeff_one, satakePowerSum_coeff_two, satakePowerSum_coeff_three]
  simp only [map_one, map_neg, pow_zero, pow_one]
  ring

/-- Rank-$3$ determinant identity
$\alpha_0 \alpha_1 \alpha_2 = \frac{1}{6}(p_1(\alpha)^3 - 3 p_1(\alpha) p_2(\alpha) +
2 p_3(\alpha))$. -/
theorem satakePowerSum_fin_three_prod_eq (α : Fin 3 → ℂ) :
    α 0 * α 1 * α 2 =
      (satakePowerSum α 1 ^ 3 - 3 * satakePowerSum α 1 * satakePowerSum α 2 +
        2 * satakePowerSum α 3) / 6 := by
  have h1 : satakePowerSum α 1 = α 0 + α 1 + α 2 := by
    rw [satakePowerSum, Fin.sum_univ_three]
    simp
  have h2 : satakePowerSum α 2 = α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 := by
    rw [satakePowerSum, Fin.sum_univ_three]
  have h3 : satakePowerSum α 3 = α 0 ^ 3 + α 1 ^ 3 + α 2 ^ 3 := by
    rw [satakePowerSum, Fin.sum_univ_three]
  rw [h1, h2, h3]
  ring

/-- **Sharpness of $n$ Power Sums in Rank $2$ (`(1, -1)` vs `(i, -i)`)**: the unit-circle pairs
$\alpha_1 = (1, -1)$ and $\alpha_2 = (i, -i)$ satisfy $p_1(\alpha_1) = p_1(\alpha_2) = 0$
(matching on all $m \in \{1, \dots, n - 1\}$), yet $p_2(\alpha_1) = 2 \neq -2 = p_2(\alpha_2)$,
$P_{\alpha_1}(X) = 1 - X^2 \neq 1 + X^2 = P_{\alpha_2}(X)$, and their Satake multisets are
distinct. -/
theorem satakePowerSum_sharpness_fin_two_one_power_sum :
    let α₁ : Fin 2 → ℂ := ![1, -1]
    let α₂ : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    (∀ j : Fin 2, ‖α₁ j‖ = 1 ∧ ‖α₂ j‖ = 1) ∧
    (∀ m ∈ Finset.Icc 1 1, satakePowerSum α₁ m = satakePowerSum α₂ m) ∧
    satakePowerSum α₁ 1 = 0 ∧
    satakePowerSum α₁ 2 = 2 ∧
    satakePowerSum α₂ 2 = -2 ∧
    satakePowerSum α₁ 2 ≠ satakePowerSum α₂ 2 ∧
    AutomorphicForm.unramifiedSatakeInvPoly α₁ = 1 - X ^ 2 ∧
    AutomorphicForm.unramifiedSatakeInvPoly α₂ = 1 + X ^ 2 ∧
    AutomorphicForm.unramifiedSatakeInvPoly α₁ ≠ AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
    splitSatakeMultiset α₁ ≠ splitSatakeMultiset α₂ := by
  dsimp only
  have hp1_1 : satakePowerSum ![1, -1] 1 = 0 := by
    rw [satakePowerSum, Fin.sum_univ_two]
    norm_num
  have hp1_2 : satakePowerSum ![Complex.I, -Complex.I] 1 = 0 := by
    rw [satakePowerSum, Fin.sum_univ_two]
    simp
  have hp2_1 : satakePowerSum ![1, -1] 2 = 2 := by
    rw [satakePowerSum, Fin.sum_univ_two]
    norm_num
  have hp2_2 : satakePowerSum ![Complex.I, -Complex.I] 2 = -2 := by
    rw [satakePowerSum, Fin.sum_univ_two]
    simp
    norm_num
  have hpoly1 : AutomorphicForm.unramifiedSatakeInvPoly ![1, -1] = 1 - X ^ 2 := by
    rw [satakePowerSum_fin_two_invPoly, hp1_1, hp2_1]
    norm_num
    ring
  have hpoly2 : AutomorphicForm.unramifiedSatakeInvPoly ![Complex.I, -Complex.I] = 1 + X ^ 2 := by
    rw [satakePowerSum_fin_two_invPoly, hp1_2, hp2_2]
    norm_num
  have hpoly_ne : AutomorphicForm.unramifiedSatakeInvPoly ![1, -1] ≠
      AutomorphicForm.unramifiedSatakeInvPoly ![Complex.I, -Complex.I] := by
    intro heq
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff 2) heq
    rw [hpoly1, hpoly2, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at hc
    norm_num at hc
  refine ⟨fun j ↦ ?_, fun m hm ↦ ?_, hp1_1, hp2_1, hp2_2, by norm_num [hp2_1, hp2_2], hpoly1,
    hpoly2, hpoly_ne,
    mt (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mp hpoly_ne⟩
  · fin_cases j <;> simp
  · rw [Finset.mem_Icc] at hm
    have hm1 : m = 1 := by omega
    rw [hm1, hp1_1, hp1_2]

/-- **Sharpness of $n$ Power Sums in Rank $3$**: there exist two unit-circle triples
$\alpha_1, \alpha_2 : \mathrm{Fin}\,3 \to \mathbb{C}$ whose power sums agree on all
$m \in \{1, 2\}$ ($p_1 = p_2 = 0$), yet $p_3(\alpha_1) = 3 \neq -3 = p_3(\alpha_2)$ and
$P_{\alpha_1}(X) = 1 - X^3 \neq 1 + X^3 = P_{\alpha_2}(X)$. -/
theorem satakePowerSum_sharpness_fin_three_two_power_sums :
    ∃ α₁ α₂ : Fin 3 → ℂ,
      (∀ j : Fin 3, ‖α₁ j‖ = 1 ∧ ‖α₂ j‖ = 1) ∧
      (∀ m ∈ Finset.Icc 1 2, satakePowerSum α₁ m = satakePowerSum α₂ m) ∧
      satakePowerSum α₁ 3 = 3 ∧
      satakePowerSum α₂ 3 = -3 ∧
      AutomorphicForm.unramifiedSatakeInvPoly α₁ ≠ AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
      splitSatakeMultiset α₁ ≠ splitSatakeMultiset α₂ := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let ω₂ : ℂ := ⟨-1 / 2, -Real.sqrt 3 / 2⟩
  let α₁ : Fin 3 → ℂ := ![1, ω, ω₂]
  let α₂ : Fin 3 → ℂ := ![-1, -ω, -ω₂]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_ω : ‖ω‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    nlinarith [hsq3]
  have hnorm_ω₂ : ‖ω₂‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    nlinarith [hsq3]
  have hsum1 : 1 + ω + ω₂ = 0 := by
    apply Complex.ext <;> simp [ω, ω₂] <;> ring
  have hω_sq : ω ^ 2 = ω₂ := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, ω, ω₂]
      nlinarith [hsq3]
    · simp only [sq, Complex.mul_im, ω, ω₂]
      ring
  have hω₂_sq : ω₂ ^ 2 = ω := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, ω, ω₂]
      nlinarith [hsq3]
    · simp only [sq, Complex.mul_im, ω, ω₂]
      ring
  have hω_cube : ω ^ 3 = 1 := by
    rw [pow_succ ω 2, hω_sq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re, ω, ω₂]
      nlinarith [hsq3]
    · simp only [Complex.mul_im, Complex.one_im, ω, ω₂]
      ring
  have hω₂_cube : ω₂ ^ 3 = 1 := by
    rw [pow_succ ω₂ 2, hω₂_sq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re, ω, ω₂]
      nlinarith [hsq3]
    · simp only [Complex.mul_im, Complex.one_im, ω, ω₂]
      ring
  have hp1_1 : satakePowerSum α₁ 1 = 0 := by
    rw [satakePowerSum, Fin.sum_univ_three]
    simpa [α₁] using hsum1
  have hp2_1 : satakePowerSum α₁ 2 = 0 := by
    rw [satakePowerSum, Fin.sum_univ_three]
    simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [one_pow, hω_sq, hω₂_sq]
    linear_combination hsum1
  have hp3_1 : satakePowerSum α₁ 3 = 3 := by
    rw [satakePowerSum, Fin.sum_univ_three]
    simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [one_pow, hω_cube, hω₂_cube]
    norm_num
  have hneg_α : α₂ = fun j ↦ (-1 : ℂ) * α₁ j := by
    ext j
    fin_cases j <;> simp [α₁, α₂]
  have hp1_2 : satakePowerSum α₂ 1 = 0 := by
    rw [hneg_α, satakePowerSum_smul, hp1_1, mul_zero]
  have hp2_2 : satakePowerSum α₂ 2 = 0 := by
    rw [hneg_α, satakePowerSum_smul, hp2_1, mul_zero]
  have hp3_2 : satakePowerSum α₂ 3 = -3 := by
    rw [hneg_α, satakePowerSum_smul, hp3_1]
    norm_num
  have hpoly_ne : AutomorphicForm.unramifiedSatakeInvPoly α₁ ≠
      AutomorphicForm.unramifiedSatakeInvPoly α₂ := by
    intro heq
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff 3) heq
    rw [satakePowerSum_coeff_three, satakePowerSum_coeff_three, hp1_1, hp2_1, hp3_1, hp1_2, hp2_2,
      hp3_2] at hc
    norm_num at hc
  refine ⟨α₁, α₂, fun j ↦ ?_, fun m hm ↦ ?_, hp3_1, hp3_2, hpoly_ne,
    mt (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mp hpoly_ne⟩
  · fin_cases j <;> simp [α₁, α₂, hnorm_ω, hnorm_ω₂]
  · rw [Finset.mem_Icc] at hm
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [hp1_1, hp1_2]
    · rw [hp2_1, hp2_2]

/-- **Sharpness of $\sigma < \mathrm{Re}(s)$ at the Boundary $s = \sigma$**: for every number field
$E$, height-one prime $w$ of $\mathcal{O}_E$, positive rank $m \ge 1$, and real shift $\sigma \in
\mathbb{R}$, the trivial unit-circle Satake tuple $\alpha = 1$ satisfies
`(localEulerFactorShiftedPoly w (fun _ ↦ 1) σ).eval (N(w)^(-σ)) = 0` at $s = \sigma$. -/
theorem localEulerFactor_sharpness_shifted_eval_eq_zero_at_shift
    {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    let α : Fin m → ℂˣ := fun _ ↦ 1
    (∀ j : Fin m, ‖(α j : ℂ)‖ = 1) ∧
    ((σ : ℂ)).re = σ ∧
    (localEulerFactorShiftedPoly w α σ).eval
      ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ : ℂ))) = 0 := by
  refine ⟨fun _ ↦ by simp, Complex.ofReal_re σ, ?_⟩
  rw [localEulerFactor_eval_shiftedPoly_cpow_neg, sub_self, neg_zero, Complex.cpow_zero]
  simp only [Units.val_one, mul_one, sub_self, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact zero_pow (by omega)

/-- Companion boundary-vanishing sharpness at $s = -\sigma$ for the negated-shift expression
`unramifiedSatakeInvPoly (fun _ ↦ N(w)^(-σ) * 1)`. -/
theorem localEulerFactor_sharpness_negShift_eval_eq_zero_at_neg_shift
    {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    (AutomorphicForm.unramifiedSatakeInvPoly
        (fun _ : Fin m ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ : ℂ))) * ((1 : ℂˣ) : ℂ))).eval
      ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(-(σ : ℂ)))) = 0 := by
  rw [← localEulerFactorShiftedPoly_neg, ← Complex.ofReal_neg]
  exact (localEulerFactor_sharpness_shifted_eval_eq_zero_at_shift w hm (-σ)).2.2

/-- **Sharpness of $q \neq 0$ in `sphericalHeckeScalar` Rigidity**: when $q = 0$, the half-integral
modulus $0^{1/2} = 0$ annihilates $e_1$, so $\alpha_1 = (1, 1)$ and $\alpha_2 = (-1, -1)$ have
identical `sphericalHeckeScalar 0 2 (k.1 + 1)` values for all $k \in \mathrm{Fin}\,2$, yet distinct
inverse Satake polynomials and distinct Satake multisets. -/
theorem sphericalHeckeScalar_sharpness_zero_q :
    let α₁ : Fin 2 → ℂ := ![1, 1]
    let α₂ : Fin 2 → ℂ := ![-1, -1]
    (∀ k : Fin 2,
      sphericalHeckeScalar 0 2 (k.1 + 1) α₁ = sphericalHeckeScalar 0 2 (k.1 + 1) α₂) ∧
    AutomorphicForm.unramifiedSatakeInvPoly α₁ ≠ AutomorphicForm.unramifiedSatakeInvPoly α₂ ∧
    splitSatakeMultiset α₁ ≠ splitSatakeMultiset α₂ := by
  dsimp only
  have heig : ∀ k : Fin 2,
      sphericalHeckeScalar 0 2 (k.1 + 1) ![1, 1] =
        sphericalHeckeScalar 0 2 (k.1 + 1) ![-1, -1] := fun k ↦ by
    fin_cases k
    · change sphericalHeckeScalar 0 2 1 ![1, 1] = sphericalHeckeScalar 0 2 1 ![-1, -1]
      simp [sphericalHeckeScalar]
    · change sphericalHeckeScalar 0 2 2 ![1, 1] = sphericalHeckeScalar 0 2 2 ![-1, -1]
      rw [sphericalHeckeScalar_self, sphericalHeckeScalar_self, Fin.prod_univ_two,
        Fin.prod_univ_two]
      norm_num
  have hpoly_ne : AutomorphicForm.unramifiedSatakeInvPoly ![1, 1] ≠
      AutomorphicForm.unramifiedSatakeInvPoly ![-1, -1] := by
    intro heq
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff 1) heq
    rw [satakePowerSum_coeff_one, satakePowerSum_coeff_one, satakePowerSum, satakePowerSum,
      Fin.sum_univ_two, Fin.sum_univ_two] at hc
    norm_num at hc
  exact ⟨heig, hpoly_ne,
    mt (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mp hpoly_ne⟩

end ConcreteRankEvaluationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
