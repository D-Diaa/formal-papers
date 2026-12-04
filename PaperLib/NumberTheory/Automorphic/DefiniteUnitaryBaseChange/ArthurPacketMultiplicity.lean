/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arthur Centralizer $2$-Groups, Packet Multiplicity Inversion, and Conjugate-Self-Dual Partitions

For an Arthur or Langlands parameter $\psi = \boxplus_{i = 1}^r \psi_i$ of a definite unitary group
$\mathrm{U}(J)$ over a CM field $E / E^+$ decomposed into $r$ distinct conjugate-self-dual simple
constituents, the global centralizer $2$-group $S_\psi \cong (\mathbb{Z} / 2\mathbb{Z})^r$ governs
discrete automorphic multiplicities across local-global $L$-packets via endoscopic character
identities, while the Moeglin–Waldspurger Speh shift string and involutive orbit parity constrain
the admissible isobaric base-change partitions $\sum_{i = 1}^r m_i = n$ on
$\mathrm{GL}_n(\mathbb{A}_E)$.

This module develops four self-contained pillars under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Arthur Centralizer $2$-Group $S_\psi = (\mathbb{Z} / 2\mathbb{Z})^r$ and $L$-Packet
   Multiplicity Fourier Inversion**: componentwise XOR group operations on `Fin r → Bool`, the sign
   pairing `packetSignChar ε s = ∏ i, if ε i && s i then -1 else 1`, exact character orthogonality
   over both `s` and `ε`, the endoscopic multiplicity projector `packetMultiplicityProj`, Fourier
   multiplicity reconstruction, the stable packet sum identity, equidistribution when proper
   elliptic endoscopic terms vanish, and the Parseval identity.
2. **Moeglin–Waldspurger Speh Shift String and Regular-Weight Speh Exclusion**: the residual
   shift string `moeglinWaldspurgerShift d j = ((d : ℝ) - 1) / 2 - j`, reversal anti-symmetry,
   zero-sum, strict decrease, top non-tempered bound $2 \sigma_{d, 0} = d - 1 \ge 1$ for $d \ge 2$,
   exact even/odd $d$ integrality dichotomy, $(m - 1)(d - 1)$ Harish-Chandra parity obstruction and
   constant-weight Speh grid collision against `IsRegularCAlgebraicWeight`, and unconditional shift
   vanishing $\sigma_0 = 0$ for fixed points and $r = 1$ base-change lifts.
3. **Odd-Rank Involutive Fixed-Point Theorem and Rogawski $\mathrm{U}(3)$ Classification**: exact
   orbit-sum decomposition into $\tau$-fixed indices and paired orbits $i < \tau(i)$, vanishing of
   weighted global central shifts, existence of a $\tau$-fixed odd-rank summand with $\sigma_{i_0}
   = 0$ whenever $n = \sum_i m_i$ is odd, and full classification for $n \in \{1, 2, 3\}$, proving
   in particular that the endoscopic $(2, 1)$ partition for $\mathrm{U}(3)$ forces
   $\tau = \mathrm{id}$ and $\sigma_0 = \sigma_1 = 0$.
4. **Concrete Realizations and Hypothesis-Sharpness Counterexamples**: even-rank fixed-point-free
   swapped shifts at $n = 2$, odd-rank non-involutive $3$-cycle fixed-point-free counterexamples at
   $n = 3$, and Rogawski-type endoscopic multiplicity projection with a vanishing packet member.

## Main definitions

- `packetTwoGroupOne`, `packetTwoGroupMul`, `packetTwoGroupSingle`, `packetTwoGroupTranslateEquiv`:
  componentwise XOR group operations and translations on $(\mathbb{Z} / 2\mathbb{Z})^r$.
- `packetSignChar`, `packetMultiplicityProj`: canonical $\pm 1$ character pairing on
  `Fin r → Bool` and normalized Fourier multiplicity projector on endoscopic trace functions.
- `moeglinWaldspurgerShift`: Moeglin–Waldspurger residual Speh shift string
  $j \mapsto (d - 1) / 2 - j$ on `Fin d`.

## Main results

- `packetSignChar_orthogonality_right`, `packetSignChar_orthogonality_left`,
  `packetMultiplicityProj_fourier_inversion`, `packetMultiplicityProj_sum_eq_stable`,
  `packetMultiplicityProj_parseval`.
- `moeglinWaldspurgerShift_rev`, `moeglinWaldspurgerShift_sum_eq_zero`,
  `moeglinWaldspurgerShift_strictAnti`, `moeglinWaldspurgerShift_top_of_two_le`,
  `moeglinWaldspurgerShift_even_odd_dichotomy`,
  `moeglinWaldspurgerShift_parity_obstruction_regularWeight`,
  `moeglinWaldspurgerShift_constantWeight_speh_collision`,
  `conjugateSelfDualPartition_shift_eq_zero_of_eq_neg`,
  `conjugateSelfDualPartition_shift_zero_of_length_eq_one`.
- `conjugateSelfDualPartition_sum_eq_fixed_add_two_mul_lt`,
  `conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum`,
  `conjugateSelfDualPartition_rank_three_classification`.
- `conjugateSelfDualPartition_even_rank_two_fixedPointFree`,
  `conjugateSelfDualPartition_exists_noninvolutive_odd_rank_without_fixedPoint`,
  `packetMultiplicityProj_exists_nonuniform_with_zero_constituent`.

## References

- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and $L$-functions*, Vol. I, Perspectives in Mathematics
  **10**, Academic Press (1990), §4, 77–159.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), Thm. 5.1 &
  Cor. 5.3.
- C. Moeglin and J.-L. Waldspurger, *Le spectre résiduel de $\mathrm{GL}(n)$*, Ann. Sci. École
  Norm. Sup. (4) **22** (1989), no. 4, 605–674 (`doi:10.24033/asens.1595`).
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), ISBN 978-0-691-08587-6, §11–13.

## Tags

Arthur packet, endoscopic multiplicity, Fourier inversion, Speh representation, Moeglin-Waldspurger,
conjugate self-dual partition, unitary base change
-/

public noncomputable section

open Complex
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Arthur Centralizer $2$-Group $S_\psi$ and $L$-Packet Multiplicity Fourier Inversion -/

section PacketMultiplicityFourier

/-- Identity element `fun _ ↦ false` of the Arthur centralizer $2$-group
$S_\psi = (\mathbb{Z} / 2\mathbb{Z})^r$ modeled on `Fin r → Bool`. -/
@[expose]
def packetTwoGroupOne (r : ℕ) : Fin r → Bool :=
  fun _ ↦ false

/-- Componentwise XOR multiplication on the Arthur centralizer $2$-group
$S_\psi = (\mathbb{Z} / 2\mathbb{Z})^r$ modeled on `Fin r → Bool`. -/
@[expose]
def packetTwoGroupMul {r : ℕ} (s₁ s₂ : Fin r → Bool) : Fin r → Bool :=
  fun i ↦ bne (s₁ i) (s₂ i)

/-- Standard $i$-th generator of $(\mathbb{Z} / 2\mathbb{Z})^r$, equal to `true` at `i` and `false`
elsewhere. -/
@[expose]
def packetTwoGroupSingle {r : ℕ} (i : Fin r) : Fin r → Bool :=
  fun j ↦ if j = i then true else false

/-- Commutativity of componentwise XOR on `Fin r → Bool`. -/
theorem packetTwoGroupMul_comm {r : ℕ} (s₁ s₂ : Fin r → Bool) :
    packetTwoGroupMul s₁ s₂ = packetTwoGroupMul s₂ s₁ := by
  ext i
  change bne (s₁ i) (s₂ i) = bne (s₂ i) (s₁ i)
  cases s₁ i <;> cases s₂ i <;> rfl

/-- Associativity of componentwise XOR on `Fin r → Bool`. -/
theorem packetTwoGroupMul_assoc {r : ℕ} (s₁ s₂ s₃ : Fin r → Bool) :
    packetTwoGroupMul (packetTwoGroupMul s₁ s₂) s₃ =
      packetTwoGroupMul s₁ (packetTwoGroupMul s₂ s₃) := by
  ext i
  change bne (bne (s₁ i) (s₂ i)) (s₃ i) = bne (s₁ i) (bne (s₂ i) (s₃ i))
  cases s₁ i <;> cases s₂ i <;> cases s₃ i <;> rfl

/-- Left identity law for `packetTwoGroupOne` under `packetTwoGroupMul`. -/
@[simp]
theorem packetTwoGroupMul_one_left {r : ℕ} (s : Fin r → Bool) :
    packetTwoGroupMul (packetTwoGroupOne r) s = s := by
  ext i
  change bne false (s i) = s i
  cases s i <;> rfl

/-- Right identity law for `packetTwoGroupOne` under `packetTwoGroupMul`. -/
@[simp]
theorem packetTwoGroupMul_one_right {r : ℕ} (s : Fin r → Bool) :
    packetTwoGroupMul s (packetTwoGroupOne r) = s := by
  ext i
  change bne (s i) false = s i
  cases s i <;> rfl

/-- Exponent-$2$ involutivity `packetTwoGroupMul s s = packetTwoGroupOne r` on
$(\mathbb{Z} / 2\mathbb{Z})^r$. -/
@[simp]
theorem packetTwoGroupMul_self {r : ℕ} (s : Fin r → Bool) :
    packetTwoGroupMul s s = packetTwoGroupOne r := by
  ext i
  change bne (s i) (s i) = false
  cases s i <;> rfl

/-- Two elements of `Fin r → Bool` have trivial XOR product iff they are equal. -/
theorem packetTwoGroupMul_eq_one_iff {r : ℕ} (s₁ s₂ : Fin r → Bool) :
    packetTwoGroupMul s₁ s₂ = packetTwoGroupOne r ↔ s₁ = s₂ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ packetTwoGroupMul_self s₁⟩
  have hi : bne (s₁ i) (s₂ i) = false := congrFun h i
  cases h1 : s₁ i <;> cases h2 : s₂ i
  · rfl
  · rw [h1, h2] at hi; cases hi
  · rw [h1, h2] at hi; cases hi
  · rfl

/-- Involutive translation bijection `s ↦ packetTwoGroupMul s₀ s` on `Fin r → Bool`. -/
def packetTwoGroupTranslateEquiv {r : ℕ} (s₀ : Fin r → Bool) :
    (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun := packetTwoGroupMul s₀
  invFun := packetTwoGroupMul s₀
  left_inv s := by
    rw [← packetTwoGroupMul_assoc, packetTwoGroupMul_self, packetTwoGroupMul_one_left]
  right_inv s := by
    rw [← packetTwoGroupMul_assoc, packetTwoGroupMul_self, packetTwoGroupMul_one_left]

/-- Canonical bilinear sign character pairing
$\langle \varepsilon, s \rangle = \prod_{i = 0}^{r - 1} (-1)^{\varepsilon_i s_i} \in \{1, -1\}
\subset \mathbb{C}$ on the Arthur centralizer $2$-group $S_\psi = (\mathbb{Z} / 2\mathbb{Z})^r$. -/
@[expose]
def packetSignChar {r : ℕ} (ε s : Fin r → Bool) : ℂ :=
  ∏ i : Fin r, if ε i && s i then -1 else 1

/-- Symmetry `packetSignChar ε s = packetSignChar s ε` of the character pairing on
`Fin r → Bool`. -/
theorem packetSignChar_comm {r : ℕ} (ε s : Fin r → Bool) :
    packetSignChar ε s = packetSignChar s ε := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Bool.and_comm]

/-- Evaluating `packetSignChar` at the trivial character `fun _ ↦ false` yields $1$. -/
@[simp]
theorem packetSignChar_false_left {r : ℕ} (s : Fin r → Bool) :
    packetSignChar (fun _ ↦ false) s = 1 := by
  simp [packetSignChar]

/-- Evaluating `packetSignChar` at the identity centralizer element `fun _ ↦ false` yields $1$. -/
@[simp]
theorem packetSignChar_false_right {r : ℕ} (ε : Fin r → Bool) :
    packetSignChar ε (fun _ ↦ false) = 1 := by
  simp [packetSignChar]

/-- Every character value `packetSignChar ε s` lies in $\{1, -1\} \subset \mathbb{C}$. -/
theorem packetSignChar_eq_one_or_neg_one {r : ℕ} (ε s : Fin r → Bool) :
    packetSignChar ε s = 1 ∨ packetSignChar ε s = -1 := by
  suffices ∀ u : Finset (Fin r),
      (∏ i ∈ u, (if ε i && s i then (-1 : ℂ) else 1)) = 1 ∨
        (∏ i ∈ u, (if ε i && s i then (-1 : ℂ) else 1)) = -1 from
    this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => exact Or.inl Finset.prod_empty
  | insert i t hit ih =>
    rw [Finset.prod_insert hit]
    rcases ih with h1 | hm1 <;> cases (ε i && s i)
    · left; rw [h1]; norm_num
    · right; rw [h1]; norm_num
    · right; rw [hm1]; norm_num
    · left; rw [hm1]; norm_num

/-- Squaring `packetSignChar ε s` yields $1$. -/
@[simp]
theorem packetSignChar_mul_self {r : ℕ} (ε s : Fin r → Bool) :
    packetSignChar ε s * packetSignChar ε s = 1 := by
  rcases packetSignChar_eq_one_or_neg_one ε s with h | h <;> rw [h] <;> norm_num

/-- `packetSignChar ε s` is real-valued, hence invariant under complex conjugation. -/
@[simp]
theorem packetSignChar_conj {r : ℕ} (ε s : Fin r → Bool) :
    conj (packetSignChar ε s) = packetSignChar ε s := by
  rcases packetSignChar_eq_one_or_neg_one ε s with h | h <;> rw [h] <;> simp

/-- Every character value `packetSignChar ε s` has complex norm $1$. -/
@[simp]
theorem packetSignChar_norm {r : ℕ} (ε s : Fin r → Bool) :
    ‖packetSignChar ε s‖ = 1 := by
  rcases packetSignChar_eq_one_or_neg_one ε s with h | h <;> rw [h] <;> norm_num

/-- Homomorphism law in the second argument: `packetSignChar ε` converts componentwise XOR
`packetTwoGroupMul` into complex multiplication. -/
theorem packetSignChar_packetTwoGroupMul_right {r : ℕ} (ε s₁ s₂ : Fin r → Bool) :
    packetSignChar ε (packetTwoGroupMul s₁ s₂) =
      packetSignChar ε s₁ * packetSignChar ε s₂ := by
  unfold packetSignChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (if ε i && bne (s₁ i) (s₂ i) then (-1 : ℂ) else 1) =
    (if ε i && s₁ i then (-1 : ℂ) else 1) * (if ε i && s₂ i then (-1 : ℂ) else 1)
  cases ε i <;> cases s₁ i <;> cases s₂ i <;> norm_num

/-- Homomorphism law in the first argument: `s ↦ packetSignChar · s` converts componentwise XOR
`packetTwoGroupMul` into complex multiplication. -/
theorem packetSignChar_packetTwoGroupMul_left {r : ℕ} (ε₁ ε₂ s : Fin r → Bool) :
    packetSignChar (packetTwoGroupMul ε₁ ε₂) s =
      packetSignChar ε₁ s * packetSignChar ε₂ s := by
  rw [packetSignChar_comm, packetSignChar_packetTwoGroupMul_right, packetSignChar_comm ε₁,
    packetSignChar_comm ε₂]

/-- Evaluating `packetSignChar` on the $i$-th standard generator `packetTwoGroupSingle i` on the
left extracts the $i$-th coordinate sign `if s i then -1 else 1`. -/
theorem packetSignChar_single_left {r : ℕ} (i : Fin r) (s : Fin r → Bool) :
    packetSignChar (packetTwoGroupSingle i) s = if s i then -1 else 1 := by
  unfold packetSignChar packetTwoGroupSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Evaluating `packetSignChar` on `packetTwoGroupSingle i` on the right extracts the $i$-th
coordinate sign `if ε i then -1 else 1`. -/
theorem packetSignChar_single_right {r : ℕ} (ε : Fin r → Bool) (i : Fin r) :
    packetSignChar ε (packetTwoGroupSingle i) = if ε i then -1 else 1 := by
  rw [packetSignChar_comm, packetSignChar_single_left]

/-- Distinct sign tuples define distinct characters on `Fin r → Bool`. -/
theorem packetSignChar_injective_left (r : ℕ) :
    Function.Injective (@packetSignChar r) := by
  intro ε₁ ε₂ h
  ext i
  have hi := congrFun h (packetTwoGroupSingle i)
  rw [packetSignChar_single_right, packetSignChar_single_right] at hi
  cases h1 : ε₁ i <;> cases h2 : ε₂ i
  · rfl
  · rw [h1, h2] at hi; norm_num at hi
  · rw [h1, h2] at hi; norm_num at hi
  · rfl

private lemma sum_prod_fin_bool {r : ℕ} (f : Fin r → Bool → ℂ) :
    (∑ s : Fin r → Bool, ∏ i : Fin r, f i (s i)) =
      ∏ i : Fin r, (f i false + f i true) := by
  induction r with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ ↦ false} := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim s (fun _ ↦ false)
    rw [huniv, Finset.sum_singleton]
    simp
  | succ r ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Bool))]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← Finset.mul_sum, ih]
    rw [← add_mul, add_comm (f 0 true) (f 0 false)]

/-- Summing `packetSignChar ε s` over all $s \in (\mathbb{Z} / 2\mathbb{Z})^r$ yields $2^r$ when
$\varepsilon$ is trivial and $0$ otherwise. -/
theorem packetSignChar_sum_right {r : ℕ} (ε : Fin r → Bool) :
    (∑ s : Fin r → Bool, packetSignChar ε s) =
      if ε = fun _ ↦ false then (2 : ℂ) ^ r else 0 := by
  unfold packetSignChar
  rw [sum_prod_fin_bool (fun i b ↦ if ε i && b then (-1 : ℂ) else 1)]
  by_cases hε : ε = fun _ ↦ false
  · simp only [hε, ↓reduceIte]
    norm_num
  · simp only [hε, ↓reduceIte]
    have hex : ∃ i : Fin r, ε i = true := by
      by_contra hall
      apply hε
      ext i
      cases h : ε i
      · rfl
      · exact False.elim (hall ⟨i, h⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi₀]
    norm_num

/-- Dual character sum over $\varepsilon \in (\mathbb{Z} / 2\mathbb{Z})^r$: equals $2^r$ at
$s = 0$ and $0$ otherwise. -/
theorem packetSignChar_sum_left {r : ℕ} (s : Fin r → Bool) :
    (∑ ε : Fin r → Bool, packetSignChar ε s) =
      if s = fun _ ↦ false then (2 : ℂ) ^ r else 0 := by
  simp_rw [packetSignChar_comm _ s]
  exact packetSignChar_sum_right s

/-- **First Orthogonality Relation for Arthur $2$-Group Sign Characters**: summing
`packetSignChar ε₁ s * packetSignChar ε₂ s` over $s \in (\mathbb{Z} / 2\mathbb{Z})^r$ gives $2^r$
if $\varepsilon_1 = \varepsilon_2$ and $0$ otherwise. -/
theorem packetSignChar_orthogonality_right {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    (∑ s : Fin r → Bool, packetSignChar ε₁ s * packetSignChar ε₂ s) =
      if ε₁ = ε₂ then (2 : ℂ) ^ r else 0 := by
  simp_rw [← packetSignChar_packetTwoGroupMul_left]
  rw [packetSignChar_sum_right]
  have heq : (packetTwoGroupMul ε₁ ε₂ = fun _ ↦ false) ↔ ε₁ = ε₂ :=
    packetTwoGroupMul_eq_one_iff ε₁ ε₂
  simp only [heq]

/-- **Dual Orthogonality Relation for Arthur $2$-Group Sign Characters**: summing
`packetSignChar ε s₁ * packetSignChar ε s₂` over $\varepsilon \in (\mathbb{Z} / 2\mathbb{Z})^r$
gives $2^r$ if $s_1 = s_2$ and $0$ otherwise. -/
theorem packetSignChar_orthogonality_left {r : ℕ} (s₁ s₂ : Fin r → Bool) :
    (∑ ε : Fin r → Bool, packetSignChar ε s₁ * packetSignChar ε s₂) =
      if s₁ = s₂ then (2 : ℂ) ^ r else 0 := by
  simp_rw [packetSignChar_comm _ s₁, packetSignChar_comm _ s₂]
  exact packetSignChar_orthogonality_right s₁ s₂

/-- **Arthur $L$-Packet Multiplicity Projector** (Labesse 2011, Thm. 5.1; Rogawski 1990, §11–13):
given an endoscopic trace assignment $T_{\mathrm{end}} : (\mathbb{Z} / 2\mathbb{Z})^r \to
\mathbb{C}$ on $S_\psi$, projects out the multiplicity coefficient of the $\varepsilon$-constituent
via $2^{-r} \sum_{s \in S_\psi} \varepsilon(s) T_{\mathrm{end}}(s)$. -/
@[expose]
def packetMultiplicityProj {r : ℕ} (T_end : (Fin r → Bool) → ℂ) (ε : Fin r → Bool) : ℂ :=
  ((2 : ℂ) ^ r)⁻¹ * ∑ s : Fin r → Bool, packetSignChar ε s * T_end s

/-- Additivity of `packetMultiplicityProj` in the endoscopic trace function `T_end`. -/
theorem packetMultiplicityProj_add {r : ℕ} (T₁ T₂ : (Fin r → Bool) → ℂ) (ε : Fin r → Bool) :
    packetMultiplicityProj (fun s ↦ T₁ s + T₂ s) ε =
      packetMultiplicityProj T₁ ε + packetMultiplicityProj T₂ ε := by
  unfold packetMultiplicityProj
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

/-- Complex scalar linearity of `packetMultiplicityProj` in the endoscopic trace function
`T_end`. -/
theorem packetMultiplicityProj_smul {r : ℕ} (c : ℂ) (T_end : (Fin r → Bool) → ℂ)
    (ε : Fin r → Bool) :
    packetMultiplicityProj (fun s ↦ c * T_end s) ε = c * packetMultiplicityProj T_end ε := by
  unfold packetMultiplicityProj
  have hsum : (∑ s : Fin r → Bool, packetSignChar ε s * (c * T_end s)) =
      c * ∑ s : Fin r → Bool, packetSignChar ε s * T_end s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum]
  ring

/-- **Translation Modulation Formula for `packetMultiplicityProj`**: translating the endoscopic
trace function along `packetTwoGroupTranslateEquiv s₀` multiplies the $\varepsilon$-projected
multiplicity by the sign character value `packetSignChar ε s₀`. -/
theorem packetMultiplicityProj_comp_translate {r : ℕ} (s₀ : Fin r → Bool)
    (T_end : (Fin r → Bool) → ℂ) (ε : Fin r → Bool) :
    packetMultiplicityProj (T_end ∘ packetTwoGroupTranslateEquiv s₀) ε =
      packetSignChar ε s₀ * packetMultiplicityProj T_end ε := by
  unfold packetMultiplicityProj
  let g : (Fin r → Bool) → ℂ :=
    fun u ↦ packetSignChar ε (packetTwoGroupTranslateEquiv s₀ u) * T_end u
  have hreindex : (∑ s : Fin r → Bool,
      packetSignChar ε s * T_end (packetTwoGroupTranslateEquiv s₀ s)) =
      ∑ u : Fin r → Bool, g u := by
    rw [← Equiv.sum_comp (packetTwoGroupTranslateEquiv s₀) g]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [g]
    have hinv : packetTwoGroupTranslateEquiv s₀ (packetTwoGroupTranslateEquiv s₀ s) = s :=
      (packetTwoGroupTranslateEquiv s₀).left_inv s
    rw [hinv]
  have hfactor : (∑ u : Fin r → Bool, g u) =
      packetSignChar ε s₀ * ∑ u : Fin r → Bool, packetSignChar ε u * T_end u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change packetSignChar ε (packetTwoGroupMul s₀ u) * T_end u =
      packetSignChar ε s₀ * (packetSignChar ε u * T_end u)
    rw [packetSignChar_packetTwoGroupMul_right, mul_assoc]
  rw [Function.comp_def, hreindex, hfactor]
  ring

/-- **Fourier Multiplicity Reconstruction on $S_\psi = (\mathbb{Z} / 2\mathbb{Z})^r$**
(Labesse 2011, Thm. 5.1): weighting the projected constituent multiplicities
`packetMultiplicityProj T_end ε` by $\varepsilon(s)$ and summing over $\varepsilon$ recovers the
endoscopic trace $T_{\mathrm{end}}(s)$ at every $s \in S_\psi$. -/
theorem packetMultiplicityProj_fourier_inversion {r : ℕ} (T_end : (Fin r → Bool) → ℂ)
    (s : Fin r → Bool) :
    (∑ ε : Fin r → Bool, packetSignChar ε s * packetMultiplicityProj T_end ε) = T_end s := by
  unfold packetMultiplicityProj
  have h2ne : ((2 : ℂ) ^ r) ≠ 0 := pow_ne_zero r two_ne_zero
  calc
    (∑ ε : Fin r → Bool,
        packetSignChar ε s *
          (((2 : ℂ) ^ r)⁻¹ * ∑ s' : Fin r → Bool, packetSignChar ε s' * T_end s'))
      = ((2 : ℂ) ^ r)⁻¹ * ∑ ε : Fin r → Bool, ∑ s' : Fin r → Bool,
          (packetSignChar ε s * packetSignChar ε s') * T_end s' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ε _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s' _ ↦ by ring
    _ = ((2 : ℂ) ^ r)⁻¹ * ∑ s' : Fin r → Bool,
          (∑ ε : Fin r → Bool, packetSignChar ε s * packetSignChar ε s') * T_end s' := by
            rw [Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ((2 : ℂ) ^ r)⁻¹ * ∑ s' : Fin r → Bool,
          (if s = s' then (2 : ℂ) ^ r else 0) * T_end s' := by
            congr 1
            exact Finset.sum_congr rfl fun s' _ ↦ by rw [packetSignChar_orthogonality_left]
    _ = ((2 : ℂ) ^ r)⁻¹ * ((2 : ℂ) ^ r * T_end s) := by
            rw [Finset.sum_eq_single s]
            · simp
            · intro s' _ hs'
              simp [hs'.symm]
            · intro hs
              exact False.elim (hs (Finset.mem_univ s))
    _ = T_end s := inv_mul_cancel_left₀ h2ne (T_end s)

/-- **Uniqueness of Multiplicity Extraction**: applying `packetMultiplicityProj` to any
sign-weighted expansion $s \mapsto \sum_\eta \eta(s) m(\eta)$ recovers $m(\varepsilon)$
identically. -/
theorem packetMultiplicityProj_of_signExpansion {r : ℕ} (m : (Fin r → Bool) → ℂ)
    (ε : Fin r → Bool) :
    packetMultiplicityProj (fun s ↦ ∑ η : Fin r → Bool, packetSignChar η s * m η) ε = m ε := by
  unfold packetMultiplicityProj
  have hcomm : (∑ s : Fin r → Bool,
      packetSignChar ε s * ∑ η : Fin r → Bool, packetSignChar η s * m η) =
      ∑ η : Fin r → Bool,
        (∑ s : Fin r → Bool, packetSignChar ε s * packetSignChar η s) * m η := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hcomm]
  simp_rw [packetSignChar_orthogonality_right]
  rw [Finset.sum_eq_single ε (fun η _ hη ↦ by simp [hη.symm])
    (fun hε ↦ False.elim (hε (Finset.mem_univ ε)))]
  simp

/-- **Stable Packet Sum Identity** (Labesse 2011, Thm. 5.1): the sum of `packetMultiplicityProj`
across all $2^r$ characters $\varepsilon \in \widehat{S_\psi}$ equals the stable trace value
`T_end (fun _ ↦ false)` at the identity element $s = 1$ of $S_\psi$. -/
theorem packetMultiplicityProj_sum_eq_stable {r : ℕ} (T_end : (Fin r → Bool) → ℂ) :
    (∑ ε : Fin r → Bool, packetMultiplicityProj T_end ε) = T_end (fun _ ↦ false) := by
  simpa only [packetSignChar_false_right, one_mul] using
    packetMultiplicityProj_fourier_inversion T_end (fun _ ↦ false)

/-- **Equidistribution under Vanishing Proper Elliptic Endoscopic Terms**: if $T_{\mathrm{end}}(s)
= 0$ for every $s \neq 1$, then every character $\varepsilon \in \widehat{S_\psi}$ receives uniform
multiplicity $2^{-r} T_{\mathrm{end}}(1)$. -/
theorem packetMultiplicityProj_of_elliptic_vanishing {r : ℕ} {T_end : (Fin r → Bool) → ℂ}
    (hvan : ∀ s : Fin r → Bool, s ≠ (fun _ ↦ false) → T_end s = 0) (ε : Fin r → Bool) :
    packetMultiplicityProj T_end ε = ((2 : ℂ) ^ r)⁻¹ * T_end (fun _ ↦ false) := by
  unfold packetMultiplicityProj
  congr 1
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · rw [packetSignChar_false_right, one_mul]
  · intro s _ hs
    rw [hvan s hs, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- **Parseval Identity for `packetMultiplicityProj` on $S_\psi$**: the Hermitian inner product of
projected multiplicities equals $2^{-r}$ times the Hermitian inner product of endoscopic traces. -/
theorem packetMultiplicityProj_parseval {r : ℕ} (T₁ T₂ : (Fin r → Bool) → ℂ) :
    (∑ ε : Fin r → Bool, conj (packetMultiplicityProj T₁ ε) * packetMultiplicityProj T₂ ε) =
      ((2 : ℂ) ^ r)⁻¹ * ∑ s : Fin r → Bool, conj (T₁ s) * T₂ s := by
  have hconj : ∀ ε : Fin r → Bool,
      conj (packetMultiplicityProj T₁ ε) =
        ((2 : ℂ) ^ r)⁻¹ * ∑ s₁ : Fin r → Bool, packetSignChar ε s₁ * conj (T₁ s₁) := fun ε ↦ by
    unfold packetMultiplicityProj
    rw [map_mul, map_inv₀, map_pow, conj_ofNat, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun s₁ _ ↦ by rw [map_mul, packetSignChar_conj]
  simp_rw [hconj]
  have hfactor : (∑ ε : Fin r → Bool,
      (((2 : ℂ) ^ r)⁻¹ * ∑ s₁ : Fin r → Bool, packetSignChar ε s₁ * conj (T₁ s₁)) *
        packetMultiplicityProj T₂ ε) =
      ((2 : ℂ) ^ r)⁻¹ * ∑ s₁ : Fin r → Bool, conj (T₁ s₁) *
        (∑ ε : Fin r → Bool, packetSignChar ε s₁ * packetMultiplicityProj T₂ ε) := by
    rw [Finset.mul_sum]
    trans ∑ ε : Fin r → Bool, ∑ s₁ : Fin r → Bool,
      ((2 : ℂ) ^ r)⁻¹ * conj (T₁ s₁) * (packetSignChar ε s₁ * packetMultiplicityProj T₂ ε)
    · refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [← Finset.mul_sum, mul_assoc]
  rw [hfactor]
  congr 1
  exact Finset.sum_congr rfl fun s₁ _ ↦ by rw [packetMultiplicityProj_fourier_inversion]

end PacketMultiplicityFourier

/-! ### 2. Moeglin–Waldspurger Speh Shift String and Labesse Regular-Weight Speh Exclusion -/

section MoeglinWaldspurgerSpeh

/-- **Moeglin–Waldspurger Residual Speh Shift String** (Moeglin–Waldspurger 1989, pp. 605–674):
for a discrete Speh block $\mathrm{Speh}(\pi_0, d)$ of length $d \in \mathbb{N}$, the $j$-th
isobaric determinant exponent is $(d - 1) / 2 - j$ for $j \in \mathrm{Fin}\,d$. -/
@[expose]
def moeglinWaldspurgerShift (d : ℕ) (j : Fin d) : ℝ :=
  ((d : ℝ) - 1) / 2 - (j.1 : ℝ)

/-- For a trivial Speh block of size $d = 1$ (the tempered cuspidal case), `moeglinWaldspurgerShift`
vanishes identically. -/
@[simp]
theorem moeglinWaldspurgerShift_one (j : Fin 1) :
    moeglinWaldspurgerShift 1 j = 0 := by
  rw [Subsingleton.elim j 0]
  unfold moeglinWaldspurgerShift
  norm_num

/-- Order-reversal anti-symmetry of the Moeglin–Waldspurger shift string under `Fin.rev`. -/
theorem moeglinWaldspurgerShift_rev (d : ℕ) (j : Fin d) :
    moeglinWaldspurgerShift d (Fin.rev j) = -moeglinWaldspurgerShift d j := by
  have hj : j.1 + 1 ≤ d := j.2
  have hrev : ((Fin.rev j).1 : ℝ) = (d : ℝ) - 1 - (j.1 : ℝ) := by
    rw [Fin.val_rev]
    have hsub : ((d - (j.1 + 1) : ℕ) : ℝ) = (d : ℝ) - ((j.1 : ℝ) + 1) := by
      exact_mod_cast Nat.cast_sub (R := ℝ) hj
    linarith
  unfold moeglinWaldspurgerShift
  rw [hrev]
  ring

/-- The sum of all $d$ Moeglin–Waldspurger Speh shifts over `Fin d` equals $0$. -/
theorem moeglinWaldspurgerShift_sum_eq_zero (d : ℕ) :
    (∑ j : Fin d, moeglinWaldspurgerShift d j) = 0 := by
  have hrev_sum : (∑ j : Fin d, moeglinWaldspurgerShift d (Fin.revPerm j)) =
      ∑ j : Fin d, moeglinWaldspurgerShift d j :=
    Equiv.sum_comp Fin.revPerm (moeglinWaldspurgerShift d)
  have hneg_sum : (∑ j : Fin d, moeglinWaldspurgerShift d (Fin.revPerm j)) =
      -(∑ j : Fin d, moeglinWaldspurgerShift d j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ moeglinWaldspurgerShift_rev d j
  linarith

/-- Pairwise difference formula `moeglinWaldspurgerShift d i - moeglinWaldspurgerShift d j = j - i`,
exhibiting unit-step spacing across every Speh segment. -/
theorem moeglinWaldspurgerShift_sub (d : ℕ) (i j : Fin d) :
    moeglinWaldspurgerShift d i - moeglinWaldspurgerShift d j = (j.1 : ℝ) - (i.1 : ℝ) := by
  unfold moeglinWaldspurgerShift
  ring

/-- `moeglinWaldspurgerShift d` is strictly decreasing on `Fin d`. -/
theorem moeglinWaldspurgerShift_strictAnti (d : ℕ) :
    StrictAnti (moeglinWaldspurgerShift d) := by
  intro i j hij
  have hij_real : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  unfold moeglinWaldspurgerShift
  linarith

/-- Injectivity of `moeglinWaldspurgerShift d` on `Fin d`. -/
theorem moeglinWaldspurgerShift_injective (d : ℕ) :
    Function.Injective (moeglinWaldspurgerShift d) :=
  (moeglinWaldspurgerShift_strictAnti d).injective

/-- Doubled integer formula `2 * moeglinWaldspurgerShift d j = d - 1 - 2j`. -/
theorem moeglinWaldspurgerShift_two_mul (d : ℕ) (j : Fin d) :
    2 * moeglinWaldspurgerShift d j = (((d : ℤ) - 1 - 2 * (j.1 : ℤ) : ℤ) : ℝ) := by
  unfold moeglinWaldspurgerShift
  push_cast
  ring

/-- **Non-Tempered Top Exponent of Nontrivial Speh Blocks ($d \ge 2$)**: for every Speh block size
$d \ge 2$, the leading shift satisfies $2 \sigma_{d, 0} = d - 1 \ge 1$ and $\sigma_{d, 0} > 0$. -/
theorem moeglinWaldspurgerShift_top_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    2 * moeglinWaldspurgerShift d ⟨0, by omega⟩ = (d : ℝ) - 1 ∧
      (1 : ℝ) ≤ 2 * moeglinWaldspurgerShift d ⟨0, by omega⟩ ∧
      0 < moeglinWaldspurgerShift d ⟨0, by omega⟩ := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have htop : 2 * moeglinWaldspurgerShift d ⟨0, by omega⟩ = (d : ℝ) - 1 := by
    unfold moeglinWaldspurgerShift
    simp
    ring
  refine ⟨htop, ?_, ?_⟩ <;> linarith

/-- **Exact Even/Odd Integrality Dichotomy for Moeglin–Waldspurger Shifts**:
- when $d$ is even, every `moeglinWaldspurgerShift d j` is a strict half-integer (never equal to
  any integer `(k : ℝ)`, hence never $0$);
- when $d$ is odd, every `moeglinWaldspurgerShift d j` is an integer, with unique zero at the
  midpoint index `⟨d / 2, ...⟩`. -/
theorem moeglinWaldspurgerShift_even_odd_dichotomy (d : ℕ) :
    (Even d ∧ ∀ (j : Fin d) (k : ℤ), moeglinWaldspurgerShift d j ≠ (k : ℝ)) ∨
      (Odd d ∧ (∀ j : Fin d, ∃ k : ℤ, moeglinWaldspurgerShift d j = (k : ℝ)) ∧
        ∃! j : Fin d, moeglinWaldspurgerShift d j = 0) := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    refine ⟨⟨m, rfl⟩, fun j k heq ↦ ?_⟩
    have h2 := moeglinWaldspurgerShift_two_mul (m + m) j
    rw [heq] at h2
    have h2_int : (2 * k : ℤ) = ((m + m : ℕ) : ℤ) - 1 - 2 * (j.1 : ℤ) := by
      exact_mod_cast h2
    omega
  · right
    refine ⟨⟨m, rfl⟩, fun j ↦ ⟨(m : ℤ) - (j.1 : ℤ), ?_⟩, ⟨⟨m, by omega⟩, ?_, fun j hj ↦ ?_⟩⟩
    · unfold moeglinWaldspurgerShift
      push_cast
      ring
    · unfold moeglinWaldspurgerShift
      push_cast
      ring
    · apply Fin.ext
      unfold moeglinWaldspurgerShift at hj
      have hj_real : (j.1 : ℝ) = (m : ℝ) := by
        push_cast at hj
        linarith
      exact_mod_cast hj_real

/-- For $d \ge 2$, the leading Moeglin–Waldspurger shift cannot satisfy single-block
conjugate-self-duality $\sigma = -\sigma$. -/
theorem moeglinWaldspurgerShift_ne_neg_self_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    moeglinWaldspurgerShift d ⟨0, by omega⟩ ≠ -moeglinWaldspurgerShift d ⟨0, by omega⟩ := by
  have hpos := (moeglinWaldspurgerShift_top_of_two_le hd).2.2
  intro heq
  linarith

/-- **Even-Rank $\times$ Even-Speh Harish-Chandra Parity Obstruction** (Labesse 2011, Cor. 5.3):
when both the cuspidal rank $m$ and Speh length $d$ are even, $(m d - 1) - ((m - 1) + (d - 1)) =
(m - 1)(d - 1)$ is odd, so no Speh-shifted doubled parameter $\mu + (d - 1 - 2 j)$ with
$\mu \equiv m - 1 \pmod 2$ can match any coordinate of `harishChandraDoubledParam a τ` on
$\mathrm{GL}_{m d}$. -/
theorem moeglinWaldspurgerShift_parity_obstruction_regularWeight {E : Type*} [Field E] {m d : ℕ}
    (hm : Even m) (hd : Even d) (a : (E →+* ℂ) → Fin (m * d) → ℤ) (τ : E →+* ℂ)
    {μ : ℤ} (hμ : Even (μ - ((m : ℤ) - 1))) (j : Fin d) (k : Fin (m * d)) :
    μ + ((d : ℤ) - 1 - 2 * (j.1 : ℤ)) ≠ harishChandraDoubledParam a τ k := by
  obtain ⟨m₀, rfl⟩ := hm
  obtain ⟨d₀, rfl⟩ := hd
  obtain ⟨u, hu⟩ := hμ
  obtain ⟨v, hv⟩ := even_harishChandraDoubledParam_sub a τ k
  intro heq
  have hcast_m : ((m₀ + m₀ : ℕ) : ℤ) = 2 * (m₀ : ℤ) := by omega
  have hcast_d : ((d₀ + d₀ : ℕ) : ℤ) = 2 * (d₀ : ℤ) := by omega
  have hcast_md : (((m₀ + m₀) * (d₀ + d₀) : ℕ) : ℤ) = 4 * (m₀ : ℤ) * (d₀ : ℤ) := by
    push_cast
    ring
  rw [hcast_m] at hu
  rw [hcast_md] at hv
  rw [hcast_d] at heq
  have hmod : 2 * (u - v - (j.1 : ℤ) + (m₀ : ℤ) + (d₀ : ℤ) - 2 * (m₀ : ℤ) * (d₀ : ℤ)) = 1 := by
    linarith
  omega

/-- **Speh Infinitesimal Character Collision against Regular $C$-Algebraic Weights**
(Labesse 2011, Cor. 5.3): for any $m \ge 2$ and $d \ge 2$ and any constant weight $c \in
\mathbb{Z}$ on $\mathrm{GL}_m$, the Speh-shifted Harish-Chandra grid $(i, j) \mapsto
\lambda^{\mathrm{HC}}_{c, \tau}(i) + (d - 1 - 2j)$ collides at the distinct pairs $(0, 1) \neq
(1, 0)$, hence cannot be realized by any regular $C$-algebraic weight on $\mathrm{GL}_{m d}$. -/
theorem moeglinWaldspurgerShift_constantWeight_speh_collision {E : Type*} [Field E] {m d : ℕ}
    (hm : 2 ≤ m) (hd : 2 ≤ d) (c : ℤ) (τ : E →+* ℂ) :
    harishChandraDoubledParam (fun _ : E →+* ℂ ↦ fun _ : Fin m ↦ c) τ ⟨0, by omega⟩ +
        ((d : ℤ) - 1 - 2 * (1 : ℤ)) =
      harishChandraDoubledParam (fun _ : E →+* ℂ ↦ fun _ : Fin m ↦ c) τ ⟨1, by omega⟩ +
        ((d : ℤ) - 1 - 2 * (0 : ℤ)) ∧
    ¬ ∃ (a : (E →+* ℂ) → Fin (m * d) → ℤ) (e : Fin m × Fin d ≃ Fin (m * d)),
        IsRegularCAlgebraicWeight a ∧
        ∀ p : Fin m × Fin d,
          harishChandraDoubledParam (fun _ : E →+* ℂ ↦ fun _ : Fin m ↦ c) τ p.1 +
              ((d : ℤ) - 1 - 2 * (p.2.1 : ℤ)) =
            harishChandraDoubledParam a τ (e p) := by
  have hcoll :
      harishChandraDoubledParam (fun _ : E →+* ℂ ↦ fun _ : Fin m ↦ c) τ ⟨0, by omega⟩ +
          ((d : ℤ) - 1 - 2 * (1 : ℤ)) =
        harishChandraDoubledParam (fun _ : E →+* ℂ ↦ fun _ : Fin m ↦ c) τ ⟨1, by omega⟩ +
          ((d : ℤ) - 1 - 2 * (0 : ℤ)) := by
    change (2 * c + (m : ℤ) - 1 - 2 * (0 : ℤ)) + ((d : ℤ) - 1 - 2 * (1 : ℤ)) =
      (2 * c + (m : ℤ) - 1 - 2 * (1 : ℤ)) + ((d : ℤ) - 1 - 2 * (0 : ℤ))
    ring
  refine ⟨hcoll, ?_⟩
  rintro ⟨a, e, ha, hgrid⟩
  let p₁ : Fin m × Fin d := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p₂ : Fin m × Fin d := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have heq : harishChandraDoubledParam a τ (e p₁) = harishChandraDoubledParam a τ (e p₂) := by
    rw [← hgrid p₁, ← hgrid p₂]
    exact hcoll
  have hp : p₁ = p₂ := e.injective (injective_harishChandraDoubledParam ha τ heq)
  have h01 : (0 : ℕ) = 1 := congrArg (fun p : Fin m × Fin d ↦ p.1.1) hp
  omega

/-- Any real isobaric shift satisfying conjugate-self-dual anti-symmetry $\sigma_0 = -\sigma_0$
vanishes identically. -/
theorem conjugateSelfDualPartition_shift_eq_zero_of_eq_neg {σ₀ : ℝ} (hσ₀ : σ₀ = -σ₀) :
    σ₀ = 0 := by
  linarith

/-- At any fixed point $\tau_{\mathrm{perm}}(i_0) = i_0$ of the conjugate-self-dual permutation,
anti-symmetry $\sigma(\tau_{\mathrm{perm}}(i)) = -\sigma(i)$ forces $\sigma(i_0) = 0$. -/
theorem conjugateSelfDualPartition_shift_eq_zero_of_fixed {r : ℕ}
    {τ_perm : Equiv.Perm (Fin r)} {σ : Fin r → ℝ} (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i)
    {i₀ : Fin r} (hfix : τ_perm i₀ = i₀) :
    σ i₀ = 0 := by
  have h := hσ i₀
  rw [hfix] at h
  linarith

/-- **Unconditional Single-Summand Shift Vanishing on `Fin 1`**: every permutation on `Fin 1` is
the identity, so $\forall i, \sigma(\tau_{\mathrm{perm}}(i)) = -\sigma(i)$ unconditionally forces
$\tau_{\mathrm{perm}} = 1$ and $\sigma(0) = 0$. -/
theorem conjugateSelfDualPartition_fin_one_shift_eq_zero (τ_perm : Equiv.Perm (Fin 1))
    {σ : Fin 1 → ℝ} (hσ : ∀ i : Fin 1, σ (τ_perm i) = -σ i) :
    τ_perm = 1 ∧ σ 0 = 0 := by
  have hτ1 : τ_perm = 1 := Subsingleton.elim τ_perm 1
  refine ⟨hτ1, ?_⟩
  exact conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ (Subsingleton.elim (τ_perm 0) 0)

/-- **Unconditional $r = 1$ Base-Change Shift Vanishing**: whenever an isobaric conjugate-self-dual
sum has $r = 1$ summand, $\sigma_{\langle 0, \dots\rangle} = 0$ and $\forall i, \sigma_i = 0$ hold
automatically from $\forall i, \sigma(\tau_{\mathrm{perm}}(i)) = -\sigma(i)$, discharging the
single-summand shift hypothesis in
`AutomorphicForm.exists_isobaricBaseChange_of_definiteUnitary`. -/
theorem conjugateSelfDualPartition_shift_zero_of_length_eq_one {r : ℕ} (hr : r = 1)
    (τ_perm : Equiv.Perm (Fin r)) {σ : Fin r → ℝ} (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) :
    σ ⟨0, by omega⟩ = 0 ∧ ∀ i : Fin r, σ i = 0 := by
  subst hr
  have h0 : σ 0 = 0 := (conjugateSelfDualPartition_fin_one_shift_eq_zero τ_perm hσ).2
  exact ⟨h0, fun i ↦ Subsingleton.elim i 0 ▸ h0⟩

end MoeglinWaldspurgerSpeh

/-! ### 3. Odd-Rank Involutive Fixed-Point Theorem and Rogawski $\mathrm{U}(3)$ Classification -/

section ConjugateSelfDualPartitions

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma even_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Orbit-Sum Decomposition for Involutive Isobaric Partitions**: for any involutive permutation
$\tau_{\mathrm{perm}}$ of `Fin r` preserving block sizes $m : \mathrm{Fin}\,r \to \mathbb{N}$, the
total rank $\sum_i m_i$ decomposes into the sum over $\tau_{\mathrm{perm}}$-fixed blocks plus twice
the sum over representatives $i < \tau_{\mathrm{perm}}(i)$ of $2$-element orbits. -/
theorem conjugateSelfDualPartition_sum_eq_fixed_add_two_mul_lt {r : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) (hτ : Function.Involutive τ_perm) {m : Fin r → ℕ}
    (hm : ∀ i : Fin r, m (τ_perm i) = m i) :
    (∑ i : Fin r, m i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ τ_perm i = i), m i) +
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < τ_perm i), m i) := by
  let sFix := Finset.univ.filter (fun i : Fin r ↦ τ_perm i = i)
  let sMove := Finset.univ.filter (fun i : Fin r ↦ ¬ τ_perm i = i)
  let sLt := Finset.univ.filter (fun i : Fin r ↦ i < τ_perm i)
  let sGt := Finset.univ.filter (fun i : Fin r ↦ τ_perm i < i)
  have hsplit₁ : (∑ i : Fin r, m i) = (∑ i ∈ sFix, m i) + ∑ i ∈ sMove, m i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ τ_perm i = i) m).symm
  have hdisj : Disjoint sLt sGt := Finset.disjoint_left.mpr fun i hlt hgt ↦
    lt_asymm (Finset.mem_filter.mp hlt).2 (Finset.mem_filter.mp hgt).2
  have hunion : sMove = sLt ∪ sGt := by
    ext i
    simp only [sMove, sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hne ↦ lt_or_gt_of_ne (Ne.symm hne), fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hbij : (∑ i ∈ sGt, m i) = ∑ i ∈ sLt, m i := by
    symm
    refine Finset.sum_bij (fun i _ ↦ τ_perm i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa only [hτ i] using hi.2⟩
    · intro i₁ _ i₂ _ h
      exact τ_perm.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨τ_perm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ j⟩
      simpa only [hτ j] using hj.2
    · intro i _
      exact (hm i).symm
  rw [hsplit₁, hunion, Finset.sum_union hdisj, hbij, two_mul]

/-- **Global Central Shift Cancellation**: for any permutation $\tau_{\mathrm{perm}}$ of `Fin r`
preserving $m_i$ and negating $\sigma_i$, both $\sum_i \sigma_i = 0$ and the rank-weighted central
character exponent $\sum_i m_i \sigma_i = 0$ vanish identically. -/
theorem conjugateSelfDualPartition_weighted_shift_sum_eq_zero {r : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) {m : Fin r → ℕ}
    (hm : ∀ i : Fin r, m (τ_perm i) = m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) :
    (∑ i : Fin r, σ i) = 0 ∧ (∑ i : Fin r, (m i : ℝ) * σ i) = 0 := by
  have h1 : (∑ i : Fin r, σ i) = 0 := by
    have hcomp : (∑ i : Fin r, σ (τ_perm i)) = ∑ i : Fin r, σ i := Equiv.sum_comp τ_perm σ
    have hneg : (∑ i : Fin r, σ (τ_perm i)) = -(∑ i : Fin r, σ i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hσ i
    linarith
  have h2 : (∑ i : Fin r, (m i : ℝ) * σ i) = 0 := by
    let f : Fin r → ℝ := fun i ↦ (m i : ℝ) * σ i
    have hcomp : (∑ i : Fin r, f (τ_perm i)) = ∑ i : Fin r, f i := Equiv.sum_comp τ_perm f
    have hneg : (∑ i : Fin r, f (τ_perm i)) = -(∑ i : Fin r, f i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [hm i, hσ i, mul_neg]
    linarith
  exact ⟨h1, h2⟩

/-- **Involutive Fixed-Point Theorem on Odd-Rank Isobaric Sums** (Clozel 1990, §4; Labesse 2011,
Cor. 5.3; Rogawski 1990, §13): for any involutive permutation $\tau_{\mathrm{perm}}$ of `Fin r`
preserving block sizes $m_i$ and negating real shifts $\sigma_i$, if $n = \sum_{i = 1}^r m_i$ is
odd, there necessarily exists a conjugate-self-dual summand $i_0$ fixed by $\tau_{\mathrm{perm}}$
with $\sigma(i_0) = 0$ and odd rank $m(i_0)$. -/
theorem conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum {r n : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) (hτ : Function.Involutive τ_perm) {m : Fin r → ℕ}
    (hm : ∀ i : Fin r, m (τ_perm i) = m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin r, m i) = n) (hn : Odd n) :
    ∃ i₀ : Fin r, τ_perm i₀ = i₀ ∧ σ i₀ = 0 ∧ Odd (m i₀) := by
  let sFix := Finset.univ.filter (fun i : Fin r ↦ τ_perm i = i)
  let sLt := Finset.univ.filter (fun i : Fin r ↦ i < τ_perm i)
  have hdecomp : n = (∑ i ∈ sFix, m i) + 2 * (∑ i ∈ sLt, m i) :=
    hsum.symm.trans (conjugateSelfDualPartition_sum_eq_fixed_add_two_mul_lt τ_perm hτ hm)
  have hodd_fix : Odd (∑ i ∈ sFix, m i) := by
    obtain ⟨k, hk⟩ := hn
    have _hle : ∑ i ∈ sLt, m i ≤ k := by omega
    refine ⟨k - ∑ i ∈ sLt, m i, ?_⟩
    omega
  have hex : ∃ i₀ ∈ sFix, Odd (m i₀) := by
    by_contra hnone
    have heven_sum : Even (∑ i ∈ sFix, m i) :=
      even_finset_sum sFix m fun i hi ↦
        Nat.not_odd_iff_even.mp fun ho ↦ hnone ⟨i, hi, ho⟩
    exact (Nat.not_even_iff_odd.mpr hodd_fix) heven_sum
  obtain ⟨i₀, hi₀, hodd_i₀⟩ := hex
  have hfix : τ_perm i₀ = i₀ := (Finset.mem_filter.mp hi₀).2
  exact ⟨i₀, hfix, conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ hfix, hodd_i₀⟩

private lemma length_le_sum_of_pos {r : ℕ} {m : Fin r → ℕ} (hm_pos : ∀ i : Fin r, 0 < m i) :
    r ≤ ∑ i : Fin r, m i := by
  calc
    r = ∑ _ : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, m i := Finset.sum_le_sum fun i _ ↦ hm_pos i

/-- **Bounded Odd-Rank Isobaric Structure Theorem**: when all block sizes satisfy $m_i > 0$ and
$n = \sum_i m_i$ is odd, the summand count obeys $1 \le r \le n$ and at least one summand $i_0$ is
fixed by $\tau_{\mathrm{perm}}$ with $\sigma(i_0) = 0$ and odd block size $m(i_0)$. -/
theorem conjugateSelfDualPartition_odd_rank_bound_and_fixedPoint {r n : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) (hτ : Function.Involutive τ_perm) {m : Fin r → ℕ}
    (hm_pos : ∀ i : Fin r, 0 < m i) (hm : ∀ i : Fin r, m (τ_perm i) = m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin r, m i) = n) (hn : Odd n) :
    1 ≤ r ∧ r ≤ n ∧ ∃ i₀ : Fin r, τ_perm i₀ = i₀ ∧ σ i₀ = 0 ∧ Odd (m i₀) := by
  obtain ⟨i₀, hfix, hσ₀, hodd₀⟩ :=
    conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum τ_perm hτ hm hσ hsum hn
  have hr_pos : 1 ≤ r := by
    have _ := i₀.2
    omega
  have hr_le : r ≤ n := hsum ▸ length_le_sum_of_pos hm_pos
  exact ⟨hr_pos, hr_le, i₀, hfix, hσ₀, hodd₀⟩

/-- **Rank-$1$ Conjugate-Self-Dual Partition Classification ($\mathrm{U}(1)$)**: if $m_i > 0$ and
$\sum_{i = 1}^r m_i = 1$, then $r = 1$, $m = [1]$, and $\sigma_0 = 0$. -/
theorem conjugateSelfDualPartition_rank_one_classification {r : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) {m : Fin r → ℕ} (hm_pos : ∀ i : Fin r, 0 < m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin r, m i) = 1) :
    ∃ hr : r = 1, m ∘ Fin.cast hr.symm = ![1] ∧ ∀ i : Fin r, σ i = 0 := by
  have hr_le : r ≤ 1 := hsum ▸ length_le_sum_of_pos hm_pos
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    simp at hsum
  have hr1 : r = 1 := by omega
  subst hr1
  rw [Fin.sum_univ_one] at hsum
  refine ⟨rfl, ?_, (conjugateSelfDualPartition_shift_zero_of_length_eq_one rfl τ_perm hσ).2⟩
  ext i
  rw [Subsingleton.elim i 0]
  exact hsum

/-- **Rank-$2$ Conjugate-Self-Dual Partition Classification ($\mathrm{U}(2)$)**: if $m_i > 0$,
$\forall i, \sigma(\tau_{\mathrm{perm}}(i)) = -\sigma(i)$, and $\sum_{i = 1}^r m_i = 2$, then
either $r = 1$, $m = [2]$, and $\sigma = 0$ (cuspidal lift), or $r = 2$, $m = [1, 1]$, and either
$\tau_{\mathrm{perm}} = 1$ with $\sigma = 0$ or $\tau_{\mathrm{perm}} = \mathrm{swap}(0, 1)$ with
$\sigma_1 = -\sigma_0$. -/
theorem conjugateSelfDualPartition_rank_two_classification {r : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) {m : Fin r → ℕ} (hm_pos : ∀ i : Fin r, 0 < m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin r, m i) = 2) :
    (∃ hr : r = 1, m ∘ Fin.cast hr.symm = ![2] ∧ ∀ i : Fin r, σ i = 0) ∨
      (∃ hr : r = 2, m ∘ Fin.cast hr.symm = ![1, 1] ∧
        ((τ_perm = 1 ∧ ∀ i : Fin r, σ i = 0) ∨
          (τ_perm = Equiv.swap (Fin.cast hr.symm 0) (Fin.cast hr.symm 1) ∧
            σ (Fin.cast hr.symm 1) = -σ (Fin.cast hr.symm 0)))) := by
  have hr_le : r ≤ 2 := hsum ▸ length_le_sum_of_pos hm_pos
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    simp at hsum
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with rfl | rfl
  · left
    rw [Fin.sum_univ_one] at hsum
    refine ⟨rfl, ?_, (conjugateSelfDualPartition_shift_zero_of_length_eq_one rfl τ_perm hσ).2⟩
    ext i
    rw [Subsingleton.elim i 0]
    exact hsum
  · right
    rw [Fin.sum_univ_two] at hsum
    have hm0_pos := hm_pos 0
    have hm1_pos := hm_pos 1
    have h10_ne : (1 : Fin 2) ≠ 0 := by simp
    have hm_eq : m = ![1, 1] := by
      ext i
      rcases fin_two_cases i with rfl | rfl <;> simp <;> omega
    refine ⟨rfl, hm_eq, ?_⟩
    by_cases h0 : τ_perm 0 = 0
    · left
      have h1 : τ_perm 1 = 1 := by
        rcases fin_two_cases (τ_perm 1) with h10 | h11
        · exact False.elim (h10_ne (τ_perm.injective (h10.trans h0.symm)))
        · exact h11
      have hτ1 : τ_perm = 1 := Equiv.ext fun i ↦ by
        rcases fin_two_cases i with rfl | rfl
        · exact h0
        · exact h1
      refine ⟨hτ1, fun i ↦ ?_⟩
      rcases fin_two_cases i with rfl | rfl
      · exact conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ h0
      · exact conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ h1
    · right
      have h0_eq1 : τ_perm 0 = 1 := (fin_two_cases (τ_perm 0)).resolve_left h0
      have h1_eq0 : τ_perm 1 = 0 := by
        rcases fin_two_cases (τ_perm 1) with h10 | h11
        · exact h10
        · exact False.elim (h10_ne (τ_perm.injective (h11.trans h0_eq1.symm)))
      have hswap : τ_perm = Equiv.swap 0 1 := Equiv.ext fun i ↦ by
        rcases fin_two_cases i with rfl | rfl
        · rw [h0_eq1, Equiv.swap_apply_left]
        · rw [h1_eq0, Equiv.swap_apply_right]
      have hσ0 := hσ 0
      rw [h0_eq1] at hσ0
      exact ⟨hswap, hσ0⟩

/-- **$r = 1$ Branch of Rogawski's $\mathrm{U}(3)$ Classification**: a single-summand rank-$3$
conjugate-self-dual base change has $m = [3]$ and $\sigma_0 = 0$ (stable cuspidal lift). -/
theorem conjugateSelfDualPartition_rank_three_of_one (τ_perm : Equiv.Perm (Fin 1))
    {m : Fin 1 → ℕ} {σ : Fin 1 → ℝ} (hσ : ∀ i : Fin 1, σ (τ_perm i) = -σ i)
    (hsum : (∑ i : Fin 1, m i) = 3) :
    m = ![3] ∧ σ 0 = 0 := by
  rw [Fin.sum_univ_one] at hsum
  refine ⟨?_, (conjugateSelfDualPartition_fin_one_shift_eq_zero τ_perm hσ).2⟩
  ext i
  rw [Subsingleton.elim i 0]
  exact hsum

/-- **$r = 2$ Branch of Rogawski's $\mathrm{U}(3)$ Classification (Endoscopic $\mathrm{GL}_2
\boxplus \mathrm{GL}_1$ Case)**: if $m_0, m_1 > 0$ satisfy $m_0 + m_1 = 3$ and
$m(\tau_{\mathrm{perm}}(i)) = m(i)$, then $\{m_0, m_1\} = \{2, 1\}$ has distinct block sizes,
forcing $\tau_{\mathrm{perm}} = 1$ and $\sigma_0 = \sigma_1 = 0$ unconditionally. -/
theorem conjugateSelfDualPartition_rank_three_of_two (τ_perm : Equiv.Perm (Fin 2))
    {m : Fin 2 → ℕ} (hm_pos : ∀ i : Fin 2, 0 < m i) (hm : ∀ i : Fin 2, m (τ_perm i) = m i)
    {σ : Fin 2 → ℝ} (hσ : ∀ i : Fin 2, σ (τ_perm i) = -σ i)
    (hsum : (∑ i : Fin 2, m i) = 3) :
    ({m 0, m 1} : Finset ℕ) = {2, 1} ∧ τ_perm = 1 ∧ ∀ i : Fin 2, σ i = 0 := by
  rw [Fin.sum_univ_two] at hsum
  have hm0_pos := hm_pos 0
  have hm1_pos := hm_pos 1
  have h10_ne : (1 : Fin 2) ≠ 0 := by simp
  have hcases : (m 0 = 2 ∧ m 1 = 1) ∨ (m 0 = 1 ∧ m 1 = 2) := by omega
  have hset : ({m 0, m 1} : Finset ℕ) = {2, 1} := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, Finset.pair_comm]
  have hne : m 0 ≠ m 1 := by omega
  have hfix0 : τ_perm 0 = 0 := by
    rcases fin_two_cases (τ_perm 0) with h00 | h01
    · exact h00
    · have hm01 := hm 0
      rw [h01] at hm01
      exact False.elim (hne hm01.symm)
  have hfix1 : τ_perm 1 = 1 := by
    rcases fin_two_cases (τ_perm 1) with h10 | h11
    · exact False.elim (h10_ne (τ_perm.injective (h10.trans hfix0.symm)))
    · exact h11
  have hτ1 : τ_perm = 1 := Equiv.ext fun i ↦ by
    rcases fin_two_cases i with rfl | rfl
    · exact hfix0
    · exact hfix1
  refine ⟨hset, hτ1, fun i ↦ ?_⟩
  rcases fin_two_cases i with rfl | rfl
  · exact conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ hfix0
  · exact conjugateSelfDualPartition_shift_eq_zero_of_fixed hσ hfix1

/-- **$r = 3$ Branch of Rogawski's $\mathrm{U}(3)$ Classification (Abelian $\mathrm{GL}_1^{\boxplus
3}$ Case)**: if $m_0, m_1, m_2 > 0$ satisfy $m_0 + m_1 + m_2 = 3$ and $\tau_{\mathrm{perm}}$ is
involutive, then $m_i = 1$ for all $i$ and at least one character summand $i_0$ is fixed with
$\sigma(i_0) = 0$. -/
theorem conjugateSelfDualPartition_rank_three_of_three (τ_perm : Equiv.Perm (Fin 3))
    (hτ : Function.Involutive τ_perm) {m : Fin 3 → ℕ} (hm_pos : ∀ i : Fin 3, 0 < m i)
    (hm : ∀ i : Fin 3, m (τ_perm i) = m i) {σ : Fin 3 → ℝ}
    (hσ : ∀ i : Fin 3, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin 3, m i) = 3) :
    (∀ i : Fin 3, m i = 1) ∧ ∃ i₀ : Fin 3, τ_perm i₀ = i₀ ∧ σ i₀ = 0 := by
  obtain ⟨i₀, hfix, hσ₀, _⟩ :=
    conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum τ_perm hτ hm hσ hsum ⟨1, by ring⟩
  have hsum3 : m 0 + m 1 + m 2 = 3 := by
    simpa only [Fin.sum_univ_three, add_assoc] using hsum
  have hm0 := hm_pos 0
  have hm1 := hm_pos 1
  have hm2 := hm_pos 2
  refine ⟨fun i ↦ ?_, i₀, hfix, hσ₀⟩
  rcases fin_three_cases i with rfl | rfl | rfl <;> omega

/-- **Rogawski $\mathrm{U}(3)$ Conjugate-Self-Dual Isobaric Classification** (Rogawski 1990,
§11–13; Labesse 2011, Cor. 5.3): every involutive conjugate-self-dual partition $\sum_{i = 1}^r
m_i = 3$ with $m_i > 0$ falls into one of three mutually exclusive types:
1. $r = 1$, $m = [3]$, and $\sigma_0 = 0$ (stable cuspidal $\mathrm{GL}_3$ lift);
2. $r = 2$, $\{m_0, m_1\} = \{2, 1\}$, $\tau_{\mathrm{perm}} = 1$, and $\sigma_0 = \sigma_1 = 0$
   (endoscopic $\mathrm{U}(2) \times \mathrm{U}(1)$ lift with both cuspidal shifts vanishing);
3. $r = 3$, $m_i = 1$ for all $i$, and $\exists i_0, \tau_{\mathrm{perm}}(i_0) = i_0 \land
   \sigma(i_0) = 0$ (endoscopic / principal-series three-character sum). -/
theorem conjugateSelfDualPartition_rank_three_classification {r : ℕ}
    (τ_perm : Equiv.Perm (Fin r)) (hτ : Function.Involutive τ_perm) {m : Fin r → ℕ}
    (hm_pos : ∀ i : Fin r, 0 < m i) (hm : ∀ i : Fin r, m (τ_perm i) = m i) {σ : Fin r → ℝ}
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i) (hsum : (∑ i : Fin r, m i) = 3) :
    (∃ hr : r = 1, m ∘ Fin.cast hr.symm = ![3] ∧ σ (Fin.cast hr.symm 0) = 0) ∨
      (∃ hr : r = 2,
        ({m (Fin.cast hr.symm 0), m (Fin.cast hr.symm 1)} : Finset ℕ) = {2, 1} ∧
          τ_perm = 1 ∧ ∀ i : Fin r, σ i = 0) ∨
      (r = 3 ∧ (∀ i : Fin r, m i = 1) ∧ ∃ i₀ : Fin r, τ_perm i₀ = i₀ ∧ σ i₀ = 0) := by
  have hr_le : r ≤ 3 := hsum ▸ length_le_sum_of_pos hm_pos
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    simp at hsum
  have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr123 with rfl | rfl | rfl
  · left
    obtain ⟨hm1, hσ1⟩ := conjugateSelfDualPartition_rank_three_of_one τ_perm hσ hsum
    exact ⟨rfl, hm1, hσ1⟩
  · right
    left
    obtain ⟨hset, hτ1, hσ2⟩ :=
      conjugateSelfDualPartition_rank_three_of_two τ_perm hm_pos hm hσ hsum
    exact ⟨rfl, hset, hτ1, hσ2⟩
  · right
    right
    obtain ⟨hm3, hex⟩ :=
      conjugateSelfDualPartition_rank_three_of_three τ_perm hτ hm_pos hm hσ hsum
    exact ⟨rfl, hm3, hex⟩

end ConjugateSelfDualPartitions

/-! ### 4. Concrete Realizations and Hypothesis-Sharpness Counterexamples -/

section RealizationsAndSharpness

private lemma fin_two_cases_sharp (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin_three_cases_sharp (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- **Sharpness of `Odd n` at Even Rank $n = 2$**: for $r = 2$, $m = [1, 1]$,
$\tau_{\mathrm{perm}} = \mathrm{swap}(0, 1)$, and $\sigma = [1/3, -1/3]$, all conjugate-self-dual
hypotheses of `conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum` hold except `Odd n`, yet
$\tau_{\mathrm{perm}}$ has no fixed points and every shift $\sigma_i$ is nonzero. -/
theorem conjugateSelfDualPartition_even_rank_two_fixedPointFree :
    Function.Involutive (Equiv.swap (0 : Fin 2) 1) ∧
      (∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i) ∧
      (∀ i : Fin 2, (![1, 1] : Fin 2 → ℕ) (Equiv.swap 0 1 i) = (![1, 1] : Fin 2 → ℕ) i) ∧
      (∀ i : Fin 2,
        (![(1 / 3 : ℝ), -(1 / 3 : ℝ)] : Fin 2 → ℝ) (Equiv.swap 0 1 i) =
          -(![(1 / 3 : ℝ), -(1 / 3 : ℝ)] : Fin 2 → ℝ) i) ∧
      (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) = 2 ∧
      (∀ i : Fin 2, Equiv.swap 0 1 i ≠ i) ∧
      ∀ i : Fin 2, (![(1 / 3 : ℝ), -(1 / 3 : ℝ)] : Fin 2 → ℝ) i ≠ 0 := by
  refine ⟨Equiv.swap_apply_self 0 1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases fin_two_cases_sharp i with rfl | rfl <;> simp
  · rcases fin_two_cases_sharp i with rfl | rfl
    · rw [Equiv.swap_apply_left]; rfl
    · rw [Equiv.swap_apply_right]; rfl
  · rcases fin_two_cases_sharp i with rfl | rfl
    · rw [Equiv.swap_apply_left]; simp
    · rw [Equiv.swap_apply_right]; simp
  · rw [Fin.sum_univ_two]; rfl
  · rcases fin_two_cases_sharp i with rfl | rfl
    · rw [Equiv.swap_apply_left]; simp
    · rw [Equiv.swap_apply_right]; simp
  · rcases fin_two_cases_sharp i with rfl | rfl <;> simp

/-- Existential packaging of the even-rank $n = 2$ sharpness counterexample showing `Odd n` cannot
be omitted in `conjugateSelfDualPartition_exists_fixed_odd_of_odd_sum`. -/
theorem conjugateSelfDualPartition_exists_even_rank_two_without_fixedPoint :
    ∃ (τ_perm : Equiv.Perm (Fin 2)) (m : Fin 2 → ℕ) (σ : Fin 2 → ℝ),
      Function.Involutive τ_perm ∧ (∀ i : Fin 2, 0 < m i) ∧
        (∀ i : Fin 2, m (τ_perm i) = m i) ∧ (∀ i : Fin 2, σ (τ_perm i) = -σ i) ∧
        (∑ i : Fin 2, m i) = 2 ∧ (∀ i : Fin 2, τ_perm i ≠ i) ∧ ∀ i : Fin 2, σ i ≠ 0 :=
  ⟨Equiv.swap 0 1, ![1, 1], ![(1 / 3 : ℝ), -(1 / 3 : ℝ)],
    conjugateSelfDualPartition_even_rank_two_fixedPointFree⟩

/-- **Sharpness of `Function.Involutive τ_perm` at Odd Rank $n = 3$**: without involutivity, the
$3$-cycle $(0\ 1\ 2)$ on `Fin 3` with $m = [1, 1, 1]$ and $\sigma = [0, 0, 0]$ satisfies
$\sum_i m_i = 3$ (`Odd 3`), $m_i > 0$, $m(\tau(i)) = m(i)$, and $\sigma(\tau(i)) = -\sigma(i)$,
yet has no fixed points. -/
theorem conjugateSelfDualPartition_exists_noninvolutive_odd_rank_without_fixedPoint :
    ∃ (τ_perm : Equiv.Perm (Fin 3)) (m : Fin 3 → ℕ) (σ : Fin 3 → ℝ),
      ¬ Function.Involutive τ_perm ∧ (∀ i : Fin 3, 0 < m i) ∧
        (∀ i : Fin 3, m (τ_perm i) = m i) ∧ (∀ i : Fin 3, σ (τ_perm i) = -σ i) ∧
        (∑ i : Fin 3, m i) = 3 ∧ ∀ i : Fin 3, τ_perm i ≠ i := by
  let c : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by rcases fin_three_cases_sharp i with rfl | rfl | rfl <;> rfl
      right_inv := fun i ↦ by rcases fin_three_cases_sharp i with rfl | rfl | rfl <;> rfl }
  refine ⟨c, ![1, 1, 1], ![0, 0, 0], ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · intro hinv
    have h0 := hinv 0
    have hc0 : c (c 0) = 2 := rfl
    rw [hc0] at h0
    exact (by simp : (2 : Fin 3) ≠ 0) h0
  · rcases fin_three_cases_sharp i with rfl | rfl | rfl <;> simp
  · rcases fin_three_cases_sharp i with rfl | rfl | rfl <;> rfl
  · rcases fin_three_cases_sharp i with rfl | rfl | rfl <;> change (0 : ℝ) = -(0 : ℝ) <;> norm_num
  · rw [Fin.sum_univ_three]; rfl
  · rcases fin_three_cases_sharp i with rfl | rfl | rfl
    · exact (by simp : (1 : Fin 3) ≠ 0)
    · exact (by simp : (2 : Fin 3) ≠ 1)
    · exact (by simp : (0 : Fin 3) ≠ 2)

/-- **Rogawski-Type Endoscopic Packet Multiplicity Splitting**: on $S_\psi = \mathbb{Z} /
2\mathbb{Z}$ (`r = 1`), the endoscopic trace function $T_{\mathrm{end}} \equiv 1$ (equal stable
and elliptic endoscopic traces) assigns multiplicity $1$ to the trivial sign character and
multiplicity $0$ to the nontrivial sign character inside the same $L$-packet. -/
theorem packetMultiplicityProj_exists_nonuniform_with_zero_constituent :
    ∃ T_end : (Fin 1 → Bool) → ℂ,
      T_end (fun _ ↦ false) = 1 ∧ T_end (fun _ ↦ true) = 1 ∧
        packetMultiplicityProj T_end (fun _ ↦ false) = 1 ∧
        packetMultiplicityProj T_end (fun _ ↦ true) = 0 := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : s 0
    · left; ext i; rw [Subsingleton.elim i 0]; exact h
    · right; ext i; rw [Subsingleton.elim i 0]; exact h
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have h0 := congrFun h 0
    cases h0
  refine ⟨fun _ ↦ 1, rfl, rfl, ?_, ?_⟩
  · unfold packetMultiplicityProj
    rw [huniv, Finset.sum_pair hne]
    simp [packetSignChar]
    norm_num
  · unfold packetMultiplicityProj
    rw [huniv, Finset.sum_pair hne]
    simp [packetSignChar]

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
