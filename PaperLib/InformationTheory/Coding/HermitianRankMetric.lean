module

public import PaperLib.Combinatorics.AssociationScheme.HermitianRankCount
public import PaperLib.Combinatorics.AssociationScheme.HermitianEigenvalue
public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian

import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hermitian Rank-Metric Codes and Schmidt's Singleton Bound

This module develops the theory of Hermitian rank-metric codes over finite fields equipped with
a quadratic involution $\sigma \colon E \xrightarrow{\sim} E$, proving Schmidt's Singleton-type
upper bound (2018, Theorem 1) under standard Lean axioms from the Hermitian matrix association
scheme, the explicit $(-q)$-binomial formula for the eigenvalues `AssociationScheme.hermitianP`,
and the additive MacWilliams identity.

## Main declarations

* `RankMetric.IsHermitianCode`, `RankMetric.isHermitianCode_def`, `RankMetric.isHermitianCode_iff`:
  Hermitian rank-metric $d$-codes in `Matrix (Fin n) (Fin n) E`.
* `RankMetric.IsAdditiveHermitianCode`, `RankMetric.isAdditiveHermitianCode_def`,
  `RankMetric.isAdditiveHermitianCode_iff`, `RankMetric.isAdditiveHermitianCode_iff_forall_ne_zero`,
  `RankMetric.IsMaxAdditiveHermitianCode`, `RankMetric.isMaxAdditiveHermitianCode_def`,
  `RankMetric.isMaxAdditiveHermitianCode_iff`: additive and maximum additive Hermitian $d$-codes.
* `RankMetric.hermitianEquivMap`, `RankMetric.hermitianEquivMap_apply`,
  `RankMetric.isSigmaHermitian_hermitianEquivMap`, `RankMetric.IsHermitianEquiv`,
  `RankMetric.isHermitianEquiv_iff`, `RankMetric.IsLinearHermitianEquiv`,
  `RankMetric.isLinearHermitianEquiv_iff`: semilinear and linear Hermitian equivalence.
* `AssociationScheme.qBinom_neg_nat_modEq_one`, `AssociationScheme.hermitianP_eq_sum_qBinom`,
  `AssociationScheme.sum_qBinom_mul_hermitianP`, `AssociationScheme.card_hermitianDual_rank_eq`:
  $(-q)$-binomial congruence, closed-form evaluation and inversion of
  `AssociationScheme.hermitianP`, and the additive MacWilliams identity in the Hermitian matrix
  association scheme.
* `RankMetric.card_le_pow_of_isAdditiveHermitianCode`:
  Schmidt's bound $|C| \le q^{n(n-d+1)}$ for any additive Hermitian $d$-code ($1 \le d \le n$).
* `RankMetric.exists_isMaxAdditiveHermitianCode_two_two`:
  non-degenerate maximum additive Hermitian $2$-code witness over $\mathbb{F}_4 / \mathbb{F}_2$.
-/

public section

open scoped Matrix BigOperators

/-! ### Part 1: Hermitian Rank-Metric Codes and Equivalences -/

namespace RankMetric

section CodeDefinitions

variable {E : Type*} [Field E]

/-- A subset $C \subseteq M_n(E)$ is a *Hermitian rank-metric $d$-code* with respect to $\sigma$
if every matrix in $C$ is $\sigma$-Hermitian and every pair of distinct elements of $C$ has rank
distance at least $d$. -/
def IsHermitianCode (σ : E →+* E) (n d : ℕ) (C : Set (Matrix (Fin n) (Fin n) E)) : Prop :=
  (∀ A ∈ C, A.IsSigmaHermitian σ) ∧ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank

/-- Definitional unfolding of `RankMetric.IsHermitianCode`. -/
lemma isHermitianCode_def {σ : E →+* E} {n d : ℕ} {C : Set (Matrix (Fin n) (Fin n) E)} :
    IsHermitianCode σ n d C ↔
      (∀ A ∈ C, A.IsSigmaHermitian σ) ∧ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank := Iff.rfl

/-- Characterization of `RankMetric.IsHermitianCode`. -/
@[simp, grind =] lemma isHermitianCode_iff {σ : E →+* E} {n d : ℕ}
    {C : Set (Matrix (Fin n) (Fin n) E)} :
    IsHermitianCode σ n d C ↔
      (∀ A ∈ C, A.IsSigmaHermitian σ) ∧ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank := Iff.rfl

/-- An additive subgroup $C \le M_n(E)$ is an *additive Hermitian $d$-code* if its underlying set
is a Hermitian rank-metric $d$-code. -/
def IsAdditiveHermitianCode (σ : E →+* E) (n d : ℕ)
    (C : AddSubgroup (Matrix (Fin n) (Fin n) E)) : Prop :=
  IsHermitianCode σ n d (C : Set (Matrix (Fin n) (Fin n) E))

/-- Definitional unfolding of `RankMetric.IsAdditiveHermitianCode`. -/
lemma isAdditiveHermitianCode_def {σ : E →+* E} {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsAdditiveHermitianCode σ n d C ↔
      IsHermitianCode σ n d (C : Set (Matrix (Fin n) (Fin n) E)) := Iff.rfl

/-- Characterization of `RankMetric.IsAdditiveHermitianCode`. -/
@[simp, grind =] lemma isAdditiveHermitianCode_iff {σ : E →+* E} {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsAdditiveHermitianCode σ n d C ↔
      IsHermitianCode σ n d (C : Set (Matrix (Fin n) (Fin n) E)) := Iff.rfl

/-- An additive subgroup $C \le M_n(E)$ is an additive Hermitian $d$-code if and only if every
element of $C$ is $\sigma$-Hermitian and every nonzero element of $C$ has rank at least $d$. -/
theorem isAdditiveHermitianCode_iff_forall_ne_zero {σ : E →+* E} {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsAdditiveHermitianCode σ n d C ↔
      (∀ A ∈ C, A.IsSigmaHermitian σ) ∧ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank := by
  refine ⟨fun ⟨hH, hd⟩ ↦ ⟨hH, fun A hA hne ↦ ?_⟩,
    fun ⟨hH, hr⟩ ↦ ⟨hH, fun A hA B hB hne ↦ ?_⟩⟩
  · simpa using hd A hA 0 C.zero_mem hne
  · exact hr (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hne)

/-- An additive Hermitian $d$-code $C \le M_n(E)$ is *maximum* if it attains Schmidt's bound
$|C| = q^{n(n - d + 1)}$, where $q = |\mathrm{Fix}(\sigma)|$. -/
def IsMaxAdditiveHermitianCode (σ : E →+* E) (n d : ℕ)
    (C : AddSubgroup (Matrix (Fin n) (Fin n) E)) : Prop :=
  IsAdditiveHermitianCode σ n d C ∧ Nat.card C = Matrix.fixedFieldCard σ ^ (n * (n - d + 1))

/-- Definitional unfolding of `RankMetric.IsMaxAdditiveHermitianCode`. -/
lemma isMaxAdditiveHermitianCode_def {σ : E →+* E} {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsMaxAdditiveHermitianCode σ n d C ↔
      IsAdditiveHermitianCode σ n d C ∧
        Nat.card C = Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) := Iff.rfl

/-- Characterization of `RankMetric.IsMaxAdditiveHermitianCode`. -/
@[simp, grind =] lemma isMaxAdditiveHermitianCode_iff {σ : E →+* E} {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsMaxAdditiveHermitianCode σ n d C ↔
      IsAdditiveHermitianCode σ n d C ∧
        Nat.card C = Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) := Iff.rfl

/-- The semilinear Hermitian rank-metric transformation
$\Phi_{\mu, N, \varphi}(A) = \mu \cdot N A^\varphi N^*$ on $M_n(E)$, where $N^* = (N^\sigma)^T$.
-/
@[expose] def hermitianEquivMap {n : ℕ} (σ : E →+* E) (μ : E) (N : Matrix (Fin n) (Fin n) E)
    (φ : E ≃+* E) (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  μ • (N * A.map φ * N.sigmaConjTranspose σ)

/-- Application formula for `RankMetric.hermitianEquivMap`. -/
@[simp] lemma hermitianEquivMap_apply {n : ℕ} (σ : E →+* E) (μ : E)
    (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E) (A : Matrix (Fin n) (Fin n) E) :
    hermitianEquivMap σ μ N φ A = μ • (N * A.map φ * N.sigmaConjTranspose σ) := rfl

/-- When $\varphi$ commutes with $\sigma$, $\sigma$ is involutive, and $\sigma(\mu) = \mu$,
`hermitianEquivMap` preserves $\sigma$-Hermitianness. -/
theorem isSigmaHermitian_hermitianEquivMap {n : ℕ} {σ : E →+* E} (hσ : Function.Involutive σ)
    {μ : E} (hμ : σ μ = μ) (N : Matrix (Fin n) (Fin n) E) {φ : E ≃+* E}
    (hcomm : ∀ x : E, σ (φ x) = φ (σ x)) {A : Matrix (Fin n) (Fin n) E}
    (hA : A.IsSigmaHermitian σ) :
    (hermitianEquivMap σ μ N φ A).IsSigmaHermitian σ := by
  rw [Matrix.isSigmaHermitian_iff, hermitianEquivMap_apply, Matrix.sigmaConjTranspose_smul, hμ,
    Matrix.sigmaConjTranspose_mul, Matrix.sigmaConjTranspose_mul,
    Matrix.sigmaConjTranspose_sigmaConjTranspose hσ]
  have hAmap : (A.map φ).sigmaConjTranspose σ = A.map φ := by
    ext i j; simp only [Matrix.sigmaConjTranspose_apply, Matrix.map_apply, hcomm, hA.apply i j]
  rw [hAmap, Matrix.mul_assoc]

/-- Two Hermitian codes $C, D \subseteq M_n(E)$ are *Hermitian equivalent* if
$D = \{\mu N A^\varphi N^* + B \mid A \in C\}$ for some $\mu \in \mathrm{Fix}(\sigma)^\times$,
$N \in \mathrm{GL}_n(E)$, $\varphi \in \mathrm{Aut}(E)$, and $\sigma$-Hermitian $B$. -/
def IsHermitianEquiv (σ : E →+* E) (n : ℕ) (C D : Set (Matrix (Fin n) (Fin n) E)) : Prop :=
  ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E)
    (B : Matrix (Fin n) (Fin n) E),
    μ ≠ 0 ∧ IsUnit N ∧ B.IsSigmaHermitian σ ∧
      D = (fun A ↦ hermitianEquivMap σ (μ : E) N φ A + B) '' C

/-- Characterization of `RankMetric.IsHermitianEquiv`. -/
@[simp, grind =] lemma isHermitianEquiv_iff {σ : E →+* E} {n : ℕ}
    {C D : Set (Matrix (Fin n) (Fin n) E)} :
    IsHermitianEquiv σ n C D ↔
      ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E)
        (B : Matrix (Fin n) (Fin n) E),
        μ ≠ 0 ∧ IsUnit N ∧ B.IsSigmaHermitian σ ∧
          D = (fun A ↦ hermitianEquivMap σ (μ : E) N φ A + B) '' C := Iff.rfl

/-- Two Hermitian codes $C, D \subseteq M_n(E)$ are *linearly Hermitian equivalent* if they are
Hermitian equivalent with $\varphi = \mathrm{id}_E$. -/
def IsLinearHermitianEquiv (σ : E →+* E) (n : ℕ) (C D : Set (Matrix (Fin n) (Fin n) E)) : Prop :=
  ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E)
    (B : Matrix (Fin n) (Fin n) E),
    μ ≠ 0 ∧ IsUnit N ∧ B.IsSigmaHermitian σ ∧
      D = (fun A ↦ hermitianEquivMap σ (μ : E) N (RingEquiv.refl E) A + B) '' C

/-- Characterization of `RankMetric.IsLinearHermitianEquiv`. -/
@[simp, grind =] lemma isLinearHermitianEquiv_iff {σ : E →+* E} {n : ℕ}
    {C D : Set (Matrix (Fin n) (Fin n) E)} :
    IsLinearHermitianEquiv σ n C D ↔
      ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E)
        (B : Matrix (Fin n) (Fin n) E),
        μ ≠ 0 ∧ IsUnit N ∧ B.IsSigmaHermitian σ ∧
          D = (fun A ↦ hermitianEquivMap σ (μ : E) N (RingEquiv.refl E) A + B) '' C := Iff.rfl

/-- Any linear Hermitian equivalence is a Hermitian equivalence. -/
theorem IsLinearHermitianEquiv.isHermitianEquiv {σ : E →+* E} {n : ℕ}
    {C D : Set (Matrix (Fin n) (Fin n) E)} (h : IsLinearHermitianEquiv σ n C D) :
    IsHermitianEquiv σ n C D := by
  rcases h with ⟨μ, N, B, hμ, hN, hB, hD⟩; exact ⟨μ, N, RingEquiv.refl E, B, hμ, hN, hB, hD⟩

private lemma hermitianEquivMap_add {n : ℕ} (σ : E →+* E) (μ : E)
    (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E) (A B : Matrix (Fin n) (Fin n) E) :
    hermitianEquivMap σ μ N φ (A + B) =
      hermitianEquivMap σ μ N φ A + hermitianEquivMap σ μ N φ B := by
  rw [hermitianEquivMap_apply, Matrix.map_add φ (map_add φ), Matrix.mul_add, Matrix.add_mul,
    smul_add, ← hermitianEquivMap_apply, ← hermitianEquivMap_apply]

private lemma hermitianEquivMap_sub {n : ℕ} (σ : E →+* E) (μ : E)
    (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E) (A B : Matrix (Fin n) (Fin n) E) :
    hermitianEquivMap σ μ N φ (A - B) =
      hermitianEquivMap σ μ N φ A - hermitianEquivMap σ μ N φ B := by
  rw [hermitianEquivMap_apply, Matrix.map_sub φ (map_sub φ), Matrix.mul_sub, Matrix.sub_mul,
    smul_sub, ← hermitianEquivMap_apply, ← hermitianEquivMap_apply]

/-- For additive codes $C, D \le M_n(E)$, Hermitian equivalence holds with zero translation
($B = 0$) whenever it holds with some translation $B$. -/
theorem isHermitianEquiv_addSubgroup_iff {σ : E →+* E}
    {n : ℕ} {C D : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsHermitianEquiv σ n (C : Set (Matrix (Fin n) (Fin n) E))
        (D : Set (Matrix (Fin n) (Fin n) E)) ↔
      ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E) (φ : E ≃+* E),
        μ ≠ 0 ∧ IsUnit N ∧
          (D : Set (Matrix (Fin n) (Fin n) E)) = hermitianEquivMap σ (μ : E) N φ '' C := by
  constructor
  · rintro ⟨μ, N, φ, B, hμ, hN, _, hD⟩
    have h0 : (0 : Matrix (Fin n) (Fin n) E) ∈ (D : Set (Matrix (Fin n) (Fin n) E)) := D.zero_mem
    rw [hD] at h0; rcases h0 with ⟨A₀, hA₀C, hA₀⟩; dsimp only at hA₀
    refine ⟨μ, N, φ, hμ, hN, ?_⟩
    ext X; rw [hD]
    constructor
    · rintro ⟨A, hAC, rfl⟩; refine ⟨A - A₀, C.sub_mem hAC hA₀C, ?_⟩
      dsimp only; rw [hermitianEquivMap_sub, eq_neg_iff_add_eq_zero.mpr hA₀, sub_neg_eq_add]
    · rintro ⟨A, hAC, rfl⟩; refine ⟨A + A₀, C.add_mem hAC hA₀C, ?_⟩
      dsimp only; rw [hermitianEquivMap_add, add_assoc, hA₀, add_zero]
  · rintro ⟨μ, N, φ, hμ, hN, hD⟩
    exact ⟨μ, N, φ, 0, hμ, hN, Matrix.isSigmaHermitian_zero σ, by simpa only [add_zero] using hD⟩

/-- Same translation-elimination characterization for `IsLinearHermitianEquiv` on additive codes. -/
theorem isLinearHermitianEquiv_addSubgroup_iff {σ : E →+* E}
    {n : ℕ} {C D : AddSubgroup (Matrix (Fin n) (Fin n) E)} :
    IsLinearHermitianEquiv σ n (C : Set (Matrix (Fin n) (Fin n) E))
        (D : Set (Matrix (Fin n) (Fin n) E)) ↔
      ∃ (μ : σ.eqLocusField (RingHom.id E)) (N : Matrix (Fin n) (Fin n) E),
        μ ≠ 0 ∧ IsUnit N ∧
          (D : Set (Matrix (Fin n) (Fin n) E)) =
            hermitianEquivMap σ (μ : E) N (RingEquiv.refl E) '' C := by
  constructor
  · rintro ⟨μ, N, B, hμ, hN, _, hD⟩
    have h0 : (0 : Matrix (Fin n) (Fin n) E) ∈ (D : Set (Matrix (Fin n) (Fin n) E)) := D.zero_mem
    rw [hD] at h0; rcases h0 with ⟨A₀, hA₀C, hA₀⟩; dsimp only at hA₀
    refine ⟨μ, N, hμ, hN, ?_⟩
    ext X; rw [hD]
    constructor
    · rintro ⟨A, hAC, rfl⟩; refine ⟨A - A₀, C.sub_mem hAC hA₀C, ?_⟩
      dsimp only; rw [hermitianEquivMap_sub, eq_neg_iff_add_eq_zero.mpr hA₀, sub_neg_eq_add]
    · rintro ⟨A, hAC, rfl⟩; refine ⟨A + A₀, C.add_mem hAC hA₀C, ?_⟩
      dsimp only; rw [hermitianEquivMap_add, add_assoc, hA₀, add_zero]
  · rintro ⟨μ, N, hμ, hN, hD⟩
    exact ⟨μ, N, 0, hμ, hN, Matrix.isSigmaHermitian_zero σ, by simpa only [add_zero] using hD⟩

/-- `hermitianEquivMap` preserves matrix rank when `μ ≠ 0` and `IsUnit N`. -/
theorem rank_hermitianEquivMap {σ : E →+* E} {n : ℕ} {μ : E} (hμ : μ ≠ 0)
    {N : Matrix (Fin n) (Fin n) E} (hN : IsUnit N) (φ : E ≃+* E)
    (A : Matrix (Fin n) (Fin n) E) :
    (hermitianEquivMap σ μ N φ A).rank = A.rank := by
  rw [hermitianEquivMap_apply]
  have hsmul : ∀ M : Matrix (Fin n) (Fin n) E, (μ • M).rank = M.rank := by
    intro M
    have hM : μ • M = Matrix.diagonal (fun _ : Fin n ↦ μ) * M := by
      ext i j; simp [Matrix.diagonal_mul]
    rw [hM]
    have hdiag : IsUnit (Matrix.diagonal (fun _ : Fin n ↦ μ)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hμ).isUnit
    exact Matrix.rank_mul_eq_right_of_isUnit_det (Matrix.diagonal fun _ ↦ μ) M
      ((Matrix.isUnit_iff_isUnit_det _).mp hdiag)
  rw [hsmul]
  have hNstar : IsUnit (N.sigmaConjTranspose σ) := by
    rcases hN with ⟨U, rfl⟩
    refine ⟨⟨U.1.sigmaConjTranspose σ, (U⁻¹).1.sigmaConjTranspose σ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.sigmaConjTranspose_mul, Units.inv_mul, Matrix.sigmaConjTranspose_one]
    · rw [← Matrix.sigmaConjTranspose_mul, Units.mul_inv, Matrix.sigmaConjTranspose_one]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hNstar)]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hN)]
  exact RankMetric.rank_map_ringHom φ.toRingHom A

end CodeDefinitions

end RankMetric

/-! ### Part 2: Closed Form & Inversion of `AssociationScheme.hermitianP` -/

namespace AssociationScheme

section QBinomIdentities

/-- For $0 \le k \le m$ and $q : \mathbb{Z}$, $\begin{bmatrix} m \\ k \end{bmatrix}_{-q} \equiv 1
\pmod q$. -/
theorem qBinom_neg_nat_modEq_one (q : ℕ) :
    ∀ m k : ℕ, k ≤ m → qBinom (-(q : ℤ)) m k ≡ 1 [ZMOD (q : ℤ)] := by
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [qBinom_zero_right]
  | succ m ih =>
    intro k hk
    cases k with
    | zero => rw [qBinom_zero_right]
    | succ k =>
      rw [qBinom_succ_succ]
      have h1 : (-(q : ℤ)) ^ (k + 1) ≡ 0 [ZMOD (q : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_pow (dvd_neg.mpr dvd_rfl) (Nat.succ_ne_zero k)
      have h2 := ih k (Nat.succ_le_succ_iff.mp hk)
      calc
        (-(q : ℤ)) ^ (k + 1) * qBinom (-(q : ℤ)) m (k + 1) + qBinom (-(q : ℤ)) m k
            ≡ 0 * qBinom (-(q : ℤ)) m (k + 1) + 1 [ZMOD (q : ℤ)] := (h1.mul_right _).add h2
        _ = 1 := by ring

/-- When $p$ is prime and $p \mid q$, $p$ does not divide
$\begin{bmatrix} m \\ k \end{bmatrix}_{-q}$ for $k \le m$. -/
theorem not_dvd_qBinom_neg_of_prime_dvd {p q m k : ℕ} (hp : p.Prime) (hpq : p ∣ q)
    (hkm : k ≤ m) : ¬ ((p : ℤ) ∣ qBinom (-(q : ℤ)) m k) := by
  have hmod : qBinom (-(q : ℤ)) m k ≡ 1 [ZMOD (q : ℤ)] := qBinom_neg_nat_modEq_one q m k hkm
  have hmodp : qBinom (-(q : ℤ)) m k ≡ 1 [ZMOD (p : ℤ)] :=
    hmod.of_dvd (Int.natCast_dvd_natCast.mpr hpq)
  intro hdvd
  have h01 : (0 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_zero_iff_dvd.mpr hdvd).symm.trans hmodp
  have hd1 : (p : ℤ) ∣ 1 := by
    simpa [Int.modEq_iff_dvd] using h01
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd1)

private theorem neg_nat_pow_sub_one_ne_zero {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    (-(q : ℚ)) ^ t - 1 ≠ 0 := by
  have hpow : (2 : ℚ) ≤ |(-(q : ℚ)) ^ t| := by
    rw [abs_pow, abs_neg, Nat.abs_cast]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
    calc
      (2 : ℚ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ (q : ℚ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq2 1
      _ ≤ (q : ℚ) ^ t := pow_le_pow_right₀ (by linarith) ht
  intro h
  have heq : (-(q : ℚ)) ^ t = 1 := sub_eq_zero.mp h
  rw [heq, abs_one] at hpow
  norm_num at hpow

private theorem qBinom_succ_mul_sub {R : Type*} [CommRing R] (x : R) {m k : ℕ} (hk : k ≤ m) :
    qBinom x (m + 1) k * (x ^ (m + 1 - k) - 1) = qBinom x m k * (x ^ (m + 1) - 1) := by
  cases k with
  | zero =>
    simp only [qBinom_zero_right, Nat.sub_zero, one_mul]
  | succ k =>
    rw [qBinom_succ_succ x m k]
    have h1 : qBinom x m (k + 1) * (x ^ (k + 1) - 1) = qBinom x m k * (x ^ (m - k) - 1) :=
      qBinom_mul_pow_sub_one_ring x m k
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]
    have hexp : x ^ (k + 1) * (x ^ (m - k) - 1) + (x ^ (k + 1) - 1) = x ^ (m + 1) - 1 := by
      have hpow : x ^ (k + 1) * x ^ (m - k) = x ^ (m + 1) := by
        rw [← pow_add]
        congr 1; omega
      linear_combination hpow
    calc
      (x ^ (k + 1) * qBinom x m (k + 1) + qBinom x m k) * (x ^ (m - k) - 1)
          = x ^ (k + 1) * qBinom x m (k + 1) * (x ^ (m - k) - 1) +
              qBinom x m k * (x ^ (m - k) - 1) := by ring
      _ = x ^ (k + 1) * qBinom x m (k + 1) * (x ^ (m - k) - 1) +
            qBinom x m (k + 1) * (x ^ (k + 1) - 1) := by rw [h1]
      _ = qBinom x m (k + 1) * (x ^ (k + 1) * (x ^ (m - k) - 1) + (x ^ (k + 1) - 1)) := by ring
      _ = qBinom x m (k + 1) * (x ^ (m + 1) - 1) := by rw [hexp]

private theorem qBinom_mul_qBinom_eq_neg {q : ℕ} (hq : 2 ≤ q) :
    ∀ m a b : ℕ, b ≤ a → a ≤ m →
      qBinom (-(q : ℚ)) (m - b) (a - b) * qBinom (-(q : ℚ)) m b =
        qBinom (-(q : ℚ)) m a * qBinom (-(q : ℚ)) a b := by
  let x : ℚ := -(q : ℚ)
  intro m a b hba ham
  have aux : ∀ r : ℕ, b + r ≤ m →
      qBinom x (m - b) r * qBinom x m b = qBinom x m (b + r) * qBinom x (b + r) b := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.add_zero, qBinom_zero_right, qBinom_self, one_mul, mul_one]
    | succ r ihr =>
      have hr0 : b + r ≤ m := Nat.le_of_succ_le hr
      have ih := ihr hr0
      have hnz_r : x ^ (r + 1) - 1 ≠ 0 := neg_nat_pow_sub_one_ne_zero hq (by omega)
      have hnz_br : x ^ (b + r + 1) - 1 ≠ 0 := neg_nat_pow_sub_one_ne_zero hq (by omega)
      have h1 : qBinom x (m - b) (r + 1) * (x ^ (r + 1) - 1) =
          qBinom x (m - b) r * (x ^ (m - (b + r)) - 1) := by
        simpa [Nat.sub_sub] using qBinom_mul_pow_sub_one_ring x (m - b) r
      have h2 : qBinom x m (b + r + 1) * (x ^ (b + r + 1) - 1) =
          qBinom x m (b + r) * (x ^ (m - (b + r)) - 1) :=
        qBinom_mul_pow_sub_one_ring x m (b + r)
      have h3 : qBinom x (b + r + 1) b * (x ^ (r + 1) - 1) =
          qBinom x (b + r) b * (x ^ (b + r + 1) - 1) := by
        have hs := qBinom_succ_mul_sub x (m := b + r) (k := b) (by omega)
        rwa [show b + r + 1 - b = r + 1 by omega] at hs
      apply mul_right_cancel₀ (mul_ne_zero hnz_r hnz_br)
      calc
        qBinom x (m - b) (r + 1) * qBinom x m b * ((x ^ (r + 1) - 1) * (x ^ (b + r + 1) - 1))
            = (qBinom x (m - b) (r + 1) * (x ^ (r + 1) - 1)) * qBinom x m b *
                (x ^ (b + r + 1) - 1) := by ring
        _ = (qBinom x (m - b) r * qBinom x m b) * (x ^ (m - (b + r)) - 1) *
              (x ^ (b + r + 1) - 1) := by rw [h1]; ring
        _ = (qBinom x m (b + r) * (x ^ (m - (b + r)) - 1)) *
              (qBinom x (b + r) b * (x ^ (b + r + 1) - 1)) := by rw [ih]; ring
        _ = (qBinom x m (b + r + 1) * (x ^ (b + r + 1) - 1)) *
              (qBinom x (b + r + 1) b * (x ^ (r + 1) - 1)) := by rw [h2, h3]
        _ = qBinom x m (b + (r + 1)) * qBinom x (b + (r + 1)) b *
              ((x ^ (r + 1) - 1) * (x ^ (b + r + 1) - 1)) := by
            have hadd : b + (r + 1) = b + r + 1 := by omega
            rw [hadd]; ring
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hba
  simpa [Nat.add_sub_cancel_left] using aux r ham

private theorem sum_neg_one_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), (-1 : R) ^ t * x ^ (t.choose 2) * qBinom x m t =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsplit : ∀ t ∈ Finset.range (m + 2),
        (-1 : R) ^ t * x ^ (t.choose 2) * qBinom x (m + 1) t =
          (-1 : R) ^ t * x ^ ((t + 1).choose 2) * qBinom x m t +
            (if 0 < t then (-1 : R) ^ t * x ^ (t.choose 2) * qBinom x m (t - 1) else 0) := by
      intro t ht
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, qBinom_succ_succ]
        have hch : (t + 2).choose 2 = (t + 1).choose 2 + (t + 1) := by
          rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right, add_comm]
        rw [hch, pow_add]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ t ∈ Finset.range (m + 2),
        (-1 : R) ^ t * x ^ ((t + 1).choose 2) * qBinom x m t =
        ∑ t ∈ Finset.range (m + 1),
          (-1 : R) ^ t * x ^ ((t + 1).choose 2) * qBinom x m t := by
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt x (by omega), mul_zero, add_zero]
    have hs2 : ∑ t ∈ Finset.range (m + 2),
        (if 0 < t then (-1 : R) ^ t * x ^ (t.choose 2) * qBinom x m (t - 1) else 0) =
        - ∑ t ∈ Finset.range (m + 1),
            (-1 : R) ^ t * x ^ ((t + 1).choose 2) * qBinom x m t := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [lt_irrefl, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel, add_zero,
        pow_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hs1, hs2, add_neg_cancel]

private def cCoeff (x : ℚ) (n k r : ℕ) : ℚ :=
  if r ≤ k then (-1 : ℚ) ^ k * x ^ ((k - r).choose 2 + n * r) * qBinom x (n - r) (k - r) else 0

private lemma cCoeff_of_le {x : ℚ} {n k r : ℕ} (hrk : r ≤ k) :
    cCoeff x n k r =
      (-1 : ℚ) ^ k * x ^ ((k - r).choose 2 + n * r) * qBinom x (n - r) (k - r) := by
  simp [cCoeff, hrk]

private lemma cCoeff_of_gt {x : ℚ} {n k r : ℕ} (hrk : k < r) :
    cCoeff x n k r = 0 := by
  simp [cCoeff, not_le_of_gt hrk]

private lemma mul_qBinom_sub_left_step (x : ℚ) {n i r : ℕ} (hin : i ≤ n) :
    (x ^ (2 * n - i) - 1) * qBinom x (n - i) r =
      x ^ (n + r) * (x ^ (r + 1) - 1) * qBinom x (n - i) (r + 1) +
        (x ^ (n + r) - 1) * qBinom x (n - i) r := by
  by_cases hr : r ≤ n - i
  · have hmul := qBinom_mul_pow_sub_one_ring x (n - i) r
    have hexp : 2 * n - i = (n + r) + (n - i - r) := by omega
    rw [hexp, pow_add]
    calc
      (x ^ (n + r) * x ^ (n - i - r) - 1) * qBinom x (n - i) r
          = x ^ (n + r) * (qBinom x (n - i) r * (x ^ (n - i - r) - 1)) +
              (x ^ (n + r) - 1) * qBinom x (n - i) r := by ring
      _ = x ^ (n + r) * (qBinom x (n - i) (r + 1) * (x ^ (r + 1) - 1)) +
            (x ^ (n + r) - 1) * qBinom x (n - i) r := by rw [hmul]
      _ = x ^ (n + r) * (x ^ (r + 1) - 1) * qBinom x (n - i) (r + 1) +
            (x ^ (n + r) - 1) * qBinom x (n - i) r := by ring
  · have hlt : n - i < r := Nat.lt_of_not_ge hr
    rw [qBinom_eq_zero_of_lt x hlt, qBinom_eq_zero_of_lt x (by omega)]
    ring

private lemma hermitianA_mul_one_sub {q n k : ℕ} :
    (1 - (-(q : ℚ))) * hermitianA (q : ℚ) n k =
      (-(q : ℚ)) ^ (2 * k) - 1 + (-(q : ℚ)) ^ (k - 1) * ((-(q : ℚ)) ^ k - 1) := by
  have h1q : (1 : ℚ) - (-(q : ℚ)) = (q : ℚ) + 1 := by ring
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hermitianA_def, hermitianB_zero_right, hermitianB_def, hermitianC_def, h1q]
  have hnq : (-(q : ℚ) - 1) = -((q : ℚ) + 1) := by ring
  rw [hnq]
  have he2n : (q : ℚ) ^ (2 * n) = (-(q : ℚ)) ^ (2 * n) := (Even.neg_pow (even_two_mul n) _).symm
  have he2k : (q : ℚ) ^ (2 * k) = (-(q : ℚ)) ^ (2 * k) := (Even.neg_pow (even_two_mul k) _).symm
  rw [he2n, he2k]
  field_simp [hq1]
  ring

private lemma hermitianB_mul_one_sub {q n k : ℕ} :
    (1 - (-(q : ℚ))) * hermitianB (q : ℚ) n k =
      (-(q : ℚ)) ^ (2 * n) - (-(q : ℚ)) ^ (2 * k) := by
  have h1q : (1 : ℚ) - (-(q : ℚ)) = (q : ℚ) + 1 := by ring
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hermitianB_def, h1q, (Even.neg_pow (even_two_mul n) _).symm,
    (Even.neg_pow (even_two_mul k) _).symm]
  field_simp [hq1]

private lemma hermitianC_mul_one_sub {q k : ℕ} :
    (1 - (-(q : ℚ))) * hermitianC (q : ℚ) (k + 1) =
      -((-(q : ℚ)) ^ k * ((-(q : ℚ)) ^ (k + 1) - 1)) := by
  have h1q : (1 : ℚ) - (-(q : ℚ)) = (q : ℚ) + 1 := by ring
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hermitianC_def, h1q, Nat.add_sub_cancel]
  have hnq : (-(q : ℚ) - 1) = -((q : ℚ) + 1) := by ring
  rw [hnq]
  field_simp [hq1]

private lemma cCoeff_recurrence_pointwise {q n k r : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k < n) :
    (if 0 < r then
        (-(q : ℚ)) ^ (n + r - 1) * ((-(q : ℚ)) ^ r - 1) * cCoeff (-(q : ℚ)) n k (r - 1)
      else 0) +
      ((-(q : ℚ)) ^ (n + r) - 1) * cCoeff (-(q : ℚ)) n k r =
    (-((-(q : ℚ)) ^ k * ((-(q : ℚ)) ^ (k + 1) - 1))) * cCoeff (-(q : ℚ)) n (k + 1) r +
      ((-(q : ℚ)) ^ (2 * k) - 1 + (-(q : ℚ)) ^ (k - 1) * ((-(q : ℚ)) ^ k - 1)) *
        cCoeff (-(q : ℚ)) n k r +
      ((-(q : ℚ)) ^ (2 * n) - (-(q : ℚ)) ^ (2 * (k - 1))) * cCoeff (-(q : ℚ)) n (k - 1) r := by
  set x : ℚ := -(q : ℚ)
  rcases lt_trichotomy (k + 1) r with hlt | heq | hgt
  · have hr1 : k < r - 1 := by omega
    rw [cCoeff_of_gt hr1, cCoeff_of_gt (by omega : k < r), cCoeff_of_gt hlt,
      cCoeff_of_gt (by omega : k - 1 < r)]
    simp
  · subst heq
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    rw [cCoeff_of_le le_rfl, cCoeff_of_gt (Nat.lt_succ_self k), cCoeff_of_le le_rfl,
      cCoeff_of_gt (by omega : k - 1 < k + 1)]
    simp only [Nat.sub_self, qBinom_zero_right, mul_one, mul_zero]
    have hpow_top : x ^ (n + (k + 1) - 1) * (x ^ (k + 1) - 1) * ((-1 : ℚ) ^ k * x ^ (n * k)) =
        (-1 : ℚ) ^ k * x ^ (n * (k + 1)) * x ^ k * (x ^ (k + 1) - 1) := by
      have hsub_add : x ^ (n + (k + 1) - 1) * x ^ (n * k) = x ^ (n * (k + 1)) * x ^ k := by
        rw [← pow_add, ← pow_add]; congr 1
        have hnk : n * (k + 1) = n * k + n := by ring
        omega
      calc
        x ^ (n + (k + 1) - 1) * (x ^ (k + 1) - 1) * ((-1 : ℚ) ^ k * x ^ (n * k))
            = (-1 : ℚ) ^ k * (x ^ (n + (k + 1) - 1) * x ^ (n * k)) * (x ^ (k + 1) - 1) := by ring
        _ = (-1 : ℚ) ^ k * x ^ (n * (k + 1)) * x ^ k * (x ^ (k + 1) - 1) := by rw [hsub_add]; ring
    have hpow_kk1 : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by rw [pow_succ]; ring
    have hch0 : (0 : ℕ).choose 2 = 0 := rfl
    rw [hch0, zero_add, hpow_top, hpow_kk1]
    ring
  · have hrk : r ≤ k := by omega
    set m : ℕ := k - r
    rw [cCoeff_of_le (by omega : r ≤ k + 1), cCoeff_of_le hrk]
    have hcp1 : k + 1 - r = m + 1 := by omega
    rw [hcp1]
    have hnz1 : x ^ (m + 1) - 1 ≠ 0 := neg_nat_pow_sub_one_ne_zero hq (by omega)
    have hmul_m1 : qBinom x (n - r) (m + 1) * (x ^ (m + 1) - 1) =
        qBinom x (n - r) m * (x ^ (n - r - m) - 1) :=
      qBinom_mul_pow_sub_one_ring x (n - r) m
    have hch_m1 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
    have hleft_shift : (if 0 < r then
        x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) * (x ^ (m + 1) - 1) =
        (if 0 < r then
          (-1 : ℚ) ^ k * x ^ (n + r - 1 + (m + 1).choose 2 + n * (r - 1)) * (x ^ r - 1) *
            (x ^ (n - r - m) * (x ^ (m + 1) - 1) + (x ^ (n - r - m) - 1)) *
            qBinom x (n - r) m else 0) := by
      split_ifs with hr0
      · rw [cCoeff_of_le (by omega : r - 1 ≤ k)]
        have hksub : k - (r - 1) = m + 1 := by omega
        have hnsub : n - (r - 1) = (n - r) + 1 := by omega
        rw [hksub, hnsub, qBinom_succ_succ_dual x (n - r) m]
        have h1 : (x ^ (n - r - m) * qBinom x (n - r) m + qBinom x (n - r) (m + 1)) *
            (x ^ (m + 1) - 1) =
            (x ^ (n - r - m) * (x ^ (m + 1) - 1) + (x ^ (n - r - m) - 1)) *
              qBinom x (n - r) m := by
          linear_combination hmul_m1
        calc
          x ^ (n + r - 1) * (x ^ r - 1) *
              ((-1 : ℚ) ^ k * x ^ ((m + 1).choose 2 + n * (r - 1)) *
                (x ^ (n - r - m) * qBinom x (n - r) m + qBinom x (n - r) (m + 1))) *
              (x ^ (m + 1) - 1)
              = (-1 : ℚ) ^ k * (x ^ (n + r - 1) * x ^ ((m + 1).choose 2 + n * (r - 1))) *
                  (x ^ r - 1) *
                  ((x ^ (n - r - m) * qBinom x (n - r) m + qBinom x (n - r) (m + 1)) *
                    (x ^ (m + 1) - 1)) := by ring
          _ = (-1 : ℚ) ^ k * x ^ (n + r - 1 + (m + 1).choose 2 + n * (r - 1)) *
                (x ^ r - 1) *
                (x ^ (n - r - m) * (x ^ (m + 1) - 1) + (x ^ (n - r - m) - 1)) *
                qBinom x (n - r) m := by
              rw [h1, ← pow_add, ← Nat.add_assoc]; ring
      · simp
    by_cases hm0 : m = 0
    · have hr_eq : r = k := by omega
      rw [hr_eq, cCoeff_of_gt (by omega : k - 1 < k), mul_zero, add_zero]
      rw [hr_eq] at hleft_shift
      apply mul_right_cancel₀ hnz1
      rw [add_mul, hleft_shift, hm0]
      have hk0 : 0 < k := by omega
      have hch1 : Nat.choose 1 2 = 0 := Nat.choose_eq_zero_of_lt (by decide)
      have hch0 : Nat.choose 0 2 = 0 := rfl
      simp only [hk0, ↓reduceIte, hch1, hch0, Nat.sub_zero, Nat.sub_self, zero_add, add_zero,
        qBinom_zero_right, mul_one, pow_one]
      have hpow_rk : x ^ (n + k - 1 + n * (k - 1)) = x ^ (k - 1) * x ^ (n * k) := by
        rw [← pow_add]; congr 1
        have hmul_eq : n * k = n * (k - 1) + n := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1]
          ring
        omega
      have hpow_kk1 : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by rw [pow_succ]; ring
      have h2k : x ^ (2 * k) = x ^ k * x ^ k := by rw [← pow_add]; congr 1; omega
      have hnk : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add]; congr 1; omega
      have hnk2 : x ^ (k - 1) * x ^ (n - k) * x = x ^ n := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hx_add : x ^ (n + k) = x ^ n * x ^ k := by rw [← pow_add]
      have hmul_m1' : qBinom x (n - k) 1 * (x - 1) = x ^ (n - k) - 1 := by
        simpa [Nat.sub_zero, pow_one, qBinom_zero_right, one_mul] using
          qBinom_mul_pow_sub_one_ring x (n - k) 0
      rw [hpow_rk, hpow_kk1, hx_add, add_mul]
      calc
        (-1 : ℚ) ^ k * (x ^ (k - 1) * x ^ (n * k)) * (x ^ k - 1) *
              (x ^ (n - k) * (x - 1) + (x ^ (n - k) - 1)) +
            (x ^ n * x ^ k - 1) * ((-1 : ℚ) ^ k * x ^ (n * k)) * (x - 1)
            = (-1 : ℚ) ^ k * x ^ (n * k) *
                ((x ^ (k - 1) * x ^ (n - k) * x - x ^ (k - 1)) * (x ^ k - 1) +
                  (x ^ n * x ^ k - 1) * (x - 1)) := by ring
        _ = (-1 : ℚ) ^ k * x ^ (n * k) *
              (x ^ k * (x ^ k * x - 1) * (x ^ (n - k) - 1) +
                (x ^ k * x ^ k - 1 + x ^ (k - 1) * (x ^ k - 1)) * (x - 1)) := by
              have hxkm : x ^ (k - 1) * x = x ^ k := by rw [← pow_succ]; congr 1; omega
              rw [hnk2]
              have hdiff : x ^ k * (x ^ k * x - 1) * (x ^ (n - k) - 1) =
                  x ^ n * (x ^ k * x - 1) - x ^ k * (x ^ k * x - 1) := by
                linear_combination (x ^ k * x - 1) * hnk
              have hsub1 : (x ^ n - x ^ (k - 1)) * (x ^ k - 1) + (x ^ n * x ^ k - 1) * (x - 1) =
                  x ^ k * (x ^ k * x - 1) * (x ^ (n - k) - 1) +
                    (x ^ k * x ^ k - 1 + x ^ (k - 1) * (x ^ k - 1)) * (x - 1) := by
                rw [hdiff]
                linear_combination -(x ^ k - 1) * hxkm
              rw [hsub1]
        _ = -(x ^ k * (x ^ (k + 1) - 1)) *
                (-(-1 : ℚ) ^ k * x ^ (n * k) * qBinom x (n - k) 1) * (x - 1) +
              (x ^ (2 * k) - 1 + x ^ (k - 1) * (x ^ k - 1)) *
                ((-1 : ℚ) ^ k * x ^ (n * k)) * (x - 1) := by
              calc
                (-1 : ℚ) ^ k * x ^ (n * k) *
                      (x ^ k * (x ^ k * x - 1) * (x ^ (n - k) - 1) +
                        (x ^ k * x ^ k - 1 + x ^ (k - 1) * (x ^ k - 1)) * (x - 1))
                    = -(x ^ k * (x ^ (k + 1) - 1)) *
                          (-(-1 : ℚ) ^ k * x ^ (n * k) * (qBinom x (n - k) 1 * (x - 1))) +
                        (x ^ (2 * k) - 1 + x ^ (k - 1) * (x ^ k - 1)) *
                          ((-1 : ℚ) ^ k * x ^ (n * k)) * (x - 1) := by
                      rw [hmul_m1', h2k, pow_succ x k]; ring
                _ = _ := by ring
    · set m' : ℕ := m - 1
      have hm_succ : m = m' + 1 := by omega
      rw [cCoeff_of_le (by omega : r ≤ k - 1)]
      have hcm1 : k - 1 - r = m' := by omega
      rw [hcm1]
      set a : ℕ := n - k
      have ha : 1 ≤ a := by omega
      have han : n = a + m' + r + 1 := by omega
      have hka : k = m' + r + 1 := by omega
      have hnr_m : n - r - m = a := by omega
      have hnr_m' : n - r - m' = a + 1 := by omega
      have hnz2 : x ^ (n - r - m') - 1 ≠ 0 := neg_nat_pow_sub_one_ne_zero hq (by omega)
      have hmul_m0 : qBinom x (n - r) m * (x ^ m - 1) =
          qBinom x (n - r) m' * (x ^ (n - r - m') - 1) := by
        simpa [← hm_succ] using qBinom_mul_pow_sub_one_ring x (n - r) m'
      have hch_m : m.choose 2 = m'.choose 2 + m' := by
        rw [hm_succ, Nat.choose_succ_succ m' 1, Nat.choose_one_right, add_comm]
      apply mul_right_cancel₀ (mul_ne_zero hnz1 hnz2)
      have hL1 : (if 0 < r then
          x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) *
          ((x ^ (m + 1) - 1) * (x ^ (n - r - m') - 1)) =
          (if 0 < r then
            (-1 : ℚ) ^ k * x ^ (n + r - 1 + (m + 1).choose 2 + n * (r - 1)) * (x ^ r - 1) *
              (x ^ (n - r - m) * (x ^ (m + 1) - 1) + (x ^ (n - r - m) - 1)) *
              (x ^ (n - r - m') - 1) * qBinom x (n - r) m else 0) := by
        rw [← mul_assoc, hleft_shift]
        split_ifs <;> ring
      have hR1 : -(x ^ k * (x ^ (k + 1) - 1)) *
          ((-1 : ℚ) ^ (k + 1) * x ^ ((m + 1).choose 2 + n * r) * qBinom x (n - r) (m + 1)) *
          ((x ^ (m + 1) - 1) * (x ^ (n - r - m') - 1)) =
          (-1 : ℚ) ^ k * x ^ (k + (m + 1).choose 2 + n * r) * (x ^ (k + 1) - 1) *
            (x ^ (n - r - m) - 1) * (x ^ (n - r - m') - 1) * qBinom x (n - r) m := by
        have hkk1 : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by rw [pow_succ]; ring
        calc
          -(x ^ k * (x ^ (k + 1) - 1)) *
              ((-1 : ℚ) ^ (k + 1) * x ^ ((m + 1).choose 2 + n * r) * qBinom x (n - r) (m + 1)) *
              ((x ^ (m + 1) - 1) * (x ^ (n - r - m') - 1))
              = -(-1 : ℚ) ^ (k + 1) * (x ^ k * x ^ ((m + 1).choose 2 + n * r)) *
                  (x ^ (k + 1) - 1) * (qBinom x (n - r) (m + 1) * (x ^ (m + 1) - 1)) *
                  (x ^ (n - r - m') - 1) := by ring
          _ = (-1 : ℚ) ^ k * x ^ (k + (m + 1).choose 2 + n * r) * (x ^ (k + 1) - 1) *
                (x ^ (n - r - m) - 1) * (x ^ (n - r - m') - 1) * qBinom x (n - r) m := by
              rw [hmul_m1, hkk1, pow_add]; ring
      have hR3 : (x ^ (2 * n) - x ^ (2 * (k - 1))) *
          ((-1 : ℚ) ^ (k - 1) * x ^ (m'.choose 2 + n * r) * qBinom x (n - r) m') *
          ((x ^ (m + 1) - 1) * (x ^ (n - r - m') - 1)) =
          -(-1 : ℚ) ^ k * x ^ (m'.choose 2 + n * r) * (x ^ (2 * n) - x ^ (2 * (k - 1))) *
            (x ^ (m + 1) - 1) * (x ^ m - 1) * qBinom x (n - r) m := by
        have hkneg : (-1 : ℚ) ^ (k - 1) = -(-1 : ℚ) ^ k := by
          cases k with
          | zero => omega
          | succ k' => simp [pow_succ]
        calc
          (x ^ (2 * n) - x ^ (2 * (k - 1))) *
              ((-1 : ℚ) ^ (k - 1) * x ^ (m'.choose 2 + n * r) * qBinom x (n - r) m') *
              ((x ^ (m + 1) - 1) * (x ^ (n - r - m') - 1))
              = (-1 : ℚ) ^ (k - 1) * x ^ (m'.choose 2 + n * r) *
                  (x ^ (2 * n) - x ^ (2 * (k - 1))) * (x ^ (m + 1) - 1) *
                  (qBinom x (n - r) m' * (x ^ (n - r - m') - 1)) := by ring
          _ = -(-1 : ℚ) ^ k * x ^ (m'.choose 2 + n * r) * (x ^ (2 * n) - x ^ (2 * (k - 1))) *
                (x ^ (m + 1) - 1) * (x ^ m - 1) * qBinom x (n - r) m := by
              rw [← hmul_m0, hkneg]; ring
      rw [add_mul, hL1, add_mul, add_mul, hR1, hR3]
      set Xm : ℚ := x ^ m'
      set Xr : ℚ := x ^ r
      set Xa : ℚ := x ^ a
      set B : ℚ := x ^ (m'.choose 2 + n * r)
      have hxm : x ^ m = x * Xm := by rw [hm_succ, pow_succ]; ring
      have hxmp1 : x ^ (m + 1) = x ^ 2 * Xm := by
        rw [hm_succ, pow_succ, pow_succ]; ring
      have hxk : x ^ k = x * Xm * Xr := by
        rw [hka, pow_add, pow_add, pow_one]; ring
      have hxkp1 : x ^ (k + 1) = x ^ 2 * Xm * Xr := by
        rw [pow_succ, hxk]; ring
      have hxkm1 : x ^ (k - 1) = Xm * Xr := by
        have he : k - 1 = m' + r := by omega
        rw [he, pow_add]
      have hx2k : x ^ (2 * k) = x ^ 2 * Xm ^ 2 * Xr ^ 2 := by
        have he : 2 * k = k + k := by omega
        rw [he, pow_add, hxk]; ring
      have hx2km1 : x ^ (2 * (k - 1)) = Xm ^ 2 * Xr ^ 2 := by
        have he : 2 * (k - 1) = (k - 1) + (k - 1) := by omega
        rw [he, pow_add, hxkm1]; ring
      have hx2n : x ^ (2 * n) = x ^ 2 * Xa ^ 2 * Xm ^ 2 * Xr ^ 2 := by
        have he : 2 * n = n + n := by omega
        have hxn : x ^ n = x * Xa * Xm * Xr := by
          rw [han, pow_add, pow_add, pow_add, pow_one]; ring
        rw [he, pow_add, hxn]; ring
      have hxnr : x ^ (n + r) = x * Xa * Xm * Xr ^ 2 := by
        have hxn : x ^ n = x * Xa * Xm * Xr := by
          rw [han, pow_add, pow_add, pow_add, pow_one]; ring
        rw [pow_add, hxn]; ring
      have hxa1 : x ^ (n - r - m') = x * Xa := by
        rw [hnr_m', pow_succ]; ring
      have hx_m : x ^ (m.choose 2 + n * r) = B * Xm := by
        rw [hch_m, ← pow_add]; congr 1; omega
      have hx_k : x ^ (k + (m + 1).choose 2 + n * r) = B * (x * Xm ^ 2) * (x * Xm * Xr) := by
        have he : k + (m + 1).choose 2 + n * r = (m'.choose 2 + n * r) + (2 * m' + 1 + k) := by
          rw [hch_m1, hch_m]; omega
        have hB : x ^ (m'.choose 2 + n * r) = B := rfl
        have h2m : x ^ (2 * m' + 1) = x * Xm ^ 2 := by
          rw [pow_succ, two_mul, pow_add]; change (Xm * Xm) * x = _; ring
        rw [he, pow_add, hB, pow_add, h2m, hxk]; ring
      have h_if_rewrite : (if 0 < r then
          (-1 : ℚ) ^ k * x ^ (n + r - 1 + (m + 1).choose 2 + n * (r - 1)) * (x ^ r - 1) *
            (x ^ (n - r - m) * (x ^ (m + 1) - 1) + (x ^ (n - r - m) - 1)) *
            (x ^ (n - r - m') - 1) * qBinom x (n - r) m else 0) =
          (-1 : ℚ) ^ k * B * (Xm ^ 2 * Xr * (Xr - 1) *
            (Xa * (x ^ 2 * Xm - 1) + (Xa - 1)) * (x * Xa - 1)) * qBinom x (n - r) m := by
        split_ifs with hr0
        · have he : n + r - 1 + (m + 1).choose 2 + n * (r - 1) =
              (m'.choose 2 + n * r) + (2 * m' + r) := by
            rw [hch_m1, hch_m]
            have hn_eq : n * r = n * (r - 1) + n := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r)]
              ring
            omega
          have hB : x ^ (m'.choose 2 + n * r) = B := rfl
          have h2m : x ^ (2 * m' + r) = Xm ^ 2 * Xr := by
            rw [pow_add, two_mul, pow_add]; change (Xm * Xm) * Xr = _; ring
          have hXa : x ^ a = Xa := rfl
          have hXr : x ^ r = Xr := rfl
          rw [he, pow_add, hB, h2m, hnr_m, hxa1, hxmp1, hXa, hXr]
          ring
        · obtain rfl : r = 0 := by omega
          have hxr0 : Xr - 1 = 0 := by simp [Xr]
          rw [hxr0]
          ring
      have hkr_m : k - r = m := rfl
      rw [h_if_rewrite, hx_m, hx_k, hxm, hxmp1, hxk, hxkp1, hxkm1, hx2k, hx2km1, hx2n, hxnr,
        hxa1, hnr_m, hkr_m]
      ring

private def hermitianPSum (q n k i : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (n + 1), cCoeff (-(q : ℚ)) n k r * qBinom (-(q : ℚ)) (n - i) r

private lemma hermitianPSum_eq_range (q n k i : ℕ) (hkn : k ≤ n) :
    hermitianPSum q n k i =
      (-1 : ℚ) ^ k * ∑ r ∈ Finset.range (k + 1),
        (-(q : ℚ)) ^ ((k - r).choose 2 + n * r) * qBinom (-(q : ℚ)) (n - r) (k - r) *
          qBinom (-(q : ℚ)) (n - i) r := by
  rw [hermitianPSum, Finset.mul_sum]
  have hzero : ∀ r ∈ Finset.range (n + 1), r ∉ Finset.range (k + 1) →
      cCoeff (-(q : ℚ)) n k r * qBinom (-(q : ℚ)) (n - i) r = 0 := by
    intro r _ hr
    rw [Finset.mem_range] at hr
    rw [cCoeff_of_gt (by omega), zero_mul]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkn 1)) hzero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [cCoeff_of_le (by omega)]
  ring

private lemma hermitianPSum_zero (q n i : ℕ) :
    hermitianPSum q n 0 i = 1 := by
  rw [hermitianPSum_eq_range q n 0 i (Nat.zero_le n)]
  simp

private lemma hermitianPSum_one {q n i : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hin : i ≤ n) :
    hermitianPSum q n 1 i = hermitianP1 (q : ℚ) n i := by
  rw [hermitianPSum_eq_range q n 1 i hn, Finset.sum_range_succ, Finset.sum_range_one]
  have hch1 : Nat.choose 1 2 = 0 := Nat.choose_eq_zero_of_lt (by decide)
  have hch0 : Nat.choose 0 2 = 0 := Nat.choose_eq_zero_of_lt (by decide)
  simp only [Nat.sub_zero, Nat.sub_self, hch1, hch0, mul_zero, add_zero, zero_add, pow_zero,
    one_mul, mul_one, pow_one, qBinom_zero_right, qBinom_one_right]
  have h1q : (1 : ℚ) - (-(q : ℚ)) = (q : ℚ) + 1 := by ring
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (-(q : ℚ)) ^ j) * (1 - (-(q : ℚ))) =
      1 - (-(q : ℚ)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, add_mul, ihm]
      rw [pow_succ]; ring
  rw [hermitianP1_def]
  apply mul_right_cancel₀ hq1
  rw [div_mul_cancel₀ _ hq1, ← h1q]
  calc
    (-1 : ℚ) *
          ((∑ j ∈ Finset.range n, (-(q : ℚ)) ^ j) +
            (-(q : ℚ)) ^ n * ∑ j ∈ Finset.range (n - i), (-(q : ℚ)) ^ j) *
          (1 - (-(q : ℚ)))
        = -((∑ j ∈ Finset.range n, (-(q : ℚ)) ^ j) * (1 - (-(q : ℚ))) +
            (-(q : ℚ)) ^ n * ((∑ j ∈ Finset.range (n - i), (-(q : ℚ)) ^ j) *
              (1 - (-(q : ℚ))))) := by ring
    _ = -((1 - (-(q : ℚ)) ^ n) + (-(q : ℚ)) ^ n * (1 - (-(q : ℚ)) ^ (n - i))) := by
          rw [hgeom n, hgeom (n - i)]
    _ = (-(q : ℚ)) ^ n * (-(q : ℚ)) ^ (n - i) - 1 := by ring
    _ = (-(q : ℚ)) ^ (2 * n - i) - 1 := by
          rw [← pow_add]; congr 2; omega

private lemma hermitianPSum_recurrence {q n k i : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k < n)
    (hin : i ≤ n) :
    hermitianP1 (q : ℚ) n i * hermitianPSum q n k i =
      hermitianC (q : ℚ) (k + 1) * hermitianPSum q n (k + 1) i +
        hermitianA (q : ℚ) n k * hermitianPSum q n k i +
        hermitianB (q : ℚ) n (k - 1) * hermitianPSum q n (k - 1) i := by
  set x : ℚ := -(q : ℚ)
  have h1x : 1 - x ≠ 0 := by change (1 : ℚ) - (-(q : ℚ)) ≠ 0; linarith
  apply mul_left_cancel₀ h1x
  have hP1 : (1 - x) * hermitianP1 (q : ℚ) n i = x ^ (2 * n - i) - 1 := by
    change (1 - (-(q : ℚ))) * hermitianP1 (q : ℚ) n i = _
    have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
    rw [hermitianP1_def]
    have h1q : (1 : ℚ) - (-(q : ℚ)) = (q : ℚ) + 1 := by ring
    rw [h1q, mul_div_cancel₀ _ hq1]
  have hx_eq : 1 - x = 1 - (-(q : ℚ)) := rfl
  rw [← mul_assoc, hP1, mul_add, mul_add, ← mul_assoc (1 - x) (hermitianC _ _),
    ← mul_assoc (1 - x) (hermitianA _ _ _), ← mul_assoc (1 - x) (hermitianB _ _ _), hx_eq,
    hermitianC_mul_one_sub, hermitianA_mul_one_sub, hermitianB_mul_one_sub]
  simp only [hermitianPSum, Finset.mul_sum]
  have hL : ∑ r ∈ Finset.range (n + 1),
      (x ^ (2 * n - i) - 1) * (cCoeff x n k r * qBinom x (n - i) r) =
      ∑ r ∈ Finset.range (n + 1),
        ((if 0 < r then x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) +
          (x ^ (n + r) - 1) * cCoeff x n k r) * qBinom x (n - i) r := by
    have hsplit1 : ∀ r ∈ Finset.range (n + 1),
        (x ^ (2 * n - i) - 1) * (cCoeff x n k r * qBinom x (n - i) r) =
          x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) +
            (x ^ (n + r) - 1) * cCoeff x n k r * qBinom x (n - i) r := by
      intro r _
      have hm := mul_qBinom_sub_left_step x (r := r) hin
      calc
        (x ^ (2 * n - i) - 1) * (cCoeff x n k r * qBinom x (n - i) r)
            = cCoeff x n k r * ((x ^ (2 * n - i) - 1) * qBinom x (n - i) r) := by ring
        _ = cCoeff x n k r * (x ^ (n + r) * (x ^ (r + 1) - 1) * qBinom x (n - i) (r + 1) +
              (x ^ (n + r) - 1) * qBinom x (n - i) r) := by rw [hm]
        _ = x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) +
              (x ^ (n + r) - 1) * cCoeff x n k r * qBinom x (n - i) r := by ring
    rw [Finset.sum_congr rfl hsplit1, Finset.sum_add_distrib]
    have hshift : ∑ r ∈ Finset.range (n + 1),
        x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) =
        ∑ r ∈ Finset.range (n + 1),
          (if 0 < r then x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) *
            qBinom x (n - i) r := by
      have htop : x ^ (n + n) * (x ^ (n + 1) - 1) * cCoeff x n k n * qBinom x (n - i) (n + 1) =
          0 := by
        rw [qBinom_eq_zero_of_lt x (by omega), mul_zero]
      have hs1 : ∑ r ∈ Finset.range (n + 1),
          x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) =
          ∑ r ∈ Finset.range n,
            x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) := by
        rw [Finset.sum_range_succ, htop, add_zero]
      have hs2 : ∑ r ∈ Finset.range (n + 1),
          (if 0 < r then x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) *
            qBinom x (n - i) r =
          ∑ r ∈ Finset.range n,
            x ^ (n + r) * (x ^ (r + 1) - 1) * cCoeff x n k r * qBinom x (n - i) (r + 1) := by
        rw [Finset.sum_range_succ' _ n]
        simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.zero_lt_succ,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsub : n + (r + 1) - 1 = n + r := by omega
        rw [hsub]
      rw [hs1, hs2]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpt := cCoeff_recurrence_pointwise hq hk1 hkn (r := r)
  calc
    ((if 0 < r then x ^ (n + r - 1) * (x ^ r - 1) * cCoeff x n k (r - 1) else 0) +
        (x ^ (n + r) - 1) * cCoeff x n k r) * qBinom x (n - i) r
        = ((-((x ^ k * (x ^ (k + 1) - 1)))) * cCoeff x n (k + 1) r +
            (x ^ (2 * k) - 1 + x ^ (k - 1) * (x ^ k - 1)) * cCoeff x n k r +
            (x ^ (2 * n) - x ^ (2 * (k - 1))) * cCoeff x n (k - 1) r) *
            qBinom x (n - i) r := by rw [hpt]
    _ = -((-(q : ℚ)) ^ k * ((-(q : ℚ)) ^ (k + 1) - 1)) *
          (cCoeff (-(q : ℚ)) n (k + 1) r * qBinom (-(q : ℚ)) (n - i) r) +
          ((-(q : ℚ)) ^ (2 * k) - 1 + (-(q : ℚ)) ^ (k - 1) * ((-(q : ℚ)) ^ k - 1)) *
          (cCoeff (-(q : ℚ)) n k r * qBinom (-(q : ℚ)) (n - i) r) +
          ((-(q : ℚ)) ^ (2 * n) - (-(q : ℚ)) ^ (2 * (k - 1))) *
          (cCoeff (-(q : ℚ)) n (k - 1) r * qBinom (-(q : ℚ)) (n - i) r) := by
        ring

/-- **Explicit closed-form evaluation of `AssociationScheme.hermitianP`**: for $q \ge 2$ and
$k, i \le n$,
$$P_k(q, n, i) = (-1)^k \sum_{r=0}^k (-q)^{\binom{k-r}{2} + nr}
  \begin{bmatrix} n - r \\ k - r \end{bmatrix}_{-q}
  \begin{bmatrix} n - i \\ r \end{bmatrix}_{-q}.$$ -/
theorem hermitianP_eq_sum_qBinom {q n k i : ℕ} (hq : 2 ≤ q) (hk : k ≤ n) (hi : i ≤ n) :
    hermitianP (q : ℚ) n k i =
      (-1 : ℚ) ^ k * ∑ r ∈ Finset.range (k + 1),
        (-(q : ℚ)) ^ ((k - r).choose 2 + n * r) * qBinom (-(q : ℚ)) (n - r) (k - r) *
          qBinom (-(q : ℚ)) (n - i) r := by
  rw [← hermitianPSum_eq_range q n k i hk]
  induction k using Nat.twoStepInduction with
  | zero => rw [hermitianP_zero, hermitianPSum_zero]
  | one =>
    rw [hermitianP_one]
    exact (hermitianPSum_one hq hk hi).symm
  | more k ih0 ih1 =>
    have hrec1 := hermitianP1_mul_hermitianP (q := q) (n := n) (k := k + 1) (j := i) hq (by omega)
    have hrec2 := hermitianPSum_recurrence (q := q) (n := n) (k := k + 1) (i := i) hq
      (by omega) (by omega) hi
    simp only [Nat.add_sub_cancel] at hrec1 hrec2
    rw [ih1 (by omega), ih0 (by omega)] at hrec1
    have hc_ne : hermitianC (q : ℚ) (k + 2) ≠ 0 := ne_of_gt (hermitianC_pos hq (by omega))
    have hsum : hermitianC (q : ℚ) (k + 2) * hermitianP (q : ℚ) n (k + 2) i =
        hermitianC (q : ℚ) (k + 2) * hermitianPSum q n (k + 2) i := by
      have heq := hrec1.symm.trans hrec2
      change hermitianC (q : ℚ) (k + 2) * hermitianP (q : ℚ) n (k + 2) i +
          hermitianA (q : ℚ) n (k + 1) * hermitianPSum q n (k + 1) i +
          hermitianB (q : ℚ) n k * hermitianPSum q n k i =
        hermitianC (q : ℚ) (k + 2) * hermitianPSum q n (k + 2) i +
          hermitianA (q : ℚ) n (k + 1) * hermitianPSum q n (k + 1) i +
          hermitianB (q : ℚ) n k * hermitianPSum q n k i at heq
      linarith
    exact mul_left_cancel₀ hc_ne hsum

/-- **Inversion identity for `AssociationScheme.hermitianP`**: for $q \ge 2$ and $r, i \le n$,
$$\sum_{k=0}^r \begin{bmatrix} n - k \\ r - k \end{bmatrix}_{-q} P_k(q, n, i)
  = (-1)^{(n-1)r} q^{nr} \begin{bmatrix} n - i \\ r \end{bmatrix}_{-q}.$$ -/
theorem sum_qBinom_mul_hermitianP {q n r i : ℕ} (hq : 2 ≤ q) (hrn : r ≤ n) (hin : i ≤ n) :
    ∑ k ∈ Finset.range (r + 1), qBinom (-(q : ℚ)) (n - k) (r - k) * hermitianP (q : ℚ) n k i =
      (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) * qBinom (-(q : ℚ)) (n - i) r := by
  let x : ℚ := -(q : ℚ)
  have hstep1 : ∀ k ∈ Finset.range (r + 1),
      qBinom x (n - k) (r - k) * hermitianP (q : ℚ) n k i =
        ∑ j ∈ Finset.range (r + 1),
          (if j ≤ k then
            (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
              (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
          else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hermitianP_eq_sum_qBinom hq (by omega) hin, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (r + 1),
        (if j ≤ k then
          (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
            (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
        else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
            (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j := by
      have hzero : ∀ j ∈ Finset.range (r + 1), j ∉ Finset.range (k + 1) →
          (if j ≤ k then
            (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
              (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
          else 0) = 0 := by
        intro j _ hj
        rw [Finset.mem_range] at hj
        simp only [show ¬(j ≤ k) by omega, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.range_mono (by omega)) hzero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [Nat.lt_succ_iff.mp hj, ↓reduceIte]
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (r + 1),
      ∑ k ∈ Finset.range (r + 1),
        (if j ≤ k then
          (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
            (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
        else 0) =
        if j = r then (-1 : ℚ) ^ r * x ^ (n * r) * qBinom x (n - i) r else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hreindex : ∑ k ∈ Finset.range (r + 1),
        (if j ≤ k then
          (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
            (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
        else 0) =
        ((-1 : ℚ) ^ j * x ^ (n * j) * qBinom x (n - j) (r - j) * qBinom x (n - i) j) *
          ∑ t ∈ Finset.range (r - j + 1), (-1 : ℚ) ^ t * x ^ (t.choose 2) * qBinom x (r - j) t := by
      have hsub : ∑ k ∈ Finset.range (r + 1),
          (if j ≤ k then
            (-1 : ℚ) ^ k * x ^ ((k - j).choose 2 + n * j) *
              (qBinom x (n - k) (r - k) * qBinom x (n - j) (k - j)) * qBinom x (n - i) j
          else 0) =
          ∑ t ∈ Finset.range (r - j + 1),
            (-1 : ℚ) ^ (j + t) * x ^ (t.choose 2 + n * j) *
              (qBinom x (n - j) (r - j) * qBinom x (r - j) t) * qBinom x (n - i) j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
          omega
        · intro t ht
          rw [Finset.mem_range] at ht
          refine ⟨j + t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have hkj : j + (k - j) = k := Nat.add_sub_cancel' hk.2
          have hqb := qBinom_mul_qBinom_eq_neg hq (n - j) (r - j) (k - j) (by omega) (by omega)
          have hsub1 : (n - j) - (k - j) = n - k := by omega
          have hsub2 : (r - j) - (k - j) = r - k := by omega
          rw [hsub1, hsub2] at hqb
          rw [hkj, ← hqb]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_add, pow_add]
      ring
    rw [hreindex, sum_neg_one_pow_choose_two_mul_qBinom]
    have hiff : r - j = 0 ↔ j = r := ⟨fun h ↦ by omega, fun h ↦ by subst h; simp⟩
    simp only [hiff]
    split_ifs with h
    · subst h
      simp [qBinom_zero_right]
    · simp
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  have hsign :
      (-1 : ℚ) ^ r * (-(q : ℚ)) ^ (n * r) = (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) := by
    have hxq : -(q : ℚ) = (-1 : ℚ) * (q : ℚ) := by ring
    rw [hxq, mul_pow, ← mul_assoc, ← pow_add]
    congr 1
    cases n with
    | zero =>
      obtain rfl : r = 0 := Nat.le_zero.mp hrn
      simp
    | succ n' =>
      have hexp : r + (n' + 1) * r = n' * r + 2 * r := by ring
      rw [Nat.add_sub_cancel, hexp, pow_add, Even.neg_one_pow (even_two_mul r), mul_one]
  dsimp only [x]
  rw [hsign]

end QBinomIdentities

/-! ### Part 3: Additive MacWilliams Identity and Schmidt's Singleton Bound -/

section MacWilliamsAndSchmidt

open Matrix

/-- **Additive MacWilliams identity in $H_n(E, \sigma)$**: for any additive subgroup
$U \le H_n(E, \sigma)$ and any $k \le n$,
$$|U| \cdot \#\{Y \in U^\perp \mid \mathrm{rank}(Y) = k\}
  = \sum_{X \in U} P_k(q, n, \mathrm{rank}(X)),$$
where $U^\perp =
\{Y \in H_n(E, \sigma) \mid \forall X \in U,\; \mathrm{hermitianTraceBichar}(X, Y) = 1\}$. -/
theorem card_hermitianDual_rank_eq {E : Type*} [Field E] [Finite E] {n k : ℕ}
    (hk : k ≤ n) {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ (Fin n))) :
    (Nat.card U : ℂ) *
      (Nat.card {Y : Matrix.hermitianAddSubgroup σ (Fin n) //
        Y.1.rank = k ∧ ∀ X ∈ U, hermitianTraceBichar X Y = 1} : ℂ) =
      ∑ᶠ X : U, (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k X.1.1.rank : ℂ) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin n)) := Fintype.ofFinite _
  let _ : Fintype U := Fintype.ofFinite U
  have hchar : ∀ Y : Matrix.hermitianAddSubgroup σ (Fin n),
      (∑ X : U, hermitianTraceBichar X.1 Y) =
        if ∀ X ∈ U, hermitianTraceBichar X Y = 1 then (Nat.card U : ℂ) else 0 := by
    intro Y
    let ψ : AddChar U ℂ :=
      { toFun := fun X ↦ hermitianTraceBichar X.1 Y
        map_zero_eq_one' := hermitianTraceBichar_zero_left Y
        map_add_eq_mul' := fun X₁ X₂ ↦ hermitianTraceBichar_add_left X₁.1 X₂.1 Y }
    have hsum : (∑ X : U, hermitianTraceBichar X.1 Y) = ∑ X : (⊤ : AddSubgroup U), ψ X :=
      (Fintype.sum_equiv (AddSubgroup.topEquiv.toEquiv) _ _ fun _ ↦ rfl).symm
    rw [hsum, AddChar.sum_addSubgroup_eq_ite (⊤ : AddSubgroup U) ψ]
    have hcard : Fintype.card (⊤ : AddSubgroup U) = Nat.card U := by
      rw [Fintype.card_congr (AddSubgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card]
    rw [hcard]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      intro X hX; exact h1 ⟨X, hX⟩ (AddSubgroup.mem_top _)
    · exfalso; apply h1
      intro X _; exact h2 X.1 X.2
    · rfl
  have hdual_card :
      Nat.card {Y : Matrix.hermitianAddSubgroup σ (Fin n) //
          Y.1.rank = k ∧ ∀ X ∈ U, hermitianTraceBichar X Y = 1} =
        (Finset.univ.filter fun Y : Matrix.hermitianAddSubgroup σ (Fin n) ↦
          Y.1.rank = k ∧ ∀ X ∈ U, hermitianTraceBichar X Y = 1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Nat.card U : ℂ) *
        (Nat.card {Y : Matrix.hermitianAddSubgroup σ (Fin n) //
          Y.1.rank = k ∧ ∀ X ∈ U, hermitianTraceBichar X Y = 1} : ℂ)
        = (Nat.card U : ℂ) *
            ((Finset.univ.filter fun Y : Matrix.hermitianAddSubgroup σ (Fin n) ↦
              Y.1.rank = k ∧ ∀ X ∈ U, hermitianTraceBichar X Y = 1).card : ℂ) := by
          rw [hdual_card]
    _ = ∑ Y ∈ Finset.univ.filter (fun Y : Matrix.hermitianAddSubgroup σ (Fin n) ↦ Y.1.rank = k),
          if ∀ X ∈ U, hermitianTraceBichar X Y = 1 then (Nat.card U : ℂ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm, Finset.filter_filter]
    _ = ∑ Y ∈ Finset.univ.filter (fun Y : Matrix.hermitianAddSubgroup σ (Fin n) ↦ Y.1.rank = k),
          ∑ X : U, hermitianTraceBichar X.1 Y := by
        refine Finset.sum_congr rfl fun Y _ ↦ (hchar Y).symm
    _ = ∑ X : U,
          ∑ Y ∈ Finset.univ.filter (fun Y : Matrix.hermitianAddSubgroup σ (Fin n) ↦ Y.1.rank = k),
            hermitianTraceBichar X.1 Y := Finset.sum_comm
    _ = ∑ X : U, hermitianRankCharSum k X.1 := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [hermitianRankCharSum_eq_sum]
        refine Finset.sum_congr rfl fun Y _ ↦ hermitianTraceBichar_symm X.1 Y
    _ = ∑ X : U, (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k X.1.1.rank : ℂ) := by
        refine Finset.sum_congr rfl fun X _ ↦ hermitianRankCharSum_eq_hermitianP hk hσ X.1
    _ = ∑ᶠ X : U, (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k X.1.1.rank : ℂ) :=
        (finsum_eq_sum_of_fintype _).symm

end MacWilliamsAndSchmidt

end AssociationScheme

namespace RankMetric

section SchmidtBound

private theorem prime_dvd_card_eq_ringChar_of_addSubgroup {E : Type*} [Field E] [Finite E]
    {n : ℕ} (C : AddSubgroup (Matrix (Fin n) (Fin n) E)) {s : ℕ} (hs : s.Prime)
    (hsC : s ∣ Nat.card C) : s = ringChar E := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have _ : Fact s.Prime := ⟨hs⟩
  rw [Nat.card_eq_fintype_card] at hsC
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card s hsC
  have hp : (ringChar E).Prime := CharP.char_is_prime E (ringChar E)
  have hpx : (ringChar E) • x = 0 := by
    ext i j
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, Matrix.smul_apply, Matrix.zero_apply,
      nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hdvd : s ∣ ringChar E := by
    rw [← hx]
    exact addOrderOf_dvd_of_nsmul_eq_zero hpx
  exact (Nat.prime_dvd_prime_iff_eq hs hp).mp hdvd

/-- **Schmidt's (2018) Theorem 1**: Every additive Hermitian $d$-code
$C \subseteq \mathcal{H}_n(E / \mathrm{Fix}(\sigma))$ with $1 \le d \le n$ satisfies
$$|C| \le q^{n(n - d + 1)},$$
where $q = |\mathrm{Fix}(\sigma)|$. -/
theorem card_le_pow_of_isAdditiveHermitianCode {E : Type*} [Field E] [Finite E]
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {C : AddSubgroup (Matrix (Fin n) (Fin n) E)} (hC : IsAdditiveHermitianCode σ n d C) :
    Nat.card C ≤ Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let q : ℕ := Matrix.fixedFieldCard σ
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let U : AddSubgroup H := C.comap H.subtype
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype U := Fintype.ofFinite U
  have hcard_eq : Nat.card C = Nat.card U := by
    refine (Nat.card_congr ?_).symm
    refine Equiv.ofBijective
      (fun x : U ↦ (⟨x.1.1, x.2⟩ : C)) ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun z : C ↦ z.1) h))
    · exact ⟨⟨⟨y.1, (Matrix.mem_hermitianAddSubgroup_iff σ (Fin n)).mpr (hC.1 y.1 y.2)⟩, y.2⟩, rfl⟩
  let r : ℕ := n - d + 1
  have hrn : r ≤ n := by omega
  let bCount : ℕ → ℕ := fun k ↦
    Nat.card {Y : H // Y.1.rank = k ∧ ∀ X ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1}
  have hmac : ∀ k ≤ n,
      ((Nat.card U : ℤ) * (bCount k : ℤ) : ℚ) =
        ∑ X : U, AssociationScheme.hermitianP (q : ℚ) n k X.1.1.rank := by
    intro k hk
    have hCeq := AssociationScheme.card_hermitianDual_rank_eq hk hσ U
    rw [finsum_eq_sum_of_fintype] at hCeq
    have hcast : (((Nat.card U : ℤ) * (bCount k : ℤ) : ℚ) : ℂ) =
        ((∑ X : U, AssociationScheme.hermitianP (q : ℚ) n k X.1.1.rank : ℚ) : ℂ) := by
      push_cast
      exact hCeq
    exact_mod_cast hcast
  let M : ℤ := qBinom (-(q : ℤ)) n r
  have hM_eq : (M : ℚ) = qBinom (-(q : ℚ)) n r := by
    simpa [M] using (RingHom.map_qBinom (Int.castRingHom ℚ) (-(q : ℤ)) n r)
  have hsum_Z :
      (Nat.card U : ℤ) *
          (∑ k ∈ Finset.range (r + 1), qBinom (-(q : ℤ)) (n - k) (r - k) * (bCount k : ℤ)) =
        (-1 : ℤ) ^ ((n - 1) * r) * (q : ℤ) ^ (n * r) * M := by
    have hsum_Q :
        (((Nat.card U : ℤ) *
            ∑ k ∈ Finset.range (r + 1),
              qBinom (-(q : ℤ)) (n - k) (r - k) * (bCount k : ℤ) : ℤ) : ℚ) =
          (((-1 : ℤ) ^ ((n - 1) * r) * (q : ℤ) ^ (n * r) * M : ℤ) : ℚ) := by
      have hqb_cast : ∀ k : ℕ, ((qBinom (-(q : ℤ)) (n - k) (r - k) : ℤ) : ℚ) =
          qBinom (-(q : ℚ)) (n - k) (r - k) := fun k ↦ by
        simpa using RingHom.map_qBinom (Int.castRingHom ℚ) (-(q : ℤ)) (n - k) (r - k)
      push_cast
      simp_rw [hqb_cast]
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.range (r + 1),
            (Nat.card U : ℚ) * (qBinom (-(q : ℚ)) (n - k) (r - k) * (bCount k : ℚ))
            = ∑ k ∈ Finset.range (r + 1),
                qBinom (-(q : ℚ)) (n - k) (r - k) *
                  ((Nat.card U : ℚ) * (bCount k : ℚ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k ∈ Finset.range (r + 1),
              qBinom (-(q : ℚ)) (n - k) (r - k) *
                ∑ X : U, AssociationScheme.hermitianP (q : ℚ) n k X.1.1.rank := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              have hmk := hmac k (by omega)
              push_cast at hmk
              rw [hmk]
        _ = ∑ X : U,
              ∑ k ∈ Finset.range (r + 1),
                qBinom (-(q : ℚ)) (n - k) (r - k) *
                  AssociationScheme.hermitianP (q : ℚ) n k X.1.1.rank := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ X : U,
              (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) *
                qBinom (-(q : ℚ)) (n - X.1.1.rank) r := by
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              exact AssociationScheme.sum_qBinom_mul_hermitianP hq hrn
                ((Matrix.rank_le_card_height X.1.1).trans_eq (Fintype.card_fin n))
        _ = (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) * qBinom (-(q : ℚ)) n r := by
              have h0_mem : (0 : U) ∈ (Finset.univ : Finset U) := Finset.mem_univ 0
              rw [← Finset.add_sum_erase _ _ h0_mem]
              have hrest : ∑ X ∈ (Finset.univ : Finset U).erase 0,
                  (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) *
                    qBinom (-(q : ℚ)) (n - X.1.1.rank) r = 0 := by
                refine Finset.sum_eq_zero fun X hX ↦ ?_
                have hXne : X ≠ 0 := (Finset.mem_erase.mp hX).1
                have hXneM : X.1.1 ≠ 0 := fun h0 ↦ hXne (Subtype.ext (Subtype.ext h0))
                have hdrk : d ≤ X.1.1.rank :=
                  (isAdditiveHermitianCode_iff_forall_ne_zero.mp hC).2 X.1.1 X.2 hXneM
                have hlt : n - X.1.1.rank < r := by omega
                rw [qBinom_eq_zero_of_lt _ hlt, mul_zero]
              simp [hrest]
        _ = (-1 : ℚ) ^ ((n - 1) * r) * (q : ℚ) ^ (n * r) * (M : ℚ) := by rw [← hM_eq]
    exact_mod_cast hsum_Q
  have hdvd_Z : (Nat.card U : ℤ) ∣ (q : ℤ) ^ (n * r) * M := by
    refine ⟨(-1 : ℤ) ^ ((n - 1) * r) *
        ∑ k ∈ Finset.range (r + 1), qBinom (-(q : ℤ)) (n - k) (r - k) * (bCount k : ℤ), ?_⟩
    have hz := hsum_Z
    have hpow2 : ((-1 : ℤ) ^ ((n - 1) * r)) * ((-1 : ℤ) ^ ((n - 1) * r)) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    calc
      (q : ℤ) ^ (n * r) * M
          = (((-1 : ℤ) ^ ((n - 1) * r)) * ((-1 : ℤ) ^ ((n - 1) * r))) *
              ((q : ℤ) ^ (n * r) * M) := by rw [hpow2, one_mul]
      _ = (-1 : ℤ) ^ ((n - 1) * r) *
            ((-1 : ℤ) ^ ((n - 1) * r) * (q : ℤ) ^ (n * r) * M) := by ring
      _ = (Nat.card U : ℤ) * ((-1 : ℤ) ^ ((n - 1) * r) *
            ∑ k ∈ Finset.range (r + 1), qBinom (-(q : ℤ)) (n - k) (r - k) * (bCount k : ℤ)) := by
          rw [← hz]; ring
  have hdvd_nat : Nat.card C ∣ q ^ (n * r) * M.natAbs := by
    rw [hcard_eq]
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_Z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  let p : ℕ := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have hpq : p ∣ q := by
    have hFcard : ∃ k : ℕ, 0 < k ∧ q = p ^ k := by
      let F := σ.eqLocusField (RingHom.id E)
      obtain ⟨p', _, k, hp'_prime, hcard⟩ := FiniteField.card' (K := F)
      have hp'E : (p' : E) = 0 := by
        have h0 := congrArg F.subtype (CharP.cast_eq_zero F p')
        rwa [map_natCast, map_zero] at h0
      have hdvd : p ∣ p' := (CharP.cast_eq_zero_iff E p p').mp hp'E
      have hp_eq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp'_prime).mp hdvd
      subst hp_eq
      have hqf : q = Fintype.card F := Nat.card_eq_fintype_card
      exact ⟨k, k.pos, hqf.trans hcard⟩
    rcases hFcard with ⟨k, hk, hqk⟩
    rw [hqk]
    exact dvd_pow_self p hk.ne'
  have hnot_dvd_M : ¬ p ∣ M.natAbs := by
    intro hdiv
    exact AssociationScheme.not_dvd_qBinom_neg_of_prime_dvd hp hpq hrn (Int.natCast_dvd.mpr hdiv)
  have hcop : Nat.Coprime (Nat.card C) M.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hgcd_pos : 0 < Nat.gcd (Nat.card C) M.natAbs :=
      Nat.gcd_pos_of_pos_left _ Nat.card_pos
    obtain ⟨s, hs, hsg⟩ := Nat.exists_prime_and_dvd hne
    have hsC : s ∣ Nat.card C := hsg.trans (Nat.gcd_dvd_left _ _)
    have hsM : s ∣ M.natAbs := hsg.trans (Nat.gcd_dvd_right _ _)
    have hsp : s = p := prime_dvd_card_eq_ringChar_of_addSubgroup C hs hsC
    subst hsp
    exact hnot_dvd_M hsM
  have hdvd_pow : Nat.card C ∣ q ^ (n * r) := hcop.dvd_of_dvd_mul_right hdvd_nat
  exact Nat.le_of_dvd (pow_pos (by omega) _) hdvd_pow

/-- Non-degenerate witness: over $\mathbb{F}_4 / \mathbb{F}_2$, the $2$-dimensional
$\mathbb{F}_2$-subspace of $\mathcal{H}_2(\mathbb{F}_4 / \mathbb{F}_2)$ spanned by $I_2$ and
$\begin{pmatrix} 1 & \omega \\ \omega^2 & 0 \end{pmatrix}$ ($\omega^2 + \omega + 1 = 0$) is a
maximum additive Hermitian $2$-code of cardinality $4 = 2^{2(2 - 2 + 1)}$. -/
theorem exists_isMaxAdditiveHermitianCode_two_two :
    ∃ (σ : GaloisField 2 2 →+* GaloisField 2 2)
      (C : AddSubgroup (Matrix (Fin 2) (Fin 2) (GaloisField 2 2))),
      FiniteField.IsQuadraticInvolution σ ∧ IsMaxAdditiveHermitianCode σ 2 2 C := by
  classical
  let E := GaloisField 2 2
  let _ : Fintype E := Fintype.ofFinite E
  let σ : E →+* E := iterateFrobenius E 2 1
  have hσ : FiniteField.IsQuadraticInvolution σ := inferInstance
  have hcardE : Fintype.card E = 4 := by
    have hgal := GaloisField.card 2 2 (by norm_num)
    rw [← Nat.card_eq_fintype_card]
    simpa [Nat.card_eq_fintype_card] using hgal
  have hq : Matrix.fixedFieldCard σ = 2 := by
    have hsq := hσ.natCard_eq_natCard_eqLocusField_sq
    rw [Nat.card_eq_fintype_card, hcardE] at hsq
    change 4 = Matrix.fixedFieldCard σ ^ 2 at hsq
    nlinarith [FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)]
  have hσ_sq : ∀ x : E, σ x = x ^ 2 := by
    intro x
    rw [hσ.apply_eq_pow_natCard_eqLocusField]
    change x ^ Matrix.fixedFieldCard σ = x ^ 2
    rw [hq]
  have hnot_fix : ∃ ω : E, ω ^ 2 ≠ ω := by
    obtain ⟨ω, hω⟩ := RingHom.exists_notMem_eqLocusField hσ.ne_id
    refine ⟨ω, fun h ↦ hω (RingHom.mem_eqLocusField.mpr ?_)⟩
    rw [RingHom.id_apply, hσ_sq, h]
  rcases hnot_fix with ⟨ω, hω⟩
  have hω_cubic : ω ^ 3 = 1 := by
    have hnz : ω ≠ 0 := by intro h0; apply hω; simp [h0]
    have h4 : ω ^ (Fintype.card E - 1) = 1 := FiniteField.pow_card_sub_one_eq_one ω hnz
    rwa [hcardE] at h4
  have hω_sq_add : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    rw [hω_cubic, sub_self] at hfac
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso; apply hω; rw [sub_eq_zero.mp h1, one_pow]
    · exact h2
  let A₁ : Matrix (Fin 2) (Fin 2) E :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0
  let A₂ : Matrix (Fin 2) (Fin 2) E :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else ω) else (if j = 0 then ω ^ 2 else 0)
  let C : AddSubgroup (Matrix (Fin 2) (Fin 2) E) := AddSubgroup.closure {A₁, A₂}
  have hA₁H : A₁.IsSigmaHermitian σ := Matrix.IsSigmaHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₁, hσ_sq]
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω_cubic, one_mul]
  have hA₂H : A₂.IsSigmaHermitian σ := Matrix.IsSigmaHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₂, hσ_sq, hω4]
  have _ : CharP E 2 := inferInstance
  have htwo_mul : ∀ M : Matrix (Fin 2) (Fin 2) E, M + M = 0 := fun M ↦ by
    ext i j; simpa [two_smul] using CharTwo.add_self_eq_zero (M i j)
  have hmem : (C : Set (Matrix (Fin 2) (Fin 2) E)) = {0, A₁, A₂, A₁ + A₂} := by
    have hxy : ∀ u v : Matrix (Fin 2) (Fin 2) E, u + (u + v) = v := fun u v ↦ by
      rw [← add_assoc, htwo_mul, zero_add]
    let S : AddSubgroup (Matrix (Fin 2) (Fin 2) E) :=
      { carrier := {0, A₁, A₂, A₁ + A₂}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            try simp only [zero_add, add_zero, htwo_mul, true_or, or_true]
          · right; right; left; exact hxy A₁ A₂
          · right; right; right; exact add_comm A₂ A₁
          · right; left; rw [add_comm A₁ A₂]; exact hxy A₂ A₁
          · right; right; left; rw [add_comm (A₁ + A₂) A₁]; exact hxy A₁ A₂
          · right; left; rw [add_assoc, htwo_mul, add_zero]
        neg_mem' := fun {x} hx ↦ by
          simpa [neg_eq_iff_add_eq_zero.mpr (htwo_mul x)] using hx }
    refine le_antisymm ?_ ?_
    · have hle : C ≤ S := (AddSubgroup.closure_le S).mpr fun M hM ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
        rcases hM with rfl | rfl <;> simp [S]
      exact SetLike.coe_subset_coe.mpr hle
    · intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl | rfl | rfl
      · exact C.zero_mem
      · exact AddSubgroup.subset_closure (by simp)
      · exact AddSubgroup.subset_closure (by simp)
      · exact C.add_mem (AddSubgroup.subset_closure (by simp))
          (AddSubgroup.subset_closure (by simp))
  have hne01 : A₁ ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; simp [A₁] at this
  have hne02 : A₂ ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; simp [A₂] at this
  have hne03 : A₁ + A₂ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 1; simp [A₁, A₂] at this
  have hne12 : A₁ ≠ A₂ := fun h ↦ by have := congrFun (congrFun h 1) 1; simp [A₁, A₂] at this
  have hne13 : A₁ ≠ A₁ + A₂ := fun h ↦ by
    have h01 : (0 : E) = ω := by simpa [A₁, A₂] using congrFun (congrFun h 0) 1
    exact hω (by rw [← h01]; norm_num)
  have hne23 : A₂ ≠ A₁ + A₂ := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [A₁, A₂] at this
  have hrank2 : ∀ {M : Matrix (Fin 2) (Fin 2) E}, M.det ≠ 0 → 2 ≤ M.rank := by
    intro M hdet
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    have hone : (1 : Matrix (Fin 2) (Fin 2) E).rank = (1 * M).rank :=
      (Matrix.rank_mul_eq_left_of_isUnit_det M 1 hunit).symm
    rw [one_mul, Matrix.rank_one, Fintype.card_fin] at hone
    exact hone.le
  refine ⟨σ, C, hσ, ?_, ?_⟩
  · rw [isAdditiveHermitianCode_iff_forall_ne_zero]
    refine ⟨fun M hMC ↦ ?_, fun M hMC hMne ↦ ?_⟩
    · have hM' : M ∈ ({0, A₁, A₂, A₁ + A₂} : Set (Matrix (Fin 2) (Fin 2) E)) := hmem ▸ hMC
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM'
      rcases hM' with rfl | rfl | rfl | rfl
      · exact Matrix.isSigmaHermitian_zero σ
      · exact hA₁H
      · exact hA₂H
      · exact hA₁H.add hA₂H
    · have hM' : M ∈ ({0, A₁, A₂, A₁ + A₂} : Set (Matrix (Fin 2) (Fin 2) E)) := hmem ▸ hMC
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM'
      rcases hM' with rfl | rfl | rfl | rfl
      · exact absurd rfl hMne
      · have hd1 : A₁.det = 1 := by simp [Matrix.det_fin_two, A₁]
        exact hrank2 (hd1 ▸ one_ne_zero)
      · have hd2 : A₂.det = -ω ^ 3 := by simp [Matrix.det_fin_two, A₂]; ring
        rw [hω_cubic] at hd2
        exact hrank2 (by rw [hd2]; exact neg_ne_zero.mpr one_ne_zero)
      · have hd3 : (A₁ + A₂).det = -ω ^ 3 := by
          simp [Matrix.det_fin_two, A₁, A₂, CharTwo.add_self_eq_zero]
          ring
        rw [hω_cubic] at hd3
        exact hrank2 (by rw [hd3]; exact neg_ne_zero.mpr one_ne_zero)
  · have hCcard : Nat.card C = 4 := by
      have hfin : ({0, A₁, A₂, A₁ + A₂} : Set (Matrix (Fin 2) (Fin 2) E)) =
          (({0, A₁, A₂, A₁ + A₂} : Finset (Matrix (Fin 2) (Fin 2) E)) : Set _) := by simp
      have h4 : ({0, A₁, A₂, A₁ + A₂} : Finset (Matrix (Fin 2) (Fin 2) E)).card = 4 :=
        by rw [Finset.card_insert_of_notMem (by simp [hne01.symm, hne02.symm, hne03.symm]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
      change Nat.card (C : Set (Matrix (Fin 2) (Fin 2) E)) = 4
      rw [Nat.card_coe_set_eq, hmem, hfin, Set.ncard_coe_finset, h4]
    rw [hCcard, hq]
    norm_num

end SchmidtBound

end RankMetric
