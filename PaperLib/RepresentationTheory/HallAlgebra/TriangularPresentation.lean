module

public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schiffmann's Triangular Presentation of the Elliptic Hall Algebra

This module formalizes level-$(1, q^{-1})$ triangular realizations of the Burban–Schiffmann
elliptic Hall algebra in unital associative rings, functorial pushforward along unital ring
homomorphisms and transport along ring isomorphisms, the deformed Heisenberg reduction of the
vertical ray commutators, and the non-degenerate cube-zero nilpotent Weyl–Heisenberg realization
over any characteristic-zero field built on `MvPolynomial.weylMulX` and `MvPolynomial.weylPderiv`.

## Main declarations

- `EllipticHallAlgebra.IsTriangularRealization`, `EllipticHallAlgebra.TriangularRealization`,
  `EllipticHallAlgebra.TriangularRealization.qInvSubOneUnit`,
  `EllipticHallAlgebra.TriangularRealization.map`,
  `EllipticHallAlgebra.TriangularRealization.mapEquiv`: level-$(1, q^{-1})$ triangular
  realizations, canonical unit, functorial pushforward, and ring-isomorphism equivalence.
- `EllipticHallAlgebra.heisenbergNegMode`, `EllipticHallAlgebra.heisenbergNegMode_comm`,
  `EllipticHallAlgebra.lie_heisenbergNegMode`,
  `EllipticHallAlgebra.IsTriangularRealization.of_heisenberg`,
  `EllipticHallAlgebra.TriangularRealization.ofHeisenberg`: deformed Heisenberg negative modes
  $-(q_1 q_2)^m p_m^\dagger$, vertical commutator reductions, and Heisenberg constructors.
- `EllipticHallAlgebra.nilShiftEnd`, `EllipticHallAlgebra.diagLiftEnd`,
  `EllipticHallAlgebra.lie_nilShiftEnd_mul_diagLiftEnd`,
  `EllipticHallAlgebra.one_sub_nilShiftEnd_sq_pow`, `EllipticHallAlgebra.nilWeylUnitQ₁`,
  `EllipticHallAlgebra.nilWeylUnitQ₂`, `EllipticHallAlgebra.nilWeylRealization`: cube-zero shift,
  diagonal lifts, and the non-degenerate nilpotent Weyl–Heisenberg realization over $K$.
-/

@[expose] public section

namespace EllipticHallAlgebra

private lemma ring_lie_neg {A : Type*} [Ring A] (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  simp [Ring.lie_def, sub_eq_neg_add, add_comm]

private lemma ring_lie_skew {A : Type*} [Ring A] (x y : A) : -⁅y, x⁆ = ⁅x, y⁆ := by
  simp [Ring.lie_def]

private lemma ring_smul_lie {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (x y : A) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  simp [Ring.lie_def, smul_sub]

private lemma ring_lie_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (x y : A) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  simp [Ring.lie_def, smul_sub]

/-! ### Level-$(1, q^{-1})$ triangular realizations -/

section TriangularPresentation

/-- Predicate asserting that invertible parameters $q_1, q_2 \in A^\times$, an element $u_q \in A$,
vertical ray generator sequences $P^+, P^- : \mathbb{N} \to A$, horizontal column generator
sequences $H^+, H^- : \mathbb{Z} \to A$, and vertical composite sequences
$A_\bullet, B_\bullet : \mathbb{N} \to A$ satisfy Schiffmann's level-$(1, q^{-1})$ triangular
presentation equations of the elliptic Hall algebra in a unital associative ring $A$. -/
def IsTriangularRealization {A : Type*} [Ring A] (q₁ q₂ : Aˣ) (qInvSubOneInv : A)
    (pPos pNeg : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A) : Prop :=
  qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1 ∧
  ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1 ∧
  (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pPos m, pPos m'⁆ = 0) ∧
  (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pNeg m, pNeg m'⁆ = 0) ∧
  (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pPos m, pNeg m'⁆ =
    if m = m' then (m : A) * (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m
    else 0) ∧
  (∀ k m, 0 < m → ⁅hPos k, pPos m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hPos (k + m)) ∧
  (∀ k m, 0 < m → ⁅hNeg k, pNeg m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hNeg (k - m)) ∧
  (∀ k m, 0 < m → ⁅hPos k, pNeg m⁆ =
    (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m * hPos (k - m)) ∧
  (∀ k m, 0 < m → ⁅hNeg k, pPos m⁆ = (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * hNeg (k + m)) ∧
  (∀ k k' : ℤ, ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * qInvSubOneInv *
    if 0 < k + k' then aSeq (k + k').natAbs
    else if k + k' = 0 then 1 - (((q₁ * q₂) ^ k : Aˣ) : A)
    else -(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs)

/-- Unfolded characterization of `EllipticHallAlgebra.IsTriangularRealization`. -/
@[simp, grind =] theorem isTriangularRealization_iff {A : Type*} [Ring A] (q₁ q₂ : Aˣ)
    (qInvSubOneInv : A) (pPos pNeg : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A) :
    IsTriangularRealization q₁ q₂ qInvSubOneInv pPos pNeg hPos hNeg aSeq bSeq ↔
      qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1 ∧
      ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1 ∧
      (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pPos m, pPos m'⁆ = 0) ∧
      (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pNeg m, pNeg m'⁆ = 0) ∧
      (∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pPos m, pNeg m'⁆ =
        if m = m' then (m : A) * (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m
        else 0) ∧
      (∀ k m, 0 < m →
        ⁅hPos k, pPos m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hPos (k + m)) ∧
      (∀ k m, 0 < m →
        ⁅hNeg k, pNeg m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hNeg (k - m)) ∧
      (∀ k m, 0 < m → ⁅hPos k, pNeg m⁆ =
        (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m * hPos (k - m)) ∧
      (∀ k m, 0 < m →
        ⁅hNeg k, pPos m⁆ = (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * hNeg (k + m)) ∧
      (∀ k k' : ℤ, ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * qInvSubOneInv *
        if 0 < k + k' then aSeq (k + k').natAbs
        else if k + k' = 0 then 1 - (((q₁ * q₂) ^ k : Aˣ) : A)
        else -(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs) := Iff.rfl

/-- In any nontrivial ring $A$, a level-$(1, q^{-1})$ triangular realization necessarily satisfies
$q_1 q_2 \neq 1$. -/
theorem IsTriangularRealization.q₁_mul_q₂_ne_one {A : Type*} [Ring A] [Nontrivial A] {q₁ q₂ : Aˣ}
    {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A} {aSeq bSeq : ℕ → A}
    (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) : q₁ * q₂ ≠ 1 := by
  intro hq; have hmul := h.1; rw [hq] at hmul; simp at hmul

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ when $k + k' > 0$. -/
theorem IsTriangularRealization.hPos_hNeg_comm_of_add_pos {A : Type*} [Ring A] {q₁ q₂ : Aˣ}
    {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A} {aSeq bSeq : ℕ → A}
    (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) {k k' : ℤ}
    (hpos : 0 < k + k') :
    ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * u * aSeq (k + k').natAbs := by
  rw [h.2.2.2.2.2.2.2.2.2 k k']; simp [hpos]

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ when $k + k' = 0$. -/
theorem IsTriangularRealization.hPos_hNeg_comm_of_add_eq_zero {A : Type*} [Ring A] {q₁ q₂ : Aˣ}
    {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A} {aSeq bSeq : ℕ → A}
    (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) {k k' : ℤ}
    (hzero : k + k' = 0) : ⁅hPos k, hNeg k'⁆ =
      (1 - (q₁ : A)) * (1 - (q₂ : A)) * u * (1 - (((q₁ * q₂) ^ k : Aˣ) : A)) := by
  rw [h.2.2.2.2.2.2.2.2.2 k k']; simp [hzero]

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ when $k + k' < 0$. -/
theorem IsTriangularRealization.hPos_hNeg_comm_of_add_neg {A : Type*} [Ring A] {q₁ q₂ : Aˣ}
    {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A} {aSeq bSeq : ℕ → A}
    (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) {k k' : ℤ}
    (hneg : k + k' < 0) : ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * u *
      (-(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs) := by
  rw [h.2.2.2.2.2.2.2.2.2 k k']; simp [show ¬ 0 < k + k' by omega, show k + k' ≠ 0 by omega]

/-- Pushing a level-$(1, q^{-1})$ triangular realization forward along any unital ring homomorphism
$f : A \to B$ preserves all defining relations. -/
theorem IsTriangularRealization.map {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    {q₁ q₂ : Aˣ} {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A} {aSeq bSeq : ℕ → A}
    (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) :
    IsTriangularRealization (Units.map (f : A →* B) q₁) (Units.map (f : A →* B) q₂) (f u)
      (f ∘ pPos) (f ∘ pNeg) (f ∘ hPos) (f ∘ hNeg) (f ∘ aSeq) (f ∘ bSeq) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, ?_, fun m m' hm hm' ↦ ?_, fun m m' hm hm' ↦ ?_, fun m m' hm hm' ↦ ?_,
    fun k m hm ↦ ?_, fun k m hm ↦ ?_, fun k m hm ↦ ?_, fun k m hm ↦ ?_, fun k k' ↦ ?_⟩
  · rw [← map_mul, ← map_inv]; simpa using congrArg f h1
  · rw [← map_mul, ← map_inv]; simpa using congrArg f h2
  · simpa [Ring.lie_def] using congrArg f (h3 m m' hm hm')
  · simpa [Ring.lie_def] using congrArg f (h4 m m' hm hm')
  · simpa [Ring.lie_def, apply_ite f] using congrArg f (h5 m m' hm hm')
  · simpa [Ring.lie_def] using congrArg f (h6 k m hm)
  · simpa [Ring.lie_def] using congrArg f (h7 k m hm)
  · simpa [Ring.lie_def] using congrArg f (h8 k m hm)
  · simpa [Ring.lie_def] using congrArg f (h9 k m hm)
  · rw [← map_mul (Units.map (f : A →* B)), ← map_zpow (Units.map (f : A →* B))]
    simpa [Ring.lie_def, apply_ite f, -map_zpow] using congrArg f (h10 k k')

/-- Along an injective unital ring homomorphism $f : A \to B$, the pushed-forward tuple satisfies
`IsTriangularRealization` if and only if the original tuple does. -/
theorem isTriangularRealization_map_iff {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Injective f) (q₁ q₂ : Aˣ) (u : A) (pPos pNeg : ℕ → A) (hPos hNeg : ℤ → A)
    (aSeq bSeq : ℕ → A) :
    IsTriangularRealization (Units.map (f : A →* B) q₁) (Units.map (f : A →* B) q₂) (f u)
        (f ∘ pPos) (f ∘ pNeg) (f ∘ hPos) (f ∘ hNeg) (f ∘ aSeq) (f ∘ bSeq) ↔
      IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨hf ?_, hf ?_,
    fun m m' hm hm' ↦ hf ?_, fun m m' hm hm' ↦ hf ?_, fun m m' hm hm' ↦ hf ?_,
    fun k m hm ↦ hf ?_, fun k m hm ↦ hf ?_, fun k m hm ↦ hf ?_, fun k m hm ↦ hf ?_,
    fun k k' ↦ hf ?_⟩, fun h ↦ h.map f⟩
  · rw [← map_mul, ← map_inv] at h1; simpa using h1
  · rw [← map_mul, ← map_inv] at h2; simpa using h2
  · simpa [Ring.lie_def] using h3 m m' hm hm'
  · simpa [Ring.lie_def] using h4 m m' hm hm'
  · simpa [Ring.lie_def, apply_ite f] using h5 m m' hm hm'
  · simpa [Ring.lie_def] using h6 k m hm
  · simpa [Ring.lie_def] using h7 k m hm
  · simpa [Ring.lie_def] using h8 k m hm
  · simpa [Ring.lie_def] using h9 k m hm
  · have hc := h10 k k'
    rw [← map_mul (Units.map (f : A →* B)), ← map_zpow (Units.map (f : A →* B))] at hc
    simpa [Ring.lie_def, apply_ite f, -map_zpow] using hc

/-- Over any nontrivial ring $A$, the trivial parameter assignment $q_1 = q_2 = 1$ fails to satisfy
`IsTriangularRealization` for every choice of $u_q$ and generator sequences. -/
theorem not_isTriangularRealization_one {A : Type*} [Ring A] [Nontrivial A] (u : A)
    (pPos pNeg : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A) :
    ¬ IsTriangularRealization (1 : Aˣ) 1 u pPos pNeg hPos hNeg aSeq bSeq := fun h ↦
  h.q₁_mul_q₂_ne_one (mul_one 1)

/-- Non-tautology witness over $\mathbb{Z}$ for `EllipticHallAlgebra.IsTriangularRealization`. -/
theorem exists_not_isTriangularRealization :
    ∃ (q₁ q₂ : ℤˣ) (u : ℤ) (pPos pNeg : ℕ → ℤ) (hPos hNeg : ℤ → ℤ) (aSeq bSeq : ℕ → ℤ),
      ¬ IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq :=
  ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, not_isTriangularRealization_one 0 0 0 0 0 0 0⟩

/-- A level-$(1, q^{-1})$ triangular realization of the elliptic Hall algebra in a unital
associative ring $A$ consists of invertible deformation parameters $q_1, q_2 \in A^\times$, a
two-sided inverse $u_q$ of $(q_1 q_2)^{-1} - 1$, vertical ray generator sequences
$P^+, P^- : \mathbb{N} \to A$, horizontal column generator sequences
$H^+, H^- : \mathbb{Z} \to A$, and vertical composite sequences
$A_\bullet, B_\bullet : \mathbb{N} \to A$ satisfying Schiffmann's commutator equations. -/
@[ext]
structure TriangularRealization (A : Type*) [Ring A] where
  /-- First invertible deformation parameter $q_1 \in A^\times$. -/
  q₁ : Aˣ
  /-- Second invertible deformation parameter $q_2 \in A^\times$. -/
  q₂ : Aˣ
  /-- Two-sided inverse $u_q$ of $(q_1 q_2)^{-1} - 1$ in $A$. -/
  qInvSubOneInv : A
  /-- Positive vertical ray generators $P^+_m$ ($m \ge 1$). -/
  pPos : ℕ → A
  /-- Negative vertical ray generators $P^-_m$ ($m \ge 1$). -/
  pNeg : ℕ → A
  /-- Positive horizontal column generators $H^+_k$ ($k \in \mathbb{Z}$). -/
  hPos : ℤ → A
  /-- Negative horizontal column generators $H^-_k$ ($k \in \mathbb{Z}$). -/
  hNeg : ℤ → A
  /-- Positive vertical composite sequence $A_m$ ($m \ge 1$). -/
  aSeq : ℕ → A
  /-- Negative vertical composite sequence $B_m$ ($m \ge 1$). -/
  bSeq : ℕ → A
  /-- Left-inverse equation $u_q ((q_1 q_2)^{-1} - 1) = 1$ in $A$. -/
  qInvSubOneInv_mul : qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1
  /-- Right-inverse equation $((q_1 q_2)^{-1} - 1) u_q = 1$ in $A$. -/
  mul_qInvSubOneInv : ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1
  /-- Pairwise commutativity $[P^+_m, P^+_{m'}] = 0$ of positive vertical modes ($m, m' \ge 1$). -/
  pPos_comm : ∀ {m m' : ℕ}, 0 < m → 0 < m' → ⁅pPos m, pPos m'⁆ = 0
  /-- Pairwise commutativity $[P^-_m, P^-_{m'}] = 0$ of negative vertical modes ($m, m' \ge 1$). -/
  pNeg_comm : ∀ {m m' : ℕ}, 0 < m → 0 < m' → ⁅pNeg m, pNeg m'⁆ = 0
  /-- Deformed Heisenberg commutator $[P^+_m, P^-_{m'}]$ for $m, m' \ge 1$. -/
  pPos_pNeg_comm : ∀ {m m' : ℕ}, 0 < m → 0 < m' → ⁅pPos m, pNeg m'⁆ =
    if m = m' then (m : A) * (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m
    else 0
  /-- Mixed commutator $[H^+_k, P^+_m]$ for $k \in \mathbb{Z}$ and $m \ge 1$. -/
  hPos_pPos_comm : ∀ (k : ℤ) {m : ℕ}, 0 < m →
    ⁅hPos k, pPos m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hPos (k + (m : ℤ))
  /-- Mixed commutator $[H^-_k, P^-_m]$ for $k \in \mathbb{Z}$ and $m \ge 1$. -/
  hNeg_pNeg_comm : ∀ (k : ℤ) {m : ℕ}, 0 < m →
    ⁅hNeg k, pNeg m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hNeg (k - (m : ℤ))
  /-- Mixed commutator $[H^+_k, P^-_m]$ for $k \in \mathbb{Z}$ and $m \ge 1$. -/
  hPos_pNeg_comm : ∀ (k : ℤ) {m : ℕ}, 0 < m → ⁅hPos k, pNeg m⁆ =
    (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m * hPos (k - (m : ℤ))
  /-- Mixed commutator $[H^-_k, P^+_m]$ for $k \in \mathbb{Z}$ and $m \ge 1$. -/
  hNeg_pPos_comm : ∀ (k : ℤ) {m : ℕ}, 0 < m →
    ⁅hNeg k, pPos m⁆ = (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * hNeg (k + (m : ℤ))
  /-- Horizontal exchange commutator $[H^+_k, H^-_{k'}]$ for $k, k' \in \mathbb{Z}$. -/
  hPos_hNeg_comm : ∀ k k' : ℤ, ⁅hPos k, hNeg k'⁆ =
    (1 - (q₁ : A)) * (1 - (q₂ : A)) * qInvSubOneInv *
      if 0 < k + k' then aSeq (k + k').natAbs
      else if k + k' = 0 then 1 - (((q₁ * q₂) ^ k : Aˣ) : A)
      else -(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs

namespace TriangularRealization

section Ring

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- Every bundled `TriangularRealization A` satisfies `IsTriangularRealization`. -/
theorem isTriangularRealization (R : TriangularRealization A) :
    IsTriangularRealization R.q₁ R.q₂ R.qInvSubOneInv R.pPos R.pNeg R.hPos R.hNeg R.aSeq R.bSeq :=
  ⟨R.qInvSubOneInv_mul, R.mul_qInvSubOneInv, fun _ _ ↦ R.pPos_comm, fun _ _ ↦ R.pNeg_comm,
    fun _ _ ↦ R.pPos_pNeg_comm, fun k _ ↦ R.hPos_pPos_comm k, fun k _ ↦ R.hNeg_pNeg_comm k,
    fun k _ ↦ R.hPos_pNeg_comm k, fun k _ ↦ R.hNeg_pPos_comm k, R.hPos_hNeg_comm⟩

/-- Bundles a proof of `IsTriangularRealization` into a `TriangularRealization A`. -/
def ofIsTriangular {q₁ q₂ : Aˣ} {u : A} {pPos pNeg : ℕ → A} {hPos hNeg : ℤ → A}
    {aSeq bSeq : ℕ → A} (h : IsTriangularRealization q₁ q₂ u pPos pNeg hPos hNeg aSeq bSeq) :
    TriangularRealization A :=
  ⟨q₁, q₂, u, pPos, pNeg, hPos, hNeg, aSeq, bSeq, h.1, h.2.1, fun hm hm' ↦ h.2.2.1 _ _ hm hm',
    fun hm hm' ↦ h.2.2.2.1 _ _ hm hm', fun hm hm' ↦ h.2.2.2.2.1 _ _ hm hm',
    fun k _ hm ↦ h.2.2.2.2.2.1 k _ hm, fun k _ hm ↦ h.2.2.2.2.2.2.1 k _ hm,
    fun k _ hm ↦ h.2.2.2.2.2.2.2.1 k _ hm, fun k _ hm ↦ h.2.2.2.2.2.2.2.2.1 k _ hm,
    h.2.2.2.2.2.2.2.2.2⟩

/-- Canonical unit in $A^\times$ with underlying element $(q_1 q_2)^{-1} - 1$ and inverse
`R.qInvSubOneInv`. -/
def qInvSubOneUnit (R : TriangularRealization A) : Aˣ where
  val := (((R.q₁ * R.q₂)⁻¹ : Aˣ) : A) - 1
  inv := R.qInvSubOneInv
  val_inv := R.mul_qInvSubOneInv
  inv_val := R.qInvSubOneInv_mul

/-- Definitional equality for `TriangularRealization.qInvSubOneUnit`. -/
theorem qInvSubOneUnit_def (R : TriangularRealization A) : R.qInvSubOneUnit =
    ⟨(((R.q₁ * R.q₂)⁻¹ : Aˣ) : A) - 1, R.qInvSubOneInv, R.mul_qInvSubOneInv,
      R.qInvSubOneInv_mul⟩ := rfl
/-- Underlying ring element of `TriangularRealization.qInvSubOneUnit`. -/
@[simp, grind =] theorem val_qInvSubOneUnit (R : TriangularRealization A) :
    ((R.qInvSubOneUnit : Aˣ) : A) = (((R.q₁ * R.q₂)⁻¹ : Aˣ) : A) - 1 := rfl
/-- Inverse ring element of `TriangularRealization.qInvSubOneUnit`. -/
@[simp, grind =] theorem val_inv_qInvSubOneUnit (R : TriangularRealization A) :
    ((R.qInvSubOneUnit⁻¹ : Aˣ) : A) = R.qInvSubOneInv := rfl

/-- In any nontrivial ring $A$, a bundled triangular realization satisfies $q_1 q_2 \neq 1$. -/
theorem q₁_mul_q₂_ne_one [Nontrivial A] (R : TriangularRealization A) : R.q₁ * R.q₂ ≠ 1 :=
  R.isTriangularRealization.q₁_mul_q₂_ne_one

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ of `R` when $k + k' > 0$. -/
theorem hPos_hNeg_comm_of_add_pos (R : TriangularRealization A) {k k' : ℤ} (hpos : 0 < k + k') :
    ⁅R.hPos k, R.hNeg k'⁆ =
      (1 - (R.q₁ : A)) * (1 - (R.q₂ : A)) * R.qInvSubOneInv * R.aSeq (k + k').natAbs :=
  R.isTriangularRealization.hPos_hNeg_comm_of_add_pos hpos

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ of `R` when $k + k' = 0$. -/
theorem hPos_hNeg_comm_of_add_eq_zero (R : TriangularRealization A) {k k' : ℤ}
    (hzero : k + k' = 0) : ⁅R.hPos k, R.hNeg k'⁆ =
      (1 - (R.q₁ : A)) * (1 - (R.q₂ : A)) * R.qInvSubOneInv *
        (1 - (((R.q₁ * R.q₂) ^ k : Aˣ) : A)) :=
  R.isTriangularRealization.hPos_hNeg_comm_of_add_eq_zero hzero

/-- Horizontal commutator $[H^+_k, H^-_{k'}]$ of `R` when $k + k' < 0$. -/
theorem hPos_hNeg_comm_of_add_neg (R : TriangularRealization A) {k k' : ℤ} (hneg : k + k' < 0) :
    ⁅R.hPos k, R.hNeg k'⁆ = (1 - (R.q₁ : A)) * (1 - (R.q₂ : A)) * R.qInvSubOneInv *
      (-(((R.q₁ * R.q₂) ^ k : Aˣ) : A) * R.bSeq (-k - k').natAbs) :=
  R.isTriangularRealization.hPos_hNeg_comm_of_add_neg hneg

/-- Functorial pushforward of a level-$(1, q^{-1})$ triangular realization along a unital ring
homomorphism $f : A \to B$. -/
def map (f : A →+* B) (R : TriangularRealization A) : TriangularRealization B :=
  ofIsTriangular (R.isTriangularRealization.map f)

/-- First deformation parameter of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_q₁ (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).q₁ = Units.map (f : A →* B) R.q₁ := rfl
/-- Second deformation parameter of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_q₂ (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).q₂ = Units.map (f : A →* B) R.q₂ := rfl
/-- Inverse parameter $(q_1 q_2)^{-1} - 1$ of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_qInvSubOneInv (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).qInvSubOneInv = f R.qInvSubOneInv := rfl
/-- Positive vertical ray generators of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_pPos (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).pPos = f ∘ R.pPos := rfl
/-- Negative vertical ray generators of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_pNeg (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).pNeg = f ∘ R.pNeg := rfl
/-- Positive horizontal column generators of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_hPos (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).hPos = f ∘ R.hPos := rfl
/-- Negative horizontal column generators of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_hNeg (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).hNeg = f ∘ R.hNeg := rfl
/-- Positive vertical composite sequence of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_aSeq (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).aSeq = f ∘ R.aSeq := rfl
/-- Negative vertical composite sequence of `TriangularRealization.map`. -/
@[simp, grind =] theorem map_bSeq (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).bSeq = f ∘ R.bSeq := rfl
/-- Pushing forward along `RingHom.id` fixes every `TriangularRealization`. -/
@[simp, grind =] theorem map_id (R : TriangularRealization A) : R.map (RingHom.id A) = R := by
  ext <;> rfl

/-- Functorial composition law for `TriangularRealization.map`. -/
theorem map_comp (g : B →+* C) (f : A →+* B) (R : TriangularRealization A) :
    (R.map f).map g = R.map (g.comp f) := by ext <;> rfl

/-- Equivalence of level-$(1, q^{-1})$ triangular realizations induced by a ring isomorphism
$e : A \simeq_{+\ast} B$. -/
def mapEquiv (e : A ≃+* B) : TriangularRealization A ≃ TriangularRealization B where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv R := by simp [map_comp]
  right_inv R := by simp [map_comp]

/-- Definitional equality for `TriangularRealization.mapEquiv`. -/
theorem mapEquiv_def (e : A ≃+* B) : mapEquiv e =
    ⟨map e.toRingHom, map e.symm.toRingHom, fun R ↦ by simp [map_comp],
      fun R ↦ by simp [map_comp]⟩ := rfl
/-- Forward evaluation of `TriangularRealization.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_apply (e : A ≃+* B) (R : TriangularRealization A) :
    mapEquiv e R = R.map e.toRingHom := rfl
/-- Inverse evaluation of `TriangularRealization.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : A ≃+* B) (R : TriangularRealization B) :
    (mapEquiv e).symm R = R.map e.symm.toRingHom := rfl
/-- `TriangularRealization.mapEquiv` sends `RingEquiv.refl` to `Equiv.refl`. -/
@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (RingEquiv.refl A) = Equiv.refl (TriangularRealization A) := by ext R <;> rfl

/-- Symmetry of `TriangularRealization.mapEquiv` commutes with `RingEquiv.symm`. -/
theorem mapEquiv_symm (e : A ≃+* B) : (mapEquiv e).symm = mapEquiv e.symm := rfl

/-- Transitivity of `TriangularRealization.mapEquiv` commutes with `RingEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : A ≃+* B) (e₂ : B ≃+* C) :
    (mapEquiv e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) := by ext R <;> rfl

end Ring

end TriangularRealization

end TriangularPresentation

/-! ### Deformed Heisenberg vertical reduction -/

section HeisenbergReduction

variable {A : Type*} [Ring A]

/-- Negative vertical Heisenberg mode sequence $P^-_m = -(q_1 q_2)^m p_m^\dagger$ associated to
parameters $q_1, q_2 \in A$ and lowering Heisenberg modes $p^\dagger : \mathbb{N} \to A$. -/
def heisenbergNegMode (q₁ q₂ : A) (pDag : ℕ → A) (m : ℕ) : A := -(q₁ * q₂) ^ m * pDag m

/-- Definitional equality for `EllipticHallAlgebra.heisenbergNegMode`. -/
theorem heisenbergNegMode_def (q₁ q₂ : A) (pDag : ℕ → A) (m : ℕ) :
    heisenbergNegMode q₁ q₂ pDag m = -(q₁ * q₂) ^ m * pDag m := rfl

/-- Rewrites `heisenbergNegMode` as `-((q₁ * q₂) ^ m * pDag m)`. -/
theorem heisenbergNegMode_eq_neg_mul (q₁ q₂ : A) (pDag : ℕ → A) (m : ℕ) :
    heisenbergNegMode q₁ q₂ pDag m = -((q₁ * q₂) ^ m * pDag m) := neg_mul _ _
/-- On the zero lowering sequence, `EllipticHallAlgebra.heisenbergNegMode` vanishes. -/
@[simp, grind =] theorem heisenbergNegMode_zero_right (q₁ q₂ : A) :
    heisenbergNegMode q₁ q₂ (0 : ℕ → A) = 0 := by ext m; simp [heisenbergNegMode]
/-- At mode $0$, `EllipticHallAlgebra.heisenbergNegMode` evaluates to $-p_0^\dagger$. -/
@[simp, grind =] theorem heisenbergNegMode_zero (q₁ q₂ : A) (pDag : ℕ → A) :
    heisenbergNegMode q₁ q₂ pDag 0 = -pDag 0 := by simp [heisenbergNegMode]

/-- Mutual commutativity of the negative vertical Heisenberg modes $-(q_1 q_2)^m p_m^\dagger$ when
$p_m^\dagger$ and $p_{m'}^\dagger$ commute with one another and with powers of $q_1 q_2$. -/
theorem heisenbergNegMode_comm (q₁ q₂ : A) (pDag : ℕ → A) (m m' : ℕ)
    (hcomm1 : (q₁ * q₂) ^ m' * pDag m = pDag m * (q₁ * q₂) ^ m')
    (hcomm2 : (q₁ * q₂) ^ m * pDag m' = pDag m' * (q₁ * q₂) ^ m)
    (hcomm : ⁅pDag m, pDag m'⁆ = 0) :
    ⁅heisenbergNegMode q₁ q₂ pDag m, heisenbergNegMode q₁ q₂ pDag m'⁆ = 0 := by
  rw [heisenbergNegMode_def, heisenbergNegMode_def, ← commute_iff_lie_eq]
  exact (((Commute.refl (q₁ * q₂)).pow_pow m m').neg_left.neg_right.mul_right
    (Commute.neg_left hcomm2)).mul_left
    ((Commute.neg_right hcomm1.symm).mul_right (commute_iff_lie_eq.mpr hcomm))

/-- Deformed Heisenberg bracket $[p_m, -(q_1 q_2)^{m'} p_{m'}^\dagger]$ when $(q_1 q_2)^{m'}$
commutes with $p_m$ and $p_{m'}^\dagger$ and
$[p_{m'}^\dagger, p_m] = \delta_{m, m'} m (1 - q_1^m)(1 - q_2^m)$. -/
theorem lie_heisenbergNegMode (q₁ q₂ : A) (p pDag : ℕ → A) (m m' : ℕ)
    (hcomm_p : (q₁ * q₂) ^ m' * p m = p m * (q₁ * q₂) ^ m')
    (hcomm_pDag : (q₁ * q₂) ^ m' * pDag m' = pDag m' * (q₁ * q₂) ^ m')
    (hcomm : ⁅pDag m', p m⁆ = if m = m' then (m : A) * (1 - q₁ ^ m) * (1 - q₂ ^ m) else 0) :
    ⁅p m, heisenbergNegMode q₁ q₂ pDag m'⁆ =
      if m = m' then (m : A) * (1 - q₁ ^ m) * (1 - q₂ ^ m) * (q₁ * q₂) ^ m else 0 := by
  rw [heisenbergNegMode_eq_neg_mul, hcomm_pDag, ring_lie_neg]
  have h1 : ⁅p m, pDag m' * (q₁ * q₂) ^ m'⁆ = ⁅p m, pDag m'⁆ * (q₁ * q₂) ^ m' := by
    simp only [Ring.lie_def, sub_mul, mul_assoc, hcomm_p]
  rw [h1, ← neg_mul, ring_lie_skew, hcomm]
  split_ifs with h <;> simp [h]

/-- Assembles `EllipticHallAlgebra.IsTriangularRealization` with negative vertical generator
sequence `heisenbergNegMode (q₁ : A) (q₂ : A) pDag` from deformed Heisenberg and horizontal
commutator relations. -/
theorem IsTriangularRealization.of_heisenberg (q₁ q₂ : Aˣ) (qInvSubOneInv : A)
    (p pDag : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A)
    (hqInv_mul : qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1)
    (hmul_qInv : ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1)
    (hcomm_q_p : ∀ m m' : ℕ, ((q₁ : A) * (q₂ : A)) ^ m' * p m = p m * ((q₁ : A) * (q₂ : A)) ^ m')
    (hcomm_q_pDag : ∀ m m' : ℕ,
      ((q₁ : A) * (q₂ : A)) ^ m' * pDag m = pDag m * ((q₁ : A) * (q₂ : A)) ^ m')
    (hp_comm : ∀ m m' : ℕ, 0 < m → 0 < m' → Commute (p m) (p m'))
    (hpDag_comm : ∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pDag m, pDag m'⁆ = 0)
    (hpDag_p_comm : ∀ m m' : ℕ, 0 < m → 0 < m' →
      ⁅pDag m', p m⁆ = if m = m' then (m : A) * (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) else 0)
    (hhPos_p : ∀ (k : ℤ) (m : ℕ), 0 < m →
      ⁅hPos k, p m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hPos (k + (m : ℤ)))
    (hhNeg_pDag : ∀ (k : ℤ) (m : ℕ), 0 < m → ⁅hNeg k, heisenbergNegMode (q₁ : A) (q₂ : A) pDag m⁆ =
      -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hNeg (k - (m : ℤ)))
    (hhPos_pDag : ∀ (k : ℤ) (m : ℕ), 0 < m → ⁅hPos k, heisenbergNegMode (q₁ : A) (q₂ : A) pDag m⁆ =
      (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m * hPos (k - (m : ℤ)))
    (hhNeg_p : ∀ (k : ℤ) (m : ℕ), 0 < m →
      ⁅hNeg k, p m⁆ = (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * hNeg (k + (m : ℤ)))
    (hhPos_hNeg : ∀ k k' : ℤ, ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * qInvSubOneInv *
      if 0 < k + k' then aSeq (k + k').natAbs
      else if k + k' = 0 then 1 - (((q₁ * q₂) ^ k : Aˣ) : A)
      else -(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs) :
    IsTriangularRealization q₁ q₂ qInvSubOneInv p (heisenbergNegMode (q₁ : A) (q₂ : A) pDag)
      hPos hNeg aSeq bSeq :=
  ⟨hqInv_mul, hmul_qInv, fun _ _ hm hm' ↦ commute_iff_lie_eq.mp (hp_comm _ _ hm hm'),
    fun _ _ hm hm' ↦ heisenbergNegMode_comm (q₁ : A) (q₂ : A) pDag _ _
      (hcomm_q_pDag _ _) (hcomm_q_pDag _ _) (hpDag_comm _ _ hm hm'),
    fun _ _ hm hm' ↦ lie_heisenbergNegMode (q₁ : A) (q₂ : A) p pDag _ _
      (hcomm_q_p _ _) (hcomm_q_pDag _ _) (hpDag_p_comm _ _ hm hm'),
    hhPos_p, hhNeg_pDag, hhPos_pDag, hhNeg_p, hhPos_hNeg⟩

/-- Constructs a bundled `EllipticHallAlgebra.TriangularRealization` in $A$ from deformed
Heisenberg modes $p_m, p_m^\dagger$ by setting $P^+_m = p_m$ and
$P^-_m = -(q_1 q_2)^m p_m^\dagger$. -/
def TriangularRealization.ofHeisenberg (q₁ q₂ : Aˣ) (qInvSubOneInv : A)
    (p pDag : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A)
    (hqInv_mul : qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1)
    (hmul_qInv : ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1)
    (hcomm_q_p : ∀ m m' : ℕ, ((q₁ : A) * (q₂ : A)) ^ m' * p m = p m * ((q₁ : A) * (q₂ : A)) ^ m')
    (hcomm_q_pDag : ∀ m m' : ℕ,
      ((q₁ : A) * (q₂ : A)) ^ m' * pDag m = pDag m * ((q₁ : A) * (q₂ : A)) ^ m')
    (hp_comm : ∀ m m' : ℕ, 0 < m → 0 < m' → Commute (p m) (p m'))
    (hpDag_comm : ∀ m m' : ℕ, 0 < m → 0 < m' → ⁅pDag m, pDag m'⁆ = 0)
    (hpDag_p_comm : ∀ m m' : ℕ, 0 < m → 0 < m' →
      ⁅pDag m', p m⁆ = if m = m' then (m : A) * (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) else 0)
    (hhPos_p : ∀ (k : ℤ) (m : ℕ), 0 < m →
      ⁅hPos k, p m⁆ = -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hPos (k + (m : ℤ)))
    (hhNeg_pDag : ∀ (k : ℤ) (m : ℕ), 0 < m → ⁅hNeg k, heisenbergNegMode (q₁ : A) (q₂ : A) pDag m⁆ =
      -((1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m)) * hNeg (k - (m : ℤ)))
    (hhPos_pDag : ∀ (k : ℤ) (m : ℕ), 0 < m → ⁅hPos k, heisenbergNegMode (q₁ : A) (q₂ : A) pDag m⁆ =
      (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * ((q₁ : A) * (q₂ : A)) ^ m * hPos (k - (m : ℤ)))
    (hhNeg_p : ∀ (k : ℤ) (m : ℕ), 0 < m →
      ⁅hNeg k, p m⁆ = (1 - (q₁ : A) ^ m) * (1 - (q₂ : A) ^ m) * hNeg (k + (m : ℤ)))
    (hhPos_hNeg : ∀ k k' : ℤ, ⁅hPos k, hNeg k'⁆ = (1 - (q₁ : A)) * (1 - (q₂ : A)) * qInvSubOneInv *
      if 0 < k + k' then aSeq (k + k').natAbs
      else if k + k' = 0 then 1 - (((q₁ * q₂) ^ k : Aˣ) : A)
      else -(((q₁ * q₂) ^ k : Aˣ) : A) * bSeq (-k - k').natAbs) : TriangularRealization A :=
  TriangularRealization.ofIsTriangular
    (IsTriangularRealization.of_heisenberg q₁ q₂ qInvSubOneInv p pDag hPos hNeg aSeq bSeq
      hqInv_mul hmul_qInv hcomm_q_p hcomm_q_pDag hp_comm hpDag_comm hpDag_p_comm hhPos_p
      hhNeg_pDag hhPos_pDag hhNeg_p hhPos_hNeg)

section OfHeisenbergSimp

variable (q₁ q₂ : Aˣ) (u : A) (p pDag : ℕ → A) (hPos hNeg : ℤ → A) (aSeq bSeq : ℕ → A)

/-- First deformation parameter of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_q₁ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).q₁ = q₁ := rfl
/-- Second deformation parameter of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_q₂ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).q₂ = q₂ := rfl
/-- Inverse parameter $(q_1 q_2)^{-1} - 1$ of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_qInvSubOneInv (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    a₉ b₁ b₂ b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).qInvSubOneInv = u := rfl
/-- Positive vertical ray generators of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_pPos (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).pPos = p := rfl
/-- Negative vertical ray generators of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_pNeg (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).pNeg = heisenbergNegMode (q₁ : A) (q₂ : A) pDag := rfl
/-- Positive horizontal column generators of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_hPos (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).hPos = hPos := rfl
/-- Negative horizontal column generators of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_hNeg (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).hNeg = hNeg := rfl
/-- Positive vertical composite sequence of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_aSeq (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).aSeq = aSeq := rfl
/-- Negative vertical composite sequence of `TriangularRealization.ofHeisenberg`. -/
@[simp, grind =] theorem TriangularRealization.ofHeisenberg_bSeq (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂
    b₃) : (ofHeisenberg q₁ q₂ u p pDag hPos hNeg aSeq bSeq
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃).bSeq = bSeq := rfl

end OfHeisenbergSimp

end HeisenbergReduction

/-! ### Cube-zero nilpotent shift and Weyl–Heisenberg realization -/

section NilpotentShift

/-- Cube-zero nilpotent shift operator $\varepsilon(v_0, v_1, v_2) = (0, v_0, v_1)$ on the
three-component module $\mathrm{Fin}\, 3 \to M$ over a commutative semiring $R$. -/
def nilShiftEnd (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Module.End R (Fin 3 → M) :=
  LinearMap.pi fun | 0 => 0 | 1 => LinearMap.proj 0 | 2 => LinearMap.proj 1

/-- Definitional equality for `EllipticHallAlgebra.nilShiftEnd`. -/
theorem nilShiftEnd_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    nilShiftEnd R M =
      LinearMap.pi (fun | 0 => 0 | 1 => LinearMap.proj 0 | 2 => LinearMap.proj 1) := rfl
/-- Coordinate-$0$ evaluation of `EllipticHallAlgebra.nilShiftEnd`. -/
@[simp, grind =] theorem nilShiftEnd_apply_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : Fin 3 → M) : nilShiftEnd R M v 0 = 0 := rfl
/-- Coordinate-$1$ evaluation of `EllipticHallAlgebra.nilShiftEnd`. -/
@[simp, grind =] theorem nilShiftEnd_apply_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : Fin 3 → M) : nilShiftEnd R M v 1 = v 0 := rfl
/-- Coordinate-$2$ evaluation of `EllipticHallAlgebra.nilShiftEnd`. -/
@[simp, grind =] theorem nilShiftEnd_apply_two {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : Fin 3 → M) : nilShiftEnd R M v 2 = v 1 := rfl

/-- Componentwise diagonal lift $\widehat{T}(v_0, v_1, v_2) = (T v_0, T v_1, T v_2)$ of an
$R$-linear endomorphism $T \in \mathrm{End}_R(M)$ to $\mathrm{Fin}\, 3 \to M$. -/
def diagLiftEnd {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (T : Module.End R M) : Module.End R (Fin 3 → M) :=
  LinearMap.pi fun j ↦ T.comp (LinearMap.proj j)

/-- Definitional equality for `EllipticHallAlgebra.diagLiftEnd`. -/
theorem diagLiftEnd_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (T : Module.End R M) : diagLiftEnd T = LinearMap.pi fun j ↦ T.comp (LinearMap.proj j) := rfl
/-- Coordinatewise evaluation of `EllipticHallAlgebra.diagLiftEnd`. -/
@[simp, grind =] theorem diagLiftEnd_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (T : Module.End R M) (v : Fin 3 → M) (j : Fin 3) :
    diagLiftEnd T v j = T (v j) := rfl
/-- `EllipticHallAlgebra.diagLiftEnd` preserves the identity endomorphism. -/
@[simp, grind =] theorem diagLiftEnd_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] : diagLiftEnd (1 : Module.End R M) = 1 := by apply LinearMap.ext; intro; ext; rfl
/-- `EllipticHallAlgebra.diagLiftEnd` preserves the zero endomorphism. -/
@[simp, grind =] theorem diagLiftEnd_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] : diagLiftEnd (0 : Module.End R M) = 0 := by apply LinearMap.ext; intro; ext; rfl

private theorem nilShiftEnd_sq_mul_sq {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] : nilShiftEnd R M ^ 2 * nilShiftEnd R M ^ 2 = 0 := by
  apply LinearMap.ext; intro v; ext j; fin_cases j <;> simp [pow_two]
private theorem nilShiftEnd_sq_mul_shift {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (T : Module.End R (Fin 3 → M)) :
    nilShiftEnd R M ^ 2 * (nilShiftEnd R M * T) = 0 := by
  apply LinearMap.ext; intro v; ext j; fin_cases j <;> simp [pow_two]

/-- Commutator identity $[\varepsilon \widehat{S}, \varepsilon \widehat{T}] =
\varepsilon^2 \widehat{[S, T]}$ on $\mathrm{Fin}\, 3 \to M$ over a commutative ring $R$. -/
theorem lie_nilShiftEnd_mul_diagLiftEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S T : Module.End R M) :
    ⁅nilShiftEnd R M * diagLiftEnd S, nilShiftEnd R M * diagLiftEnd T⁆ =
      nilShiftEnd R M ^ 2 * diagLiftEnd ⁅S, T⁆ := by
  apply LinearMap.ext; intro v; ext j; fin_cases j <;> simp [Ring.lie_def, pow_two]

/-- Unipotent power expansion $(1 - \varepsilon^2)^m = 1 - m \bullet \varepsilon^2$ on
$\mathrm{Fin}\, 3 \to M$ over a commutative ring $R$. -/
theorem one_sub_nilShiftEnd_sq_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) : (1 - nilShiftEnd R M ^ 2) ^ m = 1 - m • nilShiftEnd R M ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, nsmul_eq_mul,
      mul_assoc, nilShiftEnd_sq_mul_sq, mul_zero, sub_zero, add_nsmul, one_nsmul, ← nsmul_eq_mul,
      sub_sub]

/-- Unipotent endomorphism unit $q_1 = 1 - \varepsilon^2$ (with inverse $1 + \varepsilon^2$) on
$\mathrm{Fin}\, 3 \to M$ over a commutative ring $R$. -/
def nilWeylUnitQ₁ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    (Module.End R (Fin 3 → M))ˣ where
  val := 1 - nilShiftEnd R M ^ 2
  inv := 1 + nilShiftEnd R M ^ 2
  val_inv := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, nilShiftEnd_sq_mul_sq, add_zero,
      add_sub_cancel_right]
  inv_val := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, nilShiftEnd_sq_mul_sq, sub_zero,
      sub_add_cancel]

/-- Underlying endomorphism $1 - \varepsilon^2$ of `EllipticHallAlgebra.nilWeylUnitQ₁`. -/
@[simp, grind =] theorem val_nilWeylUnitQ₁ (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : (nilWeylUnitQ₁ R M : Module.End R (Fin 3 → M)) = 1 - nilShiftEnd R M ^ 2 := rfl
/-- Inverse endomorphism $1 + \varepsilon^2$ of `EllipticHallAlgebra.nilWeylUnitQ₁`. -/
@[simp, grind =] theorem val_inv_nilWeylUnitQ₁ (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    (((nilWeylUnitQ₁ R M)⁻¹ : (Module.End R (Fin 3 → M))ˣ) : Module.End R (Fin 3 → M)) =
      1 + nilShiftEnd R M ^ 2 := rfl

/-- Power expansion $(1 - \varepsilon^2)^m = 1 - (m : R) \bullet \varepsilon^2$ of
`nilWeylUnitQ₁` on $\mathrm{Fin}\, 3 \to M$. -/
theorem nilWeylUnitQ₁_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : ℕ) :
    (nilWeylUnitQ₁ R M : Module.End R (Fin 3 → M)) ^ m = 1 - (m : R) • nilShiftEnd R M ^ 2 := by
  rw [val_nilWeylUnitQ₁, one_sub_nilShiftEnd_sq_pow, Nat.cast_smul_eq_nsmul]

private theorem lie_weylPderiv_weylMulX {R σ : Type*} [CommRing R] [DecidableEq σ] (i j : σ) :
    ⁅MvPolynomial.weylPderiv R i, MvPolynomial.weylMulX R j⁆ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [Ring.lie_def, MvPolynomial.weylPderiv_mul_weylMulX_self]
  · simp [hij, Ring.lie_def, MvPolynomial.weylPderiv_mul_weylMulX_of_ne R hij]
private theorem nilShiftEnd_sq_ne_zero_smul {R : Type*} [CommRing R] {c : R} (hc : c ≠ 0) :
    c • (nilShiftEnd R (MvPolynomial (ℕ ⊕ ℤ) R) ^ 2) ≠ 0 := fun h ↦ by
  have h2 := congr_fun (LinearMap.congr_fun h (fun _ ↦ 1)) 2
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply, pow_two,
    mul_apply_eq_comp, nilShiftEnd_apply_two, nilShiftEnd_apply_one] at h2
  have h3 := congr_arg MvPolynomial.constantCoeff h2; simp [hc] at h3

end NilpotentShift

section NilpotentWeylRealization

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- Invertible scalar dilation $q_2 = 2 \cdot \mathrm{id}$ (with inverse $2^{-1} \cdot \mathrm{id}$)
on $\mathrm{Fin}\, 3 \to M$ over a characteristic-zero field $K$. -/
def nilWeylUnitQ₂ (M : Type*) [AddCommMonoid M] [Module K M] :
    (Module.End K (Fin 3 → M))ˣ where
  val := (2 : K) • 1
  inv := (2⁻¹ : K) • 1
  val_inv := by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
  inv_val := by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (K) in
/-- Underlying endomorphism $2 \cdot \mathrm{id}$ of `EllipticHallAlgebra.nilWeylUnitQ₂`. -/
@[simp, grind =] theorem val_nilWeylUnitQ₂ (M : Type*) [AddCommMonoid M] [Module K M] :
    (nilWeylUnitQ₂ K M : Module.End K (Fin 3 → M)) = (2 : K) • 1 := rfl
variable (K) in
/-- Inverse endomorphism $2^{-1} \cdot \mathrm{id}$ of `EllipticHallAlgebra.nilWeylUnitQ₂`. -/
@[simp, grind =] theorem val_inv_nilWeylUnitQ₂ (M : Type*) [AddCommMonoid M] [Module K M] :
    (((nilWeylUnitQ₂ K M)⁻¹ : (Module.End K (Fin 3 → M))ˣ) : Module.End K (Fin 3 → M)) =
      (2⁻¹ : K) • 1 := rfl

private theorem one_sub_nilWeyl_q_pow_prod {M : Type*} [AddCommGroup M] [Module K M] (m : ℕ) :
    (1 - (nilWeylUnitQ₁ K M : Module.End K (Fin 3 → M)) ^ m) *
        (1 - (nilWeylUnitQ₂ K M : Module.End K (Fin 3 → M)) ^ m) =
      ((m : K) * (1 - (2 : K) ^ m)) • (nilShiftEnd K M ^ 2) := by
  rw [nilWeylUnitQ₁_pow, sub_sub_cancel, val_nilWeylUnitQ₂, smul_pow, one_pow, mul_sub, mul_one,
    mul_smul_comm, mul_one, smul_smul]
  exact (sub_smul (m : K) ((2 : K) ^ m * (m : K)) (nilShiftEnd K M ^ 2)).symm.trans
    (congrArg (· • nilShiftEnd K M ^ 2) (by ring))

private theorem nilWeyl_qInv_sub_one {M : Type*} [AddCommGroup M] [Module K M] :
    ((((nilWeylUnitQ₁ K M * nilWeylUnitQ₂ K M)⁻¹ : (Module.End K (Fin 3 → M))ˣ) :
        Module.End K (Fin 3 → M)) - 1) = (-2⁻¹ : K) • (1 - nilShiftEnd K M ^ 2) := by
  rw [mul_inv_rev, Units.val_mul, val_inv_nilWeylUnitQ₂, val_inv_nilWeylUnitQ₁, smul_mul_assoc,
    one_mul, smul_add]
  nth_rw 2 [← one_smul K (1 : Module.End K (Fin 3 → M))]
  rw [add_sub_right_comm, ← sub_smul, show (2⁻¹ - 1 : K) = -2⁻¹ by norm_num, smul_sub, neg_smul,
    neg_smul, sub_neg_eq_add]

private theorem nilWeyl_prefactor_mul_qInvSubOneInv {M : Type*} [AddCommGroup M] [Module K M] :
    (1 - (nilWeylUnitQ₁ K M : Module.End K (Fin 3 → M))) *
      (1 - (nilWeylUnitQ₂ K M : Module.End K (Fin 3 → M))) *
      ((-2 : K) • (1 + nilShiftEnd K M ^ 2)) = (2 : K) • (nilShiftEnd K M ^ 2) := by
  have hp := one_sub_nilWeyl_q_pow_prod (K := K) (M := M) 1
  simp only [pow_one, Nat.cast_one, one_mul] at hp
  rw [hp, smul_mul_smul_comm, show (1 - (2 : K)) * (-2 : K) = 2 by norm_num, mul_add, mul_one,
    nilShiftEnd_sq_mul_sq, add_zero]

private theorem nilWeyl_q_pow_mul_shift {M : Type*} [AddCommGroup M] [Module K M] (m : ℕ)
    (T : Module.End K M) :
    ((nilWeylUnitQ₁ K M : Module.End K (Fin 3 → M)) * nilWeylUnitQ₂ K M) ^ m *
      (nilShiftEnd K M * diagLiftEnd T) = ((2 : K) ^ m) • (nilShiftEnd K M * diagLiftEnd T) := by
  rw [val_nilWeylUnitQ₂, mul_smul_comm, mul_one, smul_pow, nilWeylUnitQ₁_pow, smul_mul_assoc,
    sub_mul, one_mul, smul_mul_assoc, nilShiftEnd_sq_mul_shift, smul_zero, sub_zero]

private theorem shift_mul_nilWeyl_q_pow {M : Type*} [AddCommGroup M] [Module K M] (m : ℕ)
    (T : Module.End K M) : (nilShiftEnd K M * diagLiftEnd T) *
      ((nilWeylUnitQ₁ K M : Module.End K (Fin 3 → M)) * nilWeylUnitQ₂ K M) ^ m =
      ((2 : K) ^ m) • (nilShiftEnd K M * diagLiftEnd T) := by
  rw [val_nilWeylUnitQ₂, mul_smul_comm, mul_one, smul_pow, nilWeylUnitQ₁_pow, mul_smul_comm]
  congr 1; apply LinearMap.ext; intro v; ext j; fin_cases j <;> simp [pow_two]

private theorem nilShiftEnd_sq_mul_q_zpow {M : Type*} [AddCommGroup M] [Module K M] (k : ℤ) :
    nilShiftEnd K M ^ 2 * ↑((nilWeylUnitQ₁ K M * nilWeylUnitQ₂ K M) ^ k) =
      ((2 : K) ^ k) • (nilShiftEnd K M ^ 2) := by
  have hq : nilShiftEnd K M ^ 2 * ↑(nilWeylUnitQ₁ K M * nilWeylUnitQ₂ K M) =
      (2 : K) • (nilShiftEnd K M ^ 2) := by
    rw [Units.val_mul, val_nilWeylUnitQ₁, val_nilWeylUnitQ₂, mul_smul_comm, mul_one,
      mul_smul_comm, mul_sub, mul_one, nilShiftEnd_sq_mul_sq, sub_zero]
  have hqinv : nilShiftEnd K M ^ 2 * ↑(nilWeylUnitQ₁ K M * nilWeylUnitQ₂ K M)⁻¹ =
      (2⁻¹ : K) • (nilShiftEnd K M ^ 2) := by
    rw [mul_inv_rev, Units.val_mul, val_inv_nilWeylUnitQ₂, val_inv_nilWeylUnitQ₁, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_add, mul_one, nilShiftEnd_sq_mul_sq, add_zero]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, hq, smul_smul,
      ← zpow_add_one₀ two_ne_zero]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, hqinv, smul_smul,
      ← zpow_sub_one₀ two_ne_zero]

private abbrev NilPoly (K : Type*) [CommSemiring K] := MvPolynomial (ℕ ⊕ ℤ) K

private theorem nilWeyl_hPos_hNeg_comm (k k' : ℤ) :
    ⁅((2 : K) * (1 - (2 : K) ^ k)) •
        (nilShiftEnd K (NilPoly K) * diagLiftEnd (MvPolynomial.weylPderiv K (Sum.inr k : ℕ ⊕ ℤ))),
      nilShiftEnd K (NilPoly K) * diagLiftEnd (MvPolynomial.weylMulX K (Sum.inr (-k') : ℕ ⊕ ℤ))⁆ =
      (1 - ↑(nilWeylUnitQ₁ K (NilPoly K))) * (1 - ↑(nilWeylUnitQ₂ K (NilPoly K))) *
        ((-2 : K) • (1 + nilShiftEnd K (NilPoly K) ^ 2)) *
        if 0 < k + k' then (0 : ℕ → Module.End K (Fin 3 → NilPoly K)) (k + k').natAbs
        else if k + k' = 0 then
          1 - ↑((nilWeylUnitQ₁ K (NilPoly K) * nilWeylUnitQ₂ K (NilPoly K)) ^ k)
        else -↑((nilWeylUnitQ₁ K (NilPoly K) * nilWeylUnitQ₂ K (NilPoly K)) ^ k) *
          (0 : ℕ → Module.End K (Fin 3 → NilPoly K)) (-k - k').natAbs := by
  simp only [Pi.zero_apply, mul_zero]
  rw [ring_smul_lie, lie_nilShiftEnd_mul_diagLiftEnd, lie_weylPderiv_weylMulX,
    nilWeyl_prefactor_mul_qInvSubOneInv]
  by_cases hpos : 0 < k + k'
  · simp [hpos, show k ≠ -k' by omega]
  · by_cases hzero : k + k' = 0
    · simp only [hzero, lt_self_iff_false, ↓reduceIte,
        show (Sum.inr k : ℕ ⊕ ℤ) = Sum.inr (-k') from congrArg Sum.inr (by omega),
        diagLiftEnd_one, mul_one]
      rw [smul_mul_assoc, mul_sub (nilShiftEnd K (NilPoly K) ^ 2), mul_one,
        nilShiftEnd_sq_mul_q_zpow, smul_sub, smul_smul, ← sub_smul]
      exact congrArg (· • nilShiftEnd K (NilPoly K) ^ 2) (by ring)
    · simp [hpos, hzero, show k ≠ -k' by omega]

variable (K) in
/-- Cube-zero nilpotent Weyl–Heisenberg realization of Schiffmann's level-$(1, q^{-1})$ triangular
presentation in
$\mathrm{End}_K(\mathrm{Fin}\, 3 \to K[X_u \mid u \in \mathbb{N} \sqcup \mathbb{Z}])$ over any
characteristic-zero field $K$. -/
noncomputable def nilWeylRealization :
    TriangularRealization (Module.End K (Fin 3 → MvPolynomial (ℕ ⊕ ℤ) K)) :=
  TriangularRealization.ofHeisenberg
    (nilWeylUnitQ₁ K (MvPolynomial (ℕ ⊕ ℤ) K)) (nilWeylUnitQ₂ K (MvPolynomial (ℕ ⊕ ℤ) K))
    ((-2 : K) • (1 + nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) ^ 2))
    (fun m ↦ nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylMulX K (Sum.inl m : ℕ ⊕ ℤ)))
    (fun m ↦ ((m : K) ^ 2 * (1 - (2 : K) ^ m)) • (nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylPderiv K (Sum.inl m : ℕ ⊕ ℤ))))
    (fun k ↦ ((2 : K) * (1 - (2 : K) ^ k)) • (nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylPderiv K (Sum.inr k : ℕ ⊕ ℤ))))
    (fun k ↦ nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylMulX K (Sum.inr (-k) : ℕ ⊕ ℤ))) 0 0
    (by rw [nilWeyl_qInv_sub_one, smul_mul_smul_comm, ← val_nilWeylUnitQ₁, ← val_inv_nilWeylUnitQ₁,
      Units.inv_mul]; norm_num)
    (by rw [nilWeyl_qInv_sub_one, smul_mul_smul_comm, ← val_nilWeylUnitQ₁, ← val_inv_nilWeylUnitQ₁,
      Units.mul_inv]; norm_num)
    (fun _ _ ↦ by rw [nilWeyl_q_pow_mul_shift, shift_mul_nilWeyl_q_pow])
    (fun _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc, nilWeyl_q_pow_mul_shift,
      shift_mul_nilWeyl_q_pow])
    (fun _ _ _ _ ↦ by rw [commute_iff_lie_eq, lie_nilShiftEnd_mul_diagLiftEnd,
      commute_iff_lie_eq.mp (MvPolynomial.weylMulX_comm K _ _), diagLiftEnd_zero, mul_zero])
    (fun _ _ _ _ ↦ by rw [ring_smul_lie, ring_lie_smul, lie_nilShiftEnd_mul_diagLiftEnd,
      commute_iff_lie_eq.mp (MvPolynomial.weylPderiv_comm K _ _), diagLiftEnd_zero, mul_zero,
      smul_zero, smul_zero])
    (fun m m' _ _ ↦ by
      rw [ring_smul_lie, lie_nilShiftEnd_mul_diagLiftEnd, lie_weylPderiv_weylMulX]
      by_cases h : m = m'
      · subst h
        have hcast : (m : Module.End K (Fin 3 → NilPoly K)) = (m : K) • 1 := by
          simp [← Algebra.algebraMap_eq_smul_one]
        simp only [↓reduceIte, diagLiftEnd_one, mul_one]
        rw [mul_assoc, one_sub_nilWeyl_q_pow_prod, hcast, smul_mul_smul_comm, one_mul, ← mul_assoc,
          ← sq]
      · simp [h, show (Sum.inl m' : ℕ ⊕ ℤ) ≠ Sum.inl m from fun heq ↦ h (Sum.inl.inj heq).symm])
    (fun k m _ ↦ by
      rw [ring_smul_lie, lie_nilShiftEnd_mul_diagLiftEnd, lie_weylPderiv_weylMulX,
        one_sub_nilWeyl_q_pow_prod, ← neg_smul]
      simp only [reduceCtorEq, ↓reduceIte, diagLiftEnd_zero, mul_zero, smul_zero]
      rw [mul_smul_comm, smul_mul_assoc, nilShiftEnd_sq_mul_shift, smul_zero, smul_zero])
    (fun k m _ ↦ by
      rw [heisenbergNegMode_eq_neg_mul, mul_smul_comm, nilWeyl_q_pow_mul_shift, smul_smul,
        ring_lie_neg, ring_lie_smul, lie_nilShiftEnd_mul_diagLiftEnd,
        commute_iff_lie_eq.mp (MvPolynomial.weylPderiv_mul_weylMulX_of_ne K
          (Sum.inl_ne_inr : Sum.inl m ≠ _)).symm,
        diagLiftEnd_zero, mul_zero, smul_zero, neg_zero, one_sub_nilWeyl_q_pow_prod, ← neg_smul,
        smul_mul_assoc, nilShiftEnd_sq_mul_shift, smul_zero])
    (fun k m _ ↦ by
      rw [heisenbergNegMode_eq_neg_mul, mul_smul_comm, nilWeyl_q_pow_mul_shift, smul_smul,
        ring_lie_neg, ring_smul_lie, ring_lie_smul, lie_nilShiftEnd_mul_diagLiftEnd,
        commute_iff_lie_eq.mp (MvPolynomial.weylPderiv_comm K _ _), diagLiftEnd_zero, mul_zero,
        smul_zero, smul_zero, neg_zero, one_sub_nilWeyl_q_pow_prod, mul_assoc, mul_smul_comm,
        nilWeyl_q_pow_mul_shift, smul_smul, smul_mul_smul_comm, nilShiftEnd_sq_mul_shift,
        smul_zero])
    (fun k m _ ↦ by
      rw [lie_nilShiftEnd_mul_diagLiftEnd,
        commute_iff_lie_eq.mp (MvPolynomial.weylMulX_comm K _ _), diagLiftEnd_zero, mul_zero,
        one_sub_nilWeyl_q_pow_prod, smul_mul_assoc, nilShiftEnd_sq_mul_shift, smul_zero])
    (by exact nilWeyl_hPos_hNeg_comm)

section NilWeylRealizationSimp

variable (K)

/-- First deformation parameter $q_1$ of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_q₁ :
    (nilWeylRealization K).q₁ = nilWeylUnitQ₁ K (MvPolynomial (ℕ ⊕ ℤ) K) := rfl
/-- Second deformation parameter $q_2$ of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_q₂ :
    (nilWeylRealization K).q₂ = nilWeylUnitQ₂ K (MvPolynomial (ℕ ⊕ ℤ) K) := rfl
/-- Inverse parameter $(q_1 q_2)^{-1} - 1$ of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_qInvSubOneInv :
    (nilWeylRealization K).qInvSubOneInv =
      (-2 : K) • (1 + nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) ^ 2) := rfl
/-- Positive vertical ray generators of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_pPos (m : ℕ) :
    (nilWeylRealization K).pPos m = nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylMulX K (Sum.inl m : ℕ ⊕ ℤ)) := rfl
/-- Negative vertical ray generators of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_pNeg :
    (nilWeylRealization K).pNeg = heisenbergNegMode
      (nilWeylUnitQ₁ K (MvPolynomial (ℕ ⊕ ℤ) K) : Module.End K (Fin 3 → MvPolynomial (ℕ ⊕ ℤ) K))
      (nilWeylUnitQ₂ K (MvPolynomial (ℕ ⊕ ℤ) K) : Module.End K (Fin 3 → MvPolynomial (ℕ ⊕ ℤ) K))
      (fun m ↦ ((m : K) ^ 2 * (1 - (2 : K) ^ m)) • (nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
        diagLiftEnd (MvPolynomial.weylPderiv K (Sum.inl m : ℕ ⊕ ℤ)))) := rfl
/-- Positive horizontal column generators of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_hPos (k : ℤ) :
    (nilWeylRealization K).hPos k = ((2 : K) * (1 - (2 : K) ^ k)) •
      (nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
        diagLiftEnd (MvPolynomial.weylPderiv K (Sum.inr k : ℕ ⊕ ℤ))) := rfl
/-- Negative horizontal column generators of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_hNeg (k : ℤ) :
    (nilWeylRealization K).hNeg k = nilShiftEnd K (MvPolynomial (ℕ ⊕ ℤ) K) *
      diagLiftEnd (MvPolynomial.weylMulX K (Sum.inr (-k) : ℕ ⊕ ℤ)) := rfl
/-- Positive vertical composite sequence of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_aSeq :
    (nilWeylRealization K).aSeq = 0 := rfl
/-- Negative vertical composite sequence of `EllipticHallAlgebra.nilWeylRealization`. -/
@[simp, grind =] theorem nilWeylRealization_bSeq :
    (nilWeylRealization K).bSeq = 0 := rfl

end NilWeylRealizationSimp

variable (K) in
/-- The cube-zero nilpotent Weyl–Heisenberg operators on
$\mathrm{Fin}\, 3 \to K[X_u \mid u \in \mathbb{N} \sqcup \mathbb{Z}]$ over any
characteristic-zero field $K$ satisfy `IsTriangularRealization`. -/
theorem isTriangularRealization_nilWeyl :
    IsTriangularRealization (nilWeylRealization K).q₁ (nilWeylRealization K).q₂
      (nilWeylRealization K).qInvSubOneInv (nilWeylRealization K).pPos
      (nilWeylRealization K).pNeg (nilWeylRealization K).hPos (nilWeylRealization K).hNeg
      (nilWeylRealization K).aSeq (nilWeylRealization K).bSeq :=
  (nilWeylRealization K).isTriangularRealization

/-- In `EllipticHallAlgebra.nilWeylRealization`, the unipotent deformation parameter satisfies
$q_1 \neq 1$. -/
theorem nilWeylRealization_q₁_ne_one : (nilWeylRealization K).q₁ ≠ 1 := fun h ↦ by
  have hval : (nilWeylUnitQ₁ K (NilPoly K) : Module.End K (Fin 3 → NilPoly K)) = 1 :=
    congr_arg Units.val h
  have h1 := nilWeylUnitQ₁_pow (R := K) (M := NilPoly K) 1
  rw [pow_one, Nat.cast_one, hval] at h1
  exact nilShiftEnd_sq_ne_zero_smul (one_ne_zero : (1 : K) ≠ 0) (sub_eq_self.mp h1.symm)

/-- In `EllipticHallAlgebra.nilWeylRealization`, the scalar dilation parameter satisfies
$q_2 \neq 1$. -/
theorem nilWeylRealization_q₂_ne_one : (nilWeylRealization K).q₂ ≠ 1 := fun h ↦ by
  have h2 := congr_fun (LinearMap.congr_fun (congr_arg Units.val h) (fun _ ↦ 1)) 0
  simp only [nilWeylRealization_q₂, val_nilWeylUnitQ₂, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply] at h2
  have h3 := congr_arg MvPolynomial.constantCoeff h2; norm_num at h3

/-- In `EllipticHallAlgebra.nilWeylRealization`, the vertical commutator $[P^+_1, P^-_1]$ is
non-zero. -/
theorem nilWeylRealization_pPos_pNeg_comm_ne_zero :
    ⁅(nilWeylRealization K).pPos 1, (nilWeylRealization K).pNeg 1⁆ ≠ 0 := by
  rw [(nilWeylRealization K).pPos_pNeg_comm zero_lt_one zero_lt_one]
  simp only [↓reduceIte, Nat.cast_one, one_mul, pow_one, nilWeylRealization_q₁,
    nilWeylRealization_q₂]
  have hp := one_sub_nilWeyl_q_pow_prod (K := K) (M := NilPoly K) 1
  simp only [pow_one, Nat.cast_one, one_mul] at hp
  have hq := nilShiftEnd_sq_mul_q_zpow (K := K) (M := NilPoly K) 1
  simp only [zpow_one, Units.val_mul] at hq
  rw [hp, smul_mul_assoc, hq, smul_smul]
  exact nilShiftEnd_sq_ne_zero_smul (by norm_num)

/-- In `EllipticHallAlgebra.nilWeylRealization`, the horizontal bracket $[H^+_1, H^-_{-1}]$ is
non-zero. -/
theorem nilWeylRealization_hPos_hNeg_comm_ne_zero :
    ⁅(nilWeylRealization K).hPos 1, (nilWeylRealization K).hNeg (-1)⁆ ≠ 0 := by
  rw [(nilWeylRealization K).hPos_hNeg_comm_of_add_eq_zero (by omega)]
  simp only [nilWeylRealization_q₁, nilWeylRealization_q₂, nilWeylRealization_qInvSubOneInv]
  rw [nilWeyl_prefactor_mul_qInvSubOneInv, smul_mul_assoc,
    mul_sub (nilShiftEnd K (NilPoly K) ^ 2), mul_one, nilShiftEnd_sq_mul_q_zpow, smul_sub,
    smul_smul, ← sub_smul]
  exact nilShiftEnd_sq_ne_zero_smul (by norm_num)

variable (K) in
/-- Non-vacuity witness for `EllipticHallAlgebra.IsTriangularRealization` over any
characteristic-zero field $K$ with non-zero vertical and horizontal commutators. -/
theorem exists_isTriangularRealization :
    ∃ R : TriangularRealization (Module.End K (Fin 3 → MvPolynomial (ℕ ⊕ ℤ) K)),
      R.q₁ ≠ 1 ∧ R.q₂ ≠ 1 ∧ ⁅R.pPos 1, R.pNeg 1⁆ ≠ 0 ∧ ⁅R.hPos 1, R.hNeg (-1)⁆ ≠ 0 :=
  ⟨nilWeylRealization K, nilWeylRealization_q₁_ne_one, nilWeylRealization_q₂_ne_one,
    nilWeylRealization_pPos_pNeg_comm_ne_zero, nilWeylRealization_hPos_hNeg_comm_ne_zero⟩

end NilpotentWeylRealization

end EllipticHallAlgebra
