/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.HolomorphicC24.Defs

import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type-$0$ Finite-Order Automorphisms of the Leech Lattice VOA

Formalizes (proved under standard Lean axioms) the lifted order and type-$0$ conditions for
automorphisms $\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ of the Leech lattice vertex operator
algebra $V_\Lambda$, where $\tau \in \mathrm{O}(\Lambda)$ and $\beta \in \mathbb{Q}
\otimes_{\mathbb{Z}} \Lambda$ satisfies $\tau\beta = \beta$.

## Main definitions

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsLeechAutPowEqOne`:
  vanishing condition $\tilde{g}^m = 1$ on $V_\Lambda$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsLeechAutOrder`:
  exact lifted order $\mathrm{ord}(\tilde{g})$ on $V_\Lambda$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsLeechTypeZeroAutOrder`:
  van Ekeren--Möller--Scheithauer type-$0$ condition $\mathrm{ord}\cdot(\phi(\tau) + \tfrac{1}{2}
  \langle \beta, \beta \rangle) \in \mathbb{Z}$.

## Main results

In `PaperLib.VertexOperatorAlgebra.HolomorphicC24`:

* `isLeechAutPowEqOne_one_zero`, `isLeechAutOrder_one_zero_iff`,
  `isLeechTypeZeroAutOrder_one_zero_iff`, `isLeechAutOrder_unique`,
  `isLeechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one`,
  `isLeechTypeZeroAutOrder_conj`, `isLeechTypeZeroAutOrder_neg_zero`.

## References

* C. Dong and J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*,
  Progr. Math., vol. 112, Birkhäuser, Boston, 1993.
* B. Bakalov and V. G. Kac, *Twisted modules over lattice vertex algebras*,
  in Lie Theory and Its Applications in Physics V, World Sci. Publ., 2004, pp. 3–26.
* J. van Ekeren, S. Möller, and N. R. Scheithauer, *Construction and classification of
  holomorphic vertex operator algebras*, J. Reine Angew. Math. 759 (2020), 61–99,
  doi:10.1515/crelle-2017-0046.
-/

public section

noncomputable section

namespace PaperLib.VertexOperatorAlgebra.HolomorphicC24

open TauCeti TauCeti.IntegralLattice PaperLib.LinearAlgebra.IntegralLattice
  PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification

/-- Power-vanishing condition $\tilde{g}^m = (\hat{\tau}\exp(2\pi i \beta(0)))^m = 1$ on the Leech
lattice VOA $V_\Lambda$ for a rational vector $\beta \in \mathbb{Q} \otimes_{\mathbb{Z}} \Lambda$
fixed by $\tau \in \mathrm{O}(\Lambda)$: $d = \mathrm{ord}(\tau)$ divides $m$, and for every
$\alpha \in \Lambda$,
$$m\langle \beta, \alpha \rangle +
  \mathbf{1}_{2 \mid d}\, \frac{m / d}{2}\langle \alpha, \tau^{d/2}\alpha \rangle
  \in \mathbb{Z}.$$ -/
def IsLeechAutPowEqOne (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (m : ℕ) : Prop :=
  orderOf τ ∣ m ∧
    ∀ α ∈ leechLattice.carrier, ∃ z : ℤ,
      (z : ℚ) = (m : ℚ) * leechLattice.form β α +
        if Even (orderOf τ) then
          (((m / orderOf τ : ℕ) : ℚ) / 2) *
            leechLattice.form α ((τ ^ (orderOf τ / 2)) α)
        else 0

/-- Definitional expansion of `IsLeechAutPowEqOne`. -/
theorem isLeechAutPowEqOne_iff (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (m : ℕ) :
    IsLeechAutPowEqOne τ β m ↔
      orderOf τ ∣ m ∧
        ∀ α ∈ leechLattice.carrier, ∃ z : ℤ,
          (z : ℚ) = (m : ℚ) * leechLattice.form β α +
            if Even (orderOf τ) then
              (((m / orderOf τ : ℕ) : ℚ) / 2) *
                leechLattice.form α ((τ ^ (orderOf τ / 2)) α)
            else 0 :=
  Iff.rfl

/-- Exact order `ord` of the lifted Leech automorphism $\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$
on $V_\Lambda$ for a $\tau$-fixed rational vector $\beta$. -/
def IsLeechAutOrder (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (ord : ℕ) : Prop :=
  0 < ord ∧ IsLeechAutPowEqOne τ β ord ∧
    ∀ m : ℕ, 0 < m → IsLeechAutPowEqOne τ β m → ord ∣ m

/-- Definitional expansion of `IsLeechAutOrder`. -/
theorem isLeechAutOrder_iff (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (ord : ℕ) :
    IsLeechAutOrder τ β ord ↔
      0 < ord ∧ IsLeechAutPowEqOne τ β ord ∧
        ∀ m : ℕ, 0 < m → IsLeechAutPowEqOne τ β m → ord ∣ m :=
  Iff.rfl

/-- A triple `(τ, β, ord)` defines a **type-`0` finite-order automorphism**
$\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ of $V_\Lambda$ of order `ord` when
$\tau\beta = \beta$, $\tilde{g}$ has exact order `ord` on $V_\Lambda$, and its twisted vacuum
conformal weight satisfies
$\mathrm{ord}\cdot(\phi(\tau) + \tfrac{1}{2}\langle \beta, \beta \rangle) \in \mathbb{Z}$
(van Ekeren--Möller--Scheithauer 2020). -/
def IsLeechTypeZeroAutOrder (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (ord : ℕ) : Prop :=
  τ β = β ∧ IsLeechAutOrder τ β ord ∧
    ∃ s : FrameShape, MatchesLeechIsometry s τ ∧
      ∃ k : ℤ, (ord : ℚ) * (s.twistedWeight + leechLattice.form β β / 2) = (k : ℚ)

/-- Definitional expansion of `IsLeechTypeZeroAutOrder`. -/
theorem isLeechTypeZeroAutOrder_iff (τ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (ord : ℕ) :
    IsLeechTypeZeroAutOrder τ β ord ↔
      τ β = β ∧ IsLeechAutOrder τ β ord ∧
        ∃ s : FrameShape, MatchesLeechIsometry s τ ∧
          ∃ k : ℤ, (ord : ℚ) * (s.twistedWeight + leechLattice.form β β / 2) = (k : ℚ) :=
  Iff.rfl

theorem IsLeechTypeZeroAutOrder.fix {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) : τ β = β :=
  h.1

theorem IsLeechTypeZeroAutOrder.autOrder {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) : IsLeechAutOrder τ β ord :=
  h.2.1

theorem IsLeechTypeZeroAutOrder.order_pos {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) : 0 < ord :=
  h.2.1.1

theorem IsLeechTypeZeroAutOrder.orderOf_dvd {τ : Isometry leechLattice leechLattice}
    {β : Fin 24 → ℚ} {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) : orderOf τ ∣ ord :=
  h.2.1.2.1.1

/-- Base-case identity under standard Lean axioms: for `(τ, β) = (1, 0)`, every natural power $m$
satisfies `IsLeechAutPowEqOne 1 0 m`. -/
@[simp]
theorem isLeechAutPowEqOne_one_zero (m : ℕ) :
    IsLeechAutPowEqOne (1 : Isometry leechLattice leechLattice) 0 m := by
  rw [IsLeechAutPowEqOne, orderOf_one]
  refine ⟨one_dvd m, fun α _ ↦ ⟨0, ?_⟩⟩
  simp

/-- Base-case identity under standard Lean axioms: the trivial Leech automorphism `(1, 0)` has
order `ord` if and only if `ord = 1`. -/
@[simp]
theorem isLeechAutOrder_one_zero_iff (ord : ℕ) :
    IsLeechAutOrder (1 : Isometry leechLattice leechLattice) 0 ord ↔ ord = 1 := by
  refine ⟨fun h ↦ Nat.dvd_one.mp (h.2.2 1 one_pos (isLeechAutPowEqOne_one_zero 1)), ?_⟩
  rintro rfl
  exact ⟨one_pos, isLeechAutPowEqOne_one_zero 1, fun m _ _ ↦ one_dvd m⟩

/-- Base-case witness under standard Lean axioms: `(τ, β, ord)` for `(1, 0)` is type-`0` if and
only if `ord = 1`. -/
@[simp]
theorem isLeechTypeZeroAutOrder_one_zero_iff (ord : ℕ) :
    IsLeechTypeZeroAutOrder (1 : Isometry leechLattice leechLattice) 0 ord ↔ ord = 1 := by
  refine ⟨fun h ↦ (isLeechAutOrder_one_zero_iff ord).mp h.2.1, ?_⟩
  rintro rfl
  obtain ⟨hm, _⟩ := one_matchesLeechIsometry_identity
  refine ⟨Isometry.one_apply 0, (isLeechAutOrder_one_zero_iff 1).mpr rfl,
    FrameShape.ofList [(1, 24)] (by decide), hm, 0, ?_⟩
  rw [FrameShape.twistedWeight_def]
  have hzero :
      ∑ k ∈ (FrameShape.ofList [(1, 24)] (by decide)).exp.support,
        ((FrameShape.ofList [(1, 24)] (by decide)).exp k : ℚ) *
          (((k : ℚ) ^ 2 - 1) / (k : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem : k ∈ (Finsupp.single (1 : ℕ) (24 : ℤ)).support := by
      simpa [FrameShape.ofList_exp] using hk
    have hk1 : k = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hk_mem)
    subst hk1
    norm_num
  rw [hzero, leechLattice.form.zero_left]
  norm_num

/-- Under standard Lean axioms, uniqueness of the automorphism order `ord` in `IsLeechAutOrder τ β
ord`. -/
theorem isLeechAutOrder_unique {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {n₁ n₂ : ℕ} (h₁ : IsLeechAutOrder τ β n₁) (h₂ : IsLeechAutOrder τ β n₂) : n₁ = n₂ :=
  Nat.dvd_antisymm (h₁.2.2 n₂ h₂.1 h₂.2.1) (h₂.2.2 n₁ h₁.1 h₁.2.1)

/-- Under standard Lean axioms, type-`0` criterion: whenever $\tau\beta = \beta$, $\tilde{g}$ has
order `ord`, and $\phi(\tau) = 1 - 1/\ell$ with $\langle \beta, \beta \rangle = 2/\ell$, the
total twisted conformal weight $\phi(\tau) + \tfrac{1}{2}\langle \beta, \beta \rangle$ equals
$1 \in \mathbb{Z}$, so `(τ, β, ord)` is automatically of type `0`. -/
theorem isLeechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one
    {τ : Isometry leechLattice leechLattice} {s : FrameShape} {β : Fin 24 → ℚ} {ℓ ord : ℕ}
    (hfix : τ β = β) (hord : IsLeechAutOrder τ β ord) (hm : MatchesLeechIsometry s τ)
    (hℓ : 0 < ℓ) (hw : s.twistedWeight = 1 - 1 / (ℓ : ℚ))
    (hβ : leechLattice.form β β = 2 / (ℓ : ℚ)) :
    IsLeechTypeZeroAutOrder τ β ord := by
  refine ⟨hfix, hord, s, hm, (ord : ℤ), ?_⟩
  have hne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [hw, hβ, Int.cast_natCast]
  field_simp [hne]
  ring

private lemma orderOf_conj_eq {G : Type*} [Group G] (σ τ : G) :
    orderOf (σ * τ * σ⁻¹) = orderOf τ := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  · rw [orderOf_dvd_iff_pow_eq_one]
    have h := pow_orderOf_eq_one (σ * τ * σ⁻¹)
    rw [conj_pow] at h
    calc τ ^ orderOf (σ * τ * σ⁻¹)
        = σ⁻¹ * (σ * τ ^ orderOf (σ * τ * σ⁻¹) * σ⁻¹) * σ := by group
      _ = σ⁻¹ * 1 * σ := by rw [h]
      _ = 1 := by group

private lemma isLeechAutPowEqOne_conj_iff (τ σ : Isometry leechLattice leechLattice)
    (β : Fin 24 → ℚ) (m : ℕ) :
    IsLeechAutPowEqOne (σ * τ * σ⁻¹) (σ β) m ↔ IsLeechAutPowEqOne τ β m := by
  have hcheck : ∀ τ₁ σ₁ : Isometry leechLattice leechLattice, ∀ β₁ : Fin 24 → ℚ,
      IsLeechAutPowEqOne τ₁ β₁ m →
      IsLeechAutPowEqOne (σ₁ * τ₁ * σ₁⁻¹) (σ₁ β₁) m := by
    intro τ₁ σ₁ β₁ ⟨hdvd, hmem⟩
    refine ⟨by rw [orderOf_conj_eq]; exact hdvd, fun α hα ↦ ?_⟩
    have hα' : σ₁⁻¹ α ∈ leechLattice.carrier := (Isometry.apply_mem_carrier_iff σ₁⁻¹ α).mpr hα
    obtain ⟨z, hz⟩ := hmem (σ₁⁻¹ α) hα'
    refine ⟨z, ?_⟩
    have hform1 : leechLattice.form (σ₁ β₁) α = leechLattice.form β₁ (σ₁⁻¹ α) := by
      have hmap := σ₁.map_app β₁ (σ₁⁻¹ α)
      rw [Isometry.inv_apply, σ₁.apply_symm_apply α] at hmap
      rw [Isometry.inv_apply]
      exact hmap
    have hform2 :
        leechLattice.form α (((σ₁ * τ₁ * σ₁⁻¹) ^ (orderOf (σ₁ * τ₁ * σ₁⁻¹) / 2)) α) =
          leechLattice.form (σ₁⁻¹ α) ((τ₁ ^ (orderOf τ₁ / 2)) (σ₁⁻¹ α)) := by
      rw [orderOf_conj_eq, conj_pow, Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply]
      have hleft := σ₁.map_app (σ₁.symm α) ((τ₁ ^ (orderOf τ₁ / 2)) (σ₁.symm α))
      rw [σ₁.apply_symm_apply α] at hleft
      exact hleft
    rw [hform1, hform2, orderOf_conj_eq]
    exact hz
  refine ⟨fun h ↦ ?_, hcheck τ σ β⟩
  have h1 := hcheck (σ * τ * σ⁻¹) σ⁻¹ (σ β) h
  have hτ' : σ⁻¹ * (σ * τ * σ⁻¹) * (σ⁻¹)⁻¹ = τ := by group
  have hβ' : σ⁻¹ (σ β) = β := by rw [Isometry.inv_apply, σ.symm_apply_apply]
  rwa [hτ', hβ'] at h1

/-- Under standard Lean axioms, conjugating `(τ, β)` by `σ : Isometry leechLattice leechLattice`
preserves `IsLeechTypeZeroAutOrder`. -/
theorem isLeechTypeZeroAutOrder_conj {τ σ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) :
    IsLeechTypeZeroAutOrder (σ * τ * σ⁻¹) (σ β) ord := by
  obtain ⟨hfix, ⟨hpos, hpow, hmin⟩, s, hm, k, hk⟩ := h
  refine ⟨?_, ⟨hpos, (isLeechAutPowEqOne_conj_iff τ σ β ord).mpr hpow, fun m hm0 hm1 ↦ ?_⟩,
    s, ?_, k, ?_⟩
  · rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply, σ.symm_apply_apply, hfix]
  · exact hmin m hm0 ((isLeechAutPowEqOne_conj_iff τ σ β m).mp hm1)
  · rw [matchesLeechIsometry_def]
    intro m hm0
    have htr :
        LinearMap.trace ℚ (Fin 24 → ℚ)
            ((((σ * τ * σ⁻¹) ^ m : Isometry leechLattice leechLattice) :
              (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) =
          LinearMap.trace ℚ (Fin 24 → ℚ)
            (((τ ^ m : Isometry leechLattice leechLattice) :
              (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) := by
      have hconj :
          (((σ * τ * σ⁻¹) ^ m : Isometry leechLattice leechLattice) :
            (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap =
            (σ : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap *
              (((τ ^ m : Isometry leechLattice leechLattice) :
                (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap *
                (σ.symm : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) := by
        apply LinearMap.ext
        intro x
        rw [conj_pow]
        simp only [mul_apply_eq_comp, LinearEquiv.coe_coe]
        change (σ * τ ^ m * σ⁻¹) x = σ ((τ ^ m) (σ.symm x))
        rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply]
      rw [hconj, LinearMap.trace_mul_comm, mul_assoc]
      have hcomp :
          (σ.symm : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap *
            (σ : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap = 1 := by
        apply LinearMap.ext
        intro x
        simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, one_apply_eq_self]
        exact σ.symm_apply_apply x
      rw [hcomp, mul_one]
    rw [htr]
    exact (matchesLeechIsometry_def s τ).mp hm m hm0
  · rw [σ.map_app]
    exact hk

/-- Under standard Lean axioms, `(Isometry.neg leechLattice, 0, 2)` is a type-`0` automorphism of
$V_\Lambda$ with matching frame shape `1^{-24} 2^{24}`. -/
theorem isLeechTypeZeroAutOrder_neg_zero :
    IsLeechTypeZeroAutOrder (Isometry.neg leechLattice) 0 2 := by
  let τ := Isometry.neg leechLattice
  have hsq : τ ^ 2 = 1 := by
    rw [sq]
    exact Isometry.neg_mul_neg leechLattice
  have hne1 : τ ≠ 1 := by
    intro h1
    obtain ⟨⟨x, _⟩, ⟨y, _⟩, hxy⟩ := (inferInstance : Nontrivial leechLattice.carrier).exists_pair_ne
    have hxy' : x ≠ y := fun h ↦ hxy (Subtype.ext h)
    have hneg_eq : ∀ v : Fin 24 → ℚ, -v = v := fun v ↦ by
      have hv := congrArg (fun (f : Isometry leechLattice leechLattice) ↦ f v) h1
      simpa [τ] using hv
    have hx0 : x = 0 := by
      have := hneg_eq x
      rw [neg_eq_iff_add_eq_zero, ← two_smul ℚ x, smul_eq_zero] at this
      exact this.resolve_left (by norm_num)
    have hy0 : y = 0 := by
      have := hneg_eq y
      rw [neg_eq_iff_add_eq_zero, ← two_smul ℚ y, smul_eq_zero] at this
      exact this.resolve_left (by norm_num)
    exact hxy' (hx0.trans hy0.symm)
  have hord : orderOf τ = 2 := orderOf_eq_prime hsq hne1
  have hpow2 : IsLeechAutPowEqOne τ 0 2 := by
    rw [IsLeechAutPowEqOne, hord]
    refine ⟨dvd_refl 2, fun α hα ↦ ?_⟩
    obtain ⟨z, hz⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨α, hα⟩
    refine ⟨-z, ?_⟩
    have hτ1 : (τ ^ (2 / 2 : ℕ)) α = -α := by simp [τ]
    have hq : leechLattice.form α α = 2 * (z : ℚ) := by
      simpa [norm_apply] using hz
    rw [hτ1, leechLattice.form.zero_left, mul_zero, zero_add,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : Even 2) h),
      Nat.div_self (by decide : 0 < 2), Nat.cast_one, leechLattice.form.neg_right, hq]
    push_cast
    ring
  have haut : IsLeechAutOrder τ 0 2 := by
    refine ⟨by decide, hpow2, fun m _hm0 hm ↦ ?_⟩
    rw [← hord]
    exact hm.1
  let s := FrameShape.ofList [(1, -24), (2, 24)] (by decide)
  have hmatch : MatchesLeechIsometry s τ := by
    rw [matchesLeechIsometry_def]
    intro m _hm
    have hlin :
        ∀ k : ℕ, (((τ ^ k : Isometry leechLattice leechLattice) :
            (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) =
          if Even k then LinearMap.id else -LinearMap.id := by
      intro k
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hk2 : k = 2 * r := by omega
        have hpow_even : τ ^ k = 1 := by rw [hk2, pow_mul, hsq, one_pow]
        have heven : Even k := ⟨r, hr⟩
        simp only [heven, ↓reduceIte, hpow_even]
        ext x i; simp
      · have hk2 : k = 2 * r + 1 := hr
        have hpow_odd : τ ^ k = τ := by rw [hk2, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
        have hneven : ¬ Even k := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
        simp only [hneven, ↓reduceIte, hpow_odd]
        ext x i; simp [τ]
    have hsupp : s.exp.support = ({1, 2} : Finset ℕ) := by
      ext k
      simp only [s, FrameShape.ofList_exp, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : 1 = k <;> by_cases h2 : 2 = k <;> simp [h1, h2]
      · omega
      · omega
    have hval1 : s.exp 1 = -24 := by simp [s]
    have hval2 : s.exp 2 = 24 := by simp [s]
    rw [hlin m, hsupp, Finset.sum_pair (by decide)]
    rcases Nat.even_or_odd m with he | ho
    · have hd2 : 2 ∣ m := even_iff_two_dvd.mp he
      simp only [he, ↓reduceIte, LinearMap.trace_id, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, one_dvd, hd2, hval1, hval2]
      norm_num
    · have hne : ¬ Even m := (Nat.not_even_iff_odd).mpr ho
      have hnd2 : ¬ (2 ∣ m) := mt even_iff_two_dvd.mpr hne
      simp only [hne, ↓reduceIte, LinearMap.map_neg, LinearMap.trace_id,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, one_dvd, hnd2, hval1]
      norm_num
  refine ⟨map_zero τ, haut, s, hmatch, 3, ?_⟩
  have htw : s.twistedWeight = (3 / 2 : ℚ) := by
    rw [FrameShape.twistedWeight_def]
    have hsupp : s.exp.support = ({1, 2} : Finset ℕ) := by
      ext k
      simp only [s, FrameShape.ofList_exp, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : 1 = k <;> by_cases h2 : 2 = k <;> simp [h1, h2]
      · omega
      · omega
    rw [hsupp, Finset.sum_pair (by decide)]
    have hval1 : s.exp 1 = -24 := by simp [s]
    have hval2 : s.exp 2 = 24 := by simp [s]
    rw [hval1, hval2]
    norm_num
  rw [htw, leechLattice.form.zero_left]
  norm_num

end PaperLib.VertexOperatorAlgebra.HolomorphicC24
