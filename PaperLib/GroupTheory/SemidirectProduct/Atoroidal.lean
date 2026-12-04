/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.GroupTheory.SemidirectProduct.MappingTorus

import PaperLib.GroupTheory.FreeGroup.SchottkyGrowth
import PaperLib.GroupTheory.FreeGroup.SchreierRank
import PaperLib.GroupTheory.SemidirectProduct.Rank
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Atoroidal Automorphisms and Power Subgroups of Free-by-Cyclic Groups

This module develops the theory of atoroidal automorphisms and outer automorphisms
(`PaperLib.MulAut.IsAtoroidal`, `PaperLib.MulAut.OutAut.IsAtoroidal`), outer-automorphism
invariance and finite-index power subgroups of free-by-cyclic groups
(`PaperLib.FreeByCyclic.mulEquivOfOutAutEq`, `PaperLib.FreeByCyclic.zpowSubgroup`), the concrete
Fibonacci hyperbolic toral automorphism on `Multiplicative (ℤ × ℤ)`, and the low-rank
classification (`d = 0, 1` vs `d ≥ 2`) and non-elementary hyperbolicity of word-hyperbolic
free-by-cyclic groups. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MulAut.IsAtoroidal`: predicate asserting that no positive power `Φ ^ n` (`n > 0`) maps
  a nontrivial element `w ≠ 1` to a conjugate `g * w * g⁻¹`.
- `PaperLib.MulAut.OutAut.IsAtoroidal`: induced atoroidality predicate on `MulAut.OutAut G`.
- `PaperLib.MulAut.fibAut`: the Fibonacci hyperbolic toral automorphism `(a, b) ↦ (b, a + b)` on
  `Multiplicative (ℤ × ℤ)`.
- `PaperLib.FreeByCyclic.mulEquivOfEqConj`, `PaperLib.FreeByCyclic.mulEquivOfOutAutEq`:
  isomorphisms `FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂` for inner-equivalent automorphisms.
- `PaperLib.FreeByCyclic.zpowSubgroup`, `PaperLib.FreeByCyclic.zpowSubgroupZeroMulEquiv`,
  `PaperLib.FreeByCyclic.zpowSubgroupMulEquiv`, `PaperLib.FreeByCyclic.mulEquivNegZpow`:
  power subgroups of `FreeByCyclic G Φ` and their canonical identifications with `G` and
  `FreeByCyclic G (Φ ^ k)`.
- `PaperLib.FreeByCyclic.mulEquivMultiplicativeIntOfSubsingleton`,
  `PaperLib.FreeByCyclic.mulEquivOfSubsingleton`,
  `PaperLib.FreeByCyclic.zpowSubgroupMulEquivOfSubsingleton`: canonical isomorphisms over a
  subsingleton base group.

## Main results

- `PaperLib.MulAut.isAtoroidal_iff_zpow`, `PaperLib.MulAut.IsAtoroidal.inv`,
  `PaperLib.MulAut.IsAtoroidal.zpow`, `PaperLib.MulAut.not_isAtoroidal_one`,
  `PaperLib.MulAut.isAtoroidal_iff_of_outAutMk_eq`, `PaperLib.MulAut.isAtoroidal_conj_mul_iff`,
  `PaperLib.MulAut.isAtoroidal_mul_conj_iff`, `PaperLib.MulAut.OutAut.isAtoroidal_iff_zpow`,
  `PaperLib.MulAut.OutAut.IsAtoroidal.inv`, `PaperLib.MulAut.OutAut.IsAtoroidal.zpow`,
  `PaperLib.MulAut.OutAut.not_isAtoroidal_one`: invariance of atoroidality under inversion,
  nonzero integer powers, and inner cosets.
- `PaperLib.MulAut.isAtoroidal_fibAut`, `PaperLib.MulAut.isAtoroidal_outAutMk_fibAut`:
  atoroidality of the Fibonacci toral automorphism `fibAut` and its outer class.
- `PaperLib.FreeByCyclic.index_zpowSubgroup`, `PaperLib.FreeByCyclic.finiteIndex_zpowSubgroup_iff`:
  index `k.natAbs` and finite-index characterization (`k ≠ 0`) of `zpowSubgroup G Φ k`.
- `PaperLib.MulAut.isAtoroidal_of_subsingleton`,
  `PaperLib.MulAut.not_isAtoroidal_freeGroup_fin_one`,
  `PaperLib.MulAut.OutAut.not_exists_isAtoroidal_freeGroup_fin_one`: rank `0` and rank `1`
  classification of atoroidal automorphisms.
- `PaperLib.FreeByCyclic.isWordHyperbolicGroup_of_subsingleton`,
  `PaperLib.FreeByCyclic.isWordHyperbolicGroup_freeGroup_fin_zero`,
  `PaperLib.FreeByCyclic.not_isWordHyperbolicGroup_freeGroup_one`,
  `PaperLib.FreeByCyclic.isEmpty_mulEquiv_freeGroup`,
  `PaperLib.FreeByCyclic.isNonElementaryHyperbolic_of_isWordHyperbolicGroup`: hyperbolicity at
  rank `0`, non-hyperbolicity for trivial monodromy in rank `d ≥ 1`, non-isomorphism with `F_d`
  for `d ≥ 2`, and non-elementary Gromov hyperbolicity of hyperbolic free-by-cyclic groups at
  rank `d ≥ 2`.

## References

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften, vol. 319, Springer-Verlag, Berlin, 1999,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete, vol. 89, Springer-Verlag, Berlin, 1977, ISBN 3-540-07642-5.
- Mladen Bestvina and Mark Feighn, *A combination theorem for negatively curved groups*,
  J. Differential Geom. 35 (1992), no. 1, 85–101, doi:10.4310/jdg/1214447806.
- Peter Brinkmann, *Hyperbolic automorphisms of free groups*, Geom. Funct. Anal. 10 (2000),
  no. 5, 1071–1089, doi:10.1007/pl00001647.
- Oleg Bogopolski, Armando Martino, Olga Maslakova, and Enric Ventura, *The conjugacy problem is
  solvable in free-by-cyclic groups*, Bull. London Math. Soc. 38 (2006), no. 5, 787–794,
  doi:10.1112/s0024609306018674.
- Mark Hagen and Daniel T. Wise, *Cubulating hyperbolic free-by-cyclic groups: the general case*,
  Geom. Funct. Anal. 25 (2015), no. 1, 134–179, doi:10.1007/s00039-015-0314-y.

## Tags

atoroidal automorphism, outer automorphism, free-by-cyclic group, mapping torus, word hyperbolic
-/

public section

/-! ### Section 1: Atoroidal Automorphisms and Outer Automorphisms -/

namespace PaperLib.MulAut

open _root_.MulAut

section AtoroidalAutomorphisms

variable {G : Type*} [Group G]

/-- An automorphism `Φ : MulAut G` is atoroidal if no nontrivial element `w ≠ 1` is mapped to a
conjugate `g * w * g⁻¹` by any positive power `Φ ^ n` (`n > 0`). -/
def IsAtoroidal (Φ : _root_.MulAut G) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (g w : G), w ≠ 1 → (Φ ^ n) w ≠ g * w * g⁻¹

/-- Definitional unfolding of `PaperLib.MulAut.IsAtoroidal`. -/
theorem isAtoroidal_def (Φ : _root_.MulAut G) :
    IsAtoroidal Φ =
      (∀ (n : ℕ), 0 < n → ∀ (g w : G), w ≠ 1 → (Φ ^ n) w ≠ g * w * g⁻¹) := by rfl

/-- Characterization of `PaperLib.MulAut.IsAtoroidal`. -/
@[grind =]
theorem isAtoroidal_iff (Φ : _root_.MulAut G) :
    IsAtoroidal Φ ↔
      ∀ (n : ℕ), 0 < n → ∀ (g w : G), w ≠ 1 → (Φ ^ n) w ≠ g * w * g⁻¹ := by rfl

/-- Characterization of `PaperLib.MulAut.IsAtoroidal` over all nonzero integer powers
`k ≠ 0`. -/
theorem isAtoroidal_iff_zpow (Φ : _root_.MulAut G) :
    IsAtoroidal Φ ↔
      ∀ (k : ℤ), k ≠ 0 → ∀ (g w : G), w ≠ 1 → (Φ ^ k) w ≠ g * w * g⁻¹ := by
  constructor
  · intro h k hk g w hw heq
    rcases lt_or_gt_of_ne hk with _ | hpos
    · let u : G := (Φ ^ k) w
      have hu_ne : u ≠ 1 := fun hu ↦ hw ((Φ ^ k).injective (hu.trans (map_one _).symm))
      have hstep : (Φ ^ k.natAbs) u = w := by
        dsimp only [u]
        rw [← zpow_natCast, ← _root_.MulAut.mul_apply, ← zpow_add,
          show (k.natAbs : ℤ) + k = 0 by omega, zpow_zero, _root_.MulAut.one_apply]
      exact h k.natAbs (Int.natAbs_pos.mpr hk) g⁻¹ u hu_ne
        (by rw [hstep]; dsimp only [u]; rw [heq]; group)
    · exact h k.natAbs (Int.natAbs_pos.mpr hk) g w hw
        (by rwa [← zpow_natCast, Int.natAbs_of_nonneg hpos.le])
  · intro h n hn g w hw
    simpa [zpow_natCast] using h (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne') g w hw

/-- The inverse of an atoroidal automorphism is atoroidal. -/
theorem IsAtoroidal.inv {Φ : _root_.MulAut G} (hΦ : IsAtoroidal Φ) : IsAtoroidal Φ⁻¹ := by
  rw [isAtoroidal_iff]; intro n hn g w hw
  simpa [inv_zpow, zpow_neg, zpow_natCast] using
    (isAtoroidal_iff_zpow Φ).mp hΦ (-(n : ℤ)) (by omega) g w hw

/-- Every nonzero integer power `Φ ^ k` (`k ≠ 0`) of an atoroidal automorphism is atoroidal. -/
theorem IsAtoroidal.zpow {Φ : _root_.MulAut G} (hΦ : IsAtoroidal Φ) {k : ℤ} (hk : k ≠ 0) :
    IsAtoroidal (Φ ^ k) := by
  rw [isAtoroidal_iff_zpow]; intro m hm g w hw; rw [← zpow_mul]
  exact (isAtoroidal_iff_zpow Φ).mp hΦ (k * m) (mul_ne_zero hk hm) g w hw

/-- On any nontrivial group, the identity automorphism is not atoroidal. -/
theorem not_isAtoroidal_one [Nontrivial G] : ¬ IsAtoroidal (1 : _root_.MulAut G) := by
  obtain ⟨w, hw⟩ := exists_ne (1 : G)
  exact fun h ↦ h 1 Nat.one_pos 1 w hw (by simp)

/-- Automorphisms with equal image in `MulAut.OutAut G` are simultaneously atoroidal. -/
theorem isAtoroidal_iff_of_outAutMk_eq {Φ₁ Φ₂ : _root_.MulAut G}
    (h : outAutMk G Φ₁ = outAutMk G Φ₂) : IsAtoroidal Φ₁ ↔ IsAtoroidal Φ₂ := by
  have half : ∀ {Ψ₁ Ψ₂ : _root_.MulAut G}, outAutMk G Ψ₁ = outAutMk G Ψ₂ →
      IsAtoroidal Ψ₁ → IsAtoroidal Ψ₂ := by
    intro Ψ₁ Ψ₂ heq hΨ₁ n hn g w hw hconj
    obtain ⟨u, hu⟩ := outAutMk_eq_iff.mp
      (by rw [map_pow, map_pow, heq] : outAutMk G (Ψ₁ ^ n) = outAutMk G (Ψ₂ ^ n))
    have hconj₁ : (Ψ₁ ^ n) w = (u⁻¹ * g) * w * (u⁻¹ * g)⁻¹ := by
      have huw := hu w; rw [hconj] at huw
      calc (Ψ₁ ^ n) w = u⁻¹ * (u * (Ψ₁ ^ n) w * u⁻¹) * u := by group
        _ = u⁻¹ * (g * w * g⁻¹) * u := by rw [← huw]
        _ = (u⁻¹ * g) * w * (u⁻¹ * g)⁻¹ := by group
    exact hΨ₁ n hn (u⁻¹ * g) w hw hconj₁
  exact ⟨half h, half h.symm⟩

/-- Left multiplication by an inner automorphism preserves `PaperLib.MulAut.IsAtoroidal`. -/
theorem isAtoroidal_conj_mul_iff (u : G) (Φ : _root_.MulAut G) :
    IsAtoroidal (_root_.MulAut.conj u * Φ) ↔ IsAtoroidal Φ :=
  isAtoroidal_iff_of_outAutMk_eq (by rw [map_mul, outAutMk_conj, one_mul])

/-- Right multiplication by an inner automorphism preserves `PaperLib.MulAut.IsAtoroidal`. -/
theorem isAtoroidal_mul_conj_iff (Φ : _root_.MulAut G) (u : G) :
    IsAtoroidal (Φ * _root_.MulAut.conj u) ↔ IsAtoroidal Φ :=
  isAtoroidal_iff_of_outAutMk_eq (by rw [map_mul, outAutMk_conj, mul_one])

end AtoroidalAutomorphisms

namespace OutAut

variable {G : Type*} [Group G]

/-- An outer automorphism `φ : MulAut.OutAut G` is atoroidal if its representative automorphisms
are atoroidal in `MulAut G`. -/
def IsAtoroidal (φ : _root_.MulAut.OutAut G) : Prop :=
  Quotient.liftOn φ PaperLib.MulAut.IsAtoroidal fun _ _ h ↦
    propext (PaperLib.MulAut.isAtoroidal_iff_of_outAutMk_eq (Quotient.sound h))

/-- Definitional unfolding of `PaperLib.MulAut.OutAut.IsAtoroidal`. -/
theorem isAtoroidal_def (φ : _root_.MulAut.OutAut G) :
    IsAtoroidal φ = Quotient.liftOn φ PaperLib.MulAut.IsAtoroidal
      (fun _ _ h ↦
        propext (PaperLib.MulAut.isAtoroidal_iff_of_outAutMk_eq (Quotient.sound h))) := by rfl

/-- An outer automorphism class `[Φ]` is atoroidal iff `Φ` is atoroidal. -/
@[simp, grind =]
theorem isAtoroidal_mk (Φ : _root_.MulAut G) :
    IsAtoroidal (QuotientGroup.mk Φ : _root_.MulAut.OutAut G) ↔
      PaperLib.MulAut.IsAtoroidal Φ := by rfl

/-- `MulAut.outAutMk G Φ` is atoroidal iff `Φ` is atoroidal. -/
@[grind =]
theorem isAtoroidal_outAutMk (Φ : _root_.MulAut G) :
    IsAtoroidal (_root_.MulAut.outAutMk G Φ) ↔ PaperLib.MulAut.IsAtoroidal Φ := by rfl

/-- Characterization of `PaperLib.MulAut.OutAut.IsAtoroidal` via integer powers. -/
theorem isAtoroidal_iff_zpow (φ : _root_.MulAut.OutAut G) :
    IsAtoroidal φ ↔ ∃ Φ : _root_.MulAut G, _root_.MulAut.outAutMk G Φ = φ ∧
      ∀ (k : ℤ), k ≠ 0 → ∀ (g w : G), w ≠ 1 → (Φ ^ k) w ≠ g * w * g⁻¹ := by
  rcases _root_.MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
  rw [isAtoroidal_outAutMk, PaperLib.MulAut.isAtoroidal_iff_zpow]
  exact ⟨fun h ↦ ⟨Φ, rfl, h⟩, fun ⟨Ψ, hΨ, h⟩ ↦ (PaperLib.MulAut.isAtoroidal_iff_zpow Φ).mp
    ((PaperLib.MulAut.isAtoroidal_iff_of_outAutMk_eq hΨ).mp
      ((PaperLib.MulAut.isAtoroidal_iff_zpow Ψ).mpr h))⟩

/-- The inverse of an atoroidal outer automorphism is atoroidal. -/
theorem IsAtoroidal.inv {φ : _root_.MulAut.OutAut G} (hφ : IsAtoroidal φ) : IsAtoroidal φ⁻¹ := by
  rcases _root_.MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
  rw [← map_inv, isAtoroidal_outAutMk]
  exact ((isAtoroidal_outAutMk Φ).mp hφ).inv

/-- Every nonzero integer power `φ ^ k` (`k ≠ 0`) of an atoroidal outer automorphism is
atoroidal. -/
theorem IsAtoroidal.zpow {φ : _root_.MulAut.OutAut G} (hφ : IsAtoroidal φ) {k : ℤ}
    (hk : k ≠ 0) : IsAtoroidal (φ ^ k) := by
  rcases _root_.MulAut.outAutMk_surjective G φ with ⟨Φ, rfl⟩
  rw [← map_zpow, isAtoroidal_outAutMk]
  exact ((isAtoroidal_outAutMk Φ).mp hφ).zpow hk

/-- On any nontrivial group, the identity outer automorphism is not atoroidal. -/
theorem not_isAtoroidal_one [Nontrivial G] : ¬ IsAtoroidal (1 : _root_.MulAut.OutAut G) := by
  rw [← map_one (_root_.MulAut.outAutMk G), isAtoroidal_outAutMk]
  exact PaperLib.MulAut.not_isAtoroidal_one

end OutAut

section AtoroidalWitnesses

private def fibStep : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => let p := fibStep n; (p.2, p.1 + p.2)

/-- The Fibonacci hyperbolic toral automorphism `(a, b) ↦ (b, a + b)` on
`Multiplicative (ℤ × ℤ)`. -/
def fibAut : _root_.MulAut (Multiplicative (ℤ × ℤ)) where
  toFun x := let p := Multiplicative.toAdd x; Multiplicative.ofAdd (p.2, p.1 + p.2)
  invFun y := let q := Multiplicative.toAdd y; Multiplicative.ofAdd (q.2 - q.1, q.1)
  left_inv x := by rcases Multiplicative.ofAdd.surjective x with ⟨⟨_, _⟩, rfl⟩; simp
  right_inv y := by rcases Multiplicative.ofAdd.surjective y with ⟨⟨_, _⟩, rfl⟩; simp
  map_mul' x y := by
    rcases Multiplicative.ofAdd.surjective x with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases Multiplicative.ofAdd.surjective y with ⟨⟨a₂, b₂⟩, rfl⟩
    apply Multiplicative.toAdd.injective; exact Prod.ext rfl (by dsimp; ring)

/-- Forward evaluation of `PaperLib.MulAut.fibAut` on `Multiplicative.ofAdd (a, b)`. -/
@[simp, grind =]
theorem fibAut_apply (a b : ℤ) :
    fibAut (Multiplicative.ofAdd (a, b)) = Multiplicative.ofAdd (b, a + b) := by rfl

/-- Inverse evaluation of `PaperLib.MulAut.fibAut` on `Multiplicative.ofAdd (a, b)`. -/
@[simp, grind =]
theorem fibAut_symm_apply (a b : ℤ) :
    fibAut.symm (Multiplicative.ofAdd (a, b)) = Multiplicative.ofAdd (b - a, a) := by rfl

private lemma fibAut_pow_apply (n : ℕ) (a b : ℤ) :
    Multiplicative.toAdd ((fibAut ^ n) (Multiplicative.ofAdd (a, b))) =
      ((fibStep n).1 * b + (fibStep n).2 * a - (fibStep n).1 * a,
        (fibStep n).1 * a + (fibStep n).2 * b) := by
  induction n with
  | zero => simp [fibStep]
  | succ n ih =>
    rw [pow_succ', _root_.MulAut.mul_apply]; dsimp [fibAut] at ih ⊢; rw [ih]
    ext <;> (dsimp [fibStep]; ring)

private lemma fibStep_bounds : ∀ n : ℕ, 1 ≤ n →
    1 ≤ (fibStep n).1 ∧ (fibStep n).1 ≤ (fibStep n).2 ∧
      (fibStep n).2 ^ 2 - (fibStep n).1 * (fibStep n).2 - (fibStep n).1 ^ 2 = (-1 : ℤ) ^ n
  | 0, hn => by omega
  | 1, _ => by simp [fibStep]
  | n + 2, _ => by
    obtain ⟨h1, h2, hdet⟩ := fibStep_bounds (n + 1) (by omega)
    dsimp [fibStep] at h1 h2 hdet ⊢
    exact ⟨by omega, by omega, by rw [pow_succ (-1 : ℤ), ← hdet]; ring⟩

/-- The Fibonacci hyperbolic toral automorphism `PaperLib.MulAut.fibAut` on
`Multiplicative (ℤ × ℤ)` is atoroidal. -/
theorem isAtoroidal_fibAut : IsAtoroidal fibAut := by
  intro n hn g w hw heq
  rw [mul_comm g w, mul_inv_cancel_right] at heq
  rcases Multiplicative.ofAdd.surjective w with ⟨⟨a, b⟩, rfl⟩
  have hxy := congrArg Multiplicative.toAdd heq
  rw [fibAut_pow_apply] at hxy
  have h1 : ((fibStep n).2 - (fibStep n).1 - 1) * a + (fibStep n).1 * b = 0 := by
    have := congrArg Prod.fst hxy; dsimp at this; linarith
  have h2 : (fibStep n).1 * a + ((fibStep n).2 - 1) * b = 0 := by
    have := congrArg Prod.snd hxy; dsimp at this; linarith
  obtain ⟨hu1, huv, hdet⟩ := fibStep_bounds n hn
  set u := (fibStep n).1; set v := (fibStep n).2
  have hquad : (1 - (2 * v - u) + (-1 : ℤ) ^ n) * a = 0 := by
    calc (1 - (2 * v - u) + (-1 : ℤ) ^ n) * a
      _ = (1 - (2 * v - u) + (v ^ 2 - u * v - u ^ 2)) * a := by rw [hdet]
      _ = (v - 1) * ((v - u - 1) * a + u * b) - u * (u * a + (v - 1) * b) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hne0 : (1 : ℤ) - (2 * v - u) + (-1 : ℤ) ^ n ≠ 0 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp [u, v, fibStep]
    · rcases Nat.eq_or_lt_of_le hn2 with rfl | hn3
      · simp [u, v, fibStep]
      · have huv3 : ∀ m : ℕ, 3 ≤ m → 4 ≤ 2 * (fibStep m).2 - (fibStep m).1 := by
          intro m hm; induction m with
          | zero => omega
          | succ m ihm =>
            rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
            · simp [fibStep]
            · obtain ⟨hm1, hm2, _⟩ := fibStep_bounds m (by omega)
              have := ihm hm3; dsimp [fibStep] at hm1 hm2 this ⊢; omega
        have h4 := huv3 n hn3
        have hpm : ∀ m : ℕ, (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := fun m ↦ by
          induction m with
          | zero => left; rfl
          | succ k ih => rcases ih with hk | hk <;> simp [pow_succ, hk]
        rcases hpm n with hn1 | hn1 <;> omega
  have ha0 : a = 0 := (mul_eq_zero.mp hquad).resolve_left hne0
  have hb0 : b = 0 :=
    (mul_eq_zero.mp (by rw [ha0] at h1; linarith : u * b = 0)).resolve_left (by omega)
  exact hw (by rw [ha0, hb0]; rfl)

/-- The outer automorphism class of `PaperLib.MulAut.fibAut` is atoroidal in
`MulAut.OutAut (Multiplicative (ℤ × ℤ))`. -/
theorem isAtoroidal_outAutMk_fibAut :
    OutAut.IsAtoroidal (_root_.MulAut.outAutMk (Multiplicative (ℤ × ℤ)) fibAut) :=
  (OutAut.isAtoroidal_outAutMk fibAut).mpr isAtoroidal_fibAut

end AtoroidalWitnesses

end PaperLib.MulAut

/-! ### Section 2: Outer-Automorphism Invariance and Power Subgroups of `FreeByCyclic` -/

namespace PaperLib.FreeByCyclic

open _root_.FreeByCyclic

section OuterInvarianceAndPowerSubgroups

variable {G : Type*} [Group G]

/-- Explicit isomorphism `FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂` when `Φ₂` differs from `Φ₁` by
post-composition with inner conjugation `x ↦ u * Φ₁ x * u⁻¹`. -/
def mulEquivOfEqConj (Φ₁ Φ₂ : _root_.MulAut G) (u : G)
    (hu : ∀ x : G, Φ₂ x = u * Φ₁ x * u⁻¹) :
    FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂ :=
  let toHom : FreeByCyclic G Φ₁ →* FreeByCyclic G Φ₂ :=
    (GroupMappingTorus.lift (Φ₁ : G →* G) SemidirectProduct.inl
      (t Φ₂ * SemidirectProduct.inl u) fun f ↦ by
        calc (t Φ₂ * SemidirectProduct.inl u)⁻¹ * SemidirectProduct.inl f *
              (t Φ₂ * SemidirectProduct.inl u)
            = (SemidirectProduct.inl u)⁻¹ * ((t Φ₂)⁻¹ * SemidirectProduct.inl f * t Φ₂) *
                SemidirectProduct.inl u := by group
          _ = (SemidirectProduct.inl u)⁻¹ * SemidirectProduct.inl (Φ₂ f) *
                SemidirectProduct.inl u := by rw [t_inv_mul_inl_mul_t]
          _ = SemidirectProduct.inl (u⁻¹ * Φ₂ f * u) := by rw [← map_inv, ← map_mul, ← map_mul]
          _ = SemidirectProduct.inl (Φ₁ f) := by rw [hu f]; group).comp
      (groupMappingTorusMulEquivFreeByCyclic Φ₁).symm.toMonoidHom
  let invHom : FreeByCyclic G Φ₂ →* FreeByCyclic G Φ₁ :=
    (GroupMappingTorus.lift (Φ₂ : G →* G) SemidirectProduct.inl
      (t Φ₁ * SemidirectProduct.inl u⁻¹) fun f ↦ by
        rw [show (t Φ₁ * SemidirectProduct.inl u⁻¹)⁻¹ * SemidirectProduct.inl f *
              (t Φ₁ * SemidirectProduct.inl u⁻¹) =
            SemidirectProduct.inl u * ((t Φ₁)⁻¹ * SemidirectProduct.inl f * t Φ₁) *
              (SemidirectProduct.inl u)⁻¹ by simp only [map_inv]; group,
          t_inv_mul_inl_mul_t, ← map_inv, ← map_mul, ← map_mul]
        exact congrArg SemidirectProduct.inl (hu f).symm).comp
      (groupMappingTorusMulEquivFreeByCyclic Φ₂).symm.toMonoidHom
  MonoidHom.toMulEquiv toHom invHom
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun f ↦ by simp [toHom, invHom])
      (MonoidHom.ext fun z ↦ by
        obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective z
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ← t_zpow, map_zpow]
        congr 1; simp [toHom, invHom, map_mul]))
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun f ↦ by simp [toHom, invHom])
      (MonoidHom.ext fun z ↦ by
        obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective z
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ← t_zpow, map_zpow]
        congr 1; simp [toHom, invHom, map_mul]))

/-- `PaperLib.FreeByCyclic.mulEquivOfEqConj` fixes embedded base elements
`SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivOfEqConj_inl (Φ₁ Φ₂ : _root_.MulAut G) (u : G)
    (hu : ∀ x : G, Φ₂ x = u * Φ₁ x * u⁻¹) (f : G) :
    mulEquivOfEqConj Φ₁ Φ₂ u hu (SemidirectProduct.inl f) =
      (SemidirectProduct.inl f : FreeByCyclic G Φ₂) := by
  simp [mulEquivOfEqConj]

/-- `PaperLib.FreeByCyclic.mulEquivOfEqConj` maps `t Φ₁` to `t Φ₂ * SemidirectProduct.inl u`. -/
@[simp, grind =]
theorem mulEquivOfEqConj_t (Φ₁ Φ₂ : _root_.MulAut G) (u : G)
    (hu : ∀ x : G, Φ₂ x = u * Φ₁ x * u⁻¹) :
    mulEquivOfEqConj Φ₁ Φ₂ u hu (t Φ₁) = t Φ₂ * SemidirectProduct.inl u := by
  simp [mulEquivOfEqConj]

/-- The inverse of `PaperLib.FreeByCyclic.mulEquivOfEqConj` fixes `SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivOfEqConj_symm_inl (Φ₁ Φ₂ : _root_.MulAut G) (u : G)
    (hu : ∀ x : G, Φ₂ x = u * Φ₁ x * u⁻¹) (f : G) :
    (mulEquivOfEqConj Φ₁ Φ₂ u hu).symm (SemidirectProduct.inl f) =
      (SemidirectProduct.inl f : FreeByCyclic G Φ₁) := by
  simp [mulEquivOfEqConj]

/-- The inverse of `PaperLib.FreeByCyclic.mulEquivOfEqConj` maps `t Φ₂` to
`t Φ₁ * SemidirectProduct.inl u⁻¹`. -/
@[simp, grind =]
theorem mulEquivOfEqConj_symm_t (Φ₁ Φ₂ : _root_.MulAut G) (u : G)
    (hu : ∀ x : G, Φ₂ x = u * Φ₁ x * u⁻¹) :
    (mulEquivOfEqConj Φ₁ Φ₂ u hu).symm (t Φ₂) = t Φ₁ * SemidirectProduct.inl u⁻¹ := by
  simp [mulEquivOfEqConj]

/-- Outer-automorphism invariance of `FreeByCyclic`:
if `MulAut.outAutMk G Φ₁ = MulAut.outAutMk G Φ₂`, then
`FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂`. -/
noncomputable def mulEquivOfOutAutEq {Φ₁ Φ₂ : _root_.MulAut G}
    (h : _root_.MulAut.outAutMk G Φ₁ = _root_.MulAut.outAutMk G Φ₂) :
    FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂ :=
  mulEquivOfEqConj Φ₁ Φ₂ (Classical.choose (_root_.MulAut.outAutMk_eq_iff.mp h))
    (Classical.choose_spec (_root_.MulAut.outAutMk_eq_iff.mp h))

/-- `PaperLib.FreeByCyclic.mulEquivOfOutAutEq` fixes embedded base elements
`SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivOfOutAutEq_inl {Φ₁ Φ₂ : _root_.MulAut G}
    (h : _root_.MulAut.outAutMk G Φ₁ = _root_.MulAut.outAutMk G Φ₂) (f : G) :
    mulEquivOfOutAutEq h (SemidirectProduct.inl f) =
      (SemidirectProduct.inl f : FreeByCyclic G Φ₂) :=
  mulEquivOfEqConj_inl Φ₁ Φ₂ _ _ f

variable (G) in
/-- The `k`-power subgroup `PaperLib.FreeByCyclic.zpowSubgroup G Φ k ≤ FreeByCyclic G Φ` defined as
the preimage of `Subgroup.zpowers (Multiplicative.ofAdd k)` under `SemidirectProduct.rightHom`. -/
def zpowSubgroup (Φ : _root_.MulAut G) (k : ℤ) : Subgroup (FreeByCyclic G Φ) :=
  (Subgroup.zpowers (Multiplicative.ofAdd k)).comap SemidirectProduct.rightHom

variable (G) in
/-- Definitional unfolding of `PaperLib.FreeByCyclic.zpowSubgroup`. -/
theorem zpowSubgroup_def (Φ : _root_.MulAut G) (k : ℤ) :
    zpowSubgroup G Φ k =
      (Subgroup.zpowers (Multiplicative.ofAdd k)).comap SemidirectProduct.rightHom := by rfl

/-- Membership characterization for `PaperLib.FreeByCyclic.zpowSubgroup`. -/
@[simp, grind =]
theorem mem_zpowSubgroup_iff {Φ : _root_.MulAut G} {k : ℤ} {x : FreeByCyclic G Φ} :
    x ∈ zpowSubgroup G Φ k ↔ x.right ∈ Subgroup.zpowers (Multiplicative.ofAdd k) := by rfl

/-- Divisibility characterization for membership in `PaperLib.FreeByCyclic.zpowSubgroup`. -/
theorem mem_zpowSubgroup_iff_dvd {Φ : _root_.MulAut G} {k : ℤ} {x : FreeByCyclic G Φ} :
    x ∈ zpowSubgroup G Φ k ↔ k ∣ Multiplicative.toAdd x.right := by
  rw [mem_zpowSubgroup_iff, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by
      have := congrArg Multiplicative.toAdd hm; simpa [mul_comm] using this.symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, Multiplicative.toAdd.injective (by simp [hm, mul_comm])⟩⟩

/-- Negating the exponent preserves `PaperLib.FreeByCyclic.zpowSubgroup`. -/
@[simp]
theorem zpowSubgroup_neg (Φ : _root_.MulAut G) (k : ℤ) :
    zpowSubgroup G Φ (-k) = zpowSubgroup G Φ k := by
  rw [zpowSubgroup_def, zpowSubgroup_def, ofAdd_neg, Subgroup.zpowers_inv]

/-- The subgroup `PaperLib.FreeByCyclic.zpowSubgroup G Φ k` has index `k.natAbs`. -/
@[simp]
theorem index_zpowSubgroup (Φ : _root_.MulAut G) (k : ℤ) :
    (zpowSubgroup G Φ k).index = k.natAbs := by
  rw [zpowSubgroup_def, Subgroup.index_comap_of_surjective _ SemidirectProduct.rightHom_surjective]
  have hgen : Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ := eq_top_iff.mpr fun x _ ↦
    Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hof : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hord : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 :=
    orderOf_eq_zero_iff'.mpr fun n hn hpow ↦ by
      have := congrArg Multiplicative.toAdd hpow
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one] at this; omega
  rw [hof, Subgroup.index_zpowers_zpow hgen k, hord]; exact Int.gcd_zero_right k

/-- `PaperLib.FreeByCyclic.zpowSubgroup G Φ k` has finite index iff `k ≠ 0`. -/
theorem finiteIndex_zpowSubgroup_iff (Φ : _root_.MulAut G) (k : ℤ) :
    (zpowSubgroup G Φ k).FiniteIndex ↔ k ≠ 0 := by
  rw [Subgroup.finiteIndex_iff, index_zpowSubgroup, Int.natAbs_ne_zero]

/-- At `k = 0`, `PaperLib.FreeByCyclic.zpowSubgroup G Φ 0` is canonically isomorphic to `G`. -/
def zpowSubgroupZeroMulEquiv (Φ : _root_.MulAut G) : zpowSubgroup G Φ 0 ≃* G where
  toFun x := x.1.left
  invFun g := ⟨SemidirectProduct.inl g, by simp⟩
  left_inv x := Subtype.ext <| SemidirectProduct.ext rfl <| by
    have hx := x.2
    rw [mem_zpowSubgroup_iff, ofAdd_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hx
    exact hx.symm
  right_inv _ := rfl
  map_mul' x y := by
    have hx := x.2
    rw [mem_zpowSubgroup_iff, ofAdd_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hx
    simp [SemidirectProduct.mul_left, hx]

/-- Forward evaluation of `PaperLib.FreeByCyclic.zpowSubgroupZeroMulEquiv` extracts the left
coordinate. -/
@[simp, grind =]
theorem zpowSubgroupZeroMulEquiv_apply (Φ : _root_.MulAut G) (x : zpowSubgroup G Φ 0) :
    zpowSubgroupZeroMulEquiv Φ x = x.1.left := by rfl

/-- The inverse of `PaperLib.FreeByCyclic.zpowSubgroupZeroMulEquiv` embeds `g : G` via
`SemidirectProduct.inl`. -/
@[simp, grind =]
theorem zpowSubgroupZeroMulEquiv_symm_apply (Φ : _root_.MulAut G) (g : G) :
    ((zpowSubgroupZeroMulEquiv Φ).symm g : FreeByCyclic G Φ) = SemidirectProduct.inl g := by rfl

/-- For `k ≠ 0`, `PaperLib.FreeByCyclic.zpowSubgroup G Φ k` is canonically isomorphic to
`FreeByCyclic G (Φ ^ k)`. -/
def zpowSubgroupMulEquiv {Φ : _root_.MulAut G} {k : ℤ} (hk : k ≠ 0) :
    zpowSubgroup G Φ k ≃* FreeByCyclic G (Φ ^ k) where
  toFun x := ⟨x.1.left, Multiplicative.ofAdd (Multiplicative.toAdd x.1.right / k)⟩
  invFun z := ⟨⟨z.left, Multiplicative.ofAdd (Multiplicative.toAdd z.right * k)⟩,
    mem_zpowSubgroup_iff_dvd.mpr ⟨Multiplicative.toAdd z.right, by simp [mul_comm]⟩⟩
  left_inv x := Subtype.ext <| SemidirectProduct.ext rfl <| Multiplicative.toAdd.injective <| by
    obtain ⟨m, hm⟩ := mem_zpowSubgroup_iff_dvd.mp x.2
    simp only [toAdd_ofAdd]; rw [hm, mul_comm k m, Int.mul_ediv_cancel _ hk]
  right_inv z := SemidirectProduct.ext rfl <| Multiplicative.toAdd.injective <| by
    simp only [toAdd_ofAdd]; exact Int.mul_ediv_cancel _ hk
  map_mul' x y := by
    obtain ⟨m₁, hm₁⟩ := mem_zpowSubgroup_iff_dvd.mp x.2
    obtain ⟨m₂, hm₂⟩ := mem_zpowSubgroup_iff_dvd.mp y.2
    have hdiv₁ : Multiplicative.toAdd x.1.right / k = m₁ := by
      rw [hm₁, Int.mul_ediv_cancel_left _ hk]
    have hdiv₂ : Multiplicative.toAdd y.1.right / k = m₂ := by
      rw [hm₂, Int.mul_ediv_cancel_left _ hk]
    apply SemidirectProduct.ext
    · simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, zpowersHom_apply, toAdd_ofAdd,
        hdiv₁, inv_zpow]; rw [hm₁, zpow_mul]
    · simp only [Subgroup.coe_mul, SemidirectProduct.mul_right, toAdd_mul, ← ofAdd_add, hdiv₁,
        hdiv₂]
      congr 1; rw [hm₁, hm₂, ← mul_add, Int.mul_ediv_cancel_left _ hk]

/-- The left coordinate of `PaperLib.FreeByCyclic.zpowSubgroupMulEquiv hk x` is `x.1.left`. -/
@[simp, grind =]
theorem zpowSubgroupMulEquiv_apply_left {Φ : _root_.MulAut G} {k : ℤ} (hk : k ≠ 0)
    (x : zpowSubgroup G Φ k) : (zpowSubgroupMulEquiv hk x).left = x.1.left := by rfl

/-- The right coordinate of `PaperLib.FreeByCyclic.zpowSubgroupMulEquiv hk x` divides `x.1.right`
by `k`. -/
@[simp, grind =]
theorem zpowSubgroupMulEquiv_apply_right {Φ : _root_.MulAut G} {k : ℤ} (hk : k ≠ 0)
    (x : zpowSubgroup G Φ k) :
    (zpowSubgroupMulEquiv hk x).right =
      Multiplicative.ofAdd (Multiplicative.toAdd x.1.right / k) := by rfl

/-- The inverse of `PaperLib.FreeByCyclic.zpowSubgroupMulEquiv` scales the cyclic coordinate by
`k`. -/
@[simp, grind =]
theorem zpowSubgroupMulEquiv_symm_apply_coe {Φ : _root_.MulAut G} {k : ℤ} (hk : k ≠ 0)
    (z : FreeByCyclic G (Φ ^ k)) :
    ((zpowSubgroupMulEquiv (Φ := Φ) hk).symm z : FreeByCyclic G Φ) =
      ⟨z.left, Multiplicative.ofAdd (Multiplicative.toAdd z.right * k)⟩ := by rfl

/-- Canonical isomorphism `FreeByCyclic G (Φ ^ (-k)) ≃* FreeByCyclic G (Φ ^ k)` inverting the
cyclic factor and fixing the base group `G`. -/
def mulEquivNegZpow (Φ : _root_.MulAut G) (k : ℤ) :
    FreeByCyclic G (Φ ^ (-k)) ≃* FreeByCyclic G (Φ ^ k) :=
  SemidirectProduct.congr (MulEquiv.refl G) (MulEquiv.inv (Multiplicative ℤ)) fun g ↦ by
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
    ext; simp [zpowersHom_apply, ← zpow_neg, ← zpow_mul]

/-- `PaperLib.FreeByCyclic.mulEquivNegZpow` fixes embedded base elements
`SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivNegZpow_inl (Φ : _root_.MulAut G) (k : ℤ) (f : G) :
    mulEquivNegZpow Φ k (SemidirectProduct.inl f) =
      (SemidirectProduct.inl f : FreeByCyclic G (Φ ^ k)) := by rfl

/-- `PaperLib.FreeByCyclic.mulEquivNegZpow` sends `t (Φ ^ (-k))` to `(t (Φ ^ k))⁻¹`. -/
@[simp, grind =]
theorem mulEquivNegZpow_t (Φ : _root_.MulAut G) (k : ℤ) :
    mulEquivNegZpow Φ k (t (Φ ^ (-k))) = (t (Φ ^ k))⁻¹ := by
  rw [t_def, t_def, ← map_inv]; rfl

end OuterInvarianceAndPowerSubgroups

end PaperLib.FreeByCyclic

/-! ### Section 3: Low-Rank Classification (`d = 0, 1`), `k = 0` Non-Isomorphism, and `d ≥ 2` -/

namespace PaperLib.MulAut

open _root_.MulAut

/-- Every automorphism of a subsingleton group is vacuously atoroidal. -/
theorem isAtoroidal_of_subsingleton {G : Type*} [Group G] [Subsingleton G] (Φ : _root_.MulAut G) :
    IsAtoroidal Φ := fun _ _ _ w hw ↦ (hw (Subsingleton.elim w 1)).elim

/-- At rank `d = 1`, no automorphism of `FreeGroup (Fin 1)` is atoroidal, since `Φ ^ 2 = 1`. -/
theorem not_isAtoroidal_freeGroup_fin_one (Φ : _root_.MulAut (FreeGroup (Fin 1))) :
    ¬ IsAtoroidal Φ := by
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let Ψ : _root_.MulAut (Multiplicative ℤ) := _root_.MulAut.congr e Φ
  let c : ℤ := Multiplicative.toAdd (Ψ (Multiplicative.ofAdd 1))
  let c' : ℤ := Multiplicative.toAdd (Ψ.symm (Multiplicative.ofAdd 1))
  have hpow : ∀ z : Multiplicative ℤ, Ψ z = Multiplicative.ofAdd (Multiplicative.toAdd z * c) :=
    fun z ↦ by
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective z
      rw [show Multiplicative.ofAdd m = (Multiplicative.ofAdd (1 : ℤ)) ^ m by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one], map_zpow]
      exact Multiplicative.toAdd.injective (by simp [c])
  have hcc' : c' * c = 1 := by
    have h1 := congrArg Multiplicative.toAdd (Ψ.apply_symm_apply (Multiplicative.ofAdd 1))
    rw [hpow (Ψ.symm (Multiplicative.ofAdd 1))] at h1
    simpa [c'] using h1
  have hc_sq : c * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm c' c ▸ hcc') with hc | hc <;> simp [hc]
  have hΨ2 : (Ψ ^ 2) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
    rw [pow_two, _root_.MulAut.mul_apply, hpow, hpow]; simp [hc_sq]
  have hΦ2 : (Φ ^ 2) (FreeGroup.of (0 : Fin 1)) = FreeGroup.of 0 := by
    have he0 : e (FreeGroup.of (0 : Fin 1)) = Multiplicative.ofAdd 1 := rfl
    apply e.injective
    calc e ((Φ ^ 2) (FreeGroup.of 0)) = (Ψ ^ 2) (e (FreeGroup.of 0)) := by
          rw [pow_two, pow_two]; simp [Ψ]
      _ = (Ψ ^ 2) (Multiplicative.ofAdd 1) := by rw [he0]
      _ = Multiplicative.ofAdd 1 := hΨ2
      _ = e (FreeGroup.of 0) := he0.symm
  intro h
  exact h 2 (by decide) 1 (FreeGroup.of 0) (FreeGroup.of_ne_one 0) (by simpa using hΦ2)

namespace OutAut

/-- At rank `d = 1`, no outer automorphism of `FreeGroup (Fin 1)` is atoroidal. -/
theorem not_exists_isAtoroidal_freeGroup_fin_one :
    ¬ ∃ φ : _root_.MulAut.OutAut (FreeGroup (Fin 1)), IsAtoroidal φ := by
  rintro ⟨φ, hφ⟩
  rcases _root_.MulAut.outAutMk_surjective (FreeGroup (Fin 1)) φ with ⟨Φ, rfl⟩
  exact PaperLib.MulAut.not_isAtoroidal_freeGroup_fin_one Φ ((isAtoroidal_outAutMk Φ).mp hφ)

end OutAut

end PaperLib.MulAut

namespace PaperLib.FreeByCyclic

open _root_.FreeByCyclic

section LowRankSubsingleton

variable {G : Type*} [Group G] [Subsingleton G]

/-- For a subsingleton base group `G`, `FreeByCyclic G Φ ≃* Multiplicative ℤ` via the right
projection. -/
def mulEquivMultiplicativeIntOfSubsingleton (Φ : _root_.MulAut G) :
    FreeByCyclic G Φ ≃* Multiplicative ℤ where
  toFun x := x.right
  invFun n := SemidirectProduct.inr n
  left_inv _ := SemidirectProduct.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `PaperLib.FreeByCyclic.mulEquivMultiplicativeIntOfSubsingleton` evaluates to `x.right`. -/
@[simp, grind =]
theorem mulEquivMultiplicativeIntOfSubsingleton_apply (Φ : _root_.MulAut G)
    (x : FreeByCyclic G Φ) :
    mulEquivMultiplicativeIntOfSubsingleton Φ x = x.right := by rfl

/-- The inverse of `PaperLib.FreeByCyclic.mulEquivMultiplicativeIntOfSubsingleton` embeds `n` via
`SemidirectProduct.inr`. -/
@[simp, grind =]
theorem mulEquivMultiplicativeIntOfSubsingleton_symm_apply (Φ : _root_.MulAut G)
    (n : Multiplicative ℤ) :
    (mulEquivMultiplicativeIntOfSubsingleton Φ).symm n =
      (SemidirectProduct.inr n : FreeByCyclic G Φ) := by rfl

/-- Over a subsingleton base group `G`, any two automorphisms `Φ₁, Φ₂` yield isomorphic
semidirect products `FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂`. -/
def mulEquivOfSubsingleton (Φ₁ Φ₂ : _root_.MulAut G) :
    FreeByCyclic G Φ₁ ≃* FreeByCyclic G Φ₂ :=
  (mulEquivMultiplicativeIntOfSubsingleton Φ₁).trans
    (mulEquivMultiplicativeIntOfSubsingleton Φ₂).symm

/-- `PaperLib.FreeByCyclic.mulEquivOfSubsingleton` maps `x` to `SemidirectProduct.inr x.right`. -/
@[simp, grind =]
theorem mulEquivOfSubsingleton_apply (Φ₁ Φ₂ : _root_.MulAut G) (x : FreeByCyclic G Φ₁) :
    mulEquivOfSubsingleton Φ₁ Φ₂ x = SemidirectProduct.inr x.right := by rfl

/-- Over a subsingleton base group `G`, any two nonzero power subgroups `zpowSubgroup G Φ k₁`
and `zpowSubgroup G Φ k₂` (`k₁, k₂ ≠ 0`) are isomorphic. -/
def zpowSubgroupMulEquivOfSubsingleton (Φ : _root_.MulAut G) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    zpowSubgroup G Φ k₁ ≃* zpowSubgroup G Φ k₂ :=
  ((zpowSubgroupMulEquiv hk₁).trans (mulEquivOfSubsingleton (Φ ^ k₁) (Φ ^ k₂))).trans
    (zpowSubgroupMulEquiv hk₂).symm

/-- Every `FreeByCyclic G Φ` over a subsingleton base group `G` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_of_subsingleton (Φ : _root_.MulAut G) :
    TauCeti.IsWordHyperbolicGroup (FreeByCyclic G Φ) :=
  (mulEquivMultiplicativeIntOfSubsingleton Φ).isWordHyperbolicGroup_iff.mpr
    TauCeti.isWordHyperbolicGroup_multiplicative_int

end LowRankSubsingleton

private instance instSubsingletonFreeGroupFinZero : Subsingleton (FreeGroup (Fin 0)) :=
  ⟨fun x y ↦ by
    have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := fun w ↦ by
      induction w using FreeGroup.induction_on with
      | one => rfl
      | of i => exact Fin.elim0 i
      | inv_of i _ => exact Fin.elim0 i
      | mul a b ha hb => rw [ha, hb, mul_one]
    rw [h1 x, h1 y]⟩

/-- Every `FreeByCyclic (FreeGroup (Fin 0)) Φ` at rank `d = 0` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_freeGroup_fin_zero (Φ : _root_.MulAut (FreeGroup (Fin 0))) :
    TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin 0)) Φ) :=
  isWordHyperbolicGroup_of_subsingleton Φ

private lemma cayleyWordLength_map_le {H G : Type*} [Group H] [Group G]
    {T : Set H} {S : Set G} (hT : Group.IsFiniteSymmGenSet T) (hS : Group.IsFiniteSymmGenSet S)
    (f : H →* G) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ z : H, Group.cayleyWordLength S (f z) ≤ M * Group.cayleyWordLength T z := by
  classical
  let M : ℕ := max 1 (hT.finite.toFinset.sup (fun t ↦ Group.cayleyWordLength S (f t)))
  have hM_mem : ∀ t ∈ T, Group.cayleyWordLength S (f t) ≤ M := fun t ht ↦
    (Finset.le_sup (f := fun s ↦ Group.cayleyWordLength S (f s))
      (hT.finite.mem_toFinset.mpr ht)).trans (le_max_right _ _)
  have hball : ∀ (n : ℕ) (z : H), z ∈ Group.cayleyBall T n →
      Group.cayleyWordLength S (f z) ≤ M * n := fun n ↦ by
    induction n with
    | zero => intro z hz; rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at hz; subst hz; simp
    | succ n ih =>
      intro z hz; rw [Group.cayleyBall_succ] at hz
      obtain ⟨a, ha, t, ht, rfl⟩ := hz; rw [map_mul]
      calc Group.cayleyWordLength S (f a * f t)
        _ ≤ Group.cayleyWordLength S (f a) + Group.cayleyWordLength S (f t) :=
          hS.cayleyWordLength_mul_le (f a) (f t)
        _ ≤ M * n + M := Nat.add_le_add (ih a ha) (hM_mem t ht)
        _ = M * (n + 1) := by ring
  exact ⟨M, le_max_left _ _, fun z ↦ hball _ z (hT.mem_cayleyBall_cayleyWordLength z)⟩

/-- Mapping-torus non-hyperbolicity at `k = 0`: for `1 ≤ d`, `FreeByCyclic (FreeGroup (Fin d)) 1`
is isomorphic to `FreeGroup (Fin d) × Multiplicative ℤ`, contains a quasi-isometrically embedded
copy of `ℤ × ℤ`, and is therefore not word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_freeGroup_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) 1) := by
  rintro ⟨_, S, hS, hhyp⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let projBase : FreeGroup (Fin d) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = i₀ then Multiplicative.ofAdd (1 : ℤ) else 1
  let inlZ : Multiplicative ℤ →* Multiplicative (ℤ × ℤ) :=
    ⟨⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x, 0), rfl⟩, fun _ _ ↦ rfl⟩
  let inrZ : Multiplicative ℤ →* Multiplicative (ℤ × ℤ) :=
    ⟨⟨fun y ↦ Multiplicative.ofAdd (0, Multiplicative.toAdd y), rfl⟩, fun _ _ ↦ rfl⟩
  let P : FreeByCyclic (FreeGroup (Fin d)) 1 →* Multiplicative (ℤ × ℤ) :=
    SemidirectProduct.lift (inlZ.comp projBase) inrZ fun g ↦ MonoidHom.ext fun w ↦ by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g; simp [zpowersHom_apply]
  let I : Multiplicative (ℤ × ℤ) →* FreeByCyclic (FreeGroup (Fin d)) 1 :=
    ⟨⟨fun p ↦ ⟨FreeGroup.of i₀ ^ (Multiplicative.toAdd p).1,
        Multiplicative.ofAdd (Multiplicative.toAdd p).2⟩, SemidirectProduct.ext (by simp) rfl⟩,
      fun p q ↦ SemidirectProduct.ext (by
        simp only [toAdd_mul, Prod.fst_add, zpow_add, SemidirectProduct.mul_left,
          zpowersHom_apply, inv_one, one_zpow, _root_.MulAut.one_apply]) rfl⟩
  have hPI : ∀ p : Multiplicative (ℤ × ℤ), P (I p) = p := fun p ↦ by
    obtain ⟨⟨m, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    have hof : projBase (FreeGroup.of i₀) = Multiplicative.ofAdd (1 : ℤ) := by simp [projBase]
    have hI : I (Multiplicative.ofAdd (m, n)) = SemidirectProduct.inl (FreeGroup.of i₀ ^ m) *
        SemidirectProduct.inr (Multiplicative.ofAdd n) :=
      SemidirectProduct.ext (by simp [I]) (by simp [I])
    rw [hI, map_mul]; apply Multiplicative.toAdd.injective
    simp [P, inlZ, inrZ, hof, ← ofAdd_zsmul]
  let T := Group.intProdSymmGenSet
  have hT := Group.isFiniteSymmGenSet_intProdSymmGenSet
  obtain ⟨M₁, hM₁, hI_bound⟩ := cayleyWordLength_map_le hT hS I
  obtain ⟨M₂, hM₂, hP_bound⟩ := cayleyWordLength_map_le hS hT P
  let L : ℕ := max M₁ M₂
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (hM₁.trans (le_max_left M₁ M₂))
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans_le hL1
  have hQI : @Metric.IsQuasiIsometricEmbedding (Multiplicative (ℤ × ℤ))
      (FreeByCyclic (FreeGroup (Fin d)) 1) hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace (L : ℝ) 0 I := by
    refine ⟨hL1, le_rfl, fun x y ↦ ⟨?_, ?_⟩⟩
    · have hpxy : P ((I x)⁻¹ * I y) = x⁻¹ * y := by rw [← map_inv, ← map_mul, hPI]
      have hlow : Group.cayleyWordDist T x y ≤ M₂ * Group.cayleyWordDist S (I x) (I y) := by
        rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, ← hpxy]; exact hP_bound _
      have hlow' : (Group.cayleyWordDist T x y : ℝ) ≤
          (L : ℝ) * (Group.cayleyWordDist S (I x) (I y) : ℝ) := by
        exact_mod_cast hlow.trans (Nat.mul_le_mul_right _ (le_max_right M₁ M₂))
      change (L : ℝ)⁻¹ * (Group.cayleyWordDist T x y : ℝ) - 0 ≤
        (Group.cayleyWordDist S (I x) (I y) : ℝ)
      rwa [sub_zero, inv_mul_le_iff₀ hL_pos]
    · have hhi : Group.cayleyWordDist S (I x) (I y) ≤ M₁ * Group.cayleyWordDist T x y := by
        rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, ← map_inv, ← map_mul]
        exact hI_bound (x⁻¹ * y)
      have hhi' : (Group.cayleyWordDist S (I x) (I y) : ℝ) ≤
          (L : ℝ) * (Group.cayleyWordDist T x y : ℝ) := by
        exact_mod_cast hhi.trans (Nat.mul_le_mul_right _ (le_max_left M₁ M₂))
      change (Group.cayleyWordDist S (I x) (I y) : ℝ) ≤
        (L : ℝ) * (Group.cayleyWordDist T x y : ℝ) + 0
      linarith
  have hnotHypT : ¬ @Metric.IsGromovHyperbolic (Multiplicative (ℤ × ℤ))
      hT.wordMetricSpace.toPseudoMetricSpace := fun hhypT ↦
    TauCeti.not_isWordHyperbolicGroup_prod_multiplicative_int
      ((TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hT).mpr hhypT)
  exact @TauCeti.not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding
    _ _ _ hT.wordMetricSpace.toPseudoMetricSpace hT.isRoughlyGeodesic hnotHypT
    _ hS _ _ _ hQI ⟨hS.fg, S, hS, hhyp⟩

/-- Subgroup non-isomorphism for `2 ≤ d`: no `FreeByCyclic (FreeGroup (Fin d)) Ψ` can be
isomorphic to `FreeGroup (Fin d)` (comparing the index-`3` subgroup rank bound `d + 1` with the
Schreier rank `3 * d - 2`). -/
theorem isEmpty_mulEquiv_freeGroup {d : ℕ} (hd : 2 ≤ d)
    (Ψ : _root_.MulAut (FreeGroup (Fin d))) :
    IsEmpty (FreeByCyclic (FreeGroup (Fin d)) Ψ ≃* FreeGroup (Fin d)) := by
  refine ⟨fun e ↦ ?_⟩
  let H : Subgroup (FreeByCyclic (FreeGroup (Fin d)) Ψ) := zpowSubgroup (FreeGroup (Fin d)) Ψ 3
  let eH : H ≃* FreeByCyclic (FreeGroup (Fin d)) (Ψ ^ (3 : ℤ)) :=
    zpowSubgroupMulEquiv (by decide : (3 : ℤ) ≠ 0)
  have hFG_H : Group.FG H := Group.fg_of_surjective (f := eH.symm.toMonoidHom) eH.symm.surjective
  have hrank_H : Group.rank H ≤ d + 1 := by
    have hle := _root_.FreeByCyclic.rank_le (Ψ ^ (3 : ℤ))
    rw [FreeGroup.rank_eq_card, Nat.card_fin] at hle; exact (Group.rank_congr eH).trans_le hle
  let K : Subgroup (FreeGroup (Fin d)) := H.map e.toMonoidHom
  have hK_idx : K.index = 3 := (Subgroup.index_map_equiv H e).trans (index_zpowSubgroup Ψ 3)
  have hK_fin : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [hK_idx]; decide)
  let eHK : H ≃* K := e.subgroupMap H
  have hFG_K : Group.FG K := Group.fg_of_surjective (f := eHK.toMonoidHom) eHK.surjective
  have hrank_K_le : Group.rank K ≤ d + 1 := (Group.rank_congr eHK).symm.trans_le hrank_H
  have hpos : 1 ≤ Group.rank (FreeGroup (Fin d)) := by
    rw [FreeGroup.rank_eq_card, Nat.card_fin]; omega
  have hschreier := IsFreeGroup.rank_subgroup_eq_of_pos K hpos
  rw [hK_idx, FreeGroup.reducedRank_eq_card_sub_one, Nat.card_fin] at hschreier
  omega

private lemma dist_one_listProd_le {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {g : Fin 2 → G} {M : ℕ}
    (hM : ∀ i : Fin 2, Group.cayleyWordLength S (g i) ≤ M) (n : ℕ) (v : Fin n → Fin 2) :
    Group.cayleyWordLength S (List.ofFn (g ∘ v)).prod ≤ n * M := by
  have hlen : ∀ l : List (Fin 2), Group.cayleyWordLength S (l.map g).prod ≤ l.length * M := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hmul := hS.cayleyWordLength_mul_le (g i) (l.map g).prod
      have hi := hM i; nlinarith
  simpa [List.map_ofFn] using hlen (List.ofFn v)

private lemma nat_two_mul_sq_lt_two_pow : ∀ m : ℕ, 2 * (m + 10) ^ 2 < 2 ^ (m + 10)
  | 0 => by decide
  | m + 1 => by
    have ih := nat_two_mul_sq_lt_two_pow m
    have hstep : (m + 1 + 10) ^ 2 ≤ 2 * (m + 10) ^ 2 := by
      calc (m + 1 + 10) ^ 2 = (m + 10) ^ 2 + 2 * (m + 10) + 1 := by ring
        _ ≤ (m + 10) ^ 2 + (m + 10) ^ 2 := by nlinarith
        _ = 2 * (m + 10) ^ 2 := by ring
    calc 2 * (m + 1 + 10) ^ 2 ≤ 2 * (2 * (m + 10) ^ 2) := Nat.mul_le_mul_left 2 hstep
      _ < 2 * 2 ^ (m + 10) := (Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr ih
      _ = 2 ^ (m + 1 + 10) := by rw [show m + 1 + 10 = (m + 10) + 1 by omega, pow_succ' 2 (m + 10)]

/-- Non-elementary hyperbolicity at rank `d ≥ 2`: for every `2 ≤ d` and every automorphism `Φ`
such that `FreeByCyclic (FreeGroup (Fin d)) Φ` is word-hyperbolic, `(FreeByCyclic, d_S)` is
non-elementarily Gromov hyperbolic with respect to any finite symmetric generating set `S`. -/
theorem isNonElementaryHyperbolic_of_isWordHyperbolicGroup {d : ℕ} (hd : 2 ≤ d)
    (Φ : _root_.MulAut (FreeGroup (Fin d)))
    (hHyp : TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) Φ))
    {S : Set (FreeByCyclic (FreeGroup (Fin d)) Φ)} (hS : Group.IsFiniteSymmGenSet S) :
    @Metric.IsNonElementaryHyperbolic (FreeByCyclic (FreeGroup (Fin d)) Φ)
      hS.wordMetricSpace.toPseudoMetricSpace := by
  let G := FreeByCyclic (FreeGroup (Fin d)) Φ
  let _ : MetricSpace G := hS.wordMetricSpace
  refine (@Metric.isNonElementaryHyperbolic_iff G hS.wordMetricSpace.toPseudoMetricSpace).mpr
    ⟨hHyp.isGromovHyperbolic hS, ?_⟩
  rintro ⟨L, C, f, hf⟩
  have hL_pos : 0 < L := hf.pos
  have hC_nn : 0 ≤ C := hf.nonneg
  let ι : Fin 2 → Fin d := fun i ↦ ⟨i.val, by omega⟩
  have hι_inj : Function.Injective ι := fun i j hij ↦
    Fin.ext (by simpa [ι] using congrArg Fin.val hij)
  let g : Fin 2 → G := fun i ↦ SemidirectProduct.inl (FreeGroup.of (ι i))
  have hSch := FreeGroup.isSchottkyGeneratorFamily_of (Fin d)
  have hprod_inj : ∀ n : ℕ,
      Function.Injective (fun v : Fin n → Fin 2 ↦ (List.ofFn (g ∘ v)).prod) := fun n u v huv ↦ by
    have hmap : ∀ w : Fin n → Fin 2, (List.ofFn (g ∘ w)).prod =
        SemidirectProduct.inl ((List.ofFn (ι ∘ w)).map FreeGroup.of).prod := fun w ↦ by
      rw [show g ∘ w = SemidirectProduct.inl ∘ (FreeGroup.of ∘ ι ∘ w) from rfl,
        ← List.map_ofFn, MonoidHom.map_list_prod, ← List.map_ofFn]
    dsimp only at huv; rw [hmap u, hmap v] at huv
    exact funext fun k ↦ hι_inj (congrFun (List.ofFn_injective
      (hSch.prod_map_injective (SemidirectProduct.inl_injective huv))) k)
  let M : ℕ := max (Group.cayleyWordLength S (g 0)) (Group.cayleyWordLength S (g 1))
  have hM : ∀ i : Fin 2, Group.cayleyWordLength S (g i) ≤ M := fun i ↦ by
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  let R : ℕ := ⌊L * (1 + C)⌋₊
  let K₀ : ℕ := (Group.finite_cayleyBall hS.finite R).toFinset.card
  let A₀ : ℕ := ⌈L * (M : ℝ)⌉₊ + 1
  let B₀ : ℕ := ⌈C⌉₊ + 2
  have hcard_le : ∀ n : ℕ, 2 ^ n ≤ (2 * (A₀ * n + B₀) + 2) * K₀ := fun n ↦ by
    let p : (Fin n → Fin 2) → G := fun v ↦ (List.ofFn (g ∘ v)).prod
    let φ : (Fin n → Fin 2) → ℤ := fun v ↦ ⌊f (p v)⌋
    let B : ℝ := L * ((n : ℝ) * (M : ℝ)) + C
    have hB_nn : 0 ≤ B := by positivity
    let lo : ℤ := ⌊f 1 - B⌋
    let hi : ℤ := ⌊f 1 + B⌋
    let I : Finset ℤ := Finset.Icc lo hi
    have hφ_mem : ∀ v : Fin n → Fin 2, φ v ∈ I := fun v ↦ by
      have hp_dist : dist (1 : G) (p v) ≤ (n : ℝ) * (M : ℝ) := by
        change (Group.cayleyWordDist S 1 (p v) : ℝ) ≤ (n : ℝ) * (M : ℝ)
        rw [Group.cayleyWordDist_one_left]; exact_mod_cast dist_one_listProd_le hS hM n v
      have hf_dist : dist (f (p v)) (f 1) ≤ B := by
        calc dist (f (p v)) (f 1) ≤ L * dist (p v) 1 + C := hf.dist_le (p v) 1
          _ = L * dist (1 : G) (p v) + C := by rw [dist_comm]
          _ ≤ L * ((n : ℝ) * (M : ℝ)) + C := by gcongr
      rw [Real.dist_eq, abs_sub_le_iff] at hf_dist
      exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
    have hfib : ∀ k ∈ I,
        (Finset.univ.filter (fun v : Fin n → Fin 2 ↦ φ v = k)).card ≤ K₀ := fun k _ ↦ by
      by_cases hne : (Finset.univ.filter (fun v : Fin n → Fin 2 ↦ φ v = k)).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        have hk₀ : ⌊f (p v₀)⌋ = k := (Finset.mem_filter.mp hv₀).2
        refine Finset.card_le_card_of_injOn (fun v ↦ (p v₀)⁻¹ * p v) (fun v hv ↦ ?_)
          (fun v₁ _ v₂ _ heq ↦ hprod_inj n (mul_left_cancel heq))
        have hk_v : ⌊f (p v)⌋ = k := (Finset.mem_filter.mp hv).2
        have hfl_diff : dist (f (p v₀)) (f (p v)) < 1 := by
          have h1 := hk₀ ▸ Int.floor_le (f (p v₀))
          have h2 := hk₀ ▸ Int.lt_floor_add_one (f (p v₀))
          have h3 := hk_v ▸ Int.floor_le (f (p v))
          have h4 := hk_v ▸ Int.lt_floor_add_one (f (p v))
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hdist_lt : dist (p v₀) (p v) < L * (1 + C) := by
          have hlo := hf.le_dist (p v₀) (p v)
          have hmul : L⁻¹ * dist (p v₀) (p v) < 1 + C := by linarith
          calc dist (p v₀) (p v) = L * (L⁻¹ * dist (p v₀) (p v)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
            _ < L * (1 + C) := mul_lt_mul_of_pos_left hmul hL_pos
        have hnat_le : Group.cayleyWordLength S ((p v₀)⁻¹ * p v) ≤ R :=
          Nat.lt_succ_iff.mp (Nat.lt_of_not_ge fun hge ↦ by
            have hR : L * (1 + C) < (R + 1 : ℝ) := Nat.lt_floor_add_one _
            have hge' : (R + 1 : ℝ) ≤ (Group.cayleyWordLength S ((p v₀)⁻¹ * p v) : ℝ) := by
              exact_mod_cast hge
            change (Group.cayleyWordDist S (p v₀) (p v) : ℝ) < L * (1 + C) at hdist_lt
            rw [Group.cayleyWordDist_def] at hdist_lt
            linarith)
        exact (Group.finite_cayleyBall hS.finite R).mem_toFinset.mpr
          (hS.cayleyWordLength_le_iff.mp hnat_le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le K₀
    have hsum : (Finset.univ : Finset (Fin n → Fin 2)).card ≤ I.card * K₀ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := I)
        (fun v _ ↦ hφ_mem v)]
      exact (Finset.sum_le_card_nsmul I _ K₀ hfib).trans_eq (smul_eq_mul _ _)
    have hI_le : I.card ≤ 2 * (A₀ * n + B₀) + 2 := by
      have hceilB : ⌈B⌉₊ ≤ A₀ * n + B₀ := by
        have h1 : L * (M : ℝ) ≤ (A₀ : ℝ) := by
          have := Nat.le_ceil (L * (M : ℝ)); push_cast [A₀]; linarith
        have h2 : C ≤ (B₀ : ℝ) := by have := Nat.le_ceil C; push_cast [B₀]; linarith
        have hn1 : L * ((n : ℝ) * (M : ℝ)) ≤ (A₀ : ℝ) * (n : ℝ) := by
          rw [mul_comm (n : ℝ) (M : ℝ), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
        exact Nat.ceil_le.mpr (by push_cast [B]; linarith)
      have hlohi : lo ≤ hi := Int.floor_mono (by linarith)
      have hI_card : (I.card : ℤ) = hi + 1 - lo := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hdiff_le : hi + 1 - lo ≤ 2 * (⌈B⌉₊ : ℤ) + 2 := by
        have := Int.sub_one_lt_floor (f 1 - B); have := Int.floor_le (f 1 + B)
        have := Nat.le_ceil B
        exact Int.le_of_lt (by exact_mod_cast (by push_cast; linarith :
          ((hi + 1 - lo : ℤ) : ℝ) < 2 * (⌈B⌉₊ : ℝ) + 2))
      exact_mod_cast (by omega : (I.card : ℤ) ≤ 2 * ((A₀ * n + B₀ : ℕ) : ℤ) + 2)
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Fin 2)).card := by simp [Fintype.card_fin]
      _ ≤ I.card * K₀ := hsum
      _ ≤ (2 * (A₀ * n + B₀) + 2) * K₀ := Nat.mul_le_mul_right K₀ hI_le
  let N : ℕ := (2 * A₀ + 2 * B₀ + 2) * K₀ + 10
  have hboundN := hcard_le N
  have hle_sq : (2 * (A₀ * N + B₀) + 2) * K₀ ≤ 2 * N ^ 2 := by
    have hB : 2 * B₀ + 2 ≤ (2 * B₀ + 2) * N := Nat.le_mul_of_pos_right _ (by omega)
    have hlin : 2 * (A₀ * N + B₀) + 2 ≤ (2 * A₀ + 2 * B₀ + 2) * N := by nlinarith
    calc (2 * (A₀ * N + B₀) + 2) * K₀ ≤ ((2 * A₀ + 2 * B₀ + 2) * N) * K₀ :=
        Nat.mul_le_mul_right K₀ hlin
      _ = ((2 * A₀ + 2 * B₀ + 2) * K₀) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
      _ ≤ 2 * N ^ 2 := by nlinarith
  have hlt : 2 * N ^ 2 < 2 ^ N := nat_two_mul_sq_lt_two_pow ((2 * A₀ + 2 * B₀ + 2) * K₀)
  omega

end PaperLib.FreeByCyclic
