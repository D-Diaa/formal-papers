module

public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Nat.Bitwise

/-!
# Nonsingular Bilinear Maps, Hurwitz–Radon Matrix Families, and Bitwise Disjointness

This module extends the canonical Hurwitz–Radon function `TauCeti.radonHurwitz` (from
`PaperLib.AlgebraicTopology.Sphere.RadonHurwitz`) with odd-power evaluation, dyadic ceiling
bounds (`2 ^ Nat.clog 2 (TauCeti.radonHurwitz d)`), and pairwise bitwise-AND (`&&&`) disjointness
identities; introduces **nonsingular bilinear maps** `LinearMap.IsNonsingularBilin`; constructs a
**Hurwitz–Radon matrix family** `Matrix.IsHurwitzRadonFamily` of `TauCeti.radonHurwitz d - 1` real
`d × d` matrices in every positive dimension `d ≥ 1` via Pauli/Kronecker Clifford extensions;
bridges matrix Hurwitz–Radon families to operator Hurwitz–Radon families
`TauCeti.IsHurwitzRadonFamily`; and establishes norm multiplicativity and nonsingularity of the
induced Euclidean bilinear map `Matrix.hurwitzRadonBilin : ℝ^(r + 1) × ℝ^d → ℝ^d`.

## Main declarations

- `Nat.radonHurwitz_eq_of_odd_mul_two_pow`, `Nat.radonHurwitz_lt_two_pow_padicValNat_succ`,
  `Nat.two_pow_clog_radonHurwitz_le_two_pow_padicValNat_succ`,
  `Nat.radonHurwitz_le_two_pow_clog`, `Nat.two_pow_clog_radonHurwitz_sub_add_one_le`,
  `Nat.two_pow_clog_radonHurwitz_sixteen`, `Nat.land_two_mul_radonHurwitz_sub_one`,
  `Nat.land_two_pow_clog_sub_radonHurwitz_sub_one`,
  `Nat.land_two_pow_clog_sub_radonHurwitz_two_mul`: odd-power evaluation, ceiling-logarithm
  bounds, and bitwise-AND (`&&&`) disjointness identities for `TauCeti.radonHurwitz`.
- `LinearMap.IsNonsingularBilin`, `LinearMap.isNonsingularBilin_iff`,
  `LinearMap.IsNonsingularBilin.injective_right`,
  `LinearMap.IsNonsingularBilin.comp_injective_left`,
  `LinearMap.IsNonsingularBilin.eq_zero_or_eq_zero_or_eq_zero`: nonsingular bilinear maps over a
  semiring or ring, preservation under injective restriction, and nonsingular trilinear composition.
- `Matrix.IsHurwitzRadonFamily`, `Matrix.toEuclideanEndo`,
  `Matrix.isHurwitzRadonFamily_toEuclideanEndo_iff`, `Matrix.exists_isHurwitzRadonFamily`:
  families of skew-symmetric, pairwise anticommuting real orthogonal complex structures,
  equivalence with `TauCeti.IsHurwitzRadonFamily` on `EuclideanSpace ℝ (Fin d)`, and existence of
  size `TauCeti.radonHurwitz d - 1` for every `d ≥ 1`.
- `Matrix.hurwitzRadonBilin`, `Matrix.IsHurwitzRadonFamily.norm_hurwitzRadonBilin`,
  `Matrix.IsHurwitzRadonFamily.isNonsingularBilin_hurwitzRadonBilin`,
  `LinearMap.exists_isNonsingularBilin_radonHurwitz`: the induced bilinear map on
  `EuclideanSpace ℝ`, its norm multiplicativity `‖B z x‖ = ‖z‖ * ‖x‖`, and the existence of a
  nonsingular bilinear map `ℝ^(TauCeti.radonHurwitz d) × ℝ^d → ℝ^d` for every `d ≥ 1`, alongside
  concrete witnesses for `d = 1, 2, 4, 8, 16` and a negative witness on `ℝ²`.
-/

public section

namespace Nat

private lemma padicValNat_two_of_odd {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  rw [padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hm.not_two_dvd_nat

/-- On `m * 2 ^ (4 * a + b)` with `m` odd and `b < 4`, `TauCeti.radonHurwitz` evaluates to
`2 ^ b + 8 * a`. -/
theorem radonHurwitz_eq_of_odd_mul_two_pow {m a b : ℕ} (hm : Odd m) (hb : b < 4) :
    TauCeti.radonHurwitz (m * 2 ^ (4 * a + b)) = 2 ^ b + 8 * a := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  rw [TauCeti.radonHurwitz_of_ne_zero (mul_ne_zero hm0 (by positivity)),
    TauCeti.radonHurwitzOfVal_def]
  have hval : padicValNat 2 (m * 2 ^ (4 * a + b)) = 4 * a + b := by
    rw [mul_comm, padicValNat_def, multiplicity_base_pow_mul Nat.one_lt_two hm0,
      ← padicValNat_def, padicValNat_two_of_odd hm, zero_add]
  rw [hval, Nat.add_comm]; congr 2 <;> omega

/-- Strict upper bound `TauCeti.radonHurwitz d < 2 ^ (padicValNat 2 d + 1)` for `0 < d`. -/
theorem radonHurwitz_lt_two_pow_padicValNat_succ {d : ℕ} (hd : 0 < d) :
    TauCeti.radonHurwitz d < 2 ^ (padicValNat 2 d + 1) := by
  have hle : TauCeti.radonHurwitz d ≤ 2 ^ padicValNat 2 d := by
    rw [TauCeti.radonHurwitz_of_ne_zero hd.ne']
    exact TauCeti.radonHurwitzOfVal_le_two_pow _
  have hpos : 0 < 2 ^ padicValNat 2 d := by positivity
  rw [Nat.pow_succ]; omega

/-- The smallest power of `2` at least `TauCeti.radonHurwitz d` is at most
`2 ^ (padicValNat 2 d + 1)` whenever `0 < d`. -/
theorem two_pow_clog_radonHurwitz_le_two_pow_padicValNat_succ {d : ℕ} (hd : 0 < d) :
    2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) ≤ 2 ^ (padicValNat 2 d + 1) :=
  Nat.pow_le_pow_right (by positivity)
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (radonHurwitz_lt_two_pow_padicValNat_succ hd).le)

/-- Upper bound `TauCeti.radonHurwitz d ≤ 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d)`. -/
theorem radonHurwitz_le_two_pow_clog {d : ℕ} :
    TauCeti.radonHurwitz d ≤ 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) :=
  Nat.le_pow_clog Nat.one_lt_two (TauCeti.radonHurwitz d)

/-- For `0 < d`, `2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d + 1 ≤
TauCeti.radonHurwitz d`. -/
theorem two_pow_clog_radonHurwitz_sub_add_one_le {d : ℕ} (hd : 0 < d) :
    2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d + 1 ≤
      TauCeti.radonHurwitz d := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (TauCeti.one_le_radonHurwitz hd)) with h1 | hgt1
  · rw [← h1]; simp
  · have hlt : 2 ^ (Nat.clog 2 (TauCeti.radonHurwitz d) - 1) < TauCeti.radonHurwitz d :=
      Nat.pow_pred_clog_lt_self 2 hgt1
    have hcpos := Nat.clog_pos Nat.one_lt_two hgt1
    have hpow : 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) =
        2 * 2 ^ (Nat.clog 2 (TauCeti.radonHurwitz d) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcpos, Nat.pow_succ, mul_comm]
    omega

/-- Concrete evaluation `2 ^ Nat.clog 2 (TauCeti.radonHurwitz 16) = 16`. -/
theorem two_pow_clog_radonHurwitz_sixteen :
    2 ^ Nat.clog 2 (TauCeti.radonHurwitz 16) = 16 := by
  rw [TauCeti.radonHurwitz_sixteen]; decide

private lemma testBit_eq_false_of_two_pow_dvd {n k i : ℕ} (hdvd : 2 ^ k ∣ n) (hi : i < k) :
    n.testBit i = false := by
  obtain ⟨m, rfl⟩ := hdvd
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hpow : 2 ^ (i + c + 1) * m = 2 ^ i * (2 * (2 ^ c * m)) := by
    rw [show i + c + 1 = i + (1 + c) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_cancel_left _ (by positivity)]; simp

/-- Bitwise disjointness `(2 * d) &&& (TauCeti.radonHurwitz d - 1) = 0` for `0 < d`. -/
theorem land_two_mul_radonHurwitz_sub_one {d : ℕ} (hd : 0 < d) :
    (2 * d) &&& (TauCeti.radonHurwitz d - 1) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land]
  rcases lt_or_ge i (padicValNat 2 d + 1) with hi | hi
  · have hdvd : 2 ^ (padicValNat 2 d + 1) ∣ 2 * d := by
      rw [Nat.pow_succ, mul_comm _ 2]
      exact mul_dvd_mul_left 2 (by rw [padicValNat_def]; exact pow_multiplicity_dvd 2 d)
    rw [testBit_eq_false_of_two_pow_dvd hdvd hi, Bool.false_and]
  · have hlt : TauCeti.radonHurwitz d - 1 < 2 ^ i := by
      calc
        TauCeti.radonHurwitz d - 1 < TauCeti.radonHurwitz d :=
          Nat.sub_lt (TauCeti.one_le_radonHurwitz hd) zero_lt_one
        _ ≤ 2 ^ padicValNat 2 d := by
          rw [TauCeti.radonHurwitz_of_ne_zero hd.ne']
          exact TauCeti.radonHurwitzOfVal_le_two_pow _
        _ < 2 ^ (padicValNat 2 d + 1) :=
          Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by positivity) hi
    rw [Nat.testBit_eq_false_of_lt hlt, Bool.and_false]

/-- Bitwise disjointness `(2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d) &&&
(TauCeti.radonHurwitz d - 1) = 0` for `0 < d`. -/
theorem land_two_pow_clog_sub_radonHurwitz_sub_one {d : ℕ} (hd : 0 < d) :
    (2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d) &&&
      (TauCeti.radonHurwitz d - 1) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land]
  have hpos : 0 < TauCeti.radonHurwitz d := TauCeti.one_le_radonHurwitz hd
  have hle : TauCeti.radonHurwitz d ≤ 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) :=
    radonHurwitz_le_two_pow_clog
  have hlt : TauCeti.radonHurwitz d - 1 < 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) := by omega
  have hbit : (2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d).testBit i =
      (decide (i < Nat.clog 2 (TauCeti.radonHurwitz d)) &&
        !(TauCeti.radonHurwitz d - 1).testBit i) := by
    have hsub : 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d =
        2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - (TauCeti.radonHurwitz d - 1 + 1) := by
      rw [Nat.sub_add_cancel hpos]
    rw [hsub, Nat.testBit_two_pow_sub_succ hlt]
  rw [hbit]
  cases (TauCeti.radonHurwitz d - 1).testBit i <;> simp

/-- Bitwise disjointness
`(2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d) &&& (2 * d) = 0` for
`0 < d`. -/
theorem land_two_pow_clog_sub_radonHurwitz_two_mul {d : ℕ} (hd : 0 < d) :
    (2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d) &&& (2 * d) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land]
  rcases lt_or_ge i (padicValNat 2 d + 1) with hi | hi
  · have hdvd : 2 ^ (padicValNat 2 d + 1) ∣ 2 * d := by
      rw [Nat.pow_succ, mul_comm _ 2]
      exact mul_dvd_mul_left 2 (by rw [padicValNat_def]; exact pow_multiplicity_dvd 2 d)
    rw [testBit_eq_false_of_two_pow_dvd hdvd hi, Bool.and_false]
  · have hlt : 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) - TauCeti.radonHurwitz d < 2 ^ i := by
      have hpos : 0 < TauCeti.radonHurwitz d := TauCeti.one_le_radonHurwitz hd
      have hle : TauCeti.radonHurwitz d ≤ 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) :=
        radonHurwitz_le_two_pow_clog
      have hclog : 2 ^ Nat.clog 2 (TauCeti.radonHurwitz d) ≤ 2 ^ (padicValNat 2 d + 1) :=
        two_pow_clog_radonHurwitz_le_two_pow_padicValNat_succ hd
      have hpow : 2 ^ (padicValNat 2 d + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by positivity) hi
      omega
    rw [Nat.testBit_eq_false_of_lt hlt, Bool.false_and]

end Nat

namespace LinearMap

section Semiring

variable {R M₁ M₂ N : Type*} [Semiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N]
  [Module R M₁] [Module R M₂] [Module R N] [SMulCommClass R R N]

/-- An `R`-bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] N` is *nonsingular* if `B x y = 0` implies
`x = 0` or `y = 0` for all `x : M₁` and `y : M₂`. -/
def IsNonsingularBilin (B : M₁ →ₗ[R] M₂ →ₗ[R] N) : Prop :=
  ∀ x y, B x y = 0 → x = 0 ∨ y = 0

/-- Definitional unfolding of `LinearMap.IsNonsingularBilin`. -/
theorem isNonsingularBilin_def (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    B.IsNonsingularBilin ↔ ∀ x y, B x y = 0 → x = 0 ∨ y = 0 := by
  rfl

@[simp, grind =]
theorem isNonsingularBilin_iff {B : M₁ →ₗ[R] M₂ →ₗ[R] N} :
    B.IsNonsingularBilin ↔ ∀ x y, x ≠ 0 → y ≠ 0 → B x y ≠ 0 := by
  rw [isNonsingularBilin_def]
  constructor
  · intro h x y hx hy hB
    exact (h x y hB).elim hx hy
  · intro h x y hB
    by_contra hxy
    push Not at hxy
    exact h x y hxy.1 hxy.2 hB

/-- An `R`-bilinear map is nonsingular if and only if `B x y = 0 ↔ x = 0 ∨ y = 0`. -/
theorem isNonsingularBilin_iff_eq_zero {B : M₁ →ₗ[R] M₂ →ₗ[R] N} :
    B.IsNonsingularBilin ↔ ∀ x y, B x y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [isNonsingularBilin_def]
  refine ⟨fun h x y ↦ ⟨h x y, ?_⟩, fun h x y ↦ (h x y).mp⟩
  rintro (rfl | rfl) <;> simp

namespace IsNonsingularBilin

/-- If `B` is nonsingular and `B x y = 0`, then `x = 0` or `y = 0`. -/
theorem eq_zero_or_eq_zero {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {x : M₁} {y : M₂} (h : B x y = 0) : x = 0 ∨ y = 0 :=
  hB x y h

/-- If `B` is nonsingular and `x ≠ 0`, `y ≠ 0`, then `B x y ≠ 0`. -/
theorem ne_zero {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {x : M₁} {y : M₂} (hx : x ≠ 0) (hy : y ≠ 0) : B x y ≠ 0 :=
  isNonsingularBilin_iff.mp hB x y hx hy

/-- Flipping the arguments of a nonsingular bilinear map preserves nonsingularity. -/
theorem flip {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin) :
    B.flip.IsNonsingularBilin := by
  intro y x h
  exact (hB.eq_zero_or_eq_zero h).symm

/-- Restricting the first argument of a nonsingular bilinear map along an injective linear map
preserves nonsingularity. -/
theorem comp_injective_left {M₁' : Type*} [AddCommMonoid M₁'] [Module R M₁']
    {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {f : M₁' →ₗ[R] M₁} (hf : Function.Injective f) :
    (B.comp f).IsNonsingularBilin := by
  intro x y h
  rcases hB.eq_zero_or_eq_zero h with hfx | hy
  · exact Or.inl (hf (hfx.trans (map_zero f).symm))
  · exact Or.inr hy

/-- Restricting the second argument of a nonsingular bilinear map along an injective linear map
preserves nonsingularity. -/
theorem comp_injective_right {M₂' : Type*} [AddCommMonoid M₂'] [Module R M₂']
    {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {g : M₂' →ₗ[R] M₂} (hg : Function.Injective g) :
    (B.compl₂ g).IsNonsingularBilin := by
  intro x y h
  rcases hB.eq_zero_or_eq_zero h with hx | hgy
  · exact Or.inl hx
  · exact Or.inr (hg (hgy.trans (map_zero g).symm))

/-- Postcomposing a nonsingular bilinear map with an injective linear map preserves
nonsingularity. -/
theorem comp_injective {R' P₁ P₂ Q Q' : Type*} [CommSemiring R']
    [AddCommMonoid P₁] [AddCommMonoid P₂] [AddCommMonoid Q] [AddCommMonoid Q']
    [Module R' P₁] [Module R' P₂] [Module R' Q] [Module R' Q']
    {B : P₁ →ₗ[R'] P₂ →ₗ[R'] Q} (hB : B.IsNonsingularBilin)
    {h : Q →ₗ[R'] Q'} (hh : Function.Injective h) :
    (B.compr₂ h).IsNonsingularBilin := by
  intro x y hxy
  exact hB.eq_zero_or_eq_zero (hh (hxy.trans (map_zero h).symm))

/-- Composing two nonsingular bilinear maps `B₁ : M₁ →ₗ[R] N →ₗ[R] N` and
`B₂ : M₂ →ₗ[R] M₃ →ₗ[R] N` produces a nonsingular trilinear expression: `B₁ w (B₂ z x) = 0`
implies `w = 0 ∨ z = 0 ∨ x = 0`. -/
theorem eq_zero_or_eq_zero_or_eq_zero {M₃ : Type*} [AddCommMonoid M₃] [Module R M₃]
    {B₁ : M₁ →ₗ[R] N →ₗ[R] N} {B₂ : M₂ →ₗ[R] M₃ →ₗ[R] N}
    (hB₁ : B₁.IsNonsingularBilin) (hB₂ : B₂.IsNonsingularBilin)
    {w : M₁} {z : M₂} {x : M₃} (h : B₁ w (B₂ z x) = 0) :
    w = 0 ∨ z = 0 ∨ x = 0 := by
  rcases hB₁.eq_zero_or_eq_zero h with hw | hzx
  · exact Or.inl hw
  · exact Or.inr (hB₂.eq_zero_or_eq_zero hzx)

end IsNonsingularBilin

end Semiring

section Ring

variable {R M₁ M₂ N : Type*} [Ring R]
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N]
  [Module R M₁] [Module R M₂] [Module R N] [SMulCommClass R R N]

namespace IsNonsingularBilin

/-- Evaluating a nonsingular bilinear map over a ring at any nonzero first argument `x ≠ 0` gives
an injective linear map `B x : M₂ →ₗ[R] N`. -/
theorem injective_right {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {x : M₁} (hx : x ≠ 0) : Function.Injective (B x) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  exact (hB.eq_zero_or_eq_zero hy).resolve_left hx

/-- Evaluating the flipped nonsingular bilinear map over a ring at any nonzero second argument
`y ≠ 0` gives an injective linear map `B.flip y : M₁ →ₗ[R] N`. -/
theorem injective_left {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : B.IsNonsingularBilin)
    {y : M₂} (hy : y ≠ 0) : Function.Injective (B.flip y) :=
  hB.flip.injective_right hy

end IsNonsingularBilin

end Ring

end LinearMap

namespace Matrix

/-- A family of `r` real `d × d` matrices `A` is a *Hurwitz–Radon family* if every `A i` is
skew-symmetric (`(A i)ᵀ = -A i`), squares to `-1` (`A i * A i = -1`), and pairwise anticommutes
(`A i * A j = -(A j * A i)` for `i ≠ j`). -/
def IsHurwitzRadonFamily {d r : ℕ} (A : Fin r → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, (A i)ᵀ = -A i) ∧ (∀ i, A i * A i = -1) ∧ (∀ i j, i ≠ j → A i * A j = -(A j * A i))

/-- Definitional unfolding of `Matrix.IsHurwitzRadonFamily`. -/
theorem isHurwitzRadonFamily_def {d r : ℕ} (A : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    IsHurwitzRadonFamily A ↔
      (∀ i, (A i)ᵀ = -A i) ∧ (∀ i, A i * A i = -1) ∧
        (∀ i j, i ≠ j → A i * A j = -(A j * A i)) := by
  rfl

@[simp, grind =]
theorem isHurwitzRadonFamily_iff {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ} :
    IsHurwitzRadonFamily A ↔
      (∀ i, (A i)ᵀ = -A i) ∧ (∀ i, A i * A i = -1) ∧
        (∀ i j, i ≠ j → A i * A j = -(A j * A i)) := by
  rfl

namespace IsHurwitzRadonFamily

/-- Every matrix in a Hurwitz–Radon family is skew-symmetric. -/
theorem transpose_eq_neg {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (i : Fin r) : (A i)ᵀ = -A i :=
  hA.1 i

/-- Every matrix in a Hurwitz–Radon family squares to `-1`. -/
theorem mul_self_eq_neg_one {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (i : Fin r) : A i * A i = -1 :=
  hA.2.1 i

/-- Distinct matrices in a Hurwitz–Radon family anticommute. -/
theorem mul_eq_neg_mul_of_ne {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) {i j : Fin r} (hij : i ≠ j) :
    A i * A j = -(A j * A i) :=
  hA.2.2 i j hij

/-- Every matrix in a Hurwitz–Radon family is orthogonal: `(A i)ᵀ * A i = 1`. -/
theorem transpose_mul_self {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (i : Fin r) : (A i)ᵀ * A i = 1 := by
  rw [hA.transpose_eq_neg i, Matrix.neg_mul, hA.mul_self_eq_neg_one i, neg_neg]

end IsHurwitzRadonFamily

/-- The real linear endomorphism of `EuclideanSpace ℝ (Fin d)` induced by a `d × d` matrix `M`. -/
noncomputable def toEuclideanEndo {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

@[simp, grind =]
theorem toEuclideanEndo_apply_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (toEuclideanEndo M x).ofLp = M *ᵥ x.ofLp := by
  simp [toEuclideanEndo]

private lemma inner_toEuclideanEndo {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (toEuclideanEndo M x) y = (M *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  simp [toEuclideanEndo, dotProduct, mul_comm]

/-- Compatibility bridge: a tuple `A : Fin r → Matrix (Fin d) (Fin d) ℝ` is a matrix
Hurwitz–Radon family if and only if its induced Euclidean endomorphisms
`fun i ↦ Matrix.toEuclideanEndo (A i)` form an operator Hurwitz–Radon family
`TauCeti.IsHurwitzRadonFamily` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isHurwitzRadonFamily_toEuclideanEndo_iff {d r : ℕ}
    (A : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.IsHurwitzRadonFamily r (fun i ↦ toEuclideanEndo (A i)) ↔
      IsHurwitzRadonFamily A := by
  refine ⟨fun hJ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun hA ↦ TauCeti.isHurwitzRadonFamily_iff.mpr
      ⟨fun i x y ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_⟩⟩
  · ext a b
    have hinner := hJ.skew_adjoint i (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    rw [inner_toEuclideanEndo, real_inner_comm, inner_toEuclideanEndo] at hinner
    change (A i *ᵥ Pi.single a 1) ⬝ᵥ Pi.single b 1 =
      -((A i *ᵥ Pi.single b 1) ⬝ᵥ Pi.single a 1) at hinner
    simpa [Matrix.mulVec_single, dotProduct_single] using hinner
  · ext a b
    have hsq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a)
      (hJ.sq_eq_neg i (EuclideanSpace.single b 1))
    simp only [toEuclideanEndo_apply_ofLp, Matrix.mulVec_mulVec] at hsq
    change ((A i * A i) *ᵥ Pi.single b 1) a = -(Pi.single b 1 : Fin d → ℝ) a at hsq
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hsq
  · ext a b
    have hanti := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a)
      (hJ.anticomm hij (EuclideanSpace.single b 1))
    simp only [WithLp.ofLp_add, toEuclideanEndo_apply_ofLp, Matrix.mulVec_mulVec,
      Pi.add_apply] at hanti
    change ((A i * A j) *ᵥ Pi.single b 1) a + ((A j * A i) *ᵥ Pi.single b 1) a = 0 at hanti
    simp only [Matrix.mulVec_single] at hanti
    simpa [Matrix.neg_apply] using add_eq_zero_iff_eq_neg.mp hanti
  · rw [inner_toEuclideanEndo, real_inner_comm, inner_toEuclideanEndo, dotProduct_comm _ y.ofLp,
      ← Matrix.dotProduct_transpose_mulVec, hA.transpose_eq_neg i, Matrix.neg_mulVec,
      dotProduct_neg, dotProduct_comm]
  · ext a
    simp [toEuclideanEndo_apply_ofLp, Matrix.mulVec_mulVec, hA.mul_self_eq_neg_one i,
      Matrix.neg_mulVec, Matrix.one_mulVec]
  · ext a
    simp [toEuclideanEndo_apply_ofLp, Matrix.mulVec_mulVec, hA.mul_eq_neg_mul_of_ne hij,
      Matrix.neg_mulVec]

section Construction

open scoped Kronecker

private def pauliP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

private def pauliQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0

private def pauliE : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (if i = 0 then -1 else 1)

private lemma pauli_props :
    pauliPᵀ = pauliP ∧ pauliP * pauliP = 1 ∧
    pauliQᵀ = pauliQ ∧ pauliQ * pauliQ = 1 ∧
    pauliEᵀ = -pauliE ∧ pauliE * pauliE = -1 ∧
    pauliP * pauliQ = -(pauliQ * pauliP) ∧
    pauliP * pauliE = -(pauliE * pauliP) ∧
    pauliQ * pauliE = -(pauliE * pauliQ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliP, pauliQ, pauliE, Matrix.mul_apply, Fin.sum_univ_two])

private def kronFin {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)

private lemma kronFin_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) : (kronFin M N)ᵀ = kronFin Mᵀ Nᵀ :=
  Matrix.ext fun _ _ ↦ rfl

private lemma kronFin_mul {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ)
    (N₁ N₂ : Matrix (Fin n) (Fin n) ℝ) :
    kronFin M₁ N₁ * kronFin M₂ N₂ = kronFin (M₁ * M₂) (N₁ * N₂) := by
  dsimp [kronFin]; rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

private lemma kronFin_one {m n : ℕ} :
    kronFin (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  dsimp [kronFin]; rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private lemma kronFin_neg_left {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) : kronFin (-M) N = -kronFin M N := by
  ext i j; simp [kronFin]

private lemma kronFin_neg_right {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) : kronFin M (-N) = -kronFin M N := by
  ext i j; simp [kronFin]

private def IsExtendedHRFamily {d r : ℕ}
    (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsHurwitzRadonFamily A ∧ Sᵀ = S ∧ S * S = 1 ∧ ∀ i, A i * S = -(S * A i)

private lemma isHurwitzRadonFamily_cast {d₁ d₂ r₁ r₂ : ℕ} (hd : d₁ = d₂) (hr : r₁ = r₂)
    {A : Fin r₁ → Matrix (Fin d₁) (Fin d₁) ℝ} (hA : IsHurwitzRadonFamily A) :
    ∃ B : Fin r₂ → Matrix (Fin d₂) (Fin d₂) ℝ, IsHurwitzRadonFamily B := by
  subst hd; subst hr; exact ⟨A, hA⟩

private lemma isHurwitzRadonFamily_one :
    IsHurwitzRadonFamily (Fin.elim0 : Fin 0 → Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

private lemma isExtendedHRFamily_two_mul {d r : ℕ}
    {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : IsHurwitzRadonFamily A) :
    IsExtendedHRFamily
      (Fin.cons (kronFin pauliE (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i ↦ kronFin pauliQ (A i)))
      (kronFin pauliP (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨hPt, hP2, hQt, hQ2, hEt, hE2, hPQ, hPE, hQE⟩ := pauli_props
  have hEP : pauliE * pauliP = -(pauliP * pauliE) := by rw [hPE, neg_neg]
  have hQP : pauliQ * pauliP = -(pauliP * pauliQ) := by rw [hPQ, neg_neg]
  have hEQ : pauliE * pauliQ = -(pauliQ * pauliE) := by rw [hQE, neg_neg]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]; rw [kronFin_transpose, hEt, Matrix.transpose_one, kronFin_neg_left]
    · simp only [Fin.cons_succ]
      rw [kronFin_transpose, hQt, hA.transpose_eq_neg j, kronFin_neg_right]
  · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      rw [kronFin_mul, hE2, Matrix.mul_one, kronFin_neg_left, kronFin_one]
    · simp only [Fin.cons_succ]
      rw [kronFin_mul, hQ2, hA.mul_self_eq_neg_one j, kronFin_neg_right, kronFin_one]
  · intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro hij; exact False.elim (hij rfl)
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hEQ, kronFin_neg_left]
    · intro _; simp only [Fin.cons_succ, Fin.cons_zero]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, hQE, kronFin_neg_left]
    · intro hij; simp only [Fin.cons_succ]
      rw [kronFin_mul, kronFin_mul, hQ2,
        hA.mul_eq_neg_mul_of_ne (fun h ↦ hij (congrArg Fin.succ h)), kronFin_neg_right]
  · rw [kronFin_transpose, hPt, Matrix.transpose_one]
  · rw [kronFin_mul, hP2, Matrix.mul_one, kronFin_one]
  · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, hEP, kronFin_neg_left]
    · simp only [Fin.cons_succ]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, hQP, kronFin_neg_left]

private lemma isHurwitzRadonFamily_tensor_extended {d₁ r₁ d₂ r₂ : ℕ}
    {M : Fin r₁ → Matrix (Fin d₁) (Fin d₁) ℝ} {S : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hM : IsExtendedHRFamily M S)
    {A : Fin r₂ → Matrix (Fin d₂) (Fin d₂) ℝ} (hA : IsHurwitzRadonFamily A) :
    IsHurwitzRadonFamily
      (Fin.addCases (fun i ↦ kronFin (M i) (1 : Matrix (Fin d₂) (Fin d₂) ℝ))
        (fun j ↦ kronFin S (A j))) := by
  obtain ⟨hM_hr, hSt, hS2, hMS⟩ := hM
  refine ⟨?_, ?_, ?_⟩
  · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]
      rw [kronFin_transpose, hM_hr.transpose_eq_neg i, Matrix.transpose_one, kronFin_neg_left]
    · simp only [Fin.addCases_right]
      rw [kronFin_transpose, hSt, hA.transpose_eq_neg j, kronFin_neg_right]
  · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]
      rw [kronFin_mul, hM_hr.mul_self_eq_neg_one i, Matrix.mul_one, kronFin_neg_left, kronFin_one]
    · simp only [Fin.addCases_right]
      rw [kronFin_mul, hS2, hA.mul_self_eq_neg_one j, kronFin_neg_right, kronFin_one]
  · intro k₁ k₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁ <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
    · intro hne; simp only [Fin.addCases_left]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one,
        hM_hr.mul_eq_neg_mul_of_ne (fun h ↦ hne (congrArg (Fin.castAdd r₂) h)), kronFin_neg_left]
    · intro _; simp only [Fin.addCases_left, Fin.addCases_right]
      rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hMS i₁, kronFin_neg_left]
    · intro _; simp only [Fin.addCases_right, Fin.addCases_left]
      have hSM : S * M i₂ = -(M i₂ * S) := by rw [hMS i₂, neg_neg]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, hSM, kronFin_neg_left]
    · intro hne; simp only [Fin.addCases_right]
      rw [kronFin_mul, kronFin_mul, hS2,
        hA.mul_eq_neg_mul_of_ne (fun h ↦ hne (congrArg (Fin.natAdd r₁) h)), kronFin_neg_right]

private def hrTwo : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  Fin.cons pauliE Fin.elim0

private lemma isHurwitzRadonFamily_two : IsHurwitzRadonFamily hrTwo := by
  obtain ⟨_, _, _, _, hEt, hE2, _, _, _⟩ := pauli_props
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; exact hEt
  · fin_cases i; exact hE2
  · fin_cases i; fin_cases j; exact False.elim (hij rfl)

private lemma isHurwitzRadonFamily_two_mul_comm {d r₁ r₂ : ℕ}
    {A : Fin r₁ → Matrix (Fin d) (Fin d) ℝ} {B : Fin r₂ → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (hB : IsHurwitzRadonFamily B)
    (hComm : ∀ i j, A i * B j = B j * A i) :
    IsHurwitzRadonFamily
      (Fin.addCases
        (Fin.cons (kronFin pauliE (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i ↦ kronFin pauliQ (A i)))
        (fun j ↦ kronFin pauliP (B j))) := by
  obtain ⟨hPt, hP2, _, _, _, _, hPQ, hPE, _⟩ := pauli_props
  have hEP : pauliE * pauliP = -(pauliP * pauliE) := by rw [hPE, neg_neg]
  have hQP : pauliQ * pauliP = -(pauliP * pauliQ) := by rw [hPQ, neg_neg]
  obtain ⟨hLeft, -, -, -⟩ := isExtendedHRFamily_two_mul hA
  refine ⟨?_, ?_, ?_⟩
  · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]; exact hLeft.transpose_eq_neg i
    · simp only [Fin.addCases_right]
      rw [kronFin_transpose, hPt, hB.transpose_eq_neg j, kronFin_neg_right]
  · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]; exact hLeft.mul_self_eq_neg_one i
    · simp only [Fin.addCases_right]
      rw [kronFin_mul, hP2, hB.mul_self_eq_neg_one j, kronFin_neg_right, kronFin_one]
  · intro k₁ k₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁ <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
    · intro hne; simp only [Fin.addCases_left]
      exact hLeft.mul_eq_neg_mul_of_ne fun h ↦ hne (congrArg (Fin.castAdd r₂) h)
    · intro _; simp only [Fin.addCases_left, Fin.addCases_right]
      refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁
      · simp only [Fin.cons_zero]
        rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hEP, kronFin_neg_left]
      · simp only [Fin.cons_succ]
        rw [kronFin_mul, kronFin_mul, hQP, hComm i₁' j₂, kronFin_neg_left]
    · intro _; simp only [Fin.addCases_right, Fin.addCases_left]
      refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂
      · simp only [Fin.cons_zero]
        rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, hPE, kronFin_neg_left]
      · simp only [Fin.cons_succ]
        rw [kronFin_mul, kronFin_mul, hPQ, ← hComm i₂' j₁, kronFin_neg_left]
    · intro hne; simp only [Fin.addCases_right]
      rw [kronFin_mul, kronFin_mul, hP2,
        hB.mul_eq_neg_mul_of_ne (fun h ↦ hne (congrArg (Fin.natAdd (r₁ + 1)) h)), kronFin_neg_right]

private def hrFour : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  Fin.cons (kronFin pauliE 1)
    (Fin.cons (kronFin pauliQ pauliE) (Fin.cons (kronFin pauliP pauliE) Fin.elim0))

private lemma isHurwitzRadonFamily_four : IsHurwitzRadonFamily hrFour := by
  have h := isHurwitzRadonFamily_two_mul_comm isHurwitzRadonFamily_two isHurwitzRadonFamily_two
    fun i j ↦ by fin_cases i; fin_cases j; rfl
  have heq : (fun k : Fin ((1 + 1) + 1) ↦
      Fin.addCases (Fin.cons (kronFin pauliE 1) (fun i ↦ kronFin pauliQ (hrTwo i)))
        (fun j ↦ kronFin pauliP (hrTwo j)) k) = hrFour := by
    ext i : 1
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k ↦ k.elim0)) i <;> rfl
  rwa [heq] at h

private lemma isHurwitzRadonFamily_submatrix_equiv {d r : ℕ}
    {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : IsHurwitzRadonFamily A) (σ : Fin d ≃ Fin d) :
    IsHurwitzRadonFamily (fun i ↦ (A i).submatrix σ σ) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change ((A i).submatrix σ σ)ᵀ = -(A i).submatrix σ σ
    have ht : ((A i).submatrix σ σ)ᵀ = (A i)ᵀ.submatrix σ σ := rfl
    rw [ht, hA.transpose_eq_neg i]; rfl
  · rw [Matrix.submatrix_mul_equiv, hA.mul_self_eq_neg_one i]
    ext a b; simp [Matrix.one_apply]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hA.mul_eq_neg_mul_of_ne hij]
    rfl

private lemma exists_hr_eight :
    ∃ A : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ, IsHurwitzRadonFamily A := by
  let σ : Fin (2 * 2) ≃ Fin (2 * 2) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv)
  have hswap : ∀ M N : Matrix (Fin 2) (Fin 2) ℝ, (kronFin M N).submatrix σ σ = kronFin N M := by
    intro M N; ext a b; simp [kronFin, σ, mul_comm]
  let hrFourOpp : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := fun j ↦ (hrFour j).submatrix σ σ
  have hOpp : IsHurwitzRadonFamily hrFourOpp :=
    isHurwitzRadonFamily_submatrix_equiv isHurwitzRadonFamily_four σ
  obtain ⟨_, _, _, _, _, _, _, hPE, hQE⟩ := pauli_props
  have hEP : pauliE * pauliP = -(pauliP * pauliE) := by rw [hPE, neg_neg]
  have hEQ : pauliE * pauliQ = -(pauliQ * pauliE) := by rw [hQE, neg_neg]
  have hComm : ∀ i j, hrFour i * hrFourOpp j = hrFourOpp j * hrFour i := by
    intro i j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k ↦ k.elim0)) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k ↦ k.elim0)) j <;>
      dsimp only [hrFourOpp, hrFour] <;>
      simp only [Fin.cons_zero, Fin.cons_succ, hswap]
    · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [kronFin_mul, kronFin_mul, hEQ, kronFin_neg_left, kronFin_neg_right]
    · rw [kronFin_mul, kronFin_mul, hQE, hEP, kronFin_neg_left, kronFin_neg_right, neg_neg]
    · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [kronFin_mul, kronFin_mul, hPE, hEQ, kronFin_neg_left, kronFin_neg_right, neg_neg]
    · rw [kronFin_mul, kronFin_mul, hEP, kronFin_neg_left, kronFin_neg_right]
  exact isHurwitzRadonFamily_cast (by omega) (by omega)
    (isHurwitzRadonFamily_two_mul_comm isHurwitzRadonFamily_four hOpp hComm)

private lemma exists_isHurwitzRadonFamily_sixteen_mul {d r : ℕ}
    {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : IsHurwitzRadonFamily A) :
    ∃ B : Fin (r + 8) → Matrix (Fin (16 * d)) (Fin (16 * d)) ℝ, IsHurwitzRadonFamily B := by
  obtain ⟨B₈, hB₈⟩ := exists_hr_eight
  exact isHurwitzRadonFamily_cast (by omega) (by omega)
    (isHurwitzRadonFamily_tensor_extended (isExtendedHRFamily_two_mul hB₈) hA)

private lemma isHurwitzRadonFamily_one_kronFin (m : ℕ) {d r : ℕ}
    {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : IsHurwitzRadonFamily A) :
    IsHurwitzRadonFamily (fun i ↦ kronFin (1 : Matrix (Fin m) (Fin m) ℝ) (A i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [kronFin_transpose, Matrix.transpose_one, hA.transpose_eq_neg i, kronFin_neg_right]
  · rw [kronFin_mul, Matrix.mul_one, hA.mul_self_eq_neg_one i, kronFin_neg_right, kronFin_one]
  · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, hA.mul_eq_neg_mul_of_ne hij, kronFin_neg_right]

private lemma exists_isHurwitzRadonFamily_two_pow (k : ℕ) :
    ∃ A : Fin (2 ^ (k % 4) + 8 * (k / 4) - 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ,
      IsHurwitzRadonFamily A := by
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hb : k % 4 < 4 := Nat.mod_lt k (by positivity)
  set a := k / 4
  set b := k % 4
  suffices ∀ n, ∃ A : Fin (2 ^ b + 8 * n - 1) →
      Matrix (Fin (2 ^ (4 * n + b))) (Fin (2 ^ (4 * n + b))) ℝ, IsHurwitzRadonFamily A by
    obtain ⟨A, hA⟩ := this a
    exact isHurwitzRadonFamily_cast (congrArg (2 ^ ·) hk.symm) rfl hA
  intro n
  induction n with
  | zero =>
    interval_cases b
    · exact isHurwitzRadonFamily_cast rfl rfl isHurwitzRadonFamily_one
    · exact isHurwitzRadonFamily_cast rfl rfl isHurwitzRadonFamily_two
    · exact isHurwitzRadonFamily_cast (by omega) (by omega) isHurwitzRadonFamily_four
    · exact exists_hr_eight
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := exists_isHurwitzRadonFamily_sixteen_mul hA
    have hd : 16 * 2 ^ (4 * n + b) = 2 ^ (4 * (n + 1) + b) := by
      have h1 : 4 * (n + 1) + b = 4 + (4 * n + b) := by omega
      have h16 : (16 : ℕ) = 2 ^ 4 := rfl
      rw [h1, h16, ← Nat.pow_add]
    have hr : (2 ^ b + 8 * n - 1) + 8 = 2 ^ b + 8 * (n + 1) - 1 := by
      have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by positivity)
      omega
    exact isHurwitzRadonFamily_cast hd hr hB

/-- Every positive dimension `d ≥ 1` admits a Hurwitz–Radon family of
`TauCeti.radonHurwitz d - 1` real `d × d` matrices. -/
theorem exists_isHurwitzRadonFamily (d : ℕ) (hd : 0 < d) :
    ∃ A : Fin (TauCeti.radonHurwitz d - 1) → Matrix (Fin d) (Fin d) ℝ,
      IsHurwitzRadonFamily A := by
  set k := padicValNat 2 d
  set m := d.divMaxPow 2
  have hd_eq : m * 2 ^ k = d := Nat.divMaxPow_mul_pow_padicValNat 2 d
  obtain ⟨A₀, hA₀⟩ := exists_isHurwitzRadonFamily_two_pow k
  have hAm := isHurwitzRadonFamily_one_kronFin m hA₀
  have hr : 2 ^ (k % 4) + 8 * (k / 4) - 1 = TauCeti.radonHurwitz d - 1 := by
    rw [TauCeti.radonHurwitz_of_ne_zero hd.ne', TauCeti.radonHurwitzOfVal_def, Nat.add_comm]
  exact isHurwitzRadonFamily_cast hd_eq hr hAm

end Construction

section Bilin

/-- Given `r` real `d × d` matrices `A : Fin r → Matrix (Fin d) (Fin d) ℝ`, the associated
`ℝ`-bilinear map `ℝ^(r + 1) × ℝ^d → ℝ^d` sending
`(z, x) ↦ z 0 • x + ∑ i : Fin r, z i.succ • WithLp.toLp 2 (A i *ᵥ x.ofLp)`. -/
noncomputable def hurwitzRadonBilin {d r : ℕ} (A : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mk₂ ℝ
    (fun z x ↦ z 0 • x + ∑ i : Fin r, z i.succ • WithLp.toLp 2 (A i *ᵥ x.ofLp))
    (fun z₁ z₂ x ↦ by
      simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      abel)
    (fun c z x ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add])
    (fun z x₁ x₂ ↦ by
      simp only [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add, smul_add,
        Finset.sum_add_distrib]
      abel)
    (fun c z x ↦ by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, smul_comm _ c,
        Finset.smul_sum, smul_add])

/-- Explicit formula for `Matrix.hurwitzRadonBilin`. -/
theorem hurwitzRadonBilin_def {d r : ℕ} (A : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin (r + 1))) (x : EuclideanSpace ℝ (Fin d)) :
    hurwitzRadonBilin A z x =
      z 0 • x + ∑ i : Fin r, z i.succ • WithLp.toLp 2 (A i *ᵥ x.ofLp) := by
  rfl

@[simp, grind =]
theorem hurwitzRadonBilin_apply_ofLp {d r : ℕ} (A : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin (r + 1))) (x : EuclideanSpace ℝ (Fin d)) :
    (hurwitzRadonBilin A z x).ofLp =
      z.ofLp 0 • x.ofLp + ∑ i : Fin r, z.ofLp i.succ • (A i *ᵥ x.ofLp) := by
  ext k
  simp [hurwitzRadonBilin_def]

namespace IsHurwitzRadonFamily

private lemma dotProduct_mulVec_self_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = -M) (v : Fin d → ℝ) : v ⬝ᵥ (M *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (M *ᵥ v) = -(v ⬝ᵥ (M *ᵥ v)) := by
    calc
      v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ v) := (Matrix.dotProduct_transpose_mulVec M v v).symm
      _ = v ⬝ᵥ ((-M) *ᵥ v) := by rw [hM]
      _ = -(v ⬝ᵥ (M *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

private lemma dotProduct_mulVec_mulVec_self {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (i : Fin r) (v : Fin d → ℝ) :
    (A i *ᵥ v) ⬝ᵥ (A i *ᵥ v) = v ⬝ᵥ v := by
  calc
    (A i *ᵥ v) ⬝ᵥ (A i *ᵥ v) = v ⬝ᵥ ((A i)ᵀ *ᵥ (A i *ᵥ v)) := by
      rw [Matrix.dotProduct_transpose_mulVec]
    _ = v ⬝ᵥ (((A i)ᵀ * A i) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [hA.transpose_mul_self i, Matrix.one_mulVec]

private lemma dotProduct_mulVec_mulVec_of_ne {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) {i j : Fin r} (hij : i ≠ j) (v : Fin d → ℝ) :
    (A i *ᵥ v) ⬝ᵥ (A j *ᵥ v) = 0 := by
  have hskew : ((A i)ᵀ * A j)ᵀ = -((A i)ᵀ * A j) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA.transpose_eq_neg i,
      hA.transpose_eq_neg j, Matrix.neg_mul, Matrix.neg_mul,
      hA.mul_eq_neg_mul_of_ne hij.symm, neg_neg]
  calc
    (A i *ᵥ v) ⬝ᵥ (A j *ᵥ v) = (A j *ᵥ v) ⬝ᵥ (A i *ᵥ v) := dotProduct_comm _ _
    _ = v ⬝ᵥ ((A i)ᵀ *ᵥ (A j *ᵥ v)) := (Matrix.dotProduct_transpose_mulVec (A i) v _).symm
    _ = v ⬝ᵥ (((A i)ᵀ * A j) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := dotProduct_mulVec_self_eq_zero hskew v

/-- Norm-square multiplicativity for the Hurwitz–Radon bilinear map of any Hurwitz–Radon matrix
family: `‖hurwitzRadonBilin A z x‖ ^ 2 = ‖z‖ ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_sq_hurwitzRadonBilin {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (z : EuclideanSpace ℝ (Fin (r + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hurwitzRadonBilin A z x‖ ^ 2 = ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
  let u : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cons x (fun i ↦ WithLp.toLp 2 (A i *ᵥ x.ofLp))
  have hsum : hurwitzRadonBilin A z x = ∑ p : Fin (r + 1), z p • u p := by
    rw [hurwitzRadonBilin_def, Fin.sum_univ_succ]
    rfl
  have hinner_self : ∀ p : Fin (r + 1), inner ℝ (u p) (u p) = ‖x‖ ^ 2 := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp only [u, Fin.cons_zero]
      exact real_inner_self_eq_norm_sq x
    · simp only [u, Fin.cons_succ]
      change (A i *ᵥ x.ofLp) ⬝ᵥ star (A i *ᵥ x.ofLp) = ‖x‖ ^ 2
      rw [star_trivial, hA.dotProduct_mulVec_mulVec_self i x.ofLp,
        ← real_inner_self_eq_norm_sq x]
      change x.ofLp ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ star x.ofLp
      rw [star_trivial]
  have hinner_ne : ∀ p q : Fin (r + 1), p ≠ q → inner ℝ (u p) (u q) = 0 := by
    intro p q
    refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
    · intro hpq; exact False.elim (hpq rfl)
    · intro _; simp only [u, Fin.cons_zero, Fin.cons_succ]
      change (A j *ᵥ x.ofLp) ⬝ᵥ star x.ofLp = 0
      rw [star_trivial, dotProduct_comm]
      exact dotProduct_mulVec_self_eq_zero (hA.transpose_eq_neg j) x.ofLp
    · intro _; simp only [u, Fin.cons_succ, Fin.cons_zero]
      change x.ofLp ⬝ᵥ star (A i *ᵥ x.ofLp) = 0; rw [star_trivial]
      exact dotProduct_mulVec_self_eq_zero (hA.transpose_eq_neg i) x.ofLp
    · intro hpq; simp only [u, Fin.cons_succ]
      change (A j *ᵥ x.ofLp) ⬝ᵥ star (A i *ᵥ x.ofLp) = 0
      rw [star_trivial, dotProduct_comm]
      exact hA.dotProduct_mulVec_mulVec_of_ne (fun h ↦ hpq (congrArg Fin.succ h)) x.ofLp
  calc
    ‖hurwitzRadonBilin A z x‖ ^ 2
      = inner ℝ (∑ p : Fin (r + 1), z p • u p) (∑ q : Fin (r + 1), z q • u q) := by
        rw [← real_inner_self_eq_norm_sq, hsum]
    _ = ∑ p : Fin (r + 1), ∑ q : Fin (r + 1), z p * z q * inner ℝ (u p) (u q) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    _ = ∑ p : Fin (r + 1), z p ^ 2 * ‖x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · rw [hinner_self p]; ring
        · intro q _ hqp; rw [hinner_ne p q hqp.symm, mul_zero]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
    _ = ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq z]

/-- Norm multiplicativity for the Hurwitz–Radon bilinear map of any Hurwitz–Radon matrix family:
`‖hurwitzRadonBilin A z x‖ = ‖z‖ * ‖x‖`. -/
theorem norm_hurwitzRadonBilin {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) (z : EuclideanSpace ℝ (Fin (r + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hurwitzRadonBilin A z x‖ = ‖z‖ * ‖x‖ := by
  have hnonneg : 0 ≤ ‖z‖ * ‖x‖ := mul_nonneg (norm_nonneg z) (norm_nonneg x)
  rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, mul_pow, hA.norm_sq_hurwitzRadonBilin z x]

/-- The Hurwitz–Radon bilinear map associated to any Hurwitz–Radon matrix family is nonsingular. -/
theorem isNonsingularBilin_hurwitzRadonBilin {d r : ℕ} {A : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHurwitzRadonFamily A) :
    (hurwitzRadonBilin A).IsNonsingularBilin := by
  intro z x hzx
  have hnorm : ‖z‖ * ‖x‖ = 0 := by
    rw [← hA.norm_hurwitzRadonBilin z x, hzx, norm_zero]
  simpa [mul_eq_zero, norm_eq_zero] using hnorm

end IsHurwitzRadonFamily

end Bilin

end Matrix

namespace LinearMap

/-- Hurwitz–Radon theorem (existence direction): for every `d ≥ 1`, there exists a nonsingular
`ℝ`-bilinear map `ℝ^(TauCeti.radonHurwitz d) × ℝ^d → ℝ^d`. -/
theorem exists_isNonsingularBilin_radonHurwitz (d : ℕ) (hd : 0 < d) :
    ∃ B : EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz d)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      B.IsNonsingularBilin := by
  obtain ⟨A, hA⟩ := Matrix.exists_isHurwitzRadonFamily d hd
  have hpos : 0 < TauCeti.radonHurwitz d := TauCeti.one_le_radonHurwitz hd
  have hsub : TauCeti.radonHurwitz d - 1 + 1 = TauCeti.radonHurwitz d := Nat.sub_add_cancel hpos
  let f : EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz d - 1 + 1)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.cast hsub i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := by
    intro z₁ z₂ hz
    ext j
    have hj : z₁.ofLp (Fin.cast hsub (Fin.cast hsub.symm j)) =
        z₂.ofLp (Fin.cast hsub (Fin.cast hsub.symm j)) :=
      congr_fun (congrArg WithLp.ofLp hz) (Fin.cast hsub.symm j)
    simpa using hj
  exact ⟨(Matrix.hurwitzRadonBilin A).comp f,
    hA.isNonsingularBilin_hurwitzRadonBilin.comp_injective_left hf⟩

section Benchmarks

/-- Concrete positive witness (`d = 1`, `TauCeti.radonHurwitz 1 = 1`). -/
theorem exists_isNonsingularBilin_one :
    ∃ B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      B.IsNonsingularBilin := by
  have h := exists_isNonsingularBilin_radonHurwitz 1 (by positivity)
  rwa [TauCeti.radonHurwitz_one] at h

/-- Concrete positive witness (`d = 2`, `TauCeti.radonHurwitz 2 = 2`). -/
theorem exists_isNonsingularBilin_two :
    ∃ B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      B.IsNonsingularBilin := by
  have h := exists_isNonsingularBilin_radonHurwitz 2 (by positivity)
  rwa [TauCeti.radonHurwitz_two] at h

/-- Concrete positive witness (`d = 4`, `TauCeti.radonHurwitz 4 = 4`). -/
theorem exists_isNonsingularBilin_four :
    ∃ B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4),
      B.IsNonsingularBilin := by
  have h := exists_isNonsingularBilin_radonHurwitz 4 (by positivity)
  rwa [TauCeti.radonHurwitz_four] at h

/-- Concrete positive witness (`d = 8`, `TauCeti.radonHurwitz 8 = 8`). -/
theorem exists_isNonsingularBilin_eight :
    ∃ B : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8),
      B.IsNonsingularBilin := by
  have h := exists_isNonsingularBilin_radonHurwitz 8 (by positivity)
  rwa [TauCeti.radonHurwitz_eight] at h

/-- Concrete positive witness (`d = 16`, `TauCeti.radonHurwitz 16 = 9`). -/
theorem exists_isNonsingularBilin_sixteen :
    ∃ B : EuclideanSpace ℝ (Fin 9) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 16) →ₗ[ℝ] EuclideanSpace ℝ (Fin 16),
      B.IsNonsingularBilin :=
  TauCeti.radonHurwitz_sixteen ▸ exists_isNonsingularBilin_radonHurwitz 16 (by positivity)

/-- Negative witness: the zero bilinear map on `ℝ² × ℝ² → ℝ²` is not nonsingular. -/
theorem not_isNonsingularBilin_zero_fin_two :
    ¬ (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsNonsingularBilin := by
  intro h0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun (congrArg WithLp.ofLp h) 0
  exact h0.ne_zero hv hv rfl

end Benchmarks

end LinearMap
