module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admissible p-Adic Distributions of Amice-Velu and Vishik

For a prime `p`, a characteristic-zero field `K` equipped with a normalized non-archimedean
`p`-adic valuation `v : K → ℚ`, and a Hecke stabilization pinning `H = (k, a_p, ε_p, α)` of
weight `2 ≤ k` whose invertible root `α : Kˣ` satisfies `α^2 - a_p α + ε_p p^(k - 1) = 0` with
non-critical slope `0 ≤ h = v α < k - 1`, Amice and Velu (1975, Asterisque 24-25, 119-131) and
Vishik (1976, Math. USSR-Sb. 28, 216-228) proved that the `α⁻¹`-normalized modular period moments
of degrees `0 ≤ m ≤ k - 2` on residue balls `ZMod (p ^ n)` uniquely determine an `h`-admissible
locally polynomial distribution tower across all polynomial degrees `d : ℕ` (Mazur, Tate, and
Teitelbaum 1986, Invent. Math. 84, Ch. I, Sec. 10-13, and Kato 2004, Asterisque 295, Thm. 16.2).

## Main declarations

* `NumberTheory.LFunctions.AmiceVeluDistrib.ballCastHom`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ballLevelFiber`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ballStepFiber`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ballDigitLift`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.IsBallProjDistrib`: profinite residue-ball
  projections, fibers of cardinality `p ^ (n - m)`, digit lifts, and projective distributions.
* `NumberTheory.LFunctions.AmiceVeluDistrib.HeckeBallPinning`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.IsAmiceEigenroot`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.isUpBallEigen_stabilizeBallSymbol`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.isBallProjDistrib_amiceScaleDistrib`: Hecke
  polynomial factorization and `p`-stabilization of two-step modular symbols to projective
  `U_p`-distributions.
* `NumberTheory.LFunctions.AmiceVeluDistrib.ballTaylorMoment`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.moment_eq_sum_ballTaylorMoment`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ballTaylorMoment_eq_ballLevelFiber_sum`: local Taylor
  shifted moments, universal binomial inversion, and multi-level center-shift reciprocity.
* `NumberTheory.LFunctions.AmiceVeluDistrib.IsPadicUltrametric`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.IsVishikAdmissible`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.eq_zero_of_isVishikAdmissible_vanish_low`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.amice_velu_vishik_uniqueness`: ultrametric
  `h`-admissibility (`O(p^(n(h - j)))`), ordinary/supersingular slope bounds, and the
  Amice-Velu-Vishik uniqueness and locally polynomial reconstruction theorem.
* `NumberTheory.LFunctions.AmiceVeluDistrib.ordThreeBallPinning_ground`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ssFiveBallPinning_ground`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ordThreeBallDistrib_ground`,
  `NumberTheory.LFunctions.AmiceVeluDistrib.ssFiveDerivDistrib_ground`, and four sharpness
  counterexamples (`critical_slope_uniqueness_counterexample`,
  `archimedean_subdivision_blowup_sharpness`, `non_eigenroot_stabilization_counterexample`,
  `weight_one_empty_modular_range`).
-/

@[expose] public section

namespace NumberTheory.LFunctions.AmiceVeluDistrib

/-! ## §1. Profinite Residue-Ball Towers and Projective Distributions -/

/-- Canonical ring homomorphism `ZMod (p ^ n) →+* ZMod (p ^ m)` reducing residue balls (`m ≤ n`). -/
def ballCastHom (p : ℕ) {m n : ℕ} (hmn : m ≤ n) : ZMod (p ^ n) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))

/-- At equal levels `n ≤ n`, `ballCastHom` is the identity on `ZMod (p ^ n)`. -/
@[scoped simp] theorem ballCastHom_self (p n : ℕ) (a : ZMod (p ^ n)) :
    ballCastHom p (le_refl n) a = a := by simp [ballCastHom]

/-- Composition of `ballCastHom` across `l ≤ m ≤ n` agrees with the direct projection `l ≤ n`. -/
theorem ballCastHom_comp (p : ℕ) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (c : ZMod (p ^ n)) :
    ballCastHom p hlm (ballCastHom p hmn c) = ballCastHom p (le_trans hlm hmn) c := by
  have hcomp : (ballCastHom p hlm).comp (ballCastHom p hmn) = ballCastHom p (le_trans hlm hmn) := by
    simp [ballCastHom, ZMod.castHom_comp]
  exact RingHom.congr_fun hcomp c

/-- Multi-step inverse-image fiber in `ZMod (p ^ n)` over `a : ZMod (p ^ m)` for `m ≤ n`. -/
def ballLevelFiber (p : ℕ) [Fact (Nat.Prime p)] {m n : ℕ} (hmn : m ≤ n) (a : ZMod (p ^ m)) :
    Finset (ZMod (p ^ n)) := Finset.univ.filter (fun b => ballCastHom p hmn b = a)

/-- One-step inverse-image fiber in `ZMod (p ^ (n + 1))` over `a : ZMod (p ^ n)`. -/
def ballStepFiber (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n)) :
    Finset (ZMod (p ^ (n + 1))) := ballLevelFiber p (Nat.le_succ n) a

/-- Membership in `ballLevelFiber p hmn a` is equivalent to `ballCastHom p hmn b = a`. -/
@[scoped simp] theorem mem_ballLevelFiber_iff {p : ℕ} [Fact (Nat.Prime p)] {m n : ℕ} (hmn : m ≤ n)
    (a : ZMod (p ^ m)) (b : ZMod (p ^ n)) :
    b ∈ ballLevelFiber p hmn a ↔ ballCastHom p hmn b = a := by simp [ballLevelFiber]

/-- Membership in `ballStepFiber p n a` is equivalent to `ballCastHom p (Nat.le_succ n) b = a`. -/
@[scoped simp] theorem mem_ballStepFiber_iff {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} (a : ZMod (p ^ n))
    (b : ZMod (p ^ (n + 1))) :
    b ∈ ballStepFiber p n a ↔ ballCastHom p (Nat.le_succ n) b = a := by simp [ballStepFiber]

/-- Canonical lift `(a.val + c.val * p ^ n : ZMod (p ^ (n + 1)))` of `a` and digit `c : Fin p`. -/
def ballDigitLift (p n : ℕ) (a : ZMod (p ^ n)) (c : Fin p) : ZMod (p ^ (n + 1)) :=
  ((a.val + c.val * p ^ n : ℕ) : ZMod (p ^ (n + 1)))

private theorem add_digit_mul_pow_lt {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n))
    (c : Fin p) : a.val + c.val * p ^ n < p ^ (n + 1) := by
  have ha : a.val < p ^ n := ZMod.val_lt a
  have hc : c.val + 1 ≤ p := c.isLt
  have hmul : (c.val + 1) * p ^ n ≤ p * p ^ n := Nat.mul_le_mul_right (p ^ n) hc
  calc
    a.val + c.val * p ^ n < p ^ n + c.val * p ^ n := Nat.add_lt_add_right ha _
    _ = (c.val + 1) * p ^ n := by ring
    _ ≤ p * p ^ n := hmul
    _ = p ^ (n + 1) := by rw [pow_succ']

/-- For prime `p`, `(ballDigitLift p n a c).val = a.val + c.val * p ^ n`. -/
@[scoped simp] theorem val_ballDigitLift {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n))
    (c : Fin p) : (ballDigitLift p n a c).val = a.val + c.val * p ^ n := by
  rw [ballDigitLift, ZMod.val_natCast_of_lt (add_digit_mul_pow_lt n a c)]

/-- Projecting `ballDigitLift p n a c` down to `ZMod (p ^ n)` recovers `a`. -/
@[scoped simp] theorem ballCastHom_ballDigitLift {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ)
    (a : ZMod (p ^ n)) (c : Fin p) :
    ballCastHom p (Nat.le_succ n) (ballDigitLift p n a c) = a := by
  rw [ballDigitLift, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [ZMod.natCast_zmod_val a]
  have hp0 : ((p : ZMod (p ^ n)) ^ n) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp0, mul_zero, add_zero]

/-- Every `b ∈ ballLevelFiber p hmn a` satisfies `b.val = a.val + (b.val / p ^ m) * p ^ m`. -/
theorem val_eq_add_mul_pow_of_mem_ballLevelFiber {p : ℕ} [Fact (Nat.Prime p)] {m n : ℕ}
    (hmn : m ≤ n) {a : ZMod (p ^ m)} {b : ZMod (p ^ n)} (hb : b ∈ ballLevelFiber p hmn a) :
    b.val = a.val + (b.val / p ^ m) * p ^ m := by
  have hproj : ballCastHom p hmn b = a := (mem_ballLevelFiber_iff hmn a b).mp hb
  have hcast : ((b.val : ℕ) : ZMod (p ^ m)) = a := by
    rw [← map_natCast (ballCastHom p hmn) b.val, ZMod.natCast_zmod_val b, hproj]
  have hmod : b.val % p ^ m = a.val := by rw [← ZMod.val_natCast (n := p ^ m) b.val, hcast]
  have hdiv := Nat.div_add_mod b.val (p ^ m)
  rw [hmod] at hdiv
  linarith

/-- `ballStepFiber p n a` is the Finset image of `Finset.univ` under `ballDigitLift p n a`. -/
theorem ballStepFiber_eq_image_digitLift {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n)) :
    ballStepFiber p n a = Finset.univ.image (ballDigitLift p n a) := by
  ext b
  simp only [mem_ballStepFiber_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hb
    have hmem : b ∈ ballLevelFiber p (Nat.le_succ n) a :=
      (mem_ballLevelFiber_iff (Nat.le_succ n) a b).mpr hb
    have hval := val_eq_add_mul_pow_of_mem_ballLevelFiber (Nat.le_succ n) hmem
    have hlt : b.val / p ^ n < p := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_succ]
      exact ZMod.val_lt b
    refine ⟨⟨b.val / p ^ n, hlt⟩, ?_⟩
    apply ZMod.val_injective
    rw [val_ballDigitLift]
    exact hval.symm
  · rintro ⟨c, rfl⟩
    exact ballCastHom_ballDigitLift n a c

/-- Each one-step residue-ball fiber `ballStepFiber p n a` has exact cardinality `p`. -/
theorem card_ballStepFiber {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n)) :
    (ballStepFiber p n a).card = p := by
  have hpn : 0 < p ^ n := pow_pos (Nat.Prime.pos Fact.out) n
  rw [ballStepFiber_eq_image_digitLift, Finset.card_image_of_injective]
  · exact Finset.card_fin p
  · intro c₁ c₂ hc
    have hv : (ballDigitLift p n a c₁).val = (ballDigitLift p n a c₂).val := congrArg ZMod.val hc
    rw [val_ballDigitLift, val_ballDigitLift] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpn (Nat.add_left_cancel hv))

private theorem ballLevelFiber_zero_step (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) (a : ZMod (p ^ n)) :
    ballLevelFiber p (le_refl n) a = {a} := by
  ext b
  simp [ballLevelFiber]

private theorem ballLevelFiber_trans_biUnion (p : ℕ) [Fact (Nat.Prime p)] {l m n : ℕ} (hlm : l ≤ m)
    (hmn : m ≤ n) (a : ZMod (p ^ l)) :
    ballLevelFiber p (le_trans hlm hmn) a =
      (ballLevelFiber p hlm a).biUnion (fun b => ballLevelFiber p hmn b) := by
  ext c
  simp only [mem_ballLevelFiber_iff, Finset.mem_biUnion]
  exact ⟨fun hc => ⟨ballCastHom p hmn c, by rw [ballCastHom_comp, hc], rfl⟩,
    fun ⟨b, hb, hcb⟩ => by rw [← ballCastHom_comp p hlm hmn c, hcb, hb]⟩

private theorem pairwiseDisjoint_ballLevelFiber (p : ℕ) [Fact (Nat.Prime p)] {m n : ℕ}
    (hmn : m ≤ n) (s : Finset (ZMod (p ^ m))) :
    (s : Set (ZMod (p ^ m))).PairwiseDisjoint (ballLevelFiber p hmn) := by
  intro a₁ _ a₂ _ hne
  change Disjoint (ballLevelFiber p hmn a₁) (ballLevelFiber p hmn a₂)
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_ballLevelFiber_iff] at hc₁ hc₂
  exact hne (hc₁.symm.trans hc₂)

/-- For prime `p` and `m ≤ n`, `ballLevelFiber p hmn a` has exact cardinality `p ^ (n - m)`. -/
theorem card_ballLevelFiber {p : ℕ} [Fact (Nat.Prime p)] {m n : ℕ} (hmn : m ≤ n)
    (a : ZMod (p ^ m)) : (ballLevelFiber p hmn a).card = p ^ (n - m) := by
  induction n, hmn using Nat.le_induction with
  | base => rw [ballLevelFiber_zero_step, Finset.card_singleton, Nat.sub_self, pow_zero]
  | succ k hmk ih =>
    rw [ballLevelFiber_trans_biUnion p hmk (Nat.le_succ k) a]
    rw [Finset.card_biUnion (pairwiseDisjoint_ballLevelFiber p (Nat.le_succ k) _)]
    have hstep : ∀ b ∈ ballLevelFiber p hmk a, (ballLevelFiber p (Nat.le_succ k) b).card = p :=
      fun b _ => card_ballStepFiber k b
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, ih, smul_eq_mul, Nat.succ_sub hmk, pow_succ]

/-- Projective residue-ball distribution condition `∑_{b ∈ stepFiber} D (n + 1) b = D n a`. -/
def IsBallProjDistrib {K : Type*} [AddCommMonoid K] (p : ℕ) [Fact (Nat.Prime p)]
    (D : (n : ℕ) → ZMod (p ^ n) → K) : Prop :=
  ∀ (n : ℕ) (a : ZMod (p ^ n)), ∑ b ∈ ballStepFiber p n a, D (n + 1) b = D n a

/-- Multi-step projective additivity across `ballLevelFiber p hmn a` (`m ≤ n`). -/
theorem ballLevelFiber_sum_of_isBallProjDistrib {K : Type*} [AddCommMonoid K] {p : ℕ}
    [Fact (Nat.Prime p)] {D : (n : ℕ) → ZMod (p ^ n) → K} (hD : IsBallProjDistrib p D) {m n : ℕ}
    (hmn : m ≤ n) (a : ZMod (p ^ m)) : ∑ b ∈ ballLevelFiber p hmn a, D n b = D m a := by
  induction n, hmn using Nat.le_induction with
  | base => rw [ballLevelFiber_zero_step, Finset.sum_singleton]
  | succ k hmk ih =>
    rw [ballLevelFiber_trans_biUnion p hmk (Nat.le_succ k) a]
    rw [Finset.sum_biUnion (pairwiseDisjoint_ballLevelFiber p (Nat.le_succ k) _)]
    have hstep : ∀ b ∈ ballLevelFiber p hmk a,
        ∑ c ∈ ballLevelFiber p (Nat.le_succ k) b, D (k + 1) c = D k b := fun b _ => hD k b
    rw [Finset.sum_congr rfl hstep, ih]

/-- Finite-level integral `∑ a : ZMod (p ^ n), φ a * D n a` of `φ` against `D`. -/
def integrateLocConstBall {K : Type*} [Semiring K] {p : ℕ} [Fact (Nat.Prime p)]
    (D : (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ) (φ : ZMod (p ^ n) → K) : K :=
  ∑ a : ZMod (p ^ n), φ a * D n a

/-- Refinement pullback invariance of `integrateLocConstBall` across `m ≤ n`. -/
theorem integrateLocConstBall_pullback {K : Type*} [Semiring K] {p : ℕ} [Fact (Nat.Prime p)]
    {D : (n : ℕ) → ZMod (p ^ n) → K} (hD : IsBallProjDistrib p D) {m n : ℕ} (hmn : m ≤ n)
    (φ : ZMod (p ^ m) → K) :
    integrateLocConstBall D n (fun b => φ (ballCastHom p hmn b)) = integrateLocConstBall D m φ := by
  unfold integrateLocConstBall
  have huniv : (Finset.univ : Finset (ZMod (p ^ n))) =
      (Finset.univ : Finset (ZMod (p ^ m))).biUnion (ballLevelFiber p hmn) := by
    ext b
    simp [ballLevelFiber]
  rw [huniv, Finset.sum_biUnion (pairwiseDisjoint_ballLevelFiber p hmn _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hconst : ∀ b ∈ ballLevelFiber p hmn a, φ (ballCastHom p hmn b) * D n b = φ a * D n b :=
    fun b hb => by rw [(mem_ballLevelFiber_iff hmn a b).mp hb]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ballLevelFiber_sum_of_isBallProjDistrib hD]

/-- `K`-linearity of `integrateLocConstBall` in the locally constant integrand. -/
theorem integrateLocConstBall_linear {K : Type*} [Semiring K] {p : ℕ} [Fact (Nat.Prime p)]
    (D : (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ) (c : K) (φ ψ : ZMod (p ^ n) → K) :
    integrateLocConstBall D n (fun a => c * φ a + ψ a) =
      c * integrateLocConstBall D n φ + integrateLocConstBall D n ψ := by
  unfold integrateLocConstBall
  have hexp : ∀ a : ZMod (p ^ n), (c * φ a + ψ a) * D n a =
      c * (φ a * D n a) + ψ a * D n a := fun a => by rw [add_mul, mul_assoc]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Fiber in `(ZMod (p ^ n))ˣ` above `u : (ZMod (p ^ m))ˣ` under `ZMod.unitsMap`. -/
def ballUnitFiber (p : ℕ) [Fact (Nat.Prime p)] {m n : ℕ} (hmn : m ≤ n) (u : (ZMod (p ^ m))ˣ) :
    Finset (ZMod (p ^ n))ˣ := Finset.univ.filter (fun v => ZMod.unitsMap (pow_dvd_pow p hmn) v = u)

/-- Restriction of a ball distribution `D` to the multiplicative unit group `(ZMod (p ^ n))ˣ`. -/
def evalDistribUnits {K : Type*} {p : ℕ} (D : (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ)
    (u : (ZMod (p ^ n))ˣ) : K := D n (u : ZMod (p ^ n))

/-- Hensel unit lifting: if `1 ≤ m ≤ n` and `ballCastHom p hmn b` is a unit, then `b` is a unit. -/
theorem isUnit_of_ballCastHom_isUnit {p : ℕ} [Fact (Nat.Prime p)] {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {b : ZMod (p ^ n)} (hb : IsUnit (ballCastHom p hmn b)) : IsUnit b := by
  obtain ⟨u, hu⟩ := hb
  let c : ZMod (p ^ n) := ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val
  let z : ZMod (p ^ n) := 1 - b * c
  have hcz : ballCastHom p hmn c = ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
    dsimp [c]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hz0 : ballCastHom p hmn z = 0 := by
    dsimp [z]
    rw [map_sub, map_one, map_mul, ← hu, hcz, Units.mul_inv, sub_self]
  have hp_dvd : p ∣ z.val := by
    have hmem : z ∈ ballLevelFiber p hmn 0 := (mem_ballLevelFiber_iff hmn 0 z).mpr hz0
    have hv := val_eq_add_mul_pow_of_mem_ballLevelFiber hmn hmem
    rw [ZMod.val_zero, zero_add] at hv
    rw [hv]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.ne_of_gt hm)) (z.val / p ^ m)
  have hzn : z ^ n = 0 := by
    have hcast : z = (z.val : ZMod (p ^ n)) := (ZMod.natCast_zmod_val z).symm
    rw [hcast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hp_dvd n
  have hgeom : (∑ i ∈ Finset.range n, z ^ i) * (b * c) = 1 := by
    have h1z : b * c = 1 - z := by
      dsimp [z]
      ring
    rw [h1z]
    have hgs := geom_sum_mul_neg z n
    rwa [hzn, sub_zero] at hgs
  let w : ZMod (p ^ n) := c * ∑ i ∈ Finset.range n, z ^ i
  have hbw : b * w = 1 := by
    dsimp [w]
    linear_combination hgeom
  exact ⟨⟨b, w, hbw, mul_comm w b ▸ hbw⟩, rfl⟩

/-- Projective additivity of `evalDistribUnits D` across `ballUnitFiber p hmn u` (`1 ≤ m ≤ n`). -/
theorem ballUnitFiber_sum_evalDistribUnits {K : Type*} [AddCommMonoid K] {p : ℕ}
    [Fact (Nat.Prime p)] {D : (n : ℕ) → ZMod (p ^ n) → K} (hD : IsBallProjDistrib p D)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (u : (ZMod (p ^ m))ˣ) :
    ∑ v ∈ ballUnitFiber p hmn u, evalDistribUnits D n v = evalDistribUnits D m u := by
  have himg : (ballUnitFiber p hmn u).image (fun v : (ZMod (p ^ n))ˣ => (v : ZMod (p ^ n))) =
      ballLevelFiber p hmn (u : ZMod (p ^ m)) := by
    ext b
    simp only [Finset.mem_image, ballUnitFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ballLevelFiber_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact congrArg Units.val hv
    · intro hb
      have hbu : IsUnit b := isUnit_of_ballCastHom_isUnit hm hmn (hb.symm ▸ u.isUnit)
      refine ⟨hbu.unit, Units.ext ?_, IsUnit.unit_spec hbu⟩
      change ballCastHom p hmn (hbu.unit : ZMod (p ^ n)) = (u : ZMod (p ^ m))
      rw [IsUnit.unit_spec hbu]
      exact hb
  unfold evalDistribUnits
  rw [← ballLevelFiber_sum_of_isBallProjDistrib hD hmn (u : ZMod (p ^ m)), ← himg]
  rw [Finset.sum_image]
  intro v₁ _ v₂ _ hv
  exact Units.ext hv

/-- Level-`1` unit depletion: `∑ u : (ZMod (p ^ 1))ˣ, evalDistribUnits D 1 u = D 0 0 - D 1 0`. -/
theorem sum_evalDistribUnits_level_one {K : Type*} [AddCommGroup K] {p : ℕ} [Fact (Nat.Prime p)]
    {D : (n : ℕ) → ZMod (p ^ n) → K} (hD : IsBallProjDistrib p D) :
    ∑ u : (ZMod (p ^ 1))ˣ, evalDistribUnits D 1 u = D 0 0 - D 1 0 := by
  have hpprime : Nat.Prime p := Fact.out
  have htot : ∑ b : ZMod (p ^ 1), D 1 b = D 0 0 := by
    have hfib : ballStepFiber p 0 0 = Finset.univ := by
      ext b
      simp only [mem_ballStepFiber_iff, Finset.mem_univ, iff_true]
      apply ZMod.val_injective
      have hlt : (ballCastHom p (Nat.le_succ 0) b).val < 1 := ZMod.val_lt _
      have hz : (0 : ZMod (p ^ 0)).val = 0 := ZMod.val_zero
      omega
    rw [← hfib]
    exact hD 0 0
  have himg : (Finset.univ : Finset (ZMod (p ^ 1))ˣ).image
      (fun u : (ZMod (p ^ 1))ˣ => (u : ZMod (p ^ 1))) = Finset.univ.erase 0 := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨u, rfl⟩
      have hnt : Nontrivial (ZMod (p ^ 1)) :=
        ZMod.nontrivial_iff.mpr (by simpa using hpprime.ne_one)
      exact ⟨@Units.ne_zero (ZMod (p ^ 1)) _ hnt u, trivial⟩
    · rintro ⟨hb0, _⟩
      have hv0 : 0 < b.val := Nat.pos_of_ne_zero fun hv => hb0 (by
        rw [← ZMod.natCast_zmod_val b, hv, Nat.cast_zero])
      have hvlt : b.val < p := by simpa using ZMod.val_lt b
      have hcopp : Nat.Coprime b.val p :=
        (hpprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hv0 hvlt)).symm
      have hcop : Nat.Coprime b.val (p ^ 1) := by simpa using hcopp
      refine ⟨ZMod.unitOfCoprime b.val hcop, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  have hsum_erase : ∑ u : (ZMod (p ^ 1))ˣ, evalDistribUnits D 1 u =
      ∑ b ∈ Finset.univ.erase (0 : ZMod (p ^ 1)), D 1 b := by
    rw [← himg, Finset.sum_image]
    · rfl
    · intro u₁ _ u₂ _ hu
      exact Units.ext hu
  rw [hsum_erase, eq_sub_iff_add_eq, add_comm]
  rw [Finset.add_sum_erase Finset.univ (D 1) (Finset.mem_univ 0), htot]

/-! ## §2. Hecke Polynomial Factorization and p-Stabilized U_p-Eigensystems -/

/-- Local Hecke stabilization parameters `(k, a_p, ε_p, α)` over a monoid `K`. -/
structure HeckeBallPinning (K : Type*) [Monoid K] where
  /-- Modular weight `k` (with `2 ≤ k` in non-degenerate modular regimes). -/
  weight : ℕ
  /-- `T_p`-Hecke eigenvalue `a_p ∈ K`. -/
  heckeTrace : K
  /-- Central character value `ε_p ∈ K` at `p`. -/
  nebentypusVal : K
  /-- Chosen invertible root `α ∈ Kˣ` of the `p`-th Hecke polynomial. -/
  eigenroot : Kˣ

/-- Companion root `β = a_p - α` of a `HeckeBallPinning`. -/
def amiceDualRoot {K : Type*} [Ring K] (H : HeckeBallPinning K) : K :=
  H.heckeTrace - (H.eigenroot : K)

/-- `p`-th Hecke polynomial `X^2 - a_p X + ε_p p^(k - 1)` in `Polynomial K`. -/
noncomputable def amiceHeckePoly {K : Type*} [CommRing K] (p : ℕ)
    (H : HeckeBallPinning K) : Polynomial K :=
  Polynomial.X ^ 2 - Polynomial.C H.heckeTrace * Polynomial.X +
    Polynomial.C (H.nebentypusVal * (p : K) ^ (H.weight - 1))

/-- Predicate asserting `2 ≤ H.weight` and `α^2 - a_p α + ε_p p^(k - 1) = 0`. -/
def IsAmiceEigenroot {K : Type*} [CommRing K] (p : ℕ) (H : HeckeBallPinning K) : Prop :=
  2 ≤ H.weight ∧
    (H.eigenroot : K) ^ 2 - H.heckeTrace * (H.eigenroot : K) +
      H.nebentypusVal * (p : K) ^ (H.weight - 1) = 0

/-- Vieta sum and product relations `α + β = a_p` and `α * β = ε_p p^(k - 1)`. -/
theorem eigenroot_add_and_mul_amiceDualRoot {K : Type*} [CommRing K] {p : ℕ}
    {H : HeckeBallPinning K} (hH : IsAmiceEigenroot p H) :
    (H.eigenroot : K) + amiceDualRoot H = H.heckeTrace ∧
      (H.eigenroot : K) * amiceDualRoot H = H.nebentypusVal * (p : K) ^ (H.weight - 1) := by
  unfold amiceDualRoot
  refine ⟨by ring, ?_⟩
  linear_combination -hH.2

/-- Exact linear factorization `amiceHeckePoly p H = (X - C α) * (X - C β)` in `Polynomial K`. -/
theorem amiceHeckePoly_factorization {K : Type*} [CommRing K] {p : ℕ}
    {H : HeckeBallPinning K} (hH : IsAmiceEigenroot p H) :
    amiceHeckePoly p H =
      (Polynomial.X - Polynomial.C (H.eigenroot : K)) *
        (Polynomial.X - Polynomial.C (amiceDualRoot H)) := by
  obtain ⟨hsum, hprod⟩ := eigenroot_add_and_mul_amiceDualRoot hH
  unfold amiceHeckePoly
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

/-- `β`-stabilized sequence `v n = u (n + 1) - β * u n` associated to a scalar sequence `u`. -/
def amiceStabilizeSeq {K : Type*} [Ring K] (H : HeckeBallPinning K) (u : ℕ → K) (n : ℕ) : K :=
  u (n + 1) - amiceDualRoot H * u n

/-- Scalar Hecke `p`-stabilization: `amiceStabilizeSeq H u` is an exact `α`-eigensequence. -/
theorem amiceStabilizeSeq_succ_and_pow {K : Type*} [CommRing K] {p : ℕ} {H : HeckeBallPinning K}
    (hH : IsAmiceEigenroot p H) {u : ℕ → K}
    (hu : ∀ m : ℕ,
      u (m + 2) = H.heckeTrace * u (m + 1) - H.nebentypusVal * (p : K) ^ (H.weight - 1) * u m)
    (n : ℕ) :
    amiceStabilizeSeq H u (n + 1) = (H.eigenroot : K) * amiceStabilizeSeq H u n ∧
      amiceStabilizeSeq H u n = (H.eigenroot : K) ^ n * amiceStabilizeSeq H u 0 := by
  obtain ⟨hsum, hprod⟩ := eigenroot_add_and_mul_amiceDualRoot hH
  have hstep : ∀ m : ℕ,
      amiceStabilizeSeq H u (m + 1) = (H.eigenroot : K) * amiceStabilizeSeq H u m := by
    intro m
    unfold amiceStabilizeSeq
    rw [hu m, ← hsum, ← hprod]
    ring
  refine ⟨hstep n, ?_⟩
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hstep m, ih, pow_succ']
    ring

/-- Two-step Hecke modular symbol relation on residue balls `ZMod (p ^ n)` at weight `2 ≤ k`. -/
def IsHeckeBallSymbol {K : Type*} [CommRing K] (p : ℕ) [Fact (Nat.Prime p)] (H : HeckeBallPinning K)
    (F : (n : ℕ) → ZMod (p ^ n) → K) : Prop :=
  2 ≤ H.weight ∧
    ∀ (n : ℕ) (a' : ZMod (p ^ (n + 1))),
      ∑ b ∈ ballStepFiber p (n + 1) a', F (n + 2) b =
        H.heckeTrace * F (n + 1) a' -
          H.nebentypusVal * (p : K) ^ (H.weight - 2) * F n (ballCastHom p (Nat.le_succ n) a')

/-- `β`-stabilized modular symbol `(∑_{a' ∈ fiber(a)} F (n + 1) a') - β * F n a` on balls. -/
def stabilizeBallSymbol {K : Type*} [CommRing K] (p : ℕ) [Fact (Nat.Prime p)]
    (H : HeckeBallPinning K) (F : (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ) (a : ZMod (p ^ n)) : K :=
  (∑ a' ∈ ballStepFiber p n a, F (n + 1) a') - amiceDualRoot H * F n a

/-- One-step `U_p`-eigenfamily relation `∑_{b ∈ fiber(a)} I (n + 1) b = α * I n a` on balls. -/
def IsUpBallEigen {K : Type*} [Semiring K] (p : ℕ) [Fact (Nat.Prime p)] (α : Kˣ)
    (I : (n : ℕ) → ZMod (p ^ n) → K) : Prop :=
  ∀ (n : ℕ) (a : ZMod (p ^ n)), ∑ b ∈ ballStepFiber p n a, I (n + 1) b = (α : K) * I n a

/-- Ball-level Hecke `p`-stabilization theorem producing a one-step `U_p`-eigenfamily. -/
theorem isUpBallEigen_stabilizeBallSymbol {K : Type*} [CommRing K] {p : ℕ} [Fact (Nat.Prime p)]
    {H : HeckeBallPinning K} (hH : IsAmiceEigenroot p H) {F : (n : ℕ) → ZMod (p ^ n) → K}
    (hF : IsHeckeBallSymbol p H F) :
    IsUpBallEigen p H.eigenroot (stabilizeBallSymbol p H F) := by
  obtain ⟨hsum, hprod⟩ := eigenroot_add_and_mul_amiceDualRoot hH
  intro n a
  unfold stabilizeBallSymbol
  have hcongr : ∀ a' ∈ ballStepFiber p n a,
      (∑ b ∈ ballStepFiber p (n + 1) a', F (n + 2) b) - amiceDualRoot H * F (n + 1) a' =
        (H.heckeTrace - amiceDualRoot H) * F (n + 1) a' -
          H.nebentypusVal * (p : K) ^ (H.weight - 2) * F n a := by
    intro a' ha'
    rw [hF.2 n a', (mem_ballStepFiber_iff a a').mp ha']
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, card_ballStepFiber n a, nsmul_eq_mul]
  have hpow : (p : K) * (p : K) ^ (H.weight - 2) = (p : K) ^ (H.weight - 1) := by
    rw [← pow_succ']
    congr 1
    have hk : 2 ≤ H.weight := hH.1
    omega
  have htr : H.heckeTrace - amiceDualRoot H = (H.eigenroot : K) := by linear_combination -hsum
  have hneb : (p : K) * (H.nebentypusVal * (p : K) ^ (H.weight - 2) * F n a) =
      (H.eigenroot : K) * amiceDualRoot H * F n a := by
    calc
      (p : K) * (H.nebentypusVal * (p : K) ^ (H.weight - 2) * F n a) =
          H.nebentypusVal * ((p : K) * (p : K) ^ (H.weight - 2)) * F n a := by ring
      _ = H.nebentypusVal * (p : K) ^ (H.weight - 1) * F n a := by rw [hpow]
      _ = (H.eigenroot : K) * amiceDualRoot H * F n a := by rw [← hprod]
  rw [htr, hneb]
  ring

/-- Amice-scaled family `((α⁻¹ : Kˣ) : K) ^ n * I n a` normalizing a `U_p`-eigenfamily `I`. -/
def amiceScaleDistrib {K : Type*} [CommRing K] {p : ℕ} (α : Kˣ)
    (I : (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ) (a : ZMod (p ^ n)) : K :=
  ((α⁻¹ : Kˣ) : K) ^ n * I n a

/-- At level `0`, `amiceScaleDistrib α I` agrees identically with `I 0`. -/
@[scoped simp] theorem amiceScaleDistrib_zero {K : Type*} [CommRing K] {p : ℕ} (α : Kˣ)
    (I : (n : ℕ) → ZMod (p ^ n) → K) (a : ZMod (p ^ 0)) :
    amiceScaleDistrib α I 0 a = I 0 a := by simp [amiceScaleDistrib]

/-- Normalizing any `U_p`-eigenfamily `I` by `(α⁻¹) ^ n` yields a projective distribution. -/
theorem isBallProjDistrib_amiceScaleDistrib {K : Type*} [CommRing K] {p : ℕ} [Fact (Nat.Prime p)]
    {α : Kˣ} {I : (n : ℕ) → ZMod (p ^ n) → K} (hI : IsUpBallEigen p α I) :
    IsBallProjDistrib p (amiceScaleDistrib α I) := by
  intro n a
  unfold amiceScaleDistrib
  rw [← Finset.mul_sum, hI n a, pow_succ]
  calc
    (((α⁻¹ : Kˣ) : K) ^ n * ((α⁻¹ : Kˣ) : K)) * ((α : K) * I n a) =
        ((α⁻¹ : Kˣ) : K) ^ n * ((((α⁻¹ : Kˣ) : K) * (α : K)) * I n a) := by ring
    _ = ((α⁻¹ : Kˣ) : K) ^ n * I n a := by rw [Units.inv_mul, one_mul]

/-- Radial modular symbol `p ^ (-n) * u n` on `ZMod (p ^ n)` over a characteristic-zero field. -/
noncomputable def sphericalBallSymbol {K : Type*} [Field K] [CharZero K] (p : ℕ)
    [Fact (Nat.Prime p)] (u : ℕ → K) : (n : ℕ) → ZMod (p ^ n) → K :=
  fun n _ =>
    (((Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)))⁻¹ : Kˣ) : K) ^ n * u n

/-- Any scalar Hecke recurrence solution `u` induces a two-step symbol `sphericalBallSymbol p u`. -/
theorem isHeckeBallSymbol_sphericalBallSymbol {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {H : HeckeBallPinning K} (hk : 2 ≤ H.weight) {u : ℕ → K}
    (hu : ∀ n : ℕ,
      u (n + 2) = H.heckeTrace * u (n + 1) - H.nebentypusVal * (p : K) ^ (H.weight - 1) * u n) :
    IsHeckeBallSymbol p H (sphericalBallSymbol p u) := by
  refine ⟨hk, fun n a' => ?_⟩
  unfold sphericalBallSymbol
  let up : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out))
  change ∑ _ ∈ ballStepFiber p (n + 1) a', ((up⁻¹ : Kˣ) : K) ^ (n + 2) * u (n + 2) =
    H.heckeTrace * (((up⁻¹ : Kˣ) : K) ^ (n + 1) * u (n + 1)) -
      H.nebentypusVal * (p : K) ^ (H.weight - 2) * (((up⁻¹ : Kˣ) : K) ^ n * u n)
  rw [Finset.sum_const, card_ballStepFiber (n + 1) a', nsmul_eq_mul]
  have hup_val : (up : K) = (p : K) := rfl
  have hp_cancel : (p : K) * ((up⁻¹ : Kˣ) : K) ^ (n + 2) = ((up⁻¹ : Kˣ) : K) ^ (n + 1) := by
    rw [pow_succ ((up⁻¹ : Kˣ) : K) (n + 1), ← hup_val]
    calc
      (up : K) * (((up⁻¹ : Kˣ) : K) ^ (n + 1) * ((up⁻¹ : Kˣ) : K)) =
          ((up : K) * ((up⁻¹ : Kˣ) : K)) * ((up⁻¹ : Kˣ) : K) ^ (n + 1) := by ring
      _ = ((up⁻¹ : Kˣ) : K) ^ (n + 1) := by rw [Units.mul_inv, one_mul]
  have hp_pow : (p : K) ^ (H.weight - 1) * ((up⁻¹ : Kˣ) : K) ^ (n + 1) =
      (p : K) ^ (H.weight - 2) * ((up⁻¹ : Kˣ) : K) ^ n := by
    have hsub : H.weight - 1 = (H.weight - 2) + 1 := by omega
    rw [hsub, pow_succ, pow_succ ((up⁻¹ : Kˣ) : K) n, ← hup_val]
    calc
      ((p : K) ^ (H.weight - 2) * (up : K)) * (((up⁻¹ : Kˣ) : K) ^ n * ((up⁻¹ : Kˣ) : K)) =
          (p : K) ^ (H.weight - 2) * (((up : K) * ((up⁻¹ : Kˣ) : K)) * ((up⁻¹ : Kˣ) : K) ^ n) := by
        ring
      _ = (p : K) ^ (H.weight - 2) * ((up⁻¹ : Kˣ) : K) ^ n := by rw [Units.mul_inv, one_mul]
  calc
    (p : K) * (((up⁻¹ : Kˣ) : K) ^ (n + 2) * u (n + 2)) =
        ((p : K) * ((up⁻¹ : Kˣ) : K) ^ (n + 2)) * u (n + 2) := by ring
    _ = ((up⁻¹ : Kˣ) : K) ^ (n + 1) * u (n + 2) := by rw [hp_cancel]
    _ = ((up⁻¹ : Kˣ) : K) ^ (n + 1) *
          (H.heckeTrace * u (n + 1) - H.nebentypusVal * (p : K) ^ (H.weight - 1) * u n) := by
        rw [hu n]
    _ = H.heckeTrace * (((up⁻¹ : Kˣ) : K) ^ (n + 1) * u (n + 1)) -
          H.nebentypusVal * ((p : K) ^ (H.weight - 1) * ((up⁻¹ : Kˣ) : K) ^ (n + 1)) * u n := by
        ring
    _ = H.heckeTrace * (((up⁻¹ : Kˣ) : K) ^ (n + 1) * u (n + 1)) -
          H.nebentypusVal * ((p : K) ^ (H.weight - 2) * ((up⁻¹ : Kˣ) : K) ^ n) * u n := by
        rw [hp_pow]
    _ = H.heckeTrace * (((up⁻¹ : Kˣ) : K) ^ (n + 1) * u (n + 1)) -
          H.nebentypusVal * (p : K) ^ (H.weight - 2) * (((up⁻¹ : Kˣ) : K) ^ n * u n) := by ring

/-! ## §3. Polynomial Moment Towers and Local Taylor Shift Identities -/

/-- Degree-indexed projective moment tower predicate `∀ m, IsBallProjDistrib p (μ m)`. -/
def IsProjMomentTower {K : Type*} [AddCommMonoid K] (p : ℕ) [Fact (Nat.Prime p)]
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) : Prop := ∀ m : ℕ, IsBallProjDistrib p (μ m)

/-- Local Taylor shifted moment `M_j(μ, n, a) = ∑_{m=0}^j (j choose m) (-a.val)^(j - m) μ m n a`. -/
def ballTaylorMoment {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (j n : ℕ) (a : ZMod (p ^ n)) : K :=
  ∑ m ∈ Finset.range (j + 1), (Nat.choose j m : K) * (-(a.val : K)) ^ (j - m) * μ m n a

/-- At Taylor order `0`, `ballTaylorMoment μ 0 n a` equals the degree-`0` mass `μ 0 n a`. -/
@[scoped simp] theorem ballTaylorMoment_zero {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (n : ℕ) (a : ZMod (p ^ n)) :
    ballTaylorMoment μ 0 n a = μ 0 n a := by simp [ballTaylorMoment]

/-- Subtraction linearity of `ballTaylorMoment` on moment towers. -/
theorem ballTaylorMoment_sub {K : Type*} [CommRing K] {p : ℕ}
    (μ ν : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (j n : ℕ) (a : ZMod (p ^ n)) :
    ballTaylorMoment (μ - ν) j n a = ballTaylorMoment μ j n a - ballTaylorMoment ν j n a := by
  unfold ballTaylorMoment
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Polynomial ball integral `P.sum (fun m c => c * μ m n a)` of `P : Polynomial K` on `(n, a)`. -/
def integratePolyOnBall {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (P : Polynomial K) (n : ℕ) (a : ZMod (p ^ n)) : K :=
  P.sum (fun m c => c * μ m n a)

private theorem integratePolyOnBall_monomial {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (m : ℕ) (c : K) (n : ℕ) (a : ZMod (p ^ n)) :
    integratePolyOnBall μ (Polynomial.monomial m c) n a = c * μ m n a := by
  simp [integratePolyOnBall]

/-- Integrating the monomial `Polynomial.X ^ m` on `(n, a)` recovers `μ m n a`. -/
@[scoped simp] theorem integratePolyOnBall_X_pow {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (m n : ℕ) (a : ZMod (p ^ n)) :
    integratePolyOnBall μ (Polynomial.X ^ m) n a = μ m n a := by
  rw [Polynomial.X_pow_eq_monomial, integratePolyOnBall_monomial, one_mul]

/-- `K`-linearity of `integratePolyOnBall` in the polynomial integrand `P : Polynomial K`. -/
theorem integratePolyOnBall_add_and_smul {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (c : K) (P Q : Polynomial K) (n : ℕ)
    (a : ZMod (p ^ n)) :
    integratePolyOnBall μ (P + Q) n a =
        integratePolyOnBall μ P n a + integratePolyOnBall μ Q n a ∧
      integratePolyOnBall μ (Polynomial.C c * P) n a = c * integratePolyOnBall μ P n a := by
  refine ⟨?_, ?_⟩
  · unfold integratePolyOnBall
    exact Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  · unfold integratePolyOnBall
    rw [← Polynomial.smul_eq_C_mul, Polynomial.sum_smul_index' (b := c) (p := P)
      (f := fun m d => d * μ m n a) (fun _ => zero_mul _)]
    simp_rw [Polynomial.sum_def, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private theorem integratePolyOnBall_finset_sum {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) {ι : Type*} (s : Finset ι) (f : ι → Polynomial K)
    (n : ℕ) (a : ZMod (p ^ n)) :
    integratePolyOnBall μ (∑ i ∈ s, f i) n a = ∑ i ∈ s, integratePolyOnBall μ (f i) n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integratePolyOnBall]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, (integratePolyOnBall_add_and_smul μ 0 (f i) _ n a).1, ih,
      Finset.sum_insert hit]

private theorem integratePolyOnBall_X_add_C_pow {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (c : K) (r n : ℕ) (a : ZMod (p ^ n)) :
    integratePolyOnBall μ ((Polynomial.X + Polynomial.C c) ^ r) n a =
      ∑ m ∈ Finset.range (r + 1), (Nat.choose r m : K) * c ^ (r - m) * μ m n a := by
  rw [add_pow, integratePolyOnBall_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hterm : Polynomial.X ^ m * Polynomial.C c ^ (r - m) * (Nat.choose r m : Polynomial K) =
      Polynomial.C ((Nat.choose r m : K) * c ^ (r - m)) * Polynomial.X ^ m := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]
    ring
  rw [hterm, (integratePolyOnBall_add_and_smul μ _ _ 0 n a).2, integratePolyOnBall_X_pow]

/-- Universal binomial inversion expanding `μ d n a` via `ballTaylorMoment μ r n a`. -/
theorem moment_eq_sum_ballTaylorMoment {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (d n : ℕ) (a : ZMod (p ^ n)) :
    μ d n a =
      ∑ r ∈ Finset.range (d + 1),
        (Nat.choose d r : K) * (a.val : K) ^ (d - r) * ballTaylorMoment μ r n a := by
  have hx : (Polynomial.X : Polynomial K) =
      (Polynomial.X + Polynomial.C (-(a.val : K))) + Polynomial.C (a.val : K) := by
    rw [map_neg]
    ring
  calc
    μ d n a = integratePolyOnBall μ (Polynomial.X ^ d) n a :=
      (integratePolyOnBall_X_pow μ d n a).symm
    _ = integratePolyOnBall μ
          (((Polynomial.X + Polynomial.C (-(a.val : K))) + Polynomial.C (a.val : K)) ^ d) n a := by
        rw [← hx]
    _ = ∑ r ∈ Finset.range (d + 1),
          (Nat.choose d r : K) * (a.val : K) ^ (d - r) * ballTaylorMoment μ r n a := by
        rw [add_pow, integratePolyOnBall_finset_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hterm :
            (Polynomial.X + Polynomial.C (-(a.val : K))) ^ r * Polynomial.C (a.val : K) ^ (d - r) *
                (Nat.choose d r : Polynomial K) =
              Polynomial.C ((Nat.choose d r : K) * (a.val : K) ^ (d - r)) *
                (Polynomial.X + Polynomial.C (-(a.val : K))) ^ r := by
          rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]
          ring
        rw [hterm, (integratePolyOnBall_add_and_smul μ _ _ 0 n a).2,
          integratePolyOnBall_X_add_C_pow]
        rfl

/-- Center-shift identity expanding Taylor moments around `c : K` via local moments at `b.val`. -/
theorem ballTaylorMoment_shift_center {K : Type*} [CommRing K] {p : ℕ}
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) (j n : ℕ) (b : ZMod (p ^ n)) (c : K) :
    ∑ m ∈ Finset.range (j + 1), (Nat.choose j m : K) * (-c) ^ (j - m) * μ m n b =
      ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : K) * ((b.val : K) - c) ^ (j - r) * ballTaylorMoment μ r n b := by
  have hshift : (Polynomial.X + Polynomial.C (-c) : Polynomial K) =
      (Polynomial.X + Polynomial.C (-(b.val : K))) + Polynomial.C ((b.val : K) - c) := by
    simp only [map_neg, map_sub]
    ring
  rw [← integratePolyOnBall_X_add_C_pow μ (-c) j n b, hshift, add_pow,
    integratePolyOnBall_finset_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm :
      (Polynomial.X + Polynomial.C (-(b.val : K))) ^ r *
          Polynomial.C ((b.val : K) - c) ^ (j - r) * (Nat.choose j r : Polynomial K) =
        Polynomial.C ((Nat.choose j r : K) * ((b.val : K) - c) ^ (j - r)) *
          (Polynomial.X + Polynomial.C (-(b.val : K))) ^ r := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]
    ring
  rw [hterm, (integratePolyOnBall_add_and_smul μ _ _ 0 n b).2, integratePolyOnBall_X_add_C_pow]
  rfl

/-- Multi-level Taylor moment subdivision identity across `ballLevelFiber p hmn a` (`m ≤ n`). -/
theorem ballTaylorMoment_eq_ballLevelFiber_sum {K : Type*} [CommRing K] {p : ℕ}
    [Fact (Nat.Prime p)] {μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K} {j : ℕ}
    (hμ : ∀ d ≤ j, IsBallProjDistrib p (μ d)) {m n : ℕ} (hmn : m ≤ n) (a : ZMod (p ^ m)) :
    ballTaylorMoment μ j m a =
      ∑ b ∈ ballLevelFiber p hmn a,
        ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : K) * ((b.val : K) - (a.val : K)) ^ (j - r) *
            ballTaylorMoment μ r n b := by
  have hpoint : ∀ b ∈ ballLevelFiber p hmn a,
      ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : K) * ((b.val : K) - (a.val : K)) ^ (j - r) *
            ballTaylorMoment μ r n b =
        ∑ d ∈ Finset.range (j + 1), (Nat.choose j d : K) * (-(a.val : K)) ^ (j - d) * μ d n b :=
    fun b _ => (ballTaylorMoment_shift_center μ j n b (a.val : K)).symm
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  unfold ballTaylorMoment
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum]
  exact congrArg _ (ballLevelFiber_sum_of_isBallProjDistrib
    (hμ d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))) hmn a).symm

/-- One-step Taylor moment subdivision identity across `ballStepFiber p n a`. -/
theorem ballTaylorMoment_eq_ballStepFiber_sum {K : Type*} [CommRing K] {p : ℕ} [Fact (Nat.Prime p)]
    {μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K} {j : ℕ} (hμ : ∀ d ≤ j, IsBallProjDistrib p (μ d))
    (n : ℕ) (a : ZMod (p ^ n)) :
    ballTaylorMoment μ j n a =
      ∑ b ∈ ballStepFiber p n a,
        ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : K) * ((b.val : K) - (a.val : K)) ^ (j - r) *
            ballTaylorMoment μ r (n + 1) b :=
  ballTaylorMoment_eq_ballLevelFiber_sum hμ (Nat.le_succ n) a

/-- Multi-level projective additivity of `integratePolyOnBall` for every `P : Polynomial K`. -/
theorem integratePolyOnBall_ballLevelFiber_sum {K : Type*} [CommRing K] {p : ℕ}
    [Fact (Nat.Prime p)] {μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K} (hμ : IsProjMomentTower p μ)
    (P : Polynomial K) {m n : ℕ} (hmn : m ≤ n) (a : ZMod (p ^ m)) :
    ∑ b ∈ ballLevelFiber p hmn a, integratePolyOnBall μ P n b = integratePolyOnBall μ P m a := by
  unfold integratePolyOnBall
  simp_rw [Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, ballLevelFiber_sum_of_isBallProjDistrib (hμ d) hmn a]

/-! ## §4. Ultrametric h-Admissibility and Amice-Velu-Vishik Uniqueness -/

/-- Guarded additive valuation lower bound `x ≠ 0 → B ≤ v x`, extending `v` by `+∞` at `0`. -/
def valLowerBound {K : Type*} [Zero K] (v : K → ℚ) (x : K) (B : ℚ) : Prop := x ≠ 0 → B ≤ v x

/-- Separatedness: any `x : K` satisfying `valLowerBound v x B` for every `B : ℚ` vanishes. -/
theorem eq_zero_of_forall_valLowerBound {K : Type*} [Zero K] {v : K → ℚ} {x : K}
    (h : ∀ B : ℚ, valLowerBound v x B) : x = 0 := by
  by_contra hx
  have hle : v x + 1 ≤ v x := h (v x + 1) hx
  linarith

/-- Normalized `p`-adic ultrametric valuation axioms on a field `K`. -/
def IsPadicUltrametric {K : Type*} [Field K] (p : ℕ) (v : K → ℚ) : Prop :=
  v (p : K) = 1 ∧
    (∀ x : K, x ≠ 0 → v (-x) = v x) ∧
    (∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) ∧
    (∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y))

private theorem valLowerBound_zero {K : Type*} [Zero K] (v : K → ℚ) (B : ℚ) :
    valLowerBound v 0 B := fun h0 => False.elim (h0 rfl)

private theorem valLowerBound_mono {K : Type*} [Zero K] {v : K → ℚ} {x : K} {B₁ B₂ : ℚ}
    (hB : B₁ ≤ B₂) (hx : valLowerBound v x B₂) : valLowerBound v x B₁ :=
  fun hx0 => le_trans hB (hx hx0)

private theorem valLowerBound_neg {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {x : K} {B : ℚ} (hx : valLowerBound v x B) :
    valLowerBound v (-x) B := by
  intro hnx
  have hx0 : x ≠ 0 := neg_ne_zero.mp hnx
  rw [hv.2.1 x hx0]
  exact hx hx0

private theorem valLowerBound_add {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {x y : K} {B : ℚ} (hx : valLowerBound v x B)
    (hy : valLowerBound v y B) : valLowerBound v (x + y) B := by
  intro hxy
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_add] at hxy ⊢
    exact hy hxy
  · by_cases hy0 : y = 0
    · subst hy0
      rw [add_zero] at hxy ⊢
      exact hx hx0
    · exact le_trans (le_min (hx hx0) (hy hy0)) (hv.2.2.2 x y hx0 hy0 hxy)

private theorem valLowerBound_mul {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {x y : K} {B₁ B₂ : ℚ} (hx : valLowerBound v x B₁)
    (hy : valLowerBound v y B₂) : valLowerBound v (x * y) (B₁ + B₂) := by
  intro hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rw [hv.2.2.1 x y hx0 hy0]
  exact add_le_add (hx hx0) (hy hy0)

private theorem valLowerBound_sum_const {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {ι : Type*} (s : Finset ι) (f : ι → K) (B : ℚ)
    (hf : ∀ i ∈ s, valLowerBound v (f i) B) : valLowerBound v (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valLowerBound_zero v B
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    exact valLowerBound_add hv (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Ultrametric finite-sum lower bound `s.inf' hs B` on any non-empty `Finset`. -/
theorem valLowerBound_finset_sum_inf {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → K)
    (B : ι → ℚ) (hB : ∀ i ∈ s, valLowerBound v (f i) (B i)) :
    valLowerBound v (∑ i ∈ s, f i) (s.inf' hs B) :=
  valLowerBound_sum_const hv s f (s.inf' hs B) fun i hi =>
    valLowerBound_mono (Finset.inf'_le B hi) (hB i hi)

/-- Ultrametric finite-sum inequality `min_{i ∈ s} v (f i) ≤ v (∑ i ∈ s, f i)` when `∑ f i ≠ 0`. -/
theorem ultrametric_finset_inf_le_sum {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → K}
    (hsum : ∑ i ∈ s, f i ≠ 0) : s.inf' hs (fun i => v (f i)) ≤ v (∑ i ∈ s, f i) :=
  valLowerBound_finset_sum_inf hv hs f (fun i => v (f i)) (fun _ _ _ => le_rfl) hsum

private theorem val_one_eq_zero {K : Type*} [Field K] {p : ℕ} {v : K → ℚ}
    (hv : IsPadicUltrametric p v) : v (1 : K) = 0 := by
  have h1 : v ((1 : K) * 1) = v 1 + v 1 := hv.2.2.1 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1
  linarith

/-- Every natural cast `(q : K)` satisfies `valLowerBound v (q : K) 0`, and `v (p ^ n) = n`. -/
theorem valLowerBound_natCast_and_pow_p {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) (q n : ℕ) :
    valLowerBound v (q : K) 0 ∧ v ((p : K) ^ n) = (n : ℚ) := by
  refine ⟨?_, ?_⟩
  · induction q with
    | zero => simpa using valLowerBound_zero v 0
    | succ m ih =>
      rw [Nat.cast_succ]
      exact valLowerBound_add hv ih (fun _ => le_of_eq (val_one_eq_zero hv).symm)
  · induction n with
    | zero => simpa using val_one_eq_zero hv
    | succ m ih =>
      have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
      rw [pow_succ, hv.2.2.1 _ _ (pow_ne_zero m hp0) hp0, ih, hv.1, Nat.cast_succ]

/-- Canonical supersingular slope `((k : ℚ) - 1) / 2` attached to modular weight `k`. -/
def vishikSupersingularSlope (k : ℕ) : ℚ := ((k : ℚ) - 1) / 2

/-- Both ordinary slope `0` and `vishikSupersingularSlope k` lie in `[0, k - 1)` for `2 ≤ k`. -/
theorem ordinary_and_supersingular_slope_bounds {k : ℕ} (hk : 2 ≤ k) :
    (0 : ℚ) < (k : ℚ) - 1 ∧
      0 ≤ vishikSupersingularSlope k ∧
      vishikSupersingularSlope k < (k : ℚ) - 1 := by
  have hk_rat : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  unfold vishikSupersingularSlope
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For `2 ≤ k` and any non-critical slope `0 ≤ h < (k : ℚ) - 1`, `⌊h⌋₊ ≤ k - 2`. -/
theorem floor_slope_le_weight_sub_two {k : ℕ} {h : ℚ} (hk : 2 ≤ k) (hh0 : 0 ≤ h)
    (hhk : h < (k : ℚ) - 1) : ⌊h⌋₊ ≤ k - 2 := by
  by_contra hgt
  have hge : k - 1 ≤ ⌊h⌋₊ := by omega
  have hge_rat : ((k - 1 : ℕ) : ℚ) ≤ (⌊h⌋₊ : ℚ) := by exact_mod_cast hge
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith [Nat.floor_le hh0]

/-- Vishik-Amice-Velu `h`-admissibility of a moment tower `μ` (`v (M_j) ≥ n * (j - h) - C_j`). -/
def IsVishikAdmissible {K : Type*} [CommRing K] (p : ℕ) [Fact (Nat.Prime p)] (v : K → ℚ) (h : ℚ)
    (μ : ℕ → (n : ℕ) → ZMod (p ^ n) → K) : Prop :=
  IsProjMomentTower p μ ∧
    ∀ j : ℕ, ∃ C : ℚ, ∀ (n : ℕ) (a : ZMod (p ^ n)),
      valLowerBound v (ballTaylorMoment μ j n a) ((n : ℚ) * ((j : ℚ) - h) - C)

/-- Closure of `IsVishikAdmissible` under pointwise difference `μ - ν` of moment towers. -/
theorem isVishikAdmissible_sub {K : Type*} [Field K] {p : ℕ} [Fact (Nat.Prime p)]
    {v : K → ℚ} (hv : IsPadicUltrametric p v) {h : ℚ} {μ ν : ℕ → (n : ℕ) → ZMod (p ^ n) → K}
    (hμ : IsVishikAdmissible p v h μ) (hν : IsVishikAdmissible p v h ν) :
    IsVishikAdmissible p v h (μ - ν) := by
  refine ⟨fun m n a => ?_, fun j => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hμ.1 m n a, hν.1 m n a]
  · obtain ⟨C₁, hC₁⟩ := hμ.2 j
    obtain ⟨C₂, hC₂⟩ := hν.2 j
    refine ⟨max C₁ C₂, fun n a => ?_⟩
    rw [ballTaylorMoment_sub, sub_eq_add_neg]
    exact valLowerBound_add hv
      (valLowerBound_mono (by linarith [le_max_left C₁ C₂]) (hC₁ n a))
      (valLowerBound_neg hv (valLowerBound_mono (by linarith [le_max_right C₁ C₂]) (hC₂ n a)))

/-- Period-bound criterion: shifted modular period bound `n * j - C` yields `n * (j - h) - C`. -/
theorem amiceScaleDistrib_taylor_valLowerBound {K : Type*} [Field K] {p : ℕ}
    {v : K → ℚ} (hv : IsPadicUltrametric p v) {α : Kˣ} {h C : ℚ} (hα : v (α : K) = h)
    {I : ℕ → (n : ℕ) → ZMod (p ^ n) → K} {j n : ℕ} {a : ZMod (p ^ n)}
    (hIj : valLowerBound v
      (∑ m ∈ Finset.range (j + 1), (Nat.choose j m : K) * (-(a.val : K)) ^ (j - m) * I m n a)
      ((n : ℚ) * (j : ℚ) - C)) :
    valLowerBound v (ballTaylorMoment (fun m => amiceScaleDistrib α (I m)) j n a)
      ((n : ℚ) * ((j : ℚ) - h) - C) := by
  have hfac : ballTaylorMoment (fun m => amiceScaleDistrib α (I m)) j n a =
      ((α⁻¹ : Kˣ) : K) ^ n *
        ∑ m ∈ Finset.range (j + 1), (Nat.choose j m : K) * (-(a.val : K)) ^ (j - m) * I m n a := by
    unfold ballTaylorMoment amiceScaleDistrib
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hval_inv : ∀ k : ℕ, v (((α⁻¹ : Kˣ) : K) ^ k) = -(k : ℚ) * h := by
    intro k
    induction k with
    | zero => simpa using val_one_eq_zero hv
    | succ m ih =>
      have hα0 : (α : K) ≠ 0 := Units.ne_zero α
      have hinv0 : ((α⁻¹ : Kˣ) : K) ≠ 0 := Units.ne_zero α⁻¹
      have h1 : v (((α⁻¹ : Kˣ) : K) * (α : K)) = v ((α⁻¹ : Kˣ) : K) + v (α : K) :=
        hv.2.2.1 _ _ hinv0 hα0
      rw [Units.inv_mul, val_one_eq_zero hv, hα] at h1
      rw [pow_succ, hv.2.2.1 _ _ (pow_ne_zero m hinv0) hinv0, ih, Nat.cast_succ]
      linarith
  rw [hfac]
  have hscale : valLowerBound v (((α⁻¹ : Kˣ) : K) ^ n) (-(n : ℚ) * h) :=
    fun _ => le_of_eq (hval_inv n).symm
  exact valLowerBound_mono (le_of_eq (by ring)) (valLowerBound_mul hv hscale hIj)

/-- **Zero-Kernel Reconstruction Theorem**: if `δ` is `h`-admissible and `M_j(δ) = 0` for all
`0 ≤ j ≤ ⌊h⌋₊`, then `δ d n a = 0` for every degree `d`, level `n`, and ball `a`. -/
theorem eq_zero_of_isVishikAdmissible_vanish_low {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) {h : ℚ}
    {δ : ℕ → (n : ℕ) → ZMod (p ^ n) → K} (hδ : IsVishikAdmissible p v h δ)
    (hlow : ∀ j ≤ ⌊h⌋₊, ∀ (N : ℕ) (b : ZMod (p ^ N)), ballTaylorMoment δ j N b = 0)
    (d n : ℕ) (a : ZMod (p ^ n)) : δ d n a = 0 := by
  apply eq_zero_of_forall_valLowerBound (v := v)
  intro B
  classical
  let Cfn : ℕ → ℚ := fun r => Classical.choose (hδ.2 r)
  have hCfn : ∀ (r N : ℕ) (b : ZMod (p ^ N)),
      valLowerBound v (ballTaylorMoment δ r N b) ((N : ℚ) * ((r : ℚ) - h) - Cfn r) :=
    fun r => Classical.choose_spec (hδ.2 r)
  have hne_range : (Finset.range (d + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)
  let Cmax : ℚ := (Finset.range (d + 1)).sup' hne_range Cfn
  let η : ℚ := (⌊h⌋₊ : ℚ) + 1 - h
  have hη : 0 < η := by
    dsimp [η]
    linarith [Nat.lt_floor_add_one h]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((B + Cmax) / η)
  let N : ℕ := max n N₀
  have hnN : n ≤ N := le_max_left n N₀
  have hNB : B ≤ (N : ℚ) * η - Cmax := by
    have hN0_le : (N₀ : ℚ) ≤ (N : ℚ) := by exact_mod_cast le_max_right n N₀
    have hmul : B + Cmax < (N : ℚ) * η := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hN₀ hN0_le)
    linarith
  rw [← ballLevelFiber_sum_of_isBallProjDistrib (hδ.1 d) hnN a]
  refine valLowerBound_sum_const hv (ballLevelFiber p hnN a) (fun b => δ d N b) B ?_
  intro b _
  rw [moment_eq_sum_ballTaylorMoment δ d N b]
  refine valLowerBound_sum_const hv (Finset.range (d + 1)) _ B ?_
  intro r hr
  by_cases hle : r ≤ ⌊h⌋₊
  · rw [hlow r hle N b, mul_zero]
    exact valLowerBound_zero v B
  · have hgt_r : ⌊h⌋₊ + 1 ≤ r := by omega
    have hr_rat : (⌊h⌋₊ : ℚ) + 1 ≤ (r : ℚ) := by exact_mod_cast hgt_r
    have hslope : η ≤ (r : ℚ) - h := by
      dsimp [η]
      linarith
    have hCr_le : Cfn r ≤ Cmax := Finset.le_sup' Cfn hr
    have hN_mul : (N : ℚ) * η ≤ (N : ℚ) * ((r : ℚ) - h) :=
      mul_le_mul_of_nonneg_left hslope (Nat.cast_nonneg N)
    have hMr : valLowerBound v (ballTaylorMoment δ r N b) B :=
      valLowerBound_mono (by linarith) (hCfn r N b)
    have hnat : ((Nat.choose d r : K) * (b.val : K) ^ (d - r)) =
        ((Nat.choose d r * b.val ^ (d - r) : ℕ) : K) := by
      push_cast
      ring
    have hcoeff : valLowerBound v ((Nat.choose d r : K) * (b.val : K) ^ (d - r)) 0 := by
      rw [hnat]
      exact (valLowerBound_natCast_and_pow_p hv _ 0).1
    simpa only [zero_add] using valLowerBound_mul hv hcoeff hMr

/-- **Amice-Velu-Vishik Uniqueness Theorem**: for `2 ≤ k` and `0 ≤ h < (k : ℚ) - 1`, two
`h`-admissible moment towers agreeing on modular degrees `0 ≤ m ≤ k - 2` are equal everywhere. -/
theorem amice_velu_vishik_uniqueness {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) {k : ℕ} {h : ℚ}
    (hk : 2 ≤ k) (hh0 : 0 ≤ h) (hhk : h < (k : ℚ) - 1)
    {μ ν : ℕ → (n : ℕ) → ZMod (p ^ n) → K} (hμ : IsVishikAdmissible p v h μ)
    (hν : IsVishikAdmissible p v h ν)
    (hmod : ∀ m ≤ k - 2, ∀ (n : ℕ) (a : ZMod (p ^ n)), μ m n a = ν m n a) : μ = ν := by
  have hfl : ⌊h⌋₊ ≤ k - 2 := floor_slope_le_weight_sub_two hk hh0 hhk
  have hsub_adm : IsVishikAdmissible p v h (μ - ν) := isVishikAdmissible_sub hv hμ hν
  have hlow : ∀ j ≤ ⌊h⌋₊, ∀ (N : ℕ) (b : ZMod (p ^ N)), ballTaylorMoment (μ - ν) j N b = 0 := by
    intro j hj N b
    unfold ballTaylorMoment
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmk : m ≤ k - 2 :=
      le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (le_trans hj hfl)
    simp [Pi.sub_apply, hmod m hmk N b]
  funext d n a
  exact sub_eq_zero.mp (eq_zero_of_isVishikAdmissible_vanish_low hv hsub_adm hlow d n a)

/-- Unique reconstruction of arbitrary polynomial integrals `P : Polynomial K` on residue balls. -/
theorem integratePolyOnBall_eq_of_agree_modular {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) {k : ℕ} {h : ℚ}
    (hk : 2 ≤ k) (hh0 : 0 ≤ h) (hhk : h < (k : ℚ) - 1)
    {μ ν : ℕ → (n : ℕ) → ZMod (p ^ n) → K} (hμ : IsVishikAdmissible p v h μ)
    (hν : IsVishikAdmissible p v h ν)
    (hmod : ∀ m ≤ k - 2, ∀ (n : ℕ) (a : ZMod (p ^ n)), μ m n a = ν m n a)
    (P : Polynomial K) (n : ℕ) (a : ZMod (p ^ n)) :
    integratePolyOnBall μ P n a = integratePolyOnBall ν P n a := by
  rw [amice_velu_vishik_uniqueness hv hk hh0 hhk hμ hν hmod]

/-! ## §5. Concrete Ground Realizations Over ℚ at p = 3 and p = 5 -/

/-- Rational-valued additive `p`-adic valuation `(padicValRat p q : ℚ)` on `ℚ`. -/
noncomputable def ratPadicValuation (p : ℕ) (q : ℚ) : ℚ := (padicValRat p q : ℚ)

/-- For every prime `p`, `ratPadicValuation p` satisfies `IsPadicUltrametric p`. -/
theorem isPadicUltrametric_ratPadicValuation {p : ℕ} [Fact (Nat.Prime p)] :
    IsPadicUltrametric p (ratPadicValuation p) := by
  have hp1 : 1 < p := Nat.Prime.one_lt Fact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ratPadicValuation
    exact_mod_cast padicValRat.self hp1
  · intro x _
    unfold ratPadicValuation
    exact_mod_cast padicValRat.neg x
  · intro x y hx hy
    unfold ratPadicValuation
    exact_mod_cast padicValRat.mul hx hy
  · intro x y _ _ hxy
    unfold ratPadicValuation
    exact_mod_cast padicValRat.min_le_padicValRat_add hxy

/-- Closed ground evaluations of `ratPadicValuation` at `p = 3` and `p = 5`. -/
theorem ratPadicValuation_three_and_five_evals :
    ratPadicValuation 3 (9 / 5) = 2 ∧ ratPadicValuation 5 (50 / 3) = 2 := by
  let hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3 := @isPadicUltrametric_ratPadicValuation 3 hp3
  have h5 := @isPadicUltrametric_ratPadicValuation 5 hp5
  have h3_9 : ratPadicValuation 3 9 = 2 := by
    have hp := (@valLowerBound_natCast_and_pow_p ℚ _ _ 3 hp3 _ h3 0 2).2
    norm_num at hp
    exact hp
  have h5_25 : ratPadicValuation 5 25 = 2 := by
    have hp := (@valLowerBound_natCast_and_pow_p ℚ _ _ 5 hp5 _ h5 0 2).2
    norm_num at hp
    exact hp
  refine ⟨?_, ?_⟩
  · have hmul := h3.2.2.1 (9 / 5) 5 (by norm_num) (by norm_num)
    have hprod : (9 / 5 : ℚ) * 5 = 9 := by norm_num
    rw [hprod, h3_9] at hmul
    unfold ratPadicValuation at hmul ⊢
    have h5z : (padicValRat 3 5 : ℚ) = 0 := by
      exact_mod_cast padicValInt.eq_zero_of_not_dvd (by decide : ¬ (3 : ℤ) ∣ 5)
    linarith
  · have hmul1 := h5.2.2.1 (50 / 3) 3 (by norm_num) (by norm_num)
    have hmul2 := h5.2.2.1 25 2 (by norm_num) (by norm_num)
    have hp1 : (50 / 3 : ℚ) * 3 = 25 * 2 := by norm_num
    rw [hp1, hmul2, h5_25] at hmul1
    unfold ratPadicValuation at hmul1 ⊢
    have h3z : (padicValRat 5 3 : ℚ) = 0 := by
      exact_mod_cast padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ 3)
    have h2z : (padicValRat 5 2 : ℚ) = 0 := by
      exact_mod_cast padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ 2)
    linarith

/-- Dirac moment tower at `x₀ : ℕ` assigning `(x₀ : K) ^ m` to the residue ball of `x₀`. -/
def diracBallMoments {K : Type*} [Semiring K] (p x₀ : ℕ) (m n : ℕ) (a : ZMod (p ^ n)) : K :=
  if (x₀ : ZMod (p ^ n)) = a then (x₀ : K) ^ m else 0

/-- For prime `p` and `x₀ : ℕ`, `diracBallMoments p x₀` is a projective moment tower. -/
theorem isProjMomentTower_diracBallMoments {K : Type*} [Semiring K] (p : ℕ) [Fact (Nat.Prime p)]
    (x₀ : ℕ) : IsProjMomentTower p (diracBallMoments (K := K) p x₀) := by
  intro m n a
  unfold diracBallMoments
  by_cases ha : (x₀ : ZMod (p ^ n)) = a
  · subst ha
    have hmem : (x₀ : ZMod (p ^ (n + 1))) ∈ ballStepFiber p n (x₀ : ZMod (p ^ n)) := by
      rw [mem_ballStepFiber_iff, map_natCast]
    rw [Finset.sum_eq_single (x₀ : ZMod (p ^ (n + 1)))]
    · simp
    · intro b _ hbne
      exact ite_eq_right_of_eq_false _ _ (eq_false hbne.symm)
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    refine Finset.sum_eq_zero fun b hb => ?_
    refine ite_eq_right_of_eq_false _ _ (eq_false fun hxb => ha ?_)
    rw [← (mem_ballStepFiber_iff a b).mp hb, ← hxb, map_natCast]

/-- For prime `p`, `x₀ : ℕ`, and any slope `0 ≤ h`, `diracBallMoments p x₀` is `h`-admissible. -/
theorem isVishikAdmissible_diracBallMoments {K : Type*} [Field K] [CharZero K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) (x₀ : ℕ) {h : ℚ}
    (hh0 : 0 ≤ h) : IsVishikAdmissible p v h (diracBallMoments p x₀) := by
  refine ⟨isProjMomentTower_diracBallMoments p x₀, fun j => ⟨0, fun n a => ?_⟩⟩
  rw [sub_zero]
  by_cases ha : (x₀ : ZMod (p ^ n)) = a
  · have htaylor : ballTaylorMoment (diracBallMoments (K := K) p x₀) j n a =
        ((x₀ : K) - (a.val : K)) ^ j := by
      unfold ballTaylorMoment diracBallMoments
      have hite : ∀ m ∈ Finset.range (j + 1),
          (Nat.choose j m : K) * (-(a.val : K)) ^ (j - m) *
            (if (x₀ : ZMod (p ^ n)) = a then (x₀ : K) ^ m else 0) =
          (x₀ : K) ^ m * (-(a.val : K)) ^ (j - m) * (Nat.choose j m : K) := by
        intro m _
        rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
        ring
      rw [Finset.sum_congr rfl hite, ← add_pow, sub_eq_add_neg]
    rw [htaylor]
    have hmod : x₀ % p ^ n = a.val := by rw [← ZMod.val_natCast (n := p ^ n) x₀, ha]
    have hdiv := Nat.div_add_mod x₀ (p ^ n)
    rw [hmod] at hdiv
    have hdiff : (x₀ : K) - (a.val : K) = ((x₀ / p ^ n : ℕ) : K) * (p : K) ^ n := by
      have hnat : ((p ^ n * (x₀ / p ^ n) + a.val : ℕ) : K) = (x₀ : K) := congrArg Nat.cast hdiv
      push_cast at hnat
      linear_combination -hnat
    have hpow : ((x₀ : K) - (a.val : K)) ^ j =
        (((x₀ / p ^ n) ^ j : ℕ) : K) * (p : K) ^ (n * j) := by
      rw [hdiff, mul_pow, ← pow_mul, Nat.cast_pow]
    rw [hpow]
    have hq_val : valLowerBound v ((((x₀ / p ^ n) ^ j : ℕ) : K)) 0 :=
      (valLowerBound_natCast_and_pow_p hv _ 0).1
    have hp_val : valLowerBound v ((p : K) ^ (n * j)) ((n : ℚ) * (j : ℚ)) := by
      intro _
      rw [(valLowerBound_natCast_and_pow_p hv 0 (n * j)).2, Nat.cast_mul]
    have hprod := valLowerBound_mul hv hq_val hp_val
    rw [zero_add] at hprod
    have hle : (n : ℚ) * ((j : ℚ) - h) ≤ (n : ℚ) * (j : ℚ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    exact valLowerBound_mono hle hprod
  · have hzero : ballTaylorMoment (diracBallMoments (K := K) p x₀) j n a = 0 := by
      unfold ballTaylorMoment diracBallMoments
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha), mul_zero]
    rw [hzero]
    exact valLowerBound_zero v _

/-- Dirac-derivative moment tower `δ_0'` (`P ↦ P'(0)`) setting `(1, n, 0) ↦ 1` and `0` else. -/
def diracDerivMoments {K : Type*} [Ring K] (p : ℕ) (m n : ℕ) (a : ZMod (p ^ n)) : K :=
  if m = 1 ∧ a = 0 then 1 else 0

/-- For prime `p` and any slope `1 ≤ h`, `diracDerivMoments p` is `h`-admissible. -/
theorem isVishikAdmissible_diracDerivMoments {K : Type*} [Field K] {p : ℕ}
    [Fact (Nat.Prime p)] {v : K → ℚ} (hv : IsPadicUltrametric p v) {h : ℚ} (hh1 : 1 ≤ h) :
    IsVishikAdmissible p v h (diracDerivMoments p) := by
  refine ⟨fun m n a => ?_, fun j => ⟨0, fun n a => ?_⟩⟩
  · unfold diracDerivMoments
    by_cases hm : m = 1
    · subst hm
      by_cases ha : a = 0
      · subst ha
        have hmem : (0 : ZMod (p ^ (n + 1))) ∈ ballStepFiber p n 0 := by
          rw [mem_ballStepFiber_iff, map_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb0
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hb0 h.2)
        · intro hnot
          exact False.elim (hnot hmem)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.2)]
        refine Finset.sum_eq_zero fun b hb => ?_
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h => ha ?_)
        rw [← (mem_ballStepFiber_iff a b).mp hb, h.2, map_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hm h.1)]
      refine Finset.sum_eq_zero fun _ _ => ?_
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hm h.1)
  · rw [sub_zero]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ballTaylorMoment_zero]
      have hd0 : diracDerivMoments (K := K) p 0 n a = 0 := by simp [diracDerivMoments]
      rw [hd0]
      exact valLowerBound_zero v _
    · by_cases hj1 : j = 1
      · subst hj1
        by_cases ha : a = 0
        · subst ha
          have ht1 : ballTaylorMoment (diracDerivMoments (K := K) p) 1 n 0 = 1 := by
            unfold ballTaylorMoment diracDerivMoments
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp
          rw [ht1]
          intro _
          rw [val_one_eq_zero hv]
          push_cast
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
        · have ht0 : ballTaylorMoment (diracDerivMoments (K := K) p) 1 n a = 0 := by
            unfold ballTaylorMoment diracDerivMoments
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun hm => ha hm.2), mul_zero]
          rw [ht0]
          exact valLowerBound_zero v _
      · have hzero : ballTaylorMoment (diracDerivMoments (K := K) p) j n a = 0 := by
          unfold ballTaylorMoment diracDerivMoments
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : m = 1 ∧ a = 0
          · rcases hm with ⟨rfl, rfl⟩
            have hjsub : j - 1 ≠ 0 := by omega
            simp [ZMod.val_zero, zero_pow hjsub]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), mul_zero]
        rw [hzero]
        exact valLowerBound_zero v _

/-- Closed ordinary weight-`4` Hecke pinning `(4, -29 / 5, -2, 5)` over `ℚ` at `p = 3`. -/
def ordThreeBallPinning : HeckeBallPinning ℚ where
  weight := 4
  heckeTrace := -29 / 5
  nebentypusVal := -2
  eigenroot := ⟨5, 1 / 5, by norm_num, by norm_num⟩

/-- Closed supersingular weight-`3` Hecke pinning `(3, 15, 2, 10)` over `ℚ` at `p = 5`. -/
def ssFiveBallPinning : HeckeBallPinning ℚ where
  weight := 3
  heckeTrace := 15
  nebentypusVal := 2
  eigenroot := ⟨10, 1 / 10, by norm_num, by norm_num⟩

/-- Closed `3`-adic zero-mean unit difference distribution `δ_2 - δ_1` over `ℚ`. -/
def ordThreeBallDistrib : ℕ → (n : ℕ) → ZMod (3 ^ n) → ℚ :=
  fun m n a => diracBallMoments 3 2 m n a - diracBallMoments 3 1 m n a

/-- Closed `5`-adic supersingular slope-`1` derivative distribution `δ_0'` over `ℚ`. -/
def ssFiveDerivDistrib : ℕ → (n : ℕ) → ZMod (5 ^ n) → ℚ := diracDerivMoments 5

/-- Ground verification for `ordThreeBallPinning` at `p = 3` (ordinary slope `0`). -/
theorem ordThreeBallPinning_ground :
    amiceDualRoot ordThreeBallPinning = -54 / 5 ∧
      ratPadicValuation 3 (ordThreeBallPinning.eigenroot : ℚ) = 0 ∧
      IsAmiceEigenroot 3 ordThreeBallPinning := by
  refine ⟨?_, ?_, ⟨by decide, ?_⟩⟩
  · norm_num [amiceDualRoot, ordThreeBallPinning]
  · change (padicValRat 3 5 : ℚ) = 0
    exact_mod_cast padicValInt.eq_zero_of_not_dvd (by decide : ¬ (3 : ℤ) ∣ 5)
  · norm_num [ordThreeBallPinning]

/-- Ground verification for `ssFiveBallPinning` at `p = 5` (supersingular slope `(3 - 1)/2 = 1`). -/
theorem ssFiveBallPinning_ground :
    amiceDualRoot ssFiveBallPinning = 5 ∧
      ratPadicValuation 5 (ssFiveBallPinning.eigenroot : ℚ) =
        vishikSupersingularSlope ssFiveBallPinning.weight ∧
      IsAmiceEigenroot 5 ssFiveBallPinning := by
  let hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 := @isPadicUltrametric_ratPadicValuation 5 hp5
  refine ⟨?_, ?_, ⟨by decide, ?_⟩⟩
  · norm_num [amiceDualRoot, ssFiveBallPinning]
  · have hmul := h5.2.2.1 5 2 (by norm_num) (by norm_num)
    have h2 : ratPadicValuation 5 2 = 0 := by
      change (padicValRat 5 2 : ℚ) = 0
      exact_mod_cast padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ 2)
    have hp1 := h5.1
    change ratPadicValuation 5 10 = ((3 : ℚ) - 1) / 2
    have h10 : ((5 : ℚ) * 2) = 10 := by norm_num
    rw [h10] at hmul
    norm_num at hp1 ⊢
    linarith
  · norm_num [ssFiveBallPinning]

/-- Ground verification that `ordThreeBallDistrib` is `0`- and `(1/2)`-admissible at `p = 3`. -/
theorem ordThreeBallDistrib_ground :
    @IsVishikAdmissible ℚ _ 3 ⟨by decide⟩ (ratPadicValuation 3) 0 ordThreeBallDistrib ∧
      @IsVishikAdmissible ℚ _ 3 ⟨by decide⟩ (ratPadicValuation 3) (vishikSupersingularSlope 2)
        ordThreeBallDistrib ∧
      integratePolyOnBall ordThreeBallDistrib (Polynomial.X ^ 2 + Polynomial.C 1) 1 2 = 5 := by
  let hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv3 := @isPadicUltrametric_ratPadicValuation 3 hp3
  have h0 : @IsVishikAdmissible ℚ _ 3 hp3 (ratPadicValuation 3) 0 ordThreeBallDistrib :=
    @isVishikAdmissible_sub ℚ _ 3 hp3 _ hv3 0 _ _
      (@isVishikAdmissible_diracBallMoments ℚ _ _ 3 hp3 _ hv3 2 0 le_rfl)
      (@isVishikAdmissible_diracBallMoments ℚ _ _ 3 hp3 _ hv3 1 0 le_rfl)
  have hhalf : @IsVishikAdmissible ℚ _ 3 hp3 (ratPadicValuation 3) (vishikSupersingularSlope 2)
      ordThreeBallDistrib :=
    @isVishikAdmissible_sub ℚ _ 3 hp3 _ hv3 (vishikSupersingularSlope 2) _ _
      (@isVishikAdmissible_diracBallMoments ℚ _ _ 3 hp3 _ hv3 2 _
        (by norm_num [vishikSupersingularSlope]))
      (@isVishikAdmissible_diracBallMoments ℚ _ _ 3 hp3 _ hv3 1 _
        (by norm_num [vishikSupersingularSlope]))
  refine ⟨h0, hhalf, ?_⟩
  rw [(integratePolyOnBall_add_and_smul ordThreeBallDistrib 1 (Polynomial.X ^ 2)
    (Polynomial.C 1) 1 2).1]
  rw [integratePolyOnBall_X_pow]
  have hc1 : Polynomial.C (1 : ℚ) = Polynomial.C (1 : ℚ) * Polynomial.X ^ 0 := by simp
  rw [hc1, (integratePolyOnBall_add_and_smul ordThreeBallDistrib 1 (Polynomial.X ^ 0) 0 1 2).2]
  rw [integratePolyOnBall_X_pow]
  have hne : ((1 : ℕ) : ZMod (3 ^ 1)) ≠ 2 := by decide
  have heq : ((2 : ℕ) : ZMod (3 ^ 1)) = 2 := rfl
  simp only [ordThreeBallDistrib, diracBallMoments, heq, hne, ↓reduceIte]
  norm_num

/-- Ground verification that `ssFiveDerivDistrib` is supersingular `1`-admissible at `p = 5`. -/
theorem ssFiveDerivDistrib_ground :
    @IsVishikAdmissible ℚ _ 5 ⟨by decide⟩ (ratPadicValuation 5) (vishikSupersingularSlope 3)
        ssFiveDerivDistrib ∧
      ssFiveDerivDistrib 1 1 0 = 1 ∧
      integratePolyOnBall ssFiveDerivDistrib
        (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X) 1 0 = 3 := by
  let hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv5 := @isPadicUltrametric_ratPadicValuation 5 hp5
  refine ⟨@isVishikAdmissible_diracDerivMoments ℚ _ 5 hp5 _ hv5 _
      (by norm_num [vishikSupersingularSlope]), rfl, ?_⟩
  rw [(integratePolyOnBall_add_and_smul ssFiveDerivDistrib 3 (Polynomial.X ^ 2)
    (Polynomial.C 3 * Polynomial.X) 1 0).1, integratePolyOnBall_X_pow]
  rw [(integratePolyOnBall_add_and_smul ssFiveDerivDistrib 3 Polynomial.X 0 1 0).2]
  have hx1 : (Polynomial.X : Polynomial ℚ) = Polynomial.X ^ 1 := (pow_one _).symm
  rw [hx1, integratePolyOnBall_X_pow]
  norm_num [ssFiveDerivDistrib, diracDerivMoments]

/-- `ssFiveDerivDistrib` is strictly non-ordinary: it fails `0`-admissibility at `p = 5`. -/
theorem not_ordinary_admissible_ssFiveDerivDistrib :
    ¬ @IsVishikAdmissible ℚ _ 5 ⟨by decide⟩ (ratPadicValuation 5) 0 ssFiveDerivDistrib := by
  intro hadm
  obtain ⟨C, hC⟩ := hadm.2 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 + 1)
  have ht1 : ballTaylorMoment ssFiveDerivDistrib 1 n 0 = 1 := by
    unfold ballTaylorMoment ssFiveDerivDistrib diracDerivMoments
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hv := hC n 0
  rw [ht1] at hv
  have hle : (n : ℚ) * ((1 : ℚ) - 0) - C ≤ ratPadicValuation 5 1 := hv one_ne_zero
  have hv1 : ratPadicValuation 5 1 = 0 := by
    unfold ratPadicValuation
    simp
  have hmax : C ≤ max C 0 := le_max_left C 0
  linarith

/-! ## §6. Sharpness Boundaries and Critical-Slope Obstructions -/

/-- Non-eigenroot pinning `(3, 6, -1, 2)` at `p = 3` where `2^2 - 6*2 + (-1)*3^2 = -17 ≠ 0`. -/
def nonEigenThreeBallPinning : HeckeBallPinning ℚ where
  weight := 3
  heckeTrace := 6
  nebentypusVal := -1
  eigenroot := ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- Concrete solution `u_0 = 1, u_1 = 0, u_{n+2} = 6 u_{n+1} + 9 u_n` at `p = 3`. -/
def nonEigenBallSeq : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => 6 * nonEigenBallSeq (n + 1) + 9 * nonEigenBallSeq n

/-- Positive ground evaluations for `nonEigenThreeBallPinning` and `nonEigenBallSeq`. -/
theorem nonEigenThreeBallPinning_eval :
    amiceDualRoot nonEigenThreeBallPinning = 4 ∧
      nonEigenBallSeq 2 = 9 ∧
      amiceStabilizeSeq nonEigenThreeBallPinning nonEigenBallSeq 1 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [amiceDualRoot, nonEigenThreeBallPinning]
  · norm_num [nonEigenBallSeq]
  · norm_num [amiceStabilizeSeq, amiceDualRoot, nonEigenThreeBallPinning, nonEigenBallSeq]

/-- **Sharpness 1 (Critical Slope `h = k - 1`)**: at `p = 3, k = 2, h = 1`, `diracDerivMoments 3`
is `1`-admissible and vanishes on modular degrees `m ≤ k - 2 = 0`, yet is non-zero at `m = 1`. -/
theorem critical_slope_uniqueness_counterexample :
    ¬ ((1 : ℚ) < (2 : ℚ) - 1) ∧
      @IsVishikAdmissible ℚ _ 3 ⟨by decide⟩ (ratPadicValuation 3) 1
        (diracDerivMoments (K := ℚ) 3) ∧
      (∀ m ≤ 2 - 2, ∀ (n : ℕ) (a : ZMod (3 ^ n)), (diracDerivMoments 3 m n a : ℚ) = 0) ∧
      (diracDerivMoments 3 1 0 0 : ℚ) ≠ 0 := by
  let hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv3 := @isPadicUltrametric_ratPadicValuation 3 hp3
  refine ⟨by norm_num, @isVishikAdmissible_diracDerivMoments ℚ _ 3 hp3 _ hv3 1 le_rfl, ?_, ?_⟩
  · intro m hm n a
    have hm0 : m = 0 := by omega
    subst hm0
    simp [diracDerivMoments]
  · norm_num [diracDerivMoments]

/-- **Sharpness 2 (Archimedean vs. Ultrametric Subdivision)**: at even depth `2 * M` for slope
`h = 1 / 2`, summing `p ^ (2 * M)` archimedean sub-ball bounds `(p ^ M)⁻¹` diverges as `p ^ M`,
whereas ultrametric summation preserves valuation `≥ M`. -/
theorem archimedean_subdivision_blowup_sharpness {p : ℕ} [Fact (Nat.Prime p)] (M : ℕ) :
    ((ballLevelFiber p (Nat.zero_le (2 * M)) 0).card : ℚ) * ((p : ℚ) ^ M)⁻¹ = (p : ℚ) ^ M ∧
      (∀ B : ℚ, ∃ L : ℕ,
        B ≤ ((ballLevelFiber p (Nat.zero_le (2 * L)) 0).card : ℚ) * ((p : ℚ) ^ L)⁻¹) ∧
      valLowerBound (ratPadicValuation p)
        (∑ b ∈ ballLevelFiber p (Nat.zero_le (2 * M)) 0, (p : ℚ) ^ M * ((b.val : ℚ) + 1))
        (M : ℚ) := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  have hcard : ∀ L : ℕ,
      ((ballLevelFiber p (Nat.zero_le (2 * L)) 0).card : ℚ) * ((p : ℚ) ^ L)⁻¹ = (p : ℚ) ^ L := by
    intro L
    rw [card_ballLevelFiber (Nat.zero_le (2 * L)) 0, Nat.sub_zero, two_mul, pow_add]
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero L hp0), mul_one]
  refine ⟨hcard M, fun B => ?_, ?_⟩
  · obtain ⟨L, hL⟩ := exists_nat_gt B
    refine ⟨L, ?_⟩
    rw [hcard L]
    have hge : L ≤ p ^ L := le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
      (Nat.pow_le_pow_left hp2 L)
    have hge_rat : (L : ℚ) ≤ (p : ℚ) ^ L := by exact_mod_cast hge
    linarith
  · have hvp := isPadicUltrametric_ratPadicValuation (p := p)
    refine valLowerBound_sum_const hvp _ _ (M : ℚ) fun b _ => ?_
    have hpM : valLowerBound (ratPadicValuation p) ((p : ℚ) ^ M) (M : ℚ) := by
      intro _
      rw [(valLowerBound_natCast_and_pow_p hvp 0 M).2]
    have hb1 : valLowerBound (ratPadicValuation p) ((b.val : ℚ) + 1) 0 := by
      have hcast : ((b.val : ℚ) + 1) = ((b.val + 1 : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hcast]
      exact (valLowerBound_natCast_and_pow_p hvp (b.val + 1) 0).1
    simpa only [add_zero] using valLowerBound_mul hvp hpM hb1

/-- **Sharpness 3 (Non-Eigenroot Breaks `U_p`-Stabilization)**: when `¬ IsAmiceEigenroot`, both
`amiceStabilizeSeq` and `stabilizeBallSymbol` fail `U_p`-eigenvalue invariance. -/
theorem non_eigenroot_stabilization_counterexample :
    (∀ n : ℕ, nonEigenBallSeq (n + 2) =
      nonEigenThreeBallPinning.heckeTrace * nonEigenBallSeq (n + 1) -
        nonEigenThreeBallPinning.nebentypusVal *
          (3 : ℚ) ^ (nonEigenThreeBallPinning.weight - 1) * nonEigenBallSeq n) ∧
      ¬ IsAmiceEigenroot 3 nonEigenThreeBallPinning ∧
      amiceStabilizeSeq nonEigenThreeBallPinning nonEigenBallSeq 1 ≠
        (nonEigenThreeBallPinning.eigenroot : ℚ) *
          amiceStabilizeSeq nonEigenThreeBallPinning nonEigenBallSeq 0 ∧
      ¬ @IsUpBallEigen ℚ _ 3 ⟨by decide⟩ nonEigenThreeBallPinning.eigenroot
          (@stabilizeBallSymbol ℚ _ 3 ⟨by decide⟩ nonEigenThreeBallPinning
            (@sphericalBallSymbol ℚ _ _ 3 ⟨by decide⟩ nonEigenBallSeq)) := by
  have hrec : ∀ n : ℕ, nonEigenBallSeq (n + 2) =
      nonEigenThreeBallPinning.heckeTrace * nonEigenBallSeq (n + 1) -
        nonEigenThreeBallPinning.nebentypusVal *
          (3 : ℚ) ^ (nonEigenThreeBallPinning.weight - 1) * nonEigenBallSeq n := by
    intro n
    change 6 * nonEigenBallSeq (n + 1) + 9 * nonEigenBallSeq n = _
    norm_num [nonEigenThreeBallPinning]
  refine ⟨hrec, ?_, ?_, ?_⟩
  · intro hroot
    have heq := hroot.2
    norm_num [nonEigenThreeBallPinning] at heq
  · norm_num [amiceStabilizeSeq, amiceDualRoot, nonEigenThreeBallPinning, nonEigenBallSeq]
  · intro hup
    let hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h0 := hup 0 0
    have hcard0 : (@ballStepFiber 3 hp3 0 0).card = 3 := @card_ballStepFiber 3 hp3 0 0
    have hcard1 : ∀ a' : ZMod (3 ^ 1), (@ballStepFiber 3 hp3 1 a').card = 3 :=
      fun a' => @card_ballStepFiber 3 hp3 1 a'
    unfold stabilizeBallSymbol sphericalBallSymbol at h0
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard0, hcard1, nsmul_eq_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0] at h0
    norm_num [amiceDualRoot, nonEigenThreeBallPinning, nonEigenBallSeq] at h0

/-- **Sharpness 4 (Weight `k = 1` Empty Ranges)**: at weight `k = 1`, both `0 ≤ j ≤ k - 2` in `ℤ`
and `0 ≤ h < k - 1` in `ℚ` are strictly empty. -/
theorem weight_one_empty_modular_range :
    ¬ (∃ j : ℤ, 0 ≤ j ∧ j ≤ (1 : ℤ) - 2) ∧
      ¬ (∃ h : ℚ, 0 ≤ h ∧ h < (1 : ℚ) - 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj0, hj1⟩
    linarith
  · rintro ⟨h, hh0, hh1⟩
    linarith

end NumberTheory.LFunctions.AmiceVeluDistrib
