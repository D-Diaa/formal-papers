module

public import PaperLib.Dynamics.Ergodic.GroupUniqueErgodicity
public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Dynamics.Flow.SpecialSemiflow

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Positive-Roof Suspension Spaces, Straightening Homeomorphisms, and Minimality

Core topological infrastructure for continuous positive-roof suspension flows over homeomorphisms
`T : X ≃ₜ X`: signed Birkhoff cocycle `Dynamics.roofCocycle`, quotient space
`Dynamics.RoofSuspensionSpace`, unique fundamental-domain representation in
`Dynamics.specialPhaseSpace`, straightening homeomorphism `Dynamics.roofSuspensionHomeomorphUnit`
onto `Homeomorph.SuspensionSpace T`, topological inheritance (compact, Hausdorff, second countable,
metrizable), continuous unit-speed flow `Dynamics.roofSuspensionFlow`, minimality transfer, and
flow unique/strict ergodicity predicates (`Flow.IsUniquelyErgodic`, `Flow.IsStrictlyErgodic`).

## Main declarations

- `Dynamics.roofCocycle`, `Dynamics.roofCocycle_def`, `Dynamics.roofCocycle_zero`,
  `Dynamics.roofCocycle_one`, `Dynamics.roofCocycle_neg_one`, `Dynamics.roofCocycle_add`,
  `Dynamics.roofCocycle_natCast`, `Dynamics.roofCocycle_neg`, `Dynamics.continuous_roofCocycle`,
  `Dynamics.exists_roofCocycle_bracket`
- `Dynamics.roofSuspensionSetoid`, `Dynamics.RoofSuspensionSpace`, `Dynamics.roofSuspensionMk`,
  `Dynamics.roofSuspensionMk_def`, `Dynamics.roofSuspensionMk_eq_iff`,
  `Dynamics.roofSuspensionMk_sub_roofCocycle`, `Dynamics.roofSuspensionMk_add_roof`,
  `Dynamics.existsUnique_rep_specialPhaseSpace`, `Dynamics.isOpenMap_quotientMk_roofSuspension`
- `Dynamics.exists_pos_le_of_continuous_pos`, `Dynamics.roofSuspensionHomeomorphUnit`,
  `Dynamics.compactSpace_roofSuspensionSpace`, `Dynamics.t2Space_roofSuspensionSpace`,
  `Dynamics.secondCountableTopology_roofSuspensionSpace`,
  `Dynamics.metrizableSpace_roofSuspensionSpace`
- `Dynamics.roofSuspensionFlow`, `Dynamics.roofSuspensionFlow_def`,
  `Dynamics.roofSuspensionFlow_mk`, `Dynamics.isFlowEquivalence_roofSuspensionHomeomorphUnit`,
  `Dynamics.isMinimalSet_univ_suspensionFlow`, `Dynamics.isMinimalSet_univ_suspensionFlow_iff`,
  `Dynamics.isMinimalSet_univ_roofSuspensionFlow`,
  `Dynamics.isMinimalSet_univ_roofSuspensionFlow_iff`
- `Flow.IsUniquelyErgodic`, `Flow.isUniquelyErgodic_def`, `Flow.isUniquelyErgodic_iff`,
  `Flow.IsUniquelyErgodic.uniqueErgodicMeasure`, `Flow.IsUniquelyErgodic.isProbabilityMeasure`,
  `Flow.IsUniquelyErgodic.measurePreserving`, `Flow.IsStrictlyErgodic`,
  `Flow.isStrictlyErgodic_def`, `Flow.isStrictlyErgodic_iff`,
  `Flow.isUniquelyErgodic_iff_isGroupUniquelyErgodic`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Signed Roof Cocycle -/

section RoofCocycle

variable {X : Type*} [TopologicalSpace X]

/-- Signed integer-indexed Birkhoff cocycle `S_k f(x)` over a homeomorphism `T : X ≃ₜ X`. -/
@[expose]
def roofCocycle (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) : ℝ :=
  if 0 ≤ k then birkhoffSum T f k.toNat x else -birkhoffSum (⇑T⁻¹) f (-k).toNat (T⁻¹ x)

/-- Definitional characterization of `Dynamics.roofCocycle`. -/
theorem roofCocycle_def (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    roofCocycle T f k x =
      if 0 ≤ k then birkhoffSum T f k.toNat x else -birkhoffSum (⇑T⁻¹) f (-k).toNat (T⁻¹ x) := rfl

/-- At `k = 0`, `Dynamics.roofCocycle` vanishes. -/
@[simp, grind =] theorem roofCocycle_zero (T : X ≃ₜ X) (f : X → ℝ) (x : X) :
    roofCocycle T f 0 x = 0 := by simp [roofCocycle]

/-- At `k = (n : ℤ)` for `n : ℕ`, `Dynamics.roofCocycle` equals `birkhoffSum T f n x`. -/
theorem roofCocycle_natCast (T : X ≃ₜ X) (f : X → ℝ) (n : ℕ) (x : X) :
    roofCocycle T f (n : ℤ) x = birkhoffSum T f n x := by simp [roofCocycle]

/-- At `k = -(n : ℤ)` for `n : ℕ`, `Dynamics.roofCocycle` equals `-birkhoffSum T⁻¹ f n (T⁻¹ x)`. -/
theorem roofCocycle_neg_natCast (T : X ≃ₜ X) (f : X → ℝ) (n : ℕ) (x : X) :
    roofCocycle T f (-(n : ℤ)) x = -birkhoffSum (⇑T⁻¹) f n (T⁻¹ x) := by
  cases n with
  | zero => simp [roofCocycle]
  | succ n =>
    have hneg : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
    simp only [roofCocycle, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

/-- At `k = 1`, `Dynamics.roofCocycle` equals `f x`. -/
@[simp, grind =] theorem roofCocycle_one (T : X ≃ₜ X) (f : X → ℝ) (x : X) :
    roofCocycle T f 1 x = f x := by simpa using roofCocycle_natCast T f 1 x

/-- At `k = -1`, `Dynamics.roofCocycle` equals `-f (T⁻¹ x)`. -/
@[simp, grind =] theorem roofCocycle_neg_one (T : X ≃ₜ X) (f : X → ℝ) (x : X) :
    roofCocycle T f (-1) x = -f (T⁻¹ x) := by simpa using roofCocycle_neg_natCast T f 1 x

private lemma homeomorph_zpow_natCast (T : X ≃ₜ X) (n : ℕ) (x : X) : (T ^ (n : ℤ)) x = T^[n] x := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, ih,
      Function.iterate_succ_apply']

private lemma homeomorph_inv_iterate_apply (T : X ≃ₜ X) (n : ℕ) (x : X) :
    (⇑T⁻¹)^[n] x = (T ^ (-(n : ℤ))) x := by
  induction n generalizing x with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Nat.cast_add, Nat.cast_one, neg_add, zpow_add,
      zpow_neg_one, Homeomorph.mul_apply]

/-- One-step forward identity for `Dynamics.roofCocycle`. -/
theorem roofCocycle_add_one (T : X ≃ₜ X) (f : X → ℝ) (m : ℤ) (x : X) :
    roofCocycle T f (m + 1) x = roofCocycle T f m x + f ((T ^ m) x) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, roofCocycle_natCast,
      roofCocycle_natCast, birkhoffSum_succ_apply, homeomorph_zpow_natCast]
  · push Not at hm; by_cases hm1 : m = -1
    · subst hm1; simp
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(m + 1) by omega)
      rw [show m + 1 = -(k : ℤ) by omega, show m = -((k + 1 : ℕ) : ℤ) by push_cast; omega,
        roofCocycle_neg_natCast, roofCocycle_neg_natCast, birkhoffSum_succ_apply,
        homeomorph_inv_iterate_apply, ← Homeomorph.mul_apply, ← zpow_neg_one, ← zpow_add,
        show -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) by push_cast; omega]; ring

/-- Exact cocycle identity for `Dynamics.roofCocycle`. -/
theorem roofCocycle_add (T : X ≃ₜ X) (f : X → ℝ) (m n : ℤ) (x : X) :
    roofCocycle T f (m + n) x = roofCocycle T f m x + roofCocycle T f n ((T ^ m) x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← add_assoc, roofCocycle_add_one, ih, roofCocycle_add_one,
      ← Homeomorph.mul_apply, ← zpow_add, add_comm (k : ℤ) m]; ring
  | pred k ih =>
    have h1 := roofCocycle_add_one T f (m + (-(k : ℤ) - 1)) x
    have h2 := roofCocycle_add_one T f (-(k : ℤ) - 1) ((T ^ m) x)
    rw [show m + (-(k : ℤ) - 1) + 1 = m + -(k : ℤ) by omega, ih,
      show (T ^ (m + (-(k : ℤ) - 1))) x = (T ^ (-(k : ℤ) - 1)) ((T ^ m) x) by
        rw [← Homeomorph.mul_apply, ← zpow_add, add_comm (-(k : ℤ) - 1) m]] at h1
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at h2; linarith

/-- Negation identity `roofCocycle T f (-k) x = -roofCocycle T f k ((T ^ (-k)) x)`. -/
theorem roofCocycle_neg (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    roofCocycle T f (-k) x = -roofCocycle T f k ((T ^ (-k)) x) := by
  have h := roofCocycle_add T f (-k) k x; rw [neg_add_cancel, roofCocycle_zero] at h; linarith

/-- Shifted negation identity `roofCocycle T f (-k) ((T ^ k) x) = -roofCocycle T f k x`. -/
theorem roofCocycle_neg_apply (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    roofCocycle T f (-k) ((T ^ k) x) = -roofCocycle T f k x := by
  have h := roofCocycle_add T f k (-k) x; rw [add_neg_cancel, roofCocycle_zero] at h; linarith

/-- Continuity of `x ↦ roofCocycle T f k x` for every `k : ℤ` whenever `f` is continuous. -/
theorem continuous_roofCocycle (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f) (k : ℤ) :
    Continuous (roofCocycle T f k) := by
  have hsum (g : X ≃ₜ X) (n : ℕ) : Continuous (birkhoffSum g f n) := by
    induction n with
    | zero => exact continuous_const.congr fun x ↦ (birkhoffSum_zero_apply g f x).symm
    | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hf.comp (g.continuous.iterate n))
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact (hsum T n).congr fun x ↦ (roofCocycle_natCast T f n x).symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    rw [show k = -(n : ℤ) by omega]
    exact ((hsum T⁻¹ n).comp T⁻¹.continuous).neg.congr fun x ↦
      (roofCocycle_neg_natCast T f n x).symm

/-- Nonnegative-time lower bound `(k : ℝ) * ε ≤ roofCocycle T f k x` when `∀ y, ε ≤ f y`. -/
theorem zsmul_le_roofCocycle_of_nonneg (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ} (hf : ∀ y, ε ≤ f y)
    {k : ℤ} (hk : 0 ≤ k) (x : X) : (k : ℝ) * ε ≤ roofCocycle T f k x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [roofCocycle_natCast]; simpa using nsmul_le_birkhoffSum_of_pos (⇑T) hf n x

/-- Nonpositive-time upper bound `roofCocycle T f k x ≤ (k : ℝ) * ε` when `∀ y, ε ≤ f y`. -/
theorem roofCocycle_le_zsmul_of_nonpos (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ} (hf : ∀ y, ε ≤ f y)
    {k : ℤ} (hk : k ≤ 0) (x : X) : roofCocycle T f k x ≤ (k : ℝ) * ε := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
  rw [show k = -(n : ℤ) by omega, roofCocycle_neg_natCast]
  have h := nsmul_le_birkhoffSum_of_pos (⇑T⁻¹) hf n (T⁻¹ x); push_cast; linarith

/-- Strict monotonicity of `k ↦ roofCocycle T f k x` when `0 < f y` for all `y : X`. -/
theorem strictMono_roofCocycle_of_pos (T : X ≃ₜ X) {f : X → ℝ} (hf : ∀ y, 0 < f y) (x : X) :
    StrictMono (fun k : ℤ ↦ roofCocycle T f k x) :=
  strictMono_int_of_lt_succ fun k ↦ by rw [roofCocycle_add_one]; linarith [hf ((T ^ k) x)]

/-- Unique integer Birkhoff bracket `roofCocycle T f k x ≤ t < roofCocycle T f (k + 1) x`. -/
theorem exists_roofCocycle_bracket (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) (t : ℝ) :
    ∃ k : ℤ, roofCocycle T f k x ≤ t ∧ t < roofCocycle T f (k + 1) x := by
  by_cases ht : 0 ≤ t
  · let m := lapCount (⇑T) f x t
    have hb := (lapCount_eq_iff_birkhoffSum_bounds (⇑T) hε hf x ht m).mp rfl
    refine ⟨(m : ℤ), by simpa only [roofCocycle_natCast] using hb.1, ?_⟩
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, roofCocycle_natCast]; exact hb.2
  · obtain ⟨n, hn⟩ := exists_nat_gt (-t / ε)
    have hn_le : roofCocycle T f (-(n : ℤ)) x ≤ t := by
      have h1 : -t < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      have h2 := roofCocycle_le_zsmul_of_nonpos T hf (k := -(n : ℤ)) (by omega) x
      push_cast at h2; linarith
    have hind (d : ℕ) (a : ℤ) (ha : roofCocycle T f a x ≤ t)
        (hb : t < roofCocycle T f (a + d) x) :
        ∃ k : ℤ, roofCocycle T f k x ≤ t ∧ t < roofCocycle T f (k + 1) x := by
      induction d generalizing a with
      | zero => simp only [CharP.cast_eq_zero, add_zero] at hb; linarith
      | succ d ih =>
        by_cases hmid : t < roofCocycle T f (a + 1) x
        · exact ⟨a, ha, hmid⟩
        · exact ih (a + 1) (not_lt.mp hmid)
            (by rwa [show a + 1 + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) by push_cast; omega])
    exact hind n (-(n : ℤ)) hn_le (by simpa using not_le.mp ht)

end RoofCocycle

/-! ### 2. Roof Suspension Space -/

section RoofSuspensionSpace

variable {X : Type*} [TopologicalSpace X]

/-- Equivalence relation on `X × ℝ` generated by `(x, t) ~ (T^k x, t - roofCocycle T f k x)`. -/
@[expose]
def roofSuspensionSetoid (T : X ≃ₜ X) (f : X → ℝ) : Setoid (X × ℝ) where
  r p q := ∃ k : ℤ, q.1 = (T ^ k) p.1 ∧ q.2 = p.2 - roofCocycle T f k p.1
  iseqv := ⟨fun p ↦ ⟨0, by simp⟩,
    fun {p q} ⟨k, hk1, hk2⟩ ↦ ⟨-k, by rw [hk1, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel,
      zpow_zero, Homeomorph.one_apply], by rw [hk1, hk2, roofCocycle_neg_apply]; ring⟩,
    fun {p q r} ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ ↦ ⟨k₁ + k₂, by rw [h3, h1, ← Homeomorph.mul_apply,
      ← zpow_add, add_comm k₂ k₁], by rw [h4, h2, h1, roofCocycle_add]; ring⟩⟩

/-- Equivalence characterization for `Dynamics.roofSuspensionSetoid`. -/
theorem roofSuspensionSetoid_rel_iff {T : X ≃ₜ X} {f : X → ℝ} {p q : X × ℝ} :
    roofSuspensionSetoid T f p q ↔
      ∃ k : ℤ, q.1 = (T ^ k) p.1 ∧ q.2 = p.2 - roofCocycle T f k p.1 := Iff.rfl

/-- The topological positive-roof suspension space `(X × ℝ) / ~` over `(T, f)`. -/
@[expose] def RoofSuspensionSpace (T : X ≃ₜ X) (f : X → ℝ) : Type _ :=
  Quotient (roofSuspensionSetoid T f)

/-- Quotient topology on `Dynamics.RoofSuspensionSpace`. -/
instance instTopologicalSpaceRoofSuspensionSpace (T : X ≃ₜ X) (f : X → ℝ) :
    TopologicalSpace (RoofSuspensionSpace T f) := instTopologicalSpaceQuotient

/-- Borel measurable space on `Dynamics.RoofSuspensionSpace`. -/
instance instMeasurableSpaceRoofSuspensionSpace (T : X ≃ₜ X) (f : X → ℝ) :
    MeasurableSpace (RoofSuspensionSpace T f) := borel (RoofSuspensionSpace T f)

/-- Every `Dynamics.RoofSuspensionSpace` carries its Borel measurable space structure. -/
instance instBorelSpaceRoofSuspensionSpace (T : X ≃ₜ X) (f : X → ℝ) :
    BorelSpace (RoofSuspensionSpace T f) := ⟨rfl⟩

/-- Canonical quotient projection `X → ℝ → RoofSuspensionSpace T f`. -/
@[expose] def roofSuspensionMk (T : X ≃ₜ X) (f : X → ℝ) (x : X) (t : ℝ) :
    RoofSuspensionSpace T f := Quotient.mk (roofSuspensionSetoid T f) (x, t)

/-- Definitional unfolding of `Dynamics.roofSuspensionMk` as `Quotient.mk`. -/
theorem roofSuspensionMk_def (T : X ≃ₜ X) (f : X → ℝ) (x : X) (t : ℝ) :
    roofSuspensionMk T f x t = Quotient.mk (roofSuspensionSetoid T f) (x, t) := rfl

/-- Continuity of the quotient projection `X × ℝ → RoofSuspensionSpace T f`. -/
theorem continuous_roofSuspensionMk (T : X ≃ₜ X) (f : X → ℝ) :
    Continuous (fun p : X × ℝ ↦ roofSuspensionMk T f p.1 p.2) := continuous_quotient_mk'

/-- Characterization of equality in `Dynamics.RoofSuspensionSpace`. -/
theorem roofSuspensionMk_eq_iff {T : X ≃ₜ X} {f : X → ℝ} {x₁ x₂ : X} {t₁ t₂ : ℝ} :
    roofSuspensionMk T f x₁ t₁ = roofSuspensionMk T f x₂ t₂ ↔
      ∃ k : ℤ, x₂ = (T ^ k) x₁ ∧ t₂ = t₁ - roofCocycle T f k x₁ := Quotient.eq

/-- Cocycle identification `[(T ^ k) x, t - roofCocycle T f k x] = [x, t]`. -/
theorem roofSuspensionMk_sub_roofCocycle (T : X ≃ₜ X) (f : X → ℝ) (x : X) (t : ℝ) (k : ℤ) :
    roofSuspensionMk T f ((T ^ k) x) (t - roofCocycle T f k x) = roofSuspensionMk T f x t :=
  (roofSuspensionMk_eq_iff.mpr ⟨k, rfl, rfl⟩).symm

/-- Cocycle identification `[x, t + roofCocycle T f k x] = [(T ^ k) x, t]`. -/
theorem roofSuspensionMk_add_roofCocycle (T : X ≃ₜ X) (f : X → ℝ) (x : X) (t : ℝ) (k : ℤ) :
    roofSuspensionMk T f x (t + roofCocycle T f k x) = roofSuspensionMk T f ((T ^ k) x) t :=
  roofSuspensionMk_eq_iff.mpr ⟨k, rfl, by ring⟩

/-- Roof identification `[x, t + f x] = [T x, t]` in `Dynamics.RoofSuspensionSpace`. -/
@[simp, grind =] theorem roofSuspensionMk_add_roof (T : X ≃ₜ X) (f : X → ℝ) (x : X) (t : ℝ) :
    roofSuspensionMk T f x (t + f x) = roofSuspensionMk T f (T x) t := by
  simpa using roofSuspensionMk_add_roofCocycle T f x t 1

/-- Unique representative of `[x, t]` in `Dynamics.specialPhaseSpace f` when `f ≥ ε > 0`. -/
theorem existsUnique_rep_specialPhaseSpace (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) (z : RoofSuspensionSpace T f) :
    ∃! p : X × ℝ, p ∈ specialPhaseSpace f ∧ roofSuspensionMk T f p.1 p.2 = z := by
  have hf_pos : ∀ y, 0 < f y := fun y ↦ hε.trans_le (hf_lo y)
  induction z using Quotient.inductionOn with | h q =>
  rcases q with ⟨x, t⟩; obtain ⟨k, hk_le, hk_lt⟩ := exists_roofCocycle_bracket T hε hf_lo x t
  refine ⟨((T ^ k) x, t - roofCocycle T f k x), ⟨⟨sub_nonneg.mpr hk_le, by
    rw [roofCocycle_add_one] at hk_lt; linarith⟩,
    roofSuspensionMk_sub_roofCocycle T f x t k⟩, ?_⟩
  rintro ⟨y, s⟩ ⟨⟨hs0, hsy⟩, hy⟩
  obtain ⟨m, hm1, hm2⟩ := roofSuspensionMk_eq_iff.mp
    (hy.trans (roofSuspensionMk_sub_roofCocycle T f x t k).symm)
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hm_lt | rfl | hm_gt
    · have hm := (strictMono_roofCocycle_of_pos T hf_pos ((T ^ m) y)).monotone (by omega : 1 ≤ -m)
      rw [roofCocycle_one, roofCocycle_neg_apply, ← hm1] at hm
      rw [roofCocycle_add_one] at hk_lt; linarith
    · rfl
    · have hm := (strictMono_roofCocycle_of_pos T hf_pos y).monotone (by omega : 1 ≤ m)
      rw [roofCocycle_one] at hm; linarith [sub_nonneg.mpr hk_le]
  subst hm0; simp only [zpow_zero, Homeomorph.one_apply, roofCocycle_zero, sub_zero] at hm1 hm2
  exact Prod.ext hm1.symm hm2.symm

/-- Openness of the quotient projection `X × ℝ → RoofSuspensionSpace T f` for continuous `f`. -/
theorem isOpenMap_quotientMk_roofSuspension (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f) :
    IsOpenMap (Quotient.mk (roofSuspensionSetoid T f)) := by
  intro W hW; rw [isOpen_coinduced]
  let act (k : ℤ) : X × ℝ ≃ₜ X × ℝ :=
    { toFun := fun p ↦ ((T ^ k) p.1, p.2 - roofCocycle T f k p.1)
      invFun := fun q ↦ ((T ^ (-k)) q.1, q.2 + roofCocycle T f k ((T ^ (-k)) q.1))
      left_inv := fun p ↦ by
        dsimp only; have hx : (T ^ (-k)) ((T ^ k) p.1) = p.1 := by
          rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
        exact Prod.ext hx (by rw [hx]; ring)
      right_inv := fun q ↦ by
        dsimp only; have hx : (T ^ k) ((T ^ (-k)) q.1) = q.1 := by
          rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
        exact Prod.ext hx (by ring)
      continuous_toFun := ((T ^ k).continuous.comp continuous_fst).prodMk
        (continuous_snd.sub ((continuous_roofCocycle T hf k).comp continuous_fst))
      continuous_invFun := ((T ^ (-k)).continuous.comp continuous_fst).prodMk (continuous_snd.add
        (((continuous_roofCocycle T hf k).comp (T ^ (-k)).continuous).comp continuous_fst)) }
  have hpre : Quotient.mk (roofSuspensionSetoid T f) ⁻¹'
      (Quotient.mk (roofSuspensionSetoid T f) '' W) = ⋃ k : ℤ, act k '' W := by
    ext ⟨x₂, t₂⟩; simp only [mem_preimage, mem_image, mem_iUnion, Prod.exists]
    refine ⟨fun ⟨x₁, t₁, hm, heq⟩ ↦ ?_, fun ⟨k, x₁, t₁, hm, h⟩ ↦ ?_⟩
    · obtain ⟨k, rfl, rfl⟩ := roofSuspensionMk_eq_iff.mp heq; exact ⟨k, x₁, t₁, hm, rfl⟩
    · injection h with hx ht; exact ⟨x₁, t₁, hm, roofSuspensionMk_eq_iff.mpr ⟨k, hx.symm, ht.symm⟩⟩
  change IsOpen (Quotient.mk (roofSuspensionSetoid T f) ⁻¹'
    (Quotient.mk (roofSuspensionSetoid T f) '' W))
  rw [hpre]; exact isOpen_iUnion fun k ↦ (act k).isOpenMap W hW

end RoofSuspensionSpace

/-! ### 3. Straightening Homeomorphism and Topological Properties -/

section Straightening

variable {X : Type*} [TopologicalSpace X]

/-- On compact `X`, any continuous strictly positive `f : X → ℝ` has `∃ ε > 0, ∀ x, ε ≤ f x`. -/
theorem exists_pos_le_of_continuous_pos [CompactSpace X] {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) : ∃ ε > 0, ∀ x, ε ≤ f x := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, one_pos, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    exact ⟨f x₀, hf_pos x₀, fun x ↦ hx₀ (mem_univ x)⟩

private noncomputable def roofTimeLift (T : X ≃ₜ X) (f : X → ℝ) (x : X) (u : ℝ) : ℝ :=
  roofCocycle T f ⌊u⌋ x + Int.fract u * f ((T ^ ⌊u⌋) x)

private lemma roofTimeLift_affine_Icc (T : X ≃ₜ X) (f : X → ℝ) (x : X) (m : ℤ) {u : ℝ}
    (hu : u ∈ Icc (m : ℝ) ((m : ℝ) + 1)) :
    roofTimeLift T f x u = roofCocycle T f m x + (u - (m : ℝ)) * f ((T ^ m) x) := by
  dsimp only [roofTimeLift]; rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
      Int.fract_intCast, zero_mul, add_zero, roofCocycle_add_one]; push_cast; ring
  · rw [Int.floor_eq_iff.mpr ⟨hu.1, hlt⟩, Int.fract, Int.floor_eq_iff.mpr ⟨hu.1, hlt⟩]

private lemma roofTimeLift_add_int (T : X ≃ₜ X) (f : X → ℝ) (x : X) (u : ℝ) (k : ℤ) :
    roofTimeLift T f x (u + (k : ℝ)) = roofCocycle T f k x + roofTimeLift T f ((T ^ k) x) u := by
  dsimp only [roofTimeLift]; rw [Int.floor_add_intCast, Int.fract_add_intCast, add_comm ⌊u⌋ k,
    roofCocycle_add, ← Homeomorph.mul_apply, ← zpow_add, add_comm k ⌊u⌋, zpow_add,
    Homeomorph.mul_apply]; ring

private lemma continuous_roofTimeLift (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun p : X × ℝ ↦ roofTimeLift T f p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, u₀⟩; let m : ℤ := ⌊u₀⌋ - 1
  have hg : Continuous (fun p : X × ℝ ↦ if p.2 ≤ (m : ℝ) + 1 then
      roofCocycle T f m p.1 + (p.2 - (m : ℝ)) * f ((T ^ m) p.1)
    else roofCocycle T f (m + 1) p.1 + (p.2 - ((m : ℝ) + 1)) * f ((T ^ (m + 1)) p.1)) :=
    Continuous.if_le
      ((continuous_roofCocycle T hf m).comp continuous_fst |>.add ((continuous_snd.sub
        continuous_const).mul (hf.comp ((T ^ m).continuous.comp continuous_fst))))
      ((continuous_roofCocycle T hf (m + 1)).comp continuous_fst |>.add ((continuous_snd.sub
        continuous_const).mul (hf.comp ((T ^ (m + 1)).continuous.comp continuous_fst))))
      continuous_snd continuous_const fun p hp ↦ by rw [hp, roofCocycle_add_one]; ring
  refine ContinuousAt.congr hg.continuousAt ?_
  filter_upwards [(isOpen_univ.prod (isOpen_Ioo (a := (m : ℝ)) (b := (m : ℝ) + 2))).mem_nhds
    ⟨trivial, by dsimp [m]; push_cast; linarith [Int.floor_le u₀],
      by dsimp [m]; push_cast; linarith [Int.lt_floor_add_one u₀]⟩] with ⟨x, u⟩ ⟨_, hu_lo, hu_hi⟩
  by_cases hu1 : u ≤ (m : ℝ) + 1
  · simp only [hu1, ↓reduceIte]; exact (roofTimeLift_affine_Icc T f x m ⟨hu_lo.le, hu1⟩).symm
  · push Not at hu1
    have haff := (roofTimeLift_affine_Icc T f x (m + 1)
      (by push_cast; exact ⟨hu1.le, by linarith⟩)).symm
    push_cast at haff; simp only [show ¬ (u ≤ (m : ℝ) + 1) by linarith, ↓reduceIte]; exact haff

private lemma strictMono_roofTimeLift (T : X ≃ₜ X) {f : X → ℝ} (hf_pos : ∀ y, 0 < f y)
    (x : X) : StrictMono (roofTimeLift T f x) := by
  have hmono := strictMono_roofCocycle_of_pos T hf_pos x
  intro u₁ u₂ hlt; dsimp only [roofTimeLift]; by_cases hfl : ⌊u₁⌋ = ⌊u₂⌋
  · rw [← hfl]; have hfr : Int.fract u₁ < Int.fract u₂ := by
      dsimp only [Int.fract]; rw [hfl]; linarith
    linarith [mul_lt_mul_of_pos_right hfr (hf_pos ((T ^ ⌊u₁⌋) x))]
  · have h1 : roofCocycle T f ⌊u₁⌋ x + Int.fract u₁ * f ((T ^ ⌊u₁⌋) x) <
        roofCocycle T f (⌊u₁⌋ + 1) x := by
      rw [roofCocycle_add_one]; nlinarith [Int.fract_lt_one u₁, hf_pos ((T ^ ⌊u₁⌋) x)]
    have h2 := hmono.monotone (show ⌊u₁⌋ + 1 ≤ ⌊u₂⌋ by have := Int.floor_mono hlt.le; omega)
    linarith [mul_nonneg (Int.fract_nonneg u₂) (hf_pos ((T ^ ⌊u₂⌋) x)).le]

private lemma surjective_roofTimeLift (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) (x : X) : Surjective (roofTimeLift T f x) := by
  intro t; obtain ⟨N, hN⟩ := exists_nat_gt (|t| / ε)
  have hbound : |t| < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have h_hi : t ≤ roofTimeLift T f x (N : ℝ) := by
    dsimp only [roofTimeLift]; rw [Int.floor_natCast, Int.fract_natCast, zero_mul, add_zero]
    exact (le_abs_self t).trans
      (hbound.le.trans (zsmul_le_roofCocycle_of_nonneg T hf_lo (Nat.cast_nonneg N) x))
  have h_lo : roofTimeLift T f x (-(N : ℝ)) ≤ t := by
    let z : ℤ := -(N : ℤ); rw [show -(N : ℝ) = (z : ℝ) by dsimp [z]; push_cast; ring]
    dsimp only [roofTimeLift]; rw [Int.floor_intCast, Int.fract_intCast, zero_mul, add_zero]
    have hle := roofCocycle_le_zsmul_of_nonpos T hf_lo (k := z) (by dsimp [z]; omega) x
    dsimp [z] at hle; push_cast at hle; linarith [neg_abs_le t]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith [Nat.cast_nonneg (α := ℝ) N])
    ((continuous_roofTimeLift T hf).comp (continuous_const.prodMk continuous_id)).continuousOn
    ⟨h_lo, h_hi⟩
  exact ⟨u, hu⟩

private noncomputable def roofTimeIso (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) (x : X) : ℝ ≃o ℝ :=
  (strictMono_roofTimeLift T hf_pos x).orderIsoOfSurjective _
    (surjective_roofTimeLift T hf hf_lo.choose_spec.1 hf_lo.choose_spec.2 x)

private noncomputable def roofUnitTime (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) (x : X) (t : ℝ) : ℝ :=
  (roofTimeIso T hf hf_pos hf_lo x).symm t

private lemma roofUnitTime_eq_on_slab (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) (k : ℤ) {x : X} {t : ℝ}
    (ht_lo : roofCocycle T f k x ≤ t) (ht_hi : t ≤ roofCocycle T f (k + 1) x) :
    roofUnitTime T hf hf_pos hf_lo x t = (k : ℝ) + (t - roofCocycle T f k x) / f ((T ^ k) x) := by
  have hpos := hf_pos ((T ^ k) x)
  have h1 : 0 ≤ (t - roofCocycle T f k x) / f ((T ^ k) x) :=
    div_nonneg (sub_nonneg.mpr ht_lo) hpos.le
  have h2 : (t - roofCocycle T f k x) / f ((T ^ k) x) ≤ 1 := by
    rw [div_le_one hpos]; rw [roofCocycle_add_one] at ht_hi; linarith
  apply (strictMono_roofTimeLift T hf_pos x).injective; dsimp only [roofUnitTime]
  rw [show roofTimeLift T f x ((roofTimeIso T hf hf_pos hf_lo x).symm t) = t from
    (roofTimeIso T hf hf_pos hf_lo x).apply_symm_apply t,
    roofTimeLift_affine_Icc T f x k ⟨by linarith, by linarith⟩, add_sub_cancel_left,
    div_mul_cancel₀ _ hpos.ne']; ring

private lemma continuous_roofUnitTime (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) :
    Continuous (fun p : X × ℝ ↦ roofUnitTime T hf hf_pos hf_lo p.1 p.2) := by
  rcases hf_lo with ⟨ε, hε, hflo⟩; rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((|t₀| + 2) / ε + 1)
  have hN_mul : |t₀| + 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans (lt_add_one _) hN)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let slab (k : ℤ) := {p : X × ℝ | roofCocycle T f k p.1 ≤ p.2 ∧ p.2 ≤ roofCocycle T f (k + 1) p.1}
  have hslab_cl (k : ℤ) : IsClosed (slab k) :=
    (isClosed_le ((continuous_roofCocycle T hf k).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_roofCocycle T hf (k + 1)).comp continuous_fst))
  have hslab_c (k : ℤ) :
      ContinuousOn (fun p : X × ℝ ↦ roofUnitTime T hf hf_pos ⟨ε, hε, hflo⟩ p.1 p.2) (slab k) :=
    ((continuous_const.add ((continuous_snd.sub ((continuous_roofCocycle T hf k).comp
      continuous_fst)).div (hf.comp ((T ^ k).continuous.comp continuous_fst))
      fun p ↦ (hf_pos ((T ^ k) p.1)).ne')).continuousOn).congr fun p hp ↦
        roofUnitTime_eq_on_slab T hf hf_pos ⟨ε, hε, hflo⟩ k hp.1 hp.2
  have hcov_fin (A : Finset ℤ) : IsClosed (⋃ k ∈ A, slab k) ∧
      ContinuousOn (fun p : X × ℝ ↦ roofUnitTime T hf hf_pos ⟨ε, hε, hflo⟩ p.1 p.2)
        (⋃ k ∈ A, slab k) := by
    classical
    induction A using Finset.induction with
    | empty => simp [continuousOn_empty]
    | insert a A _ ih => rw [Finset.set_biUnion_insert]; exact ⟨(hslab_cl a).union ih.1,
        (hslab_c a).union_of_isClosed ih.2 (hslab_cl a) ih.1⟩
  have hU_sub : Set.univ ×ˢ Ioo (t₀ - 1) (t₀ + 1) ⊆ ⋃ k ∈ S, slab k := by
    rintro ⟨x, t⟩ ⟨_, ht_lo, ht_hi⟩
    obtain ⟨k, hk_le, hk_lt⟩ := exists_roofCocycle_bracket T hε hflo x t
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_le, hk_lt.le⟩
    · by_contra hlt; push Not at hlt
      have hup := roofCocycle_le_zsmul_of_nonpos T hflo (by omega : k + 1 ≤ 0) x
      have hmul := mul_le_mul_of_nonneg_right (show ((k + 1 : ℤ) : ℝ) ≤ -(N : ℤ) by
        exact_mod_cast (by omega : k + 1 ≤ -N)) hε.le
      push_cast at hup hmul; linarith [neg_abs_le t₀]
    · by_contra hgt; push Not at hgt
      have hlo := zsmul_le_roofCocycle_of_nonneg T hflo (by omega : 0 ≤ k) x
      have hmul := mul_le_mul_of_nonneg_right (show ((N : ℤ) : ℝ) ≤ k by
        exact_mod_cast (by omega : (N : ℤ) ≤ k)) hε.le
      push_cast at hmul; linarith [le_abs_self t₀]
  exact ((hcov_fin S).2.mono hU_sub).continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith, by linarith⟩)

private lemma roofUnitTime_add_roofCocycle (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) (x : X) (t : ℝ) (k : ℤ) :
    roofUnitTime T hf hf_pos hf_lo x t =
      roofUnitTime T hf hf_pos hf_lo ((T ^ k) x) (t - roofCocycle T f k x) + (k : ℝ) := by
  have h1 (y : X) (r : ℝ) :
      roofTimeLift T f y ((roofTimeIso T hf hf_pos hf_lo y).symm r) = r :=
    (roofTimeIso T hf hf_pos hf_lo y).apply_symm_apply r
  apply (strictMono_roofTimeLift T hf_pos x).injective
  dsimp only [roofUnitTime]; rw [h1, roofTimeLift_add_int, h1]; ring

private lemma continuous_suspensionMk (T : X ≃ₜ X) :
    Continuous (fun p : X × ℝ ↦ T.suspensionMk p.1 p.2) := by
  rw [show (fun p : X × ℝ ↦ T.suspensionMk p.1 p.2) = Quotient.mk T.suspensionSetoid from
    funext fun p ↦ T.suspensionMk_def p.1 p.2]; exact continuous_quotient_mk'

/-- Straightening homeomorphism `Dynamics.RoofSuspensionSpace T f ≃ₜ T.SuspensionSpace`. -/
noncomputable def roofSuspensionHomeomorphUnit (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) :
    RoofSuspensionSpace T f ≃ₜ T.SuspensionSpace where
  toFun := Quotient.lift
    (fun p ↦ T.suspensionMk p.1 (roofUnitTime T hf hf_pos hf_lo p.1 p.2)) (by
      rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨k, rfl, rfl⟩; dsimp only
      rw [roofUnitTime_add_roofCocycle T hf hf_pos hf_lo x₁ t₁ k, T.suspensionMk_add_int])
  invFun := Quotient.lift (fun q ↦ roofSuspensionMk T f q.1 (roofTimeLift T f q.1 q.2)) (by
    intro q₁ q₂ hq; obtain ⟨k, hk1, hk2⟩ := T.suspensionSetoid_rel_iff.mp hq
    rw [hk1, hk2, roofTimeLift_add_int, add_comm (roofCocycle T f k ((T ^ (-k)) q₁.1)),
      roofSuspensionMk_add_roofCocycle, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Homeomorph.one_apply])
  left_inv z := by
    induction z using Quotient.inductionOn with | h p =>
    change Quotient.lift _ _ (T.suspensionMk p.1 (roofUnitTime T hf hf_pos hf_lo p.1 p.2)) =
      roofSuspensionMk T f p.1 p.2
    rw [T.suspensionMk_def, Quotient.lift_mk]
    exact congrArg (roofSuspensionMk T f p.1)
      ((roofTimeIso T hf hf_pos hf_lo p.1).apply_symm_apply p.2)
  right_inv w := by
    induction w using Quotient.inductionOn with | h q =>
    rw [Quotient.lift_mk, roofSuspensionMk_def, Quotient.lift_mk, ← T.suspensionMk_def q.1 q.2]
    exact congrArg (T.suspensionMk q.1) ((roofTimeIso T hf hf_pos hf_lo q.1).symm_apply_apply q.2)
  continuous_toFun := ((continuous_suspensionMk T).comp (continuous_fst.prodMk
    (continuous_roofUnitTime T hf hf_pos hf_lo))).quotient_lift _
  continuous_invFun := ((continuous_roofSuspensionMk T f).comp (continuous_fst.prodMk
    (continuous_roofTimeLift T hf))).quotient_lift _

/-- Inverse evaluation of `Dynamics.roofSuspensionHomeomorphUnit` on `T.SuspensionSpace`. -/
@[simp, grind =]
theorem roofSuspensionHomeomorphUnit_symm_apply_mk (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) (x : X) (u : ℝ) :
    (roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo).symm (T.suspensionMk x u) =
      roofSuspensionMk T f x (roofCocycle T f ⌊u⌋ x + Int.fract u * f ((T ^ ⌊u⌋) x)) := by
  change Quotient.lift _ _ (T.suspensionMk x u) = _
  rw [T.suspensionMk_def, Quotient.lift_mk]; rfl

private lemma roofSuspensionHomeomorphUnit_apply_mk_unit (T : X ≃ₜ X) (f : X → ℝ)
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) (x : X)
    (t : ℝ) :
    roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo (roofSuspensionMk T f x t) =
      T.suspensionMk x (roofUnitTime T hf hf_pos hf_lo x t) := by rfl

/-- Forward evaluation of `Dynamics.roofSuspensionHomeomorphUnit` on `[x, s]` (`0 ≤ s ≤ f x`). -/
theorem roofSuspensionHomeomorphUnit_apply_mk_of_mem_Icc (T : X ≃ₜ X) (f : X → ℝ)
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x)
    (x : X) {s : ℝ} (hs0 : 0 ≤ s) (hsf : s ≤ f x) :
    roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo (roofSuspensionMk T f x s) =
      T.suspensionMk x (s / f x) := by
  rw [roofSuspensionHomeomorphUnit_apply_mk_unit,
    roofUnitTime_eq_on_slab T hf hf_pos hf_lo 0 (by simpa) (by simpa)]; simp

/-- Forward evaluation of `Dynamics.roofSuspensionHomeomorphUnit` at height `0`. -/
@[simp, grind =]
theorem roofSuspensionHomeomorphUnit_apply_mk_zero (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) (x : X) :
    roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo (roofSuspensionMk T f x 0) =
      T.suspensionMk x 0 := by
  simpa using roofSuspensionHomeomorphUnit_apply_mk_of_mem_Icc T f hf hf_pos hf_lo x
    le_rfl (hf_pos x).le

/-- Compactness of `Dynamics.RoofSuspensionSpace T f` when `X` is compact and `f > 0`. -/
theorem compactSpace_roofSuspensionSpace [CompactSpace X] (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) : CompactSpace (RoofSuspensionSpace T f) :=
  (roofSuspensionHomeomorphUnit T f hf hf_pos
    (exists_pos_le_of_continuous_pos hf hf_pos)).symm.compactSpace

/-- Hausdorffness of `Dynamics.RoofSuspensionSpace T f` when `X` is Hausdorff and `f ≥ ε > 0`. -/
theorem t2Space_roofSuspensionSpace [T2Space X] (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) :
    T2Space (RoofSuspensionSpace T f) :=
  (roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo).isEmbedding.t2Space

/-- Second countability of `Dynamics.RoofSuspensionSpace T f` when `X` is second countable. -/
theorem secondCountableTopology_roofSuspensionSpace [SecondCountableTopology X]
    (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f) :
    SecondCountableTopology (RoofSuspensionSpace T f) :=
  TopologicalSpace.Quotient.secondCountableTopology (isOpenMap_quotientMk_roofSuspension T hf)

/-- Metrizability of `Dynamics.RoofSuspensionSpace T f` when `X` is compact, Hausdorff, and
second countable (in particular, compact metrizable) and `f > 0`. -/
theorem metrizableSpace_roofSuspensionSpace [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) : TopologicalSpace.MetrizableSpace (RoofSuspensionSpace T f) := by
  have _ := compactSpace_roofSuspensionSpace T hf hf_pos
  have _ := t2Space_roofSuspensionSpace T hf hf_pos (exists_pos_le_of_continuous_pos hf hf_pos)
  have _ := secondCountableTopology_roofSuspensionSpace T hf
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (RoofSuspensionSpace T f)

end Straightening

/-! ### 4. Unit-Speed Flow and Minimality Transfer -/

section FlowAndMinimality

variable {X : Type*} [TopologicalSpace X]

/-- Continuous unit-speed suspension flow `Φ_s([x, t]) = [x, t + s]` on
`Dynamics.RoofSuspensionSpace T f`. -/
@[expose]
def roofSuspensionFlow (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f) :
    _root_.Flow ℝ (RoofSuspensionSpace T f) where
  toFun s := Quotient.lift (fun p ↦ roofSuspensionMk T f p.1 (p.2 + s)) (by
    intro p₁ p₂ ⟨k, hk1, hk2⟩; exact roofSuspensionMk_eq_iff.mpr ⟨k, hk1, by linarith⟩)
  cont' := by
    have hq : IsOpenQuotientMap (Quotient.mk (roofSuspensionSetoid T f)) :=
      ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotientMk_roofSuspension T hf⟩
    exact (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp <|
      continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))
  map_add' s₁ s₂ z := by
    induction z using Quotient.inductionOn with | h p =>
    change roofSuspensionMk T f p.1 (p.2 + (s₁ + s₂)) = roofSuspensionMk T f p.1 (p.2 + s₂ + s₁)
    congr 1; ring
  map_zero' z := by
    induction z using Quotient.inductionOn with | h p =>
    change roofSuspensionMk T f p.1 (p.2 + 0) = roofSuspensionMk T f p.1 p.2; rw [add_zero]

/-- Definitional unfolding of `Dynamics.roofSuspensionFlow`. -/
theorem roofSuspensionFlow_def (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f) (s : ℝ) :
    roofSuspensionFlow T f hf s =
      Quotient.lift (fun p ↦ roofSuspensionMk T f p.1 (p.2 + s)) (fun _ _ h ↦ by
        obtain ⟨k, hk1, hk2⟩ := h; exact roofSuspensionMk_eq_iff.mpr ⟨k, hk1, by linarith⟩) := rfl

/-- Evaluation of `Dynamics.roofSuspensionFlow` on quotient representatives. -/
@[simp, grind =]
theorem roofSuspensionFlow_mk (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f) (s : ℝ) (x : X)
    (t : ℝ) :
    roofSuspensionFlow T f hf s (roofSuspensionMk T f x t) = roofSuspensionMk T f x (t + s) := rfl

/-- `Dynamics.roofSuspensionHomeomorphUnit` is an orientation-preserving flow equivalence from
`Dynamics.roofSuspensionFlow T f hf` to `T.suspensionFlow`. -/
theorem isFlowEquivalence_roofSuspensionHomeomorphUnit (T : X ≃ₜ X) (f : X → ℝ)
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x) :
    _root_.Flow.IsFlowEquivalence (roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo)
      (roofSuspensionFlow T f hf) T.suspensionFlow := by
  let ρ : ℝ → RoofSuspensionSpace T f → ℝ := fun s ↦ Quotient.lift (fun p : X × ℝ ↦
    roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + s) - roofUnitTime T hf hf_pos hf_lo p.1 p.2)
    (by
      rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨k, rfl, rfl⟩; dsimp only
      rw [roofUnitTime_add_roofCocycle T hf hf_pos hf_lo x₁ (t₁ + s) k,
        roofUnitTime_add_roofCocycle T hf hf_pos hf_lo x₁ t₁ k,
        show t₁ - roofCocycle T f k x₁ + s = t₁ + s - roofCocycle T f k x₁ by ring]; ring)
  refine ⟨ρ, fun z ↦ ?_, fun z ↦ ?_, fun s z ↦ ?_⟩
  · induction z using Quotient.inductionOn with | h p =>
    intro s₁ s₂ hlt
    have hlt' : roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + s₁) <
        roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + s₂) :=
      (roofTimeIso T hf hf_pos hf_lo p.1).symm.strictMono (by linarith)
    change roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + s₁) - roofUnitTime T hf hf_pos hf_lo p.1 p.2 <
      roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + s₂) - roofUnitTime T hf hf_pos hf_lo p.1 p.2
    linarith [hlt']
  · induction z using Quotient.inductionOn with | h p =>
    intro y; refine ⟨roofTimeLift T f p.1 (y + roofUnitTime T hf hf_pos hf_lo p.1 p.2) - p.2, ?_⟩
    change roofUnitTime T hf hf_pos hf_lo p.1 (p.2 + (_ - p.2)) -
      roofUnitTime T hf hf_pos hf_lo p.1 p.2 = y
    rw [add_sub_cancel, show roofUnitTime T hf hf_pos hf_lo p.1
      (roofTimeLift T f p.1 (y + roofUnitTime T hf hf_pos hf_lo p.1 p.2)) =
      y + roofUnitTime T hf hf_pos hf_lo p.1 p.2 from
      (roofTimeIso T hf hf_pos hf_lo p.1).symm_apply_apply _]; ring
  · induction z using Quotient.inductionOn with | h p =>
    rw [← roofSuspensionMk_def, roofSuspensionFlow_mk, roofSuspensionHomeomorphUnit_apply_mk_unit,
      roofSuspensionHomeomorphUnit_apply_mk_unit, T.suspensionFlow_suspensionMk]
    congr 1; dsimp [ρ]; rw [roofSuspensionMk_def, Quotient.lift_mk]; ring

/-- Forward minimality transfer to `T.suspensionFlow`. -/
theorem isMinimalSet_univ_suspensionFlow (T : X ≃ₜ X)
    (hmin : IsMinimalSubset T (Set.univ : Set X)) :
    T.suspensionFlow.IsMinimalSet (Set.univ : Set T.SuspensionSpace) := by
  have _ : Nonempty X := nonempty_iff_univ_nonempty.mpr hmin.nonempty
  have horb_dense := (isMinimalSubset_univ_iff T.continuous).mp hmin
  rw [_root_.Flow.isMinimalSet_iff_forall_closure_orbit_eq]
  refine ⟨isClosed_univ, ⟨T.suspensionMk (Classical.arbitrary X) 0, trivial⟩, fun z _ ↦ ?_⟩
  refine Subset.antisymm (subset_univ _) fun w _ ↦ ?_
  induction z using Quotient.inductionOn with | h p =>
  induction w using Quotient.inductionOn with | h q =>
  rcases p with ⟨x, t⟩; rcases q with ⟨y, s⟩
  rw [← T.suspensionMk_def x t, ← T.suspensionMk_def y s]
  have hdense : y ∈ closure (Set.range fun n : ℕ ↦ T^[n] x) := by
    rw [(horb_dense.2 x).closure_eq]; exact trivial
  have hcont : Continuous (fun u : X ↦ T.suspensionMk u s) :=
    (continuous_suspensionMk T).comp (continuous_id.prodMk continuous_const)
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨y, hdense, rfl⟩)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; refine ⟨s - t + (n : ℝ), ?_⟩
  change T.suspensionFlow (s - t + (n : ℝ)) (T.suspensionMk x t) = T.suspensionMk (T^[n] x) s
  rw [T.suspensionFlow_suspensionMk,
    show t + (s - t + (n : ℝ)) = s + ((n : ℤ) : ℝ) by push_cast; ring,
    T.suspensionMk_add_int, homeomorph_zpow_natCast]

/-- On a compact Hausdorff space `X`, `Set.univ` is minimal for `T.suspensionFlow` iff
`Dynamics.IsMinimalSubset T Set.univ`. -/
theorem isMinimalSet_univ_suspensionFlow_iff [CompactSpace X] [T2Space X] (T : X ≃ₜ X) :
    T.suspensionFlow.IsMinimalSet (Set.univ : Set T.SuspensionSpace) ↔
      IsMinimalSubset T (Set.univ : Set X) := by
  refine ⟨fun hmin ↦ ?_, isMinimalSet_univ_suspensionFlow T⟩
  rw [isMinimalSubset_iff]
  refine ⟨?_, isClosed_univ, mapsTo_univ _ _, fun M _ hMne hMcl hMmap ↦ ?_⟩
  · obtain ⟨z, _⟩ := hmin.nonempty
    induction z using Quotient.inductionOn with | h p => exact ⟨p.1, trivial⟩
  · have h_step : ∀ n : ℕ, T^[n + 1] '' M ⊆ T^[n] '' M := fun n ↦ by
      induction n with
      | zero => simpa using hMmap.image_subset
      | succ n ih =>
        rw [Function.iterate_succ' (⇑T) (n + 1), Set.image_comp]
        exact (image_mono ih).trans (by rw [← Set.image_comp, ← Function.iterate_succ' (⇑T) n])
    have h_cpt (n : ℕ) : IsCompact (T^[n] '' M) := hMcl.isCompact.image (T.continuous.iterate n)
    let N : Set X := ⋂ n : ℕ, T^[n] '' M
    have hN_ne : N.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ T^[n] '' M) h_step (fun n ↦ hMne.image _) (h_cpt 0) fun n ↦ (h_cpt n).isClosed
    have hT_img_N : T '' N = N := by
      rw [Set.image_iInter T.bijective]
      refine Subset.antisymm (subset_iInter ?_) (subset_iInter fun n ↦ ?_)
      · rintro (_ | n)
        · have h0 : ⋂ i, T '' (T^[i] '' M) ⊆ T '' (T^[0] '' M) := iInter_subset _ 0
          rw [← Set.image_comp, ← Function.iterate_succ' (⇑T) 0] at h0; exact h0.trans (h_step 0)
        · simpa [image_image, ← Function.iterate_succ_apply'] using
            iInter_subset (fun m ↦ T '' (T^[m] '' M)) n
      · simpa [image_image, ← Function.iterate_succ_apply'] using
          iInter_subset (fun m ↦ T^[m] '' M) (n + 1)
    have hN_zpow (k : ℤ) : ∀ {x : X}, x ∈ N → (T ^ k) x ∈ N := by
      induction k using Int.induction_on with
      | zero => intro x hx; rw [zpow_zero, Homeomorph.one_apply]; exact hx
      | succ n ih =>
        intro x hx; rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ← hT_img_N]
        exact mem_image_of_mem T (ih hx)
      | pred n ih =>
        intro x hx; rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
        obtain ⟨y, hy, hy_eq⟩ := show (T ^ (-(n : ℤ))) x ∈ T '' N from hT_img_N.symm ▸ ih hx
        exact (show T⁻¹ ((T ^ (-(n : ℤ))) x) = y from T.symm_apply_eq.mpr hy_eq.symm) ▸ hy
    let K : Set T.SuspensionSpace :=
      (fun p : X × ℝ ↦ T.suspensionMk p.1 p.2) '' (N ×ˢ Icc (0 : ℝ) 1)
    have hK_cl : IsClosed K := (((isClosed_iInter fun n ↦ (h_cpt n).isClosed).isCompact.prod
      isCompact_Icc).image (continuous_suspensionMk T)).isClosed
    have hK_ne : K.Nonempty := let ⟨x₀, hx₀⟩ := hN_ne; ⟨T.suspensionMk x₀ 0,
      ⟨(x₀, 0), ⟨hx₀, left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
    have hK_inv : IsInvariant T.suspensionFlow K := by
      rintro s _ ⟨⟨x, u⟩, ⟨hxN, _⟩, rfl⟩; dsimp only
      rw [T.suspensionFlow_suspensionMk,
        show u + s = Int.fract (u + s) + (⌊u + s⌋ : ℝ) by rw [Int.fract]; ring,
        T.suspensionMk_add_int]
      exact ⟨((T ^ ⌊u + s⌋) x, Int.fract (u + s)),
        ⟨hN_zpow ⌊u + s⌋ hxN, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
    obtain ⟨⟨y, r⟩, ⟨hyN, hr0, hr1⟩, heq⟩ := show T.suspensionMk x (1 / 2) ∈ K from
      (hmin.eq_of_subset (subset_univ _) hK_cl hK_ne hK_inv).symm ▸ trivial
    obtain ⟨k, hk1, hk2⟩ := T.suspensionMk_eq_iff.mp heq
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      omega
    subst hk0; simp only [neg_zero, zpow_zero, Homeomorph.one_apply] at hk1
    simpa using iInter_subset (fun n ↦ T^[n] '' M) 0 (hk1 ▸ hyN)

/-- Minimality transfer for positive-roof suspension flows. -/
theorem isMinimalSet_univ_roofSuspensionFlow (T : X ≃ₜ X) {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_lo : ∃ ε > 0, ∀ x, ε ≤ f x)
    (hmin : IsMinimalSubset T (Set.univ : Set X)) :
    (roofSuspensionFlow T f hf).IsMinimalSet (Set.univ : Set (RoofSuspensionSpace T f)) := by
  have heq := isFlowEquivalence_roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo
  rw [← heq.isMinimalSet_image_iff Set.univ, Set.image_univ,
    (roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo).surjective.range_eq]
  exact isMinimalSet_univ_suspensionFlow T hmin

/-- On a compact Hausdorff space `X` with continuous strictly positive roof `f`, `Set.univ` is
minimal for `Dynamics.roofSuspensionFlow T f hf` iff `Dynamics.IsMinimalSubset T Set.univ`. -/
theorem isMinimalSet_univ_roofSuspensionFlow_iff [CompactSpace X] [T2Space X] (T : X ≃ₜ X)
    {f : X → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    (roofSuspensionFlow T f hf).IsMinimalSet (Set.univ : Set (RoofSuspensionSpace T f)) ↔
      IsMinimalSubset T (Set.univ : Set X) := by
  have hf_lo := exists_pos_le_of_continuous_pos hf hf_pos
  have heq := isFlowEquivalence_roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo
  have himg := heq.isMinimalSet_image_iff (Set.univ : Set (RoofSuspensionSpace T f))
  rw [Set.image_univ, (roofSuspensionHomeomorphUnit T f hf hf_pos hf_lo).surjective.range_eq]
    at himg
  rw [← himg]; exact isMinimalSet_univ_suspensionFlow_iff T

end FlowAndMinimality

end Dynamics

/-! ### 5. Flow Unique Ergodicity and Strict Ergodicity -/

namespace Flow

section FlowErgodicity

variable {τ α : Type*} [TopologicalSpace τ] [TopologicalSpace α]

section AddZero

variable [AddZero τ] [MeasurableSpace α]

/-- A continuous flow `ϕ : Flow τ α` is uniquely ergodic if there exists a unique Borel
probability measure on `α` invariant under every time-`t` map `ϕ t`. -/
@[expose] def IsUniquelyErgodic (ϕ : Flow τ α) : Prop :=
  ∃! μ : Measure α, (∀ t : τ, MeasurePreserving (ϕ t) μ μ) ∧ IsProbabilityMeasure μ

/-- Definitional equality unfolding `Flow.IsUniquelyErgodic`. -/
lemma isUniquelyErgodic_def (ϕ : Flow τ α) : ϕ.IsUniquelyErgodic =
    (∃! μ : Measure α, (∀ t : τ, MeasurePreserving (ϕ t) μ μ) ∧ IsProbabilityMeasure μ) := rfl

/-- Logical characterization of `Flow.IsUniquelyErgodic`. -/
@[simp, grind =] lemma isUniquelyErgodic_iff {ϕ : Flow τ α} : ϕ.IsUniquelyErgodic ↔
    ∃! μ : Measure α, (∀ t : τ, MeasurePreserving (ϕ t) μ μ) ∧ IsProbabilityMeasure μ := Iff.rfl

/-- The unique invariant probability measure associated to a uniquely ergodic flow. -/
noncomputable def IsUniquelyErgodic.uniqueErgodicMeasure {ϕ : Flow τ α}
    (h : ϕ.IsUniquelyErgodic) : Measure α := h.choose

/-- The unique ergodic measure of a uniquely ergodic flow is preserved by every time-`t` map. -/
theorem IsUniquelyErgodic.measurePreserving {ϕ : Flow τ α} (h : ϕ.IsUniquelyErgodic) (t : τ) :
    MeasurePreserving (ϕ t) h.uniqueErgodicMeasure h.uniqueErgodicMeasure := h.choose_spec.1.1 t

/-- The unique ergodic measure of a uniquely ergodic flow is a probability measure. -/
theorem IsUniquelyErgodic.isProbabilityMeasure {ϕ : Flow τ α} (h : ϕ.IsUniquelyErgodic) :
    IsProbabilityMeasure h.uniqueErgodicMeasure := h.choose_spec.1.2

/-- Every flow-invariant probability measure coincides with `h.uniqueErgodicMeasure`. -/
theorem IsUniquelyErgodic.eq_uniqueErgodicMeasure {ϕ : Flow τ α} (h : ϕ.IsUniquelyErgodic)
    {μ : Measure α} (hmp : ∀ t : τ, MeasurePreserving (ϕ t) μ μ)
    (hprob : IsProbabilityMeasure μ) : μ = h.uniqueErgodicMeasure := h.choose_spec.2 μ ⟨hmp, hprob⟩

/-- Any two invariant probability measures for a uniquely ergodic flow are equal. -/
theorem IsUniquelyErgodic.measure_eq {ϕ : Flow τ α} (h : ϕ.IsUniquelyErgodic)
    {μ ν : Measure α} (hμ : ∀ t : τ, MeasurePreserving (ϕ t) μ μ) (hμp : IsProbabilityMeasure μ)
    (hν : ∀ t : τ, MeasurePreserving (ϕ t) ν ν) (hνp : IsProbabilityMeasure ν) : μ = ν :=
  (h.eq_uniqueErgodicMeasure hμ hμp).trans (h.eq_uniqueErgodicMeasure hν hνp).symm

/-- Every uniquely ergodic flow acts on a nonempty space. -/
theorem IsUniquelyErgodic.nonempty {ϕ : Flow τ α} (h : ϕ.IsUniquelyErgodic) : Nonempty α := by
  have _ := h.isProbabilityMeasure; exact nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure

/-- A continuous flow `ϕ : Flow τ α` is strictly ergodic if `Set.univ` is a minimal set of `ϕ`
and `ϕ` is uniquely ergodic. -/
@[expose] def IsStrictlyErgodic (ϕ : Flow τ α) : Prop :=
  ϕ.IsMinimalSet Set.univ ∧ ϕ.IsUniquelyErgodic

/-- Definitional equality unfolding `Flow.IsStrictlyErgodic`. -/
lemma isStrictlyErgodic_def (ϕ : Flow τ α) :
    ϕ.IsStrictlyErgodic = (ϕ.IsMinimalSet Set.univ ∧ ϕ.IsUniquelyErgodic) := rfl

/-- Logical characterization of `Flow.IsStrictlyErgodic`. -/
@[simp, grind =] lemma isStrictlyErgodic_iff {ϕ : Flow τ α} :
    ϕ.IsStrictlyErgodic ↔ ϕ.IsMinimalSet Set.univ ∧ ϕ.IsUniquelyErgodic := Iff.rfl

/-- Every strictly ergodic flow has `Set.univ` as a minimal set. -/
theorem IsStrictlyErgodic.isMinimalSet_univ {ϕ : Flow τ α} (h : ϕ.IsStrictlyErgodic) :
    ϕ.IsMinimalSet Set.univ := h.1

/-- Every strictly ergodic flow is uniquely ergodic. -/
theorem IsStrictlyErgodic.isUniquelyErgodic {ϕ : Flow τ α} (h : ϕ.IsStrictlyErgodic) :
    ϕ.IsUniquelyErgodic := h.2

end AddZero

section AddMonoid

variable [AddMonoid τ] [MeasurableSpace α] [BorelSpace α]

/-- Bridge between `Flow.IsUniquelyErgodic` and `MeasureTheory.IsGroupUniquelyErgodic`. -/
theorem isUniquelyErgodic_iff_isGroupUniquelyErgodic (ϕ : Flow τ α)
    [MulAction (Multiplicative τ) α]
    (hact : ∀ (t : τ) (x : α), (Multiplicative.ofAdd t) • x = ϕ t x) :
    ϕ.IsUniquelyErgodic ↔ IsGroupUniquelyErgodic (Multiplicative τ) α := by
  have hinv_iff (μ : Measure α) :
      (∀ t : τ, MeasurePreserving (ϕ t) μ μ) ↔ SMulInvariantMeasure (Multiplicative τ) α μ :=
    ⟨fun hmp ↦ ⟨fun g s hs ↦ by
      rw [show (fun x : α ↦ g • x) = ϕ (Multiplicative.toAdd g) from funext fun x ↦ by
        simpa using hact (Multiplicative.toAdd g) x]
      exact (hmp (Multiplicative.toAdd g)).measure_preimage hs.nullMeasurableSet⟩,
    fun hsmul t ↦ ⟨(ϕ.continuous_toFun t).measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (ϕ.continuous_toFun t).measurable hs,
        show ϕ t = fun x : α ↦ (Multiplicative.ofAdd t) • x from funext fun x ↦ (hact t x).symm]
      exact hsmul.measure_preimage_smul (Multiplicative.ofAdd t) hs⟩⟩
  simp only [isUniquelyErgodic_iff, isGroupUniquelyErgodic_iff]
  exact existsUnique_congr fun μ ↦ and_congr_left fun _ ↦ hinv_iff μ

end AddMonoid

end FlowErgodicity

end Flow
