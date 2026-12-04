module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Data.Finset.Max

import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Relative Ideals, Residuation, and the Canonical Ideal of a Numerical Semigroup

This module formalizes relative ideals (fractional semigroup ideals) `I ⊆ ℤ` of an additive
submonoid `S ≤ ℕ`, integer translation over numerical semigroups, unique minimum elements and
normalization, semigroup residuation (`H - K`), the `S`-dual `I* = S - I` and `S`-reflexivity, the
classification of relative ideals of `ℕ = ⊤`, and the canonical relative ideal `K(S)` of a
numerical semigroup together with its symmetry characterization (`K(S) = S ↔ S` is symmetric) and
universal canonical reflexivity (`K(S) - (K(S) - I) = I`).

## Main declarations

- `AddSubmonoid.NumericalRelativeIdeal`, `AddSubmonoid.intSubmonoid`,
  `AddSubmonoid.mem_intSubmonoid_iff`, `AddSubmonoid.mem_intSubmonoid_iff_nonneg_and_toNat`,
  `AddSubmonoid.intSubmonoid_top`: relative ideals `I ⊆ ℤ` of `S ≤ ℕ` and the integer embedding
  of `S`.
- `AddSubmonoid.NumericalRelativeIdeal.IsIntegral`,
  `AddSubmonoid.NumericalRelativeIdeal.toRelativeIdeal`,
  `AddSubmonoid.NumericalRelativeIdeal.translate`,
  `AddSubmonoid.NumericalRelativeIdeal.IsIsomorphic`,
  `AddSubmonoid.NumericalRelativeIdeal.minElem`,
  `AddSubmonoid.NumericalRelativeIdeal.normalize`,
  `AddSubmonoid.NumericalRelativeIdeal.IsNormalized`,
  `AddSubmonoid.NumericalRelativeIdeal.isIsomorphic_iff_normalize_eq`: integral relative ideals,
  translation over numerical semigroups, unique minima, normalization, and translation isomorphism.
- `AddSubmonoid.NumericalRelativeIdeal.colon`, `AddSubmonoid.NumericalRelativeIdeal.le_colon_colon`,
  `AddSubmonoid.NumericalRelativeIdeal.colon_colon_colon`,
  `AddSubmonoid.NumericalRelativeIdeal.colon_toRelativeIdeal`,
  `AddSubmonoid.NumericalRelativeIdeal.span`, `AddSubmonoid.NumericalRelativeIdeal.sDual`,
  `AddSubmonoid.NumericalRelativeIdeal.IsSReflexive`: residuation `H - K`, finitely generated
  relative ideals, `S`-duality, `S`-reflexivity, and the `ℕ = ⊤` classification.
- `AddSubmonoid.canonicalRelativeIdeal`, `AddSubmonoid.shiftedCanonicalRelativeIdeal`,
  `AddSubmonoid.isSymmetricNumerical_iff_forall_int_xor`,
  `AddSubmonoid.canonicalRelativeIdeal_eq_toRelativeIdeal_iff`,
  `AddSubmonoid.canonicalRelativeIdeal_sub_self`,
  `AddSubmonoid.canonicalRelativeIdeal_sub_sub_cancel`: the canonical relative ideal `K(S)`,
  symmetry duality, universal canonical reflexivity, and concrete witnesses for `⟨2, 3⟩` and
  `⟨5, 6, 8⟩`.
-/

namespace AddSubmonoid

@[expose] public section

section IntSubmonoid

/-- The image of an additive submonoid `S ≤ ℕ` inside `ℤ` under natural-number coercion. -/
def intSubmonoid (S : AddSubmonoid ℕ) : AddSubmonoid ℤ :=
  S.map (Nat.castAddMonoidHom ℤ)

/-- Definitional unfolding of `AddSubmonoid.intSubmonoid`. -/
theorem intSubmonoid_def (S : AddSubmonoid ℕ) :
    S.intSubmonoid = S.map (Nat.castAddMonoidHom ℤ) := rfl

/-- Membership in `S.intSubmonoid` holds if and only if `z` is the integer cast of some `s ∈ S`.
-/
@[simp, grind =]
theorem mem_intSubmonoid_iff {S : AddSubmonoid ℕ} {z : ℤ} :
    z ∈ S.intSubmonoid ↔ ∃ s ∈ S, (s : ℤ) = z := Iff.rfl

/-- An integer belongs to `S.intSubmonoid` if and only if it is nonnegative and its natural
part belongs to `S`. -/
theorem mem_intSubmonoid_iff_nonneg_and_toNat {S : AddSubmonoid ℕ} {z : ℤ} :
    z ∈ S.intSubmonoid ↔ 0 ≤ z ∧ z.toNat ∈ S := by
  rw [mem_intSubmonoid_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Int.natCast_nonneg s, by simpa using hs⟩
  · rintro ⟨hz, hzn⟩
    exact ⟨z.toNat, hzn, Int.toNat_of_nonneg hz⟩

/-- The image of `⊤ : AddSubmonoid ℕ` in `ℤ` is `AddSubmonoid.nonneg ℤ`. -/
@[simp]
theorem intSubmonoid_top : (⊤ : AddSubmonoid ℕ).intSubmonoid = AddSubmonoid.nonneg ℤ := by
  ext z
  rw [mem_intSubmonoid_iff_nonneg_and_toNat, AddSubmonoid.mem_nonneg]
  simp

/-- An integer lies in `(⊤ : AddSubmonoid ℕ).intSubmonoid` if and only if `0 ≤ z`. -/
theorem mem_intSubmonoid_top {z : ℤ} :
    z ∈ (⊤ : AddSubmonoid ℕ).intSubmonoid ↔ 0 ≤ z := by
  rw [intSubmonoid_top, AddSubmonoid.mem_nonneg]

end IntSubmonoid

/-- A *relative ideal* (or fractional semigroup ideal) of `S : AddSubmonoid ℕ` is a nonempty
subset `I ⊆ ℤ` closed under addition by `S` that can be cleared into `S` by a single shift from
`S`. -/
structure NumericalRelativeIdeal (S : AddSubmonoid ℕ) where
  /-- The underlying carrier set in `ℤ`. -/
  carrier : Set ℤ
  /-- A relative ideal is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- A relative ideal is closed under addition by elements of `S`. -/
  add_mem' : ∀ {x : ℤ}, x ∈ carrier → ∀ {s : ℕ}, s ∈ S → x + (s : ℤ) ∈ carrier
  /-- Some element `a ∈ S` translates the relative ideal into `S`. -/
  exists_add_subset' : ∃ a ∈ S, ∀ x ∈ carrier, ∃ s ∈ S, (a : ℤ) + x = (s : ℤ)

namespace NumericalRelativeIdeal

variable {S : AddSubmonoid ℕ}

/-- `SetLike` instance identifying a relative ideal with its carrier set in `ℤ`. -/
instance : SetLike (NumericalRelativeIdeal S) ℤ where
  coe := NumericalRelativeIdeal.carrier
  coe_injective p q h := by cases p; cases q; congr!

/-- Inclusion partial order on relative ideals of `S`. -/
instance : PartialOrder (NumericalRelativeIdeal S) := .ofSetLike (NumericalRelativeIdeal S)

/-- Definitional unfolding of the inclusion order `I ≤ J` on relative ideals. -/
theorem le_def {I J : NumericalRelativeIdeal S} : I ≤ J ↔ ∀ x ∈ I, x ∈ J := Iff.rfl

/-- Relative ideal inclusion `I ≤ J` coincides with carrier subset inclusion. -/
theorem le_iff_subset {I J : NumericalRelativeIdeal S} : I ≤ J ↔ (I : Set ℤ) ⊆ J :=
  SetLike.coe_subset_coe.symm

/-- Extensionality for relative ideals of `S`. -/
@[ext]
theorem ext {I J : NumericalRelativeIdeal S} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Membership in `I.carrier` is equivalent to membership in `I`. -/
@[simp]
theorem mem_carrier {I : NumericalRelativeIdeal S} {x : ℤ} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

/-- Membership in a relative ideal constructed via `NumericalRelativeIdeal.mk`. -/
@[simp]
theorem mem_mk {c : Set ℤ} {hne : c.Nonempty}
    {hadd : ∀ {x : ℤ}, x ∈ c → ∀ {s : ℕ}, s ∈ S → x + (s : ℤ) ∈ c}
    {hsub : ∃ a ∈ S, ∀ x ∈ c, ∃ s ∈ S, (a : ℤ) + x = (s : ℤ)} {x : ℤ} :
    x ∈ (mk c hne hadd hsub : NumericalRelativeIdeal S) ↔ x ∈ c := Iff.rfl

/-- Coercion of `NumericalRelativeIdeal.mk` to `Set ℤ` is its carrier set. -/
@[simp]
theorem coe_mk {c : Set ℤ} {hne : c.Nonempty}
    {hadd : ∀ {x : ℤ}, x ∈ c → ∀ {s : ℕ}, s ∈ S → x + (s : ℤ) ∈ c}
    {hsub : ∃ a ∈ S, ∀ x ∈ c, ∃ s ∈ S, (a : ℤ) + x = (s : ℤ)} :
    ((mk c hne hadd hsub : NumericalRelativeIdeal S) : Set ℤ) = c := rfl

/-- Every relative ideal of `S` is nonempty. -/
theorem nonempty (I : NumericalRelativeIdeal S) : (I : Set ℤ).Nonempty := I.nonempty'

/-- Adding an element of `S` keeps a member inside the relative ideal. -/
theorem add_mem {I : NumericalRelativeIdeal S} {x : ℤ} (hx : x ∈ I) {s : ℕ} (hs : s ∈ S) :
    x + (s : ℤ) ∈ I := I.add_mem' hx hs

/-- Adding an element of `S.intSubmonoid` keeps a member inside the relative ideal. -/
theorem add_mem_of_mem_intSubmonoid {I : NumericalRelativeIdeal S} {x y : ℤ} (hx : x ∈ I)
    (hy : y ∈ S.intSubmonoid) : x + y ∈ I := by
  obtain ⟨s, hs, rfl⟩ := mem_intSubmonoid_iff.mp hy
  exact I.add_mem hx hs

/-- Every relative ideal of `S` can be cleared into `S` by a single shift `a ∈ S`. -/
theorem exists_add_subset (I : NumericalRelativeIdeal S) :
    ∃ a ∈ S, ∀ x ∈ I, ∃ s ∈ S, (a : ℤ) + x = (s : ℤ) := I.exists_add_subset'

/-- A relative ideal `I` of `S` is *integral* if every element of `I` lies in `S.intSubmonoid`. -/
def IsIntegral (I : NumericalRelativeIdeal S) : Prop :=
  ∀ x ∈ I, x ∈ S.intSubmonoid

/-- Definitional unfolding of `NumericalRelativeIdeal.IsIntegral`. -/
theorem isIntegral_def (I : NumericalRelativeIdeal S) :
    I.IsIntegral ↔ ∀ x ∈ I, x ∈ S.intSubmonoid := Iff.rfl

/-- Membership characterization of `NumericalRelativeIdeal.IsIntegral` in terms of `S`. -/
theorem isIntegral_iff (I : NumericalRelativeIdeal S) :
    I.IsIntegral ↔ ∀ x ∈ I, ∃ s ∈ S, (s : ℤ) = x := by
  simp [isIntegral_def]

/-- The semigroup `S` viewed as an integral relative ideal of itself. -/
def toRelativeIdeal (S : AddSubmonoid ℕ) : NumericalRelativeIdeal S where
  carrier := (S.intSubmonoid : Set ℤ)
  nonempty' := ⟨0, S.intSubmonoid.zero_mem⟩
  add_mem' {x} hx {s} hs := S.intSubmonoid.add_mem hx ⟨s, hs, rfl⟩
  exists_add_subset' := ⟨0, S.zero_mem, fun x hx ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_intSubmonoid_iff.mp hx
    exact ⟨s, hs, zero_add _⟩⟩

/-- Definitional unfolding of `NumericalRelativeIdeal.toRelativeIdeal`. -/
theorem toRelativeIdeal_def (S : AddSubmonoid ℕ) :
    (toRelativeIdeal S : Set ℤ) = (S.intSubmonoid : Set ℤ) := rfl

/-- Membership in `toRelativeIdeal S` coincides with membership in `S.intSubmonoid`. -/
@[simp, grind =]
theorem mem_toRelativeIdeal_iff {x : ℤ} : x ∈ toRelativeIdeal S ↔ x ∈ S.intSubmonoid := Iff.rfl

/-- `toRelativeIdeal S` is an integral relative ideal of `S`. -/
theorem isIntegral_toRelativeIdeal (S : AddSubmonoid ℕ) : (toRelativeIdeal S).IsIntegral :=
  fun _ h ↦ h

/-- A relative ideal `I` is integral if and only if `I ≤ toRelativeIdeal S`. -/
theorem isIntegral_iff_le_toRelativeIdeal {I : NumericalRelativeIdeal S} :
    I.IsIntegral ↔ I ≤ toRelativeIdeal S := Iff.rfl

/-- Every relative ideal of `S` is bounded below in `ℤ`. -/
theorem bddBelow (I : NumericalRelativeIdeal S) : BddBelow (I : Set ℤ) := by
  obtain ⟨a, _, ha⟩ := I.exists_add_subset
  refine ⟨-(a : ℤ), fun x hx ↦ ?_⟩
  obtain ⟨s, _, hs⟩ := ha x hx
  omega

/-- Every relative ideal of `S` has a unique minimum element in `ℤ`. -/
theorem existsUnique_minElem (I : NumericalRelativeIdeal S) :
    ∃! m : ℤ, m ∈ I ∧ ∀ x ∈ I, m ≤ x := by
  obtain ⟨b, hb⟩ := I.bddBelow
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd ⟨b, fun z hz ↦ hb hz⟩ I.nonempty
  exact ⟨m, ⟨hm, hmin⟩, fun y ⟨hy, hymin⟩ ↦ le_antisymm (hymin m hm) (hmin y hy)⟩

/-- The unique minimum element `min(I) ∈ I` of a relative ideal `I`. -/
noncomputable def minElem (I : NumericalRelativeIdeal S) : ℤ :=
  Classical.choose I.existsUnique_minElem

/-- Definitional unfolding of `NumericalRelativeIdeal.minElem`. -/
theorem minElem_def (I : NumericalRelativeIdeal S) :
    I.minElem = Classical.choose I.existsUnique_minElem := rfl

/-- The minimum element `I.minElem` belongs to `I`. -/
theorem minElem_mem (I : NumericalRelativeIdeal S) : I.minElem ∈ I :=
  (Classical.choose_spec I.existsUnique_minElem).1.1

/-- `I.minElem` is a lower bound for all elements of `I`. -/
theorem minElem_le {I : NumericalRelativeIdeal S} {x : ℤ} (hx : x ∈ I) : I.minElem ≤ x :=
  (Classical.choose_spec I.existsUnique_minElem).1.2 x hx

/-- Any `m ∈ I` bounding all of `I` from below equals `I.minElem`. -/
theorem eq_minElem {I : NumericalRelativeIdeal S} {m : ℤ} (hm : m ∈ I) (hle : ∀ x ∈ I, m ≤ x) :
    m = I.minElem :=
  (Classical.choose_spec I.existsUnique_minElem).2 m ⟨hm, hle⟩

/-- The minimum element of `toRelativeIdeal S` is `0`. -/
@[simp]
theorem minElem_toRelativeIdeal (S : AddSubmonoid ℕ) : (toRelativeIdeal S).minElem = 0 := by
  symm
  refine eq_minElem (by simp) fun x hx ↦ ?_
  exact (mem_intSubmonoid_iff_nonneg_and_toNat.mp hx).1

/-- For a numerical semigroup `S`, the `t`-translate `t + I` of a relative ideal `I`. -/
def translate (hS : S.IsNumericalSemigroup) (t : ℤ) (I : NumericalRelativeIdeal S) :
    NumericalRelativeIdeal S where
  carrier := {z : ℤ | z - t ∈ I}
  nonempty' := let ⟨x, hx⟩ := I.nonempty; ⟨t + x, by simpa using hx⟩
  add_mem' {z} hz {s} hs := by
    change z + (s : ℤ) - t ∈ I
    rw [add_sub_right_comm]
    exact I.add_mem hz hs
  exists_add_subset' := by
    obtain ⟨a, haS, ha⟩ := I.exists_add_subset
    let m : ℤ := max (S.numericalConductor : ℤ) (S.numericalConductor - t)
    have hm_nonneg : 0 ≤ m := le_trans (Int.natCast_nonneg _) (le_max_left _ _)
    let c : ℕ := m.toNat
    have hc_eq : (c : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hc_mem : c ∈ S := by
      apply mem_of_numericalConductor_le hS
      have hm_ge : (S.numericalConductor : ℤ) ≤ m := le_max_left _ _
      omega
    refine ⟨a + c, S.add_mem haS hc_mem, fun z hz ↦ ?_⟩
    obtain ⟨s, _, hs⟩ := ha (z - t) hz
    have hc_ge_sub : (S.numericalConductor : ℤ) - t ≤ (c : ℤ) := by
      rw [hc_eq]
      exact le_max_right _ _
    have hct_nonneg : 0 ≤ (c : ℤ) + t := by omega
    let r : ℕ := ((c : ℤ) + t).toNat
    have hr_eq : (r : ℤ) = (c : ℤ) + t := Int.toNat_of_nonneg hct_nonneg
    have hr_ge : S.numericalConductor ≤ r := by omega
    have hsr : s + r ∈ S := mem_of_numericalConductor_le hS (le_trans hr_ge (Nat.le_add_left r s))
    refine ⟨s + r, hsr, ?_⟩
    push_cast
    linarith

/-- Definitional unfolding of `NumericalRelativeIdeal.translate`. -/
theorem translate_def (hS : S.IsNumericalSemigroup) (t : ℤ) (I : NumericalRelativeIdeal S) :
    (translate hS t I : Set ℤ) = {z : ℤ | z - t ∈ I} := rfl

/-- Membership in `translate hS t I` holds if and only if `z - t ∈ I`. -/
@[simp, grind =]
theorem mem_translate_iff (hS : S.IsNumericalSemigroup) {t : ℤ} {I : NumericalRelativeIdeal S}
    {z : ℤ} : z ∈ translate hS t I ↔ z - t ∈ I := Iff.rfl

/-- Shifting by `t` maps elements of `I` into `translate hS t I`. -/
theorem add_mem_translate_iff (hS : S.IsNumericalSemigroup) {t x : ℤ}
    {I : NumericalRelativeIdeal S} : t + x ∈ translate hS t I ↔ x ∈ I := by
  simp

/-- Translating by `0` leaves a relative ideal unchanged. -/
@[simp]
theorem translate_zero (hS : S.IsNumericalSemigroup) (I : NumericalRelativeIdeal S) :
    translate hS 0 I = I := by
  ext z
  simp

/-- Successive translations add their shift parameters. -/
theorem translate_translate (hS : S.IsNumericalSemigroup) (u v : ℤ)
    (I : NumericalRelativeIdeal S) :
    translate hS u (translate hS v I) = translate hS (u + v) I := by
  ext z
  simp [sub_sub]

/-- Translation by a fixed integer `t` is injective on relative ideals. -/
theorem translate_injective (hS : S.IsNumericalSemigroup) (t : ℤ) :
    Function.Injective (translate hS t) := by
  intro I J h
  ext z
  have hmem := mem_translate_iff hS (t := t) (I := I) (z := t + z)
  rw [h] at hmem
  simpa using hmem.symm

/-- Translating a relative ideal by `t` shifts its minimum element by `t`. -/
@[simp]
theorem minElem_translate (hS : S.IsNumericalSemigroup) (t : ℤ) (I : NumericalRelativeIdeal S) :
    (translate hS t I).minElem = t + I.minElem := by
  symm
  refine eq_minElem (by simp [I.minElem_mem]) fun x hx ↦ ?_
  have hle := I.minElem_le ((mem_translate_iff hS).mp hx)
  omega

/-- The *normalization* `(-I.minElem) + I` of a relative ideal `I` of any `S : AddSubmonoid ℕ`.
-/
noncomputable def normalize (I : NumericalRelativeIdeal S) : NumericalRelativeIdeal S where
  carrier := {z : ℤ | z + I.minElem ∈ I}
  nonempty' := ⟨0, by simpa using I.minElem_mem⟩
  add_mem' {z} hz {s} hs := by
    change z + (s : ℤ) + I.minElem ∈ I
    rw [add_right_comm]
    exact I.add_mem hz hs
  exists_add_subset' := by
    obtain ⟨a, haS, ha⟩ := I.exists_add_subset
    obtain ⟨s₀, hs₀S, hs₀⟩ := ha I.minElem I.minElem_mem
    obtain ⟨n, hn⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
    let d : ℕ := Nat.setGcd (S : Set ℕ)
    have hnd_mem : n * d ∈ S := by
      by_cases hd : d = 0
      · simp [hd, S.zero_mem]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
        rw [← AddSubmonoid.closure_eq S]
        exact hn (n * d) (Nat.le_mul_of_pos_right n hd1) (dvd_mul_left d n)
    refine ⟨n * d, hnd_mem, fun z hz ↦ ?_⟩
    obtain ⟨s₁, hs₁S, hs₁⟩ := ha (z + I.minElem) hz
    have hle : I.minElem ≤ z + I.minElem := I.minElem_le hz
    have hz0 : 0 ≤ z := by omega
    have hd0 : d ∣ s₀ := Nat.setGcd_dvd_of_mem hs₀S
    have hd1 : d ∣ s₁ := Nat.setGcd_dvd_of_mem hs₁S
    have hdz_int : (d : ℤ) ∣ z := by
      have hz_eq : z = (s₁ : ℤ) - (s₀ : ℤ) := by linarith
      rw [hz_eq]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hd1) (Int.natCast_dvd_natCast.mpr hd0)
    have hdz : d ∣ z.toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz0]
      exact hdz_int
    have hsum_mem : n * d + z.toNat ∈ S := by
      by_cases hd : d = 0
      · have hz_zero : z.toNat = 0 := zero_dvd_iff.mp (hd ▸ hdz)
        simp [hd, hz_zero, S.zero_mem]
      · have hd1_pos : 1 ≤ d := Nat.pos_of_ne_zero hd
        have hge : n ≤ n * d + z.toNat := le_trans (Nat.le_mul_of_pos_right n hd1_pos)
          (Nat.le_add_right _ _)
        rw [← AddSubmonoid.closure_eq S]
        exact hn (n * d + z.toNat) hge (dvd_add (dvd_mul_left d n) hdz)
    refine ⟨n * d + z.toNat, hsum_mem, ?_⟩
    have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    push_cast
    linarith

/-- Definitional unfolding of `NumericalRelativeIdeal.normalize`. -/
theorem normalize_def (I : NumericalRelativeIdeal S) :
    (I.normalize : Set ℤ) = {z : ℤ | z + I.minElem ∈ I} := rfl

/-- Membership in `I.normalize` holds if and only if `z + I.minElem ∈ I`. -/
@[simp, grind =]
theorem mem_normalize_iff {I : NumericalRelativeIdeal S} {z : ℤ} :
    z ∈ I.normalize ↔ z + I.minElem ∈ I := Iff.rfl

/-- Over a numerical semigroup, `I.normalize` coincides with `translate hS (-I.minElem) I`. -/
theorem normalize_eq_translate (hS : S.IsNumericalSemigroup) (I : NumericalRelativeIdeal S) :
    I.normalize = translate hS (-I.minElem) I := by
  ext z
  simp [sub_neg_eq_add]

/-- The minimum element of `I.normalize` is `0`. -/
@[simp]
theorem minElem_normalize (I : NumericalRelativeIdeal S) : I.normalize.minElem = 0 := by
  symm
  refine eq_minElem (by simp [I.minElem_mem]) fun x hx ↦ ?_
  have hle := I.minElem_le (mem_normalize_iff.mp hx)
  omega

/-- A relative ideal `I` of `S` is *normalized* if its minimum element is `0`. -/
def IsNormalized (I : NumericalRelativeIdeal S) : Prop :=
  I.minElem = 0

/-- Definitional unfolding of `NumericalRelativeIdeal.IsNormalized`. -/
theorem isNormalized_def (I : NumericalRelativeIdeal S) :
    I.IsNormalized ↔ I.minElem = 0 := Iff.rfl

/-- Every normalized ideal `I.normalize` is normalized. -/
theorem isNormalized_normalize (I : NumericalRelativeIdeal S) : I.normalize.IsNormalized :=
  minElem_normalize I

/-- A relative ideal is normalized if and only if `0 ∈ I` and all elements of `I` are nonnegative.
-/
theorem isNormalized_iff_nonneg_zero_mem {I : NumericalRelativeIdeal S} :
    I.IsNormalized ↔ 0 ∈ I ∧ ∀ x ∈ I, 0 ≤ x := by
  rw [isNormalized_def]
  exact ⟨fun h ↦ ⟨h ▸ I.minElem_mem, fun x hx ↦ h ▸ I.minElem_le hx⟩,
    fun ⟨h0, hle⟩ ↦ (eq_minElem h0 hle).symm⟩

/-- Normalization is invariant under translation. -/
theorem normalize_translate (hS : S.IsNumericalSemigroup) (t : ℤ)
    (I : NumericalRelativeIdeal S) : (translate hS t I).normalize = I.normalize := by
  ext z
  have hsum : z + (t + I.minElem) - t = z + I.minElem := by ring
  simp [hsum]

/-- A relative ideal equals its own normalization if and only if it is normalized. -/
theorem normalize_eq_self_iff {I : NumericalRelativeIdeal S} :
    I.normalize = I ↔ I.IsNormalized := by
  constructor
  · intro h
    rw [isNormalized_def, ← h, minElem_normalize]
  · intro h
    rw [isNormalized_def] at h
    ext z
    simp [h]

/-- Every element of a normalized relative ideal `I.normalize` is nonnegative. -/
theorem nonneg_of_mem_normalize {I : NumericalRelativeIdeal S} {z : ℤ} (hz : z ∈ I.normalize) :
    0 ≤ z := by
  have hle := I.minElem_le (mem_normalize_iff.mp hz)
  omega

/-- `toRelativeIdeal S` is already equal to its own normalization. -/
theorem normalize_toRelativeIdeal (S : AddSubmonoid ℕ) :
    (toRelativeIdeal S).normalize = toRelativeIdeal S :=
  normalize_eq_self_iff.mpr (minElem_toRelativeIdeal S)

/-- Two relative ideals `I` and `J` of `S` are *isomorphic* if one is an integer translate of the
other. -/
def IsIsomorphic (I J : NumericalRelativeIdeal S) : Prop :=
  ∃ t : ℤ, ∀ z : ℤ, z ∈ I ↔ z - t ∈ J

/-- Definitional unfolding of `NumericalRelativeIdeal.IsIsomorphic`. -/
theorem isIsomorphic_def {I J : NumericalRelativeIdeal S} :
    IsIsomorphic I J ↔ ∃ t : ℤ, ∀ z : ℤ, z ∈ I ↔ z - t ∈ J := Iff.rfl

/-- Over a numerical semigroup, two relative ideals are isomorphic if and only if one is a
`translate` of the other. -/
theorem isIsomorphic_iff (hS : S.IsNumericalSemigroup) {I J : NumericalRelativeIdeal S} :
    IsIsomorphic I J ↔ ∃ t : ℤ, I = translate hS t J := by
  simp [isIsomorphic_def, NumericalRelativeIdeal.ext_iff]

/-- Isomorphism of relative ideals is reflexive. -/
theorem IsIsomorphic.refl (I : NumericalRelativeIdeal S) : IsIsomorphic I I :=
  ⟨0, fun z ↦ by simp⟩

/-- Isomorphism of relative ideals is symmetric. -/
theorem IsIsomorphic.symm {I J : NumericalRelativeIdeal S} (h : IsIsomorphic I J) :
    IsIsomorphic J I := by
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, fun z ↦ ?_⟩
  have hz := ht (z + t)
  simpa [sub_neg_eq_add, add_sub_cancel_right] using hz.symm

/-- Isomorphism of relative ideals is transitive. -/
theorem IsIsomorphic.trans {I J K : NumericalRelativeIdeal S} (hIJ : IsIsomorphic I J)
    (hJK : IsIsomorphic J K) : IsIsomorphic I K := by
  obtain ⟨u, hu⟩ := hIJ
  obtain ⟨v, hv⟩ := hJK
  refine ⟨u + v, fun z ↦ ?_⟩
  rw [hu z, hv (z - u), sub_sub]

/-- Two relative ideals of `S` are isomorphic if and only if they have the same normalization. -/
theorem isIsomorphic_iff_normalize_eq {I J : NumericalRelativeIdeal S} :
    IsIsomorphic I J ↔ I.normalize = J.normalize := by
  constructor
  · rintro ⟨t, ht⟩
    have hm : I.minElem = t + J.minElem := by
      symm
      refine eq_minElem ((ht (t + J.minElem)).mpr (by simpa using J.minElem_mem)) fun x hx ↦ ?_
      have hx' := J.minElem_le ((ht x).mp hx)
      omega
    ext z
    rw [mem_normalize_iff, mem_normalize_iff, hm, ht (z + (t + J.minElem))]
    simp [add_left_comm]
  · intro h
    refine ⟨I.minElem - J.minElem, fun z ↦ ?_⟩
    have hz := SetLike.ext_iff.mp h (z - I.minElem)
    simp only [mem_normalize_iff] at hz
    have h1 : z - I.minElem + I.minElem = z := sub_add_cancel z I.minElem
    have h2 : z - I.minElem + J.minElem = z - (I.minElem - J.minElem) := by ring
    rwa [h1, h2] at hz

/-- The *colon* (or *residuation*) `H - K := {z ∈ ℤ | z + K ⊆ H}` of two relative ideals of `S`.
-/
def colon (H K : NumericalRelativeIdeal S) : NumericalRelativeIdeal S where
  carrier := {z : ℤ | ∀ k ∈ K, z + k ∈ H}
  nonempty' := by
    obtain ⟨h, hh⟩ := H.nonempty
    obtain ⟨b, _, hb⟩ := K.exists_add_subset
    refine ⟨h + (b : ℤ), fun k hk ↦ ?_⟩
    obtain ⟨s, hsS, hs⟩ := hb k hk
    have hsum : h + (b : ℤ) + k = h + (s : ℤ) := by linarith
    rw [hsum]
    exact H.add_mem hh hsS
  add_mem' {z} hz {s} hs k hk := by
    have hsum : z + (s : ℤ) + k = (z + k) + (s : ℤ) := by ring
    rw [hsum]
    exact H.add_mem (hz k hk) hs
  exists_add_subset' := by
    obtain ⟨k₀, hk₀⟩ := K.nonempty
    obtain ⟨a, haS, ha⟩ := H.exists_add_subset
    obtain ⟨b, hbS, hb⟩ := K.exists_add_subset
    obtain ⟨u, huS, hu⟩ := hb k₀ hk₀
    refine ⟨a + u, S.add_mem haS huS, fun z hz ↦ ?_⟩
    obtain ⟨s, hsS, hs⟩ := ha (z + k₀) (hz k₀ hk₀)
    refine ⟨b + s, S.add_mem hbS hsS, ?_⟩
    push_cast
    linarith

/-- Subtraction notation `H - K` for relative ideal residuation `colon H K`. -/
instance : Sub (NumericalRelativeIdeal S) := ⟨colon⟩

/-- Definitional unfolding of `NumericalRelativeIdeal.colon`. -/
theorem colon_def (H K : NumericalRelativeIdeal S) :
    (colon H K : Set ℤ) = {z : ℤ | ∀ k ∈ K, z + k ∈ H} := rfl

/-- Subtraction on relative ideals is defined as `colon`. -/
theorem sub_eq_colon (H K : NumericalRelativeIdeal S) : H - K = colon H K := rfl

/-- Membership in `colon H K` holds if and only if `z + k ∈ H` for all `k ∈ K`. -/
@[simp, grind =]
theorem mem_colon_iff {H K : NumericalRelativeIdeal S} {z : ℤ} :
    z ∈ colon H K ↔ ∀ k ∈ K, z + k ∈ H := Iff.rfl

/-- Membership in `H - K` holds if and only if `z + k ∈ H` for all `k ∈ K`. -/
@[simp, grind =]
theorem mem_sub_iff {H K : NumericalRelativeIdeal S} {z : ℤ} :
    z ∈ H - K ↔ ∀ k ∈ K, z + k ∈ H := Iff.rfl

/-- Colon residuation `colon H` is antitone in its second argument. -/
theorem colon_antitone_right (H : NumericalRelativeIdeal S) : Antitone (colon H) :=
  fun _ _ hKL _ hz k hk ↦ hz k (hKL hk)

/-- If `K ≤ L`, then `H - L ≤ H - K`. -/
theorem sub_le_sub_left {H K L : NumericalRelativeIdeal S} (h : K ≤ L) : H - L ≤ H - K :=
  colon_antitone_right H h

/-- Colon residuation `colon · K` is monotone in its first argument. -/
theorem colon_mono_left (K : NumericalRelativeIdeal S) : Monotone (fun H ↦ colon H K) :=
  fun _ _ hHL _ hz k hk ↦ hHL (hz k hk)

/-- If `H ≤ L`, then `H - K ≤ L - K`. -/
theorem sub_le_sub_right {H K L : NumericalRelativeIdeal S} (h : H ≤ L) : H - K ≤ L - K :=
  colon_mono_left K h

/-- Translating both sides of a residuation cancels: `(t + H) - (t + K) = H - K`. -/
theorem translate_colon_translate (hS : S.IsNumericalSemigroup) (t : ℤ)
    (H K : NumericalRelativeIdeal S) :
    translate hS t H - translate hS t K = H - K := by
  ext z
  simp only [mem_sub_iff, mem_translate_iff]
  constructor
  · intro hz k hk
    have hmem := hz (t + k) (by simpa using hk)
    have hsum : z + (t + k) - t = z + k := by ring
    rwa [hsum] at hmem
  · intro hz k hk
    have hsum : z + k - t = z + (k - t) := by ring
    rw [hsum]
    exact hz (k - t) hk

/-- Translating the numerator of a residuation pulls out: `(a + H) - K = a + (H - K)`. -/
theorem translate_colon (hS : S.IsNumericalSemigroup) (a : ℤ)
    (H K : NumericalRelativeIdeal S) :
    translate hS a H - K = translate hS a (H - K) := by
  ext z
  simp only [mem_sub_iff, mem_translate_iff]
  simp_rw [add_sub_right_comm]

/-- Translating the denominator negates the outer shift: `H - (a + K) = (-a) + (H - K)`. -/
theorem colon_translate (hS : S.IsNumericalSemigroup) (a : ℤ)
    (H K : NumericalRelativeIdeal S) :
    H - translate hS a K = translate hS (-a) (H - K) := by
  ext z
  simp only [mem_sub_iff, mem_translate_iff, sub_neg_eq_add]
  constructor
  · intro hz k hk
    have hsum : z + a + k = z + (a + k) := by ring
    rw [hsum]
    exact hz (a + k) (by simpa using hk)
  · intro hz k hk
    have hsum : z + k = z + a + (k - a) := by ring
    rw [hsum]
    exact hz (k - a) hk

/-- Double residuation gives `K ≤ H - (H - K)`. -/
theorem le_colon_colon (H K : NumericalRelativeIdeal S) : K ≤ H - (H - K) := by
  intro x hx z hz
  rw [add_comm]
  exact hz x hx

/-- Triple residuation collapses: `H - (H - (H - K)) = H - K`. -/
theorem colon_colon_colon (H K : NumericalRelativeIdeal S) : H - (H - (H - K)) = H - K :=
  le_antisymm (sub_le_sub_left (le_colon_colon H K)) (le_colon_colon H (H - K))

/-- Dividing by `S` itself leaves a relative ideal unchanged: `H - S = H`. -/
theorem colon_toRelativeIdeal (H : NumericalRelativeIdeal S) : H - toRelativeIdeal S = H := by
  ext z
  constructor
  · intro hz
    simpa using hz 0 (by simp)
  · intro hz k hk
    exact H.add_mem_of_mem_intSubmonoid hz hk

/-- Translating `toRelativeIdeal S` in a residuation pulls out: `(a + S) - I = a + (S - I)`. -/
theorem translate_toRelativeIdeal_sub_self (hS : S.IsNumericalSemigroup) (a : ℤ)
    (I : NumericalRelativeIdeal S) :
    translate hS a (toRelativeIdeal S) - I = translate hS a (toRelativeIdeal S - I) :=
  translate_colon hS a (toRelativeIdeal S) I

/-- The relative ideal of a numerical semigroup `S` generated by a nonempty finite set `A ⊆ ℤ`,
with carrier `A + S`. -/
def span (hS : S.IsNumericalSemigroup) (A : Finset ℤ) (hA : A.Nonempty) :
    NumericalRelativeIdeal S where
  carrier := {z : ℤ | ∃ a ∈ A, ∃ s ∈ S, a + (s : ℤ) = z}
  nonempty' := let ⟨a, ha⟩ := hA; ⟨a, a, ha, 0, S.zero_mem, by simp⟩
  add_mem' {x} hx {s} hs := by
    obtain ⟨a, haA, t, htS, rfl⟩ := hx
    exact ⟨a, haA, t + s, S.add_mem htS hs, by push_cast; ring⟩
  exists_add_subset' := by
    let a₀ : ℤ := A.min' hA
    let m : ℤ := max (S.numericalConductor : ℤ) (S.numericalConductor - a₀)
    have hm_nonneg : 0 ≤ m := le_trans (Int.natCast_nonneg _) (le_max_left _ _)
    let c : ℕ := m.toNat
    have hc_eq : (c : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hc_mem : c ∈ S := by
      apply mem_of_numericalConductor_le hS
      have hm_ge : (S.numericalConductor : ℤ) ≤ m := le_max_left _ _
      omega
    refine ⟨c, hc_mem, fun x hx ↦ ?_⟩
    obtain ⟨a, haA, s, _, rfl⟩ := hx
    have ha₀ : a₀ ≤ a := Finset.min'_le A a haA
    have hc_ge_sub : (S.numericalConductor : ℤ) - a₀ ≤ (c : ℤ) := by
      rw [hc_eq]
      exact le_max_right _ _
    have hnonneg : 0 ≤ (c : ℤ) + (a + (s : ℤ)) := by
      have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
      omega
    let r : ℕ := ((c : ℤ) + (a + (s : ℤ))).toNat
    have hr_eq : (r : ℤ) = (c : ℤ) + (a + (s : ℤ)) := Int.toNat_of_nonneg hnonneg
    have hr_ge : S.numericalConductor ≤ r := by
      have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
      omega
    exact ⟨r, mem_of_numericalConductor_le hS hr_ge, hr_eq.symm⟩

/-- Definitional unfolding of `NumericalRelativeIdeal.span`. -/
theorem span_def (hS : S.IsNumericalSemigroup) (A : Finset ℤ) (hA : A.Nonempty) :
    (span hS A hA : Set ℤ) = {z : ℤ | ∃ a ∈ A, ∃ s ∈ S, a + (s : ℤ) = z} := rfl

/-- Membership in `span hS A hA` holds if and only if `z = a + s` for some `a ∈ A` and `s ∈ S`.
-/
@[simp, grind =]
theorem mem_span_iff (hS : S.IsNumericalSemigroup) {A : Finset ℤ} {hA : A.Nonempty} {z : ℤ} :
    z ∈ span hS A hA ↔ ∃ a ∈ A, ∃ s ∈ S, a + (s : ℤ) = z := Iff.rfl

/-- Every generator in `A` belongs to `span hS A hA`. -/
theorem subset_span (hS : S.IsNumericalSemigroup) (A : Finset ℤ) (hA : A.Nonempty) :
    (A : Set ℤ) ⊆ (span hS A hA : Set ℤ) :=
  fun a ha ↦ ⟨a, ha, 0, S.zero_mem, by simp⟩

/-- A singleton-generated relative ideal equals a translate of `toRelativeIdeal S`. -/
theorem span_singleton (hS : S.IsNumericalSemigroup) (a : ℤ) :
    span hS {a} (Finset.singleton_nonempty a) = translate hS a (toRelativeIdeal S) := by
  ext z
  rw [mem_span_iff, mem_translate_iff, mem_toRelativeIdeal_iff, mem_intSubmonoid_iff]
  simp only [Finset.mem_singleton, exists_eq_left]
  constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, hs, by omega⟩

/-- The minimum element of `span hS A hA` is `A.min' hA`. -/
theorem minElem_span (hS : S.IsNumericalSemigroup) (A : Finset ℤ) (hA : A.Nonempty) :
    (span hS A hA).minElem = A.min' hA := by
  symm
  refine eq_minElem ⟨A.min' hA, Finset.min'_mem A hA, 0, S.zero_mem, by simp⟩ ?_
  rintro x ⟨a, haA, s, _, rfl⟩
  have hle : A.min' hA ≤ a := Finset.min'_le A a haA
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  omega

/-- Every relative ideal `I` of `⊤ = ℕ` equals `I.minElem + ℕ`. -/
theorem eq_translate_minElem_of_eq_top (I : NumericalRelativeIdeal ⊤) :
    I = translate isNumericalSemigroup_top I.minElem (toRelativeIdeal ⊤) := by
  ext z
  simp only [mem_translate_iff, mem_toRelativeIdeal_iff, intSubmonoid_top,
    AddSubmonoid.mem_nonneg]
  constructor
  · intro hz
    have hle := I.minElem_le hz
    omega
  · intro hz
    have hmem := I.add_mem I.minElem_mem (show (z - I.minElem).toNat ∈ (⊤ : AddSubmonoid ℕ) from
      trivial)
    rwa [Int.toNat_of_nonneg hz, add_sub_cancel] at hmem

/-- Every relative ideal of `⊤ = ℕ` is uniquely of the form `m + ℕ` for some `m : ℤ`. -/
theorem existsUnique_translate_toRelativeIdeal_top (I : NumericalRelativeIdeal ⊤) :
    ∃! m : ℤ, I = translate isNumericalSemigroup_top m (toRelativeIdeal ⊤) := by
  refine ⟨I.minElem, eq_translate_minElem_of_eq_top I, fun m hm ↦ ?_⟩
  have hmin := congrArg minElem hm
  simp only [minElem_translate, minElem_toRelativeIdeal, add_zero] at hmin
  exact hmin.symm

/-- Residuation of relative ideals of `⊤ = ℕ` satisfies `(m + ℕ) - (n + ℕ) = (m - n) + ℕ`. -/
theorem sub_translate_toRelativeIdeal_top (m n : ℤ) :
    translate isNumericalSemigroup_top m (toRelativeIdeal ⊤) -
        translate isNumericalSemigroup_top n (toRelativeIdeal ⊤) =
      translate isNumericalSemigroup_top (m - n) (toRelativeIdeal ⊤) := by
  rw [translate_colon, colon_translate, colon_toRelativeIdeal, translate_translate, sub_eq_add_neg]

/-- Every relative ideal of `⊤ = ℕ` normalizes to `toRelativeIdeal ⊤`. -/
theorem normalize_eq_toRelativeIdeal_top (I : NumericalRelativeIdeal ⊤) :
    I.normalize = toRelativeIdeal ⊤ := by
  ext z
  rw [mem_normalize_iff]
  nth_rw 1 [eq_translate_minElem_of_eq_top I]
  simp

/-- The *$S$-dual* `I* := S - I` of a relative ideal `I` of `S`. -/
def sDual (I : NumericalRelativeIdeal S) : NumericalRelativeIdeal S :=
  toRelativeIdeal S - I

/-- Definitional unfolding of `NumericalRelativeIdeal.sDual`. -/
theorem sDual_def (I : NumericalRelativeIdeal S) : I.sDual = toRelativeIdeal S - I := rfl

/-- Membership in `I.sDual` holds if and only if `z + k ∈ S.intSubmonoid` for all `k ∈ I`. -/
@[simp, grind =]
theorem mem_sDual_iff {I : NumericalRelativeIdeal S} {z : ℤ} :
    z ∈ I.sDual ↔ ∀ k ∈ I, z + k ∈ S.intSubmonoid := Iff.rfl

/-- Taking the `S`-dual of a translate negates the translation parameter. -/
theorem sDual_translate (hS : S.IsNumericalSemigroup) (t : ℤ) (I : NumericalRelativeIdeal S) :
    (translate hS t I).sDual = translate hS (-t) I.sDual :=
  colon_translate hS t (toRelativeIdeal S) I

/-- The `S`-dual of `toRelativeIdeal S` is itself. -/
theorem sDual_toRelativeIdeal (S : AddSubmonoid ℕ) :
    (toRelativeIdeal S).sDual = toRelativeIdeal S :=
  colon_toRelativeIdeal (toRelativeIdeal S)

/-- Every relative ideal is contained in its double `S`-dual: `I ≤ I**`. -/
theorem le_sDual_sDual (I : NumericalRelativeIdeal S) : I ≤ I.sDual.sDual :=
  le_colon_colon (toRelativeIdeal S) I

/-- A relative ideal `I` of `S` is *$S$-reflexive* if `I = I** = S - (S - I)`. -/
def IsSReflexive (I : NumericalRelativeIdeal S) : Prop :=
  I = I.sDual.sDual

/-- Definitional unfolding of `NumericalRelativeIdeal.IsSReflexive`. -/
theorem isSReflexive_def (I : NumericalRelativeIdeal S) :
    I.IsSReflexive ↔ I = I.sDual.sDual := Iff.rfl

/-- `S`-reflexivity is invariant under translation. -/
theorem isSReflexive_translate_iff (hS : S.IsNumericalSemigroup) (t : ℤ)
    (I : NumericalRelativeIdeal S) : (translate hS t I).IsSReflexive ↔ I.IsSReflexive := by
  rw [isSReflexive_def, isSReflexive_def, sDual_translate, sDual_translate, neg_neg]
  exact (translate_injective hS t).eq_iff

/-- `toRelativeIdeal S` is `S`-reflexive for every `S : AddSubmonoid ℕ`. -/
theorem isSReflexive_toRelativeIdeal (S : AddSubmonoid ℕ) :
    (toRelativeIdeal S).IsSReflexive := by
  rw [isSReflexive_def, sDual_toRelativeIdeal, sDual_toRelativeIdeal]

/-- Every relative ideal of `⊤ = ℕ` is `⊤`-reflexive. -/
theorem isSReflexive_of_eq_top (I : NumericalRelativeIdeal ⊤) : I.IsSReflexive := by
  rw [eq_translate_minElem_of_eq_top I, isSReflexive_translate_iff]
  exact isSReflexive_toRelativeIdeal ⊤

end NumericalRelativeIdeal

section CanonicalRelativeIdeal

private lemma numericalFrobenius_notMem_intSubmonoid {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.numericalFrobenius ∉ S.intSubmonoid := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · intro hmem
    exact numericalFrobenius_toNat_notMem hS htop
      (mem_intSubmonoid_iff_nonneg_and_toNat.mp hmem).2

private lemma nonneg_of_numericalFrobenius_sub_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℤ}
    (hx : S.numericalFrobenius - x ∉ S.intSubmonoid) : 0 ≤ x := by
  by_contra hlt
  have h1 := numericalFrobenius_add_one S
  have hge : (S.numericalConductor : ℤ) ≤ S.numericalFrobenius - x := by omega
  have hnonneg : 0 ≤ S.numericalFrobenius - x :=
    le_trans (Int.natCast_nonneg _) hge
  have htoNat : S.numericalConductor ≤ (S.numericalFrobenius - x).toNat := by omega
  exact hx (mem_intSubmonoid_iff_nonneg_and_toNat.mpr
    ⟨hnonneg, mem_of_numericalConductor_le hS htoNat⟩)

/-- The *canonical relative ideal* `K(S) := {F(S) - z : z ∈ ℤ \ S}` of a numerical semigroup
`S ≤ ℕ`. -/
def canonicalRelativeIdeal (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    NumericalRelativeIdeal S where
  carrier := {x : ℤ | S.numericalFrobenius - x ∉ S.intSubmonoid}
  nonempty' := ⟨0, by simpa using numericalFrobenius_notMem_intSubmonoid hS⟩
  add_mem' {x} hx {s} hs hmem := by
    obtain ⟨t, htS, ht⟩ := mem_intSubmonoid_iff.mp hmem
    apply hx
    refine mem_intSubmonoid_iff.mpr ⟨t + s, S.add_mem htS hs, ?_⟩
    push_cast
    linarith
  exists_add_subset' := by
    refine ⟨S.numericalConductor, mem_of_numericalConductor_le hS le_rfl, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := nonneg_of_numericalFrobenius_sub_notMem hS hx
    have hnonneg : 0 ≤ (S.numericalConductor : ℤ) + x := by omega
    have hge : S.numericalConductor ≤ ((S.numericalConductor : ℤ) + x).toNat := by omega
    exact ⟨((S.numericalConductor : ℤ) + x).toNat, mem_of_numericalConductor_le hS hge,
      (Int.toNat_of_nonneg hnonneg).symm⟩

/-- Definitional unfolding of `AddSubmonoid.canonicalRelativeIdeal`. -/
theorem canonicalRelativeIdeal_def (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (canonicalRelativeIdeal S hS : Set ℤ) =
      {x : ℤ | S.numericalFrobenius - x ∉ S.intSubmonoid} := rfl

/-- Membership in `canonicalRelativeIdeal S hS` holds if and only if
`S.numericalFrobenius - x ∉ S.intSubmonoid`. -/
@[simp, grind =]
theorem mem_canonicalRelativeIdeal_iff {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup}
    {x : ℤ} :
    x ∈ canonicalRelativeIdeal S hS ↔ S.numericalFrobenius - x ∉ S.intSubmonoid := Iff.rfl

/-- Alternative characterization of `canonicalRelativeIdeal S hS` as
`{F(S) - z | z ∉ S.intSubmonoid}`. -/
theorem mem_canonicalRelativeIdeal_iff_exists {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup}
    {x : ℤ} :
    x ∈ canonicalRelativeIdeal S hS ↔
      ∃ z : ℤ, z ∉ S.intSubmonoid ∧ S.numericalFrobenius - z = x := by
  refine ⟨fun hx ↦ ⟨S.numericalFrobenius - x, hx, by ring⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

/-- The minimum element of `canonicalRelativeIdeal S hS` is `0`. -/
@[simp]
theorem minElem_canonicalRelativeIdeal (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (canonicalRelativeIdeal S hS).minElem = 0 := by
  symm
  refine NumericalRelativeIdeal.eq_minElem
    (by simpa using numericalFrobenius_notMem_intSubmonoid hS)
    fun x hx ↦ nonneg_of_numericalFrobenius_sub_notMem hS hx

/-- The canonical relative ideal `canonicalRelativeIdeal S hS` is always normalized. -/
theorem isNormalized_canonicalRelativeIdeal (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (canonicalRelativeIdeal S hS).IsNormalized :=
  minElem_canonicalRelativeIdeal S hS

/-- The `a`-shifted canonical relative ideal `K_a(S) := a + K(S)`. -/
def shiftedCanonicalRelativeIdeal (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (a : ℤ) :
    NumericalRelativeIdeal S :=
  NumericalRelativeIdeal.translate hS a (canonicalRelativeIdeal S hS)

/-- Definitional unfolding of `AddSubmonoid.shiftedCanonicalRelativeIdeal`. -/
theorem shiftedCanonicalRelativeIdeal_def (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (a : ℤ) :
    shiftedCanonicalRelativeIdeal S hS a =
      NumericalRelativeIdeal.translate hS a (canonicalRelativeIdeal S hS) := rfl

/-- Membership in `shiftedCanonicalRelativeIdeal S hS a` holds if and only if
`S.numericalFrobenius + a - x ∉ S.intSubmonoid`. -/
@[simp, grind =]
theorem mem_shiftedCanonicalRelativeIdeal_iff {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup}
    {a x : ℤ} :
    x ∈ shiftedCanonicalRelativeIdeal S hS a ↔
      S.numericalFrobenius + a - x ∉ S.intSubmonoid := by
  rw [shiftedCanonicalRelativeIdeal_def, NumericalRelativeIdeal.mem_translate_iff,
    mem_canonicalRelativeIdeal_iff]
  have hsub : S.numericalFrobenius - (x - a) = S.numericalFrobenius + a - x := by ring
  rw [hsub]

/-- Integer duality characterization of symmetric numerical semigroups: `S` is symmetric if and
only if for every `z : ℤ`, `z ∈ S.intSubmonoid ↔ S.numericalFrobenius - z ∉ S.intSubmonoid`. -/
theorem isSymmetricNumerical_iff_forall_mem_intSubmonoid_iff_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      ∀ z : ℤ, z ∈ S.intSubmonoid ↔ S.numericalFrobenius - z ∉ S.intSubmonoid := by
  rw [isSymmetricNumerical_iff_forall_mem_iff_notMem hS]
  have hF1 := numericalFrobenius_add_one S
  constructor
  · intro h z
    by_cases hz0 : z < 0
    · have hge : (S.numericalConductor : ℤ) ≤ S.numericalFrobenius - z := by omega
      have hsub : S.numericalFrobenius - z ∈ S.intSubmonoid :=
        mem_intSubmonoid_iff_nonneg_and_toNat.mpr
          ⟨by omega, mem_of_numericalConductor_le hS (by omega)⟩
      have hz_not : z ∉ S.intSubmonoid := fun hz ↦
        absurd (mem_intSubmonoid_iff_nonneg_and_toNat.mp hz).1 (not_le.mpr hz0)
      exact ⟨fun hmem ↦ (hz_not hmem).elim, fun hnot ↦ (hnot hsub).elim⟩
    · by_cases hzc : (S.numericalConductor : ℤ) ≤ z
      · have hz_mem : z ∈ S.intSubmonoid := mem_intSubmonoid_iff_nonneg_and_toNat.mpr
          ⟨by omega, mem_of_numericalConductor_le hS (by omega)⟩
        have hlt : S.numericalFrobenius - z < 0 := by omega
        have hsub_not : S.numericalFrobenius - z ∉ S.intSubmonoid := fun hmem ↦
          absurd (mem_intSubmonoid_iff_nonneg_and_toNat.mp hmem).1 (not_le.mpr hlt)
        exact ⟨fun _ ↦ hsub_not, fun _ ↦ hz_mem⟩
      · have hn_lt : z.toNat < S.numericalConductor := by omega
        have hn := h z.toNat hn_lt
        have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (not_lt.mp hz0)
        have hsub_eq : S.numericalFrobenius - z = ((S.numericalConductor - 1 - z.toNat : ℕ) : ℤ) :=
          by omega
        rw [mem_intSubmonoid_iff_nonneg_and_toNat, mem_intSubmonoid_iff_nonneg_and_toNat]
        simp only [not_lt.mp hz0, true_and, hsub_eq, Int.natCast_nonneg, Int.toNat_natCast]
        exact hn
  · intro h n hn
    have hz := h (n : ℤ)
    have hsub_eq : S.numericalFrobenius - (n : ℤ) = ((S.numericalConductor - 1 - n : ℕ) : ℤ) := by
      omega
    rw [mem_intSubmonoid_iff_nonneg_and_toNat, mem_intSubmonoid_iff_nonneg_and_toNat] at hz
    simpa [hsub_eq] using hz

/-- Exclusive-or integer duality characterization of symmetric numerical semigroups: `S` is
symmetric if and only if for every `z : ℤ`, exactly one of `z` and `F(S) - z` lies in
`S.intSubmonoid`. -/
theorem isSymmetricNumerical_iff_forall_int_xor {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      ∀ z : ℤ, Xor (z ∈ S.intSubmonoid) (S.numericalFrobenius - z ∈ S.intSubmonoid) := by
  rw [isSymmetricNumerical_iff_forall_mem_intSubmonoid_iff_notMem hS]
  refine forall_congr' fun z ↦ ?_
  by_cases h1 : z ∈ S.intSubmonoid <;>
    by_cases h2 : S.numericalFrobenius - z ∈ S.intSubmonoid <;>
    simp [Xor, h1, h2]

/-- The canonical relative ideal `canonicalRelativeIdeal S hS` coincides with `toRelativeIdeal S`
if and only if `S` is symmetric. -/
theorem canonicalRelativeIdeal_eq_toRelativeIdeal_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    canonicalRelativeIdeal S hS = NumericalRelativeIdeal.toRelativeIdeal S ↔
      S.IsSymmetricNumerical := by
  rw [NumericalRelativeIdeal.ext_iff,
    isSymmetricNumerical_iff_forall_mem_intSubmonoid_iff_notMem hS]
  refine forall_congr' fun x ↦ ?_
  simp [iff_comm]

/-- Dividing `canonicalRelativeIdeal S hS` by `toRelativeIdeal S` returns
`canonicalRelativeIdeal S hS`. -/
theorem canonicalRelativeIdeal_sub_toRelativeIdeal (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    canonicalRelativeIdeal S hS - NumericalRelativeIdeal.toRelativeIdeal S =
      canonicalRelativeIdeal S hS :=
  NumericalRelativeIdeal.colon_toRelativeIdeal _

/-- The endomorphism ring (self-colon) of `canonicalRelativeIdeal S hS` is `toRelativeIdeal S`.
-/
theorem canonicalRelativeIdeal_sub_self (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    canonicalRelativeIdeal S hS - canonicalRelativeIdeal S hS =
      NumericalRelativeIdeal.toRelativeIdeal S := by
  ext z
  simp only [NumericalRelativeIdeal.mem_sub_iff, mem_canonicalRelativeIdeal_iff,
    NumericalRelativeIdeal.mem_toRelativeIdeal_iff]
  constructor
  · intro hz
    by_contra hz_not
    have hk : S.numericalFrobenius - z ∈ canonicalRelativeIdeal S hS := by
      rw [mem_canonicalRelativeIdeal_iff]
      simpa using hz_not
    have hF := hz (S.numericalFrobenius - z) hk
    have hsum : z + (S.numericalFrobenius - z) = S.numericalFrobenius := by ring
    rw [hsum] at hF
    apply hF
    simp
  · intro hz k hk
    rw [add_comm]
    exact (canonicalRelativeIdeal S hS).add_mem_of_mem_intSubmonoid hk hz

/-- **Universal canonical reflexivity**: every relative ideal `I` of a numerical semigroup `S`
satisfies `K(S) - (K(S) - I) = I`. -/
theorem canonicalRelativeIdeal_sub_sub_cancel (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (I : NumericalRelativeIdeal S) :
    canonicalRelativeIdeal S hS - (canonicalRelativeIdeal S hS - I) = I := by
  apply le_antisymm _ (NumericalRelativeIdeal.le_colon_colon _ _)
  intro y hy
  by_contra hy_not
  have hz_mem : S.numericalFrobenius - y ∈ canonicalRelativeIdeal S hS - I := by
    rw [NumericalRelativeIdeal.mem_sub_iff]
    intro x hx hmem
    have hdiff : S.numericalFrobenius - (S.numericalFrobenius - y + x) = y - x := by ring
    rw [hdiff] at hmem
    obtain ⟨s, hsS, hs⟩ := mem_intSubmonoid_iff.mp hmem
    apply hy_not
    have hy_eq : y = x + (s : ℤ) := by linarith
    rw [hy_eq]
    exact I.add_mem hx hsS
  have hF := (NumericalRelativeIdeal.mem_sub_iff.mp hy) (S.numericalFrobenius - y) hz_mem
  rw [mem_canonicalRelativeIdeal_iff] at hF
  have hsum : y + (S.numericalFrobenius - y) = S.numericalFrobenius := by ring
  rw [hsum] at hF
  apply hF
  simp

end CanonicalRelativeIdeal

section WitnessesAndErrata

private lemma mem_closure_five_six_eight {n : ℕ} :
    n ∈ closure ({5, 6, 8} : Set ℕ) ↔ n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ 10 ≤ n := by
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl)
      (fun _ _ _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | rfl | rfl | hx <;>
        rcases hy with rfl | rfl | rfl | rfl | hy <;> omega
  · rintro (rfl | rfl | rfl | rfl | hge)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · have h5 : (5 : ℕ) ∈ closure ({5, 6, 8} : Set ℕ) := subset_closure (by simp)
      have h6 : (6 : ℕ) ∈ closure ({5, 6, 8} : Set ℕ) := subset_closure (by simp)
      have h8 : (8 : ℕ) ∈ closure ({5, 6, 8} : Set ℕ) := subset_closure (by simp)
      have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hmod with h0 | h1 | h2 | h3 | h4
      · have h_eq : n = (n / 5) • 5 := by simp [smul_eq_mul]; omega
        rw [h_eq]; exact nsmul_mem h5 _
      · have h_eq : n = ((n - 6) / 5) • 5 + 6 := by simp [smul_eq_mul]; omega
        rw [h_eq]; exact add_mem (nsmul_mem h5 _) h6
      · have h_eq : n = ((n - 12) / 5) • 5 + 2 • 6 := by simp [smul_eq_mul]; omega
        rw [h_eq]; exact add_mem (nsmul_mem h5 _) (nsmul_mem h6 2)
      · have h_eq : n = ((n - 8) / 5) • 5 + 8 := by simp [smul_eq_mul]; omega
        rw [h_eq]; exact add_mem (nsmul_mem h5 _) h8
      · have h_eq : n = ((n - 14) / 5) • 5 + 6 + 8 := by simp [smul_eq_mul]; omega
        rw [h_eq]; exact add_mem (add_mem (nsmul_mem h5 _) h6) h8

/-- The symmetric numerical semigroup `⟨2, 3⟩` equals its own canonical relative ideal. -/
theorem canonicalRelativeIdeal_closure_two_three_eq :
    canonicalRelativeIdeal (closure ({2, 3} : Set ℕ))
        ((isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)) =
      NumericalRelativeIdeal.toRelativeIdeal (closure ({2, 3} : Set ℕ)) := by
  rw [canonicalRelativeIdeal_eq_toRelativeIdeal_iff]
  simpa using isSymmetricNumerical_closure_two_odd 1

/-- The submonoid `⟨5, 6, 8⟩ ≤ ℕ` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_five_six_eight :
    (closure ({5, 6, 8} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨10, fun _ hn ↦ mem_closure_five_six_eight.mpr (by omega)⟩

private lemma numericalFrobenius_closure_five_six_eight :
    (closure ({5, 6, 8} : Set ℕ)).numericalFrobenius = 9 := by
  change (closure ({5, 6, 8} : Set ℕ)).numericalFrobenius = (9 : ℕ)
  rw [numericalFrobenius_eq_natCast_iff, mem_closure_five_six_eight]
  exact ⟨by omega, fun k hk ↦ mem_closure_five_six_eight.mpr (by omega)⟩

private lemma numericalConductor_closure_five_six_eight :
    (closure ({5, 6, 8} : Set ℕ)).numericalConductor = 10 := by
  have h1 := numericalFrobenius_add_one (closure ({5, 6, 8} : Set ℕ))
  rw [numericalFrobenius_closure_five_six_eight] at h1
  omega

private lemma numericalGenus_closure_five_six_eight :
    (closure ({5, 6, 8} : Set ℕ)).numericalGenus = 6 := by
  have hgaps : (closure ({5, 6, 8} : Set ℕ)).numericalGaps = {1, 2, 3, 4, 7, 9} := by
    ext n
    simp only [mem_numericalGaps, mem_closure_five_six_eight, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [numericalGenus_def, hgaps]
  norm_num

/-- The numerical semigroup `⟨5, 6, 8⟩` is not symmetric (`c = 10 < 12 = 2 δ`). -/
theorem not_isSymmetricNumerical_closure_five_six_eight :
    ¬ (closure ({5, 6, 8} : Set ℕ)).IsSymmetricNumerical := by
  rw [isSymmetricNumerical_iff, numericalConductor_closure_five_six_eight,
    numericalGenus_closure_five_six_eight]
  omega

/-- The canonical relative ideal of `⟨5, 6, 8⟩` is generated by `{0, 2}`. -/
theorem canonicalRelativeIdeal_closure_five_six_eight_eq :
    canonicalRelativeIdeal (closure ({5, 6, 8} : Set ℕ))
        isNumericalSemigroup_closure_five_six_eight =
      NumericalRelativeIdeal.span isNumericalSemigroup_closure_five_six_eight {0, 2}
        (by simp) := by
  ext x
  rw [mem_canonicalRelativeIdeal_iff, NumericalRelativeIdeal.mem_span_iff,
    numericalFrobenius_closure_five_six_eight, mem_intSubmonoid_iff_nonneg_and_toNat,
    mem_closure_five_six_eight]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hx0 : 0 ≤ x := nonneg_of_numericalFrobenius_sub_notMem
      isNumericalSemigroup_closure_five_six_eight (by
        rw [numericalFrobenius_closure_five_six_eight, mem_intSubmonoid_iff_nonneg_and_toNat,
          mem_closure_five_six_eight]
        exact hx)
    by_cases hx10 : 10 ≤ x
    · refine ⟨0, Or.inl rfl, x.toNat, mem_closure_five_six_eight.mpr (by omega), ?_⟩
      rw [zero_add, Int.toNat_of_nonneg hx0]
    · have hx_cases : x = 0 ∨ x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
      rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, 0, zero_mem _, by simp⟩
      · exact ⟨2, Or.inr rfl, 0, zero_mem _, by simp⟩
      · exact ⟨0, Or.inl rfl, 5, mem_closure_five_six_eight.mpr (by omega), by simp⟩
      · exact ⟨0, Or.inl rfl, 6, mem_closure_five_six_eight.mpr (by omega), by simp⟩
      · exact ⟨2, Or.inr rfl, 5, mem_closure_five_six_eight.mpr (by omega), by norm_num⟩
      · exact ⟨0, Or.inl rfl, 8, mem_closure_five_six_eight.mpr (by omega), by simp⟩
  · rintro ⟨a, (rfl | rfl), s, hs, rfl⟩ <;> rw [mem_closure_five_six_eight] at hs <;> omega

/-- The canonical relative ideal `K(⟨5, 6, 8⟩)` is not `⟨5, 6, 8⟩`-reflexive, whereas universal
canonical reflexivity `K(S) - (K(S) - I) = I` holds for every relative ideal `I`. -/
theorem not_isSReflexive_canonicalRelativeIdeal_closure_five_six_eight :
    ¬ (canonicalRelativeIdeal (closure ({5, 6, 8} : Set ℕ))
        isNumericalSemigroup_closure_five_six_eight).IsSReflexive := by
  intro hrefl
  have h4_mem : (4 : ℤ) ∈ (canonicalRelativeIdeal (closure ({5, 6, 8} : Set ℕ))
      isNumericalSemigroup_closure_five_six_eight).sDual.sDual := by
    rw [NumericalRelativeIdeal.mem_sDual_iff]
    intro z hz
    rw [NumericalRelativeIdeal.mem_sDual_iff] at hz
    have hz0 := hz 0 (by simp [canonicalRelativeIdeal_closure_five_six_eight_eq])
    have hz2 := hz 2 (by simp [canonicalRelativeIdeal_closure_five_six_eight_eq])
    rw [mem_intSubmonoid_iff_nonneg_and_toNat, mem_closure_five_six_eight] at hz0 hz2 ⊢
    omega
  have h4_in : (4 : ℤ) ∈ canonicalRelativeIdeal (closure ({5, 6, 8} : Set ℕ))
      isNumericalSemigroup_closure_five_six_eight := by
    rw [NumericalRelativeIdeal.isSReflexive_def] at hrefl
    rwa [hrefl]
  rw [mem_canonicalRelativeIdeal_iff, numericalFrobenius_closure_five_six_eight,
    mem_intSubmonoid_iff_nonneg_and_toNat, mem_closure_five_six_eight] at h4_in
  exact h4_in (by omega)

/-- Sharpness of the numerical-semigroup hypothesis for translation: for the non-numerical
submonoid `S = closure {2}`, no relative ideal of `S` has carrier equal to the `1`-translate
`{z : ℤ | z - 1 ∈ toRelativeIdeal S}`. -/
theorem not_exists_translate_closure_two :
    ¬ ∃ J : NumericalRelativeIdeal (closure ({2} : Set ℕ)),
        ∀ z : ℤ, z ∈ J ↔
          z - 1 ∈ NumericalRelativeIdeal.toRelativeIdeal (closure ({2} : Set ℕ)) := by
  rintro ⟨J, hJ⟩
  have h1 : (1 : ℤ) ∈ J := (hJ 1).mpr (by simp)
  obtain ⟨a, haS, ha⟩ := J.exists_add_subset
  obtain ⟨s, hsS, hs⟩ := ha 1 h1
  rw [mem_closure_singleton] at haS hsS
  obtain ⟨ka, rfl⟩ := haS
  obtain ⟨ks, rfl⟩ := hsS
  simp only [smul_eq_mul] at hs
  omega

end WitnessesAndErrata

end

end AddSubmonoid
