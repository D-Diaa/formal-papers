module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.FieldTheory.Kummer.IntermediateField

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Kummer Radicand Subgroups, Galois Adjunction, and Maximal Kummer Extensions

This module builds directly on `TauCeti.kummerField` (`TauCeti.FieldTheory.Kummer.Degree` and
`TauCeti.FieldTheory.Kummer.IntermediateField`), `TauCeti.powerSubgroup`
(`TauCeti.Algebra.Group.PowerClassGroup.Basic`), and `TauCeti.maximalAbelianExtension`
(`TauCeti.FieldTheory.Galois.Abelian.Maximal`) to develop the subgroup and subextension lattice of
Kummer theory:

1. **Extension and intermediate radicand subgroups**:
   `PaperLib.Algebra.kummerRadicandSubgroup K E n` and
   `PaperLib.IntermediateField.radicandSubgroup n L` consisting of base units `a : Kˣ` that become
   `n`-th powers in `E` or `L`, together with `PaperLib.IntermediateField.IsKummerSubextension`
   and the maximal exponent-`n` Kummer extension `PaperLib.IntermediateField.maxKummerField K E n`.
2. **Basic functorial, boundary, intersection, and exponent-divisibility laws**: inclusion of the
   base `n`-th power subgroup `TauCeti.powerSubgroup Kˣ n`, boundary evaluations at `K`, `⊥`, `⊤`,
   `n = 0`, and `n = 1`, monotonicity, exact binary and nonempty-family intersection preservation
   under `HasEnoughRootsOfUnity K n`, collapse of `TauCeti.kummerField` at exponent `1` and on
   `TauCeti.powerSubgroup Kˣ n` and `⊥`, and divisibility scaling `d ∣ n`.
3. **Galois adjunction, composita, and maximal Kummer extensions**: the Galois adjunction
   `TauCeti.kummerField E n Δ ≤ L ↔ Δ ≤ PaperLib.IntermediateField.radicandSubgroup n L` under
   radical availability, the packaged `GaloisConnection` (in particular over separably closed
   ambient extensions), unconditional absorption of `TauCeti.powerSubgroup Kˣ n`, binary and
   indexed join (compositum) preservation, closure of `IsKummerSubextension`, abelian Galois and
   exponent-`n` properties of `maxKummerField` inside `TauCeti.maximalAbelianExtension`, and
   domain-authentic separation witnesses over `ℚ` inside `AlgebraicClosure ℚ`.

## Main declarations

* `PaperLib.Algebra.kummerRadicandSubgroup`, `PaperLib.IntermediateField.radicandSubgroup`: the
  subgroup of `Kˣ` consisting of base units that become `n`-th powers in `E` or in an
  intermediate field `L`.
* `PaperLib.IntermediateField.IsKummerSubextension`, `PaperLib.IntermediateField.maxKummerField`:
  the predicate for intermediate fields of the form `TauCeti.kummerField E n Δ` and the maximal
  exponent-`n` Kummer extension `TauCeti.kummerField E n ⊤`.
* `PaperLib.IntermediateField.radicandSubgroup_inf`,
  `PaperLib.IntermediateField.radicandSubgroup_iInf`,
  `PaperLib.IntermediateField.kummerField_powerSubgroup`,
  `PaperLib.IntermediateField.kummerField_le_of_dvd`: exact intersection laws for radicand
  subgroups, triviality on `n`-th powers, and divisibility scaling.
* `PaperLib.IntermediateField.kummerField_le_iff_le_radicandSubgroup`,
  `PaperLib.IntermediateField.kummerGaloisConnection`,
  `PaperLib.IntermediateField.kummerGaloisConnection_of_isSepClosed`: the Kummer Galois adjunction.
* `PaperLib.IntermediateField.kummerField_sup_powerSubgroup`,
  `PaperLib.IntermediateField.kummerField_sup`, `PaperLib.IntermediateField.kummerField_iSup`,
  `PaperLib.IntermediateField.IsKummerSubextension.sup`: absorption of base `n`-th powers and
  preservation of composita.
* `PaperLib.IntermediateField.isAbelianGalois_maxKummerField`,
  `PaperLib.IntermediateField.exponent_algEquiv_maxKummerField_dvd`,
  `PaperLib.IntermediateField.maxKummerField_le_maximalAbelianExtension`,
  `PaperLib.IntermediateField.bot_lt_kummerField_two_zpowers_two_and_lt_maxKummerField_rat`,
  `PaperLib.IntermediateField.exists_isKummerSubextension_two_and_ne_bot_rat`,
  `PaperLib.IntermediateField.exists_not_isKummerSubextension_two_rat`: structural properties of
  the maximal Kummer extension and separation witnesses over `ℚ`.
-/

public section

namespace PaperLib

open _root_.Polynomial _root_.IntermediateField

/-! ### 1. Definitions: Radicand Subgroups, Kummer Subextensions, and Maximal Kummer Fields -/

namespace Algebra

section Defs

variable (K E : Type*) [Field K] [Field E] [Algebra K E] (n : ℕ)

/-- The **extension Kummer radicand subgroup** `Rad_n(E / K)` of `Kˣ`: the subgroup of base units
whose image in `Eˣ` is an `n`-th power. -/
def kummerRadicandSubgroup : Subgroup Kˣ :=
  (TauCeti.powerSubgroup Eˣ n).comap (Units.map (algebraMap K E).toMonoidHom)

/-- Definitional unfolding of `PaperLib.Algebra.kummerRadicandSubgroup`. -/
theorem kummerRadicandSubgroup_def :
    kummerRadicandSubgroup K E n =
      (TauCeti.powerSubgroup Eˣ n).comap (Units.map (algebraMap K E).toMonoidHom) :=
  (rfl)

/-- `PaperLib.Algebra.kummerRadicandSubgroup` agrees with the preimage of
`(powMonoidHom n : Eˣ →* Eˣ).range` along `Units.map (algebraMap K E).toMonoidHom`, bridging
directly to `TauCeti.FieldTheory.Kummer.IntermediateField`. -/
theorem kummerRadicandSubgroup_eq_comap_range_powMonoidHom :
    kummerRadicandSubgroup K E n =
      (powMonoidHom n : Eˣ →* Eˣ).range.comap (Units.map (algebraMap K E).toMonoidHom) := by
  rw [kummerRadicandSubgroup_def, TauCeti.powerSubgroup_eq_range_powMonoidHom]

variable {K E n}

/-- A base unit `a : Kˣ` lies in `PaperLib.Algebra.kummerRadicandSubgroup K E n` if and only if
its image in `Eˣ` is an `n`-th power. -/
@[grind =]
theorem mem_kummerRadicandSubgroup_iff {a : Kˣ} :
    a ∈ kummerRadicandSubgroup K E n ↔
      ∃ u : Eˣ, u ^ n = Units.map (algebraMap K E).toMonoidHom a := by
  rw [kummerRadicandSubgroup_def, Subgroup.mem_comap, TauCeti.mem_powerSubgroup_iff]

/-- A base unit `a : Kˣ` lies in `PaperLib.Algebra.kummerRadicandSubgroup K E n` if and only if
there exists `x : E` satisfying `x ^ n = algebraMap K E a`. -/
theorem mem_kummerRadicandSubgroup_iff_exists_eq {a : Kˣ} :
    a ∈ kummerRadicandSubgroup K E n ↔ ∃ x : E, x ^ n = algebraMap K E a := by
  rw [mem_kummerRadicandSubgroup_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u : E), ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg (Units.val : Eˣ → E) hu
  · rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, Units.ext ?_⟩
      simpa using hx
    · have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hn] at hx
        exact (a.isUnit.map (algebraMap K E)).ne_zero hx.symm
      exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

/-- Every `n`-th power in `Kˣ` belongs to `PaperLib.Algebra.kummerRadicandSubgroup K E n`. -/
theorem powerSubgroup_le_kummerRadicandSubgroup :
    TauCeti.powerSubgroup Kˣ n ≤ kummerRadicandSubgroup K E n :=
  TauCeti.powerSubgroup_le_comap n (Units.map (algebraMap K E).toMonoidHom)

/-- For the trivial extension `K / K`, `PaperLib.Algebra.kummerRadicandSubgroup K K n` is
`(Kˣ)ⁿ`. -/
@[simp]
theorem kummerRadicandSubgroup_self :
    kummerRadicandSubgroup K K n = TauCeti.powerSubgroup Kˣ n := by
  ext a
  simp only [mem_kummerRadicandSubgroup_iff, TauCeti.mem_powerSubgroup_iff]
  exact exists_congr fun u ↦ by simp [_root_.Algebra.algebraMap_self]

/-- For exponent `0`, `Algebra.kummerRadicandSubgroup K E 0` is the trivial subgroup `⊥`. -/
@[simp]
theorem kummerRadicandSubgroup_zero :
    kummerRadicandSubgroup K E 0 = ⊥ := by
  ext a
  rw [mem_kummerRadicandSubgroup_iff, Subgroup.mem_bot]
  simp only [pow_zero, exists_const]
  refine ⟨fun h ↦ Units.map_injective (algebraMap K E).injective ?_, fun h ↦ by simp [h]⟩
  simpa using h.symm

/-- For exponent `1`, `Algebra.kummerRadicandSubgroup K E 1` is the full unit group `⊤`. -/
@[simp]
theorem kummerRadicandSubgroup_one :
    kummerRadicandSubgroup K E 1 = ⊤ := by
  ext a
  simp only [mem_kummerRadicandSubgroup_iff, pow_one, Subgroup.mem_top, iff_true]
  exact ⟨Units.map (algebraMap K E).toMonoidHom a, rfl⟩

end Defs

end Algebra

namespace IntermediateField

section Defs

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The **intermediate Kummer radicand subgroup** `PaperLib.IntermediateField.radicandSubgroup n L`
of `Kˣ` attached to an intermediate field `L` of `E / K`: the subgroup of base units that become
`n`-th powers in `L`. -/
def radicandSubgroup (n : ℕ) (L : IntermediateField K E) : Subgroup Kˣ :=
  Algebra.kummerRadicandSubgroup K L n

/-- Definitional unfolding of `PaperLib.IntermediateField.radicandSubgroup`. -/
theorem radicandSubgroup_def (n : ℕ) (L : IntermediateField K E) :
    radicandSubgroup n L = Algebra.kummerRadicandSubgroup K L n :=
  (rfl)

/-- `PaperLib.IntermediateField.radicandSubgroup n L` agrees with the preimage of
`(powMonoidHom n : Lˣ →* Lˣ).range` along `Units.map (algebraMap K L).toMonoidHom`, matching the
subgroup appearing in `TauCeti.finrank_kummerField_map` and `TauCeti.kummerField_inf_comap_eq`. -/
theorem radicandSubgroup_eq_comap_range_powMonoidHom (n : ℕ) (L : IntermediateField K E) :
    radicandSubgroup n L =
      (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom) :=
  Algebra.kummerRadicandSubgroup_eq_comap_range_powMonoidHom K L n

/-- Unit-level membership characterization for `PaperLib.IntermediateField.radicandSubgroup n L`.
-/
theorem mem_radicandSubgroup_iff_units {n : ℕ} {L : IntermediateField K E} {a : Kˣ} :
    a ∈ radicandSubgroup n L ↔
      ∃ u : Lˣ, u ^ n = Units.map (algebraMap K L).toMonoidHom a :=
  Algebra.mem_kummerRadicandSubgroup_iff

/-- A base unit `a : Kˣ` lies in `PaperLib.IntermediateField.radicandSubgroup n L` if and only if
some `x ∈ L` satisfies `x ^ n = algebraMap K E a`. -/
@[grind =]
theorem mem_radicandSubgroup_iff {n : ℕ} {L : IntermediateField K E} {a : Kˣ} :
    a ∈ radicandSubgroup n L ↔ ∃ x ∈ L, x ^ n = algebraMap K E a := by
  rw [radicandSubgroup_def, Algebra.mem_kummerRadicandSubgroup_iff_exists_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(y : E), y.2, ?_⟩, fun ⟨x, hxL, hx⟩ ↦ ⟨⟨x, hxL⟩, Subtype.ext ?_⟩⟩
  · simpa using congrArg (Subtype.val : L → E) hy
  · simpa using hx

/-- An intermediate field `L` of `E / K` is an **exponent-`n` Kummer subextension** if
`L = TauCeti.kummerField E n Δ` for some subgroup `Δ ≤ Kˣ`. -/
def IsKummerSubextension (n : ℕ) (L : IntermediateField K E) : Prop :=
  ∃ Δ : Subgroup Kˣ, L = TauCeti.kummerField E n Δ

/-- Definitional unfolding of `PaperLib.IntermediateField.IsKummerSubextension`. -/
theorem isKummerSubextension_def (n : ℕ) (L : IntermediateField K E) :
    IsKummerSubextension n L = ∃ Δ : Subgroup Kˣ, L = TauCeti.kummerField E n Δ :=
  (rfl)

/-- `PaperLib.IntermediateField.IsKummerSubextension n L` holds if and only if
`L = TauCeti.kummerField E n Δ` for some subgroup `Δ ≤ Kˣ`. -/
@[grind =]
theorem isKummerSubextension_iff {n : ℕ} {L : IntermediateField K E} :
    IsKummerSubextension n L ↔ ∃ Δ : Subgroup Kˣ, L = TauCeti.kummerField E n Δ :=
  (Iff.rfl)

variable (K E) in
/-- The **maximal exponent-`n` Kummer extension** `K((Kˣ)^{1/n})` inside `E`: the Kummer field
`TauCeti.kummerField E n ⊤` generated over `K` by all `n`-th roots in `E` of units of `K`. -/
def maxKummerField (n : ℕ) : IntermediateField K E :=
  TauCeti.kummerField E n ⊤

/-- Definitional unfolding of `PaperLib.IntermediateField.maxKummerField`. -/
theorem maxKummerField_def (n : ℕ) :
    maxKummerField K E n = TauCeti.kummerField E n ⊤ :=
  (rfl)

/-- Every `n`-th root in `E` of a unit `a : Kˣ` belongs to `maxKummerField K E n`. -/
theorem mem_maxKummerField_of_pow_eq {n : ℕ} {x : E} {a : Kˣ}
    (hx : x ^ n = algebraMap K E a) : x ∈ maxKummerField K E n :=
  TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_top a) hx

end Defs

/-! ### 2. Basic Calculus of Radicand Subgroups and Kummer Fields -/

section BasicCalculus

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Every `n`-th power in `Kˣ` lies in `radicandSubgroup n L`. -/
theorem powerSubgroup_le_radicandSubgroup (n : ℕ) (L : IntermediateField K E) :
    TauCeti.powerSubgroup Kˣ n ≤ radicandSubgroup n L :=
  Algebra.powerSubgroup_le_kummerRadicandSubgroup

/-- The radicand subgroup of the base field `⊥` is `(Kˣ)ⁿ`. -/
@[simp]
theorem radicandSubgroup_bot (n : ℕ) :
    radicandSubgroup n (⊥ : IntermediateField K E) = TauCeti.powerSubgroup Kˣ n := by
  refine le_antisymm (fun a ha ↦ ?_) (powerSubgroup_le_radicandSubgroup n ⊥)
  obtain ⟨x, hxbot, hx⟩ := mem_radicandSubgroup_iff.mp ha
  obtain ⟨c, rfl⟩ := _root_.IntermediateField.mem_bot.mp hxbot
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero] at hx
    have ha1 : a = 1 := Units.ext ((algebraMap K E).injective (by simpa using hx.symm))
    exact ha1 ▸ one_mem _
  · have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow hn] at hx
      exact (a.isUnit.map (algebraMap K E)).ne_zero hx.symm
    rw [TauCeti.mem_powerSubgroup_iff]
    refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
    exact (algebraMap K E).injective (by simpa [map_pow] using hx)

/-- The radicand subgroup of `⊤` agrees with `PaperLib.Algebra.kummerRadicandSubgroup K E n`. -/
@[simp]
theorem radicandSubgroup_top (n : ℕ) :
    radicandSubgroup n (⊤ : IntermediateField K E) = Algebra.kummerRadicandSubgroup K E n := by
  ext a
  rw [mem_radicandSubgroup_iff, Algebra.mem_kummerRadicandSubgroup_iff_exists_eq]
  simp

/-- For exponent `0`, `radicandSubgroup 0 L` is the trivial subgroup `⊥`. -/
@[simp]
theorem radicandSubgroup_zero (L : IntermediateField K E) :
    radicandSubgroup 0 L = ⊥ :=
  Algebra.kummerRadicandSubgroup_zero

/-- For exponent `1`, `radicandSubgroup 1 L` is the full unit group `⊤`. -/
@[simp]
theorem radicandSubgroup_one (L : IntermediateField K E) :
    radicandSubgroup 1 L = ⊤ :=
  Algebra.kummerRadicandSubgroup_one

/-- Monotonicity of `PaperLib.IntermediateField.radicandSubgroup`: an inclusion `L₁ ≤ L₂` of
intermediate fields induces `radicandSubgroup n L₁ ≤ radicandSubgroup n L₂`. -/
theorem radicandSubgroup_mono {n : ℕ} {L₁ L₂ : IntermediateField K E} (h : L₁ ≤ L₂) :
    radicandSubgroup n L₁ ≤ radicandSubgroup n L₂ := by
  intro a ha
  obtain ⟨x, hx, hpow⟩ := mem_radicandSubgroup_iff.mp ha
  exact mem_radicandSubgroup_iff.mpr ⟨x, h hx, hpow⟩

/-- For any family of intermediate fields `L : ι → IntermediateField K E`, the radicand subgroup
of the intersection is contained in the intersection of the radicand subgroups. -/
theorem radicandSubgroup_iInf_le {ι : Type*} (n : ℕ) (L : ι → IntermediateField K E) :
    radicandSubgroup n (⨅ i, L i) ≤ ⨅ i, radicandSubgroup n (L i) :=
  le_iInf fun i ↦ radicandSubgroup_mono (iInf_le L i)

/-- Over a field containing `n` distinct `n`-th roots of unity (`n ≠ 0`), `radicandSubgroup n`
commutes with binary intersections of intermediate fields. -/
theorem radicandSubgroup_inf {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (L₁ L₂ : IntermediateField K E) :
    radicandSubgroup n (L₁ ⊓ L₂) = radicandSubgroup n L₁ ⊓ radicandSubgroup n L₂ := by
  refine le_antisymm (le_inf (radicandSubgroup_mono inf_le_left)
    (radicandSubgroup_mono inf_le_right)) fun a ha ↦ ?_
  obtain ⟨x₁, hx₁L, hx₁⟩ := mem_radicandSubgroup_iff.mp ha.1
  obtain ⟨x₂, hx₂L, hx₂⟩ := mem_radicandSubgroup_iff.mp ha.2
  have hx₁L₂ : x₁ ∈ L₂ :=
    (L₂.exists_mem_pow_eq_iff_of_pow_eq hx₁).mp ⟨x₂, hx₂L, hx₂⟩
  exact mem_radicandSubgroup_iff.mpr ⟨x₁, ⟨hx₁L, hx₁L₂⟩, hx₁⟩

/-- Over a field containing `n` distinct `n`-th roots of unity (`n ≠ 0`), `radicandSubgroup n`
commutes with nonempty indexed intersections of intermediate fields. -/
theorem radicandSubgroup_iInf {ι : Type*} [Nonempty ι] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (L : ι → IntermediateField K E) :
    radicandSubgroup n (⨅ i, L i) = ⨅ i, radicandSubgroup n (L i) := by
  refine le_antisymm (radicandSubgroup_iInf_le n L) fun a ha ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀, _, hx₀⟩ := mem_radicandSubgroup_iff.mp (Subgroup.mem_iInf.mp ha i₀)
  refine mem_radicandSubgroup_iff.mpr ⟨x₀, ?_, hx₀⟩
  rw [← SetLike.mem_coe, _root_.IntermediateField.coe_iInf, Set.mem_iInter]
  intro i
  obtain ⟨x, hxL, hx⟩ := mem_radicandSubgroup_iff.mp (Subgroup.mem_iInf.mp ha i)
  exact ((L i).exists_mem_pow_eq_iff_of_pow_eq hx₀).mp ⟨x, hxL, hx⟩

/-- For exponent `1`, the Kummer field `TauCeti.kummerField E 1 Δ` is the base field `⊥`. -/
@[simp]
theorem kummerField_one (Δ : Subgroup Kˣ) :
    TauCeti.kummerField E 1 Δ = ⊥ :=
  eq_bot_iff.mpr <| TauCeti.kummerField_le_iff.mpr fun a _ x hx ↦ by
    rw [pow_one] at hx
    exact hx ▸ _root_.IntermediateField.algebraMap_mem ⊥ (a : K)

/-- Adjoining `n`-th roots of `n`-th powers in `Kˣ` yields the base field `⊥`. -/
@[simp]
theorem kummerField_powerSubgroup {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] :
    TauCeti.kummerField E n (TauCeti.powerSubgroup Kˣ n) = ⊥ :=
  eq_bot_iff.mpr <| TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ by
    obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff (G := Kˣ) n).mp ha
    exact (_root_.IntermediateField.exists_mem_pow_eq_iff_of_pow_eq
      (⊥ : IntermediateField K E) hx).mp
      ⟨algebraMap K E (c : K), _root_.IntermediateField.algebraMap_mem ⊥ (c : K),
        by simp [← map_pow]⟩

/-- The Kummer field of the trivial subgroup `⊥ ≤ Kˣ` is the base field `⊥`. -/
@[simp]
theorem kummerField_bot {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] :
    TauCeti.kummerField E n (⊥ : Subgroup Kˣ) = ⊥ :=
  eq_bot_iff.mpr <| (TauCeti.kummerField_mono (bot_le : ⊥ ≤ TauCeti.powerSubgroup Kˣ n)).trans_eq
    (kummerField_powerSubgroup (K := K) (E := E))

/-- **Divisibility scaling of Kummer fields**: if `d ∣ n`, then `K(Δ^{1/d}) ≤ K(Δ^{1/n})`. -/
theorem kummerField_le_of_dvd {d n : ℕ} (hdn : d ∣ n) (Δ : Subgroup Kˣ) :
    TauCeti.kummerField E d Δ ≤ TauCeti.kummerField E n Δ := by
  obtain ⟨k, rfl⟩ := hdn
  refine TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ ?_
  refine TauCeti.mem_kummerField_of_pow_eq (pow_mem ha k) ?_
  rw [pow_mul, hx, Units.val_pow_eq_pow_val, map_pow]

end BasicCalculus

/-! ### 3. Galois Adjunction, Composita, and Maximal Kummer Extensions -/

section PowerSubgroupAbsorption

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}

/-- **Unconditional absorption of `n`-th powers**: adjoining `TauCeti.powerSubgroup Kˣ n` to `Δ`
does not change the Kummer field `K(Δ^{1/n})`, without any root-of-unity or root-existence
assumption. -/
theorem kummerField_sup_powerSubgroup (Δ : Subgroup Kˣ) :
    TauCeti.kummerField E n (Δ ⊔ TauCeti.powerSubgroup Kˣ n) = TauCeti.kummerField E n Δ := by
  refine le_antisymm (TauCeti.kummerField_le_iff.mpr fun u hu x hx ↦ ?_)
    (TauCeti.kummerField_mono le_sup_left)
  rw [Subgroup.sup_eq_closure_mul] at hu
  obtain ⟨a, ha, p, hp, rfl⟩ : ∃ a ∈ Δ, ∃ p ∈ TauCeti.powerSubgroup Kˣ n, a * p = u := by
    refine Subgroup.closure_induction (p := fun w : Kˣ ↦ fun _ ↦
      ∃ a ∈ Δ, ∃ p ∈ TauCeti.powerSubgroup Kˣ n, a * p = w) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, p, hp, rfl⟩
      exact ⟨a, ha, p, hp, rfl⟩
    · exact ⟨1, one_mem Δ, 1, one_mem _, mul_one 1⟩
    · rintro _ _ _ _ ⟨a₁, ha₁, p₁, hp₁, rfl⟩ ⟨a₂, ha₂, p₂, hp₂, rfl⟩
      exact ⟨a₁ * a₂, mul_mem ha₁ ha₂, p₁ * p₂, mul_mem hp₁ hp₂,
        (mul_mul_mul_comm a₁ p₁ a₂ p₂).symm⟩
    · rintro _ _ ⟨a, ha, p, hp, rfl⟩
      exact ⟨a⁻¹, inv_mem ha, p⁻¹, inv_mem hp, (mul_inv a p).symm⟩
  obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff (G := Kˣ) n).mp hp
  have hc0 : algebraMap K E c ≠ 0 := (c.isUnit.map (algebraMap K E)).ne_zero
  have hdiv : (x / algebraMap K E c) ^ n = algebraMap K E a := by
    rw [div_pow, hx, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero n hc0)]
  have hmem : x / algebraMap K E c ∈ TauCeti.kummerField E n Δ :=
    TauCeti.mem_kummerField_of_pow_eq ha hdiv
  rw [← div_mul_cancel₀ x hc0]
  exact mul_mem hmem (_root_.IntermediateField.algebraMap_mem _ (c : K))

/-- Symmetric form of `PaperLib.IntermediateField.kummerField_sup_powerSubgroup`. -/
theorem kummerField_powerSubgroup_sup (Δ : Subgroup Kˣ) :
    TauCeti.kummerField E n (TauCeti.powerSubgroup Kˣ n ⊔ Δ) = TauCeti.kummerField E n Δ := by
  rw [sup_comm, kummerField_sup_powerSubgroup]

private lemma exists_pow_eq_of_mem_sup {Δ₁ Δ₂ : Subgroup Kˣ}
    (h₁ : ∀ a ∈ Δ₁, ∃ x : E, x ^ n = algebraMap K E a)
    (h₂ : ∀ a ∈ Δ₂, ∃ x : E, x ^ n = algebraMap K E a) :
    ∀ u ∈ Δ₁ ⊔ Δ₂, ∃ x : E, x ^ n = algebraMap K E u := by
  intro u hu
  rw [Subgroup.sup_eq_closure_mul] at hu
  refine Subgroup.closure_induction (p := fun w : Kˣ ↦ fun _ ↦ ∃ x : E, x ^ n = algebraMap K E w)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨x, hx⟩ := h₁ a ha
    obtain ⟨y, hy⟩ := h₂ b hb
    exact ⟨x * y, by rw [mul_pow, hx, hy, Units.val_mul, map_mul]⟩
  · exact ⟨1, by simp⟩
  · rintro a b _ _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [mul_pow, hx, hy, Units.val_mul, map_mul]⟩
  · rintro a _ ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [inv_pow, hx, Units.val_inv_eq_inv_val, map_inv₀]⟩

end PowerSubgroupAbsorption

section GaloisAdjunction

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **Galois adjunction of Kummer theory**: when `K` has enough `n`-th roots of unity and every
element of `Δ` admits an `n`-th root in `E`, `K(Δ^{1/n}) ≤ L` holds if and only if
`Δ ≤ PaperLib.IntermediateField.radicandSubgroup n L`. -/
theorem kummerField_le_iff_le_radicandSubgroup {Δ : Subgroup Kˣ} {L : _root_.IntermediateField K E}
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    TauCeti.kummerField E n Δ ≤ L ↔ Δ ≤ radicandSubgroup n L := by
  refine ⟨fun hL a ha ↦ ?_, fun hΔ ↦ TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hroots a ha
    exact mem_radicandSubgroup_iff.mpr ⟨x, hL (TauCeti.mem_kummerField_of_pow_eq ha hx), hx⟩
  · obtain ⟨y, hyL, hy⟩ := mem_radicandSubgroup_iff.mp (hΔ ha)
    exact (L.exists_mem_pow_eq_iff_of_pow_eq hx).mp ⟨y, hyL, hy⟩

/-- When every base unit `a : Kˣ` admits an `n`-th root in `E`, `TauCeti.kummerField E n` and
`PaperLib.IntermediateField.radicandSubgroup n` form a monotone `GaloisConnection`. -/
theorem kummerGaloisConnection (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a) :
    GaloisConnection (TauCeti.kummerField E n) (radicandSubgroup (K := K) (E := E) n) :=
  fun Δ _ ↦ kummerField_le_iff_le_radicandSubgroup (Δ := Δ) fun a _ ↦ hroots a

/-- Over a separably closed extension `E / K` (in particular `AlgebraicClosure K` or
`SeparableClosure K`), `TauCeti.kummerField E n` and
`PaperLib.IntermediateField.radicandSubgroup n` automatically form a `GaloisConnection`. -/
theorem kummerGaloisConnection_of_isSepClosed [IsSepClosed E] :
    GaloisConnection (TauCeti.kummerField E n) (radicandSubgroup (K := K) (E := E) n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : NeZero (n : K) := hζ.neZero'
  have : NeZero (n : E) := .nat_of_injective (algebraMap K E).injective
  exact kummerGaloisConnection fun a ↦ IsSepClosed.exists_pow_nat_eq (algebraMap K E a) n

/-- **Binary join (compositum) preservation for Kummer fields**: if every element of `Δ₁` and `Δ₂`
admits an `n`-th root in `E`, then `K((Δ₁ ⊔ Δ₂)^{1/n}) = K(Δ₁^{1/n}) ⊔ K(Δ₂^{1/n})`. -/
theorem kummerField_sup {Δ₁ Δ₂ : Subgroup Kˣ}
    (h₁ : ∀ a ∈ Δ₁, ∃ x : E, x ^ n = algebraMap K E a)
    (h₂ : ∀ a ∈ Δ₂, ∃ x : E, x ^ n = algebraMap K E a) :
    TauCeti.kummerField E n (Δ₁ ⊔ Δ₂) =
      TauCeti.kummerField E n Δ₁ ⊔ TauCeti.kummerField E n Δ₂ := by
  refine le_antisymm ?_
    (sup_le (TauCeti.kummerField_mono le_sup_left) (TauCeti.kummerField_mono le_sup_right))
  rw [kummerField_le_iff_le_radicandSubgroup (exists_pow_eq_of_mem_sup h₁ h₂)]
  exact sup_le
    (((kummerField_le_iff_le_radicandSubgroup h₁).mp le_rfl).trans
      (radicandSubgroup_mono le_sup_left))
    (((kummerField_le_iff_le_radicandSubgroup h₂).mp le_rfl).trans
      (radicandSubgroup_mono le_sup_right))

/-- **Indexed join (compositum) preservation for Kummer fields**: for any indexed family
`Δ : ι → Subgroup Kˣ` whose elements admit `n`-th roots in `E`,
`K((⨆ i, Δ i)^{1/n}) = ⨆ i, K((Δ i)^{1/n})`. -/
theorem kummerField_iSup {ι : Type*} {Δ : ι → Subgroup Kˣ}
    (hroots : ∀ i, ∀ a ∈ Δ i, ∃ x : E, x ^ n = algebraMap K E a) :
    TauCeti.kummerField E n (⨆ i, Δ i) = ⨆ i, TauCeti.kummerField E n (Δ i) := by
  have hsup_roots : ∀ u ∈ ⨆ i, Δ i, ∃ x : E, x ^ n = algebraMap K E u := by
    intro u hu
    rw [Subgroup.iSup_eq_closure] at hu
    refine Subgroup.closure_induction (p := fun w : Kˣ ↦ fun _ ↦
      ∃ x : E, x ^ n = algebraMap K E w) ?_ ?_ ?_ ?_ hu
    · intro a ha
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact hroots i a hi
    · exact ⟨1, by simp⟩
    · rintro a b _ _ ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x * y, by rw [mul_pow, hx, hy, Units.val_mul, map_mul]⟩
    · rintro a _ ⟨x, hx⟩
      exact ⟨x⁻¹, by rw [inv_pow, hx, Units.val_inv_eq_inv_val, map_inv₀]⟩
  refine le_antisymm ?_ (iSup_le fun i ↦ TauCeti.kummerField_mono (le_iSup Δ i))
  rw [kummerField_le_iff_le_radicandSubgroup hsup_roots]
  exact iSup_le fun i ↦
    ((kummerField_le_iff_le_radicandSubgroup (hroots i)).mp le_rfl).trans
      (radicandSubgroup_mono (le_iSup (fun j ↦ TauCeti.kummerField E n (Δ j)) i))

end GaloisAdjunction

section SubextensionsAndMaximal

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Every Kummer field `TauCeti.kummerField E n Δ` is an exponent-`n` Kummer subextension. -/
theorem isKummerSubextension_kummerField (n : ℕ) (Δ : Subgroup Kˣ) :
    IsKummerSubextension n (TauCeti.kummerField E n Δ) :=
  ⟨Δ, rfl⟩

/-- The maximal Kummer field `maxKummerField K E n` is an exponent-`n` Kummer subextension. -/
theorem isKummerSubextension_maxKummerField (n : ℕ) :
    IsKummerSubextension n (maxKummerField K E n) :=
  ⟨⊤, rfl⟩

/-- Over a field with enough `n`-th roots of unity (`n ≠ 0`), the base field `⊥` is an
exponent-`n` Kummer subextension. -/
theorem isKummerSubextension_bot {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] :
    IsKummerSubextension n (⊥ : _root_.IntermediateField K E) :=
  ⟨⊥, (kummerField_bot (K := K) (E := E) (n := n)).symm⟩

/-- Over a separably closed ambient extension `E / K`, the compositum of two exponent-`n` Kummer
subextensions is an exponent-`n` Kummer subextension. -/
theorem IsKummerSubextension.sup {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] [IsSepClosed E]
    {L₁ L₂ : _root_.IntermediateField K E} (h₁ : IsKummerSubextension n L₁)
    (h₂ : IsKummerSubextension n L₂) :
    IsKummerSubextension n (L₁ ⊔ L₂) := by
  obtain ⟨Δ₁, rfl⟩ := h₁
  obtain ⟨Δ₂, rfl⟩ := h₂
  exact ⟨Δ₁ ⊔ Δ₂, (kummerGaloisConnection_of_isSepClosed (K := K) (E := E) (n := n)).l_sup.symm⟩

/-- Every Kummer field `TauCeti.kummerField E n Δ` is contained in `maxKummerField K E n`. -/
theorem kummerField_le_maxKummerField (n : ℕ) (Δ : Subgroup Kˣ) :
    TauCeti.kummerField E n Δ ≤ maxKummerField K E n :=
  TauCeti.kummerField_mono le_top

/-- Every exponent-`n` Kummer subextension is contained in `maxKummerField K E n`. -/
theorem le_maxKummerField_of_isKummerSubextension {n : ℕ} {L : _root_.IntermediateField K E}
    (hL : IsKummerSubextension n L) :
    L ≤ maxKummerField K E n := by
  obtain ⟨Δ, rfl⟩ := hL
  exact kummerField_le_maxKummerField n Δ

/-- **The maximal exponent-`n` Kummer extension is abelian Galois over `K`** when `K` contains the
`n`-th roots of unity. -/
instance isAbelianGalois_maxKummerField (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    IsAbelianGalois K (maxKummerField K E n) := by
  rw [maxKummerField_def]
  infer_instance

/-- **The Galois group of `maxKummerField K E n` over `K` has exponent dividing `n`.** -/
theorem exponent_algEquiv_maxKummerField_dvd (n : ℕ) [HasEnoughRootsOfUnity K n] :
    Monoid.exponent (maxKummerField K E n ≃ₐ[K] maxKummerField K E n) ∣ n := by
  rw [maxKummerField_def]
  exact TauCeti.exponent_algEquiv_kummerField_dvd

/-- **The maximal exponent-`n` Kummer extension lies inside `TauCeti.maximalAbelianExtension`** when
`K` has enough `n`-th roots of unity (`n ≠ 0`). -/
theorem maxKummerField_le_maximalAbelianExtension (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    maxKummerField K E n ≤ TauCeti.maximalAbelianExtension K E :=
  _root_.IntermediateField.le_maximalAbelianExtension (maxKummerField K E n)

end SubextensionsAndMaximal

/-! ### 4. Separation and Non-Vacuity Witnesses over `ℚ` -/

section RationalWitnesses

open scoped PaperLib.HasEnoughRootsOfUnity

private lemma irreducible_X_cube_sub_two_rat : Irreducible ((X : ℚ[X]) ^ 3 - C 2) := by
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_three fun b hb ↦ ?_
  have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hnum_eq : b.num ^ 3 = 2 * (b.den : ℤ) ^ 3 := by
    have hq : (b.num : ℚ) ^ 3 = 2 * (b.den : ℚ) ^ 3 := by
      calc (b.num : ℚ) ^ 3 = ((b.num : ℚ) / b.den) ^ 3 * (b.den : ℚ) ^ 3 := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hden)]
        _ = 2 * (b.den : ℚ) ^ 3 := by rw [Rat.num_div_den, hb]
    exact_mod_cast hq
  have hdvd_num : (2 : ℤ) ∣ b.num := Prime.dvd_of_dvd_pow Int.prime_two ⟨(b.den : ℤ) ^ 3, hnum_eq⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hdvd_den_pow : (2 : ℤ) ∣ (b.den : ℤ) ^ 3 := by
    refine ⟨2 * k ^ 3, ?_⟩
    have h2 : (2 : ℤ) * (b.den : ℤ) ^ 3 = 2 * (2 * (2 * k ^ 3)) := by
      rw [← hnum_eq, hk]
      ring
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
  have hdvd_den : (2 : ℤ) ∣ (b.den : ℤ) := Prime.dvd_of_dvd_pow Int.prime_two hdvd_den_pow
  have h1 : (2 : ℕ) ∣ b.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
  have h2 : (2 : ℕ) ∣ b.den := Int.natCast_dvd_natCast.mp hdvd_den
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h1 h2 b.reduced

/-- **Strict intermediate Kummer chain over `ℚ` at `n = 2`**: inside `AlgebraicClosure ℚ`, the
quadratic Kummer field generated by `⟨2⟩ ≤ ℚˣ` sits strictly between `ℚ` and the maximal
exponent-`2` Kummer field `maxKummerField ℚ (AlgebraicClosure ℚ) 2`. -/
theorem bot_lt_kummerField_two_zpowers_two_and_lt_maxKummerField_rat :
    (⊥ : _root_.IntermediateField ℚ (AlgebraicClosure ℚ)) <
        TauCeti.kummerField (AlgebraicClosure ℚ) 2
          (Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))) ∧
      TauCeti.kummerField (AlgebraicClosure ℚ) 2
          (Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))) <
        maxKummerField ℚ (AlgebraicClosure ℚ) 2 := by
  set u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  obtain ⟨r2, hr2⟩ := IsSepClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) 2
  obtain ⟨r3, hr3⟩ := IsSepClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) 2
  have hr2_mem : r2 ∈ TauCeti.kummerField (AlgebraicClosure ℚ) 2 (Subgroup.zpowers u2) :=
    TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u2) (by simpa [u2] using hr2)
  have hr2_not_bot : r2 ∉ (⊥ : _root_.IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro hbot
    obtain ⟨q, hq⟩ := _root_.IntermediateField.mem_bot.mp hbot
    have hq2 : q ^ 2 = (2 : ℚ) := (algebraMap ℚ (AlgebraicClosure ℚ)).injective <| by
      simpa [← hq] using hr2
    exact (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨q, by rw [← sq, hq2]⟩
  have hlt1 : (⊥ : _root_.IntermediateField ℚ (AlgebraicClosure ℚ)) <
      TauCeti.kummerField (AlgebraicClosure ℚ) 2 (Subgroup.zpowers u2) :=
    lt_of_le_of_ne bot_le fun h ↦ hr2_not_bot (h ▸ hr2_mem)
  have hk_eq : TauCeti.kummerField (AlgebraicClosure ℚ) 2 (Subgroup.zpowers u2) = ℚ⟮r2⟯ := by
    refine le_antisymm (TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ ?_)
      (_root_.IntermediateField.adjoin_simple_le_iff.mpr hr2_mem)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hk_pow : (r2 ^ k) ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (u2 ^ k : ℚˣ) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr2]
      simp [u2]
    exact (_root_.IntermediateField.exists_mem_pow_eq_iff_of_pow_eq ℚ⟮r2⟯ hx).mp
      ⟨r2 ^ k, zpow_mem (_root_.IntermediateField.mem_adjoin_simple_self ℚ r2) k, hk_pow⟩
  let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  have hr3_mem_top : r3 ∈ maxKummerField ℚ (AlgebraicClosure ℚ) 2 :=
    mem_maxKummerField_of_pow_eq (a := u3) (by simpa [u3] using hr3)
  refine ⟨hlt1, lt_of_le_of_ne (kummerField_le_maxKummerField 2 (Subgroup.zpowers u2))
    fun htop ↦ ?_⟩
  have hr3_mem : r3 ∈ ℚ⟮r2⟯ := hk_eq ▸ htop ▸ hr3_mem_top
  have hirr2 : Irreducible ((X : ℚ[X]) ^ 2 - C 2) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
      (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨b, by rw [← sq, hb]⟩
  have hint2 : IsIntegral ℚ r2 := IsAlgebraic.isIntegral ⟨X ^ 2 - C 2,
    X_pow_sub_C_ne_zero (by decide) 2, by simp [hr2]⟩
  have hmin2 : minpoly ℚ r2 = X ^ 2 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic hirr2 (by simp [hr2])
      (monic_X_pow_sub_C 2 (by decide))).symm
  let pb := _root_.IntermediateField.adjoin.powerBasis hint2
  have hdim : pb.dim = 2 := by
    rw [_root_.IntermediateField.adjoin.powerBasis_dim, hmin2, natDegree_X_pow_sub_C]
  obtain ⟨f, hf, hfr3⟩ := pb.exists_eq_aeval ⟨r3, hr3_mem⟩
  have hf1 : f.natDegree ≤ 1 := by omega
  rw [eq_X_add_C_of_natDegree_le_one hf1, _root_.IntermediateField.adjoin.powerBasis_gen] at hfr3
  have hfr3_val : algebraMap ℚ (AlgebraicClosure ℚ) (f.coeff 1) * r2 +
      algebraMap ℚ (AlgebraicClosure ℚ) (f.coeff 0) = r3 := by
    have := congrArg (_root_.IntermediateField.val ℚ⟮r2⟯) hfr3.symm
    simpa [map_add, map_mul, aeval_C, aeval_X] using this
  set b := f.coeff 1
  set a := f.coeff 0
  have hsq_eq :
      (algebraMap ℚ (AlgebraicClosure ℚ) b * r2 + algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 =
        (3 : AlgebraicClosure ℚ) := by
    rw [hfr3_val, hr3]
  have hlin : algebraMap ℚ (AlgebraicClosure ℚ) (2 * a * b) * r2 +
      algebraMap ℚ (AlgebraicClosure ℚ) (a ^ 2 + 2 * b ^ 2 - 3) = 0 := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination hsq_eq - algebraMap ℚ (AlgebraicClosure ℚ) b ^ 2 * hr2
  have hb0_or : 2 * a * b = 0 := by
    by_contra hab
    apply hr2_not_bot
    rw [_root_.IntermediateField.mem_bot]
    refine ⟨-(a ^ 2 + 2 * b ^ 2 - 3) / (2 * a * b), ?_⟩
    have hab' : algebraMap ℚ (AlgebraicClosure ℚ) (2 * a * b) ≠ 0 := by simpa using hab
    rw [map_div₀, map_neg, div_eq_iff hab']
    linear_combination -hlin
  have ha2 : a ^ 2 + 2 * b ^ 2 - 3 = 0 := by
    rw [hb0_or, map_zero, zero_mul, zero_add] at hlin
    exact (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using hlin)
  have hab0 : a * b = 0 := by linarith
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · rw [ha0] at ha2
    exact (by norm_num : ¬ IsSquare (6 : ℚ)) ⟨2 * b, by linear_combination -2 * ha2⟩
  · rw [hb0] at ha2
    exact (by norm_num : ¬ IsSquare (3 : ℚ)) ⟨a, by linear_combination -ha2⟩

/-- **Positive non-vacuity witness for `IsKummerSubextension`**: over `ℚ` inside
`AlgebraicClosure ℚ`, there exists a nontrivial exponent-`2` Kummer subextension. -/
theorem exists_isKummerSubextension_two_and_ne_bot_rat :
    ∃ L : _root_.IntermediateField ℚ (AlgebraicClosure ℚ), IsKummerSubextension 2 L ∧ L ≠ ⊥ :=
  ⟨TauCeti.kummerField (AlgebraicClosure ℚ) 2
      (Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))),
    isKummerSubextension_kummerField 2 _,
    bot_lt_kummerField_two_zpowers_two_and_lt_maxKummerField_rat.1.ne'⟩

/-- **Negative separation witness for `IsKummerSubextension`**: over `ℚ` inside
`AlgebraicClosure ℚ`, the cubic radical extension `ℚ(2^{1/3})` is not an exponent-`2` Kummer
subextension (every subextension of `maxKummerField ℚ (AlgebraicClosure ℚ) 2` is abelian Galois
over `ℚ` with Galois group of exponent dividing `2`, impossible for a degree-`3` extension). -/
theorem exists_not_isKummerSubextension_two_rat :
    ∃ L : _root_.IntermediateField ℚ (AlgebraicClosure ℚ), ¬ IsKummerSubextension 2 L := by
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) 3
  refine ⟨ℚ⟮α⟯, fun hK ↦ ?_⟩
  have hle : ℚ⟮α⟯ ≤ maxKummerField ℚ (AlgebraicClosure ℚ) 2 :=
    le_maxKummerField_of_isKummerSubextension hK
  set M := maxKummerField ℚ (AlgebraicClosure ℚ) 2
  have _ : IsAbelianGalois ℚ ℚ⟮α⟯ := .of_algHom (_root_.IntermediateField.inclusion hle)
  have hexp_M : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2 := exponent_algEquiv_maxKummerField_dvd 2
  have hexp_L : Monoid.exponent (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) ∣ 2 := by
    let _ : Algebra ℚ⟮α⟯ M := (_root_.IntermediateField.inclusion hle).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ ℚ⟮α⟯ M := IsScalarTower.of_algebraMap_eq'
      (_root_.IntermediateField.inclusion hle).comp_algebraMap.symm
    have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := M) ℚ⟮α⟯) :=
      AlgEquiv.restrictNormalHom_surjective M
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hexp_M ⊢
    intro σ
    obtain ⟨τ, rfl⟩ := hsurj σ
    rw [← map_pow, hexp_M τ, map_one]
  have hint : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨X ^ 3 - C 2,
    X_pow_sub_C_ne_zero (by decide) 2, by simp [hα]⟩
  have hmin : minpoly ℚ α = X ^ 3 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_cube_sub_two_rat (by simp [hα])
      (monic_X_pow_sub_C 2 (by decide))).symm
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [_root_.IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have _ : FiniteDimensional ℚ ℚ⟮α⟯ := _root_.IntermediateField.adjoin.finiteDimensional hint
  have hcard : Nat.card (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) = 3 := by
    rw [_root_.IsGalois.card_aut_eq_finrank, hfin]
  have hdvd_card : Monoid.exponent (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) ∣ 3 :=
    hcard ▸ Group.exponent_dvd_nat_card
  have hexp_eq_one : Monoid.exponent (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) = 1 :=
    Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 3) hexp_L hdvd_card
  have _ : Subsingleton (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) :=
    ⟨fun σ τ ↦ by
      have h1 := Monoid.pow_exponent_eq_one σ
      have h2 := Monoid.pow_exponent_eq_one τ
      rw [hexp_eq_one, pow_one] at h1 h2
      exact h1.trans h2.symm⟩
  have : Nat.card (ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯) = 1 := Nat.card_unique
  omega

end RationalWitnesses

end IntermediateField

end PaperLib
