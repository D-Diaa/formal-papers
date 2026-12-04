/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Plumbing.HirzebruchJungDuality
public import PaperLib.LowDimTopology.Seifert.SeifertFibration
public import PaperLib.LowDimTopology.Seifert.SeifertGroup

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.LowDimTopology.Plumbing.Basic

/-!
# Star-Shaped Plumbing and Seifert Orbifold Bridge

This module bridges the Seifert-fibration and Seifert-group theory of
`PaperLib.LowDimTopology.Seifert.{SeifertFibration,SeifertGroup}` with the Hirzebruch–Jung
continued-fraction and star-shaped plumbing theory of
`PaperLib.LowDimTopology.Plumbing.{HirzebruchJung,HirzebruchJungDuality}`. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LowDimTopology.Seifert.seifertStabilizerCoreMulEquiv`:
  explicit group isomorphism `Multiplicative (ZMod α) ≃* seifertStabilizer p (α : ℤ) a` at
  any core point `(a.1 : ℂ) = 0` (`0 < α`).
* `PaperLib.LowDimTopology.Seifert.IsNormalizedSeifertInvariants`:
  normalized leg invariants `0 < q i < α i` with `Nat.Coprime (α i) (q i)`.
* `PaperLib.LowDimTopology.Seifert.seifertPlumbingEulerNumber`:
  the rational Seifert plumbing Euler number `e = -b + ∑ i, q_i / α_i ∈ ℚ`.

## Main results

* `PaperLib.LowDimTopology.Seifert.seifertStabilizer_seifertHomeomorph` and
  `PaperLib.LowDimTopology.Seifert.seifertStabilizer_seifertSMul`:
  action invariance of `TauCeti.SolidTorus.seifertStabilizer` under the Seifert circle action.
* `PaperLib.LowDimTopology.Seifert.seifertStabilizer_exceptionalMultiplicity` and
  `PaperLib.LowDimTopology.Seifert.seifertStabilizer_ne_bot_iff_of_fst_eq_zero`:
  core isotropy cardinality equals `α` and is nontrivial iff `2 ≤ α`, while regular points have
  trivial stabilizer when `IsCoprime p (α : ℤ)`.
* `PaperLib.LowDimTopology.Seifert.orientableSeifertGen_centralFiber_comm`,
  `PaperLib.LowDimTopology.Seifert.orientableSeifertGroup_zero_h_mem_center`, and
  `PaperLib.LowDimTopology.Seifert.orientableSeifertGroup_h_signConjugated_data`:
  centrality, sign-conjugation, normality of `Subgroup.zpowers h`, and centralizer index `≤ 2`.
* `PaperLib.LowDimTopology.Seifert.not_isOfFinOrder_h_of_seifertPlumbingEulerNumber_eq_zero`:
  infinite order of the regular fiber `h` when the Seifert plumbing Euler number vanishes.
* `PaperLib.LowDimTopology.Seifert.seifertOrbifoldEulerChar_threeFiber_sign`:
  exact spherical / Euclidean / hyperbolic trichotomy for three-fiber `S²`-base orbifolds,
  along with monotonicity and higher-genus / multi-fiber negativity bounds.
* `PaperLib.LowDimTopology.Seifert.starPlumbing_hirzebruchJung_continuedFrac`:
  identification of each leg of `TauCeti.hjStarPlumbing b α q` with `TauCeti.hjExpand (α i) (q i)`,
  its continued fraction, continuants, and uniqueness.
* `PaperLib.LowDimTopology.Seifert.hjStarPlumbing_exists_harmonicTestVector` and
  `PaperLib.LowDimTopology.Seifert.hjStarPlumbing_isNegativeDefinite_iff`:
  exact characterization `(TauCeti.hjStarPlumbing b α q).IsNegativeDefinite ↔
  seifertPlumbingEulerNumber b α q < 0`, plus the 3-fiber spherical/ADE and Euclidean bridges.

## References

* P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291, Springer-Verlag, 1972.
  DOI: `10.1007/bfb0060329`.
* W. D. Neumann and F. Raymond, *Seifert manifolds, plumbing, μ-invariant and orientation
  reversing maps*, Lecture Notes in Mathematics 664, Springer-Verlag, 1978.
  DOI: `10.1007/bfb0061699`.
* P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15 (1983), 401–487.
  DOI: `10.1112/blms/15.5.401`.
* N. Saveliev, *Invariants for Homology 3-Spheres*, Encyclopaedia of Mathematical Sciences 140,
  Springer-Verlag, 2002. DOI: `10.1007/978-3-662-04705-7`.
-/

public section

namespace PaperLib.LowDimTopology.Seifert

open TauCeti
open TauCeti.SolidTorus

/-! ### Section 1: Model Solid Torus Isotropy and Exceptional Fiber Multiplicity -/

/-- The isotropy subgroup `TauCeti.SolidTorus.seifertStabilizer p q` is invariant under the
circle-action homeomorphisms `TauCeti.SolidTorus.seifertHomeomorph p q t`. -/
theorem seifertStabilizer_seifertHomeomorph (p q : ℤ) (t : Circle) (a : SolidTorus) :
    seifertStabilizer p q (seifertHomeomorph p q t a) = seifertStabilizer p q a := by
  ext s
  simp only [mem_seifertStabilizer_iff, seifertHomeomorph_apply]
  rw [← seifertSMul_mul, mul_comm s t, seifertSMul_mul]
  constructor
  · intro h
    exact (seifertHomeomorph p q t).injective (by simpa only [seifertHomeomorph_apply] using h)
  · intro h
    rw [h]

/-- The isotropy subgroup `TauCeti.SolidTorus.seifertStabilizer p q` is invariant under the
circle action `TauCeti.SolidTorus.seifertSMul p q t`. -/
theorem seifertStabilizer_seifertSMul (p q : ℤ) (t : Circle) (a : SolidTorus) :
    seifertStabilizer p q (seifertSMul p q t a) = seifertStabilizer p q a :=
  seifertStabilizer_seifertHomeomorph p q t a

private lemma circle_exp_two_pi_mul_div_pow_eq_one {α : ℕ} (hα : 0 < α) (k : ℕ) :
    Circle.exp (2 * Real.pi * (k : ℝ) / (α : ℝ)) ^ α = 1 := by
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  have harg : (α : ℝ) * (2 * Real.pi * (k : ℝ) / (α : ℝ)) = (k : ℤ) * (2 * Real.pi) := by
    rw [Int.cast_natCast]
    field_simp [hα_ne]
  rw [harg]
  exact Circle.exp_int_mul_two_pi (k : ℤ)

private lemma circle_exp_two_pi_mul_div_zpow_eq_one {α : ℕ} (hα : 0 < α) (k : ℕ) :
    Circle.exp (2 * Real.pi * (k : ℝ) / (α : ℝ)) ^ (α : ℤ) = 1 := by
  rw [zpow_natCast]
  exact circle_exp_two_pi_mul_div_pow_eq_one hα k

private lemma circle_exp_two_pi_mul_div_inj {α : ℕ} (hα : 0 < α) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < α) (hk₂ : k₂ < α)
    (heq : Circle.exp (2 * Real.pi * (k₁ : ℝ) / (α : ℝ)) =
      Circle.exp (2 * Real.pi * (k₂ : ℝ) / (α : ℝ))) :
    k₁ = k₂ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_pos.ne'
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hreal : (k₁ : ℝ) - (k₂ : ℝ) = (m : ℝ) * (α : ℝ) := by
    have hmul := congrArg (fun x : ℝ ↦ x * (α : ℝ) / (2 * Real.pi)) hm
    field_simp [hpi, hα_ne] at hmul
    linarith
  have hint : (k₁ : ℤ) - (k₂ : ℤ) = m * (α : ℤ) :=
    Int.cast_injective (α := ℝ) (by push_cast; exact hreal)
  have hlt1 : (k₁ : ℤ) < (α : ℤ) := Int.ofNat_lt.mpr hk₁
  have hlt2 : (k₂ : ℤ) < (α : ℤ) := Int.ofNat_lt.mpr hk₂
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have : m ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  rw [hm0, zero_mul] at hint
  omega

private lemma exists_fin_circle_exp_of_pow_eq_one {α : ℕ} (hα : 0 < α) {t : Circle}
    (ht : t ^ α = 1) :
    ∃ k : Fin α, Circle.exp (2 * Real.pi * (k.1 : ℝ) / (α : ℝ)) = t := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  rw [← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_one] at ht
  obtain ⟨m, hm⟩ := ht
  have hα_pos : (0 : ℤ) < (α : ℤ) := Int.natCast_pos.mpr hα
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  let r_int : ℤ := m % (α : ℤ)
  have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg m hα_pos.ne'
  have hr_lt : r_int < (α : ℤ) := Int.emod_lt_of_pos m hα_pos
  let k : ℕ := r_int.toNat
  have hk_cast : (k : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
  have hk_lt : k < α := Int.ofNat_lt.mp (hk_cast.trans_lt hr_lt)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨-(m / (α : ℤ)), ?_⟩
  have hdiv : (α : ℤ) * (m / (α : ℤ)) + (k : ℤ) = m := by
    rw [hk_cast]
    exact Int.mul_ediv_add_emod m (α : ℤ)
  have hdivR : (α : ℝ) * ((m / (α : ℤ) : ℤ) : ℝ) + (k : ℝ) = (m : ℝ) := by
    exact_mod_cast hdiv
  have hθ : θ = (m : ℝ) * (2 * Real.pi) / (α : ℝ) := by
    field_simp [hα_ne]
    linarith
  rw [hθ]
  push_cast
  field_simp [hα_ne]
  nlinarith

/-- Explicit group isomorphism from `Multiplicative (ZMod α)` onto the core stabilizer
`TauCeti.SolidTorus.seifertStabilizer p (α : ℤ) a` for `0 < α` and `(a.1 : ℂ) = 0`. -/
noncomputable def seifertStabilizerCoreMulEquiv {p : ℤ} {α : ℕ} (hα : 0 < α)
    {a : SolidTorus} (ha : (a.1 : ℂ) = 0) :
    Multiplicative (ZMod α) ≃* seifertStabilizer p (α : ℤ) a := by
  have : NeZero α := ⟨hα.ne'⟩
  let φ : Multiplicative (ZMod α) →* seifertStabilizer p (α : ℤ) a :=
    { toFun := fun x ↦
        ⟨Circle.exp (2 * Real.pi * ((Multiplicative.toAdd x).val : ℝ) / (α : ℝ)),
          (mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero ha).mpr
            (circle_exp_two_pi_mul_div_zpow_eq_one hα (Multiplicative.toAdd x).val)⟩
      map_one' := Subtype.ext (by simp [Circle.exp_zero])
      map_mul' := fun x y ↦ Subtype.ext <| by
        simp only [Subgroup.coe_mul, toAdd_mul, ZMod.val_add]
        rw [← Circle.exp_add, Circle.exp_eq_exp]
        set u := (Multiplicative.toAdd x).val
        set v := (Multiplicative.toAdd y).val
        refine ⟨-(((u + v) / α : ℕ) : ℤ), ?_⟩
        have hmod : α * ((u + v) / α) + (u + v) % α = u + v := Nat.div_add_mod (u + v) α
        have hmodR : (α : ℝ) * (((u + v) / α : ℕ) : ℝ) + (((u + v) % α : ℕ) : ℝ) =
            (u : ℝ) + (v : ℝ) := by exact_mod_cast hmod
        have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
        rw [Int.cast_neg, Int.cast_natCast]
        field_simp [hα_ne]
        nlinarith }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    have hval := circle_exp_two_pi_mul_div_inj hα
      (ZMod.val_lt (Multiplicative.toAdd x)) (ZMod.val_lt (Multiplicative.toAdd y))
      (congrArg Subtype.val hxy)
    exact Multiplicative.toAdd.injective (ZMod.val_injective α hval)
  · rintro ⟨t, ht⟩
    rw [mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero ha, zpow_natCast] at ht
    obtain ⟨k, hk⟩ := exists_fin_circle_exp_of_pow_eq_one hα ht
    refine ⟨Multiplicative.ofAdd (k.1 : ZMod α), Subtype.ext ?_⟩
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_natCast_of_lt k.2]
    exact hk

/-- Formula for applying `seifertStabilizerCoreMulEquiv`. -/
@[simp]
theorem seifertStabilizerCoreMulEquiv_apply {p : ℤ} {α : ℕ} (hα : 0 < α)
    {a : SolidTorus} (ha : (a.1 : ℂ) = 0) (x : Multiplicative (ZMod α)) :
    ((seifertStabilizerCoreMulEquiv (p := p) hα ha x : seifertStabilizer p (α : ℤ) a) :
      Circle) =
      Circle.exp (2 * Real.pi * ((Multiplicative.toAdd x).val : ℝ) / (α : ℝ)) := by rfl

/-- **Exceptional fiber multiplicity**: at any core point `(a.1 : ℂ) = 0` of the `(p, α)` model
solid torus (`0 < α`), the isotropy subgroup `TauCeti.SolidTorus.seifertStabilizer p (α : ℤ) a`
has cardinality `α`. -/
theorem seifertStabilizer_exceptionalMultiplicity {p : ℤ} {α : ℕ} (hα : 0 < α)
    {a : SolidTorus} (ha : (a.1 : ℂ) = 0) :
    Nat.card (seifertStabilizer p (α : ℤ) a) = α := by
  have : NeZero α := ⟨hα.ne'⟩
  rw [← Nat.card_congr (seifertStabilizerCoreMulEquiv (p := p) hα ha).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- At a core point `(a.1 : ℂ) = 0` (`0 < α`), the model solid torus fiber is exceptional
(`seifertStabilizer p (α : ℤ) a ≠ ⊥`) if and only if `2 ≤ α`. -/
theorem seifertStabilizer_ne_bot_iff_of_fst_eq_zero {p : ℤ} {α : ℕ} (hα : 0 < α)
    {a : SolidTorus} (ha : (a.1 : ℂ) = 0) :
    seifertStabilizer p (α : ℤ) a ≠ ⊥ ↔ 2 ≤ α := by
  constructor
  · intro hne
    by_contra hlt
    have hα1 : α = 1 := by omega
    subst hα1
    apply hne
    rw [eq_bot_iff]
    intro t ht
    rw [mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero ha, Nat.cast_one, zpow_one] at ht
    exact Subgroup.mem_bot.mpr ht
  · intro h2 hbot
    have hcard := seifertStabilizer_exceptionalMultiplicity (p := p) hα ha
    rw [hbot, Nat.card_unique] at hcard
    omega

/-- At any regular point `(a.1 : ℂ) ≠ 0` of a coprime `(p, α)` model solid torus, the stabilizer
has cardinality `1`. -/
theorem seifertStabilizer_card_eq_one_of_fst_ne_zero {p : ℤ} {α : ℕ}
    (hpα : IsCoprime p (α : ℤ)) {a : SolidTorus} (ha : (a.1 : ℂ) ≠ 0) :
    Nat.card (seifertStabilizer p (α : ℤ) a) = 1 := by
  rw [seifertStabilizer_eq_bot_of_fst_ne_zero hpα ha]
  exact Nat.card_unique

/-! ### Section 2: Orientable Seifert Group Presentations and Central Fiber Commutativity -/

/-- **Central fiber commutativity**: in the orientable-base Seifert group with trivial handle
orientations `ε = δ = 1`, every presentation generator `PresentedGroup.of gen` commutes with the
regular fiber element `TauCeti.OrientableSeifertGroup.h`. -/
theorem orientableSeifertGen_centralFiber_comm {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (gen : OrientableSeifertGen g r) :
    Commute
      (PresentedGroup.of gen :
        OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β)
      OrientableSeifertGroup.h := by
  have hcenter :
      (OrientableSeifertGroup.h :
        OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) ∈
        Subgroup.center (OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) :=
    OrientableSeifertGroup.h_mem_center (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact Subgroup.mem_center_iff.mp hcenter (PresentedGroup.of gen)

/-- Explicit product form of `orientableSeifertGen_centralFiber_comm`. -/
theorem orientableSeifertGen_mul_h {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (gen : OrientableSeifertGen g r) :
    (PresentedGroup.of gen :
        OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) *
        OrientableSeifertGroup.h =
      OrientableSeifertGroup.h * PresentedGroup.of gen :=
  orientableSeifertGen_centralFiber_comm gen

/-- Over a genus-`0` (`S²`) base—corresponding to star-shaped plumbings—the regular fiber `h` is
always central in `OrientableSeifertGroup 0 r b ε δ α β` for arbitrary `ε δ`. -/
theorem orientableSeifertGroup_zero_h_mem_center {r : ℕ} {b : ℤ} {ε δ : Fin 0 → ℤ}
    {α : Fin r → ℕ} {β : Fin r → ℤ} :
    (OrientableSeifertGroup.h : OrientableSeifertGroup 0 r b ε δ α β) ∈
      Subgroup.center (OrientableSeifertGroup 0 r b ε δ α β) :=
  OrientableSeifertGroup.h_mem_center (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- Over a genus-`0` (`S²`) base, every presentation generator commutes with `h` for arbitrary
handle-orientation functions `ε δ : Fin 0 → ℤ`. -/
theorem orientableSeifertGroup_zero_gen_comm_h {r : ℕ} {b : ℤ} {ε δ : Fin 0 → ℤ}
    {α : Fin r → ℕ} {β : Fin r → ℤ} (gen : OrientableSeifertGen 0 r) :
    Commute
      (PresentedGroup.of gen : OrientableSeifertGroup 0 r b ε δ α β)
      OrientableSeifertGroup.h :=
  Subgroup.mem_center_iff.mp orientableSeifertGroup_zero_h_mem_center (PresentedGroup.of gen)

/-- Over a genus-`0` (`S²`) base, the regular fiber `h` is always sign-conjugated. -/
theorem orientableSeifertGroup_zero_isSignConjugated_h {r : ℕ} {b : ℤ} {ε δ : Fin 0 → ℤ}
    {α : Fin r → ℕ} {β : Fin r → ℤ} :
    IsSignConjugated (OrientableSeifertGroup.h : OrientableSeifertGroup 0 r b ε δ α β) :=
  isSignConjugated_of_mem_center orientableSeifertGroup_zero_h_mem_center

/-- Combined fiber-normality package for `OrientableSeifertGroup`: whenever all handle signs lie
in `{1, -1}`, the regular fiber `h` is sign-conjugated, `Subgroup.zpowers h` is normal, and the
centralizer of `h` has index at most `2`. -/
theorem orientableSeifertGroup_h_signConjugated_data {g r : ℕ} {b : ℤ} {ε δ : Fin g → ℤ}
    {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    IsSignConjugated (OrientableSeifertGroup.h : OrientableSeifertGroup g r b ε δ α β) ∧
      (Subgroup.zpowers
        (OrientableSeifertGroup.h : OrientableSeifertGroup g r b ε δ α β)).Normal ∧
      (Subgroup.centralizer
        ({(OrientableSeifertGroup.h :
          OrientableSeifertGroup g r b ε δ α β)} : Set _)).index ≤ 2 :=
  ⟨OrientableSeifertGroup.isSignConjugated_h hε hδ,
    OrientableSeifertGroup.normal_zpowers_h hε hδ,
    OrientableSeifertGroup.index_centralizer_h_le_two hε hδ⟩

/-! ### Section 3: Three-Fiber Seifert Orbifold Euler Characteristic Sign Trichotomy -/

/-- Explicit reciprocal formula for the three-fiber `S²`-base orbifold Euler characteristic. -/
theorem seifertOrbifoldEulerChar_threeFiber_eq (a b c : ℕ) :
    seifertOrbifoldEulerChar 2 ![a, b, c] = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ - 1 := by
  rw [seifertOrbifoldEulerChar_two_finThree, orbifoldEulerChar_def]

/-- **Three-fiber Seifert orbifold Euler characteristic sign trichotomy**: for `1 ≤ a ≤ b ≤ c`,
positive, zero, and negative `seifertOrbifoldEulerChar 2 ![a, b, c]` correspond exactly to
spherical, Euclidean, and hyperbolic parameter signatures. -/
theorem seifertOrbifoldEulerChar_threeFiber_sign {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (0 < seifertOrbifoldEulerChar 2 ![a, b, c] ↔ IsSphericalParameterSignature a b c) ∧
      (seifertOrbifoldEulerChar 2 ![a, b, c] = 0 ↔ IsEuclideanSignature a b c) ∧
      (seifertOrbifoldEulerChar 2 ![a, b, c] < 0 ↔
        ¬ IsSphericalParameterSignature a b c ∧ ¬ IsEuclideanSignature a b c) := by
  rw [seifertOrbifoldEulerChar_two_finThree]
  have hsph : 0 < orbifoldEulerChar a b c ↔ IsSphericalParameterSignature a b c :=
    (isSphericalParameterSignature_iff ha hab hbc).symm
  have heuc : orbifoldEulerChar a b c = 0 ↔ IsEuclideanSignature a b c :=
    (isEuclideanSignature_iff ha hab hbc).symm
  refine ⟨hsph, heuc, ?_⟩
  rw [← hsph, ← heuc]
  constructor
  · intro hneg
    exact ⟨not_lt.mpr hneg.le, hneg.ne⟩
  · rintro ⟨hnotpos, hne⟩
    exact lt_of_le_of_ne (not_lt.mp hnotpos) hne

/-- Exclusive trichotomy of the three-fiber `S²`-base Seifert orbifold Euler characteristic. -/
theorem seifertOrbifoldEulerChar_threeFiber_trichotomy {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (IsSphericalParameterSignature a b c ∧ 0 < seifertOrbifoldEulerChar 2 ![a, b, c]) ∨
      (IsEuclideanSignature a b c ∧ seifertOrbifoldEulerChar 2 ![a, b, c] = 0) ∨
      (¬ IsSphericalParameterSignature a b c ∧ ¬ IsEuclideanSignature a b c ∧
        seifertOrbifoldEulerChar 2 ![a, b, c] < 0) := by
  have hsign := seifertOrbifoldEulerChar_threeFiber_sign ha hab hbc
  rcases lt_trichotomy (seifertOrbifoldEulerChar 2 ![a, b, c]) 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr ⟨(hsign.2.2.mp hlt).1, (hsign.2.2.mp hlt).2, hlt⟩)
  · exact Or.inr (Or.inl ⟨hsign.2.1.mp heq, heq⟩)
  · exact Or.inl ⟨hsign.1.mp hgt, hgt⟩

/-- Antitonicity of the three-fiber `S²`-base Seifert orbifold Euler characteristic in the cone
multiplicities. -/
theorem seifertOrbifoldEulerChar_threeFiber_anti {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    seifertOrbifoldEulerChar 2 ![a₂, b₂, c₂] ≤ seifertOrbifoldEulerChar 2 ![a₁, b₁, c₁] := by
  refine seifertOrbifoldEulerChar_mono le_rfl (fun j ↦ ?_) (fun j ↦ ?_)
  · fin_cases j <;> simpa using ‹_›
  · fin_cases j <;> simpa using ‹_›

/-- Higher-genus negativity: any closed orientable base surface of genus `g ≥ 2` (`χ = 2 - 2g`)
with positive cone multiplicities has strictly negative Seifert orbifold Euler characteristic. -/
theorem seifertOrbifoldEulerChar_higherGenus_neg {g r : ℕ} (hg : 2 ≤ g)
    {α : Fin r → ℕ} (hα : ∀ j, 0 < α j) :
    seifertOrbifoldEulerChar (2 - 2 * (g : ℤ)) α < 0 :=
  seifertOrbifoldEulerChar_neg_of_neg (by omega) hα

/-- Torus negativity: a torus base (`χ = 0`) with at least one exceptional fiber (`2 ≤ α j`) has
strictly negative Seifert orbifold Euler characteristic. -/
theorem seifertOrbifoldEulerChar_torus_neg {r : ℕ} (hr : 0 < r)
    {α : Fin r → ℕ} (hα : ∀ j, 2 ≤ α j) :
    seifertOrbifoldEulerChar 0 α < 0 :=
  seifertOrbifoldEulerChar_zero_neg_of_pos hr hα

/-- Four-or-more fiber bound on `S²`: with `4 ≤ r` exceptional fibers (`2 ≤ α j`), the orbifold
Euler characteristic is nonpositive, and strictly negative whenever `5 ≤ r`. -/
theorem seifertOrbifoldEulerChar_sphere_manyFibers_nonpos {r : ℕ} (hr : 4 ≤ r)
    {α : Fin r → ℕ} (hα : ∀ j, 2 ≤ α j) :
    seifertOrbifoldEulerChar 2 α ≤ 0 := by
  have hle := seifertOrbifoldEulerChar_le_sub_half 2 hα
  have hrQ : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  linarith

/-- With at least `5` exceptional fibers (`2 ≤ α j`) over `S²`, the orbifold Euler characteristic
is strictly negative. -/
theorem seifertOrbifoldEulerChar_sphere_fiveFibers_neg {r : ℕ} (hr : 5 ≤ r)
    {α : Fin r → ℕ} (hα : ∀ j, 2 ≤ α j) :
    seifertOrbifoldEulerChar 2 α < 0 := by
  have hle := seifertOrbifoldEulerChar_le_sub_half 2 hα
  have hrQ : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  linarith

/-! ### Section 4: Star-Shaped Plumbing, Hirzebruch–Jung Continued Fractions, and Negative
Definiteness -/

/-- Normalized Seifert plumbing invariants: for each arm `i : Fin r`, `0 < q i < α i` and
`Nat.Coprime (α i) (q i)`. -/
def IsNormalizedSeifertInvariants {r : ℕ} (α q : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, 0 < q i ∧ q i < α i ∧ Nat.Coprime (α i) (q i)

/-- Definitional formula for `IsNormalizedSeifertInvariants`. -/
theorem isNormalizedSeifertInvariants_def {r : ℕ} (α q : Fin r → ℕ) :
    IsNormalizedSeifertInvariants α q =
      (∀ i : Fin r, 0 < q i ∧ q i < α i ∧ Nat.Coprime (α i) (q i)) := by rfl

/-- Characterization of `IsNormalizedSeifertInvariants`. -/
theorem isNormalizedSeifertInvariants_iff {r : ℕ} {α q : Fin r → ℕ} :
    IsNormalizedSeifertInvariants α q ↔
      ∀ i : Fin r, 0 < q i ∧ q i < α i ∧ Nat.Coprime (α i) (q i) := by exact Iff.rfl

/-- Under `IsNormalizedSeifertInvariants α q`, every `q i` is strictly positive. -/
theorem IsNormalizedSeifertInvariants.q_pos {r : ℕ} {α q : Fin r → ℕ}
    (h : IsNormalizedSeifertInvariants α q) (i : Fin r) : 0 < q i :=
  (h i).1

/-- Under `IsNormalizedSeifertInvariants α q`, every `q i < α i`. -/
theorem IsNormalizedSeifertInvariants.q_lt_alpha {r : ℕ} {α q : Fin r → ℕ}
    (h : IsNormalizedSeifertInvariants α q) (i : Fin r) : q i < α i :=
  (h i).2.1

/-- Under `IsNormalizedSeifertInvariants α q`, `α i` and `q i` are coprime. -/
theorem IsNormalizedSeifertInvariants.coprime {r : ℕ} {α q : Fin r → ℕ}
    (h : IsNormalizedSeifertInvariants α q) (i : Fin r) : Nat.Coprime (α i) (q i) :=
  (h i).2.2

/-- Under `IsNormalizedSeifertInvariants α q`, every multiplicity satisfies `2 ≤ α i`. -/
theorem IsNormalizedSeifertInvariants.two_le_alpha {r : ℕ} {α q : Fin r → ℕ}
    (h : IsNormalizedSeifertInvariants α q) (i : Fin r) : 2 ≤ α i := by
  have h1 := h.q_pos i
  have h2 := h.q_lt_alpha i
  omega

/-- Under `IsNormalizedSeifertInvariants α q`, every multiplicity is strictly positive. -/
theorem IsNormalizedSeifertInvariants.α_pos {r : ℕ} {α q : Fin r → ℕ}
    (h : IsNormalizedSeifertInvariants α q) (i : Fin r) : 0 < α i := by
  have := h.two_le_alpha i
  omega

/-- For any tuple with `2 ≤ α i`, the maximal residues `q i = α i - 1` form normalized Seifert
invariants. -/
theorem isNormalizedSeifertInvariants_pred {r : ℕ} {α : Fin r → ℕ}
    (hα : ∀ i : Fin r, 2 ≤ α i) :
    IsNormalizedSeifertInvariants α (fun i ↦ α i - 1) := by
  intro i
  have hi := hα i
  refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
  have hsum : α i = (α i - 1) + 1 := by omega
  rw [hsum]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (α i - 1))

/-- The rational **Seifert plumbing Euler number** `e = -b + ∑ i, q_i / α_i ∈ ℚ` of the
star-shaped plumbing with central framing `-b` and normalized leg invariants `(α_i, q_i)`. -/
def seifertPlumbingEulerNumber (b : ℤ) {r : ℕ} (α q : Fin r → ℕ) : ℚ :=
  -(b : ℚ) + ∑ i : Fin r, (q i : ℚ) / (α i : ℚ)

/-- Definitional formula for `seifertPlumbingEulerNumber`. -/
theorem seifertPlumbingEulerNumber_def (b : ℤ) {r : ℕ} (α q : Fin r → ℕ) :
    seifertPlumbingEulerNumber b α q = -(b : ℚ) + ∑ i : Fin r, (q i : ℚ) / (α i : ℚ) := by rfl

/-- With zero legs (`r = 0`), `seifertPlumbingEulerNumber b α q = -b`. -/
@[simp]
theorem seifertPlumbingEulerNumber_zero (b : ℤ) (α q : Fin 0 → ℕ) :
    seifertPlumbingEulerNumber b α q = -(b : ℚ) := by
  simp [seifertPlumbingEulerNumber_def]

/-- `seifertPlumbingEulerNumber b α q < 0` iff `∑ i, q_i / α_i < b`. -/
theorem seifertPlumbingEulerNumber_lt_zero_iff (b : ℤ) {r : ℕ} (α q : Fin r → ℕ) :
    seifertPlumbingEulerNumber b α q < 0 ↔ (∑ i : Fin r, (q i : ℚ) / (α i : ℚ)) < (b : ℚ) := by
  rw [seifertPlumbingEulerNumber_def]
  constructor <;> intro h <;> linarith

/-- `seifertPlumbingEulerNumber b α q = 0` iff `∑ i, q_i / α_i = b`. -/
theorem seifertPlumbingEulerNumber_eq_zero_iff (b : ℤ) {r : ℕ} (α q : Fin r → ℕ) :
    seifertPlumbingEulerNumber b α q = 0 ↔ (∑ i : Fin r, (q i : ℚ) / (α i : ℚ)) = (b : ℚ) := by
  rw [seifertPlumbingEulerNumber_def]
  constructor <;> intro h <;> linarith

/-- **Euler-zero infinite-order bridge**: when the Seifert plumbing Euler number vanishes (with
`0 < α i`), the regular fiber `h` has infinite order in the corresponding genus-`0` orientable
Seifert group `OrientableSeifertGroup 0 r (-b) (fun _ ↦ 1) (fun _ ↦ 1) α (fun i ↦ (q i : ℤ))`. -/
theorem not_isOfFinOrder_h_of_seifertPlumbingEulerNumber_eq_zero {b : ℤ} {r : ℕ}
    {α q : Fin r → ℕ} (hα : ∀ i : Fin r, 0 < α i)
    (heuler : seifertPlumbingEulerNumber b α q = 0) :
    ¬ IsOfFinOrder
        (OrientableSeifertGroup.h :
          OrientableSeifertGroup 0 r (-b) (fun _ ↦ 1) (fun _ ↦ 1) α (fun i ↦ (q i : ℤ))) := by
  refine OrientableSeifertGroup.not_isOfFinOrder_h_of_euler_eq_zero
    (fun j ↦ (hα j).ne') ?_
  simpa only [seifertPlumbingEulerNumber_def, Int.cast_neg, Int.cast_natCast] using heuler

/-- Companion `orderOf = 0` formulation of
`not_isOfFinOrder_h_of_seifertPlumbingEulerNumber_eq_zero`. -/
theorem orderOf_h_eq_zero_of_seifertPlumbingEulerNumber_eq_zero {b : ℤ} {r : ℕ}
    {α q : Fin r → ℕ} (hα : ∀ i : Fin r, 0 < α i)
    (heuler : seifertPlumbingEulerNumber b α q = 0) :
    orderOf
        (OrientableSeifertGroup.h :
          OrientableSeifertGroup 0 r (-b) (fun _ ↦ 1) (fun _ ↦ 1) α (fun i ↦ (q i : ℤ))) = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_h_of_seifertPlumbingEulerNumber_eq_zero hα heuler)

/-- **Star-plumbing Hirzebruch–Jung continued-fraction correspondence**: under normalized Seifert
invariants, the negated weight list along leg `i` of `TauCeti.hjStarPlumbing b α q` coincides with
`TauCeti.hjExpand (α i) (q i)`, evaluates to `(α i : ℚ) / (q i : ℚ)`, has minus continuant `α i`
and tail continuant `q i`, and is the unique nonempty list of integers `≥ 2` with that fraction. -/
theorem starPlumbing_hirzebruchJung_continuedFrac {b : ℤ} {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) (i : Fin r) :
    let P := hjStarPlumbing b α q
    let leg : List ℤ :=
      List.ofFn fun j : Fin (hjExpand (α i) (q i)).length ↦ -P.weight (some ⟨i, j⟩)
    leg = hjExpand (α i) (q i) ∧
      hjFraction leg = (α i : ℚ) / (q i : ℚ) ∧
      minusContinuant leg = (α i : ℤ) ∧
      minusContinuant leg.tail = (q i : ℤ) ∧
      ∀ l : List ℤ, l ≠ [] → (∀ a ∈ l, 2 ≤ a) → hjFraction l = (α i : ℚ) / (q i : ℚ) →
        l = leg := by
  intro P leg
  have hleg : leg = hjExpand (α i) (q i) := by
    refine List.ext_getElem (by simp [leg]) fun n hn₁ hn₂ ↦ ?_
    simp [leg, P, hjStarPlumbing_def, starPlumbing_weight_some]
  have hq := hinv.q_pos i
  have hqp := hinv.q_lt_alpha i
  have hcop := hinv.coprime i
  refine ⟨hleg, ?_, ?_, ?_, ?_⟩
  · rw [hleg]; exact hjFraction_hjExpand hq hqp hcop
  · rw [hleg]; exact minusContinuant_hjExpand hq hqp hcop
  · rw [hleg]; exact minusContinuant_tail_hjExpand hq hqp hcop
  · intro l hl_ne hl_ge hfrac
    rw [hleg]
    exact hjFraction_injOn ⟨hl_ne, hl_ge⟩
      ⟨hjExpand_ne_nil hq hqp hcop, fun _ ha ↦ two_le_of_mem_hjExpand hq hqp hcop ha⟩
      (hfrac.trans (hjFraction_hjExpand hq hqp hcop).symm)

private lemma minusContinuant_drop_recurrence (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    -l[k] * minusContinuant (l.drop (k + 1)) + minusContinuant (l.drop k) +
      (if k + 1 < l.length then minusContinuant (l.drop (k + 2)) else 0) = 0 := by
  have hdrop_k : l.drop k = l[k] :: l.drop (k + 1) := List.cons_getElem_drop_succ.symm
  by_cases hk1 : k + 1 < l.length
  · have hdrop_k1 : l.drop (k + 1) = l[k + 1] :: l.drop (k + 2) :=
      List.cons_getElem_drop_succ.symm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), hdrop_k, hdrop_k1, minusContinuant_cons_cons]
    ring
  · have hlen : l.length ≤ k + 1 := Nat.not_lt.mp hk1
    have hdrop_nil : l.drop (k + 1) = [] := List.drop_eq_nil_of_le hlen
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), hdrop_k, hdrop_nil,
      minusContinuant_singleton, minusContinuant_nil]
    ring

private def starHarmonicTestVector {r : ℕ} (α q : Fin r → ℕ) :
    StarVertex (fun i ↦ (hjExpand (α i) (q i)).length) → ℤ
  | none => (∏ i : Fin r, α i : ℕ)
  | some ⟨i, j⟩ =>
      ((∏ k ∈ Finset.univ.erase i, α k : ℕ) : ℤ) *
        minusContinuant ((hjExpand (α i) (q i)).drop (j.1 + 1))

private lemma starHarmonicTestVector_ne_zero {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) :
    starHarmonicTestVector α q ≠ 0 := by
  intro h0
  have hval := congrFun h0 none
  have hprod_pos : 0 < ∏ i : Fin r, α i := Finset.prod_pos fun i _ ↦ hinv.α_pos i
  simp only [starHarmonicTestVector, Pi.zero_apply] at hval
  exact (Int.natCast_pos.mpr hprod_pos).ne' hval

private lemma starHarmonicTestVector_mulVec_some {b : ℤ} {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) (i : Fin r)
    (j : Fin (hjExpand (α i) (q i)).length) :
    ((hjStarPlumbing b α q).intersectionMatrix.mulVec (starHarmonicTestVector α q))
      (some ⟨i, j⟩) = 0 := by
  set P := hjStarPlumbing b α q
  let l : List ℤ := hjExpand (α i) (q i)
  let M : ℤ := ((∏ k ∈ Finset.univ.erase i, α k : ℕ) : ℤ)
  have hML : M * (α i : ℤ) = ((∏ k : Fin r, α k : ℕ) : ℤ) := by
    have hmul : (∏ k ∈ Finset.univ.erase i, α k) * α i = ∏ k : Fin r, α k :=
      Finset.prod_erase_mul Finset.univ α (Finset.mem_univ i)
    simp only [M]
    exact_mod_cast hmul
  have hweight : P.weight (some ⟨i, j⟩) = -l[j.1] := by
    simp [P, l, hjStarPlumbing_def, starPlumbing_weight_some]
  have hmulVec :
      (P.intersectionMatrix.mulVec (starHarmonicTestVector α q)) (some ⟨i, j⟩) =
        P.weight (some ⟨i, j⟩) * starHarmonicTestVector α q (some ⟨i, j⟩) +
        (if j.1 = 0 then starHarmonicTestVector α q none else 0) +
        ∑ j' : Fin l.length,
          if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1
          then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0 := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [P.intersectionMatrix_apply, add_mul, Finset.sum_add_distrib]
    have hdiag :
        (∑ v, (if some ⟨i, j⟩ = v then P.weight (some ⟨i, j⟩) else 0) *
          starHarmonicTestVector α q v) =
        P.weight (some ⟨i, j⟩) * starHarmonicTestVector α q (some ⟨i, j⟩) := by
      rw [Finset.sum_eq_single (some ⟨i, j⟩)]
      · simp
      · intro v _ hv; simp [hv.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, add_assoc]
    congr 1
    simp only [Fintype.sum_option, Fintype.sum_sigma, P, hjStarPlumbing_def,
      starPlumbing_adj_some_none, starPlumbing_adj_some_some, ite_mul, one_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j' _ ↦ by simp
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hmulVec, hweight]
  have hleft_sum :
      (if j.1 = 0 then starHarmonicTestVector α q none else 0) +
        ∑ j' : Fin l.length,
          (if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1
          then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0) =
        M * minusContinuant (l.drop j.1) +
        M * (if j.1 + 1 < l.length then minusContinuant (l.drop (j.1 + 2)) else 0) := by
    have hsplit :
        (∑ j' : Fin l.length,
          if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1
          then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0) =
        (∑ j' : Fin l.length,
          if j'.1 + 1 = j.1 then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0) +
        (∑ j' : Fin l.length,
          if j.1 + 1 = j'.1 then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases h1 : j.1 + 1 = j'.1 <;> by_cases h2 : j'.1 + 1 = j.1 <;> simp [h1, h2]; omega
    rw [hsplit, ← add_assoc]
    congr 1
    · by_cases hj0 : j.1 = 0
      · have hzero : (∑ j' : Fin l.length,
            if j'.1 + 1 = j.1 then starHarmonicTestVector α q (some ⟨i, j'⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ by simp [hj0]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h), hzero, add_zero, hj0, List.drop_zero]
        have hmc : minusContinuant l = (α i : ℤ) :=
          minusContinuant_hjExpand (hinv.q_pos i) (hinv.q_lt_alpha i) (hinv.coprime i)
        rw [hmc, hML]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), zero_add]
        let prev : Fin l.length := ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        rw [Finset.sum_eq_single prev]
        · have hprev : prev.1 + 1 = j.1 := by simp [prev]; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hprev h)]
          simp only [starHarmonicTestVector, M, l, hprev]
        · intro j' _ hne
          refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hne
          ext; simp [prev]; omega
        · intro h; exact absurd (Finset.mem_univ prev) h
    · by_cases hj1 : j.1 + 1 < l.length
      · let nxt : Fin l.length := ⟨j.1 + 1, hj1⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), Finset.sum_eq_single nxt]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp only [starHarmonicTestVector, M, l, nxt]
        · intro j' _ hne
          refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hne
          ext; simp [nxt, heq]
        · intro h; exact absurd (Finset.mem_univ nxt) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), mul_zero]
        refine Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hj1
        omega
  have hrec := minusContinuant_drop_recurrence l j.2
  have hxj : starHarmonicTestVector α q (some ⟨i, j⟩) = M * minusContinuant (l.drop (j.1 + 1)) :=
    rfl
  rw [add_assoc, hleft_sum, hxj]
  have hfactor :
      -l[j.1] * (M * minusContinuant (l.drop (j.1 + 1))) +
        (M * minusContinuant (l.drop j.1) +
          M * (if j.1 + 1 < l.length then minusContinuant (l.drop (j.1 + 2)) else 0)) =
      M * (-l[j.1] * minusContinuant (l.drop (j.1 + 1)) + minusContinuant (l.drop j.1) +
        (if j.1 + 1 < l.length then minusContinuant (l.drop (j.1 + 2)) else 0)) := by ring
  rw [hfactor, hrec, mul_zero]

private lemma starHarmonicTestVector_mulVec_none {b : ℤ} {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) :
    ((hjStarPlumbing b α q).intersectionMatrix.mulVec (starHarmonicTestVector α q)) none =
      -b * ((∏ i : Fin r, α i : ℕ) : ℤ) +
        ∑ i : Fin r, ((∏ k ∈ Finset.univ.erase i, α k : ℕ) : ℤ) * (q i : ℤ) := by
  set P := hjStarPlumbing b α q
  rw [Matrix.mulVec, dotProduct]
  simp_rw [P.intersectionMatrix_apply, add_mul, Finset.sum_add_distrib]
  have hdiag :
      (∑ v, (if none = v then P.weight none else 0) * starHarmonicTestVector α q v) =
        -b * ((∏ i : Fin r, α i : ℕ) : ℤ) := by
    rw [Finset.sum_eq_single none]
    · simp [P, hjStarPlumbing_def, starPlumbing_weight_none, starHarmonicTestVector]
    · intro v _ hv; simp [hv.symm]
    · intro h; exact absurd (Finset.mem_univ none) h
  rw [hdiag]
  congr 1
  simp only [Fintype.sum_option, Fintype.sum_sigma, P, hjStarPlumbing_def,
    starPlumbing_adj_none_none, starPlumbing_adj_none_some, ↓reduceIte, zero_mul, zero_add,
    ite_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (hjExpand (α i) (q i)) ≠ [] :=
    hjExpand_ne_nil (hinv.q_pos i) (hinv.q_lt_alpha i) (hinv.coprime i)
  have hlen : 0 < (hjExpand (α i) (q i)).length := List.length_pos_of_ne_nil hne
  let z : Fin (hjExpand (α i) (q i)).length := ⟨0, hlen⟩
  rw [Finset.sum_eq_single z]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hdrop1 : (hjExpand (α i) (q i)).drop 1 = (hjExpand (α i) (q i)).tail := by
      cases h : hjExpand (α i) (q i) with
      | nil => exact absurd h hne
      | cons a rest => rfl
    simp only [starHarmonicTestVector, z, zero_add, hdrop1,
      minusContinuant_tail_hjExpand (hinv.q_pos i) (hinv.q_lt_alpha i) (hinv.coprime i)]
  · intro j _ hj
    refine ite_eq_right_iff.mpr fun hj0 ↦ absurd ?_ hj
    ext; exact hj0
  · intro h; exact absurd (Finset.mem_univ z) h

/-- **Arm-harmonic test vector quadratic identity**: under normalized Seifert invariants, there
exists an explicit nonzero integer vector `x` on `TauCeti.hjStarPlumbing b α q` that is harmonic
at every arm vertex and whose self-intersection equals
`(∏ i, α i)² * seifertPlumbingEulerNumber b α q`. -/
theorem hjStarPlumbing_exists_harmonicTestVector {b : ℤ} {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) :
    ∃ x : StarVertex (fun i ↦ (hjExpand (α i) (q i)).length) → ℤ,
      x ≠ 0 ∧
      (∀ i j, ((hjStarPlumbing b α q).intersectionMatrix.mulVec x) (some ⟨i, j⟩) = 0) ∧
      (((hjStarPlumbing b α q).intersectionForm x x : ℤ) : ℚ) =
        ((∏ i : Fin r, (α i : ℚ)) ^ 2) * seifertPlumbingEulerNumber b α q := by
  refine ⟨starHarmonicTestVector α q, starHarmonicTestVector_ne_zero hinv,
    fun i j ↦ starHarmonicTestVector_mulVec_some hinv i j, ?_⟩
  set P := hjStarPlumbing b α q
  set x := starHarmonicTestVector α q
  have hform : P.intersectionForm x x = (P.intersectionMatrix.mulVec x) none * x none := by
    rw [← P.sum_intersectionMatrix_mulVec_mul x x, Fintype.sum_option, Fintype.sum_sigma]
    have hzero :
        (∑ i : Fin r, ∑ j : Fin (hjExpand (α i) (q i)).length,
          (P.intersectionMatrix.mulVec x) (some ⟨i, j⟩) * x (some ⟨i, j⟩)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [starHarmonicTestVector_mulVec_some hinv i j, zero_mul]
    rw [hzero, add_zero]
  rw [hform, starHarmonicTestVector_mulVec_none hinv]
  change (((-b * ((∏ i : Fin r, α i : ℕ) : ℤ) +
      ∑ i : Fin r, ((∏ k ∈ Finset.univ.erase i, α k : ℕ) : ℤ) * (q i : ℤ)) *
      ((∏ i : Fin r, α i : ℕ) : ℤ) : ℤ) : ℚ) =
    (∏ i : Fin r, (α i : ℚ)) ^ 2 * seifertPlumbingEulerNumber b α q
  push_cast
  have hterm : ∀ i : Fin r,
      (∏ k ∈ Finset.univ.erase i, (α k : ℚ)) * (q i : ℚ) =
        (∏ k : Fin r, (α k : ℚ)) * ((q i : ℚ) / (α i : ℚ)) := fun i ↦ by
    have hα_ne : (α i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hinv.α_pos i).ne'
    have hprod : (∏ k ∈ Finset.univ.erase i, (α k : ℚ)) * (α i : ℚ) = ∏ k : Fin r, (α k : ℚ) :=
      Finset.prod_erase_mul Finset.univ (fun k ↦ (α k : ℚ)) (Finset.mem_univ i)
    field_simp [hα_ne]
    linear_combination (q i : ℚ) * hprod
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.mul_sum, seifertPlumbingEulerNumber_def]
  ring

/-- **Exact negative-definiteness criterion for Hirzebruch–Jung star plumbings**: under normalized
Seifert invariants `0 < q i < α i` with `Nat.Coprime (α i) (q i)`, `TauCeti.hjStarPlumbing b α q`
is negative definite if and only if its Seifert plumbing Euler number is strictly negative. -/
theorem hjStarPlumbing_isNegativeDefinite_iff {b : ℤ} {r : ℕ} {α q : Fin r → ℕ}
    (hinv : IsNormalizedSeifertInvariants α q) :
    (hjStarPlumbing b α q).IsNegativeDefinite ↔ seifertPlumbingEulerNumber b α q < 0 := by
  constructor
  · intro hneg
    obtain ⟨x, hx_ne, _, hquad⟩ := hjStarPlumbing_exists_harmonicTestVector (b := b) hinv
    have hlt_int : (hjStarPlumbing b α q).intersectionForm x x < 0 :=
      hneg.intersectionForm_self_neg hx_ne
    have hlt_Q : (((hjStarPlumbing b α q).intersectionForm x x : ℤ) : ℚ) < 0 := by
      exact_mod_cast hlt_int
    rw [hquad] at hlt_Q
    have hprod_pos : (0 : ℚ) < ∏ i : Fin r, (α i : ℚ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hinv.α_pos i)
    have : (0 : ℚ) < (∏ i : Fin r, (α i : ℚ)) ^ 2 := pow_pos hprod_pos 2
    nlinarith
  · intro heuler
    exact hjStarPlumbing_isNegativeDefinite hinv.q_pos hinv.q_lt_alpha hinv.coprime
      ((seifertPlumbingEulerNumber_lt_zero_iff b α q).mp heuler)

/-- Exact relation between the maximal-residue plumbing Euler number (`q i = α i - 1`) and the
`S²`-base Seifert orbifold Euler characteristic `TauCeti.seifertOrbifoldEulerChar 2 α`. -/
theorem seifertPlumbingEulerNumber_pred (b : ℤ) {r : ℕ} {α : Fin r → ℕ}
    (hα : ∀ i : Fin r, 1 ≤ α i) :
    seifertPlumbingEulerNumber b α (fun i ↦ α i - 1) =
      (2 - b : ℚ) - seifertOrbifoldEulerChar 2 α := by
  rw [seifertPlumbingEulerNumber_def, seifertOrbifoldEulerChar_def]
  have hsum :
      (∑ i : Fin r, (((α i - 1 : ℕ) : ℚ) / (α i : ℚ))) =
        ∑ i : Fin r, (1 - (α i : ℚ)⁻¹) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 1 ≤ α i := hα i
    have hne : (α i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hi, Nat.cast_one]
    field_simp [hne]
  rw [hsum]
  push_cast
  ring

/-- For central framing `-2` and maximal residues `q i = α i - 1` (`2 ≤ α i`), the star-shaped
plumbing is negative definite if and only if the `S²`-base Seifert orbifold Euler characteristic
is strictly positive. -/
theorem hjStarPlumbing_two_pred_isNegativeDefinite_iff_orbifoldEulerChar_pos {r : ℕ}
    {α : Fin r → ℕ} (hα : ∀ i : Fin r, 2 ≤ α i) :
    (hjStarPlumbing 2 α (fun i ↦ α i - 1)).IsNegativeDefinite ↔
      0 < seifertOrbifoldEulerChar 2 α := by
  rw [hjStarPlumbing_isNegativeDefinite_iff (isNormalizedSeifertInvariants_pred hα),
    seifertPlumbingEulerNumber_pred 2 (fun i ↦ le_trans (by decide) (hα i))]
  norm_num

private lemma vec3_pred_eq (a b c : ℕ) :
    (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) = fun i : Fin 3 ↦ ![a, b, c] i - 1 := by
  funext i
  fin_cases i <;> rfl

/-- **Three-fiber ADE/Platonic negative-definiteness equivalence**: for `2 ≤ a ≤ b ≤ c`, the
`-2`-framed three-leg Hirzebruch–Jung star plumbing with residues `(a - 1, b - 1, c - 1)` is
negative definite if and only if `(a, b, c)` is a spherical parameter signature. -/
theorem hjStarPlumbing_threeFiber_isNegativeDefinite_iff_spherical {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (hjStarPlumbing 2 ![a, b, c] ![a - 1, b - 1, c - 1]).IsNegativeDefinite ↔
      IsSphericalParameterSignature a b c := by
  have hα : ∀ i : Fin 3, 2 ≤ ![a, b, c] i := fun i ↦ by fin_cases i <;> dsimp <;> omega
  rw [vec3_pred_eq, hjStarPlumbing_two_pred_isNegativeDefinite_iff_orbifoldEulerChar_pos hα]
  exact (seifertOrbifoldEulerChar_threeFiber_sign (by omega) hab hbc).1

/-- **Three-fiber Euclidean bridge**: for every Euclidean signature `(3, 3, 3)`, `(2, 4, 4)`, or
`(2, 3, 6)`, the `-2`-framed star plumbing has vanishing Euler number, fails to be negative
definite, and the regular fiber `h` has infinite order in the corresponding genus-`0` orientable
Seifert group. -/
theorem hjStarPlumbing_threeFiber_euclidean_bridge {a b c : ℕ}
    (hE : IsEuclideanSignature a b c) :
    seifertPlumbingEulerNumber 2 ![a, b, c] ![a - 1, b - 1, c - 1] = 0 ∧
      ¬ (hjStarPlumbing 2 ![a, b, c] ![a - 1, b - 1, c - 1]).IsNegativeDefinite ∧
      ¬ IsOfFinOrder
        (OrientableSeifertGroup.h :
          OrientableSeifertGroup 0 3 (-2) (fun _ ↦ 1) (fun _ ↦ 1)
            ![a, b, c] (fun i ↦ (![a - 1, b - 1, c - 1] i : ℤ))) := by
  have hbounds : 2 ≤ a ∧ a ≤ b ∧ b ≤ c := by
    rw [isEuclideanSignature_rows_iff] at hE
    rcases hE with h | h | h <;> cases h <;> decide
  have hα2 : ∀ i : Fin 3, 2 ≤ ![a, b, c] i := fun i ↦ by fin_cases i <;> dsimp <;> omega
  have hα1 : ∀ i : Fin 3, 1 ≤ ![a, b, c] i := fun i ↦ le_trans (by decide) (hα2 i)
  have hα0 : ∀ i : Fin 3, 0 < ![a, b, c] i := fun i ↦ lt_of_lt_of_le (by decide) (hα2 i)
  have horb : seifertOrbifoldEulerChar 2 ![a, b, c] = 0 :=
    (seifertOrbifoldEulerChar_threeFiber_sign (by omega) hbounds.2.1 hbounds.2.2).2.1.mpr hE
  have heuler : seifertPlumbingEulerNumber 2 ![a, b, c] ![a - 1, b - 1, c - 1] = 0 := by
    rw [vec3_pred_eq, seifertPlumbingEulerNumber_pred 2 hα1, horb]
    norm_num
  refine ⟨heuler, ?_, not_isOfFinOrder_h_of_seifertPlumbingEulerNumber_eq_zero hα0 heuler⟩
  rw [vec3_pred_eq, hjStarPlumbing_two_pred_isNegativeDefinite_iff_orbifoldEulerChar_pos hα2, horb]
  exact lt_irrefl 0

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

-- Non-vacuity witness 1: Brieskorn `Σ(2, 3, 5)` (`E₈`) has normalized Seifert invariants
-- `![2, 3, 5]` and `![1, 2, 4]`, positive orbifold Euler characteristic `1 / 30`, negative plumbing
-- Euler number `-1 / 30`, negative-definite star plumbing, Hirzebruch–Jung leg expansions `[2]`,
-- `[2, 2]`, and `[2, 2, 2, 2]`, and core stabilizer of cardinality `5` on the `(1, 5)` solid torus.
private theorem witness_brieskorn235_e8 :
    IsNormalizedSeifertInvariants ![2, 3, 5] ![1, 2, 4] ∧
      seifertOrbifoldEulerChar 2 ![2, 3, 5] = 1 / 30 ∧
      seifertPlumbingEulerNumber 2 ![2, 3, 5] ![1, 2, 4] = -1 / 30 ∧
      (hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).IsNegativeDefinite ∧
      hjFraction (hjExpand 2 1) = 2 / 1 ∧
      hjFraction (hjExpand 3 2) = 3 / 2 ∧
      hjFraction (hjExpand 5 4) = 5 / 4 ∧
      Nat.card (seifertStabilizer 1 (5 : ℤ)
        (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1)) = 5 := by
  have hinv : IsNormalizedSeifertInvariants ![2, 3, 5] ![1, 2, 4] := by
    intro i; fin_cases i <;> decide
  have horb : seifertOrbifoldEulerChar 2 ![2, 3, 5] = 1 / 30 := by
    rw [seifertOrbifoldEulerChar_threeFiber_eq]; norm_num
  have heuler : seifertPlumbingEulerNumber 2 ![2, 3, 5] ![1, 2, 4] = -1 / 30 := by
    rw [seifertPlumbingEulerNumber_def, Fin.sum_univ_three]; norm_num
  have hneg : (hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).IsNegativeDefinite :=
    (hjStarPlumbing_isNegativeDefinite_iff hinv).mpr (by rw [heuler]; norm_num)
  refine ⟨hinv, horb, heuler, hneg, ?_, ?_, ?_, ?_⟩
  · have h0 := starPlumbing_hirzebruchJung_continuedFrac (b := 2) hinv 0
    have h0eq := h0.1
    have h0fr := h0.2.1
    rw [h0eq] at h0fr
    simpa only [Matrix.cons_val_zero, Nat.cast_ofNat, Nat.cast_one] using h0fr
  · have h1 := starPlumbing_hirzebruchJung_continuedFrac (b := 2) hinv 1
    have h1eq := h1.1
    have h1fr := h1.2.1
    rw [h1eq] at h1fr
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_ofNat] using h1fr
  · have h2 := starPlumbing_hirzebruchJung_continuedFrac (b := 2) hinv 2
    have h2eq := h2.1
    have h2fr := h2.2.1
    rw [h2eq] at h2fr
    simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_ofNat] using h2fr
  · exact seifertStabilizer_exceptionalMultiplicity (p := 1) (α := 5) (by decide) rfl

-- Non-vacuity witness 2: Affine `Ẽ₆` `(3, 3, 3)` has vanishing orbifold Euler characteristic
-- and plumbing Euler number, is not negative definite, and its regular fiber `h` is central and of
-- infinite order in
-- `OrientableSeifertGroup 0 3 (-2) (fun _ ↦ 1) (fun _ ↦ 1) ![3, 3, 3] ![2, 2, 2]`.
private theorem witness_affineE6_threeThreeThree :
    IsNormalizedSeifertInvariants ![3, 3, 3] ![2, 2, 2] ∧
      seifertOrbifoldEulerChar 2 ![3, 3, 3] = 0 ∧
      seifertPlumbingEulerNumber 2 ![3, 3, 3] ![2, 2, 2] = 0 ∧
      ¬ (hjStarPlumbing 2 ![3, 3, 3] ![2, 2, 2]).IsNegativeDefinite ∧
      ((OrientableSeifertGroup.h :
          OrientableSeifertGroup 0 3 (-2) (fun _ ↦ 1) (fun _ ↦ 1) ![3, 3, 3] ![2, 2, 2]) ∈
        Subgroup.center
          (OrientableSeifertGroup 0 3 (-2) (fun _ ↦ 1) (fun _ ↦ 1) ![3, 3, 3] ![2, 2, 2])) ∧
      ¬ IsOfFinOrder
        (OrientableSeifertGroup.h :
          OrientableSeifertGroup 0 3 (-2) (fun _ ↦ 1) (fun _ ↦ 1) ![3, 3, 3] ![2, 2, 2]) := by
  have hinv : IsNormalizedSeifertInvariants ![3, 3, 3] ![2, 2, 2] := by
    intro i; fin_cases i <;> decide
  have horb : seifertOrbifoldEulerChar 2 ![3, 3, 3] = 0 := by
    rw [seifertOrbifoldEulerChar_threeFiber_eq]; norm_num
  have hE : IsEuclideanSignature 3 3 3 :=
    (isEuclideanSignature_rows_iff 3 3 3).mpr (Or.inl rfl)
  have hbridge := hjStarPlumbing_threeFiber_euclidean_bridge hE
  have hβ_eq :
      (fun i : Fin 3 ↦ (((![3 - 1, 3 - 1, 3 - 1] : Fin 3 → ℕ) i) : ℤ)) =
        (![2, 2, 2] : Fin 3 → ℤ) := by
    funext i; fin_cases i <;> rfl
  refine ⟨hinv, horb, ?_, ?_, orientableSeifertGroup_zero_h_mem_center, ?_⟩
  · simpa using hbridge.1
  · simpa using hbridge.2.1
  · have hinf := hbridge.2.2
    rw [hβ_eq] at hinf
    exact hinf

-- Non-vacuity witness 3: Hyperbolic `(2, 3, 7)` has orbifold Euler characteristic `-1 / 42`;
-- at central framing `-2` its plumbing Euler number is `1 / 42` and the star plumbing is not
-- negative definite, whereas at central framing `-3` its plumbing Euler number is `-41 / 42` and
-- the star plumbing is negative definite.
private theorem witness_hyperbolic237 :
    IsNormalizedSeifertInvariants ![2, 3, 7] ![1, 2, 6] ∧
      seifertOrbifoldEulerChar 2 ![2, 3, 7] = -1 / 42 ∧
      seifertPlumbingEulerNumber 2 ![2, 3, 7] ![1, 2, 6] = 1 / 42 ∧
      ¬ (hjStarPlumbing 2 ![2, 3, 7] ![1, 2, 6]).IsNegativeDefinite ∧
      seifertPlumbingEulerNumber 3 ![2, 3, 7] ![1, 2, 6] = -41 / 42 ∧
      (hjStarPlumbing 3 ![2, 3, 7] ![1, 2, 6]).IsNegativeDefinite := by
  have hinv : IsNormalizedSeifertInvariants ![2, 3, 7] ![1, 2, 6] := by
    intro i; fin_cases i <;> decide
  have horb : seifertOrbifoldEulerChar 2 ![2, 3, 7] = -1 / 42 := by
    rw [seifertOrbifoldEulerChar_threeFiber_eq]; norm_num
  have he2 : seifertPlumbingEulerNumber 2 ![2, 3, 7] ![1, 2, 6] = 1 / 42 := by
    rw [seifertPlumbingEulerNumber_def, Fin.sum_univ_three]; norm_num
  have he3 : seifertPlumbingEulerNumber 3 ![2, 3, 7] ![1, 2, 6] = -41 / 42 := by
    rw [seifertPlumbingEulerNumber_def, Fin.sum_univ_three]; norm_num
  refine ⟨hinv, horb, he2, ?_, he3, ?_⟩
  · rw [hjStarPlumbing_isNegativeDefinite_iff hinv, he2]
    norm_num
  · rw [hjStarPlumbing_isNegativeDefinite_iff hinv, he3]
    norm_num

end PaperLib.LowDimTopology.Seifert
