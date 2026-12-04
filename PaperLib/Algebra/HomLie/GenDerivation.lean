module

public import PaperLib.Algebra.HomLie.Basic
import Mathlib.Tactic.Abel

/-!
# Generalized Derivations, Quasi-Centroids, and Centroids of Hom-Lie Algebras

This module defines generalized derivation triples `(d, d', d'')`
(`HomLieAlgebra.IsGenDerivTriple`), generalized derivations (`HomLieAlgebra.IsGenDerivation`),
`α`-derivations (`HomLieAlgebra.IsAlphaDerivation`), quasi-centroids
(`HomLieAlgebra.IsQuasiCentroid`), and centroids (`HomLieAlgebra.IsCentroid`) of a Hom-Lie algebra
`H = (L, [-,-], α)` over an arbitrary commutative ring `R`, together with their `R`-submodule
structures and inclusions, under standard Lean axioms.

## Main declarations

- `HomLieAlgebra.IsGenDerivTriple`, `HomLieAlgebra.genDerivTripleSubmodule`: triples `(d, d', d'')`
  commuting with `H.twist` and satisfying `[d a, α b] + [α a, d' b] = d'' [a, b]`.
- `HomLieAlgebra.IsGenDerivation`: predicate `∃ d' d'', H.IsGenDerivTriple d d' d''`.
- `HomLieAlgebra.IsAlphaDerivation`, `HomLieAlgebra.alphaDerivationSubmodule`,
  `HomLieAlgebra.isAlphaDerivation_iff_genDerivTriple`: `α`-derivations `(d, d, d)`.
- `HomLieAlgebra.IsQuasiCentroid`, `HomLieAlgebra.quasiCentroidSubmodule`,
  `HomLieAlgebra.isQuasiCentroid_iff_diag`: quasi-centroids `(κ, -κ, 0)` and equivalence with
  diagonal vanishing `[α a, κ a] = 0` when `2` is invertible.
- `HomLieAlgebra.IsCentroid`, `HomLieAlgebra.centroidSubmodule`,
  `HomLieAlgebra.centroid_le_quasiCentroid`: centroids `(0, κ, κ)` and the inclusion
  `C(H) ≤ QC(H)`.
-/

public section

open PaperLib

universe u v

namespace HomLieAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- A triple `(d, d', d'')` of `R`-linear endomorphisms is a *generalized derivation triple* of a
Hom-Lie algebra `H` if `[d a, α b] + [α a, d' b] = d'' [a, b]` for all `a, b : L` and each of
`d, d', d''` commutes with `H.twist`. -/
@[expose]
def IsGenDerivTriple (H : HomLieAlgebra R L) (d d' d'' : L →ₗ[R] L) : Prop :=
  (∀ a b : L,
    H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d' b) = d'' (H.bracket a b)) ∧
    d.comp H.twist = H.twist.comp d ∧ d'.comp H.twist = H.twist.comp d' ∧
    d''.comp H.twist = H.twist.comp d''

/-- Definitional unfolding of `HomLieAlgebra.IsGenDerivTriple`. -/
theorem isGenDerivTriple_def (H : HomLieAlgebra R L) (d d' d'' : L →ₗ[R] L) :
    IsGenDerivTriple H d d' d'' = ((∀ a b : L,
        H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d' b) = d'' (H.bracket a b)) ∧
      d.comp H.twist = H.twist.comp d ∧ d'.comp H.twist = H.twist.comp d' ∧
      d''.comp H.twist = H.twist.comp d'') := rfl

/-- Characterization of `HomLieAlgebra.IsGenDerivTriple`. -/
theorem isGenDerivTriple_iff (H : HomLieAlgebra R L) (d d' d'' : L →ₗ[R] L) :
    IsGenDerivTriple H d d' d'' ↔
      (∀ a b : L,
        H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d' b) = d'' (H.bracket a b)) ∧
      d.comp H.twist = H.twist.comp d ∧ d'.comp H.twist = H.twist.comp d' ∧
      d''.comp H.twist = H.twist.comp d'' := by
  rw [isGenDerivTriple_def]

variable (R) in
/-- The `R`-submodule `Δ(H)` of generalized derivation triples `(d, d', d'')`. -/
@[expose]
def genDerivTripleSubmodule (H : HomLieAlgebra R L) :
    Submodule R ((L →ₗ[R] L) × (L →ₗ[R] L) × (L →ₗ[R] L)) where
  carrier := { p | IsGenDerivTriple H p.1 p.2.1 p.2.2 }
  zero_mem' := by simp [IsGenDerivTriple]
  add_mem' {p q} hp hq := by
    have hp' := (isGenDerivTriple_iff H p.1 p.2.1 p.2.2).mp hp
    have hq' := (isGenDerivTriple_iff H q.1 q.2.1 q.2.2).mp hq
    refine (isGenDerivTriple_iff H (p + q).1 (p + q).2.1 (p + q).2.2).mpr ⟨fun a b ↦ ?_,
      by simp [LinearMap.add_comp, LinearMap.comp_add, hp'.2.1, hq'.2.1],
      by simp [LinearMap.add_comp, LinearMap.comp_add, hp'.2.2.1, hq'.2.2.1],
      by simp [LinearMap.add_comp, LinearMap.comp_add, hp'.2.2.2, hq'.2.2.2]⟩
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, H.bracket_add_right]
    rw [← hp'.1 a b, ← hq'.1 a b]; abel
  smul_mem' c {p} hp := by
    have hp' := (isGenDerivTriple_iff H p.1 p.2.1 p.2.2).mp hp
    refine (isGenDerivTriple_iff H (c • p).1 (c • p).2.1 (c • p).2.2).mpr ⟨fun a b ↦ ?_,
      by simp [LinearMap.smul_comp, LinearMap.comp_smul, hp'.2.1],
      by simp [LinearMap.smul_comp, LinearMap.comp_smul, hp'.2.2.1],
      by simp [LinearMap.smul_comp, LinearMap.comp_smul, hp'.2.2.2]⟩
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul]
    rw [← smul_add, hp'.1 a b]

/-- Membership in `HomLieAlgebra.genDerivTripleSubmodule`. -/
@[simp, grind =]
theorem mem_genDerivTripleSubmodule (H : HomLieAlgebra R L)
    (p : (L →ₗ[R] L) × (L →ₗ[R] L) × (L →ₗ[R] L)) :
    p ∈ genDerivTripleSubmodule R H ↔ IsGenDerivTriple H p.1 p.2.1 p.2.2 := Iff.rfl

/-- `d` is a *generalized derivation* of `H` if there exist `d', d''` with `(d, d', d'') ∈ Δ(H)`.
-/
@[expose]
def IsGenDerivation (H : HomLieAlgebra R L) (d : L →ₗ[R] L) : Prop :=
  ∃ d' d'' : L →ₗ[R] L, IsGenDerivTriple H d d' d''

/-- Definitional unfolding of `HomLieAlgebra.IsGenDerivation`. -/
theorem isGenDerivation_def (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    IsGenDerivation H d = (∃ d' d'' : L →ₗ[R] L, IsGenDerivTriple H d d' d'') := rfl

/-- Characterization of `HomLieAlgebra.IsGenDerivation`. -/
theorem isGenDerivation_iff (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    IsGenDerivation H d ↔ ∃ d' d'' : L →ₗ[R] L, IsGenDerivTriple H d d' d'' := by
  rw [isGenDerivation_def]

/-- `d` is an *`α`-derivation* of `H` if `d` commutes with `H.twist` and
`d [a, b] = [d a, α b] + [α a, d b]`. -/
@[expose]
def IsAlphaDerivation (H : HomLieAlgebra R L) (d : L →ₗ[R] L) : Prop :=
  d.comp H.twist = H.twist.comp d ∧
    ∀ a b : L, d (H.bracket a b) = H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d b)

/-- Definitional unfolding of `HomLieAlgebra.IsAlphaDerivation`. -/
theorem isAlphaDerivation_def (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    IsAlphaDerivation H d = (d.comp H.twist = H.twist.comp d ∧ ∀ a b : L,
      d (H.bracket a b) = H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d b)) := rfl

/-- Characterization of `HomLieAlgebra.IsAlphaDerivation`. -/
theorem isAlphaDerivation_iff (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    IsAlphaDerivation H d ↔ d.comp H.twist = H.twist.comp d ∧ ∀ a b : L,
      d (H.bracket a b) = H.bracket (d a) (H.twist b) + H.bracket (H.twist a) (d b) := by
  rw [isAlphaDerivation_def]

/-- Characterization of `α`-derivations via `Δ(H)`:
`H.IsAlphaDerivation d ↔ H.IsGenDerivTriple d d d`. -/
theorem isAlphaDerivation_iff_genDerivTriple (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    IsAlphaDerivation H d ↔ IsGenDerivTriple H d d d := by
  simp only [isAlphaDerivation_iff, isGenDerivTriple_iff, and_self]
  exact ⟨fun ⟨hc, hbr⟩ ↦ ⟨fun a b ↦ (hbr a b).symm, hc⟩,
    fun ⟨hbr, hc⟩ ↦ ⟨hc, fun a b ↦ (hbr a b).symm⟩⟩

variable (R) in
/-- The `R`-submodule of `α`-derivations of `H`. -/
@[expose]
def alphaDerivationSubmodule (H : HomLieAlgebra R L) : Submodule R (L →ₗ[R] L) where
  carrier := { d | IsAlphaDerivation H d }
  zero_mem' := by simp [IsAlphaDerivation]
  add_mem' {d₁ d₂} h₁ h₂ := by
    have h₁' := (isAlphaDerivation_iff H d₁).mp h₁
    have h₂' := (isAlphaDerivation_iff H d₂).mp h₂
    refine (isAlphaDerivation_iff H (d₁ + d₂)).mpr
      ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁'.1, h₂'.1], fun a b ↦ ?_⟩
    simp only [LinearMap.add_apply, h₁'.2 a b, h₂'.2 a b, H.bracket_add_left, H.bracket_add_right]
    abel
  smul_mem' c {d} h := by
    have h' := (isAlphaDerivation_iff H d).mp h
    exact (isAlphaDerivation_iff H (c • d)).mpr
      ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h'.1],
        fun a b ↦ by simp [h'.2 a b, smul_add]⟩

/-- Membership in `HomLieAlgebra.alphaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_alphaDerivationSubmodule (H : HomLieAlgebra R L) (d : L →ₗ[R] L) :
    d ∈ alphaDerivationSubmodule R H ↔ IsAlphaDerivation H d := Iff.rfl

/-- `κ` belongs to the *quasi-centroid* `QC(H)` if `(κ, -κ, 0) ∈ Δ(H)`. -/
@[expose]
def IsQuasiCentroid (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) : Prop :=
  IsGenDerivTriple H κ (-κ) 0

/-- Definitional unfolding of `HomLieAlgebra.IsQuasiCentroid`. -/
theorem isQuasiCentroid_def (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    IsQuasiCentroid H κ = IsGenDerivTriple H κ (-κ) 0 := rfl

/-- Characterization of `QC(H)`: `[κ a, α b] = [α a, κ b]` for all `a, b` and
`κ ∘ α = α ∘ κ`. -/
theorem isQuasiCentroid_iff (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    IsQuasiCentroid H κ ↔
      (∀ a b : L, H.bracket (κ a) (H.twist b) = H.bracket (H.twist a) (κ b)) ∧
        κ.comp H.twist = H.twist.comp κ := by
  rw [isQuasiCentroid_def, isGenDerivTriple_iff]
  refine ⟨fun ⟨hbr, hc, _, _⟩ ↦ ⟨fun a b ↦ ?_, hc⟩, fun ⟨hbr, hc⟩ ↦ ⟨fun a b ↦ ?_, hc, ?_, ?_⟩⟩
  · have h := hbr a b; simp only [LinearMap.neg_apply, map_neg, LinearMap.zero_apply] at h
    exact sub_eq_zero.mp (by rw [← h]; abel)
  · simp only [LinearMap.neg_apply, map_neg, LinearMap.zero_apply, hbr a b]; abel
  · simp [LinearMap.neg_comp, LinearMap.comp_neg, hc]
  · simp

/-- Equivalence between the quasi-centroid condition and diagonal vanishing `[α a, κ a] = 0` when
`2` is invertible in `R`. -/
theorem isQuasiCentroid_iff_diag (H : HomLieAlgebra R L) [Invertible (2 : R)]
    (κ : L →ₗ[R] L) :
    IsQuasiCentroid H κ ↔
      (∀ a : L, H.bracket (H.twist a) (κ a) = 0) ∧ κ.comp H.twist = H.twist.comp κ := by
  rw [isQuasiCentroid_iff]
  refine ⟨fun ⟨hbr, hc⟩ ↦ ⟨fun a ↦ ?_, hc⟩, fun ⟨hdiag, hc⟩ ↦ ⟨fun a b ↦ ?_, hc⟩⟩
  · have h := hbr a a; rw [H.bracket_skew (κ a) (H.twist a)] at h
    have h2 : (2 : R) • H.bracket (H.twist a) (κ a) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h.symm
    simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2
  · have hp := hdiag (a + b)
    simp only [map_add, LinearMap.add_apply, hdiag a, hdiag b, zero_add, add_zero] at hp
    rw [H.bracket_skew (H.twist b) (κ a)] at hp; exact neg_add_eq_zero.mp hp

variable (R) in
/-- The `R`-submodule `QC(H)` of quasi-centroids of `H`. -/
@[expose]
def quasiCentroidSubmodule (H : HomLieAlgebra R L) : Submodule R (L →ₗ[R] L) where
  carrier := { κ | IsQuasiCentroid H κ }
  zero_mem' := by simp [IsQuasiCentroid, IsGenDerivTriple]
  add_mem' {κ₁ κ₂} h₁ h₂ := by
    have h₁' := (isQuasiCentroid_iff H κ₁).mp h₁; have h₂' := (isQuasiCentroid_iff H κ₂).mp h₂
    exact (isQuasiCentroid_iff H (κ₁ + κ₂)).mpr
      ⟨fun a b ↦ by simp [H.bracket_add_right, h₁'.1 a b, h₂'.1 a b],
        by simp [LinearMap.add_comp, LinearMap.comp_add, h₁'.2, h₂'.2]⟩
  smul_mem' c {κ} h := by
    have h' := (isQuasiCentroid_iff H κ).mp h
    exact (isQuasiCentroid_iff H (c • κ)).mpr
      ⟨fun a b ↦ by simp [h'.1 a b], by simp [LinearMap.smul_comp, LinearMap.comp_smul, h'.2]⟩

/-- Membership in `HomLieAlgebra.quasiCentroidSubmodule`. -/
@[simp, grind =]
theorem mem_quasiCentroidSubmodule (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    κ ∈ quasiCentroidSubmodule R H ↔ IsQuasiCentroid H κ := Iff.rfl

/-- `κ` belongs to the *centroid* `C(H)` if `(0, κ, κ) ∈ Δ(H)`. -/
@[expose]
def IsCentroid (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) : Prop :=
  IsGenDerivTriple H 0 κ κ

/-- Definitional unfolding of `HomLieAlgebra.IsCentroid`. -/
theorem isCentroid_def (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    IsCentroid H κ = IsGenDerivTriple H 0 κ κ := rfl

/-- Symmetry characterization of the centroid: `(0, κ, κ) ∈ Δ(H) ↔ (κ, 0, κ) ∈ Δ(H)`. -/
theorem isCentroid_iff_left (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    IsCentroid H κ ↔ IsGenDerivTriple H κ 0 κ := by
  rw [isCentroid_def, isGenDerivTriple_iff, isGenDerivTriple_iff]
  refine ⟨fun ⟨hbr, _, hc, _⟩ ↦ ⟨fun a b ↦ ?_, hc, by simp, hc⟩,
    fun ⟨hbr, hc, _, _⟩ ↦ ⟨fun a b ↦ ?_, by simp, hc, hc⟩⟩
  · have h := hbr b a; simp only [LinearMap.zero_apply, H.bracket_zero_left, zero_add] at h
    rw [H.bracket_skew (H.twist b) (κ a), H.bracket_skew b a, map_neg] at h
    simpa only [LinearMap.zero_apply, H.bracket_zero_right, add_zero] using neg_inj.mp h
  · have h := hbr b a; simp only [LinearMap.zero_apply, H.bracket_zero_right, add_zero] at h
    rw [H.bracket_skew (κ b) (H.twist a), H.bracket_skew b a, map_neg] at h
    simpa only [LinearMap.zero_apply, H.bracket_zero_left, zero_add] using neg_inj.mp h

/-- Characterization of `C(H)`: `κ [a, b] = [κ a, α b] ∧ κ [a, b] = [α a, κ b] ∧ κ ∘ α = α ∘ κ`.
-/
theorem isCentroid_iff (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    IsCentroid H κ ↔
      (∀ a b : L, κ (H.bracket a b) = H.bracket (κ a) (H.twist b)) ∧
        (∀ a b : L, κ (H.bracket a b) = H.bracket (H.twist a) (κ b)) ∧
        κ.comp H.twist = H.twist.comp κ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hr, hc⟩ ↦ ?_⟩
  · have hr := (isGenDerivTriple_iff H 0 κ κ).mp h
    have hl := (isGenDerivTriple_iff H κ 0 κ).mp ((isCentroid_iff_left H κ).mp h)
    exact ⟨fun a b ↦ by simpa using (hl.1 a b).symm,
      fun a b ↦ by simpa using (hr.1 a b).symm, hr.2.2.1⟩
  · rw [isCentroid_def, isGenDerivTriple_iff]
    exact ⟨fun a b ↦ by simp [hr a b], by simp, hc, hc⟩

variable (R) in
/-- The `R`-submodule `C(H)` of centroids of `H`. -/
@[expose]
def centroidSubmodule (H : HomLieAlgebra R L) : Submodule R (L →ₗ[R] L) where
  carrier := { κ | IsCentroid H κ }
  zero_mem' := by simp [IsCentroid, IsGenDerivTriple]
  add_mem' {κ₁ κ₂} h₁ h₂ := by
    have h₁' := (isCentroid_iff H κ₁).mp h₁; have h₂' := (isCentroid_iff H κ₂).mp h₂
    exact (isCentroid_iff H (κ₁ + κ₂)).mpr ⟨fun a b ↦ by simp [h₁'.1 a b, h₂'.1 a b],
      fun a b ↦ by simp [H.bracket_add_right, h₁'.2.1 a b, h₂'.2.1 a b],
      by simp [LinearMap.add_comp, LinearMap.comp_add, h₁'.2.2, h₂'.2.2]⟩
  smul_mem' c {κ} h := by
    have h' := (isCentroid_iff H κ).mp h
    exact (isCentroid_iff H (c • κ)).mpr ⟨fun a b ↦ by simp [h'.1 a b],
      fun a b ↦ by simp [h'.2.1 a b], by simp [LinearMap.smul_comp, LinearMap.comp_smul, h'.2.2]⟩

/-- Membership in `HomLieAlgebra.centroidSubmodule`. -/
@[simp, grind =]
theorem mem_centroidSubmodule (H : HomLieAlgebra R L) (κ : L →ₗ[R] L) :
    κ ∈ centroidSubmodule R H ↔ IsCentroid H κ := Iff.rfl

variable (R) in
/-- Every centroid lies in the quasi-centroid: `C(H) ≤ QC(H)`. -/
theorem centroid_le_quasiCentroid (H : HomLieAlgebra R L) :
    centroidSubmodule R H ≤ quasiCentroidSubmodule R H := by
  intro κ hκ
  rw [mem_centroidSubmodule, isCentroid_iff] at hκ
  rw [mem_quasiCentroidSubmodule, isQuasiCentroid_iff]
  exact ⟨fun a b ↦ (hκ.1 a b).symm.trans (hκ.2.1 a b), hκ.2.2⟩

end HomLieAlgebra
