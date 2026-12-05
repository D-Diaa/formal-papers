module

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Cast.Lemmas

import Mathlib.Tactic.LinearCombination

/-!
# Self-Dual Configurations and Projective Plane Realizations over Fields

This module develops abstract self-duality for incidence configurations `(P, L)` alongside linear
realizations in `ℙ K (Fin 3 → K)` over an arbitrary field `K` under standard Lean axioms. Every
`ProjectivePlaneRealization K P L` embeds points and lines injectively into `ℙ K (Fin 3 → K)` via
`Projectivization.orthogonal`, implying partial linearity and Levi girth at least `6`, and admits
duality, isomorphism pullback, scalar extension along `K →+* F`, and characteristic-zero integer
coordinate construction. Benchmark witnesses realize the `{3_2}` triangle over every field and
prove Fano's `(2 : K) = 0` obstruction on `(ZMod 7, FanoCyclicLine)` alongside its `ZMod 2`
realization.

## Main declarations

- `Configuration.IsSelfDual`, `Configuration.Iso.isSelfDual_iff`, `Configuration.IsSelfDual.dual`,
  `Configuration.IsSelfDual.card_points_eq_card_lines`,
  `Configuration.IsSelfDual.isSymmetricConfig_of_isPointRegular`,
  `Configuration.IsSelfDual.isSymmetricConfig_of_isLineRegular`: self-duality, invariance,
  equicardinality, and upgrade of one-sided regularity to `IsSymmetricConfig`.
- `Configuration.ProjectivePlaneRealization`, `Configuration.intCastVec`,
  `Configuration.ProjectivePlaneRealization.partialLinear`,
  `Configuration.ProjectivePlaneRealization.six_le_egirth_leviGraph`,
  `Configuration.ProjectivePlaneRealization.dual`,
  `Configuration.ProjectivePlaneRealization.compIso`,
  `Configuration.ProjectivePlaneRealization.mapRingHom`,
  `Configuration.ProjectivePlaneRealization.ofIntCoords`: projective-plane realizations over `K`,
  partial linearity, Levi girth `≥ 6`, functoriality, and integer-coordinate construction.
- `Configuration.TriangleConfigLine`, `Configuration.triangleRealization`,
  `Configuration.fanoRealizationZModTwo`, `Configuration.two_eq_zero_of_fano_realization`,
  `Configuration.not_nonempty_projectivePlaneRealization_fano_of_charZero`: `{3_2}` triangle
  realization over any field, `ZMod 2` Fano realization, and characteristic-two obstruction.
-/

public section

namespace Configuration

open Matrix
open scoped LinearAlgebra.Projectivization

section SelfDual
/-- An incidence configuration `(P, L)` is *self-dual* if it admits a correlation onto
`(Dual L, Dual P)`. -/
def IsSelfDual (P L : Type*) [Membership P L] : Prop := Nonempty (Iso P L (Dual L) (Dual P))

/-- Definitional unfolding of `Configuration.IsSelfDual`. -/
lemma isSelfDual_def (P L : Type*) [Membership P L] :
    IsSelfDual P L = Nonempty (Iso P L (Dual L) (Dual P)) := by rfl

@[simp, grind =] lemma isSelfDual_iff {P L : Type*} [Membership P L] :
    IsSelfDual P L ↔ Nonempty (Iso P L (Dual L) (Dual P)) := Iff.rfl

/-- Any correlation `e : Iso P L (Dual L) (Dual P)` witnesses `IsSelfDual P L`. -/
lemma Iso.isSelfDual {P L : Type*} [Membership P L] (e : Iso P L (Dual L) (Dual P)) :
    IsSelfDual P L := ⟨e⟩

/-- Any polarity `hπ : IsPolarity π` witnesses `IsSelfDual P L` via symmetric polar incidence. -/
lemma IsPolarity.isSelfDual {P L : Type*} [Membership P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) : IsSelfDual P L :=
  ⟨⟨π.pointEquiv, Dual.toDual.trans (π.pointEquiv.symm.trans Dual.toDual), fun {p l} ↦ by
    change Dual.ofDual (Dual.toDual (π.pointEquiv.symm (Dual.toDual l))) ∈
      Dual.ofDual (π.pointEquiv p) ↔ p ∈ l
    rw [Dual.ofDual_toDual, hπ.mem_pointEquiv_comm, Equiv.apply_symm_apply, Dual.ofDual_toDual]⟩⟩

/-- Self-duality is invariant under incidence isomorphism. -/
lemma Iso.isSelfDual_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) : IsSelfDual P₁ L₁ ↔ IsSelfDual P₂ L₂ :=
  ⟨fun ⟨c⟩ ↦ ⟨(e.symm.trans c).trans e.dual⟩, fun ⟨c⟩ ↦ ⟨(e.trans c).trans e.symm.dual⟩⟩

/-- If `(P, L)` is self-dual, then its dual configuration `(Dual L, Dual P)` is self-dual. -/
lemma IsSelfDual.dual {P L : Type*} [Membership P L] (h : IsSelfDual P L) :
    IsSelfDual (Dual L) (Dual P) := let ⟨e⟩ := h; ⟨e.dual⟩

/-- Canonical incidence isomorphism between `(P, L)` and `(Dual (Dual P), Dual (Dual L))`. -/
def Dual.doubleDualIso (P L : Type*) [Membership P L] :
    Iso P L (Dual (Dual P)) (Dual (Dual L)) :=
  ⟨Dual.toDual.trans Dual.toDual, Dual.toDual.trans Dual.toDual, Iff.rfl⟩

/-- `(Dual L, Dual P)` is self-dual if and only if `(P, L)` is self-dual. -/
lemma isSelfDual_dual_iff {P L : Type*} [Membership P L] :
    IsSelfDual (Dual L) (Dual P) ↔ IsSelfDual P L :=
  ⟨fun h ↦ (Dual.doubleDualIso P L).isSelfDual_iff.mpr h.dual, IsSelfDual.dual⟩

/-- Every self-dual configuration has equal point and line `Nat.card`. -/
theorem IsSelfDual.card_points_eq_card_lines {P L : Type*} [Membership P L]
    (h : IsSelfDual P L) : Nat.card P = Nat.card L :=
  let ⟨e⟩ := h; Nat.card_congr (e.pointEquiv.trans Dual.ofDual)

/-- Every finite self-dual configuration has `Fintype.card P = Fintype.card L`. -/
theorem IsSelfDual.fintypeCard_points_eq_fintypeCard_lines {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] (h : IsSelfDual P L) : Fintype.card P = Fintype.card L :=
  let ⟨e⟩ := h; Fintype.card_congr (e.pointEquiv.trans Dual.ofDual)

/-- A self-dual `k`-point-regular configuration is automatically `k`-symmetric. -/
theorem IsSelfDual.isSymmetricConfig_of_isPointRegular {P L : Type*} [Membership P L] {k : ℕ}
    (h : IsSelfDual P L) [IsPointRegular P L k] : IsSymmetricConfig P L k := by
  obtain ⟨e⟩ := h; have : IsLineRegular P L k := e.isLineRegular_iff.mpr inferInstance; exact {}

/-- A self-dual `k`-line-regular configuration is automatically `k`-symmetric. -/
theorem IsSelfDual.isSymmetricConfig_of_isLineRegular {P L : Type*} [Membership P L] {k : ℕ}
    (h : IsSelfDual P L) [IsLineRegular P L k] : IsSymmetricConfig P L k := by
  obtain ⟨e⟩ := h; have : IsPointRegular P L k := e.isPointRegular_iff.mpr inferInstance; exact {}
end SelfDual

section ProjectiveRealization
/-- Faithful realization of an incidence configuration `(P, L)` in `ℙ K (Fin 3 → K)` over a
field `K`, characterizing `p ∈ l` via `Projectivization.orthogonal`. -/
@[ext]
structure ProjectivePlaneRealization (K P L : Type*) [Field K] [Membership P L] where
  /-- Homogeneous point embedding into `ℙ K (Fin 3 → K)`. -/
  pointMap : P → ℙ K (Fin 3 → K)
  /-- Homogeneous line-covector embedding into `ℙ K (Fin 3 → K)`. -/
  lineMap : L → ℙ K (Fin 3 → K)
  /-- Distinct abstract points map to distinct projective points. -/
  pointMap_injective : Function.Injective pointMap
  /-- Distinct abstract lines map to distinct projective lines. -/
  lineMap_injective : Function.Injective lineMap
  /-- Incidence holds if and only if homogeneous coordinates are orthogonal. -/
  mem_iff : ∀ {p : P} {l : L}, p ∈ l ↔ (pointMap p).orthogonal (lineMap l)

variable {K P L : Type*} [Field K] [Membership P L]

@[simp, grind =] lemma ProjectivePlaneRealization.orthogonal_iff
    (R : ProjectivePlaneRealization K P L) {p : P} {l : L} :
    (R.pointMap p).orthogonal (R.lineMap l) ↔ p ∈ l := R.mem_iff.symm

/-- Every configuration realizable in `ℙ K (Fin 3 → K)` over a field `K` is partial linear. -/
theorem ProjectivePlaneRealization.partialLinear
    (R : ProjectivePlaneRealization K P L) : PartialLinear P L where
  eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂ :=
    (ofField.eq_or_eq_of_orthogonal (R.mem_iff.mp h₁₁) (R.mem_iff.mp h₂₁)
      (R.mem_iff.mp h₁₂) (R.mem_iff.mp h₂₂)).imp
      (fun hp ↦ R.pointMap_injective hp) (fun hl ↦ R.lineMap_injective hl)

/-- The Levi incidence graph of any projectively realizable configuration has girth `≥ 6`. -/
theorem ProjectivePlaneRealization.six_le_egirth_leviGraph
    (R : ProjectivePlaneRealization K P L) : 6 ≤ (leviGraph P L).egirth :=
  (six_le_egirth_leviGraph_iff_partialLinear (P := P) (L := L)).mpr R.partialLinear

/-- Dual projective plane realization of `(Dual L, Dual P)` obtained by swapping embeddings. -/
def ProjectivePlaneRealization.dual (R : ProjectivePlaneRealization K P L) :
    ProjectivePlaneRealization K (Dual L) (Dual P) where
  pointMap l := R.lineMap (Dual.ofDual l)
  lineMap p := R.pointMap (Dual.ofDual p)
  pointMap_injective := R.lineMap_injective.comp Dual.ofDual.injective
  lineMap_injective := R.pointMap_injective.comp Dual.ofDual.injective
  mem_iff {_ _} := by rw [← Dual.ofDual_mem, R.mem_iff, Projectivization.orthogonal_comm]

@[simp, grind =] lemma ProjectivePlaneRealization.dual_pointMap
    (R : ProjectivePlaneRealization K P L) (l : Dual L) :
    R.dual.pointMap l = R.lineMap (Dual.ofDual l) := by rfl

@[simp, grind =] lemma ProjectivePlaneRealization.dual_lineMap
    (R : ProjectivePlaneRealization K P L) (p : Dual P) :
    R.dual.lineMap p = R.pointMap (Dual.ofDual p) := by rfl

/-- Pullback of a projective plane realization along an incidence isomorphism `e`. -/
def ProjectivePlaneRealization.compIso {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (R : ProjectivePlaneRealization K P₂ L₂) (e : Iso P₁ L₁ P₂ L₂) :
    ProjectivePlaneRealization K P₁ L₁ where
  pointMap p := R.pointMap (e.pointEquiv p)
  lineMap l := R.lineMap (e.lineEquiv l)
  pointMap_injective := R.pointMap_injective.comp e.pointEquiv.injective
  lineMap_injective := R.lineMap_injective.comp e.lineEquiv.injective
  mem_iff := e.mem_iff.symm.trans R.mem_iff

@[simp, grind =] lemma ProjectivePlaneRealization.compIso_pointMap
    {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (R : ProjectivePlaneRealization K P₂ L₂) (e : Iso P₁ L₁ P₂ L₂) (p : P₁) :
    (R.compIso e).pointMap p = R.pointMap (e.pointEquiv p) := by rfl

@[simp, grind =] lemma ProjectivePlaneRealization.compIso_lineMap
    {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (R : ProjectivePlaneRealization K P₂ L₂) (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    (R.compIso e).lineMap l = R.lineMap (e.lineEquiv l) := by rfl
end ProjectiveRealization

section ScalarAndIntCoords
private def ringHomVecSemilinearMap {K F : Type*} [Semiring K] [Semiring F] (φ : K →+* F) :
    (Fin 3 → K) →ₛₗ[φ] (Fin 3 → F) :=
  ⟨⟨fun v i ↦ φ (v i), fun u v ↦ funext fun i ↦ map_add φ (u i) (v i)⟩,
    fun c v ↦ funext fun i ↦ map_mul φ c (v i)⟩

private lemma ringHomVecSemilinearMap_injective {K F : Type*} [Field K] [Field F] (φ : K →+* F) :
    Function.Injective (ringHomVecSemilinearMap φ) :=
  fun _ _ h ↦ funext fun i ↦ φ.injective (congrFun h i)

/-- Induced projective map `ℙ K (Fin 3 → K) → ℙ F (Fin 3 → F)` along `φ : K →+* F`. -/
def projectivePlaneMapRingHom {K F : Type*} [Field K] [Field F] (φ : K →+* F) :
    ℙ K (Fin 3 → K) → ℙ F (Fin 3 → F) :=
  Projectivization.map (ringHomVecSemilinearMap φ) (ringHomVecSemilinearMap_injective φ)

@[simp, grind =] lemma projectivePlaneMapRingHom_mk {K F : Type*} [Field K] [Field F]
    (φ : K →+* F) (v : Fin 3 → K) (hv : v ≠ 0) :
    projectivePlaneMapRingHom φ (Projectivization.mk K v hv) =
      Projectivization.mk F (fun i ↦ φ (v i))
        (fun h ↦ hv (funext fun i ↦ φ.injective (by simpa using congrFun h i))) :=
  Projectivization.map_mk _ _ v hv

/-- `projectivePlaneMapRingHom φ` is injective for any field homomorphism `φ : K →+* F`. -/
theorem projectivePlaneMapRingHom_injective {K F : Type*} [Field K] [Field F] (φ : K →+* F) :
    Function.Injective (projectivePlaneMapRingHom φ) := by
  intro x y
  induction x using Projectivization.ind with | h u hu =>
  induction y using Projectivization.ind with | h v hv =>
  rw [projectivePlaneMapRingHom_mk, projectivePlaneMapRingHom_mk,
    Projectivization.mk_eq_mk_iff_crossProduct_eq_zero,
    Projectivization.mk_eq_mk_iff_crossProduct_eq_zero]
  have hcross : crossProduct (fun i ↦ φ (u i)) (fun i ↦ φ (v i)) =
      ringHomVecSemilinearMap φ (crossProduct u v) := by
    ext i; fin_cases i <;> simp [ringHomVecSemilinearMap, cross_apply]
  rw [hcross]
  exact (map_eq_zero_iff (ringHomVecSemilinearMap φ) (ringHomVecSemilinearMap_injective φ)).mp

/-- `projectivePlaneMapRingHom φ` preserves and reflects projective orthogonality. -/
@[simp, grind =] theorem orthogonal_projectivePlaneMapRingHom_iff
    {K F : Type*} [Field K] [Field F] (φ : K →+* F) {x y : ℙ K (Fin 3 → K)} :
    (projectivePlaneMapRingHom φ x).orthogonal (projectivePlaneMapRingHom φ y) ↔
      x.orthogonal y := by
  induction x using Projectivization.ind with | h u hu =>
  induction y using Projectivization.ind with | h v hv =>
  rw [projectivePlaneMapRingHom_mk, projectivePlaneMapRingHom_mk,
    Projectivization.orthogonal_mk, Projectivization.orthogonal_mk]
  have hdot : dotProduct (fun i ↦ φ (u i)) (fun i ↦ φ (v i)) = φ (dotProduct u v) := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, map_eq_zero_iff φ φ.injective]

/-- Scalar extension of a projective plane realization along `φ : K →+* F`. -/
noncomputable def ProjectivePlaneRealization.mapRingHom {K F P L : Type*} [Field K] [Field F]
    [Membership P L] (φ : K →+* F) (R : ProjectivePlaneRealization K P L) :
    ProjectivePlaneRealization F P L where
  pointMap p := projectivePlaneMapRingHom φ (R.pointMap p)
  lineMap l := projectivePlaneMapRingHom φ (R.lineMap l)
  pointMap_injective := (projectivePlaneMapRingHom_injective φ).comp R.pointMap_injective
  lineMap_injective := (projectivePlaneMapRingHom_injective φ).comp R.lineMap_injective
  mem_iff := R.mem_iff.trans (orthogonal_projectivePlaneMapRingHom_iff φ).symm

@[simp, grind =] lemma ProjectivePlaneRealization.mapRingHom_pointMap
    {K F P L : Type*} [Field K] [Field F] [Membership P L]
    (φ : K →+* F) (R : ProjectivePlaneRealization K P L) (p : P) :
    (R.mapRingHom φ).pointMap p = projectivePlaneMapRingHom φ (R.pointMap p) := by rfl

@[simp, grind =] lemma ProjectivePlaneRealization.mapRingHom_lineMap
    {K F P L : Type*} [Field K] [Field F] [Membership P L]
    (φ : K →+* F) (R : ProjectivePlaneRealization K P L) (l : L) :
    (R.mapRingHom φ).lineMap l = projectivePlaneMapRingHom φ (R.lineMap l) := by rfl

/-- Coordinatewise integer cast from `Fin 3 → ℤ` into `Fin 3 → K`. -/
def intCastVec (K : Type*) [Ring K] (v : Fin 3 → ℤ) : Fin 3 → K := fun i ↦ (v i : K)

/-- Definitional unfolding of `Configuration.intCastVec`. -/
lemma intCastVec_def (K : Type*) [Ring K] (v : Fin 3 → ℤ) :
    intCastVec K v = fun i ↦ (v i : K) := by rfl

@[simp, grind =] lemma intCastVec_apply (K : Type*) [Ring K] (v : Fin 3 → ℤ) (i : Fin 3) :
    intCastVec K v i = (v i : K) := by rfl

/-- Over a characteristic-zero ring, `intCastVec K v = 0` holds if and only if `v = 0`. -/
@[simp, grind =] lemma intCastVec_eq_zero_iff (K : Type*) [Ring K] [CharZero K] {v : Fin 3 → ℤ} :
    intCastVec K v = 0 ↔ v = 0 := by simp [funext_iff, intCastVec]

/-- `intCastVec K` intertwines `dotProduct` with integer casting. -/
@[simp, grind =] lemma dotProduct_intCastVec (K : Type*) [Ring K] (v w : Fin 3 → ℤ) :
    dotProduct (intCastVec K v) (intCastVec K w) = ((dotProduct v w : ℤ) : K) := by
  simp [dotProduct, Fin.sum_univ_three]

/-- `intCastVec K` commutes with the three-dimensional cross product. -/
@[simp, grind =] lemma crossProduct_intCastVec (K : Type*) [CommRing K] (v w : Fin 3 → ℤ) :
    crossProduct (intCastVec K v) (intCastVec K w) = intCastVec K (crossProduct v w) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma intCoord_mk_injective (K : Type*) [Field K] [CharZero K] {α : Type*}
    (c : α → Fin 3 → ℤ) (hc_ne : ∀ a, c a ≠ 0)
    (hc_inj : ∀ a₁ a₂, a₁ ≠ a₂ → crossProduct (c a₁) (c a₂) ≠ 0) :
    Function.Injective fun a ↦
      Projectivization.mk K (intCastVec K (c a)) ((intCastVec_eq_zero_iff K).not.mpr (hc_ne a)) :=
  fun a₁ a₂ h ↦ by
    by_contra hne
    rw [Projectivization.mk_eq_mk_iff_crossProduct_eq_zero, crossProduct_intCastVec,
      intCastVec_eq_zero_iff] at h
    exact hc_inj a₁ a₂ hne h

/-- Construct a projective plane realization over any characteristic-zero field `K` from nonzero
integer coordinate tables with nonvanishing pairwise cross products and dot-product incidence. -/
noncomputable def ProjectivePlaneRealization.ofIntCoords (K : Type*) [Field K] [CharZero K]
    {P L : Type*} [Membership P L] (pCoord : P → Fin 3 → ℤ) (lCoord : L → Fin 3 → ℤ)
    (hp_ne : ∀ p, pCoord p ≠ 0) (hl_ne : ∀ l, lCoord l ≠ 0)
    (hp_inj : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (pCoord p₁) (pCoord p₂) ≠ 0)
    (hl_inj : ∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (lCoord l₁) (lCoord l₂) ≠ 0)
    (hinc : ∀ p l, p ∈ l ↔ dotProduct (pCoord p) (lCoord l) = 0) :
    ProjectivePlaneRealization K P L where
  pointMap p :=
    Projectivization.mk K (intCastVec K (pCoord p)) ((intCastVec_eq_zero_iff K).not.mpr (hp_ne p))
  lineMap l :=
    Projectivization.mk K (intCastVec K (lCoord l)) ((intCastVec_eq_zero_iff K).not.mpr (hl_ne l))
  pointMap_injective := intCoord_mk_injective K pCoord hp_ne hp_inj
  lineMap_injective := intCoord_mk_injective K lCoord hl_ne hl_inj
  mem_iff {_ _} := by
    rw [Projectivization.orthogonal_mk, dotProduct_intCastVec, Int.cast_eq_zero, hinc]

@[simp, grind =] lemma ProjectivePlaneRealization.ofIntCoords_pointMap
    (K : Type*) [Field K] [CharZero K] {P L : Type*} [Membership P L]
    (pCoord : P → Fin 3 → ℤ) (lCoord : L → Fin 3 → ℤ)
    (hp_ne : ∀ p, pCoord p ≠ 0) (hl_ne : ∀ l, lCoord l ≠ 0)
    (hp_inj : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (pCoord p₁) (pCoord p₂) ≠ 0)
    (hl_inj : ∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (lCoord l₁) (lCoord l₂) ≠ 0)
    (hinc : ∀ p l, p ∈ l ↔ dotProduct (pCoord p) (lCoord l) = 0) (p : P) :
    (ofIntCoords K pCoord lCoord hp_ne hl_ne hp_inj hl_inj hinc).pointMap p =
      Projectivization.mk K (intCastVec K (pCoord p))
        ((intCastVec_eq_zero_iff K).not.mpr (hp_ne p)) := by rfl

@[simp, grind =] lemma ProjectivePlaneRealization.ofIntCoords_lineMap
    (K : Type*) [Field K] [CharZero K] {P L : Type*} [Membership P L]
    (pCoord : P → Fin 3 → ℤ) (lCoord : L → Fin 3 → ℤ)
    (hp_ne : ∀ p, pCoord p ≠ 0) (hl_ne : ∀ l, lCoord l ≠ 0)
    (hp_inj : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (pCoord p₁) (pCoord p₂) ≠ 0)
    (hl_inj : ∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (lCoord l₁) (lCoord l₂) ≠ 0)
    (hinc : ∀ p l, p ∈ l ↔ dotProduct (pCoord p) (lCoord l) = 0) (l : L) :
    (ofIntCoords K pCoord lCoord hp_ne hl_ne hp_inj hl_inj hinc).lineMap l =
      Projectivization.mk K (intCastVec K (lCoord l))
        ((intCastVec_eq_zero_iff K).not.mpr (hl_ne l)) := by rfl
end ScalarAndIntCoords

section Benchmarks
/-- Dedicated line carrier for the `{3_2}` projective triangle configuration on `Fin 3`, where
`p ∈ l` holds if and only if `p ≠ l.val`. -/
@[ext]
structure TriangleConfigLine where
  /-- Coordinate index of the opposite vertex omitted by the side line. -/
  val : Fin 3

/-- Decidable equality on `Configuration.TriangleConfigLine`. -/
instance instDecidableEqTriangleConfigLine : DecidableEq TriangleConfigLine :=
  fun x y ↦ decidable_of_iff (x.val = y.val) TriangleConfigLine.ext_iff.symm

namespace TriangleConfigLine
/-- Canonical equivalence between `TriangleConfigLine` and `Fin 3`. -/
def equiv : TriangleConfigLine ≃ Fin 3 :=
  ⟨TriangleConfigLine.val, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance on `TriangleConfigLine` via `Fin 3`. -/
instance instFintype : Fintype TriangleConfigLine := Fintype.ofEquiv (Fin 3) equiv.symm

/-- `Nontrivial` instance on `TriangleConfigLine`. -/
instance instNontrivial : Nontrivial TriangleConfigLine := equiv.nontrivial

/-- Opposite-vertex incidence on `(Fin 3, TriangleConfigLine)`: `p ∈ l` iff `p ≠ l.val`. -/
instance instMembership : Membership (Fin 3) TriangleConfigLine := ⟨fun l p ↦ p ≠ l.val⟩

@[simp, grind =] lemma mem_iff {p : Fin 3} {l : TriangleConfigLine} : p ∈ l ↔ p ≠ l.val := Iff.rfl

/-- Decidable point-line incidence on `(Fin 3, TriangleConfigLine)`. -/
instance instDecidableMem (p : Fin 3) (l : TriangleConfigLine) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (p ≠ l.val))
end TriangleConfigLine

/-- Standard coordinate basis vectors `![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]` in `Fin 3 → K`. -/
def triangleBasisVec (K : Type*) [Zero K] [One K] : Fin 3 → Fin 3 → K
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]

/-- Each standard coordinate vector `triangleBasisVec K i` is nonzero when `(1 : K) ≠ 0`. -/
lemma triangleBasisVec_ne_zero (K : Type*) [Zero K] [One K] [NeZero (1 : K)] (i : Fin 3) :
    triangleBasisVec K i ≠ 0 := by
  intro h; fin_cases i
  · exact one_ne_zero (congrFun h 0)
  · exact one_ne_zero (congrFun h 1)
  · exact one_ne_zero (congrFun h 2)

private lemma triangleBasisVec_mk_injective (K : Type*) [Field K] :
    Function.Injective fun i : Fin 3 ↦
      Projectivization.mk K (triangleBasisVec K i) (triangleBasisVec_ne_zero K i) := by
  intro i j h; by_contra hne
  rw [Projectivization.mk_eq_mk_iff_crossProduct_eq_zero] at h
  fin_cases i <;> fin_cases j <;> simp_all [triangleBasisVec, cross_apply]

/-- Projective plane realization of `(Fin 3, TriangleConfigLine)` over any field `K` via
`![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]`. -/
def triangleRealization (K : Type*) [Field K] :
    ProjectivePlaneRealization K (Fin 3) TriangleConfigLine where
  pointMap p := Projectivization.mk K (triangleBasisVec K p) (triangleBasisVec_ne_zero K p)
  lineMap l := Projectivization.mk K (triangleBasisVec K l.val) (triangleBasisVec_ne_zero K l.val)
  pointMap_injective := triangleBasisVec_mk_injective K
  lineMap_injective _ _ h := TriangleConfigLine.ext (triangleBasisVec_mk_injective K h)
  mem_iff {p l} := by
    rw [TriangleConfigLine.mem_iff, Projectivization.orthogonal_mk]
    rcases l with ⟨j⟩; fin_cases p <;> fin_cases j <;>
      simp [triangleBasisVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] lemma triangleRealization_pointMap (K : Type*) [Field K] (p : Fin 3) :
    (triangleRealization K).pointMap p =
      Projectivization.mk K (triangleBasisVec K p) (triangleBasisVec_ne_zero K p) := by rfl

@[simp, grind =] lemma triangleRealization_lineMap
    (K : Type*) [Field K] (l : TriangleConfigLine) :
    (triangleRealization K).lineMap l =
      Projectivization.mk K (triangleBasisVec K l.val)
        (triangleBasisVec_ne_zero K l.val) := by rfl

/-- `(Fin 3, TriangleConfigLine)` is partial linear. -/
instance instPartialLinearTriangleConfig : PartialLinear (Fin 3) TriangleConfigLine :=
  (triangleRealization (ZMod 2)).partialLinear

/-- Canonical polarity on `(Fin 3, TriangleConfigLine)` sending vertex `p` to side `⟨p⟩`. -/
def trianglePolarity :
    Iso (Fin 3) TriangleConfigLine (Dual TriangleConfigLine) (Dual (Fin 3)) where
  pointEquiv := ⟨fun p ↦ Dual.toDual ⟨p⟩, fun l ↦ (Dual.ofDual l).val,
    fun _ ↦ rfl, fun l ↦ Dual.ofDual.injective (TriangleConfigLine.ext rfl)⟩
  lineEquiv := ⟨fun l ↦ Dual.toDual l.val, fun p ↦ ⟨Dual.ofDual p⟩,
    fun l ↦ TriangleConfigLine.ext rfl, fun p ↦ Dual.ofDual.injective rfl⟩
  mem_iff' {p l} := by
    change Dual.toDual (⟨p⟩ : TriangleConfigLine) ∈ Dual.toDual l.val ↔ p ∈ l
    rw [Dual.mem_toDual, TriangleConfigLine.mem_iff, TriangleConfigLine.mem_iff, ne_comm]

/-- `trianglePolarity` is an involutive polarity on `(Fin 3, TriangleConfigLine)`. -/
theorem isPolarity_trianglePolarity : IsPolarity trianglePolarity := fun _ ↦ rfl

/-- The `{3_2}` triangle configuration `(Fin 3, TriangleConfigLine)` is self-dual. -/
theorem isSelfDual_triangleConfig : IsSelfDual (Fin 3) TriangleConfigLine :=
  isPolarity_trianglePolarity.isSelfDual

/-- The `{3_2}` triangle configuration `(Fin 3, TriangleConfigLine)` is `2`-symmetric. -/
instance instIsSymmetricConfigTriangleConfig :
    IsSymmetricConfig (Fin 3) TriangleConfigLine 2 where
  lineCount_eq p := by rw [lineCount, Nat.card_eq_fintype_card]; fin_cases p <;> decide
  pointCount_eq l := by
    rcases l with ⟨i⟩; rw [pointCount, Nat.card_eq_fintype_card]; fin_cases i <;> decide

/-- The cyclic Fano configuration `(ZMod 7, FanoCyclicLine)` is self-dual. -/
theorem isSelfDual_fanoCyclic : IsSelfDual (ZMod 7) FanoCyclicLine := fanoPolarity.isSelfDual

private def fanoPointVec : ZMod 7 → Fin 3 → ZMod 2
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 0]
  | 4 => ![0, 1, 1] | 5 => ![1, 1, 1] | 6 => ![1, 0, 1]

private def fanoLineVec (l : FanoCyclicLine) : Fin 3 → ZMod 2 :=
  match l.shift with
  | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![1, 1, 0] | 3 => ![1, 1, 1]
  | 4 => ![0, 1, 1] | 5 => ![1, 0, 1] | 6 => ![0, 1, 0]

private lemma fanoPointVec_ne_zero (p : ZMod 7) : fanoPointVec p ≠ 0 := by revert p; decide

private lemma fanoLineVec_ne_zero (l : FanoCyclicLine) : fanoLineVec l ≠ 0 := by
  rcases l with ⟨s⟩; revert s; decide

/-- Explicit projective plane realization of `(ZMod 7, FanoCyclicLine)` over `ZMod 2`. -/
def fanoRealizationZModTwo :
    ProjectivePlaneRealization (ZMod 2) (ZMod 7) FanoCyclicLine where
  pointMap p := Projectivization.mk (ZMod 2) (fanoPointVec p) (fanoPointVec_ne_zero p)
  lineMap l := Projectivization.mk (ZMod 2) (fanoLineVec l) (fanoLineVec_ne_zero l)
  pointMap_injective p₁ p₂ h := by
    by_contra hne; rw [Projectivization.mk_eq_mk_iff_crossProduct_eq_zero] at h
    revert p₁ p₂ hne h; decide
  lineMap_injective l₁ l₂ h := by
    rcases l₁ with ⟨s₁⟩; rcases l₂ with ⟨s₂⟩; congr; by_contra hne
    rw [Projectivization.mk_eq_mk_iff_crossProduct_eq_zero] at h
    change crossProduct (fanoLineVec ⟨s₁⟩) (fanoLineVec ⟨s₂⟩) = 0 at h
    revert s₁ s₂ hne h; decide
  mem_iff {p l} := by
    rcases l with ⟨s⟩; rw [Projectivization.orthogonal_mk]
    change p ∈ (⟨s⟩ : FanoCyclicLine) ↔ dotProduct (fanoPointVec p) (fanoLineVec ⟨s⟩) = 0
    revert p s; decide

private lemma cramer_cross_smul {R : Type*} [CommRing R] (a b c d : Fin 3 → R) :
    ((a ⨯₃ b) ⬝ᵥ c) • d =
      ((d ⨯₃ b) ⬝ᵥ c) • a + ((a ⨯₃ d) ⬝ᵥ c) • b + ((a ⨯₃ b) ⬝ᵥ d) • c := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cross_dot_rep_ne_zero_of_fano {K : Type*} [Field K]
    (R : ProjectivePlaneRealization K (ZMod 7) FanoCyclicLine) (p q r s : ZMod 7)
    (h : p ≠ q ∧ p ∈ (⟨s⟩ : FanoCyclicLine) ∧ q ∈ (⟨s⟩ : FanoCyclicLine) ∧
      r ∉ (⟨s⟩ : FanoCyclicLine)) :
    (((R.pointMap p).rep ⨯₃ (R.pointMap q).rep) ⬝ᵥ (R.pointMap r).rep) ≠ 0 := by
  rcases h with ⟨hpq, hp, hq, hr⟩; intro hdot
  have hne_pt : R.pointMap p ≠ R.pointMap q := R.pointMap_injective.ne hpq
  have hcross : (R.pointMap p).rep ⨯₃ (R.pointMap q).rep ≠ 0 := fun hc ↦ hne_pt <| by
    rw [← Projectivization.mk_rep (R.pointMap p), ← Projectivization.mk_rep (R.pointMap q),
      Projectivization.mk_eq_mk_iff_crossProduct_eq_zero]; exact hc
  let L' : ℙ K (Fin 3 → K) := Projectivization.mk K _ hcross
  have hpL' : (R.pointMap p).orthogonal L' := by
    rw [← Projectivization.mk_rep (R.pointMap p), Projectivization.orthogonal_mk]
    exact dot_self_cross _ _
  have hqL' : (R.pointMap q).orthogonal L' := by
    rw [← Projectivization.mk_rep (R.pointMap q), Projectivization.orthogonal_mk]
    exact dot_cross_self _ _
  have hLeq : L' = R.lineMap ⟨s⟩ :=
    (ofField.eq_or_eq_of_orthogonal hpL' hqL' (R.mem_iff.mp hp) (R.mem_iff.mp hq)).resolve_left
      hne_pt
  have hrL' : (R.pointMap r).orthogonal L' := by
    rw [← Projectivization.mk_rep (R.pointMap r), Projectivization.orthogonal_mk, dotProduct_comm]
    exact hdot
  exact hr (R.mem_iff.mpr (hLeq ▸ hrL' : (R.pointMap r).orthogonal (R.lineMap ⟨s⟩)))

private lemma mk_smul_rep_eq {K : Type*} [Field K] {x : ℙ K (Fin 3 → K)} {c : K} (hc : c ≠ 0) :
    Projectivization.mk K (c • x.rep) (smul_ne_zero hc x.rep_ne_zero) = x := by
  conv_rhs => rw [← Projectivization.mk_rep x]
  rw [Projectivization.mk_eq_mk_iff']; exact ⟨c, rfl⟩

private lemma dotProduct_zero_of_pointMap_eq_mk {K : Type*} [Field K]
    (R : ProjectivePlaneRealization K (ZMod 7) FanoCyclicLine)
    {p : ZMod 7} (s : ZMod 7) {v : Fin 3 → K} (hv : v ≠ 0)
    (hp : R.pointMap p = Projectivization.mk K v hv) :
    p ∈ (⟨s⟩ : FanoCyclicLine) ↔ v ⬝ᵥ (R.lineMap ⟨s⟩).rep = 0 := by
  conv_lhs => rw [R.mem_iff, hp, ← Projectivization.mk_rep (R.lineMap ⟨s⟩)]
  exact Projectivization.orthogonal_mk hv (R.lineMap ⟨s⟩).rep_ne_zero

private lemma fano_diag_sum_eq_mk {K : Type*} [Field K]
    (R : ProjectivePlaneRealization K (ZMod 7) FanoCyclicLine) (d p q r s₁ s₂ : ZMod 7)
    (hcfg : p ≠ q ∧ s₁ ≠ s₂ ∧ d ∈ (⟨s₁⟩ : FanoCyclicLine) ∧ d ∈ (⟨s₂⟩ : FanoCyclicLine) ∧
      p ∈ (⟨s₁⟩ : FanoCyclicLine) ∧ q ∈ (⟨s₁⟩ : FanoCyclicLine) ∧
      r ∈ (⟨s₂⟩ : FanoCyclicLine) ∧ (6 : ZMod 7) ∈ (⟨s₂⟩ : FanoCyclicLine))
    {u v t w6 : Fin 3 → K} {hu : u ≠ 0} {hv : v ≠ 0} {ht : t ≠ 0} {hw6 : w6 ≠ 0}
    (hw6_eq : w6 = u + v + t)
    (hmp : R.pointMap p = Projectivization.mk K u hu)
    (hmq : R.pointMap q = Projectivization.mk K v hv)
    (hmr : R.pointMap r = Projectivization.mk K t ht)
    (hm6 : R.pointMap 6 = Projectivization.mk K w6 hw6) :
    ∃ huv : u + v ≠ 0, R.pointMap d = Projectivization.mk K (u + v) huv := by
  rcases hcfg with ⟨hpq, hs, hd₁, hd₂, hp₁, hq₁, hr₂, h6₂⟩
  have huv : u + v ≠ 0 := fun h ↦ R.pointMap_injective.ne hpq <| by
    rw [hmp, hmq, Projectivization.mk_eq_mk_iff']
    exact ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  refine ⟨huv, ?_⟩
  have hlne : R.lineMap ⟨s₁⟩ ≠ R.lineMap ⟨s₂⟩ :=
    R.lineMap_injective.ne fun h ↦ hs (congrArg CyclicLine.shift h)
  have hu₁ := (dotProduct_zero_of_pointMap_eq_mk R s₁ hu hmp).mp hp₁
  have hv₁ := (dotProduct_zero_of_pointMap_eq_mk R s₁ hv hmq).mp hq₁
  have ht₂ := (dotProduct_zero_of_pointMap_eq_mk R s₂ ht hmr).mp hr₂
  have hs₂ := (dotProduct_zero_of_pointMap_eq_mk R s₂ hw6 hm6).mp h6₂
  have ho₁ : (Projectivization.mk K (u + v) huv).orthogonal (R.lineMap ⟨s₁⟩) := by
    rw [← Projectivization.mk_rep (R.lineMap ⟨s₁⟩), Projectivization.orthogonal_mk,
      add_dotProduct, hu₁, hv₁, add_zero]
  have ho₂ : (Projectivization.mk K (u + v) huv).orthogonal (R.lineMap ⟨s₂⟩) := by
    rw [← Projectivization.mk_rep (R.lineMap ⟨s₂⟩), Projectivization.orthogonal_mk]
    rw [hw6_eq, add_dotProduct] at hs₂; linear_combination hs₂ - ht₂
  exact (ofField.eq_or_eq_of_orthogonal (R.mem_iff.mp hd₁) ho₁ (R.mem_iff.mp hd₂)
    ho₂).resolve_right hlne

/-- **Fano's characteristic-two theorem**: if `(ZMod 7, FanoCyclicLine)` admits a projective plane
realization over a field `K`, then `(2 : K) = 0`. -/
theorem two_eq_zero_of_fano_realization {K : Type*} [Field K]
    (R : ProjectivePlaneRealization K (ZMod 7) FanoCyclicLine) : (2 : K) = 0 := by
  let u : ZMod 7 → Fin 3 → K := fun p ↦ (R.pointMap p).rep
  have hc_t := cross_dot_rep_ne_zero_of_fano R 2 4 5 1 (by decide)
  have hc_x := cross_dot_rep_ne_zero_of_fano R 6 4 5 3 (by decide)
  have hc_y := cross_dot_rep_ne_zero_of_fano R 2 6 5 6 (by decide)
  have hc_z := cross_dot_rep_ne_zero_of_fano R 2 4 6 1 (by decide)
  let x : Fin 3 → K := ((u 6 ⨯₃ u 4) ⬝ᵥ u 5) • u 2
  let y : Fin 3 → K := ((u 2 ⨯₃ u 6) ⬝ᵥ u 5) • u 4
  let z : Fin 3 → K := ((u 2 ⨯₃ u 4) ⬝ᵥ u 6) • u 5
  have hx : x ≠ 0 := smul_ne_zero hc_x (R.pointMap 2).rep_ne_zero
  have hy : y ≠ 0 := smul_ne_zero hc_y (R.pointMap 4).rep_ne_zero
  have hz : z ≠ 0 := smul_ne_zero hc_z (R.pointMap 5).rep_ne_zero
  have hcramer : ((u 2 ⨯₃ u 4) ⬝ᵥ u 5) • u 6 = x + y + z :=
    cramer_cross_smul (u 2) (u 4) (u 5) (u 6)
  have hxyz : x + y + z ≠ 0 := hcramer ▸ smul_ne_zero hc_t (R.pointMap 6).rep_ne_zero
  have hp2 : R.pointMap 2 = Projectivization.mk K x hx := (mk_smul_rep_eq hc_x).symm
  have hp4 : R.pointMap 4 = Projectivization.mk K y hy := (mk_smul_rep_eq hc_y).symm
  have hp5 : R.pointMap 5 = Projectivization.mk K z hz := (mk_smul_rep_eq hc_z).symm
  have hp6 : R.pointMap 6 = Projectivization.mk K (x + y + z) hxyz :=
    (mk_smul_rep_eq (x := R.pointMap 6) hc_t).symm.trans (by congr 1)
  obtain ⟨hxy, hp1⟩ := fano_diag_sum_eq_mk R 1 2 4 5 1 5 (by decide) rfl hp2 hp4 hp5 hp6
  obtain ⟨hxz, hp3⟩ := fano_diag_sum_eq_mk R 3 2 5 4 2 3 (by decide) (by abel) hp2 hp5 hp4 hp6
  obtain ⟨hyz, hp0⟩ := fano_diag_sum_eq_mk R 0 4 5 2 4 6 (by decide) (by abel) hp4 hp5 hp2 hp6
  have h00 := (dotProduct_zero_of_pointMap_eq_mk R 0 hyz hp0).mp (by decide)
  have h10 := (dotProduct_zero_of_pointMap_eq_mk R 0 hxy hp1).mp (by decide)
  have h30 := (dotProduct_zero_of_pointMap_eq_mk R 0 hxz hp3).mp (by decide)
  have hx0 := mt (dotProduct_zero_of_pointMap_eq_mk R 0 hx hp2).mpr (by decide)
  rw [add_dotProduct] at h00 h10 h30
  have htwo : (2 : K) * (x ⬝ᵥ (R.lineMap ⟨0⟩).rep) = 0 := by linear_combination h10 + h30 - h00
  exact (mul_eq_zero.mp htwo).resolve_right hx0

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` admits no projective plane realization over
any characteristic-zero field `K` (such as `ℚ` or `ℝ`). -/
theorem not_nonempty_projectivePlaneRealization_fano_of_charZero
    (K : Type*) [Field K] [CharZero K] :
    ¬ Nonempty (ProjectivePlaneRealization K (ZMod 7) FanoCyclicLine) :=
  fun ⟨R⟩ ↦ two_ne_zero (two_eq_zero_of_fano_realization R)
end Benchmarks

end Configuration
