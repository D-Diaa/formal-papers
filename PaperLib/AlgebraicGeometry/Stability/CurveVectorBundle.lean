module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Mumford Slope Stability of Vector Bundles on Curves

Mumford's slope stability for finite locally free sheaves of constant rank (`FixedRank X r`) on
schemes and proper integral curves over a field `k`: slope determinants (`mumfordSlopeDet`),
rational slopes (`mumfordSlope`), semistability (`IsMumfordSemistable`), and stability
(`IsMumfordStable`); stalk rank monotonicity (`mono_rank_le`), slope calculus under field base
change, twists, and short exact sequences; degree rigidity of invertible sheaf morphisms and rank-1
stability; degree monotonicity along equal-rank modifications, twisting invariance, coprime
coincidence, rank-two biproduct criteria, and `ℙ¹_ℚ` witnesses.

## Main declarations

- `FixedRank.mumfordSlopeDet`, `FixedRank.mumfordSlope`, `FixedRank.IsMumfordSemistable`,
  `FixedRank.IsMumfordStable`, `FixedRank.mono_rank_le`, `FixedRank.mumfordSlope_shortExact_seesaw`.
- `InvertibleSheaf.eulerDegree_le_of_hom_ne_zero`,
  `InvertibleSheaf.eulerDegree_eq_iff_isIso_of_hom_ne_zero`,
  `InvertibleSheaf.eulerDegree_eq_iff_mk_eq_mk_of_hom_ne_zero`, `FixedRank.isMumfordStable_one`.
- `FixedRank.vectorBundleDegree_le_of_mono_of_isCurveOver`,
  `FixedRank.isMumfordSemistable_twist_iff`, `FixedRank.isMumfordStable_twist_iff`,
  `FixedRank.isMumfordSemistable_iff_isMumfordStable_of_coprime`, `FixedRank.biprodLine`,
  `FixedRank.not_isMumfordStable_biprodLine`, `FixedRank.isMumfordSemistable_biprodLine_iff`,
  `projectiveLine.exists_mumfordStability_witnesses`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order Scheme.Modules Module

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

noncomputable section

/-- A curve over a field `k` has relative dimension at most `1` over `Spec k`. -/
theorem relativeDimensionLE_one_of_isCurveOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field _).mpr
    (by exact_mod_cast (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le)

/-- Every cohomology group `H^i(X, 𝒪_X)` of the trivial invertible sheaf on a curve `X` over `k`
with DVR stalks at codimension-one points is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_trivial_of_isCurveOver (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] (i : ℕ) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj i) := by
  have htriv : ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)).obj =
      (InvertibleSheaf.trivial X).obj := ObjectProperty.ιOfLE_obj_obj _ _
  exact htriv ▸ finiteDimensional_cohomology_of_isCurveOver k
    ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)).obj i

namespace FiniteLocallyFreeSheaf.FixedRank

/-! ### Section 1: Mumford Slope Determinant, Slope, Semistability, and Stability -/

section Defs

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Cross-multiplied Mumford slope determinant `Δ_k(F, E) = deg_k(F) * r - deg_k(E) * s`. -/
def mumfordSlopeDet {s r : ℕ} (F : FixedRank X s) (E : FixedRank X r) : ℤ :=
  vectorBundleDegree k F * (r : ℤ) - vectorBundleDegree k E * (s : ℤ)

/-- Definitional unfolding of `mumfordSlopeDet`. -/
lemma mumfordSlopeDet_def {s r : ℕ} (F : FixedRank X s) (E : FixedRank X r) :
    mumfordSlopeDet k F E = vectorBundleDegree k F * (r : ℤ) - vectorBundleDegree k E * (s : ℤ) :=
  rfl

/-- The Mumford slope determinant of a bundle with itself is zero. -/
@[simp, grind =] lemma mumfordSlopeDet_self {r : ℕ} (E : FixedRank X r) :
    mumfordSlopeDet k E E = 0 := sub_self _

/-- Antisymmetry of `mumfordSlopeDet` under swapping arguments. -/
lemma mumfordSlopeDet_swap {s r : ℕ} (F : FixedRank X s) (E : FixedRank X r) :
    mumfordSlopeDet k F E = -mumfordSlopeDet k E F := by simp only [mumfordSlopeDet_def]; ring

/-- Three-term weighted cocycle identity for `mumfordSlopeDet`. -/
lemma mumfordSlopeDet_mul_rank {r₁ r₂ r₃ : ℕ} (E₁ : FixedRank X r₁) (E₂ : FixedRank X r₂)
    (E₃ : FixedRank X r₃) : mumfordSlopeDet k E₁ E₃ * (r₂ : ℤ) =
      mumfordSlopeDet k E₁ E₂ * (r₃ : ℤ) + mumfordSlopeDet k E₂ E₃ * (r₁ : ℤ) := by
  simp only [mumfordSlopeDet_def]; ring

/-- Invariance of `mumfordSlopeDet` under isomorphisms of underlying `𝒪_X`-modules. -/
lemma mumfordSlopeDet_congr {s r : ℕ} {F₁ F₂ : FixedRank X s} {E₁ E₂ : FixedRank X r}
    (eF : F₁.obj.obj ≅ F₂.obj.obj) (eE : E₁.obj.obj ≅ E₂.obj.obj) :
    mumfordSlopeDet k F₁ E₁ = mumfordSlopeDet k F₂ E₂ := by
  rw [mumfordSlopeDet_def, mumfordSlopeDet_def, vectorBundleDegree_congr k eF,
    vectorBundleDegree_congr k eE]

/-- Slope determinant with the free bundle `𝒪_X^s` on the left. -/
@[simp, grind =] lemma mumfordSlopeDet_free_left (s : ℕ) {r : ℕ} (E : FixedRank X r) :
    mumfordSlopeDet k (FixedRank.free X s) E = -(vectorBundleDegree k E * (s : ℤ)) := by
  simp [mumfordSlopeDet_def]

/-- Slope determinant with the free bundle `𝒪_X^r` on the right. -/
@[simp, grind =] lemma mumfordSlopeDet_free_right {s : ℕ} (F : FixedRank X s) (r : ℕ) :
    mumfordSlopeDet k F (FixedRank.free X r) = vectorBundleDegree k F * (r : ℤ) := by
  simp [mumfordSlopeDet_def]

/-- Rational Mumford slope `μ_k(E) = deg_k(E) / r ∈ ℚ` (meaningful when `0 < r`). -/
def mumfordSlope {r : ℕ} (E : FixedRank X r) : ℚ := (vectorBundleDegree k E : ℚ) / (r : ℚ)

/-- Definitional unfolding of `mumfordSlope`. -/
lemma mumfordSlope_def {r : ℕ} (E : FixedRank X r) :
    mumfordSlope k E = (vectorBundleDegree k E : ℚ) / (r : ℚ) := rfl

/-- Invariance of `mumfordSlope` under isomorphism of underlying `𝒪_X`-modules. -/
lemma mumfordSlope_congr {r : ℕ} {E F : FixedRank X r} (e : E.obj.obj ≅ F.obj.obj) :
    mumfordSlope k E = mumfordSlope k F := by
  rw [mumfordSlope_def, mumfordSlope_def, vectorBundleDegree_congr k e]

/-- A constant-rank finite locally free sheaf `E` of rank `r` is *Mumford semistable* over `k` if
`0 < r` and `Δ_k(F, E) ≤ 0` for every `s > 0`, `F : FixedRank X s`, and monomorphism `i : F ↪ E`. -/
def IsMumfordSemistable {r : ℕ} (E : FixedRank X r) : Prop :=
  0 < r ∧ ∀ (s : ℕ), 0 < s → ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i],
    mumfordSlopeDet k F E ≤ 0

/-- Definitional unfolding of `IsMumfordSemistable`. -/
lemma isMumfordSemistable_def {r : ℕ} (E : FixedRank X r) :
    IsMumfordSemistable k E = (0 < r ∧ ∀ (s : ℕ), 0 < s →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E ≤ 0) := rfl

/-- A constant-rank finite locally free sheaf `E` of rank `r` is *Mumford stable* over `k` if it is
Mumford semistable and `Δ_k(F, E) < 0` whenever `0 < s < r` and `i : F ↪ E` is a monomorphism. -/
def IsMumfordStable {r : ℕ} (E : FixedRank X r) : Prop :=
  IsMumfordSemistable k E ∧ ∀ (s : ℕ), 0 < s → s < r →
    ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E < 0

/-- Definitional unfolding of `IsMumfordStable`. -/
lemma isMumfordStable_def {r : ℕ} (E : FixedRank X r) :
    IsMumfordStable k E = (IsMumfordSemistable k E ∧ ∀ (s : ℕ), 0 < s → s < r →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E < 0) := rfl

/-- Mumford semistability is invariant under isomorphism of underlying `𝒪_X`-modules. -/
lemma isMumfordSemistable_congr {r : ℕ} {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj) :
    IsMumfordSemistable k E₁ ↔ IsMumfordSemistable k E₂ := by
  refine ⟨fun h ↦ ⟨h.1, fun s hs F i _ ↦ ?_⟩, fun h ↦ ⟨h.1, fun s hs F i _ ↦ ?_⟩⟩
  · rw [mumfordSlopeDet_congr k (Iso.refl _) e.symm]; exact h.2 s hs F (i ≫ e.inv)
  · rw [mumfordSlopeDet_congr k (Iso.refl _) e]; exact h.2 s hs F (i ≫ e.hom)

/-- Mumford stability is invariant under isomorphism of underlying `𝒪_X`-modules. -/
lemma isMumfordStable_congr {r : ℕ} {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj) :
    IsMumfordStable k E₁ ↔ IsMumfordStable k E₂ := by
  refine ⟨fun h ↦ ⟨(isMumfordSemistable_congr k e).mp h.1, fun s hs hsr F i _ ↦ ?_⟩,
    fun h ↦ ⟨(isMumfordSemistable_congr k e).mpr h.1, fun s hs hsr F i _ ↦ ?_⟩⟩
  · rw [mumfordSlopeDet_congr k (Iso.refl _) e.symm]; exact h.2 s hs hsr F (i ≫ e.inv)
  · rw [mumfordSlopeDet_congr k (Iso.refl _) e]; exact h.2 s hs hsr F (i ≫ e.hom)

section ImplicitField

variable {k}

/-- For positive-rank bundles, `μ_k(F) ≤ μ_k(E)` iff `Δ_k(F, E) ≤ 0`. -/
@[simp, grind =] lemma mumfordSlope_le_iff_mumfordSlopeDet_nonpos {s r : ℕ} {F : FixedRank X s}
    {E : FixedRank X r} (hs : 0 < s) (hr : 0 < r) :
    mumfordSlope k F ≤ mumfordSlope k E ↔ mumfordSlopeDet k F E ≤ 0 := by
  rw [mumfordSlope_def, mumfordSlope_def,
    div_le_div_iff₀ (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hr)]
  exact_mod_cast sub_nonpos.symm

/-- For positive-rank bundles, `μ_k(F) < μ_k(E)` iff `Δ_k(F, E) < 0`. -/
@[simp, grind =] lemma mumfordSlope_lt_iff_mumfordSlopeDet_neg {s r : ℕ} {F : FixedRank X s}
    {E : FixedRank X r} (hs : 0 < s) (hr : 0 < r) :
    mumfordSlope k F < mumfordSlope k E ↔ mumfordSlopeDet k F E < 0 := by
  rw [mumfordSlope_def, mumfordSlope_def,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hr)]
  exact_mod_cast sub_neg.symm

/-- For positive-rank bundles, `μ_k(F) = μ_k(E)` iff `Δ_k(F, E) = 0`. -/
@[simp, grind =] lemma mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero {s r : ℕ} {F : FixedRank X s}
    {E : FixedRank X r} (hs : 0 < s) (hr : 0 < r) :
    mumfordSlope k F = mumfordSlope k E ↔ mumfordSlopeDet k F E = 0 := by
  rw [le_antisymm_iff, mumfordSlope_le_iff_mumfordSlopeDet_nonpos hs hr,
    mumfordSlope_le_iff_mumfordSlopeDet_nonpos hr hs, mumfordSlopeDet_swap k E F, neg_nonpos,
    ← le_antisymm_iff]

/-- Characterization of `IsMumfordSemistable` in terms of `mumfordSlopeDet`. -/
@[grind =] lemma isMumfordSemistable_iff {r : ℕ} {E : FixedRank X r} :
    IsMumfordSemistable k E ↔ 0 < r ∧ ∀ (s : ℕ), 0 < s →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E ≤ 0 :=
  Iff.rfl

/-- Characterization of `IsMumfordStable` in terms of `mumfordSlopeDet`. -/
@[grind =] lemma isMumfordStable_iff {r : ℕ} {E : FixedRank X r} :
    IsMumfordStable k E ↔ IsMumfordSemistable k E ∧ ∀ (s : ℕ), 0 < s → s < r →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E < 0 :=
  Iff.rfl

/-- Every Mumford semistable bundle has strictly positive rank. -/
lemma IsMumfordSemistable.rank_pos {r : ℕ} {E : FixedRank X r} (h : IsMumfordSemistable k E) :
    0 < r := h.1

/-- Every Mumford stable bundle is Mumford semistable. -/
lemma IsMumfordStable.isMumfordSemistable {r : ℕ} {E : FixedRank X r} (h : IsMumfordStable k E) :
    IsMumfordSemistable k E := h.1

/-- Every Mumford stable bundle has strictly positive rank. -/
lemma IsMumfordStable.rank_pos {r : ℕ} {E : FixedRank X r} (h : IsMumfordStable k E) :
    0 < r := h.1.1

/-- A monomorphism from a positive-rank bundle into a semistable bundle has `μ_k(F) ≤ μ_k(E)`. -/
lemma IsMumfordSemistable.mumfordSlope_le_of_mono {s r : ℕ} {F : FixedRank X s} {E : FixedRank X r}
    (hE : IsMumfordSemistable k E) (hs : 0 < s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i] :
    mumfordSlope k F ≤ mumfordSlope k E :=
  (mumfordSlope_le_iff_mumfordSlopeDet_nonpos hs hE.1).mpr (hE.2 s hs F i)

/-- A monomorphism from a strictly smaller positive-rank bundle into a stable bundle satisfies
`μ_k(F) < μ_k(E)`. -/
lemma IsMumfordStable.mumfordSlope_lt_of_mono {s r : ℕ} {F : FixedRank X s} {E : FixedRank X r}
    (hE : IsMumfordStable k E) (hs : 0 < s) (hsr : s < r) (i : F.obj.obj ⟶ E.obj.obj) [Mono i] :
    mumfordSlope k F < mumfordSlope k E :=
  (mumfordSlope_lt_iff_mumfordSlopeDet_neg hs hE.rank_pos).mpr (hE.2 s hs hsr F i)

end ImplicitField

end Defs

/-! ### Section 2: Generic-Point Rank Bound and Slope Calculus -/

/-- On an affine open `U ⊆ X`, localizing the restricted module of a rank-`r` finite locally
free sheaf `E` at a prime `p : Spec Γ(X, U)` yields a free finite module of `finrank = r`. -/
theorem free_finite_finrank_localized_restrict {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsOpenImmersion hU.fromSpec] {r : ℕ} (E : FixedRank X r)
    (p : Spec Γ(X, U)) :
    let q : PrimeSpectrum Γ(X, U) := p
    let N := LocalizedModule q.asIdeal.primeCompl ((moduleSpecΓFunctor (R := Γ(X, U))).obj
      ((Scheme.Modules.restrictFunctor hU.fromSpec).obj E.obj.obj))
    Module.Free (Localization.AtPrime q.asIdeal) N ∧
      Module.Finite (Localization.AtPrime q.asIdeal) N ∧
      finrank (Localization.AtPrime q.asIdeal) N = r := by
  intro q N; let R : CommRingCat.{u} := Γ(X, U)
  let E' : FixedRank (Spec R) r := (FixedRank.pullback hU.fromSpec).obj E
  let eM := (moduleSpecΓFunctor (R := R)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E.obj.obj ≪≫
      eqToIso ((congrArg (·.obj) (FixedRank.pullback_obj_obj hU.fromSpec E)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E.obj)).symm)
  obtain ⟨_, _⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E'.obj
  have := Module.Finite.equiv eM.toLinearEquiv.symm
  have := Module.Projective.of_equiv eM.toLinearEquiv.symm
  refine ⟨Module.free_of_flat_of_isLocalRing, Module.Finite.of_isLocalizedModule
    q.asIdeal.primeCompl (LocalizedModule.mkLinearMap q.asIdeal.primeCompl _), ?_⟩
  rw [(IsLocalizedModule.mapEquiv q.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap q.asIdeal.primeCompl _)
    (LocalizedModule.mkLinearMap q.asIdeal.primeCompl _)
    (Localization.AtPrime q.asIdeal) eM.toLinearEquiv).finrank_eq]
  have h := (FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk E'.obj p).symm
  rwa [FixedRank.rank_apply] at h

/-- **Generic-point / stalk rank bound**: on any nonempty scheme `X` (in particular any integral
scheme), if `i : F ↪ E` is a monomorphism of `𝒪_X`-modules between finite locally free sheaves of
constant ranks `s` and `r`, then `s ≤ r`. -/
theorem mono_rank_le {X : Scheme.{u}} [Nonempty X] {s r : ℕ} {F : FixedRank X s}
    {E : FixedRank X r} (i : F.obj.obj ⟶ E.obj.obj) [Mono i] : s ≤ r := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := hU.isOpenImmersion_fromSpec
  let p : Spec Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  let q : PrimeSpectrum Γ(X, U) := p
  obtain ⟨_, _, hrk₁⟩ := free_finite_finrank_localized_restrict hU F p
  obtain ⟨_, _, hrk₂⟩ := free_finite_finrank_localized_restrict hU E p
  let i_mod := (moduleSpecΓFunctor (R := Γ(X, U))).map
    ((Scheme.Modules.restrictFunctor hU.fromSpec).map i)
  rw [← hrk₁, ← hrk₂]
  exact (LocalizedModule.map q.asIdeal.primeCompl i_mod.hom).finrank_le_finrank_of_injective
    (LocalizedModule.map_injective _ _ ((ModuleCat.mono_iff_injective i_mod).mp inferInstance))

/-- On a nonempty scheme, any monomorphism out of a positive-rank locally free sheaf is nonzero. -/
lemma hom_ne_zero_of_mono {X : Scheme.{u}} [Nonempty X] {s r : ℕ} (hs : 0 < s)
    {F : FixedRank X s} {E : FixedRank X r} (i : F.obj.obj ⟶ E.obj.obj) [Mono i] : i ≠ 0 := by
  intro hi
  have hid : (𝟙 F.obj.obj : F.obj.obj ⟶ F.obj.obj) = 0 := by
    rw [← cancel_mono i, Category.id_comp, hi, Limits.zero_comp]
  let z : F.obj.obj ⟶ (FixedRank.free X 0).obj.obj := 0
  have : Mono z := ⟨fun g₁ g₂ _ ↦ by
    rw [← Category.comp_id g₁, ← Category.comp_id g₂, hid, Limits.comp_zero, Limits.comp_zero]⟩
  exact hs.not_ge (mono_rank_le z)

section SlopeCalculus

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The free bundle `𝒪_X^r` has Mumford slope zero. -/
@[simp, grind =] theorem mumfordSlope_free (r : ℕ) : mumfordSlope k (FixedRank.free X r) = 0 := by
  simp [mumfordSlope_def]

/-- Field base change preserves the Mumford slope on quasi-compact schemes with affine diagonal. -/
theorem mumfordSlope_baseChange {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace X] [IsAffineHom (Limits.pullback.diagonal (terminal.from X))]
    {r : ℕ} (E : FixedRank X r) :
    mumfordSlope K ((FixedRank.pullback g).obj E) = mumfordSlope k E := by
  have : QuasiSeparated (terminal.from X) := ⟨inferInstance⟩
  have : QuasiSeparatedSpace X := (quasiSeparatedSpace_iff_quasiSeparated X).mpr this
  rw [mumfordSlope_def, mumfordSlope_def, vectorBundleDegree_baseChange H E]

/-- Twisting a positive-rank bundle `E` by a line bundle `L` shifts its slope by `deg_k(L)`. -/
theorem mumfordSlope_twist [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)] {r : ℕ} (hr : 0 < r)
    (E : FixedRank X r) [FiniteDimensional k (Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Cohomology E.obj.obj 1)] (L : InvertibleSheaf X) :
    mumfordSlope k (E.twist L) = mumfordSlope k E + L.eulerDegree k := by
  rw [mumfordSlope_def, mumfordSlope_def, vectorBundleDegree_twist k E L]
  push_cast; rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr.ne')]

section CurveSeeSaw

variable [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
  {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}

/-- Short-exact determinant see-saw identity on a curve. -/
theorem mumfordSlopeDet_shortExact_of_isCurveOver
    (hS : (ShortComplex.mk f g w).ShortExact) (hr : r₂ = r₁ + r₃) :
    mumfordSlopeDet k E₁ E₂ = mumfordSlopeDet k E₁ E₃ ∧
      mumfordSlopeDet k E₂ E₃ = mumfordSlopeDet k E₁ E₃ := by
  have hdeg := vectorBundleDegree_add_of_shortExact_of_isCurveOver k hS hr
  subst hr; simp only [mumfordSlopeDet_def, hdeg, Nat.cast_add]; constructor <;> ring

/-- Left see-saw `≤` equivalence on a curve: `μ_k(E₁) ≤ μ_k(E₂) ↔ μ_k(E₂) ≤ μ_k(E₃)`. -/
theorem mumfordSlope_le_seesaw_left (hS : (ShortComplex.mk f g w).ShortExact) (hr : r₂ = r₁ + r₃)
    (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    mumfordSlope k E₁ ≤ mumfordSlope k E₂ ↔ mumfordSlope k E₂ ≤ mumfordSlope k E₃ := by
  obtain ⟨h₁, h₂⟩ := mumfordSlopeDet_shortExact_of_isCurveOver k hS hr
  rw [mumfordSlope_le_iff_mumfordSlopeDet_nonpos hr₁ (by omega),
    mumfordSlope_le_iff_mumfordSlopeDet_nonpos (by omega) hr₃, h₁, h₂]

/-- Right see-saw `≤` equivalence on a curve: `μ_k(E₂) ≤ μ_k(E₃) ↔ μ_k(E₁) ≤ μ_k(E₃)`. -/
theorem mumfordSlope_le_seesaw_right (hS : (ShortComplex.mk f g w).ShortExact) (hr : r₂ = r₁ + r₃)
    (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    mumfordSlope k E₂ ≤ mumfordSlope k E₃ ↔ mumfordSlope k E₁ ≤ mumfordSlope k E₃ := by
  obtain ⟨_, h₂⟩ := mumfordSlopeDet_shortExact_of_isCurveOver k hS hr
  rw [mumfordSlope_le_iff_mumfordSlopeDet_nonpos (by omega) hr₃,
    mumfordSlope_le_iff_mumfordSlopeDet_nonpos hr₁ hr₃, h₂]

/-- Full three-way short-exact see-saw equivalence on a curve. -/
theorem mumfordSlope_shortExact_seesaw (hS : (ShortComplex.mk f g w).ShortExact)
    (hr : r₂ = r₁ + r₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    (mumfordSlope k E₁ ≤ mumfordSlope k E₂ ↔ mumfordSlope k E₂ ≤ mumfordSlope k E₃) ∧
      (mumfordSlope k E₂ ≤ mumfordSlope k E₃ ↔ mumfordSlope k E₁ ≤ mumfordSlope k E₃) :=
  ⟨mumfordSlope_le_seesaw_left k hS hr hr₁ hr₃, mumfordSlope_le_seesaw_right k hS hr hr₁ hr₃⟩

end CurveSeeSaw

end SlopeCalculus

end FiniteLocallyFreeSheaf.FixedRank

/-! ### Section 3: Line Bundle Morphism Degree Rigidity and Universal Rank-One Stability -/

private def cancelWhiskerRightIso {X : Scheme.{u}} {A B : X.Modules} (e : A ⊗ B ≅ 𝟙_ X.Modules)
    (P : X.Modules) : (P ⊗ A) ⊗ B ≅ P := α_ P A B ≪≫ whiskerLeftIso P e ≪≫ ρ_ P

private lemma cancelWhiskerRightIso_naturality {X : Scheme.{u}} {A B : X.Modules}
    (e : A ⊗ B ≅ 𝟙_ X.Modules) {M N : X.Modules} (f : M ⟶ N) :
    ((f ▷ A) ▷ B) ≫ (cancelWhiskerRightIso e N).hom = (cancelWhiskerRightIso e M).hom ≫ f := by
  simp only [cancelWhiskerRightIso, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, MonoidalCategory.associator_naturality_left, Category.assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]

private lemma eq_cancelWhiskerRightIso {X : Scheme.{u}} {A B : X.Modules}
    (e : A ⊗ B ≅ 𝟙_ X.Modules) {M N : X.Modules} (f : M ⟶ N) :
    f = (cancelWhiskerRightIso e M).inv ≫ ((f ▷ A) ▷ B) ≫ (cancelWhiskerRightIso e N).hom := by
  rw [Iso.eq_inv_comp, cancelWhiskerRightIso_naturality]

namespace InvertibleSheaf

private def dualTensorSelfIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (dual L).obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
  (tensorProductObjIso (dual L) L).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso (tensorProductComm (dual L) L ≪≫ tensorDualIso L) ≪≫
    trivialObjIsoUnit X

private def selfTensorDualIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj ⊗ (dual L).obj ≅ 𝟙_ X.Modules :=
  (tensorProductObjIso L (dual L)).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso (tensorDualIso L) ≪≫ trivialObjIsoUnit X

private def homTensorDualHomUnit {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X)
    (f : L₁.obj ⟶ L₂.obj) : 𝟙_ X.Modules ⟶ (tensorProduct L₂ (dual L₁)).obj :=
  (selfTensorDualIsoUnit L₁).inv ≫ (f ▷ (dual L₁).obj) ≫ (tensorProductObjIso L₂ (dual L₁)).inv

private lemma homTensorDualHomUnit_ne_zero {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    {f : L₁.obj ⟶ L₂.obj} (hf : f ≠ 0) : homTensorDualHomUnit L₁ L₂ f ≠ 0 := by
  intro hz; apply hf
  have hw₁ : (f ▷ (dual L₁).obj) ≫ (tensorProductObjIso L₂ (dual L₁)).inv = 0 :=
    (cancel_epi (selfTensorDualIsoUnit L₁).inv).mp (by simpa [homTensorDualHomUnit] using hz)
  have hw : f ▷ (dual L₁).obj = 0 :=
    (cancel_mono (tensorProductObjIso L₂ (dual L₁)).inv).mp (by simpa using hw₁)
  let : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [eq_cancelWhiskerRightIso (dualTensorSelfIsoUnit L₁) f, hw,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

private lemma isIso_of_isIso_homTensorDualHomUnit {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    {f : L₁.obj ⟶ L₂.obj} (h : IsIso (homTensorDualHomUnit L₁ L₂ f)) : IsIso f := by
  have hw : IsIso (f ▷ (dual L₁).obj) := by
    have h₁ : IsIso ((selfTensorDualIsoUnit L₁).hom ≫ homTensorDualHomUnit L₁ L₂ f ≫
        (tensorProductObjIso L₂ (dual L₁)).hom) := inferInstance
    simpa [homTensorDualHomUnit, Category.assoc] using h₁
  have := (whiskerRightIso (asIso (f ▷ (dual L₁).obj)) L₁.obj).isIso_hom
  rw [eq_cancelWhiskerRightIso (dualTensorSelfIsoUnit L₁) f]; infer_instance

private lemma exists_section_ne_zero_of_hom_ne_zero {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    {f : L₁.obj ⟶ L₂.obj} (hf : f ≠ 0) :
    ∃ s : Γ((tensorProduct L₂ (dual L₁)).obj, ⊤), s ≠ 0 :=
  ⟨(tensorProduct L₂ (dual L₁)).obj.unitHomEquivTop (homTensorDualHomUnit L₁ L₂ f), fun hs0 ↦
    homTensorDualHomUnit_ne_zero hf ((tensorProduct L₂ (dual L₁)).obj.unitHomEquivTop.injective
      (hs0.trans (Scheme.Modules.unitHomEquivTop_zero _).symm))⟩

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (trivial X).obj 0)]
  [FiniteDimensional k (Cohomology (trivial X).obj 1)]

private lemma eulerDegree_tensorProduct_dual (L₁ L₂ : InvertibleSheaf X) :
    (tensorProduct L₂ (dual L₁)).eulerDegree k = L₂.eulerDegree k - L₁.eulerDegree k := by
  rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.eulerDegree_mul_of_isIntegral, ← LineBundleClass.inv_mk,
    LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk, sub_eq_add_neg]

/-- On a proper integral curve over `k` with finite `H⁰, H¹(𝒪_X)`, any nonzero `f : L₁ ⟶ L₂`
satisfies `deg_k(L₁) ≤ deg_k(L₂)`. -/
theorem eulerDegree_le_of_hom_ne_zero {L₁ L₂ : InvertibleSheaf X} {f : L₁.obj ⟶ L₂.obj}
    (hf : f ≠ 0) : L₁.eulerDegree k ≤ L₂.eulerDegree k := by
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_hom_ne_zero hf
  have hnonneg := (tensorProduct L₂ (dual L₁)).eulerDegree_nonneg_of_ne_zero k s hs
  rw [eulerDegree_tensorProduct_dual k L₁ L₂] at hnonneg; omega

/-- On a proper integral curve over `k` with finite `H⁰, H¹(𝒪_X)`, a nonzero `f : L₁ ⟶ L₂` has
`deg_k(L₁) = deg_k(L₂)` iff `[L₁] = [L₂]` in `LineBundleClass X`. -/
theorem eulerDegree_eq_iff_mk_eq_mk_of_hom_ne_zero {L₁ L₂ : InvertibleSheaf X}
    {f : L₁.obj ⟶ L₂.obj} (hf : f ≠ 0) :
    L₁.eulerDegree k = L₂.eulerDegree k ↔ LineBundleClass.mk L₁ = LineBundleClass.mk L₂ := by
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_hom_ne_zero hf
  have hiff := (tensorProduct L₂ (dual L₁)).eulerDegree_eq_zero_iff_of_ne_zero k s hs
  have hmk : LineBundleClass.mk (tensorProduct L₂ (dual L₁)) = 1 ↔
      LineBundleClass.mk L₁ = LineBundleClass.mk L₂ := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_eq_one, eq_comm]
  rw [eulerDegree_tensorProduct_dual k L₁ L₂, hmk, sub_eq_zero, eq_comm] at hiff; exact hiff

/-- On a proper integral curve over `k` with finite `H⁰, H¹(𝒪_X)`, a nonzero `f : L₁ ⟶ L₂` of
invertible sheaves satisfies `deg_k(L₁) = deg_k(L₂)` iff `IsIso f`. -/
theorem eulerDegree_eq_iff_isIso_of_hom_ne_zero {L₁ L₂ : InvertibleSheaf X}
    {f : L₁.obj ⟶ L₂.obj} (hf : f ≠ 0) :
    L₁.eulerDegree k = L₂.eulerDegree k ↔ IsIso f := by
  refine ⟨fun hdeg ↦ ?_, fun _ ↦ eulerDegree_congr k (asIso f)⟩
  have hmk := (eulerDegree_eq_iff_mk_eq_mk_of_hom_ne_zero k hf).mp hdeg
  have hM1 : LineBundleClass.mk (tensorProduct L₂ (dual L₁)) = 1 := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, ← hmk, mul_inv_cancel]
  obtain ⟨eM⟩ := LineBundleClass.mk_eq_one_iff.mp hM1
  let U : X.Modules := 𝟙_ X.Modules
  have : SheafOfModules.isInvertible X U := inferInstance
  let ψ : U ⟶ U := homTensorDualHomUnit L₁ L₂ f ≫ eM.hom
  have hψ : ψ ≠ 0 := fun hz ↦ homTensorDualHomUnit_ne_zero hf
    ((cancel_mono eM.hom).mp (by simpa [ψ] using hz))
  let r : Γ(X, ⊤) := (Scheme.Modules.globalSectionsActionRingEquiv U).symm (End.of ψ)
  have hr_smul : U.globalSectionsSmul r = ψ :=
    Scheme.Modules.globalSectionsSmul_globalSectionsActionRingEquiv_symm U ψ
  have hr_ne : r ≠ 0 :=
    fun hr0 ↦ hψ (by rw [← hr_smul, hr0, Scheme.Modules.globalSectionsSmul_zero])
  have hfield : IsField Γ(X, ⊤) :=
    Scheme.isField_globalSections_of_isReduced_of_connectedSpace (X := X) (k := k)
  obtain ⟨r', hrr'⟩ := hfield.mul_inv_cancel hr_ne
  have : IsIso ψ := hr_smul ▸ Scheme.Modules.isIso_globalSectionsSmul_units U
    ⟨r, r', hrr', hfield.mul_comm r' r ▸ hrr'⟩
  have h₁ : IsIso (ψ ≫ eM.inv) := inferInstance
  exact isIso_of_isIso_homTensorDualHomUnit (by simpa [ψ, Category.assoc] using h₁)

end InvertibleSheaf

namespace FiniteLocallyFreeSheaf.FixedRank

private lemma toInvertible_comp_ne_zero {X : Scheme.{u}} {F : FixedRank X 1}
    {L : InvertibleSheaf X} {f : F.obj.obj ⟶ L.obj} (hf : f ≠ 0) :
    (eqToHom (toInvertible_obj_obj X F) ≫ f : ((toInvertible X).obj F).obj ⟶ L.obj) ≠ 0 :=
  fun hz ↦ hf ((cancel_epi (eqToHom (toInvertible_obj_obj X F))).mp (by simpa using hz))

/-! ### Section 4: Modifications, Twisting Invariance, Coprime Coincidence, and Direct Sums -/

private lemma subsingleton_stalk_cokernel_genericPoint {X : Scheme.{u}} [IsIntegral X] {r : ℕ}
    {E₁ E₂ : FixedRank X r} (i : E₁.obj.obj ⟶ E₂.obj.obj) [Mono i] :
    Subsingleton ((cokernel i).presheaf.stalk (genericPoint X)) := by
  let η : X := genericPoint X
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let R : CommRingCat.{u} := Γ(X, U); have := hU.isOpenImmersion_fromSpec
  let p : Spec R := hU.primeIdealOf ⟨η, hηU⟩; let q : PrimeSpectrum R := p; let T := cokernel i
  have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
  let S_res : ShortComplex (Spec R).Modules :=
    ShortComplex.mk ((Scheme.Modules.restrictFunctor hU.fromSpec).map i)
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map (cokernel.π i))
      (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
  have hS_res : S_res.ShortExact := hS.map_of_exact (Scheme.Modules.restrictFunctor hU.fromSpec)
  have hS_mod := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent (S := S_res) hS_res
  obtain ⟨_, _, hrk₁⟩ := free_finite_finrank_localized_restrict hU E₁ p
  obtain ⟨_, _, hrk₂⟩ := free_finite_finrank_localized_restrict hU E₂ p
  let S := q.asIdeal.primeCompl; let Rₚ := Localization.AtPrime q.asIdeal
  let := X.presheaf.algebra_section_stalk ⟨η, hηU⟩; have := hU.isLocalization_stalk ⟨η, hηU⟩
  let : Field Rₚ := ((IsLocalization.algEquiv S Rₚ (X.presheaf.stalk η)).toRingEquiv.toMulEquiv
    |>.isField (Field.toIsField X.functionField)).toField
  let S_mod := S_res.map (moduleSpecΓFunctor (R := R))
  have hfₚ_surj : Function.Surjective (LocalizedModule.map S S_mod.f.hom) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrk₁.trans hrk₂.symm)).mp
      (LocalizedModule.map_injective S _ ((ModuleCat.mono_iff_injective S_mod.f).mp hS_mod.mono_f))
  have hgₚ_surj : Function.Surjective (LocalizedModule.map S S_mod.g.hom) :=
    LocalizedModule.map_surjective S _ ((ModuleCat.epi_iff_surjective S_mod.g).mp hS_mod.epi_g)
  have hN₃ : Subsingleton (LocalizedModule S S_mod.X₃) :=
    (subsingleton_iff_forall_eq 0).mpr fun z ↦ by
      obtain ⟨y, rfl⟩ := hgₚ_surj z; obtain ⟨x, rfl⟩ := hfₚ_surj y
      refine LocalizedModule.induction_on (fun m _ ↦ ?_) x
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk,
        show S_mod.g.hom (S_mod.f.hom m) = 0 from ConcreteCategory.congr_hom S_mod.zero m,
        LocalizedModule.zero_mk]
  let : Module R (T.presheaf.stalk η) := T.moduleSectionStalk ⟨η, hηU⟩
  have := T.isLocalizedModule_germₗ ⟨η, hηU⟩ hU
  let eN₃ : LocalizedModule S S_mod.X₃ ≃+ T.presheaf.stalk η :=
    (IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S S_mod.X₃)
      (LocalizedModule.mkLinearMap S _) Rₚ (T.fromSpecSectionsEquiv hU).symm).toAddEquiv.trans
      (IsLocalizedModule.iso S (T.germₗ ⟨η, hηU⟩)).toAddEquiv
  exact ⟨fun a b ↦ eN₃.symm.injective (hN₃.elim _ _)⟩

private lemma isFinite_subschemeι_comp_of_genericPoint_notMem (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] (I : X.IdealSheafData)
    (hη : genericPoint X ∉ (I.support : Set X)) :
    IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim_le : topologicalKrullDim X ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have hcl_pt : ∀ z ∈ (I.support : Set X), IsClosed ({z} : Set X) := fun z hz ↦
    TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (Scheme.IsCurveOver.coheight_le_one (k := k))
      ((TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim_le).mpr
        fun heq ↦ hη (heq ▸ hz))
  obtain ⟨S, hSf, hSc, hSi, hS_eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible I.support.isClosed
  have hsupp_fin : (I.support : Set X).Finite := by
    rw [hS_eq, Set.sUnion_eq_biUnion]; refine hSf.biUnion fun Z hZ ↦ ?_
    obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g Z :=
      ⟨_, (hSc Z hZ).closure_eq ▸ (hSi Z hZ).isGenericPoint_genericPoint_closure⟩
    have hg_mem : g ∈ (I.support : Set X) := hS_eq ▸ Set.subset_sUnion_of_mem hZ hg.mem
    rw [show Z = {g} by rw [← hg.def, (hcl_pt g hg_mem).closure_eq]]; exact Set.finite_singleton g
  have : Finite (I.support : Set X) := hsupp_fin.to_subtype
  have : Finite I.subscheme := Finite.of_injective
    (fun z : I.subscheme ↦ (⟨I.subschemeι z, I.range_subschemeι ▸ ⟨z, rfl⟩⟩ : (I.support : Set X)))
    fun _ _ h ↦ I.subschemeι.isClosedEmbedding.injective (congrArg Subtype.val h)
  have : T1Space I.subscheme := ⟨fun z ↦ by
    have hz_mem : I.subschemeι z ∈ (I.support : Set X) := I.range_subschemeι ▸ ⟨z, rfl⟩
    rw [show ({z} : Set I.subscheme) = I.subschemeι ⁻¹' {I.subschemeι z} by
      ext w; simp [I.subschemeι.isClosedEmbedding.injective.eq_iff]]
    exact (hcl_pt _ hz_mem).preimage I.subschemeι.continuous⟩
  have : DiscreteTopology I.subscheme := Finite.instDiscreteTopology
  exact (_root_.AlgebraicGeometry.IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr
    ⟨inferInstance, locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
      IsDiscrete.univ.mono (Set.subset_univ _)⟩

/-- Right-whiskering any monomorphism in `X.Modules` by an invertible sheaf preserves `Mono`. -/
theorem mono_whiskerRight_invertibleSheaf {X : Scheme.{u}} {M N : X.Modules} (i : M ⟶ N)
    [Mono i] (L : InvertibleSheaf X) : Mono (i ▷ L.obj) := by
  let e₁ := InvertibleSheaf.selfTensorDualIsoUnit L
  let e₂ := InvertibleSheaf.dualTensorSelfIsoUnit L
  have hfac : (i ▷ L.obj) ▷ (InvertibleSheaf.dual L).obj =
      ((cancelWhiskerRightIso e₁ M).hom ≫ i) ≫ (cancelWhiskerRightIso e₁ N).inv := by
    rw [Iso.eq_comp_inv, cancelWhiskerRightIso_naturality]
  have : Mono ((i ▷ L.obj) ▷ (InvertibleSheaf.dual L).obj) := by
    rw [hfac, Category.assoc]; exact mono_comp _ _
  refine ⟨fun g₁ g₂ hg ↦ ?_⟩
  have hg' : g₁ ▷ (InvertibleSheaf.dual L).obj = g₂ ▷ (InvertibleSheaf.dual L).obj :=
    (cancel_mono ((i ▷ L.obj) ▷ (InvertibleSheaf.dual L).obj)).mp
      (by rw [← MonoidalCategory.comp_whiskerRight, hg, MonoidalCategory.comp_whiskerRight])
  rw [eq_cancelWhiskerRightIso e₂ g₁, eq_cancelWhiskerRightIso e₂ g₂, hg']

/-- Untwisting isomorphism `(E.twist L).twist L.dual ≅ E` in `FixedRank X r`. -/
def twistDualCancelIso {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) :
    (E.twist L).twist (InvertibleSheaf.dual L) ≅ E :=
  twistTensorProductIso E L (InvertibleSheaf.dual L) ≪≫
    twistCongr (Iso.refl E) (InvertibleSheaf.tensorDualIso L) ≪≫ twistTrivialIso E

/-- Module-level untwisting isomorphism `((E.twist L).twist L^∨).obj.obj ≅ E.obj.obj`. -/
@[no_expose] def twistDualCancelModIso {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r)
    (L : InvertibleSheaf X) : ((E.twist L).twist (InvertibleSheaf.dual L)).obj.obj ≅ E.obj.obj :=
  (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
    ((toFiniteLocallyFree X r).mapIso (twistDualCancelIso E L))

section TwistAndCoprime

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- **Coprime coincidence of Mumford semistability and stability**: whenever
`gcd(r, |deg_k(E)|) = 1`, `E` is Mumford semistable if and only if `E` is Mumford stable. -/
theorem isMumfordSemistable_iff_isMumfordStable_of_coprime {r : ℕ} {E : FixedRank X r}
    (hcop : Nat.Coprime r (vectorBundleDegree k E).natAbs) :
    IsMumfordSemistable k E ↔ IsMumfordStable k E := by
  refine ⟨fun hss ↦ ⟨hss, fun s hs hsr F i _ ↦ ?_⟩, fun hst ↦ hst.1⟩
  refine lt_of_le_of_ne (hss.2 s hs F i) fun heq ↦ ?_
  have hmul : vectorBundleDegree k F * (r : ℤ) = vectorBundleDegree k E * (s : ℤ) :=
    sub_eq_zero.mp heq
  have hnat : (vectorBundleDegree k F).natAbs * r = (vectorBundleDegree k E).natAbs * s := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul
  exact (Nat.le_of_dvd hs
    (hcop.dvd_of_dvd_mul_left ⟨(vectorBundleDegree k F).natAbs, by linarith⟩)).not_gt hsr

section GeneralTwist

variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

private lemma exists_untwist_mono_slopeDet_eq
    (hfin : ∀ {s : ℕ} (F : FixedRank X s),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {s r : ℕ} (F : FixedRank X s) (E : FixedRank X r) (M : InvertibleSheaf X)
    (i : F.obj.obj ⟶ (E.twist M).obj.obj) [Mono i] :
    ∃ (j : (F.twist (InvertibleSheaf.dual M)).obj.obj ⟶ E.obj.obj),
      Mono j ∧ mumfordSlopeDet k F (E.twist M) =
        mumfordSlopeDet k (F.twist (InvertibleSheaf.dual M)) E := by
  let T1 : FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj (InvertibleSheaf.trivial X)
  have hT1_eq : T1.obj.obj = (InvertibleSheaf.trivial X).obj :=
    (congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X (InvertibleSheaf.trivial X))).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    hT1_eq ▸ (hfin T1).1
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    hT1_eq ▸ (hfin T1).2
  have := mono_whiskerRight_invertibleSheaf i (InvertibleSheaf.dual M)
  refine ⟨eqToHom (twist_obj_obj F _) ≫ (i ▷ (InvertibleSheaf.dual M).obj) ≫
    eqToHom (twist_obj_obj (E.twist M) _).symm ≫ (twistDualCancelModIso E M).hom,
    mono_comp _ _, ?_⟩
  have := (hfin F).1; have := (hfin F).2; have := (hfin E).1; have := (hfin E).2
  have hdeg_dual : (InvertibleSheaf.dual M).eulerDegree k = -M.eulerDegree k := by
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.eulerDegree_mk]
  rw [mumfordSlopeDet_def, mumfordSlopeDet_def, vectorBundleDegree_twist k E M,
    vectorBundleDegree_twist k F (InvertibleSheaf.dual M), hdeg_dual]; ring

/-- **Twisting invariance of Mumford semistability** under finite-dimensionality of `H⁰, H¹`. -/
theorem isMumfordSemistable_twist_iff
    (hfin : ∀ {s : ℕ} (F : FixedRank X s),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) :
    IsMumfordSemistable k (E.twist L) ↔ IsMumfordSemistable k E := by
  have hfwd : ∀ {E' : FixedRank X r} (M : InvertibleSheaf X),
      IsMumfordSemistable k E' → IsMumfordSemistable k (E'.twist M) := fun M hE' ↦
    ⟨hE'.1, fun s hs F i _ ↦ by
      obtain ⟨j, _, hdet⟩ := exists_untwist_mono_slopeDet_eq k hfin F _ M i
      exact hdet ▸ hE'.2 s hs (F.twist (InvertibleSheaf.dual M)) j⟩
  exact ⟨fun h ↦ (isMumfordSemistable_congr k (twistDualCancelModIso E L)).mp
    (hfwd (InvertibleSheaf.dual L) h), fun h ↦ hfwd L h⟩

/-- **Twisting invariance of Mumford stability** under finite-dimensionality of `H⁰, H¹`. -/
theorem isMumfordStable_twist_iff
    (hfin : ∀ {s : ℕ} (F : FixedRank X s),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) :
    IsMumfordStable k (E.twist L) ↔ IsMumfordStable k E := by
  have hfwd : ∀ {E' : FixedRank X r} (M : InvertibleSheaf X),
      IsMumfordStable k E' → IsMumfordStable k (E'.twist M) := fun M hE' ↦
    ⟨(isMumfordSemistable_twist_iff k hfin _ M).mpr hE'.1, fun s hs hsr F i _ ↦ by
      obtain ⟨j, _, hdet⟩ := exists_untwist_mono_slopeDet_eq k hfin F _ M i
      exact hdet ▸ hE'.2 s hs hsr (F.twist (InvertibleSheaf.dual M)) j⟩
  exact ⟨fun h ↦ (isMumfordStable_congr k (twistDualCancelModIso E L)).mp
    (hfwd (InvertibleSheaf.dual L) h), fun h ↦ hfwd L h⟩

end GeneralTwist

end TwistAndCoprime

section DirectSum

/-- Rank-two binary biproduct `L₁ ⊞ L₂ : FixedRank X 2` of two invertible sheaves on `X`. -/
def biprodLine {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) : FixedRank X 2 :=
  biprod ((InvertibleSheaf.toFixedRankOne X).obj L₁) ((InvertibleSheaf.toFixedRankOne X).obj L₂)

/-- Canonical `𝒪_X`-module isomorphism `(biprodLine L₁ L₂).obj.obj ≅ L₁.obj ⊞ L₂.obj`. -/
def biprodLineObjIso {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    (biprodLine L₁ L₂).obj.obj ≅ (L₁.obj ⊞ L₂.obj) :=
  biprodObjIso ((InvertibleSheaf.toFixedRankOne X).obj L₁)
    ((InvertibleSheaf.toFixedRankOne X).obj L₂) ≪≫
    Limits.biprod.mapIso (eqToIso (by simp)) (eqToIso (by simp))

private def biprodLineInl {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
  eqToHom ((congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans
    (ObjectProperty.ιOfLE_obj_obj _ _)) ≫ Limits.biprod.inl ≫ (biprodLineObjIso L₁ L₂).inv

private def biprodLineInr {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    ((InvertibleSheaf.toFixedRankOne X).obj L₂).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
  eqToHom ((congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₂)).trans
    (ObjectProperty.ιOfLE_obj_obj _ _)) ≫ Limits.biprod.inr ≫ (biprodLineObjIso L₁ L₂).inv

private instance {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) : Mono (biprodLineInl L₁ L₂) :=
  mono_comp _ _

private instance {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) : Mono (biprodLineInr L₁ L₂) :=
  mono_comp _ _

section ProperIntegralCurve

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- Every rank-`1` bundle on a proper integral curve with finite `H⁰, H¹(𝒪_X)` is semistable. -/
theorem isMumfordSemistable_one (E : FixedRank X 1) : IsMumfordSemistable k E := by
  refine ⟨Nat.zero_lt_one, fun s hs F i _ ↦ ?_⟩
  obtain rfl : s = 1 := le_antisymm (mono_rank_le i) hs
  have hi : i ≠ 0 := hom_ne_zero_of_mono Nat.zero_lt_one i
  have hi' : (eqToHom (toInvertible_obj_obj X F) ≫ i ≫ eqToHom (toInvertible_obj_obj X E).symm :
      ((toInvertible X).obj F).obj ⟶ ((toInvertible X).obj E).obj) ≠ 0 :=
    toInvertible_comp_ne_zero fun hz ↦
      hi ((cancel_mono (eqToHom (toInvertible_obj_obj X E).symm)).mp (by simpa using hz))
  have hdeg := InvertibleSheaf.eulerDegree_le_of_hom_ne_zero k hi'
  rw [mumfordSlopeDet_def, vectorBundleDegree_eq_eulerDegree_toInvertible,
    vectorBundleDegree_eq_eulerDegree_toInvertible]; omega

/-- Every rank-`1` bundle on a proper integral curve with finite `H⁰, H¹(𝒪_X)` is Mumford stable. -/
theorem isMumfordStable_one (E : FixedRank X 1) : IsMumfordStable k E :=
  ⟨isMumfordSemistable_one k E, fun _ hs hsr ↦ (by omega : False).elim⟩

/-- On a proper integral curve with finite `H⁰, H¹(𝒪_X)`, `deg_k(L₁ ⊞ L₂) = deg_k L₁ + deg_k L₂`. -/
@[simp, grind =] theorem vectorBundleDegree_biprodLine (L₁ L₂ : InvertibleSheaf X) :
    vectorBundleDegree k (biprodLine L₁ L₂) = L₁.eulerDegree k + L₂.eulerDegree k := by
  let E₁ := (InvertibleSheaf.toFixedRankOne X).obj L₁
  let E₂ := (InvertibleSheaf.toFixedRankOne X).obj L₂
  have hE₁_eq : E₁.obj.obj = L₁.obj :=
    (congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)
  have hE₂_eq : E₂.obj.obj = L₂.obj :=
    (congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₂)).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)
  have : FiniteDimensional k (Cohomology E₁.obj.obj 0) :=
    hE₁_eq ▸ L₁.finiteDimensional_cohomology_of_isIntegral k (i := 0) (by lia)
  have : FiniteDimensional k (Cohomology E₁.obj.obj 1) :=
    hE₁_eq ▸ L₁.finiteDimensional_cohomology_of_isIntegral k (i := 1) (by lia)
  have : FiniteDimensional k (Cohomology E₂.obj.obj 0) :=
    hE₂_eq ▸ L₂.finiteDimensional_cohomology_of_isIntegral k (i := 0) (by lia)
  have : FiniteDimensional k (Cohomology E₂.obj.obj 1) :=
    hE₂_eq ▸ L₂.finiteDimensional_cohomology_of_isIntegral k (i := 1) (by lia)
  rw [biprodLine, vectorBundleDegree_biprod k E₁ E₂,
    vectorBundleDegree_toFixedRankOne_obj, vectorBundleDegree_toFixedRankOne_obj]

/-- **Rank-two biproducts of line bundles are never Mumford stable** on any proper integral curve
over `k` with finite-dimensional `H⁰(𝒪_X)` and `H¹(𝒪_X)`. -/
theorem not_isMumfordStable_biprodLine (L₁ L₂ : InvertibleSheaf X) :
    ¬ IsMumfordStable k (biprodLine L₁ L₂) := by
  intro hst
  have h₁ := hst.2 1 Nat.zero_lt_one (by omega) _ (biprodLineInl L₁ L₂)
  have h₂ := hst.2 1 Nat.zero_lt_one (by omega) _ (biprodLineInr L₁ L₂)
  rw [mumfordSlopeDet_def, vectorBundleDegree_toFixedRankOne_obj,
    vectorBundleDegree_biprodLine] at h₁ h₂; omega

end ProperIntegralCurve

section CurveOver

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **Degree monotonicity along equal-rank modifications on a curve**: on a proper integral curve
over `k` with DVR codimension-one stalks, any `i : E₁ ↪ E₂` of rank `r` has `deg E₁ ≤ deg E₂`. -/
theorem vectorBundleDegree_le_of_mono_of_isCurveOver {r : ℕ} {E₁ E₂ : FixedRank X r}
    (i : E₁.obj.obj ⟶ E₂.obj.obj) [Mono i] :
    vectorBundleDegree k E₁ ≤ vectorBundleDegree k E₂ := by
  let T := cokernel i
  have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
  have hdeg := vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k hS
  have : T.IsFiniteType := Scheme.Modules.isFiniteType_of_epi (cokernel.π i)
  have hT_fin : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(T, U) :=
    fun U ↦ (Scheme.Modules.isFiniteType_iff_finite_sections T).mp inferInstance U.1 U.2
  let I := T.annihilator hT_fin
  have hη_notMem : genericPoint X ∉ (I.support : Set X) := by
    rw [SetLike.mem_coe, T.mem_support_annihilator_iff_nontrivial_stalk hT_fin]
    exact not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_genericPoint i)
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) :=
    isFinite_subschemeι_comp_of_genericPoint_notMem k I hη_notMem
  have hker : I.subschemeι.ker ≤ I := (Scheme.IdealSheafData.ker_subschemeι I).le
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app T) :=
    Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι T fun U ↦
      (Scheme.IdealSheafData.le_def.mp hker U).trans_eq (T.annihilator_ideal hT_fin U)
  let G : I.subscheme.Modules := (Scheme.Modules.pullback I.subschemeι).obj T
  let eT : T ≅ (Scheme.Modules.pushforward I.subschemeι).obj G :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app T)
  have : IsFinite (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)))
  have : Subsingleton (Cohomology G 1) :=
    subsingleton_cohomology_succ_of_isAffineHom (I.subscheme ↘ Spec (.of k)) G 0
  have : Subsingleton (Cohomology ((Scheme.Modules.pushforward I.subschemeι).obj G) 1) :=
    (cohomologyPushforwardIso I.subschemeι G 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hH1 : finrank k (Cohomology T 1) = 0 := by
    rw [finrank_cohomology_congr k eT 1]; exact Module.finrank_zero_of_subsingleton
  rw [hdeg, eulerCharBelow_two, hH1, Nat.cast_zero, sub_zero]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- **Twisting invariance of Mumford semistability on a curve** with DVR codimension-one stalks. -/
theorem isMumfordSemistable_twist_iff_of_isCurveOver {r : ℕ} (E : FixedRank X r)
    (L : InvertibleSheaf X) : IsMumfordSemistable k (E.twist L) ↔ IsMumfordSemistable k E :=
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  isMumfordSemistable_twist_iff k (fun F ↦ ⟨finiteDimensional_cohomology_of_isCurveOver k
    F.obj.obj 0, finiteDimensional_cohomology_of_isCurveOver k F.obj.obj 1⟩) E L

/-- **Twisting invariance of Mumford stability on a curve** with DVR codimension-one stalks. -/
theorem isMumfordStable_twist_iff_of_isCurveOver {r : ℕ} (E : FixedRank X r)
    (L : InvertibleSheaf X) : IsMumfordStable k (E.twist L) ↔ IsMumfordStable k E :=
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  isMumfordStable_twist_iff k (fun F ↦ ⟨finiteDimensional_cohomology_of_isCurveOver k
    F.obj.obj 0, finiteDimensional_cohomology_of_isCurveOver k F.obj.obj 1⟩) E L

/-- **Splitting criterion for Mumford semistability of `L₁ ⊞ L₂`**: on a proper integral curve `X`
over `k` with DVR codimension-one stalks, `L₁ ⊞ L₂` is semistable iff `deg_k(L₁) = deg_k(L₂)`. -/
theorem isMumfordSemistable_biprodLine_iff (L₁ L₂ : InvertibleSheaf X) :
    IsMumfordSemistable k (biprodLine L₁ L₂) ↔ L₁.eulerDegree k = L₂.eulerDegree k := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  refine ⟨fun hss ↦ ?_, fun heq ↦ ⟨by omega, fun s hs F i _ ↦ ?_⟩⟩
  · have h₁ := hss.2 1 Nat.zero_lt_one _ (biprodLineInl L₁ L₂)
    have h₂ := hss.2 1 Nat.zero_lt_one _ (biprodLineInr L₁ L₂)
    rw [mumfordSlopeDet_def, vectorBundleDegree_toFixedRankOne_obj,
      vectorBundleDegree_biprodLine] at h₁ h₂; omega
  · obtain rfl | rfl : s = 1 ∨ s = 2 := by have := mono_rank_le i; omega
    · have hi : i ≠ 0 := hom_ne_zero_of_mono Nat.zero_lt_one i
      let i' : F.obj.obj ⟶ (L₁.obj ⊞ L₂.obj) := i ≫ (biprodLineObjIso L₁ L₂).hom
      have hi' : i' ≠ 0 := fun hz ↦ hi ((cancel_mono (biprodLineObjIso L₁ L₂).hom).mp
        (by simpa [i'] using hz))
      have hproj : ∃ L : InvertibleSheaf X, L.eulerDegree k = L₂.eulerDegree k ∧
          ∃ p : F.obj.obj ⟶ L.obj, p ≠ 0 := by
        by_cases hp₁ : i' ≫ Limits.biprod.fst = 0
        · refine ⟨L₂, rfl, i' ≫ Limits.biprod.snd, fun hp₂ ↦ hi' ?_⟩
          exact Limits.biprod.hom_ext _ _ (hp₁.trans Limits.zero_comp.symm)
            (hp₂.trans Limits.zero_comp.symm)
        · exact ⟨L₁, heq, i' ≫ Limits.biprod.fst, hp₁⟩
      obtain ⟨L, hL, p, hp⟩ := hproj
      have hdeg := InvertibleSheaf.eulerDegree_le_of_hom_ne_zero k (toInvertible_comp_ne_zero hp)
      rw [hL] at hdeg
      rw [mumfordSlopeDet_def, vectorBundleDegree_eq_eulerDegree_toInvertible,
        vectorBundleDegree_biprodLine, heq]; omega
    · have hdeg := vectorBundleDegree_le_of_mono_of_isCurveOver k i
      rw [mumfordSlopeDet_def]; omega

end CurveOver

/-- On a curve over `k` with DVR codimension-one stalks, `L₁ ⊞ L₂` is never Mumford stable. -/
theorem not_isMumfordStable_biprodLine_of_isCurveOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (L₁ L₂ : InvertibleSheaf X) :
    ¬ IsMumfordStable k (biprodLine L₁ L₂) :=
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  not_isMumfordStable_biprodLine k L₁ L₂

end DirectSum

end FiniteLocallyFreeSheaf.FixedRank

/-! ### Section 5: Authentic Nontrivial Curve Vector Bundle Witnesses on `ℙ¹_ℚ` -/

namespace projectiveLine

open FiniteLocallyFreeSheaf.FixedRank

/-- Twisting invertible sheaf `𝒪(n)` on `projectiveLine k` (`n : ℤ`). -/
def twistingInvertibleSheaf (k : Type u) [Field k] (n : ℤ) : InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n, inferInstance⟩

/-- The Euler degree of `𝒪(n)` on `projectiveLine k` is `n`. -/
@[simp, grind =] lemma eulerDegree_twistingInvertibleSheaf (k : Type u) [Field k] (n : ℤ) :
    (twistingInvertibleSheaf k n).eulerDegree k = n := eulerDegree_twistingSheaf k n

/-- Twisting rank-one vector bundle `𝒪(n) : FixedRank (projectiveLine k) 1` (`n : ℤ`). -/
def twistingFixedRankOne (k : Type u) [Field k] (n : ℤ) :
    FiniteLocallyFreeSheaf.FixedRank (projectiveLine k) 1 :=
  (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj (twistingInvertibleSheaf k n)

/-- The vector-bundle degree of `twistingFixedRankOne k n` is `n`. -/
@[simp, grind =] lemma vectorBundleDegree_twistingFixedRankOne (k : Type u) [Field k] (n : ℤ) :
    vectorBundleDegree k (twistingFixedRankOne k n) = n := by
  rw [twistingFixedRankOne, vectorBundleDegree_toFixedRankOne_obj,
    eulerDegree_twistingInvertibleSheaf]

/-- The Mumford slope of `twistingFixedRankOne k n` is `n`. -/
@[grind =] lemma mumfordSlope_twistingFixedRankOne (k : Type u) [Field k] (n : ℤ) :
    mumfordSlope k (twistingFixedRankOne k n) = n := by simp [mumfordSlope_def]

/-- Authentic `[Nontrivial]` curve vector bundle witnesses on `projectiveLine ℚ`:
`projectiveLine ℚ` is nontrivial, every `𝒪(n)` (`n : ℤ`) is Mumford stable of slope `n`,
`𝒪(0) ⊕ 𝒪(0)` is Mumford semistable and not stable, and `𝒪(1) ⊕ 𝒪(-1)` is degree-zero and not
Mumford semistable. -/
theorem exists_mumfordStability_witnesses :
    Nontrivial (projectiveLine ℚ) ∧
      (∀ n : ℤ, IsMumfordStable ℚ (twistingFixedRankOne ℚ n) ∧
        mumfordSlope ℚ (twistingFixedRankOne ℚ n) = n) ∧
      (IsMumfordSemistable ℚ (biprodLine (twistingInvertibleSheaf ℚ 0)
          (twistingInvertibleSheaf ℚ 0)) ∧
        ¬ IsMumfordStable ℚ (biprodLine (twistingInvertibleSheaf ℚ 0)
          (twistingInvertibleSheaf ℚ 0))) ∧
      (vectorBundleDegree ℚ (biprodLine (twistingInvertibleSheaf ℚ 1)
          (twistingInvertibleSheaf ℚ (-1))) = 0 ∧
        ¬ IsMumfordSemistable ℚ (biprodLine (twistingInvertibleSheaf ℚ 1)
          (twistingInvertibleSheaf ℚ (-1)))) := by
  have hnt : Nontrivial (projectiveLine ℚ) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine ℚ) ℚ
    have hle : topologicalKrullDim (projectiveLine ℚ) ≤ 0 := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]; refine iSup_le fun x ↦ ?_
      rw [Order.coheight_eq_zero.mpr fun y _ ↦ (hsub.elim y x).le]; rfl
    rw [hdim] at hle; exact absurd hle (by decide)
  have := relativeDimensionLE_one_of_isCurveOver ℚ (X := projectiveLine ℚ)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver ℚ (X := projectiveLine ℚ) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver ℚ (X := projectiveLine ℚ) 1
  refine ⟨hnt, fun n ↦ ⟨isMumfordStable_one ℚ _, mumfordSlope_twistingFixedRankOne ℚ n⟩,
    ⟨(isMumfordSemistable_biprodLine_iff ℚ _ _).mpr (by simp),
      not_isMumfordStable_biprodLine_of_isCurveOver ℚ _ _⟩,
    ⟨by simp, mt (isMumfordSemistable_biprodLine_iff ℚ _ _).mp (by simp)⟩⟩

end projectiveLine

end

end TauCeti.AlgebraicGeometry
