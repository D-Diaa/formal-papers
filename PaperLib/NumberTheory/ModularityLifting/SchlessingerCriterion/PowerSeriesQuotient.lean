module

public import PaperLib.AlgebraicGeometry.ArtinModuli.FirstOrderHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import PaperLib.AlgebraicGeometry.DeformationTheory.HullMorphism
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Formal Power Series Algebras over Complete Local Rings, First-Order Hulls, and Automorphisms

Under standard Lean axioms, this module develops the commutative-algebraic and first-order
deformation-theoretic properties of formal power series algebras `MvPowerSeries (Fin d) O` over
an arbitrary complete Noetherian local coefficient ring `(O, 𝔪_O, k)`, following
M. Schlessinger (*Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222,
Section 2 and Theorem 2.11) and G. Böckle (*Deformations of Galois representations*, in
*Elliptic Curves, Hilbert Modular Forms and Galois Deformations*, Birkhäuser, 2013, Section 2
and Lemma 2.3):

1. **Noetherian complete local structure and Artinian quotients**: Hilbert power-series
   Noetherianity (`isNoetherianRing_mvPowerSeries`), maximal-ideal decomposition
   (`maximalIdeal_mvPowerSeries_eq_map_sup_span_X`), augmentation (`mvPowAug`), and Artinian local
   quotients (`mvPowQuotArtin`, `mvPowQuotArtinHom`).
2. **First-order quotient and universal deformation**: `firstOrderMvIdeal O d`, `vecDualOArtin`,
   the isomorphism `firstOrderMvQuotIso`, dual-number morphism classification (`vecDualOHomEquiv`),
   and universal first-order deformation (`exists_firstOrder_mvQuot_universal_deform`).
3. **Formal smoothness and Böckle's Lemma 2.3**: formal lifting
   (`lift_mvPowerSeries_along_surjective`) and cotangent-identity automorphisms
   (`bijective_mvPowerSeries_endomorphism_of_cotangent_id`, `mvPowerSeriesAutOfCotangentId`).
4. **Concrete witnesses and sharpness**: witnesses over `O = k` and `O = ℤ_[p]` (`d = 0, 1, 2`)
   and the squaring non-automorphism `mvPowerSeriesSquaringEnd` (`X_0 ↦ X_0^2`).

## Main declarations

- `SchlessingerHull.isNoetherianRing_mvPowerSeries`,
  `SchlessingerHull.maximalIdeal_mvPowerSeries_eq_map_sup_span_X`, `SchlessingerHull.mvPowAug`,
  `SchlessingerHull.ker_mvPowAug_eq_maximalIdeal`, `SchlessingerHull.mvPowQuotArtin`,
  `SchlessingerHull.mvPowQuotArtinHom`, `SchlessingerHull.mvPowQuotArtinHom_comp`.
- `SchlessingerHull.firstOrderMvIdeal`, `SchlessingerHull.firstOrderMvIdeal_eq_map_sup_span_X_sq`,
  `SchlessingerHull.vecDualOArtin`, `SchlessingerHull.firstOrderMvQuotAlgEquiv`,
  `SchlessingerHull.firstOrderMvQuotIso`, `SchlessingerHull.vecDualOHomEquiv`,
  `SchlessingerHull.exists_firstOrder_mvQuot_universal_deform`.
- `SchlessingerHull.lift_mvPowerSeries_along_surjective`,
  `SchlessingerHull.bijective_mvPowerSeries_endomorphism_of_cotangent_id`,
  `SchlessingerHull.mvPowerSeriesAutOfCotangentId`.
- `SchlessingerHull.fieldMvPowerSeriesShearEnd`, `SchlessingerHull.padicMvPowerSeriesEnd`,
  `SchlessingerHull.mvPowerSeriesSquaringEnd`,
  `SchlessingerHull.not_surjective_mvPowerSeriesSquaringEnd`.
-/

@[expose] public section

open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt
open scoped DualNumber

universe u w

namespace SchlessingerHull

open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg

private lemma eq_zero_of_degree_eq_zero {d : ℕ} {e : Fin d →₀ ℕ} (h : e.degree = 0) : e = 0 :=
  Finsupp.ext fun i ↦ by
    by_contra hi
    have hle : e i ≤ e.degree :=
      Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
    exact hi (Nat.eq_zero_of_le_zero (h ▸ hle))

/-! ### 1. Noetherian Local Structure and Artinian Quotients of `MvPowerSeries (Fin d) O` -/

/-- Iterated Hilbert power-series theorem: `MvPowerSeries (Fin d) O` is Noetherian over any
Noetherian commutative ring `O`. -/
theorem isNoetherianRing_mvPowerSeries {O : Type u} [CommRing O] [IsNoetherianRing O]
    (d : ℕ) : IsNoetherianRing (MvPowerSeries (Fin d) O) := by
  induction d with
  | zero =>
    exact isNoetherianRing_of_ringEquiv O
      (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv.symm
  | succ d ih =>
    let _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := ih
    exact isNoetherianRing_of_ringEquiv (PowerSeries (MvPowerSeries (Fin d) O))
      (MvPowerSeries.finSuccEquiv O d).toRingEquiv.symm

/-- For any local ring `O`, the maximal ideal of `MvPowerSeries (Fin d) O` equals
`𝔪_O S ⊔ (X_0, …, X_{d-1})`. -/
theorem maximalIdeal_mvPowerSeries_eq_map_sup_span_X (O : Type u) [CommRing O] [IsLocalRing O]
    (d : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) =
      Ideal.map (algebraMap O (MvPowerSeries (Fin d) O)) (IsLocalRing.maximalIdeal O) ⊔
        Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O))) := by
  apply le_antisymm
  · intro f hf
    rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff, Ideal.mem_comap] at hf
    have hc : algebraMap O (MvPowerSeries (Fin d) O) (MvPowerSeries.constantCoeff f) ∈
        Ideal.map (algebraMap O (MvPowerSeries (Fin d) O)) (IsLocalRing.maximalIdeal O) :=
      Ideal.mem_map_of_mem _ hf
    have hrem : f - algebraMap O (MvPowerSeries (Fin d) O) (MvPowerSeries.constantCoeff f) ∈
        Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O))) := by
      have hmem := mem_pow_span_range_X_of_coeff_eq_zero
        (f := f - MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f)) (N := 1)
        fun e he ↦ by
          rw [eq_zero_of_degree_eq_zero (Nat.lt_one_iff.mp he)]
          simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [pow_one] at hmem
      rwa [← MvPowerSeries.c_eq_algebraMap]
    have hsum : f = algebraMap O (MvPowerSeries (Fin d) O) (MvPowerSeries.constantCoeff f) +
        (f - algebraMap O (MvPowerSeries (Fin d) O) (MvPowerSeries.constantCoeff f)) := by ring
    rw [hsum]
    exact Submodule.add_mem_sup hc hrem
  · rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_) (Ideal.span_le.mpr ?_)
    · simpa [← MvPowerSeries.c_eq_algebraMap] using hr
    · rintro _ ⟨i, rfl⟩
      simp

/-- Canonical `O`-algebra augmentation `MvPowerSeries (Fin d) O →ₐ[O] k` sending `f` to the
image of its constant coefficient under `algebraMap O k`. -/
noncomputable def mvPowAug (O k : Type u) [CommRing O] [Field k] [Algebra O k] (d : ℕ) :
    MvPowerSeries (Fin d) O →ₐ[O] k where
  toRingHom := (algebraMap O k).comp MvPowerSeries.constantCoeff
  commutes' r := by simp [← MvPowerSeries.c_eq_algebraMap]

/-- Evaluation of `mvPowAug O k d` on a formal power series `f`. -/
@[simp, grind =]
theorem mvPowAug_apply {O k : Type u} [CommRing O] [Field k] [Algebra O k] {d : ℕ}
    (f : MvPowerSeries (Fin d) O) :
    mvPowAug O k d f = algebraMap O k (MvPowerSeries.constantCoeff f) := rfl

/-- Surjectivity of `mvPowAug O k d` whenever `algebraMap O k` is surjective. -/
theorem mvPowAug_surjective {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    (hπ : Function.Surjective (algebraMap O k)) (d : ℕ) :
    Function.Surjective (mvPowAug O k d) := fun c ↦ by
  obtain ⟨r, hr⟩ := hπ c
  exact ⟨MvPowerSeries.C r, by simp [hr]⟩

/-- When `RingHom.ker (algebraMap O k) = maximalIdeal O`, the kernel of `mvPowAug O k d` is the
maximal ideal of `MvPowerSeries (Fin d) O`. -/
theorem ker_mvPowAug_eq_maximalIdeal {O k : Type u} [CommRing O] [IsLocalRing O] [Field k]
    [Algebra O k] (hker : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O) (d : ℕ) :
    RingHom.ker (mvPowAug O k d).toRingHom =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) := by
  ext f
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPowAug_apply,
    maximalIdeal_mvPowerSeries_eq_comap_constantCoeff, Ideal.mem_comap, ← hker, RingHom.mem_ker]

/-- Surjectivity of `algebraMap O k` onto a field `k` over a local ring `O` forces
`ker (mvPowAug O k d) = maximalIdeal (MvPowerSeries (Fin d) O)`. -/
theorem ker_mvPowAug_eq_maximalIdeal_of_surjective {O k : Type u} [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ) :
    RingHom.ker (mvPowAug O k d).toRingHom =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) :=
  ker_mvPowAug_eq_maximalIdeal
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (algebraMap O k) hπ)) d

private lemma exists_maximalIdeal_pow_eq_bot_artinO {O k : Type u} [CommRing O] [Field k]
    [Algebra O k] (A : ArtinLocalAlg O k) :
    ∃ N : ℕ, IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ := by
  have hjac : Ring.jacobson A.obj.left = IsLocalRing.maximalIdeal A.obj.left := by
    rw [← Ideal.jacobson_bot,
      IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A.obj.left) bot_ne_top]
  rw [← hjac]
  exact IsArtinianRing.isNilpotent_jacobson A.obj.left

/-- The Artinian local `O`-algebra `MvPowerSeries (Fin d) O ⧸ I` in `ArtinLocalAlg O k` attached
to an ideal `I ≤ 𝔪_S` containing some power `𝔪_S ^ N`. -/
noncomputable def mvPowQuotArtin (O k : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ)
    (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I) :
    ArtinLocalAlg O k :=
  @ArtinLocalAlg.mk' O _ k _ _ (MvPowerSeries (Fin d) O ⧸ I) _ _
    (by
      have _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := isNoetherianRing_mvPowerSeries d
      exact TauCeti.AlgebraicGeometry.isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (TauCeti.AlgebraicGeometry.isLocalRing_quotient_of_le_maximalIdeal hI_le)
    (Ideal.Quotient.liftₐ I (mvPowAug O k d) fun _ hx ↦
      RingHom.mem_ker.mp ((ker_mvPowAug_eq_maximalIdeal_of_surjective hπ d).symm ▸ hI_le hx))
    (fun c ↦ by
      obtain ⟨s, hs⟩ := mvPowAug_surjective hπ d c
      exact ⟨Ideal.Quotient.mk I s, hs⟩)

section QuotArtin

variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]

private lemma mvPowQuotArtin_augmentation_eq (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I) :
    (mvPowQuotArtin O k hπ d I hI_le hI_pow).augmentation =
      Ideal.Quotient.liftₐ I (mvPowAug O k d) (fun _ hx ↦
        RingHom.mem_ker.mp
          ((ker_mvPowAug_eq_maximalIdeal_of_surjective hπ d).symm ▸ hI_le hx)) :=
  @ArtinLocalAlg.augmentation_mk' O _ k _ _ (MvPowerSeries (Fin d) O ⧸ I) _ _
    (by
      have _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := isNoetherianRing_mvPowerSeries d
      exact TauCeti.AlgebraicGeometry.isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (TauCeti.AlgebraicGeometry.isLocalRing_quotient_of_le_maximalIdeal hI_le) _ _

/-- Evaluation of the augmentation of `mvPowQuotArtin` on `Ideal.Quotient.mk I s`. -/
@[scoped simp, grind =]
theorem mvPowQuotArtin_augmentation_mk (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I)
    (s : MvPowerSeries (Fin d) O) :
    (mvPowQuotArtin O k hπ d I hI_le hI_pow).augmentation
      (Ideal.Quotient.mk I s : MvPowerSeries (Fin d) O ⧸ I) =
      mvPowAug O k d s := by
  rw [mvPowQuotArtin_augmentation_eq]
  rfl

/-- The maximal ideal of `mvPowQuotArtin O k hπ d I hI_le hI_pow` is the image of the maximal
ideal of `MvPowerSeries (Fin d) O`. -/
theorem maximalIdeal_mvPowQuotArtin (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I) :
    IsLocalRing.maximalIdeal (mvPowQuotArtin O k hπ d I hI_le hI_pow).obj.left =
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)).map (Ideal.Quotient.mk I) := by
  let _ : IsLocalRing (MvPowerSeries (Fin d) O ⧸ I) :=
    TauCeti.AlgebraicGeometry.isLocalRing_quotient_of_le_maximalIdeal hI_le
  exact (IsLocalRing.eq_maximalIdeal
    (TauCeti.AlgebraicGeometry.isMaximal_map_maximalIdeal_quotient hI_le)).symm

/-- Canonical transition morphism `mvPowQuotArtin O k hπ d I₁ ⟶ mvPowQuotArtin O k hπ d I₂`
in `ArtinLocalAlg O k` induced by an ideal inclusion `I₁ ≤ I₂`. -/
noncomputable def mvPowQuotArtinHom {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) :
    mvPowQuotArtin O k hπ d I₁ h₁ hp₁ ⟶ mvPowQuotArtin O k hπ d I₂ h₂ hp₂ :=
  ArtinLocalAlg.homMk' (Ideal.Quotient.factorₐ O hle) <| by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (mvPowQuotArtin O k hπ d I₂ h₂ hp₂).augmentation
      (Ideal.Quotient.mk I₂ s : MvPowerSeries (Fin d) O ⧸ I₂) =
      (mvPowQuotArtin O k hπ d I₁ h₁ hp₁).augmentation
      (Ideal.Quotient.mk I₁ s : MvPowerSeries (Fin d) O ⧸ I₁)
    rw [mvPowQuotArtin_augmentation_mk, mvPowQuotArtin_augmentation_mk]

private lemma mvPowQuotArtinHom_hom_eq {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) :
    (mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂)
      hle).hom.left.hom = Ideal.Quotient.factorₐ O hle :=
  ArtinLocalAlg.homMk'_hom_left_hom _ _

/-- `mvPowQuotArtinHom hle` maps `Ideal.Quotient.mk I₁ s` to `Ideal.Quotient.mk I₂ s`. -/
@[scoped simp, grind =]
theorem mvPowQuotArtinHom_apply_mk {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) (s : MvPowerSeries (Fin d) O) :
    (mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂)
      hle).hom.left.hom (Ideal.Quotient.mk I₁ s : MvPowerSeries (Fin d) O ⧸ I₁) =
      (Ideal.Quotient.mk I₂ s : MvPowerSeries (Fin d) O ⧸ I₂) := by
  rw [mvPowQuotArtinHom_hom_eq]
  rfl

/-- Every transition morphism `mvPowQuotArtinHom hle` is surjective on underlying rings. -/
theorem mvPowQuotArtinHom_surjective {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) :
    Function.Surjective
      (mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂)
        hle).hom.left.hom := fun y ↦ by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₂) y
  exact ⟨Ideal.Quotient.mk I₁ s, mvPowQuotArtinHom_apply_mk hle s⟩

/-- Functoriality of `mvPowQuotArtinHom` under composition of ideal inclusions. -/
theorem mvPowQuotArtinHom_comp {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I₁ I₂ I₃ : Ideal (MvPowerSeries (Fin d) O)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    {h₃ : I₃ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₃ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₃}
    (h₁₂ : I₁ ≤ I₂) (h₂₃ : I₂ ≤ I₃) :
    mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) h₁₂ ≫
      mvPowQuotArtinHom (hπ := hπ) (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃) h₂₃ =
    mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃)
      (h₁₂.trans h₂₃) := by
  apply ArtinLocalAlg.hom_ext
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
  change (mvPowQuotArtinHom (hπ := hπ) (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃)
      h₂₃).hom.left.hom
      ((mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂)
        h₁₂).hom.left.hom (Ideal.Quotient.mk I₁ s)) =
    (mvPowQuotArtinHom (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃)
      (h₁₂.trans h₂₃)).hom.left.hom (Ideal.Quotient.mk I₁ s)
  rw [mvPowQuotArtinHom_apply_mk, mvPowQuotArtinHom_apply_mk, mvPowQuotArtinHom_apply_mk]

/-- The reflexive transition morphism `mvPowQuotArtinHom le_rfl` is the identity morphism. -/
@[simp]
theorem mvPowQuotArtinHom_refl {hπ : Function.Surjective (algebraMap O k)} {d : ℕ}
    {I : Ideal (MvPowerSeries (Fin d) O)}
    {h : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I} :
    mvPowQuotArtinHom (hπ := hπ) (h₁ := h) (hp₁ := hp) (h₂ := h) (hp₂ := hp) le_rfl = 𝟙 _ := by
  apply ArtinLocalAlg.hom_ext
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  change (mvPowQuotArtinHom (hπ := hπ) (h₁ := h) (hp₁ := hp) (h₂ := h) (hp₂ := hp)
      le_rfl).hom.left.hom (Ideal.Quotient.mk I s) = Ideal.Quotient.mk I s
  rw [mvPowQuotArtinHom_apply_mk]

end QuotArtin

/-! ### 2. First-Order Quotient Isomorphism and Universal First-Order Deformation -/

/-- The first-order ideal `J_0 = 𝔪_O S ⊔ 𝔪_S^2` in `S = MvPowerSeries (Fin d) O`. -/
noncomputable def firstOrderMvIdeal (O : Type u) [CommRing O] [IsLocalRing O] (d : ℕ) :
    Ideal (MvPowerSeries (Fin d) O) :=
  Ideal.map (algebraMap O (MvPowerSeries (Fin d) O)) (IsLocalRing.maximalIdeal O) ⊔
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ 2

/-- Equality `𝔪_O S ⊔ 𝔪_S^2 = 𝔪_O S ⊔ (X_0, …, X_{d-1})^2` in `MvPowerSeries (Fin d) O`. -/
theorem firstOrderMvIdeal_eq_map_sup_span_X_sq (O : Type u) [CommRing O] [IsLocalRing O]
    (d : ℕ) :
    firstOrderMvIdeal O d =
      Ideal.map (algebraMap O (MvPowerSeries (Fin d) O)) (IsLocalRing.maximalIdeal O) ⊔
        Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O))) ^ 2 := by
  rw [firstOrderMvIdeal, maximalIdeal_mvPowerSeries_eq_map_sup_span_X]
  let MO := Ideal.map (algebraMap O (MvPowerSeries (Fin d) O)) (IsLocalRing.maximalIdeal O)
  let IX := Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O)))
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [Submodule.mem_sup] at ha hb
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    have h1 : a₁ * (b₁ + b₂) ∈ MO ⊔ IX ^ 2 := Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha₁)
    have h2 : a₂ * b₁ ∈ MO ⊔ IX ^ 2 := Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb₁)
    have h3 : a₂ * b₂ ∈ MO ⊔ IX ^ 2 := Ideal.mem_sup_right (by
      rw [pow_two]
      exact Ideal.mul_mem_mul ha₂ hb₂)
    have hrew : (a₁ + a₂) * (b₁ + b₂) = a₁ * (b₁ + b₂) + a₂ * b₁ + a₂ * b₂ := by ring
    rw [hrew]
    exact add_mem (add_mem h1 h2) h3
  · exact sup_le_sup_left (Ideal.pow_right_mono le_sup_right 2) _

/-- `firstOrderMvIdeal O d` is contained in `maximalIdeal (MvPowerSeries (Fin d) O)`. -/
theorem firstOrderMvIdeal_le_maximalIdeal (O : Type u) [CommRing O] [IsLocalRing O] (d : ℕ) :
    firstOrderMvIdeal O d ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) := by
  rw [firstOrderMvIdeal]
  refine sup_le ?_ (Ideal.pow_le_self two_ne_zero)
  rw [maximalIdeal_mvPowerSeries_eq_map_sup_span_X]
  exact le_sup_left

/-- `maximalIdeal (MvPowerSeries (Fin d) O) ^ 2` is contained in `firstOrderMvIdeal O d`. -/
theorem maximalIdeal_sq_le_firstOrderMvIdeal (O : Type u) [CommRing O] [IsLocalRing O] (d : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ 2 ≤ firstOrderMvIdeal O d := by
  rw [firstOrderMvIdeal]
  exact le_sup_right

/-- The `d`-dimensional vector dual-number `O`-algebra `k ⊕ (Fin d → k)` as an object of
`ArtinLocalAlg O k`. -/
noncomputable def vecDualOArtin (O k : Type u) [CommRing O] [Field k] [Algebra O k]
    (d : ℕ) : ArtinLocalAlg O k :=
  @ArtinLocalAlg.mk' O _ k _ _ (TrivSqZeroExt k (Fin d → k)) _ _
    (TauCeti.AlgebraicGeometry.isArtinianRing_vecDual k d)
    (TauCeti.AlgebraicGeometry.isLocalRing_vecDual k d)
    (TrivSqZeroExt.fstHom O k (Fin d → k))
    (fun c ↦ ⟨TrivSqZeroExt.inl c, by simp⟩)

private lemma vecDualOArtin_augmentation_eq (O k : Type u) [CommRing O] [Field k] [Algebra O k]
    (d : ℕ) :
    (vecDualOArtin O k d).augmentation = TrivSqZeroExt.fstHom O k (Fin d → k) :=
  @ArtinLocalAlg.augmentation_mk' O _ k _ _ (TrivSqZeroExt k (Fin d → k)) _ _
    (TauCeti.AlgebraicGeometry.isArtinianRing_vecDual k d)
    (TauCeti.AlgebraicGeometry.isLocalRing_vecDual k d) _ _

/-- The augmentation of `vecDualOArtin O k d` extracts the scalar component `z.fst`. -/
@[scoped simp, grind =]
theorem vecDualOArtin_augmentation_apply {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {d : ℕ} (z : TrivSqZeroExt k (Fin d → k)) :
    (vecDualOArtin O k d).augmentation z = z.fst := by
  rw [vecDualOArtin_augmentation_eq]
  rfl

private lemma coeff_sum_C_mul_X_single {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R)
    (j : Fin d) :
    (∑ i : Fin d, MvPowerSeries.C (v i) * MvPowerSeries.X i).coeff (Finsupp.single j 1) =
      v j := by
  rw [map_sum]
  have hterm : ∀ i : Fin d,
      (MvPowerSeries.C (v i) * MvPowerSeries.X i).coeff (Finsupp.single j 1) =
        if i = j then v i else 0 := fun i ↦ by
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦ by
        have hi := congrArg (fun m : Fin d →₀ ℕ ↦ m i) h
        simp [Finsupp.single_eq_of_ne hij] at hi
      simp [ite_eq_right hne, hij]
  simp_rw [hterm]
  simp

/-- First-order jet evaluation `MvPowerSeries (Fin d) O →ₐ[O] TrivSqZeroExt k (Fin d → k)`
extracting the constant and linear coefficients modulo `𝔪_O`. -/
noncomputable def firstOrderMvEvalAlgHom (O k : Type u) [CommRing O] [Field k] [Algebra O k]
    (d : ℕ) : MvPowerSeries (Fin d) O →ₐ[O] TrivSqZeroExt k (Fin d → k) where
  toFun f := TrivSqZeroExt.inl (algebraMap O k (MvPowerSeries.constantCoeff f)) +
    TrivSqZeroExt.inr (fun i ↦ algebraMap O k (f.coeff (Finsupp.single i 1)))
  map_one' := TrivSqZeroExt.ext (by simp) (by
    ext i
    simp [MvPowerSeries.coeff_one, Finsupp.single_eq_zero])
  map_mul' f g := TrivSqZeroExt.ext (by simp [map_mul]) (by
    ext i
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [MvPowerSeries.coeff_mul]
    have hanti : Finset.antidiagonal (Finsupp.single i 1) =
        {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · have hdeg1 : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := by
          simp [Finsupp.degree_apply]
        have hdeg : a.degree + b.degree = 1 := by
          have hd := congrArg Finsupp.degree hab
          rwa [map_add, hdeg1] at hd
        rcases (by omega : a.degree = 0 ∨ b.degree = 0) with ha0 | hb0
        · have ha := eq_zero_of_degree_eq_zero ha0
          subst ha
          rw [zero_add] at hab
          exact Or.inl ⟨rfl, hab⟩
        · have hb := eq_zero_of_degree_eq_zero hb0
          subst hb
          rw [add_zero] at hab
          exact Or.inr ⟨hab, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simp
        · simp
    rw [hanti, Finset.sum_pair (by simp [Finsupp.single_eq_zero])]
    simp [map_add, map_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm])
  map_zero' := TrivSqZeroExt.ext (by simp) (by
    ext i
    simp)
  map_add' f g := TrivSqZeroExt.ext (by simp [map_add]) (by
    ext i
    simp [map_add])
  commutes' r := TrivSqZeroExt.ext
    (by simp [← MvPowerSeries.c_eq_algebraMap, TrivSqZeroExt.algebraMap_eq_inl'])
    (by
      ext i
      simp [← MvPowerSeries.c_eq_algebraMap, TrivSqZeroExt.algebraMap_eq_inl',
        MvPowerSeries.coeff_C, Finsupp.single_eq_zero])

/-- Surjectivity of `firstOrderMvEvalAlgHom O k d` when `algebraMap O k` is surjective. -/
theorem firstOrderMvEvalAlgHom_surjective {O k : Type u} [CommRing O] [Field k]
    [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ) :
    Function.Surjective (firstOrderMvEvalAlgHom O k d) := fun z ↦ by
  obtain ⟨c, hc⟩ := hπ z.fst
  choose v hv using fun i : Fin d ↦ hπ (z.snd i)
  refine ⟨MvPowerSeries.C c + ∑ i : Fin d, MvPowerSeries.C (v i) * MvPowerSeries.X i, ?_⟩
  apply TrivSqZeroExt.ext
  · simpa [firstOrderMvEvalAlgHom] using hc
  · ext j
    change (0 : k) + algebraMap O k ((MvPowerSeries.C c +
      ∑ i : Fin d, MvPowerSeries.C (v i) * MvPowerSeries.X i).coeff (Finsupp.single j 1)) =
      z.snd j
    rw [zero_add, map_add, MvPowerSeries.coeff_C, ite_eq_right (by simp), zero_add,
      coeff_sum_C_mul_X_single]
    exact hv j

/-- The kernel of `firstOrderMvEvalAlgHom O k d` equals `firstOrderMvIdeal O d`. -/
theorem ker_firstOrderMvEvalAlgHom {O k : Type u} [CommRing O] [IsLocalRing O] [Field k]
    [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ) :
    RingHom.ker (firstOrderMvEvalAlgHom O k d) = firstOrderMvIdeal O d := by
  have hkerO : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (algebraMap O k) hπ)
  rw [firstOrderMvIdeal_eq_map_sup_span_X_sq]
  let S := MvPowerSeries (Fin d) O
  let MO := Ideal.map (algebraMap O S) (IsLocalRing.maximalIdeal O)
  let IX := Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O)))
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hf0 : MvPowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal O := by
      rw [← hkerO, RingHom.mem_ker]
      simpa [firstOrderMvEvalAlgHom] using congrArg TrivSqZeroExt.fst hf
    have hf1 : ∀ i : Fin d, f.coeff (Finsupp.single i 1) ∈ IsLocalRing.maximalIdeal O := fun i ↦ by
      rw [← hkerO, RingHom.mem_ker]
      simpa [firstOrderMvEvalAlgHom] using
        congrArg (fun z : TrivSqZeroExt k (Fin d → k) ↦ z.snd i) hf
    have hc0 : MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ MO ⊔ IX ^ 2 := by
      refine Ideal.mem_sup_left ?_
      rw [MvPowerSeries.c_eq_algebraMap]
      exact Ideal.mem_map_of_mem _ hf0
    have hc1 : ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) *
        MvPowerSeries.X i ∈ MO ⊔ IX ^ 2 := by
      refine Ideal.sum_mem _ fun i _ ↦ Ideal.mem_sup_left ?_
      rw [MvPowerSeries.c_eq_algebraMap]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hf1 i))
    let rem : S := f - (MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
      ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) * MvPowerSeries.X i)
    have hrem : rem ∈ IX ^ 2 := by
      refine mem_pow_span_range_X_of_coeff_eq_zero fun m hm ↦ ?_
      rcases (by omega : m.degree = 0 ∨ m.degree = 1) with h0 | h1
      · rw [eq_zero_of_degree_eq_zero h0]
        simp [rem, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      · have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at h1
        have ⟨i, hi⟩ : ∃ i : Fin d, m i ≠ 0 := by
          by_contra! hall
          exact hm_ne (Finsupp.ext hall)
        have hle : Finsupp.single i 1 ≤ m := fun j ↦ by
          by_cases hj : j = i
          · subst hj
            simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi)
          · simp [Finsupp.single_eq_of_ne hj]
        have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
        have hdeg1 : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := by
          simp [Finsupp.degree_apply]
        have hd0 : (m - Finsupp.single i 1).degree = 0 := by
          have hd := congrArg Finsupp.degree hadd
          rw [map_add, h1, hdeg1] at hd
          omega
        rw [← hadd, eq_zero_of_degree_eq_zero hd0, zero_add]
        change (rem.coeff (Finsupp.single i 1)) = 0
        rw [map_sub, map_add, coeff_sum_C_mul_X_single]
        simp [MvPowerSeries.coeff_C]
    have hdecomp : f = (MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) * MvPowerSeries.X i) +
        rem := by ring
    rw [hdecomp]
    exact add_mem (add_mem hc0 hc1) (Ideal.mem_sup_right hrem)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl',
        show algebraMap O k r = 0 from RingHom.mem_ker.mp (hkerO.symm ▸ hr),
        TrivSqZeroExt.inl_zero]
    · rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      have hfst : ∀ x ∈ IX, (firstOrderMvEvalAlgHom O k d x).fst = 0 := fun x hx ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv])
          (fun r u _ hu ↦ by simp [hu]) hx
        rintro _ ⟨i, rfl⟩
        simp [firstOrderMvEvalAlgHom]
      rw [RingHom.mem_ker, map_mul]
      exact TrivSqZeroExt.ext (by simp [hfst a ha, hfst b hb]) (by simp [hfst a ha, hfst b hb])

/-- Canonical `O`-algebra isomorphism between the first-order power-series quotient
`MvPowerSeries (Fin d) O ⧸ firstOrderMvIdeal O d` and `TrivSqZeroExt k (Fin d → k)`. -/
noncomputable def firstOrderMvQuotAlgEquiv (O k : Type u) [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ) :
    (MvPowerSeries (Fin d) O ⧸ firstOrderMvIdeal O d) ≃ₐ[O] TrivSqZeroExt k (Fin d → k) :=
  AlgEquiv.trans
    { Ideal.quotEquivOfEq (ker_firstOrderMvEvalAlgHom hπ d).symm with
      commutes' := fun _ ↦ rfl }
    (Ideal.quotientKerAlgEquivOfSurjective (firstOrderMvEvalAlgHom_surjective hπ d))

/-- Explicit evaluation of `firstOrderMvQuotAlgEquiv` on the class of a power series `f`. -/
@[simp, grind =]
theorem firstOrderMvQuotAlgEquiv_mk {O k : Type u} [CommRing O] [IsLocalRing O] [Field k]
    [Algebra O k] (hπ : Function.Surjective (algebraMap O k)) (d : ℕ)
    (f : MvPowerSeries (Fin d) O) :
    firstOrderMvQuotAlgEquiv O k hπ d (Ideal.Quotient.mk (firstOrderMvIdeal O d) f) =
      TrivSqZeroExt.inl (algebraMap O k (MvPowerSeries.constantCoeff f)) +
        TrivSqZeroExt.inr (fun i ↦ algebraMap O k (f.coeff (Finsupp.single i 1))) := rfl

/-- Canonical categorical isomorphism in `ArtinLocalAlg O k` identifying the first-order
quotient `mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d) ...` with `vecDualOArtin O k d`. -/
noncomputable def firstOrderMvQuotIso (O k : Type u) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) :
    mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d) (firstOrderMvIdeal_le_maximalIdeal O d)
      ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal O d⟩ ≅
      vecDualOArtin O k d :=
  let homMap : mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d)
      (firstOrderMvIdeal_le_maximalIdeal O d) ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal O d⟩ ⟶
      vecDualOArtin O k d :=
    ArtinLocalAlg.homMk' (firstOrderMvQuotAlgEquiv O k hπ d).toAlgHom <| by
      ext x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (vecDualOArtin O k d).augmentation
          (firstOrderMvQuotAlgEquiv O k hπ d (Ideal.Quotient.mk (firstOrderMvIdeal O d) f)) =
        (mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d) _ _).augmentation
          (Ideal.Quotient.mk (firstOrderMvIdeal O d) f)
      rw [mvPowQuotArtin_augmentation_mk, vecDualOArtin_augmentation_apply,
        firstOrderMvQuotAlgEquiv_mk]
      simp
  let invMap : vecDualOArtin O k d ⟶ mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d)
      (firstOrderMvIdeal_le_maximalIdeal O d) ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal O d⟩ :=
    ArtinLocalAlg.homMk' (firstOrderMvQuotAlgEquiv O k hπ d).symm.toAlgHom <| by
      ext z
      let x := (firstOrderMvQuotAlgEquiv O k hπ d).symm z
      have hx : firstOrderMvQuotAlgEquiv O k hπ d x = z :=
        (firstOrderMvQuotAlgEquiv O k hπ d).apply_symm_apply z
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
      change (mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d) _ _).augmentation x =
        (vecDualOArtin O k d).augmentation z
      rw [← hx, ← hf, mvPowQuotArtin_augmentation_mk, vecDualOArtin_augmentation_apply,
        firstOrderMvQuotAlgEquiv_mk]
      simp
  { hom := homMap
    inv := invMap
    hom_inv_id := by
      have h₁ : homMap.hom.left.hom = (firstOrderMvQuotAlgEquiv O k hπ d).toAlgHom :=
        ArtinLocalAlg.homMk'_hom_left_hom _ _
      have h₂ : invMap.hom.left.hom = (firstOrderMvQuotAlgEquiv O k hπ d).symm.toAlgHom :=
        ArtinLocalAlg.homMk'_hom_left_hom _ _
      apply ArtinLocalAlg.hom_ext
      ext x
      exact (congrArg _ (DFunLike.congr_fun h₁ x)).trans
        ((DFunLike.congr_fun h₂ _).trans ((firstOrderMvQuotAlgEquiv O k hπ d).symm_apply_apply x))
    inv_hom_id := by
      have h₁ : invMap.hom.left.hom = (firstOrderMvQuotAlgEquiv O k hπ d).symm.toAlgHom :=
        ArtinLocalAlg.homMk'_hom_left_hom _ _
      have h₂ : homMap.hom.left.hom = (firstOrderMvQuotAlgEquiv O k hπ d).toAlgHom :=
        ArtinLocalAlg.homMk'_hom_left_hom _ _
      apply ArtinLocalAlg.hom_ext
      ext z
      exact (congrArg _ (DFunLike.congr_fun h₁ z)).trans
        ((DFunLike.congr_fun h₂ _).trans ((firstOrderMvQuotAlgEquiv O k hπ d).apply_symm_apply z)) }

/-- Underlying `O`-algebra evaluation of `(firstOrderMvQuotIso O k hπ d).hom`. -/
@[scoped simp, grind =]
theorem firstOrderMvQuotIso_hom_apply {O k : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) (x : MvPowerSeries (Fin d) O ⧸ firstOrderMvIdeal O d) :
    (firstOrderMvQuotIso O k hπ d).hom.hom.left.hom x =
      firstOrderMvQuotAlgEquiv O k hπ d x := by
  have h : (firstOrderMvQuotIso O k hπ d).hom.hom.left.hom =
      (firstOrderMvQuotAlgEquiv O k hπ d).toAlgHom :=
    ArtinLocalAlg.homMk'_hom_left_hom _ _
  rw [h]
  rfl

/-- Underlying `O`-algebra evaluation of `(firstOrderMvQuotIso O k hπ d).inv`. -/
@[scoped simp, grind =]
theorem firstOrderMvQuotIso_inv_apply {O k : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k))
    (d : ℕ) (z : TrivSqZeroExt k (Fin d → k)) :
    (firstOrderMvQuotIso O k hπ d).inv.hom.left.hom z =
      (firstOrderMvQuotAlgEquiv O k hπ d).symm z := by
  have h : (firstOrderMvQuotIso O k hπ d).inv.hom.left.hom =
      (firstOrderMvQuotAlgEquiv O k hπ d).symm.toAlgHom :=
    ArtinLocalAlg.homMk'_hom_left_hom _ _
  rw [h]
  rfl

/-- Linear-functional morphism `vecDualOArtin O k r ⟶ dualNumbers O k` sending
`(a, w) ↦ (a, ∑ i, c i * w i)`. -/
noncomputable def vecDualOLinearHom (O k : Type u) [CommRing O] [Field k] [Algebra O k]
    {r : ℕ} (c : Fin r → k) :
    vecDualOArtin O k r ⟶ dualNumbers O k :=
  ArtinLocalAlg.homMk'
    { __ := TauCeti.AlgebraicGeometry.vecDualLinearRingHom c
      commutes' := fun s ↦ TrivSqZeroExt.ext
        (by
          change (algebraMap O k s + 0 : k) = algebraMap O k s
          exact add_zero _)
        (by
          change (0 : k) + ∑ i : Fin r, c i * (0 : k) = 0
          simp) } <| by
    ext z
    change (dualNumbers O k).augmentation
      (TauCeti.AlgebraicGeometry.vecDualLinearRingHom c z) =
      (vecDualOArtin O k r).augmentation z
    rw [augmentation_dualNumbers, vecDualOArtin_augmentation_eq]
    change (TrivSqZeroExt.inl (z : TrivSqZeroExt k (Fin r → k)).fst +
      TrivSqZeroExt.inr (∑ i : Fin r, c i * (z : TrivSqZeroExt k (Fin r → k)).snd i) :
      k[ε]).fst = (z : TrivSqZeroExt k (Fin r → k)).fst
    simp

private lemma vecDualOLinearHom_hom_eq {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {r : ℕ} (c : Fin r → k) :
    (vecDualOLinearHom O k c).hom.left.hom =
      { __ := TauCeti.AlgebraicGeometry.vecDualLinearRingHom c
        commutes' := fun s ↦ TrivSqZeroExt.ext (add_zero (algebraMap O k s)) (by
          change (0 : k) + ∑ i : Fin r, c i * (0 : k) = 0
          simp) } :=
  ArtinLocalAlg.homMk'_hom_left_hom _ _

/-- Pointwise evaluation of `vecDualOLinearHom O k c` on `z : TrivSqZeroExt k (Fin r → k)`. -/
@[scoped simp, grind =]
theorem vecDualOLinearHom_apply {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {r : ℕ} (c : Fin r → k) (z : TrivSqZeroExt k (Fin r → k)) :
    ((vecDualOLinearHom O k c).hom.left.hom z : k[ε]) =
      TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (∑ i : Fin r, c i * z.snd i) := by
  rw [vecDualOLinearHom_hom_eq]
  rfl

/-- When `algebraMap O k` is surjective, morphisms `vecDualOArtin O k r ⟶ dualNumbers O k` in
`ArtinLocalAlg O k` correspond bijectively to coordinate vectors `Fin r → k`. -/
noncomputable def vecDualOHomEquiv {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    (hπ : Function.Surjective (algebraMap O k)) (r : ℕ) :
    (Fin r → k) ≃ (vecDualOArtin O k r ⟶ dualNumbers O k) where
  toFun := vecDualOLinearHom O k
  invFun φ i :=
    (φ.hom.left.hom (TrivSqZeroExt.inr (Pi.single i (1 : k)) : TrivSqZeroExt k (Fin r → k)) :
      k[ε]).snd
  left_inv c := by
    classical
    ext i
    dsimp only
    rw [vecDualOLinearHom_apply]
    change (0 : k) + ∑ j : Fin r, c j * (Pi.single i (1 : k) : Fin r → k) j = c i
    simp [Pi.single_apply]
  right_inv φ := by
    classical
    let f : TrivSqZeroExt k (Fin r → k) →ₐ[O] k[ε] := φ.hom.left.hom
    let c : Fin r → k := fun i ↦ (f (TrivSqZeroExt.inr (Pi.single i (1 : k)))).snd
    apply ArtinLocalAlg.hom_ext
    ext z
    let w : TrivSqZeroExt k (Fin r → k) := z
    have hfst : ∀ u : TrivSqZeroExt k (Fin r → k), (f u : k[ε]).fst = u.fst := fun u ↦ by
      have haug := ArtinLocalAlg.augmentation_hom_apply φ u
      rwa [dualNumbers_augmentation_apply, vecDualOArtin_augmentation_apply] at haug
    have hinl : ∀ a : k, (f (TrivSqZeroExt.inl a) : k[ε]) = TrivSqZeroExt.inl a := fun a ↦ by
      obtain ⟨s, rfl⟩ := hπ a
      have hcomm := f.commutes s
      rwa [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.algebraMap_eq_inl'] at hcomm
    have hinr_single : ∀ i : Fin r,
        (f (TrivSqZeroExt.inr (Pi.single i (1 : k))) : k[ε]) = TrivSqZeroExt.inr (c i) :=
      fun i ↦ by
        let u : k[ε] := f (TrivSqZeroExt.inr (Pi.single i (1 : k)))
        have hu0 : u.fst = 0 := hfst (TrivSqZeroExt.inr (Pi.single i (1 : k)))
        exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq u).symm.trans (by
          rw [hu0, TrivSqZeroExt.inl_zero, zero_add])
    have hw_decomp : w = TrivSqZeroExt.inl w.fst +
        ∑ i : Fin r, TrivSqZeroExt.inl (w.snd i) * TrivSqZeroExt.inr (Pi.single i (1 : k)) := by
      simp_rw [TrivSqZeroExt.inl_mul_inr, ← TrivSqZeroExt.inr_sum]
      exact TrivSqZeroExt.ext (by simp) (by
        ext j
        simp [Finset.sum_apply, Pi.single_apply])
    change ((vecDualOLinearHom O k c).hom.left.hom w : k[ε]) = (f w : k[ε])
    rw [vecDualOLinearHom_apply]
    symm
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_sum, hinl]
    congr 1
    rw [TrivSqZeroExt.inr_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hinl, hinr_single, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_comm]

/-- For any `D : ArtinLocalAlg O k ⥤ Type w` satisfying `(H0)` and `(H2)`, any family of tangent
vectors `v : Fin r → TangentSpace D` is realized by `η ∈ D(vecDualOArtin O k r)` such that
`D(vecDualOLinearHom O k c)(η) = ∑ i, c i • v i` for all `c : Fin r → k`. -/
theorem exists_vecDualO_universal_deform {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH0 D] [HasSchlessingerH2 D] :
    ∀ (r : ℕ) (v : Fin r → TangentSpace D),
      ∃ η : D.obj (vecDualOArtin O k r),
        ∀ c : Fin r → k, D.map (vecDualOLinearHom O k c) η = (∑ i : Fin r, c i • v i).val := by
  intro r
  induction r with
  | zero =>
    intro v
    let fromK : residue O k ⟶ vecDualOArtin O k 0 :=
      ArtinLocalAlg.homMk' (TrivSqZeroExt.inlAlgHom O k (Fin 0 → k)) <| by
        ext a
        change (vecDualOArtin O k 0).augmentation (TrivSqZeroExt.inl a) =
          (residue O k).augmentation a
        rw [augmentation_residue, vecDualOArtin_augmentation_apply]
        rfl
    have hfrom_eq : fromK.hom.left.hom = TrivSqZeroExt.inlAlgHom O k (Fin 0 → k) :=
      ArtinLocalAlg.homMk'_hom_left_hom _ _
    have _ : Unique (D.obj (residue O k)) :=
      (HasSchlessingerH0.nonempty_unique_residue (F := D)).some
    let h0 : D.obj (residue O k) := default
    refine ⟨D.map fromK h0, fun c ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hcomp : fromK ≫ vecDualOLinearHom O k c = fromResidueDualNumbers O k := by
      apply ArtinLocalAlg.hom_ext
      ext a
      change ((vecDualOLinearHom O k c).hom.left.hom (fromK.hom.left.hom a) : k[ε]) =
        ((fromResidueDualNumbers O k).hom.left.hom a : k[ε])
      rw [fromResidueDualNumbers_hom_left_hom_apply, hfrom_eq]
      change ((vecDualOLinearHom O k c).hom.left.hom
        (TrivSqZeroExt.inl (a : k) : TrivSqZeroExt k (Fin 0 → k)) : k[ε]) = _
      rw [vecDualOLinearHom_apply]
      exact TrivSqZeroExt.ext (add_zero (a : k)) (by
        change (0 : k) + ∑ i : Fin 0, c i * (0 : k) = 0
        simp)
    rw [← Functor.map_comp_apply, hcomp]
    have h0eq : h0 = (HasSchlessingerH0.nonempty_unique_residue (F := D)).some.default :=
      Subsingleton.elim _ _
    rw [h0eq]
    rfl
  | succ r ih =>
    intro v
    obtain ⟨ηr, hηr⟩ := ih (fun i ↦ v i.castSucc)
    let P := ArtinLocalAlg.pullback (toResidue (vecDualOArtin O k r))
      (toResidue (dualNumbers O k)) (toResidue_surjective (dualNumbers O k))
    have hbij := HasSchlessingerH2.bijective_pullback_dualNumbers (F := D) (vecDualOArtin O k r)
    have _ : Unique (D.obj (residue O k)) :=
      (HasSchlessingerH0.nonempty_unique_residue (F := D)).some
    let pair : { p : D.obj (vecDualOArtin O k r) × D.obj (dualNumbers O k) //
        D.map (toResidue (vecDualOArtin O k r)) p.1 =
          D.map (toResidue (dualNumbers O k)) p.2 } :=
      ⟨(ηr, (v (Fin.last r)).val), Subsingleton.elim _ _⟩
    obtain ⟨ηP, hηP⟩ := hbij.2 pair
    have hηP₁ : D.map (pullbackFst _ _ _) ηP = ηr := congrArg (fun t ↦ t.1.1) hηP
    have hηP₂ : D.map (pullbackSnd _ _ _) ηP = (v (Fin.last r)).val :=
      congrArg (fun t ↦ t.1.2) hηP
    let pL : P.obj.left →ₐ[O] TrivSqZeroExt k (Fin r → k) :=
      (pullbackFst (toResidue (vecDualOArtin O k r)) (toResidue (dualNumbers O k))
        (toResidue_surjective (dualNumbers O k))).hom.left.hom
    let pR : P.obj.left →ₐ[O] k[ε] :=
      (pullbackSnd (toResidue (vecDualOArtin O k r)) (toResidue (dualNumbers O k))
        (toResidue_surjective (dualNumbers O k))).hom.left.hom
    have hPfst : ∀ z : P.obj.left, (pL z).fst = (pR z).fst := fun z ↦ by
      have h1 : (vecDualOArtin O k r).augmentation (pL z) = P.augmentation z :=
        ArtinLocalAlg.augmentation_hom_apply (pullbackFst _ _ _) z
      have h2 : (dualNumbers O k).augmentation (pR z) = P.augmentation z :=
        ArtinLocalAlg.augmentation_hom_apply (pullbackSnd _ _ _) z
      rw [vecDualOArtin_augmentation_apply] at h1
      rw [augmentation_dualNumbers] at h2
      exact h1.trans h2.symm
    let toVecAlg : P.obj.left →ₐ[O] TrivSqZeroExt k (Fin (r + 1) → k) :=
      { toFun := fun z ↦
          TrivSqZeroExt.inl (pL z).fst +
            TrivSqZeroExt.inr (Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd)
        map_one' := TrivSqZeroExt.ext (by simp [map_one]) (by
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_one, TrivSqZeroExt.snd_one]
          exact Fin.lastCases (by simp) (fun _ ↦ by simp) j)
        map_mul' := fun x y ↦ TrivSqZeroExt.ext (by simp [map_mul]) (by
          have hxfst := hPfst x
          have hyfst := hPfst y
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          exact Fin.lastCases (by simp [hxfst, hyfst]) (fun _ ↦ by simp [mul_comm]) j)
        map_zero' := TrivSqZeroExt.ext (by simp [map_zero]) (by
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_zero, TrivSqZeroExt.snd_zero]
          exact Fin.lastCases (by simp) (fun _ ↦ by simp) j)
        map_add' := fun x y ↦ TrivSqZeroExt.ext (by simp [map_add]) (by
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_add, Pi.add_apply]
          exact Fin.lastCases (by simp) (fun _ ↦ by simp) j)
        commutes' := fun s ↦ by
          have hLs := pL.commutes s
          have hRs := pR.commutes s
          refine TrivSqZeroExt.ext (by
            simp only [hLs, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.algebraMap_eq_inl']) (by
            ext j
            simp only [hLs, hRs, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.algebraMap_eq_inl']
            exact Fin.lastCases (by simp) (fun _ ↦ by simp) j) }
    let toVec : P ⟶ vecDualOArtin O k (r + 1) :=
      ArtinLocalAlg.homMk' toVecAlg <| by
        ext z
        change (vecDualOArtin O k (r + 1)).augmentation (toVecAlg z) = P.augmentation z
        have h1 : (vecDualOArtin O k r).augmentation (pL z) = P.augmentation z :=
          ArtinLocalAlg.augmentation_hom_apply (pullbackFst _ _ _) z
        rw [vecDualOArtin_augmentation_apply] at h1 ⊢
        simpa [toVecAlg] using h1
    have htoVec_eq : toVec.hom.left.hom = toVecAlg := ArtinLocalAlg.homMk'_hom_left_hom _ _
    refine ⟨D.map toVec ηP, fun c ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]
    let mL : P ⟶ dualNumbers O k :=
      pullbackFst _ _ _ ≫ vecDualOLinearHom O k (fun i ↦ c i.castSucc)
    let mR : P ⟶ dualNumbers O k :=
      pullbackSnd _ _ _ ≫ scaleDualNumbers O (c (Fin.last r))
    let mD : P ⟶ dualNumbersPullback O k := dualNumbersPullbackLift mL mR
    have hcomp : toVec ≫ vecDualOLinearHom O k c = mD ≫ addDualNumbers O k := by
      apply ArtinLocalAlg.hom_ext
      ext z
      have hLHS : ((toVec ≫ vecDualOLinearHom O k c).hom.left.hom z : k[ε]) =
          ((vecDualOLinearHom O k c).hom.left.hom (toVecAlg z) : k[ε]) :=
        congrArg _ (DFunLike.congr_fun htoVec_eq z)
      rw [hLHS, vecDualOLinearHom_apply, dualNumbersPullbackLift_add_apply]
      have hL := vecDualOLinearHom_apply (O := O) (fun i ↦ c i.castSucc) (pL z)
      have hR := scaleDualNumbers_apply_inl_add_inr (Λ := O) (c (Fin.last r)) (pR z)
      change (mL.hom.left.hom z : k[ε]) = _ at hL
      change (mR.hom.left.hom z : k[ε]) = _ at hR
      have htfst : (toVecAlg z).fst = (pL z).fst := by simp [toVecAlg]
      have htsnd : (toVecAlg z).snd = Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd := by
        simp [toVecAlg]
      rw [hL, hR, htfst, htsnd, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      refine TrivSqZeroExt.ext ?_ ?_
      · change (pL z).fst + 0 = ((pL z).fst + 0) + 0
        simp only [add_zero]
      · change (0 : k) + ((∑ i : Fin r, c i.castSucc * (pL z).snd i) +
            c (Fin.last r) * (pR z).snd) =
          0 + ((0 + ∑ i : Fin r, c i.castSucc * (pL z).snd i) + (0 + c (Fin.last r) * (pR z).snd))
        simp only [zero_add]
    rw [← Functor.map_comp_apply, hcomp, Functor.map_comp_apply]
    symm
    refine TangentSpace.add_val_of_map D (z := D.map mD ηP) ?_ ?_
    · rw [← Functor.map_comp_apply]
      change D.map (dualNumbersPullbackLift mL mR ≫ dualNumbersPullbackFst O k) ηP = _
      rw [dualNumbersPullbackLift_fst, Functor.map_comp_apply, hηP₁]
      exact hηr (fun i ↦ c i.castSucc)
    · rw [← Functor.map_comp_apply]
      change D.map (dualNumbersPullbackLift mL mR ≫ dualNumbersPullbackSnd O k) ηP = _
      rw [dualNumbersPullbackLift_snd, Functor.map_comp_apply, hηP₂, TangentSpace.smul_val]

/-- **Universal first-order deformation over `O`**: for any functor `D : ArtinLocalAlg O k ⥤ Type w`
satisfying `(H0)`, `(H2)`, and `(H3)` with `d = finrank k (TangentSpace D)`, there exists
`ξ₀ ∈ D(S ⧸ J_0)` such that every tangent vector `v ∈ TangentSpace D` is induced by a *unique*
morphism `δ : (S ⧸ J_0) ⟶ dualNumbers O k` in `ArtinLocalAlg O k`. -/
theorem exists_firstOrder_mvQuot_universal_deform {O k : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [Field k] [Algebra O k] (hπ : Function.Surjective (algebraMap O k))
    (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH3 D] {d : ℕ}
    (hd : d = Module.finrank k (TangentSpace D)) :
    ∃ ξ₀ : D.obj (mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d)
        (firstOrderMvIdeal_le_maximalIdeal O d) ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal O d⟩),
      ∀ v : TangentSpace D,
        ∃! δ : mvPowQuotArtin O k hπ d (firstOrderMvIdeal O d)
            (firstOrderMvIdeal_le_maximalIdeal O d)
            ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal O d⟩ ⟶ dualNumbers O k,
          D.map δ ξ₀ = v.val := by
  classical
  let _ : FiniteDimensional k (TangentSpace D) := HasSchlessingerH3.finite_tangentSpace
  let b : Module.Basis (Fin d) k (TangentSpace D) :=
    (Module.finBasis k (TangentSpace D)).reindex (finCongr hd.symm)
  obtain ⟨η, hη⟩ := exists_vecDualO_universal_deform D d b
  let eIso := firstOrderMvQuotIso O k hπ d
  refine ⟨D.map eIso.inv η, fun v ↦ ?_⟩
  let c₀ : Fin d → k := b.repr v
  refine ⟨eIso.hom ≫ vecDualOLinearHom O k c₀, ?_, fun δ hδ ↦ ?_⟩
  · dsimp only
    rw [← Functor.map_comp_apply, ← Category.assoc, eIso.inv_hom_id, Category.id_comp, hη c₀]
    rw [show ∑ i : Fin d, c₀ i • b i = v from b.sum_repr v]
  · dsimp only at hδ
    let c : Fin d → k := (vecDualOHomEquiv hπ d).symm (eIso.inv ≫ δ)
    have hc_hom : vecDualOLinearHom O k c = eIso.inv ≫ δ :=
      (vecDualOHomEquiv hπ d).apply_symm_apply (eIso.inv ≫ δ)
    have hsum_eq : ∑ i : Fin d, c i • b i = v :=
      TangentSpace.ext (by rw [← hη c, hc_hom, Functor.map_comp_apply, hδ])
    have hc_eq : c = c₀ := funext fun i ↦ by
      simpa [c₀, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using
        congrArg (fun x ↦ b.repr x i) hsum_eq
    have hinv_eq : eIso.inv ≫ δ = vecDualOLinearHom O k c₀ := by rw [← hc_hom, hc_eq]
    have hδ_id : δ = eIso.hom ≫ eIso.inv ≫ δ := by
      rw [← Category.assoc, eIso.hom_inv_id, Category.id_comp]
    rw [hδ_id, hinv_eq]

/-! ### 3. Formal Smoothness and Böckle's Cotangent-Identity Automorphism Criterion -/

/-- **Formal smoothness of `MvPowerSeries (Fin d) O` on `ArtinLocalAlg O k`**: for every
surjective morphism `p : A' ⟶ A` in `ArtinLocalAlg O k` and every augmented `O`-algebra
homomorphism `φ : MvPowerSeries (Fin d) O →ₐ[O] A`, there exists an augmented `O`-algebra
homomorphism `ψ : MvPowerSeries (Fin d) O →ₐ[O] A'` lifting `φ` along `p`. -/
theorem lift_mvPowerSeries_along_surjective {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {d : ℕ} {A' A : ArtinLocalAlg O k} (p : A' ⟶ A) (hp : Function.Surjective p.hom.left.hom)
    (φ : MvPowerSeries (Fin d) O →ₐ[O] A.obj.left)
    (hφ : A.augmentation.comp φ = mvPowAug O k d) :
    ∃ ψ : MvPowerSeries (Fin d) O →ₐ[O] A'.obj.left,
      A'.augmentation.comp ψ = mvPowAug O k d ∧ p.hom.left.hom.comp ψ = φ := by
  classical
  choose a ha using fun i : Fin d ↦ hp (φ (MvPowerSeries.X i))
  have ha_mem : ∀ i : Fin d, a i ∈ IsLocalRing.maximalIdeal A'.obj.left := fun i ↦ by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, ← ArtinLocalAlg.augmentation_hom_apply p (a i),
      ha i]
    simpa [mvPowAug_apply] using AlgHom.congr_fun hφ (MvPowerSeries.X i)
  have hφX_mem : ∀ i : Fin d, φ (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal A.obj.left :=
    fun i ↦ by
      rw [← ArtinLocalAlg.augmentation_eq_zero_iff]
      simpa [mvPowAug_apply] using AlgHom.congr_fun hφ (MvPowerSeries.X i)
  obtain ⟨N', hN'⟩ := exists_maximalIdeal_pow_eq_bot_artinO A'
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_eq_bot_artinO A
  let ψ : MvPowerSeries (Fin d) O →ₐ[O] A'.obj.left :=
    mvPowerSeriesEvalOfNilpotent (Λ := O) hN' a ha_mem
  have hpψ : p.hom.left.hom.comp ψ = φ := by
    have h1 := mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hN (fun i ↦ φ (MvPowerSeries.X i))
      hφX_mem (p.hom.left.hom.comp ψ) fun i ↦ by
        change p.hom.left.hom (ψ (MvPowerSeries.X i)) = φ (MvPowerSeries.X i)
        rw [mvPowerSeriesEvalOfNilpotent_X, ha i]
    have h2 := mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hN (fun i ↦ φ (MvPowerSeries.X i))
      hφX_mem φ fun _ ↦ rfl
    exact h1.trans h2.symm
  refine ⟨ψ, ?_, hpψ⟩
  rw [← ArtinLocalAlg.augmentation_comp p, AlgHom.comp_assoc, hpψ, hφ]

private def iterRingEnd {R : Type*} [CommRing R] (f : R →+* R) : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | n + 1 => f.comp (iterRingEnd f n)

private lemma iterRingEnd_surjective {R : Type*} [CommRing R] {f : R →+* R}
    (hf : Function.Surjective f) : ∀ n : ℕ, Function.Surjective (iterRingEnd f n)
  | 0 => Function.surjective_id
  | n + 1 => hf.comp (iterRingEnd_surjective hf n)

private lemma injective_of_surjective_ringEnd {R : Type*} [CommRing R] [IsNoetherianRing R]
    {f : R →+* R} (hf : Function.Surjective f) : Function.Injective f := by
  let K : ℕ →o Ideal R :=
    { toFun := fun n ↦ RingHom.ker (iterRingEnd f n)
      monotone' := monotone_nat_of_le_succ fun n x hx ↦ by
        rw [RingHom.mem_ker] at hx ⊢
        change f (iterRingEnd f n x) = 0
        rw [hx, map_zero] }
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  have hstab : RingHom.ker (iterRingEnd f (m + 1)) = RingHom.ker (iterRingEnd f m) :=
    (hm (m + 1) (Nat.le_succ m)).symm
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [RingHom.mem_ker] at hx
  obtain ⟨y, rfl⟩ := iterRingEnd_surjective hf m x
  have hy : y ∈ RingHom.ker (iterRingEnd f (m + 1)) := RingHom.mem_ker.mpr hx
  rw [hstab, RingHom.mem_ker] at hy
  rw [hy]
  exact Ideal.zero_mem ⊥

/-- **Böckle's cotangent-identity automorphism theorem (Böckle 2013, Lemma 2.3)**: over any
complete Noetherian local ring `O`, every `O`-algebra endomorphism `Φ` of `MvPowerSeries (Fin d) O`
satisfying `Φ(X_i) - X_i ∈ 𝔪_O S ⊔ 𝔪_S^2` for all `i : Fin d` is bijective. -/
theorem bijective_mvPowerSeries_endomorphism_of_cotangent_id {O : Type u} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {d : ℕ} (Φ : MvPowerSeries (Fin d) O →ₐ[O] MvPowerSeries (Fin d) O)
    (hΦ : ∀ i : Fin d, Φ (MvPowerSeries.X i) - MvPowerSeries.X i ∈ firstOrderMvIdeal O d) :
    Function.Bijective Φ := by
  let S := MvPowerSeries (Fin d) O
  let 𝔪 := IsLocalRing.maximalIdeal S
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d
  let _ : IsAdicComplete 𝔪 S := isAdicComplete_mvPowerSeries_maximalIdeal d
  have h𝔪_comap : 𝔪 = (IsLocalRing.maximalIdeal O).comap MvPowerSeries.constantCoeff :=
    maximalIdeal_mvPowerSeries_eq_comap_constantCoeff
  have h𝔪_sup : 𝔪 = Ideal.map (algebraMap O S) (IsLocalRing.maximalIdeal O) ⊔
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := O))) :=
    maximalIdeal_mvPowerSeries_eq_map_sup_span_X O d
  have hΦ_le : 𝔪 ≤ 𝔪.comap Φ.toRingHom := by
    conv_lhs => rw [h𝔪_sup]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Φ.commutes, ← MvPowerSeries.c_eq_algebraMap, h𝔪_comap, Ideal.mem_comap,
        MvPowerSeries.constantCoeff_C]
      exact hr
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hXi_mem : (MvPowerSeries.X i : S) ∈ 𝔪 := by
        rw [h𝔪_comap, Ideal.mem_comap, MvPowerSeries.constantCoeff_X]
        exact zero_mem _
      have hsum : Φ (MvPowerSeries.X i) =
          MvPowerSeries.X i + (Φ (MvPowerSeries.X i) - MvPowerSeries.X i) := by ring
      rw [hsum]
      exact add_mem hXi_mem (firstOrderMvIdeal_le_maximalIdeal O d (hΦ i))
  have hΦ_max : ∀ x ∈ 𝔪, Φ x ∈ 𝔪 := fun x hx ↦ hΦ_le hx
  have hΦ_pow : ∀ (n : ℕ) {x : S}, x ∈ 𝔪 ^ n → Φ x ∈ 𝔪 ^ n := fun n x hx ↦ by
    have hpow := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hΦ_le) n
    rw [← Ideal.map_pow] at hpow
    exact hpow (Ideal.mem_map_of_mem Φ.toRingHom hx)
  let approxIdeal : ℕ → Ideal S := fun n ↦
    { carrier := { x : S | x ∈ 𝔪 ^ n ∧ ∃ y ∈ 𝔪 ^ n, x - Φ y ∈ 𝔪 ^ (n + 1) }
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun {x₁ x₂} ⟨hx₁, y₁, hy₁, hd₁⟩ ⟨hx₂, y₂, hy₂, hd₂⟩ ↦
        ⟨add_mem hx₁ hx₂, y₁ + y₂, add_mem hy₁ hy₂, by
          rw [map_add, show x₁ + x₂ - (Φ y₁ + Φ y₂) = (x₁ - Φ y₁) + (x₂ - Φ y₂) by ring]
          exact add_mem hd₁ hd₂⟩
      smul_mem' := fun s {x} ⟨hx, y, hy, hd⟩ ↦ by
        rw [smul_eq_mul]
        refine ⟨Ideal.mul_mem_left _ s hx,
          algebraMap O S (MvPowerSeries.constantCoeff s) * y,
          Ideal.mul_mem_left _ _ hy, ?_⟩
        have hs_sub : s - algebraMap O S (MvPowerSeries.constantCoeff s) ∈ 𝔪 := by
          rw [h𝔪_comap, Ideal.mem_comap, map_sub, ← MvPowerSeries.c_eq_algebraMap,
            MvPowerSeries.constantCoeff_C, sub_self]
          exact zero_mem _
        have hrew : s * x - Φ (algebraMap O S (MvPowerSeries.constantCoeff s) * y) =
            algebraMap O S (MvPowerSeries.constantCoeff s) * (x - Φ y) +
              (s - algebraMap O S (MvPowerSeries.constantCoeff s)) * x := by
          rw [map_mul, Φ.commutes]
          ring
        rw [hrew]
        refine add_mem (Ideal.mul_mem_left _ _ hd) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hs_sub hx }
  have happrox_one : 𝔪 ≤ approxIdeal 1 := by
    have hMO_le : Ideal.map (algebraMap O S) (IsLocalRing.maximalIdeal O) ≤ approxIdeal 1 := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hrm : algebraMap O S r ∈ 𝔪 ^ 1 := by
        rw [pow_one, h𝔪_comap, Ideal.mem_comap, ← MvPowerSeries.c_eq_algebraMap,
          MvPowerSeries.constantCoeff_C]
        exact hr
      have hd0 : algebraMap O S r - Φ (algebraMap O S r) ∈ 𝔪 ^ 2 := by
        rw [Φ.commutes, sub_self]
        exact zero_mem _
      exact ⟨hrm, algebraMap O S r, hrm, hd0⟩
    have hsq_le : 𝔪 ^ 2 ≤ approxIdeal 1 := fun z hz ↦ by
      have hz1 : z ∈ 𝔪 ^ 1 := by
        rw [pow_one]
        exact Ideal.pow_le_self two_ne_zero hz
      exact ⟨hz1, 0, zero_mem _, by simpa using hz⟩
    have hJ0_le : firstOrderMvIdeal O d ≤ approxIdeal 1 := sup_le hMO_le hsq_le
    rw [h𝔪_sup]
    refine sup_le hMO_le (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hXi_m : (MvPowerSeries.X i : S) ∈ 𝔪 := by
      rw [h𝔪_comap, Ideal.mem_comap, MvPowerSeries.constantCoeff_X]
      exact zero_mem _
    have hΦXi : Φ (MvPowerSeries.X i) ∈ approxIdeal 1 :=
      ⟨by simpa using hΦ_max _ hXi_m, MvPowerSeries.X i, by simpa using hXi_m, by simp⟩
    have hrew : (MvPowerSeries.X i : S) =
        Φ (MvPowerSeries.X i) - (Φ (MvPowerSeries.X i) - MvPowerSeries.X i) := by ring
    rw [hrew]
    exact sub_mem hΦXi (hJ0_le (hΦ i))
  have happrox_mul : ∀ n : ℕ, approxIdeal 1 * approxIdeal n ≤ approxIdeal (n + 1) := fun n ↦ by
    rw [Ideal.mul_le]
    rintro a ⟨ha, u, hu, hdu⟩ b ⟨hb, v, hv, hdv⟩
    rw [pow_one] at ha hu
    have hab : a * b ∈ 𝔪 ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha hb
    have huv : u * v ∈ 𝔪 ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hu hv
    refine ⟨hab, u * v, huv, ?_⟩
    rw [show a * b - Φ (u * v) = (a - Φ u) * b + Φ u * (b - Φ v) by
      rw [map_mul]
      ring]
    have h1 : (a - Φ u) * b ∈ 𝔪 ^ (n + 2) := by
      rw [show n + 2 = 2 + n by omega, pow_add]
      exact Ideal.mul_mem_mul hdu hb
    have h2 : Φ u * (b - Φ v) ∈ 𝔪 ^ (n + 2) := by
      rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]
      exact Ideal.mul_mem_mul (hΦ_max u hu) hdv
    exact add_mem h1 h2
  have hpow_le_approx : ∀ n : ℕ, 𝔪 ^ n ≤ approxIdeal n := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact ⟨by simp, 1, by simp, by simp⟩
    | succ n ih =>
      rw [pow_succ']
      exact (Ideal.mul_mono happrox_one ih).trans (happrox_mul n)
  have hsurj : Function.Surjective Φ := fun s ↦ by
    have hstep : ∀ (n : ℕ) (r : S), r ∈ 𝔪 ^ n → ∃ y ∈ 𝔪 ^ n, r - Φ y ∈ 𝔪 ^ (n + 1) :=
      fun n r hr ↦ (hpow_le_approx n hr).2
    let rem : ∀ n : ℕ, { r : S // r ∈ 𝔪 ^ n } := fun n ↦
      Nat.rec ⟨s, by simp⟩ (fun k rk ↦
        ⟨rk.1 - Φ (hstep k rk.1 rk.2).choose, (hstep k rk.1 rk.2).choose_spec.2⟩) n
    let ySeq : ℕ → S := fun k ↦ (hstep k (rem k).1 (rem k).2).choose
    have hy_mem : ∀ k : ℕ, ySeq k ∈ 𝔪 ^ k := fun k ↦
      (hstep k (rem k).1 (rem k).2).choose_spec.1
    let partSum : ℕ → S := fun n ↦ ∑ k ∈ Finset.range n, ySeq k
    have hrem_eq : ∀ n : ℕ, s - Φ (partSum n) = (rem n).1 := fun n ↦ by
      induction n with
      | zero => simp [partSum, rem]
      | succ n ih =>
        have hps : partSum (n + 1) = partSum n + ySeq n := Finset.sum_range_succ ySeq n
        have hrm : (rem (n + 1)).1 = (rem n).1 - Φ (ySeq n) := rfl
        rw [hps, hrm, map_add, ← sub_sub, ih]
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → partSum m - partSum n ∈ 𝔪 ^ m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have hps : partSum (n + 1) = partSum n + ySeq n := Finset.sum_range_succ ySeq n
        rw [show partSum m - partSum (n + 1) = (partSum m - partSum n) - ySeq n by
          rw [hps]
          ring]
        exact sub_mem ih (Ideal.pow_le_pow_right hmn (hy_mem n))
    obtain ⟨t, ht⟩ := IsPrecomplete.prec (I := 𝔪) inferInstance (f := partSum) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact hcauchy hmn
    refine ⟨t, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := 𝔪) (s - Φ t) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have htn : partSum n - t ∈ 𝔪 ^ n := by simpa [SModEq.sub_mem] using ht n
    have hΦtn : Φ (partSum n) - Φ t ∈ 𝔪 ^ n := by
      rw [← map_sub]
      exact hΦ_pow n htn
    have hsn : s - Φ (partSum n) ∈ 𝔪 ^ n := by
      rw [hrem_eq n]
      exact (rem n).2
    rw [show s - Φ t = (s - Φ (partSum n)) + (Φ (partSum n) - Φ t) by ring]
    exact add_mem hsn hΦtn
  exact ⟨injective_of_surjective_ringEnd (f := Φ.toRingHom) hsurj, hsurj⟩

/-- Packaging of Böckle's Lemma 2.3 as an `O`-algebra automorphism
`MvPowerSeries (Fin d) O ≃ₐ[O] MvPowerSeries (Fin d) O`. -/
noncomputable def mvPowerSeriesAutOfCotangentId {O : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {d : ℕ}
    (Φ : MvPowerSeries (Fin d) O →ₐ[O] MvPowerSeries (Fin d) O)
    (hΦ : ∀ i : Fin d, Φ (MvPowerSeries.X i) - MvPowerSeries.X i ∈ firstOrderMvIdeal O d) :
    MvPowerSeries (Fin d) O ≃ₐ[O] MvPowerSeries (Fin d) O :=
  AlgEquiv.ofBijective Φ (bijective_mvPowerSeries_endomorphism_of_cotangent_id Φ hΦ)

/-- Evaluation of `mvPowerSeriesAutOfCotangentId Φ hΦ` agrees with `Φ`. -/
@[simp, grind =]
theorem mvPowerSeriesAutOfCotangentId_apply {O : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {d : ℕ}
    (Φ : MvPowerSeries (Fin d) O →ₐ[O] MvPowerSeries (Fin d) O)
    (hΦ : ∀ i : Fin d, Φ (MvPowerSeries.X i) - MvPowerSeries.X i ∈ firstOrderMvIdeal O d)
    (f : MvPowerSeries (Fin d) O) :
    mvPowerSeriesAutOfCotangentId Φ hΦ f = Φ f := rfl

/-! ### 4. Concrete Witnesses over Fields and `ℤ_[p]` and Sharpness Counterexample -/

/-- Every field `k` is adically complete at its maximal ideal `⊥`. -/
scoped instance isAdicComplete_maximalIdeal_field (k : Type u) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal k) k where
  toIsHausdorff := ⟨fun x hx ↦ by
    have hx1 := hx 1
    rwa [SModEq.sub_mem, sub_zero, pow_one, smul_eq_mul, Ideal.mul_top,
      IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx1⟩
  toIsPrecomplete := ⟨fun f hf ↦ by
    refine ⟨f 1, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [SModEq.sub_mem]
    · have hfn := hf (Nat.succ_le_of_lt hn)
      rw [SModEq.sub_mem, pow_one, smul_eq_mul, Ideal.mul_top,
        IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, sub_eq_zero] at hfn
      rw [SModEq.sub_mem, ← hfn, sub_self]
      exact zero_mem _⟩

/-- Nonlinear `k`-algebra shear endomorphism `X_i ↦ X_i + X_i^2` on `MvPowerSeries (Fin d) k`. -/
noncomputable def fieldMvPowerSeriesShearEnd (k : Type u) [Field k] (d : ℕ) :
    MvPowerSeries (Fin d) k →ₐ[k] MvPowerSeries (Fin d) k :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (a := fun i : Fin d ↦
      (MvPowerSeries.X i : MvPowerSeries (Fin d) k) + (MvPowerSeries.X i) ^ 2)
    fun _ ↦ by simp)

/-- Evaluation of `fieldMvPowerSeriesShearEnd k d` on `X i`. -/
@[simp, grind =]
theorem fieldMvPowerSeriesShearEnd_X (k : Type u) [Field k] {d : ℕ} (i : Fin d) :
    fieldMvPowerSeriesShearEnd k d (MvPowerSeries.X i) =
      MvPowerSeries.X i + (MvPowerSeries.X i) ^ 2 := by
  rw [fieldMvPowerSeriesShearEnd, MvPowerSeries.substAlgHom_X]

/-- Concrete witness over `O = k` (in particular for `d = 0, 1, 2`): the nonlinear shear
`X_i ↦ X_i + X_i^2` is an automorphism of `MvPowerSeries (Fin d) k`. -/
theorem bijective_fieldMvPowerSeriesShearEnd (k : Type u) [Field k] (d : ℕ) :
    Function.Bijective (fieldMvPowerSeriesShearEnd k d) := by
  refine bijective_mvPowerSeries_endomorphism_of_cotangent_id (fieldMvPowerSeriesShearEnd k d)
    fun i ↦ ?_
  rw [fieldMvPowerSeriesShearEnd_X, add_sub_cancel_left, firstOrderMvIdeal_eq_map_sup_span_X_sq]
  exact Ideal.mem_sup_right
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := MvPowerSeries.X) i)) 2)

/-- Explicit equicharacteristic witness bundle at dimensions `d = 0, 1, 2`. -/
theorem field_witnesses_zero_one_two (k : Type u) [Field k] :
    Function.Bijective (fieldMvPowerSeriesShearEnd k 0) ∧
      Function.Bijective (fieldMvPowerSeriesShearEnd k 1) ∧
      Function.Bijective (fieldMvPowerSeriesShearEnd k 2) ∧
      Nonempty (mvPowQuotArtin k k Function.surjective_id 2 (firstOrderMvIdeal k 2)
        (firstOrderMvIdeal_le_maximalIdeal k 2) ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal k 2⟩ ≅
        vecDualOArtin k k 2) :=
  ⟨bijective_fieldMvPowerSeriesShearEnd k 0,
   bijective_fieldMvPowerSeriesShearEnd k 1,
   bijective_fieldMvPowerSeriesShearEnd k 2,
   ⟨firstOrderMvQuotIso k k Function.surjective_id 2⟩⟩

/-- Mixed-characteristic nonlinear `ℤ_[p]`-algebra endomorphism
`X_i ↦ (1 + p) X_i + X_i^2` on `MvPowerSeries (Fin d) ℤ_[p]`. -/
noncomputable def padicMvPowerSeriesEnd (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries (Fin d) ℤ_[p] :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (a := fun i : Fin d ↦
      (1 + MvPowerSeries.C (p : ℤ_[p])) *
        (MvPowerSeries.X i : MvPowerSeries (Fin d) ℤ_[p]) + (MvPowerSeries.X i) ^ 2)
    fun _ ↦ by simp)

/-- Evaluation of `padicMvPowerSeriesEnd p d` on `X i`. -/
@[simp, grind =]
theorem padicMvPowerSeriesEnd_X (p : ℕ) [Fact p.Prime] {d : ℕ} (i : Fin d) :
    padicMvPowerSeriesEnd p d (MvPowerSeries.X i) =
      (1 + MvPowerSeries.C (p : ℤ_[p])) * MvPowerSeries.X i + (MvPowerSeries.X i) ^ 2 := by
  rw [padicMvPowerSeriesEnd, MvPowerSeries.substAlgHom_X]

/-- Concrete mixed-characteristic witness over `O = ℤ_[p]`: `X_i ↦ (1 + p) X_i + X_i^2` is
bijective on `MvPowerSeries (Fin d) ℤ_[p]` for every `d : ℕ`. -/
theorem bijective_padicMvPowerSeriesEnd (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Function.Bijective (padicMvPowerSeriesEnd p d) := by
  refine bijective_mvPowerSeries_endomorphism_of_cotangent_id (padicMvPowerSeriesEnd p d)
    fun i ↦ ?_
  rw [padicMvPowerSeriesEnd_X,
    show (1 + MvPowerSeries.C (p : ℤ_[p])) * MvPowerSeries.X i + (MvPowerSeries.X i) ^ 2 -
      MvPowerSeries.X i =
      MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i + (MvPowerSeries.X i) ^ 2 by ring,
    firstOrderMvIdeal_eq_map_sup_span_X_sq]
  refine add_mem (Ideal.mem_sup_left ?_)
    (Ideal.mem_sup_right
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := MvPowerSeries.X) i)) 2))
  rw [MvPowerSeries.c_eq_algebraMap]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self (p : ℤ_[p])

/-- Explicit `p`-adic witness bundle over `O = ℤ_[p]` at dimensions `d = 0, 1, 2`. -/
theorem padic_witnesses_zero_one_two (p : ℕ) [Fact p.Prime] :
    Function.Bijective (padicMvPowerSeriesEnd p 0) ∧
      Function.Bijective (padicMvPowerSeriesEnd p 1) ∧
      Function.Bijective (padicMvPowerSeriesEnd p 2) ∧
      Nonempty (mvPowQuotArtin ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])
        IsLocalRing.residue_surjective 2 (firstOrderMvIdeal ℤ_[p] 2)
        (firstOrderMvIdeal_le_maximalIdeal ℤ_[p] 2)
        ⟨2, maximalIdeal_sq_le_firstOrderMvIdeal ℤ_[p] 2⟩ ≅
        vecDualOArtin ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) 2) :=
  ⟨bijective_padicMvPowerSeriesEnd p 0,
   bijective_padicMvPowerSeriesEnd p 1,
   bijective_padicMvPowerSeriesEnd p 2,
   ⟨firstOrderMvQuotIso ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) IsLocalRing.residue_surjective 2⟩⟩

/-- Sharpness counterexample to Böckle's Lemma 2.3: the `k`-algebra endomorphism
`Ψ : MvPowerSeries (Fin 1) k →ₐ[k] MvPowerSeries (Fin 1) k` sending `X 0 ↦ (X 0)^2`. -/
noncomputable def mvPowerSeriesSquaringEnd (k : Type u) [Field k] :
    MvPowerSeries (Fin 1) k →ₐ[k] MvPowerSeries (Fin 1) k :=
  MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (n := 2) two_ne_zero)

/-- `mvPowerSeriesSquaringEnd k` sends `X 0` to `(X 0)^2`. -/
@[simp, grind =]
theorem mvPowerSeriesSquaringEnd_X (k : Type u) [Field k] :
    mvPowerSeriesSquaringEnd k (MvPowerSeries.X 0) = (MvPowerSeries.X 0) ^ 2 := by
  rw [mvPowerSeriesSquaringEnd, MvPowerSeries.substAlgHom_X]

/-- `mvPowerSeriesSquaringEnd k` maps `X 0` into `maximalIdeal (MvPowerSeries (Fin 1) k)`. -/
theorem mvPowerSeriesSquaringEnd_X_mem_maximalIdeal (k : Type u) [Field k] :
    mvPowerSeriesSquaringEnd k (MvPowerSeries.X 0) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) k) := by
  rw [mvPowerSeriesSquaringEnd_X, maximalIdeal_mvPowerSeries_eq_comap_constantCoeff,
    Ideal.mem_comap, map_pow, MvPowerSeries.constantCoeff_X, zero_pow two_ne_zero]
  exact zero_mem _

/-- `mvPowerSeriesSquaringEnd k` violates the cotangent-identity congruence hypothesis of
Böckle's Lemma 2.3: `Ψ(X 0) - X 0 ∉ firstOrderMvIdeal k 1`. -/
theorem mvPowerSeriesSquaringEnd_sub_X_notMem_firstOrderMvIdeal (k : Type u) [Field k] :
    mvPowerSeriesSquaringEnd k (MvPowerSeries.X 0) - MvPowerSeries.X 0 ∉
      firstOrderMvIdeal k 1 := by
  intro hmem
  have hsq_mem : ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k) ^ 2) ∈ firstOrderMvIdeal k 1 := by
    rw [firstOrderMvIdeal_eq_map_sup_span_X_sq]
    exact Ideal.mem_sup_right
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := MvPowerSeries.X) 0)) 2)
  have hX_mem : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k) ∈ firstOrderMvIdeal k 1 := by
    rw [mvPowerSeriesSquaringEnd_X] at hmem
    rw [show (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k) =
      (MvPowerSeries.X 0) ^ 2 - ((MvPowerSeries.X 0) ^ 2 - MvPowerSeries.X 0) by ring]
    exact sub_mem hsq_mem hmem
  have hq : Ideal.Quotient.mk (firstOrderMvIdeal k 1) (MvPowerSeries.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hX_mem
  have hev := congrArg (fun z ↦ (firstOrderMvQuotAlgEquiv k k Function.surjective_id 1 z).snd 0) hq
  rw [firstOrderMvQuotAlgEquiv_mk, map_zero] at hev
  simp at hev

/-- **Sharpness of the cotangent-identity hypothesis**: `mvPowerSeriesSquaringEnd k` (`X 0 ↦ X 0^2`)
is *not* surjective for any field `k`. -/
theorem not_surjective_mvPowerSeriesSquaringEnd (k : Type u) [Field k] :
    ¬ Function.Surjective (mvPowerSeriesSquaringEnd k) := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (MvPowerSeries.X 0)
  have hmax_sq : IsLocalRing.maximalIdeal k[ε] ^ 2 = ⊥ := by
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_pow, pow_two,
      DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hε_mem : ∀ _ : Fin 1, (DualNumber.eps : k[ε]) ∈ IsLocalRing.maximalIdeal k[ε] := fun _ ↦ by
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps]
    exact Ideal.mem_span_singleton_self _
  have hzero_mem : ∀ _ : Fin 1, (0 : k[ε]) ∈ IsLocalRing.maximalIdeal k[ε] := fun _ ↦ zero_mem _
  let evEps : MvPowerSeries (Fin 1) k →ₐ[k] k[ε] :=
    mvPowerSeriesEvalOfNilpotent (Λ := k) hmax_sq (fun _ ↦ DualNumber.eps) hε_mem
  let evZero : MvPowerSeries (Fin 1) k →ₐ[k] k[ε] :=
    mvPowerSeriesEvalOfNilpotent (Λ := k) hmax_sq (fun _ ↦ 0) hzero_mem
  have hcomp_eq : evEps.comp (mvPowerSeriesSquaringEnd k) = evZero := by
    refine mvPowerSeriesEvalOfNilpotent_unique (Λ := k) hmax_sq (fun _ ↦ 0) hzero_mem
      (evEps.comp (mvPowerSeriesSquaringEnd k)) fun i ↦ ?_
    rw [Subsingleton.elim i 0]
    change evEps (mvPowerSeriesSquaringEnd k (MvPowerSeries.X 0)) = 0
    rw [mvPowerSeriesSquaringEnd_X, map_pow, mvPowerSeriesEvalOfNilpotent_X, pow_two,
      DualNumber.eps_mul_eps]
  have hevZero_eq : (TrivSqZeroExt.inlAlgHom k k k).comp (mvPowAug k k 1) = evZero :=
    mvPowerSeriesEvalOfNilpotent_unique (Λ := k) hmax_sq (fun _ ↦ 0) hzero_mem
      ((TrivSqZeroExt.inlAlgHom k k k).comp (mvPowAug k k 1)) fun i ↦ by
        change TrivSqZeroExt.inl (mvPowAug k k 1 (MvPowerSeries.X i)) = 0
        simp
  have h1 : (evEps (MvPowerSeries.X 0)).snd = 1 := by
    rw [mvPowerSeriesEvalOfNilpotent_X]
    exact TrivSqZeroExt.snd_inr k 1
  have h0 : (evEps (MvPowerSeries.X 0)).snd = 0 := by
    rw [← hf]
    change ((evEps.comp (mvPowerSeriesSquaringEnd k)) f).snd = 0
    rw [hcomp_eq, ← hevZero_eq]
    exact TrivSqZeroExt.snd_inl k _
  exact one_ne_zero (h1.symm.trans h0)

end SchlessingerHull
