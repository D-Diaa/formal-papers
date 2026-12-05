module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Segre Closed Immersion and Fiber Products of Projective Schemes

This module establishes the Segre closed immersion for projective spaces over an arbitrary
commutative ring `R`, and deduces that the fiber product over `Spec R` of two projective
`R`-schemes is projective over `R` (`PaperLib.AlgebraicGeometry.isProjectiveOver_pullback`).

## Main declarations

* `PaperLib.AlgebraicGeometry.isProjectiveOver_pullback`: Segre closed immersion showing fiber
  products of projective `R`-schemes are projective over `R`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), §4.3.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.5.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

/-! ### 1. Segre Closed Immersion and Fiber Products of Projective Schemes -/

section Segre

/-- Every projective `R`-scheme embeds over `Spec R` as a closed subscheme of
`Proj (Sym_R (Fin m → R))` for some `m : ℕ`. -/
private lemma exists_isClosedImmersion_projFin {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (m : ℕ) (i : X ⟶ Proj (homogeneousSubmodule R (Fin m → R))),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  obtain ⟨M, _, _, _, f, hf, hfR⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R M
  let φ := SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let j : Proj (homogeneousSubmodule R M) ⟶ Proj (homogeneousSubmodule R (Fin m → R)) :=
    Proj.map φ hφ_irrel
  have hj_ci : IsClosedImmersion j := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have hj_over : j.IsOver (Spec (.of R)) := ⟨by
    rw [over_eq_projToSpec, over_eq_projToSpec, projToSpec_def, projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  exact ⟨m, f ≫ j, inferInstance, inferInstance⟩

/-- The fiber product of two closed immersions over a common base `S` is a closed immersion. -/
private lemma isClosedImmersion_pullback_map {S X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S} {g₁ : Y₁ ⟶ S} {g₂ : Y₂ ⟶ S}
    (i₁ : X₁ ⟶ Y₁) (i₂ : X₂ ⟶ Y₂) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : i₁ ≫ g₁ = f₁) (h₂ : i₂ ≫ g₂ = f₂) :
    IsClosedImmersion (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
      (by rw [h₁, Category.comp_id]) (by rw [h₂, Category.comp_id])) := by
  let a : pullback f₁ f₂ ⟶ pullback f₁ g₂ :=
    pullback.lift (pullback.fst f₁ f₂) (pullback.snd f₁ f₂ ≫ i₂)
      (by rw [Category.assoc, h₂, pullback.condition])
  let b : pullback f₁ g₂ ⟶ pullback g₁ g₂ :=
    pullback.lift (pullback.fst f₁ g₂ ≫ i₁) (pullback.snd f₁ g₂)
      (by rw [Category.assoc, h₁, pullback.condition])
  have hfac : pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
      (by rw [h₁, Category.comp_id]) (by rw [h₂, Category.comp_id]) = a ≫ b := by
    refine pullback.hom_ext ?_ ?_ <;> simp [a, b]
  have ha : IsClosedImmersion a := by
    have hpb : IsPullback a (pullback.snd f₁ f₂) (pullback.snd f₁ g₂) i₂ :=
      IsPullback.of_right
        (by simpa only [a, pullback.lift_fst, h₂] using IsPullback.of_hasPullback f₁ f₂)
        (by simp [a]) (IsPullback.of_hasPullback f₁ g₂)
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  have hb : IsClosedImmersion b := by
    have hpb : IsPullback b (pullback.fst f₁ g₂) (pullback.fst g₁ g₂) i₁ :=
      IsPullback.of_right
        (by
          simpa only [b, pullback.lift_snd, h₁] using
            (IsPullback.of_hasPullback f₁ g₂).flip)
        (by simp [b]) (IsPullback.of_hasPullback g₁ g₂).flip
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  rw [hfac]
  infer_instance

/-- Standard degree-1 coordinate `ι (Pi.single i 1)` in `Sym_R (κ → R)`. -/
private def symCoord {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) :
    SymmetricAlgebra R (κ → R) :=
  _root_.SymmetricAlgebra.ι R (κ → R) (Pi.single i 1)

private lemma symCoord_mem {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) :
    symCoord (R := R) i ∈ homogeneousSubmodule R (κ → R) 1 :=
  ι_mem_homogeneousSubmodule R _ _

private lemma iSup_basicOpen_symCoord_eq_top {R : Type u} [CommRing R] {κ : Type} [Finite κ]
    [DecidableEq κ] :
    ⨆ i : κ, Proj.basicOpen (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i) = ⊤ := by
  have := Fintype.ofFinite κ
  have h := iSup_basicOpen_ι_eq_top R (κ → R) (Pi.basisFun R κ) (Pi.basisFun R κ).span_eq
  have heq : ∀ i : κ, _root_.SymmetricAlgebra.ι R (κ → R) (Pi.basisFun R κ i) =
      symCoord (R := R) i := fun i ↦ by
    simp [symCoord, Pi.basisFun_apply]
  simpa only [heq] using h

/-- Ratio `x_a / x_i` in the homogeneous localization `Away (Sym_R (κ → R)) (x_i)`. -/
private def symRatio {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ] (i a : κ) :
    Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i) :=
  Away.mk (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i) 1 (symCoord (R := R) a)
    (by simpa using symCoord_mem (R := R) a)

private lemma symRatio_self {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) :
    symRatio (R := R) i i = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, symRatio, Away.val_mk,
    HomogeneousLocalization.val_one]
  have hsub : (⟨symCoord (R := R) i ^ 1, ⟨1, rfl⟩⟩ :
      Submonoid.powers (symCoord (R := R) i)) =
      ⟨symCoord (R := R) i, Submonoid.mem_powers _⟩ := Subtype.ext (pow_one _)
  rw [hsub]
  exact Localization.mk_self ⟨symCoord (R := R) i, Submonoid.mem_powers _⟩

/-- `Sym_R (κ → R)` is generated as an `R`-algebra by `symCoord k`. -/
private lemma adjoin_symCoord_eq_top {R : Type u} [CommRing R] {κ : Type} [Finite κ]
    [DecidableEq κ] :
    Algebra.adjoin R (Set.range (symCoord (R := R) (κ := κ))) = ⊤ := by
  have := Fintype.ofFinite κ
  rw [eq_top_iff, ← SymmetricAlgebra.adjoin_range_ι R (κ → R), Algebra.adjoin_le_iff]
  rintro _ ⟨v, rfl⟩
  have hv : v = ∑ k : κ, v k • Pi.single k (1 : R) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum]
  refine Subalgebra.sum_mem _ fun k _ ↦ ?_
  rw [map_smul]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _

/-- Helper: `DirectSum.decompose` preserves finite sums at each degree. -/
private lemma decompose_finset_sum {R : Type u} [CommRing R] {κ : Type}
    {α : Type*} (s : Finset α) (f : α → SymmetricAlgebra R (κ → R)) (m : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R (κ → R)) (∑ a ∈ s, f a) m :
      SymmetricAlgebra R (κ → R)) =
      ∑ a ∈ s, (DirectSum.decompose (homogeneousSubmodule R (κ → R)) (f a) m :
        SymmetricAlgebra R (κ → R)) := by
  classical
  let 𝒜 := homogeneousSubmodule R (κ → R)
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ← DirectSum.decomposeAddEquiv_apply, map_zero]
      rfl
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← DirectSum.decomposeAddEquiv_apply,
        map_add, DirectSum.add_apply, DirectSum.decomposeAddEquiv_apply,
        DirectSum.decomposeAddEquiv_apply, Submodule.coe_add, ih]

/-- Helper: `HomogeneousLocalization.val` preserves finite sums. -/
private lemma val_finset_sum {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ] (i : κ)
    {α : Type*} (s : Finset α)
    (f : α → Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i)) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HomogeneousLocalization.val_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]

/-- Every element of `Away (Sym_R (κ → R)) (x_i)` lies in the `R`-subalgebra generated by the
ratios `x_a / x_i`. -/
private lemma adjoin_symRatio_eq_top {R : Type u} [CommRing R] {κ : Type} [Finite κ]
    [DecidableEq κ] (i : κ) :
    Algebra.adjoin R (Set.range (symRatio (R := R) i)) = ⊤ := by
  let 𝒜 := homogeneousSubmodule R (κ → R)
  rw [eq_top_iff]
  intro w _
  obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (symCoord_mem (R := R) i) w
  have ha_mem : a ∈ Algebra.adjoin R (Set.range (symCoord (R := R) (κ := κ))) := by
    rw [adjoin_symCoord_eq_top]; exact Algebra.mem_top
  suffices h : ∀ b ∈ Algebra.adjoin R (Set.range (symCoord (R := R) (κ := κ))),
      ∀ n : ℕ, Away.mk 𝒜 (symCoord_mem (R := R) i) n
        (DirectSum.decompose 𝒜 b n : SymmetricAlgebra R (κ → R))
        (by simp) ∈
        Algebra.adjoin R (Set.range (symRatio (R := R) i)) by
    have hcomp := h a ha_mem d
    have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) d
        (DirectSum.decompose 𝒜 a d : SymmetricAlgebra R (κ → R))
        (by simp) =
        Away.mk 𝒜 (symCoord_mem (R := R) i) d a ha := by
      rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
        DirectSum.decompose_of_mem_same 𝒜 (by simpa using ha)]
    rwa [hmk] at hcomp
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro n
      by_cases hn : n = 1
      · subst hn
        have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) 1
            (DirectSum.decompose 𝒜 (symCoord (R := R) k) 1 : SymmetricAlgebra R (κ → R))
            (by simp) =
            symRatio (R := R) i k := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, symRatio, Away.val_mk,
            DirectSum.decompose_of_mem_same 𝒜 (symCoord_mem (R := R) k)]
        rw [hmk]
        exact Algebra.subset_adjoin (Set.mem_range_self k)
      · have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) n
            (DirectSum.decompose 𝒜 (symCoord (R := R) k) n : SymmetricAlgebra R (κ → R))
            (by simp) = 0 := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero,
            DirectSum.decompose_of_mem_ne 𝒜 (symCoord_mem (R := R) k) (Ne.symm hn),
            Localization.mk_zero]
        rw [hmk]
        exact zero_mem _
  | algebraMap r =>
      intro n
      by_cases hn : n = 0
      · subst hn
        have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) 0
            (DirectSum.decompose 𝒜 (algebraMap R (SymmetricAlgebra R (κ → R)) r) 0 :
              SymmetricAlgebra R (κ → R))
            (by simp) =
            algebraMap R (Away 𝒜 (symCoord (R := R) i)) r := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk,
            DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)]
          have hsub : (⟨symCoord (R := R) i ^ 0, ⟨0, rfl⟩⟩ :
              Submonoid.powers (symCoord (R := R) i)) = 1 := Subtype.ext (pow_zero _)
          rw [hsub, ← HomogeneousLocalization.algebraMap_apply,
            ← IsScalarTower.algebraMap_apply R (Away 𝒜 (symCoord (R := R) i))
              (Localization.Away (symCoord (R := R) i)),
            IsScalarTower.algebraMap_apply R (SymmetricAlgebra R (κ → R))
              (Localization.Away (symCoord (R := R) i))]
          rfl
        rw [hmk]
        exact Subalgebra.algebraMap_mem _ r
      · have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) n
            (DirectSum.decompose 𝒜 (algebraMap R (SymmetricAlgebra R (κ → R)) r) n :
              SymmetricAlgebra R (κ → R))
            (by simp) = 0 := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero,
            DirectSum.decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) (Ne.symm hn),
            Localization.mk_zero]
        rw [hmk]
        exact zero_mem _
  | add x y _ _ hx hy =>
      intro n
      have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) n
          (DirectSum.decompose 𝒜 (x + y) n : SymmetricAlgebra R (κ → R))
          (by rw [smul_eq_mul, mul_one]; exact (DirectSum.decompose 𝒜 (x + y) n).2) =
          Away.mk 𝒜 (symCoord_mem (R := R) i) n
            (DirectSum.decompose 𝒜 x n : SymmetricAlgebra R (κ → R))
            (by simp) +
          Away.mk 𝒜 (symCoord_mem (R := R) i) n
            (DirectSum.decompose 𝒜 y n : SymmetricAlgebra R (κ → R))
            (by simp) := by
        rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_add,
          Away.val_mk, Away.val_mk]
        have hadd : (DirectSum.decompose 𝒜 (x + y) n : SymmetricAlgebra R (κ → R)) =
            (DirectSum.decompose 𝒜 x n : SymmetricAlgebra R (κ → R)) +
            (DirectSum.decompose 𝒜 y n : SymmetricAlgebra R (κ → R)) := by
          rw [← DirectSum.decomposeAddEquiv_apply, map_add, DirectSum.add_apply,
            DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply, Submodule.coe_add]
        rw [hadd, Localization.add_mk_self]
      rw [hmk]
      exact add_mem (hx n) (hy n)
  | mul x y _ _ hx hy =>
      classical
      intro n
      have hxy : x * y = ∑ p ∈ (DirectSum.decompose 𝒜 x).support,
          ∑ q ∈ (DirectSum.decompose 𝒜 y).support,
            (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
            (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose 𝒜 x,
            ← DirectSum.sum_support_decompose 𝒜 y]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
      have hdec : (DirectSum.decompose 𝒜 (x * y) n : SymmetricAlgebra R (κ → R)) =
          ∑ p ∈ (DirectSum.decompose 𝒜 x).support,
            ∑ q ∈ (DirectSum.decompose 𝒜 y).support,
              if p + q = n then
                (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
                (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R))
              else 0 := by
        rw [hxy, decompose_finset_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [decompose_finset_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hmem : (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
            (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R)) ∈ 𝒜 (p + q) :=
          SetLike.mul_mem_graded (DirectSum.decompose 𝒜 x p).2 (DirectSum.decompose 𝒜 y q).2
        by_cases h : p + q = n
        · simp only [h, ↓reduceIte]
          exact DirectSum.decompose_of_mem_same 𝒜 (h ▸ hmem)
        · simp only [h, ↓reduceIte]
          exact DirectSum.decompose_of_mem_ne 𝒜 hmem h
      have hmk : Away.mk 𝒜 (symCoord_mem (R := R) i) n
          (DirectSum.decompose 𝒜 (x * y) n : SymmetricAlgebra R (κ → R))
          (by simp) =
          ∑ p ∈ (DirectSum.decompose 𝒜 x).support,
            ∑ q ∈ (DirectSum.decompose 𝒜 y).support,
              if p + q = n then
                Away.mk 𝒜 (symCoord_mem (R := R) i) p
                  (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R))
                  (by simp) *
                Away.mk 𝒜 (symCoord_mem (R := R) i) q
                  (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R))
                  (by simp)
              else 0 := by
        rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, hdec, val_finset_sum]
        have hloc_sum : ∀ (s : Finset ℕ) (f : ℕ → SymmetricAlgebra R (κ → R))
            (denom : Submonoid.powers (symCoord (R := R) i)),
            Localization.mk (∑ a ∈ s, f a) denom =
              ∑ a ∈ s, Localization.mk (f a) denom := by
          intro s f denom
          induction s using Finset.induction_on with
          | empty => simp [Localization.mk_zero]
          | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ← Localization.add_mk_self, ih]
        refine (hloc_sum _ _ _).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
        rw [val_finset_sum]
        refine (hloc_sum _ _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
        by_cases h : p + q = n
        · simp only [h, ↓reduceIte, HomogeneousLocalization.val_mul]
          rw [Away.val_mk, Away.val_mk, Localization.mk_mul]
          congr 1
          apply Subtype.ext
          simp only [Submonoid.coe_mul, ← pow_add, h]
        · simp only [h, ↓reduceIte, HomogeneousLocalization.val_zero,
            Localization.mk_zero]
      rw [hmk]
      refine Subalgebra.sum_mem _ fun p _ ↦ Subalgebra.sum_mem _ fun q _ ↦ ?_
      split_ifs
      · exact mul_mem (hx p) (hy q)
      · exact zero_mem _

/-- Ring-level comparison of `symRatio` along the overlap of two standard charts `D_+(x_i)` and
`D_+(x_{i'})` of `Proj (Sym_R (κ → R))`. -/
private lemma awayMap_symRatio_mul {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ]
    (i i' a : κ) :
    awayMap (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i) (mul_comm _ _)
        (symRatio (R := R) i' a) =
      awayMap (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i) (mul_comm _ _)
        (symRatio (R := R) i' i) *
      awayMap (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i') rfl
        (symRatio (R := R) i a) := by
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [symRatio, HomogeneousLocalization.val_mul, HomogeneousLocalization.awayMap_mk,
    Away.val_mk, Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [Submonoid.coe_mul]
  ring

private lemma awayMap_symRatio_inv {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ]
    (i i' : κ) :
    awayMap (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i) (mul_comm _ _)
        (symRatio (R := R) i' i) *
      awayMap (homogeneousSubmodule R (κ → R)) (symCoord_mem (R := R) i') rfl
        (symRatio (R := R) i i') = 1 := by
  have h := awayMap_symRatio_mul (R := R) i i' i'
  rw [symRatio_self, map_one] at h
  exact h.symm

/-- On any scheme `W` mapping into both `D_+(x_i)` and `D_+(x_{i'})` compatibly over `Proj`, the
pulled-back ratios satisfy `r₂(x_a/x_{i'}) = r₂(x_i/x_{i'}) * r₁(x_a/x_i)`. -/
private lemma pullback_symRatio_cocycle {R : Type u} [CommRing R] {κ : Type} [DecidableEq κ]
    (i i' : κ) {W : Scheme.{u}}
    (u : W ⟶ Spec (.of (Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i))))
    (v : W ⟶ Spec (.of (Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i'))))
    (huv : u ≫ Proj.awayι _ (symCoord (R := R) i) (symCoord_mem i) one_pos =
      v ≫ Proj.awayι _ (symCoord (R := R) i') (symCoord_mem i') one_pos) :
    let r₁ : Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i) →+* Γ(W, ⊤) :=
      ((Scheme.ΓSpecIso _).inv ≫ u.appTop).hom
    let r₂ : Away (homogeneousSubmodule R (κ → R)) (symCoord (R := R) i') →+* Γ(W, ⊤) :=
      ((Scheme.ΓSpecIso _).inv ≫ v.appTop).hom
    (∀ a, r₂ (symRatio i' a) = r₂ (symRatio i' i) * r₁ (symRatio i a)) ∧
      r₂ (symRatio i' i) * r₁ (symRatio i i') = 1 := by
  let 𝒜 := homogeneousSubmodule R (κ → R)
  let ιi := Proj.awayι 𝒜 (symCoord (R := R) i) (symCoord_mem i) one_pos
  let ιi' := Proj.awayι 𝒜 (symCoord (R := R) i') (symCoord_mem i') one_pos
  let xmul := symCoord (R := R) i * symCoord (R := R) i'
  have hxmul : xmul ∈ 𝒜 (1 + 1) := SetLike.mul_mem_graded (symCoord_mem i) (symCoord_mem i')
  let ιmul := Proj.awayι 𝒜 xmul hxmul (by omega)
  have hrange : Set.range (u ≫ ιi) ⊆ Set.range ιmul := by
    rintro _ ⟨w, rfl⟩
    have hw1 : (u ≫ ιi) w ∈ Proj.basicOpen 𝒜 (symCoord (R := R) i) := by
      rw [← Proj.opensRange_awayι 𝒜 _ (symCoord_mem i) one_pos]
      exact ⟨u w, rfl⟩
    have hw2 : (u ≫ ιi) w ∈ Proj.basicOpen 𝒜 (symCoord (R := R) i') := by
      rw [huv, ← Proj.opensRange_awayι 𝒜 _ (symCoord_mem i') one_pos]
      exact ⟨v w, rfl⟩
    have hmul : (u ≫ ιi) w ∈ Proj.basicOpen 𝒜 xmul := by
      rw [Proj.basicOpen_mul]
      exact ⟨hw1, hw2⟩
    rwa [← Proj.opensRange_awayι 𝒜 xmul hxmul (by omega)] at hmul
  let w : W ⟶ Spec (.of (Away 𝒜 xmul)) := IsOpenImmersion.lift ιmul (u ≫ ιi) hrange
  have hw_fac : w ≫ ιmul = u ≫ ιi := IsOpenImmersion.lift_fac _ _ _
  have hu_eq : u = w ≫ Spec.map (CommRingCat.ofHom
      (awayMap 𝒜 (symCoord_mem (R := R) i') rfl)) := by
    rw [← cancel_mono ιi, Category.assoc, Proj.SpecMap_awayMap_awayι]
    exact hw_fac.symm
  have hv_eq : v = w ≫ Spec.map (CommRingCat.ofHom
      (awayMap 𝒜 (symCoord_mem (R := R) i) (mul_comm _ _))) := by
    rw [← cancel_mono ιi', Category.assoc, Proj.SpecMap_awayMap_awayι]
    exact (hw_fac.trans huv).symm
  let r₃ : Away 𝒜 xmul →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso _).inv ≫ w.appTop).hom
  have hr₁ : ((Scheme.ΓSpecIso _).inv ≫ u.appTop).hom =
      r₃.comp (awayMap 𝒜 (symCoord_mem (R := R) i') rfl) := by
    rw [hu_eq, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hr₂ : ((Scheme.ΓSpecIso _).inv ≫ v.appTop).hom =
      r₃.comp (awayMap 𝒜 (symCoord_mem (R := R) i) (mul_comm _ _)) := by
    rw [hv_eq, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  dsimp only
  rw [hr₁, hr₂]
  refine ⟨fun a ↦ ?_, ?_⟩
  · simp only [RingHom.comp_apply, ← map_mul]
    exact congrArg r₃ (awayMap_symRatio_mul (R := R) i i' a)
  · simp only [RingHom.comp_apply, ← map_mul]
    rw [awayMap_symRatio_inv (R := R) i i', map_one]

/-- Chart-level Segre map `Sym_R (Fin m × Fin n → R) →+* Away 𝒜 x_i ⊗_R Away ℬ y_j`,
sending `z_{a,b} ↦ (x_a / x_i) ⊗ₜ (y_b / y_j)`. -/
private def segreChartAlgHom {R : Type u} [CommRing R] (m n : ℕ) (i : Fin m) (j : Fin n) :
    SymmetricAlgebra R (Fin m × Fin n → R) →ₐ[R]
      Away (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) i) ⊗[R]
        Away (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) j) :=
  _root_.SymmetricAlgebra.lift
    { toFun := fun v ↦ ∑ p : Fin m × Fin n,
        v p • (symRatio (R := R) i p.1 ⊗ₜ[R] symRatio (R := R) j p.2)
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [mul_smul, Finset.smul_sum] }

private lemma segreChartAlgHom_symCoord {R : Type u} [CommRing R] (m n : ℕ) (i : Fin m)
    (j : Fin n) (a : Fin m) (b : Fin n) :
    segreChartAlgHom (R := R) m n i j (symCoord (R := R) (a, b)) =
      symRatio (R := R) i a ⊗ₜ[R] symRatio (R := R) j b := by
  change _root_.SymmetricAlgebra.lift _ (_root_.SymmetricAlgebra.ι R _ (Pi.single (a, b) 1)) = _
  rw [_root_.SymmetricAlgebra.lift_ι_apply]
  simp [Pi.single_apply]

private lemma segreChartAlgHom_self {R : Type u} [CommRing R] (m n : ℕ) (i : Fin m) (j : Fin n) :
    segreChartAlgHom (R := R) m n i j (symCoord (R := R) (i, j)) = 1 := by
  rw [segreChartAlgHom_symCoord, symRatio_self, symRatio_self, Algebra.TensorProduct.one_def]

private lemma segreChartAwayLift_surjective {R : Type u} [CommRing R] (m n : ℕ) (i : Fin m)
    (j : Fin n) :
    Function.Surjective
      (Away.lift (homogeneousSubmodule R (Fin m × Fin n → R))
        (segreChartAlgHom (R := R) m n i j).toRingHom
        (by
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, segreChartAlgHom_self]
          exact isUnit_one)) := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  let A_i := Away (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) i)
  let B_j := Away (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) j)
  let φ : SymmetricAlgebra R (Fin m × Fin n → R) →+* A_i ⊗[R] B_j :=
    (segreChartAlgHom (R := R) m n i j).toRingHom
  have h1 : IsUnit (φ (symCoord (R := R) (i, j))) := by
    change IsUnit (segreChartAlgHom (R := R) m n i j (symCoord (R := R) (i, j)))
    rw [segreChartAlgHom_self]; exact isUnit_one
  have h1_unit : h1.unit = 1 := Units.ext (by
    rw [IsUnit.unit_spec]; exact segreChartAlgHom_self m n i j)
  let liftAlg : Away 𝒞 (symCoord (R := R) (i, j)) →ₐ[R] A_i ⊗[R] B_j :=
    { Away.lift 𝒞 φ h1 with
      commutes' := fun r ↦ by
        change Away.lift 𝒞 φ h1
          (algebraMap (𝒞 0) (Away 𝒞 _)
            ⟨algebraMap R _ r, SetLike.algebraMap_mem_graded 𝒞 r⟩) = _
        rw [Away.lift_algebraMap]
        exact (segreChartAlgHom (R := R) m n i j).commutes r }
  change Function.Surjective liftAlg
  rw [← AlgHom.range_eq_top, eq_top_iff]
  have hleft : ∀ a : Fin m,
      symRatio (R := R) i a ⊗ₜ[R] (1 : B_j) ∈ liftAlg.range := fun a ↦ by
    refine ⟨symRatio (R := R) (i, j) (a, j), ?_⟩
    change Away.lift 𝒞 φ h1 (Away.mk 𝒞 (symCoord_mem (i, j)) 1 (symCoord (a, j)) _) = _
    rw [Away.lift_mk, h1_unit, one_pow, inv_one, Units.val_one, mul_one]
    change segreChartAlgHom (R := R) m n i j (symCoord (R := R) (a, j)) = _
    rw [segreChartAlgHom_symCoord, symRatio_self]
  have hright : ∀ b : Fin n,
      (1 : A_i) ⊗ₜ[R] symRatio (R := R) j b ∈ liftAlg.range := fun b ↦ by
    refine ⟨symRatio (R := R) (i, j) (i, b), ?_⟩
    change Away.lift 𝒞 φ h1 (Away.mk 𝒞 (symCoord_mem (i, j)) 1 (symCoord (i, b)) _) = _
    rw [Away.lift_mk, h1_unit, one_pow, inv_one, Units.val_one, mul_one]
    change segreChartAlgHom (R := R) m n i j (symCoord (R := R) (i, b)) = _
    rw [segreChartAlgHom_symCoord, symRatio_self]
  have hall : ∀ t : A_i ⊗[R] B_j, t ∈ liftAlg.range := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem hx hy
    | tmul u v =>
        have hu : u ⊗ₜ[R] (1 : B_j) ∈ liftAlg.range := by
          have hum : u ∈ Algebra.adjoin R (Set.range (symRatio (R := R) i)) := by
            rw [adjoin_symRatio_eq_top]; exact Algebra.mem_top
          induction hum using Algebra.adjoin_induction with
          | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hleft a
          | algebraMap r =>
              have hr : (algebraMap R A_i r) ⊗ₜ[R] (1 : B_j) =
                  algebraMap R (A_i ⊗[R] B_j) r := (Algebra.TensorProduct.algebraMap_apply r).symm
              rw [hr]
              exact Subalgebra.algebraMap_mem _ r
          | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
          | mul x y _ _ hx hy =>
              have : (x * y) ⊗ₜ[R] (1 : B_j) =
                  (x ⊗ₜ[R] (1 : B_j)) * (y ⊗ₜ[R] (1 : B_j)) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              rw [this]; exact mul_mem hx hy
        have hv : (1 : A_i) ⊗ₜ[R] v ∈ liftAlg.range := by
          have hvm : v ∈ Algebra.adjoin R (Set.range (symRatio (R := R) j)) := by
            rw [adjoin_symRatio_eq_top]; exact Algebra.mem_top
          induction hvm using Algebra.adjoin_induction with
          | mem y hy => obtain ⟨b, rfl⟩ := hy; exact hright b
          | algebraMap r =>
              have hr : (1 : A_i) ⊗ₜ[R] (algebraMap R B_j r) =
                  algebraMap R (A_i ⊗[R] B_j) r := by
                rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
                  Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              rw [hr]
              exact Subalgebra.algebraMap_mem _ r
          | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
          | mul x y _ _ hx hy =>
              have : (1 : A_i) ⊗ₜ[R] (x * y) =
                  ((1 : A_i) ⊗ₜ[R] x) * ((1 : A_i) ⊗ₜ[R] y) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              rw [this]; exact mul_mem hx hy
        have huv : u ⊗ₜ[R] v = (u ⊗ₜ[R] (1 : B_j)) * ((1 : A_i) ⊗ₜ[R] v) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [huv]
        exact mul_mem hu hv
  exact fun t _ ↦ hall t

/-- If two ring homomorphisms `f, g : Sym_R (κ → R) →+* S` agree on `R` and satisfy
`g (x_k) = c * f (x_k)` for all `k : κ`, then `g a = c^d * f a` on every degree-`d` homogeneous
element `a`. -/
private lemma rescaling_homogeneous_of_coords {R S : Type u} [CommRing R] [CommRing S]
    {κ : Type} [Finite κ] [DecidableEq κ] (f g : SymmetricAlgebra R (κ → R) →+* S) (c : S)
    (h0 : ∀ r : R, g (algebraMap R _ r) = f (algebraMap R _ r))
    (h1 : ∀ k : κ, g (symCoord (R := R) k) = c * f (symCoord (R := R) k)) :
    ∀ (d : ℕ) (a : SymmetricAlgebra R (κ → R)),
      a ∈ homogeneousSubmodule R (κ → R) d → g a = c ^ d * f a := by
  let 𝒜 := homogeneousSubmodule R (κ → R)
  suffices h : ∀ b ∈ Algebra.adjoin R (Set.range (symCoord (R := R) (κ := κ))),
      ∀ d : ℕ, g (DirectSum.decompose 𝒜 b d : SymmetricAlgebra R (κ → R)) =
        c ^ d * f (DirectSum.decompose 𝒜 b d : SymmetricAlgebra R (κ → R)) by
    intro d a ha
    have ha_mem : a ∈ Algebra.adjoin R (Set.range (symCoord (R := R) (κ := κ))) := by
      rw [adjoin_symCoord_eq_top]; exact Algebra.mem_top
    simpa only [DirectSum.decompose_of_mem_same 𝒜 ha] using h a ha_mem d
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro d
      by_cases hd : d = 1
      · subst hd
        rw [DirectSum.decompose_of_mem_same 𝒜 (symCoord_mem (R := R) k), pow_one, h1 k]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 (symCoord_mem (R := R) k) (Ne.symm hd),
          map_zero, map_zero, mul_zero]
  | algebraMap r =>
      intro d
      by_cases hd : d = 0
      · subst hd
        rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r),
          pow_zero, one_mul, h0 r]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) (Ne.symm hd),
          map_zero, map_zero, mul_zero]
  | add x y _ _ hx hy =>
      intro d
      have hadd : (DirectSum.decompose 𝒜 (x + y) d : SymmetricAlgebra R (κ → R)) =
          (DirectSum.decompose 𝒜 x d : SymmetricAlgebra R (κ → R)) +
          (DirectSum.decompose 𝒜 y d : SymmetricAlgebra R (κ → R)) := by
        rw [← DirectSum.decomposeAddEquiv_apply, map_add, DirectSum.add_apply,
          DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply, Submodule.coe_add]
      rw [hadd, map_add, map_add, hx d, hy d, mul_add]
  | mul x y _ _ hx hy =>
      classical
      intro d
      have hxy : x * y = ∑ p ∈ (DirectSum.decompose 𝒜 x).support,
          ∑ q ∈ (DirectSum.decompose 𝒜 y).support,
            (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
            (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose 𝒜 x,
            ← DirectSum.sum_support_decompose 𝒜 y]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
      have hdec : (DirectSum.decompose 𝒜 (x * y) d : SymmetricAlgebra R (κ → R)) =
          ∑ p ∈ (DirectSum.decompose 𝒜 x).support,
            ∑ q ∈ (DirectSum.decompose 𝒜 y).support,
              if p + q = d then
                (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
                (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R))
              else 0 := by
        rw [hxy, decompose_finset_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [decompose_finset_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hmem : (DirectSum.decompose 𝒜 x p : SymmetricAlgebra R (κ → R)) *
            (DirectSum.decompose 𝒜 y q : SymmetricAlgebra R (κ → R)) ∈ 𝒜 (p + q) :=
          SetLike.mul_mem_graded (DirectSum.decompose 𝒜 x p).2 (DirectSum.decompose 𝒜 y q).2
        by_cases h : p + q = d
        · simp only [h, ↓reduceIte]
          exact DirectSum.decompose_of_mem_same 𝒜 (h ▸ hmem)
        · simp only [h, ↓reduceIte]
          exact DirectSum.decompose_of_mem_ne 𝒜 hmem h
      rw [hdec, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases h : p + q = d
      · subst h
        simp only [↓reduceIte, map_mul, hx p, hy q, pow_add]
        ring
      · simp only [h, ↓reduceIte, map_zero, mul_zero]

section SegreMorphism

variable {R : Type u} [CommRing R] (m n : ℕ)

private abbrev segreP : Scheme.{u} := Proj (homogeneousSubmodule R (Fin m → R))

private abbrev segreQ : Scheme.{u} := Proj (homogeneousSubmodule R (Fin n → R))

private abbrev segreT : Scheme.{u} := Proj (homogeneousSubmodule R (Fin m × Fin n → R))

private abbrev segreZ : Scheme.{u} :=
  pullback (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R))

private abbrev segreA (i : Fin m) : Type u :=
  Away (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) i)

private abbrev segreB (j : Fin n) : Type u :=
  Away (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) j)

private def segreιA (i : Fin m) : Spec (.of (segreA (R := R) m i)) ⟶ segreP (R := R) m :=
  Proj.awayι (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) i) (symCoord_mem i) one_pos

private def segreιB (j : Fin n) : Spec (.of (segreB (R := R) n j)) ⟶ segreQ (R := R) n :=
  Proj.awayι (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) j) (symCoord_mem j) one_pos

private lemma segreιA_over (i : Fin m) :
    segreιA (R := R) m i ≫ (segreP (R := R) m ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (segreA (R := R) m i))) := by
  rw [segreιA, over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Proj.awayι_toSpecCoeff]

private lemma segreιB_over (j : Fin n) :
    segreιB (R := R) n j ≫ (segreQ (R := R) n ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (segreB (R := R) n j))) := by
  rw [segreιB, over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Proj.awayι_toSpecCoeff]

private abbrev segreChartObj (p : Fin m × Fin n) : Scheme.{u} :=
  Spec (.of (segreA (R := R) m p.1 ⊗[R] segreB (R := R) n p.2))

private def segreChartFst (p : Fin m × Fin n) :
    segreChartObj (R := R) m n p ⟶ Spec (.of (segreA (R := R) m p.1)) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := segreA (R := R) m p.1) (B := segreB (R := R) n p.2)).toRingHom)

private def segreChartSnd (p : Fin m × Fin n) :
    segreChartObj (R := R) m n p ⟶ Spec (.of (segreB (R := R) n p.2)) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R)
      (A := segreA (R := R) m p.1) (B := segreB (R := R) n p.2)).toRingHom)

private def segreChartHom (p : Fin m × Fin n) :
    segreChartObj (R := R) m n p ⟶ segreZ (R := R) m n :=
  pullback.lift
    (segreChartFst m n p ≫ segreιA m p.1)
    (segreChartSnd m n p ≫ segreιB n p.2) (by
    rw [Category.assoc, Category.assoc, segreιA_over, segreιB_over,
      segreChartFst, segreChartSnd, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext r; simp [Algebra.TensorProduct.algebraMap_apply])

private lemma segreChartHom_isOpenImmersion (p : Fin m × Fin n) :
    IsOpenImmersion (segreChartHom (R := R) m n p) := by
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R (segreA (R := R) m p.1)))
  let fB := Spec.map (CommRingCat.ofHom (algebraMap R (segreB (R := R) n p.2)))
  have heq : segreChartHom (R := R) m n p =
      (pullbackSpecIso R (segreA m p.1) (segreB n p.2)).inv ≫
        pullback.map fA fB (segreP (R := R) m ↘ Spec (.of R))
          (segreQ (R := R) n ↘ Spec (.of R))
          (segreιA m p.1) (segreιB n p.2) (𝟙 _)
          (by rw [segreιA_over, Category.comp_id])
          (by rw [segreιB_over, Category.comp_id]) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [segreChartHom, pullback.lift_fst, Category.assoc, fA, fB,
        pullbackSpecIso_inv_fst_assoc, segreChartFst]
      rfl
    · simp only [segreChartHom, pullback.lift_snd, Category.assoc, fA, fB,
        pullbackSpecIso_inv_snd_assoc, segreChartSnd]
      rfl
  rw [heq]
  have hpb_open : IsOpenImmersion
      (pullback.map fA fB (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R))
        (segreιA m p.1) (segreιB n p.2) (𝟙 _)
        (by rw [segreιA_over, Category.comp_id])
        (by rw [segreιB_over, Category.comp_id])) := by
    let a : pullback fA fB ⟶ pullback fA (segreQ (R := R) n ↘ Spec (.of R)) :=
      pullback.lift (pullback.fst fA fB) (pullback.snd fA fB ≫ segreιB n p.2)
        (by rw [Category.assoc, segreιB_over, pullback.condition])
    let b : pullback fA (segreQ (R := R) n ↘ Spec (.of R)) ⟶ segreZ (R := R) m n :=
      pullback.lift (pullback.fst fA (segreQ (R := R) n ↘ Spec (.of R)) ≫ segreιA m p.1)
        (pullback.snd fA (segreQ (R := R) n ↘ Spec (.of R)))
        (by rw [Category.assoc, segreιA_over, pullback.condition])
    have hfac : pullback.map fA fB (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R))
        (segreιA m p.1) (segreιB n p.2) (𝟙 _)
        (by rw [segreιA_over, Category.comp_id])
        (by rw [segreιB_over, Category.comp_id]) = a ≫ b := by
      refine pullback.hom_ext ?_ ?_ <;> simp [a, b]
    have ha : IsOpenImmersion a := by
      have hpb : IsPullback a (pullback.snd fA fB)
          (pullback.snd fA (segreQ (R := R) n ↘ Spec (.of R)))
          (segreιB n p.2) :=
        IsPullback.of_right
          (by
            simpa only [a, pullback.lift_fst, segreιB_over] using
              IsPullback.of_hasPullback fA fB)
          (by simp [a]) (IsPullback.of_hasPullback fA (segreQ (R := R) n ↘ Spec (.of R)))
      exact MorphismProperty.of_isPullback hpb.flip (by dsimp only [segreιB]; infer_instance)
    have hb : IsOpenImmersion b := by
      have hpb : IsPullback b (pullback.fst fA (segreQ (R := R) n ↘ Spec (.of R)))
          (pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)))
          (segreιA m p.1) :=
        IsPullback.of_right
          (by
            simpa only [b, pullback.lift_snd, segreιA_over] using
              (IsPullback.of_hasPullback fA (segreQ (R := R) n ↘ Spec (.of R))).flip)
          (by simp [b])
          (IsPullback.of_hasPullback (segreP (R := R) m ↘ Spec (.of R))
            (segreQ (R := R) n ↘ Spec (.of R))).flip
      exact MorphismProperty.of_isPullback hpb.flip (by dsimp only [segreιA]; infer_instance)
    rw [hfac]
    infer_instance
  infer_instance

attribute [local instance] segreChartHom_isOpenImmersion

private lemma segreChartHom_opensRange (p : Fin m × Fin n) :
    (segreChartHom (R := R) m n p).opensRange =
      (pullback.fst (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R)) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) p.1)) ⊓
      (pullback.snd (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R)) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) p.2)) := by
  let 𝒜 := homogeneousSubmodule R (Fin m → R)
  let ℬ := homogeneousSubmodule R (Fin n → R)
  let π₁ :=
    pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R))
  let π₂ :=
    pullback.snd (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R))
  let Up : (segreZ (R := R) m n).Opens :=
    (π₁ ⁻¹ᵁ Proj.basicOpen 𝒜 (symCoord (R := R) p.1)) ⊓
    (π₂ ⁻¹ᵁ Proj.basicOpen ℬ (symCoord (R := R) p.2))
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · change π₁ (segreChartHom m n p w) ∈ Proj.basicOpen 𝒜 (symCoord (R := R) p.1)
      rw [← Scheme.Hom.comp_apply]
      change (segreChartHom m n p ≫ pullback.fst _ _) w ∈
        Proj.basicOpen 𝒜 (symCoord (R := R) p.1)
      rw [segreChartHom, pullback.lift_fst,
        ← Proj.opensRange_awayι 𝒜 _ (symCoord_mem p.1) one_pos]
      exact ⟨segreChartFst m n p w, rfl⟩
    · change π₂ (segreChartHom m n p w) ∈ Proj.basicOpen ℬ (symCoord (R := R) p.2)
      rw [← Scheme.Hom.comp_apply]
      change (segreChartHom m n p ≫ pullback.snd _ _) w ∈
        Proj.basicOpen ℬ (symCoord (R := R) p.2)
      rw [segreChartHom, pullback.lift_snd,
        ← Proj.opensRange_awayι ℬ _ (symCoord_mem p.2) one_pos]
      exact ⟨segreChartSnd m n p w, rfl⟩
  · have hιA_open : IsOpenImmersion (segreιA (R := R) m p.1) := by
      dsimp only [segreιA]; infer_instance
    have hιB_open : IsOpenImmersion (segreιB (R := R) n p.2) := by
      dsimp only [segreιB]; infer_instance
    have h1 : Set.range (Up.ι ≫ π₁) ⊆ Set.range (segreιA (R := R) m p.1) := by
      rintro _ ⟨w, rfl⟩
      have hw : Up.ι w ∈ (Up : Set (segreZ (R := R) m n)) := by
        rw [← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
      have hmem : π₁ (Up.ι w) ∈ Proj.basicOpen 𝒜 (symCoord (R := R) p.1) := hw.1
      rw [← Proj.opensRange_awayι 𝒜 _ (symCoord_mem p.1) one_pos] at hmem
      exact hmem
    have h2 : Set.range (Up.ι ≫ π₂) ⊆ Set.range (segreιB (R := R) n p.2) := by
      rintro _ ⟨w, rfl⟩
      have hw : Up.ι w ∈ (Up : Set (segreZ (R := R) m n)) := by
        rw [← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
      have hmem : π₂ (Up.ι w) ∈ Proj.basicOpen ℬ (symCoord (R := R) p.2) := hw.2
      rw [← Proj.opensRange_awayι ℬ _ (symCoord_mem p.2) one_pos] at hmem
      exact hmem
    let uA : Up.toScheme ⟶ Spec (.of (segreA (R := R) m p.1)) :=
      IsOpenImmersion.lift (segreιA m p.1) _ h1
    let uB : Up.toScheme ⟶ Spec (.of (segreB (R := R) n p.2)) :=
      IsOpenImmersion.lift (segreιB n p.2) _ h2
    have huA : uA ≫ segreιA m p.1 = Up.ι ≫ π₁ := IsOpenImmersion.lift_fac _ _ _
    have huB : uB ≫ segreιB n p.2 = Up.ι ≫ π₂ := IsOpenImmersion.lift_fac _ _ _
    have huAB : uA ≫ Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1))) =
        uB ≫ Spec.map (CommRingCat.ofHom (algebraMap R (segreB n p.2))) := by
      rw [← segreιA_over, ← segreιB_over, ← Category.assoc, ← Category.assoc, huA, huB,
        Category.assoc, Category.assoc]
      exact congrArg (Up.ι ≫ ·) pullback.condition
    let s : Up.toScheme ⟶ segreChartObj (R := R) m n p :=
      pullback.lift uA uB huAB ≫ (pullbackSpecIso R (segreA m p.1) (segreB n p.2)).hom
    have hfst : (pullbackSpecIso R (segreA m p.1) (segreB n p.2)).hom ≫ segreChartFst m n p =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1))))
          (Spec.map (CommRingCat.ofHom (algebraMap R (segreB n p.2)))) :=
      pullbackSpecIso_hom_fst R (segreA m p.1) (segreB n p.2)
    have hsnd : (pullbackSpecIso R (segreA m p.1) (segreB n p.2)).hom ≫ segreChartSnd m n p =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1))))
          (Spec.map (CommRingCat.ofHom (algebraMap R (segreB n p.2)))) :=
      pullbackSpecIso_hom_snd R (segreA m p.1) (segreB n p.2)
    have hs : s ≫ segreChartHom m n p = Up.ι := by
      refine pullback.hom_ext ?_ ?_
      · dsimp only [s, segreChartHom]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
          Category.assoc _ _ (segreChartFst m n p), hfst, pullback.lift_fst, huA]
      · dsimp only [s, segreChartHom]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
          Category.assoc _ _ (segreChartSnd m n p), hsnd, pullback.lift_snd, huB]
    intro x hx
    obtain ⟨w, rfl⟩ : x ∈ Set.range Up.ι := by rwa [Scheme.Opens.range_ι]
    exact ⟨s w, by rw [← Scheme.Hom.comp_apply, hs]⟩

private lemma segreCover_top :
    ⨆ p : Fin m × Fin n, (segreChartHom (R := R) m n p).opensRange = ⊤ := by
  let π₁ :=
    pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R))
  let π₂ :=
    pullback.snd (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R))
  rw [eq_top_iff]
  intro x _
  have hxA : π₁ x ∈ ⨆ i : Fin m,
      Proj.basicOpen (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) i) := by
    rw [iSup_basicOpen_symCoord_eq_top]; trivial
  have hxB : π₂ x ∈ ⨆ j : Fin n,
      Proj.basicOpen (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) j) := by
    rw [iSup_basicOpen_symCoord_eq_top]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxA
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxB
  exact Opens.mem_iSup.mpr ⟨(i, j), by rw [segreChartHom_opensRange]; exact ⟨hi, hj⟩⟩

private abbrev segreOpenCover : (segreZ (R := R) m n).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (Fin m × Fin n) (segreChartObj (R := R) m n)
    (segreChartHom (R := R) m n)
    (fun x ↦ by
      obtain ⟨p, y, hy⟩ :=
        Opens.mem_iSup.mp ((segreCover_top (R := R) m n).symm ▸ Opens.mem_top x)
      exact ⟨p, y, hy⟩)
    (segreChartHom_isOpenImmersion m n)

private def segreφ (p : Fin m × Fin n) :
    SymmetricAlgebra R (Fin m × Fin n → R) →+* Γ(segreChartObj (R := R) m n p, ⊤) :=
  ((Scheme.ΓSpecIso _).inv.hom).comp (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom

private lemma segreφ_self (p : Fin m × Fin n) :
    segreφ (R := R) m n p (symCoord (R := R) p) = 1 := by
  dsimp only [segreφ, RingHom.comp_apply]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, segreChartAlgHom_self, map_one]

private lemma segreφ_top (p : Fin m × Fin n) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R (Fin m × Fin n → R))).toIdeal.map
      (segreφ (R := R) m n p) = ⊤ := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  rw [Ideal.eq_top_iff_one, ← segreφ_self (R := R) m n p]
  refine Ideal.mem_map_of_mem _ ((HomogeneousIdeal.mem_irrelevant_iff 𝒞 _).mpr ?_)
  rw [GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne 𝒞 (symCoord_mem (R := R) p) one_ne_zero]

private def segreLocal (p : Fin m × Fin n) :
    segreChartObj (R := R) m n p ⟶ segreT (R := R) m n :=
  Proj.fromOfGlobalSections (homogeneousSubmodule R (Fin m × Fin n → R))
    (segreφ (R := R) m n p) (segreφ_top (R := R) m n p)

private lemma segreLocal_eq (p : Fin m × Fin n) :
    segreLocal (R := R) m n p =
      Spec.map (CommRingCat.ofHom
        (Away.lift (homogeneousSubmodule R (Fin m × Fin n → R))
          (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom
          (by
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, segreChartAlgHom_self]
            exact isUnit_one))) ≫
        Proj.awayι (homogeneousSubmodule R (Fin m × Fin n → R))
          (symCoord (R := R) p) (symCoord_mem p) one_pos := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  have htop : (HomogeneousIdeal.irrelevant 𝒞).toIdeal.map
      (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← segreChartAlgHom_self (R := R) m n p.1 p.2]
    refine Ideal.mem_map_of_mem _ ((HomogeneousIdeal.mem_irrelevant_iff 𝒞 _).mpr ?_)
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne 𝒞 (symCoord_mem (R := R) p) one_ne_zero]
  exact Proj.fromOfGlobalSections_Spec_eq_awayLift (𝒜 := 𝒞)
    (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom htop one_pos (symCoord_mem p)
    (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, segreChartAlgHom_self]; exact isUnit_one)

private lemma segreChartTensor_app {W : Scheme.{u}} (p : Fin m × Fin n)
    (u : W ⟶ segreChartObj (R := R) m n p) (x : segreA m p.1) (y : segreB n p.2) :
    (u.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) (x ⊗ₜ[R] y) =
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartFst m n p).appTop).hom x *
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartSnd m n p).appTop).hom y := by
  have hx : (u.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) (x ⊗ₜ[R] (1 : segreB n p.2)) =
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartFst m n p).appTop).hom x := by
    change ((Scheme.ΓSpecIso _).inv ≫ u.appTop)
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) x) =
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartFst m n p).appTop) x
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, segreChartFst,
      ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hy : (u.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) ((1 : segreA m p.1) ⊗ₜ[R] y) =
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartSnd m n p).appTop).hom y := by
    change ((Scheme.ΓSpecIso _).inv ≫ u.appTop)
        (Algebra.TensorProduct.includeRight (R := R) y) =
      ((Scheme.ΓSpecIso _).inv ≫ (u ≫ segreChartSnd m n p).appTop) y
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, segreChartSnd,
      ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hxy : x ⊗ₜ[R] y =
      (x ⊗ₜ[R] (1 : segreB n p.2)) * ((1 : segreA m p.1) ⊗ₜ[R] y) := by simp
  rw [hxy, map_mul, hx, hy]

private lemma segreChartFst_over (p : Fin m × Fin n) :
    segreChartFst (R := R) m n p ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1 ⊗[R] segreB n p.2))) := by
  rw [segreChartFst, ← Spec.map_comp]
  rfl

private lemma segreLocal_glue_h0 {W : Scheme.{u}} (p q : Fin m × Fin n)
    (p₁ : W ⟶ segreChartObj (R := R) m n p) (p₂ : W ⟶ segreChartObj (R := R) m n q)
    (huvA : (p₁ ≫ segreChartFst m n p) ≫ segreιA m p.1 =
      (p₂ ≫ segreChartFst m n q) ≫ segreιA m q.1) (r : R) :
    (p₂.appTop.hom.comp (segreφ m n q)) (algebraMap R _ r) =
    (p₁.appTop.hom.comp (segreφ m n p)) (algebraMap R _ r) := by
  simp only [RingHom.comp_apply, segreφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes]
  change (p₂.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) (algebraMap R _ r) =
    (p₁.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) (algebraMap R _ r)
  rw [Algebra.TensorProduct.algebraMap_apply, segreChartTensor_app, map_one, mul_one,
    Algebra.TensorProduct.algebraMap_apply, segreChartTensor_app, map_one, mul_one]
  have hbase : (p₁ ≫ segreChartFst m n p) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1))) =
      (p₂ ≫ segreChartFst m n q) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (segreA m q.1))) := by
    rw [← segreιA_over, ← segreιA_over, ← Category.assoc, ← Category.assoc, huvA]
  have happ := congrArg (fun φ ↦ ((Scheme.ΓSpecIso _).inv ≫ φ.appTop) r) hbase
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality] at happ
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] using happ.symm

private lemma segreLocal_glue (p q : Fin m × Fin n) :
    pullback.fst ((segreOpenCover (R := R) m n).f p) ((segreOpenCover (R := R) m n).f q) ≫
        segreLocal (R := R) m n p =
      pullback.snd ((segreOpenCover (R := R) m n).f p) ((segreOpenCover (R := R) m n).f q) ≫
        segreLocal (R := R) m n q := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  let 𝒰 := segreOpenCover (R := R) m n
  let W := pullback (𝒰.f p) (𝒰.f q)
  let p₁ : W ⟶ segreChartObj (R := R) m n p := pullback.fst (𝒰.f p) (𝒰.f q)
  let p₂ : W ⟶ segreChartObj (R := R) m n q := pullback.snd (𝒰.f p) (𝒰.f q)
  change p₁ ≫ Proj.fromOfGlobalSections 𝒞 (segreφ m n p) (segreφ_top m n p) =
    p₂ ≫ Proj.fromOfGlobalSections 𝒞 (segreφ m n q) (segreφ_top m n q)
  rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
  have hcond : p₁ ≫ segreChartHom m n p = p₂ ≫ segreChartHom m n q := pullback.condition
  have huvA : (p₁ ≫ segreChartFst m n p) ≫ segreιA m p.1 =
      (p₂ ≫ segreChartFst m n q) ≫ segreιA m q.1 := by
    have := congrArg (· ≫ pullback.fst (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R))) hcond
    simpa only [segreChartHom, Category.assoc, pullback.lift_fst] using this
  have huvB : (p₁ ≫ segreChartSnd m n p) ≫ segreιB n p.2 =
      (p₂ ≫ segreChartSnd m n q) ≫ segreιB n q.2 := by
    have := congrArg (· ≫ pullback.snd (segreP (R := R) m ↘ Spec (.of R))
        (segreQ (R := R) n ↘ Spec (.of R))) hcond
    simpa only [segreChartHom, Category.assoc, pullback.lift_snd] using this
  obtain ⟨hA_mul, hA_inv⟩ := pullback_symRatio_cocycle (R := R) p.1 q.1
    (p₁ ≫ segreChartFst m n p) (p₂ ≫ segreChartFst m n q) huvA
  obtain ⟨hB_mul, hB_inv⟩ := pullback_symRatio_cocycle (R := R) p.2 q.2
    (p₁ ≫ segreChartSnd m n p) (p₂ ≫ segreChartSnd m n q) huvB
  let rA₁ : segreA m p.1 →+* Γ(W, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ (p₁ ≫ segreChartFst m n p).appTop).hom
  let rA₂ : segreA m q.1 →+* Γ(W, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ (p₂ ≫ segreChartFst m n q).appTop).hom
  let rB₁ : segreB n p.2 →+* Γ(W, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ (p₁ ≫ segreChartSnd m n p).appTop).hom
  let rB₂ : segreB n q.2 →+* Γ(W, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ (p₂ ≫ segreChartSnd m n q).appTop).hom
  let cval : Γ(W, ⊤) := rA₂ (symRatio q.1 p.1) * rB₂ (symRatio q.2 p.2)
  let cinv : Γ(W, ⊤) := rA₁ (symRatio p.1 q.1) * rB₁ (symRatio p.2 q.2)
  have hc_mul : cval * cinv = 1 := by
    dsimp only [cval, cinv]
    calc (rA₂ (symRatio q.1 p.1) * rB₂ (symRatio q.2 p.2)) *
            (rA₁ (symRatio p.1 q.1) * rB₁ (symRatio p.2 q.2))
        = (rA₂ (symRatio q.1 p.1) * rA₁ (symRatio p.1 q.1)) *
            (rB₂ (symRatio q.2 p.2) * rB₁ (symRatio p.2 q.2)) := by ring
      _ = 1 * 1 := by rw [hA_inv, hB_inv]
      _ = 1 := one_mul 1
  let c : Γ(W, ⊤)ˣ := ⟨cval, cinv, hc_mul, mul_comm cval cinv ▸ hc_mul⟩
  have h0 := segreLocal_glue_h0 m n p q p₁ p₂ huvA
  have h1 : ∀ k : Fin m × Fin n,
      (p₂.appTop.hom.comp (segreφ m n q)) (symCoord (R := R) k) =
      (c : Γ(W, ⊤)) * (p₁.appTop.hom.comp (segreφ m n p)) (symCoord (R := R) k) := by
    rintro ⟨a, b⟩
    simp only [RingHom.comp_apply, segreφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      segreChartAlgHom_symCoord]
    change (p₂.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) _ =
      (c : Γ(W, ⊤)) * (p₁.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom) _
    rw [segreChartTensor_app, segreChartTensor_app]
    change rA₂ (symRatio q.1 a) * rB₂ (symRatio q.2 b) =
      (c : Γ(W, ⊤)) * (rA₁ (symRatio p.1 a) * rB₁ (symRatio p.2 b))
    rw [hA_mul a, hB_mul b]
    dsimp only [c, cval]
    ring
  have hresc := rescaling_homogeneous_of_coords (p₁.appTop.hom.comp (segreφ m n p))
    (p₂.appTop.hom.comp (segreφ m n q)) (c : Γ(W, ⊤)) h0 h1
  exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling (𝒜 := 𝒞)
    (p₁.appTop.hom.comp (segreφ m n p)) (p₂.appTop.hom.comp (segreφ m n q)) c
    (fun d a ha ↦ by simpa only [Units.val_pow_eq_pow_val] using hresc d a ha)
    (by rw [← Ideal.map_map, segreφ_top m n p, Ideal.map_top])).symm

private def segreMap : segreZ (R := R) m n ⟶ segreT (R := R) m n :=
  (segreOpenCover (R := R) m n).glueMorphisms (segreLocal (R := R) m n)
    (segreLocal_glue (R := R) m n)

private lemma segreMap_chart (p : Fin m × Fin n) :
    segreChartHom (R := R) m n p ≫ segreMap (R := R) m n = segreLocal (R := R) m n p :=
  (segreOpenCover (R := R) m n).ι_glueMorphisms _ _ p

private lemma segreChartFst_preimage_basicOpen (q : Fin m × Fin n) (a : Fin m) :
    (segreChartFst (R := R) m n q ≫ segreιA m q.1) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) a) =
      (segreChartObj (R := R) m n q).basicOpen
        ((Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (symRatio (R := R) q.1 a))) := by
  let 𝒜 := homogeneousSubmodule R (Fin m → R)
  rw [Scheme.Hom.comp_preimage]
  have hA : segreιA m q.1 ⁻¹ᵁ Proj.basicOpen 𝒜 (symCoord (R := R) a) =
      (Spec (.of (segreA m q.1))).basicOpen
        ((Scheme.ΓSpecIso _).inv (symRatio (R := R) q.1 a)) := by
    rw [segreιA, Proj.awayι_preimage_basicOpen 𝒜 (symCoord_mem q.1) one_pos (symCoord_mem a)
      one_pos, ← basicOpen_eq_of_affine (R := .of (segreA m q.1))]
    congr 2
    rw [HomogeneousLocalization.ext_iff_val, symRatio, Away.val_mk, Away.val_mk, pow_one]
  rw [hA, Scheme.preimage_basicOpen]
  congr 1
  change (segreChartFst m n q).appTop ((Scheme.ΓSpecIso _).inv (symRatio q.1 a)) =
    (Scheme.ΓSpecIso _).inv
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (symRatio q.1 a))
  rw [← ConcreteCategory.comp_apply, segreChartFst, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private lemma segreChartSnd_preimage_basicOpen (q : Fin m × Fin n) (b : Fin n) :
    (segreChartSnd (R := R) m n q ≫ segreιB n q.2) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) b) =
      (segreChartObj (R := R) m n q).basicOpen
        ((Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv
          (Algebra.TensorProduct.includeRight (R := R) (symRatio (R := R) q.2 b))) := by
  let ℬ := homogeneousSubmodule R (Fin n → R)
  rw [Scheme.Hom.comp_preimage]
  have hB : segreιB n q.2 ⁻¹ᵁ Proj.basicOpen ℬ (symCoord (R := R) b) =
      (Spec (.of (segreB n q.2))).basicOpen
        ((Scheme.ΓSpecIso _).inv (symRatio (R := R) q.2 b)) := by
    rw [segreιB, Proj.awayι_preimage_basicOpen ℬ (symCoord_mem q.2) one_pos (symCoord_mem b)
      one_pos, ← basicOpen_eq_of_affine (R := .of (segreB n q.2))]
    congr 2
    rw [HomogeneousLocalization.ext_iff_val, symRatio, Away.val_mk, Away.val_mk, pow_one]
  rw [hB, Scheme.preimage_basicOpen]
  congr 1
  change (segreChartSnd m n q).appTop ((Scheme.ΓSpecIso _).inv (symRatio q.2 b)) =
    (Scheme.ΓSpecIso _).inv
      (Algebra.TensorProduct.includeRight (R := R) (symRatio q.2 b))
  rw [← ConcreteCategory.comp_apply, segreChartSnd, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private lemma segreMap_preimage_chart_lhs (a : Fin m) (b : Fin n) (q : Fin m × Fin n) :
    segreChartHom (R := R) m n q ⁻¹ᵁ
        (segreMap (R := R) m n ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule R (Fin m × Fin n → R))
            (symCoord (R := R) (a, b))) =
      (segreChartObj (R := R) m n q).basicOpen
        ((Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv
          (symRatio q.1 a ⊗ₜ[R] symRatio q.2 b)) := by
  rw [← Scheme.Hom.comp_preimage, segreMap_chart, segreLocal,
    Proj.fromOfGlobalSections_preimage_basicOpen _ (segreφ m n q) (segreφ_top m n q) one_pos
      (symCoord_mem (a, b))]
  congr 1
  dsimp only [segreφ, RingHom.comp_apply]
  exact congrArg
    (Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv.hom
    (segreChartAlgHom_symCoord m n q.1 q.2 a b)

private lemma segreMap_preimage_chart_rhs (a : Fin m) (b : Fin n) (q : Fin m × Fin n) :
    segreChartHom (R := R) m n q ⁻¹ᵁ (segreChartHom (R := R) m n (a, b)).opensRange =
      (segreChartObj (R := R) m n q).basicOpen
        ((Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (symRatio (R := R) q.1 a))) ⊓
      (segreChartObj (R := R) m n q).basicOpen
        ((Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))).inv
          (Algebra.TensorProduct.includeRight (R := R) (symRatio (R := R) q.2 b))) := by
  have hfst : segreChartHom (R := R) m n q ≫
        pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)) =
      segreChartFst m n q ≫ segreιA m q.1 := pullback.lift_fst _ _ _
  have hsnd : segreChartHom (R := R) m n q ≫
        pullback.snd (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)) =
      segreChartSnd m n q ≫ segreιB n q.2 := pullback.lift_snd _ _ _
  have h1 : segreChartHom (R := R) m n q ⁻¹ᵁ (segreChartHom (R := R) m n (a, b)).opensRange =
      ((segreChartFst m n q ≫ segreιA m q.1) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin m → R)) (symCoord (R := R) a)) ⊓
      ((segreChartSnd m n q ≫ segreιB n q.2) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin n → R)) (symCoord (R := R) b)) := by
    rw [segreChartHom_opensRange (R := R) m n (a, b), Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hfst, hsnd]
  exact h1.trans (congrArg₂ (· ⊓ ·)
    (segreChartFst_preimage_basicOpen (R := R) m n q a)
    (segreChartSnd_preimage_basicOpen (R := R) m n q b))

private lemma segreMap_preimage_chart (a : Fin m) (b : Fin n) (q : Fin m × Fin n) :
    segreChartHom (R := R) m n q ⁻¹ᵁ
        (segreMap (R := R) m n ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule R (Fin m × Fin n → R))
            (symCoord (R := R) (a, b))) =
      segreChartHom (R := R) m n q ⁻¹ᵁ (segreChartHom (R := R) m n (a, b)).opensRange := by
  let e := Scheme.ΓSpecIso (.of (segreA (R := R) m q.1 ⊗[R] segreB (R := R) n q.2))
  rw [segreMap_preimage_chart_lhs, segreMap_preimage_chart_rhs, ← Scheme.basicOpen_mul]
  congr 1
  have htmul : (symRatio (R := R) q.1 a ⊗ₜ[R] symRatio (R := R) q.2 b) =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) (symRatio (R := R) q.1 a) *
      Algebra.TensorProduct.includeRight (R := R) (symRatio (R := R) q.2 b) := by
    change symRatio q.1 a ⊗ₜ[R] symRatio q.2 b =
      (symRatio q.1 a ⊗ₜ[R] (1 : segreB n q.2)) * ((1 : segreA m q.1) ⊗ₜ[R] symRatio q.2 b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [htmul]
  exact map_mul e.inv.hom _ _

private lemma segreMap_preimage (p : Fin m × Fin n) :
    segreMap (R := R) m n ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R (Fin m × Fin n → R)) (symCoord (R := R) p) =
      (segreChartHom (R := R) m n p).opensRange := by
  rcases p with ⟨a, b⟩
  ext x
  obtain ⟨q, w, rfl⟩ :=
    Opens.mem_iSup.mp ((segreCover_top (R := R) m n).symm ▸ Opens.mem_top x)
  exact SetLike.ext_iff.mp (segreMap_preimage_chart (R := R) m n a b q) w

private lemma segreιT_over (p : Fin m × Fin n) :
    Proj.awayι (homogeneousSubmodule R (Fin m × Fin n → R)) (symCoord (R := R) p)
        (symCoord_mem p) one_pos ≫ (segreT (R := R) m n ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap R
          (Away (homogeneousSubmodule R (Fin m × Fin n → R)) (symCoord (R := R) p)))) := by
  rw [over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule, Proj.awayι_toSpecCoeff]

private lemma segreMap_over_chart (p : Fin m × Fin n) :
    segreChartHom (R := R) m n p ≫ segreMap (R := R) m n ≫
        (segreT (R := R) m n ↘ Spec (.of R)) =
      segreChartHom (R := R) m n p ≫
        pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)) ≫
          (segreP (R := R) m ↘ Spec (.of R)) := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  have hRHS : segreChartHom (R := R) m n p ≫
        pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)) ≫
          (segreP (R := R) m ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (segreA m p.1 ⊗[R] segreB n p.2))) := by
    have hfst : segreChartHom (R := R) m n p ≫
          pullback.fst (segreP (R := R) m ↘ Spec (.of R)) (segreQ (R := R) n ↘ Spec (.of R)) =
        segreChartFst m n p ≫ segreιA m p.1 := pullback.lift_fst _ _ _
    rw [← Category.assoc, hfst, Category.assoc, segreιA_over, segreChartFst_over]
  rw [hRHS, ← Category.assoc, segreMap_chart, segreLocal_eq, Category.assoc, segreιT_over,
    ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by
    change Away.lift 𝒞 (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom _
      (algebraMap (𝒞 0) (Away 𝒞 _)
        ⟨algebraMap R _ r, SetLike.algebraMap_mem_graded 𝒞 r⟩) = _
    rw [Away.lift_algebraMap]
    exact (segreChartAlgHom (R := R) m n p.1 p.2).commutes r)

private lemma segreMap_isClosedImmersion : IsClosedImmersion (segreMap (R := R) m n) := by
  let 𝒞 := homogeneousSubmodule R (Fin m × Fin n → R)
  let Z := segreZ (R := R) m n
  let σ := segreMap (R := R) m n
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun p ↦ Proj.basicOpen 𝒞 (symCoord (R := R) p))
    (iSup_basicOpen_symCoord_eq_top (R := R)) fun p ↦ ?_
  have hopen : IsOpenImmersion (segreChartHom (R := R) m n p) :=
    segreChartHom_isOpenImmersion m n p
  let eSrc : segreChartObj m n p ≅
      (σ ⁻¹ᵁ Proj.basicOpen 𝒞 (symCoord (R := R) p)).toScheme :=
    (segreChartHom m n p).isoOpensRange ≪≫ Z.isoOfEq (segreMap_preimage m n p).symm
  let eTgt : (Proj.basicOpen 𝒞 (symCoord (R := R) p)).toScheme ≅
      Spec (.of (Away 𝒞 (symCoord (R := R) p))) :=
    Proj.basicOpenIsoSpec 𝒞 (symCoord (R := R) p) (symCoord_mem p) one_pos
  have hcomm : eSrc.hom ≫ (σ ∣_ Proj.basicOpen 𝒞 (symCoord (R := R) p)) ≫ eTgt.hom =
      Spec.map (CommRingCat.ofHom
        (Away.lift 𝒞 (segreChartAlgHom (R := R) m n p.1 p.2).toRingHom
          (by
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, segreChartAlgHom_self]
            exact isUnit_one))) := by
    rw [← cancel_mono (Proj.awayι 𝒞 (symCoord (R := R) p) (symCoord_mem p) one_pos)]
    rw [← segreLocal_eq, ← segreMap_chart]
    dsimp only [eSrc, eTgt]
    rw [Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
      Proj.awayι, Iso.hom_inv_id_assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc,
      Scheme.Hom.isoOpensRange_hom_ι_assoc]
  have hci : IsClosedImmersion
      (eSrc.hom ≫ (σ ∣_ Proj.basicOpen 𝒞 (symCoord (R := R) p)) ≫ eTgt.hom) := by
    rw [hcomm]
    exact IsClosedImmersion.spec_of_surjective _ (segreChartAwayLift_surjective m n p.1 p.2)
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hci
  exact hci

end SegreMorphism

/-- **Segre closed immersion for projective spaces**: for any `m, n : ℕ`, the fiber product
`ℙ^{m-1}_R ×_{Spec R} ℙ^{n-1}_R` is projective over `R`. -/
private lemma isProjectiveOver_pullback_projFin (R : Type u) [CommRing R] (m n : ℕ) :
    let P := Proj (homogeneousSubmodule R (Fin m → R))
    let Q := Proj (homogeneousSubmodule R (Fin n → R))
    let _ : (pullback (P ↘ Spec (.of R)) (Q ↘ Spec (.of R))).Over (Spec (.of R)) :=
      ⟨pullback.fst _ _ ≫ (P ↘ Spec (.of R))⟩
    (pullback (P ↘ Spec (.of R)) (Q ↘ Spec (.of R))).IsProjectiveOver R := by
  let _ : (segreZ (R := R) m n).Over (Spec (.of R)) :=
    ⟨pullback.fst _ _ ≫ (segreP (R := R) m ↘ Spec (.of R))⟩
  have hσ_over : (segreMap (R := R) m n).IsOver (Spec (.of R)) := ⟨
    (segreOpenCover (R := R) m n).hom_ext _ _ fun (p : Fin m × Fin n) ↦
      segreMap_over_chart (R := R) m n p⟩
  have hσ_ci : IsClosedImmersion (segreMap (R := R) m n) :=
    segreMap_isClosedImmersion (R := R) m n
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R (segreMap (R := R) m n)

/-- **Segre closed immersion / fiber product of projective schemes**: if `X` and `Y` are
projective over `Spec R`, then their fiber product `X ×_{Spec R} Y` is projective over
`Spec R`. -/
theorem isProjectiveOver_pullback {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [Scheme.IsProjectiveOver R (X := X)] [Scheme.IsProjectiveOver R (X := Y)] :
    let _ : (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).Over (Spec (.of R)) :=
      ⟨pullback.fst _ _ ≫ (X ↘ Spec (.of R))⟩
    (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsProjectiveOver R := by
  let _ : (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).Over (Spec (.of R)) :=
    ⟨pullback.fst _ _ ≫ (X ↘ Spec (.of R))⟩
  obtain ⟨m, iX, hiX, hiXR⟩ := exists_isClosedImmersion_projFin (R := R) (X := X)
  obtain ⟨n, iY, hiY, hiYR⟩ := exists_isClosedImmersion_projFin (R := R) (X := Y)
  let P := Proj (homogeneousSubmodule R (Fin m → R))
  let Q := Proj (homogeneousSubmodule R (Fin n → R))
  let _ : (pullback (P ↘ Spec (.of R)) (Q ↘ Spec (.of R))).Over (Spec (.of R)) :=
    ⟨pullback.fst _ _ ≫ (P ↘ Spec (.of R))⟩
  have hPQ : (pullback (P ↘ Spec (.of R)) (Q ↘ Spec (.of R))).IsProjectiveOver R :=
    isProjectiveOver_pullback_projFin R m n
  let φ : pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ⟶
      pullback (P ↘ Spec (.of R)) (Q ↘ Spec (.of R)) :=
    pullback.map _ _ _ _ iX iY (𝟙 _) (by rw [hiXR.comp_over, Category.comp_id])
      (by rw [hiYR.comp_over, Category.comp_id])
  have hφ_ci : IsClosedImmersion φ :=
    isClosedImmersion_pullback_map iX iY hiXR.comp_over hiYR.comp_over
  have hφ_over : φ.IsOver (Spec (.of R)) := ⟨by
    change φ ≫ pullback.fst _ _ ≫ (P ↘ Spec (.of R)) =
      pullback.fst _ _ ≫ (X ↘ Spec (.of R))
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hiXR.comp_over]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R φ

end Segre

end

end PaperLib.AlgebraicGeometry
