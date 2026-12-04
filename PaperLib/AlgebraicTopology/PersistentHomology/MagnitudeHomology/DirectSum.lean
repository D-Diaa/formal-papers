module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Indexed Direct Sums and Euler–Poincaré Identity for Chain Complexes of Modules

This module constructs arbitrary indexed direct sums of `ℕ`-graded chain complexes in `ModuleCat R`,
establishes the canonical `R`-linear isomorphism commuting homology with indexed direct sums, and
generalizes the Euler–Poincaré rank identity from vector spaces over division rings to chain
complexes of modules over rings satisfying `StrongRankCondition` and `HasRankNullity` (including
all commutative integral domains such as `ℤ`).

## Main definitions

* `PaperLib.ChainComplex.directSum`: the degreewise direct sum `⨁ i : ι, C i` of an indexed family
  of chain complexes `C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ`.
* `PaperLib.ChainComplex.directSumComponent`: the coordinate projection chain map
  `directSum C ⟶ C i`.
* `PaperLib.ChainComplex.directSumLof`: the coordinate inclusion chain map `C i ⟶ directSum C`.
* `PaperLib.ChainComplex.directSumHomologyEquiv`: the canonical `R`-linear equivalence
  `(directSum C).homology k ≃ₗ[R] ⨁ i : ι, (C i).homology k`.
* `PaperLib.ChainComplex.mulTwoIntChainComplex`: two-term `ℤ`-chain complex with torsion homology
  `ℤ / 2ℤ`.

## Main results

* `PaperLib.ChainComplex.directSumHomologyEquiv_apply`,
  `PaperLib.ChainComplex.directSumHomologyEquiv_homologyMap_lof`,
  `PaperLib.ChainComplex.directSumHomologyEquiv_symm_lof`: explicit coordinate and inclusion
  characterizations of `directSumHomologyEquiv`.
* `PaperLib.ChainComplex.eulerPoincare_finrank_of_hasRankNullity`: alternating sum of
  `Module.finrank` of terms equals alternating sum of `Module.finrank` of homology up to degree `n`
  when `d (n + 1) n = 0` over `[Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]`.
* `PaperLib.ChainComplex.eulerChar_eq_homologyEulerChar_of_hasRankNullity`: equality of `eulerChar`
  and `homologyEulerChar` for eventually vanishing finite chain complexes over rings with
  rank-nullity.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9781139644136`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum Module

namespace PaperLib.ChainComplex

/-! ### Indexed direct sums of chain complexes of modules -/

section DirectSum

universe u v w

variable {R : Type v} [Ring R] {ι : Type w}

/-- The degreewise direct sum `⨁ i : ι, C i` of an indexed family of `ℕ`-graded chain complexes of
`R`-modules, with differential acting coordinatewise via `DirectSum.lmap`. -/
@[expose] noncomputable def directSum
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) :
    ChainComplex (ModuleCat.{max w u} R) ℕ :=
  ChainComplex.of
    (fun k ↦ ModuleCat.of R (⨁ i : ι, (C i).X k))
    (fun k ↦ ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((C i).d (k + 1) k).hom))
    (fun k ↦ by
      ext x i
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, DirectSum.zero_apply]
      change ((C i).d (k + 2) (k + 1) ≫ (C i).d (k + 1) k) (x i) = 0
      rw [HomologicalComplex.d_comp_d]
      rfl)

/-- In degree `k`, the term of `directSum C` is `⨁ i : ι, (C i).X k`. -/
theorem directSum_X (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) :
    (directSum C).X k = ModuleCat.of R (⨁ i : ι, (C i).X k) :=
  rfl

/-- The differential of `directSum C` in degree `k + 1` acts coordinatewise via
`DirectSum.lmap`. -/
@[simp, grind =]
theorem directSum_d_hom (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) :
    ((directSum C).d (k + 1) k).hom = DirectSum.lmap fun i ↦ ((C i).d (k + 1) k).hom := by
  change (ChainComplex.of.d (fun n ↦ ModuleCat.of R (⨁ i : ι, (C i).X n))
    (fun n ↦ ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((C i).d (n + 1) n).hom)) (k + 1) k).hom = _
  rw [ChainComplex.of_d]
  rfl

/-- Coordinate projection chain map from `directSum C` onto the `i`-th summand `C i`. -/
noncomputable def directSumComponent (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (i : ι) :
    directSum C ⟶ C i :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (DirectSum.component R ι (fun j ↦ (C j).X k) i))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      ext x
      change ((C i).d (k + 1) k).hom (DirectSum.component R ι (fun j ↦ (C j).X (k + 1)) i x) =
        DirectSum.component R ι (fun j ↦ (C j).X k) i (((directSum C).d (k + 1) k).hom x)
      rw [directSum_d_hom]
      rfl)

/-- In degree `k`, `directSumComponent C i` is the linear projection `DirectSum.component`. -/
@[simp, grind =]
theorem directSumComponent_f_hom (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (i : ι) (k : ℕ) :
    ((directSumComponent C i).f k).hom = DirectSum.component R ι (fun j ↦ (C j).X k) i := by
  rfl

/-- Coordinate inclusion chain map from the `i`-th summand `C i` into `directSum C`. -/
noncomputable def directSumLof (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (i : ι) :
    C i ⟶ directSum C := by
  classical
  exact ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (C j).X k) i))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      ext x
      change ((directSum C).d (k + 1) k).hom (DirectSum.lof R ι (fun j ↦ (C j).X (k + 1)) i x) =
        DirectSum.lof R ι (fun j ↦ (C j).X k) i (((C i).d (k + 1) k).hom x)
      rw [directSum_d_hom]
      exact DirectSum.lmap_lof (fun j ↦ ((C j).d (k + 1) k).hom) i x)

/-- In degree `k`, `directSumLof C i` is the linear inclusion `DirectSum.lof`. -/
@[simp, grind =]
theorem directSumLof_f_hom [DecidableEq ι]
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (i : ι) (k : ℕ) :
    ((directSumLof C i).f k).hom = DirectSum.lof R ι (fun j ↦ (C j).X k) i := by
  change @DirectSum.lof R _ ι (fun j ↦ (C j).X k) _ _ (Classical.decEq ι) i =
    DirectSum.lof R ι (fun j ↦ (C j).X k) i
  congr!

/-- Coordinate inclusion at `i` followed by coordinate projection at `i` is the identity. -/
@[simp, grind =]
theorem directSumLof_comp_directSumComponent_self
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (i : ι) :
    directSumLof C i ≫ directSumComponent C i = 𝟙 (C i) := by
  classical
  ext k x
  change ((directSumComponent C i).f k).hom (((directSumLof C i).f k).hom x) = x
  rw [directSumComponent_f_hom, directSumLof_f_hom]
  exact DirectSum.component.lof_self R (M := fun m ↦ (C m).X k) i x

/-- Coordinate inclusion at `j` followed by coordinate projection at `i ≠ j` vanishes. -/
theorem directSumLof_comp_directSumComponent_of_ne
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) {j i : ι} (h : j ≠ i) :
    directSumLof C j ≫ directSumComponent C i = 0 := by
  classical
  ext k x
  change ((directSumComponent C i).f k).hom (((directSumLof C j).f k).hom x) = 0
  rw [directSumComponent_f_hom, directSumLof_f_hom]
  exact (DirectSum.component.of R (M := fun m ↦ (C m).X k) i j x).trans (dite_eq_right h)

private noncomputable def isColimitDirectSumCofan
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) :
    IsColimit (Cofan.mk (directSum C) (directSumLof C)) := by
  classical
  refine HomologicalComplex.isColimitOfEval _ _ fun k ↦
    (isColimitMapCoconeCofanMkEquiv
      (HomologicalComplex.eval (ModuleCat.{max w u} R) (ComplexShape.down ℕ) k) _ _).symm ?_
  refine IsColimit.ofIsoColimit
    (ModuleCat.coproductCoconeIsColimit (fun i ↦ (C i).X k))
    (Cocone.ext (eqToIso (directSum_X C k).symm) fun ⟨i⟩ ↦ ?_)
  ext x
  change DirectSum.lof R ι (fun j ↦ (C j).X k) i x = ((directSumLof C i).f k).hom x
  rw [directSumLof_f_hom]
  rfl

private noncomputable def isColimitDirectSumHomologyCofan
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) :
    IsColimit (Cofan.mk ((directSum C).homology k)
      fun i ↦ HomologicalComplex.homologyMap (directSumLof C i) k) := by
  have : AB4OfSize.{w} (ModuleCat.{max w u} R) := AB4OfSize_shrink.{w, u} _
  exact isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor _ _ k) _ _
    (isColimitDirectSumCofan C)

private noncomputable def directSumHomologyIso
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) :
    (directSum C).homology k ≅ ModuleCat.of R (⨁ i : ι, (C i).homology k) := by
  classical
  exact IsColimit.coconePointUniqueUpToIso
    (isColimitDirectSumHomologyCofan C k)
    (ModuleCat.coproductCoconeIsColimit (fun i ↦ (C i).homology k))

private lemma homologyMap_directSumLof_comp_directSumHomologyIso_hom [DecidableEq ι]
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) (i : ι) :
    HomologicalComplex.homologyMap (directSumLof C i) k ≫ (directSumHomologyIso C k).hom =
      ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ (C j).homology k) i) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitDirectSumHomologyCofan C k)
    (@ModuleCat.coproductCoconeIsColimit R _ ι (fun j ↦ (C j).homology k) (Classical.decEq ι))
    ⟨i⟩
  refine h.trans ?_
  change ModuleCat.ofHom
      (@DirectSum.lof R _ ι (fun j ↦ (C j).homology k) _ _ (Classical.decEq ι) i) = _
  congr!

/-- Canonical `R`-linear isomorphism commuting homology of `ℕ`-graded chain complexes in
`ModuleCat R` with arbitrary indexed direct sums. -/
noncomputable def directSumHomologyEquiv
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) :
    (directSum C).homology k ≃ₗ[R] ⨁ i : ι, (C i).homology k :=
  (directSumHomologyIso C k).toLinearEquiv

/-- `directSumHomologyEquiv` sends the homology of the `i`-th inclusion `directSumLof C i` to the
`i`-th direct-sum inclusion `DirectSum.lof`. -/
@[simp, grind =]
theorem directSumHomologyEquiv_homologyMap_lof [DecidableEq ι]
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) (i : ι)
    (c : (C i).homology k) :
    directSumHomologyEquiv C k ((HomologicalComplex.homologyMap (directSumLof C i) k).hom c) =
      DirectSum.lof R ι (fun j ↦ (C j).homology k) i c :=
  congrArg (fun f ↦ f.hom c) (homologyMap_directSumLof_comp_directSumHomologyIso_hom C k i)

/-- The inverse of `directSumHomologyEquiv` sends `DirectSum.lof` at `i` to the homology map of
`directSumLof C i`. -/
@[simp, grind =]
theorem directSumHomologyEquiv_symm_lof [DecidableEq ι]
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ) (i : ι)
    (c : (C i).homology k) :
    (directSumHomologyEquiv C k).symm (DirectSum.lof R ι (fun j ↦ (C j).homology k) i c) =
      (HomologicalComplex.homologyMap (directSumLof C i) k).hom c := by
  rw [← directSumHomologyEquiv_homologyMap_lof, LinearEquiv.symm_apply_apply]

/-- The `i`-th coordinate of `directSumHomologyEquiv C k x` is the homology map of the projection
`directSumComponent C i`. -/
@[simp]
theorem directSumHomologyEquiv_apply
    (C : ι → ChainComplex (ModuleCat.{max w u} R) ℕ) (k : ℕ)
    (x : (directSum C).homology k) (i : ι) :
    directSumHomologyEquiv C k x i =
      (HomologicalComplex.homologyMap (directSumComponent C i) k).hom x := by
  classical
  have hhom : (directSumHomologyIso C k).hom ≫
      ModuleCat.ofHom (DirectSum.component R ι (fun j ↦ (C j).homology k) i) =
      HomologicalComplex.homologyMap (directSumComponent C i) k := by
    refine (isColimitDirectSumHomologyCofan C k).hom_ext fun ⟨j⟩ ↦ ?_
    dsimp
    rw [← Category.assoc, homologyMap_directSumLof_comp_directSumHomologyIso_hom,
      ← HomologicalComplex.homologyMap_comp]
    by_cases hji : j = i
    · subst hji
      rw [directSumLof_comp_directSumComponent_self, HomologicalComplex.homologyMap_id]
      ext c
      exact DirectSum.component.lof_self R (M := fun m ↦ (C m).homology k) j c
    · rw [directSumLof_comp_directSumComponent_of_ne C hji, HomologicalComplex.homologyMap_zero]
      ext c
      exact (DirectSum.component.of R (M := fun m ↦ (C m).homology k) i j c).trans
        (dite_eq_right hji)
  exact congrArg (fun f ↦ f.hom x) hhom

end DirectSum

/-! ### Euler–Poincaré rank identity over rings with rank-nullity -/

section EulerPoincare

universe u v

section HasRankNullity

variable {R : Type u} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]

/-- In degree `0`, every element of `K.X 0` is a cycle, so over a ring with rank-nullity and the
strong rank condition we have `finrank R (K.X 0) = finrank R (K.homology 0) + finrank R (im d₁₀)`.
-/
theorem finrank_X_zero_of_hasRankNullity (K : ChainComplex (ModuleCat.{v} R) ℕ)
    [Module.Finite R (K.X 0)] :
    finrank R (K.X 0) =
      finrank R (K.homology 0) + finrank R (LinearMap.range (K.d 1 0).hom) := by
  have : Module.Finite R (K.sc' 1 0 0).X₂ := ‹Module.Finite R (K.X 0)›
  have h : finrank R (K.sc' 1 0 0).homology + finrank R (LinearMap.range (K.d 1 0).hom) =
      finrank R (LinearMap.ker (K.d 0 0).hom) :=
    (K.sc' 1 0 0).finrank_homology_add_finrank_range_f
  have e : K.homology 0 ≅ (K.sc' 1 0 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 1 0 0 (by simp) (by simp))
  rw [K.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.ker_zero, finrank_top,
    ← e.toLinearEquiv.finrank_eq] at h
  exact h.symm

/-- In degree `n + 1`, rank-nullity for `K.d (n + 1) n` gives
`finrank R (K.X (n + 1)) = finrank R (K.homology (n + 1)) + finrank R (im d_{n+2,n+1}) +
finrank R (im d_{n+1,n})`. -/
theorem finrank_X_succ_of_hasRankNullity (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)
    [Module.Finite R (K.X (n + 1))] :
    finrank R (K.X (n + 1)) = finrank R (K.homology (n + 1)) +
      finrank R (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        finrank R (LinearMap.range (K.d (n + 1) n).hom) := by
  have : Module.Finite R (K.sc' (n + 2) (n + 1) n).X₂ := ‹Module.Finite R (K.X (n + 1))›
  have h : finrank R (K.sc' (n + 2) (n + 1) n).homology +
      finrank R (LinearMap.range (K.d (n + 2) (n + 1)).hom) =
        finrank R (LinearMap.ker (K.d (n + 1) n).hom) :=
    (K.sc' (n + 2) (n + 1) n).finrank_homology_add_finrank_range_f
  have e : K.homology (n + 1) ≅ (K.sc' (n + 2) (n + 1) n).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp))
  rw [← e.toLinearEquiv.finrank_eq] at h
  rw [← LinearMap.finrank_range_add_finrank_ker (K.d (n + 1) n).hom, ← h]
  ring

/-- Over a ring satisfying `StrongRankCondition` and `HasRankNullity`, if the terms of `K` through
degree `n` are finitely generated, the alternating sums of `finrank`s of terms and of homology up to
degree `n` differ by `(-1) ^ n * finrank R (im (K.d (n + 1) n))`. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology_add_of_hasRankNullity
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (finrank R (K.X i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (finrank R (K.homology i) : ℤ) +
        (-1 : ℤ) ^ n * (finrank R (LinearMap.range (K.d (n + 1) n).hom) : ℤ) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    simp [finrank_X_zero_of_hasRankNullity K]
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      Finset.sum_range_succ _ (n + 1), finrank_X_succ_of_hasRankNullity K n]
    push_cast
    ring

/-- **Euler–Poincaré rank identity** for an `ℕ`-graded chain complex of modules over a ring
satisfying `StrongRankCondition` and `HasRankNullity`: when `K.X i` is finitely generated for
`i ≤ n` and `K.d (n + 1) n = 0`, the alternating sums of `finrank`s of terms and of homology agree
through degree `n`. -/
theorem eulerPoincare_finrank_of_hasRankNullity
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i)) (hn : K.d (n + 1) n = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (finrank R (K.X i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (finrank R (K.homology i) : ℤ) := by
  rw [sum_range_finrank_X_eq_sum_range_finrank_homology_add_of_hasRankNullity K n hfinite,
    hn, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
  simp

/-- For an `ℕ`-graded chain complex of finitely generated modules over a ring satisfying
`StrongRankCondition` and `HasRankNullity` whose terms vanish in all sufficiently large degrees,
the term Euler characteristic equals the homology Euler characteristic. -/
theorem eulerChar_eq_homologyEulerChar_of_hasRankNullity
    (K : ChainComplex (ModuleCat.{v} R) ℕ) [∀ n, Module.Finite R (K.X n)]
    (hK : ∀ᶠ n in Filter.atTop, IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hK
  have hX : ∀ i ∉ Finset.range (n + 1), IsZero (K.X i) := fun i hi ↦
    hn i (by simp at hi; omega)
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset K (Finset.range (n + 1))
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero (hX i hi)),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset K
      (Finset.range (n + 1))
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero
          (((K.exactAt_iff i).2 (ShortComplex.exact_of_isZero_X₂ _ (hX i hi))).isZero_homology))]
  simpa using eulerPoincare_finrank_of_hasRankNullity K n
    (fun _ _ ↦ inferInstance) ((hX (n + 1) (by simp)).eq_of_src _ 0)

end HasRankNullity

/-! ### Non-vacuity witnesses over `ℤ` -/

private def mulTwoIntX : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => ModuleCat.of ℤ PUnit

private def mulTwoIntD : ∀ k, mulTwoIntX (k + 1) ⟶ mulTwoIntX k
  | 0 => ModuleCat.ofHom (2 • LinearMap.id)
  | _ + 1 => 0

/-- The 2-term chain complex `0 → ℤ --(×2)--> ℤ` over `ℤ` in degrees `1 → 0`, whose degree-`0`
homology is `ℤ / 2ℤ` (nontrivial torsion module of rank `0`). -/
def mulTwoIntChainComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of mulTwoIntX mulTwoIntD (fun k ↦ by cases k <;> rfl)

private lemma mulTwoIntChainComplex_d_one_zero :
    mulTwoIntChainComplex.d 1 0 = ModuleCat.ofHom (2 • LinearMap.id) :=
  ChainComplex.of_d mulTwoIntX mulTwoIntD 0

private lemma mulTwoIntChainComplex_d_two_one :
    mulTwoIntChainComplex.d 2 1 = 0 :=
  ChainComplex.of_d mulTwoIntX mulTwoIntD 1

/-- Non-vacuity witness over `ℤ`: `mulTwoIntChainComplex` has `[Nontrivial]` torsion homology in
degree `0` (`H₀ ≅ ℤ/2ℤ`), yet satisfies `eulerPoincare_finrank_of_hasRankNullity` at `n = 1`. -/
theorem nontrivial_mulTwoIntChainComplex_homology_zero_and_eulerPoincare :
    Nontrivial (mulTwoIntChainComplex.homology 0) ∧
      (∑ i ∈ Finset.range 2, (-1 : ℤ) ^ i * (finrank ℤ (mulTwoIntChainComplex.X i) : ℤ) =
        ∑ i ∈ Finset.range 2,
          (-1 : ℤ) ^ i * (finrank ℤ (mulTwoIntChainComplex.homology i) : ℤ)) := by
  refine ⟨?_, ?_⟩
  · let z1 : mulTwoIntChainComplex.cycles 0 :=
      mulTwoIntChainComplex.moduleCatCyclesMk (1 : ℤ) 0 ChainComplex.next_nat_zero (by
        rw [mulTwoIntChainComplex.shape 0 0 (by simp)]
        rfl)
    refine ⟨(mulTwoIntChainComplex.homologyπ 0).hom z1, 0, fun h0 ↦ ?_⟩
    obtain ⟨y, hy⟩ :=
      (mulTwoIntChainComplex.moduleCat_homologyπ_eq_zero_iff (m := 1) (by simp) z1).1 h0
    have hy' : (mulTwoIntChainComplex.d 1 0).hom y = (1 : ℤ) := by
      have h1 := congrArg (mulTwoIntChainComplex.iCycles 0) hy
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at h1
      exact h1.trans (HomologicalComplex.iCycles_moduleCatCyclesMk mulTwoIntChainComplex 0
        (1 : ℤ) 0 ChainComplex.next_nat_zero _)
    let yInt : ℤ := y
    have htwo : yInt + yInt = 1 := by
      have hd := congrFun (congrArg DFunLike.coe
        (congrArg ModuleCat.Hom.hom mulTwoIntChainComplex_d_one_zero)) y
      have hd' : ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) yInt : ℤ) = 1 := hd.symm.trans hy'
      simpa [two_smul] using hd'
    omega
  · refine eulerPoincare_finrank_of_hasRankNullity mulTwoIntChainComplex 1 (fun i hi ↦ ?_)
      mulTwoIntChainComplex_d_two_one
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      exact Module.Finite.self ℤ

/-- Non-vacuity witness: the degree-`0` homology of the `Bool`-indexed direct sum of copies of
`mulTwoIntChainComplex` is nontrivial. -/
theorem nontrivial_directSum_homology_zero_bool_int :
    Nontrivial ((directSum (fun _ : Bool ↦ mulTwoIntChainComplex)).homology 0) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_mulTwoIntChainComplex_homology_zero_and_eulerPoincare.1
  have hDS : Nontrivial (⨁ _ : Bool, mulTwoIntChainComplex.homology 0) := by
    refine ⟨DirectSum.lof ℤ Bool (fun _ ↦ mulTwoIntChainComplex.homology 0) true x,
      DirectSum.lof ℤ Bool (fun _ ↦ mulTwoIntChainComplex.homology 0) true y, fun h ↦ hxy ?_⟩
    simpa using congrArg (fun f ↦ f true) h
  exact (directSumHomologyEquiv (fun _ : Bool ↦ mulTwoIntChainComplex) 0).symm.injective.nontrivial

end EulerPoincare

end PaperLib.ChainComplex
