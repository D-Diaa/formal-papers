/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjHyperplaneGeom
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
/-!
# Punctured Projective Projection and Affine-Line Fiber Charts
Unconditional geometric infrastructure for hyperplane purity in arbitrary dimension under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Punctured projective space $W = \mathbb{P}^d_R \setminus \{[0:\dots:0:1]\}$, the hyperplane
   closed immersion $i_W : \mathbb{P}^{d-1}_R \hookrightarrow W$, its `EtaleExcisionSquare`,
   the punctured linear projection $\pi_p : W \to \mathbb{P}^{d-1}_R$ with
   $\pi_p \circ i_W = \mathrm{id}$, its $\mathbb{A}^1$- and $\mathbb{G}_m$-chart trivializations
   (giving `IsAffineHom` for both $\pi_p$ and $\pi_p^\circ$), and
   $\pi_p^* \mathcal{O}(1) \cong \mathcal{O}(1)|_W$ with $\pi_p^* \xi_H = \xi_{\mathbb{P}^d}|_W$.
-/
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped Polynomial PaperLib
universe u
namespace PaperLib
/-! ### 1. Punctured Projective Space, Linear Projection, and Fiber Charts -/
section PuncturedProjGeometry
/-- The $k$-th standard homogeneous coordinate $X_k \in \mathrm{Sym}_R(R^N)_1$. -/
@[expose] def projSpaceCoord (R : Type u) [CommRing R] (N : ℕ) (k : Fin N) :
    SymmetricAlgebra R (Fin N → R) :=
  SymmetricAlgebra.ι R (Fin N → R) (Pi.single k (1 : R))
/-- The last standard coordinate equals `projSpaceLastCoord`. -/
@[simp] lemma projSpaceCoord_last (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceCoord R (d + 1) (Fin.last d) = projSpaceLastCoord R d := rfl
/-- Every standard coordinate `projSpaceCoord R N k` has homogeneous degree `1`. -/
lemma projSpaceCoord_mem (R : Type u) [CommRing R] (N : ℕ) (k : Fin N) :
    projSpaceCoord R N k ∈ projSpaceGrading R N 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin N → R) _
/-- The standard coordinate opens $D_+(X_k)$ cover $\mathbb{P}^{N-1}_R$. -/
theorem iSup_projSpaceCoord_basicOpen (R : Type u) [CommRing R] (N : ℕ) :
    ⨆ k : Fin N, Proj.basicOpen (projSpaceGrading R N) (projSpaceCoord R N k) = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin N → R)
    (fun k : Fin N ↦ Pi.single k (1 : R)) <| by
      rw [eq_top_iff]; intro v _
      rw [show v = ∑ k : Fin N, v k • Pi.single k (1 : R) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (v k) (Submodule.subset_span ⟨k, rfl⟩)
/-- Coordinate inclusion $R^d \hookrightarrow R^{d+1}$ appending $0$ in the last slot. -/
@[expose] def projSpaceCoordInclLinearMap (R : Type u) [CommRing R] (d : ℕ) :
    (Fin d → R) →ₗ[R] (Fin (d + 1) → R) where
  toFun v := Fin.snoc v 0
  map_add' v w := funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
  map_smul' r v := funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
/-- Evaluating `projSpaceCoordInclLinearMap` on a standard basis vector. -/
@[simp] lemma projSpaceCoordInclLinearMap_single (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    projSpaceCoordInclLinearMap R d (Pi.single k (1 : R)) = Pi.single k.castSucc (1 : R) := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [projSpaceCoordInclLinearMap, (Fin.castSucc_ne_last k).symm]
  · simp [projSpaceCoordInclLinearMap, Pi.single_apply, Fin.castSucc_inj]
/-- Graded inclusion $\mathrm{Sym}_R(R^d) \hookrightarrow \mathrm{Sym}_R(R^{d+1})$ sending
$X_k \mapsto X_k$ ($k < d$). -/
@[expose] def projSpaceCoordInclGradedHom (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceGrading R d →+*ᵍ projSpaceGrading R (d + 1) :=
  SymmetricAlgebra.gradedMap R (projSpaceCoordInclLinearMap R d)
/-- `projSpaceCoordInclGradedHom` sends $X_k$ to $X_{k.\mathrm{castSucc}}$. -/
@[simp] lemma projSpaceCoordInclGradedHom_coord (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    projSpaceCoordInclGradedHom R d (projSpaceCoord R d k) = projSpaceCoord R (d + 1) k.castSucc :=
  (SymmetricAlgebra.gradedMap_apply R _ _).trans <|
    (SymmetricAlgebra.map_apply_ι R _ _).trans <|
      congrArg (SymmetricAlgebra.ι R (Fin (d + 1) → R))
        (projSpaceCoordInclLinearMap_single R d k)
/-- `projSpaceHyperplaneGradedHom` sends $X_{k.\mathrm{castSucc}}$ to $X_k$. -/
@[simp] lemma projSpaceHyperplaneGradedHom_coord_castSucc (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) :
    projSpaceHyperplaneGradedHom R d (projSpaceCoord R (d + 1) k.castSucc) =
      projSpaceCoord R d k := by
  refine (SymmetricAlgebra.gradedMap_apply R _ _).trans <|
    (SymmetricAlgebra.map_apply_ι R _ _).trans <| congrArg (SymmetricAlgebra.ι R (Fin d → R)) ?_
  ext i
  change (Pi.single k.castSucc (1 : R) : Fin (d + 1) → R) i.castSucc =
    (Pi.single k (1 : R) : Fin d → R) i
  simp [Pi.single_apply, Fin.castSucc_inj]
/-- `projSpaceHyperplaneGradedHom` kills $X_d$. -/
@[simp] lemma projSpaceHyperplaneGradedHom_lastCoord (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceHyperplaneGradedHom R d (projSpaceLastCoord R d) = 0 := by
  refine (SymmetricAlgebra.gradedMap_apply R _ _).trans <|
    (SymmetricAlgebra.map_apply_ι R _ _).trans ?_
  have h0 : projSpaceHyperplaneLinearMap R d (Pi.single (Fin.last d) (1 : R)) = 0 := by
    ext i; change (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) i.castSucc = 0
    simp [Fin.castSucc_ne_last i]
  rw [h0, map_zero]
/-- `projSpaceHyperplaneGradedHom` is a left inverse to `projSpaceCoordInclGradedHom`. -/
@[simp] lemma projSpaceHyperplaneGradedHom_comp_coordIncl (R : Type u) [CommRing R] (d : ℕ) :
    (projSpaceHyperplaneGradedHom R d).comp (projSpaceCoordInclGradedHom R d) =
      GradedRingHom.id (projSpaceGrading R d) := by
  change (SymmetricAlgebra.gradedMap R (projSpaceHyperplaneLinearMap R d)).comp
      (SymmetricAlgebra.gradedMap R (projSpaceCoordInclLinearMap R d)) = _
  rw [SymmetricAlgebra.gradedMap_comp]
  have hid : (projSpaceHyperplaneLinearMap R d).comp (projSpaceCoordInclLinearMap R d) =
      LinearMap.id := LinearMap.ext fun v ↦ funext fun i ↦ by
    change Fin.snoc (α := fun _ ↦ R) v 0 i.castSucc = v i; simp
  rw [hid, SymmetricAlgebra.gradedMap_id]
/-- The punctured projective space $W = \mathbb{P}^d_R \setminus \{[0:\dots:0:1]\} =
\bigcup_{k < d} D_+(X_k)$ as an open subscheme of $\mathbb{P}^d_R$. -/
@[expose] def projSpacePuncturedOpen (R : Type u) [CommRing R] (d : ℕ) :
    (projSpaceScheme R (d + 1)).Opens :=
  ⨆ k : Fin d, Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc)
/-- The image of the hyperplane $\mathbb{P}^{d-1}_R \hookrightarrow \mathbb{P}^d_R$ equals the
complement of $D_+(X_d)$. -/
theorem range_projSpaceHyperplaneInclScheme (R : Type u) [CommRing R] (d : ℕ) :
    Set.range (projSpaceHyperplaneInclScheme R d) =
      (Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d) :
        Set (projSpaceScheme R (d + 1)))ᶜ := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let f := projSpaceHyperplaneGradedHom R d
  let hsurj := surjective_projSpaceHyperplaneGradedHom R d
  have hker : RingHom.ker f.toRingHom = Ideal.span {projSpaceLastCoord R d} := by
    let s : 𝒜 →+*ᵍ ℬ := projSpaceCoordInclGradedHom R d
    apply le_antisymm
    · intro p hp; rw [RingHom.mem_ker] at hp
      have hdiff : ∀ q : SymmetricAlgebra R (Fin (d + 1) → R),
          q - s (f q) ∈ Ideal.span {projSpaceLastCoord R d} := fun q ↦ by
        induction q using SymmetricAlgebra.induction with
        | algebraMap r =>
          have h1 : f (algebraMap R _ r) = algebraMap R _ r :=
            (SymmetricAlgebra.gradedMap_apply R _ _).trans (AlgHom.commutes _ _)
          have h2 : s (algebraMap R _ r) = algebraMap R _ r :=
            (SymmetricAlgebra.gradedMap_apply R _ _).trans (AlgHom.commutes _ _)
          rw [h1, h2, sub_self]; exact Ideal.zero_mem _
        | ι v =>
          have hv : v = Fin.snoc (fun i : Fin d ↦ v i.castSucc) 0 +
              v (Fin.last d) • Pi.single (Fin.last d) 1 := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          have hsf : s (f (SymmetricAlgebra.ι R _ v)) =
              SymmetricAlgebra.ι R _ (Fin.snoc (fun i : Fin d ↦ v i.castSucc) 0) :=
            (SymmetricAlgebra.gradedMap_apply R _ _).trans <|
              (congrArg (SymmetricAlgebra.map R _) ((SymmetricAlgebra.gradedMap_apply R _ _).trans
                (SymmetricAlgebra.map_apply_ι R _ _))).trans (SymmetricAlgebra.map_apply_ι R _ _)
          have hιv : SymmetricAlgebra.ι R _ v =
              SymmetricAlgebra.ι R _ (Fin.snoc (fun i : Fin d ↦ v i.castSucc) 0) +
                v (Fin.last d) • projSpaceLastCoord R d := by
            conv_lhs => rw [hv]
            rw [map_add, map_smul]; rfl
          rw [hsf, hιv, add_sub_cancel_left, Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        | add x y hx hy =>
          rw [map_add, map_add, show x + y - (s (f x) + s (f y)) = (x - s (f x)) + (y - s (f y)) by
            ring]
          exact Ideal.add_mem _ hx hy
        | mul x y hx hy =>
          rw [map_mul, map_mul, show x * y - s (f x) * s (f y) =
            (x - s (f x)) * y + s (f x) * (y - s (f y)) by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
      simpa [show f p = 0 from hp] using hdiff p
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact projSpaceHyperplaneGradedHom_lastCoord R d
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩ hx
    change projSpaceLastCoord R d ∉ (projSpaceHyperplaneInclScheme R d y).asHomogeneousIdeal at hx
    exact hx <| by
      change f (projSpaceLastCoord R d) ∈ y.asHomogeneousIdeal
      rw [projSpaceHyperplaneGradedHom_lastCoord]; exact zero_mem _
  · intro hx
    have hmem : projSpaceLastCoord R d ∈ x.asHomogeneousIdeal := by
      by_contra h; exact hx h
    let JH := x.asHomogeneousIdeal.map f
    have hker_le : RingHom.ker f.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
      rw [hker, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hcomap : Ideal.comap f.toRingHom JH.toIdeal = x.asHomogeneousIdeal.toIdeal :=
      (Ideal.comap_map_of_surjective f.toRingHom hsurj _).trans (sup_eq_left.mpr hker_le)
    have hP : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hJH_prime : JH.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker_le
    have hJH_not_irrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ JH := fun hirr ↦
      x.not_irrelevant_le <| by
        change (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ x.asHomogeneousIdeal.toIdeal
        rw [HomogeneousIdeal.toIdeal_irrelevant_le]; intro m hm p hp
        exact hcomap ▸ hirr (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hm (f.map_mem hp))
    exact ⟨⟨JH, hJH_prime, hJH_not_irrel⟩, ProjectiveSpectrum.ext <| HomogeneousIdeal.ext hcomap⟩
/-- The image of the hyperplane $\mathbb{P}^{d-1}_R$ lies inside the punctured open $W$. -/
theorem range_projSpaceHyperplaneInclScheme_subset_punctured (R : Type u) [CommRing R] (d : ℕ) :
    Set.range (projSpaceHyperplaneInclScheme R d) ⊆
      Set.range (projSpacePuncturedOpen R d).ι := by
  rw [Scheme.Opens.range_ι, range_projSpaceHyperplaneInclScheme]
  intro x hx
  have htop := iSup_projSpaceCoord_basicOpen R (d + 1)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j : Fin (d + 1),
      Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) j) by
    rw [htop]; trivial)
  refine Fin.lastCases (fun hlast ↦ False.elim (hx hlast)) (fun k hk ↦ ?_) j hj
  exact Opens.mem_iSup.mpr ⟨k, hk⟩
/-- Closed immersion $i_W : \mathbb{P}^{d-1}_R \hookrightarrow W$ of the hyperplane into the
punctured projective space $W$. -/
@[expose] def projSpaceHyperplaneToPunctured (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceScheme R d ⟶ (projSpacePuncturedOpen R d).toScheme :=
  IsOpenImmersion.lift (projSpacePuncturedOpen R d).ι (projSpaceHyperplaneInclScheme R d)
    (range_projSpaceHyperplaneInclScheme_subset_punctured R d)
/-- Composing $i_W$ with $W \hookrightarrow \mathbb{P}^d_R$ recovers the hyperplane immersion. -/
@[reassoc (attr := simp)] lemma projSpaceHyperplaneToPunctured_comp_ι (R : Type u) [CommRing R]
    (d : ℕ) :
    projSpaceHyperplaneToPunctured R d ≫ (projSpacePuncturedOpen R d).ι =
      projSpaceHyperplaneInclScheme R d :=
  IsOpenImmersion.lift_fac _ _ _
/-- The square relating $i_W : \mathbb{P}^{d-1}_R \hookrightarrow W$ and
$\mathbb{P}^{d-1}_R \hookrightarrow \mathbb{P}^d_R$ is Cartesian. -/
theorem isPullback_projSpaceHyperplaneToPunctured (R : Type u) [CommRing R] (d : ℕ) :
    IsPullback (projSpaceHyperplaneToPunctured R d) (𝟙 (projSpaceScheme R d))
      (projSpacePuncturedOpen R d).ι (projSpaceHyperplaneInclScheme R d) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by rw [Category.id_comp]; exact IsOpenImmersion.lift_fac _ _ _) (fun s ↦ s.snd)
    (fun s ↦ (cancel_mono (projSpacePuncturedOpen R d).ι).mp <| by
      rw [Category.assoc]
      change s.snd ≫ projSpaceHyperplaneToPunctured R d ≫ (projSpacePuncturedOpen R d).ι = _
      rw [projSpaceHyperplaneToPunctured_comp_ι]; exact s.condition.symm)
    (fun _ ↦ Category.comp_id _) (fun _ _ _ hm2 ↦ hm2.trans (Category.comp_id _).symm))
/-- $i_W : \mathbb{P}^{d-1}_R \hookrightarrow W$ is a closed immersion. -/
instance instIsClosedImmersionProjSpaceHyperplaneToPunctured (R : Type u) [CommRing R] (d : ℕ) :
    IsClosedImmersion (projSpaceHyperplaneToPunctured R d) :=
  MorphismProperty.of_isPullback (isPullback_projSpaceHyperplaneToPunctured R d).flip inferInstance
/-- The canonical étale excision square for $\mathbb{P}^{d-1}_R \hookrightarrow W \hookrightarrow
\mathbb{P}^d_R$. -/
@[expose] def projSpacePuncturedExcisionSquare (R : Type u) [CommRing R] (d : ℕ) :
    EtaleExcisionSquare (projSpaceScheme R (d + 1)) where
  Z := projSpaceScheme R d
  i := projSpaceHyperplaneInclScheme R d
  W := (projSpacePuncturedOpen R d).toScheme
  f := (projSpacePuncturedOpen R d).ι
  Z' := projSpaceScheme R d
  i' := projSpaceHyperplaneToPunctured R d
  g := 𝟙 (projSpaceScheme R d)
  isPullback := isPullback_projSpaceHyperplaneToPunctured R d
/-- The open complement of the excision square is $D_+(X_d) \subseteq \mathbb{P}^d_R$. -/
@[simp] lemma projSpacePuncturedExcisionSquare_openCompl (R : Type u) [CommRing R] (d : ℕ) :
    (projSpacePuncturedExcisionSquare R d).openCompl =
      Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d) := by
  apply Opens.ext; change (Set.range (projSpaceHyperplaneInclScheme R d))ᶜ = _
  rw [range_projSpaceHyperplaneInclScheme, compl_compl]
/-- The chart ring map $(\mathrm{Sym}_R(R^d))_{(X_k)} \to (\mathrm{Sym}_R(R^{d+1}))_{(X_k)}$
induced by `projSpaceCoordInclGradedHom`. -/
@[expose] def projSpacePuncturedChartRingHom (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    Away (projSpaceGrading R d) (projSpaceCoord R d k) →+*
      Away (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) :=
  HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) <| by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by rw [map_pow, projSpaceCoordInclGradedHom_coord]⟩
/-- Standard affine chart $D_+(X_k) \hookrightarrow W$ ($k < d$) of punctured projective space. -/
@[expose] def projSpacePuncturedChartIncl (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    Spec (.of (Away (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc))) ⟶
      (projSpacePuncturedOpen R d).toScheme :=
  IsOpenImmersion.lift (projSpacePuncturedOpen R d).ι
    (Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc)
      (projSpaceCoord_mem R (d + 1) k.castSucc) one_pos) <| by
    rw [Scheme.Opens.range_ι]
    change (Proj.awayι _ _ _ _).opensRange.1 ⊆ (projSpacePuncturedOpen R d).1
    rw [Proj.opensRange_awayι]; exact (le_iSup _ k : _ ≤ projSpacePuncturedOpen R d)
@[reassoc (attr := simp)] lemma projSpacePuncturedChartIncl_comp_ι (R : Type u) [CommRing R]
    (d : ℕ) (k : Fin d) :
    projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι =
      Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc)
        (projSpaceCoord_mem R (d + 1) k.castSucc) one_pos :=
  IsOpenImmersion.lift_fac _ _ _
instance instIsOpenImmersionProjSpacePuncturedChartIncl (R : Type u) [CommRing R]
    (d : ℕ) (k : Fin d) : IsOpenImmersion (projSpacePuncturedChartIncl R d k) := by
  have : IsOpenImmersion (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) := by
    rw [projSpacePuncturedChartIncl_comp_ι]; infer_instance
  exact IsOpenImmersion.of_comp (projSpacePuncturedChartIncl R d k) (projSpacePuncturedOpen R d).ι
/-- Standard affine open cover of $W = \mathbb{P}^d_R \setminus \{[0:\dots:0:1]\}$ by the charts
$D_+(X_k)$ ($k < d$). -/
@[expose] def projSpacePuncturedOpenCover (R : Type u) [CommRing R] (d : ℕ) :
    (projSpacePuncturedOpen R d).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers (Fin d)
    (fun k ↦ Spec (.of (Away (projSpaceGrading R (d + 1))
      (projSpaceCoord R (d + 1) k.castSucc))))
    (fun k ↦ projSpacePuncturedChartIncl R d k) <| fun w ↦ by
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp w.2
      obtain ⟨z, hz⟩ : w.1 ∈ (Proj.awayι (projSpaceGrading R (d + 1))
          (projSpaceCoord R (d + 1) k.castSucc)
          (projSpaceCoord_mem R (d + 1) k.castSucc) one_pos).opensRange := by
        rw [Proj.opensRange_awayι]; exact hk
      refine ⟨k, z, Subtype.ext ?_⟩
      change (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) z = w.1
      rw [projSpacePuncturedChartIncl_comp_ι]; exact hz
/-- The punctured linear projection $\pi_p : W \to \mathbb{P}^{d-1}_R$ glued from the affine chart
projections $D_+(X_k) \to D_+(Y_k)$. -/
@[expose] def projSpacePuncturedProj (R : Type u) [CommRing R] (d : ℕ) :
    (projSpacePuncturedOpen R d).toScheme ⟶ projSpaceScheme R d :=
  (projSpacePuncturedOpenCover R d).glueMorphisms
    (fun k ↦ Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)) ≫
      Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k) (projSpaceCoord_mem R d k) one_pos)
    fun (k l : Fin d) ↦ by
      let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
      let Xk := projSpaceCoord R (d + 1) k.castSucc; let Xl := projSpaceCoord R (d + 1) l.castSucc
      let Yk := projSpaceCoord R d k; let Yl := projSpaceCoord R d l
      let hkB := projSpaceCoord_mem R (d + 1) k.castSucc
      let hlB := projSpaceCoord_mem R (d + 1) l.castSucc
      let hkA := projSpaceCoord_mem R d k; let hlA := projSpaceCoord_mem R d l
      let fW (j : Fin d) := projSpacePuncturedChartIncl R d j
      have hcomp (j : Fin d) : fW j ≫ (projSpacePuncturedOpen R d).ι =
          Proj.awayι ℬ (projSpaceCoord R (d + 1) j.castSucc)
            (projSpaceCoord_mem R (d + 1) j.castSucc) one_pos :=
        projSpacePuncturedChartIncl_comp_ι R d j
      have hpbW : IsPullback (pullback.fst (fW k) (fW l)) (pullback.snd (fW k) (fW l))
          (Proj.awayι ℬ Xk hkB one_pos) (Proj.awayι ℬ Xl hlB one_pos) :=
        IsPullback.of_isLimit (PullbackCone.IsLimit.mk
          (by rw [← hcomp k, ← hcomp l, ← Category.assoc, ← Category.assoc, pullback.condition])
          (fun s ↦ pullback.lift s.fst s.snd ((cancel_mono (projSpacePuncturedOpen R d).ι).mp (by
            rw [Category.assoc, Category.assoc, hcomp k, hcomp l]; exact s.condition)))
          (fun _ ↦ pullback.lift_fst ..) (fun _ ↦ pullback.lift_snd ..)
          (fun s m hm1 hm2 ↦ pullback.hom_ext (hm1.trans (pullback.lift_fst ..).symm)
            (hm2.trans (pullback.lift_snd ..).symm)))
      let eIso : Spec (.of (Away ℬ (Xk * Xl))) ≅ pullback (fW k) (fW l) :=
        (Proj.pullbackAwayιIso ℬ hkB one_pos hlB one_pos rfl).symm ≪≫ hpbW.isoPullback.symm
      change pullback.fst (fW k) (fW l) ≫ _ = pullback.snd (fW k) (fW l) ≫ _
      rw [← cancel_epi eIso.hom]
      let gKL : Away 𝒜 (Yk * Yl) →+* Away ℬ (Xk * Xl) :=
        HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) <| by
          rintro _ ⟨m, rfl⟩
          exact ⟨m, by
            dsimp only [Yk, Yl, Xk, Xl]
            rw [map_pow, map_mul, projSpaceCoordInclGradedHom_coord,
              projSpaceCoordInclGradedHom_coord]⟩
      have hfst : eIso.hom ≫ pullback.fst (fW k) (fW l) =
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ hlB rfl)) := by
        simp only [eIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
          IsPullback.isoPullback_inv_fst]
        exact Proj.pullbackAwayιIso_inv_fst ℬ hkB one_pos hlB one_pos rfl
      have hsnd : eIso.hom ≫ pullback.snd (fW k) (fW l) =
          Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.awayMap ℬ hkB (mul_comm Xk Xl))) := by
        simp only [eIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
          IsPullback.isoPullback_inv_snd]
        exact Proj.pullbackAwayιIso_inv_snd ℬ hkB one_pos hlB one_pos rfl
      have hmap (k₁ k₂ : Fin d)
          (hY : projSpaceCoord R d k₁ * projSpaceCoord R d k₂ = Yk * Yl)
          (hX : projSpaceCoord R (d + 1) k₁.castSucc *
              projSpaceCoord R (d + 1) k₂.castSucc = Xk * Xl) :
          (HomogeneousLocalization.awayMap ℬ
                (projSpaceCoord_mem R (d + 1) k₂.castSucc) hX.symm).comp
              (projSpacePuncturedChartRingHom R d k₁) =
            gKL.comp (HomogeneousLocalization.awayMap 𝒜 (projSpaceCoord_mem R d k₂) hY.symm) := by
        have h1_mem := projSpaceCoord_mem R d k₁; have h2_mem := projSpaceCoord_mem R d k₂
        have h1B := projSpaceCoord_mem R (d + 1) k₁.castSucc
        have h2B := projSpaceCoord_mem R (d + 1) k₂.castSucc
        ext z; obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 h1_mem z
        have hc1 : projSpacePuncturedChartRingHom R d k₁ (Away.mk 𝒜 h1_mem m a ha) =
            Away.mk ℬ h1B m (projSpaceCoordInclGradedHom R d a)
              ((projSpaceCoordInclGradedHom R d).map_mem ha) := by
          apply HomogeneousLocalization.val_injective
          change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
            (HomogeneousLocalization.mk _)).val = _
          rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
          exact congrArg (Localization.mk _)
            (Subtype.ext (by simp [projSpaceCoordInclGradedHom_coord]))
        have hc2 : HomogeneousLocalization.awayMap 𝒜 h2_mem hY.symm (Away.mk 𝒜 h1_mem m a ha) =
            Away.mk 𝒜 (SetLike.mul_mem_graded hkA hlA) m (a * projSpaceCoord R d k₂ ^ m)
              (by simpa [smul_add, add_smul, mul_two] using
                (SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m h2_mem))) := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.awayMap_mk, Away.val_mk]
        have hc3 : HomogeneousLocalization.awayMap ℬ h2B hX.symm
              (Away.mk ℬ h1B m (projSpaceCoordInclGradedHom R d a)
                ((projSpaceCoordInclGradedHom R d).map_mem ha)) =
            Away.mk ℬ (SetLike.mul_mem_graded hkB hlB) m
              (projSpaceCoordInclGradedHom R d a * projSpaceCoord R (d + 1) k₂.castSucc ^ m)
              (by simpa [smul_add, add_smul, mul_two] using (SetLike.mul_mem_graded
                ((projSpaceCoordInclGradedHom R d).map_mem ha)
                (SetLike.pow_mem_graded m h2B))) := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.awayMap_mk, Away.val_mk]
        change (HomogeneousLocalization.awayMap ℬ h2B hX.symm
            (projSpacePuncturedChartRingHom R d k₁ (Away.mk 𝒜 h1_mem m a ha))).val =
          (gKL (HomogeneousLocalization.awayMap 𝒜 h2_mem hY.symm (Away.mk 𝒜 h1_mem m a ha))).val
        rw [hc1, hc2, hc3, Away.val_mk]
        change _ = (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
          (HomogeneousLocalization.mk _)).val
        rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
        dsimp only
        exact congrArg₂ Localization.mk
          (by rw [map_mul, map_pow, projSpaceCoordInclGradedHom_coord])
          (Subtype.ext (by simp [projSpaceCoordInclGradedHom_coord]))
      have hL : eIso.hom ≫ pullback.fst (fW k) (fW l) ≫
            Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)) ≫
            Proj.awayι 𝒜 Yk hkA one_pos =
          Spec.map (CommRingCat.ofHom gKL) ≫
            Proj.awayι 𝒜 (Yk * Yl) (SetLike.mul_mem_graded hkA hlA) (by omega) := by
        rw [← Category.assoc, hfst, ← Category.assoc (Spec.map _), ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hmap k l rfl rfl,
          CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]
      have hR : eIso.hom ≫ pullback.snd (fW k) (fW l) ≫
            Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d l)) ≫
            Proj.awayι 𝒜 Yl hlA one_pos =
          Spec.map (CommRingCat.ofHom gKL) ≫
            Proj.awayι 𝒜 (Yk * Yl) (SetLike.mul_mem_graded hkA hlA) (by omega) := by
        rw [← Category.assoc, hsnd, ← Category.assoc (Spec.map _), ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hmap l k (mul_comm Yl Yk) (mul_comm Xl Xk),
          CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]
      exact hL.trans hR.symm
/-- On each chart $D_+(X_k)$ of $W$, `projSpacePuncturedProj` is the affine projection
$D_+(X_k) \to D_+(Y_k) \hookrightarrow \mathbb{P}^{d-1}_R$. -/
@[reassoc (attr := simp)] lemma projSpacePuncturedChartIncl_comp_proj (R : Type u) [CommRing R]
    (d : ℕ) (k : Fin d) :
    projSpacePuncturedChartIncl R d k ≫ projSpacePuncturedProj R d =
      Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos :=
  (projSpacePuncturedOpenCover R d).ι_glueMorphisms _ _ k
private lemma awayι_comp_projMap_eq {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) {b : B} (hb : b ∈ ℬ m) (hab : f a = b) :
    Proj.awayι ℬ b hb hm ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f (by
        rintro _ ⟨r, rfl⟩; exact ⟨r, by rw [map_pow, hab]⟩) : Away 𝒜 a →+* Away ℬ b)) ≫
      Proj.awayι 𝒜 a ha hm := by
  subst hab; exact Proj.awayι_comp_map f hf hm a ha
/-- The hyperplane immersion $i_W : \mathbb{P}^{d-1}_R \hookrightarrow W$ is a section of
$\pi_p : W \to \mathbb{P}^{d-1}_R$. -/
@[reassoc (attr := simp)] theorem projSpaceHyperplaneToPunctured_comp_proj (R : Type u)
    [CommRing R] (d : ℕ) :
    projSpaceHyperplaneToPunctured R d ≫ projSpacePuncturedProj R d = 𝟙 (projSpaceScheme R d) := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let covH : (projSpaceScheme R d).OpenCover := Scheme.Cover.mkOfCovers (Fin d)
    (fun k ↦ Spec (.of (Away 𝒜 (projSpaceCoord R d k))))
    (fun k ↦ Proj.awayι 𝒜 (projSpaceCoord R d k) (projSpaceCoord_mem R d k) one_pos) fun x ↦ by
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ k : Fin d,
          Proj.basicOpen 𝒜 (projSpaceCoord R d k) by
        rw [iSup_projSpaceCoord_basicOpen]; trivial)
      obtain ⟨z, hz⟩ : x ∈ Set.range (Proj.awayι 𝒜 (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos) := by
        change x ∈ (Proj.awayι _ _ _ _).opensRange; rw [Proj.opensRange_awayι]; exact hk
      exact ⟨k, z, hz⟩
  refine covH.hom_ext _ _ fun (k : Fin d) ↦ ?_
  let fH := projSpaceHyperplaneGradedHom R d
  have hEq : fH (projSpaceCoord R (d + 1) k.castSucc) = projSpaceCoord R d k :=
    projSpaceHyperplaneGradedHom_coord_castSucc R d k
  let hMap : Away ℬ (projSpaceCoord R (d + 1) k.castSucc) →+* Away 𝒜 (projSpaceCoord R d k) :=
    HomogeneousLocalization.map fH <| by
      rintro _ ⟨m, rfl⟩; exact ⟨m, by rw [map_pow, hEq]⟩
  have hchart : Proj.awayι 𝒜 (projSpaceCoord R d k) (projSpaceCoord_mem R d k) one_pos ≫
        projSpaceHyperplaneToPunctured R d =
      Spec.map (CommRingCat.ofHom hMap) ≫ projSpacePuncturedChartIncl R d k := by
    apply (cancel_mono (projSpacePuncturedOpen R d).ι).mp
    rw [Category.assoc, projSpaceHyperplaneToPunctured_comp_ι, Category.assoc,
      projSpacePuncturedChartIncl_comp_ι]
    exact awayι_comp_projMap_eq fH (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_projSpaceHyperplaneGradedHom R d)) one_pos
      (projSpaceCoord_mem R (d + 1) k.castSucc) (projSpaceCoord_mem R d k) hEq
  change Proj.awayι 𝒜 (projSpaceCoord R d k) _ one_pos ≫
      (projSpaceHyperplaneToPunctured R d ≫ projSpacePuncturedProj R d) =
    Proj.awayι 𝒜 (projSpaceCoord R d k) _ one_pos ≫ 𝟙 _
  rw [← Category.assoc, hchart, Category.assoc, projSpacePuncturedChartIncl_comp_proj,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : hMap.comp (projSpacePuncturedChartRingHom R d k) = RingHom.id _ := by
    refine RingHom.ext fun z ↦ ?_; obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
    apply HomogeneousLocalization.val_injective
    have hnum : fH (projSpaceCoordInclGradedHom R d c.num.1) = c.num.1 := by
      change ((projSpaceHyperplaneGradedHom R d).comp (projSpaceCoordInclGradedHom R d))
        c.num.1 = c.num.1
      rw [projSpaceHyperplaneGradedHom_comp_coordIncl]; rfl
    have hden : fH (projSpaceCoordInclGradedHom R d c.den.1) = c.den.1 := by
      change ((projSpaceHyperplaneGradedHom R d).comp (projSpaceCoordInclGradedHom R d))
        c.den.1 = c.den.1
      rw [projSpaceHyperplaneGradedHom_comp_coordIncl]; rfl
    exact congrArg₂ Localization.mk hnum (Subtype.ext hden)
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
/-- The preimage of $D_+(Y_k)$ under $\pi_p : W \to \mathbb{P}^{d-1}_R$ is $D_+(X_k)$ in $W$. -/
theorem projSpacePuncturedProj_preimage_basicOpen (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    projSpacePuncturedProj R d ⁻¹ᵁ Proj.basicOpen (projSpaceGrading R d) (projSpaceCoord R d k) =
      (projSpacePuncturedOpen R d).ι ⁻¹ᵁ
        Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let Yk := projSpaceCoord R d k; let Xk := projSpaceCoord R (d + 1) k.castSucc
  apply Opens.ext; ext w
  obtain ⟨(l : Fin d), z, rfl⟩ := (projSpacePuncturedOpenCover R d).exists_eq w
  let Yl := projSpaceCoord R d l; let Xl := projSpaceCoord R (d + 1) l.castSucc
  have hL : (projSpacePuncturedOpenCover R d).f l z ∈
      projSpacePuncturedProj R d ⁻¹ᵁ Proj.basicOpen 𝒜 Yk ↔
      z ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (projSpaceCoord_mem R (d + 1) l.castSucc) (projSpaceCoord_mem R (d + 1) k.castSucc)) := by
    have hcomp := projSpacePuncturedChartIncl_comp_proj R d l
    have hpre : Proj.awayι 𝒜 Yl (projSpaceCoord_mem R d l) one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 Yk =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (projSpaceCoord_mem R d l) (projSpaceCoord_mem R d k)) :=
      Proj.awayι_preimage_basicOpen 𝒜 (projSpaceCoord_mem R d l) one_pos
        (projSpaceCoord_mem R d k) one_pos
    change z ∈ (projSpacePuncturedChartIncl R d l ≫ projSpacePuncturedProj R d) ⁻¹ᵁ
      Proj.basicOpen 𝒜 Yk ↔ _
    rw [hcomp]
    change z ∈ Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d l)) ⁻¹ᵁ
      (Proj.awayι 𝒜 Yl (projSpaceCoord_mem R d l) one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ↔ _
    rw [hpre]
    have helem : projSpacePuncturedChartRingHom R d l (Away.isLocalizationElem
          (projSpaceCoord_mem R d l) (projSpaceCoord_mem R d k)) =
        Away.isLocalizationElem (projSpaceCoord_mem R (d + 1) l.castSucc)
          (projSpaceCoord_mem R (d + 1) k.castSucc) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
        (HomogeneousLocalization.mk _)).val = _
      rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
      simp [projSpaceCoordInclGradedHom_coord]
    change projSpacePuncturedChartRingHom R d l (Away.isLocalizationElem
        (projSpaceCoord_mem R d l) (projSpaceCoord_mem R d k)) ∉ z.asIdeal ↔
      Away.isLocalizationElem (projSpaceCoord_mem R (d + 1) l.castSucc)
        (projSpaceCoord_mem R (d + 1) k.castSucc) ∉ z.asIdeal
    rw [helem]
  have hR : (projSpacePuncturedOpenCover R d).f l z ∈
      (projSpacePuncturedOpen R d).ι ⁻¹ᵁ Proj.basicOpen ℬ Xk ↔
      z ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (projSpaceCoord_mem R (d + 1) l.castSucc) (projSpaceCoord_mem R (d + 1) k.castSucc)) := by
    have hpre : Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) l.castSucc)
          (projSpaceCoord_mem R (d + 1) l.castSucc) one_pos ⁻¹ᵁ
          Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (projSpaceCoord_mem R (d + 1) l.castSucc) (projSpaceCoord_mem R (d + 1) k.castSucc)) :=
      Proj.awayι_preimage_basicOpen (projSpaceGrading R (d + 1))
        (projSpaceCoord_mem R (d + 1) l.castSucc) one_pos
        (projSpaceCoord_mem R (d + 1) k.castSucc) one_pos
    change z ∈ ((projSpacePuncturedOpenCover R d).f l ≫ (projSpacePuncturedOpen R d).ι) ⁻¹ᵁ
      Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) ↔ _
    rw [show (projSpacePuncturedOpenCover R d).f l ≫ (projSpacePuncturedOpen R d).ι =
        Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) l.castSucc)
          (projSpaceCoord_mem R (d + 1) l.castSucc) one_pos from
      projSpacePuncturedChartIncl_comp_ι R d l]
    exact Iff.of_eq (congrArg (fun U : (Spec (.of _)).Opens ↦ z ∈ U) hpre)
  exact hL.trans hR.symm
private lemma awayMk_add {R : Type u} [CommRing R] {N : ℕ} {k : Fin N} {m : ℕ}
    {a b : SymmetricAlgebra R (Fin N → R)}
    (ha : a ∈ projSpaceGrading R N (m • 1)) (hb : b ∈ projSpaceGrading R N (m • 1)) :
    Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) m (a + b) (add_mem ha hb) =
      Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) m a ha +
        Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) m b hb := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_add, Away.val_mk, ← Localization.add_mk_self]
private lemma awayMk_mul {R : Type u} [CommRing R] {N : ℕ} {k : Fin N} {m₁ m₂ : ℕ}
    {a b : SymmetricAlgebra R (Fin N → R)}
    (ha : a ∈ projSpaceGrading R N (m₁ • 1)) (hb : b ∈ projSpaceGrading R N (m₂ • 1)) :
    Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) (m₁ + m₂) (a * b)
        (by simpa [add_smul] using SetLike.mul_mem_graded ha hb) =
      Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) m₁ a ha *
        Away.mk (projSpaceGrading R N) (projSpaceCoord_mem R N k) m₂ b hb := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, Away.val_mk, Localization.mk_mul]
  congr 1; ext; simp [pow_add]
/-- Auxiliary $R$-algebra hom $\mathrm{Sym}_R(R^{d+1}) \to (\mathrm{Sym}_R(R^d))_{(Y_k)}[T]$
sending $X_j \mapsto Y_j/Y_k$ ($j < d$) and $X_d \mapsto T$. -/
@[expose] def projSpacePuncturedChartAlgHom (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    SymmetricAlgebra R (Fin (d + 1) → R) →ₐ[R]
      (Away (projSpaceGrading R d) (projSpaceCoord R d k))[X] :=
  let 𝒜 := projSpaceGrading R d; let Ak := Away 𝒜 (projSpaceCoord R d k)
  have hιA (u : Fin d → R) : SymmetricAlgebra.ι R (Fin d → R) u ∈ 𝒜 (1 • 1) := by
    rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
  SymmetricAlgebra.lift (R := R)
    { toFun := fun v ↦ Polynomial.C (Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
          (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ v j.castSucc)) (hιA _)) +
        Polynomial.C (algebraMap R Ak (v (Fin.last d))) * Polynomial.X
      map_add' := fun v w ↦ by
        have hadd : Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
              (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ (v + w) j.castSucc)) (hιA _) =
            Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
              (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ v j.castSucc)) (hιA _) +
            Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
              (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ w j.castSucc)) (hιA _) := by
          rw [← awayMk_add (k := k) (m := 1) (hιA _) (hιA _)]
          apply HomogeneousLocalization.val_injective
          rw [Away.val_mk, Away.val_mk, ← map_add]; rfl
        rw [hadd, Pi.add_apply, map_add, map_add, map_add, add_mul]; ring
      map_smul' := fun r v ↦ by
        have hsmul : Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
              (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ (r • v) j.castSucc)) (hιA _) =
            algebraMap R Ak r * Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
              (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ v j.castSucc)) (hιA _) := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk,
            HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
            HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
          change Localization.mk (SymmetricAlgebra.ι R (Fin d → R)
            (r • fun j : Fin d ↦ v j.castSucc)) _ = _
          rw [map_smul, Algebra.smul_def]
        rw [hsmul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_mul,
          Algebra.smul_def, IsScalarTower.algebraMap_apply R Ak Ak[X], Polynomial.algebraMap_eq,
          mul_add, map_mul Polynomial.C, mul_assoc] }
private lemma projSpacePuncturedChartAlgHom_ι (R : Type u) [CommRing R] (d : ℕ) (k : Fin d)
    (v : Fin (d + 1) → R) :
    projSpacePuncturedChartAlgHom R d k (SymmetricAlgebra.ι R (Fin (d + 1) → R) v) =
      Polynomial.C (Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) 1
        (SymmetricAlgebra.ι R (Fin d → R) (fun j ↦ v j.castSucc))
        (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _)) +
      Polynomial.C (algebraMap R _ (v (Fin.last d))) * Polynomial.X :=
  SymmetricAlgebra.lift_ι_apply _ v
lemma projSpacePuncturedChartAlgHom_coord_castSucc (R : Type u) [CommRing R] (d : ℕ)
    (k j : Fin d) :
    projSpacePuncturedChartAlgHom R d k (projSpaceCoord R (d + 1) j.castSucc) =
      Polynomial.C (Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) 1
        (projSpaceCoord R d j) (by rw [one_smul]; exact projSpaceCoord_mem R d j)) := by
  change projSpacePuncturedChartAlgHom R d k
      (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single j.castSucc 1)) = _
  rw [projSpacePuncturedChartAlgHom_ι,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, map_zero, map_zero, zero_mul, add_zero]
  congr 1; apply HomogeneousLocalization.val_injective; rw [Away.val_mk, Away.val_mk]
  exact congrArg (fun x ↦ Localization.mk x
      (⟨projSpaceCoord R d k ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (projSpaceCoord R d k)))
    (congrArg (SymmetricAlgebra.ι R (Fin d → R)) (funext fun i ↦ by
      simp [Pi.single_apply, Fin.castSucc_inj]))
lemma projSpacePuncturedChartAlgHom_coord_self (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) :
    projSpacePuncturedChartAlgHom R d k (projSpaceCoord R (d + 1) k.castSucc) = 1 := by
  rw [projSpacePuncturedChartAlgHom_coord_castSucc, show Away.mk (projSpaceGrading R d)
      (projSpaceCoord_mem R d k) 1 (projSpaceCoord R d k)
      (by rw [one_smul]; exact projSpaceCoord_mem R d k) = 1 from by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, pow_one, HomogeneousLocalization.val_one]
    exact Localization.mk_self (⟨projSpaceCoord R d k, ⟨1, pow_one _⟩⟩ :
      Submonoid.powers (projSpaceCoord R d k)), map_one]
lemma projSpacePuncturedChartAlgHom_lastCoord (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) :
    projSpacePuncturedChartAlgHom R d k (projSpaceLastCoord R d) = Polynomial.X := by
  change projSpacePuncturedChartAlgHom R d k
      (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single (Fin.last d) 1)) = _
  rw [projSpacePuncturedChartAlgHom_ι]
  have h0 : (fun j : Fin d ↦ (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) j.castSucc) =
      (0 : Fin d → R) := funext fun j ↦ by simp
  have h0mk : Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) 1
      (SymmetricAlgebra.ι R (Fin d → R) (fun j : Fin d ↦
        (Pi.single (Fin.last d) (1 : R) : Fin (d + 1) → R) j.castSucc))
      (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _) = 0 := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, h0, map_zero, Localization.mk_zero, HomogeneousLocalization.val_zero]
  rw [h0mk, map_zero, zero_add, Pi.single_eq_same, map_one, map_one, one_mul]
lemma projSpacePuncturedChartAlgHom_coordIncl_mem (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) {r : ℕ} {x : SymmetricAlgebra R (Fin d → R)}
    (hx : x ∈ projSpaceGrading R d r) :
    projSpacePuncturedChartAlgHom R d k (projSpaceCoordInclGradedHom R d x) =
      Polynomial.C (Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) r x
        (by simpa using hx)) := by
  let 𝒜 := projSpaceGrading R d; let Yk := projSpaceCoord R d k
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    have h0 : projSpaceCoordInclGradedHom R d (algebraMap R _ c) = algebraMap R _ c :=
      (SymmetricAlgebra.gradedMap_apply R _ _).trans (AlgHom.commutes _ _)
    rw [h0, AlgHom.commutes, IsScalarTower.algebraMap_apply R (Away 𝒜 Yk) (Away 𝒜 Yk)[X],
      Polynomial.algebraMap_eq]
    congr 1; apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
      HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap]
    have h1 : (⟨Yk ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers Yk) = 1 := Subtype.ext (pow_zero Yk)
    exact ((congrArg (Localization.mk _) h1).trans (Localization.mk_one_eq_algebraMap _)).symm
  | add u v _ _ _ ihu ihv => rw [map_add, map_add, ihu, ihv, ← map_add, ← awayMk_add]
  | mem_mul u hu n v hv ihv =>
    obtain ⟨w, rfl⟩ := hu
    rw [map_mul, map_mul, ihv]
    have hιw : SymmetricAlgebra.ι R (Fin d → R) w ∈ 𝒜 (1 • 1) := by
      rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
    have hw : projSpacePuncturedChartAlgHom R d k
          (projSpaceCoordInclGradedHom R d (SymmetricAlgebra.ι R (Fin d → R) w)) =
        Polynomial.C (Away.mk 𝒜 (projSpaceCoord_mem R d k) 1
          (SymmetricAlgebra.ι R (Fin d → R) w) hιw) := by
      rw [show projSpaceCoordInclGradedHom R d (SymmetricAlgebra.ι R (Fin d → R) w) =
          SymmetricAlgebra.ι R (Fin (d + 1) → R) (Fin.snoc w 0) from
        (SymmetricAlgebra.gradedMap_apply R _ _).trans (SymmetricAlgebra.map_apply_ι R _ _),
        projSpacePuncturedChartAlgHom_ι, Fin.snoc_last, map_zero, map_zero, zero_mul, add_zero]
      congr 1; apply HomogeneousLocalization.val_injective; rw [Away.val_mk, Away.val_mk]
      exact congrArg (fun a ↦ Localization.mk a (⟨Yk ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers Yk))
        (congrArg (SymmetricAlgebra.ι R (Fin d → R)) (funext fun j ↦ Fin.snoc_castSucc ..))
    rw [hw, ← map_mul]; congr 1
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_mul]
    exact congrArg (Localization.mk _) (Subtype.ext (by
      change Yk ^ 1 * Yk ^ n = Yk ^ (n + 1); rw [pow_one, ← pow_succ']))
/-- Polynomial-ring trivialization $(\mathrm{Sym}_R(R^{d+1}))_{(X_k)} \simeq
(\mathrm{Sym}_R(R^d))_{(Y_k)}[T]$ sending $X_d / X_k \mapsto T$. -/
@[expose] def projSpacePuncturedChartRingEquiv (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    Away (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) ≃+*
      (Away (projSpaceGrading R d) (projSpaceCoord R d k))[X] :=
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let Xk := projSpaceCoord R (d + 1) k.castSucc; let Xd := projSpaceLastCoord R d
  let Ak := Away 𝒜 (projSpaceCoord R d k); let Bk := Away ℬ Xk
  let iMap : Ak →+* Bk := projSpacePuncturedChartRingHom R d k
  let tElem : Bk := Away.mk ℬ (projSpaceCoord_mem R (d + 1) k.castSucc) 1 Xd
    (by rw [one_smul]; exact projSpaceLastCoord_mem R d)
  let φ := projSpacePuncturedChartAlgHom R d k
  have hu : IsUnit (φ.toRingHom Xk) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, projSpacePuncturedChartAlgHom_coord_self]
    exact isUnit_one
  have hu_eq : hu.unit = 1 := Units.ext (projSpacePuncturedChartAlgHom_coord_self R d k)
  let toFun : Bk →+* Ak[X] := Away.lift ℬ φ.toRingHom hu
  let invFun : Ak[X] →+* Bk := Polynomial.eval₂RingHom iMap tElem
  have hto_iMap (z : Ak) : toFun (iMap z) = Polynomial.C z := by
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (projSpaceCoord_mem R d k) z
    have hiMap : iMap (Away.mk 𝒜 (projSpaceCoord_mem R d k) m a ha) =
        Away.mk ℬ (projSpaceCoord_mem R (d + 1) k.castSucc) m
          (projSpaceCoordInclGradedHom R d a)
          ((projSpaceCoordInclGradedHom R d).map_mem ha) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
        (HomogeneousLocalization.mk _)).val = _
      rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
      exact congrArg (Localization.mk _)
        (Subtype.ext (by simp [projSpaceCoordInclGradedHom_coord]))
    rw [hiMap]; dsimp only [toFun]; rw [Away.lift_mk, hu_eq]
    have hstep := projSpacePuncturedChartAlgHom_coordIncl_mem R d k (by simpa using ha)
    change φ (projSpaceCoordInclGradedHom R d a) * _ = _
    rw [hstep]; simp; rfl
  have hto_t : toFun tElem = Polynomial.X := by
    dsimp only [toFun, tElem]; rw [Away.lift_mk, hu_eq]
    change φ Xd * _ = _
    rw [projSpacePuncturedChartAlgHom_lastCoord]; simp
  have hinvC (x : Ak) : invFun (Polynomial.C x) = iMap x := Polynomial.eval₂_C ..
  have hinvX : invFun Polynomial.X = tElem := Polynomial.eval₂_X ..
  have hRight : Function.RightInverse invFun toFun := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
    | monomial m a =>
      simp only [invFun, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul,
        map_pow, hto_iMap, hto_t, Polynomial.C_mul_X_pow_eq_monomial]
  have hLeft : Function.LeftInverse invFun toFun := by
    let u : Localization.Away Xk := IsLocalization.Away.invSelf Xk
    let fA : SymmetricAlgebra R (Fin (d + 1) → R) →ₐ[R] Localization.Away Xk :=
      IsScalarTower.toAlgHom R (SymmetricAlgebra R (Fin (d + 1) → R)) (Localization.Away Xk)
    let gA : SymmetricAlgebra R (Fin (d + 1) → R) →ₐ[R] Localization.Away Xk :=
      { toRingHom := ((algebraMap Bk (Localization.Away Xk)).comp invFun).comp φ.toRingHom
        commutes' := fun c ↦ by
          change (invFun (φ (algebraMap R _ c))).val = algebraMap R (Localization.Away Xk) c
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R Ak Ak[X], Polynomial.algebraMap_eq,
            hinvC, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
          have hfz : iMap (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) c)) =
              HomogeneousLocalization.fromZeroRingHom ℬ _ (algebraMap R (ℬ 0) c) := by
            apply HomogeneousLocalization.val_injective
            change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
              (HomogeneousLocalization.mk _)).val = _
            rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
              HomogeneousLocalization.val_fromZeroRingHom]
            dsimp only
            exact (congrArg₂ Localization.mk
              (show projSpaceCoordInclGradedHom R d (algebraMap R (𝒜 0) c).1 =
                  (algebraMap R (ℬ 0) c).1 from by
                rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
                exact (SymmetricAlgebra.gradedMap_apply R _ _).trans (AlgHom.commutes _ _))
              (Subtype.ext (map_one _))).trans (Localization.mk_one_eq_algebraMap _)
          rw [hfz, HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
            IsScalarTower.algebraMap_apply R (SymmetricAlgebra R (Fin (d + 1) → R))
              (Localization.Away Xk)] }
    have hι (v : Fin (d + 1) → R) :
        gA (SymmetricAlgebra.ι R (Fin (d + 1) → R) v) =
          u * fA (SymmetricAlgebra.ι R (Fin (d + 1) → R) v) := by
      have hv : v = ∑ j : Fin d, v j.castSucc • Pi.single j.castSucc 1 +
          v (Fin.last d) • Pi.single (Fin.last d) 1 := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Finset.sum_apply, (Fin.castSucc_ne_last _).symm]
        · simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_inj, Fin.castSucc_ne_last j]
      have hcoord (j : Fin (d + 1)) :
          SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single j 1) = projSpaceCoord R (d + 1) j := rfl
      have hbasis (j : Fin (d + 1)) :
          gA (projSpaceCoord R (d + 1) j) = u * fA (projSpaceCoord R (d + 1) j) := by
        have hmk1 (a : SymmetricAlgebra R (Fin (d + 1) → R)) (ha : a ∈ ℬ 1) :
            (Away.mk ℬ (projSpaceCoord_mem R (d + 1) k.castSucc) 1 a
              (by rw [one_smul]; exact ha)).val = u * algebraMap _ (Localization.Away Xk) a := by
          rw [Away.val_mk, Localization.mk_eq_mk',
            TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul, pow_one]
        change (invFun (φ (projSpaceCoord R (d + 1) j))).val =
          u * algebraMap _ (Localization.Away Xk) (projSpaceCoord R (d + 1) j)
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [projSpaceCoord_last, projSpacePuncturedChartAlgHom_lastCoord, hinvX]
          exact hmk1 Xd (projSpaceLastCoord_mem R d)
        · rw [projSpacePuncturedChartAlgHom_coord_castSucc, hinvC]
          have hiMap1 : iMap (Away.mk 𝒜 (projSpaceCoord_mem R d k) 1 (projSpaceCoord R d i)
              (by rw [one_smul]; exact projSpaceCoord_mem R d i)) =
              Away.mk ℬ (projSpaceCoord_mem R (d + 1) k.castSucc) 1
                (projSpaceCoord R (d + 1) i.castSucc)
                (by rw [one_smul]; exact projSpaceCoord_mem R (d + 1) i.castSucc) := by
            apply HomogeneousLocalization.val_injective
            change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom R d) _
              (HomogeneousLocalization.mk _)).val = _
            rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
            dsimp only
            exact congrArg₂ Localization.mk (projSpaceCoordInclGradedHom_coord R d i)
              (Subtype.ext (by simp [projSpaceCoordInclGradedHom_coord]))
          rw [hiMap1]
          exact hmk1 (projSpaceCoord R (d + 1) i.castSucc)
            (projSpaceCoord_mem R (d + 1) i.castSucc)
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_add, map_sum, map_smul, mul_add, Finset.mul_sum, hcoord, hbasis]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
      · rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
      · rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    intro z; obtain ⟨m, num, hnum, rfl⟩ := Away.mk_surjective ℬ
      (projSpaceCoord_mem R (d + 1) k.castSucc) z
    apply HomogeneousLocalization.val_injective
    have hlift : toFun (Away.mk ℬ (projSpaceCoord_mem R (d + 1) k.castSucc) m num hnum) =
        φ num := by
      change Away.lift ℬ φ.toRingHom hu _ = _; rw [Away.lift_mk, hu_eq]; simp
    rw [hlift, Away.val_mk, Localization.mk_eq_mk',
      TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul]
    exact AlgHom.apply_eq_pow_mul_of_forall_ι_eq fA gA u hι (by simpa using hnum)
  { toFun, invFun, left_inv := hLeft, right_inv := hRight,
    map_mul' := toFun.map_mul', map_add' := toFun.map_add' }
/-- `projSpacePuncturedChartRingEquiv` sends the chart pullback to constant polynomials. -/
@[simp] lemma projSpacePuncturedChartRingEquiv_chartRingHom (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) (z : Away (projSpaceGrading R d) (projSpaceCoord R d k)) :
    projSpacePuncturedChartRingEquiv R d k (projSpacePuncturedChartRingHom R d k z) =
      Polynomial.C z := by
  have hinv : (projSpacePuncturedChartRingEquiv R d k).symm (Polynomial.C z) =
      projSpacePuncturedChartRingHom R d k z := by
    change Polynomial.eval₂RingHom (projSpacePuncturedChartRingHom R d k) _ (Polynomial.C z) = _
    simp
  rw [← hinv, RingEquiv.apply_symm_apply]
/-- `projSpacePuncturedChartRingEquiv` sends $X_d / X_k$ to `Polynomial.X`. -/
@[simp] lemma projSpacePuncturedChartRingEquiv_lastOver (R : Type u) [CommRing R] (d : ℕ)
    (k : Fin d) :
    projSpacePuncturedChartRingEquiv R d k
        (Away.mk (projSpaceGrading R (d + 1)) (projSpaceCoord_mem R (d + 1) k.castSucc) 1
          (projSpaceLastCoord R d) (by rw [one_smul]; exact projSpaceLastCoord_mem R d)) =
      Polynomial.X := by
  have hinv : (projSpacePuncturedChartRingEquiv R d k).symm Polynomial.X =
      Away.mk (projSpaceGrading R (d + 1)) (projSpaceCoord_mem R (d + 1) k.castSucc) 1
        (projSpaceLastCoord R d) (by rw [one_smul]; exact projSpaceLastCoord_mem R d) := by
    change Polynomial.eval₂RingHom (projSpacePuncturedChartRingHom R d k) _ Polynomial.X = _
    simp
  rw [← hinv, RingEquiv.apply_symm_apply]
/-- Laurent-polynomial trivialization $(\mathrm{Sym}_R(R^{d+1}))_{(X_k X_d)} \simeq
(\mathrm{Sym}_R(R^d))_{(Y_k)}[T, T^{-1}]$. -/
@[expose] def projSpacePuncturedOpenComplRingEquiv (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    Away (projSpaceGrading R (d + 1))
        (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d) ≃+*
      Localization.Away
        (Polynomial.X : (Away (projSpaceGrading R d) (projSpaceCoord R d k))[X]) := by
  let ℬ := projSpaceGrading R (d + 1)
  let hk := projSpaceCoord_mem R (d + 1) k.castSucc; let hd := projSpaceLastCoord_mem R d
  let _ : Algebra (Away ℬ (projSpaceCoord R (d + 1) k.castSucc))
      (Away ℬ (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d)) :=
    (HomogeneousLocalization.awayMap ℬ hd rfl).toAlgebra
  have hloc : IsLocalization.Away (Away.isLocalizationElem hk hd)
      (Away ℬ (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d)) :=
    Away.isLocalization_mul hk hd rfl one_ne_zero
  have heq : projSpacePuncturedChartRingEquiv R d k (Away.isLocalizationElem hk hd) =
      Polynomial.X := by
    have h1 : Away.isLocalizationElem hk hd =
        Away.mk ℬ hk 1 (projSpaceLastCoord R d) (by rw [one_smul]; exact hd) := by
      apply HomogeneousLocalization.val_injective
      rw [Away.isLocalizationElem, Away.val_mk, Away.val_mk, pow_one]
    rw [h1, projSpacePuncturedChartRingEquiv_lastOver]
  exact IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (Away.isLocalizationElem hk hd))
    (T := Submonoid.powers
      (Polynomial.X : (Away (projSpaceGrading R d) (projSpaceCoord R d k))[X]))
    (Away ℬ (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d))
    (Localization.Away (Polynomial.X : (Away (projSpaceGrading R d) (projSpaceCoord R d k))[X]))
    (projSpacePuncturedChartRingEquiv R d k) <| by
      rw [Submonoid.map_powers]; exact congrArg Submonoid.powers heq
private lemma projSpacePuncturedOpenCover_opensRange (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    (projSpacePuncturedChartIncl R d k).opensRange =
      projSpacePuncturedProj R d ⁻¹ᵁ
        Proj.basicOpen (projSpaceGrading R d) (projSpaceCoord R d k) := by
  let ℬ := projSpaceGrading R (d + 1); let Xk := projSpaceCoord R (d + 1) k.castSucc
  have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
  apply Opens.ext; ext w; rw [projSpacePuncturedProj_preimage_basicOpen]; constructor
  · rintro ⟨q, rfl⟩
    change (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) q ∈
      Proj.basicOpen ℬ Xk
    rw [projSpacePuncturedChartIncl_comp_ι, ← Proj.opensRange_awayι ℬ Xk hkB one_pos]
    exact ⟨q, rfl⟩
  · intro hw
    obtain ⟨q, hq⟩ : w.1 ∈ (Proj.awayι ℬ Xk hkB one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hw
    refine ⟨q, Subtype.ext ?_⟩
    change (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) q = w.1
    rw [projSpacePuncturedChartIncl_comp_ι]; exact hq
/-- The punctured linear projection $\pi_p : W \to \mathbb{P}^{d-1}_R$ is an affine morphism. -/
instance instIsAffineHomProjSpacePuncturedProj (R : Type u) [CommRing R] (d : ℕ) :
    IsAffineHom (projSpacePuncturedProj R d) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ k : Fin d,
      Proj.basicOpen (projSpaceGrading R d) (projSpaceCoord R d k) by
    rw [iSup_projSpaceCoord_basicOpen]; trivial)
  refine ⟨Proj.basicOpen (projSpaceGrading R d) (projSpaceCoord R d k), hk,
    Proj.isAffineOpen_basicOpen _ _ (projSpaceCoord_mem R d k) one_pos, ?_⟩
  rw [← projSpacePuncturedOpenCover_opensRange]
  exact isAffineOpen_opensRange (projSpacePuncturedChartIncl R d k)
/-- Standard affine chart $D_+(X_k X_d) \hookrightarrow W^\circ$ of the punctured complement. -/
@[expose] def projSpacePuncturedOpenComplChartIncl (R : Type u) [CommRing R] (d : ℕ) (k : Fin d) :
    Spec (.of (Away (projSpaceGrading R (d + 1))
        (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d))) ⟶
      (projSpacePuncturedExcisionSquare R d).openComplPullback.toScheme :=
  let ℬ := projSpaceGrading R (d + 1); let D := projSpacePuncturedExcisionSquare R d
  let fkd := projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d
  have hkd : fkd ∈ ℬ 2 := SetLike.mul_mem_graded (projSpaceCoord_mem R (d + 1) k.castSucc)
    (projSpaceLastCoord_mem R d)
  have _ : IsOpenImmersion (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι) :=
    MorphismProperty.comp_mem @IsOpenImmersion _ _
      D.openComplPullback.instIsOpenImmersionι (projSpacePuncturedOpen R d).instIsOpenImmersionι
  IsOpenImmersion.lift (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι)
    (Proj.awayι ℬ fkd hkd two_pos) <| by
    rintro _ ⟨z, rfl⟩
    have hmem : Proj.awayι ℬ fkd hkd two_pos z ∈ Proj.basicOpen ℬ fkd := by
      rw [← Proj.opensRange_awayι ℬ fkd hkd two_pos]; exact ⟨z, rfl⟩
    rw [Proj.basicOpen_mul] at hmem
    have hW : Proj.awayι ℬ fkd hkd two_pos z ∈ projSpacePuncturedOpen R d :=
      Opens.mem_iSup.mpr ⟨k, hmem.1⟩
    have hU : (⟨_, hW⟩ : (projSpacePuncturedOpen R d).toScheme) ∈ D.openComplPullback := by
      change Proj.awayι ℬ fkd hkd two_pos z ∈ D.openCompl
      rw [projSpacePuncturedExcisionSquare_openCompl]; exact hmem.2
    exact ⟨⟨⟨_, hW⟩, hU⟩, rfl⟩
@[reassoc (attr := simp)] lemma projSpacePuncturedOpenComplChartIncl_comp_ι (R : Type u)
    [CommRing R] (d : ℕ) (k : Fin d) :
    projSpacePuncturedOpenComplChartIncl R d k ≫
        (projSpacePuncturedExcisionSquare R d).openComplPullback.ι ≫
        (projSpacePuncturedOpen R d).ι =
      Proj.awayι (projSpaceGrading R (d + 1))
        (projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d)
        (SetLike.mul_mem_graded (projSpaceCoord_mem R (d + 1) k.castSucc)
          (projSpaceLastCoord_mem R d)) (by omega) := by
  let D := projSpacePuncturedExcisionSquare R d
  have _ : IsOpenImmersion (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι) :=
    MorphismProperty.comp_mem @IsOpenImmersion _ _
      D.openComplPullback.instIsOpenImmersionι (projSpacePuncturedOpen R d).instIsOpenImmersionι
  exact IsOpenImmersion.lift_fac _ _ _
instance instIsOpenImmersionProjSpacePuncturedOpenComplChartIncl (R : Type u) [CommRing R]
    (d : ℕ) (k : Fin d) : IsOpenImmersion (projSpacePuncturedOpenComplChartIncl R d k) := by
  let D := projSpacePuncturedExcisionSquare R d
  have _ : IsOpenImmersion (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι) :=
    MorphismProperty.comp_mem @IsOpenImmersion _ _
      D.openComplPullback.instIsOpenImmersionι (projSpacePuncturedOpen R d).instIsOpenImmersionι
  have : IsOpenImmersion (projSpacePuncturedOpenComplChartIncl R d k ≫
      (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι)) := by
    rw [projSpacePuncturedOpenComplChartIncl_comp_ι]; infer_instance
  exact IsOpenImmersion.of_comp (projSpacePuncturedOpenComplChartIncl R d k)
    (D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι)
/-- The open complement projection $\pi_p^\circ : W^\circ \to \mathbb{P}^{d-1}_R$ is an affine
morphism. -/
instance instIsAffineHomProjSpacePuncturedOpenComplProj (R : Type u) [CommRing R] (d : ℕ) :
    IsAffineHom ((projSpacePuncturedExcisionSquare R d).openComplPullback.ι ≫
      projSpacePuncturedProj R d) := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let D := projSpacePuncturedExcisionSquare R d
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ k : Fin d,
      Proj.basicOpen 𝒜 (projSpaceCoord R d k) by
    rw [iSup_projSpaceCoord_basicOpen]; trivial)
  refine ⟨Proj.basicOpen 𝒜 (projSpaceCoord R d k), hk,
    Proj.isAffineOpen_basicOpen 𝒜 _ (projSpaceCoord_mem R d k) one_pos, ?_⟩
  let j := projSpacePuncturedOpenComplChartIncl R d k
  let fkd := projSpaceCoord R (d + 1) k.castSucc * projSpaceLastCoord R d
  have hkd : fkd ∈ ℬ 2 := SetLike.mul_mem_graded (projSpaceCoord_mem R (d + 1) k.castSucc)
    (projSpaceLastCoord_mem R d)
  have hrange : j.opensRange = (D.openComplPullback.ι ≫ projSpacePuncturedProj R d) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (projSpaceCoord R d k) := by
    apply Opens.ext; ext y
    change y ∈ j.opensRange ↔ y.1 ∈
      projSpacePuncturedProj R d ⁻¹ᵁ Proj.basicOpen (projSpaceGrading R d) (projSpaceCoord R d k)
    rw [projSpacePuncturedProj_preimage_basicOpen]; constructor
    · rintro ⟨z, rfl⟩
      change (j ≫ D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι) z ∈
        Proj.basicOpen ℬ (projSpaceCoord R (d + 1) k.castSucc)
      rw [projSpacePuncturedOpenComplChartIncl_comp_ι]
      have hmem : Proj.awayι ℬ fkd hkd two_pos z ∈ Proj.basicOpen ℬ fkd := by
        rw [← Proj.opensRange_awayι ℬ fkd hkd two_pos]; exact ⟨z, rfl⟩
      rw [Proj.basicOpen_mul] at hmem; exact hmem.1
    · intro hy
      have hmem : y.1.1 ∈ Proj.basicOpen ℬ fkd := by
        rw [Proj.basicOpen_mul]; refine ⟨hy, ?_⟩
        have hy2 : y.1.1 ∈ D.openCompl := y.2
        rwa [projSpacePuncturedExcisionSquare_openCompl] at hy2
      obtain ⟨z, hz⟩ : y.1.1 ∈ (Proj.awayι ℬ fkd hkd two_pos).opensRange := by
        rw [Proj.opensRange_awayι]; exact hmem
      refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
      change (j ≫ D.openComplPullback.ι ≫ (projSpacePuncturedOpen R d).ι) z = y.1.1
      rw [projSpacePuncturedOpenComplChartIncl_comp_ι]; exact hz
  rw [← hrange]; exact isAffineOpen_opensRange j
/-- At every point $y \in W$, the homogeneous prime ideal of $\pi_p(y)$ is the preimage of the
homogeneous prime ideal of $y$ along `projSpaceCoordInclGradedHom`. -/
theorem projSpacePuncturedProj_asHomogeneousIdeal (R : Type u) [CommRing R] (d : ℕ)
    (y : (projSpacePuncturedOpen R d).toScheme) :
    (projSpacePuncturedProj R d y).asHomogeneousIdeal.toIdeal =
      y.1.asHomogeneousIdeal.toIdeal.comap (projSpaceCoordInclGradedHom R d).toRingHom := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let f := projSpaceCoordInclGradedHom R d
  obtain ⟨(k : Fin d), z, rfl⟩ := (projSpacePuncturedOpenCover R d).exists_eq y
  let w := (projSpacePuncturedOpenCover R d).f k z
  let Yk := projSpaceCoord R d k; let Xk := projSpaceCoord R (d + 1) k.castSucc
  have hkA := projSpaceCoord_mem R d k; have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
  have hcomp_ι : (projSpacePuncturedOpenCover R d).f k ≫ (projSpacePuncturedOpen R d).ι =
      Proj.awayι ℬ Xk hkB one_pos := projSpacePuncturedChartIncl_comp_ι R d k
  have hmem_pos : ∀ {m : ℕ} (hm : 0 < m) {b : SymmetricAlgebra R (Fin d → R)} (hb : b ∈ 𝒜 m),
      b ∈ (projSpacePuncturedProj R d w).asHomogeneousIdeal ↔ f b ∈ w.1.asHomogeneousIdeal := by
    intro m hm b hb; rw [← not_iff_not]
    have hL : b ∉ (projSpacePuncturedProj R d w).asHomogeneousIdeal ↔
        z ∈ (projSpacePuncturedChartIncl R d k ≫ projSpacePuncturedProj R d) ⁻¹ᵁ
          Proj.basicOpen 𝒜 b := Iff.rfl
    have hR : f b ∉ w.1.asHomogeneousIdeal ↔
        z ∈ (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) ⁻¹ᵁ
          Proj.basicOpen ℬ (f b) := Iff.rfl
    have hpreA : Proj.awayι 𝒜 Yk hkA one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 b =
        PrimeSpectrum.basicOpen (Away.isLocalizationElem hkA hb) :=
      Proj.awayι_preimage_basicOpen 𝒜 hkA one_pos hb hm
    have hpreB : Proj.awayι ℬ Xk hkB one_pos ⁻¹ᵁ Proj.basicOpen ℬ (f b) =
        PrimeSpectrum.basicOpen (Away.isLocalizationElem hkB (f.map_mem hb)) :=
      Proj.awayι_preimage_basicOpen ℬ hkB one_pos (f.map_mem hb) hm
    rw [hL, hR, projSpacePuncturedChartIncl_comp_proj, projSpacePuncturedChartIncl_comp_ι]
    change z ∈ Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)) ⁻¹ᵁ
        (Proj.awayι 𝒜 Yk hkA one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 b) ↔
      z ∈ Proj.awayι ℬ Xk hkB one_pos ⁻¹ᵁ Proj.basicOpen ℬ (f b)
    rw [hpreA, hpreB]
    have helem : projSpacePuncturedChartRingHom R d k (Away.isLocalizationElem hkA hb) =
        Away.isLocalizationElem hkB (f.map_mem hb) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map f _ (HomogeneousLocalization.mk _)).val = _
      rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
      simp [f, projSpaceCoordInclGradedHom_coord]
    change projSpacePuncturedChartRingHom R d k (Away.isLocalizationElem hkA hb) ∉ z.asIdeal ↔
      Away.isLocalizationElem hkB (f.map_mem hb) ∉ z.asIdeal
    rw [helem]
  have hykA : Yk ∉ (projSpacePuncturedProj R d w).asHomogeneousIdeal := by
    change (projSpacePuncturedChartIncl R d k ≫ projSpacePuncturedProj R d) z ∈
      Proj.basicOpen 𝒜 Yk
    rw [projSpacePuncturedChartIncl_comp_proj, ← Proj.opensRange_awayι 𝒜 Yk hkA one_pos]
    exact ⟨_, rfl⟩
  have hykB : Xk ∉ w.1.asHomogeneousIdeal := by
    change ((projSpacePuncturedOpenCover R d).f k ≫ (projSpacePuncturedOpen R d).ι) z ∈
      Proj.basicOpen ℬ Xk
    rw [hcomp_ι, ← Proj.opensRange_awayι ℬ Xk hkB one_pos]; exact ⟨z, rfl⟩
  have hmem_hom (m : ℕ) {b : SymmetricAlgebra R (Fin d → R)} (hb : b ∈ 𝒜 m) :
      b ∈ (projSpacePuncturedProj R d w).asHomogeneousIdeal ↔ f b ∈ w.1.asHomogeneousIdeal := by
    rcases m with _ | m
    · have h1 : b * Yk ∈ 𝒜 1 := by simpa using SetLike.mul_mem_graded hb hkA
      have hA : b ∈ (projSpacePuncturedProj R d w).asHomogeneousIdeal ↔
          b * Yk ∈ (projSpacePuncturedProj R d w).asHomogeneousIdeal :=
        ⟨fun h ↦ Ideal.mul_mem_right Yk _ h,
          fun h ↦ ((projSpacePuncturedProj R d w).isPrime.mem_or_mem h).resolve_right hykA⟩
      have hB : f b ∈ w.1.asHomogeneousIdeal ↔ f (b * Yk) ∈ w.1.asHomogeneousIdeal := by
        dsimp only [f, Yk]; rw [map_mul, projSpaceCoordInclGradedHom_coord]
        exact ⟨fun h ↦ Ideal.mul_mem_right Xk _ h,
          fun h ↦ (w.1.isPrime.mem_or_mem h).resolve_right hykB⟩
      exact hA.trans ((hmem_pos one_pos h1).trans hB.symm)
    · exact hmem_pos (Nat.succ_pos m) hb
  ext x; rw [Ideal.mem_comap]
  classical
  have hdec (J : HomogeneousIdeal 𝒜) : x ∈ J.toIdeal ↔
      ∀ i, (DirectSum.decompose 𝒜 x i : SymmetricAlgebra R (Fin d → R)) ∈ J.toIdeal :=
    ⟨fun hx i ↦ J.isHomogeneous i hx, fun hi ↦ by
      rw [← DirectSum.sum_support_decompose 𝒜 x]; exact Ideal.sum_mem _ fun i _ ↦ hi i⟩
  exact (hdec _).trans ((forall_congr' fun i ↦
    hmem_hom i (DirectSum.decompose 𝒜 x i).2).trans (hdec (w.1.asHomogeneousIdeal.comap f)).symm)
@[reassoc] private lemma awayToSection_comp_awayι_appLE {R : Type u} [CommRing R] {N : ℕ}
    (k : Fin N) :
    Proj.awayToSection (projSpaceGrading R N) (projSpaceCoord R N k) ≫
      (Proj.awayι (projSpaceGrading R N) (projSpaceCoord R N k)
        (projSpaceCoord_mem R N k) one_pos).appLE
        (Proj.basicOpen (projSpaceGrading R N) (projSpaceCoord R N k)) ⊤
        (fun _ _ ↦ by
          rw [← Proj.opensRange_awayι (projSpaceGrading R N) _ (projSpaceCoord_mem R N k) one_pos]
          exact ⟨_, rfl⟩) =
      (Scheme.ΓSpecIso (.of (Away (projSpaceGrading R N) (projSpaceCoord R N k)))).inv := by
  let 𝒜 := projSpaceGrading R N; let Xk := projSpaceCoord R N k; have hk := projSpaceCoord_mem R N k
  have hle : (⊤ : (Proj.basicOpen 𝒜 Xk).toScheme.Opens) ≤
      (Proj.basicOpen 𝒜 Xk).ι ⁻¹ᵁ Proj.basicOpen 𝒜 Xk := fun x _ ↦ x.2
  have h1 : (Proj.awayι 𝒜 Xk hk one_pos).appLE (Proj.basicOpen 𝒜 Xk) ⊤ _ =
      (Proj.basicOpen 𝒜 Xk).ι.appLE (Proj.basicOpen 𝒜 Xk) ⊤ hle ≫
        (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).inv.appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).inv
      (Proj.basicOpen 𝒜 Xk).ι (Proj.basicOpen 𝒜 Xk) ⊤ ⊤ hle le_top).symm
  have hhomTop : (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).hom.appLE ⊤ ⊤ le_top =
      (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).hom.appTop := Scheme.Hom.appLE_eq_app _
  have hinvTop : (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).inv.appLE ⊤ ⊤ le_top =
      (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).inv.appTop := Scheme.Hom.appLE_eq_app _
  have hinv_hom : (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).hom.appLE ⊤ ⊤ le_top ≫
        (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).inv.appLE ⊤ ⊤ le_top = 𝟙 _ := by
    rw [hhomTop, hinvTop, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [h1, ← Category.assoc,
    show (Proj.basicOpen 𝒜 Xk).ι.appLE (Proj.basicOpen 𝒜 Xk) ⊤ hle =
      (Proj.basicOpen 𝒜 Xk).topIso.inv by simp [Scheme.Opens.topIso_inv]; rfl,
    show Proj.awayToSection 𝒜 Xk ≫ (Proj.basicOpen 𝒜 Xk).topIso.inv =
      (Scheme.ΓSpecIso (.of (Away 𝒜 Xk))).inv ≫
        (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).hom.appLE ⊤ ⊤ le_top by
      rw [hhomTop]
      exact (Iso.eq_inv_comp (Scheme.ΓSpecIso (.of (Away 𝒜 Xk)))).mpr <| Eq.symm (by
        change (Proj.basicOpenIsoSpec 𝒜 Xk hk one_pos).hom.app ⊤ = _
        rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top]),
    Category.assoc, hinv_hom, Category.comp_id]
@[reassoc] private lemma germ_stalkMap_inv_openImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (ι : X ⟶ Z) [IsOpenImmersion ι] (U : Y.Opens) (x : X) (hx : f x ∈ U) :
    Y.presheaf.germ U (f x) hx ≫ f.stalkMap x ≫ inv (ι.stalkMap x) =
      f.app U ≫ (ι.appIso (f ⁻¹ᵁ U)).inv ≫
        Z.presheaf.germ (ι ''ᵁ (f ⁻¹ᵁ U)) (ι x) ⟨x, hx, rfl⟩ := by
  have hW := ι.germ_stalkMap (ι ''ᵁ (f ⁻¹ᵁ U)) x ⟨x, hx, rfl⟩
  have hIso : ι.app (ι ''ᵁ (f ⁻¹ᵁ U)) ≫ X.presheaf.germ (ι ⁻¹ᵁ (ι ''ᵁ (f ⁻¹ᵁ U))) x ⟨x, hx, rfl⟩ =
      (ι.appIso (f ⁻¹ᵁ U)).hom ≫ X.presheaf.germ (f ⁻¹ᵁ U) x hx := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE, Category.assoc]
    exact congrArg (ι.app _ ≫ ·) (TopCat.Presheaf.germ_res X.presheaf _ x hx).symm
  rw [hIso] at hW
  rw [Scheme.Hom.germ_stalkMap_assoc,
    show X.presheaf.germ (f ⁻¹ᵁ U) x hx ≫ inv (ι.stalkMap x) =
      (ι.appIso (f ⁻¹ᵁ U)).inv ≫ Z.presheaf.germ (ι ''ᵁ (f ⁻¹ᵁ U)) (ι x) ⟨x, hx, rfl⟩ by
    rw [IsIso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hW.symm]
private lemma projSpacePuncturedProj_comp_app (R : Type u) [CommRing R] (d : ℕ) (k : Fin d)
    (himg : (projSpacePuncturedOpen R d).ι ''ᵁ (projSpacePuncturedProj R d ⁻¹ᵁ Proj.basicOpen
        (projSpaceGrading R d) (projSpaceCoord R d k)) =
      Proj.basicOpen (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc)) :
    Proj.awayToSection (projSpaceGrading R d) (projSpaceCoord R d k) ≫
        (projSpacePuncturedProj R d).app (Proj.basicOpen (projSpaceGrading R d)
          (projSpaceCoord R d k)) ≫ ((projSpacePuncturedOpen R d).ι.appIso
          (projSpacePuncturedProj R d ⁻¹ᵁ Proj.basicOpen (projSpaceGrading R d)
            (projSpaceCoord R d k))).inv =
      CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k) ≫
        Proj.awayToSection (projSpaceGrading R (d + 1)) (projSpaceCoord R (d + 1) k.castSucc) ≫
        (Proj (projSpaceGrading R (d + 1))).presheaf.map (eqToHom himg).op := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let W := projSpacePuncturedOpen R d; let πp := projSpacePuncturedProj R d
  let Yk := projSpaceCoord R d k; let Xk := projSpaceCoord R (d + 1) k.castSucc
  let ιk := projSpacePuncturedChartIncl R d k
  let φk := CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)
  have hkA := projSpaceCoord_mem R d k; have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
  have hopen := projSpacePuncturedOpenCover_opensRange R d k
  have hleW : (⊤ : (Spec (.of (Away ℬ Xk))).Opens) ≤ ιk ⁻¹ᵁ (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) :=
    fun q _ ↦ by rw [← hopen]; exact ⟨q, rfl⟩
  have hIsoTop : IsIso (ιk.appLE (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ⊤ hleW) := by
    have himgF : ιk ''ᵁ ⊤ = πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk := by
      rw [Scheme.Hom.image_top_eq_opensRange, hopen]
    rw [show ιk.appLE (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ⊤ hleW = W.toScheme.presheaf.map
        (eqToHom himgF).op ≫ (ιk.appIso ⊤).hom from
      ((congrArg (_ ≫ ·) (Scheme.Hom.appIso_hom' ιk ⊤)).trans
        (Scheme.Hom.map_appLE' ιk hleW himgF)).symm]; infer_instance
  have hcong : ∀ {X₀ Y₀ : Scheme.{u}} {u v : X₀ ⟶ Y₀} (_ : u = v) {U₀ : Y₀.Opens}
      (hu : (⊤ : X₀.Opens) ≤ u ⁻¹ᵁ U₀) (hv : (⊤ : X₀.Opens) ≤ v ⁻¹ᵁ U₀),
      u.appLE U₀ ⊤ hu = v.appLE U₀ ⊤ hv := by rintro _ _ _ _ rfl _ _ _; rfl
  change Proj.awayToSection 𝒜 Yk ≫ πp.app (Proj.basicOpen 𝒜 Yk) ≫
      (W.ι.appIso (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk)).inv =
    φk ≫ Proj.awayToSection ℬ Xk ≫ (Proj ℬ).presheaf.map (eqToHom himg).op
  refine (cancel_mono ((W.ι.appIso (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk)).hom ≫
    ιk.appLE (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ⊤ hleW ≫ (Scheme.ΓSpecIso (.of (Away ℬ Xk))).hom)).mp ?_
  trans φk
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hleA : (⊤ : (Spec (.of (Away 𝒜 Yk))).Opens) ≤
        (Proj.awayι 𝒜 Yk hkA one_pos) ⁻¹ᵁ Proj.basicOpen 𝒜 Yk := fun _ _ ↦ by
      rw [← Proj.opensRange_awayι 𝒜 Yk hkA one_pos]; exact ⟨_, rfl⟩
    have h1 : πp.app (Proj.basicOpen 𝒜 Yk) ≫ ιk.appLE (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ⊤ hleW =
        (Proj.awayι 𝒜 Yk hkA one_pos).appLE (Proj.basicOpen 𝒜 Yk) ⊤ hleA ≫ (Spec.map φk).appTop :=
      (congrArg (· ≫ _) (Scheme.Hom.app_eq_appLE πp)).trans <|
        (Scheme.Hom.appLE_comp_appLE ..).trans <|
        (hcong (projSpacePuncturedChartIncl_comp_proj R d k) _ _).trans <|
        (Scheme.Hom.appLE_comp_appLE (Spec.map φk) (Proj.awayι 𝒜 Yk hkA one_pos)
          (Proj.basicOpen 𝒜 Yk) ⊤ ⊤ hleA le_top).symm.trans <|
        congrArg (_ ≫ ·) (Scheme.Hom.appLE_eq_app _)
    rw [← Category.assoc (πp.app _), h1, Category.assoc,
      awayToSection_comp_awayι_appLE_assoc (R := R) (N := d) k,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  · simp only [Category.assoc]
    have h2 : ((Proj ℬ).presheaf.map (eqToHom himg).op ≫
          (W.ι.appIso (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk)).hom) ≫
          ιk.appLE (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) ⊤ hleW =
        (Proj.awayι ℬ Xk hkB one_pos).appLE (Proj.basicOpen ℬ Xk) ⊤ (fun _ _ ↦ by
          rw [← Proj.opensRange_awayι ℬ Xk hkB one_pos]; exact ⟨_, rfl⟩) :=
      (congrArg (· ≫ _) ((congrArg (_ ≫ ·) (Scheme.Hom.appIso_hom' W.ι _)).trans
        (Scheme.Hom.map_appLE' W.ι (by rw [projSpacePuncturedProj_preimage_basicOpen])
          himg))).trans <| (Scheme.Hom.appLE_comp_appLE ..).trans
        (hcong (projSpacePuncturedChartIncl_comp_ι R d k) _ _)
    rw [← Category.assoc ((Proj ℬ).presheaf.map _) (W.ι.appIso _).hom,
      ← Category.assoc ((Proj ℬ).presheaf.map _ ≫ (W.ι.appIso _).hom), h2,
      awayToSection_comp_awayι_appLE_assoc (R := R) (N := d + 1) k.castSucc,
      Iso.inv_hom_id, Category.comp_id]
private theorem projSpacePuncturedProj_app_val (R : Type u) [CommRing R] (d : ℕ)
    (U : (projSpaceScheme R d).Opens) (a : Γ(projSpaceScheme R d, U))
    (y : (projSpacePuncturedOpen R d).toScheme) (hy : projSpacePuncturedProj R d y ∈ U) :
    have _ := (projSpacePuncturedProj R d y).isPrime
    have _ := y.1.isPrime
    (((projSpacePuncturedOpen R d).ι.appIso (projSpacePuncturedProj R d ⁻¹ᵁ U)).inv
        ((projSpacePuncturedProj R d).app U a)).1 ⟨y.1, ⟨y, hy, rfl⟩⟩ =
      HomogeneousLocalization.localRingHom (projSpaceCoordInclGradedHom R d) _ _
        (projSpacePuncturedProj_asHomogeneousIdeal R d y)
        (a.1 ⟨projSpacePuncturedProj R d y, hy⟩) := by
  have _ := (projSpacePuncturedProj R d y).isPrime; have _ := y.1.isPrime
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let W := projSpacePuncturedOpen R d; let πp := projSpacePuncturedProj R d
  let f := projSpaceCoordInclGradedHom R d
  have hstalk : (Proj.stalkIso' 𝒜 (πp y)).toCommRingCatIso.inv ≫ πp.stalkMap y ≫
        inv (W.ι.stalkMap y) ≫ (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom =
      CommRingCat.ofHom (HomogeneousLocalization.localRingHom f _ _
        (projSpacePuncturedProj_asHomogeneousIdeal R d y)) := by
    obtain ⟨k₀, z₀, hz⟩ := (projSpacePuncturedOpenCover R d).exists_eq y
    have ⟨k, z, hz'⟩ : ∃ (k : Fin d)
        (z : Spec (.of (Away ℬ (projSpaceCoord R (d + 1) k.castSucc)))),
        projSpacePuncturedChartIncl R d k z = y := ⟨k₀, z₀, hz⟩
    let Yk := projSpaceCoord R d k; let Xk := projSpaceCoord R (d + 1) k.castSucc
    have hkA := projSpaceCoord_mem R d k; have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
    have hykB : y.1 ∈ Proj.basicOpen ℬ Xk := by
      have h1 : (projSpacePuncturedChartIncl R d k ≫ W.ι) z ∈
          (Proj.awayι ℬ Xk hkB one_pos).opensRange := by
        rw [projSpacePuncturedChartIncl_comp_ι]; exact ⟨z, rfl⟩
      rw [Proj.opensRange_awayι] at h1; exact hz' ▸ h1
    have hykA : πp y ∈ Proj.basicOpen 𝒜 Yk := by
      change y ∈ πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk
      rw [projSpacePuncturedProj_preimage_basicOpen]; exact hykB
    let _ : Algebra (Away 𝒜 Yk) (AtPrime 𝒜 (πp y).asHomogeneousIdeal.toIdeal) :=
      (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hykA)).toAlgebra
    have hLoc := ProjectiveSpectrum.Proj.isLocalization_atPrime 𝒜 Yk ⟨_, hykA⟩ hkA one_pos
    have _ := ((ProjectiveSpectrum.Proj.toSpec 𝒜 Yk).base ⟨_, hykA⟩).isPrime
    refine CommRingCat.hom_ext <|
      @IsLocalization.ringHom_ext (Away 𝒜 Yk) _
        ((ProjectiveSpectrum.Proj.toSpec 𝒜 Yk).base ⟨_, hykA⟩).asIdeal.primeCompl
        (AtPrime 𝒜 (πp y).asHomogeneousIdeal.toIdeal) _
        (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hykA)).toAlgebra hLoc _ _ _ _ ?_
    refine RingHom.ext fun u ↦ ?_
    have himg : W.ι ''ᵁ (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk) = Proj.basicOpen ℬ Xk := by
      apply Opens.ext; ext p; constructor
      · rintro ⟨w, hw, rfl⟩; rw [projSpacePuncturedProj_preimage_basicOpen] at hw; exact hw
      · intro hp; refine ⟨⟨p, Opens.mem_iSup.mpr ⟨k, hp⟩⟩, ?_, rfl⟩
        rw [projSpacePuncturedProj_preimage_basicOpen]; exact hp
    have hcomp_app_assoc : ∀ {Z : CommRingCat} (h : Γ(projSpaceScheme R (d + 1),
          W.ι ''ᵁ (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk)) ⟶ Z),
        Proj.awayToSection 𝒜 Yk ≫ πp.app (Proj.basicOpen 𝒜 Yk) ≫
            (W.ι.appIso (πp ⁻¹ᵁ Proj.basicOpen 𝒜 Yk)).inv ≫ h =
          CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k) ≫ Proj.awayToSection ℬ Xk ≫
            (projSpaceScheme R (d + 1)).presheaf.map (eqToHom himg).op ≫ h :=
      fun {_} h ↦ (reassoc_of% (projSpacePuncturedProj_comp_app R d k himg)) h
    have hBpow : Submonoid.powers Xk ≤ y.1.asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.powers_le.mpr hykB
    have hEq : CommRingCat.ofHom (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hykA)) ≫
          (Proj.stalkIso' 𝒜 (πp y)).toCommRingCatIso.inv ≫ πp.stalkMap y ≫ inv (W.ι.stalkMap y) ≫
          (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom =
        CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k) ≫
          CommRingCat.ofHom (HomogeneousLocalization.mapId ℬ hBpow) := by
      have hL0 := reassoc_of% (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 Yk (πp y) hykA).symm
      have hR0 := reassoc_of% (ProjectiveSpectrum.Proj.awayToSection_germ ℬ Xk y.1 hykB)
      exact (hL0 _).trans <|
        (congrArg (Proj.awayToSection 𝒜 Yk ≫ ·)
          (germ_stalkMap_inv_openImmersion_assoc πp W.ι (Proj.basicOpen 𝒜 Yk) y hykA _)).trans <|
        (hcomp_app_assoc _).trans <|
        (congrArg (_ ≫ Proj.awayToSection ℬ Xk ≫ ·)
          (TopCat.Presheaf.germ_res_assoc (Proj ℬ).presheaf (eqToHom himg) y.1 _ _)).trans <|
        (congrArg (_ ≫ ·) (hR0 _)).trans <|
        (congrArg (_ ≫ _ ≫ ·) (Iso.inv_hom_id _)).trans (congrArg (_ ≫ ·) (Category.comp_id _))
    have hEqU := congrArg (fun g ↦ g.hom u) hEq
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hEqU ⊢
    refine hEqU.trans ?_; obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective u
    apply HomogeneousLocalization.val_injective
    have hdenA : c.den.1 ∈ (πp y).asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.powers_le.mpr hykA c.den_mem
    have hvalL : (HomogeneousLocalization.mapId ℬ hBpow
          (projSpacePuncturedChartRingHom R d k (HomogeneousLocalization.mk c))).val =
        Localization.mk (f c.num.1) ⟨f c.den.1, fun hmem ↦ hdenA
          (by rw [projSpacePuncturedProj_asHomogeneousIdeal R d y]; exact hmem)⟩ := rfl
    have hvalR : (HomogeneousLocalization.localRingHom f _ _
          (projSpacePuncturedProj_asHomogeneousIdeal R d y) (HomogeneousLocalization.mapId 𝒜
            (Submonoid.powers_le.mpr hykA) (HomogeneousLocalization.mk c))).val =
        Localization.localRingHom (πp y).asHomogeneousIdeal.toIdeal y.1.asHomogeneousIdeal.toIdeal f
          (projSpacePuncturedProj_asHomogeneousIdeal R d y)
          (Localization.mk c.num.1 ⟨c.den.1, hdenA⟩) := HomogeneousLocalization.val_localRingHom _
    exact hvalL.trans ((Localization.localRingHom_mk (πp y).asHomogeneousIdeal.toIdeal
      y.1.asHomogeneousIdeal.toIdeal f (projSpacePuncturedProj_asHomogeneousIdeal R d y)
      c.num.1 ⟨c.den.1, hdenA⟩).symm.trans hvalR.symm)
  have h1 : (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom ((Proj ℬ).presheaf.germ
        (W.ι ''ᵁ (πp ⁻¹ᵁ U)) y.1 ⟨y, hy, rfl⟩ ((W.ι.appIso (πp ⁻¹ᵁ U)).inv (πp.app U a))) =
      ((Proj.stalkIso' 𝒜 (πp y)).toCommRingCatIso.inv ≫ πp.stalkMap y ≫ inv (W.ι.stalkMap y) ≫
        (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom)
        ((Proj.stalkIso' 𝒜 (πp y)).toCommRingCatIso.hom ((Proj 𝒜).presheaf.germ U (πp y) hy a)) :=
    (congrArg (fun g ↦ (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom (g a))
      (germ_stalkMap_inv_openImmersion πp W.ι U y hy)).symm.trans
      (congrArg (πp.stalkMap y ≫ inv (W.ι.stalkMap y) ≫ (Proj.stalkIso' ℬ y.1).toCommRingCatIso.hom)
        (Iso.hom_inv_id_apply (Proj.stalkIso' 𝒜 (πp y)).toCommRingCatIso
          ((Proj 𝒜).presheaf.germ U (πp y) hy a))).symm
  rw [hstalk] at h1
  exact (Proj.stalkIso'_germ ℬ (W.ι ''ᵁ (πp ⁻¹ᵁ U)) y.1 ⟨y, hy, rfl⟩
      ((W.ι.appIso (πp ⁻¹ᵁ U)).inv (πp.app U a))).symm.trans <|
    h1.trans (congrArg _ (Proj.stalkIso'_germ 𝒜 U (πp y) hy a))
/-- Section-level pullback $\Gamma(U, \mathcal{O}_{\mathbb{P}^{d-1}_R}(1)) \to
\Gamma(W \cap \pi_p^{-1}(U), \mathcal{O}_{\mathbb{P}^d_R}(1))$ along $\pi_p$. -/
@[expose] def projSpacePuncturedProjComap (R : Type u) [CommRing R] (d : ℕ)
    (U : (projSpaceScheme R d).Opens) :
    Γ(Proj.twistingSheaf (projSpaceGrading R d) 1, U) →+
      Γ(Proj.twistingSheaf (projSpaceGrading R (d + 1)) 1,
        (projSpacePuncturedOpen R d).ι ''ᵁ (projSpacePuncturedProj R d ⁻¹ᵁ U)) :=
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let W := projSpacePuncturedOpen R d; let πp := projSpacePuncturedProj R d
  let f := projSpaceCoordInclGradedHom R d
  let ptOf (q : (W.ι ''ᵁ (πp ⁻¹ᵁ U) : (projSpaceScheme R (d + 1)).Opens)) : W.toScheme :=
    ⟨q.1, by obtain ⟨w, _, hwq⟩ := q.2; exact hwq ▸ w.2⟩
  have hptMem (q : (W.ι ''ᵁ (πp ⁻¹ᵁ U) : (projSpaceScheme R (d + 1)).Opens)) : πp (ptOf q) ∈ U := by
    obtain ⟨w, hw, hwq⟩ := q.2; exact (Subtype.ext hwq : w = ptOf q) ▸ hw
  let locMap (y : W.toScheme) :
      ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 (πp y) →+*
        ProjectiveSpectrum.TwistingSheaf.Localizations ℬ y.1 :=
    have _ := (πp y).isPrime; have _ := y.1.isPrime
    Localization.localRingHom _ _ f (projSpacePuncturedProj_asHomogeneousIdeal R d y)
  { toFun := fun s ↦ ⟨fun q ↦ locMap (ptOf q) (s.1 ⟨πp (ptOf q), hptMem q⟩), by
      rintro ⟨q, hq⟩; obtain ⟨w, hw, hwq⟩ := hq
      obtain ⟨U₀, hmem, iU, i, j, hij, r, t, ht, hfrac⟩ := s.2 ⟨πp w, hw⟩
      refine ⟨W.ι ''ᵁ (πp ⁻¹ᵁ U₀) ⊓ W.ι ''ᵁ (πp ⁻¹ᵁ U), ⟨⟨w, hmem, hwq⟩, ⟨w, hw, hwq⟩⟩,
        homOfLE inf_le_right, i, j, hij, ⟨f r, f.map_mem r.2⟩, ⟨f t, f.map_mem t.2⟩,
        fun z ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨w', hw', hz⟩ := z.2.1
        change f t.1 ∉ z.1.asHomogeneousIdeal
        rw [show z.1 = w'.1 from hz.symm]
        have hEq := projSpacePuncturedProj_asHomogeneousIdeal R d w'
        intro hmem'
        exact ht ⟨πp w', hw'⟩ (by
          change t.1 ∈ (πp w').asHomogeneousIdeal.toIdeal
          rw [hEq, Ideal.mem_comap]; exact hmem')
      · obtain ⟨w', hw', hz⟩ := z.2.1
        let q' : (W.ι ''ᵁ (πp ⁻¹ᵁ U) : (projSpaceScheme R (d + 1)).Opens) := ⟨z.1, z.2.2⟩
        have hw_eq : ptOf q' = w' := Subtype.ext hz.symm
        have _ := (πp (ptOf q')).isPrime; have _ := (ptOf q').1.isPrime
        exact (congrArg (locMap (ptOf q'))
          (hfrac ⟨πp (ptOf q'), by rw [hw_eq]; exact hw'⟩)).trans (Localization.localRingHom_mk
            (hIJ := projSpacePuncturedProj_asHomogeneousIdeal R d (ptOf q')) ..)⟩
    map_zero' := Proj.twistingSheaf.ext fun _ ↦ map_zero _
    map_add' := fun _ _ ↦ Proj.twistingSheaf.ext fun _ ↦ map_add _ _ _ }
/-- `projSpacePuncturedProjComap` is semilinear over the structure-sheaf pullback along $\pi_p$. -/
lemma projSpacePuncturedProjComap_smul (R : Type u) [CommRing R] (d : ℕ)
    (U : (projSpaceScheme R d).Opens) (a : Γ(projSpaceScheme R d, U))
    (s : Γ(Proj.twistingSheaf (projSpaceGrading R d) 1, U)) :
    projSpacePuncturedProjComap R d U (a • s) =
      (((projSpacePuncturedOpen R d).ι.appIso (projSpacePuncturedProj R d ⁻¹ᵁ U)).inv
        ((projSpacePuncturedProj R d).app U a)) • projSpacePuncturedProjComap R d U s := by
  refine Proj.twistingSheaf.ext fun q ↦ ?_
  rw [Proj.twistingSheaf.smul_apply]
  obtain ⟨qval, w, hw, hq⟩ := q
  have hqw : qval = w.1 := hq.symm
  subst hqw
  have _ := (projSpacePuncturedProj R d w).isPrime; have _ := w.1.isPrime
  have h1 := projSpacePuncturedProj_app_val R d U a w hw
  have h2 : (projSpacePuncturedProjComap R d U (a • s)).1 ⟨w.1, ⟨w, hw, rfl⟩⟩ =
      Localization.localRingHom _ _ (projSpaceCoordInclGradedHom R d)
        (projSpacePuncturedProj_asHomogeneousIdeal R d w)
        ((a • s).1 ⟨projSpacePuncturedProj R d w, hw⟩) := rfl
  have h3 : (projSpacePuncturedProjComap R d U s).1 ⟨w.1, ⟨w, hw, rfl⟩⟩ =
      Localization.localRingHom _ _ (projSpaceCoordInclGradedHom R d)
        (projSpacePuncturedProj_asHomogeneousIdeal R d w)
        (s.1 ⟨projSpacePuncturedProj R d w, hw⟩) := rfl
  exact h2.trans <|
    (congrArg _ (Proj.twistingSheaf.smul_apply a s ⟨projSpacePuncturedProj R d w, hw⟩)).trans <|
      (map_mul _ _ _).trans <|
        congrArg₂ (· * ·) ((HomogeneousLocalization.val_localRingHom _).symm.trans
          (congrArg HomogeneousLocalization.val h1.symm)) h3.symm
/-- Canonical pushforward morphism $\mathcal{O}_{\mathbb{P}^{d-1}_R}(1) \to
(\pi_p)_*(\mathcal{O}_{\mathbb{P}^d_R}(1)|_W)$ of twisting sheaves. -/
@[expose] def projSpacePuncturedProjTwistingMap (R : Type u) [CommRing R] (d : ℕ) :
    Proj.twistingSheaf (projSpaceGrading R d) 1 ⟶
      (Scheme.Modules.pushforward (projSpacePuncturedProj R d)).obj
        ((Proj.twistingSheaf (projSpaceGrading R (d + 1)) 1).restrict
          (projSpacePuncturedOpen R d).ι) where
  val :=
    { app U := ModuleCat.ofHom
        (X := (Proj.twistingSheaf (projSpaceGrading R d) 1).val.obj U)
        (Y := ((Scheme.Modules.pushforward (projSpacePuncturedProj R d)).obj
          ((Proj.twistingSheaf (projSpaceGrading R (d + 1)) 1).restrict
            (projSpacePuncturedOpen R d).ι)).val.obj U)
        { toFun := projSpacePuncturedProjComap R d U.unop
          map_add' := map_add _
          map_smul' := projSpacePuncturedProjComap_smul R d U.unop }
      naturality _ := rfl }
/-- Adjoint pullback morphism $\pi_p^* \mathcal{O}_{\mathbb{P}^{d-1}_R}(1) \to
\mathcal{O}_{\mathbb{P}^d_R}(1)|_W$ of twisting sheaves. -/
@[expose] def projSpacePuncturedProjPullbackTwistingMap (R : Type u) [CommRing R] (d : ℕ) :
    (Scheme.Modules.pullback (projSpacePuncturedProj R d)).obj
        (Proj.twistingSheaf (projSpaceGrading R d) 1) ⟶
      (Proj.twistingSheaf (projSpaceGrading R (d + 1)) 1).restrict
        (projSpacePuncturedOpen R d).ι :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (projSpacePuncturedProj R d)).homEquiv _ _).symm
    (projSpacePuncturedProjTwistingMap R d)
/-- The adjoint pullback morphism $\pi_p^* \mathcal{O}_{\mathbb{P}^{d-1}_R}(1) \to
\mathcal{O}_{\mathbb{P}^d_R}(1)|_W$ is an isomorphism. -/
instance isIso_projSpacePuncturedProjPullbackTwistingMap (R : Type u) [CommRing R]
    (d : ℕ) : IsIso (projSpacePuncturedProjPullbackTwistingMap R d) := by
  let 𝒜 := projSpaceGrading R d; let ℬ := projSpaceGrading R (d + 1)
  let W := projSpacePuncturedOpen R d; let πp := projSpacePuncturedProj R d
  let f := projSpaceCoordInclGradedHom R d
  let pullMap := projSpacePuncturedProjPullbackTwistingMap R d
  have hbij (k : Fin d) : Function.Bijective (pullMap.app
      (πp ⁻¹ᵁ Proj.basicOpen 𝒜 (projSpaceCoord R d k))) := by
    let Yk := projSpaceCoord R d k; let Xk := projSpaceCoord R (d + 1) k.castSucc
    have hkA := projSpaceCoord_mem R d k; have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
    let Uk := Proj.basicOpen 𝒜 Yk; let Vk := πp ⁻¹ᵁ Uk
    have himg : W.ι ''ᵁ Vk ≤ Proj.basicOpen ℬ Xk := by
      rintro _ ⟨w, hw, rfl⟩
      dsimp only [Vk, Uk, πp, 𝒜, Yk] at hw
      rw [projSpacePuncturedProj_preimage_basicOpen] at hw; exact hw
    let cA := Proj.twistingSheaf.chartSectionsLinearEquiv 1 Yk hkA Uk le_rfl
    let cB := Proj.twistingSheaf.chartSectionsLinearEquiv 1 Xk hkB (W.ι ''ᵁ Vk) himg
    obtain ⟨gA, hgA⟩ : ∃ g, Proj.twistingSheaf.chartGenerator 1 Yk hkA Uk le_rfl = g := ⟨_, rfl⟩
    obtain ⟨p, hpA⟩ : ∃ p, πp.pullbackSections (Proj.twistingSheaf 𝒜 1) Uk gA = p := ⟨_, rfl⟩
    have hUaff : IsAffineOpen Uk := Proj.isAffineOpen_basicOpen 𝒜 Yk hkA one_pos
    have hVaff : IsAffineOpen Vk := hUaff.preimage πp
    have hp (x : Γ((Scheme.Modules.pullback πp).obj (Proj.twistingSheaf 𝒜 1), Vk)) :
        ∃ b : Γ(W.toScheme, Vk), x = b • p := by
      have hgen : Submodule.span Γ(projSpaceScheme R d, Uk) {gA} = ⊤ :=
        eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr ⟨cA.symm m, by
          rw [← hgA, ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
            LinearEquiv.apply_symm_apply]⟩
      have hspan := πp.span_singleton_pullbackSections_eq_top _ hUaff hVaff hgen
      rw [hpA] at hspan
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
      exact ⟨b, hb.symm⟩
    have hpull_gA : pullMap.app Vk p = Proj.twistingSheaf.chartGenerator 1 Xk hkB (W.ι ''ᵁ Vk)
        himg := by
      have hunit : (Scheme.Modules.pullbackPushforwardAdjunction πp).unit.app _ ≫
            (Scheme.Modules.pushforward πp).map pullMap =
          projSpacePuncturedProjTwistingMap R d :=
        ((Scheme.Modules.pullbackPushforwardAdjunction πp).homEquiv_unit _ _ _).symm.trans
          (Equiv.apply_symm_apply _ _)
      have hs := congr(Scheme.Modules.Hom.app $hunit Uk gA)
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hs
      rw [← hpA, Scheme.Hom.pullbackSections_apply]
      refine hs.trans ?_; rw [← hgA]
      refine Proj.twistingSheaf.ext fun q ↦ ?_
      rcases q with ⟨qval, w, hw, rfl⟩
      have _ := (πp w).isPrime; have _ := w.1.isPrime
      have hApp : (projSpacePuncturedProjComap R d Uk
            (Proj.twistingSheaf.chartGenerator 1 Yk hkA Uk le_rfl)).1
            ⟨W.ι w, ⟨w, hw, rfl⟩⟩ =
          Localization.localRingHom (πp w).asHomogeneousIdeal.toIdeal
            w.1.asHomogeneousIdeal.toIdeal f.toRingHom
            (projSpacePuncturedProj_asHomogeneousIdeal R d w)
            ((Proj.twistingSheaf.chartGenerator 1 Yk hkA Uk le_rfl).1 ⟨πp w, hw⟩) := rfl
      refine hApp.trans ?_
      refine (congrArg _ (Proj.twistingSheaf.chartGenerator_apply 1 Yk hkA Uk le_rfl
          ⟨πp w, hw⟩)).trans ?_
      refine (Localization.localRingHom_mk
          (hIJ := projSpacePuncturedProj_asHomogeneousIdeal R d w) ..).trans ?_
      refine Eq.trans ?_ (Proj.twistingSheaf.chartGenerator_apply 1 Xk hkB (W.ι ''ᵁ Vk) himg
          ⟨W.ι w, ⟨w, hw, rfl⟩⟩).symm
      congr 1
      · simp [Yk, Xk]
      · exact Subtype.ext (by simp [Yk, Xk])
    have hF (b : Γ(W.toScheme, Vk)) :
        pullMap.app Vk (b • p) = cB ((W.ι.appIso Vk).inv b) := by
      rw [Scheme.Modules.Hom.app_smul, hpull_gA]
      exact (Proj.twistingSheaf.chartSectionsLinearEquiv_apply 1 Xk hkB (W.ι ''ᵁ Vk) himg
        ((W.ι.appIso Vk).inv b)).symm
    refine ⟨fun x x' h ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := hp x; obtain ⟨b', rfl⟩ := hp x'
      rw [hF, hF] at h
      have hbb' := congrArg (W.ι.appIso Vk).hom (cB.injective h)
      rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at hbb'
      rw [hbb']
    · obtain ⟨a, rfl⟩ := cB.surjective t
      exact ⟨(W.ι.appIso Vk).hom a • p,
        (hF _).trans (congrArg cB (Iso.hom_inv_id_apply (W.ι.appIso Vk) a))⟩
  exact pullMap.isIso_of_bijective_app
    (U := fun k : Fin d ↦ πp ⁻¹ᵁ Proj.basicOpen 𝒜 (projSpaceCoord R d k))
    (fun k ↦ (Proj.isAffineOpen_basicOpen 𝒜 (projSpaceCoord R d k)
      (projSpaceCoord_mem R d k) one_pos).preimage πp)
    (by rw [← Scheme.Hom.preimage_iSup, iSup_projSpaceCoord_basicOpen, Scheme.Hom.preimage_top])
    hbij
/-- Pulling back $\mathcal{O}_{\mathbb{P}^{d-1}_R}(1)$ along the punctured linear projection
$\pi_p : W \to \mathbb{P}^{d-1}_R$ recovers the restriction $\mathcal{O}_{\mathbb{P}^d_R}(1)|_W$. -/
@[expose] def projSpacePuncturedProjPullbackO1Iso (R : Type u) [CommRing R] (d : ℕ) :
    (InvertibleSheaf.pullback (projSpacePuncturedProj R d)).obj (projSpaceO1Scheme R d) ≅
      (InvertibleSheaf.pullback (projSpacePuncturedOpen R d).ι).obj
        (projSpaceO1Scheme R (d + 1)) :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible _)
    (eqToIso (InvertibleSheaf.pullback_obj_obj (projSpacePuncturedProj R d)
        (projSpaceO1Scheme R d)) ≪≫
      @asIso _ _ _ _ (projSpacePuncturedProjPullbackTwistingMap R d)
        (isIso_projSpacePuncturedProjPullbackTwistingMap R d) ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (projSpacePuncturedOpen R d).ι).app
        (Proj.twistingSheaf (projSpaceGrading R (d + 1)) 1) ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj (projSpacePuncturedOpen R d).ι
        (projSpaceO1Scheme R (d + 1)))).symm)
/-- Pulling back the hyperplane class $\xi_H$ along $\pi_p : W \to \mathbb{P}^{d-1}_R$ agrees with
restricting $\xi_{\mathbb{P}^d}$ to $W$. -/
theorem projSpacePuncturedProj_pullback_hyperplaneClass (R : Type u) [CommRing R] (d n : ℕ)
    (hn : IsUnit (n : R)) :
    smallEtaleMuCohomologyPullback (projSpacePuncturedProj R d) n 2
        (projSpaceHyperplaneClassScheme R d n hn) =
      smallEtaleMuCohomologyPullback (projSpacePuncturedOpen R d).ι n 2
        (projSpaceHyperplaneClassScheme R (d + 1) n hn) := by
  change smallEtaleMuCohomologyPullback (projSpacePuncturedProj R d) n 2
      (etaleFirstChernClass (projSpaceScheme R d) n _
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme R d)))) =
    smallEtaleMuCohomologyPullback (projSpacePuncturedOpen R d).ι n 2
      (etaleFirstChernClass (projSpaceScheme R (d + 1)) n _
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme R (d + 1)))))
  rw [etaleFirstChernClass_pullback, etaleFirstChernClass_pullback, toMul_ofMul, toMul_ofMul,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpacePuncturedProjPullbackO1Iso R d)⟩)

end PuncturedProjGeometry
/-! ### 2. Concrete Unconditional Ground Witness -/
section GroundWitness
private theorem projSpacePuncturedProj_rat_witness :
    projSpaceHyperplaneToPunctured ℚ 1 ≫ projSpacePuncturedProj ℚ 1 = 𝟙 (projSpaceScheme ℚ 1) ∧
      IsAffineHom (projSpacePuncturedProj ℚ 1) :=
  ⟨projSpaceHyperplaneToPunctured_comp_proj ℚ 1, inferInstance⟩
end GroundWitness
end PaperLib
