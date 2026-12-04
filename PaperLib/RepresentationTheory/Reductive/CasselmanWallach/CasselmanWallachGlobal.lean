/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.CasselmanWallach
public import PaperLib.RepresentationTheory.Lie.HarishChandraContragredient
public import PaperLib.RepresentationTheory.Lie.HarishChandraModule
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.AnalyticMatrixCoeff
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.DixmierMalliavinFactor
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.FrechetLieAction
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.IsotypicStructure
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.RapidDecayGlobal
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.SmoothVectorAction

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Non-Banach Fréchet Casselman–Wallach Globalization and Automatic Continuity

This module establishes genuine non-Banach Fréchet Casselman–Wallach automatic continuity and
globalization equivalence theorems on admissible $K$-isotypic products, re-exports the rapid-decay
Fréchet globalization module `RapidDecayGlobal`, and instantiates the theory on infinite-dimensional
non-Banach Fréchet globalizations and $SL_2(\mathbb{R})$, proved unconditionally under standard
Lean axioms:

1. **Admissible $K$-isotypic product Fréchet automatic continuity & globalization**: on any
   countable product `∀ i : I, W i` of finite-dimensional `σ i`-isotypic blocks for pairwise
   inequivalent irreducible $K$-types `σ i` (non-Banach Fréchet whenever `I` is infinite), every
   purely algebraic $K$-intertwiner on the dense $K$-finite direct sum automatically extends
   uniquely to a continuous Fréchet operator (`admissibleProduct_automaticContinuity`). Combined
   with Fréchet Lie-to-group lifting (`contGKIntertwiner_lift_frechet`), restriction gives a
   canonical linear equivalence (`admissibleProductGlobalizationEquiv`) identifying continuous
   $G$-intertwiners with purely algebraic $(\mathfrak{g}, K)$-intertwiners
   (`algGKIntertwinerSubmodule`), and every purely algebraic $(\mathfrak{g}, K)$-isomorphism
   lifts uniquely to a constructed topological Fréchet $G$-representation equivalence
   (`admissibleProductGlobalization_unique_equiv`).
2. **Concrete infinite-dimensional non-Banach Fréchet globalization on `circleFourierRep`**:
   Casselman–Wallach globalization on `ℤ → ℂ` (explicitly non-normable via
   `not_normable_circleFourierCarrier`), exact support characterization of $K$-finite vectors
   (`mem_kFiniteSubmodule_circleFourierRep_iff`), multiplicity $1$ for every winding character
   (`finrank_intertwiningMap_circleFourierRep`), and direct instantiations
   `circleFourierRepGlobalizationEquiv` and `circleFourierRep_globalization_unique_equiv`.
3. **$SL_2(\mathbb{R})$ connectedness, globalization, and anti-collapse separations**:
   connectedness of $SL_2(\mathbb{R})$ via explicit Iwasawa surjection
   (`preconnectedSpace_slTwoReal`), generation by $\exp(\mathfrak{sl}_2(\mathbb{R}))$
   (`subgroup_closure_slTwoReal_eq_top`), Casselman–Wallach globalization equivalence and
   real-analytic matrix coefficients on `slTwoRealStdRep`, `K`-admissible finite $K$-type
   instantiations on `slTwoCircleAd` and `slTwoVermaCircleRep`, and sharp separations
   (`not_isKAdmissible_finsupp_trivial`, `disconnected_gkIntertwiner_not_groupIntertwiner`).

## References

* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations of $G$*,
  Canad. J. Math. 41 (1989), 385–438, MR1013462, Zbl 0684.22007.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566, Zbl 0785.22001.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, ISBN 978-0-8176-4259-4, MR1920389, Zbl 1075.22501.
-/

public section

open Filter Manifold MeasureTheory Set TopologicalGroup Topology
open scoped BigOperators ContDiff NNReal TensorProduct
open _root_.ContRepresentation
open scoped _root_.ContRepresentation PaperLib.ContRepresentation

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

/-! ### 1. Non-Banach Fréchet Automatic Continuity & Globalization (Isotypic Products) -/

section ProductGlobalization

variable {d : ℕ} {K G I : Type*} [Monoid K] [Group G] [TopologicalSpace G] [T2Space G]

/-- The finitely supported submodule `piFiniteSupportSubmodule ℂ W` is dense in the product
topology on `∀ i : I, W i`. -/
theorem dense_piFiniteSupportSubmodule {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, TopologicalSpace (W i)] [∀ i, Module ℂ (W i)] :
    Dense (piFiniteSupportSubmodule ℂ W : Set (∀ i : I, W i)) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨a, ha⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, u, hu, hsub⟩ := hU a ha
  let b : ∀ i : I, W i := fun i ↦ if i ∈ s then a i else 0
  have hb_fin : b ∈ piFiniteSupportSubmodule ℂ W :=
    s.finite_toSet.subset fun i hi ↦ by
      by_contra hnot
      have hnot' : i ∉ s := Finset.mem_coe.not.mp hnot
      exact hi (by simp [b, hnot'])
  refine ⟨b, hsub fun i hi ↦ ?_, hb_fin⟩
  have hi' : i ∈ s := Finset.mem_coe.mp hi
  simpa [b, hi'] using (hu i hi').2

/-- **Automatic Continuity on Admissible `K`-Isotypic Products**: every purely algebraic
`K`-intertwiner `f : piFiniteSupportSubmodule ℂ W₁ →ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂` between
finitely supported direct sums of finite-dimensional `σ i`-isotypic blocks (for pairwise
inequivalent irreducible `K`-types `σ i`) extends uniquely to a continuous Fréchet linear map
`T : (∀ i, W₁ i) →L[ℂ] (∀ i, W₂ i)`, with no prior continuity assumed on `f`. -/
theorem admissibleProduct_automaticContinuity {W₁ W₂ U : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)] [∀ i, FiniteDimensional ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ₁ : ∀ i : I, Representation ℂ K (W₁ i))
    (ρ₂ : ∀ i : I, Representation ℂ K (W₂ i))
    (σ : ∀ i : I, Representation ℂ K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (f : piFiniteSupportSubmodule ℂ W₁ →ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂)
    (hfK : ∀ (g : K) (w : piFiniteSupportSubmodule ℂ W₁) (i : I),
      (f ⟨piRepresentation ρ₁ g w.1, w.2.subset fun j hj ↦ fun h0 ↦ hj (by simp [h0])⟩).1 i =
        ρ₂ i g ((f w).1 i)) :
    ∃! T : (∀ i : I, W₁ i) →L[ℂ] (∀ i : I, W₂ i),
      ∀ w : piFiniteSupportSubmodule ℂ W₁, T w.1 = (f w).1 := by
  classical
  let block : ∀ i : I, W₁ i →ₗ[ℂ] W₂ i := fun i ↦
    ((LinearMap.proj i).comp ((piFiniteSupportSubmodule ℂ W₂).subtype.comp f)).comp
      (piFiniteSupportSingle ℂ i)
  let T : (∀ i : I, W₁ i) →L[ℂ] (∀ i : I, W₂ i) :=
    ContinuousLinearMap.pi fun i ↦
      (block i).toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℂ) i)
  refine ⟨T, fun w ↦ funext fun i ↦ ?_, fun T' hT' ↦ ?_⟩
  · exact (pi_intertwiner_apply_coord_eq ρ₁ ρ₂ σ hineq hiso₁ hiso₂ f hfK w i).symm
  · apply ContinuousLinearMap.ext
    intro v
    have hcl : {x : ∀ i : I, W₁ i | T' x = T x} = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((dense_piFiniteSupportSubmodule (W := W₁)).closure_eq ▸
          (isClosed_eq T'.continuous T.continuous).closure_subset_iff.mpr fun x hx ↦ by
            have h1 := hT' ⟨x, hx⟩
            have h2 : T x = (f ⟨x, hx⟩).1 := funext fun i ↦
              (pi_intertwiner_apply_coord_eq ρ₁ ρ₂ σ hineq hiso₁ hiso₂ f hfK ⟨x, hx⟩ i).symm
            exact h1.trans h2.symm)
    exact Set.eq_univ_iff_forall.mp hcl v

/-- The purely algebraic `ℂ`-submodule of `(𝔤, K)`-intertwiners
`piFiniteSupportSubmodule ℂ W₁ →ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂` between the `K`-finite direct
sums of two product representations `π₁, π₂`. No continuity is assumed on elements of this
submodule. -/
@[expose] noncomputable def algGKIntertwinerSubmodule
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    {W₁ W₂ : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)] [∀ i, CompleteSpace (W₂ i)]
    (π₁ : ContRepresentation ℂ G (∀ i : I, W₁ i))
    (π₂ : ContRepresentation ℂ G (∀ i : I, W₂ i))
    (hK_stab₁ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
      π₁ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (h𝔤_stab₁ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₁),
      frechetLieDeriv cs X π₁ w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (hsm₂ : let _ := cs; ∀ w : ∀ i : I, W₂ i,
      PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w) :
    Submodule ℂ (piFiniteSupportSubmodule ℂ W₁ →ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂) where
  carrier :=
    {f |
      (∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
        (f ⟨π₁ (ιK k) w.1, hK_stab₁ k w⟩).1 = π₂ (ιK k) (f w).1) ∧
      (∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
        (w : piFiniteSupportSubmodule ℂ W₁),
        (f ⟨frechetLieDeriv cs X π₁ w.1, h𝔤_stab₁ X w⟩).1 =
          frechetLieDeriv cs X π₂ (f w).1)}
  zero_mem' := by
    let _ := cs
    refine ⟨fun k w ↦ by simp, fun X w ↦ ?_⟩
    change (0 : ∀ i, W₂ i) = frechetLieDeriv cs X π₂ 0
    exact (map_zero (frechetLieDerivLinearMap cs X hsm₂)).symm
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    let _ := cs
    refine ⟨fun k w ↦ by
      change (f₁ _).1 + (f₂ _).1 = π₂ (ιK k) ((f₁ w).1 + (f₂ w).1)
      rw [hf₁.1 k w, hf₂.1 k w, map_add], fun X w ↦ ?_⟩
    change (f₁ _).1 + (f₂ _).1 = frechetLieDeriv cs X π₂ ((f₁ w).1 + (f₂ w).1)
    rw [hf₁.2 X w, hf₂.2 X w]
    exact (map_add (frechetLieDerivLinearMap cs X hsm₂) (f₁ w).1 (f₂ w).1).symm
  smul_mem' c {f} hf := by
    let _ := cs
    refine ⟨fun k w ↦ by
      change c • (f _).1 = π₂ (ιK k) (c • (f w).1)
      rw [hf.1 k w, map_smul], fun X w ↦ ?_⟩
    change c • (f _).1 = frechetLieDeriv cs X π₂ (c • (f w).1)
    rw [hf.2 X w]
    exact (map_smul (frechetLieDerivLinearMap cs X hsm₂) c (f w).1).symm

/-- **Non-Banach Fréchet Casselman–Wallach Globalization Equivalence**: for jointly continuous
smooth representations `π₁, π₂` of a Lie group `G` (generated by `ιK(K)` and `exp(𝔤)`) on
countable admissible `K`-isotypic products `∀ i : I, W₁ i` and `∀ i : I, W₂ i` (which are genuine
non-Banach Fréchet spaces whenever `I` is infinite), restriction to `K`-finite vectors gives a
canonical `ℂ`-linear isomorphism `(π₁ →ⁱL π₂) ≃ₗ[ℂ] algGKIntertwinerSubmodule ...`. The inverse
constructs the continuous `G`-intertwiner from a purely algebraic `(𝔤, K)`-intertwiner via
automatic continuity and Fréchet ODE lifting. -/
@[expose] noncomputable def admissibleProductGlobalizationEquiv
    [Countable I]
    {W₁ W₂ U : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)] [∀ i, CompleteSpace (W₁ i)]
    [∀ i, FiniteDimensional ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)] [∀ i, CompleteSpace (W₂ i)]
    [∀ i, FiniteDimensional ℂ (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hgen : let _ := cs
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤)
    {π₁ : ContRepresentation ℂ G (∀ i : I, W₁ i)}
    {π₂ : ContRepresentation ℂ G (∀ i : I, W₂ i)}
    (hπ₁ : π₁.IsJointlyContinuous) (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (ρ₁ : ∀ i : I, Representation ℂ K (W₁ i))
    (ρ₂ : ∀ i : I, Representation ℂ K (W₂ i))
    (hK₁ : ∀ (k : K) (v : ∀ i : I, W₁ i) (i : I), π₁ (ιK k) v i = ρ₁ i k (v i))
    (hK₂ : ∀ (k : K) (v : ∀ i : I, W₂ i) (i : I), π₂ (ιK k) v i = ρ₂ i k (v i))
    (σ : ∀ i : I, Representation ℂ K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (hK_stab₁ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
      π₁ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (h𝔤_stab₁ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₁),
      frechetLieDeriv cs X π₁ w.1 ∈ piFiniteSupportSubmodule ℂ W₁) :
    (π₁ →ⁱL π₂) ≃ₗ[ℂ]
      algGKIntertwinerSubmodule cs ιK π₁ π₂ hK_stab₁ h𝔤_stab₁ hsm₂ := by
  let _ := cs
  have _ : IsFrechetSpace ℂ (∀ i : I, W₁ i) :=
    @IsFrechetSpace.pi ℂ I _ _ W₁ _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  have _ : IsFrechetSpace ℂ (∀ i : I, W₂ i) :=
    @IsFrechetSpace.pi ℂ I _ _ W₂ _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  have hmaps_fin : ∀ (T : π₁ →ⁱL π₂) (w : piFiniteSupportSubmodule ℂ W₁),
      T w.1 ∈ piFiniteSupportSubmodule ℂ W₂ := fun T w ↦ by
    rw [mem_piFiniteSupportSubmodule,
      ← mem_kFiniteSubmodule_pi_iff_finite_support ρ₂ σ hineq hiso₂]
    have hw_kf : w.1 ∈ (piRepresentation ρ₁).kFiniteSubmodule :=
      (mem_kFiniteSubmodule_pi_iff_finite_support ρ₁ σ hineq hiso₁ w.1).mpr w.2
    rw [Representation.mem_kFiniteSubmodule] at hw_kf ⊢
    have hle : Submodule.span ℂ (Set.range fun k : K ↦ piRepresentation ρ₂ k (T w.1)) ≤
        Submodule.map T.toContinuousLinearMap.toLinearMap
          (Submodule.span ℂ (Set.range fun k : K ↦ piRepresentation ρ₁ k w.1)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨piRepresentation ρ₁ k w.1, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
      change T (piRepresentation ρ₁ k w.1) = piRepresentation ρ₂ k (T w.1)
      have h1 : piRepresentation ρ₁ k w.1 = π₁ (ιK k) w.1 := funext fun i ↦ (hK₁ k w.1 i).symm
      have h2 : piRepresentation ρ₂ k (T w.1) = π₂ (ιK k) (T w.1) :=
        funext fun i ↦ (hK₂ k (T w.1) i).symm
      rw [h1, h2]
      exact T.isIntertwining (ιK k) w.1
    have _ : FiniteDimensional ℂ (Submodule.map T.toContinuousLinearMap.toLinearMap
        (Submodule.span ℂ (Set.range fun k : K ↦ piRepresentation ρ₁ k w.1))) :=
      Module.Finite.map _ _
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hlift : ∀ f : algGKIntertwinerSubmodule cs ιK π₁ π₂ hK_stab₁ h𝔤_stab₁ hsm₂,
      ∃! T : (∀ i : I, W₁ i) →L[ℂ] (∀ i : I, W₂ i),
        ∀ w : piFiniteSupportSubmodule ℂ W₁, T w.1 = (f.1 w).1 := fun f ↦
    admissibleProduct_automaticContinuity ρ₁ ρ₂ σ hineq hiso₁ hiso₂ f.1 fun k w i ↦ by
      have h1 : (⟨piRepresentation ρ₁ k w.1,
          w.2.subset fun j hj ↦ fun h0 ↦ hj (by simp [h0])⟩ :
          piFiniteSupportSubmodule ℂ W₁) = ⟨π₁ (ιK k) w.1, hK_stab₁ k w⟩ :=
        Subtype.ext (funext fun j ↦ (hK₁ k w.1 j).symm)
      rw [h1, f.2.1 k w, hK₂ k (f.1 w).1 i]
  refine
    { toFun := fun T ↦
        ⟨{ toFun := fun w ↦ ⟨T w.1, hmaps_fin T w⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add T _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul T _ _) },
         ⟨fun k w ↦ T.isIntertwining (ιK k) w.1,
          fun X w ↦ map_frechetLieDeriv_of_contIntertwining X T (hsm₁ w.1)⟩⟩
      invFun := fun f ↦
        { toContinuousLinearMap := (hlift f).choose
          isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun v ↦
            contGKIntertwiner_lift_frechet ιK hgen hπ₁ hπ₂ hsm₁ hsm₂
              (dense_piFiniteSupportSubmodule (W := W₁)) (hlift f).choose
              (fun k w hw ↦ by
                have h1 := (hlift f).choose_spec.1 ⟨π₁ (ιK k) w, hK_stab₁ k ⟨w, hw⟩⟩
                have h2 := (hlift f).choose_spec.1 ⟨w, hw⟩
                rw [h1, h2, f.2.1 k ⟨w, hw⟩])
              (fun X w hw ↦ by
                have h1 := (hlift f).choose_spec.1
                  ⟨frechetLieDeriv cs X π₁ w, h𝔤_stab₁ X ⟨w, hw⟩⟩
                have h2 := (hlift f).choose_spec.1 ⟨w, hw⟩
                rw [h1, h2, f.2.2 X ⟨w, hw⟩]) g v }
      left_inv := fun T ↦ by
        apply ContIntertwiningMap.ext
        exact ((hlift _).choose_spec.2 T.toContinuousLinearMap fun _ ↦ rfl).symm
      right_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun w ↦ Subtype.ext <|
        (hlift f).choose_spec.1 w
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }

/-- Pointwise evaluation of `admissibleProductGlobalizationEquiv`. -/
@[simp]
theorem admissibleProductGlobalizationEquiv_apply
    [Countable I]
    {W₁ W₂ U : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)] [∀ i, CompleteSpace (W₁ i)]
    [∀ i, FiniteDimensional ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)] [∀ i, CompleteSpace (W₂ i)]
    [∀ i, FiniteDimensional ℂ (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hgen : let _ := cs
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤)
    {π₁ : ContRepresentation ℂ G (∀ i : I, W₁ i)}
    {π₂ : ContRepresentation ℂ G (∀ i : I, W₂ i)}
    (hπ₁ : π₁.IsJointlyContinuous) (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (ρ₁ : ∀ i : I, Representation ℂ K (W₁ i))
    (ρ₂ : ∀ i : I, Representation ℂ K (W₂ i))
    (hK₁ : ∀ (k : K) (v : ∀ i : I, W₁ i) (i : I), π₁ (ιK k) v i = ρ₁ i k (v i))
    (hK₂ : ∀ (k : K) (v : ∀ i : I, W₂ i) (i : I), π₂ (ιK k) v i = ρ₂ i k (v i))
    (σ : ∀ i : I, Representation ℂ K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (hK_stab₁ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
      π₁ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (h𝔤_stab₁ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₁),
      frechetLieDeriv cs X π₁ w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (T : π₁ →ⁱL π₂) (w : piFiniteSupportSubmodule ℂ W₁) :
    ((admissibleProductGlobalizationEquiv ιK hgen hπ₁ hπ₂ hsm₁ hsm₂ ρ₁ ρ₂ hK₁ hK₂
      σ hineq hiso₁ hiso₂ hK_stab₁ h𝔤_stab₁ T).1 w).1 = T w.1 :=
  rfl

/-- Pointwise evaluation of `(admissibleProductGlobalizationEquiv ...).symm` on `K`-finite
vectors. -/
@[simp]
theorem admissibleProductGlobalizationEquiv_symm_apply
    [Countable I]
    {W₁ W₂ U : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)] [∀ i, CompleteSpace (W₁ i)]
    [∀ i, FiniteDimensional ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)] [∀ i, CompleteSpace (W₂ i)]
    [∀ i, FiniteDimensional ℂ (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hgen : let _ := cs
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤)
    {π₁ : ContRepresentation ℂ G (∀ i : I, W₁ i)}
    {π₂ : ContRepresentation ℂ G (∀ i : I, W₂ i)}
    (hπ₁ : π₁.IsJointlyContinuous) (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (ρ₁ : ∀ i : I, Representation ℂ K (W₁ i))
    (ρ₂ : ∀ i : I, Representation ℂ K (W₂ i))
    (hK₁ : ∀ (k : K) (v : ∀ i : I, W₁ i) (i : I), π₁ (ιK k) v i = ρ₁ i k (v i))
    (hK₂ : ∀ (k : K) (v : ∀ i : I, W₂ i) (i : I), π₂ (ιK k) v i = ρ₂ i k (v i))
    (σ : ∀ i : I, Representation ℂ K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (hK_stab₁ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
      π₁ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (h𝔤_stab₁ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₁),
      frechetLieDeriv cs X π₁ w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (f : algGKIntertwinerSubmodule cs ιK π₁ π₂ hK_stab₁ h𝔤_stab₁ hsm₂)
    (w : piFiniteSupportSubmodule ℂ W₁) :
    (admissibleProductGlobalizationEquiv ιK hgen hπ₁ hπ₂ hsm₁ hsm₂ ρ₁ ρ₂ hK₁ hK₂
      σ hineq hiso₁ hiso₂ hK_stab₁ h𝔤_stab₁).symm f w.1 = (f.1 w).1 := by
  let e := admissibleProductGlobalizationEquiv ιK hgen hπ₁ hπ₂ hsm₁ hsm₂ ρ₁ ρ₂ hK₁ hK₂
    σ hineq hiso₁ hiso₂ hK_stab₁ h𝔤_stab₁
  exact congrArg (fun g ↦ (g.1 w).1) (e.apply_symm_apply f)

/-- **Uniqueness of Non-Banach Fréchet Globalization up to Unique Topological Isomorphism**:
every purely algebraic linear equivalence
`f : piFiniteSupportSubmodule ℂ W₁ ≃ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂` (with no pre-existing
topological isomorphism assumed!) that intertwines `ιK(K)` and `frechetLieDeriv cs X` lifts
uniquely to a constructed topological Fréchet `G`-representation equivalence `E : π₁.Equiv π₂`. -/
theorem admissibleProductGlobalization_unique_equiv
    [Countable I]
    {W₁ W₂ U : I → Type*}
    [∀ i, NormedAddCommGroup (W₁ i)] [∀ i, NormedSpace ℂ (W₁ i)] [∀ i, CompleteSpace (W₁ i)]
    [∀ i, FiniteDimensional ℂ (W₁ i)]
    [∀ i, NormedAddCommGroup (W₂ i)] [∀ i, NormedSpace ℂ (W₂ i)] [∀ i, CompleteSpace (W₂ i)]
    [∀ i, FiniteDimensional ℂ (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hgen : let _ := cs
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤)
    {π₁ : ContRepresentation ℂ G (∀ i : I, W₁ i)}
    {π₂ : ContRepresentation ℂ G (∀ i : I, W₂ i)}
    (hπ₁ : π₁.IsJointlyContinuous) (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (ρ₁ : ∀ i : I, Representation ℂ K (W₁ i))
    (ρ₂ : ∀ i : I, Representation ℂ K (W₂ i))
    (hK₁ : ∀ (k : K) (v : ∀ i : I, W₁ i) (i : I), π₁ (ιK k) v i = ρ₁ i k (v i))
    (hK₂ : ∀ (k : K) (v : ∀ i : I, W₂ i) (i : I), π₂ (ιK k) v i = ρ₂ i k (v i))
    (σ : ∀ i : I, Representation ℂ K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (hK_stab₁ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₁),
      π₁ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (hK_stab₂ : ∀ (k : K) (w : piFiniteSupportSubmodule ℂ W₂),
      π₂ (ιK k) w.1 ∈ piFiniteSupportSubmodule ℂ W₂)
    (h𝔤_stab₁ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₁),
      frechetLieDeriv cs X π₁ w.1 ∈ piFiniteSupportSubmodule ℂ W₁)
    (h𝔤_stab₂ : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
      (w : piFiniteSupportSubmodule ℂ W₂),
      frechetLieDeriv cs X π₂ w.1 ∈ piFiniteSupportSubmodule ℂ W₂)
    (f : piFiniteSupportSubmodule ℂ W₁ ≃ₗ[ℂ] piFiniteSupportSubmodule ℂ W₂)
    (hf : f.toLinearMap ∈ algGKIntertwinerSubmodule cs ιK π₁ π₂ hK_stab₁ h𝔤_stab₁ hsm₂) :
    ∃! E : π₁.Equiv π₂, ∀ w : piFiniteSupportSubmodule ℂ W₁, E w.1 = (f w).1 := by
  let _ := cs
  have hfsymm : f.symm.toLinearMap ∈
      algGKIntertwinerSubmodule cs ιK π₂ π₁ hK_stab₂ h𝔤_stab₂ hsm₁ := by
    refine ⟨fun k w ↦ ?_, fun X w ↦ ?_⟩
    · have h1 := hf.1 k (f.symm w)
      have h2 : (⟨π₂ (ιK k) w.1, hK_stab₂ k w⟩ : piFiniteSupportSubmodule ℂ W₂) =
          f ⟨π₁ (ιK k) (f.symm w).1, hK_stab₁ k (f.symm w)⟩ := by
        apply Subtype.ext
        change π₂ (ιK k) w.1 = (f.toLinearMap ⟨π₁ (ιK k) (f.symm w).1, hK_stab₁ k (f.symm w)⟩).1
        rw [h1]
        change π₂ (ιK k) w.1 = π₂ (ιK k) (f (f.symm w)).1
        rw [f.apply_symm_apply]
      have h3 := congrArg (fun u ↦ (f.symm u).1) h2
      simpa using h3
    · have h1 := hf.2 X (f.symm w)
      have h2 : (⟨frechetLieDeriv cs X π₂ w.1, h𝔤_stab₂ X w⟩ : piFiniteSupportSubmodule ℂ W₂) =
          f ⟨frechetLieDeriv cs X π₁ (f.symm w).1, h𝔤_stab₁ X (f.symm w)⟩ := by
        apply Subtype.ext
        change frechetLieDeriv cs X π₂ w.1 =
          (f.toLinearMap ⟨frechetLieDeriv cs X π₁ (f.symm w).1, h𝔤_stab₁ X (f.symm w)⟩).1
        rw [h1]
        change frechetLieDeriv cs X π₂ w.1 = frechetLieDeriv cs X π₂ (f (f.symm w)).1
        rw [f.apply_symm_apply]
      have h3 := congrArg (fun u ↦ (f.symm u).1) h2
      simpa using h3
  let T : π₁ →ⁱL π₂ :=
    (admissibleProductGlobalizationEquiv ιK hgen hπ₁ hπ₂ hsm₁ hsm₂ ρ₁ ρ₂ hK₁ hK₂
      σ hineq hiso₁ hiso₂ hK_stab₁ h𝔤_stab₁).symm ⟨f.toLinearMap, hf⟩
  let S : π₂ →ⁱL π₁ :=
    (admissibleProductGlobalizationEquiv ιK hgen hπ₂ hπ₁ hsm₂ hsm₁ ρ₂ ρ₁ hK₂ hK₁
      σ hineq hiso₂ hiso₁ hK_stab₂ h𝔤_stab₂).symm ⟨f.symm.toLinearMap, hfsymm⟩
  have hT_eq : ∀ w : piFiniteSupportSubmodule ℂ W₁, T w.1 = (f w).1 := fun w ↦
    admissibleProductGlobalizationEquiv_symm_apply ιK hgen hπ₁ hπ₂ hsm₁ hsm₂ ρ₁ ρ₂ hK₁ hK₂
      σ hineq hiso₁ hiso₂ hK_stab₁ h𝔤_stab₁ ⟨f.toLinearMap, hf⟩ w
  have hS_eq : ∀ w : piFiniteSupportSubmodule ℂ W₂, S w.1 = (f.symm w).1 := fun w ↦
    admissibleProductGlobalizationEquiv_symm_apply ιK hgen hπ₂ hπ₁ hsm₂ hsm₁ ρ₂ ρ₁ hK₂ hK₁
      σ hineq hiso₂ hiso₁ hK_stab₂ h𝔤_stab₂ ⟨f.symm.toLinearMap, hfsymm⟩ w
  have hST : ∀ v : ∀ i : I, W₁ i, S (T v) = v := fun v ↦ by
    have hcl : {x : ∀ i : I, W₁ i | S (T x) = x} = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((dense_piFiniteSupportSubmodule (W := W₁)).closure_eq ▸
          (isClosed_eq (S.toContinuousLinearMap.continuous.comp T.toContinuousLinearMap.continuous)
            continuous_id).closure_subset_iff.mpr fun x hx ↦ by
              change S (T x) = x
              rw [hT_eq ⟨x, hx⟩, hS_eq (f ⟨x, hx⟩), f.symm_apply_apply])
    exact Set.eq_univ_iff_forall.mp hcl v
  have hTS : ∀ v : ∀ i : I, W₂ i, T (S v) = v := fun v ↦ by
    have hcl : {x : ∀ i : I, W₂ i | T (S x) = x} = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((dense_piFiniteSupportSubmodule (W := W₂)).closure_eq ▸
          (isClosed_eq (T.toContinuousLinearMap.continuous.comp S.toContinuousLinearMap.continuous)
            continuous_id).closure_subset_iff.mpr fun x hx ↦ by
              change T (S x) = x
              rw [hS_eq ⟨x, hx⟩, hT_eq (f.symm ⟨x, hx⟩), f.apply_symm_apply])
    exact Set.eq_univ_iff_forall.mp hcl v
  let E : π₁.Equiv π₂ :=
    { toContinuousLinearEquiv :=
        { toLinearEquiv := LinearEquiv.ofLinearMap T.toContinuousLinearMap.toLinearMap
            S.toContinuousLinearMap.toLinearMap (LinearMap.ext hTS) (LinearMap.ext hST)
          continuous_toFun := T.toContinuousLinearMap.continuous
          continuous_invFun := S.toContinuousLinearMap.continuous }
      cont := T.toContinuousLinearMap.continuous
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext (T.isIntertwining g) }
  refine ⟨E, hT_eq, fun E' hE' ↦ ?_⟩
  apply ContRepresentation.Equiv.ext
  funext v
  have hcl : {x : ∀ i : I, W₁ i | E' x = E x} = Set.univ :=
    Set.eq_univ_of_univ_subset
      ((dense_piFiniteSupportSubmodule (W := W₁)).closure_eq ▸
        (isClosed_eq E'.toContinuousLinearEquiv.continuous
          E.toContinuousLinearEquiv.continuous).closure_subset_iff.mpr fun x hx ↦
          (hE' ⟨x, hx⟩).trans (hT_eq ⟨x, hx⟩).symm)
  exact Set.eq_univ_iff_forall.mp hcl v

end ProductGlobalization

/-! ### 2. Concrete Realizations: `circleFourierRep`, `SL₂(ℝ)`, and Separations -/

section ConcreteRealizations

/-- Each one-dimensional winding character `circleWindingRep n` of `Circle` is irreducible. -/
theorem circleWindingRep_isIrreducible (n : ℤ) :
    (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation.IsIrreducible := by
  refine ⟨fun S ↦ ?_⟩
  by_cases hbot : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · right
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    intro w _
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0] using
      S.toSubmodule.smul_mem (w * z⁻¹) hz

/-- Distinct winding characters `circleWindingRep m` and `circleWindingRep n` (`m ≠ n`) are
non-isomorphic `Circle`-representations. -/
theorem circleWindingRep_pairwise_inequiv :
    Pairwise fun m n : ℤ ↦
      IsEmpty (Representation.Equiv
        (PaperLib.ContRepresentation.circleWindingRep m).toRepresentation
        (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation) := by
  intro m n hmn
  refine ⟨fun e ↦ ?_⟩
  have he1 : e (1 : ℂ) ≠ 0 := fun h0 ↦
    one_ne_zero (e.toLinearEquiv.injective (h0.trans (map_zero e).symm))
  let g : Circle := Circle.exp (Real.pi / (m - n : ℝ))
  have hint := congrArg (fun φ ↦ φ (1 : ℂ)) (e.isIntertwining' g)
  simp only [LinearMap.comp_apply, ContRepresentation.toRepresentation_apply,
    PaperLib.ContRepresentation.circleWindingRep_apply, mul_one] at hint
  change e ((g : ℂ) ^ m) = (g : ℂ) ^ n * e 1 at hint
  have hlin : e ((g : ℂ) ^ m) = (g : ℂ) ^ m * e 1 := by
    simpa [smul_eq_mul] using map_smul e ((g : ℂ) ^ m) (1 : ℂ)
  rw [hlin] at hint
  have hpow : (g : ℂ) ^ m = (g : ℂ) ^ n := mul_right_cancel₀ he1 hint
  have hdiv : (g : ℂ) ^ (m - n) = 1 := by
    rw [zpow_sub₀ (Circle.coe_ne_zero g), hpow, div_self (zpow_ne_zero n (Circle.coe_ne_zero g))]
  have hreal : (m - n : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
  have hcomplex : ((m : ℂ) - (n : ℂ)) ≠ 0 := by exact_mod_cast hreal
  have hexp : (g : ℂ) ^ (m - n) = Complex.exp (Real.pi * Complex.I) := by
    change ((Circle.exp (Real.pi / (m - n : ℝ)) : ℂ) ^ (m - n)) = _
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp [hcomplex]
  rw [Complex.exp_pi_mul_I] at hexp
  rw [hexp] at hdiv
  norm_num at hdiv

/-- Every representation `σ` equals its own `σ`-isotypic submodule. -/
theorem kTypeIsotypicSubmodule_self_eq_top {K V : Type*} [Monoid K]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ K V) :
    kTypeIsotypicSubmodule σ σ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  exact mem_kTypeIsotypicSubmodule_of_apply (Representation.IntertwiningMap.id σ) v

/-! #### 2a. Infinite-Dimensional Non-Banach Product Globalization `circleFourierRep` -/

/-- Infinite-dimensional non-Banach Fréchet representation of `Circle` on the countable product
`ℤ → ℂ` acting diagonally on Fourier modes by `(circleFourierRep g a) n = (g : ℂ) ^ n * a n`. -/
@[expose] noncomputable def circleFourierRep : ContRepresentation ℂ Circle (ℤ → ℂ) where
  toMonoidHom :=
    { toFun := fun g ↦
        ContinuousLinearMap.pi fun n : ℤ ↦
          ((g : ℂ) ^ n) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℤ ↦ ℂ) n
      map_one' := by ext a n; simp
      map_mul' := fun g₁ g₂ ↦ by ext a n; simp [mul_zpow]; ring }

/-- Coordinatewise evaluation formula for `circleFourierRep`. -/
@[simp]
theorem circleFourierRep_apply (g : Circle) (a : ℤ → ℂ) (n : ℤ) :
    circleFourierRep g a n = (g : ℂ) ^ n * a n :=
  rfl

/-- The Fourier-mode representation `circleFourierRep` on the infinite-dimensional non-Banach
Fréchet space `ℤ → ℂ` is a genuine Casselman–Wallach representation of `Circle` for
`trivialScale Circle`. -/
theorem isCasselmanWallach_circleFourierRep :
    have _ := finrank_real_complex_fact'
    PaperLib.ContRepresentation.IsCasselmanWallach (𝓡 1) circleFourierRep
      (ContRepresentation.trivialScale Circle) := by
  have _ := finrank_real_complex_fact'
  have hfre : IsFrechetSpace ℂ (ℤ → ℂ) :=
    @IsFrechetSpace.pi ℂ ℤ _ _ (fun _ ↦ ℂ) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  have hpi := withSeminorms_pi (fun _ : ℤ ↦ norm_withSeminorms ℂ ℂ)
  refine
    { isFrechet := hfre
      isJointlyContinuous := by
        rw [ContRepresentation.isJointlyContinuous_iff]
        refine continuous_pi fun n ↦ ?_
        have heq : (fun p : Circle × (ℤ → ℂ) ↦ circleFourierRep p.1 p.2 n) =
            fun p : Circle × (ℤ → ℂ) ↦ ((p.1 ^ n : Circle) : ℂ) * p.2 n := by
          ext p; simp [circleFourierRep_apply]
        rw [heq]
        exact ((continuous_subtype_val.comp (continuous_zpow (G := Circle) n)).comp
          continuous_fst).mul ((continuous_apply n).comp continuous_snd)
      isModerateGrowth := by
        rw [ContRepresentation.isModerateGrowth_iff_withSeminorms hpi circleFourierRep
          (ContRepresentation.isGroupScale_trivialScale Circle).one_le]
        rintro ⟨n, u⟩
        refine ⟨{⟨n, u⟩}, 1, 0, one_pos, fun g a ↦ ?_⟩
        rw [Finset.sup_singleton]
        change ‖(g : ℂ) ^ n * a n‖ ≤ 1 * (1 : ℝ) ^ 0 * ‖a n‖
        simp [norm_zpow]
      isLieSmoothVector := fun a ↦ by
        rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_withSeminorms (𝓡 1) hpi]
        rintro ⟨n, u⟩
        let qn : Seminorm ℂ (ℤ → ℂ) :=
          (SeminormFamily.sigma fun i : ℤ ↦
            SeminormFamily.comp (fun _ : Unit ↦ normSeminorm ℂ ℂ) (LinearMap.proj (R := ℂ) i))
            ⟨n, u⟩
        classical
        let ιn : ℂ →L[ℝ] RestrictScalars ℝ ℂ qn.LocalCompletion :=
          LinearMap.mkContinuous
            { toFun := fun z ↦ (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm
                (qn.toLocalCompletion (Pi.single n z))
              map_add' := fun z₁ z₂ ↦ by
                change (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm _ =
                  (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm _ +
                  (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm _
                rw [Pi.single_add, map_add]; rfl
              map_smul' := fun r z ↦ by
                change (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm
                  (qn.toLocalCompletion (Pi.single n (r • z))) = _
                rw [show r • z = (r : ℂ) • z from (Complex.real_smul).symm, Pi.single_smul,
                  map_smul]
                rfl }
            1 fun z ↦ by
              rw [one_mul]
              change ‖qn.toLocalCompletion (Pi.single n z)‖ ≤ ‖z‖
              rw [qn.norm_toLocalCompletion]
              change ‖Pi.single (M := fun _ : ℤ ↦ ℂ) n z n‖ ≤ ‖z‖
              simp
        have hcw_n := PaperLib.ContRepresentation.isCasselmanWallach_circleWindingRep n
        have hsm_n : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun g : Circle ↦ (g : ℂ) ^ n * a n) := by
          have h0 := (PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex (𝓡 1)
            (PaperLib.ContRepresentation.circleWindingRep n) (a n)).mp
              (hcw_n.isLieSmoothVector (a n))
          exact h0.congr fun g ↦ (PaperLib.ContRepresentation.circleWindingRep_apply n g (a n)).symm
        have heq : (fun g : Circle ↦ (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).symm
            (qn.toLocalCompletion (circleFourierRep g a))) =
            fun g : Circle ↦ ιn ((g : ℂ) ^ n * a n) := by
          ext g
          apply (RestrictScalars.addEquiv ℝ ℂ qn.LocalCompletion).injective
          change qn.toLocalCompletion (circleFourierRep g a) =
            qn.toLocalCompletion (Pi.single n ((g : ℂ) ^ n * a n))
          rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, qn.norm_toLocalCompletion]
          change ‖circleFourierRep g a n - Pi.single (M := fun _ : ℤ ↦ ℂ) n
            ((g : ℂ) ^ n * a n) n‖ = 0
          simp [circleFourierRep_apply]
        change ContMDiff (𝓡 1) 𝓘(ℝ, RestrictScalars ℝ ℂ qn.LocalCompletion) ∞ _
        rw [heq]
        exact ιn.contDiff.contMDiff.comp hsm_n }

/-- Exact characterization of `Circle`-finite vectors in `circleFourierRep`: a Fourier sequence
is `Circle`-finite if and only if it has finite support. -/
theorem mem_kFiniteSubmodule_circleFourierRep_iff (a : ℤ → ℂ) :
    a ∈ circleFourierRep.toRepresentation.kFiniteSubmodule ↔ (Function.support a).Finite := by
  have _ := circleWindingRep_isIrreducible
  have hrep : circleFourierRep.toRepresentation =
      piRepresentation
        (fun n : ℤ ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation) :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun u ↦ funext fun n ↦ by
      simp [circleFourierRep_apply, PaperLib.ContRepresentation.circleWindingRep_apply]
  rw [hrep]
  exact mem_kFiniteSubmodule_pi_iff_finite_support
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    circleWindingRep_pairwise_inequiv
    (fun n ↦ kTypeIsotypicSubmodule_self_eq_top _) a

/-- The `Circle`-finite submodule of `circleFourierRep` is dense in the infinite-dimensional
non-Banach Fréchet space `ℤ → ℂ`. -/
theorem dense_kFiniteSubmodule_circleFourierRep :
    Dense (circleFourierRep.toRepresentation.kFiniteSubmodule : Set (ℤ → ℂ)) := by
  have heq : (circleFourierRep.toRepresentation.kFiniteSubmodule : Set (ℤ → ℂ)) =
      (piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ) : Set (ℤ → ℂ)) :=
    Set.ext fun a ↦ mem_kFiniteSubmodule_circleFourierRep_iff a
  rw [heq]
  exact dense_piFiniteSupportSubmodule

/-- Every winding character `circleWindingRep n` occurs with exact multiplicity `1` in
`circleFourierRep`. -/
theorem finrank_intertwiningMap_circleFourierRep (n : ℤ) :
    Module.finrank ℂ
      (Representation.IntertwiningMap
        (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation
        circleFourierRep.toRepresentation) = 1 := by
  classical
  let e : Representation.IntertwiningMap
      (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation
      circleFourierRep.toRepresentation ≃ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f 1 n
      invFun := fun c ↦
        { toLinearMap :=
            { toFun := fun z ↦ Pi.single n (c * z)
              map_add' := fun z₁ z₂ ↦ by simp [mul_add, Pi.single_add]
              map_smul' := fun r z ↦ by
                ext m
                by_cases hm : m = n
                · subst hm; simp [mul_left_comm]
                · simp [Pi.single_eq_of_ne hm] }
          isIntertwining' := fun g ↦ LinearMap.ext fun z ↦ funext fun m ↦ by
            change Pi.single (M := fun _ : ℤ ↦ ℂ) n
                (c * PaperLib.ContRepresentation.circleWindingRep n g z) m =
              circleFourierRep g (Pi.single (M := fun _ : ℤ ↦ ℂ) n (c * z)) m
            by_cases hm : m = n
            · subst hm
              simp only [Pi.single_eq_same, circleFourierRep_apply,
                PaperLib.ContRepresentation.circleWindingRep_apply]
              ring
            · simp [circleFourierRep_apply, Pi.single_eq_of_ne hm] }
      left_inv := fun f ↦
        Representation.IntertwiningMap.ext <| LinearMap.ext fun z ↦ funext fun m ↦ by
        have hfz : f z = z • f 1 := by simpa using map_smul f z (1 : ℂ)
        by_cases hm : m = n
        · subst hm; simp [hfz, mul_comm]
        · have _ := circleWindingRep_isIrreducible
          have hne := circleWindingRep_pairwise_inequiv (Ne.symm hm)
          let pm : Representation.IntertwiningMap circleFourierRep.toRepresentation
              (PaperLib.ContRepresentation.circleWindingRep m).toRepresentation :=
            { toLinearMap := LinearMap.proj m
              isIntertwining' := fun g ↦ LinearMap.ext fun u ↦ by
                change (g : ℂ) ^ m * u m = (PaperLib.ContRepresentation.circleWindingRep m) g (u m)
                rw [PaperLib.ContRepresentation.circleWindingRep_apply] }
          have hcomp : pm.comp f = 0 := by
            by_contra hnz
            have hinj :=
              (Representation.IsIrreducible.injective_or_eq_zero (pm.comp f)).resolve_right hnz
            have hne_bot : (pm.comp f).range ≠ ⊥ := fun hbot ↦
              hnz ((Representation.IntertwiningMap.eq_zero_iff_range_eq_bot _).mpr hbot)
            have hsurj := (Representation.IntertwiningMap.surjective_iff_range_eq_top _).mpr
              ((eq_bot_or_eq_top (pm.comp f).range).resolve_left hne_bot)
            exact hne.false (Representation.IntertwiningMap.ofBijective (pm.comp f) ⟨hinj, hsurj⟩)
          have hf1m : f 1 m = 0 := congrArg (fun φ : Representation.IntertwiningMap _ _ ↦ φ 1) hcomp
          simp [hfz, hf1m, Pi.single_eq_of_ne hm]
      right_inv := fun c ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- The carrier `ℤ → ℂ` of `circleFourierRep` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_circleFourierCarrier : ¬ FiniteDimensional ℂ (ℤ → ℂ) := by
  classical
  intro hfin
  have hind : LinearIndependent ℂ (fun n : ℤ ↦ Pi.single n (1 : ℂ)) :=
    Pi.linearIndependent_single_one ℤ ℂ
  have _ : Finite ℤ := hind.finite
  exact not_finite ℤ

/-- The carrier `ℤ → ℂ` of `circleFourierRep` is a genuine non-Banach Fréchet space (no single
seminorm generates its topology). -/
theorem not_normable_circleFourierCarrier :
    ¬ ∃ q : Seminorm ℂ (ℤ → ℂ), WithSeminorms (fun _ : Unit ↦ q) :=
  not_normable_pi_infinite (J := ℤ)

/-- The derived Lie action `frechetLieDeriv` of `circleFourierRep` preserves the finitely
supported `Circle`-finite subspace `piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ)`. -/
theorem circleFourierRep_frechetLieDeriv_stab
    (X : let _ := finrank_real_complex_fact'; LeftInvariantDerivation (𝓡 1) Circle)
    (w : piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ)) :
    let _ := finrank_real_complex_fact'
    frechetLieDeriv inferInstance X circleFourierRep w.1 ∈
      piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ) := by
  let _ := finrank_real_complex_fact'
  have hcw := isCasselmanWallach_circleFourierRep
  refine (w.2 : Set.Finite _).subset fun n hn ↦ ?_
  intro hw0
  apply hn
  have hder := hasFrechetLieDeriv_frechetLieDeriv X (hcw.isLieSmoothVector w.1)
  have hcomp : HasDerivAt (fun t : ℝ ↦ circleFourierRep (lieExp (I := 𝓡 1) (t • X)) w.1 n)
      (frechetLieDeriv inferInstance X circleFourierRep w.1 n) 0 := by
    have hcont : Continuous (fun a : ℤ → ℂ ↦ a n) := continuous_apply n
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 := (hcont.tendsto _).comp hder
    refine h1.congr fun t ↦ ?_
    simp [circleFourierRep_apply, Pi.sub_apply, Pi.smul_apply]
  have hzero : (fun t : ℝ ↦ circleFourierRep (lieExp (I := 𝓡 1) (t • X)) w.1 n) = fun _ ↦ 0 :=
    funext fun t ↦ by simp [circleFourierRep_apply, hw0]
  rw [hzero] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- **Concrete Non-Banach Fréchet Globalization Equivalence on `circleFourierRep`**: direct
instantiation of `admissibleProductGlobalizationEquiv` on the infinite-dimensional non-Banach
Fréchet space `ℤ → ℂ` (realizing all unbounded winding weights `n ∈ ℤ`), identifying continuous
`Circle`-intertwiners with purely algebraic `(Lie(S¹), S¹)`-intertwiners on the dense `K`-finite
subspace. -/
@[expose] noncomputable def circleFourierRepGlobalizationEquiv :
    let _ := finrank_real_complex_fact'
    (circleFourierRep →ⁱL circleFourierRep) ≃ₗ[ℂ]
      algGKIntertwinerSubmodule inferInstance (MonoidHom.id Circle)
        circleFourierRep circleFourierRep
        (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
        circleFourierRep_frechetLieDeriv_stab
        isCasselmanWallach_circleFourierRep.isLieSmoothVector := by
  let _ := finrank_real_complex_fact'
  have _ := circleWindingRep_isIrreducible
  have hgen : Subgroup.closure (Set.range (MonoidHom.id Circle) ∪
      Set.range (lieExp (I := 𝓡 1) (G := Circle))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  exact admissibleProductGlobalizationEquiv (MonoidHom.id Circle) hgen
    isCasselmanWallach_circleFourierRep.isJointlyContinuous
    isCasselmanWallach_circleFourierRep.isJointlyContinuous
    isCasselmanWallach_circleFourierRep.isLieSmoothVector
    isCasselmanWallach_circleFourierRep.isLieSmoothVector
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    (fun k v n ↦ by
      simp [circleFourierRep_apply, PaperLib.ContRepresentation.circleWindingRep_apply])
    (fun k v n ↦ by
      simp [circleFourierRep_apply, PaperLib.ContRepresentation.circleWindingRep_apply])
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    circleWindingRep_pairwise_inequiv
    (fun n ↦ kTypeIsotypicSubmodule_self_eq_top _)
    (fun n ↦ kTypeIsotypicSubmodule_self_eq_top _)
    (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
    circleFourierRep_frechetLieDeriv_stab

/-- Pointwise evaluation of `circleFourierRepGlobalizationEquiv`. -/
@[simp]
theorem circleFourierRepGlobalizationEquiv_apply
    (T : circleFourierRep →ⁱL circleFourierRep)
    (w : piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ)) :
    ((circleFourierRepGlobalizationEquiv T).1 w).1 = T w.1 :=
  rfl

/-- Pointwise evaluation of `circleFourierRepGlobalizationEquiv.symm` on `Circle`-finite
vectors. -/
@[simp]
theorem circleFourierRepGlobalizationEquiv_symm_apply
    (f : let _ := finrank_real_complex_fact'
      algGKIntertwinerSubmodule inferInstance (MonoidHom.id Circle)
        circleFourierRep circleFourierRep
        (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
        circleFourierRep_frechetLieDeriv_stab
        isCasselmanWallach_circleFourierRep.isLieSmoothVector)
    (w : piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ)) :
    circleFourierRepGlobalizationEquiv.symm f w.1 = (f.1 w).1 :=
  congrArg (fun g ↦ (g.1 w).1) (circleFourierRepGlobalizationEquiv.apply_symm_apply f)

/-- **Concrete Unique Topological Lifting on `circleFourierRep`**: every purely algebraic
`(Lie(S¹), S¹)`-automorphism of the dense `K`-finite Fourier subspace lifts uniquely to a
constructed topological Fréchet `Circle`-automorphism of `ℤ → ℂ`. -/
theorem circleFourierRep_globalization_unique_equiv
    (f : piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ) ≃ₗ[ℂ]
      piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ))
    (hf : let _ := finrank_real_complex_fact'
      f.toLinearMap ∈ algGKIntertwinerSubmodule inferInstance (MonoidHom.id Circle)
        circleFourierRep circleFourierRep
        (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
        circleFourierRep_frechetLieDeriv_stab
        isCasselmanWallach_circleFourierRep.isLieSmoothVector) :
    ∃! E : circleFourierRep.Equiv circleFourierRep,
      ∀ w : piFiniteSupportSubmodule ℂ (fun _ : ℤ ↦ ℂ), E w.1 = (f w).1 := by
  let _ := finrank_real_complex_fact'
  have _ := circleWindingRep_isIrreducible
  have hgen : Subgroup.closure (Set.range (MonoidHom.id Circle) ∪
      Set.range (lieExp (I := 𝓡 1) (G := Circle))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  exact admissibleProductGlobalization_unique_equiv (MonoidHom.id Circle) hgen
    isCasselmanWallach_circleFourierRep.isJointlyContinuous
    isCasselmanWallach_circleFourierRep.isJointlyContinuous
    isCasselmanWallach_circleFourierRep.isLieSmoothVector
    isCasselmanWallach_circleFourierRep.isLieSmoothVector
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    (fun k v n ↦ by
      simp [circleFourierRep_apply, PaperLib.ContRepresentation.circleWindingRep_apply])
    (fun k v n ↦ by
      simp [circleFourierRep_apply, PaperLib.ContRepresentation.circleWindingRep_apply])
    (fun n ↦ (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation)
    circleWindingRep_pairwise_inequiv
    (fun n ↦ kTypeIsotypicSubmodule_self_eq_top _)
    (fun n ↦ kTypeIsotypicSubmodule_self_eq_top _)
    (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
    (fun k w ↦ w.2.subset fun n hn h0 ↦ hn (by simp [circleFourierRep_apply, h0]))
    circleFourierRep_frechetLieDeriv_stab circleFourierRep_frechetLieDeriv_stab f hf

/-! #### 2b. Connectedness and Globalization Equivalence on `SL₂(ℝ)` (`slTwoRealStdRep`) -/

/-- Explicit continuous Iwasawa (`KAN`) surjection `Circle × ℝ × ℝ → SL₂(ℝ)`, proving
connectedness of $SL_2(\mathbb{R})$. -/
theorem preconnectedSpace_slTwoReal : PreconnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
  let Φ : Circle × ℝ × ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun ⟨z, t, x⟩ ↦
    ⟨!![(z : ℂ).re * Real.exp t,
        (z : ℂ).re * Real.exp t * x - (z : ℂ).im * Real.exp (-t);
        (z : ℂ).im * Real.exp t,
        (z : ℂ).im * Real.exp t * x + (z : ℂ).re * Real.exp (-t)], by
      rw [Matrix.det_fin_two_of]
      have hreim : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have h1 : Complex.normSq (z : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
        simpa [Complex.normSq_apply, sq] using h1
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ((z : ℂ).re * Real.exp t) * ((z : ℂ).im * Real.exp t * x + (z : ℂ).re * Real.exp (-t)) -
            ((z : ℂ).re * Real.exp t * x - (z : ℂ).im * Real.exp (-t)) * ((z : ℂ).im * Real.exp t)
          = ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * (Real.exp t * Real.exp (-t)) := by ring
        _ = 1 := by rw [hreim, hexp, one_mul]⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hre : Continuous fun p : Circle × ℝ × ℝ ↦ (p.1 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have him : Continuous fun p : Circle × ℝ × ℝ ↦ (p.1 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous fun p : Circle × ℝ × ℝ ↦ p.2.1 := continuous_fst.comp continuous_snd
    have hx : Continuous fun p : Circle × ℝ × ℝ ↦ p.2.2 := continuous_snd.comp continuous_snd
    fin_cases i <;> fin_cases j <;> dsimp [Φ]
    · exact hre.mul (Real.continuous_exp.comp ht)
    · exact ((hre.mul (Real.continuous_exp.comp ht)).mul hx).sub
        (him.mul (Real.continuous_exp.comp ht.neg))
    · exact him.mul (Real.continuous_exp.comp ht)
    · exact ((him.mul (Real.continuous_exp.comp ht)).mul hx).add
        (hre.mul (Real.continuous_exp.comp ht.neg))
  have hΦ_surj : Function.Surjective Φ := fun g ↦ by
    set a := g.1 0 0
    set b := g.1 0 1
    set c := g.1 1 0
    set d := g.1 1 1
    have hdet : a * d - b * c = 1 := by
      rw [← Matrix.det_fin_two g.1]
      exact g.2
    have hsq_pos : 0 < a ^ 2 + c ^ 2 := by
      by_contra hle
      push Not at hle
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
      have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
      rw [ha0, hc0] at hdet
      norm_num at hdet
    set r := Real.sqrt (a ^ 2 + c ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hr_sq : r ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt hsq_pos.le
    let z : Circle := ⟨⟨a / r, c / r⟩, mem_sphere_zero_iff_norm.mpr <| by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      dsimp
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp [hr0]
      linarith⟩
    refine ⟨(z, Real.log r, (a * b + c * d) / r ^ 2), Subtype.ext ?_⟩
    ext i j
    have hexp_t : Real.exp (Real.log r) = r := Real.exp_log hr_pos
    have hexp_nt : Real.exp (-Real.log r) = r⁻¹ := by rw [Real.exp_neg, hexp_t]
    have hr0 : r ≠ 0 := hr_pos.ne'
    fin_cases i <;> fin_cases j <;> dsimp [Φ, z] <;> rw [hexp_t]
    · change a / r * r = a; field_simp [hr0]
    · change a / r * r * ((a * b + c * d) / r ^ 2) - c / r * Real.exp (-Real.log r) = b
      rw [hexp_nt]
      field_simp [hr0]
      linear_combination b * (-hr_sq) + c * hdet
    · change c / r * r = c; field_simp [hr0]
    · change c / r * r * ((a * b + c * d) / r ^ 2) + a / r * Real.exp (-Real.log r) = d
      rw [hexp_nt]
      field_simp [hr0]
      linear_combination d * (-hr_sq) - a * hdet
  have hpre : IsPreconnected (Set.range Φ) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image Φ hΦ_cont.continuousOn
  rw [hΦ_surj.range_eq] at hpre
  exact ⟨hpre⟩

/-- $SL_2(\mathbb{R})$ is generated by `exp(𝔰𝔩₂(ℝ))` (and hence by `ιK(Unit) ∪ exp(𝔰𝔩₂(ℝ))`). -/
theorem subgroup_closure_slTwoReal_eq_top :
    let _ := slTwoRealChartedSpace
    let _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
      (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp
        hasSmoothRealLieStructure_slTwoReal
    Subgroup.closure
      (Set.range (1 : Unit →* Matrix.SpecialLinearGroup (Fin 2) ℝ) ∪
        Set.range (lieExp (I := 𝓡 3) (G := Matrix.SpecialLinearGroup (Fin 2) ℝ))) = ⊤ := by
  let _ := slTwoRealChartedSpace
  have _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp
      hasSmoothRealLieStructure_slTwoReal
  have _ : PreconnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := preconnectedSpace_slTwoReal
  exact subgroup_closure_k_lieExp_eq_top (1 : Unit →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
    fun g ↦ ⟨(), isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ _)⟩

/-- The defining `2`-dimensional representation `slTwoRealStdRep` of $SL_2(\mathbb{R})$ is a
Casselman–Wallach representation with respect to `ContRepresentation.slOpScale`. -/
theorem isCasselmanWallach_slTwoRealStdRep :
    let _ := slTwoRealChartedSpace
    PaperLib.ContRepresentation.IsCasselmanWallach (𝓡 3) slTwoRealStdRep
      ContRepresentation.slOpScale := by
  let _ := slTwoRealChartedSpace
  have _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp hasSmoothRealLieStructure_slTwoReal
  have hjc : slTwoRealStdRep.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hcoe : Continuous
        (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
      continuous_subtype_val
    have heq : (fun p : Matrix.SpecialLinearGroup (Fin 2) ℝ × (Fin 2 → ℂ) ↦
        slTwoRealStdRep p.1 p.2 i) =
        fun p ↦ (p.1.1 i 0 : ℂ) * p.2 0 + (p.1.1 i 1 : ℂ) * p.2 1 :=
      funext fun p ↦ by rw [slTwoRealStdRep_apply, Fin.sum_univ_two]
    rw [heq]
    have hent : ∀ j : Fin 2,
        Continuous fun p : Matrix.SpecialLinearGroup (Fin 2) ℝ × (Fin 2 → ℂ) ↦
          (p.1.1 i j : ℂ) * p.2 j := fun j ↦
      (Complex.continuous_ofReal.comp ((continuous_apply j).comp
        ((continuous_apply i).comp (hcoe.comp continuous_fst)))).mul
        ((continuous_apply j).comp continuous_snd)
    exact (hent 0).add (hent 1)
  refine
    { isFrechet := IsFrechetSpace.of_normed
      isJointlyContinuous := hjc
      isModerateGrowth := by
        rw [ContRepresentation.isModerateGrowth_iff_normedSpace slTwoRealStdRep
          (ContRepresentation.isGroupScale_slOpScale (n := 2)).one_le]
        refine ⟨2, 1, two_pos, fun g v ↦ ?_⟩
        rw [pow_one, pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg zero_le_two
          ((ContRepresentation.isGroupScale_slOpScale (n := 2)).nonneg g)) (norm_nonneg v))]
        intro i
        rw [slTwoRealStdRep_apply, Fin.sum_univ_two]
        have hent_le : ∀ j : Fin 2, |g.1 i j| ≤ ContRepresentation.slOpScale g := fun j ↦ by
          rw [ContRepresentation.slOpScale_def, ContRepresentation.glOpScale_def]
          refine le_trans ?_ (le_max_left _ _)
          let A := LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (g.toGL : Matrix (Fin 2) (Fin 2) ℝ))
          let ej : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℝ) j
          have hej : ‖ej‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 j
          have hcomp : A ej i = g.1 i j := by
            change (Matrix.toEuclideanLin g.1 ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i =
              g.1 i j
            rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
            simp only [Fin.sum_univ_two]
            fin_cases i <;> simp
          calc |g.1 i j| = ‖A ej i‖ := by rw [hcomp, Real.norm_eq_abs]
            _ ≤ ‖A ej‖ := PiLp.norm_apply_le (A ej) i
            _ ≤ ‖A‖ * ‖ej‖ := A.le_opNorm ej
            _ = ‖A‖ := by rw [hej, mul_one]
        have hsc_nn : 0 ≤ ContRepresentation.slOpScale g :=
          (ContRepresentation.isGroupScale_slOpScale (n := 2)).nonneg g
        calc ‖(g.1 i 0 : ℂ) * v 0 + (g.1 i 1 : ℂ) * v 1‖
            ≤ ‖(g.1 i 0 : ℂ) * v 0‖ + ‖(g.1 i 1 : ℂ) * v 1‖ := norm_add_le _ _
          _ = |g.1 i 0| * ‖v 0‖ + |g.1 i 1| * ‖v 1‖ := by
              simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ContRepresentation.slOpScale g * ‖v‖ + ContRepresentation.slOpScale g * ‖v‖ :=
              add_le_add
                (mul_le_mul (hent_le 0) (norm_le_pi_norm v 0) (norm_nonneg _) hsc_nn)
                (mul_le_mul (hent_le 1) (norm_le_pi_norm v 1) (norm_nonneg _) hsc_nn)
          _ = 2 * ContRepresentation.slOpScale g * ‖v‖ := by ring
      isLieSmoothVector := isLieSmoothVector_of_finiteDimensional hjc }

/-- Every one-parameter matrix coefficient of `slTwoRealStdRep` on $SL_2(\mathbb{R})$ is globally
real-analytic on `ℝ`. -/
theorem analyticAt_slTwoRealStdRep_matrixCoeff
    (X : let _ := slTwoRealChartedSpace
      let _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
        (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp
          hasSmoothRealLieStructure_slTwoReal
      LeftInvariantDerivation (𝓡 3) (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (v : Fin 2 → ℂ) (φ : StrongDual ℂ (Fin 2 → ℂ))
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t₀ : ℝ) :
    let _ := slTwoRealChartedSpace
    let _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
      (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp
        hasSmoothRealLieStructure_slTwoReal
    AnalyticAt ℝ (fun s : ℝ ↦ repMatrixCoeff slTwoRealStdRep v φ (g * lieExp (s • X))) t₀ := by
  let _ := slTwoRealChartedSpace
  let _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp
      hasSmoothRealLieStructure_slTwoReal
  exact analyticAt_repMatrixCoeff_finiteDimensional
    isCasselmanWallach_slTwoRealStdRep.isJointlyContinuous X v φ g t₀

/-- The `ℂ`-submodule of purely algebraic `𝔰𝔩₂(ℝ)`-intertwiners on `Fin 2 → ℂ` for
`slTwoRealStdRep`. -/
@[expose] noncomputable def slTwoRealStdRepLieSubmodule :
    Submodule ℂ ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
  let _ := slTwoRealChartedSpace
  let _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp hasSmoothRealLieStructure_slTwoReal
  { carrier :=
      {f | ∀ (X : LeftInvariantDerivation (𝓡 3) (Matrix.SpecialLinearGroup (Fin 2) ℝ))
        (v : Fin 2 → ℂ),
        f (frechetLieDeriv slTwoRealChartedSpace X slTwoRealStdRep v) =
          frechetLieDeriv slTwoRealChartedSpace X slTwoRealStdRep (f v)}
    zero_mem' := fun X _ ↦
      (map_zero (frechetLieDerivLinearMap slTwoRealChartedSpace X
        isCasselmanWallach_slTwoRealStdRep.isLieSmoothVector)).symm
    add_mem' := fun {f₁ f₂} hf₁ hf₂ X v ↦ by
      change f₁ _ + f₂ _ = frechetLieDeriv slTwoRealChartedSpace X slTwoRealStdRep (f₁ v + f₂ v)
      rw [hf₁ X v, hf₂ X v]
      exact (map_add (frechetLieDerivLinearMap slTwoRealChartedSpace X
        isCasselmanWallach_slTwoRealStdRep.isLieSmoothVector) (f₁ v) (f₂ v)).symm
    smul_mem' := fun c {f} hf X v ↦ by
      change c • f _ = frechetLieDeriv slTwoRealChartedSpace X slTwoRealStdRep (c • f v)
      rw [hf X v]
      exact (map_smul (frechetLieDerivLinearMap slTwoRealChartedSpace X
        isCasselmanWallach_slTwoRealStdRep.isLieSmoothVector) c (f v)).symm }

/-- **Concrete Globalization Equivalence on $SL_2(\mathbb{R})$ (`slTwoRealStdRep`)**: continuous
$SL_2(\mathbb{R})$-endomorphisms of `slTwoRealStdRep` correspond canonically and bijectively to
purely algebraic `𝔰𝔩₂(ℝ)`-intertwiners via Fréchet ODE lifting. -/
@[expose] noncomputable def slTwoRealStdRepGlobalizationEquiv :
    (slTwoRealStdRep →ⁱL slTwoRealStdRep) ≃ₗ[ℂ] slTwoRealStdRepLieSubmodule := by
  let _ := slTwoRealChartedSpace
  have _ : LieGroup (𝓡 3) ∞ (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (hasSmoothRealLieStructure_iff 3 _ slTwoRealChartedSpace).mp hasSmoothRealLieStructure_slTwoReal
  have _ : IsFrechetSpace ℂ (Fin 2 → ℂ) := IsFrechetSpace.of_normed
  have hcw := isCasselmanWallach_slTwoRealStdRep
  refine
    { toFun := fun T ↦
        ⟨T.toContinuousLinearMap.toLinearMap, fun X v ↦
          map_frechetLieDeriv_of_contIntertwining X T (hcw.isLieSmoothVector v)⟩
      invFun := fun f ↦
        { toContinuousLinearMap := f.1.toContinuousLinearMap
          isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun v ↦
            contGKIntertwiner_lift_frechet
              (1 : Unit →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
              subgroup_closure_slTwoReal_eq_top
              hcw.isJointlyContinuous hcw.isJointlyContinuous
              hcw.isLieSmoothVector hcw.isLieSmoothVector
              (by simp : Dense ((⊤ : Submodule ℂ (Fin 2 → ℂ)) : Set (Fin 2 → ℂ)))
              f.1.toContinuousLinearMap
              (fun _ v _ ↦ by simp) (fun X v _ ↦ f.2 X v) g v }
      left_inv := fun T ↦ ContIntertwiningMap.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }

/-- Pointwise evaluation of `slTwoRealStdRepGlobalizationEquiv`. -/
@[simp]
theorem slTwoRealStdRepGlobalizationEquiv_apply
    (T : slTwoRealStdRep →ⁱL slTwoRealStdRep) (v : Fin 2 → ℂ) :
    (slTwoRealStdRepGlobalizationEquiv T).1 v = T v :=
  rfl

/-- Pointwise evaluation of `slTwoRealStdRepGlobalizationEquiv.symm`. -/
@[simp]
theorem slTwoRealStdRepGlobalizationEquiv_symm_apply
    (f : slTwoRealStdRepLieSubmodule) (v : Fin 2 → ℂ) :
    slTwoRealStdRepGlobalizationEquiv.symm f v = f.1 v :=
  rfl

/-- **Concrete Unique Equivalence Lifting on $SL_2(\mathbb{R})$ (`slTwoRealStdRep`)**: every purely
algebraic `𝔰𝔩₂(ℝ)`-automorphism of `Fin 2 → ℂ` upgrades uniquely to a continuous
$SL_2(\mathbb{R})$-automorphism of `slTwoRealStdRep`. -/
theorem slTwoRealStdRep_globalization_unique_equiv (f : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))
    (hf : f.toLinearMap ∈ slTwoRealStdRepLieSubmodule) :
    ∃! E : slTwoRealStdRep.Equiv slTwoRealStdRep, ∀ v, E v = f v := by
  let T := slTwoRealStdRepGlobalizationEquiv.symm ⟨f.toLinearMap, hf⟩
  let E : slTwoRealStdRep.Equiv slTwoRealStdRep :=
    { toContinuousLinearEquiv :=
        { toLinearEquiv := f
          continuous_toFun := f.toLinearMap.continuous_of_finiteDimensional
          continuous_invFun := f.symm.toLinearMap.continuous_of_finiteDimensional }
      cont := f.toLinearMap.continuous_of_finiteDimensional
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext (T.isIntertwining g) }
  refine ⟨E, fun _ ↦ rfl, fun E' hE' ↦ ?_⟩
  exact ContRepresentation.Equiv.ext (funext hE')

/-! #### 2c. `K`-Admissible Finite `K`-Types and Anti-Collapse Separations -/

/-- Instantiation of `kAdmissible_finiteKTypes` on the adjoint `(sl₂(ℂ), SO(2))`-module
`LieModule.slTwoCircleAd`. -/
theorem slTwoCircleAd_finiteKTypes {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ Circle W) [σ.IsIrreducible] :
    FiniteDimensional ℂ (Representation.IntertwiningMap σ LieModule.slTwoCircleAd) ∧
    FiniteDimensional ℂ (kTypeIsotypicSubmodule LieModule.slTwoCircleAd σ) ∧
    Module.finrank ℂ (kTypeIsotypicSubmodule LieModule.slTwoCircleAd σ) =
      Module.finrank ℂ (Representation.IntertwiningMap σ LieModule.slTwoCircleAd) *
        Module.finrank ℂ W :=
  kAdmissible_finiteKTypes
    ((LieModule.isHarishChandraModule_iff _ _).mp LieModule.slTwoCircleAd_isHarishChandraModule).2.1
    σ

/-- The adjoint `(sl₂(ℂ), SO(2))`-module `LieModule.slTwoCircleAd` has finite length. -/
theorem isFiniteLengthGKModule_slTwoCircleAd :
    IsFiniteLengthGKModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) LieModule.slTwoCircleAd :=
  isFiniteLengthGKModule_of_finiteDimensional LieModule.slTwoCircleAd

/-- Instantiation of `kAdmissible_finiteKTypes` on the infinite-dimensional
`(sl₂(ℂ), SO(2))` Verma module `LieModule.slTwoVermaCircleRep`. -/
theorem slTwoVerma_finiteKTypes {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ Circle W) [σ.IsIrreducible] :
    FiniteDimensional ℂ (Representation.IntertwiningMap σ LieModule.slTwoVermaCircleRep) ∧
    FiniteDimensional ℂ (kTypeIsotypicSubmodule LieModule.slTwoVermaCircleRep σ) ∧
    Module.finrank ℂ (kTypeIsotypicSubmodule LieModule.slTwoVermaCircleRep σ) =
      Module.finrank ℂ (Representation.IntertwiningMap σ LieModule.slTwoVermaCircleRep) *
        Module.finrank ℂ W :=
  kAdmissible_finiteKTypes
    ((LieModule.isHarishChandraModule_iff _ _).mp LieModule.slTwoVerma_isHarishChandraModule).2.1 σ

/-- **Anti-collapse separation (`K`-finite ≠ `K`-admissible)**: the trivial representation of any
monoid `K` on the infinite-dimensional direct sum `ℕ →₀ ℂ` is `K`-finite yet NOT `K`-admissible,
because the trivial `K`-type occurs with infinite multiplicity. -/
theorem not_isKAdmissible_finsupp_trivial (K : Type*) [Monoid K] :
    LieModule.IsKFinite (Representation.trivial ℂ K (ℕ →₀ ℂ)) ∧
      ¬ LieModule.IsKAdmissible (Representation.trivial ℂ K (ℕ →₀ ℂ)) := by
  constructor
  · rw [LieModule.isKFinite_iff]
    intro v
    exact FiniteDimensional.span_of_finite ℂ
      ((Set.finite_singleton v).subset fun _ ⟨_, h⟩ ↦ h.symm)
  · intro hadm
    have _ : FiniteDimensional ℂ
        (Representation.IntertwiningMap (Representation.trivial ℂ K ℂ)
          (Representation.trivial ℂ K (ℕ →₀ ℂ))) :=
      hadm.finiteDimensional_intertwiningMap (Representation.trivial ℂ K ℂ)
    let e : ℕ → Representation.IntertwiningMap (Representation.trivial ℂ K ℂ)
        (Representation.trivial ℂ K (ℕ →₀ ℂ)) := fun n ↦
      { toLinearMap := LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (Finsupp.single n (1 : ℂ))
        isIntertwining' := fun _ ↦ rfl }
    have hind : LinearIndependent ℂ e := by
      rw [linearIndependent_iff'ₛ]
      intro s c d hsum i hi
      have hrew : ∀ u : ℕ → ℂ, (∑ j ∈ s, u j • e j) (1 : ℂ) i =
          ∑ j ∈ s, u j * (Finsupp.single j (1 : ℂ) i) := fun u ↦ by
        rw [Representation.IntertwiningMap.sum_apply]
        clear hsum hi c d
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          congr 1
          change (u a • ((1 : ℂ) • Finsupp.single a (1 : ℂ))) i = _
          by_cases h : a = i
          · subst h; simp
          · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      have h1 := congrArg (fun f : Representation.IntertwiningMap
        (Representation.trivial ℂ K ℂ) (Representation.trivial ℂ K (ℕ →₀ ℂ)) ↦ f (1 : ℂ) i) hsum
      rw [hrew c, hrew d,
        Finset.sum_eq_single i (fun j _ hji ↦ by rw [Finsupp.single_eq_of_ne hji.symm, mul_zero])
          (fun h ↦ (h hi).elim),
        Finset.sum_eq_single i (fun j _ hji ↦ by rw [Finsupp.single_eq_of_ne hji.symm, mul_zero])
          (fun h ↦ (h hi).elim)] at h1
      simpa using h1
    have _ : Finite ℕ := hind.finite
    exact _root_.not_finite ℕ

/-- The sign representation of the discrete `2`-element Lie group `ℤˣ` on `ℂ`, acting by
`u ↦ (u.val : ℂ) • id`. -/
@[expose] noncomputable def unitsIntSignRep : ContRepresentation ℂ ℤˣ ℂ where
  toMonoidHom :=
    { toFun := fun u ↦ ((u : ℤ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := ContinuousLinearMap.ext fun z ↦ by
        change (((1 : ℤˣ) : ℤ) : ℂ) * z = z
        rw [Units.val_one, Int.cast_one, one_mul]
      map_mul' := fun u v ↦ ContinuousLinearMap.ext fun z ↦ by
        change ((((u * v : ℤˣ) : ℤ) : ℂ) * z) = ((u : ℤ) : ℂ) * (((v : ℤ) : ℂ) * z)
        rw [Units.val_mul, Int.cast_mul, mul_assoc] }

/-- **Anti-collapse separation (component generation is necessary for globalization lifting)**: on
the disconnected `0`-dimensional real Lie group `ℤˣ` (with trivial subgroup `K = Unit`, so
`ιK(K) · G° = {1} ≠ ℤˣ`), the identity map `LinearMap.id` intertwines `ιK(Unit)` and
`frechetLieDeriv` between the trivial and sign representations on `ℂ`, yet no nonzero continuous
`ℤˣ`-intertwiner exists between them. -/
theorem disconnected_gkIntertwiner_not_groupIntertwiner :
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ := ChartedSpace.ofDiscreteTopology
    have hman : let _ := cs; IsManifold (𝓡 0) ∞ ℤˣ := IsManifold.of_discreteTopology ∞
    have _ : let _ := cs; LieGroup (𝓡 0) ∞ ℤˣ :=
      { hman with
        contMDiff_mul := contMDiff_of_discreteTopology
        contMDiff_inv := contMDiff_of_discreteTopology }
    (∀ (k : Unit) (z : ℂ),
        (ContRepresentation.trivial ℂ ℤˣ ℂ) ((1 : Unit →* ℤˣ) k) z =
          unitsIntSignRep ((1 : Unit →* ℤˣ) k) z) ∧
    (∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 0) ℤˣ) (z : ℂ),
        frechetLieDeriv cs X (ContRepresentation.trivial ℂ ℤˣ ℂ) z =
          frechetLieDeriv cs X unitsIntSignRep z) ∧
    ∀ f : ContRepresentation.trivial ℂ ℤˣ ℂ →ⁱL unitsIntSignRep, f = 0 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ := ChartedSpace.ofDiscreteTopology
  have hman : let _ := cs; IsManifold (𝓡 0) ∞ ℤˣ := IsManifold.of_discreteTopology ∞
  have _ : let _ := cs; LieGroup (𝓡 0) ∞ ℤˣ :=
    { hman with
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  refine ⟨fun _ _ ↦ by simp [unitsIntSignRep], fun X z ↦ ?_, fun f ↦ ?_⟩
  · let _ := cs
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 0) ℤˣ) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have hcont : Continuous (fun t : ℝ ↦ lieExp (I := 𝓡 0) (G := ℤˣ) (t • X)) :=
      (contMDiff_lieExp (I := 𝓡 0) (G := ℤˣ)).continuous.comp
        (continuous_id.smul continuous_const)
    have hexp : ∀ t : ℝ, lieExp (I := 𝓡 0) (G := ℤˣ) (t • X) = 1 := fun t ↦ by
      have hconn : IsConnected (Set.range fun s : ℝ ↦ lieExp (I := 𝓡 0) (G := ℤˣ) (s • X)) :=
        isConnected_range hcont
      have h1mem : (1 : ℤˣ) ∈ Set.range fun s : ℝ ↦ lieExp (I := 𝓡 0) (G := ℤˣ) (s • X) :=
        ⟨0, by simp [zero_smul, lieExp_zero]⟩
      have hmem : lieExp (I := 𝓡 0) (G := ℤˣ) (t • X) ∈ connectedComponent (1 : ℤˣ) :=
        hconn.isPreconnected.subset_connectedComponent h1mem ⟨t, rfl⟩
      rwa [connectedComponent_eq_singleton] at hmem
    have hsm1 : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 0)
        (ContRepresentation.trivial ℂ ℤˣ ℂ) z := by
      rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
      exact contMDiff_of_discreteTopology
    have hsm2 : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 0) unitsIntSignRep z := by
      rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
      exact contMDiff_of_discreteTopology
    rw [frechetLieDeriv_eq_smoothLieDeriv X hsm1, frechetLieDeriv_eq_smoothLieDeriv X hsm2]
    change deriv (fun t : ℝ ↦ (ContRepresentation.trivial ℂ ℤˣ ℂ) (lieExp (t • X)) z) 0 =
      deriv (fun t : ℝ ↦ unitsIntSignRep (lieExp (t • X)) z) 0
    simp [hexp]
  · apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro z
    have hneg := f.isIntertwining (-1 : ℤˣ) z
    change f z = (((-1 : ℤˣ) : ℤ) : ℂ) • f z at hneg
    norm_num at hneg
    have h2 : (2 : ℂ) * f z = 0 := by
      calc (2 : ℂ) * f z = f z + f z := by ring
        _ = f z + -f z := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end ConcreteRealizations

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
