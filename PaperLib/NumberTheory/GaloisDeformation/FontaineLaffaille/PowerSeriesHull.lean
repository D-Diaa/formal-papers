/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.Defs
public import PaperLib.NumberTheory.ModularityLifting.Patching
public import PaperLib.NumberTheory.GaloisDeformation.Subfunctor
public import PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial

/-!
# Formally Smooth Functors and Formal Power Series Deformation Hulls

This module develops the formal smoothness criterion for covariant functors on the Artinian local
coefficient category `TauCeti.Deformation.ArtinLocalAlg Λ k`, constructs the separated
total-degree filtration and nilpotent evaluation calculus on `MvPowerSeries (Fin d) O`, proves the
formal power series hull isomorphism
$\mathcal{O}\llbracket X_1, \dots, X_d \rrbracket \xrightarrow{\sim} R$ for unobstructed
presentations (Schlessinger, *Trans. Amer. Math. Soc.* **130** (1968), 208–222; Mazur, *Deforming
Galois Representations* (1989); Clozel, Harris, and Taylor, *Publ. Math. Inst. Hautes Études Sci.*
**108** (2008), Corollary 2.4.3), and establishes sharpness via the obstructed dual square
counterexample:

1. **Formal smoothness and the $d$-parameter maximal-ideal model**: `IsFormallySmoothFunctor`,
   invariance under natural isomorphism `IsFormallySmoothFunctor.of_iso`, the $d$-coordinate
   maximal-ideal functor `maximalIdealPiFunctor`, its predeformation and surjective-pullback
   instances, `isFormallySmooth_maximalIdealPiFunctor`, the $k$-linear tangent equivalence
   `maximalIdealPiTangentLinearEquiv`, and `finrank_tangent_maximalIdealPiFunctor`.
2. **Total-degree power-series filtration, nilpotent evaluation, and smooth presentation
   isomorphism**: the total-degree-$m$ ideals `mvPowerSeriesDegIdeal`, antitonicity, base cases
   $J_0 = \top$ and $J_1 = \ker(\epsilon_d)$, Hausdorff separation
   `iInf_mvPowerSeriesDegIdeal_eq_bot`, the explicit finite multi-index evaluator
   `mvPowerSeriesEvalNilpotentAlgHom` into nilpotent tuples, and the unobstructed presentation
   isomorphism `powerSeriesSmoothPresentationAlgEquiv`.
3. **Obstructed sharpness counterexample**: 1-dimensional tangent space
   `finrank_tangent_truncatedDualSquare` together with failure of formal smoothness
   `not_isFormallySmooth_truncatedDualSquare` for $h_{k[\varepsilon]}$ along the canonical small
   extension $k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$.

## Main declarations

* `NumberTheory.FontaineLaffaille.IsFormallySmoothFunctor`,
  `NumberTheory.FontaineLaffaille.IsFormallySmoothFunctor.of_iso`,
  `NumberTheory.FontaineLaffaille.maximalIdealPiFunctor`,
  `NumberTheory.FontaineLaffaille.isFormallySmooth_maximalIdealPiFunctor`,
  `NumberTheory.FontaineLaffaille.maximalIdealPiTangentLinearEquiv`,
  `NumberTheory.FontaineLaffaille.finrank_tangent_maximalIdealPiFunctor`
* `NumberTheory.FontaineLaffaille.mvPowerSeriesDegIdeal`,
  `NumberTheory.FontaineLaffaille.mvPowerSeriesDegIdeal_one_eq_augIdeal`,
  `NumberTheory.FontaineLaffaille.iInf_mvPowerSeriesDegIdeal_eq_bot`,
  `NumberTheory.FontaineLaffaille.boundedDegMultiIndices`,
  `NumberTheory.FontaineLaffaille.mvPowerSeriesEvalNilpotentAlgHom`,
  `NumberTheory.FontaineLaffaille.powerSeriesSmoothPresentationAlgEquiv`
* `NumberTheory.FontaineLaffaille.finrank_tangent_truncatedDualSquare`,
  `NumberTheory.FontaineLaffaille.not_isFormallySmooth_truncatedDualSquare`
-/

public section

open CategoryTheory DualNumber TrivSqZeroExt Polynomial
open TauCeti.Deformation

namespace PaperLib.NumberTheory.FontaineLaffaille

/-! ### 1. Formal smoothness of deformation functors and the $d$-coordinate model -/

/-- A covariant functor $F : \mathcal{C}_\Lambda \to \mathsf{Set}$ is **formally smooth** if for
every morphism $f : A' \to A$ in `ArtinLocalAlg Λ k` whose underlying $\Lambda$-algebra map is
surjective, the induced pushforward map $F(f) : F(A') \to F(A)$ is surjective. -/
@[expose] def IsFormallySmoothFunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (F : ArtinLocalAlg Λ k ⥤ Type*) : Prop :=
  ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A),
    Function.Surjective f.hom.left.hom → Function.Surjective (F.map f)

/-- Definitional unfolding of `IsFormallySmoothFunctor`. -/
theorem isFormallySmoothFunctor_def {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (F : ArtinLocalAlg Λ k ⥤ Type*) :
    IsFormallySmoothFunctor F =
      ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A),
        Function.Surjective f.hom.left.hom → Function.Surjective (F.map f) :=
  rfl

/-- Logical characterization of `IsFormallySmoothFunctor`. -/
@[grind =]
theorem isFormallySmoothFunctor_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (F : ArtinLocalAlg Λ k ⥤ Type*) :
    IsFormallySmoothFunctor F ↔
      ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A),
        Function.Surjective f.hom.left.hom → Function.Surjective (F.map f) :=
  Iff.rfl

namespace IsFormallySmoothFunctor

/-- Formal smoothness transfers across any natural isomorphism $F \cong G$ of functors on
`ArtinLocalAlg Λ k`. -/
theorem of_iso.{u, v, w} {Λ : Type u} [CommRing Λ] {k : Type v}
    [Field k] [Algebra Λ k] {F G : ArtinLocalAlg Λ k ⥤ Type w}
    (hF : IsFormallySmoothFunctor F) (e : F ≅ G) : IsFormallySmoothFunctor G := by
  intro A' A f hf y
  obtain ⟨x', hx'⟩ := hF f hf (e.inv.app A y)
  refine ⟨e.hom.app A' x', ?_⟩
  rw [← NatTrans.naturality_apply e.hom f x', hx']
  exact congrArg (fun η : G ⟶ G ↦ η.app A y) e.inv_hom_id

end IsFormallySmoothFunctor

/-- Equivalence of `IsFormallySmoothFunctor` across a natural isomorphism $F \cong G$. -/
theorem isFormallySmoothFunctor_congr.{u, v, w} {Λ : Type u} [CommRing Λ] {k : Type v}
    [Field k] [Algebra Λ k] {F G : ArtinLocalAlg Λ k ⥤ Type w} (e : F ≅ G) :
    IsFormallySmoothFunctor F ↔ IsFormallySmoothFunctor G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The $d$-parameter maximal-ideal coordinate functor $A \mapsto (\mathrm{Fin}\,d \to
\mathfrak{m}_A)$ on `ArtinLocalAlg Λ k`. -/
@[expose] def maximalIdealPiFunctor (Λ k : Type*) [CommRing Λ] [Field k] [Algebra Λ k] (d : ℕ) :
    ArtinLocalAlg Λ k ⥤ Type _ where
  obj A := Fin d → IsLocalRing.maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun s i ↦ maximalIdealFunctor.map f (s i)

/-- Coordinatewise evaluation of `maximalIdealPiFunctor` on morphisms. -/
@[simp, grind =]
theorem maximalIdealPiFunctor_map_apply {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {d : ℕ} {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (s : (maximalIdealPiFunctor Λ k d).obj A) (i : Fin d) :
    (maximalIdealPiFunctor Λ k d).map f s i = maximalIdealFunctor.map f (s i) :=
  rfl

/-- `maximalIdealPiFunctor Λ k d` satisfies Schlessinger's Condition $(H_0)$ since
$\mathfrak{m}_k = \{0\}$. -/
@[expose]
instance instIsPredeformationFunctorMaximalIdealPiFunctor (Λ k : Type*) [CommRing Λ] [Field k]
    [Algebra Λ k] (d : ℕ) :
    IsPredeformationFunctor (maximalIdealPiFunctor Λ k d) where
  nonempty_residue := ⟨fun _ ↦ 0⟩
  subsingleton_residue := ⟨fun s₁ s₂ ↦ funext fun i ↦
    @Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 (s₁ i) (s₂ i)⟩

/-- `maximalIdealPiFunctor Λ k d` preserves all surjective pullbacks in `ArtinLocalAlg Λ k` (and
hence satisfies Conditions $(H_1)$, $(H_2)$, and $(H_4)$). -/
@[expose] instance instPreservesSurjectivePullbacksMaximalIdealPiFunctor (Λ k : Type*) [CommRing Λ]
    [Field k] [Algebra Λ k] (d : ℕ) :
    PreservesSurjectivePullbacks (maximalIdealPiFunctor Λ k d) where
  bijective_pullbackComparison {_ _ _} f g hg := by
    let e := Equiv.ofBijective _ (PreservesSurjectivePullbacks.bijective_pullbackComparison
      (F := maximalIdealFunctor (Λ := Λ) (k := k)) f g hg)
    refine ⟨fun w₁ w₂ h ↦ funext fun i ↦ e.injective (FiberProductSet.ext
      (congrFun (congrArg (fun p ↦ p.1.1) h) i)
      (congrFun (congrArg (fun p ↦ p.1.2) h) i)), fun ⟨⟨u', u''⟩, huv⟩ ↦ ?_⟩
    refine ⟨fun i ↦ e.symm ⟨(u' i, u'' i), congrFun huv i⟩, FiberProductSet.ext
      (funext fun i ↦ congrArg (fun p ↦ p.1.1) (e.apply_symm_apply _))
      (funext fun i ↦ congrArg (fun p ↦ p.1.2) (e.apply_symm_apply _))⟩

/-- The single-coordinate maximal-ideal functor `maximalIdealFunctor` is formally smooth because
every morphism $f : A' \to A$ in `ArtinLocalAlg Λ k` satisfies $f^{-1}(\mathfrak{m}_A) =
\mathfrak{m}_{A'}$. -/
theorem isFormallySmooth_maximalIdealFunctor (Λ k : Type*) [CommRing Λ] [Field k] [Algebra Λ k] :
    IsFormallySmoothFunctor (maximalIdealFunctor (Λ := Λ) (k := k)) := by
  intro A' A f hf y
  obtain ⟨x, hx⟩ := hf y.1
  have hx_mem : x ∈ IsLocalRing.maximalIdeal A'.obj.left := by
    rw [← ArtinLocalAlg.comap_maximalIdeal_hom f, Ideal.mem_comap, hx]
    exact y.2
  exact ⟨⟨x, hx_mem⟩, Subtype.ext hx⟩

/-- For every $d \in \mathbb{N}$, the $d$-parameter maximal-ideal coordinate functor
`maximalIdealPiFunctor Λ k d` is formally smooth on `ArtinLocalAlg Λ k`. -/
theorem isFormallySmooth_maximalIdealPiFunctor (Λ k : Type*) [CommRing Λ] [Field k]
    [Algebra Λ k] (d : ℕ) :
    IsFormallySmoothFunctor (maximalIdealPiFunctor Λ k d) := by
  intro A' A f hf s
  have hcoord := fun i : Fin d ↦ isFormallySmooth_maximalIdealFunctor Λ k f hf (s i)
  choose t ht using hcoord
  exact ⟨t, funext ht⟩

/-- Projection onto the $i$-th maximal-ideal coordinate as a natural transformation
`maximalIdealPiFunctor Λ k d ⟶ maximalIdealFunctor`. -/
@[expose] def maximalIdealPiProj (Λ k : Type*) [CommRing Λ] [Field k] [Algebra Λ k]
    {d : ℕ} (i : Fin d) :
    maximalIdealPiFunctor Λ k d ⟶ maximalIdealFunctor (Λ := Λ) (k := k) where
  app _ := TypeCat.ofHom fun s ↦ s i

/-- Explicit $k$-linear isomorphism `TangentSpace (maximalIdealPiFunctor Λ k d) ≃ₗ[k] (Fin d → k)`
extracting the $d$ dual-number coordinates $(b_i \varepsilon)_{i \in \mathrm{Fin}\,d} \mapsto
(b_i)_{i \in \mathrm{Fin}\,d}$. -/
@[expose] noncomputable def maximalIdealPiTangentLinearEquiv (Λ k : Type*) [CommRing Λ] [Field k]
    [Algebra Λ k] (d : ℕ) :
    TangentSpace (maximalIdealPiFunctor Λ k d) ≃ₗ[k] (Fin d → k) :=
  { LinearMap.pi fun i : Fin d ↦
      (maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).toLinearMap.comp
        (tangentLinearMap (maximalIdealPiProj Λ k i)) with
    invFun := fun b ↦
      ⟨fun i ↦ ((maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).symm (b i)).val⟩
    left_inv := fun v ↦ by
      ext : 1
      funext i
      exact congrArg TangentSpace.val
        ((maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).symm_apply_apply ⟨v.val i⟩)
    right_inv := fun b ↦ funext fun i ↦
      (maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)).apply_symm_apply (b i) }

/-- Coordinatewise evaluation of `maximalIdealPiTangentLinearEquiv`. -/
@[simp, grind =]
theorem maximalIdealPiTangentLinearEquiv_apply {Λ k : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] {d : ℕ} (v : TangentSpace (maximalIdealPiFunctor Λ k d)) (i : Fin d) :
    maximalIdealPiTangentLinearEquiv Λ k d v i =
      maximalIdealTangentLinearEquiv (Λ := Λ) (k := k) ⟨v.val i⟩ :=
  rfl

/-- The intrinsic $k$-tangent space of `maximalIdealPiFunctor Λ k d` has exact vector-space
dimension $d$ over $k$. -/
theorem finrank_tangent_maximalIdealPiFunctor (Λ k : Type*) [CommRing Λ] [Field k]
    [Algebra Λ k] (d : ℕ) :
    Module.finrank k (TangentSpace (maximalIdealPiFunctor Λ k d)) = d := by
  rw [(maximalIdealPiTangentLinearEquiv Λ k d).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-! ### 2. Total-degree filtration ideals, nilpotent evaluators, and power-series hulls -/

private theorem apply_le_finsupp_sum {d : ℕ} (α : Fin d →₀ ℕ) (i : Fin d) :
    α i ≤ α.sum fun _ e ↦ e := by
  by_cases hi : α i = 0
  · rw [hi]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)

private theorem finsupp_sum_add {d : ℕ} (α β : Fin d →₀ ℕ) :
    ((α + β).sum fun _ e ↦ e) = (α.sum fun _ e ↦ e) + (β.sum fun _ e ↦ e) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- The **total-degree-$m$ ideal** $J_m \triangleleft \mathcal{O}\llbracket X_1, \dots, X_d
\rrbracket$ consisting of all formal power series whose monomial coefficients vanish in total
degree strictly less than $m$. -/
@[expose] def mvPowerSeriesDegIdeal (O : Type*) [CommRing O] (d m : ℕ) :
    Ideal (MvPowerSeries (Fin d) O) where
  carrier := {φ : MvPowerSeries (Fin d) O |
    ∀ α : Fin d →₀ ℕ, (α.sum fun _ e ↦ e) < m → MvPowerSeries.coeff α φ = 0}
  zero_mem' := fun α _ ↦ map_zero (MvPowerSeries.coeff α)
  add_mem' := fun {φ ψ} hφ hψ α hα ↦ by
    rw [map_add, hφ α hα, hψ α hα, add_zero]
  smul_mem' := fun ψ {φ} hφ α hα ↦ by
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
    have hle : (p.2.sum fun _ e ↦ e) ≤ (α.sum fun _ e ↦ e) := by
      rw [← hp_eq, finsupp_sum_add]
      exact Nat.le_add_left _ _
    rw [hφ p.2 (lt_of_le_of_lt hle hα), mul_zero]

/-- Membership in `mvPowerSeriesDegIdeal O d m` means vanishing of all monomial coefficients of
total degree strictly less than $m$. -/
@[grind =]
theorem mem_mvPowerSeriesDegIdeal_iff {O : Type*} [CommRing O] {d m : ℕ}
    {φ : MvPowerSeries (Fin d) O} :
    φ ∈ mvPowerSeriesDegIdeal O d m ↔
      ∀ α : Fin d →₀ ℕ, (α.sum fun _ e ↦ e) < m → MvPowerSeries.coeff α φ = 0 :=
  Iff.rfl

/-- The total-degree ideals `mvPowerSeriesDegIdeal O d m` form a decreasing (antitone) filtration
in $m \in \mathbb{N}$. -/
theorem mvPowerSeriesDegIdeal_antitone (O : Type*) [CommRing O] (d : ℕ) :
    Antitone (mvPowerSeriesDegIdeal O d) := by
  intro m₁ m₂ hm φ hφ α hα
  exact hφ α (lt_of_lt_of_le hα hm)

/-- At $m = 0$, `mvPowerSeriesDegIdeal O d 0` is the unit ideal $\top$. -/
@[simp]
theorem mvPowerSeriesDegIdeal_zero_eq_top (O : Type*) [CommRing O] (d : ℕ) :
    mvPowerSeriesDegIdeal O d 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_mvPowerSeriesDegIdeal_iff]
  intro α hα
  exact absurd hα (Nat.not_lt_zero _)

/-- At $m = 1$, `mvPowerSeriesDegIdeal O d 1` coincides with the augmentation ideal
`MvPowerSeries.augIdeal O d`. -/
theorem mvPowerSeriesDegIdeal_one_eq_augIdeal (O : Type*) [CommRing O] (d : ℕ) :
    mvPowerSeriesDegIdeal O d 1 = MvPowerSeries.augIdeal O d := by
  ext φ
  rw [mem_mvPowerSeriesDegIdeal_iff, MvPowerSeries.mem_augIdeal_iff,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun h ↦ h 0 (by simp), fun h0 α hα ↦ ?_⟩
  have hsum0 : (α.sum fun _ e ↦ e) = 0 := Nat.lt_one_iff.mp hα
  have hα0 : α = 0 := by
    ext i
    exact Nat.eq_zero_of_le_zero ((apply_le_finsupp_sum α i).trans hsum0.le)
  rwa [hα0]

/-- **Hausdorff separation of the total-degree filtration**: the intersection of all ideals
`mvPowerSeriesDegIdeal O d m` ($m \in \mathbb{N}$) in $\mathcal{O}\llbracket X_1, \dots, X_d
\rrbracket$ is the zero ideal $\bot$. -/
theorem iInf_mvPowerSeriesDegIdeal_eq_bot (O : Type*) [CommRing O] (d : ℕ) :
    (⨅ m : ℕ, mvPowerSeriesDegIdeal O d m) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Ideal.mem_bot]
  ext α
  rw [map_zero]
  have hmem : φ ∈ mvPowerSeriesDegIdeal O d ((α.sum fun _ e ↦ e) + 1) :=
    (Ideal.mem_iInf.mp hφ) ((α.sum fun _ e ↦ e) + 1)
  exact mem_mvPowerSeriesDegIdeal_iff.mp hmem α (Nat.lt_succ_self _)

/-- Explicit finite set of multi-indices $\alpha \in \mathrm{Fin}\,d \to_0 \mathbb{N}$ of total
degree strictly less than $M$, constructed by filtering the coordinate box $[0, M)^d$. -/
@[expose] noncomputable def boundedDegMultiIndices (d M : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range M).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter
    fun α ↦ (α.sum fun _ e ↦ e) < M

/-- A multi-index $\alpha : \mathrm{Fin}\,d \to_0 \mathbb{N}$ belongs to
`boundedDegMultiIndices d M` if and only if its total degree is strictly less than $M$. -/
@[simp, grind =]
theorem mem_boundedDegMultiIndices_iff {d M : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ boundedDegMultiIndices d M ↔ (α.sum fun _ e ↦ e) < M := by
  simp only [boundedDegMultiIndices, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨⟨⇑α, ?_, ?_⟩, hlt⟩⟩
  · intro i
    exact lt_of_le_of_lt (apply_le_finsupp_sum α i) hlt
  · exact Finsupp.equivFunOnFinite.symm_apply_apply α

private theorem evalMonomial_zero {B : Type*} [CommRing B] {d : ℕ} (x : Fin d → B) :
    (∏ i : Fin d, x i ^ (0 : Fin d →₀ ℕ) i) = 1 := by
  simp

private theorem evalMonomial_add {B : Type*} [CommRing B] {d : ℕ} (x : Fin d → B)
    (α β : Fin d →₀ ℕ) :
    (∏ i : Fin d, x i ^ (α + β) i) =
      (∏ i : Fin d, x i ^ α i) * (∏ i : Fin d, x i ^ β i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.add_apply, pow_add]

private theorem evalMonomial_single_one {B : Type*} [CommRing B] {d : ℕ} (x : Fin d → B)
    (i : Fin d) :
    (∏ j : Fin d, x j ^ (Finsupp.single i 1 : Fin d →₀ ℕ) j) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem evalNilpotent_C {O B : Type*} [CommRing O] [CommRing B] [Algebra O B]
    {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    (r : O) :
    (∑ α ∈ boundedDegMultiIndices d M,
        MvPowerSeries.coeff α (MvPowerSeries.C r : MvPowerSeries (Fin d) O) •
          ∏ i : Fin d, x i ^ α i) =
      algebraMap O B r := by
  by_cases hM : M = 0
  · subst hM
    have h1 : (1 : B) = 0 := by
      have h0 := hx 0 (Nat.zero_le _)
      rwa [evalMonomial_zero] at h0
    have hemp : boundedDegMultiIndices d 0 = ∅ := by
      ext α
      simp
    rw [hemp, Finset.sum_empty, Algebra.algebraMap_eq_smul_one, h1, smul_zero]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    rw [Finset.sum_eq_single (0 : Fin d →₀ ℕ)]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C,
        evalMonomial_zero, Algebra.algebraMap_eq_smul_one]
    · intro α _ hα0
      rw [MvPowerSeries.coeff_C_of_ne_zero hα0, zero_smul]
    · intro h0_mem
      exfalso
      apply h0_mem
      rw [mem_boundedDegMultiIndices_iff]
      simpa using hM_pos

/-- Given a commutative $\mathcal{O}$-algebra $B$ and a tuple $x : \mathrm{Fin}\,d \to B$ jointly
nilpotent of order $M$ ($\prod_i x_i^{\alpha_i} = 0$ whenever $\sum_i \alpha_i \ge M$), finite-sum
monomial evaluation defines an $\mathcal{O}$-algebra homomorphism
$\mathrm{ev}_x : \mathcal{O}\llbracket X_1, \dots, X_d \rrbracket \to B$. -/
@[expose] noncomputable def mvPowerSeriesEvalNilpotentAlgHom {O B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0) :
    MvPowerSeries (Fin d) O →ₐ[O] B where
  toFun φ :=
    ∑ α ∈ boundedDegMultiIndices d M, MvPowerSeries.coeff α φ • ∏ i : Fin d, x i ^ α i
  map_one' := by
    exact (evalNilpotent_C x M hx 1).trans (map_one (algebraMap O B))
  map_mul' φ ψ := by
    let S := boundedDegMultiIndices d M
    let g : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) → B := fun p ↦
      (MvPowerSeries.coeff p.1 φ * MvPowerSeries.coeff p.2 ψ) •
        ∏ i : Fin d, x i ^ (p.1 + p.2) i
    have hprod :
        (∑ β ∈ S, MvPowerSeries.coeff β φ • ∏ i : Fin d, x i ^ β i) *
          (∑ γ ∈ S, MvPowerSeries.coeff γ ψ • ∏ i : Fin d, x i ^ γ i) =
          ∑ p ∈ S ×ˢ S, g p := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g]
      rw [evalMonomial_add, smul_mul_smul_comm]
    rw [hprod]
    let T := (S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S
    have hfilter : (∑ p ∈ S ×ˢ S, g p) = ∑ p ∈ T, g p := by
      refine (Finset.sum_filter_of_ne fun p _ hne ↦ ?_).symm
      by_contra hnot
      have hge : M ≤ ((p.1 + p.2).sum fun _ e ↦ e) :=
        Nat.le_of_not_lt (mt mem_boundedDegMultiIndices_iff.mpr hnot)
      apply hne
      dsimp only [g]
      rw [hx (p.1 + p.2) hge, smul_zero]
    rw [hfilter]
    have hmaps : ∀ p ∈ T, p.1 + p.2 ∈ S := fun _ hp ↦ (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_lt : (α.sum fun _ e ↦ e) < M := mem_boundedDegMultiIndices_iff.mp hα
    have hset : (T.filter fun p ↦ p.1 + p.2 = α) = Finset.antidiagonal α := by
      ext p
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal]
      refine ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨⟨?_, ?_⟩, ?_⟩, hp⟩⟩
      · rw [mem_boundedDegMultiIndices_iff]
        have hle : (p.1.sum fun _ e ↦ e) ≤ (α.sum fun _ e ↦ e) := by
          rw [← hp, finsupp_sum_add]
          exact Nat.le_add_right _ _
        exact lt_of_le_of_lt hle hα_lt
      · rw [mem_boundedDegMultiIndices_iff]
        have hle : (p.2.sum fun _ e ↦ e) ≤ (α.sum fun _ e ↦ e) := by
          rw [← hp, finsupp_sum_add]
          exact Nat.le_add_left _ _
        exact lt_of_le_of_lt hle hα_lt
      · rwa [hp]
    rw [hset, MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [g]
    rw [Finset.mem_antidiagonal.mp hp]
  map_zero' := by
    simp only [map_zero, zero_smul, Finset.sum_const_zero]
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_add, add_smul]
  commutes' r := by
    exact evalNilpotent_C x M hx r

/-- Pointwise evaluation formula for `mvPowerSeriesEvalNilpotentAlgHom`. -/
theorem mvPowerSeriesEvalNilpotentAlgHom_apply {O B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    (φ : MvPowerSeries (Fin d) O) :
    mvPowerSeriesEvalNilpotentAlgHom x M hx φ =
      ∑ α ∈ boundedDegMultiIndices d M, MvPowerSeries.coeff α φ • ∏ i : Fin d, x i ^ α i :=
  rfl

/-- `mvPowerSeriesEvalNilpotentAlgHom` maps scalar series `MvPowerSeries.C a` to
`algebraMap O B a`. -/
@[simp, grind =]
theorem mvPowerSeriesEvalNilpotentAlgHom_C {O B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    (a : O) :
    mvPowerSeriesEvalNilpotentAlgHom x M hx (MvPowerSeries.C a) = algebraMap O B a :=
  (mvPowerSeriesEvalNilpotentAlgHom x M hx).commutes a

/-- `mvPowerSeriesEvalNilpotentAlgHom` evaluates every coordinate indeterminate $X_i$ to $x_i$
(for all $M \in \mathbb{N}$, since $M \le 1$ forces $x_i = 0$ by the nilpotency hypothesis). -/
@[simp, grind =]
theorem mvPowerSeriesEvalNilpotentAlgHom_X (O : Type*) {B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    (i : Fin d) :
    mvPowerSeriesEvalNilpotentAlgHom x M hx
      (MvPowerSeries.X i : MvPowerSeries (Fin d) O) = x i := by
  rw [mvPowerSeriesEvalNilpotentAlgHom_apply]
  have hsingle_sum : ((Finsupp.single i 1 : Fin d →₀ ℕ).sum fun _ e ↦ e) = 1 :=
    Finsupp.sum_single_index rfl
  by_cases hM : 2 ≤ M
  · rw [Finset.sum_eq_single (Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_index_single_self_X, evalMonomial_single_one, one_smul]
    · intro α _ hα
      rw [MvPowerSeries.coeff_X]
      simp [hα]
    · intro hnot
      exfalso
      apply hnot
      rw [mem_boundedDegMultiIndices_iff, hsingle_sum]
      omega
  · have hM1 : M ≤ 1 := by omega
    have hxi0 : x i = 0 := by
      have h0 := hx (Finsupp.single i 1) (hsingle_sum.symm ▸ hM1)
      rwa [evalMonomial_single_one] at h0
    rw [hxi0]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_lt : (α.sum fun _ e ↦ e) < 1 :=
      lt_of_lt_of_le (mem_boundedDegMultiIndices_iff.mp hα) hM1
    have hne : α ≠ Finsupp.single i 1 := by
      intro heq
      rw [heq, hsingle_sum] at hα_lt
      exact Nat.lt_irrefl 1 hα_lt
    rw [MvPowerSeries.coeff_X]
    simp [hne]

/-- When $M \le 1$, `mvPowerSeriesEvalNilpotentAlgHom` maps every variable $X_i$ to $0$. -/
theorem mvPowerSeriesEvalNilpotentAlgHom_X_of_le_one (O : Type*) {B : Type*} [CommRing O]
    [CommRing B] [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    (hM : M ≤ 1) (i : Fin d) :
    mvPowerSeriesEvalNilpotentAlgHom x M hx
      (MvPowerSeries.X i : MvPowerSeries (Fin d) O) = 0 := by
  rw [mvPowerSeriesEvalNilpotentAlgHom_X]
  have hsingle_sum : ((Finsupp.single i 1 : Fin d →₀ ℕ).sum fun _ e ↦ e) = 1 :=
    Finsupp.sum_single_index rfl
  have h0 := hx (Finsupp.single i 1) (hsingle_sum.symm ▸ hM)
  rwa [evalMonomial_single_one] at h0

/-- `mvPowerSeriesEvalNilpotentAlgHom` vanishes on every power series in
`mvPowerSeriesDegIdeal O d M`. -/
theorem mvPowerSeriesEvalNilpotentAlgHom_eq_zero_of_mem_degIdeal {O B : Type*} [CommRing O]
    [CommRing B] [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0)
    {φ : MvPowerSeries (Fin d) O} (hφ : φ ∈ mvPowerSeriesDegIdeal O d M) :
    mvPowerSeriesEvalNilpotentAlgHom x M hx φ = 0 := by
  rw [mvPowerSeriesEvalNilpotentAlgHom_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [mem_mvPowerSeriesDegIdeal_iff.mp hφ α (mem_boundedDegMultiIndices_iff.mp hα), zero_smul]

/-- Ideal inclusion `mvPowerSeriesDegIdeal O d M ≤ ker(mvPowerSeriesEvalNilpotentAlgHom)`. -/
theorem mvPowerSeriesDegIdeal_le_ker_evalNilpotent {O B : Type*} [CommRing O]
    [CommRing B] [Algebra O B] {d : ℕ} (x : Fin d → B) (M : ℕ)
    (hx : ∀ α : Fin d →₀ ℕ, M ≤ (α.sum fun _ e ↦ e) → (∏ i : Fin d, x i ^ α i) = 0) :
    mvPowerSeriesDegIdeal O d M ≤
      RingHom.ker (mvPowerSeriesEvalNilpotentAlgHom x M hx).toRingHom :=
  fun _ hφ ↦ mvPowerSeriesEvalNilpotentAlgHom_eq_zero_of_mem_degIdeal x M hx hφ

/-- If an $\mathcal{O}$-algebra homomorphism $\theta : \mathcal{O}\llbracket X_1, \dots, X_d
\rrbracket \to R$ admits compatible quotient sections $s_m : R \to
\mathcal{O}\llbracket X_1, \dots, X_d \rrbracket / J_m$ for all $m \ge 1$, then $\ker(\theta) =
\bot$. -/
theorem ker_eq_bot_of_powerSeriesDegIdeal_sections {O R : Type*} [CommRing O] [CommRing R]
    [Algebra O R] {d : ℕ} (θ : MvPowerSeries (Fin d) O →ₐ[O] R)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ) :
    RingHom.ker θ.toRingHom = ⊥ := by
  rw [eq_bot_iff, ← iInf_mvPowerSeriesDegIdeal_eq_bot O d]
  intro φ hφ
  rw [Ideal.mem_iInf]
  intro m
  by_cases hm : m = 0
  · rw [hm, mvPowerSeriesDegIdeal_zero_eq_top]
    trivial
  · obtain ⟨s, hs⟩ := hsec m (Nat.one_le_iff_ne_zero.mpr hm)
    have hθ0 : θ φ = 0 := hφ
    have hmk0 : Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ = 0 := by
      rw [← hs φ, hθ0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

/-- **Unobstructed power-series presentation isomorphism** (Clozel–Harris–Taylor 2008,
Corollary 2.4.3): any surjective $\mathcal{O}$-algebra presentation $\theta :
\mathcal{O}\llbracket X_1, \dots, X_d \rrbracket \twoheadrightarrow R$ admitting compatible
$\mathcal{O}$-algebra maps $s_m : R \to \mathcal{O}\llbracket X_1, \dots, X_d \rrbracket / J_m$
($s_m \circ \theta = \pi_m$) for all $m \ge 1$ is an $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket X_1, \dots, X_d \rrbracket \xrightarrow{\sim} R$. -/
@[expose]
noncomputable def powerSeriesSmoothPresentationAlgEquiv {O R : Type*} [CommRing O] [CommRing R]
    [Algebra O R] {d : ℕ} (θ : MvPowerSeries (Fin d) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ) :
    MvPowerSeries (Fin d) O ≃ₐ[O] R :=
  AlgEquiv.ofBijective θ ⟨fun φ₁ φ₂ h ↦ by
    apply sub_eq_zero.mp
    rw [← Ideal.mem_bot (R := MvPowerSeries (Fin d) O),
      ← ker_eq_bot_of_powerSeriesDegIdeal_sections θ hsec]
    change θ (φ₁ - φ₂) = 0
    rw [map_sub, h, sub_self], hθ⟩

/-- Forward evaluation of `powerSeriesSmoothPresentationAlgEquiv` coincides with $\theta$. -/
@[simp, grind =]
theorem powerSeriesSmoothPresentationAlgEquiv_apply {O R : Type*} [CommRing O] [CommRing R]
    [Algebra O R] {d : ℕ} (θ : MvPowerSeries (Fin d) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ)
    (φ : MvPowerSeries (Fin d) O) :
    powerSeriesSmoothPresentationAlgEquiv θ hθ hsec φ = θ φ :=
  rfl

/-! ### 3. Obstructed sharpness counterexample: the dual-square corepresentable functor -/

/-- Canonical $1$-dimensional $k$-linear isomorphism between $k$ and the tangent space of the
obstructed corepresentable functor `corepFunctor (ArtinLocalAlg.dualNumbers k k)`, sending
$c \in k$ to the scalar endomorphism `ArtinLocalAlg.scaleDualNumbers k c`. -/
@[expose] noncomputable def truncatedDualSquareTangentLinearEquiv (k : Type*) [Field k] :
    TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k
      (TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)))
      ⟨𝟙 (ArtinLocalAlg.dualNumbers k k)⟩)
    ⟨fun c₁ c₂ hc ↦ by
      have hval : (c₁ • (⟨𝟙 (ArtinLocalAlg.dualNumbers k k)⟩ :
          TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)))).val =
          (c₂ • (⟨𝟙 (ArtinLocalAlg.dualNumbers k k)⟩ :
            TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)))).val :=
        congrArg TangentSpace.val hc
      change 𝟙 (ArtinLocalAlg.dualNumbers k k) ≫ ArtinLocalAlg.scaleDualNumbers k c₁ =
        𝟙 (ArtinLocalAlg.dualNumbers k k) ≫ ArtinLocalAlg.scaleDualNumbers k c₂ at hval
      rw [Category.id_comp, Category.id_comp] at hval
      let epsD : (ArtinLocalAlg.dualNumbers k k).obj.left := (DualNumber.eps : k[ε])
      have heps := congrArg (fun (φ : ArtinLocalAlg.dualNumbers k k ⟶
          ArtinLocalAlg.dualNumbers k k) ↦
        (φ.hom.left.hom epsD : k[ε]).snd) hval
      rw [ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr,
        ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr] at heps
      simpa [epsD] using heps,
    fun v ↦ by
      let D := ArtinLocalAlg.dualNumbers k k
      let φ : D ⟶ D := v.val
      let ψ : k[ε] →ₐ[k] k[ε] := φ.hom.left.hom
      let b : k := (ψ DualNumber.eps).snd
      refine ⟨b, ?_⟩
      apply TangentSpace.ext
      change 𝟙 D ≫ ArtinLocalAlg.scaleDualNumbers k b = φ
      rw [Category.id_comp]
      ext x
      let u : k[ε] := x
      have hε_mem : (DualNumber.eps : D.obj.left) ∈ IsLocalRing.maximalIdeal D.obj.left :=
        ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr DualNumber.fst_eps
      have hφε_mem : φ.hom.left.hom (DualNumber.eps : D.obj.left) ∈
          IsLocalRing.maximalIdeal D.obj.left := by
        have hcomap := ArtinLocalAlg.comap_maximalIdeal_hom φ
        rw [← hcomap] at hε_mem
        exact hε_mem
      have hφε_fst : (ψ DualNumber.eps).fst = 0 :=
        ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp hφε_mem
      have hφε : ψ DualNumber.eps = inr b := by
        have h := inl_fst_add_inr_snd_eq (ψ DualNumber.eps)
        rw [hφε_fst, inl_zero, zero_add] at h
        exact h.symm
      have hu_eq : u = algebraMap k k[ε] u.fst + algebraMap k k[ε] u.snd * DualNumber.eps := by
        apply TrivSqZeroExt.ext
        · simp [algebraMap_eq_inl]
        · simp [algebraMap_eq_inl]
      have hψu : ψ u = inl u.fst + inr (b * u.snd) := by
        conv_lhs => rw [hu_eq]
        rw [map_add, map_mul, ψ.commutes, ψ.commutes, hφε]
        apply TrivSqZeroExt.ext
        · simp [algebraMap_eq_inl]
        · simp [algebraMap_eq_inl, mul_comm]
      exact (ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr b x).trans hψu.symm⟩).symm

/-- The obstructed corepresentable functor `corepFunctor (ArtinLocalAlg.dualNumbers k k)` has a
$1$-dimensional $k$-tangent space, matching that of $k\llbracket X \rrbracket$. -/
theorem finrank_tangent_truncatedDualSquare (k : Type*) [Field k] :
    Module.finrank k
      (TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k))) = 1 := by
  rw [(truncatedDualSquareTangentLinearEquiv k).finrank_eq, Module.finrank_self]

/-- **Obstructed sharpness counterexample**: `corepFunctor (ArtinLocalAlg.dualNumbers k k)`
is pro-representable (in fact Artinian representable) with $1$-dimensional tangent space over $k$,
yet is **not** formally smooth, failing the lifting criterion along the canonical small extension
`ArtinLocalAlg.truncatedPolyCubeToDualNumbers k` ($k[t]/(t^3) \twoheadrightarrow
k[\varepsilon]$). -/
theorem not_isFormallySmooth_truncatedDualSquare (k : Type*) [Field k] :
    ¬ IsFormallySmoothFunctor (corepFunctor (ArtinLocalAlg.dualNumbers k k)) := by
  intro hsmooth
  let D := ArtinLocalAlg.dualNumbers k k
  let f := ArtinLocalAlg.truncatedPolyCubeToDualNumbers k
  obtain ⟨g₀, hg₀⟩ :=
    hsmooth f (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_surjective k) (𝟙 D)
  let g : D ⟶ ArtinLocalAlg.truncatedPoly k 3 := g₀
  have hg : g ≫ f = 𝟙 D := hg₀
  let ψ : k[ε] →ₐ[k] AdjoinRoot ((Polynomial.X : k[X]) ^ 3) := g.hom.left.hom
  let t : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  let y : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) := ψ DualNumber.eps
  have hy_sq_zero : y ^ 2 = 0 := by
    change (ψ DualNumber.eps) ^ 2 = 0
    rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]
  have hfy : ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k y = DualNumber.eps := by
    have hcomp :=
      (ArtinLocalAlg.comp_hom_left_hom_apply g f (DualNumber.eps : D.obj.left)).symm.trans
        (congrArg (fun (φ : D ⟶ D) ↦ φ.hom.left.hom (DualNumber.eps : D.obj.left)) hg)
    exact (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply
      (g.hom.left.hom (DualNumber.eps : D.obj.left))).symm.trans hcomp
  obtain ⟨a, b, c, hy_decomp⟩ := ArtinLocalAlg.adjoinRoot_X_cube_decompose y
  have heval : TrivSqZeroExt.inl a + TrivSqZeroExt.inl b * DualNumber.eps = DualNumber.eps := by
    have h := congrArg (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k) hy_decomp
    rw [hfy, map_add, map_add, map_mul, map_mul,
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root,
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq, mul_zero, add_zero] at h
    exact h.symm
  have ha : a = 0 := by simpa using congrArg TrivSqZeroExt.fst heval
  have hb : b = 1 := by simpa using congrArg TrivSqZeroExt.snd heval
  have hy' : y = t + AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c * t ^ 2 := by
    rw [hy_decomp, ha, hb, map_zero, map_one, zero_add, one_mul]
  have hy_sq_t : y ^ 2 = t ^ 2 := by
    have ht3 : t ^ 3 = 0 := ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three k
    have hexp :
        (t + AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c * t ^ 2) ^ 2 =
          t ^ 2 + 2 * AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c * t ^ 3 +
            AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c ^ 2 * t ^ 3 * t := by
      ring
    rw [hy', hexp, ht3, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
  exact ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero k (hy_sq_t.symm.trans hy_sq_zero)

end PaperLib.NumberTheory.FontaineLaffaille
