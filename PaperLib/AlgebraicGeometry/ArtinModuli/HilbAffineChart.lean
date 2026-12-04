module

public import PaperLib.AlgebraicGeometry.HilbertScheme.AffineScheme
public import PaperLib.AlgebraicGeometry.HilbertScheme.TangentSpace
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import TauCeti.AlgebraicGeometry.TangentSpace.Dimension

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Affine Charts, Finite Type, and Zariski Tangent Spaces of Affine Hilbert Schemes

For a commutative `R`-algebra `S` and a tuple `x : Fin k → S`, the intersection of the affine
Hilbert scheme `Module.Grassmannian.hilbScheme R S k` with the standard Grassmannian chart at `x`
is an affine open chart `Spec (HilbChartRing R S k x)` cutting out the ideal-multiplication locus
`hilbChartIdeal R S k x` inside `ChartAlgebra R x`.

1. **Affine chart rings and finite type**: `HilbChartRing R S k x` corepresents ideal-locus points
   in the chart at `x` (`hilbChartHomEquiv`), satisfies the chart multiplication law
   (`hilbChartMk_universalLinearMap_mul`), and is of finite type over `R` whenever `S` is of finite
   type over `R` (`finiteType_hilbChartRing`).
2. **Open chart cover**: the canonical morphism `hilbChartι R S k x` forms a pullback square with
   `hilbToGrassmannian R S k` and `chartι R x` (`isPullback_hilbChartι`), is an open immersion,
   and covers `hilbScheme R S k` (`hilbChartOpenCover`), yielding
   `locallyOfFiniteType_hilbToSpec`.
3. **Zariski tangent space and regularity**: at any `K`-rational point `ev : HilbChartRing K S k x
   →ₐ[K] K`, the dual of the augmentation cotangent space `(RingHom.ker ev).Cotangent` is
   `K`-linearly isomorphic via point derivations (`PointDer`) to
   `N.hilbIdeal hN →ₗ[K ⊗[K] S] ((K ⊗[K] S) ⧸ N.hilbIdeal hN)`, and hence to `I →ₗ[S] (S ⧸ I)` for
   the corresponding ideal `I ⊆ S` (`finrank_kernelCotangent_hilbChart_eq_idealHom`).

## Main declarations

* `TauCeti.AlgebraicGeometry.hilbChartIdeal`, `TauCeti.AlgebraicGeometry.HilbChartRing`,
  `TauCeti.AlgebraicGeometry.hilbChartMk`, `TauCeti.AlgebraicGeometry.hilbChartUniversalPoint`,
  `TauCeti.AlgebraicGeometry.hilbChartHomEquiv`,
  `TauCeti.AlgebraicGeometry.finiteType_hilbChartRing`
* `TauCeti.AlgebraicGeometry.hilbChartι`, `TauCeti.AlgebraicGeometry.isPullback_hilbChartι`,
  `TauCeti.AlgebraicGeometry.hilbChartOpenCover`,
  `TauCeti.AlgebraicGeometry.locallyOfFiniteType_hilbToSpec`
* `TauCeti.AlgebraicGeometry.PointDer`,
  `TauCeti.AlgebraicGeometry.nontrivial_pointDer_dualNumber`,
  `TauCeti.AlgebraicGeometry.not_mem_pointDer_dualNumber_fstHom`,
  `TauCeti.AlgebraicGeometry.dualKernelCotangentEquivPointDer`,
  `TauCeti.AlgebraicGeometry.pointDerHilbChartLinearEquiv`,
  `TauCeti.AlgebraicGeometry.finrank_kernelCotangent_hilbChart_eq_idealHom`,
  `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_hilbChart_of_le`
-/

public section

universe u v

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
open PaperLib.Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Affine chart rings `HilbChartRing` and finite type -/

section ChartRing

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (k : ℕ)

/-- The ideal of `ChartAlgebra R x` cutting out the Hilbert ideal locus inside the standard
Grassmannian chart at `x : Fin k → S`. -/
noncomputable def hilbChartIdeal (x : Fin k → S) : Ideal (ChartAlgebra R x) :=
  (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R _)).1.hilbIdealLocus

/-- The coordinate ring of the standard affine chart of `hilbScheme R S k` at `x : Fin k → S`. -/
abbrev HilbChartRing (x : Fin k → S) : Type u :=
  ChartAlgebra R x ⧸ hilbChartIdeal R S k x

/-- The canonical quotient `R`-algebra map `ChartAlgebra R x →ₐ[R] HilbChartRing R S k x`. -/
noncomputable def hilbChartMk (x : Fin k → S) : ChartAlgebra R x →ₐ[R] HilbChartRing R S k x :=
  Ideal.Quotient.mkₐ R (hilbChartIdeal R S k x)

/-- Definitional equality for `hilbChartMk` as the quotient map `Ideal.Quotient.mkₐ`. -/
theorem hilbChartMk_eq (x : Fin k → S) :
    hilbChartMk R S k x = Ideal.Quotient.mkₐ R (hilbChartIdeal R S k x) := by
  rfl

/-- The quotient `R`-algebra map `hilbChartMk R S k x` is surjective. -/
theorem hilbChartMk_surjective (x : Fin k → S) :
    Function.Surjective (hilbChartMk R S k x) := by
  exact Ideal.Quotient.mkₐ_surjective R _

/-- The universal point of the Hilbert chart at `x` over `HilbChartRing R S k x`. -/
noncomputable def hilbChartUniversalPoint (x : Fin k → S) :
    chart (HilbChartRing R S k x) (fun i ↦ (1 : HilbChartRing R S k x) ⊗ₜ[R] x i) :=
  chartHomEquiv R x (HilbChartRing R S k x) (hilbChartMk R S k x)

variable {R S k}

/-- The universal Hilbert chart point lies on the ideal locus. -/
theorem hilbIdealLocus_hilbChartUniversalPoint (x : Fin k → S) :
    (hilbChartUniversalPoint R S k x).1.hilbIdealLocus = ⊥ := by
  have hmap : (hilbChartUniversalPoint R S k x).1 =
      map (hilbChartMk R S k x)
        (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R _)).1 := by
    simpa [hilbChartUniversalPoint, AlgHom.comp_id] using
      chartHomEquiv_comp x (hilbChartMk R S k x) (AlgHom.id R (ChartAlgebra R x))
  rw [hmap, hilbIdealLocus_eq_bot_iff, ← hilbIdealLocus_le_ker_iff]
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.2 ha

variable (R S k)

/-- Corepresentability of the Hilbert chart subfunctor at `x` by `HilbChartRing R S k x`. -/
noncomputable def hilbChartHomEquiv (x : Fin k → S) (A : Type u) [CommRing A] [Algebra R A] :
    (HilbChartRing R S k x →ₐ[R] A) ≃
      {N : G(k, A ⊗[R] S; A) //
        N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) ∧ N.hilbIdealLocus = ⊥} where
  toFun g :=
    ⟨(chartHomEquiv R x A (g.comp (hilbChartMk R S k x))).1,
      (chartHomEquiv R x A (g.comp (hilbChartMk R S k x))).2, by
        rw [chartHomEquiv_comp]
        exact hilbIdealLocus_map_eq_bot (hilbIdealLocus_hilbChartUniversalPoint x) g⟩
  invFun N :=
    Ideal.Quotient.liftₐ (hilbChartIdeal R S k x)
      ((chartHomEquiv R x A).symm ⟨N.1, N.2.1⟩) fun a ha ↦ by
        let f : ChartAlgebra R x →ₐ[R] A := (chartHomEquiv R x A).symm ⟨N.1, N.2.1⟩
        have hle : hilbChartIdeal R S k x ≤ RingHom.ker f := by
          refine (hilbIdealLocus_le_ker_iff f
            (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R _)).1).2 ?_
          rw [← chartHomEquiv_comp, AlgHom.comp_id, Equiv.apply_symm_apply]
          exact (hilbIdealLocus_eq_bot_iff N.1).1 N.2.2
        exact RingHom.mem_ker.1 (hle ha)
  left_inv g := by
    refine Ideal.Quotient.algHom_ext R ?_
    change ((chartHomEquiv R x A).symm (chartHomEquiv R x A (g.comp (hilbChartMk R S k x)))) =
      g.comp (hilbChartMk R S k x)
    exact (chartHomEquiv R x A).symm_apply_apply _
  right_inv N := Subtype.ext <| by
    change (chartHomEquiv R x A ((Ideal.Quotient.liftₐ (hilbChartIdeal R S k x)
      ((chartHomEquiv R x A).symm ⟨N.1, N.2.1⟩) _).comp (hilbChartMk R S k x))).1 = N.1
    rw [hilbChartMk, Ideal.Quotient.liftₐ_comp, Equiv.apply_symm_apply]

variable {R S k}

/-- Unfolding lemma expressing `hilbChartUniversalPoint` via `chartHomEquiv` and `hilbChartMk`. -/
theorem hilbChartUniversalPoint_def (x : Fin k → S) :
    hilbChartUniversalPoint R S k x =
      chartHomEquiv R x (HilbChartRing R S k x) (hilbChartMk R S k x) :=
  (rfl)

/-- Underlying Grassmannian point of `hilbChartHomEquiv R S k x A g`. -/
@[simp]
theorem hilbChartHomEquiv_apply_val {A : Type u} [CommRing A] [Algebra R A]
    (x : Fin k → S) (g : HilbChartRing R S k x →ₐ[R] A) :
    (hilbChartHomEquiv R S k x A g).1 =
      (chartHomEquiv R x A (g.comp (hilbChartMk R S k x))).1 :=
  (rfl)

/-- The chart point extracted from `hilbChartHomEquiv R S k x A g` agrees with
`chartHomEquiv R x A (g.comp (hilbChartMk R S k x))`. -/
theorem chart_hilbChartHomEquiv_eq {A : Type u} [CommRing A] [Algebra R A]
    (x : Fin k → S) (g : HilbChartRing R S k x →ₐ[R] A) :
    (⟨(hilbChartHomEquiv R S k x A g).1, (hilbChartHomEquiv R S k x A g).2.1⟩ :
      chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i)) =
      chartHomEquiv R x A (g.comp (hilbChartMk R S k x)) :=
  Subtype.ext (hilbChartHomEquiv_apply_val x g)

/-- Functoriality of `hilbChartHomEquiv` with respect to post-composition by an `R`-algebra map
`f : A →ₐ[R] B`. -/
theorem hilbChartHomEquiv_comp {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (x : Fin k → S) (f : A →ₐ[R] B) (g : HilbChartRing R S k x →ₐ[R] A) :
    (hilbChartHomEquiv R S k x B (f.comp g)).1 =
      map f (hilbChartHomEquiv R S k x A g).1 := by
  simp only [hilbChartHomEquiv_apply_val, AlgHom.comp_assoc]
  exact chartHomEquiv_comp x f (g.comp (hilbChartMk R S k x))

/-- Chart multiplication law in `HilbChartRing R S k x`: the chart coordinates of `s * t` are
expressed in terms of the chart coordinates of `t` and `s * x i`. -/
theorem hilbChartMk_universalLinearMap_mul (x : Fin k → S) (s t : S) (j : Fin k) :
    hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x (s * t) j) =
      ∑ i : Fin k,
        hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x t i) *
          hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x (s * x i) j) := by
  let N := hilbChartUniversalPoint R S k x
  have hφ (m : S) (l : Fin k) :
      (chartEquiv (HilbChartRing R S k x)
        (fun i ↦ (1 : HilbChartRing R S k x) ⊗ₜ[R] x i) N).1
        ((1 : HilbChartRing R S k x) ⊗ₜ[R] m) l =
        hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x m l) :=
    chartEquiv_chartHomEquiv_apply_tmul x (hilbChartMk R S k x) m l
  let z : HilbChartRing R S k x ⊗[R] S := (1 : HilbChartRing R S k x) ⊗ₜ[R] t -
    ∑ i : Fin k, hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x t i) •
      ((1 : HilbChartRing R S k x) ⊗ₜ[R] x i)
  have hz : z ∈ N.1.toSubmodule := by
    rw [← ker_chartEquiv_apply _ N, LinearMap.mem_ker]
    funext l
    simp only [z, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hφ, ChartAlgebra.universalLinearMap_apply_self,
      Pi.single_apply, apply_ite (hilbChartMk R S k x), map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, Pi.zero_apply]
  have hsz : ((1 : HilbChartRing R S k x) ⊗ₜ[R] s) * z ∈ N.1.toSubmodule :=
    (hilbIdealLocus_eq_bot_iff_forall_mul_mem N.1).1
      (hilbIdealLocus_hilbChartUniversalPoint x) s hz
  rw [← ker_chartEquiv_apply _ N, LinearMap.mem_ker] at hsz
  have hmul : ((1 : HilbChartRing R S k x) ⊗ₜ[R] s) * z =
      (1 : HilbChartRing R S k x) ⊗ₜ[R] (s * t) -
      ∑ i : Fin k, hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x t i) •
        ((1 : HilbChartRing R S k x) ⊗ₜ[R] (s * x i)) := by
    simp only [z, mul_sub, Finset.mul_sum, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
  have hj := congrFun hsz j
  rw [hmul, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hj
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hφ] at hj
  exact sub_eq_zero.1 hj

/-- If `S` is a finite-type `R`-algebra, then every affine Hilbert chart ring
`HilbChartRing R S k x` is a finite-type `R`-algebra. -/
instance finiteType_hilbChartRing [Algebra.FiniteType R S] (x : Fin k → S) :
    Algebra.FiniteType R (HilbChartRing R S k x) := by
  classical
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let u : S → Fin k → HilbChartRing R S k x := fun s j ↦
    hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x s j)
  let T : Finset (HilbChartRing R S k x) :=
    Finset.univ.image (fun j ↦ u 1 j) ∪
      (G ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).image
        (fun p ↦ u (p.1 * x p.2.1) p.2.2)
  let A₀ : Subalgebra R (HilbChartRing R S k x) := Algebra.adjoin R (T : Set _)
  let V : Set S := {t : S | ∀ j : Fin k, u t j ∈ A₀}
  have h1V : (1 : S) ∈ V := fun j ↦ Algebra.subset_adjoin <| by
    simp only [T, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨j, rfl⟩
  let M : Subalgebra R S :=
    { carrier := {s : S | ∀ t ∈ V, s * t ∈ V}
      mul_mem' := fun {s₁ s₂} hs₁ hs₂ t ht ↦ by
        rw [mul_assoc]
        exact hs₁ _ (hs₂ t ht)
      one_mem' := fun t ht ↦ by rwa [one_mul]
      add_mem' := fun {s₁ s₂} hs₁ hs₂ t ht j ↦ by
        rw [add_mul]
        have : u (s₁ * t + s₂ * t) j = u (s₁ * t) j + u (s₂ * t) j := by
          simp only [u, map_add, Pi.add_apply]
        rw [this]
        exact A₀.add_mem (hs₁ t ht j) (hs₂ t ht j)
      zero_mem' := fun t _ j ↦ by
        rw [zero_mul]
        have : u 0 j = 0 := by simp only [u, map_zero, Pi.zero_apply]
        rw [this]
        exact A₀.zero_mem
      algebraMap_mem' := fun r t ht j ↦ by
        rw [← Algebra.smul_def]
        have : u (r • t) j = r • u t j := by simp only [u, map_smul, Pi.smul_apply]
        rw [this]
        exact A₀.smul_mem (ht j) r }
  have hGM : (G : Set S) ⊆ (M : Set S) := fun g hg t ht j ↦ by
    change hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x (g * t) j) ∈ A₀
    rw [hilbChartMk_universalLinearMap_mul]
    refine A₀.sum_mem fun i _ ↦ A₀.mul_mem (ht i) (Algebra.subset_adjoin ?_)
    simp only [T, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inr ⟨(g, i, j), hg, rfl⟩
  have hMtop : M = ⊤ := eq_top_iff.2 (hG ▸ Algebra.adjoin_le hGM)
  have huA₀ : ∀ s : S, ∀ j : Fin k, u s j ∈ A₀ := fun s j ↦ by
    have hsM : s ∈ M := hMtop ▸ trivial
    simpa only [mul_one] using hsM 1 h1V j
  let fSub : ChartAlgebra R x →ₐ[R] A₀ :=
    (ChartAlgebra.homEquiv R x).symm
      ⟨{ toFun := fun s j ↦ ⟨u s j, huA₀ s j⟩
         map_add' := fun s₁ s₂ ↦ funext fun j ↦ Subtype.ext <| by
           simp only [u, map_add, Pi.add_apply, Subalgebra.coe_add]
         map_smul' := fun r s ↦ funext fun j ↦ Subtype.ext <| by
           simp only [u, map_smul, Pi.smul_apply, RingHom.id_apply, SetLike.val_smul] },
       fun i ↦ funext fun j ↦ Subtype.ext <| by
         change hilbChartMk R S k x (ChartAlgebra.universalLinearMap R x (x i) j) =
           ((Pi.single i (1 : A₀) : Fin k → A₀) j).1
         rw [congrFun (ChartAlgebra.universalLinearMap_apply_self R x i) j,
           Pi.single_apply, Pi.single_apply]
         split_ifs <;> simp⟩
  have hfSub : A₀.val.comp fSub = hilbChartMk R S k x :=
    ChartAlgebra.hom_ext R x fun s j ↦ by
      change (fSub (ChartAlgebra.universalLinearMap R x s j)).1 = u s j
      rw [ChartAlgebra.homEquiv_symm_apply_universalLinearMap]
      rfl
  refine ⟨⟨T, eq_top_iff.2 fun a _ ↦ ?_⟩⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  change hilbChartMk R S k x b ∈ A₀
  rw [← hfSub]
  exact (fSub b).2

end ChartRing

/-! ### 2. Open chart immersions, open cover, and `LocallyOfFiniteType` -/

section OpenCover

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {k : ℕ}

variable (R S k) in
/-- The open immersion of the affine Hilbert chart `Spec (HilbChartRing R S k x)` into
`hilbScheme R S k`. -/
noncomputable def hilbChartι (x : Fin k → S) :
    Spec (.of (HilbChartRing R S k x)) ⟶ hilbScheme R S k :=
  (schemeHilbIdealLocusHomEquiv R S k (HilbChartRing R S k x)
    ⟨(hilbChartUniversalPoint R S k x).1, hilbIdealLocus_hilbChartUniversalPoint x⟩).1

/-- Composing the affine Hilbert chart immersion `hilbChartι R S k x` with the closed immersion
`hilbToGrassmannian R S k` factors through the Grassmannian chart `chartι R x` via
`hilbChartMk R S k x`. -/
@[reassoc (attr := simp)]
theorem hilbChartι_comp_hilbToGrassmannian (x : Fin k → S) :
    hilbChartι R S k x ≫ hilbToGrassmannian R S k =
      Spec.map (CommRingCat.ofHom (hilbChartMk R S k x).toRingHom) ≫ chartι R x := by
  rw [hilbChartι, schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian]
  exact toSchemeHom_chartHomEquiv x (hilbChartMk R S k x)

/-- The affine Hilbert chart immersion `hilbChartι R S k x` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem hilbChartι_comp_hilbToSpec (x : Fin k → S) :
    hilbChartι R S k x ≫ hilbToSpec R S k =
      Spec.map (CommRingCat.ofHom (algebraMap R (HilbChartRing R S k x))) :=
  schemeHilbIdealLocusHomEquiv_apply_comp_hilbToSpec _

/-- The affine Hilbert chart `Spec (HilbChartRing R S k x)` is the pullback of the Grassmannian
chart `chartι R x` along the closed immersion `hilbToGrassmannian R S k`. -/
theorem isPullback_hilbChartι (x : Fin k → S) :
    IsPullback (hilbChartι R S k x)
      (Spec.map (CommRingCat.ofHom (hilbChartMk R S k x).toRingHom))
      (hilbToGrassmannian R S k) (chartι R x) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (hilbChartMk R S k x).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (hilbChartMk R S k x).toRingHom) Ideal.Quotient.mk_surjective
  refine (isPullback_of_isClosedImmersion
    (Spec.map (CommRingCat.ofHom (hilbChartMk R S k x).toRingHom))
    (hilbToGrassmannian R S k) (hilbChartι R S k x) (chartι R x)
    (hilbChartι_comp_hilbToGrassmannian x).symm ?_).flip
  have hchart : chartι R x =
      toSchemeHom (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R _)).1 := by
    rw [toSchemeHom_chartHomEquiv]
    change chartι R x = Spec.map (𝟙 _) ≫ chartι R x
    rw [Spec.map_id, Category.id_comp]
  rw [ker_hilbToGrassmannian, hchart, comap_toSchemeHom_schemeHilbIdealLocus,
    Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom]
  congr 2
  exact Ideal.mk_ker.symm

/-- Each standard affine chart `hilbChartι R S k x` is an open immersion into `hilbScheme R S k`. -/
instance isOpenImmersion_hilbChartι (x : Fin k → S) :
    IsOpenImmersion (hilbChartι R S k x) :=
  MorphismProperty.of_isPullback (isPullback_hilbChartι x).flip inferInstance

/-- The standard affine charts `hilbChartι R S k x` jointly cover `hilbScheme R S k`. -/
theorem hilbChartι_jointly_surjective (z : hilbScheme R S k) :
    ∃ (x : Fin k → S) (y : Spec (.of (HilbChartRing R S k x))),
      hilbChartι R S k x y = z := by
  obtain ⟨x, u, hu⟩ := chartι_jointly_surjective (hilbToGrassmannian R S k z)
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback z u hu.symm
  let e := (isPullback_hilbChartι (R := R) (S := S) (k := k) x).isoPullback
  refine ⟨x, e.inv p, ?_⟩
  have hfst : e.inv ≫ hilbChartι R S k x = pullback.fst _ _ := by
    rw [← (isPullback_hilbChartι x).isoPullback_hom_fst, Iso.inv_hom_id_assoc]
  have hcomp : hilbChartι R S k x (e.inv p) = (e.inv ≫ hilbChartι R S k x) p := rfl
  rw [hcomp, hfst, hp]

variable (R S k) in
/-- The open cover of `hilbScheme R S k` by the standard affine charts
`Spec (HilbChartRing R S k x)`. -/
@[expose] noncomputable def hilbChartOpenCover : (hilbScheme R S k).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin k → S) _ (hilbChartι R S k) hilbChartι_jointly_surjective

/-- If `S` is a finite-type `R`-algebra, then `hilbToSpec R S k` is locally of finite type. -/
instance locallyOfFiniteType_hilbToSpec [Algebra.FiniteType R S] :
    LocallyOfFiniteType (hilbToSpec R S k) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover
    (Scheme.Cover.mkOfCovers (Fin k → S) _ (hilbChartι R S k) hilbChartι_jointly_surjective)
    fun x ↦ ?_
  let x₀ : Fin k → S := x
  change LocallyOfFiniteType (hilbChartι R S k x₀ ≫ hilbToSpec R S k)
  rw [hilbChartι_comp_hilbToSpec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  infer_instance

/-- If `R` is a Noetherian ring and `S` is a finite-type `R`-algebra, then `hilbScheme R S k` is
locally Noetherian. -/
instance isLocallyNoetherian_hilbScheme [IsNoetherianRing R] [Algebra.FiniteType R S] :
    IsLocallyNoetherian (hilbScheme R S k) :=
  LocallyOfFiniteType.isLocallyNoetherian (hilbToSpec R S k)

/-- If `f : HilbChartRing R S k x →ₐ[R] A` classifies `(N, hN)` in the chart at `x`, then
`Spec.map f ≫ hilbChartι R S k x` agrees with the classifying morphism from
`schemeHilbIdealLocusHomEquiv`. -/
theorem specMap_comp_hilbChartι {A : Type u} [CommRing A] [Algebra R A]
    (x : Fin k → S) (f : HilbChartRing R S k x →ₐ[R] A) :
    Spec.map (CommRingCat.ofHom (f : HilbChartRing R S k x →+* A)) ≫ hilbChartι R S k x =
      (schemeHilbIdealLocusHomEquiv R S k A
        ⟨(hilbChartHomEquiv R S k x A f).1, (hilbChartHomEquiv R S k x A f).2.2⟩).1 := by
  apply (cancel_mono (hilbToGrassmannian R S k)).1
  rw [Category.assoc, hilbChartι_comp_hilbToGrassmannian, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian,
    hilbChartHomEquiv_apply_val, toSchemeHom_chartHomEquiv]
  rfl

end OpenCover

/-! ### 3. Point derivations and Zariski tangent space of affine Hilbert charts -/

section TangentSpace

/-- `K`-linear point derivations at an augmentation `ev : A →ₐ[K] K`, defined without adding an
`A`-module instance on `K`. -/
def PointDer {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (ev : A →ₐ[K] K) : Submodule K (A →ₗ[K] K) where
  carrier := {δ | ∀ a b : A, δ (a * b) = ev a * δ b + ev b * δ a}
  add_mem' {δ₁ δ₂} h₁ h₂ a b := by
    have h₁' : δ₁ (a * b) = ev a * δ₁ b + ev b * δ₁ a := h₁ a b
    have h₂' : δ₂ (a * b) = ev a * δ₂ b + ev b * δ₂ a := h₂ a b
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, h₁', h₂']
    ring
  zero_mem' _ _ := by simp
  smul_mem' c δ h a b := by
    have h' : δ (a * b) = ev a * δ b + ev b * δ a := h a b
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, h']
    ring

section PointDerGeneral

section

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A] (ev : A →ₐ[K] K)

/-- Membership characterization of `PointDer ev`: a `K`-linear map `ℓ : A →ₗ[K] K` is a point
derivation at `ev` if and only if it satisfies the Leibniz rule relative to `ev`. -/
theorem mem_pointDer_iff {ℓ : A →ₗ[K] K} :
    ℓ ∈ PointDer ev ↔ ∀ a b : A, ℓ (a * b) = ev a * ℓ b + ev b * ℓ a := by
  exact Iff.rfl

/-- Every point derivation vanishes on `1`. -/
lemma PointDer.map_one (δ : PointDer ev) : δ.1 1 = 0 := by
  have h := δ.2 1 1
  rw [mul_one, show ev 1 = 1 from _root_.map_one ev, one_mul] at h
  have h' : δ.1 1 + 0 = δ.1 1 + δ.1 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-- Every `K`-linear point derivation vanishes on `algebraMap K A c`. -/
lemma PointDer.map_algebraMap (δ : PointDer ev) (c : K) : δ.1 (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDer.map_one ev δ, smul_zero]

private lemma pointDer_eq_zero_of_mem_ker_sq (δ : PointDer ev) {z : A}
    (hz : z ∈ (RingHom.ker (ev : A →+* K)) ^ 2) : δ.1 z = 0 := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    have ha' : ev a = 0 := RingHom.mem_ker.1 ha
    have hb' : ev b = 0 := RingHom.mem_ker.1 hb
    rw [δ.2 a b, ha', hb', zero_mul, zero_mul, add_zero]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

private noncomputable def pointDerToDualCotangent (δ : PointDer ev) :
    Module.Dual K (RingHom.ker (ev : A →+* K)).Cotangent :=
  let m := RingHom.ker (ev : A →+* K)
  have hval (x : m) :
      δ.1 (Classical.choose (m.toCotangent_surjective (m.toCotangent x))).1 = δ.1 x.1 := by
    let y : m := Classical.choose (m.toCotangent_surjective (m.toCotangent x))
    have hspec : m.toCotangent y = m.toCotangent x :=
      Classical.choose_spec (m.toCotangent_surjective (m.toCotangent x))
    have hmem : y.1 - x.1 ∈ m ^ 2 := (Ideal.toCotangent_eq m).1 hspec
    have hsub := pointDer_eq_zero_of_mem_ker_sq ev δ hmem
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  { toFun := fun q ↦ δ.1 (Classical.choose (m.toCotangent_surjective q)).1
    map_add' := fun q₁ q₂ ↦ by
      obtain ⟨x₁, rfl⟩ := m.toCotangent_surjective q₁
      obtain ⟨x₂, rfl⟩ := m.toCotangent_surjective q₂
      rw [← map_add, hval (x₁ + x₂), hval x₁, hval x₂]
      exact map_add δ.1 x₁.1 x₂.1
    map_smul' := fun c q ↦ by
      obtain ⟨x, rfl⟩ := m.toCotangent_surjective q
      rw [← LinearMap.map_smul_of_tower m.toCotangent c x, hval (c • x), hval x, RingHom.id_apply]
      exact map_smul δ.1 c x.1 }

private lemma pointDerToDualCotangent_toCotangent (δ : PointDer ev)
    (x : RingHom.ker (ev : A →+* K)) :
    pointDerToDualCotangent ev δ ((RingHom.ker (ev : A →+* K)).toCotangent x) = δ.1 x.1 := by
  let m := RingHom.ker (ev : A →+* K)
  let y : m := Classical.choose (m.toCotangent_surjective (m.toCotangent x))
  change δ.1 y.1 = δ.1 x.1
  have hspec : m.toCotangent y = m.toCotangent x :=
    Classical.choose_spec (m.toCotangent_surjective (m.toCotangent x))
  have hsub := pointDer_eq_zero_of_mem_ker_sq ev δ ((Ideal.toCotangent_eq m).1 hspec)
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

/-- Canonical `K`-linear isomorphism between the dual of `(RingHom.ker ev).Cotangent` and
`PointDer ev`. -/
noncomputable def dualKernelCotangentEquivPointDer :
    Module.Dual K (RingHom.ker (ev : A →+* K)).Cotangent ≃ₗ[K] PointDer ev where
  toFun ℓ :=
    ⟨{ toFun := fun a ↦ ℓ ((RingHom.ker (ev : A →+* K)).toCotangent
          ⟨a - algebraMap K A (ev a), by
            rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, ev.commutes,
              Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩)
       map_add' := fun a b ↦ by
         have hsub : (a + b) - algebraMap K A (ev (a + b)) =
             (a - algebraMap K A (ev a)) + (b - algebraMap K A (ev b)) := by
           rw [map_add, map_add]; ring
         rw [show (⟨a + b - algebraMap K A (ev (a + b)), _⟩ : RingHom.ker (ev : A →+* K)) =
             ⟨a - algebraMap K A (ev a), _⟩ + ⟨b - algebraMap K A (ev b), _⟩ from
             Subtype.ext hsub, map_add, map_add]
       map_smul' := fun c a ↦ by
         have hsub : (c • a) - algebraMap K A (ev (c • a)) =
             c • (a - algebraMap K A (ev a)) := by
           rw [map_smul, smul_eq_mul, map_mul, smul_sub, Algebra.smul_def, Algebra.smul_def]
         rw [show (⟨c • a - algebraMap K A (ev (c • a)), _⟩ : RingHom.ker (ev : A →+* K)) =
             c • ⟨a - algebraMap K A (ev a), _⟩ from Subtype.ext hsub,
           LinearMap.map_smul_of_tower, map_smul, RingHom.id_apply] },
     fun a b ↦ by
       let m := RingHom.ker (ev : A →+* K)
       let a₀ : m := ⟨a - algebraMap K A (ev a), by
         rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, ev.commutes,
           Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
       let b₀ : m := ⟨b - algebraMap K A (ev b), by
         rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, ev.commutes,
           Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
       let ab₀ : m := ⟨a * b - algebraMap K A (ev (a * b)), by
         rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, ev.commutes,
           Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
       have hid : ab₀ = ⟨a₀.1 * b₀.1, m.mul_mem_left _ b₀.2⟩ +
           ev a • b₀ + ev b • a₀ := by
         refine Subtype.ext ?_
         simp only [ab₀, a₀, b₀, Submodule.coe_add, Submodule.coe_smul_of_tower,
           Algebra.smul_def, map_mul]
         ring
       have hsq : m.toCotangent ⟨a₀.1 * b₀.1, m.mul_mem_left _ b₀.2⟩ = 0 := by
         rw [Ideal.toCotangent_eq_zero, sq]
         exact Ideal.mul_mem_mul a₀.2 b₀.2
       change ℓ (m.toCotangent ab₀) = ev a * ℓ (m.toCotangent b₀) + ev b * ℓ (m.toCotangent a₀)
       rw [hid, map_add, map_add, map_add, map_add, hsq, map_zero, zero_add,
         m.toCotangent.map_smul_of_tower, m.toCotangent.map_smul_of_tower, ℓ.map_smul,
         ℓ.map_smul, smul_eq_mul, smul_eq_mul]⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  invFun := pointDerToDualCotangent ev
  left_inv ℓ := by
    ext q
    obtain ⟨x, rfl⟩ := (RingHom.ker (ev : A →+* K)).toCotangent_surjective q
    rw [pointDerToDualCotangent_toCotangent]
    change ℓ ((RingHom.ker (ev : A →+* K)).toCotangent
      ⟨x.1 - algebraMap K A (ev x.1), _⟩) = ℓ ((RingHom.ker (ev : A →+* K)).toCotangent x)
    congr 2
    refine Subtype.ext ?_
    have hx0 : ev x.1 = 0 := RingHom.mem_ker.1 x.2
    simp [hx0]
  right_inv δ := by
    refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
    change pointDerToDualCotangent ev δ ((RingHom.ker (ev : A →+* K)).toCotangent
      ⟨a - algebraMap K A (ev a), _⟩) = δ.1 a
    rw [pointDerToDualCotangent_toCotangent]
    change δ.1 (a - algebraMap K A (ev a)) = δ.1 a
    rw [map_sub, PointDer.map_algebraMap ev δ, sub_zero]

/-- Bijection between `PointDer ev` and dual-number lifts of `ev : A →ₐ[K] K`. -/
def pointDerEquivDualNumberLift :
    PointDer ev ≃
      {ψ : A →ₐ[K] DualNumber K // (TrivSqZeroExt.fstHom K K K).comp ψ = ev} where
  toFun δ :=
    ⟨{ toFun := fun a ↦ TrivSqZeroExt.inl (ev a) + TrivSqZeroExt.inr (δ.1 a)
       map_one' := by simp [PointDer.map_one ev δ]
       map_mul' := fun a b ↦ TrivSqZeroExt.ext (by simp) (by
         simp [δ.2 a b, add_comm, mul_comm])
       map_zero' := by simp
       map_add' := fun a b ↦ TrivSqZeroExt.ext (by simp) (by simp)
       commutes' := fun c ↦ TrivSqZeroExt.ext
         (by simp [TrivSqZeroExt.algebraMap_eq_inl])
         (by simp [TrivSqZeroExt.algebraMap_eq_inl, PointDer.map_algebraMap ev δ]) },
     AlgHom.ext fun a ↦ by simp⟩
  invFun ψ :=
    ⟨{ toFun := fun a ↦ (ψ.1 a).snd
       map_add' := fun a b ↦ by simp
       map_smul' := fun c a ↦ by simp [TrivSqZeroExt.snd_smul] },
     fun a b ↦ by
       have hf (x : A) : (ψ.1 x).fst = ev x := AlgHom.congr_fun ψ.2 x
       simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hf,
         smul_eq_mul, op_smul_eq_smul]⟩
  left_inv δ := Subtype.ext <| LinearMap.ext fun a ↦ by simp
  right_inv ψ := Subtype.ext <| AlgHom.ext fun a ↦ TrivSqZeroExt.ext
    (by simpa using (AlgHom.congr_fun ψ.2 a).symm) (by simp)

/-- The scalar (`fst`) component of the dual-number lift corresponding to `δ : PointDer ev` is
`ev`. -/
@[simp]
theorem pointDerEquivDualNumberLift_apply_fst (δ : PointDer ev) (a : A) :
    ((pointDerEquivDualNumberLift ev δ).1 a).fst = ev a := by
  simp [pointDerEquivDualNumberLift]

/-- The dual (`snd`) component of the dual-number lift corresponding to `δ : PointDer ev` is
`δ.1`. -/
@[simp]
theorem pointDerEquivDualNumberLift_apply_snd (δ : PointDer ev) (a : A) :
    ((pointDerEquivDualNumberLift ev δ).1 a).snd = δ.1 a := by
  simp [pointDerEquivDualNumberLift]

end

/-- Non-vacuity witness: over any field `K`, the space of point derivations on `DualNumber K` at
the canonical augmentation `TrivSqZeroExt.fstHom K K K` is nontrivial, witnessed by `0` and
`TrivSqZeroExt.sndHom K K`. -/
theorem nontrivial_pointDer_dualNumber (K : Type u) [Field K] :
    Nontrivial (PointDer (TrivSqZeroExt.fstHom K K K)) := by
  let δ : PointDer (TrivSqZeroExt.fstHom K K K) :=
    ⟨TrivSqZeroExt.sndHom K K, fun a b ↦ by
      simp [TrivSqZeroExt.snd_mul, mul_comm]⟩
  refine ⟨⟨0, δ, fun h ↦ one_ne_zero (α := K) ?_⟩⟩
  have hε := congrArg (fun f : PointDer (TrivSqZeroExt.fstHom K K K) ↦ f.1 DualNumber.eps) h.symm
  change (TrivSqZeroExt.sndHom K K) DualNumber.eps = (0 : DualNumber K →ₗ[K] K) DualNumber.eps at hε
  rw [LinearMap.zero_apply, TrivSqZeroExt.sndHom_apply, DualNumber.eps, TrivSqZeroExt.snd_inr] at hε
  exact hε

/-- Negative witness: over any field `K`, the augmentation map `TrivSqZeroExt.fstHom K K K` is not
a point derivation at itself, since it sends `1` to `1 ≠ 0`. -/
theorem not_mem_pointDer_dualNumber_fstHom (K : Type u) [Field K] :
    (TrivSqZeroExt.fstHom K K K).toLinearMap ∉ PointDer (TrivSqZeroExt.fstHom K K K) := by
  intro h
  have h1 : (TrivSqZeroExt.fstHom K K K) 1 = 0 :=
    PointDer.map_one (TrivSqZeroExt.fstHom K K K) ⟨_, h⟩
  simp at h1

end PointDerGeneral

section HilbChartTangent

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] {k : ℕ}
  (x : Fin k → S) (ev : HilbChartRing K S k x →ₐ[K] K)

private noncomputable def hilbChartPointDerEquivAux :
    PointDer ev ≃
      ((hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2
        →ₗ[K ⊗[K] S]
          ((K ⊗[K] S) ⧸
            (hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2)) :=
  let N := hilbChartHomEquiv K S k x K ev
  let eMid :
      {ψ : HilbChartRing K S k x →ₐ[K] DualNumber K //
        (TrivSqZeroExt.fstHom K K K).comp ψ = ev} ≃
      {N' : G(k, DualNumber K ⊗[K] S; DualNumber K) //
        map (TrivSqZeroExt.fstHom K K K) N' = N.1 ∧ N'.hilbIdealLocus = ⊥} :=
    { toFun := fun ψ ↦
        ⟨(hilbChartHomEquiv K S k x (DualNumber K) ψ.1).1, by
          rw [← hilbChartHomEquiv_comp, ψ.2],
          (hilbChartHomEquiv K S k x (DualNumber K) ψ.1).2.2⟩
      invFun := fun N' ↦
        ⟨(hilbChartHomEquiv K S k x (DualNumber K)).symm
            ⟨N'.1, (mem_chart_trivSqZeroExt_iff x N'.1).2 (by rw [N'.2.1]; exact N.2.1), N'.2.2⟩,
          (hilbChartHomEquiv K S k x K).injective <| Subtype.ext <| by
            rw [hilbChartHomEquiv_comp, Equiv.apply_symm_apply, N'.2.1]⟩
      left_inv := fun ψ ↦ Subtype.ext <|
        (hilbChartHomEquiv K S k x (DualNumber K)).symm_apply_apply ψ.1
      right_inv := fun N' ↦ Subtype.ext <| by
        change (hilbChartHomEquiv K S k x (DualNumber K)
          ((hilbChartHomEquiv K S k x (DualNumber K)).symm _)).1 = N'.1
        rw [Equiv.apply_symm_apply] }
  ((pointDerEquivDualNumberLift ev).trans eMid).trans (hilbDualNumberFiberEquiv N.1 N.2.2).symm

private lemma hilbChartPointDerEquivAux_apply (δ : PointDer ev)
    (y : (hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2) :
    hilbChartPointDerEquivAux x ev δ y =
      - ∑ j : Fin k,
          (((δ.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K y.1 j) •
            Ideal.Quotient.mk
              ((hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2)
              ((1 : K) ⊗ₜ[K] x j) := by
  let N := hilbChartHomEquiv K S k x K ev
  let ψ := pointDerEquivDualNumberLift ev δ
  let u := ChartAlgebra.universalLinearMap K x
  let d : Fin k → K :=
    ((δ.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ u).liftBaseChange K y.1
  let w : K ⊗[K] S := - ∑ j : Fin k, d j • ((1 : K) ⊗ₜ[K] x j)
  let N' := (hilbChartHomEquiv K S k x (DualNumber K) ψ.1).1
  have hmem : (trivSqZeroExtTensorEquiv K S K K).symm (y.1, (1 : K) ⊗ₜ[K] w) ∈ N'.toSubmodule := by
    let Ψ := ((ψ.1.comp (hilbChartMk K S k x)).toLinearMap.compLeft (Fin k) ∘ₗ
      u).liftBaseChange (DualNumber K)
    have hz_eq : (trivSqZeroExtTensorEquiv K S K K).symm (y.1, (1 : K) ⊗ₜ[K] w) =
        (TrivSqZeroExt.inlAlgHom K K K).toLinearMap.rTensor S y.1 +
          ∑ i : Fin k, (TrivSqZeroExt.inr (-d i) : DualNumber K) ⊗ₜ[K] x i := by
      have h1 : (trivSqZeroExtTensorEquiv K S K K).symm (y.1, 0) =
          (TrivSqZeroExt.inlAlgHom K K K).toLinearMap.rTensor S y.1 := by
        refine LinearMap.congr_fun (TensorProduct.ext' fun a s ↦ ?_ :
          (trivSqZeroExtTensorEquiv K S K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _ =
            (TrivSqZeroExt.inlAlgHom K K K).toLinearMap.rTensor S) y.1
        exact trivSqZeroExtTensorEquiv_symm_inl_tmul a s
      have hpair : (y.1, (1 : K) ⊗ₜ[K] w) =
          (y.1, 0) + ∑ i : Fin k,
            ((0 : K ⊗[K] S), (-d i) ⊗ₜ[K] ((1 : K) ⊗ₜ[K] x i)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) ?_
        rw [Prod.snd_add, Prod.snd_sum]
        simp only [w, zero_add, tmul_neg, tmul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, ← TensorProduct.neg_tmul]
      rw [hpair, map_add, h1, map_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact trivSqZeroExtTensorEquiv_symm_inr_tmul (-d i) (x i)
    rw [show N'.toSubmodule = LinearMap.ker Ψ from toSubmodule_chartHomEquiv_apply x _,
      LinearMap.mem_ker, hz_eq, map_add, map_sum]
    have hy_ker : (((ev.comp (hilbChartMk K S k x)).toLinearMap.compLeft (Fin k) ∘ₗ
        u).liftBaseChange K) y.1 = 0 :=
      LinearMap.mem_ker.1 <| by
        rw [← toSubmodule_chartHomEquiv_apply x (ev.comp (hilbChartMk K S k x))]
        exact (mem_hilbIdeal N.1 N.2.2).1 y.2
    have hfst : (LinearMap.pi fun j ↦ (TrivSqZeroExt.fstHom K K K).toLinearMap ∘ₗ
          LinearMap.proj j ∘ₗ Ψ.restrictScalars K) ∘ₗ
          (TrivSqZeroExt.inlAlgHom K K K).toLinearMap.rTensor S =
        ((ev.comp (hilbChartMk K S k x)).toLinearMap.compLeft (Fin k) ∘ₗ u).liftBaseChange K :=
      TensorProduct.ext' fun a s ↦ funext fun j ↦ by
        dsimp only [Ψ]
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
          LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.inlAlgHom_apply, LinearMap.liftBaseChange_tmul, Pi.smul_apply,
          smul_eq_mul, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
          LinearMap.compLeft_apply]
        exact congrArg (a * ·) (AlgHom.congr_fun ψ.2 (hilbChartMk K S k x (u s j)))
    have hsnd : (LinearMap.pi fun j ↦ (TrivSqZeroExt.sndHom K K) ∘ₗ
          LinearMap.proj j ∘ₗ Ψ.restrictScalars K) ∘ₗ
          (TrivSqZeroExt.inlAlgHom K K K).toLinearMap.rTensor S =
        ((δ.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ u).liftBaseChange K :=
      TensorProduct.ext' fun a s ↦ funext fun j ↦ by
        dsimp only [Ψ, ψ]
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
          LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.inlAlgHom_apply, LinearMap.liftBaseChange_tmul, Pi.smul_apply,
          TrivSqZeroExt.sndHom_apply, smul_eq_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, smul_zero, add_zero, LinearMap.compLeft_apply,
          Function.comp_apply, AlgHom.comp_apply, pointDerEquivDualNumberLift_apply_snd]
    have hsingle (i : Fin k) :
        Ψ ((TrivSqZeroExt.inr (-d i) : DualNumber K) ⊗ₜ[K] x i) =
          Pi.single i (TrivSqZeroExt.inr (-d i)) := funext fun j ↦ by
      dsimp only [Ψ]
      rw [LinearMap.liftBaseChange_tmul, Pi.smul_apply, smul_eq_mul]
      have huij := congrFun (ChartAlgebra.universalLinearMap_apply_self K x i) j
      refine TrivSqZeroExt.ext (by
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, Pi.single_apply]
        split_ifs <;> rfl) ?_
      change (TrivSqZeroExt.inr (-d i) * (ψ.1.comp (hilbChartMk K S k x)) (u (x i) j)).snd =
        ((Pi.single i (TrivSqZeroExt.inr (-d i)) : Fin k → DualNumber K) j).snd
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, TrivSqZeroExt.snd_inr,
        zero_add, huij, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hsingle i]
    funext j
    have hj1 := congrFun (LinearMap.congr_fun hfst y.1) j
    have hj2 := congrFun (LinearMap.congr_fun hsnd y.1) j
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.sndHom_apply, hy_ker, Pi.zero_apply] at hj1 hj2
    exact TrivSqZeroExt.ext (by simp [hj1, Pi.single_apply]) (by simp [hj2, d, Pi.single_apply])
  have hsub : (dualNumberFiberEquiv N.1
      ((dualNumberFiberEquiv N.1).symm
        ⟨N', by rw [← hilbChartHomEquiv_comp, ψ.2]⟩)).1.toSubmodule = N'.toSubmodule :=
    congrArg (fun p ↦ p.1.toSubmodule) ((dualNumberFiberEquiv N.1).apply_symm_apply _)
  rw [← hsub, dualNumberFiberEquiv_apply, toSubmodule_squareZeroLift,
    mem_squareZeroLiftSubmodule_iff, LinearEquiv.apply_symm_apply] at hmem
  have hlid := congrArg (TensorProduct.lid K ((K ⊗[K] S) ⧸ N.1.toSubmodule)) hmem.2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, one_smul] at hlid
  have hphi : hilbChartPointDerEquivAux x ev δ y =
      (quotHilbIdealLinearEquiv N.1 N.2.2).symm (N.1.toSubmodule.mkQ w) := by
    dsimp only [hilbChartPointDerEquivAux, Equiv.trans_apply]
    rw [hilbDualNumberFiberEquiv_symm_apply, hilbDualDeformationLinearEquiv_symm_apply]
    exact congrArg (quotHilbIdealLinearEquiv N.1 N.2.2).symm hlid.symm
  rw [hphi]
  simp only [w, d, u, N, map_neg, map_sum, map_smul, Submodule.mkQ_apply,
    quotHilbIdealLinearEquiv_symm_mk]

/-- Canonical `K`-linear isomorphism identifying point derivations at `ev` with the Hilbert
Zariski tangent space `N.hilbIdeal hN →ₗ[K ⊗[K] S] ((K ⊗[K] S) ⧸ N.hilbIdeal hN)`. -/
noncomputable def pointDerHilbChartLinearEquiv :
    PointDer ev ≃ₗ[K]
      ((hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2
        →ₗ[K ⊗[K] S]
          ((K ⊗[K] S) ⧸
            (hilbChartHomEquiv K S k x K ev).1.hilbIdeal (hilbChartHomEquiv K S k x K ev).2.2)) :=
  LinearEquiv.ofBijective
    { toFun := hilbChartPointDerEquivAux x ev
      map_add' := fun δ₁ δ₂ ↦ by
        ext y
        simp only [hilbChartPointDerEquivAux_apply, LinearMap.add_apply, ← neg_add,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul]
        congr 1
        have hlin : ((((δ₁ + δ₂).1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K) =
            (((δ₁.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K) +
            (((δ₂.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K) :=
          TensorProduct.ext' fun a s ↦ funext fun _ ↦ by
            simp only [LinearMap.liftBaseChange_tmul, LinearMap.add_apply, Pi.add_apply,
              Pi.smul_apply, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
              Submodule.coe_add, smul_add]
        exact congrFun (LinearMap.congr_fun hlin y.1) j
      map_smul' := fun c δ ↦ by
        ext y
        simp only [hilbChartPointDerEquivAux_apply, RingHom.id_apply, LinearMap.smul_apply,
          smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
        congr 1
        have hlin : ((((c • δ).1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K) =
            c • (((δ.1.comp (hilbChartMk K S k x).toLinearMap).compLeft (Fin k) ∘ₗ
              ChartAlgebra.universalLinearMap K x).liftBaseChange K) :=
          TensorProduct.ext' fun a s ↦ funext fun _ ↦ by
            simp only [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, Pi.smul_apply,
              LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
              SetLike.val_smul, smul_eq_mul]
            ring
        exact congrFun (LinearMap.congr_fun hlin y.1) j }
    (hilbChartPointDerEquivAux x ev).bijective

/-- Transporting `I →ₗ[R₁] (R₁ ⧸ I)` along a `K`-algebra equivalence `e : R₁ ≃ₐ[K] R₂`. -/
noncomputable def idealHomCongrAlgEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂) (I : Ideal R₁) :
    (I →ₗ[R₁] (R₁ ⧸ I)) ≃ₗ[K] (I.map e.toRingHom →ₗ[R₂] (R₂ ⧸ I.map e.toRingHom)) := by
  let eI : I ≃ₗ[K] I.map e.toRingHom :=
    { toFun := fun a ↦ ⟨e a.1, Ideal.mem_map_of_mem _ a.2⟩
      invFun := fun b ↦ ⟨e.symm b.1, by
        rcases (Ideal.mem_map_iff_of_surjective _ e.surjective).1 b.2 with ⟨a, ha, hab⟩
        have : e.symm b.1 = a := by rw [← hab]; exact e.symm_apply_apply a
        rwa [this]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul e c a.1)
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
  let eQRing : (R₁ ⧸ I) ≃+* (R₂ ⧸ I.map e.toRingHom) :=
    Ideal.quotientEquiv I (I.map e.toRingHom) e.toRingEquiv rfl
  have heI_smul (r : R₁) (a : I) : eI (r • a) = e r • eI a :=
    Subtype.ext (map_mul e r a.1)
  have heI_symm_smul (r : R₂) (b : I.map e.toRingHom) :
      eI.symm (r • b) = e.symm r • eI.symm b :=
    Subtype.ext (map_mul e.symm r b.1)
  have heQ_smul (r : R₁) (q : R₁ ⧸ I) : eQRing (r • q) = e r • eQRing q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change eQRing (Ideal.Quotient.mk I (r * a)) = e r • eQRing (Ideal.Quotient.mk I a)
    rw [map_mul, eQRing.map_mul]
    rfl
  have heQ_symm_smul (r : R₂) (q : R₂ ⧸ I.map e.toRingHom) :
      eQRing.symm (r • q) = e.symm r • eQRing.symm q := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change eQRing.symm (Ideal.Quotient.mk _ (r * b)) =
      e.symm r • eQRing.symm (Ideal.Quotient.mk _ b)
    rw [map_mul, eQRing.symm.map_mul]
    rfl
  exact
    { toFun := fun φ ↦
        { toFun := fun b ↦ eQRing (φ (eI.symm b))
          map_add' := fun b₁ b₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun r b ↦ by
            rw [heI_symm_smul, φ.map_smul, heQ_smul, RingHom.id_apply, e.apply_symm_apply] }
      invFun := fun ψ ↦
        { toFun := fun a ↦ eQRing.symm (ψ (eI a))
          map_add' := fun a₁ a₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun r a ↦ by
            rw [heI_smul, ψ.map_smul, heQ_symm_smul, RingHom.id_apply, e.symm_apply_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ map_add eQRing _ _
      map_smul' := fun c φ ↦ LinearMap.ext fun b ↦ by
        change eQRing (c • φ (eI.symm b)) = c • eQRing (φ (eI.symm b))
        rw [← algebraMap_smul R₁ c, ← algebraMap_smul R₂ c, heQ_smul, e.commutes]
      left_inv := fun φ ↦ LinearMap.ext fun a ↦ by
        change eQRing.symm (eQRing (φ (eI.symm (eI a)))) = φ a
        rw [eI.symm_apply_apply, eQRing.symm_apply_apply]
      right_inv := fun ψ ↦ LinearMap.ext fun b ↦ by
        change eQRing (eQRing.symm (ψ (eI (eI.symm b)))) = ψ b
        rw [eI.apply_symm_apply, eQRing.apply_symm_apply] }

/-- **Exact Zariski cotangent-space dimension at a `K`-rational point of an affine Hilbert chart.**
When `S` is of finite type over `K`, `HilbChartRing K S k x` is Noetherian, and the dimension of the
augmentation cotangent space equals `dim_K Hom_S(I, S ⧸ I)` for the ideal `I ⊆ S` corresponding to
the `K`-point `ev`. -/
theorem finrank_kernelCotangent_hilbChart_eq_idealHom [Algebra.FiniteType K S]
    (I : Ideal S)
    (hI : I = ((hilbChartHomEquiv K S k x K ev).1.hilbIdeal
      (hilbChartHomEquiv K S k x K ev).2.2).map (Algebra.TensorProduct.lid K S).toRingHom) :
    Module.finrank K (RingHom.ker (ev : HilbChartRing K S k x →+* K)).Cotangent =
      Module.finrank K (I →ₗ[S] (S ⧸ I)) := by
  have : IsNoetherianRing (HilbChartRing K S k x) := Algebra.FiniteType.isNoetherianRing K _
  have : Module.Finite K (RingHom.ker (ev : HilbChartRing K S k x →+* K)).Cotangent := by
    have : Module.Finite K
        (IsLocalRing.ResidueField
          ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk (AlgHom.kernelPoint ev))) :=
      Module.Finite.equiv (AlgHom.kernelResidueFieldAlgEquiv ev).toLinearEquiv
    have : Module.Finite K
        (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
          (Spec (.of (HilbChartRing K S k x))) (AlgHom.kernelPoint ev)) :=
      Module.Finite.trans
        (IsLocalRing.ResidueField
          ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk (AlgHom.kernelPoint ev))) _
    exact Module.Finite.equiv (AlgHom.kernelCotangentLinearEquivZariski ev).symm
  subst hI
  rw [← Subspace.dual_finrank_eq (K := K),
    (dualKernelCotangentEquivPointDer ev).finrank_eq,
    (pointDerHilbChartLinearEquiv x ev).finrank_eq,
    (idealHomCongrAlgEquiv (Algebra.TensorProduct.lid K S) _).finrank_eq]

/-- **Regularity criterion at a `K`-rational point of an affine Hilbert chart.** If the Krull
dimension of the stalk at `AlgHom.kernelPoint ev` is at least `dim_K Hom_S(I, S ⧸ I)`, then the
stalk of `hilbScheme K S k` at `hilbChartι K S k x (AlgHom.kernelPoint ev)` is a regular local ring
of Krull dimension equal to `dim_K Hom_S(I, S ⧸ I)`. -/
theorem isRegularLocalRing_stalk_hilbChart_of_le [Algebra.FiniteType K S]
    (I : Ideal S)
    (hI : I = ((hilbChartHomEquiv K S k x K ev).1.hilbIdeal
      (hilbChartHomEquiv K S k x K ev).2.2).map (Algebra.TensorProduct.lid K S).toRingHom)
    {d : ℕ} (htan : Module.finrank K (I →ₗ[S] (S ⧸ I)) ≤ d)
    (hdim : (d : WithBot ℕ∞) ≤
      ringKrullDim ((hilbScheme K S k).presheaf.stalk
        (hilbChartι K S k x (AlgHom.kernelPoint ev)))) :
    IsRegularLocalRing ((hilbScheme K S k).presheaf.stalk
        (hilbChartι K S k x (AlgHom.kernelPoint ev))) ∧
      ringKrullDim ((hilbScheme K S k).presheaf.stalk
        (hilbChartι K S k x (AlgHom.kernelPoint ev))) = d := by
  have : IsNoetherianRing (HilbChartRing K S k x) := Algebra.FiniteType.isNoetherianRing K _
  let eStalk :=
    (asIso ((hilbChartι K S k x).stalkMap (AlgHom.kernelPoint ev))).commRingCatIsoToRingEquiv
  have hdim_eq :
      ringKrullDim ((hilbScheme K S k).presheaf.stalk
          (hilbChartι K S k x (AlgHom.kernelPoint ev))) =
        ringKrullDim ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk
          (AlgHom.kernelPoint ev)) :=
    ringKrullDim_eq_of_ringEquiv eStalk
  have hle : ringKrullDim ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk
      (AlgHom.kernelPoint ev)) ≤ d := by
    refine (AlgHom.ringKrullDim_kernelStalk_le_finrank_kernelCotangent ev).trans ?_
    rw [finrank_kernelCotangent_hilbChart_eq_idealHom x ev I hI]
    exact_mod_cast htan
  have heq : ringKrullDim ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk
      (AlgHom.kernelPoint ev)) = d :=
    le_antisymm hle (hdim_eq ▸ hdim)
  have hcot : Module.finrank K (RingHom.ker (ev : HilbChartRing K S k x →+* K)).Cotangent = d := by
    rw [finrank_kernelCotangent_hilbChart_eq_idealHom x ev I hI]
    refine le_antisymm htan ?_
    have hle' := AlgHom.ringKrullDim_kernelStalk_le_finrank_kernelCotangent ev
    rw [heq, finrank_kernelCotangent_hilbChart_eq_idealHom x ev I hI] at hle'
    exact_mod_cast hle'
  have hregSpec : IsRegularLocalRing ((Spec (.of (HilbChartRing K S k x))).presheaf.stalk
      (AlgHom.kernelPoint ev)) :=
    (AlgHom.isRegularLocalRing_kernelStalk_iff ev).2 (by rw [hcot, heq])
  exact ⟨(isRegularLocalRing_stalk_iff_of_isOpenImmersion (hilbChartι K S k x)
    (AlgHom.kernelPoint ev)).2 hregSpec, hdim_eq.trans heq⟩

end HilbChartTangent

end TangentSpace

end TauCeti.AlgebraicGeometry
