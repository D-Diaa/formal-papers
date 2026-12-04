module

public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.RingTheory.Grassmannian.Chart.Transition

import PaperLib.AlgebraicGeometry.Grassmannian.Duality
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Grassmannian.Chart.Locus
import TauCeti.RingTheory.Grassmannian.Localization

/-!
# Determinant Line Quotients and the Global Plücker Embedding

In Grothendieck's quotient convention over an arbitrary commutative ring `A` and an arbitrary
`A`-module `P`, any point `N ∈ G(k, P; A)` has quotient `Q = P ⧸ N` finitely generated,
projective, and of constant stalk rank `k`, so its top exterior power `⋀[A]^k Q` is an invertible
`A`-module of constant stalk rank `k.choose k = 1`. Taking the kernel of the canonical surjection
`⋀^k π_N : ⋀[A]^k P →ₗ[A] ⋀[A]^k Q` defines the exterior Plücker map
`PaperLib.Module.Grassmannian.pluckerPoint : G(k, P; A) → G(1, ⋀[A]^k P; A)` without any freeness,
finiteness, or domain assumptions on `A` or `P`.

For an `R`-module `M` and commutative `R`-algebra `A`, precomposing with the inverse exterior
base-change isomorphism `A ⊗[R] ⋀[R]^k M ≃ₗ[A] ⋀[A]^k (A ⊗[R] M)` yields the functorial Plücker
map `PaperLib.Module.Grassmannian.functorPlucker`, which commutes with scalar extension along
`R`-algebra homomorphisms (`PaperLib.Module.Grassmannian.functorPlucker_map`) and assembles into a
natural transformation `PaperLib.Module.Grassmannian.pluckerNatTrans`. We prove exact
standard-chart pullback compatibility
(`PaperLib.Module.Grassmannian.pluckerPoint_mem_chart_wedgeSingleton_iff`), identify the
normalized chart linear functional on exterior products with transition determinants
(`PaperLib.Module.Grassmannian.pluckerChartFunctional_ιMulti_eq_det_chartMatrix`), establish global
injectivity of both `pluckerPoint` and `functorPlucker` over arbitrary commutative rings and
modules (`PaperLib.Module.Grassmannian.pluckerPoint_injective`,
`PaperLib.Module.Grassmannian.functorPlucker_injective`), and exhibit concrete coordinate-plane
witnesses in `G(2, Fin 4 → ℤ; ℤ)`.

## Main declarations

* `PaperLib.Module.Grassmannian.pluckerPoint`,
  `PaperLib.Module.Grassmannian.toSubmodule_pluckerPoint`: the exterior Plücker map
  `G(k, P; A) → G(1, ⋀[A]^k P; A)` and its kernel characterization.
* `PaperLib.Module.Grassmannian.functorPlucker`,
  `PaperLib.Module.Grassmannian.toSubmodule_functorPlucker`,
  `PaperLib.Module.Grassmannian.toSubmodule_functorPlucker_eq_map`: the functorial Plücker point in
  `G(1, A ⊗[R] ⋀[R]^k M; A)` and its comparison with `pluckerPoint` via
  `TauCeti.exteriorPower.equivBaseChange`.
* `PaperLib.Module.Grassmannian.wedgeSingleton`,
  `PaperLib.Module.Grassmannian.wedgeSingleton_apply`: the `1`-tuple `Fin 1 → ⋀[A]^k P` with sole
  entry `exteriorPower.ιMulti A k y`.
* `PaperLib.Module.Grassmannian.functorPlucker_map`,
  `PaperLib.Module.Grassmannian.pluckerNatTrans`,
  `PaperLib.Module.Grassmannian.pluckerNatTrans_app`: base-change naturality and the bundled
  natural transformation of Grassmannian functors.
* `PaperLib.Module.Grassmannian.pluckerPoint_mem_chart_wedgeSingleton_iff`,
  `PaperLib.Module.Grassmannian.functorPlucker_mem_chart_iff`: exact chart pullback equivalences.
* `PaperLib.Module.Grassmannian.pluckerChartFunctional`,
  `PaperLib.Module.Grassmannian.ker_pluckerChartFunctional`,
  `PaperLib.Module.Grassmannian.pluckerChartFunctional_ιMulti_self`,
  `PaperLib.Module.Grassmannian.eq_pluckerChartFunctional_iff`,
  `PaperLib.Module.Grassmannian.existsUnique_pluckerChartFunctional`,
  `PaperLib.Module.Grassmannian.pluckerChartFunctional_ιMulti_eq_det_chartMatrix`: the unique
  normalized chart linear functional `Ψ_{N, x} : ⋀[R]^k M →ₗ[R] R` and its transition-determinant
  formula.
* `PaperLib.Module.Grassmannian.pluckerPoint_injOn_chart`,
  `PaperLib.Module.Grassmannian.pluckerPoint_injective`,
  `PaperLib.Module.Grassmannian.functorPlucker_injective`: local chart injectivity and global
  injectivity of the Plücker morphism over arbitrary commutative rings and arbitrary modules.
* `PaperLib.Module.Grassmannian.intPluckerPlane01`,
  `PaperLib.Module.Grassmannian.intPluckerPlane23`,
  `PaperLib.Module.Grassmannian.intPluckerPlane01_ne_intPluckerPlane23`,
  `PaperLib.Module.Grassmannian.pluckerPoint_intPluckerPlane01_ne`: concrete `ℤ`-plane witnesses in
  `G(2, Fin 4 → ℤ; ℤ)`.
-/

public section

universe u v w

open CategoryTheory
open TensorProduct hiding ext
open Module Module.Grassmannian

namespace PaperLib.Module.Grassmannian

/-! ### Exterior-power Plücker map, functorial Plücker point, and exterior singletons -/

section PluckerMap

/-- For a Grassmannian point `N ∈ G(k, P; A)`, the exterior Plücker point
`pluckerPoint N ∈ G(1, ⋀[A]^k P; A)` is the kernel of the canonical surjection
`⋀^k π_N : ⋀[A]^k P →ₗ[A] ⋀[A]^k (P ⧸ N)` onto the rank-`1` top exterior power of `P ⧸ N`. -/
noncomputable def pluckerPoint {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) : G(1, ⋀[A]^k P; A) :=
  ofSurjective (exteriorPower.map k N.toSubmodule.mkQ)
    (exteriorPower.map_surjective N.toSubmodule.mkQ_surjective)
    (fun p ↦ by rw [exteriorPower.rankAtStalk_eq_choose, N.rankAtStalk_eq, Nat.choose_self])

/-- Definitional formula for `PaperLib.Module.Grassmannian.pluckerPoint` via `ofSurjective`. -/
theorem pluckerPoint_def {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) :
    pluckerPoint N =
      ofSurjective (exteriorPower.map k N.toSubmodule.mkQ)
        (exteriorPower.map_surjective N.toSubmodule.mkQ_surjective)
        (fun p ↦ by rw [exteriorPower.rankAtStalk_eq_choose, N.rankAtStalk_eq, Nat.choose_self]) :=
  (rfl)

/-- The underlying submodule of `pluckerPoint N` is the kernel of
`exteriorPower.map k N.toSubmodule.mkQ`. -/
@[simp, grind =]
theorem toSubmodule_pluckerPoint {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) :
    (pluckerPoint N).toSubmodule = LinearMap.ker (exteriorPower.map k N.toSubmodule.mkQ) :=
  toSubmodule_ofSurjective _ _ _

/-- For a commutative `R`-algebra `A` and `N ∈ G(k, A ⊗[R] M; A)`, the functorial Plücker point
`functorPlucker N ∈ G(1, A ⊗[R] ⋀[R]^k M; A)` is the kernel of `⋀^k π_N` precomposed with the
inverse scalar-extension equivalence `A ⊗[R] ⋀[R]^k M ≃ₗ[A] ⋀[A]^k (A ⊗[R] M)`. -/
noncomputable def functorPlucker {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] M; A)) : G(1, A ⊗[R] ⋀[R]^k M; A) :=
  ofSurjective
    ((exteriorPower.map k N.toSubmodule.mkQ) ∘ₗ
      (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap)
    ((exteriorPower.map_surjective N.toSubmodule.mkQ_surjective).comp
      (TauCeti.exteriorPower.equivBaseChange A k).symm.surjective)
    (fun p ↦ by rw [exteriorPower.rankAtStalk_eq_choose, N.rankAtStalk_eq, Nat.choose_self])

/-- Definitional formula for `PaperLib.Module.Grassmannian.functorPlucker` via `ofSurjective`. -/
theorem functorPlucker_def {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {k : ℕ} {A : Type w} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    functorPlucker N =
      ofSurjective
        ((exteriorPower.map k N.toSubmodule.mkQ) ∘ₗ
          (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap)
        ((exteriorPower.map_surjective N.toSubmodule.mkQ_surjective).comp
          (TauCeti.exteriorPower.equivBaseChange A k).symm.surjective)
        (fun p ↦ by rw [exteriorPower.rankAtStalk_eq_choose, N.rankAtStalk_eq, Nat.choose_self]) :=
  (rfl)

/-- The underlying submodule of `functorPlucker N` is the kernel of
`exteriorPower.map k N.toSubmodule.mkQ` precomposed with
`(TauCeti.exteriorPower.equivBaseChange A k).symm`. -/
@[simp, grind =]
theorem toSubmodule_functorPlucker {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    (functorPlucker N).toSubmodule =
      LinearMap.ker ((exteriorPower.map k N.toSubmodule.mkQ) ∘ₗ
        (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap) :=
  toSubmodule_ofSurjective _ _ _

/-- The underlying submodule of `functorPlucker N` is the image of `(pluckerPoint N).toSubmodule`
under the scalar-extension equivalence `TauCeti.exteriorPower.equivBaseChange A k`. -/
theorem toSubmodule_functorPlucker_eq_map {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    (functorPlucker N).toSubmodule =
      (pluckerPoint N).toSubmodule.map
        (TauCeti.exteriorPower.equivBaseChange A k).toLinearMap := by
  rw [toSubmodule_functorPlucker, toSubmodule_pluckerPoint, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-- For a `k`-tuple `y : Fin k → P`, its exterior singleton `wedgeSingleton y : Fin 1 → ⋀[A]^k P`
is the `1`-tuple with sole entry `exteriorPower.ιMulti A k y`. -/
def wedgeSingleton {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P] {k : ℕ}
    (y : Fin k → P) : Fin 1 → ⋀[A]^k P :=
  fun _ ↦ exteriorPower.ιMulti A k y

/-- Definitional equation for `PaperLib.Module.Grassmannian.wedgeSingleton`. -/
theorem wedgeSingleton_def {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (y : Fin k → P) :
    wedgeSingleton y = fun _ ↦ exteriorPower.ιMulti A k y :=
  (rfl)

/-- Evaluation of `wedgeSingleton y` at any index `i : Fin 1` gives `exteriorPower.ιMulti A k y`. -/
@[simp, grind =]
theorem wedgeSingleton_apply {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (y : Fin k → P) (i : Fin 1) :
    wedgeSingleton y i = exteriorPower.ιMulti A k y :=
  (rfl)

end PluckerMap

/-! ### Base-change naturality, chart pullback equivalence, and transition determinants -/

section NaturalityAndCharts

attribute [local ext high] ConcreteCategory.hom_ext

/-- Formation of `functorPlucker` commutes with base change along every `R`-algebra homomorphism
`f : A →ₐ[R] B`. -/
@[simp]
theorem functorPlucker_map {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    functorPlucker (map f N) = map f (functorPlucker N) := by
  algebraize [f.toRingHom]
  let Q := (A ⊗[R] M) ⧸ N.toSubmodule
  let πA : A ⊗[R] ⋀[R]^k M →ₗ[A] ⋀[A]^k Q :=
    (exteriorPower.map k N.toSubmodule.mkQ) ∘ₗ
      (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap
  have hπA : Function.Surjective πA :=
    (exteriorPower.map_surjective N.toSubmodule.mkQ_surjective).comp
      (TauCeti.exteriorPower.equivBaseChange A k).symm.surjective
  let eπ : ((A ⊗[R] ⋀[R]^k M) ⧸ (functorPlucker N).toSubmodule) ≃ₗ[A] ⋀[A]^k Q :=
    Submodule.quotEquivOfEq _ _ (toSubmodule_functorPlucker N) ≪≫ₗ
      πA.quotKerEquivOfSurjective hπA
  let θ : ((B ⊗[R] M) ⧸ (map f N).toSubmodule) ≃ₗ[B] B ⊗[A] Q :=
    Submodule.quotEquivOfEq _ _ (map_toSubmodule f N) ≪≫ₗ
      (baseChangeMkQ B N.toSubmodule).quotKerEquivOfSurjective
        (baseChangeMkQ_surjective N.toSubmodule)
  let Θ : ⋀[B]^k ((B ⊗[R] M) ⧸ (map f N).toSubmodule) ≃ₗ[B] B ⊗[A] ⋀[A]^k Q :=
    (θ.exteriorPower k).trans (TauCeti.exteriorPower.equivBaseChange B k)
  let Φ₁ : B ⊗[R] ⋀[R]^k M →ₗ[B] ⋀[B]^k ((B ⊗[R] M) ⧸ (map f N).toSubmodule) :=
    (exteriorPower.map k (map f N).toSubmodule.mkQ) ∘ₗ
      (TauCeti.exteriorPower.equivBaseChange B k).symm.toLinearMap
  have hcomp : Θ.toLinearMap ∘ₗ Φ₁ =
      (eπ.baseChange A B).toLinearMap ∘ₗ baseChangeMkQ B (functorPlucker N).toSubmodule := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b w
    refine Submodule.span_induction (p := fun w _ ↦
        (Θ.toLinearMap ∘ₗ Φ₁) (b ⊗ₜ[R] w) =
          ((eπ.baseChange A B).toLinearMap ∘ₗ baseChangeMkQ B (functorPlucker N).toSubmodule)
            (b ⊗ₜ[R] w))
      ?mem ?zero ?add ?smul (exteriorPower.ιMulti_span R k M ▸ Submodule.mem_top)
    · rintro _ ⟨m, rfl⟩
      have hθ (i : Fin k) : θ ((map f N).toSubmodule.mkQ (1 ⊗ₜ[R] m i)) =
          (1 : B) ⊗ₜ[A] N.toSubmodule.mkQ (1 ⊗ₜ[R] m i) := by
        simp [θ]
      simp only [Φ₁, Θ, eπ, πA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, map_smul,
        exteriorPower.map_apply_ιMulti, LinearEquiv.exteriorPower_apply_ιMulti, Function.comp_def,
        hθ, TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul, Finset.prod_const_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, baseChangeMkQ_tmul,
        LinearEquiv.baseChange_tmul, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk, one_smul]
    · simp
    · intro w₁ w₂ _ _ hw₁ hw₂
      rw [tmul_add, map_add, map_add, hw₁, hw₂]
    · intro r w' _ hw'
      rw [tmul_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hw']
  ext : 1
  have hker := congrArg LinearMap.ker hcomp
  rw [LinearEquiv.ker_comp, LinearEquiv.ker_comp] at hker
  rw [toSubmodule_functorPlucker, map_toSubmodule f (functorPlucker N), hker]

/-- The functorial Plücker morphism as a natural transformation from the `k`-th Grassmannian
functor of `M` to the `1`-st Grassmannian functor of `⋀[R]^k M` on commutative `R`-algebras. -/
noncomputable def pluckerNatTrans (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (k : ℕ) :
    functor.{u, v, max u w} (R := R) (M := M) k ⟶
      functor.{u, max u v, max u w} (R := R) (M := ⋀[R]^k M) 1 where
  app _ := ↾functorPlucker
  naturality _ _ f := by
    ext N : 1
    exact functorPlucker_map f.hom N

/-- Evaluating the Plücker natural transformation `pluckerNatTrans R M k` at a commutative
`R`-algebra `A` and point `N` yields `functorPlucker N`. -/
@[simp, grind =]
theorem pluckerNatTrans_app (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (k : ℕ) (A : CommAlgCat.{max u w, u} R) (N : G(k, A ⊗[R] M; A)) :
    (pluckerNatTrans.{u, v, w} R M k).app A N = functorPlucker N :=
  (rfl)

/-- **Chart pullback equivalence for the exterior Plücker map.** For every `N ∈ G(k, P; A)` and
`y : Fin k → P`, `pluckerPoint N` lies in the standard chart at `wedgeSingleton y` if and only if
`N` lies in the standard chart at `y`. -/
@[simp high, grind =]
theorem pluckerPoint_mem_chart_wedgeSingleton_iff {A : Type*} [CommRing A] {P : Type*}
    [AddCommGroup P] [Module A P] {k : ℕ} {N : G(k, P; A)} {y : Fin k → P} :
    pluckerPoint N ∈ chart A (wedgeSingleton y) ↔ N ∈ chart A y := by
  let Q := P ⧸ N.toSubmodule
  let π := N.toSubmodule.mkQ
  let Φ : ⋀[A]^k P →ₗ[A] ⋀[A]^k Q := exteriorPower.map k π
  have hΦ : LinearMap.range Φ = ⊤ :=
    LinearMap.range_eq_top.mpr (exteriorPower.map_surjective N.toSubmodule.mkQ_surjective)
  have hrange : Set.range (Φ ∘ wedgeSingleton y) = {exteriorPower.ιMulti A k (π ∘ y)} := by
    rw [Set.range_comp, wedgeSingleton_def, Set.range_const, Set.image_singleton]
    exact congrArg Set.singleton (exteriorPower.map_apply_ιMulti π y)
  have hchart : pluckerPoint N ∈ chart A (wedgeSingleton y) ↔
      Submodule.span A ({exteriorPower.ιMulti A k (π ∘ y)} : Set (⋀[A]^k Q)) = ⊤ := by
    rw [mem_chart_iff_sup_eq_top, toSubmodule_pluckerPoint, sup_comm,
      ← LinearMap.map_eq_top_iff hΦ, Submodule.map_span, ← Set.range_comp, hrange]
  rw [hchart]
  refine ⟨fun hspan ↦ ?_, fun hN ↦ ?_⟩
  · rw [← chartLocus_eq_top_iff]
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let K := m.ResidueField
    let w : Fin k → K ⊗[A] Q := fun i ↦ (1 : K) ⊗ₜ[A] π (y i)
    have hdim : Module.finrank K (K ⊗[A] Q) = k :=
      (Ideal.finrank_fiber_eq_rankAtStalk m).trans (N.rankAtStalk_eq _)
    have hspanK : Submodule.span K (Set.range w) = ⊤ := by
      by_cases hk : k = 0
      · subst hk
        have : Subsingleton (K ⊗[A] Q) := (Module.finrank_zero_iff (R := K)).mp hdim
        exact Subsingleton.elim _ _
      · have : NeZero k := ⟨hk⟩
        let eK := TauCeti.exteriorPower.equivBaseChange (R := A) (M := Q) K k
        have hw_span : Submodule.span K ({exteriorPower.ιMulti K k w} : Set (⋀[K]^k (K ⊗[A] Q))) =
            ⊤ := by
          apply Submodule.map_injective_of_injective eK.injective
          rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, LinearEquiv.range]
          dsimp only [eK, w, LinearEquiv.coe_toLinearMap]
          rw [TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul, Finset.prod_const_one]
          have hb := congrArg (Submodule.baseChange K) hspan
          rwa [Submodule.baseChange_span, Set.image_singleton, Submodule.baseChange_top] at hb
        have hdim_ext : Module.finrank K (⋀[K]^k (K ⊗[A] Q)) = 1 := by
          rw [exteriorPower.finrank_eq, hdim, Nat.choose_self]
        have : Nontrivial (⋀[K]^k (K ⊗[A] Q)) :=
          (Module.finrank_pos_iff (R := K)).mp (by rw [hdim_ext]; exact Nat.zero_lt_one)
        have hw_ne : exteriorPower.ιMulti K k w ≠ 0 := by
          intro hw0
          rw [hw0, Submodule.span_zero_singleton] at hw_span
          exact bot_ne_top hw_span
        have hli : LinearIndependent K w := (exteriorPower.ιMulti_ne_zero_iff w).mp hw_ne
        exact hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
    rw [chartLocus_def, TauCeti.fittingIdeal_le_iff_lt_finrank, Module.finrank_pos_iff,
      ← not_subsingleton_iff_nontrivial, ← Submodule.baseChange_eq_top_iff_subsingleton] at hle
    apply hle
    rw [Submodule.baseChange_span, ← Set.range_comp]
    exact hspanK
  · let e : (Fin k → A) ≃ₗ[A] Q := chartQuotEquiv ⟨N, hN⟩
    let b : Module.Basis (Fin k) A Q := (Pi.basisFun A (Fin k)).map e
    have hb : ⇑b = π ∘ y := by
      ext i
      rw [Module.Basis.map_apply, Pi.basisFun_apply, chartQuotEquiv_apply,
        Fintype.linearCombination_apply_single, one_smul]
      rfl
    rw [eq_top_iff]
    intro z _
    obtain ⟨r, rfl⟩ := b.exists_smul_ιMulti_eq z
    rw [hb]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)

/-- **Chart pullback equivalence for the functorial Plücker map.** For `N ∈ G(k, A ⊗[R] M; A)` and
`x : Fin k → M`, `functorPlucker N` lies in the standard chart at `1 ⊗ₜ (ιMulti R k x)` if and only
if `N` lies in the standard chart at `1 ⊗ₜ x`. -/
theorem functorPlucker_mem_chart_iff {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A] {N : G(k, A ⊗[R] M; A)}
    {x : Fin k → M} :
    functorPlucker N ∈ chart A (fun _ : Fin 1 ↦ (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k x) ↔
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) := by
  rw [← pluckerPoint_mem_chart_wedgeSingleton_iff (N := N), mem_chart_iff_sup_eq_top,
    mem_chart_iff_sup_eq_top, toSubmodule_functorPlucker_eq_map]
  let e := TauCeti.exteriorPower.equivBaseChange (R := R) (M := M) A k
  have hrange : (fun _ : Fin 1 ↦ (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k x) =
      e.toLinearMap ∘ wedgeSingleton (fun i ↦ (1 : A) ⊗ₜ[R] x i) := by
    ext i
    simp [e]
  rw [hrange, Set.range_comp, ← Submodule.map_span, ← Submodule.map_sup]
  refine ⟨fun h ↦ Submodule.map_injective_of_injective e.injective ?_,
    fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range]⟩
  rw [h, Submodule.map_top, LinearEquiv.range]

end NaturalityAndCharts

/-! ### Normalized Plücker chart functional and transition determinants -/

section ChartFunctional

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- For a chart point `N : chart R x`, `pluckerChartFunctional N : Module.Dual R (⋀[R]^k M)` is the
unique normalized `R`-linear functional `Ψ_{N, x}` with kernel `(pluckerPoint N.1).toSubmodule` and
value `1` at `exteriorPower.ιMulti R k x`. -/
noncomputable def pluckerChartFunctional {x : Fin k → M} (N : chart R x) :
    Module.Dual R (⋀[R]^k M) :=
  (LinearEquiv.funUnique (Fin 1) R R).toLinearMap ∘ₗ
    (chartEquiv R (wedgeSingleton x)
      ⟨pluckerPoint N.1, pluckerPoint_mem_chart_wedgeSingleton_iff.mpr N.2⟩).1

/-- Definitional formula for `PaperLib.Module.Grassmannian.pluckerChartFunctional`. -/
theorem pluckerChartFunctional_def {x : Fin k → M} (N : chart R x) :
    pluckerChartFunctional N =
      (LinearEquiv.funUnique (Fin 1) R R).toLinearMap ∘ₗ
        (chartEquiv R (wedgeSingleton x)
          ⟨pluckerPoint N.1, pluckerPoint_mem_chart_wedgeSingleton_iff.mpr N.2⟩).1 :=
  (rfl)

/-- The kernel of `pluckerChartFunctional N` equals `(pluckerPoint N.1).toSubmodule`. -/
@[simp, grind =]
theorem ker_pluckerChartFunctional {x : Fin k → M} (N : chart R x) :
    LinearMap.ker (pluckerChartFunctional N) = (pluckerPoint N.1).toSubmodule := by
  rw [pluckerChartFunctional_def, LinearEquiv.ker_comp, ker_chartEquiv_apply]

/-- The chart functional `pluckerChartFunctional N` evaluates to `1` on
`exteriorPower.ιMulti R k x`. -/
@[simp]
theorem pluckerChartFunctional_ιMulti_self {x : Fin k → M} (N : chart R x) :
    pluckerChartFunctional N (exteriorPower.ιMulti R k x) = 1 := by
  rw [pluckerChartFunctional_def, LinearMap.comp_apply]
  change (LinearEquiv.funUnique (Fin 1) R R)
      ((chartEquiv R (wedgeSingleton x)
        ⟨pluckerPoint N.1, pluckerPoint_mem_chart_wedgeSingleton_iff.mpr N.2⟩).1
        (wedgeSingleton x 0)) = 1
  rw [chartEquiv_apply_apply_self]
  rfl

/-- Any `R`-linear functional vanishing on `(pluckerPoint N.1).toSubmodule` and taking value `1` at
`exteriorPower.ιMulti R k x` equals `pluckerChartFunctional N`. -/
theorem eq_pluckerChartFunctional_of_le_ker {x : Fin k → M} (N : chart R x)
    {ψ : Module.Dual R (⋀[R]^k M)} (hker : (pluckerPoint N.1).toSubmodule ≤ LinearMap.ker ψ)
    (hx : ψ (exteriorPower.ιMulti R k x) = 1) :
    ψ = pluckerChartFunctional N := by
  have hmem : pluckerPoint N.1 ∈ chart R (wedgeSingleton x) :=
    pluckerPoint_mem_chart_wedgeSingleton_iff.mpr N.2
  have hspan : Submodule.span R
      (((pluckerPoint N.1).toSubmodule : Set (⋀[R]^k M)) ∪ Set.range (wedgeSingleton x)) = ⊤ := by
    rw [Submodule.span_union, Submodule.span_eq, ← mem_chart_iff_sup_eq_top.mp hmem]
  refine LinearMap.ext_on hspan ?_
  rintro w (hw | ⟨i, rfl⟩)
  · have hw₁ : ψ w = 0 := LinearMap.mem_ker.mp (hker hw)
    have hw₂ : pluckerChartFunctional N w = 0 :=
      LinearMap.mem_ker.mp (ker_pluckerChartFunctional N ▸ hw)
    rw [hw₁, hw₂]
  · rw [wedgeSingleton_apply, hx, pluckerChartFunctional_ιMulti_self]

/-- Uniqueness characterization of `pluckerChartFunctional N` by its kernel and normalization at
`exteriorPower.ιMulti R k x`. -/
theorem eq_pluckerChartFunctional_iff {x : Fin k → M} (N : chart R x)
    (ψ : Module.Dual R (⋀[R]^k M)) :
    ψ = pluckerChartFunctional N ↔
      LinearMap.ker ψ = (pluckerPoint N.1).toSubmodule ∧
        ψ (exteriorPower.ιMulti R k x) = 1 :=
  ⟨fun h ↦ h ▸ ⟨ker_pluckerChartFunctional N, pluckerChartFunctional_ιMulti_self N⟩,
    fun ⟨hker, hx⟩ ↦ eq_pluckerChartFunctional_of_le_ker N hker.ge hx⟩

/-- Existence and uniqueness of the normalized linear functional classifying `pluckerPoint N.1` in
`chart R (wedgeSingleton x)`. -/
theorem existsUnique_pluckerChartFunctional {x : Fin k → M} (N : chart R x) :
    ∃! ψ : Module.Dual R (⋀[R]^k M),
      LinearMap.ker ψ = (pluckerPoint N.1).toSubmodule ∧
        ψ (exteriorPower.ιMulti R k x) = 1 :=
  ⟨pluckerChartFunctional N,
    ⟨ker_pluckerChartFunctional N, pluckerChartFunctional_ιMulti_self N⟩,
    fun ψ hψ ↦ (eq_pluckerChartFunctional_iff N ψ).mpr hψ⟩

/-- Two points in the same chart `chart R x` having the same `pluckerPoint` have equal normalized
Plücker functionals. -/
theorem pluckerChartFunctional_eq_of_pluckerPoint_eq {x : Fin k → M} {N₁ N₂ : chart R x}
    (h : pluckerPoint N₁.1 = pluckerPoint N₂.1) :
    pluckerChartFunctional N₁ = pluckerChartFunctional N₂ := by
  rw [eq_pluckerChartFunctional_iff, ker_pluckerChartFunctional, h]
  exact ⟨rfl, pluckerChartFunctional_ιMulti_self N₁⟩

/-- **Plücker coordinates in a chart equal transition determinants.** Evaluating the normalized
functional `pluckerChartFunctional N` at `y₀ ∧ ⋯ ∧ y_{k-1}` yields `(chartMatrix N y).det`. -/
@[simp]
theorem pluckerChartFunctional_ιMulti_eq_det_chartMatrix {x : Fin k → M} (N : chart R x)
    (y : Fin k → M) :
    pluckerChartFunctional N (exteriorPower.ιMulti R k y) = (chartMatrix N y).det := by
  let φ : M →ₗ[R] Fin k → R := (chartEquiv R x N).1
  let bTop : ⋀[R]^k (Fin k → R) ≃ₗ[R] R := (Pi.basisFun R (Fin k)).exteriorPowerTopEquiv
  let ψ : Module.Dual R (⋀[R]^k M) := bTop.toLinearMap ∘ₗ exteriorPower.map k φ
  have hdet (z : Fin k → M) : ψ (exteriorPower.ιMulti R k z) = (chartMatrix N z).det := by
    simp only [ψ, bTop, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.map_apply_ιMulti, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
      Module.Basis.det_apply]
    congr 1
    ext i j
    simp [φ, Module.Basis.toMatrix_apply]
  have hφ : φ = (chartQuotEquiv N).symm.toLinearMap ∘ₗ N.1.toSubmodule.mkQ := by
    ext m : 1
    apply (chartQuotEquiv N).injective
    simpa [φ] using chartQuotEquiv_chartEquiv_apply x N m
  have hker : (pluckerPoint N.1).toSubmodule ≤ LinearMap.ker ψ := by
    have hψ : ψ = (bTop.toLinearMap ∘ₗ ((chartQuotEquiv N).symm.exteriorPower k).toLinearMap) ∘ₗ
        exteriorPower.map k N.1.toSubmodule.mkQ := by
      rw [LinearMap.comp_assoc, LinearEquiv.exteriorPower_toLinearMap, ← exteriorPower.map_comp,
        ← hφ]
    rw [hψ, toSubmodule_pluckerPoint]
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [LinearMap.comp_apply, hw, map_zero]
  have hψ_eq : ψ = pluckerChartFunctional N :=
    eq_pluckerChartFunctional_of_le_ker N hker (by rw [hdet x, chartMatrix_self, Matrix.det_one])
  rw [← hψ_eq, hdet y]

end ChartFunctional

/-! ### Global injectivity of the Plücker morphism -/

section Injectivity

/-- Cramer's column-replacement identity for `chartMatrix`: replacing the `i`-th entry of `y` by
`p` yields a transition matrix whose determinant is the `i`-th coordinate of `φ(p)`. -/
private lemma det_chartMatrix_update {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P]
    [Module A P] {k : ℕ} {y : Fin k → P} (N : chart A y) (i : Fin k) (p : P) :
    (chartMatrix N (Function.update y i p)).det = (chartEquiv A y N).1 p i := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro σ _ hσ
    have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hall
      apply hσ
      refine Equiv.ext fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        by_contra hσi
        exact hσi (σ.injective (hall (σ j) hσi))
      · exact hall j hji
    obtain ⟨j, hji, hσj⟩ := hex
    have hzero : chartMatrix N (Function.update y i p) (σ j) j = 0 := by
      simp [Function.update_of_ne hji, Pi.single_eq_of_ne hσj]
    have hprod : (∏ j', chartMatrix N (Function.update y i p) (σ j') j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod, smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-- On any single standard affine chart `chart A y`, the exterior Plücker map `pluckerPoint` is
injective. -/
theorem pluckerPoint_injOn_chart {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P]
    [Module A P] {k : ℕ} (y : Fin k → P) :
    Set.InjOn (pluckerPoint (A := A) (P := P) (k := k)) (chart A y) := by
  intro N₁ hN₁ N₂ hN₂ hP
  suffices (⟨N₁, hN₁⟩ : chart A y) = ⟨N₂, hN₂⟩ from congrArg Subtype.val this
  apply (chartEquiv A y).injective
  refine Subtype.ext (LinearMap.ext fun p ↦ funext fun i ↦ ?_)
  calc
    (chartEquiv A y ⟨N₁, hN₁⟩).1 p i
      = (chartMatrix ⟨N₁, hN₁⟩ (Function.update y i p)).det :=
        (det_chartMatrix_update ⟨N₁, hN₁⟩ i p).symm
    _ = pluckerChartFunctional ⟨N₁, hN₁⟩ (exteriorPower.ιMulti A k (Function.update y i p)) :=
        (pluckerChartFunctional_ιMulti_eq_det_chartMatrix ⟨N₁, hN₁⟩ _).symm
    _ = pluckerChartFunctional ⟨N₂, hN₂⟩ (exteriorPower.ιMulti A k (Function.update y i p)) :=
        DFunLike.congr_fun
          (pluckerChartFunctional_eq_of_pluckerPoint_eq (N₁ := ⟨N₁, hN₁⟩) (N₂ := ⟨N₂, hN₂⟩) hP) _
    _ = (chartMatrix ⟨N₂, hN₂⟩ (Function.update y i p)).det :=
        pluckerChartFunctional_ιMulti_eq_det_chartMatrix ⟨N₂, hN₂⟩ _
    _ = (chartEquiv A y ⟨N₂, hN₂⟩).1 p i :=
        det_chartMatrix_update ⟨N₂, hN₂⟩ i p

private lemma functorPlucker_lidPullback_eq_of_pluckerPoint_eq {A : Type*} [CommRing A]
    {P : Type*} [AddCommGroup P] [Module A P] {k : ℕ} {N₁ N₂ : G(k, P; A)}
    (h : pluckerPoint N₁ = pluckerPoint N₂) :
    functorPlucker (R := A) (M := P) (A := A) (congr (TensorProduct.lid A P).symm N₁) =
      functorPlucker (R := A) (M := P) (A := A) (congr (TensorProduct.lid A P).symm N₂) := by
  have hpl : ∀ N : G(k, P; A), (pluckerPoint (congr (TensorProduct.lid A P).symm N)).toSubmodule =
      (pluckerPoint N).toSubmodule.comap
        ((TensorProduct.lid A P).exteriorPower k).toLinearMap := by
    intro N
    let eQ := Submodule.Quotient.equiv (congr (TensorProduct.lid A P).symm N).toSubmodule
      N.toSubmodule (TensorProduct.lid A P) (by ext x; simp)
    have heQ : eQ.toLinearMap ∘ₗ (congr (TensorProduct.lid A P).symm N).toSubmodule.mkQ =
        N.toSubmodule.mkQ ∘ₗ (TensorProduct.lid A P).toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    have hext : (eQ.exteriorPower k).toLinearMap ∘ₗ
        exteriorPower.map k (congr (TensorProduct.lid A P).symm N).toSubmodule.mkQ =
          exteriorPower.map k N.toSubmodule.mkQ ∘ₗ
            ((TensorProduct.lid A P).exteriorPower k).toLinearMap := by
      rw [LinearEquiv.exteriorPower_toLinearMap, LinearEquiv.exteriorPower_toLinearMap,
        ← exteriorPower.map_comp, ← exteriorPower.map_comp, heQ]
    have hker := congrArg LinearMap.ker hext
    rw [LinearEquiv.ker_comp, LinearMap.ker_comp] at hker
    simpa [toSubmodule_pluckerPoint] using hker
  ext : 1
  rw [toSubmodule_functorPlucker_eq_map, toSubmodule_functorPlucker_eq_map, hpl N₁, hpl N₂, h]

/-- **Global injectivity of the exterior Plücker map.** Over any commutative ring `A` and any
`A`-module `P`, `pluckerPoint : G(k, P; A) → G(1, ⋀[A]^k P; A)` is injective. -/
theorem pluckerPoint_injective {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} : Function.Injective (pluckerPoint (A := A) (P := P) (k := k)) := by
  intro N₁ N₂ hP
  apply (congr (TensorProduct.lid A P).symm).injective
  let N₁' : G(k, A ⊗[A] P; A) := congr (TensorProduct.lid A P).symm N₁
  let N₂' : G(k, A ⊗[A] P; A) := congr (TensorProduct.lid A P).symm N₂
  have hFP : functorPlucker (R := A) (M := P) (A := A) N₁' =
      functorPlucker (R := A) (M := P) (A := A) N₂' :=
    functorPlucker_lidPullback_eq_of_pluckerPoint_eq hP
  let s : Set A := ⋃ y : Fin k → P, (chartLocus N₁' (fun i ↦ (1 : A) ⊗ₜ[A] y i) : Set A)
  have hs : Ideal.span s = ⊤ := by
    rw [Ideal.span_iUnion]
    simpa using iSup_chartLocus_tmul_eq_top (R := A) (M := P) N₁'
  refine eq_of_isLocalized_span (R := A) (M := P) s hs
    (B := fun r : s ↦ Localization.Away r.1) fun r ↦ ?_
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp r.2
  let fr : A →ₐ[A] Localization.Away r.1 :=
    IsScalarTower.toAlgHom A A (Localization.Away r.1)
  have htop : (chartLocus N₁' (fun i ↦ (1 : A) ⊗ₜ[A] y i)).map fr = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem fr hy)
      (IsLocalization.Away.algebraMap_isUnit r.1)
  have hmem₁ : map fr N₁' ∈ chart (Localization.Away r.1)
      (fun i ↦ (1 : Localization.Away r.1) ⊗ₜ[A] y i) :=
    (map_mem_chart_iff fr N₁' y).mpr htop
  have hFP_r : functorPlucker (map fr N₁') = functorPlucker (map fr N₂') := by
    rw [functorPlucker_map, functorPlucker_map, hFP]
  have hmem₂ : map fr N₂' ∈ chart (Localization.Away r.1)
      (fun i ↦ (1 : Localization.Away r.1) ⊗ₜ[A] y i) := by
    rw [← functorPlucker_mem_chart_iff, ← hFP_r, functorPlucker_mem_chart_iff]
    exact hmem₁
  have hP_r : pluckerPoint (map fr N₁') = pluckerPoint (map fr N₂') := by
    ext : 1
    have hmap := congrArg Grassmannian.toSubmodule hFP_r
    rw [toSubmodule_functorPlucker_eq_map, toSubmodule_functorPlucker_eq_map] at hmap
    exact Submodule.map_injective_of_injective
      (TauCeti.exteriorPower.equivBaseChange (Localization.Away r.1) k).injective hmap
  exact pluckerPoint_injOn_chart _ hmem₁ hmem₂ hP_r

/-- **Global injectivity of the functorial Plücker map.** For any commutative ring `R`, `R`-module
`M`, and commutative `R`-algebra `A`, the map
`functorPlucker : G(k, A ⊗[R] M; A) → G(1, A ⊗[R] ⋀[R]^k M; A)` is injective. -/
theorem functorPlucker_injective {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A] :
    Function.Injective (functorPlucker (R := R) (M := M) (A := A) (k := k)) := by
  intro N₁ N₂ h
  apply pluckerPoint_injective
  ext : 1
  have hmap := congrArg Grassmannian.toSubmodule h
  rw [toSubmodule_functorPlucker_eq_map, toSubmodule_functorPlucker_eq_map] at hmap
  exact Submodule.map_injective_of_injective
    (TauCeti.exteriorPower.equivBaseChange A k).injective hmap

end Injectivity

/-! ### Integral Plücker embedding witnesses in `G(2, Fin 4 → ℤ; ℤ)` -/

section Witnesses

/-- The point `W_{01} ∈ G(2, Fin 4 → ℤ; ℤ)` defined as the kernel of the coordinate projection
`(Fin 4 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)` onto indices `{0, 1}`. -/
noncomputable def intPluckerPlane01 : G(2, Fin 4 → ℤ; ℤ) :=
  ofSurjective (LinearMap.funLeft ℤ ℤ (Fin.castAdd 2 : Fin 2 → Fin 4))
    (TauCeti.leftInverse_fintypeLinearCombination
      (x := fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ))
      fun i ↦ by ext j; simp [Pi.single_apply, Fin.ext_iff]).surjective
    (rankAtStalk_fin_fun 2)

/-- Definitional formula for `PaperLib.Module.Grassmannian.intPluckerPlane01`. -/
theorem intPluckerPlane01_def :
    intPluckerPlane01 =
      ofSurjective (LinearMap.funLeft ℤ ℤ (Fin.castAdd 2 : Fin 2 → Fin 4))
        (TauCeti.leftInverse_fintypeLinearCombination
          (x := fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ))
          fun i ↦ by ext j; simp [Pi.single_apply, Fin.ext_iff]).surjective
        (rankAtStalk_fin_fun 2) :=
  (rfl)

/-- The underlying submodule of `intPluckerPlane01` is the kernel of the coordinate projection onto
indices `{0, 1}`. -/
@[simp, grind =]
theorem toSubmodule_intPluckerPlane01 :
    intPluckerPlane01.toSubmodule =
      LinearMap.ker (LinearMap.funLeft ℤ ℤ (Fin.castAdd 2 : Fin 2 → Fin 4)) :=
  toSubmodule_ofSurjective _ _ _

/-- The point `W_{23} ∈ G(2, Fin 4 → ℤ; ℤ)` defined as the kernel of the coordinate projection
`(Fin 4 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)` onto indices `{2, 3}`. -/
noncomputable def intPluckerPlane23 : G(2, Fin 4 → ℤ; ℤ) :=
  ofSurjective (LinearMap.funLeft ℤ ℤ (Fin.natAdd 2 : Fin 2 → Fin 4))
    (TauCeti.leftInverse_fintypeLinearCombination
      (x := fun i : Fin 2 ↦ Pi.single (Fin.natAdd 2 i : Fin 4) (1 : ℤ))
      fun i ↦ by ext j; simp [Pi.single_apply, Fin.ext_iff]).surjective
    (rankAtStalk_fin_fun 2)

/-- Definitional formula for `PaperLib.Module.Grassmannian.intPluckerPlane23`. -/
theorem intPluckerPlane23_def :
    intPluckerPlane23 =
      ofSurjective (LinearMap.funLeft ℤ ℤ (Fin.natAdd 2 : Fin 2 → Fin 4))
        (TauCeti.leftInverse_fintypeLinearCombination
          (x := fun i : Fin 2 ↦ Pi.single (Fin.natAdd 2 i : Fin 4) (1 : ℤ))
          fun i ↦ by ext j; simp [Pi.single_apply, Fin.ext_iff]).surjective
        (rankAtStalk_fin_fun 2) :=
  (rfl)

/-- The underlying submodule of `intPluckerPlane23` is the kernel of the coordinate projection onto
indices `{2, 3}`. -/
@[simp, grind =]
theorem toSubmodule_intPluckerPlane23 :
    intPluckerPlane23.toSubmodule =
      LinearMap.ker (LinearMap.funLeft ℤ ℤ (Fin.natAdd 2 : Fin 2 → Fin 4)) :=
  toSubmodule_ofSurjective _ _ _

/-- The integral coordinate-projection kernels `intPluckerPlane01` and `intPluckerPlane23` are
distinct points in `G(2, Fin 4 → ℤ; ℤ)`. -/
theorem intPluckerPlane01_ne_intPluckerPlane23 : intPluckerPlane01 ≠ intPluckerPlane23 := by
  intro h
  have hsub : intPluckerPlane01.toSubmodule = intPluckerPlane23.toSubmodule :=
    congrArg Grassmannian.toSubmodule h
  let e₀ : Fin 4 → ℤ := Pi.single 0 1
  have he₂₃ : e₀ ∈ intPluckerPlane23.toSubmodule := by
    rw [toSubmodule_intPluckerPlane23, LinearMap.mem_ker]
    ext i
    fin_cases i <;> simp [e₀]
  have he₀₁ : e₀ ∈ intPluckerPlane01.toSubmodule := hsub ▸ he₂₃
  rw [toSubmodule_intPluckerPlane01, LinearMap.mem_ker] at he₀₁
  have hzero := congrFun he₀₁ 0
  simp [e₀] at hzero

/-- The exterior Plücker points of `intPluckerPlane01` and `intPluckerPlane23` are distinct in
`G(1, ⋀[ℤ]^2 (Fin 4 → ℤ); ℤ)`. -/
theorem pluckerPoint_intPluckerPlane01_ne :
    pluckerPoint intPluckerPlane01 ≠ pluckerPoint intPluckerPlane23 :=
  pluckerPoint_injective.ne intPluckerPlane01_ne_intPluckerPlane23

/-- Active positive chart witness: `pluckerPoint intPluckerPlane01` lies in the Plücker chart at
`wedgeSingleton (fun i ↦ Pi.single (Fin.castAdd 2 i) 1)`. -/
theorem pluckerPoint_intPluckerPlane01_mem_chart :
    pluckerPoint intPluckerPlane01 ∈
      chart ℤ (wedgeSingleton (fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ))) := by
  rw [pluckerPoint_mem_chart_wedgeSingleton_iff, intPluckerPlane01_def]
  exact ofSurjective_mem_chart fun i ↦ by
    ext j
    simp [Pi.single_apply, Fin.ext_iff]

/-- Active negative chart witness: `pluckerPoint intPluckerPlane23` does not lie in the Plücker
chart at `wedgeSingleton (fun i ↦ Pi.single (Fin.castAdd 2 i) 1)`. -/
theorem pluckerPoint_intPluckerPlane23_notMem_chart :
    pluckerPoint intPluckerPlane23 ∉
      chart ℤ (wedgeSingleton (fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ))) := by
  rw [pluckerPoint_mem_chart_wedgeSingleton_iff, mem_chart_iff_sup_eq_top]
  intro htop
  have hmem : (Pi.single 2 1 : Fin 4 → ℤ) ∈
      intPluckerPlane23.toSubmodule ⊔
        Submodule.span ℤ (Set.range fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ)) :=
    htop ▸ Submodule.mem_top
  have hle : intPluckerPlane23.toSubmodule ⊔
      Submodule.span ℤ (Set.range fun i : Fin 2 ↦ Pi.single (Fin.castAdd 2 i : Fin 4) (1 : ℤ)) ≤
        LinearMap.ker (LinearMap.proj (2 : Fin 4)) := by
    refine sup_le (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [toSubmodule_intPluckerPlane23, LinearMap.mem_ker] at hv
      simpa using congrFun hv 0
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp
  have h0 : (Pi.single 2 (1 : ℤ) : Fin 4 → ℤ) 2 = 0 := hle hmem
  simp at h0

end Witnesses

end PaperLib.Module.Grassmannian
