module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Wang Short Exact Splitting, Betti Numbers, and Euler Characteristic

This module develops the algebraic Wang short exact decomposition of mapping-torus homology over
an arbitrary ring `k`, direct-sum splitting over any division ring `K`, singular Betti-number
formulas for `TauCeti.MappingTorus φ`, and vanishing of the alternating Betti Euler sum.

## Main declarations

* `TauCeti.MappingTorus.ker_homologyMap_fibreInclusionChainMap_ring`,
  `TauCeti.MappingTorus.range_homologyMap_fibreInclusionChainMap_ring`,
  `TauCeti.MappingTorus.range_wangδ_eq_ker`, `TauCeti.MappingTorus.wangCokernelZeroLinearEquiv`,
  `TauCeti.MappingTorus.wangCokernelInclusion`, `TauCeti.MappingTorus.wangδToKer`,
  `TauCeti.MappingTorus.wangShortComplex`, `TauCeti.MappingTorus.wangShortComplex_shortExact`,
  `TauCeti.MappingTorus.wangSuccLinearEquiv`: degree-zero coinvariants, higher Wang short exact
  sequences over any ring `k`, and direct-sum splitting over any division ring `K`.
* `TauCeti.MappingTorus.finite_homology_zero`, `TauCeti.MappingTorus.bettiNumber_zero`,
  `TauCeti.MappingTorus.finite_homology_succ`, `TauCeti.MappingTorus.bettiNumber_succ`,
  `TauCeti.MappingTorus.bettiNumber_zero_of_monodromy_eq_id`,
  `TauCeti.MappingTorus.bettiNumber_succ_of_monodromy_eq_id`,
  `TauCeti.MappingTorus.homologyMap_monodromyChainMap_of_homotopic_id`,
  `TauCeti.MappingTorus.bettiNumber_zero_of_homotopic_id`,
  `TauCeti.MappingTorus.bettiNumber_succ_of_homotopic_id`,
  `TauCeti.MappingTorus.isZero_homology_of_gt`,
  `TauCeti.MappingTorus.alternating_sum_bettiNumber_eq_zero`,
  `TauCeti.MappingTorus.finsum_alternating_bettiNumber_eq_zero`: Betti formulas and vanishing of
  the homological Euler characteristic.
-/

public section

open AlgebraicTopology CategoryTheory Limits HomologicalComplex

universe w v u

namespace TauCeti.MappingTorus

section WangShortExact

variable {k : Type w} [Ring k] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- Over any ring `k`, `ker(i_{*,n}) = range(id - φ_{*,n})` in `H_n(F; k)`. -/
theorem ker_homologyMap_fibreInclusionChainMap_ring (n : ℕ) :
    LinearMap.ker (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom =
      LinearMap.range (LinearMap.id -
        (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom) := by
  have h := (wang_exact₂ φ (ModuleCat.of k k) n).moduleCat_range_eq_ker
  simp only [homologyMap_wangEndomorphism, ModuleCat.hom_sub, ModuleCat.hom_id] at h; exact h.symm

/-- Over any ring `k`, `range(i_{*,n+1}) = ker(wangδ_n)` in `H_{n+1}(T_φ; k)`. -/
theorem range_homologyMap_fibreInclusionChainMap_ring (n : ℕ) :
    LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom =
      LinearMap.ker (wangδ φ (ModuleCat.of k k) n).hom :=
  (wang_exact₃ φ (ModuleCat.of k k) n).moduleCat_range_eq_ker

/-- Over any ring `k`, `range(wangδ_n) = ker(id - φ_{*,n})` in `H_n(F; k)`. -/
theorem range_wangδ_eq_ker (n : ℕ) :
    LinearMap.range (wangδ φ (ModuleCat.of k k) n).hom =
      LinearMap.ker (LinearMap.id -
        (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom) := by
  have h := (wang_exact₁ φ (ModuleCat.of k k) n).moduleCat_range_eq_ker
  simp only [homologyMap_wangEndomorphism, ModuleCat.hom_sub, ModuleCat.hom_id] at h; exact h

/-- **Degree-zero coinvariant isomorphism.** Over any ring `k`, the fiber inclusion induces a
`k`-linear isomorphism from `H_0(F; k) ⧸ range (id - φ_{*,0})` onto `H_0(MappingTorus φ; k)`. -/
noncomputable def wangCokernelZeroLinearEquiv :
    (((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 0) ⧸
        LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 0).hom)) ≃ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 0) :=
  (Submodule.quotEquivOfEq _ _ (ker_homologyMap_fibreInclusionChainMap_ring φ 0).symm).trans
    ((homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) 0).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))

/-- Definitional characterization of `wangCokernelZeroLinearEquiv`. -/
theorem wangCokernelZeroLinearEquiv_def :
    wangCokernelZeroLinearEquiv (k := k) φ =
      (Submodule.quotEquivOfEq _ _ (ker_homologyMap_fibreInclusionChainMap_ring φ 0).symm).trans
        ((homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) 0).hom.quotKerEquivOfSurjective
          ((ModuleCat.epi_iff_surjective _).1 inferInstance)) := by rfl

/-- Evaluation of `wangCokernelZeroLinearEquiv` on a quotient class recovers the degree-zero fiber
inclusion map on homology. -/
@[simp, grind =] theorem wangCokernelZeroLinearEquiv_mk
    (x : ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 0)) :
    wangCokernelZeroLinearEquiv φ (Submodule.Quotient.mk x) =
      (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) 0).hom x := (rfl)

/-- The inverse of `wangCokernelZeroLinearEquiv` sends the image of `x` under the degree-zero fiber
inclusion back to its coinvariant quotient class. -/
@[simp, grind =] theorem wangCokernelZeroLinearEquiv_symm_fibreInclusion
    (x : ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 0)) :
    (wangCokernelZeroLinearEquiv φ).symm
        ((homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) 0).hom x) =
      Submodule.Quotient.mk x :=
  (wangCokernelZeroLinearEquiv φ).symm_apply_eq.mpr (wangCokernelZeroLinearEquiv_mk φ x).symm

/-- The descended fiber inclusion map from the coinvariant quotient `coker(id - φ_{*,n})` into
`H_n(MappingTorus φ; k)`. -/
noncomputable def wangCokernelInclusion (n : ℕ) :
    (((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n) ⧸
        LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom)) →ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology n) :=
  Submodule.liftQ _ (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom
    (ker_homologyMap_fibreInclusionChainMap_ring φ n).ge

/-- Definitional characterization of `wangCokernelInclusion` via `Submodule.liftQ`. -/
theorem wangCokernelInclusion_def (n : ℕ) :
    wangCokernelInclusion (k := k) φ n =
      Submodule.liftQ _ (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom
        (ker_homologyMap_fibreInclusionChainMap_ring φ n).ge := by rfl

/-- Evaluation of `wangCokernelInclusion` on a quotient class agrees with the degree-`n` fiber
inclusion map on homology. -/
@[simp, grind =] theorem wangCokernelInclusion_mk (n : ℕ)
    (x : ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)) :
    wangCokernelInclusion φ n (Submodule.Quotient.mk x) =
      (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom x := (rfl)

/-- The descended fiber inclusion map `wangCokernelInclusion` is injective in every degree. -/
theorem wangCokernelInclusion_injective (n : ℕ) :
    Function.Injective (wangCokernelInclusion φ (k := k) n) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot' _ _ (ker_homologyMap_fibreInclusionChainMap_ring φ n).symm

/-- The image of `wangCokernelInclusion` equals the image of the fiber inclusion on homology. -/
theorem range_wangCokernelInclusion (n : ℕ) :
    LinearMap.range (wangCokernelInclusion φ (k := k) n) =
      LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom :=
  Submodule.range_liftQ _ _ _

/-- The Wang connecting morphism corestricted to `ker (id - φ_{*,n}) ≤ H_n(F; k)`. -/
noncomputable def wangδToKer (n : ℕ) :
    ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) →ₗ[k]
      LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom) :=
  (wangδ φ (ModuleCat.of k k) n).hom.codRestrict _ fun z ↦ by
    rw [← range_wangδ_eq_ker]; exact ⟨z, rfl⟩

/-- Definitional characterization of `wangδToKer` via `LinearMap.codRestrict`. -/
theorem wangδToKer_def (n : ℕ) :
    wangδToKer (k := k) φ n =
      (wangδ φ (ModuleCat.of k k) n).hom.codRestrict _ fun z ↦ by
        rw [← range_wangδ_eq_ker]; exact ⟨z, rfl⟩ := by rfl

/-- Coercing `wangδToKer φ n z` back into `H_n(F; k)` recovers `wangδ φ (ModuleCat.of k k) n`. -/
@[simp, grind =] theorem coe_wangδToKer_apply (n : ℕ)
    (z : ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1))) :
    (wangδToKer φ n z : _) = (wangδ φ (ModuleCat.of k k) n).hom z := (rfl)

/-- The corestricted connecting morphism `wangδToKer` is surjective onto `ker (id - φ_{*,n})`. -/
theorem wangδToKer_surjective (n : ℕ) :
    Function.Surjective (wangδToKer φ (k := k) n) := by
  rintro ⟨y, hy⟩; rw [← range_wangδ_eq_ker] at hy; obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩

/-- The kernel of `wangδToKer` equals the kernel of `wangδ`. -/
theorem ker_wangδToKer (n : ℕ) :
    LinearMap.ker (wangδToKer φ (k := k) n) = LinearMap.ker (wangδ φ (ModuleCat.of k k) n).hom := by
  ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
    coe_wangδToKer_apply]

/-- Composing `wangCokernelInclusion φ (n + 1)` with `wangδToKer φ n` vanishes. -/
@[simp, grind =] theorem wangCokernelInclusion_comp_wangδToKer (n : ℕ) :
    (wangδToKer φ (k := k) n).comp (wangCokernelInclusion φ (n + 1)) = 0 := by
  apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    wangCokernelInclusion_mk, coe_wangδToKer_apply]
  exact ConcreteCategory.congr_hom
    (homologyMap_fibreInclusionChainMap_comp_wangδ φ (ModuleCat.of k k) n) x

/-- **Higher Wang short exact complex.** For every `n : ℕ` and ring `k`, the short complex
`0 → coker(id - φ_{*,n+1}) → H_{n+1}(T_φ; k) → ker(id - φ_{*,n}) → 0` in `ModuleCat k`. -/
@[expose] noncomputable def wangShortComplex (n : ℕ) : ShortComplex (ModuleCat.{w} k) :=
  ShortComplex.mk (ModuleCat.ofHom (wangCokernelInclusion φ (k := k) (n + 1)))
    (ModuleCat.ofHom (wangδToKer φ (k := k) n))
    (by rw [← ModuleCat.ofHom_comp, wangCokernelInclusion_comp_wangδToKer]; rfl)

/-- Definitional characterization of `wangShortComplex`. -/
theorem wangShortComplex_def (n : ℕ) :
    wangShortComplex (k := k) φ n =
      ShortComplex.mk (ModuleCat.ofHom (wangCokernelInclusion φ (k := k) (n + 1)))
        (ModuleCat.ofHom (wangδToKer φ (k := k) n))
        (by rw [← ModuleCat.ofHom_comp, wangCokernelInclusion_comp_wangδToKer]; rfl) := (rfl)

/-- The left morphism of `wangShortComplex φ n` is `wangCokernelInclusion φ (n + 1)`. -/
@[simp, grind =] theorem wangShortComplex_f (n : ℕ) :
    (wangShortComplex φ (k := k) n).f = ModuleCat.ofHom (wangCokernelInclusion φ (n + 1)) := (rfl)

/-- The right morphism of `wangShortComplex φ n` is `wangδToKer φ n`. -/
@[simp, grind =] theorem wangShortComplex_g (n : ℕ) :
    (wangShortComplex φ (k := k) n).g = ModuleCat.ofHom (wangδToKer φ (k := k) n) := (rfl)

/-- For every `n : ℕ` and ring `k`, `wangShortComplex φ n` is short exact in `ModuleCat k`. -/
theorem wangShortComplex_shortExact (n : ℕ) :
    (wangShortComplex φ (k := k) n).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 (wangCokernelInclusion_injective φ (n + 1))
  epi_g := (ModuleCat.epi_iff_surjective _).2 (wangδToKer_surjective φ n)
  exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (range_wangCokernelInclusion φ (k := k) (n + 1)).trans
      ((range_homologyMap_fibreInclusionChainMap_ring φ (k := k) n).trans
        (ker_wangδToKer φ (k := k) n).symm)

end WangShortExact

section BettiAndEuler

variable {K : Type w} [DivisionRing K] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

private lemma range_wangCokernelInclusion_eq_ker_wangδToKer (n : ℕ) :
    LinearMap.range (wangCokernelInclusion φ (k := K) (n + 1)) =
      LinearMap.ker (wangδToKer φ (k := K) n) :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (wangShortComplex_shortExact φ n).exact

private noncomputable def shortExactLinearEquivOfIsCompl {U V W : Type*} [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (q : Submodule K V)
    (hpq : IsCompl (LinearMap.ker g) q) : V ≃ₗ[K] U × W :=
  ((LinearMap.ker g).prodEquivOfIsCompl q hpq).symm.trans <|
    (((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfg)).symm).prodCongr <|
      ((LinearMap.ker g).quotientEquivOfIsCompl q hpq).symm.trans (g.quotKerEquivOfSurjective hg)

private lemma snd_shortExactLinearEquivOfIsCompl {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (q : Submodule K V)
    (hpq : IsCompl (LinearMap.ker g) q) (v : V) :
    (shortExactLinearEquivOfIsCompl f g hf hg hfg q hpq v).2 = g v := by
  change g.quotKerEquivOfSurjective hg
    ((LinearMap.ker g).mkQ
      (q.subtype (((LinearMap.ker g).prodEquivOfIsCompl q hpq).symm v).2)) = g v
  rw [Submodule.prodEquivOfIsCompl_symm_apply]
  have h1 : (LinearMap.ker g).mkQ (q.subtype (q.projectionOnto _ hpq.symm v)) =
      Submodule.Quotient.mk v := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
    change (q.projectionOnto _ hpq.symm v : V) - v ∈ LinearMap.ker g
    rw [Submodule.coe_projectionOnto_apply, Submodule.projection_eq_self_sub_projection hpq]; simp
  rw [h1]; rfl

private lemma shortExactLinearEquivOfIsCompl_symm_inl {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (q : Submodule K V)
    (hpq : IsCompl (LinearMap.ker g) q) (u : U) :
    (shortExactLinearEquivOfIsCompl f g hf hg hfg q hpq).symm (u, 0) = f u := by
  simp [shortExactLinearEquivOfIsCompl]

/-- Over a division ring `K`, `H_{n+1}(MappingTorus φ; K)` splits `K`-linearly as
`(H_{n+1}(F; K) ⧸ range (id - φ_{*,n+1})) × ker (id - φ_{*,n})`. -/
noncomputable def wangSuccLinearEquiv (n : ℕ) :
    ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) ≃ₗ[K]
      (((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
        (ModuleCat.of K K)).obj (TopCat.of F)).homology (n + 1)) ⧸
          LinearMap.range (LinearMap.id -
            (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) (n + 1)).hom)) ×
        LinearMap.ker
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) n).hom) :=
  shortExactLinearEquivOfIsCompl
    (wangCokernelInclusion φ (k := K) (n + 1)) (wangδToKer φ (k := K) n)
    (wangCokernelInclusion_injective φ (n + 1)) (wangδToKer_surjective φ n)
    (range_wangCokernelInclusion_eq_ker_wangδToKer φ n)
    (Submodule.exists_isCompl _).choose (Submodule.exists_isCompl _).choose_spec

/-- The second component of `wangSuccLinearEquiv φ n` equals the corestricted connecting map
`wangδToKer φ n`. -/
@[simp, grind =] theorem snd_wangSuccLinearEquiv (n : ℕ)
    (z : ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))).homology (n + 1))) :
    (wangSuccLinearEquiv φ n z).2 = wangδToKer φ n z :=
  snd_shortExactLinearEquivOfIsCompl _ _ _ _ _ _ _ z

/-- The inverse of `wangSuccLinearEquiv φ n` maps the first summand `(q, 0)` via
`wangCokernelInclusion φ (n + 1)`. -/
@[simp, grind =] theorem wangSuccLinearEquiv_symm_inl (n : ℕ)
    (q : ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of F)).homology (n + 1)) ⧸
        LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) (n + 1)).hom)) :
    (wangSuccLinearEquiv (K := K) φ n).symm (q, 0) =
      wangCokernelInclusion (k := K) φ (n + 1) q :=
  shortExactLinearEquivOfIsCompl_symm_inl _ _ _ _ _ _ _ q

/-- `wangSuccLinearEquiv φ n` sends the image of `wangCokernelInclusion φ (n + 1)` to `(q, 0)`. -/
@[simp, grind =] theorem wangSuccLinearEquiv_wangCokernelInclusion (n : ℕ)
    (q : ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of F)).homology (n + 1)) ⧸
        LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) (n + 1)).hom)) :
    wangSuccLinearEquiv (K := K) φ n (wangCokernelInclusion (k := K) φ (n + 1) q) = (q, 0) :=
  (wangSuccLinearEquiv (K := K) φ n).eq_symm_apply.mp (wangSuccLinearEquiv_symm_inl φ n q).symm

private lemma finrank_quot_range_eq_finrank_ker {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (f : V →ₗ[K] V) :
    Module.finrank K (V ⧸ LinearMap.range f) = Module.finrank K (LinearMap.ker f) := by
  have hq := (LinearMap.range f).finrank_quotient_add_finrank
  have hr := f.finrank_range_add_finrank_ker; omega

private lemma finite_chainHomology (q : ℕ)
    [h : Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) q).obj
      (ModuleCat.of K K)).obj (TopCat.of F))] :
    Module.Finite K ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of F)).homology q) := h

/-- If `H_0(F; K)` is finite-dimensional over a division ring `K`, then `H_0(MappingTorus φ; K)`
is finite-dimensional over `K`. -/
instance finite_homology_zero
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of F))] :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))) :=
  have := finite_chainHomology (K := K) (F := F) 0
  Module.Finite.equiv (wangCokernelZeroLinearEquiv φ (k := K))

/-- **Degree-zero Betti number of a mapping torus.** If `H_0(F; K)` is finite-dimensional over a
division ring `K`, then `b_0(T_φ; K) = dim_K ker(id - φ_{*,0})`. -/
theorem bettiNumber_zero
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of F))] :
    TauCeti.bettiNumber K (MappingTorus φ) 0 =
      Module.finrank K (LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) 0).hom)) := by
  have := finite_chainHomology (K := K) (F := F) 0
  rw [TauCeti.bettiNumber_def]
  exact (wangCokernelZeroLinearEquiv φ (k := K)).symm.finrank_eq.trans
    (finrank_quot_range_eq_finrank_ker _)

/-- If `H_{n+1}(F; K)` and `H_n(F; K)` are finite-dimensional over a division ring `K`, then
`H_{n+1}(MappingTorus φ; K)` is finite-dimensional over `K`. -/
instance finite_homology_succ (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (n + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).obj (TopCat.of F))] :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (n + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))) :=
  have := finite_chainHomology (K := K) (F := F) (n + 1)
  have := finite_chainHomology (K := K) (F := F) n
  Module.Finite.equiv (wangSuccLinearEquiv φ (K := K) n).symm

/-- **Higher Betti-number formula for a mapping torus.** If `H_{n+1}(F; K)` and `H_n(F; K)` are
finite-dimensional over a division ring `K`, then
`b_{n+1}(T_φ; K) = dim_K ker(id - φ_{*,n+1}) + dim_K ker(id - φ_{*,n})`. -/
theorem bettiNumber_succ (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (n + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).obj (TopCat.of F))] :
    TauCeti.bettiNumber K (MappingTorus φ) (n + 1) =
      Module.finrank K (LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) (n + 1)).hom)) +
      Module.finrank K (LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) n).hom)) := by
  have := finite_chainHomology (K := K) (F := F) (n + 1)
  have := finite_chainHomology (K := K) (F := F) n
  rw [TauCeti.bettiNumber_def]
  have heq := (wangSuccLinearEquiv φ (K := K) n).finrank_eq
  rwa [Module.finrank_prod, finrank_quot_range_eq_finrank_ker] at heq

/-- When `φ` acts as the identity on `H_0(F; K)` and `H_0(F; K)` is finite-dimensional,
`b_0(T_φ; K) = b_0(F; K)`. -/
theorem bettiNumber_zero_of_monodromy_eq_id
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    (h0 : homologyMap (monodromyChainMap φ (ModuleCat.of K K)) 0 = 𝟙 _) :
    TauCeti.bettiNumber K (MappingTorus φ) 0 = TauCeti.bettiNumber K F 0 := by
  rw [bettiNumber_zero φ, h0, ModuleCat.hom_id, sub_self, LinearMap.ker_zero, finrank_top,
    TauCeti.bettiNumber_def]; rfl

/-- When `φ` acts as the identity on `H_{n+1}(F; K)` and `H_n(F; K)` (both finite-dimensional),
`b_{n+1}(T_φ; K) = b_{n+1}(F; K) + b_n(F; K)`. -/
theorem bettiNumber_succ_of_monodromy_eq_id (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (n + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    (h1 : homologyMap (monodromyChainMap φ (ModuleCat.of K K)) (n + 1) = 𝟙 _)
    (h0 : homologyMap (monodromyChainMap φ (ModuleCat.of K K)) n = 𝟙 _) :
    TauCeti.bettiNumber K (MappingTorus φ) (n + 1) =
      TauCeti.bettiNumber K F (n + 1) + TauCeti.bettiNumber K F n := by
  rw [bettiNumber_succ φ n, h1, h0, ModuleCat.hom_id, ModuleCat.hom_id, sub_self, sub_self,
    LinearMap.ker_zero, LinearMap.ker_zero, finrank_top, finrank_top,
    TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]; rfl

/-- If `φ` is homotopic to `id_F`, it acts as the identity on homology in every degree. -/
theorem homologyMap_monodromyChainMap_of_homotopic_id {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A)
    (hφ : ContinuousMap.Homotopic (⟨φ, φ.continuous⟩ : C(F, F)) (ContinuousMap.id F)) (n : ℕ) :
    homologyMap (monodromyChainMap φ R) n = 𝟙 _ := by
  obtain ⟨H⟩ := hφ
  have hcat : TopCat.Homotopy (TopCat.ofHom (⟨φ, φ.continuous⟩ : C(F, F))) (𝟙 (TopCat.of F)) := H
  rw [monodromyChainMap_def, hcat.congr_homologyMap_singularChainComplexFunctor R n,
    CategoryTheory.Functor.map_id, homologyMap_id]

/-- When `φ` is homotopic to `id_F` and `H_0(F; K)` is finite-dimensional,
`b_0(T_φ; K) = b_0(F; K)`. -/
theorem bettiNumber_zero_of_homotopic_id
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    (hφ : ContinuousMap.Homotopic (⟨φ, φ.continuous⟩ : C(F, F)) (ContinuousMap.id F)) :
    TauCeti.bettiNumber K (MappingTorus φ) 0 = TauCeti.bettiNumber K F 0 :=
  bettiNumber_zero_of_monodromy_eq_id φ
    (homologyMap_monodromyChainMap_of_homotopic_id φ (ModuleCat.of K K) hφ 0)

/-- When `φ` is homotopic to `id_F` and `H_{n+1}(F; K)` and `H_n(F; K)` are finite-dimensional,
`b_{n+1}(T_φ; K) = b_{n+1}(F; K) + b_n(F; K)`. -/
theorem bettiNumber_succ_of_homotopic_id (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) (n + 1)).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).obj (TopCat.of F))]
    (hφ : ContinuousMap.Homotopic (⟨φ, φ.continuous⟩ : C(F, F)) (ContinuousMap.id F)) :
    TauCeti.bettiNumber K (MappingTorus φ) (n + 1) =
      TauCeti.bettiNumber K F (n + 1) + TauCeti.bettiNumber K F n :=
  bettiNumber_succ_of_monodromy_eq_id φ n
    (homologyMap_monodromyChainMap_of_homotopic_id φ (ModuleCat.of K K) hφ (n + 1))
    (homologyMap_monodromyChainMap_of_homotopic_id φ (ModuleCat.of K K) hφ n)

private lemma subsingleton_chainHomology_of_isZero (q : ℕ)
    (hq : IsZero (((singularHomologyFunctor (ModuleCat.{w} K) q).obj
      (ModuleCat.of K K)).obj (TopCat.of F))) :
    Subsingleton ((((singularChainComplexFunctor (ModuleCat.{w} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of F)).homology q) :=
  ModuleCat.isZero_iff_subsingleton.mp hq

/-- If `H_k(F; K)` vanishes for all `k > N`, then `H_k(MappingTorus φ; K)` vanishes for all
`k > N + 1`. -/
theorem isZero_homology_of_gt {N : ℕ}
    (hzero : ∀ k > N, IsZero (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of F))) {k : ℕ} (hk : k > N + 1) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := subsingleton_chainHomology_of_isZero (K := K) (F := F) m (hzero m (by omega))
  have := subsingleton_chainHomology_of_isZero (K := K) (F := F) (m + 1) (hzero (m + 1) (by omega))
  rw [ModuleCat.isZero_iff_subsingleton]
  exact (wangSuccLinearEquiv φ (K := K) m).toEquiv.subsingleton

/-- **Finiteness, boundedness, and vanishing of the homological Euler characteristic of a mapping
torus.** If `H_k(F; K)` is finite-dimensional over `K` in every degree and vanishes above degree
`N`, then `H_k(T_φ; K)` is finite-dimensional in every degree, vanishes above degree `N + 1`, and
its alternating Betti sum `∑ k ∈ Finset.range (N + 2), (-1)^k * b_k(T_φ; K)` vanishes. -/
theorem alternating_sum_bettiNumber_eq_zero {N : ℕ}
    (hfin : ∀ k, Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of F)))
    (hzero : ∀ k > N, IsZero (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of F))) :
    (∀ k, Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ)))) ∧
    (∀ k > N + 1, IsZero (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ)))) ∧
    ∑ k ∈ Finset.range (N + 2),
      (-1 : ℤ) ^ k * (TauCeti.bettiNumber K (MappingTorus φ) k : ℤ) = 0 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ isZero_homology_of_gt φ hzero hk, ?_⟩
  · rcases k with _ | n
    · have := hfin 0; exact finite_homology_zero φ
    · have := hfin (n + 1); have := hfin n; exact finite_homology_succ φ n
  · let d : ℕ → ℤ := fun k ↦ (Module.finrank K (LinearMap.ker
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of K K)) k).hom)) : ℤ)
    have hb0 : (TauCeti.bettiNumber K (MappingTorus φ) 0 : ℤ) = d 0 := by
      have := hfin 0; exact congrArg Nat.cast (bettiNumber_zero φ)
    have hbs (n : ℕ) : (TauCeti.bettiNumber K (MappingTorus φ) (n + 1) : ℤ) = d (n + 1) + d n := by
      have := hfin (n + 1); have := hfin n
      exact (congrArg Nat.cast (bettiNumber_succ φ n)).trans (Nat.cast_add _ _)
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * (TauCeti.bettiNumber K (MappingTorus φ) k : ℤ) = (-1 : ℤ) ^ m * d m := by
      intro m; induction m with
      | zero => simp [hb0]
      | succ m ihm => rw [Finset.sum_range_succ, ihm, hbs m]; ring
    have hdN : d (N + 1) = 0 := by
      have := subsingleton_chainHomology_of_isZero (K := K) (F := F) (N + 1)
        (hzero (N + 1) (by omega))
      dsimp [d]; rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    rw [htel (N + 1), hdN, mul_zero]

/-- All-degree `finsum` vanishing of the homological Euler characteristic of a mapping torus. -/
theorem finsum_alternating_bettiNumber_eq_zero {N : ℕ}
    (hfin : ∀ k, Module.Finite K (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of F)))
    (hzero : ∀ k > N, IsZero (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of F))) :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (TauCeti.bettiNumber K (MappingTorus φ) k : ℤ) = 0 := by
  have h := alternating_sum_bettiNumber_eq_zero φ hfin hzero
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 2))]
  · exact h.2.2
  · intro k hk
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hge
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{w} K) k).obj
        (ModuleCat.of K K)).obj (TopCat.of (MappingTorus φ))) :=
      ModuleCat.isZero_iff_subsingleton.mp (h.2.1 k (by omega))
    have hb : TauCeti.bettiNumber K (MappingTorus φ) k = 0 := by
      rw [TauCeti.bettiNumber_def]; exact Module.finrank_zero_of_subsingleton
    exact hk (by rw [hb, Nat.cast_zero, mul_zero])

end BettiAndEuler

end TauCeti.MappingTorus

end
