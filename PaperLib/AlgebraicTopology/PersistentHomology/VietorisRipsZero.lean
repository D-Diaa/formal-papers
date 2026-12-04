/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vietoris–Rips Filtrations and Degree-$0$ Persistent Homology over $\mathbb{Z}_2$

This module constructs the Vietoris–Rips simplicial filtration
$\mathrm{VR}(X) = \{\mathrm{VR}_r(X)\}_{r \in \mathbb{R}}$ of a finite point cloud $X$ in a
pseudometric space (in particular $X \subseteq \mathbb{R}^n$ modeled as
`EuclideanSpace ℝ (Fin n)`), its degree-$k$ persistent homology module
$\mathrm{PH}_k(\mathrm{VR}(X)) : \mathbb{R} \to \mathrm{ModuleCat}\,(\mathbb{Z}_2)$, and the
functorial persistence morphism
$f : \mathrm{PH}_k(\mathrm{VR}(X)) \to \mathrm{PH}_k(\mathrm{VR}(Y))$ induced by an inclusion
$X \subseteq Y$ of finite point clouds.

For $k = 0$ at scale $r = 0$ on a metric space, $\mathrm{VR}_0(X)$ has no $1$-simplices and its
$0$-simplices are in canonical bijection with $X$, yielding an explicit linear isomorphism
$H_0(\mathrm{VR}_0(X); \mathbb{Z}_2) \simeq_{\mathbb{Z}_2} (X \to \mathbb{Z}_2)$ of dimension
$\#X$, and proving that the inclusion-induced map
$f_0 : H_0(\mathrm{VR}_0(X); \mathbb{Z}_2) \to H_0(\mathrm{VR}_0(Y); \mathbb{Z}_2)$ is injective
and every barcode interval in degree $0$ is born at $r = 0$. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PreAbstractSimplicialComplex.vietorisRips`: closed-threshold Vietoris–Rips abstract simplicial
  precomplex $\mathrm{VR}_r(X)$ on a finite subset `X : Finset E` of a pseudometric space `E`,
  consisting of nonempty subsets $\sigma \subseteq X$ with pairwise distance $\le r$.
* `PreAbstractSimplicialComplex.vietorisRipsFunctor`: the filtration functor
  `Preorder.Diagram ℝ (PreAbstractSimplicialComplex E)` sending $r \mapsto \mathrm{VR}_r(X)$.
* `PreAbstractSimplicialComplex.vietorisRipsFunctorInclusion`: the natural transformation
  $\mathrm{VR}(X) \longrightarrow \mathrm{VR}(Y)$ induced by $X \subseteq Y$.
* `PreAbstractSimplicialComplex.vietorisRipsPersistentHomology`: the degree-$k$ persistent homology
  diagram $\mathrm{PH}_k(\mathrm{VR}(X)) : \mathbb{R} \to \mathrm{ModuleCat}\,(\mathbb{Z}_2)$.
* `PreAbstractSimplicialComplex.vietorisRipsInclusionHom`: the natural transformation
  $\mathrm{PH}_k(\mathrm{VR}(X)) \longrightarrow \mathrm{PH}_k(\mathrm{VR}(Y))$ induced by
  $X \subseteq Y$.
* `PreAbstractSimplicialComplex.simplexZeroVietorisRipsZeroEquiv`,
  `PreAbstractSimplicialComplex.vietorisRipsZeroHomologyEquiv`: canonical bijection between
  $0$-simplices of $\mathrm{VR}_0(X)$ and $X$, and canonical linear equivalence
  $H_0(\mathrm{VR}_0(X); \mathbb{Z}_2) \simeq_{\mathbb{Z}_2} (X \to \mathbb{Z}_2)$ for any
  finite subset $X$ of a metric space.

## Main results

* `PreAbstractSimplicialComplex.finite_faces_vietorisRips`,
  `PreAbstractSimplicialComplex.vietorisRips_eq_bot_of_neg`: finiteness of faces and vanishing of
  $\mathrm{VR}_r(X)$ at negative scales $r < 0$.
* `PreAbstractSimplicialComplex.isEmpty_simplex_one_vietorisRips_zero`,
  `PreAbstractSimplicialComplex.finrank_vietorisRipsPersistentHomology_zero`: absence of
  $1$-simplices at scale $0$ and $\mathbb{Z}_2$-dimension formula
  $\mathrm{finrank}\,H_0(\mathrm{VR}_0(X)) = \#X$.
* `PreAbstractSimplicialComplex.injective_vietorisRipsInclusionHom_zero`: injectivity of the
  degree-$0$ inclusion-induced map at scale $r = 0$.
* `PreAbstractSimplicialComplex.subsingleton_vietorisRipsPersistentHomology_of_neg`,
  `PreAbstractSimplicialComplex.surjective_vietorisRipsPersistentHomology_zero_map`,
  `PreAbstractSimplicialComplex.birth_eq_zero_of_mem_intervalDecomp_vietorisRips_zero`,
  `PreAbstractSimplicialComplex.card_barcode_vietorisRips_zero`: triviality at negative scales,
  surjectivity of transition maps from $0$ to $t \ge 0$, zero-birth property for every barcode
  interval in degree $0$, and barcode cardinality $\#X$.

## References

* Frédéric Chazal, Vin de Silva, and Steve Y. Oudot, *Persistence stability for geometric
  complexes*, Geometriae Dedicata **173** (2014), 193–214,
  `doi:10.1007/s10711-013-9937-z`.
* Herbert Edelsbrunner and John Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, 2010.
-/

public section

open CategoryTheory PaperLib.CategoryTheory

namespace PreAbstractSimplicialComplex

section VietorisRips

variable {E : Type*} [PseudoMetricSpace E]

/-- Closed-threshold Vietoris–Rips abstract simplicial precomplex $\mathrm{VR}_r(X)$ on a finite
point cloud `X : Finset E` at scale parameter `r : ℝ`: a nonempty finite subset `σ : Finset E` is a
face of $\mathrm{VR}_r(X)$ if and only if `σ ⊆ X` and `dist x y ≤ r` for all `x, y ∈ σ`. -/
@[expose]
def vietorisRips (X : Finset E) (r : ℝ) : PreAbstractSimplicialComplex E where
  faces := {σ : Finset E | σ.Nonempty ∧ σ ⊆ X ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces := fun {_} ⟨_, hσX, hdist⟩ ↦
    ⟨‹_›, fun _ hτσ hτne ↦
      ⟨hτne, hτσ.trans hσX, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy)⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRips`. -/
lemma vietorisRips_def (X : Finset E) (r : ℝ) :
    vietorisRips X r =
      { faces := {σ : Finset E | σ.Nonempty ∧ σ ⊆ X ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
        isRelLowerSet_faces := (vietorisRips X r).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.vietorisRips`. -/
@[simp, grind =]
lemma mem_vietorisRips_iff {X : Finset E} {r : ℝ} {σ : Finset E} :
    σ ∈ vietorisRips X r ↔ σ.Nonempty ∧ σ ⊆ X ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := Iff.rfl

/-- Monotonicity of `vietorisRips X r` in the scale parameter `r`. -/
lemma vietorisRips_mono_scale (X : Finset E) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    vietorisRips X r₁ ≤ vietorisRips X r₂ :=
  fun _ ⟨hne, hX, hd⟩ ↦ ⟨hne, hX, fun x hx y hy ↦ (hd x hx y hy).trans h⟩

/-- Monotonicity of `vietorisRips X r` in the point cloud `X`. -/
lemma vietorisRips_mono_subset {X Y : Finset E} (hXY : X ⊆ Y) (r : ℝ) :
    vietorisRips X r ≤ vietorisRips Y r :=
  fun _ ⟨hne, hX, hd⟩ ↦ ⟨hne, hX.trans hXY, hd⟩

/-- Every face of `vietorisRips X r` is a subset of `X`, so `vietorisRips X r` has finitely many
faces. -/
theorem finite_faces_vietorisRips (X : Finset E) (r : ℝ) :
    (vietorisRips X r).faces.Finite :=
  (X.powerset.finite_toSet).subset fun _ hσ ↦ Finset.mem_powerset.mpr hσ.2.1

/-- At any negative scale `r < 0`, `vietorisRips X r = ⊥`. -/
theorem vietorisRips_eq_bot_of_neg (X : Finset E) {r : ℝ} (hr : r < 0) :
    vietorisRips X r = ⊥ :=
  le_bot_iff.mp fun _ ⟨⟨x, hx⟩, _, hd⟩ ↦ not_lt_of_ge (dist_self x ▸ hd x hx x hx) hr

/-- For any `0 ≤ r`, a singleton `{x}` lies in `vietorisRips X r` iff `x ∈ X`. -/
@[grind =]
lemma singleton_mem_vietorisRips_iff {X : Finset E} {r : ℝ} (hr : 0 ≤ r) {x : E} :
    ({x} : Finset E) ∈ vietorisRips X r ↔ x ∈ X := by
  rw [mem_vietorisRips_iff]
  refine ⟨fun ⟨_, hsub, _⟩ ↦ hsub (Finset.mem_singleton_self x),
    fun hx ↦ ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx, fun u hu v hv ↦ ?_⟩⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]
  exact hr

/-- The Vietoris–Rips simplicial filtration functor `r ↦ VR_r(X)` on `ℝ`. -/
@[expose]
def vietorisRipsFunctor (X : Finset E) :
    Preorder.Diagram ℝ (PreAbstractSimplicialComplex E) where
  obj r := vietorisRips X r
  map h := homOfLE (vietorisRips_mono_scale X h.le)

/-- Object evaluation of `vietorisRipsFunctor`. -/
@[simp, grind =]
lemma vietorisRipsFunctor_obj (X : Finset E) (r : ℝ) :
    (vietorisRipsFunctor X).obj r = vietorisRips X r := rfl

/-- Morphism action of `vietorisRipsFunctor`. -/
@[simp]
lemma vietorisRipsFunctor_map (X : Finset E) {r₁ r₂ : ℝ} (h : r₁ ⟶ r₂) :
    (vietorisRipsFunctor X).map h = homOfLE (vietorisRips_mono_scale X h.le) := rfl

/-- Natural transformation of simplicial filtrations `VR(X) ⟶ VR(Y)` induced by `X ⊆ Y`. -/
@[expose]
def vietorisRipsFunctorInclusion {X Y : Finset E} (hXY : X ⊆ Y) :
    vietorisRipsFunctor X ⟶ vietorisRipsFunctor Y where
  app r := homOfLE (vietorisRips_mono_subset hXY r)

/-- Degree-`k` persistent homology module $\mathrm{PH}_k(\mathrm{VR}(X))$ over $\mathbb{Z}_2$
associated to a finite point cloud `X : Finset E`. -/
@[expose]
noncomputable def vietorisRipsPersistentHomology (X : Finset E) (k : ℕ) :
    ℝ ⥤ ModuleCat (ZMod 2) :=
  vietorisRipsFunctor X ⋙ zmodTwoHomologyFunctor E k

/-- Object evaluation of `vietorisRipsPersistentHomology`. -/
@[simp, grind =]
lemma vietorisRipsPersistentHomology_obj (X : Finset E) (k : ℕ) (r : ℝ) :
    (vietorisRipsPersistentHomology X k).obj r =
      (zmodTwoHomologyFunctor E k).obj (vietorisRips X r) := rfl

/-- Morphism action of `vietorisRipsPersistentHomology`. -/
@[simp]
lemma vietorisRipsPersistentHomology_map (X : Finset E) (k : ℕ) {r₁ r₂ : ℝ} (h : r₁ ⟶ r₂) :
    (vietorisRipsPersistentHomology X k).map h =
      (zmodTwoHomologyFunctor E k).map (homOfLE (vietorisRips_mono_scale X h.le)) := rfl

/-- Morphism of persistence modules $f : \mathrm{PH}_k(\mathrm{VR}(X)) \longrightarrow
\mathrm{PH}_k(\mathrm{VR}(Y))$ induced by a subset inclusion $X \subseteq Y$. -/
@[expose]
noncomputable def vietorisRipsInclusionHom {X Y : Finset E} (hXY : X ⊆ Y) (k : ℕ) :
    vietorisRipsPersistentHomology X k ⟶ vietorisRipsPersistentHomology Y k :=
  Functor.whiskerRight (vietorisRipsFunctorInclusion hXY) (zmodTwoHomologyFunctor E k)

/-- Component at scale `r` of `vietorisRipsInclusionHom`. -/
@[simp]
lemma vietorisRipsInclusionHom_app {X Y : Finset E} (hXY : X ⊆ Y) (k : ℕ) (r : ℝ) :
    (vietorisRipsInclusionHom hXY k).app r =
      (zmodTwoHomologyFunctor E k).map (homOfLE (vietorisRips_mono_subset hXY r)) := rfl

end VietorisRips

/-! ### Degree-$0$ homology at scale $r = 0$ on a metric space -/

section ZeroScaleMetric

private lemma sc_zero_g_eq_zero {E : Type*} (K : PreAbstractSimplicialComplex E) :
    (K.zmodTwoChainComplex.sc 0).g = 0 := by
  change K.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0
  exact K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])

private lemma sc_zero_subsingleton_X₁ {E : Type*} (K : PreAbstractSimplicialComplex E)
    [IsEmpty (K.Simplex 1)] :
    Subsingleton (K.zmodTwoChainComplex.sc 0).X₁ := by
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  change Subsingleton (K.zmodTwoChainComplex.X ((ComplexShape.down ℕ).prev 0))
  rw [hprev]
  change Subsingleton (K.ZModTwoChain 1)
  infer_instance

private lemma sc_zero_f_eq_zero {E : Type*} (K : PreAbstractSimplicialComplex E)
    [IsEmpty (K.Simplex 1)] :
    (K.zmodTwoChainComplex.sc 0).f = 0 := by
  have := sc_zero_subsingleton_X₁ K
  apply ModuleCat.hom_ext
  ext x
  rw [Subsingleton.elim x 0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

private lemma sc_homologyπ_naturality_apply {S₁ S₂ : ShortComplex (ModuleCat (ZMod 2))}
    (hS : S₁ ⟶ S₂) (x : S₁.cycles) :
    (ShortComplex.homologyMap hS).hom (S₁.homologyπ.hom x) =
      S₂.homologyπ.hom ((ShortComplex.cyclesMap hS).hom x) :=
  congrArg (fun f ↦ f.hom x) (ShortComplex.homologyπ_naturality hS)

private lemma sc_cyclesMap_i_apply {S₁ S₂ : ShortComplex (ModuleCat (ZMod 2))}
    (hS : S₁ ⟶ S₂) (x : S₁.cycles) :
    S₂.iCycles.hom ((ShortComplex.cyclesMap hS).hom x) = hS.τ₂.hom (S₁.iCycles.hom x) :=
  congrArg (fun f ↦ f.hom x) (ShortComplex.cyclesMap_i hS)

variable {E : Type*} [MetricSpace E]

/-- On a metric space, at scale `r = 0`, `vietorisRips X 0` contains no `1`-simplices (every face
has pairwise distance `0`, hence cardinality `1`). -/
theorem isEmpty_simplex_one_vietorisRips_zero (X : Finset E) :
    IsEmpty ((vietorisRips X 0).Simplex 1) := by
  refine ⟨fun ⟨σ, hσ, hcard⟩ ↦ ?_⟩
  rw [mem_vietorisRips_iff] at hσ
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
  have hd : dist x y ≤ 0 := hσ.2.2 x hx y hy
  have hd0 : dist x y = 0 := le_antisymm hd dist_nonneg
  exact hxy (dist_eq_zero.mp hd0)

/-- On a metric space, the `0`-simplices of `vietorisRips X 0` are in canonical bijection with
`X`. -/
@[expose]
noncomputable def simplexZeroVietorisRipsZeroEquiv (X : Finset E) :
    (vietorisRips X 0).Simplex 0 ≃ X where
  toFun σ :=
    ⟨(Finset.card_eq_one.mp σ.2.2).choose, by
      set x := (Finset.card_eq_one.mp σ.2.2).choose
      have heq : σ.1 = {x} := (Finset.card_eq_one.mp σ.2.2).choose_spec
      have hmem : x ∈ σ.1 := by rw [heq]; exact Finset.mem_singleton_self x
      exact σ.2.1.2.1 hmem⟩
  invFun x := ⟨{x.1}, (singleton_mem_vietorisRips_iff le_rfl).mpr x.2, Finset.card_singleton x.1⟩
  left_inv σ := by
    apply Subtype.ext
    exact (Finset.card_eq_one.mp σ.2.2).choose_spec.symm
  right_inv x := by
    apply Subtype.ext
    have h := (Finset.card_eq_one.mp (Finset.card_singleton x.1)).choose_spec
    exact Finset.singleton_injective h.symm

/-- Canonical linear equivalence $H_0(\mathrm{VR}_0(X); \mathbb{Z}_2) \simeq_{\mathbb{Z}_2}
(X \to \mathbb{Z}_2)$ for any finite subset $X$ of a metric space. -/
@[expose]
noncomputable def vietorisRipsZeroHomologyEquiv (X : Finset E) :
    ((vietorisRipsPersistentHomology X 0).obj 0) ≃ₗ[ZMod 2] (X → ZMod 2) := by
  let K := vietorisRips X 0
  let S := K.zmodTwoChainComplex.sc 0
  have := isEmpty_simplex_one_vietorisRips_zero X
  have : Subsingleton S.X₁ := by
    have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
    change Subsingleton (K.zmodTwoChainComplex.X ((ComplexShape.down ℕ).prev 0))
    rw [hprev]
    change Subsingleton (K.ZModTwoChain 1)
    infer_instance
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  have hker : LinearMap.ker S.g.hom = ⊤ := by
    have hg0 : S.g = 0 := by
      change K.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0
      exact K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    ext x
    simp [hg0]
  have : Finite (K.Simplex 0) :=
    finite_simplex_of_finite (finite_faces_vietorisRips X 0) 0
  let eH : ((vietorisRipsPersistentHomology X 0).obj 0) ≃ₗ[ZMod 2] S.moduleCatLeftHomologyData.H :=
    S.moduleCatHomologyIso.toLinearEquiv
  let eQ : S.moduleCatLeftHomologyData.H ≃ₗ[ZMod 2] LinearMap.ker S.g.hom :=
    Submodule.quotEquivOfEqBot _ hrange
  let eK : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] K.ZModTwoChain 0 :=
    LinearEquiv.ofTop _ hker
  let eC : K.ZModTwoChain 0 ≃ₗ[ZMod 2] (K.Simplex 0 → ZMod 2) :=
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex 0)
  let eX : (K.Simplex 0 → ZMod 2) ≃ₗ[ZMod 2] (X → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (simplexZeroVietorisRipsZeroEquiv X).symm
  exact (((eH.trans eQ).trans eK).trans eC).trans eX

/-- The $\mathbb{Z}_2$-dimension of $H_0(\mathrm{VR}_0(X); \mathbb{Z}_2)$ equals $\#X$ for any
finite subset $X$ of a metric space. -/
theorem finrank_vietorisRipsPersistentHomology_zero (X : Finset E) :
    Module.finrank (ZMod 2) ((vietorisRipsPersistentHomology X 0).obj 0) = X.card := by
  rw [(vietorisRipsZeroHomologyEquiv X).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- The inclusion-induced linear map
$f_0 : H_0(\mathrm{VR}_0(X); \mathbb{Z}_2) \to H_0(\mathrm{VR}_0(Y); \mathbb{Z}_2)$
is injective for every subset inclusion $X \subseteq Y$ of finite point clouds in a metric space. -/
theorem injective_vietorisRipsInclusionHom_zero {X Y : Finset E} (hXY : X ⊆ Y) :
    Function.Injective ((vietorisRipsInclusionHom hXY 0).app 0).hom := by
  set K := vietorisRips X 0
  set L := vietorisRips Y 0
  have hKL : K ≤ L := vietorisRips_mono_subset hXY 0
  have := isEmpty_simplex_one_vietorisRips_zero Y
  have hchain_inj : Function.Injective (zmodTwoChainMap hKL 0) := by
    rw [zmodTwoChainMap_def]
    exact Finsupp.mapDomain_injective (Simplex.mapOfLE_injective hKL)
  let φ := zmodTwoChainComplexMap hKL
  let SK := K.zmodTwoChainComplex.sc 0
  let SL := L.zmodTwoChainComplex.sc 0
  let hS : SK ⟶ SL := (HomologicalComplex.shortComplexFunctor (ModuleCat (ZMod 2))
    (ComplexShape.down ℕ) 0).map φ
  have : IsIso SL.homologyπ := ShortComplex.isIso_homologyπ SL (sc_zero_f_eq_zero L)
  have hLπ_inj : Function.Injective SL.homologyπ.hom :=
    (ModuleCat.mono_iff_injective SL.homologyπ).mp inferInstance
  intro a b hab
  change (ShortComplex.homologyMap hS).hom a = (ShortComplex.homologyMap hS).hom b at hab
  have hsurj : Function.Surjective SK.homologyπ.hom :=
    (ModuleCat.epi_iff_surjective SK.homologyπ).mp inferInstance
  obtain ⟨xa, rfl⟩ := hsurj a
  obtain ⟨xb, rfl⟩ := hsurj b
  rw [sc_homologyπ_naturality_apply, sc_homologyπ_naturality_apply] at hab
  have hcyc_eq : (ShortComplex.cyclesMap hS).hom xa = (ShortComplex.cyclesMap hS).hom xb :=
    hLπ_inj hab
  have hi_eq : SL.iCycles.hom ((ShortComplex.cyclesMap hS).hom xa) =
      SL.iCycles.hom ((ShortComplex.cyclesMap hS).hom xb) := congrArg SL.iCycles.hom hcyc_eq
  rw [sc_cyclesMap_i_apply, sc_cyclesMap_i_apply] at hi_eq
  have hiK_eq : SK.iCycles.hom xa = SK.iCycles.hom xb := hchain_inj hi_eq
  have hiK_inj : Function.Injective SK.iCycles.hom :=
    (ModuleCat.mono_iff_injective SK.iCycles).mp inferInstance
  rw [hiK_inj hiK_eq]

/-- For every negative scale `r < 0`, the degree-`k` Vietoris–Rips persistent homology fiber
`(vietorisRipsPersistentHomology X k).obj r` is a subsingleton (`0`-dimensional). -/
theorem subsingleton_vietorisRipsPersistentHomology_of_neg (X : Finset E) (k : ℕ) {r : ℝ}
    (hr : r < 0) :
    Subsingleton ((vietorisRipsPersistentHomology X k).obj r) := by
  rw [vietorisRipsPersistentHomology_obj, vietorisRips_eq_bot_of_neg X hr]
  exact subsingleton_zmodTwoHomology_bot E k

/-- In degree `0`, every interval in any finite interval decomposition `d` of
`vietorisRipsPersistentHomology X 0` is born at `0` (`I.birth = 0`) and hence contains `0`
(`0 ∈ I.toSet`).

Proof:
- Since `(vietorisRipsPersistentHomology X 0).obj r` is a subsingleton for all `r < 0`, no
  interval can contain a negative parameter, so `0 ≤ I.birth`.
- At `r = 0`, `VR_0(X)` already contains all `0`-simplices `{x}` (`x ∈ X`), so the inclusion
  `VR_0(X) ≤ VR_t(X)` induces a surjection `H_0(VR_0(X); ZMod 2) → H_0(VR_t(X); ZMod 2)` for
  every `t ≥ 0`. Hence no interval can have birth strictly greater than `0`. -/
theorem surjective_vietorisRipsPersistentHomology_zero_map (X : Finset E) {t : ℝ} (ht : 0 ≤ t) :
    Function.Surjective ((vietorisRipsPersistentHomology X 0).map (homOfLE ht)).hom := by
  set K := vietorisRips X 0
  set L := vietorisRips X t
  have hKL : K ≤ L := vietorisRips_mono_scale X ht
  let φ := zmodTwoChainComplexMap hKL
  let SK := K.zmodTwoChainComplex.sc 0
  let SL := L.zmodTwoChainComplex.sc 0
  let hS : SK ⟶ SL := (HomologicalComplex.shortComplexFunctor (ModuleCat (ZMod 2))
    (ComplexShape.down ℕ) 0).map φ
  -- Every 0-simplex of `L = VR_t(X)` is `{x}` with `x ∈ X`, which already belongs to `K = VR_0(X)`
  have h0_surj : Function.Surjective (Simplex.mapOfLE hKL (k := 0)) := by
    rintro ⟨σ, hσL, hcard⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hxX : x ∈ X := hσL.2.1 (by rw [hx]; exact Finset.mem_singleton_self x)
    have hσK : σ ∈ K := by
      rw [hx]; exact (singleton_mem_vietorisRips_iff le_rfl).mpr hxX
    exact ⟨⟨σ, hσK, hcard⟩, Subtype.ext rfl⟩
  have hchain_surj : Function.Surjective (zmodTwoChainMap hKL 0) := by
    rw [zmodTwoChainMap_def]
    exact Finsupp.mapDomain_surjective h0_surj
  -- In degree 0, `SK.g = 0` and `SL.g = 0`, so `iCycles` is an isomorphism on both sides
  have : IsIso SK.iCycles := ShortComplex.isIso_iCycles SK (sc_zero_g_eq_zero K)
  have : IsIso SL.iCycles := ShortComplex.isIso_iCycles SL (sc_zero_g_eq_zero L)
  have hKi_surj : Function.Surjective SK.iCycles.hom :=
    (ModuleCat.epi_iff_surjective SK.iCycles).mp inferInstance
  have hLi_inj : Function.Injective SL.iCycles.hom :=
    (ModuleCat.mono_iff_injective SL.iCycles).mp inferInstance
  -- Deduce `ShortComplex.cyclesMap hS` is surjective
  have hcyc_surj : Function.Surjective (ShortComplex.cyclesMap hS).hom := by
    intro y
    obtain ⟨cK, hcK⟩ := hchain_surj (SL.iCycles.hom y)
    obtain ⟨x, hx⟩ := hKi_surj cK
    refine ⟨x, hLi_inj ?_⟩
    rw [sc_cyclesMap_i_apply, hx]
    exact hcK
  -- Finally, `SL.homologyπ` is surjective, so `homologyMap hS` is surjective
  have hLπ_surj : Function.Surjective SL.homologyπ.hom :=
    (ModuleCat.epi_iff_surjective SL.homologyπ).mp inferInstance
  intro z
  obtain ⟨y, rfl⟩ := hLπ_surj z
  obtain ⟨x, rfl⟩ := hcyc_surj y
  exact ⟨SK.homologyπ.hom x, sc_homologyπ_naturality_apply hS x⟩

/-- Every interval `I` in any finite interval decomposition `d` of
`vietorisRipsPersistentHomology X 0` has birth parameter `I.birth = 0`. -/
theorem birth_eq_zero_of_mem_intervalDecomp_vietorisRips_zero (X : Finset E)
    (d : AlgebraicTopology.IntervalDecomp (vietorisRipsPersistentHomology X 0))
    {I : AlgebraicTopology.PersistenceInterval} (hI : I ∈ d.barcode) :
    I.birth = 0 := by
  have hge : 0 ≤ I.birth := by
    by_contra hlt
    have hneg : I.birth < 0 := lt_of_not_ge hlt
    have := subsingleton_vietorisRipsPersistentHomology_of_neg X 0 hneg
    have hbasis0 : d.basisVec ⟨I, hI⟩ I.birth_mem_toSet = 0 := Subsingleton.elim _ _
    have hev := congrArg (fun u ↦
      intervalModuleObjLinearEquiv (ZMod 2) I.birth_mem_toSet (d.equiv I.birth u ⟨I, hI⟩)) hbasis0
    rw [d.equiv_basisVec, map_zero, Pi.zero_apply, map_zero] at hev
    simp only [↓reduceDIte, LinearEquiv.apply_symm_apply] at hev
    exact one_ne_zero hev
  have hle : I.birth ≤ 0 := by
    by_contra hgt
    have hpos : 0 < I.birth := lt_of_not_ge hgt
    have hsurj := surjective_vietorisRipsPersistentHomology_zero_map X hpos.le
    obtain ⟨v₀, hv₀⟩ := hsurj (d.basisVec ⟨I, hI⟩ I.birth_mem_toSet)
    have hev := congrArg (fun u ↦
      intervalModuleObjLinearEquiv (ZMod 2) I.birth_mem_toSet (d.equiv I.birth u ⟨I, hI⟩)) hv₀
    rw [d.map_equiv hpos.le, d.equiv_basisVec] at hev
    simp only [↓reduceDIte, LinearEquiv.apply_symm_apply] at hev
    have hnot0 : (0 : ℝ) ∉ I.toSet := fun hmem ↦ not_lt_of_ge hmem.1 hpos
    have := subsingleton_intervalModule_obj_of_notMem (ZMod 2) hnot0
    rw [Subsingleton.elim (d.equiv 0 v₀ ⟨I, hI⟩) 0, map_zero, map_zero] at hev
    exact zero_ne_one hev
  exact le_antisymm hle hge

/-- In degree `0`, the barcode cardinality of any interval decomposition `d` of
`vietorisRipsPersistentHomology X 0` equals `#X`. -/
theorem card_barcode_vietorisRips_zero (X : Finset E)
    (d : AlgebraicTopology.IntervalDecomp (vietorisRipsPersistentHomology X 0)) :
    d.barcode.card = X.card := by
  have h0 : ∀ I ∈ d.barcode, (0 : ℝ) ∈ I.toSet := fun I hI ↦ by
    have hb := birth_eq_zero_of_mem_intervalDecomp_vietorisRips_zero X d hI
    exact hb ▸ I.birth_mem_toSet
  have hfin : Module.finrank (ZMod 2) ((vietorisRipsPersistentHomology X 0).obj 0) =
      d.barcode.card := by
    let eV : ((vietorisRipsPersistentHomology X 0).obj 0) ≃ₗ[ZMod 2]
        (Fin d.barcode.card → ZMod 2) :=
      (d.equiv 0).trans
        ((LinearEquiv.piCongrLeft' (ZMod 2)
          (fun I : d.barcode ↦ (intervalModule (ZMod 2) I.1.toSet).obj 0)
          d.orderIsoFin.symm.toEquiv).trans
          (LinearEquiv.piCongrRight fun c : Fin d.barcode.card ↦
            intervalModuleObjLinearEquiv (ZMod 2)
              (h0 (d.orderIsoFin c).1 (d.orderIsoFin c).2)))
    rw [eV.finrank_eq, Module.finrank_fin_fun]
  rw [← hfin, finrank_vietorisRipsPersistentHomology_zero X]

end ZeroScaleMetric

end PreAbstractSimplicialComplex
