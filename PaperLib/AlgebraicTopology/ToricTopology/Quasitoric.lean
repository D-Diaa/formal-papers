module

public import PaperLib.AlgebraicTopology.ToricTopology.CharacteristicMap
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CompactOpen

/-!
# Davis--Januszkiewicz Quasitoric Manifolds, Equivalence, Products, and $\mathbb{C}P^n$

Given a topological space $X$ with a finite family of facets $F : \iota \to \mathrm{Set}\,X$ and an
integral characteristic linear map $\Lambda : \mathbb{Z}^\iota \to \mathbb{Z}^\kappa$, this module
constructs the Davis--Januszkiewicz quasitoric quotient $(X \times T^\kappa) / {\sim}$, its
continuous torus action and orbit projection, compactness and Hausdorffness under closed facets,
weakly equivariant homeomorphisms from characteristic pair equivalences, finite product splittings,
and the explicit homeomorphism identifying the standard $n$-simplex model with
`TauCeti.ComplexProjectiveSpace n`.

## Main declarations

- `TopologicalSpace.activeFacetSet`, `TopologicalSpace.faceSubtorus`,
  `TopologicalSpace.isCompact_faceSubtorus`, `TopologicalSpace.isClosed_faceSubtorus`:
  active facet index sets and compact closed face subtori.
- `TopologicalSpace.quasitoricSetoid`, `TopologicalSpace.QuasitoricManifold`,
  `TopologicalSpace.quasitoricMk`, `TopologicalSpace.quasitoricOrbitProj`,
  `TopologicalSpace.instMulActionQuasitoricManifold`,
  `TopologicalSpace.instContinuousSMulQuasitoricManifold`,
  `TopologicalSpace.instCompactSpaceQuasitoricManifold`,
  `TopologicalSpace.t2Space_quasitoricManifold`, `TopologicalSpace.quasitoricOrbitHomeomorph`:
  quasitoric quotient space, continuous torus action, compactness, Hausdorffness, and orbit space.
- `LinearMap.circleTorusEquiv`, `TopologicalSpace.IsEquivCharMap`,
  `TopologicalSpace.map_faceSubtorus_eq`, `TopologicalSpace.quasitoricHomeomorphOfEquiv`,
  `TopologicalSpace.quasitoricHomeomorphOfEquiv_smul`,
  `TopologicalSpace.quasitoricOrbitProj_quasitoricHomeomorphOfEquiv`:
  characteristic pair equivalences and weakly equivariant homeomorphisms.
- `TopologicalSpace.stdSimplexCarrier`, `TopologicalSpace.stdSimplexFacet`,
  `TopologicalSpace.stdSimplexCharMap`, `TopologicalSpace.isUnimodularlySplit_stdSimplexCharMap`,
  `TopologicalSpace.stdSimplexToSphere`, `TopologicalSpace.stdSimplexQuasitoricHomeomorph`:
  standard simplex quasitoric model and homeomorphism with `TauCeti.ComplexProjectiveSpace n`.
- `TopologicalSpace.piFacet`, `TopologicalSpace.piCharMap`,
  `TopologicalSpace.quasitoricPiHomeomorph`, `TopologicalSpace.prodSimplexQuasitoricHomeomorph`:
  finite product decompositions and products of complex projective spaces.
- `TopologicalSpace.stdSimplexCharMap_two_eq_cp2StdCharMap`,
  `TopologicalSpace.instNontrivialQuasitoricStdSimplex`,
  `TopologicalSpace.exists_isEquivCharMap_fin_two`,
  `TopologicalSpace.exists_not_isEquivCharMap_fin_two`:
  concrete `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace LinearMap
section CircleTorusContinuous
variable {ι κ κ₁ κ₂ κ₃ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]

/-- `LinearMap.circleTorusHom` is continuous for every integer linear map $\Lambda$. -/
@[fun_prop] theorem continuous_circleTorusHom (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Continuous Λ.circleTorusHom := by
  refine continuous_pi fun j ↦ ?_
  have hfun : (fun t : ι → Circle ↦ Λ.circleTorusHom t j) =
      fun t ↦ ∏ i : ι, (t i) ^ (Λ (Pi.classicalSingle i 1) j) :=
    funext fun t ↦ circleTorusHom_apply Λ t j
  rw [hfun]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_zpow _).comp (continuous_apply i)

/-- A $\mathbb{Z}$-linear isomorphism $A : \mathbb{Z}^{\kappa_1} \simeq \mathbb{Z}^{\kappa_2}$
induces a continuous group isomorphism of circle tori `(κ₁ → Circle) ≃ₜ* (κ₂ → Circle)`. -/
noncomputable def circleTorusEquiv (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) :
    (κ₁ → Circle) ≃ₜ* (κ₂ → Circle) where
  toFun := A.toLinearMap.circleTorusHom
  invFun := A.symm.toLinearMap.circleTorusHom
  left_inv t := by
    have h := DFunLike.congr_fun (circleTorusHom_comp A.symm.toLinearMap A.toLinearMap).symm t
    have hcomp : A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id := by ext u j; simp
    simpa [hcomp] using h
  right_inv s := by
    have h := DFunLike.congr_fun (circleTorusHom_comp A.toLinearMap A.symm.toLinearMap).symm s
    have hcomp : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by ext u j; simp
    simpa [hcomp] using h
  map_mul' := A.toLinearMap.circleTorusHom.map_mul
  continuous_toFun := continuous_circleTorusHom A.toLinearMap
  continuous_invFun := continuous_circleTorusHom A.symm.toLinearMap

lemma circleTorusEquiv_def (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (t : κ₁ → Circle) :
    circleTorusEquiv A t = A.toLinearMap.circleTorusHom t := rfl

@[simp, grind =] lemma circleTorusEquiv_apply (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (t : κ₁ → Circle) :
    circleTorusEquiv A t = A.toLinearMap.circleTorusHom t := rfl

@[simp, grind =] lemma circleTorusEquiv_symm_apply (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ))
    (s : κ₂ → Circle) :
    (circleTorusEquiv A).symm s = A.symm.toLinearMap.circleTorusHom s := rfl

/-- `circleTorusEquiv` maps `LinearEquiv.refl` to `ContinuousMulEquiv.refl`. -/
@[simp] theorem circleTorusEquiv_refl (κ : Type*) [Fintype κ] :
    circleTorusEquiv (LinearEquiv.refl ℤ (κ → ℤ)) = ContinuousMulEquiv.refl (κ → Circle) := by
  ext t j; simp [circleTorusEquiv_apply]

/-- `circleTorusEquiv` is functorial under `LinearEquiv.trans`. -/
theorem circleTorusEquiv_trans (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (B : (κ₂ → ℤ) ≃ₗ[ℤ] (κ₃ → ℤ)) :
    circleTorusEquiv (A.trans B) = (circleTorusEquiv A).trans (circleTorusEquiv B) :=
  ContinuousMulEquiv.ext fun t ↦ by
    change (B.toLinearMap.comp A.toLinearMap).circleTorusHom t = _
    rw [circleTorusHom_comp]; rfl

end CircleTorusContinuous
end LinearMap

namespace TopologicalSpace

/-! ### 1. Active facet sets, face subtori, and `QuasitoricManifold` -/

section ActiveFacetsAndFaceSubtorus
variable {X ι κ : Type*}

/-- The set of facet indices active at $x \in X$, i.e. $\{i \in \iota \mid x \in F_i\}$. -/
def activeFacetSet (F : ι → Set X) (x : X) : Set ι := {i | x ∈ F i}

lemma activeFacetSet_def (F : ι → Set X) (x : X) : activeFacetSet F x = {i | x ∈ F i} := rfl

@[simp, grind =] lemma mem_activeFacetSet_iff {F : ι → Set X} {x : X} {i : ι} :
    i ∈ activeFacetSet F x ↔ x ∈ F i := Iff.rfl

/-- Face subtorus $T_S(\Lambda) = \widehat{\Theta}_\Lambda((S^1)^S) \le (S^1)^\kappa$ associated to
a facet index subset $S \subseteq \iota$ and characteristic linear map $\Lambda$. -/
noncomputable def faceSubtorus [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    Subgroup (κ → Circle) :=
  (Subgroup.piCoord (fun _ : ι ↦ Circle) S).map Λ.circleTorusHom

lemma faceSubtorus_def [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    faceSubtorus Λ S = (Subgroup.piCoord (fun _ : ι ↦ Circle) S).map Λ.circleTorusHom := rfl

@[simp, grind =] lemma mem_faceSubtorus_iff [Fintype ι] {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {S : Set ι}
    {t : κ → Circle} :
    t ∈ faceSubtorus Λ S ↔
      ∃ u ∈ Subgroup.piCoord (fun _ : ι ↦ Circle) S, Λ.circleTorusHom u = t :=
  Subgroup.mem_map

/-- Monotonicity of `TopologicalSpace.faceSubtorus` in the facet subset $S$. -/
theorem faceSubtorus_mono [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) {S T : Set ι} (hST : S ⊆ T) :
    faceSubtorus Λ S ≤ faceSubtorus Λ T :=
  Subgroup.map_mono (Subgroup.piCoord_mono hST)

/-- On the empty facet set, `faceSubtorus Λ ∅` is the trivial subgroup `⊥`. -/
@[simp] theorem faceSubtorus_empty [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    faceSubtorus Λ ∅ = ⊥ := by
  rw [faceSubtorus_def, Subgroup.piCoord_empty, Subgroup.map_bot]

private theorem isClosed_piCoord_circle (S : Set ι) :
    IsClosed (Subgroup.piCoord (fun _ : ι ↦ Circle) S : Set (ι → Circle)) := by
  have h : (Subgroup.piCoord (fun _ : ι ↦ Circle) S : Set (ι → Circle)) =
      ⋂ i ∈ Sᶜ, {g : ι → Circle | g i = 1} := by ext g; simp [Subgroup.mem_piCoord_iff]
  rw [h]
  exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const

/-- Every face subtorus `faceSubtorus Λ S` is compact in `(κ → Circle)`. -/
theorem isCompact_faceSubtorus [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    IsCompact (faceSubtorus Λ S : Set (κ → Circle)) := by
  rw [faceSubtorus_def, Subgroup.coe_map]
  exact (isClosed_piCoord_circle S).isCompact.image Λ.continuous_circleTorusHom

/-- Every face subtorus `faceSubtorus Λ S` is closed in `(κ → Circle)`. -/
theorem isClosed_faceSubtorus [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    IsClosed (faceSubtorus Λ S : Set (κ → Circle)) :=
  (isCompact_faceSubtorus Λ S).isClosed

end ActiveFacetsAndFaceSubtorus

section QuasitoricQuotient
variable {X ι κ : Type*} [Fintype ι]

/-- Davis--Januszkiewicz equivalence relation on $X \times (S^1)^\kappa$:
$(x, t) \sim (y, s)$ iff $x = y$ and $t s^{-1} \in T_{\mathrm{active}(x)}(\Lambda)$. -/
noncomputable def quasitoricSetoid (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Setoid (X × (κ → Circle)) where
  r p q := p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSubtorus Λ (activeFacetSet F p.1)
  iseqv :=
    { refl := fun p ↦ ⟨rfl, by simp⟩
      symm := fun {p q} ⟨hx, ht⟩ ↦ ⟨hx.symm, by
        rw [← hx]
        have hinv : (p.2 * q.2⁻¹)⁻¹ = q.2 * p.2⁻¹ := by simp [mul_inv_rev]
        exact hinv ▸ (faceSubtorus Λ (activeFacetSet F p.1)).inv_mem ht⟩
      trans := fun {p q r} ⟨hx, ht⟩ ⟨hy, hs⟩ ↦ ⟨hx.trans hy, by
        rw [← hx] at hs
        have hmul : (p.2 * q.2⁻¹) * (q.2 * r.2⁻¹) = p.2 * r.2⁻¹ := by group
        exact hmul ▸ (faceSubtorus Λ (activeFacetSet F p.1)).mul_mem ht hs⟩ }

lemma quasitoricSetoid_def (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (p q : X × (κ → Circle)) :
    (quasitoricSetoid F Λ).r p q =
      (p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSubtorus Λ (activeFacetSet F p.1)) := rfl

@[simp] lemma quasitoricSetoid_iff {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    {p q : X × (κ → Circle)} :
    (quasitoricSetoid F Λ).r p q ↔
      p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSubtorus Λ (activeFacetSet F p.1) := Iff.rfl

/-- Davis--Januszkiewicz quasitoric space $M(F, \Lambda) = (X \times (S^1)^\kappa) / {\sim}$. -/
def QuasitoricManifold (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) : Type _ :=
  Quotient (quasitoricSetoid F Λ)

lemma quasitoricManifold_def (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    QuasitoricManifold F Λ = Quotient (quasitoricSetoid F Λ) := rfl

/-- Quotient topology on `TopologicalSpace.QuasitoricManifold F Λ`. -/
instance instTopologicalSpaceQuasitoricManifold [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    TopologicalSpace (QuasitoricManifold F Λ) :=
  inferInstanceAs (TopologicalSpace (Quotient (quasitoricSetoid F Λ)))

/-- Canonical quotient map $X \times (S^1)^\kappa \to M(F, \Lambda)$, written `(x, t) ↦ [x, t]`. -/
noncomputable def quasitoricMk (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (x : X) (t : κ → Circle) : QuasitoricManifold F Λ :=
  Quotient.mk (quasitoricSetoid F Λ) (x, t)

lemma quasitoricMk_def (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (x : X) (t : κ → Circle) :
    quasitoricMk F Λ x t = Quotient.mk (quasitoricSetoid F Λ) (x, t) := rfl

/-- Equality criterion for points in `TopologicalSpace.QuasitoricManifold F Λ`. -/
@[simp, grind =] theorem quasitoricMk_eq_iff {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    {x y : X} {t s : κ → Circle} :
    quasitoricMk F Λ x t = quasitoricMk F Λ y s ↔
      x = y ∧ t * s⁻¹ ∈ faceSubtorus Λ (activeFacetSet F x) :=
  Quotient.eq (r := quasitoricSetoid F Λ)

/-- Every point of `QuasitoricManifold F Λ` is represented as `quasitoricMk F Λ x t`. -/
theorem quasitoricMk_surjective (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Function.Surjective (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2) :=
  Quotient.mk_surjective

/-- Induction principle on `QuasitoricManifold F Λ` via representatives `(x, t)`. -/
@[elab_as_elim] theorem quasitoricManifold_inductionOn {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    {motive : QuasitoricManifold F Λ → Prop} (p : QuasitoricManifold F Λ)
    (h : ∀ (x : X) (t : κ → Circle), motive (quasitoricMk F Λ x t)) : motive p :=
  Quotient.inductionOn' p fun ⟨x, t⟩ ↦ h x t

/-- The quotient projection `fun p ↦ quasitoricMk F Λ p.1 p.2` is a quotient map. -/
theorem isQuotientMap_quasitoricMk [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Topology.IsQuotientMap (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2) :=
  isQuotientMap_quotient_mk'

/-- The quotient projection `fun p ↦ quasitoricMk F Λ p.1 p.2` is continuous. -/
@[fun_prop] theorem continuous_quasitoricMk [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Continuous (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2) :=
  (isQuotientMap_quasitoricMk F Λ).continuous

/-- Orbit projection $\pi : M(F, \Lambda) \to X$ sending `[x, t]` to `x`. -/
noncomputable def quasitoricOrbitProj (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    QuasitoricManifold F Λ → X :=
  Quotient.lift Prod.fst fun _ _ h ↦ h.1

lemma quasitoricOrbitProj_def (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    quasitoricOrbitProj F Λ =
      Quotient.lift Prod.fst (fun _ _ (h : (quasitoricSetoid F Λ).r _ _) ↦ h.1) := rfl

@[simp, grind =] lemma quasitoricOrbitProj_mk (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (x : X) (t : κ → Circle) :
    quasitoricOrbitProj F Λ (quasitoricMk F Λ x t) = x := rfl

/-- `quasitoricOrbitProj F Λ` is continuous. -/
@[fun_prop] theorem continuous_quasitoricOrbitProj [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Continuous (quasitoricOrbitProj F Λ) :=
  continuous_quot_lift _ continuous_fst

/-- `quasitoricOrbitProj F Λ` is surjective. -/
theorem quasitoricOrbitProj_surjective (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Function.Surjective (quasitoricOrbitProj F Λ) :=
  fun x ↦ ⟨quasitoricMk F Λ x 1, rfl⟩

/-- Left torus scalar multiplication on `QuasitoricManifold F Λ` descending from
`g • (x, t) = (x, g * t)`. -/
noncomputable instance instSMulQuasitoricManifold (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    SMul (κ → Circle) (QuasitoricManifold F Λ) where
  smul g := Quotient.lift (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 (g * p.2))
    fun ⟨_, t⟩ ⟨_, s⟩ ⟨hxy, hts⟩ ↦ quasitoricMk_eq_iff.mpr ⟨hxy, by
      have hcomm : (g * t) * (g * s)⁻¹ = t * s⁻¹ := by
        rw [mul_inv_rev, mul_comm s⁻¹, mul_comm g t, mul_assoc, mul_inv_cancel_left]
      rwa [hcomm]⟩

@[simp, grind =] lemma smul_quasitoricMk (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (g : κ → Circle) (x : X) (t : κ → Circle) :
    g • quasitoricMk F Λ x t = quasitoricMk F Λ x (g * t) := rfl

/-- Associative unital torus action of `(κ → Circle)` on `QuasitoricManifold F Λ`. -/
noncomputable instance instMulActionQuasitoricManifold
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    MulAction (κ → Circle) (QuasitoricManifold F Λ) where
  one_smul p := by induction p using quasitoricManifold_inductionOn with | h _ _ => simp
  mul_smul g h p := by
    induction p using quasitoricManifold_inductionOn with | h _ _ => simp [mul_assoc]

/-- The orbit projection `quasitoricOrbitProj F Λ` is invariant under `(κ → Circle)`. -/
@[simp, grind =] theorem quasitoricOrbitProj_smul (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (g : κ → Circle) (p : QuasitoricManifold F Λ) :
    quasitoricOrbitProj F Λ (g • p) = quasitoricOrbitProj F Λ p := by
  induction p using quasitoricManifold_inductionOn with | h _ _ => rfl

/-- Joint continuity of the `(κ → Circle)`-action on `QuasitoricManifold F Λ`. -/
instance instContinuousSMulQuasitoricManifold [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    ContinuousSMul (κ → Circle) (QuasitoricManifold F Λ) where
  continuous_smul := by
    refine (isQuotientMap_quasitoricMk F Λ).continuous_lift_prod_right ?_
    have hcomp : (fun p : (κ → Circle) × (X × (κ → Circle)) ↦
        p.1 • quasitoricMk F Λ p.2.1 p.2.2) =
        (fun q : X × (κ → Circle) ↦ quasitoricMk F Λ q.1 q.2) ∘
          fun p : (κ → Circle) × (X × (κ → Circle)) ↦ (p.2.1, p.1 * p.2.2) := funext fun _ ↦ rfl
    rw [hcomp]
    exact (continuous_quasitoricMk F Λ).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd)))

/-- Over a compact base space $X$, `QuasitoricManifold F Λ` is compact. -/
instance instCompactSpaceQuasitoricManifold [TopologicalSpace X] [CompactSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    CompactSpace (QuasitoricManifold F Λ) :=
  inferInstanceAs (CompactSpace (Quotient (quasitoricSetoid F Λ)))

private theorem t2Space_quotient_of_isClosed_rel {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (s : Setoid Y) (hs : IsClosed {p : Y × Y | s p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosed_mk : IsClosedMap (Quotient.mk s) := fun C hC ↦ by
    rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage]
    change IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' C))
    have hpre : Quotient.mk s ⁻¹' (Quotient.mk s '' C) =
        Prod.snd '' ({p : Y × Y | s p.1 p.2} ∩ (C ×ˢ Set.univ)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, Prod.exists,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, y, ⟨hxy, hx⟩, rfl⟩,
        fun ⟨x, _, ⟨hxy, hx⟩, hy⟩ ↦ ⟨x, hx, hy ▸ hxy⟩⟩
    rw [hpre]
    exact ((hs.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  refine ⟨fun a b hab ↦ ?_⟩
  induction a using Quotient.inductionOn' with | h x => ?_
  induction b using Quotient.inductionOn' with | h y => ?_
  have hA : IsClosed {z : Y | s x z} := hs.preimage (continuous_const.prodMk continuous_id)
  have hB : IsClosed {z : Y | s y z} := hs.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA.isCompact
    hB.isCompact (Set.disjoint_left.mpr fun z hxz hyz ↦
      hab (Quotient.sound (s.trans hxz (s.symm hyz))))
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ,
    (hclosed_mk Uᶜ hU.isClosed_compl).isOpen_compl, (hclosed_mk Vᶜ hV.isClosed_compl).isOpen_compl,
    fun ⟨u, hu, hux⟩ ↦ hu (hAU (s.symm (Quotient.exact hux))),
    fun ⟨v, hv, hvy⟩ ↦ hv (hBV (s.symm (Quotient.exact hvy))),
    Set.disjoint_left.mpr fun c hcU hcV ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective c
  exact Set.disjoint_left.mp hUV (by_contra fun hz ↦ hcU ⟨z, hz, rfl⟩)
    (by_contra fun hz ↦ hcV ⟨z, hz, rfl⟩)

/-- The Davis--Januszkiewicz equivalence relation is closed in $(X \times T) \times (X \times T)$
whenever $X$ is Hausdorff and every facet $F_i$ is closed. -/
theorem isClosed_quasitoricSetoid [TopologicalSpace X] [T2Space X]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    IsClosed {p : (X × (κ → Circle)) × (X × (κ → Circle)) | (quasitoricSetoid F Λ).r p.1 p.2} := by
  classical
  have hunion : {p : (X × (κ → Circle)) × (X × (κ → Circle)) | (quasitoricSetoid F Λ).r p.1 p.2} =
      ⋃ S : Finset ι, {p : (X × (κ → Circle)) × (X × (κ → Circle)) |
        p.1.1 = p.2.1 ∧ (∀ i ∈ S, p.1.1 ∈ F i) ∧ p.1.2 * p.2.2⁻¹ ∈ faceSubtorus Λ (S : Set ι)} := by
    ext ⟨⟨x, t⟩, ⟨y, s⟩⟩
    simp only [Set.mem_ofPred_eq, quasitoricSetoid_iff, Set.mem_iUnion]
    refine ⟨fun ⟨hxy, hts⟩ ↦ ⟨(activeFacetSet F x).toFinite.toFinset, hxy,
        fun i hi ↦ ((activeFacetSet F x).toFinite.mem_toFinset).mp hi,
        by rwa [Set.Finite.coe_toFinset]⟩,
      fun ⟨S, hxy, hS, hts⟩ ↦ ⟨hxy, faceSubtorus_mono Λ (fun i hi ↦ hS i hi) hts⟩⟩
  rw [hunion]
  refine isClosed_iUnion_of_finite fun S ↦ ?_
  have hsplit : {p : (X × (κ → Circle)) × (X × (κ → Circle)) |
      p.1.1 = p.2.1 ∧ (∀ i ∈ S, p.1.1 ∈ F i) ∧ p.1.2 * p.2.2⁻¹ ∈ faceSubtorus Λ (S : Set ι)} =
      {p | p.1.1 = p.2.1} ∩ (⋂ i ∈ S, {p | p.1.1 ∈ F i}) ∩
        {p | p.1.2 * p.2.2⁻¹ ∈ faceSubtorus Λ (S : Set ι)} := by ext p; simp [and_assoc]
  rw [hsplit]
  exact ((isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).inter
    (isClosed_biInter fun i _ ↦ (hF i).preimage (continuous_fst.comp continuous_fst))).inter
    ((isClosed_faceSubtorus Λ (S : Set ι)).preimage
      ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd).inv))

/-- Over a compact Hausdorff base space $X$ with closed facets, `QuasitoricManifold F Λ` is
Hausdorff (`T2Space`). -/
theorem t2Space_quasitoricManifold [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    T2Space (QuasitoricManifold F Λ) :=
  t2Space_quotient_of_isClosed_rel (quasitoricSetoid F Λ) (isClosed_quasitoricSetoid hF Λ)

/-- Two points of `QuasitoricManifold F Λ` have equal orbit projections iff they lie in the same
`(κ → Circle)`-orbit. -/
theorem quasitoricOrbitProj_eq_iff_orbitRel {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    {p q : QuasitoricManifold F Λ} :
    quasitoricOrbitProj F Λ p = quasitoricOrbitProj F Λ q ↔
      MulAction.orbitRel (κ → Circle) (QuasitoricManifold F Λ) p q := by
  induction p using quasitoricManifold_inductionOn with | h x t => ?_
  induction q using quasitoricManifold_inductionOn with | h y s => ?_
  rw [quasitoricOrbitProj_mk, quasitoricOrbitProj_mk, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨fun hxy ↦ ⟨t * s⁻¹, by subst hxy; simp [smul_quasitoricMk]⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  simpa [quasitoricOrbitProj_smul] using congrArg (quasitoricOrbitProj F Λ) hg.symm

/-- Canonical orbit-space homeomorphism $M(F, \Lambda) / (S^1)^\kappa \simeq_{\mathrm{t}} X$
over any topological space $X$. -/
noncomputable def quasitoricOrbitHomeomorph [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    MulAction.orbitRel.Quotient (κ → Circle) (QuasitoricManifold F Λ) ≃ₜ X where
  toFun := Quotient.lift (quasitoricOrbitProj F Λ) fun _ _ h ↦
    quasitoricOrbitProj_eq_iff_orbitRel.mpr h
  invFun x := Quotient.mk'' (quasitoricMk F Λ x 1)
  left_inv := Quotient.ind fun p ↦ Quotient.sound <|
    quasitoricOrbitProj_eq_iff_orbitRel.mp
      (quasitoricOrbitProj_mk F Λ (quasitoricOrbitProj F Λ p) 1)
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quasitoricOrbitProj F Λ)
  continuous_invFun := continuous_quot_mk.comp
    ((continuous_quasitoricMk F Λ).comp (continuous_id.prodMk continuous_const))

lemma quasitoricOrbitHomeomorph_def [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (quasitoricOrbitHomeomorph F Λ : _ → X) =
      Quotient.lift (quasitoricOrbitProj F Λ)
        (fun _ _ h ↦ quasitoricOrbitProj_eq_iff_orbitRel.mpr h) := rfl

@[simp, grind =] lemma quasitoricOrbitHomeomorph_mk [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (p : QuasitoricManifold F Λ) :
    quasitoricOrbitHomeomorph F Λ (Quotient.mk'' p) = quasitoricOrbitProj F Λ p := rfl

@[simp, grind =] lemma quasitoricOrbitHomeomorph_symm_apply [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (x : X) :
    (quasitoricOrbitHomeomorph F Λ).symm x = Quotient.mk'' (quasitoricMk F Λ x 1) := rfl

/-- `quasitoricOrbitProj F Λ` is a topological quotient map over any topological space $X$. -/
theorem isQuotientMap_quasitoricOrbitProj [TopologicalSpace X]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Topology.IsQuotientMap (quasitoricOrbitProj F Λ) :=
  (quasitoricOrbitHomeomorph F Λ).isQuotientMap.comp isQuotientMap_quot_mk

end QuasitoricQuotient

/-! ### 2. Characteristic pair equivalences and weakly equivariant homeomorphisms -/

section Equivalence

/-- Two integral characteristic maps $\Lambda_1, \Lambda_2$ are equivalent along a facet bijection
$\sigma : \iota_1 \simeq \iota_2$ if they differ by a lattice automorphism
$A : \mathbb{Z}^{\kappa_1} \simeq \mathbb{Z}^{\kappa_2}$ and facet sign flips
$\varepsilon : \iota_1 \to \mathbb{Z}^\times$. -/
def IsEquivCharMap {ι₁ ι₂ κ₁ κ₂ : Type*} (σ : ι₁ ≃ ι₂)
    (Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)) (Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)) : Prop :=
  ∃ (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ),
    ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1)

lemma isEquivCharMap_def {ι₁ ι₂ κ₁ κ₂ : Type*} (σ : ι₁ ≃ ι₂)
    (Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)) (Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)) :
    IsEquivCharMap σ Λ₁ Λ₂ =
      (∃ (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ),
        ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1)) :=
  rfl

@[grind =] lemma isEquivCharMap_iff {ι₁ ι₂ κ₁ κ₂ : Type*} {σ : ι₁ ≃ ι₂}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)} :
    IsEquivCharMap σ Λ₁ Λ₂ ↔
      ∃ (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ),
        ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1) :=
  Iff.rfl

private lemma equivCharMap_symm_eq {ι₁ ι₂ κ₁ κ₂ : Type*} {σ : ι₁ ≃ ι₂}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ)
    (hA : ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1))
    (j : ι₂) :
    A.symm (Λ₂ (Pi.classicalSingle j 1)) =
      (((ε (σ.symm j))⁻¹ : ℤˣ) : ℤ) • Λ₁ (Pi.classicalSingle (σ.symm j) 1) := by
  have hj := congrArg A.symm (hA (σ.symm j))
  simp only [LinearEquiv.symm_apply_apply, Equiv.apply_symm_apply, map_smul] at hj
  have hsq : (((ε (σ.symm j))⁻¹ : ℤˣ) : ℤ) * (ε (σ.symm j) : ℤ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc A.symm (Λ₂ (Pi.classicalSingle j 1))
      = (((ε (σ.symm j))⁻¹ : ℤˣ) : ℤ) • ((ε (σ.symm j) : ℤ) •
          A.symm (Λ₂ (Pi.classicalSingle j 1))) := by rw [smul_smul, hsq, one_smul]
    _ = (((ε (σ.symm j))⁻¹ : ℤˣ) : ℤ) • Λ₁ (Pi.classicalSingle (σ.symm j) 1) := by rw [← hj]

/-- Reflexivity of `TopologicalSpace.IsEquivCharMap`. -/
theorem IsEquivCharMap.refl {ι κ : Type*} (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    IsEquivCharMap (Equiv.refl ι) Λ Λ :=
  ⟨LinearEquiv.refl ℤ (κ → ℤ), fun _ ↦ 1, fun _ ↦ by simp⟩

/-- Symmetry of `TopologicalSpace.IsEquivCharMap`. -/
theorem IsEquivCharMap.symm {ι₁ ι₂ κ₁ κ₂ : Type*} {σ : ι₁ ≃ ι₂}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
    (h : IsEquivCharMap σ Λ₁ Λ₂) : IsEquivCharMap σ.symm Λ₂ Λ₁ :=
  let ⟨A, ε, hA⟩ := h; ⟨A.symm, fun j ↦ (ε (σ.symm j))⁻¹, equivCharMap_symm_eq A ε hA⟩

/-- Transitivity of `TopologicalSpace.IsEquivCharMap`. -/
theorem IsEquivCharMap.trans {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} {σ₁ : ι₁ ≃ ι₂} {σ₂ : ι₂ ≃ ι₃}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)} {Λ₃ : (ι₃ → ℤ) →ₗ[ℤ] (κ₃ → ℤ)}
    (h₁ : IsEquivCharMap σ₁ Λ₁ Λ₂) (h₂ : IsEquivCharMap σ₂ Λ₂ Λ₃) :
    IsEquivCharMap (σ₁.trans σ₂) Λ₁ Λ₃ := by
  obtain ⟨A₁, ε₁, hA₁⟩ := h₁; obtain ⟨A₂, ε₂, hA₂⟩ := h₂
  refine ⟨A₁.trans A₂, fun i ↦ ε₁ i * ε₂ (σ₁ i), fun i ↦ ?_⟩
  change A₂ (A₁ (Λ₁ (Pi.classicalSingle i 1))) = _
  rw [hA₁ i, map_smul, hA₂ (σ₁ i), smul_smul, Units.val_mul]; rfl

private def signedPermLinearEquiv {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) (ε : ι₁ → ℤˣ) :
    (ι₁ → ℤ) ≃ₗ[ℤ] (ι₂ → ℤ) where
  toFun u j := (ε (σ.symm j) : ℤ) * u (σ.symm j)
  invFun v i := ((ε i)⁻¹ : ℤˣ) * v (σ i)
  left_inv u := funext fun i ↦ by
    simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  right_inv v := funext fun j ↦ by
    simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma signedPermLinearEquiv_classicalSingle {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂)
    (ε : ι₁ → ℤˣ) (i : ι₁) :
    signedPermLinearEquiv σ ε (Pi.classicalSingle i 1) =
      (ε i : ℤ) • Pi.classicalSingle (σ i) 1 := by
  ext j; by_cases hj : j = σ i
  · subst hj; simp [signedPermLinearEquiv]
  · have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
    simp [signedPermLinearEquiv, Pi.classicalSingle_eq_of_ne hne, Pi.classicalSingle_eq_of_ne hj]

private lemma signedPerm_circleTorusHom_apply {ι₁ ι₂ : Type*} [Fintype ι₁]
    (σ : ι₁ ≃ ι₂) (ε : ι₁ → ℤˣ) (u : ι₁ → Circle) (j : ι₂) :
    (signedPermLinearEquiv σ ε).toLinearMap.circleTorusHom u j =
      (u (σ.symm j)) ^ (ε (σ.symm j) : ℤ) := by
  classical
  rw [LinearMap.circleTorusHom_apply]
  refine (Finset.prod_eq_single (σ.symm j) (fun i _ hi ↦ ?_) (fun h ↦ False.elim
    (h (Finset.mem_univ _)))).trans ?_
  · rw [LinearEquiv.coe_coe, signedPermLinearEquiv_classicalSingle, Pi.smul_apply,
      Pi.classicalSingle_eq_of_ne (fun h : j = σ i ↦ hi (by rw [h, Equiv.symm_apply_apply])),
      smul_zero, zpow_zero]
  · rw [LinearEquiv.coe_coe, signedPermLinearEquiv_classicalSingle, Pi.smul_apply,
      Equiv.apply_symm_apply, Pi.classicalSingle_eq_same, smul_eq_mul, mul_one]

private lemma circle_zpow_intUnits_eq_one_iff (c : Circle) (u : ℤˣ) :
    c ^ (u : ℤ) = 1 ↔ c = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Under an equivalence `(A, ε)` intertwining `Λ₁` and `Λ₂` along `σ`, `circleTorusEquiv A`
carries `faceSubtorus Λ₁ S` onto `faceSubtorus Λ₂ (σ '' S)`. -/
theorem map_faceSubtorus_eq {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] {σ : ι₁ ≃ ι₂}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ)
    (hA : ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1))
    (S : Set ι₁) :
    (faceSubtorus Λ₁ S).map (LinearMap.circleTorusEquiv A).toMonoidHom =
      faceSubtorus Λ₂ (σ '' S) := by
  let P := signedPermLinearEquiv σ ε
  have hlin : A.toLinearMap.comp Λ₁ = Λ₂.comp P.toLinearMap := by
    ext u j; conv_lhs => rw [Pi.eq_sum_classicalSingle u]
    conv_rhs => rw [Pi.eq_sum_classicalSingle u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change u i * A (Λ₁ (Pi.classicalSingle i 1)) j = u i * Λ₂ (P (Pi.classicalSingle i 1)) j
    rw [hA i, signedPermLinearEquiv_classicalSingle, map_smul]
  have htor : A.toLinearMap.circleTorusHom.comp Λ₁.circleTorusHom =
      Λ₂.circleTorusHom.comp P.toLinearMap.circleTorusHom := by
    rw [← LinearMap.circleTorusHom_comp, ← LinearMap.circleTorusHom_comp, hlin]
  have hpi : (Subgroup.piCoord (fun _ : ι₁ ↦ Circle) S).map P.toLinearMap.circleTorusHom =
      Subgroup.piCoord (fun _ : ι₂ ↦ Circle) (σ '' S) := by
    ext v; rw [Subgroup.mem_map, Subgroup.mem_piCoord_iff]
    refine ⟨fun ⟨u, hu, huv⟩ j hj ↦ ?_, fun hv ↦ ?_⟩
    · rw [← huv, signedPerm_circleTorusHom_apply, circle_zpow_intUnits_eq_one_iff]
      exact Subgroup.mem_piCoord_iff.mp hu (σ.symm j) fun hmem ↦
        hj ⟨σ.symm j, hmem, Equiv.apply_symm_apply σ j⟩
    · refine ⟨fun i ↦ (v (σ i)) ^ ((ε i)⁻¹ : ℤˣ).val, Subgroup.mem_piCoord_iff.mpr fun i hi ↦ ?_,
        funext fun j ↦ ?_⟩
      · rw [circle_zpow_intUnits_eq_one_iff]
        exact hv (σ i) fun ⟨i', hi', heq⟩ ↦ hi (σ.injective heq ▸ hi')
      · rw [signedPerm_circleTorusHom_apply, Equiv.apply_symm_apply, ← zpow_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, zpow_one]
  rw [faceSubtorus_def, faceSubtorus_def, Subgroup.map_map]
  change (Subgroup.piCoord (fun _ : ι₁ ↦ Circle) S).map
    (A.toLinearMap.circleTorusHom.comp Λ₁.circleTorusHom) = _
  rw [htor, ← Subgroup.map_map, hpi]

/-- Set-image form of `map_faceSubtorus_eq`. -/
theorem image_circleTorusEquiv_faceSubtorus {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] {σ : ι₁ ≃ ι₂}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ)
    (hA : ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1))
    (S : Set ι₁) :
    LinearMap.circleTorusEquiv A '' (faceSubtorus Λ₁ S : Set (κ₁ → Circle)) =
      (faceSubtorus Λ₂ (σ '' S) : Set (κ₂ → Circle)) := by
  have h := congrArg SetLike.coe (map_faceSubtorus_eq A ε hA S); rwa [Subgroup.coe_map] at h

private lemma activeFacetSet_image_eq {X Y ι₁ ι₂ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ : ι₁ → Set X} {F₂ : ι₂ → Set Y} (φ : X ≃ₜ Y) (σ : ι₁ ≃ ι₂)
    (hφ : ∀ i, φ '' F₁ i = F₂ (σ i)) (x : X) :
    activeFacetSet F₂ (φ x) = σ '' activeFacetSet F₁ x := by
  ext j; simp only [mem_activeFacetSet_iff, Set.mem_image]
  refine ⟨fun hj ↦ ?_, fun ⟨i, hi, hij⟩ ↦ hij ▸ hφ i ▸ Set.mem_image_of_mem φ hi⟩
  rw [← Equiv.apply_symm_apply σ j, ← hφ (σ.symm j)] at hj
  obtain ⟨x', hx', hxx'⟩ := hj
  exact ⟨σ.symm j, φ.injective hxx' ▸ hx', Equiv.apply_symm_apply σ j⟩

section EquivHomeo
variable {X Y ι₁ ι₂ κ₁ κ₂ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  {F₁ : ι₁ → Set X} {F₂ : ι₂ → Set Y}
  {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
  (φ : X ≃ₜ Y) (σ : ι₁ ≃ ι₂) (hφ : ∀ i, φ '' F₁ i = F₂ (σ i))
  (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ)
  (hA : ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1))

/-- A facet-preserving homeomorphism $\varphi : X \simeq_{\mathrm{t}} Y$ together with an
equivalence `(A, ε)` of characteristic maps induces a weakly equivariant homeomorphism
`QuasitoricManifold F₁ Λ₁ ≃ₜ QuasitoricManifold F₂ Λ₂`. -/
@[no_expose] noncomputable def quasitoricHomeomorphOfEquiv :
    QuasitoricManifold F₁ Λ₁ ≃ₜ QuasitoricManifold F₂ Λ₂ where
  toFun := Quotient.lift (fun p ↦ quasitoricMk F₂ Λ₂ (φ p.1) (LinearMap.circleTorusEquiv A p.2))
    fun ⟨x, _⟩ ⟨_, _⟩ ⟨hxy, hts⟩ ↦ quasitoricMk_eq_iff.mpr ⟨congrArg φ hxy, by
      rw [← map_inv, ← map_mul, activeFacetSet_image_eq φ σ hφ x, ← map_faceSubtorus_eq A ε hA]
      exact Subgroup.mem_map_of_mem _ hts⟩
  invFun := Quotient.lift
    (fun q ↦ quasitoricMk F₁ Λ₁ (φ.symm q.1) ((LinearMap.circleTorusEquiv A).symm q.2))
    fun ⟨x, _⟩ ⟨_, _⟩ ⟨hxy, hts⟩ ↦ quasitoricMk_eq_iff.mpr ⟨congrArg φ.symm hxy, by
      have hφ_symm : ∀ j, φ.symm '' F₂ j = F₁ (σ.symm j) := fun j ↦ by
        have h := congrArg (φ.symm '' ·) (hφ (σ.symm j))
        rw [Equiv.apply_symm_apply, ← Set.image_comp] at h; simpa [Function.comp_def] using h.symm
      have hsymm : (LinearMap.circleTorusEquiv A).symm = LinearMap.circleTorusEquiv A.symm := rfl
      rw [← map_inv, ← map_mul, activeFacetSet_image_eq φ.symm σ.symm hφ_symm x, hsymm,
        ← map_faceSubtorus_eq A.symm (fun j ↦ (ε (σ.symm j))⁻¹) (equivCharMap_symm_eq A ε hA)]
      exact Subgroup.mem_map_of_mem _ hts⟩
  left_inv p := by
    induction p using quasitoricManifold_inductionOn with | h x t =>
      change quasitoricMk F₁ Λ₁ (φ.symm (φ x))
        ((LinearMap.circleTorusEquiv A).symm (LinearMap.circleTorusEquiv A t)) = _
      rw [Homeomorph.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]
  right_inv q := by
    induction q using quasitoricManifold_inductionOn with | h y s =>
      change quasitoricMk F₂ Λ₂ (φ (φ.symm y))
        (LinearMap.circleTorusEquiv A ((LinearMap.circleTorusEquiv A).symm s)) = _
      rw [Homeomorph.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ ((continuous_quasitoricMk F₂ Λ₂).comp
    ((φ.continuous.comp continuous_fst).prodMk
      ((LinearMap.circleTorusEquiv A).continuous.comp continuous_snd)))
  continuous_invFun := continuous_quot_lift _ ((continuous_quasitoricMk F₁ Λ₁).comp
    ((φ.symm.continuous.comp continuous_fst).prodMk
      ((LinearMap.circleTorusEquiv A).symm.continuous.comp continuous_snd)))

@[simp, grind =] lemma quasitoricHomeomorphOfEquiv_mk (x : X) (t : κ₁ → Circle) :
    quasitoricHomeomorphOfEquiv φ σ hφ A ε hA (quasitoricMk F₁ Λ₁ x t) =
      quasitoricMk F₂ Λ₂ (φ x) (LinearMap.circleTorusEquiv A t) := by rfl

@[simp, grind =] lemma quasitoricHomeomorphOfEquiv_symm_mk (y : Y) (s : κ₂ → Circle) :
    (quasitoricHomeomorphOfEquiv φ σ hφ A ε hA).symm (quasitoricMk F₂ Λ₂ y s) =
      quasitoricMk F₁ Λ₁ (φ.symm y) ((LinearMap.circleTorusEquiv A).symm s) := by rfl

/-- Weak equivariance of `quasitoricHomeomorphOfEquiv` with respect to `circleTorusEquiv A`. -/
theorem quasitoricHomeomorphOfEquiv_smul (g : κ₁ → Circle) (p : QuasitoricManifold F₁ Λ₁) :
    quasitoricHomeomorphOfEquiv φ σ hφ A ε hA (g • p) =
      LinearMap.circleTorusEquiv A g • quasitoricHomeomorphOfEquiv φ σ hφ A ε hA p := by
  induction p using quasitoricManifold_inductionOn with | h x t =>
    rw [smul_quasitoricMk, quasitoricHomeomorphOfEquiv_mk, quasitoricHomeomorphOfEquiv_mk,
      smul_quasitoricMk, map_mul]

/-- Orbit compatibility of `quasitoricHomeomorphOfEquiv` with the base homeomorphism $\varphi$. -/
theorem quasitoricOrbitProj_quasitoricHomeomorphOfEquiv (p : QuasitoricManifold F₁ Λ₁) :
    quasitoricOrbitProj F₂ Λ₂ (quasitoricHomeomorphOfEquiv φ σ hφ A ε hA p) =
      φ (quasitoricOrbitProj F₁ Λ₁ p) := by
  induction p using quasitoricManifold_inductionOn with | h x t =>
    rw [quasitoricHomeomorphOfEquiv_mk, quasitoricOrbitProj_mk, quasitoricOrbitProj_mk]

end EquivHomeo
end Equivalence

/-! ### 3. Standard simplex model and homeomorphism with `TauCeti.ComplexProjectiveSpace` -/

section StandardSimplex

/-- The standard $n$-simplex carrier $\{x \in \mathbb{R}^n \mid x_j \ge 0,\; \sum_j x_j \le 1\}$. -/
def stdSimplexCarrier (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

lemma stdSimplexCarrier_def (n : ℕ) :
    stdSimplexCarrier n = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := rfl

@[simp, grind =] lemma mem_stdSimplexCarrier_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stdSimplexCarrier n ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 := Iff.rfl

/-- `stdSimplexCarrier n` is closed in `Fin n → ℝ`. -/
theorem isClosed_stdSimplexCarrier (n : ℕ) : IsClosed (stdSimplexCarrier n) := by
  have h : stdSimplexCarrier n =
      (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) ∩ {x : Fin n → ℝ | ∑ j, x j ≤ 1} := by ext x; simp
  rw [h]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)

/-- `stdSimplexCarrier n` is compact in `Fin n → ℝ`. -/
theorem isCompact_stdSimplexCarrier (n : ℕ) : IsCompact (stdSimplexCarrier n) := by
  have hsub : stdSimplexCarrier n ⊆ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    fun x ⟨h0, hsum⟩ j _ ↦
      ⟨h0 j, (Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_univ j)).trans hsum⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_stdSimplexCarrier n) hsub

/-- `stdSimplexCarrier n` is a compact topological space. -/
instance instCompactSpaceStdSimplexCarrier (n : ℕ) : CompactSpace (stdSimplexCarrier n) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplexCarrier n)

/-- The $n + 1$ facets of `stdSimplexCarrier n`: facet `j.castSucc` is $\{x_j = 0\}$ and facet
`Fin.last n` is $\{\sum_j x_j = 1\}$. -/
def stdSimplexFacet (n : ℕ) : Fin (n + 1) → Set (stdSimplexCarrier n) :=
  Fin.lastCases {x | ∑ j, x.1 j = 1} fun j ↦ {x | x.1 j = 0}

lemma stdSimplexFacet_def (n : ℕ) :
    stdSimplexFacet n = Fin.lastCases {x | ∑ j, x.1 j = 1} (fun j ↦ {x | x.1 j = 0}) := rfl

@[simp, grind =] lemma mem_stdSimplexFacet_castSucc_iff {n : ℕ} (j : Fin n)
    (x : stdSimplexCarrier n) :
    x ∈ stdSimplexFacet n j.castSucc ↔ x.1 j = 0 := by simp [stdSimplexFacet_def]

@[simp, grind =] lemma mem_stdSimplexFacet_last_iff {n : ℕ} (x : stdSimplexCarrier n) :
    x ∈ stdSimplexFacet n (Fin.last n) ↔ ∑ j, x.1 j = 1 := by simp [stdSimplexFacet_def]

/-- Every facet of `stdSimplexCarrier n` is closed. -/
theorem isClosed_stdSimplexFacet (n : ℕ) (i : Fin (n + 1)) : IsClosed (stdSimplexFacet n i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [stdSimplexFacet_def, Fin.lastCases_last]
    exact isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_subtype_val)
      continuous_const
  · simp only [stdSimplexFacet_def, Fin.lastCases_castSucc]
    exact isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- Standard characteristic map of the $n$-simplex:
$e_{j.\mathrm{castSucc}} \mapsto e_j$ and $e_{\mathrm{last}} \mapsto -\sum_j e_j$. -/
def stdSimplexCharMap (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun u j := u j.castSucc - u (Fin.last n)
  map_add' _ _ := funext fun _ ↦ by simp; ring
  map_smul' _ _ := funext fun _ ↦ by simp; ring

@[simp, grind =] lemma stdSimplexCharMap_apply (n : ℕ) (u : Fin (n + 1) → ℤ) (j : Fin n) :
    stdSimplexCharMap n u j = u j.castSucc - u (Fin.last n) := rfl

@[simp, grind =] lemma stdSimplexCharMap_classicalSingle_castSucc (n : ℕ) (j : Fin n) :
    stdSimplexCharMap n (Pi.classicalSingle j.castSucc 1) = Pi.classicalSingle j 1 := by
  ext k
  rw [stdSimplexCharMap_apply, Pi.classicalSingle_eq_of_ne (Fin.castSucc_ne_last j).symm, sub_zero]
  by_cases hkj : k = j
  · subst hkj; simp
  · rw [Pi.classicalSingle_eq_of_ne hkj,
      Pi.classicalSingle_eq_of_ne (fun h ↦ hkj (Fin.castSucc_injective n h))]

@[simp, grind =] lemma stdSimplexCharMap_classicalSingle_last (n : ℕ) :
    stdSimplexCharMap n (Pi.classicalSingle (Fin.last n) 1) = fun _ ↦ -1 := by
  ext k; rw [stdSimplexCharMap_apply, Pi.classicalSingle_eq_of_ne (Fin.castSucc_ne_last k),
    Pi.classicalSingle_eq_same, zero_sub]

/-- Explicit circle-torus homomorphism formula for `stdSimplexCharMap n`. -/
@[grind =] theorem circleTorusHom_stdSimplexCharMap_apply (n : ℕ) (u : Fin (n + 1) → Circle)
    (j : Fin n) :
    (stdSimplexCharMap n).circleTorusHom u j = u j.castSucc * (u (Fin.last n))⁻¹ := by
  rw [LinearMap.circleTorusHom_apply, Fin.prod_univ_castSucc,
    stdSimplexCharMap_classicalSingle_last, zpow_neg_one]
  congr 1
  refine (Finset.prod_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ False.elim
    (h (Finset.mem_univ j)))).trans ?_
  · rw [stdSimplexCharMap_classicalSingle_castSucc, Pi.classicalSingle_eq_of_ne hkj.symm, zpow_zero]
  · rw [stdSimplexCharMap_classicalSingle_castSucc, Pi.classicalSingle_eq_same, zpow_one]

/-- `stdSimplexCharMap n` is unimodularly split on all proper subsets `LowerSet.Iio Set.univ` of
`Fin (n + 1)`. -/
theorem isUnimodularlySplit_stdSimplexCharMap (n : ℕ) :
    (stdSimplexCharMap n).IsUnimodularlySplit (LowerSet.Iio (Set.univ : Set (Fin (n + 1)))) := by
  rw [LinearMap.isUnimodularlySplit_iff]; intro σ hσ
  have hex : ∃ k : Fin (n + 1), k ∉ σ := by
    by_contra h; push Not at h
    exact (lt_irrefl (Set.univ : Set (Fin (n + 1)))) ((Set.eq_univ_of_forall fun k ↦ h k) ▸ hσ)
  obtain ⟨k, hk⟩ := hex
  refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k hk
  · intro hlast
    refine ⟨{
        toFun := fun v i ↦ v (i.1.castPred fun h ↦ hlast (h ▸ i.2))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl },
      LinearMap.ext fun u ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.faceRestrict_apply,
      stdSimplexCharMap_apply, LinearMap.id_apply]
    rw [Fin.castSucc_castPred, LinearMap.zeroExtend_apply_mem u hi,
      LinearMap.zeroExtend_apply_notMem u hlast, sub_zero]
  · intro hk₀
    refine ⟨{
        toFun := fun v i ↦ Fin.lastCases (motive := fun _ ↦ ℤ) (-v k₀) (fun j ↦ v j - v k₀) i.1
        map_add' := fun v w ↦ funext fun ⟨i, _⟩ ↦ by
          dsimp only [Pi.add_apply]; induction i using Fin.lastCases <;> simp <;> ring
        map_smul' := fun c v ↦ funext fun ⟨i, _⟩ ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          induction i using Fin.lastCases <;> simp; ring },
      LinearMap.ext fun u ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.faceRestrict_apply,
      stdSimplexCharMap_apply, LinearMap.id_apply]
    rw [LinearMap.zeroExtend_apply_notMem u hk₀, zero_sub]
    refine Fin.lastCases (fun hli ↦ by simp [LinearMap.zeroExtend_apply_mem u hli])
      (fun j hji ↦ by simp [LinearMap.zeroExtend_apply_mem u hji]) i hi

/-- Sphere-lifting map sending `(x, t) ∈ stdSimplexCarrier n × (Fin n → Circle)` to the unit
sphere of `EuclideanSpace ℂ (Fin (n + 1))`. -/
noncomputable def stdSimplexToSphere (n : ℕ) (p : stdSimplexCarrier n × (Fin n → Circle)) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.lastCases (Real.sqrt (1 - ∑ j, p.1.1 j) : ℂ)
      fun j ↦ (Real.sqrt (p.1.1 j) : ℂ) * (p.2 j : ℂ)), by
    let v : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.lastCases (Real.sqrt (1 - ∑ j, p.1.1 j) : ℂ)
        fun j ↦ (Real.sqrt (p.1.1 j) : ℂ) * (p.2 j : ℂ))
    change v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (n + 1), ‖v i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin n, ‖v j.castSucc‖ ^ 2 = p.1.1 j := fun j ↦ by
        simp only [v, Fin.lastCases_castSucc, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (p.1.2.1 j)]
      have hlast : ‖v (Fin.last n)‖ ^ 2 = 1 - ∑ j, p.1.1 j := by
        simp only [v, Fin.lastCases_last, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr p.1.2.2)]
      rw [Finset.sum_congr rfl fun j _ ↦ hcast j, hlast, add_sub_cancel]
    rw [hsum, Real.sqrt_one]⟩

@[simp, grind =] lemma coe_stdSimplexToSphere_castSucc (n : ℕ) (x : stdSimplexCarrier n)
    (t : Fin n → Circle) (j : Fin n) :
    (stdSimplexToSphere n (x, t)).1 j.castSucc = (Real.sqrt (x.1 j) : ℂ) * (t j : ℂ) := by
  simp [stdSimplexToSphere]

@[simp, grind =] lemma coe_stdSimplexToSphere_last (n : ℕ) (x : stdSimplexCarrier n)
    (t : Fin n → Circle) :
    (stdSimplexToSphere n (x, t)).1 (Fin.last n) = (Real.sqrt (1 - ∑ j, x.1 j) : ℂ) := by
  simp [stdSimplexToSphere]

private theorem continuous_stdSimplexToSphere (n : ℕ) : Continuous (stdSimplexToSphere n) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp
    (continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)) _
  · simp only [Fin.lastCases_last]
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))))
  · simp only [Fin.lastCases_castSucc]
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))).mul
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

private lemma stdSimplexToSphere_mk_eq_iff (n : ℕ) (x y : stdSimplexCarrier n)
    (t s : Fin n → Circle) :
    TauCeti.ComplexProjectiveSpace.mk n (stdSimplexToSphere n (x, t)) =
        TauCeti.ComplexProjectiveSpace.mk n (stdSimplexToSphere n (y, s)) ↔
      quasitoricMk (stdSimplexFacet n) (stdSimplexCharMap n) x t =
        quasitoricMk (stdSimplexFacet n) (stdSimplexCharMap n) y s := by
  rw [TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff, quasitoricMk_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hc_coord : ∀ i : Fin (n + 1),
        (c : ℂ) * (stdSimplexToSphere n (y, s)).1 i = (stdSimplexToSphere n (x, t)).1 i :=
      fun i ↦ congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ v.1 i) hc
    have hxy : x = y := Subtype.ext <| funext fun j ↦ by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hc_coord j.castSucc)
      have hc1 : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
      simp only [coe_stdSimplexToSphere_castSucc, norm_mul, hc1, one_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (x.2.1 j),
        Real.sq_sqrt (y.2.1 j)] at h
      exact h.symm
    subst hxy; refine ⟨rfl, ?_⟩
    let c' : Circle := ⟨c.1, c.2⟩
    have hlast_eq : ∑ j, x.1 j ≠ 1 → c' = 1 := fun hne ↦ by
      have hrt : (Real.sqrt (1 - ∑ j, x.1 j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (sub_pos.mpr (lt_of_le_of_ne x.2.2 hne)))
      have h0 := hc_coord (Fin.last n)
      rw [coe_stdSimplexToSphere_last, coe_stdSimplexToSphere_last] at h0
      exact Circle.coe_injective (mul_right_cancel₀ hrt (by simpa [c'] using h0))
    have hcast_eq : ∀ j : Fin n, x.1 j ≠ 0 → t j * (s j)⁻¹ = c' := fun j hne ↦ by
      have hrt : (Real.sqrt (x.1 j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (x.2.1 j) (Ne.symm hne)))
      have h0 := hc_coord j.castSucc
      rw [coe_stdSimplexToSphere_castSucc, coe_stdSimplexToSphere_castSucc] at h0
      have h1 : (Real.sqrt (x.1 j) : ℂ) * ((c' : ℂ) * (s j : ℂ)) =
          (Real.sqrt (x.1 j) : ℂ) * (t j : ℂ) := by simpa [c', mul_assoc, mul_left_comm] using h0
      have hcs : c' * s j = t j := Circle.coe_injective (mul_left_cancel₀ hrt h1)
      rw [← hcs, mul_inv_cancel_right]
    rw [mem_faceSubtorus_iff]
    refine ⟨Fin.lastCases c'⁻¹ (fun j ↦ t j * (s j)⁻¹ * c'⁻¹),
      Subgroup.mem_piCoord_iff.mpr fun i hi ↦ Fin.lastCases
        (fun hni ↦ by simp [hlast_eq (by simpa [mem_activeFacetSet_iff] using hni)])
        (fun j hni ↦ by simp [hcast_eq j (by simpa [mem_activeFacetSet_iff] using hni)]) i hi,
      funext fun j ↦ by
        rw [circleTorusHom_stdSimplexCharMap_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          inv_inv, mul_assoc, inv_mul_cancel, mul_one]; rfl⟩
  · rintro ⟨rfl, hts⟩
    obtain ⟨u, hu_coord, hu_eq⟩ := mem_faceSubtorus_iff.mp hts
    let c : Metric.sphere (0 : ℂ) 1 := ⟨((u (Fin.last n))⁻¹ : Circle), ((u (Fin.last n))⁻¹).2⟩
    refine ⟨c, Subtype.ext (PiLp.ext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)⟩
    · change (c : ℂ) * (stdSimplexToSphere n (x, s)).1 (Fin.last n) =
        (stdSimplexToSphere n (x, t)).1 (Fin.last n)
      rw [coe_stdSimplexToSphere_last, coe_stdSimplexToSphere_last]
      by_cases hsum : ∑ j, x.1 j = 1
      · simp [hsum]
      · have hu1 : u (Fin.last n) = 1 :=
          Subgroup.mem_piCoord_iff.mp hu_coord (Fin.last n) (by simpa [mem_activeFacetSet_iff])
        simp [c, hu1]
    · change (c : ℂ) * (stdSimplexToSphere n (x, s)).1 j.castSucc =
        (stdSimplexToSphere n (x, t)).1 j.castSucc
      rw [coe_stdSimplexToSphere_castSucc, coe_stdSimplexToSphere_castSucc]
      by_cases hxj : x.1 j = 0
      · simp [hxj]
      · have huj : u j.castSucc = 1 :=
          Subgroup.mem_piCoord_iff.mp hu_coord j.castSucc (by simpa [mem_activeFacetSet_iff])
        have hj_eq := congrFun hu_eq j
        rw [circleTorusHom_stdSimplexCharMap_apply, huj, one_mul] at hj_eq
        have hcs : ((u (Fin.last n))⁻¹ : Circle) * s j = t j := by
          rw [hj_eq]; exact inv_mul_cancel_right (t j) (s j)
        calc (c : ℂ) * ((Real.sqrt (x.1 j) : ℂ) * (s j : ℂ))
            = (Real.sqrt (x.1 j) : ℂ) * (((u (Fin.last n))⁻¹ * s j : Circle) : ℂ) := by
                simp only [c, Circle.coe_mul]; ring
          _ = (Real.sqrt (x.1 j) : ℂ) * (t j : ℂ) := by rw [hcs]

private noncomputable def complexPhase (z : ℂ) : Circle :=
  if hz : z = 0 then 1
  else ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

private lemma norm_mul_complexPhase (z : ℂ) : (‖z‖ : ℂ) * (complexPhase z : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPhase, hz, ↓reduceDIte]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private noncomputable def stdSimplexToCP (n : ℕ) :
    QuasitoricManifold (stdSimplexFacet n) (stdSimplexCharMap n) →
      TauCeti.ComplexProjectiveSpace n :=
  Quotient.lift (fun p ↦ TauCeti.ComplexProjectiveSpace.mk n (stdSimplexToSphere n p))
    fun ⟨x, t⟩ ⟨y, s⟩ h ↦ (stdSimplexToSphere_mk_eq_iff n x y t s).mpr (Quotient.sound h)

private theorem bijective_stdSimplexToCP (n : ℕ) : Function.Bijective (stdSimplexToCP n) := by
  refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
  · induction p using quasitoricManifold_inductionOn with | h x t => ?_
    induction q using quasitoricManifold_inductionOn with | h y s => ?_
    exact (stdSimplexToSphere_mk_eq_iff n x y t s).mp hpq
  · induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
    have hw_sum : ∑ i : Fin (n + 1), ‖w.1 i‖ ^ 2 = 1 := by
      have h2 := congrArg (· ^ 2) ((EuclideanSpace.norm_eq w.1).symm.trans
        (mem_sphere_zero_iff_norm.mp w.2))
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖w.1 i‖)] using h2
    rw [Fin.sum_univ_castSucc] at hw_sum
    let x : stdSimplexCarrier n := ⟨fun j ↦ ‖w.1 j.castSucc‖ ^ 2, fun _ ↦ sq_nonneg _,
      by linarith [sq_nonneg ‖w.1 (Fin.last n)‖]⟩
    let c : Circle := (complexPhase (w.1 (Fin.last n)))⁻¹
    let t : Fin n → Circle := fun j ↦ c * complexPhase (w.1 j.castSucc)
    refine ⟨quasitoricMk (stdSimplexFacet n) (stdSimplexCharMap n) x t, ?_⟩
    change TauCeti.ComplexProjectiveSpace.mk n (stdSimplexToSphere n (x, t)) =
      TauCeti.ComplexProjectiveSpace.mk n w
    rw [TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
    refine ⟨⟨c.1, c.2⟩, Subtype.ext (PiLp.ext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)⟩
    · change (c : ℂ) * w.1 (Fin.last n) = (stdSimplexToSphere n (x, t)).1 (Fin.last n)
      rw [coe_stdSimplexToSphere_last]
      have h1sub : 1 - ∑ j, x.1 j = ‖w.1 (Fin.last n)‖ ^ 2 := by dsimp [x]; linarith
      rw [h1sub, Real.sqrt_sq (norm_nonneg _)]
      have hinv : (c : ℂ) * (complexPhase (w.1 (Fin.last n)) : ℂ) = 1 := by
        rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      calc (c : ℂ) * w.1 (Fin.last n)
          = (c : ℂ) * ((‖w.1 (Fin.last n)‖ : ℂ) * (complexPhase (w.1 (Fin.last n)) : ℂ)) := by
              rw [norm_mul_complexPhase]
        _ = (‖w.1 (Fin.last n)‖ : ℂ) * ((c : ℂ) * (complexPhase (w.1 (Fin.last n)) : ℂ)) := by ring
        _ = (‖w.1 (Fin.last n)‖ : ℂ) := by rw [hinv, mul_one]
    · change (c : ℂ) * w.1 j.castSucc = (stdSimplexToSphere n (x, t)).1 j.castSucc
      rw [coe_stdSimplexToSphere_castSucc]
      simp only [x, t, Real.sqrt_sq (norm_nonneg _), Circle.coe_mul]
      rw [← mul_assoc, mul_comm (‖w.1 j.castSucc‖ : ℂ) (c : ℂ), mul_assoc, norm_mul_complexPhase]

/-- Homeomorphism identifying the standard $n$-simplex quasitoric manifold with complex projective
space `TauCeti.ComplexProjectiveSpace n`. -/
@[no_expose] noncomputable def stdSimplexQuasitoricHomeomorph (n : ℕ) :
    QuasitoricManifold (stdSimplexFacet n) (stdSimplexCharMap n) ≃ₜ
      TauCeti.ComplexProjectiveSpace n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (stdSimplexToCP n) (bijective_stdSimplexToCP n))
    (continuous_quot_lift _ ((TauCeti.ComplexProjectiveSpace.continuous_mk n).comp
      (continuous_stdSimplexToSphere n)))

@[simp, grind =] lemma stdSimplexQuasitoricHomeomorph_mk (n : ℕ) (x : stdSimplexCarrier n)
    (t : Fin n → Circle) :
    stdSimplexQuasitoricHomeomorph n (quasitoricMk (stdSimplexFacet n) (stdSimplexCharMap n) x t) =
      TauCeti.ComplexProjectiveSpace.mk n (stdSimplexToSphere n (x, t)) := by rfl

end StandardSimplex

/-! ### 4. Finite product decompositions and products of complex projective spaces -/

section Products
variable {α : Type*} {X ι κ : α → Type*}

/-- Product facet family on `∀ a, X a` indexed by `Σ a, ι a`: facet `⟨a, i⟩` cuts out
`{x | x a ∈ F a i}`. -/
def piFacet (F : ∀ a, ι a → Set (X a)) : (Σ a, ι a) → Set (∀ a, X a) :=
  fun p ↦ {x | x p.1 ∈ F p.1 p.2}

lemma piFacet_def (F : ∀ a, ι a → Set (X a)) (p : Σ a, ι a) :
    piFacet F p = {x | x p.1 ∈ F p.1 p.2} := rfl

@[simp, grind =] lemma mem_piFacet_iff {F : ∀ a, ι a → Set (X a)} {p : Σ a, ι a} {x : ∀ a, X a} :
    x ∈ piFacet F p ↔ x p.1 ∈ F p.1 p.2 := Iff.rfl

@[grind =] lemma mem_activeFacetSet_piFacet_iff {F : ∀ a, ι a → Set (X a)} {x : ∀ a, X a}
    {p : Σ a, ι a} :
    p ∈ activeFacetSet (piFacet F) x ↔ p.2 ∈ activeFacetSet (F p.1) (x p.1) := Iff.rfl

/-- Every product facet `piFacet F p` is closed when each factor facet is closed. -/
theorem isClosed_piFacet [∀ a, TopologicalSpace (X a)] {F : ∀ a, ι a → Set (X a)}
    (hF : ∀ a i, IsClosed (F a i)) (p : Σ a, ι a) : IsClosed (piFacet F p) :=
  (hF p.1 p.2).preimage (continuous_apply p.1)

/-- Block-diagonal characteristic map on `Σ a, ι a` induced by a family `Λ a`. -/
def piCharMap (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)) :
    ((Σ a, ι a) → ℤ) →ₗ[ℤ] ((Σ a, κ a) → ℤ) where
  toFun u q := Λ q.1 (fun i ↦ u ⟨q.1, i⟩) q.2
  map_add' u v := funext fun q ↦ by
    have h : (fun i ↦ (u + v) ⟨q.1, i⟩) = (fun i ↦ u ⟨q.1, i⟩) + (fun i ↦ v ⟨q.1, i⟩) := rfl
    rw [h, map_add, Pi.add_apply]; rfl
  map_smul' c u := funext fun q ↦ by
    have h : (fun i ↦ (c • u) ⟨q.1, i⟩) = c • (fun i ↦ u ⟨q.1, i⟩) := rfl
    rw [h, map_smul, Pi.smul_apply, RingHom.id_apply]; rfl

@[simp, grind =] lemma piCharMap_apply (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ))
    (u : (Σ a, ι a) → ℤ) (q : Σ a, κ a) :
    piCharMap Λ u q = Λ q.1 (fun i ↦ u ⟨q.1, i⟩) q.2 := rfl

@[grind =] lemma piCharMap_classicalSingle_same (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ))
    (a : α) (i : ι a) (k : κ a) :
    piCharMap Λ (Pi.classicalSingle ⟨a, i⟩ 1) ⟨a, k⟩ = Λ a (Pi.classicalSingle i 1) k := by
  rw [piCharMap_apply]
  refine congrArg (fun v ↦ Λ a v k) (funext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.classicalSingle_eq_of_ne hji,
      Pi.classicalSingle_eq_of_ne (fun h ↦ hji (eq_of_heq (Sigma.mk.inj h).2))]

@[grind =] lemma piCharMap_classicalSingle_of_ne (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ))
    {a b : α} (hab : b ≠ a) (i : ι a) (k : κ b) :
    piCharMap Λ (Pi.classicalSingle ⟨a, i⟩ 1) ⟨b, k⟩ = 0 := by
  rw [piCharMap_apply]
  have h0 : (fun j : ι b ↦ Pi.classicalSingle (α := ℤ) (⟨a, i⟩ : Σ c, ι c) 1 ⟨b, j⟩) = 0 :=
    funext fun j ↦ Pi.classicalSingle_eq_of_ne
      (fun h : (⟨b, j⟩ : Σ c, ι c) = ⟨a, i⟩ ↦ hab (congrArg Sigma.fst h)) 1
  rw [h0, map_zero, Pi.zero_apply]

/-- Circle-torus homomorphism of `piCharMap Λ` splits blockwise. -/
@[grind =] theorem circleTorusHom_piCharMap_apply [Fintype α] [∀ a, Fintype (ι a)]
    (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)) (u : (Σ a, ι a) → Circle) (q : Σ a, κ a) :
    (piCharMap Λ).circleTorusHom u q = (Λ q.1).circleTorusHom (fun i ↦ u ⟨q.1, i⟩) q.2 := by
  classical
  rw [LinearMap.circleTorusHom_apply, LinearMap.circleTorusHom_apply, Fintype.prod_sigma]
  refine (Finset.prod_eq_single q.1 (fun b _ hba ↦ Finset.prod_eq_one fun i _ ↦ by
      rw [piCharMap_classicalSingle_of_ne Λ (Ne.symm hba) i q.2, zpow_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ q.1)))).trans
    (Finset.prod_congr rfl fun i _ ↦ by rw [piCharMap_classicalSingle_same])

/-- Face subtorus membership for `piCharMap Λ` decomposes componentwise. -/
theorem mem_faceSubtorus_piCharMap_iff [Fintype α] [∀ a, Fintype (ι a)]
    {Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)} {S : Set (Σ a, ι a)} {t : (Σ a, κ a) → Circle} :
    t ∈ faceSubtorus (piCharMap Λ) S ↔
      ∀ a, (fun k ↦ t ⟨a, k⟩) ∈ faceSubtorus (Λ a) {i | ⟨a, i⟩ ∈ S} := by
  rw [mem_faceSubtorus_iff]; constructor
  · rintro ⟨u, hu, rfl⟩ a; rw [mem_faceSubtorus_iff]
    exact ⟨fun i ↦ u ⟨a, i⟩, Subgroup.mem_piCoord_iff.mpr fun i hi ↦
      Subgroup.mem_piCoord_iff.mp hu ⟨a, i⟩ hi,
      funext fun k ↦ (circleTorusHom_piCharMap_apply Λ u ⟨a, k⟩).symm⟩
  · intro h
    have hex : ∀ a, ∃ u : ι a → Circle,
        u ∈ Subgroup.piCoord (fun _ : ι a ↦ Circle) {i | ⟨a, i⟩ ∈ S} ∧
          (Λ a).circleTorusHom u = fun k ↦ t ⟨a, k⟩ := fun a ↦ mem_faceSubtorus_iff.mp (h a)
    choose u hu_coord hu_eq using hex
    refine ⟨fun p ↦ u p.1 p.2, Subgroup.mem_piCoord_iff.mpr fun ⟨a, i⟩ hi ↦
      Subgroup.mem_piCoord_iff.mp (hu_coord a) i hi, funext fun ⟨a, k⟩ ↦ ?_⟩
    rw [circleTorusHom_piCharMap_apply]; exact congrFun (hu_eq a) k

private noncomputable def quasitoricPiToFun [Fintype α] [∀ a, Fintype (ι a)]
    (F : ∀ a, ι a → Set (X a)) (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)) :
    QuasitoricManifold (piFacet F) (piCharMap Λ) → ∀ a, QuasitoricManifold (F a) (Λ a) :=
  Quotient.lift (fun p a ↦ quasitoricMk (F a) (Λ a) (p.1 a) (fun k ↦ p.2 ⟨a, k⟩))
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hxy, hts⟩ ↦ funext fun a ↦
      quasitoricMk_eq_iff.mpr ⟨congrFun hxy a, mem_faceSubtorus_piCharMap_iff.mp hts a⟩

private theorem bijective_quasitoricPiToFun [Fintype α] [∀ a, Fintype (ι a)]
    (F : ∀ a, ι a → Set (X a)) (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)) :
    Function.Bijective (quasitoricPiToFun F Λ) := by
  refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
  · induction p using quasitoricManifold_inductionOn with | h x t => ?_
    induction q using quasitoricManifold_inductionOn with | h y s => ?_
    have hcoord : ∀ a, x a = y a ∧
        (fun k ↦ (t * s⁻¹) ⟨a, k⟩) ∈ faceSubtorus (Λ a) (activeFacetSet (F a) (x a)) :=
      fun a ↦ quasitoricMk_eq_iff.mp (congrFun hpq a)
    exact quasitoricMk_eq_iff.mpr ⟨funext fun a ↦ (hcoord a).1,
      mem_faceSubtorus_piCharMap_iff.mpr fun a ↦ (hcoord a).2⟩
  · have hex : ∀ a, ∃ p : X a × (κ a → Circle), quasitoricMk (F a) (Λ a) p.1 p.2 = q a :=
      fun a ↦ quasitoricMk_surjective (F a) (Λ a) (q a)
    choose p hp using hex
    exact ⟨quasitoricMk (piFacet F) (piCharMap Λ) (fun a ↦ (p a).1) (fun r ↦ (p r.1).2 r.2),
      funext fun a ↦ hp a⟩

/-- Finite product homeomorphism identifying `QuasitoricManifold (piFacet F) (piCharMap Λ)` with
the product `∀ a, QuasitoricManifold (F a) (Λ a)` over compact Hausdorff spaces with closed
facets. -/
@[no_expose] noncomputable def quasitoricPiHomeomorph [Fintype α] [∀ a, Fintype (ι a)]
    [∀ a, TopologicalSpace (X a)] [∀ a, CompactSpace (X a)] [∀ a, T2Space (X a)]
    {F : ∀ a, ι a → Set (X a)} (hF : ∀ a i, IsClosed (F a i))
    (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ)) :
    QuasitoricManifold (piFacet F) (piCharMap Λ) ≃ₜ ∀ a, QuasitoricManifold (F a) (Λ a) :=
  let _ : ∀ a, T2Space (QuasitoricManifold (F a) (Λ a)) :=
    fun a ↦ t2Space_quasitoricManifold (hF a) (Λ a)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (quasitoricPiToFun F Λ) (bijective_quasitoricPiToFun F Λ))
    (continuous_quot_lift _ (continuous_pi fun a ↦ (continuous_quasitoricMk (F a) (Λ a)).comp
      (Continuous.prodMk ((continuous_apply a).comp continuous_fst)
        (continuous_pi fun k ↦ (continuous_apply (⟨a, k⟩ : Σ b, κ b)).comp continuous_snd))))

@[simp, grind =] lemma quasitoricPiHomeomorph_mk [Fintype α] [∀ a, Fintype (ι a)]
    [∀ a, TopologicalSpace (X a)] [∀ a, CompactSpace (X a)] [∀ a, T2Space (X a)]
    {F : ∀ a, ι a → Set (X a)} (hF : ∀ a i, IsClosed (F a i))
    (Λ : ∀ a, (ι a → ℤ) →ₗ[ℤ] (κ a → ℤ))
    (x : ∀ a, X a) (t : (Σ a, κ a) → Circle) (a : α) :
    quasitoricPiHomeomorph hF Λ (quasitoricMk (piFacet F) (piCharMap Λ) x t) a =
      quasitoricMk (F a) (Λ a) (x a) (fun k ↦ t ⟨a, k⟩) := by rfl

/-- Product-of-simplices quasitoric manifold is homeomorphic to the product of complex projective
spaces $\prod_{i=1}^h \mathbb{C}P^{n_i}$. -/
noncomputable def prodSimplexQuasitoricHomeomorph {h : ℕ} (n : Fin h → ℕ) :
    QuasitoricManifold (piFacet fun i ↦ stdSimplexFacet (n i))
        (piCharMap fun i ↦ stdSimplexCharMap (n i)) ≃ₜ
      ∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i) :=
  (quasitoricPiHomeomorph (fun i ↦ isClosed_stdSimplexFacet (n i))
    (fun i ↦ stdSimplexCharMap (n i))).trans
    (Homeomorph.piCongrRight fun i ↦ stdSimplexQuasitoricHomeomorph (n i))

lemma prodSimplexQuasitoricHomeomorph_def {h : ℕ} (n : Fin h → ℕ) :
    prodSimplexQuasitoricHomeomorph n =
      (quasitoricPiHomeomorph (fun i ↦ isClosed_stdSimplexFacet (n i))
        (fun i ↦ stdSimplexCharMap (n i))).trans
        (Homeomorph.piCongrRight fun i ↦ stdSimplexQuasitoricHomeomorph (n i)) := rfl

@[simp, grind =] lemma prodSimplexQuasitoricHomeomorph_mk {h : ℕ} (n : Fin h → ℕ)
    (x : ∀ i : Fin h, stdSimplexCarrier (n i)) (t : (Σ i : Fin h, Fin (n i)) → Circle)
    (i : Fin h) :
    prodSimplexQuasitoricHomeomorph n
      (quasitoricMk (piFacet fun i ↦ stdSimplexFacet (n i))
        (piCharMap fun i ↦ stdSimplexCharMap (n i)) x t) i =
      stdSimplexQuasitoricHomeomorph (n i)
        (quasitoricMk (stdSimplexFacet (n i)) (stdSimplexCharMap (n i))
          (x i) (fun k ↦ t ⟨i, k⟩)) := by
  rw [prodSimplexQuasitoricHomeomorph_def, Homeomorph.trans_apply,
    Homeomorph.piCongrRight_apply, quasitoricPiHomeomorph_mk]

end Products

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- For $n = 2$, `stdSimplexCharMap 2` coincides with `TopologicalSpace.cp2StdCharMap`. -/
theorem stdSimplexCharMap_two_eq_cp2StdCharMap : stdSimplexCharMap 2 = cp2StdCharMap := by
  ext u j; fin_cases j <;> simp

/-- For every $n \ge 1$, the standard simplex quasitoric manifold ($\simeq \mathbb{C}P^n$) is
`Nontrivial`. -/
instance instNontrivialQuasitoricStdSimplex (n : ℕ) :
    Nontrivial (QuasitoricManifold (stdSimplexFacet (n + 1)) (stdSimplexCharMap (n + 1))) := by
  let x₀ : stdSimplexCarrier (n + 1) := ⟨0, fun _ ↦ le_rfl, by simp⟩
  let x₁ : stdSimplexCarrier (n + 1) :=
    ⟨Pi.single (0 : Fin (n + 1)) (1 : ℝ), fun j ↦ by by_cases hj : j = 0 <;> simp [hj], by simp⟩
  refine ⟨quasitoricMk _ _ x₀ 1, quasitoricMk _ _ x₁ 1, fun h ↦ ?_⟩
  have hx := congrArg (fun p ↦ (quasitoricOrbitProj _ _ p).1 0) h; simp [x₀, x₁] at hx

/-- Positive non-vacuity witness for `IsEquivCharMap` on `Fin 2`: the standard `1`-simplex
characteristic map is self-equivalent. -/
theorem exists_isEquivCharMap_fin_two :
    ∃ Λ₁ Λ₂ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ), IsEquivCharMap (Equiv.refl (Fin 2)) Λ₁ Λ₂ :=
  ⟨stdSimplexCharMap 1, stdSimplexCharMap 1, IsEquivCharMap.refl _⟩

/-- Negative non-tautology witness for `IsEquivCharMap` on `Fin 2`: `stdSimplexCharMap 1` is not
equivalent to the zero characteristic map. -/
theorem exists_not_isEquivCharMap_fin_two :
    ∃ Λ₁ Λ₂ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ), ¬ IsEquivCharMap (Equiv.refl (Fin 2)) Λ₁ Λ₂ := by
  refine ⟨stdSimplexCharMap 1, 0, fun ⟨A, ε, hA⟩ ↦ ?_⟩
  have h0 := hA 0; rw [LinearMap.zero_apply, smul_zero] at h0
  have hval := congrFun (A.injective (h0.trans (map_zero A).symm)) 0
  rw [stdSimplexCharMap_apply, Pi.zero_apply] at hval
  have h00 : Pi.classicalSingle (α := ℤ) (0 : Fin 2) 1 (0 : Fin 1).castSucc = 1 :=
    Pi.classicalSingle_eq_same (0 : Fin 2) 1
  have h01 : Pi.classicalSingle (α := ℤ) (0 : Fin 2) 1 (Fin.last 1) = 0 :=
    Pi.classicalSingle_eq_of_ne (by decide : Fin.last 1 ≠ (0 : Fin 2)) 1
  rw [h00, h01] at hval; omega

end Witnesses
end TopologicalSpace
