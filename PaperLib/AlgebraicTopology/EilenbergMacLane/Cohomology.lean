module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Contractible
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.Topology.CWComplex.Classical.Circle

/-!
# Cohomology, Fundamental Classes, and Group Cohomology of Eilenberg--Mac Lane Spaces

This module develops the homological and cohomological theory of $(n - 1)$-connected spaces,
Eilenberg--Mac Lane spaces $K(A, m + 2)$ in degrees $m + 2 \ge 2$, and aspherical CW complexes and
$K(G, 1)$ spaces of CW type in degree $1$.

## Main declarations

- `IsEilenbergMacLaneSpace.isZero_singularHomology_of_subsingleton_homotopyGroup`,
  `IsEilenbergMacLaneSpace.isZero_singularCohomology_of_subsingleton_homotopyGroup`,
  `IsEilenbergMacLaneSpace.isZero_singularHomology_of_lt`,
  `IsEilenbergMacLaneSpace.isZero_singularCohomology_of_lt`:
  sub-critical singular homology and cohomology vanishing below degree $n$ without CW hypotheses.
- `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv`,
  `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv_naturality`,
  `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv_coefficient_naturality`,
  `IsEilenbergMacLaneSpace.cohomologyAddEquiv`,
  `IsEilenbergMacLaneSpace.cohomologyAddEquiv_coefficient_naturality`,
  `IsEilenbergMacLaneSpace.cohomologyAddEquiv_change_equiv`:
  critical-degree Kronecker--Hurewicz cohomology isomorphisms and naturality in maps, coefficients,
  and homotopy-group identifications.
- `IsEilenbergMacLaneSpace.tautologicalFundamentalClass`,
  `IsEilenbergMacLaneSpace.fundamentalCohomologyClass`,
  `IsEilenbergMacLaneSpace.eq_fundamentalCohomologyClass_iff`,
  `IsEilenbergMacLaneSpace.existsUnique_pushforward_fundamentalCohomologyClass_eq`,
  `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv_pullback_fundamentalCohomologyClass`,
  `IsEilenbergMacLaneSpace.singularCohomologyMap_fundamentalCohomologyClass_eq_iff`:
  tautological and $K(A, m + 2)$ fundamental cohomology classes, uniqueness, universal coefficient
  pushforward generation, and pointed pullback compatibility.
- `IsAspherical.singularCohomologyIsoGroupCohomology`,
  `IsAspherical.singularCohomologyIsoGroupCohomology_hom_naturality`,
  `IsAspherical.singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom`,
  `IsAspherical.singularHomologyIsoGroupHomology`,
  `IsEilenbergMacLaneSpaceOne.nonempty_singularCohomologyIsoGroupCohomology`,
  `IsEilenbergMacLaneSpaceOne.nonempty_singularHomologyIsoGroupHomology`:
  group cohomology and homology comparisons for aspherical CW covers and CW-type $K(G, 1)$ spaces.
- `IsEilenbergMacLaneSpace.fundamentalCohomologyClass_ne_zero`,
  `IsEilenbergMacLaneSpace.nontrivial_singularCohomology_critical`,
  `IsEilenbergMacLaneSpace.exists_isEilenbergMacLaneSpace_int_cohomology_witness`,
  `IsEilenbergMacLaneSpace.nonempty_addCircle_singularCohomologyIsoGroupCohomology`,
  `IsEilenbergMacLaneSpace.nonempty_circle_singularCohomologyIsoGroupCohomology`,
  `IsEilenbergMacLaneSpace.nonempty_circle_singularHomologyIsoGroupHomology`:
  nontrivial witnesses on $K(\mathbb{Z}, m + 2)$, $\mathbb{R}/p\mathbb{Z}$, and $S^1$.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology TauCeti
open scoped Topology.Homotopy

universe u v

namespace IsEilenbergMacLaneSpace

/-! ### Sub-critical singular homology and cohomology vanishing -/

section SubcriticalVanishing

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {x : X} [PathConnectedSpace X]

/-- **Sub-critical singular homology vanishing**: if $X$ is path-connected and $\pi_j(X, x)$ is
trivial for every $0 < j < n$, then for every ring $k$ and every $0 < j < n$, the singular
homology module $H_j(X; k)$ is zero. -/
theorem isZero_singularHomology_of_subsingleton_homotopyGroup
    (hX : ∀ j, j ≠ 0 → j < n → Subsingleton (π_ j X x)) (k : Type u) [Ring k] {j : ℕ}
    (hj0 : 0 < j) (hjn : j < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) := by
  refine isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (x := x) (fun i hi ↦ ?_)
    k hj0.ne' hjn
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
  · exact hX i hi0 hi

/-- **Sub-critical singular cohomology vanishing**: if $X$ is path-connected and $\pi_j(X, x)$ is
trivial for every $0 < j < n$, then for every commutative ring $k$, every $k$-module $M$, and
every $0 < j < n$, the singular cohomology module $H^j(X; M)$ is zero. -/
theorem isZero_singularCohomology_of_subsingleton_homotopyGroup
    (hX : ∀ j, j ≠ 0 → j < n → Subsingleton (π_ j X x))
    (k : Type u) [CommRing k] (M : ModuleCat.{u} k) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    IsZero ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M j) := by
  have hproj : ∀ i < j, Projective
      (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := fun i hi ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _)
    · exact (isZero_singularHomology_of_subsingleton_homotopyGroup hX k
        (Nat.pos_of_ne_zero hi0) (hi.trans hjn)).projective
  have hbij := (TopCat.of X).singularKronecker_bijective_of_projective_homology_lt M j hproj
  have hzero := isZero_singularHomology_of_subsingleton_homotopyGroup hX k hj0 hjn
  have : Subsingleton ((((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) ⟶ M) := ⟨hzero.eq_of_src⟩
  have := hbij.1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end SubcriticalVanishing

section SubcriticalVanishingEM

variable {G : Type v} [Group G] {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x : X}

/-- **Sub-critical singular homology vanishing for $K(G, n)$ spaces**: for every ring $k$ and
every $0 < j < n$, a based space $(X, x)$ of type $K(G, n)$ has $H_j(X; k) = 0$. -/
theorem isZero_singularHomology_of_lt (h : IsEilenbergMacLaneSpace G n X x)
    (k : Type u) [Ring k] {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) := by
  have := h.pathConnectedSpace
  exact isZero_singularHomology_of_subsingleton_homotopyGroup
    (fun i _ hin ↦ h.subsingleton_homotopyGroup hin.ne) k hj0 hjn

/-- **Sub-critical singular cohomology vanishing for $K(G, n)$ spaces**: for every commutative
ring $k$, every $k$-module $M$, and every $0 < j < n$, a based space $(X, x)$ of type $K(G, n)$
has $H^j(X; M) = 0$. -/
theorem isZero_singularCohomology_of_lt (h : IsEilenbergMacLaneSpace G n X x)
    (k : Type u) [CommRing k] (M : ModuleCat.{u} k) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    IsZero ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M j) := by
  have := h.pathConnectedSpace
  exact isZero_singularCohomology_of_subsingleton_homotopyGroup
    (fun i _ hin ↦ h.subsingleton_homotopyGroup hin.ne) k M hj0 hjn

end SubcriticalVanishingEM

/-! ### Critical-degree Kronecker--Hurewicz cohomology isomorphism -/

section HurewiczCohomology

variable {m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private lemma projective_singularHomology_int_lt (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) :
    ∀ j < m + 2, Projective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) := fun j hj ↦ by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  · exact (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup hX ℤ hj0 hj).projective

private lemma singularKronecker_bijective_int (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M] :
    Function.Bijective ((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ)
      (M := ModuleCat.of ℤ M) ℤ (m + 2)) := by
  rw [TopCat.singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt (m + 2)
    (projective_singularHomology_int_lt hX)

private def hurewiczCohomologyHom (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M] :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (m + 2) →+
      (Additive (π_ (m + 2) X x) →+ M) where
  toFun α :=
    ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom.toAddMonoidHom.comp
      (HomotopyGroup.hurewiczAddEquiv hX).toAddMonoidHom
  map_zero' := AddMonoidHom.ext fun γ ↦ by simp
  map_add' α β := AddMonoidHom.ext fun γ ↦ by simp

private lemma hurewiczCohomologyHom_apply (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    hurewiczCohomologyHom hX M α =
      ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom.toAddMonoidHom.comp
        (HomotopyGroup.hurewiczAddEquiv hX).toAddMonoidHom :=
  (rfl)

/-- **Critical-degree Kronecker--Hurewicz cohomology isomorphism**: for any based space $(X, x)$
with $\pi_j(X, x)$ trivial for all $0 \le j < m + 2$ and any abelian group $M$, precomposing the
integral Kronecker isomorphism $\kappa_{m+2}$ with the Hurewicz isomorphism
$h_{X, x} \colon \pi_{m+2}(X, x) \xrightarrow{\sim} H_{m+2}(X; \mathbb{Z})$ defines a canonical
additive group isomorphism
$H^{m+2}(X; M) \simeq_+ \mathrm{Hom}_{\mathbb{Z}}(\pi_{m+2}(X, x), M)$. -/
def hurewiczCohomologyAddEquiv (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M] :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (m + 2) ≃+
      (Additive (π_ (m + 2) X x) →+ M) :=
  AddEquiv.ofBijective (hurewiczCohomologyHom hX M) (by
    have hK := singularKronecker_bijective_int hX M
    refine ⟨fun α β hαβ ↦ ?_, fun φ ↦ ?_⟩
    · refine hK.1 (ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_))
      obtain ⟨γ, rfl⟩ := (HomotopyGroup.hurewiczAddEquiv hX).surjective c
      have hγ := DFunLike.congr_fun hαβ γ
      rwa [hurewiczCohomologyHom_apply, hurewiczCohomologyHom_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
        AddEquiv.coe_toAddMonoidHom] at hγ
    · let eH : Additive (π_ (m + 2) X x) ≃+
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X) := HomotopyGroup.hurewiczAddEquiv hX
      let fAdd :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X)) →+ ModuleCat.of ℤ M :=
        φ.comp eH.symm.toAddMonoidHom
      let fLin :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X)) →ₗ[ℤ] ModuleCat.of ℤ M :=
        { toFun := fAdd
          map_add' := fAdd.map_add
          map_smul' := fun r c ↦ by
            rw [RingHom.id_apply]
            exact (congrArg fAdd (int_smul_eq_zsmul _ r c)).trans
              ((map_zsmul fAdd r c).trans (int_smul_eq_zsmul _ r (fAdd c)).symm) }
      obtain ⟨α, hα⟩ := hK.2 (ModuleCat.ofHom fLin)
      refine ⟨α, AddMonoidHom.ext fun γ ↦ ?_⟩
      rw [hurewiczCohomologyHom_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        AddEquiv.coe_toAddMonoidHom, hα]
      exact congrArg φ (eH.symm_apply_apply γ))

/-- Explicit homomorphism formula for `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv` on a
cohomology class $\alpha \in H^{m+2}(X; M)$. -/
theorem hurewiczCohomologyAddEquiv_def (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    hurewiczCohomologyAddEquiv hX M α =
      ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom.toAddMonoidHom.comp
        (HomotopyGroup.hurewiczAddEquiv hX).toAddMonoidHom :=
  AddEquiv.ofBijective_apply _ _ α

/-- Pointwise evaluation of `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv hX M α` at
$\gamma \in \pi_{m+2}(X, x)$ pairs $\alpha$ against the Hurewicz image of $\gamma$. -/
@[simp, grind =]
theorem hurewiczCohomologyAddEquiv_apply (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (m + 2))
    (γ : Additive (π_ (m + 2) X x)) :
    hurewiczCohomologyAddEquiv hX M α γ =
      ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom
        (HomotopyGroup.hurewiczAddEquiv hX γ) := by
  rw [hurewiczCohomologyAddEquiv_def]
  rfl

/-- Evaluating the Kronecker pairing of `(hurewiczCohomologyAddEquiv hX M).symm φ` on an integral
homology class $c \in H_{m+2}(X; \mathbb{Z})$ applies $\varphi$ to $h_{X, x}^{-1}(c)$. -/
theorem singularKronecker_hurewiczCohomologyAddEquiv_symm
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) (M : Type) [AddCommGroup M]
    (φ : Additive (π_ (m + 2) X x) →+ M)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    ((TopCat.of X).singularKronecker ℤ (m + 2)
      ((hurewiczCohomologyAddEquiv hX M).symm φ)).hom c =
      φ ((HomotopyGroup.hurewiczAddEquiv hX).symm c) := by
  have hα := (hurewiczCohomologyAddEquiv hX M).apply_symm_apply φ
  have hc := DFunLike.congr_fun hα ((HomotopyGroup.hurewiczAddEquiv hX).symm c)
  rw [hurewiczCohomologyAddEquiv_apply, AddEquiv.apply_symm_apply] at hc
  exact hc

/-- Characterization of the inverse `(hurewiczCohomologyAddEquiv hX M).symm φ` by its Kronecker
pairing on Hurewicz classes. -/
theorem hurewiczCohomologyAddEquiv_symm_eq_iff (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (M : Type) [AddCommGroup M] (φ : Additive (π_ (m + 2) X x) →+ M)
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    (hurewiczCohomologyAddEquiv hX M).symm φ = α ↔
      ∀ γ : Additive (π_ (m + 2) X x),
        ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom
          (HomotopyGroup.hurewiczAddEquiv hX γ) = φ γ := by
  rw [AddEquiv.symm_apply_eq]
  refine ⟨fun h γ ↦ ?_, fun h ↦ AddMonoidHom.ext fun γ ↦ ?_⟩
  · rw [h, hurewiczCohomologyAddEquiv_apply]
  · rw [hurewiczCohomologyAddEquiv_apply, (h γ).symm]

/-- **Contravariant space naturality of `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv`**:
for a pointed continuous map $f \colon (Y, y) \to (X, x)$ between $(m + 1)$-connected based spaces,
$\Theta_{Y, y, M}(f^*\alpha) = \Theta_{X, x, M}(\alpha) \circ f_*$. -/
theorem hurewiczCohomologyAddEquiv_naturality
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) (hY : ∀ j < m + 2, Subsingleton (π_ j Y y))
    (f : C(Y, X)) (hxy : f y = x) (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    hurewiczCohomologyAddEquiv hY M (TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 2) α) =
      (hurewiczCohomologyAddEquiv hX M α).comp
        (MonoidHom.toAdditive (HomotopyGroup.mapHom f hxy)) := by
  refine AddMonoidHom.ext fun γ ↦ ?_
  rw [hurewiczCohomologyAddEquiv_apply, AddMonoidHom.comp_apply,
    hurewiczCohomologyAddEquiv_apply, TopCat.singularKronecker_naturality,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  rw [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczAddEquiv_apply,
    HomotopyGroup.hurewiczHom_apply, HomotopyGroup.hurewiczHom_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, HomotopyGroup.mapHom_apply,
    HomotopyGroup.hurewicz_map, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **Covariant coefficient naturality of `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv`**:
for any group homomorphism $\psi \colon M \to N$ of abelian groups, pushing
$\alpha \in H^{m+2}(X; M)$ forward along $\psi$ satisfies
$\Theta_{X, x, N}(\psi_* \alpha) = \psi \circ \Theta_{X, x, M}(\alpha)$. -/
theorem hurewiczCohomologyAddEquiv_coefficient_naturality
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (ψ : M →+ N)
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    hurewiczCohomologyAddEquiv hX N
      (HomologicalComplex.homologyMap
        (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
          (ModuleCat.ofHom ψ.toIntLinearMap)) (m + 2) α) =
      ψ.comp (hurewiczCohomologyAddEquiv hX M α) := by
  refine AddMonoidHom.ext fun γ ↦ ?_
  have hnat := (TopCat.of X).singularKronecker_coefficient_naturality (R := ModuleCat.of ℤ ℤ)
    (M := ModuleCat.of ℤ M) ℤ (ModuleCat.ofHom ψ.toIntLinearMap) (m + 2) α
  have hγ := congrArg (fun g ↦ ModuleCat.Hom.hom g (HomotopyGroup.hurewiczAddEquiv hX γ)) hnat
  exact (hurewiczCohomologyAddEquiv_apply hX N _ γ).trans <|
    hγ.trans (congrArg ψ (hurewiczCohomologyAddEquiv_apply hX M α γ).symm)

/-! ### Tautological fundamental cohomology class of an $(m + 1)$-connected space -/

/-- **Tautological fundamental cohomology class** $\iota_{\mathrm{taut}}(X, x) \in
H^{m+2}(X; \pi_{m+2}(X, x))$ of a based space $(X, x)$ with $\pi_j(X, x)$ trivial for all
$0 \le j < m + 2$: the inverse image under `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv` of
the identity homomorphism on $\pi_{m+2}(X, x)$ (written additively). -/
def tautologicalFundamentalClass (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (Additive (π_ (m + 2) X x))) (m + 2) :=
  (hurewiczCohomologyAddEquiv hX (Additive (π_ (m + 2) X x))).symm
    (AddMonoidHom.id (Additive (π_ (m + 2) X x)))

/-- Definitional unfolding of `IsEilenbergMacLaneSpace.tautologicalFundamentalClass`. -/
theorem tautologicalFundamentalClass_def (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) :
    tautologicalFundamentalClass hX =
      (hurewiczCohomologyAddEquiv hX (Additive (π_ (m + 2) X x))).symm
        (AddMonoidHom.id (Additive (π_ (m + 2) X x))) :=
  (rfl)

/-- Applying `IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv` to
`IsEilenbergMacLaneSpace.tautologicalFundamentalClass hX` returns the identity homomorphism on
`Additive (π_ (m + 2) X x)`. -/
@[simp, grind =]
theorem hurewiczCohomologyAddEquiv_tautologicalFundamentalClass
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) :
    hurewiczCohomologyAddEquiv hX (Additive (π_ (m + 2) X x)) (tautologicalFundamentalClass hX) =
      AddMonoidHom.id (Additive (π_ (m + 2) X x)) :=
  (hurewiczCohomologyAddEquiv hX _).apply_symm_apply _

/-- Evaluating the Kronecker pairing of `IsEilenbergMacLaneSpace.tautologicalFundamentalClass` on
the Hurewicz image of $\gamma \in \pi_{m+2}(X, x)$ recovers $\gamma$. -/
theorem singularKronecker_tautologicalFundamentalClass_hurewiczAddEquiv
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) (γ : Additive (π_ (m + 2) X x)) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) (tautologicalFundamentalClass hX)).hom
      (HomotopyGroup.hurewiczAddEquiv hX γ) = γ := by
  rw [← hurewiczCohomologyAddEquiv_apply, hurewiczCohomologyAddEquiv_tautologicalFundamentalClass,
    AddMonoidHom.id_apply]

/-- Evaluating the Kronecker pairing of `IsEilenbergMacLaneSpace.tautologicalFundamentalClass hX`
on the raw Hurewicz class `HomotopyGroup.hurewicz _ (m + 1) γ 1` yields `Additive.ofMul γ`. -/
theorem singularKronecker_tautologicalFundamentalClass_hurewicz
    (hX : ∀ j < m + 2, Subsingleton (π_ j X x)) (γ : π_ (m + 2) X x) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) (tautologicalFundamentalClass hX)).hom
      ((HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (m + 1) γ).hom 1) =
      Additive.ofMul γ := by
  simpa only [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul]
    using singularKronecker_tautologicalFundamentalClass_hurewiczAddEquiv hX (Additive.ofMul γ)

/-- Uniqueness characterization of `IsEilenbergMacLaneSpace.tautologicalFundamentalClass` by its
Kronecker--Hurewicz pairing. -/
theorem eq_tautologicalFundamentalClass_iff (hX : ∀ j < m + 2, Subsingleton (π_ j X x))
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (Additive (π_ (m + 2) X x))) (m + 2)) :
    α = tautologicalFundamentalClass hX ↔
      ∀ γ : Additive (π_ (m + 2) X x),
        ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom
          (HomotopyGroup.hurewiczAddEquiv hX γ) = γ := by
  rw [eq_comm, tautologicalFundamentalClass_def, hurewiczCohomologyAddEquiv_symm_eq_iff]
  rfl

end HurewiczCohomology

/-! ### Critical cohomology and fundamental cohomology class of $K(A, m + 2)$ spaces -/

section CriticalCohomology

variable {A : Type} [AddCommGroup A] {m : ℕ} {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y] {x : X} {y : Y}

private def precompAddEquiv {B C M : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup M]
    (e : B ≃+ C) : (B →+ M) ≃+ (C →+ M) where
  toFun φ := φ.comp e.symm.toAddMonoidHom
  invFun ψ := ψ.comp e.toAddMonoidHom
  left_inv φ := AddMonoidHom.ext fun b ↦ congrArg φ (e.symm_apply_apply b)
  right_inv ψ := AddMonoidHom.ext fun c ↦ congrArg ψ (e.apply_symm_apply c)
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl

/-- **Critical-degree cohomology isomorphism for $K(A, m + 2)$ spaces**: for an abelian group $A$,
a based space $(X, x)$ of type $K(A, m + 2)$, an identification
$e \colon \pi_{m+2}(X, x) \xrightarrow{\sim} A$, and any abelian group $M$, precomposing
`IsEilenbergMacLaneSpace.hurewiczCohomologyAddEquiv` with $e^{-1}$ defines a canonical additive
group isomorphism
$\Theta^e_{X, M} \colon H^{m+2}(X; M) \simeq_+ \mathrm{Hom}_{\mathbb{Z}}(A, M)$. -/
def cohomologyAddEquiv (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (M : Type) [AddCommGroup M] :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (m + 2) ≃+
      (A →+ M) :=
  (hurewiczCohomologyAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne) M).trans
    (precompAddEquiv (MulEquiv.toAdditiveRight e.symm).symm)

/-- Explicit homomorphism formula for `IsEilenbergMacLaneSpace.cohomologyAddEquiv`. -/
theorem cohomologyAddEquiv_def (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    cohomologyAddEquiv hX e M α =
      (hurewiczCohomologyAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne) M α).comp
        (MonoidHom.toAdditiveRight e.symm.toMonoidHom) :=
  (rfl)

/-- Pointwise evaluation of `cohomologyAddEquiv hX e M α` at $a \in A$ pairs $\alpha$ against the
Hurewicz image of $e^{-1}(a)$. -/
@[simp, grind =]
theorem cohomologyAddEquiv_apply (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (m + 2))
    (a : A) :
    cohomologyAddEquiv hX e M α a =
      ((TopCat.of X).singularKronecker ℤ (m + 2) α).hom
        (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
          (Additive.ofMul (e.symm (Multiplicative.ofAdd a)))) := by
  rw [cohomologyAddEquiv_def, AddMonoidHom.comp_apply, MonoidHom.toAdditiveRight_apply_apply,
    MulEquiv.coe_toMonoidHom, hurewiczCohomologyAddEquiv_apply]

/-- Evaluating the Kronecker pairing of `(cohomologyAddEquiv hX e M).symm φ` on the Hurewicz image
of $\gamma \in \pi_{m+2}(X, x)$ gives $\varphi(e(\gamma))$. -/
theorem singularKronecker_cohomologyAddEquiv_symm
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (M : Type) [AddCommGroup M]
    (φ : A →+ M) (γ : π_ (m + 2) X x) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) ((cohomologyAddEquiv hX e M).symm φ)).hom
      (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
        (Additive.ofMul γ)) =
      φ (Multiplicative.toAdd (e γ)) := by
  have hφ := DFunLike.congr_fun ((cohomologyAddEquiv hX e M).apply_symm_apply φ)
    (Multiplicative.toAdd (e γ))
  rw [cohomologyAddEquiv_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply] at hφ
  exact hφ

/-- Evaluating the Kronecker pairing of `(cohomologyAddEquiv hX e M).symm φ` on the raw Hurewicz
class `HomotopyGroup.hurewicz _ (m + 1) γ 1` gives $\varphi(e(\gamma))$. -/
theorem singularKronecker_cohomologyAddEquiv_symm_hurewicz
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (M : Type) [AddCommGroup M]
    (φ : A →+ M) (γ : π_ (m + 2) X x) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) ((cohomologyAddEquiv hX e M).symm φ)).hom
      ((HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (m + 1) γ).hom 1) =
      φ (Multiplicative.toAdd (e γ)) := by
  simpa only [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul]
    using singularKronecker_cohomologyAddEquiv_symm hX e M φ γ

/-- **Covariant coefficient naturality of `IsEilenbergMacLaneSpace.cohomologyAddEquiv`**:
for every group homomorphism $\psi \colon M \to N$ of abelian groups,
$\Theta^e_{X, N}(\psi_* \alpha) = \psi \circ \Theta^e_{X, M}(\alpha)$. -/
theorem cohomologyAddEquiv_coefficient_naturality
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A)
    {M N : Type} [AddCommGroup M] [AddCommGroup N] (ψ : M →+ N)
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    cohomologyAddEquiv hX e N
      (HomologicalComplex.homologyMap
        (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
          (ModuleCat.ofHom ψ.toIntLinearMap)) (m + 2) α) =
      ψ.comp (cohomologyAddEquiv hX e M α) := by
  exact (cohomologyAddEquiv_def hX e N _).trans <|
    (congrArg (·.comp (MonoidHom.toAdditiveRight e.symm.toMonoidHom))
      (hurewiczCohomologyAddEquiv_coefficient_naturality
        (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne) ψ α)).trans
      ((AddMonoidHom.comp_assoc _ _ _).trans
        (congrArg (ψ.comp ·) (cohomologyAddEquiv_def hX e M α).symm))

/-- **Compatibility under changing the homotopy-group identification**: if $e_1 \colon \pi_{m+2}(X,
x) \xrightarrow{\sim} A$ and $e_2 \colon \pi_{m+2}(X, x) \xrightarrow{\sim} B$ are two
identifications of the critical homotopy group, then $\Theta^{e_2}_{X, M}(\alpha)$ equals
$\Theta^{e_1}_{X, M}(\alpha)$ precomposed with $e_1 \circ e_2^{-1} \colon B \to A$. -/
theorem cohomologyAddEquiv_change_equiv {B : Type} [AddCommGroup B]
    (hXA : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (hXB : IsEilenbergMacLaneSpace (Multiplicative B) (m + 2) X x)
    (e₁ : π_ (m + 2) X x ≃* Multiplicative A) (e₂ : π_ (m + 2) X x ≃* Multiplicative B)
    (M : Type) [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    cohomologyAddEquiv hXB e₂ M α =
      (cohomologyAddEquiv hXA e₁ M α).comp
        (AddMonoidHom.toMultiplicative.symm (e₂.symm.trans e₁).toMonoidHom) := by
  refine AddMonoidHom.ext fun b ↦ ?_
  rw [cohomologyAddEquiv_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.toMultiplicative_symm_apply_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.trans_apply, cohomologyAddEquiv_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply]

/-- **Fundamental cohomology class** $\iota_e = (\Theta^e_{X, A})^{-1}(\mathrm{id}_A) \in
H^{m+2}(X; A)$ of an Eilenberg--Mac Lane space $(X, x)$ of type $K(A, m + 2)$ equipped with an
identification $e \colon \pi_{m+2}(X, x) \xrightarrow{\sim} A$. -/
def fundamentalCohomologyClass (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ A) (m + 2) :=
  (cohomologyAddEquiv hX e A).symm (AddMonoidHom.id A)

/-- Definitional unfolding of `IsEilenbergMacLaneSpace.fundamentalCohomologyClass`. -/
theorem fundamentalCohomologyClass_def (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) :
    fundamentalCohomologyClass hX e = (cohomologyAddEquiv hX e A).symm (AddMonoidHom.id A) :=
  (rfl)

/-- Applying `cohomologyAddEquiv hX e A` to `fundamentalCohomologyClass hX e` returns the identity
homomorphism `AddMonoidHom.id A`. -/
@[simp, grind =]
theorem cohomologyAddEquiv_fundamentalCohomologyClass
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) :
    cohomologyAddEquiv hX e A (fundamentalCohomologyClass hX e) = AddMonoidHom.id A :=
  (cohomologyAddEquiv hX e A).apply_symm_apply (AddMonoidHom.id A)

/-- **Defining Kronecker--Hurewicz pairing of the fundamental class**: for every
$\gamma \in \pi_{m+2}(X, x)$, $\langle \iota_e, h_{X, x}(\gamma) \rangle = e(\gamma)$. -/
theorem singularKronecker_fundamentalCohomologyClass_hurewiczAddEquiv
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (γ : π_ (m + 2) X x) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) (fundamentalCohomologyClass hX e)).hom
      (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
        (Additive.ofMul γ)) =
      Multiplicative.toAdd (e γ) :=
  singularKronecker_cohomologyAddEquiv_symm hX e A (AddMonoidHom.id A) γ

/-- Evaluating the Kronecker pairing of `fundamentalCohomologyClass hX e` on the raw Hurewicz class
`HomotopyGroup.hurewicz _ (m + 1) γ 1` gives $e(\gamma)$. -/
theorem singularKronecker_fundamentalCohomologyClass_hurewicz
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (γ : π_ (m + 2) X x) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) (fundamentalCohomologyClass hX e)).hom
      ((HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (m + 1) γ).hom 1) =
      Multiplicative.toAdd (e γ) :=
  singularKronecker_cohomologyAddEquiv_symm_hurewicz hX e A (AddMonoidHom.id A) γ

/-- Equivalent form of the defining pairing on elements $a \in A$:
$\langle \iota_e, h_{X, x}(e^{-1}(a)) \rangle = a$. -/
theorem singularKronecker_fundamentalCohomologyClass_symm
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (a : A) :
    ((TopCat.of X).singularKronecker ℤ (m + 2) (fundamentalCohomologyClass hX e)).hom
      (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
        (Additive.ofMul (e.symm (Multiplicative.ofAdd a)))) = a := by
  rw [singularKronecker_fundamentalCohomologyClass_hurewiczAddEquiv, MulEquiv.apply_symm_apply,
    toAdd_ofAdd]

/-- **Uniqueness of the fundamental cohomology class**: $\iota_e \in H^{m+2}(X; A)$ is the unique
cohomology class satisfying $\langle \beta, h_{X, x}(\gamma) \rangle = e(\gamma)$ for every
$\gamma \in \pi_{m+2}(X, x)$. -/
theorem eq_fundamentalCohomologyClass_iff
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ A) (m + 2)) :
    β = fundamentalCohomologyClass hX e ↔
      ∀ γ : π_ (m + 2) X x,
        ((TopCat.of X).singularKronecker ℤ (m + 2) β).hom
          (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
            (Additive.ofMul γ)) =
          Multiplicative.toAdd (e γ) := by
  refine ⟨fun h γ ↦
      h ▸ singularKronecker_fundamentalCohomologyClass_hurewiczAddEquiv hX e γ, ?_⟩
  intro h
  refine (cohomologyAddEquiv hX e A).injective ?_
  rw [cohomologyAddEquiv_fundamentalCohomologyClass]
  refine AddMonoidHom.ext fun a ↦ ?_
  rw [cohomologyAddEquiv_apply, AddMonoidHom.id_apply, h, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- Equivalent uniqueness characterization of $\iota_e$ quantified over $a \in A$:
$\beta = \iota_e$ if and only if $\langle \beta, h_{X, x}(e^{-1}(a)) \rangle = a$ for all
$a \in A$. -/
theorem eq_fundamentalCohomologyClass_iff_forall_symm
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ A) (m + 2)) :
    β = fundamentalCohomologyClass hX e ↔
      ∀ a : A,
        ((TopCat.of X).singularKronecker ℤ (m + 2) β).hom
          (HomotopyGroup.hurewiczAddEquiv (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
            (Additive.ofMul (e.symm (Multiplicative.ofAdd a)))) = a := by
  rw [← (cohomologyAddEquiv hX e A).injective.eq_iff,
    cohomologyAddEquiv_fundamentalCohomologyClass]
  refine ⟨fun h a ↦ ?_, fun h ↦ AddMonoidHom.ext fun a ↦ ?_⟩
  · have ha := DFunLike.congr_fun h a
    rwa [cohomologyAddEquiv_apply, AddMonoidHom.id_apply] at ha
  · rw [cohomologyAddEquiv_apply, AddMonoidHom.id_apply, h a]

/-- **Universal coefficient pushforward of the fundamental class**: for every abelian group $M$
and every homomorphism $\varphi \colon A \to M$, pushing $\iota_e$ forward along $\varphi$ recovers
$\varphi$ under $\Theta^e_{X, M}$. -/
@[simp]
theorem cohomologyAddEquiv_pushforward_fundamentalCohomologyClass
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) {M : Type} [AddCommGroup M] (φ : A →+ M) :
    cohomologyAddEquiv hX e M
      (HomologicalComplex.homologyMap
        (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
          (ModuleCat.ofHom φ.toIntLinearMap)) (m + 2) (fundamentalCohomologyClass hX e)) = φ := by
  rw [cohomologyAddEquiv_coefficient_naturality, cohomologyAddEquiv_fundamentalCohomologyClass,
    AddMonoidHom.comp_id]

/-- Pushing the fundamental class $\iota_e$ forward along $\varphi \colon A \to M$ equals the
inverse image $(\Theta^e_{X, M})^{-1}(\varphi)$. -/
theorem pushforward_fundamentalCohomologyClass_eq_symm
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) {M : Type} [AddCommGroup M] (φ : A →+ M) :
    HomologicalComplex.homologyMap
      (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
        (ModuleCat.ofHom φ.toIntLinearMap)) (m + 2) (fundamentalCohomologyClass hX e) =
      (cohomologyAddEquiv hX e M).symm φ :=
  (cohomologyAddEquiv hX e M).injective <| by
    rw [cohomologyAddEquiv_pushforward_fundamentalCohomologyClass, AddEquiv.apply_symm_apply]

/-- Every cohomology class $\alpha \in H^{m+2}(X; M)$ equals the coefficient pushforward of
$\iota_e$ along $\varphi = \Theta^e_{X, M}(\alpha)$. -/
theorem eq_pushforward_fundamentalCohomologyClass
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) {M : Type} [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    α = HomologicalComplex.homologyMap
      (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
        (ModuleCat.ofHom (cohomologyAddEquiv hX e M α).toIntLinearMap)) (m + 2)
      (fundamentalCohomologyClass hX e) := by
  rw [pushforward_fundamentalCohomologyClass_eq_symm, AddEquiv.symm_apply_apply]

/-- **Universal coefficient generation by the fundamental class**: for every abelian group $M$ and
every cohomology class $\alpha \in H^{m+2}(X; M)$, there exists a unique homomorphism
$\varphi \colon A \to M$ such that $\varphi_*(\iota_e) = \alpha$, namely
$\varphi = \Theta^e_{X, M}(\alpha)$. -/
theorem existsUnique_pushforward_fundamentalCohomologyClass_eq
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) {M : Type} [AddCommGroup M]
    (α : (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ M) (m + 2)) :
    ∃! φ : A →+ M,
      HomologicalComplex.homologyMap
        (((singularChains ℤ).obj (TopCat.of X)).linearYonedaObjMap ℤ
          (ModuleCat.ofHom φ.toIntLinearMap)) (m + 2) (fundamentalCohomologyClass hX e) = α := by
  refine ⟨cohomologyAddEquiv hX e M α, (eq_pushforward_fundamentalCohomologyClass hX e α).symm,
    fun φ hφ ↦ ?_⟩
  rw [← hφ, cohomologyAddEquiv_pushforward_fundamentalCohomologyClass]

/-- **Pullback of the fundamental class along pointed maps**: for any based space $(Y, y)$ with
$\pi_j(Y, y)$ trivial for all $0 \le j < m + 2$ and any continuous map $f \colon Y \to X$ with
$f(y) = x$, $\Theta_{Y, y, A}(f^* \iota_e) = e \circ f_*$. -/
theorem hurewiczCohomologyAddEquiv_pullback_fundamentalCohomologyClass
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) (hY : ∀ j < m + 2, Subsingleton (π_ j Y y))
    (f : C(Y, X)) (hxy : f y = x) :
    hurewiczCohomologyAddEquiv hY A
      (TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 2) (fundamentalCohomologyClass hX e)) =
      MonoidHom.toAdditiveLeft (e.toMonoidHom.comp (HomotopyGroup.mapHom f hxy)) := by
  rw [hurewiczCohomologyAddEquiv_naturality (fun _ hj ↦ hX.subsingleton_homotopyGroup hj.ne)
    hY f hxy]
  refine AddMonoidHom.ext fun γ ↦ ?_
  rw [AddMonoidHom.comp_apply, hurewiczCohomologyAddEquiv_apply,
    MonoidHom.toAdditive_apply_apply, HomotopyGroup.mapHom_apply,
    singularKronecker_fundamentalCohomologyClass_hurewiczAddEquiv,
    MonoidHom.toAdditiveLeft_apply_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    HomotopyGroup.mapHom_apply]

/-- **Pullback compatibility between $K(A, m + 2)$ spaces**: if $(Y, y)$ is also of type
$K(A, m + 2)$ equipped with $e_Y \colon \pi_{m+2}(Y, y) \xrightarrow{\sim} A$, then for any
continuous map $f \colon Y \to X$ with $f(y) = x$, $f^*(\iota_e) = \iota_{e_Y}$ in $H^{m+2}(Y; A)$
if and only if $e \circ f_* = e_Y$. -/
theorem singularCohomologyMap_fundamentalCohomologyClass_eq_iff
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A)
    (hY : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) Y y)
    (eY : π_ (m + 2) Y y ≃* Multiplicative A) (f : C(Y, X)) (hxy : f y = x) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 2) (fundamentalCohomologyClass hX e) =
        fundamentalCohomologyClass hY eY ↔
      ∀ γ : π_ (m + 2) Y y, e (HomotopyGroup.map f hxy γ) = eY γ := by
  rw [eq_fundamentalCohomologyClass_iff hY eY]
  have hpull := hurewiczCohomologyAddEquiv_pullback_fundamentalCohomologyClass hX e
    (fun _ hj ↦ hY.subsingleton_homotopyGroup hj.ne) f hxy
  refine forall_congr' fun γ ↦ ?_
  have hγ := DFunLike.congr_fun hpull (Additive.ofMul γ)
  rw [hurewiczCohomologyAddEquiv_apply, MonoidHom.toAdditiveLeft_apply_apply, toMul_ofMul,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, HomotopyGroup.mapHom_apply] at hγ
  rw [hγ, Multiplicative.toAdd.injective.eq_iff]

end CriticalCohomology

end IsEilenbergMacLaneSpace

/-! ### Group cohomology and homology of aspherical CW complexes and $K(G, 1)$ spaces -/

namespace IsAspherical

section GroupCohomology

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type u} [Group G] [MulAction G E] [T2Space B] [CWComplex (univ : Set B)]
  [SimplyConnectedSpace E] {e : E} {b : B}

/-- **Singular cohomology of an aspherical CW quotient cover is group cohomology**: if $B$ is a
Hausdorff space carrying a CW complex structure on all of $B$, $p \colon E \to B$ is the quotient
covering map of an action of $G$ on a simply connected space $E$, and $(B, b)$ is aspherical at
$b = p(e)$, then pulling cochains back along $p$ induces a $k$-linear isomorphism
$H^n(B; M) \cong H^n(G, M)$ for every commutative ring $k$, $k$-module $M$ (with trivial
$G$-action), and degree $n \ge 0$. -/
def singularCohomologyIsoGroupCohomology (hb : IsAspherical B b) (hG : IsQuotientCoveringMap p G)
    (he : p e = b)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      groupCohomology (Rep.trivial k G M) n :=
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology (E := TopCat.of E) (B := TopCat.of B)
    (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩) hG k M n

/-- Explicit forward morphism of `IsAspherical.singularCohomologyIsoGroupCohomology` as
cohomology of the cochain pullback isomorphism followed by `(groupCohomologyIso _ n _).inv`. -/
theorem singularCohomologyIsoGroupCohomology_hom_eq (hb : IsAspherical B b)
    (hG : IsQuotientCoveringMap p G) (he : p e = b)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    have := hG.toContinuousConstSMul
    have := hG.isCancelSMul
    have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
    (singularCohomologyIsoGroupCohomology hb hG he k M n).hom =
      HomologicalComplex.homologyMap
        (IsQuotientCoveringMap.singularCochainComplexIsoLinearYonedaObj (E := TopCat.of E)
          (B := TopCat.of B)
          (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩) hG k M).hom n ≫
        (groupCohomologyIso _ n (singularChainsResolution k (TopCat.of E) G)).inv :=
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology_hom_eq (E := TopCat.of E)
    (B := TopCat.of B) (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩) hG k M n

/-- **Coefficient naturality of `IsAspherical.singularCohomologyIsoGroupCohomology`**: for every
$k$-linear map $f \colon M \to_k N$, the comparison isomorphisms $H^n(B; -) \cong H^n(G, -)$
intertwine cochain postcomposition with `groupCohomology.map (MonoidHom.id G)`. -/
@[reassoc]
theorem singularCohomologyIsoGroupCohomology_hom_naturality
    (hb : IsAspherical B b) (hG : IsQuotientCoveringMap p G) (he : p e = b)
    (k : Type u) [CommRing k] {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((singularChains k).obj (TopCat.of B)).linearYonedaObjMap k (ModuleCat.ofHom f)) n ≫
      (singularCohomologyIsoGroupCohomology hb hG he k N n).hom =
      (singularCohomologyIsoGroupCohomology hb hG he k M n).hom ≫
        groupCohomology.map (MonoidHom.id G) ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))
          n :=
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology_hom_naturality (E := TopCat.of E)
    (B := TopCat.of B) (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩) hG k M f n

/-- **Bockstein compatibility of `IsAspherical.singularCohomologyIsoGroupCohomology`**: for every
short exact sequence $0 \to M_1 \to M_2 \to M_3 \to 0$ of $k$-modules, the comparison isomorphisms
carry the singular Bockstein homomorphism $H^n(B; M_3) \to H^m(B; M_1)$ ($n + 1 = m$) to the
connecting morphism `groupCohomology.δ` of group cohomology. -/
@[reassoc]
theorem singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom
    (hb : IsAspherical B b) (hG : IsQuotientCoveringMap p G) (he : p e = b)
    (k : Type u) [CommRing k] {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopCat.of B).singularCohomologyBockstein (ModuleCat.of k k) k hS n m h ≫
      (singularCohomologyIsoGroupCohomology hb hG he k S.X₁ m).hom =
      (singularCohomologyIsoGroupCohomology hb hG he k S.X₃ n).hom ≫
        groupCohomology.δ (Rep.shortExact_map_trivialFunctor hS) n m h :=
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  IsQuotientCoveringMap.singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom
    (E := TopCat.of E) (B := TopCat.of B) (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩)
    hG k hS n m h

/-- **Singular homology of an aspherical CW quotient cover is group homology**: under the same
hypotheses on $p \colon E \to B$, $H_n(B; k) \cong H_n(G, k)$ as $k$-modules in every degree
$n \ge 0$. -/
def singularHomologyIsoGroupHomology (hb : IsAspherical B b) (hG : IsQuotientCoveringMap p G)
    (he : p e = b)
    (k : Type u) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of B)).homology n ≅
      groupHomology (Rep.trivial k G k) n :=
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  IsQuotientCoveringMap.singularHomologyIsoGroupHomology (E := TopCat.of E) (B := TopCat.of B)
    (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩) hG k n

/-- **Naturality of `IsAspherical.singularHomologyIsoGroupHomology`** along equivariant maps of
simply connected quotient covers of aspherical Hausdorff CW complexes. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_hom_naturality
    (hb : IsAspherical B b) (hG : IsQuotientCoveringMap p G) (he : p e = b)
    (k : Type u) [CommRing k]
    {E' B' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] {q : E' → B'}
    {H : Type u} [Group H] [MulAction H E'] [T2Space B'] [CWComplex (univ : Set B')]
    [SimplyConnectedSpace E'] {e' : E'} {b' : B'}
    (hb' : IsAspherical B' b') (hH : IsQuotientCoveringMap q H) (he' : q e' = b')
    {φ : G →* H} (f : C(E, E')) (hf : ∀ g x, f (g • x) = φ g • f x)
    (g : C(B, B')) (hbg : ∀ x, g (p x) = q (f x)) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom g)) n ≫
      (singularHomologyIsoGroupHomology hb' hH he' k n).hom =
      (singularHomologyIsoGroupHomology hb hG he k n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  have := hG.isCoveringMap.contractibleSpace_of_isAspherical he hb
  have := hH.isCoveringMap.contractibleSpace_of_isAspherical he' hb'
  exact IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_naturality
    (E := TopCat.of E) (B := TopCat.of B) (p := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩)
    hG k (F := TopCat.of E') (C := TopCat.of B')
    (q := TopCat.ofHom ⟨q, hH.isCoveringMap.continuous⟩) hH (TopCat.ofHom f) hf (TopCat.ofHom g)
    (ConcreteCategory.hom_ext _ _ hbg) n

end GroupCohomology

end IsAspherical

namespace IsEilenbergMacLaneSpaceOne

section GroupCohomology

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [CWType X] {x : X}

/-- **Singular cohomology of a CW-type $K(G, 1)$ space is group cohomology**: for every based
space $(X, x)$ of CW type that is of type $K(G, 1)$, every commutative ring $k$, every $k$-module
$M$, and every degree $n \ge 0$, there exists a $k$-linear isomorphism
$H^n(X; M) \cong H^n(G, M)$. -/
theorem nonempty_singularCohomologyIsoGroupCohomology (hX : IsEilenbergMacLaneSpaceOne G X x)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    Nonempty ((TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      groupCohomology (Rep.trivial k G M) n) := by
  obtain ⟨eG⟩ := hX.nonempty_fundamentalGroupMulEquiv
  obtain ⟨e, -, -⟩ := hX.isAspherical.exists_homotopyEquiv_classifyingSpace eG
  have := e.isIso_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k M) n
  exact ⟨(asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k M) (TopCat.ofHom e.toFun) n)).symm ≪≫
    classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n⟩

/-- **Singular homology of a CW-type $K(G, 1)$ space is group homology**: for every based space
$(X, x)$ of CW type that is of type $K(G, 1)$, every commutative ring $k$, and every degree
$n \ge 0$, there exists a $k$-linear isomorphism $H_n(X; k) \cong H_n(G, k)$. -/
theorem nonempty_singularHomologyIsoGroupHomology (hX : IsEilenbergMacLaneSpaceOne G X x)
    (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X) ≅ groupHomology (Rep.trivial k G k) n) := by
  obtain ⟨eG⟩ := hX.nonempty_fundamentalGroupMulEquiv
  obtain ⟨e, -, -⟩ := hX.isAspherical.exists_homotopyEquiv_classifyingSpace eG
  exact ⟨e.singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k G n⟩

end GroupCohomology

end IsEilenbergMacLaneSpaceOne

/-! ### Concrete `[Nontrivial]` witnesses on $K(\mathbb{Z}, m + 2)$ and circles -/

namespace IsEilenbergMacLaneSpace

section Witnesses

variable {A : Type} [AddCommGroup A] [Nontrivial A] {m : ℕ}
  {X : Type} [TopologicalSpace X] {x : X}

/-- On a $K(A, m + 2)$ space for any nontrivial abelian group $A$, the fundamental cohomology class
$\iota_e \in H^{m+2}(X; A)$ is nonzero. -/
theorem fundamentalCohomologyClass_ne_zero
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x)
    (e : π_ (m + 2) X x ≃* Multiplicative A) :
    fundamentalCohomologyClass hX e ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have heval := DFunLike.congr_fun (cohomologyAddEquiv_fundamentalCohomologyClass hX e) a
  rw [h0, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.id_apply] at heval
  exact ha heval.symm

/-- On a $K(A, m + 2)$ space for any nontrivial abelian group $A$, the critical cohomology group
$H^{m+2}(X; A)$ is nontrivial. -/
theorem nontrivial_singularCohomology_critical
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x) :
    Nontrivial ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ A) (m + 2)) := by
  obtain ⟨e⟩ := hX.nonempty_homotopyGroupMulEquiv
  exact ⟨⟨fundamentalCohomologyClass hX e, 0, fundamentalCohomologyClass_ne_zero hX e⟩⟩

end Witnesses

/-- **Concrete witness in every higher degree $m + 2 \ge 2$**: for every $m \in \mathbb{N}$, there
exist a Hausdorff space $X$, a basepoint $x \in X$, a $K(\mathbb{Z}, m + 2)$ structure on $(X, x)$,
and an identification $e \colon \pi_{m+2}(X, x) \xrightarrow{\sim} \mathbb{Z}$ such that
$H^1(X; \mathbb{Z}) = 0$ while the fundamental class $\iota_e \in H^{m+2}(X; \mathbb{Z})$ is
nonzero (so $H^{m+2}(X; \mathbb{Z})$ is nontrivial). -/
theorem exists_isEilenbergMacLaneSpace_int_cohomology_witness (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : X) (_ : T2Space X)
      (hX : IsEilenbergMacLaneSpace (Multiplicative ℤ) (m + 2) X x)
      (e : π_ (m + 2) X x ≃* Multiplicative ℤ),
      IsZero ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ) 1) ∧
        fundamentalCohomologyClass hX e ≠ 0 ∧
        Nontrivial
          ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
            (ModuleCat.of ℤ ℤ) (m + 2)) := by
  obtain ⟨X, _, x, hT2, hX⟩ := exists_isEilenbergMacLaneSpace ℤ m
  obtain ⟨e⟩ := hX.nonempty_homotopyGroupMulEquiv
  refine ⟨X, inferInstance, x, hT2, hX, e,
    isZero_singularCohomology_of_lt hX ℤ (ModuleCat.of ℤ ℤ) zero_lt_one (by omega),
    fundamentalCohomologyClass_ne_zero hX e,
    nontrivial_singularCohomology_critical hX⟩

/-- **Circle witness on `AddCircle p` ($p \ne 0$)**: in every degree $n \ge 0$, the integral
singular cohomology $H^n(\mathbb{R}/p\mathbb{Z}; \mathbb{Z})$ is isomorphic to the group cohomology
$H^n(\mathbb{Z}, \mathbb{Z})$. -/
theorem nonempty_addCircle_singularCohomologyIsoGroupCohomology (p : ℝ) [NeZero p] (n : ℕ) :
    Nonempty ((TopCat.of (AddCircle p)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) n ≅ groupCohomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) n) :=
  IsEilenbergMacLaneSpaceOne.nonempty_singularCohomologyIsoGroupCohomology
    (AddCircle.isEilenbergMacLaneSpaceOne p (NeZero.ne p) 0) ℤ ℤ n

/-- **Circle witness on the unit circle $S^1$ (`Circle`)**: in every degree $n \ge 0$, the integral
singular cohomology $H^n(S^1; \mathbb{Z})$ is isomorphic to the group cohomology
$H^n(\mathbb{Z}, \mathbb{Z})$. -/
theorem nonempty_circle_singularCohomologyIsoGroupCohomology (n : ℕ) :
    Nonempty ((TopCat.of Circle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) n ≅
        groupCohomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) n) := by
  have hEM : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) Circle 1 :=
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0).of_homotopyEquiv
      (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv 1
  exact IsEilenbergMacLaneSpaceOne.nonempty_singularCohomologyIsoGroupCohomology hEM ℤ ℤ n

/-- **Circle homology witness on the unit circle $S^1$ (`Circle`)**: in every degree $n \ge 0$, the
integral singular homology $H_n(S^1; \mathbb{Z})$ is isomorphic to the group homology
$H_n(\mathbb{Z}, \mathbb{Z})$. -/
theorem nonempty_circle_singularHomologyIsoGroupHomology (n : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Circle) ≅ groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) n) := by
  have hEM : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) Circle 1 :=
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0).of_homotopyEquiv
      (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv 1
  exact IsEilenbergMacLaneSpaceOne.nonempty_singularHomologyIsoGroupHomology hEM ℤ n

end IsEilenbergMacLaneSpace

end
