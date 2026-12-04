module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.Descendability
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Tower.Padic
public import TauCeti.Algebra.Category.ModuleCat.Tower.TensorProduct
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.Topology.Algebra.Group.Profinite.QuotientTower
public import TauCeti.Topology.Algebra.Group.Profinite.Section

import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Profinite Continuous Sections, Retract Descendability, and Base-Change Mittag-Leffler Towers

Three reusable domain-agnostic pillars underlying profinite Galois descent and tower acyclicity in
chromatic homotopy theory:

1. **Ribes–Zalesskii continuous-section retractions and profinite mapping splittings**:
   for a closed subgroup `H ≤ G` of a profinite group `G`, `TauCeti.exists_continuous_section`
   produces a normalized continuous section `Subgroup.profiniteContinuousSection H hH : C(G ⧸ H, G)`
   inducing canonical split retractions `C(G ⧸ H, B) → C(G, B) → C(G ⧸ H, B)` in continuous maps
   (`Subgroup.profiniteQuotient_compRightContinuousMap_retract`), semiring homomorphisms
   (`Subgroup.profiniteQuotient_compRightRingHom_retract`), and algebra homomorphisms
   (`Subgroup.profiniteQuotient_compRightAlgHom_retract`), together with the analogous splittings
   for intermediate quotients `G ⧸ K → G ⧸ H` (`K ≤ H`) and the open-normal-quotient /
   `FiniteQuotientTower` directed-colimit factorizations for discrete targets
   (`Subgroup.exists_openNormalSubgroup_factor_continuousMap`,
   `Subgroup.iSup_range_compRightRingHom_quotientSup_eq_top`,
   `TauCeti.FiniteQuotientTower.exists_factor_quotient_continuousMap`).
2. **Retract permanence and base-change cancellation for descendability**:
   in a tensor-pretriangulated category, descendability propagates along retracts
   (`CategoryTheory.admitsDescent_of_retract`, `CategoryTheory.admitsDescent_of_retract_unit`,
   `CategoryTheory.admitsDescent_of_isSplitMono_unit`), descends from modules to monoid objects
   (`CategoryTheory.admitsDescent_of_modObj`), is equivalent across split monoid inclusions
   (`CategoryTheory.admitsDescent_iff_of_monHom_retract`), and satisfies Mathew's base-change
   descent and two-stage retract-cancellation theorems along lax monoidal triangulated restriction
   functors (`CategoryTheory.admitsDescent_of_laxMonoidal_monHom`,
   `CategoryTheory.admitsDescent_of_baseChange_retract_unit`,
   `CategoryTheory.admitsDescent_twoStage_baseChange_retract_unit`). Concrete `[Nontrivial]`
   counterexamples on `PeriodicVectorCat ℚ` and `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` show
   that cancellation fails without the base-change splitting hypothesis and that descendability is
   not inherited contravariantly by arbitrary retracts
   (`CategoryTheory.PeriodicVectorCat.cancellation_counterexample`).
3. **Mittag-Leffler invariance under arbitrary module base change and Emmanouil's theorem**:
   using `TauCeti.ModuleTower`, tensoring a Mittag-Leffler tower on either side with an arbitrary
   module over a commutative ring preserves the Mittag-Leffler condition
   (`TauCeti.ModuleTower.IsMittagLeffler.rTensor`, `TauCeti.ModuleTower.IsMittagLeffler.lTensor`)
   and forces `lim¹` to vanish
   (`TauCeti.ModuleTower.subsingleton_limOne_rTensor_of_isMittagLeffler`,
   `TauCeti.ModuleTower.subsingleton_limOne_lTensor_of_isMittagLeffler`). Conversely, by Emmanouil's
   theorem, vanishing of `lim¹` after tensoring with the countable free module `ℕ →₀ R` forces the
   tower to be Mittag-Leffler
   (`TauCeti.ModuleTower.isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp`,
   `TauCeti.ModuleTower.isMittagLeffler_iff_forall_subsingleton_limOne_rTensor`). Every tower of
   finite modules is Mittag-Leffler (`TauCeti.ModuleTower.isMittagLeffler_of_finite`), whereas the
   multiplication-by-`a` tower of an integral domain for a nonzero non-unit `a` fails
   Mittag-Leffler (`TauCeti.ModuleTower.not_isMittagLeffler_smulTower_of_not_isUnit`), with
   concrete `[Nontrivial]` witnesses over `ℤ`.

## Main declarations

- `ContinuousMap.compRightRingHom`, `Subgroup.quotientMkContinuousMap`,
  `Subgroup.quotientMapOfLEContinuousMap`, `Subgroup.profiniteContinuousSection`,
  `Subgroup.profiniteContinuousSectionOfLE`.
- `Subgroup.profiniteQuotient_compRightContinuousMap_retract`,
  `Subgroup.profiniteQuotient_compRightRingHom_retract`,
  `Subgroup.profiniteQuotient_compRightAlgHom_retract`,
  `Subgroup.profiniteQuotientOfLE_compRightContinuousMap_retract`,
  `Subgroup.profiniteQuotientOfLE_compRightRingHom_retract`,
  `Subgroup.profiniteQuotientOfLE_compRightAlgHom_retract`.
- `Subgroup.exists_openNormalSubgroup_factor_continuousMap`,
  `Subgroup.iSup_range_compRightRingHom_quotientSup_eq_top`,
  `Subgroup.iSup_range_compRightAlgHom_quotientSup_eq_top`,
  `TauCeti.FiniteQuotientTower.exists_factor_quotient_continuousMap`,
  `TauCeti.FiniteQuotientTower.iSup_range_compRightRingHom_quotientSup_eq_top`,
  `Subgroup.profiniteNonOpenSubgroup_retract_witness`.
- `CategoryTheory.admitsDescent_of_retract`, `CategoryTheory.admitsDescent_of_retract_unit`,
  `CategoryTheory.admitsDescent_of_isSplitMono_unit`, `CategoryTheory.admitsDescent_of_modObj`,
  `CategoryTheory.admitsDescent_iff_of_monHom_retract`,
  `CategoryTheory.admitsDescent_of_laxMonoidal_monHom`,
  `CategoryTheory.admitsDescent_of_baseChange_retract`,
  `CategoryTheory.admitsDescent_of_baseChange_retract_unit`,
  `CategoryTheory.admitsDescent_twoStage_baseChange_retract_unit`,
  `CategoryTheory.PeriodicVectorCat.cancellation_counterexample`,
  `CategoryTheory.PeriodicVectorCat.baseChange_retract_witness`.
- `TauCeti.ModuleTower.rTensor`, `TauCeti.ModuleTower.IsMittagLeffler.rTensor`,
  `TauCeti.ModuleTower.IsMittagLeffler.lTensor`,
  `TauCeti.ModuleTower.subsingleton_limOne_rTensor_of_isMittagLeffler`,
  `TauCeti.ModuleTower.subsingleton_limOne_lTensor_of_isMittagLeffler`,
  `TauCeti.ModuleTower.isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp`,
  `TauCeti.ModuleTower.isMittagLeffler_iff_subsingleton_limOne_rTensor_finsupp`,
  `TauCeti.ModuleTower.isMittagLeffler_iff_forall_subsingleton_limOne_rTensor`,
  `TauCeti.ModuleTower.isMittagLeffler_of_finite`,
  `TauCeti.ModuleTower.subsingleton_limOne_rTensor_of_finite`,
  `TauCeti.ModuleTower.not_isMittagLeffler_smulTower_of_not_isUnit`,
  `TauCeti.ModuleTower.finite_and_nonMittagLeffler_witness`.
-/

@[expose] public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

/-! ### 1. Profinite Continuous Sections, Mapping Retractions, and Open-Normal-Quotient Colimits -/

namespace ContinuousMap

section CompRightRingHom

variable (B : Type*) [TopologicalSpace B] [Semiring B] [IsTopologicalSemiring B]

/-- Precomposition of continuous maps into a topological semiring `B` along a continuous map
`f : C(α, β)`, bundled as a semiring homomorphism `C(β, B) →+* C(α, B)`. -/
def compRightRingHom {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : C(α, β)) : C(β, B) →+* C(α, B) where
  toFun g := g.comp f
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl

/-- Definitional unfolding of `ContinuousMap.compRightRingHom`. -/
theorem compRightRingHom_def {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : C(α, β)) (g : C(β, B)) : compRightRingHom B f g = g.comp f :=
  rfl

@[simp]
theorem compRightRingHom_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : C(α, β)) (g : C(β, B)) (x : α) : compRightRingHom B f g x = g (f x) :=
  rfl

@[simp]
theorem compRightRingHom_id (α : Type*) [TopologicalSpace α] :
    compRightRingHom B (ContinuousMap.id α) = RingHom.id C(α, B) := by
  ext g x
  rfl

theorem compRightRingHom_comp {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] (f : C(α, β)) (g : C(β, γ)) :
    (compRightRingHom B f).comp (compRightRingHom B g) = compRightRingHom B (g.comp f) := by
  ext h x
  rfl

/-- Precomposition as a semiring homomorphism is continuous for the compact-open topology. -/
theorem compRightRingHom_continuous {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : C(α, β)) : Continuous (compRightRingHom B f) :=
  continuous_precomp f

end CompRightRingHom

end ContinuousMap

namespace Subgroup

section ProfiniteQuotientSections

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The quotient projection `G → G ⧸ H` as a continuous map. -/
def quotientMkContinuousMap (H : Subgroup G) : C(G, G ⧸ H) :=
  ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩

/-- Definitional unfolding of `Subgroup.quotientMkContinuousMap`. -/
theorem quotientMkContinuousMap_def (H : Subgroup G) :
    (H.quotientMkContinuousMap : G → G ⧸ H) = QuotientGroup.mk :=
  rfl

@[simp]
theorem quotientMkContinuousMap_apply (H : Subgroup G) (g : G) :
    H.quotientMkContinuousMap g = QuotientGroup.mk g :=
  rfl

/-- The canonical projection `G ⧸ K → G ⧸ H` for subgroups `K ≤ H`, as a continuous map. -/
def quotientMapOfLEContinuousMap {K H : Subgroup G} (hKH : K ≤ H) : C(G ⧸ K, G ⧸ H) :=
  ⟨Subgroup.quotientMapOfLE hKH,
    (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 <| by
      simpa [Function.comp_def] using (QuotientGroup.continuous_mk (N := H))⟩

/-- Definitional unfolding of `Subgroup.quotientMapOfLEContinuousMap`. -/
theorem quotientMapOfLEContinuousMap_def {K H : Subgroup G} (hKH : K ≤ H) :
    (Subgroup.quotientMapOfLEContinuousMap hKH : G ⧸ K → G ⧸ H) = Subgroup.quotientMapOfLE hKH :=
  rfl

@[simp]
theorem quotientMapOfLEContinuousMap_apply {K H : Subgroup G} (hKH : K ≤ H) (x : G ⧸ K) :
    Subgroup.quotientMapOfLEContinuousMap hKH x = Subgroup.quotientMapOfLE hKH x :=
  rfl

@[simp]
theorem quotientMapOfLEContinuousMap_comp_quotientMk {K H : Subgroup G} (hKH : K ≤ H) :
    (Subgroup.quotientMapOfLEContinuousMap hKH).comp K.quotientMkContinuousMap =
      H.quotientMkContinuousMap := by
  ext g
  simp [Subgroup.quotientMapOfLE_apply_mk]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A normalized continuous section `G ⧸ H → G` of the quotient projection of a profinite group `G`
modulo a closed subgroup `H`, obtained from the Ribes–Zalesskii section theorem
(`TauCeti.exists_continuous_section`). -/
noncomputable def profiniteContinuousSection (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    C(G ⧸ H, G) :=
  ⟨(TauCeti.exists_continuous_section H hH).choose,
    (TauCeti.exists_continuous_section H hH).choose_spec.1⟩

/-- The chosen continuous section `H.profiniteContinuousSection hH` is a section of
`QuotientGroup.mk`. -/
@[simp]
theorem quotientMk_profiniteContinuousSection (H : Subgroup G) (hH : IsClosed (H : Set G))
    (x : G ⧸ H) :
    (QuotientGroup.mk (H.profiniteContinuousSection hH x) : G ⧸ H) = x :=
  (TauCeti.exists_continuous_section H hH).choose_spec.2.1 x

/-- Composition of the quotient map with `H.profiniteContinuousSection hH` is the identity on
`G ⧸ H`. -/
@[simp]
theorem quotientMkContinuousMap_comp_profiniteContinuousSection (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    H.quotientMkContinuousMap.comp (H.profiniteContinuousSection hH) = ContinuousMap.id (G ⧸ H) :=
  ContinuousMap.ext fun x ↦ H.quotientMk_profiniteContinuousSection hH x

/-- The chosen continuous section sends the identity coset to `1`. -/
@[simp]
theorem profiniteContinuousSection_one (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    H.profiniteContinuousSection hH (QuotientGroup.mk 1) = 1 :=
  (TauCeti.exists_continuous_section H hH).choose_spec.2.2

/-- A normalized continuous section `G ⧸ H → G ⧸ K` of the quotient projection associated to
subgroups `K ≤ H` of a profinite group `G` with `H` closed
(`TauCeti.exists_continuous_section_of_le`). -/
noncomputable def profiniteContinuousSectionOfLE {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) : C(G ⧸ H, G ⧸ K) :=
  ⟨(TauCeti.exists_continuous_section_of_le hKH hH).choose,
    (TauCeti.exists_continuous_section_of_le hKH hH).choose_spec.1⟩

/-- The chosen continuous section `profiniteContinuousSectionOfLE hKH hH` is a section of
`Subgroup.quotientMapOfLE hKH`. -/
@[simp]
theorem quotientMapOfLE_profiniteContinuousSectionOfLE {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) (x : G ⧸ H) :
    Subgroup.quotientMapOfLE hKH (profiniteContinuousSectionOfLE hKH hH x) = x :=
  (TauCeti.exists_continuous_section_of_le hKH hH).choose_spec.2.1 x

/-- Composition of `quotientMapOfLEContinuousMap hKH` with `profiniteContinuousSectionOfLE hKH hH`
is the identity on `G ⧸ H`. -/
@[simp]
theorem quotientMapOfLEContinuousMap_comp_profiniteContinuousSectionOfLE {K H : Subgroup G}
    (hKH : K ≤ H) (hH : IsClosed (H : Set G)) :
    (quotientMapOfLEContinuousMap hKH).comp (profiniteContinuousSectionOfLE hKH hH) =
      ContinuousMap.id (G ⧸ H) :=
  ContinuousMap.ext fun x ↦ quotientMapOfLE_profiniteContinuousSectionOfLE hKH hH x

/-- The chosen continuous section `profiniteContinuousSectionOfLE hKH hH` sends the identity coset
to the identity coset. -/
@[simp]
theorem profiniteContinuousSectionOfLE_one {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) :
    profiniteContinuousSectionOfLE hKH hH (QuotientGroup.mk 1) = QuotientGroup.mk 1 :=
  (TauCeti.exists_continuous_section_of_le hKH hH).choose_spec.2.2

/-- **Continuous-map retraction for a closed profinite subgroup**: pulling back along `G → G ⧸ H`
splits continuously on mapping spaces `C(G ⧸ H, B) → C(G, B) → C(G ⧸ H, B)` for every topological
space `B`. -/
theorem profiniteQuotient_compRightContinuousMap_retract (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (B : Type*) [TopologicalSpace B] :
    (ContinuousMap.compRightContinuousMap B (H.profiniteContinuousSection hH)).comp
        (ContinuousMap.compRightContinuousMap B H.quotientMkContinuousMap) =
      ContinuousMap.id C(G ⧸ H, B) := by
  ext f x
  simp

/-- **Ring-homomorphism retraction for a closed profinite subgroup**: for every topological semiring
`B`, pullback along `G → G ⧸ H` has a split semiring-homomorphism retraction
`C(G, B) →+* C(G ⧸ H, B)`. -/
theorem profiniteQuotient_compRightRingHom_retract (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (B : Type*) [TopologicalSpace B] [Semiring B]
    [IsTopologicalSemiring B] :
    (ContinuousMap.compRightRingHom B (H.profiniteContinuousSection hH)).comp
        (ContinuousMap.compRightRingHom B H.quotientMkContinuousMap) =
      RingHom.id C(G ⧸ H, B) := by
  ext f x
  simp

/-- **Algebra-homomorphism retraction for a closed profinite subgroup**: for every topological
`R`-algebra `B`, pullback along `G → G ⧸ H` has a split `R`-algebra retraction
`C(G, B) →ₐ[R] C(G ⧸ H, B)`. -/
theorem profiniteQuotient_compRightAlgHom_retract (R : Type*) [CommSemiring R]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (B : Type*) [TopologicalSpace B] [Semiring B]
    [Algebra R B] [IsTopologicalSemiring B] :
    (ContinuousMap.compRightAlgHom R B (H.profiniteContinuousSection hH)).comp
        (ContinuousMap.compRightAlgHom R B H.quotientMkContinuousMap) =
      AlgHom.id R C(G ⧸ H, B) := by
  ext f x
  simp

/-- **Continuous-map retraction between profinite quotients**: for `K ≤ H` with `H` closed,
pullback along `G ⧸ K → G ⧸ H` splits continuously on `C(G ⧸ H, B) → C(G ⧸ K, B) → C(G ⧸ H, B)`. -/
theorem profiniteQuotientOfLE_compRightContinuousMap_retract {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) (B : Type*) [TopologicalSpace B] :
    (ContinuousMap.compRightContinuousMap B (profiniteContinuousSectionOfLE hKH hH)).comp
        (ContinuousMap.compRightContinuousMap B (quotientMapOfLEContinuousMap hKH)) =
      ContinuousMap.id C(G ⧸ H, B) := by
  ext f x
  simp

/-- **Ring-homomorphism retraction between profinite quotients**: for `K ≤ H` with `H` closed and
any topological semiring `B`, pullback along `G ⧸ K → G ⧸ H` admits a split semiring retraction
`C(G ⧸ K, B) →+* C(G ⧸ H, B)`. -/
theorem profiniteQuotientOfLE_compRightRingHom_retract {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) (B : Type*) [TopologicalSpace B] [Semiring B]
    [IsTopologicalSemiring B] :
    (ContinuousMap.compRightRingHom B (profiniteContinuousSectionOfLE hKH hH)).comp
        (ContinuousMap.compRightRingHom B (quotientMapOfLEContinuousMap hKH)) =
      RingHom.id C(G ⧸ H, B) := by
  ext f x
  simp

/-- **Algebra-homomorphism retraction between profinite quotients**: for `K ≤ H` with `H` closed
and any topological `R`-algebra `B`, pullback along `G ⧸ K → G ⧸ H` admits a split `R`-algebra
retraction `C(G ⧸ K, B) →ₐ[R] C(G ⧸ H, B)`. -/
theorem profiniteQuotientOfLE_compRightAlgHom_retract (R : Type*) [CommSemiring R]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : IsClosed (H : Set G)) (B : Type*)
    [TopologicalSpace B] [Semiring B] [Algebra R B] [IsTopologicalSemiring B] :
    (ContinuousMap.compRightAlgHom R B (profiniteContinuousSectionOfLE hKH hH)).comp
        (ContinuousMap.compRightAlgHom R B (quotientMapOfLEContinuousMap hKH)) =
      AlgHom.id R C(G ⧸ H, B) := by
  ext f x
  simp

end ProfiniteQuotientSections

section OpenNormalQuotientColimit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Open-normal-quotient factorization**: on a compact topological group `G`, every continuous
map `f : C(G ⧸ H, B)` into a discrete space `B` factors through the finite discrete quotient
`G ⧸ (U ⊔ H)` for some open normal subgroup `U` of `G`. -/
theorem exists_openNormalSubgroup_factor_continuousMap (H : Subgroup G) {B : Type*}
    [TopologicalSpace B] [DiscreteTopology B] (f : C(G ⧸ H, B)) :
    ∃ (U : OpenNormalSubgroup G) (g : C(G ⧸ (U.toSubgroup ⊔ H), B)),
      Finite (G ⧸ (U.toSubgroup ⊔ H)) ∧
        g.comp (quotientMapOfLEContinuousMap (K := H) (H := U.toSubgroup ⊔ H) le_sup_right) =
          f := by
  let f₀ : G → B := fun x ↦ f (QuotientGroup.mk x)
  have hf₀ : IsLocallyConstant f₀ :=
    (IsLocallyConstant.iff_continuous f₀).2 (f.continuous.comp QuotientGroup.continuous_mk)
  obtain ⟨U, g₀, hg₀⟩ := hf₀.exists_comp_quotientMk_eq
  have hU_le : U.toSubgroup ≤ TauCeti.rightTranslationStabilizer f₀ := by
    intro u hu
    rw [TauCeti.mem_rightTranslationStabilizer]
    intro x
    have hq : (QuotientGroup.mk (x * u) : G ⧸ U.toSubgroup) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      simpa using hu
    calc
      f₀ (x * u) = g₀ (QuotientGroup.mk (x * u)) := (congrFun hg₀ (x * u)).symm
      _ = g₀ (QuotientGroup.mk x) := congrArg g₀ hq
      _ = f₀ x := congrFun hg₀ x
  have hH_le : H ≤ TauCeti.rightTranslationStabilizer f₀ := by
    intro h hh
    rw [TauCeti.mem_rightTranslationStabilizer]
    intro x
    change f (QuotientGroup.mk (x * h)) = f (QuotientGroup.mk x)
    congr 1
    rw [QuotientGroup.eq]
    simpa using hh
  have hUH_le : U.toSubgroup ⊔ H ≤ TauCeti.rightTranslationStabilizer f₀ := sup_le hU_le hH_le
  have hUH_open : IsOpen ((U.toSubgroup ⊔ H : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_left U.isOpen'
  have : DiscreteTopology (G ⧸ (U.toSubgroup ⊔ H)) := QuotientGroup.discreteTopology hUH_open
  have hfin : Finite (G ⧸ (U.toSubgroup ⊔ H)) := finite_of_compact_of_discrete
  have hrel : ∀ x y : G, QuotientGroup.leftRel (U.toSubgroup ⊔ H) x y → f₀ x = f₀ y := by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ TauCeti.rightTranslationStabilizer f₀ :=
      hUH_le (QuotientGroup.leftRel_apply.mp hxy)
    simpa using (TauCeti.mem_rightTranslationStabilizer.mp hmem x).symm
  let g : C(G ⧸ (U.toSubgroup ⊔ H), B) :=
    ⟨fun q ↦ Quotient.liftOn' q f₀ hrel, continuous_of_discreteTopology⟩
  refine ⟨U, g, hfin, ContinuousMap.ext fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
      change g (Subgroup.quotientMapOfLE le_sup_right (QuotientGroup.mk x)) =
        f (QuotientGroup.mk x)
      rw [Subgroup.quotientMapOfLE_apply_mk]
      rfl

/-- **Directed-colimit presentation of `C(G ⧸ H, B)` as a ring**: for a compact topological group
`G`, any subgroup `H ≤ G`, and a discrete ring `B`, `C(G ⧸ H, B)` is the supremum of the images of
the finite-quotient rings `C(G ⧸ (U ⊔ H), B)` over all open normal subgroups `U` of `G`. -/
theorem iSup_range_compRightRingHom_quotientSup_eq_top (H : Subgroup G) (B : Type*)
    [TopologicalSpace B] [DiscreteTopology B] [Ring B] [IsTopologicalRing B] :
    (⨆ U : OpenNormalSubgroup G,
      (ContinuousMap.compRightRingHom B
        (quotientMapOfLEContinuousMap (K := H) (H := U.toSubgroup ⊔ H) le_sup_right)).range) =
      ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨U, g, -, hg⟩ := exists_openNormalSubgroup_factor_continuousMap H f
  exact le_iSup (fun V : OpenNormalSubgroup G ↦
    (ContinuousMap.compRightRingHom B
      (quotientMapOfLEContinuousMap (K := H) (H := V.toSubgroup ⊔ H) le_sup_right)).range)
    U ⟨g, hg⟩

/-- **Directed-colimit presentation of `C(G ⧸ H, B)` as an `R`-algebra**: for a compact topological
group `G`, any subgroup `H ≤ G`, and a discrete `R`-algebra `B`, `C(G ⧸ H, B)` is the supremum of
the images of the finite-quotient algebras `C(G ⧸ (U ⊔ H), B)` over all open normal subgroups `U`
of `G`. -/
theorem iSup_range_compRightAlgHom_quotientSup_eq_top (R : Type*) [CommSemiring R]
    (H : Subgroup G) (B : Type*) [TopologicalSpace B] [DiscreteTopology B] [Semiring B]
    [Algebra R B] [IsTopologicalSemiring B] :
    (⨆ U : OpenNormalSubgroup G,
      (ContinuousMap.compRightAlgHom R B
        (quotientMapOfLEContinuousMap (K := H) (H := U.toSubgroup ⊔ H) le_sup_right)).range) =
      ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨U, g, -, hg⟩ := exists_openNormalSubgroup_factor_continuousMap H f
  exact le_iSup (fun V : OpenNormalSubgroup G ↦
    (ContinuousMap.compRightAlgHom R B
      (quotientMapOfLEContinuousMap (K := H) (H := V.toSubgroup ⊔ H) le_sup_right)).range)
    U ⟨g, hg⟩

end OpenNormalQuotientColimit

end Subgroup

namespace TauCeti.FiniteQuotientTower

section SequentialColimit

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {A : ℕ → Type*} [∀ n, Group (A n)] [∀ n, TopologicalSpace (A n)] [∀ n, DiscreteTopology (A n)]

/-- **Sequential finite-quotient factorization**: given a tower of finite quotients
`T : FiniteQuotientTower G A` presenting a compact group `G = lim_k A_k` with kernels
`U_k = T.ker k`, every continuous map `f : C(G ⧸ H, B)` into a discrete space `B` factors through
the finite discrete quotient `G ⧸ (U_k ⊔ H)` for some `k : ℕ`. -/
theorem exists_factor_quotient_continuousMap (T : FiniteQuotientTower G A) (H : Subgroup G)
    {B : Type*} [TopologicalSpace B] [DiscreteTopology B] (f : C(G ⧸ H, B)) :
    ∃ (k : ℕ) (g : C(G ⧸ ((T.ker k).toSubgroup ⊔ H), B)),
      Finite (G ⧸ ((T.ker k).toSubgroup ⊔ H)) ∧
        g.comp (Subgroup.quotientMapOfLEContinuousMap (K := H)
          (H := (T.ker k).toSubgroup ⊔ H) le_sup_right) = f := by
  have : IsTopologicalGroup G := T.isTopologicalGroup
  obtain ⟨U, gU, -, hgU⟩ := Subgroup.exists_openNormalSubgroup_factor_continuousMap H f
  obtain ⟨k, hk⟩ := T.exists_ker_le_of_isOpen U.isOpen'
  have hle : (T.ker k).toSubgroup ⊔ H ≤ U.toSubgroup ⊔ H := sup_le_sup_right hk H
  have hopen : IsOpen (((T.ker k).toSubgroup ⊔ H : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_left (T.ker k).isOpen'
  have : DiscreteTopology (G ⧸ ((T.ker k).toSubgroup ⊔ H)) :=
    QuotientGroup.discreteTopology hopen
  have hfin : Finite (G ⧸ ((T.ker k).toSubgroup ⊔ H)) := finite_of_compact_of_discrete
  refine ⟨k, gU.comp (Subgroup.quotientMapOfLEContinuousMap hle), hfin, ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with
  | H x =>
      have hx := congrArg (fun φ : C(G ⧸ H, B) ↦ φ (QuotientGroup.mk x)) hgU
      simpa [Subgroup.quotientMapOfLE_apply_mk] using hx

/-- **Sequential directed-colimit presentation of `C(G ⧸ H, B)`**: for a compact group `G`
presented by a `FiniteQuotientTower` `T` and a discrete ring `B`, `C(G ⧸ H, B)` is the supremum of
the images of the finite-quotient rings `C(G ⧸ (T.ker k ⊔ H), B)` over `k : ℕ`. -/
theorem iSup_range_compRightRingHom_quotientSup_eq_top (T : FiniteQuotientTower G A)
    (H : Subgroup G) (B : Type*) [TopologicalSpace B] [DiscreteTopology B] [Ring B]
    [IsTopologicalRing B] :
    (⨆ k : ℕ,
      (ContinuousMap.compRightRingHom B
        (Subgroup.quotientMapOfLEContinuousMap (K := H)
          (H := (T.ker k).toSubgroup ⊔ H) le_sup_right)).range) =
      ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨k, g, -, hg⟩ := T.exists_factor_quotient_continuousMap H f
  exact le_iSup (fun m : ℕ ↦
    (ContinuousMap.compRightRingHom B
      (Subgroup.quotientMapOfLEContinuousMap (K := H)
        (H := (T.ker m).toSubgroup ⊔ H) le_sup_right)).range)
    k ⟨g, hg⟩

end SequentialColimit

end TauCeti.FiniteQuotientTower

namespace Subgroup

section ProfiniteWitness

/-- Concrete `[Nontrivial]` non-open closed subgroup witness for the Ribes–Zalesskii mapping
retraction: in the infinite profinite group `G = ℕ → ℤ_[2]ˣ`, the subgroup
`H = {g | ∀ n, g (2 * n) = 1}` is closed, not open, has nontrivial quotient `G ⧸ H`, and induces
a split ring retraction `C(G ⧸ H, ℤ) →+* C(G, ℤ) →+* C(G ⧸ H, ℤ)` on the nontrivial ring
`C(G ⧸ H, ℤ)`. -/
theorem profiniteNonOpenSubgroup_retract_witness :
    let G := ℕ → ℤ_[2]ˣ
    let H : Subgroup G :=
      { carrier := {g | ∀ n : ℕ, g (2 * n) = 1}
        mul_mem' := fun ha hb n ↦ by rw [Pi.mul_apply, ha n, hb n, mul_one]
        one_mem' := fun _ ↦ rfl
        inv_mem' := fun ha n ↦ by rw [Pi.inv_apply, ha n, inv_one] }
    ∃ hH : IsClosed (H : Set G),
      ¬ IsOpen (H : Set G) ∧
      Nontrivial (G ⧸ H) ∧
      (ContinuousMap.compRightRingHom ℤ (H.profiniteContinuousSection hH)).comp
          (ContinuousMap.compRightRingHom ℤ H.quotientMkContinuousMap) =
        RingHom.id C(G ⧸ H, ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro G H
  have hneg_ne_one : (-1 : ℤ_[2]ˣ) ≠ 1 := by
    intro hEq
    have hVal : (-1 : ℤ_[2]) = 1 := congrArg Units.val hEq
    have h2 : (2 : ℤ_[2]) = 0 := by linear_combination -hVal
    exact (two_ne_zero : (2 : ℤ_[2]) ≠ 0) h2
  have hH : IsClosed (H : Set G) := by
    have hEq : (H : Set G) = ⋂ n : ℕ, (fun g : G ↦ g (2 * n)) ⁻¹' {1} := by
      ext g
      simp [H]
    rw [hEq]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_apply (2 * n))
  have hNotOpen : ¬ IsOpen (H : Set G) := by
    intro hOpen
    have hMem : (H : Set G) ∈ nhds (1 : G) := hOpen.mem_nhds H.one_mem
    rw [nhds_pi, Filter.mem_pi'] at hMem
    obtain ⟨I, t, ht, hsub⟩ := hMem
    let k : ℕ := I.sup id + 1
    let g : G := fun m ↦ if m = 2 * k then (-1 : ℤ_[2]ˣ) else 1
    have hg_mem : g ∈ Set.pi (I : Set ℕ) t := by
      intro m hm
      have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
      have hne : m ≠ 2 * k := by omega
      have h1 : (1 : ℤ_[2]ˣ) ∈ t m := mem_of_mem_nhds (ht m)
      simpa [g, hne] using h1
    have hgH : g ∈ H := hsub hg_mem
    have hg2k : g (2 * k) = 1 := hgH k
    simp [g] at hg2k
  have hNontriv : Nontrivial (G ⧸ H) := by
    refine ⟨⟨QuotientGroup.mk (1 : G), QuotientGroup.mk (fun _ ↦ (-1 : ℤ_[2]ˣ)), ?_⟩⟩
    intro heq
    have hmem : (1 : G)⁻¹ * (fun _ ↦ (-1 : ℤ_[2]ˣ)) ∈ H := QuotientGroup.eq.mp heq
    exact hneg_ne_one (by simpa using hmem 0)
  exact ⟨hH, hNotOpen, hNontriv, H.profiniteQuotient_compRightRingHom_retract hH ℤ⟩

end ProfiniteWitness

end Subgroup

/-! ### 2. Retract Permanence and Base-Change Cancellation for Descendability -/

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory Preadditive Pretriangulated ZeroObject
open scoped MonObj ModObj

section RetractAndBaseChangeDescendability

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- **Retract permanence of descendability**: if `X` is a retract of `Y` (`Retract X Y`) and `X`
admits descent, then `Y` admits descent. -/
theorem admitsDescent_of_retract {X Y : C} (r : Retract X Y) (hX : AdmitsDescent X) :
    AdmitsDescent Y := by
  rw [admitsDescent_iff] at hX ⊢
  intro P hP hPY
  exact hX P hP (P.prop_of_retract r hPY)

/-- **Split-unit descendability**: if the monoidal unit `𝟙_ C` is a retract of `B`, then `B` admits
descent. -/
theorem admitsDescent_of_retract_unit {B : C} (r : Retract (𝟙_ C) B) : AdmitsDescent B :=
  admitsDescent_of_retract r admitsDescent_unit

/-- Any object `B` admitting a split monomorphism `𝟙_ C ⟶ B` admits descent. -/
theorem admitsDescent_of_isSplitMono_unit {B : C} (f : 𝟙_ C ⟶ B) [IsSplitMono f] :
    AdmitsDescent B :=
  admitsDescent_of_retract_unit ⟨f, retraction f, IsSplitMono.id f⟩

/-- **Module-to-monoid descent**: if `M` is a left module over a monoid object `B` and `M` admits
descent, then `B` admits descent. -/
theorem admitsDescent_of_modObj {B M : C} [MonObj B] [ModObj B M] (hM : AdmitsDescent M) :
    AdmitsDescent B := by
  rw [admitsDescent_iff] at hM ⊢
  intro P hP hPB
  exact hM P hP (P.prop_of_modObj_of_isThickTensorIdeal (B := B) (M := M) hPB)

/-- **Split monoid-retract equivalence**: if `X` is a retract of `Y` via a monoid homomorphism
`r.i : X ⟶ Y`, then `X` admits descent if and only if `Y` admits descent. -/
theorem admitsDescent_iff_of_monHom_retract {X Y : C} [MonObj X] [MonObj Y]
    (r : Retract X Y) [IsMonHom r.i] :
    AdmitsDescent X ↔ AdmitsDescent Y :=
  ⟨admitsDescent_of_retract r, admitsDescent_of_monHom r.i⟩

end RetractAndBaseChangeDescendability

section BaseChangeCancellation

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [BraidedCategory D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated D]

/-- **Base-change descent of descendability**: if `U : D ⥤ C` is a lax monoidal triangulated
restriction functor preserving zero morphisms with `AdmitsDescent (U.obj (𝟙_ D))`, `E : C` and
`E' : D` are monoid objects linked by a monoid homomorphism `ι : E ⟶ U.obj E'`, and `E'` admits
descent in `D`, then `E` admits descent in `C`. -/
theorem admitsDescent_of_laxMonoidal_monHom
    (U : D ⥤ C) [U.LaxMonoidal] [U.CommShift ℤ] [U.IsTriangulated] [U.PreservesZeroMorphisms]
    (hU : AdmitsDescent (U.obj (𝟙_ D)))
    {E : C} [MonObj E] {E' : D} [MonObj E'] [MonObj (U.obj E')]
    (ι : E ⟶ U.obj E') [IsMonHom ι]
    (hE' : AdmitsDescent E') :
    AdmitsDescent E :=
  admitsDescent_of_monHom ι (admitsDescent_comp U hU hE')

/-- **Base-change retract descent**: in the setting of `admitsDescent_of_laxMonoidal_monHom`, if
some descendable object `X : D` is a retract of `E'`, then `E` admits descent in `C`. -/
theorem admitsDescent_of_baseChange_retract
    (U : D ⥤ C) [U.LaxMonoidal] [U.CommShift ℤ] [U.IsTriangulated] [U.PreservesZeroMorphisms]
    (hU : AdmitsDescent (U.obj (𝟙_ D)))
    {E : C} [MonObj E] {E' X : D} [MonObj E'] [MonObj (U.obj E')]
    (ι : E ⟶ U.obj E') [IsMonHom ι]
    (r : Retract X E') (hX : AdmitsDescent X) :
    AdmitsDescent E :=
  admitsDescent_of_laxMonoidal_monHom U hU ι (admitsDescent_of_retract r hX)

/-- **Base-change split-unit descent**: if `U : D ⥤ C` is a lax monoidal triangulated restriction
functor preserving zero morphisms with `AdmitsDescent (U.obj (𝟙_ D))`, `ι : E ⟶ U.obj E'` is a
monoid homomorphism, and `𝟙_ D` is a retract of `E'` in `D`, then `E` admits descent in `C`. -/
theorem admitsDescent_of_baseChange_retract_unit
    (U : D ⥤ C) [U.LaxMonoidal] [U.CommShift ℤ] [U.IsTriangulated] [U.PreservesZeroMorphisms]
    (hU : AdmitsDescent (U.obj (𝟙_ D)))
    {E : C} [MonObj E] {E' : D} [MonObj E'] [MonObj (U.obj E')]
    (ι : E ⟶ U.obj E') [IsMonHom ι]
    (r : Retract (𝟙_ D) E') :
    AdmitsDescent E :=
  admitsDescent_of_baseChange_retract U hU ι r admitsDescent_unit

end BaseChangeCancellation

section TwoStageCancellation

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  {D' : Type u₃} [Category.{v₃} D'] [HasZeroObject D'] [Preadditive D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [MonoidalCategory D']
  [BraidedCategory D']
  [∀ X : D', (tensorLeft X).CommShift ℤ] [∀ X : D', (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated D']

/-- **Two-stage base-change retract cancellation**: modeling a composite of algebra extensions
`A → B → C` where `A → C` is represented by `C_obj : C_A` (`AdmitsDescent C_obj`), `B → C` in
`Mod_A` is a monoid homomorphism `f : U_B.obj (𝟙_ D_B) ⟶ C_obj`, base change `F : C_A ⥤ D_B`
carries `C_obj` to `U'.obj (𝟙_ D')` along a lax monoidal triangulated restriction `U' : D' ⥤ D_B`,
and `E : D_B` (representing `B → C` in `Mod_B`) admits a monoid homomorphism `ι : E ⟶ U'.obj E'`
into a monoid object `E' : D'` having `𝟙_ D'` as a retract, all three extensions admit descent:
`U_B.obj (𝟙_ D_B)` in `C_A`, `U'.obj (𝟙_ D')` in `D_B`, and `E` in `D_B`. -/
theorem admitsDescent_twoStage_baseChange_retract_unit
    (U_B : D ⥤ C) (F : C ⥤ D) [F.Monoidal] [Functor.CommShift F ℤ] [F.IsTriangulated]
    (U' : D' ⥤ D) [U'.LaxMonoidal] [Functor.CommShift U' ℤ] [U'.IsTriangulated]
    [U'.PreservesZeroMorphisms]
    {C_obj : C} [MonObj (U_B.obj (𝟙_ D))] [MonObj C_obj]
    (f : U_B.obj (𝟙_ D) ⟶ C_obj) [IsMonHom f] (hAC : AdmitsDescent C_obj)
    (e' : U'.obj (𝟙_ D') ≅ F.obj C_obj)
    {E : D} [MonObj E] {E' : D'} [MonObj E'] [MonObj (U'.obj E')]
    (ι : E ⟶ U'.obj E') [IsMonHom ι]
    (r : Retract (𝟙_ D') E') :
    AdmitsDescent (U_B.obj (𝟙_ D)) ∧ AdmitsDescent (U'.obj (𝟙_ D')) ∧ AdmitsDescent E := by
  have hAB : AdmitsDescent (U_B.obj (𝟙_ D)) := admitsDescent_of_monHom f hAC
  have hBBase : AdmitsDescent (U'.obj (𝟙_ D')) :=
    (admitsDescent_iff_of_iso e').2 (admitsDescent_map F hAC)
  have hBC : AdmitsDescent E := admitsDescent_of_baseChange_retract_unit U' hBBase ι r
  exact ⟨hAB, hBBase, hBC⟩

end TwoStageCancellation

section DescendabilityWitnesses

/-- Associativity helper for a single projection `p : B ⟶ 𝟙_ C` in `biprodUnitMonObj`. -/
private lemma mul_assoc_proj_eq {B : PeriodicVectorCat ℚ}
    (p : B ⟶ 𝟙_ (PeriodicVectorCat ℚ)) :
    ((p ⊗ₘ p) ▷ B) ≫ ((λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom ▷ B) ≫
        (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) ⊗ₘ p) ≫ (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom =
      (α_ B B B).hom ≫ (B ◁ (p ⊗ₘ p)) ≫ (B ◁ (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom) ≫
        (p ⊗ₘ 𝟙 (𝟙_ (PeriodicVectorCat ℚ))) ≫ (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom := by
  let I := 𝟙_ (PeriodicVectorCat ℚ)
  have hL :
      ((p ⊗ₘ p) ▷ B) ≫ ((λ_ I).hom ▷ B) ≫ (𝟙 I ⊗ₘ p) =
        ((p ⊗ₘ p) ⊗ₘ p) ≫ ((λ_ I).hom ▷ I) := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [I, comp_id, id_comp]
  have hR :
      (B ◁ (p ⊗ₘ p)) ≫ (B ◁ (λ_ I).hom) ≫ (p ⊗ₘ 𝟙 I) =
        (p ⊗ₘ (p ⊗ₘ p)) ≫ (I ◁ (λ_ I).hom) := by
    rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [I, comp_id, id_comp]
  calc
    ((p ⊗ₘ p) ▷ B) ≫ ((λ_ I).hom ▷ B) ≫ (𝟙 I ⊗ₘ p) ≫ (λ_ I).hom
      = (((p ⊗ₘ p) ▷ B) ≫ ((λ_ I).hom ▷ B) ≫ (𝟙 I ⊗ₘ p)) ≫ (λ_ I).hom := by simp only [assoc]
    _ = ((p ⊗ₘ p) ⊗ₘ p) ≫ ((λ_ I).hom ▷ I) ≫ (λ_ I).hom := by rw [hL, assoc]
    _ = ((p ⊗ₘ p) ⊗ₘ p) ≫ (α_ I I I).hom ≫ (I ◁ (λ_ I).hom) ≫ (λ_ I).hom := by
          congr 1; monoidal
    _ = (α_ B B B).hom ≫ (p ⊗ₘ (p ⊗ₘ p)) ≫ (I ◁ (λ_ I).hom) ≫ (λ_ I).hom := by
          rw [← associator_naturality_assoc p p p]
    _ = (α_ B B B).hom ≫ (((p ⊗ₘ (p ⊗ₘ p)) ≫ (I ◁ (λ_ I).hom)) ≫ (λ_ I).hom) := by
          simp only [assoc]
    _ = (α_ B B B).hom ≫ ((B ◁ (p ⊗ₘ p)) ≫ (B ◁ (λ_ I).hom) ≫ (p ⊗ₘ 𝟙 I)) ≫ (λ_ I).hom := by
          rw [← hR]
    _ = (α_ B B B).hom ≫ (B ◁ (p ⊗ₘ p)) ≫ (B ◁ (λ_ I).hom) ≫ (p ⊗ₘ 𝟙 I) ≫ (λ_ I).hom := by
          simp only [assoc]

/-- Product-ring monoid structure on `𝟙 ⊞ 𝟙` in `PeriodicVectorCat ℚ`, with diagonal unit and
componentwise multiplication. -/
@[instance_reducible]
noncomputable def PeriodicVectorCat.biprodUnitMonObj :
    MonObj (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) where
  one := biprod.lift (𝟙 (𝟙_ (PeriodicVectorCat ℚ))) (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))
  mul :=
    (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom ≫ biprod.inl +
      (biprod.snd ⊗ₘ biprod.snd) ≫ (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom ≫ biprod.inr
  one_mul := by
    apply biprod.hom_ext
    · simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, biprod.inl_fst,
        biprod.inr_fst, comp_id, comp_zero, add_zero]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, biprod.lift_fst, id_comp,
        id_tensorHom, ← leftUnitor_naturality]
    · simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, biprod.inl_snd,
        biprod.inr_snd, comp_id, comp_zero, zero_add]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, biprod.lift_snd, id_comp,
        id_tensorHom, ← leftUnitor_naturality]
  mul_one := by
    apply biprod.hom_ext
    · simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, biprod.inl_fst,
        biprod.inr_fst, comp_id, comp_zero, add_zero]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp, biprod.lift_fst,
        tensorHom_id, unitors_equal, ← rightUnitor_naturality]
    · simp only [Preadditive.comp_add, Preadditive.add_comp, assoc, biprod.inl_snd,
        biprod.inr_snd, comp_id, comp_zero, zero_add]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp, biprod.lift_snd,
        tensorHom_id, unitors_equal, ← rightUnitor_naturality]
  mul_assoc := by
    let I := 𝟙_ (PeriodicVectorCat ℚ)
    let B := I ⊞ I
    let p₁ : B ⟶ I := biprod.fst
    let p₂ : B ⟶ I := biprod.snd
    let i₁ : I ⟶ B := biprod.inl
    let i₂ : I ⟶ B := biprod.inr
    apply biprod.hom_ext
    · change (((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ▷ B) ≫
          ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ≫ p₁ =
        (α_ B B B).hom ≫
          (B ◁ ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂)) ≫
          ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ≫ p₁
      have hi1p1 : i₁ ≫ p₁ = 𝟙 I := biprod.inl_fst
      have hi2p1 : i₂ ≫ p₁ = 0 := biprod.inr_fst
      simp only [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
        MonoidalPreadditive.whiskerLeft_add, assoc, hi1p1, hi2p1, comp_id, comp_zero, add_zero]
      have h1 :
          (((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁) ▷ B) ≫ (p₁ ⊗ₘ p₁) =
            ((p₁ ⊗ₘ p₁) ▷ B) ≫ ((λ_ I).hom ▷ B) ≫ (𝟙 I ⊗ₘ p₁) := by
        rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc]
        congr 2
        rw [← tensorHom_id, tensorHom_comp_tensorHom, hi1p1, id_comp]
      have h2 :
          (((p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ▷ B) ≫ (p₁ ⊗ₘ p₁) = 0 := by
        rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc]
        rw [← tensorHom_id (f := i₂), tensorHom_comp_tensorHom, hi2p1,
          MonoidalPreadditive.zero_tensor, comp_zero, comp_zero]
      have h3 :
          (B ◁ ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁)) ≫ (p₁ ⊗ₘ p₁) =
            (B ◁ (p₁ ⊗ₘ p₁)) ≫ (B ◁ (λ_ I).hom) ≫ (p₁ ⊗ₘ 𝟙 I) := by
        rw [whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]
        congr 2
        rw [← id_tensorHom, tensorHom_comp_tensorHom, hi1p1, id_comp]
      have h4 :
          (B ◁ ((p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂)) ≫ (p₁ ⊗ₘ p₁) = 0 := by
        rw [whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]
        rw [← id_tensorHom (f := i₂), tensorHom_comp_tensorHom, hi2p1,
          MonoidalPreadditive.tensor_zero, comp_zero, comp_zero]
      rw [← assoc _ (p₁ ⊗ₘ p₁), h1, ← assoc _ (p₁ ⊗ₘ p₁), h2, zero_comp, add_zero,
        ← assoc (B ◁ _) (p₁ ⊗ₘ p₁), h3, ← assoc (B ◁ _) (p₁ ⊗ₘ p₁), h4,
        zero_comp, comp_zero, add_zero]
      simpa only [assoc] using mul_assoc_proj_eq p₁
    · change (((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ▷ B) ≫
          ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ≫ p₂ =
        (α_ B B B).hom ≫
          (B ◁ ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂)) ≫
          ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁ + (p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ≫ p₂
      have hi1p2 : i₁ ≫ p₂ = 0 := biprod.inl_snd
      have hi2p2 : i₂ ≫ p₂ = 𝟙 I := biprod.inr_snd
      simp only [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
        MonoidalPreadditive.whiskerLeft_add, assoc, hi1p2, hi2p2, comp_id, comp_zero, zero_add]
      have h1 :
          (((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁) ▷ B) ≫ (p₂ ⊗ₘ p₂) = 0 := by
        rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc]
        rw [← tensorHom_id (f := i₁), tensorHom_comp_tensorHom, hi1p2,
          MonoidalPreadditive.zero_tensor, comp_zero, comp_zero]
      have h2 :
          (((p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂) ▷ B) ≫ (p₂ ⊗ₘ p₂) =
            ((p₂ ⊗ₘ p₂) ▷ B) ≫ ((λ_ I).hom ▷ B) ≫ (𝟙 I ⊗ₘ p₂) := by
        rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc]
        congr 2
        rw [← tensorHom_id, tensorHom_comp_tensorHom, hi2p2, id_comp]
      have h3 :
          (B ◁ ((p₁ ⊗ₘ p₁) ≫ (λ_ I).hom ≫ i₁)) ≫ (p₂ ⊗ₘ p₂) = 0 := by
        rw [whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]
        rw [← id_tensorHom (f := i₁), tensorHom_comp_tensorHom, hi1p2,
          MonoidalPreadditive.tensor_zero, comp_zero, comp_zero]
      have h4 :
          (B ◁ ((p₂ ⊗ₘ p₂) ≫ (λ_ I).hom ≫ i₂)) ≫ (p₂ ⊗ₘ p₂) =
            (B ◁ (p₂ ⊗ₘ p₂)) ≫ (B ◁ (λ_ I).hom) ≫ (p₂ ⊗ₘ 𝟙 I) := by
        rw [whiskerLeft_comp, whiskerLeft_comp, assoc, assoc]
        congr 2
        rw [← id_tensorHom, tensorHom_comp_tensorHom, hi2p2, id_comp]
      rw [← assoc _ (p₂ ⊗ₘ p₂), h1, zero_comp, zero_add, ← assoc _ (p₂ ⊗ₘ p₂), h2,
        ← assoc (B ◁ _) (p₂ ⊗ₘ p₂), h3, zero_comp, comp_zero, zero_add,
        ← assoc (B ◁ _) (p₂ ⊗ₘ p₂), h4]
      simpa only [assoc] using mul_assoc_proj_eq p₂

/-- **Cancellation and contravariant-retract counterexample**:
1. In `PeriodicVectorCat ℚ`, `B = 𝟙 ⊞ 𝟙` carries a monoid structure (`biprodUnitMonObj`) for
   which the first projection `biprod.fst : B ⟶ 𝟙` is a monoid homomorphism satisfying
   `η[B] ≫ biprod.fst = 𝟙 𝟙`, while both `B` and `𝟙` admit descent.
2. In `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` (modeling modules over `ℚ × ℚ`), the quotient
   algebra `(𝟙, 0)` corresponding to `biprod.fst` is a retract of `(𝟙, 𝟙)` (which admits descent),
   yet `(𝟙, 0)` is neither faithful nor descendable. -/
theorem PeriodicVectorCat.cancellation_counterexample :
    ∃ _ : MonObj (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)),
      IsMonHom (biprod.fst : 𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ) ⟶
          𝟙_ (PeriodicVectorCat ℚ)) ∧
        η[𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)] ≫ biprod.fst =
          𝟙 (𝟙_ (PeriodicVectorCat ℚ)) ∧
        AdmitsDescent (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) ∧
        Nonempty (Retract (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
          (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ))
          (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))) ∧
        AdmitsDescent (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
          (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) ∧
        ¬ IsFaithfulObj (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
          (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ∧
        ¬ AdmitsDescent (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
          (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) := by
  refine ⟨PeriodicVectorCat.biprodUnitMonObj, ?_⟩
  let _ : MonObj (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) :=
    PeriodicVectorCat.biprodUnitMonObj
  have hMonHom : @IsMonHom _ _ _ _ _ PeriodicVectorCat.biprodUnitMonObj _
      (biprod.fst :
        𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) :=
    { one_hom := by
        dsimp only [MonObj.one, PeriodicVectorCat.biprodUnitMonObj]
        exact biprod.lift_fst _ _
      mul_hom := by
        dsimp only [MonObj.mul, PeriodicVectorCat.biprodUnitMonObj]
        simp only [Preadditive.add_comp, assoc, biprod.inl_fst, biprod.inr_fst, comp_id,
          comp_zero, add_zero] }
  have hComp : @MonObj.one _ _ _ _ PeriodicVectorCat.biprodUnitMonObj ≫
      (biprod.fst :
        𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) =
      𝟙 (𝟙_ (PeriodicVectorCat ℚ)) := hMonHom.one_hom
  have hRet : Retract (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
      (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ))
      (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) :=
    { i := (𝟙 (𝟙_ (PeriodicVectorCat ℚ)), 0)
      r := (𝟙 (𝟙_ (PeriodicVectorCat ℚ)), 0)
      retract := by ext; simp }
  have hNotFaith : ¬ IsFaithfulObj (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
      (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) := by
    intro hF
    have hZ : IsZero (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
        ((𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ⊗
          ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))) := by
      have h1 : IsZero (𝟙_ (PeriodicVectorCat ℚ) ⊗ (0 : PeriodicVectorCat ℚ)) :=
        isZero_tensorLeft _ (isZero_zero _)
      have h2 : IsZero ((0 : PeriodicVectorCat ℚ) ⊗ 𝟙_ (PeriodicVectorCat ℚ)) :=
        isZero_tensorRight (isZero_zero _) _
      exact
        { unique_to := fun _ ↦ ⟨⟨⟨(0, 0)⟩, fun f ↦
            Prod.hom_ext (h1.eq_of_src f.1 0) (h2.eq_of_src f.2 0)⟩⟩
          unique_from := fun _ ↦ ⟨⟨⟨(0, 0)⟩, fun f ↦
            Prod.hom_ext (h1.eq_of_tgt f.1 0) (h2.eq_of_tgt f.2 0)⟩⟩ }
    have h01 : IsZero (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)
        ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) := hF _ hZ
    have hUnitZero : IsZero (𝟙_ (PeriodicVectorCat ℚ)) :=
      (CategoryTheory.Prod.snd (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)).map_isZero h01
    exact PeriodicVectorCat.not_isZero_unit ℚ hUnitZero
  exact ⟨hMonHom, hComp, PeriodicVectorCat.admitsDescent_biprod_unit, ⟨hRet⟩,
    PeriodicVectorCat.prod_admitsDescent_witness.1, hNotFaith,
    PeriodicVectorCat.prod_admitsDescent_witness.2⟩

/-- Positive `[Nontrivial]` witness of `admitsDescent_of_retract_unit` and
`admitsDescent_of_baseChange_retract_unit` on `PeriodicVectorCat ℚ`: the monoid object `𝟙 ⊞ 𝟙`
receives `𝟙` as a retract via `biprod.inl`/`biprod.fst` and admits descent. -/
theorem PeriodicVectorCat.baseChange_retract_witness :
    Nonempty (Retract (𝟙_ (PeriodicVectorCat ℚ))
        (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ))) ∧
      AdmitsDescent (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) := by
  let _ : MonObj (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) :=
    PeriodicVectorCat.biprodUnitMonObj
  have hRet : Retract (𝟙_ (PeriodicVectorCat ℚ))
      (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) :=
    { i := biprod.inl
      r := biprod.fst
      retract := biprod.inl_fst }
  exact ⟨⟨hRet⟩, @admitsDescent_of_baseChange_retract_unit
    (PeriodicVectorCat ℚ) _ _ _ _ _ _ _
    (PeriodicVectorCat ℚ) _ _ _ _ _ _ _ _ _ _ _
    (𝟭 (PeriodicVectorCat ℚ)) _ _ _ _ admitsDescent_unit
    (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) PeriodicVectorCat.biprodUnitMonObj
    (𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ)) PeriodicVectorCat.biprodUnitMonObj
    PeriodicVectorCat.biprodUnitMonObj
    (𝟙 _) inferInstance hRet⟩

end DescendabilityWitnesses

end CategoryTheory

/-! ### 3. Mittag-Leffler Base-Change Invariance, Emmanouil's Theorem, and Finite Towers -/

namespace TauCeti.ModuleTower

open CategoryTheory Opposite TensorProduct

section TensorMittagLeffler

variable {R : Type u} [CommRing R]

/-- Tensor a tower of `R`-modules levelwise on the right with an arbitrary `R`-module `M`. -/
abbrev rTensor (F : ModuleTower.{v} R) (M : Type w) [AddCommGroup M] [Module R M] :
    ModuleTower.{max v w} R where
  obj n := ModuleCat.of R (F.obj n ⊗[R] M)
  map f := ModuleCat.ofHom ((F.map f).hom.rTensor M)
  map_id n := by
    apply ModuleCat.hom_ext
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp [LinearMap.rTensor_comp]

/-- The transitions of `F.rTensor M` are the right tensor products of the transitions of `F`. -/
@[simp]
theorem rTensor_transition (F : ModuleTower.{v} R) (M : Type w) [AddCommGroup M] [Module R M]
    (n : ℕ) : (F.rTensor M).transition n = (F.transition n).rTensor M := by
  rw [transition_def, transition_def]
  exact ModuleCat.hom_ofHom _

/-- The composite transitions of `F.rTensor M` are the right tensor products of the composite
transitions of `F`. -/
@[simp]
theorem rTensor_transitionOfLE (F : ModuleTower.{v} R) (M : Type w) [AddCommGroup M] [Module R M]
    {n k : ℕ} (h : n ≤ k) :
    (F.rTensor M).transitionOfLE h = (F.transitionOfLE h).rTensor M := by
  rw [transitionOfLE_def, transitionOfLE_def]
  exact ModuleCat.hom_ofHom _

/-- The composite transitions of `F.lTensor M` are the left tensor products of the composite
transitions of `F`. -/
@[simp]
theorem lTensor_transitionOfLE (F : ModuleTower.{v} R) (M : Type v) [AddCommGroup M] [Module R M]
    {n k : ℕ} (h : n ≤ k) :
    (F.lTensor M).transitionOfLE h = (F.transitionOfLE h).lTensor M := by
  rw [transitionOfLE_def, transitionOfLE_def]
  exact ModuleCat.hom_ofHom _

/-- Right tensoring preserves equality of ranges `range (f ∘ g) = range f`. -/
private lemma range_rTensor_comp_eq {N₁ N₂ N₃ : Type v} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    {M : Type w} [AddCommGroup M] [Module R M]
    {f : N₂ →ₗ[R] N₁} {g : N₃ →ₗ[R] N₂}
    (h : LinearMap.range (f ∘ₗ g) = LinearMap.range f) :
    LinearMap.range ((f ∘ₗ g).rTensor M) = LinearMap.range (f.rTensor M) := by
  refine le_antisymm ?_ ?_
  · rw [LinearMap.rTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul x m =>
        obtain ⟨y, hy⟩ := h.symm ▸ LinearMap.mem_range_self f x
        exact ⟨y ⊗ₜ[R] m, by simpa [LinearMap.rTensor_tmul] using congrArg (· ⊗ₜ[R] m) hy⟩
    | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add]
        exact Submodule.add_mem _ hw₁ hw₂

/-- Left tensoring preserves equality of ranges `range (f ∘ g) = range f`. -/
private lemma range_lTensor_comp_eq {N₁ N₂ N₃ : Type v} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    {M : Type w} [AddCommGroup M] [Module R M]
    {f : N₂ →ₗ[R] N₁} {g : N₃ →ₗ[R] N₂}
    (h : LinearMap.range (f ∘ₗ g) = LinearMap.range f) :
    LinearMap.range ((f ∘ₗ g).lTensor M) = LinearMap.range (f.lTensor M) := by
  refine le_antisymm ?_ ?_
  · rw [LinearMap.lTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul m x =>
        obtain ⟨y, hy⟩ := h.symm ▸ LinearMap.mem_range_self f x
        exact ⟨m ⊗ₜ[R] y, by simpa [LinearMap.lTensor_tmul] using congrArg (m ⊗ₜ[R] ·) hy⟩
    | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add]
        exact Submodule.add_mem _ hw₁ hw₂

/-- **Mittag-Leffler invariance under right tensoring**: if a tower of `R`-modules `F` is
Mittag-Leffler, then `F.rTensor M` is Mittag-Leffler for every `R`-module `M`. -/
theorem IsMittagLeffler.rTensor {F : ModuleTower.{v} R} (hF : F.IsMittagLeffler)
    (M : Type w) [AddCommGroup M] [Module R M] : (F.rTensor M).IsMittagLeffler := by
  rw [isMittagLeffler_iff_ranges] at hF ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hF n
  refine ⟨m, hnm, fun k hmk ↦ ?_⟩
  rw [rTensor_transitionOfLE, rTensor_transitionOfLE,
    ← F.transitionOfLE_comp_transitionOfLE hnm hmk]
  exact range_rTensor_comp_eq
    (by simpa [F.transitionOfLE_comp_transitionOfLE hnm hmk] using hm k hmk)

/-- **Mittag-Leffler invariance under left tensoring**: if a tower of `R`-modules `F` is
Mittag-Leffler, then `F.lTensor M` is Mittag-Leffler for every `R`-module `M`. -/
theorem IsMittagLeffler.lTensor {F : ModuleTower.{v} R} (hF : F.IsMittagLeffler)
    (M : Type v) [AddCommGroup M] [Module R M] : (F.lTensor M).IsMittagLeffler := by
  rw [isMittagLeffler_iff_ranges] at hF ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hF n
  refine ⟨m, hnm, fun k hmk ↦ ?_⟩
  rw [lTensor_transitionOfLE, lTensor_transitionOfLE,
    ← F.transitionOfLE_comp_transitionOfLE hnm hmk]
  exact range_lTensor_comp_eq
    (by simpa [F.transitionOfLE_comp_transitionOfLE hnm hmk] using hm k hmk)

/-- **Vanishing of `lim¹` after arbitrary right base change**: if `F` is Mittag-Leffler, then
`lim¹ (F.rTensor M) = 0` for every `R`-module `M`. -/
theorem subsingleton_limOne_rTensor_of_isMittagLeffler {F : ModuleTower.{v} R}
    (hF : F.IsMittagLeffler) (M : Type w) [AddCommGroup M] [Module R M] :
    Subsingleton (F.rTensor M).limOne :=
  (F.rTensor M).subsingleton_limOne_of_isMittagLeffler (hF.rTensor M)

/-- **Vanishing of `lim¹` after arbitrary left base change**: if `F` is Mittag-Leffler, then
`lim¹ (F.lTensor M) = 0` for every `R`-module `M`. -/
theorem subsingleton_limOne_lTensor_of_isMittagLeffler {F : ModuleTower.{v} R}
    (hF : F.IsMittagLeffler) (M : Type v) [AddCommGroup M] [Module R M] :
    Subsingleton (F.lTensor M).limOne :=
  (F.lTensor M).subsingleton_limOne_of_isMittagLeffler (hF.lTensor M)

/-- Coordinate evaluation of `finsuppScalarRight` intertwines `rTensor` with `f`. -/
private lemma finsuppScalarRight_rTensor_apply {N₁ N₂ : Type v} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (f : N₁ →ₗ[R] N₂) (t : N₁ ⊗[R] (ℕ →₀ R)) (i : ℕ) :
    TensorProduct.finsuppScalarRight R R N₂ ℕ (f.rTensor (ℕ →₀ R) t) i =
      f (TensorProduct.finsuppScalarRight R R N₁ ℕ t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul x p =>
      simp [TensorProduct.finsuppScalarRight, LinearMap.rTensor_tmul,
        TensorProduct.finsuppRight_apply_tmul_apply]
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- **Emmanouil's theorem (converse direction)**: if `lim¹ (F.rTensor (ℕ →₀ R))` vanishes, then
the tower `F` satisfies the Mittag-Leffler condition. -/
theorem isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp (F : ModuleTower.{v} R)
    (h : Subsingleton (F.rTensor (ℕ →₀ R)).limOne) : F.IsMittagLeffler := by
  classical
  by_contra hNotML
  rw [isMittagLeffler_iff_ranges] at hNotML
  push Not at hNotML
  obtain ⟨n, hn⟩ := hNotML
  have hstep : ∀ m : ℕ, ∀ hnm : n ≤ m,
      ∃ k : ℕ, ∃ hmk : m < k, ∃ a : F.obj (op m),
        F.transitionOfLE hnm a ∉ LinearMap.range (F.transitionOfLE (hnm.trans hmk.le)) := by
    intro m hnm
    obtain ⟨k, hmk, hne⟩ := hn m hnm
    have hlt : LinearMap.range (F.transitionOfLE (hnm.trans hmk)) <
        LinearMap.range (F.transitionOfLE hnm) :=
      lt_of_le_of_ne (F.range_transitionOfLE_le hnm hmk) hne
    have hmk_lt : m < k := by
      rcases eq_or_lt_of_le hmk with rfl | hlt'
      · exact False.elim (hne rfl)
      · exact hlt'
    obtain ⟨y, hy_in, hy_out⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨a, rfl⟩ := hy_in
    exact ⟨k, hmk_lt, a, hy_out⟩
  let seq : ℕ → {m : ℕ // n ≤ m} :=
    Nat.rec ⟨n, le_rfl⟩ fun _ cur ↦
      let k := (hstep cur.1 cur.2).choose
      let hmk := (hstep cur.1 cur.2).choose_spec.choose
      ⟨k, cur.2.trans hmk.le⟩
  let k : ℕ → ℕ := fun i ↦ (seq i).1
  have hk_ge : ∀ i : ℕ, n ≤ k i := fun i ↦ (seq i).2
  have hk_strict : ∀ i : ℕ, k i < k (i + 1) := fun i ↦
    (hstep (seq i).1 (seq i).2).choose_spec.choose
  have hk_strictMono : StrictMono k := strictMono_nat_of_lt_succ hk_strict
  have ha_spec : ∀ i : ℕ, ∃ a : F.obj (op (k i)),
      F.transitionOfLE (hk_ge i) a ∉ LinearMap.range (F.transitionOfLE (hk_ge (i + 1))) :=
    fun i ↦ (hstep (seq i).1 (seq i).2).choose_spec.choose_spec
  choose a ha using ha_spec
  let e (j : ℕ) := TensorProduct.finsuppScalarRight R R (F.obj (op j)) ℕ
  let b : (F.rTensor (ℕ →₀ R)).Product := fun j ↦
    if hj : ∃ i, k i = j then
      (eqToHom (congrArg (fun m ↦ F.obj (op m)) hj.choose_spec)).hom (a hj.choose) ⊗ₜ[R]
        Finsupp.single hj.choose (1 : R)
    else 0
  have hb_at : ∀ i i' : ℕ, e (k i) (b (k i)) i' = if i' = i then a i else 0 := by
    intro i i'
    have hex : ∃ i₀, k i₀ = k i := ⟨i, rfl⟩
    have hch : hex.choose = i := hk_strictMono.injective hex.choose_spec
    have hval : (eqToHom (congrArg (fun m ↦ F.obj (op m)) hex.choose_spec)).hom (a hex.choose) =
        a i := by
      have hcast : ∀ (i₀ : ℕ) (hEq : k i₀ = k i), i₀ = i →
          (eqToHom (congrArg (fun m ↦ F.obj (op m)) hEq)).hom (a i₀) = a i := by
        rintro _ _ rfl
        rfl
      exact hcast hex.choose hex.choose_spec hch
    have hbi : b (k i) = a i ⊗ₜ[R] Finsupp.single i (1 : R) := by
      change (if hj : ∃ i₀, k i₀ = k i then
          (eqToHom (congrArg (fun m ↦ F.obj (op m)) hj.choose_spec)).hom (a hj.choose) ⊗ₜ[R]
            Finsupp.single hj.choose (1 : R)
        else 0) = a i ⊗ₜ[R] Finsupp.single i (1 : R)
      rw [dite_eq_left hex, hval, hch]
    rw [hbi]
    simp only [e, TensorProduct.finsuppScalarRight, LinearEquiv.trans_apply,
      Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
      TensorProduct.finsuppRight_apply_tmul_apply, Finsupp.single_apply]
    by_cases hEq : i = i'
    · subst hEq
      simp
    · have hEq' : i' ≠ i := Ne.symm hEq
      simp [hEq, hEq']
  have hb_other : ∀ {j : ℕ} (i : ℕ), j ≠ k i → e j (b j) i = 0 := by
    intro j i hj
    by_cases hex : ∃ i₀, k i₀ = j
    · have hne : hex.choose ≠ i := fun heq ↦ hj (hex.choose_spec.symm.trans (congrArg k heq))
      have hbj : b j =
          (eqToHom (congrArg (fun m ↦ F.obj (op m)) hex.choose_spec)).hom (a hex.choose) ⊗ₜ[R]
            Finsupp.single hex.choose (1 : R) :=
        dite_eq_left hex
      rw [hbj]
      simp [e, TensorProduct.finsuppScalarRight, hne]
    · have hbj : b j = 0 := dite_eq_right hex
      rw [hbj, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨x, hx⟩ := ((F.rTensor (ℕ →₀ R)).subsingleton_limOne_iff.1 h) b
  let i : ℕ := (e n (x n)).support.sup id + 1
  have hxn_zero : e n (x n) i = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    have hle : i ≤ (e n (x n)).support.sup id := Finset.le_sup (f := id) hmem
    omega
  have htele : ∀ d : ℕ,
      e n (x n) i - F.transitionOfLE (Nat.le_add_right n d) (e (n + d) (x (n + d)) i) =
        ∑ t ∈ Finset.range d,
          F.transitionOfLE (Nat.le_add_right n t) (e (n + t) (b (n + t)) i) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hshift :
            e (n + d) (b (n + d)) i =
              e (n + d) (x (n + d)) i -
                F.transition (n + d) (e (n + d + 1) (x (n + d + 1)) i) := by
          have hjb := congrFun hx (n + d)
          rw [shift_apply, rTensor_transition] at hjb
          rw [← hjb, map_sub, Finsupp.coe_sub, Pi.sub_apply,
            finsuppScalarRight_rTensor_apply (F.transition (n + d))]
        rw [hshift, map_sub, F.transitionOfLE_transition (Nat.le_add_right n d)]
        abel
  let d : ℕ := k (i + 1) - n
  have hd_eq : n + d = k (i + 1) := Nat.add_sub_of_le (hk_ge (i + 1))
  have ht_lt : k i - n < d := by
    have h1 := hk_ge i
    have h2 := hk_strict i
    omega
  have ht_eq : n + (k i - n) = k i := Nat.add_sub_of_le (hk_ge i)
  have hsum_single :
      ∑ t ∈ Finset.range d,
          F.transitionOfLE (Nat.le_add_right n t) (e (n + t) (b (n + t)) i) =
        F.transitionOfLE (hk_ge i) (a i) := by
    rw [Finset.sum_eq_single (k i - n)]
    · have hsub : ∀ {m : ℕ} (hm : n + (k i - n) = m) (hnm : n ≤ m),
          F.transitionOfLE (Nat.le_add_right n (k i - n))
            (e (n + (k i - n)) (b (n + (k i - n))) i) =
          F.transitionOfLE hnm (e m (b m) i) := by
        rintro m rfl hnm
        rfl
      rw [hsub ht_eq (hk_ge i), hb_at i i, ite_eq_left rfl]
    · intro t _ hne
      have hne' : n + t ≠ k i := by
        have := hk_ge i
        omega
      rw [hb_other i hne', map_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.2 ht_lt))
  have hmain := htele d
  rw [hxn_zero, zero_sub, hsum_single] at hmain
  have hcast :
      F.transitionOfLE (Nat.le_add_right n d) (e (n + d) (x (n + d)) i) =
        F.transitionOfLE (hk_ge (i + 1)) (e (k (i + 1)) (x (k (i + 1))) i) := by
    have hsub : ∀ {m : ℕ} (hm : n + d = m) (hnm : n ≤ m),
        F.transitionOfLE (Nat.le_add_right n d) (e (n + d) (x (n + d)) i) =
          F.transitionOfLE hnm (e m (x m) i) := by
      rintro m rfl hnm
      rfl
    exact hsub hd_eq (hk_ge (i + 1))
  rw [hcast] at hmain
  exact ha i ⟨-e (k (i + 1)) (x (k (i + 1))) i, by rw [map_neg, hmain]⟩

/-- **Emmanouil's criterion**: a tower `F` of `R`-modules is Mittag-Leffler if and only if
`lim¹ (F.rTensor (ℕ →₀ R))` vanishes. -/
theorem isMittagLeffler_iff_subsingleton_limOne_rTensor_finsupp (F : ModuleTower.{v} R) :
    F.IsMittagLeffler ↔ Subsingleton (F.rTensor (ℕ →₀ R)).limOne :=
  ⟨fun hF ↦ subsingleton_limOne_rTensor_of_isMittagLeffler hF (ℕ →₀ R),
    isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp F⟩

/-- **Emmanouil's universal base-change characterization**: a tower `F` of `R`-modules is
Mittag-Leffler if and only if `lim¹ (F.rTensor M)` vanishes for every `R`-module `M`. -/
theorem isMittagLeffler_iff_forall_subsingleton_limOne_rTensor (F : ModuleTower.{v} R) :
    F.IsMittagLeffler ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Subsingleton (F.rTensor M).limOne :=
  ⟨fun hF M _ _ ↦ subsingleton_limOne_rTensor_of_isMittagLeffler hF M,
    fun hAll ↦ isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp F (hAll (ℕ →₀ R))⟩

end TensorMittagLeffler

section FiniteAndNonMLTowers

/-- **Finite-module towers are Mittag-Leffler**: over any ring `R`, every tower of finite
`R`-modules satisfies the Mittag-Leffler condition. -/
theorem isMittagLeffler_of_finite {R : Type u} [Ring R] (F : ModuleTower.{v} R)
    [∀ n, Finite (F.obj (op n))] : F.IsMittagLeffler := by
  have : ∀ n, IsArtinian R (F.obj (op n)) := fun _ ↦ isArtinian_of_finite
  exact F.isMittagLeffler_of_isArtinian

/-- **Finite-module towers have universally vanishing base-changed `lim¹`**: over any commutative
ring `R`, a tower of finite `R`-modules has `lim¹ (F.rTensor M) = 0` for every `R`-module `M`. -/
theorem subsingleton_limOne_rTensor_of_finite {R : Type u} [CommRing R] (F : ModuleTower.{v} R)
    [∀ n, Finite (F.obj (op n))] (M : Type w) [AddCommGroup M] [Module R M] :
    Subsingleton (F.rTensor M).limOne :=
  subsingleton_limOne_rTensor_of_isMittagLeffler (isMittagLeffler_of_finite F) M

/-- Composite transitions of `smulTower M a` are scalar multiplication by `a ^ (k - n)`. -/
private lemma smulTower_transitionOfLE {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (a : R) {n k : ℕ} (h : n ≤ k) :
    (smulTower M a).transitionOfLE h = (a ^ (k - n) • LinearMap.id : M →ₗ[R] M) := by
  induction k, h using Nat.le_induction with
  | base =>
      rw [transitionOfLE_refl, Nat.sub_self, pow_zero, one_smul]
      rfl
  | succ k hnk ih =>
      rw [← (smulTower M a).transitionOfLE_comp_transitionOfLE hnk (Nat.le_succ k),
        transitionOfLE_succ, smulTower_transition, ih, Nat.succ_sub hnk, pow_succ]
      ext x
      change a ^ (k - n) • (a • x) = (a ^ (k - n) * a) • x
      rw [mul_smul]

/-- **Non-Mittag-Leffler multiplication towers over integral domains**: for any integral domain `R`
and nonzero non-unit `a : R`, the multiplication-by-`a` tower `smulTower R a` is not
Mittag-Leffler. -/
theorem not_isMittagLeffler_smulTower_of_not_isUnit {R : Type u} [CommRing R] [IsDomain R]
    {a : R} (ha0 : a ≠ 0) (ha : ¬ IsUnit a) : ¬ (smulTower R a).IsMittagLeffler := by
  intro hML
  obtain ⟨m, h0m, hm⟩ := (isMittagLeffler_iff_ranges (smulTower R a)).1 hML 0
  have heq : LinearMap.range (a ^ (m + 1) • LinearMap.id : R →ₗ[R] R) =
      LinearMap.range (a ^ m • LinearMap.id : R →ₗ[R] R) := by
    have h1 := hm (m + 1) (Nat.le_succ m)
    rw [smulTower_transitionOfLE, smulTower_transitionOfLE, Nat.sub_zero, Nat.sub_zero] at h1
    exact h1
  have hmem : a ^ m ∈ LinearMap.range (a ^ (m + 1) • LinearMap.id : R →ₗ[R] R) := by
    rw [heq]
    exact ⟨1, by simp⟩
  obtain ⟨r, hr⟩ := hmem
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, pow_succ, mul_assoc] at hr
  have har : a * r = 1 := mul_left_cancel₀ (pow_ne_zero m ha0) (hr.trans (mul_one _).symm)
  exact ha (isUnit_iff_exists_inv.2 ⟨r, har⟩)

/-- Concrete `[Nontrivial]` witnesses for finite-tower Mittag-Leffler permanence and non-ML
failure over `ℤ`:
1. The finite non-surjective tower `smulTower (ZMod 4) (2 : ℤ)` is Mittag-Leffler, and its base
   change by `ℕ →₀ ℤ` has vanishing `lim¹`.
2. The multiplication-by-`2` tower on `ℤ` (`multiplicationTower (2 : ℤ)`) is not Mittag-Leffler,
   has nontrivial `lim¹`, and its base change by `ℕ →₀ ℤ` also has nontrivial `lim¹`. -/
theorem finite_and_nonMittagLeffler_witness :
    (smulTower (ZMod 4) (2 : ℤ)).IsMittagLeffler ∧
      Subsingleton ((smulTower (ZMod 4) (2 : ℤ)).rTensor (ℕ →₀ ℤ)).limOne ∧
      ¬ (multiplicationTower (2 : ℤ)).IsMittagLeffler ∧
      Nontrivial (multiplicationTower (2 : ℤ)).limOne ∧
      Nontrivial ((multiplicationTower (2 : ℤ)).rTensor (ℕ →₀ ℤ)).limOne := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : ∀ n : ℕ, Finite ((smulTower (ZMod 4) (2 : ℤ)).obj (op n)) :=
    fun _ ↦ inferInstanceAs (Finite (ZMod 4))
  have hFin : (smulTower (ZMod 4) (2 : ℤ)).IsMittagLeffler :=
    isMittagLeffler_of_finite (smulTower (ZMod 4) (2 : ℤ))
  have hFinLimOne : Subsingleton ((smulTower (ZMod 4) (2 : ℤ)).rTensor (ℕ →₀ ℤ)).limOne :=
    subsingleton_limOne_rTensor_of_finite (smulTower (ZMod 4) (2 : ℤ)) (ℕ →₀ ℤ)
  have hNotML : ¬ (multiplicationTower (2 : ℤ)).IsMittagLeffler :=
    not_isMittagLeffler_multiplicationTower 2
  have hNontrivLimOne : Nontrivial (multiplicationTower (2 : ℤ)).limOne :=
    nontrivial_limOne_multiplicationTower 2
  have hNontrivTensor : Nontrivial ((multiplicationTower (2 : ℤ)).rTensor (ℕ →₀ ℤ)).limOne := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hSub
    exact hNotML (isMittagLeffler_of_subsingleton_limOne_rTensor_finsupp _ hSub)
  exact ⟨hFin, hFinLimOne, hNotML, hNontrivLimOne, hNontrivTensor⟩

end FiniteAndNonMLTowers

end TauCeti.ModuleTower
