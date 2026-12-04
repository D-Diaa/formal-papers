module

public import TauCeti.RingTheory.AdicRing.CompletedAway
public import TauCeti.RingTheory.AdicRing.Quotient
public import TauCeti.RingTheory.Huber.AdicHom.Basic

import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Functoriality, Quotients, and Discrete Specialization of Completed Localizations

For a complete adic ring `A` (`TauCeti.IsAdicRing A`) and `f ∈ A`, this module develops the base
algebra structures for quotients and binary products, covariant functoriality
(`mapOfIsUnit`, `mapRingHom`), topological isomorphism invariance (`congrRingEquiv`), mutual
restriction equivalences (`restrictAlgEquiv`), adicness of canonical and induced maps, universal
lifts into complete adic rings (`liftAdic`), commutation with closed-ideal and Noetherian quotients
(`quotientClosureAlgEquiv`, `quotientAlgEquiv`), and discrete specialization
(`instDiscreteTopology`, `discreteAlgEquiv`) for `TauCeti.AdicRing.CompletedAway A f`.

## Main declarations

* `AdicRing.CompletedAway.quotientAlgebra`, `isScalarTower_quotientAlgebra`,
  `prodLeftAlgebra`, `prodRightAlgebra`, `prodAlgebra`: canonical quotient and product base
  algebras.
* `AdicRing.CompletedAway.mapOfIsUnit`, `mapRingHom`, `congrRingEquiv`,
  `radical_sup_eq_iff_nonempty_algHom`, `restrictAlgEquiv`, `isAdicHom_algebraMap`,
  `isAdicHom_mapRingHom`, `liftAdic`: functoriality, isomorphism invariance, adicness, and complete
  adic universal lifts.
* `AdicRing.CompletedAway.instIsAdicRingQuotientOfIsClosed`,
  `AdicRing.CompletedAway.quotientClosureAlgEquiv`, `mapRingHom_quotientMk_surjective`,
  `ker_mapRingHom_quotientMk_eq_closure`, `quotientAlgEquiv`, `ker_mapRingHom_quotientMk`,
  `instDiscreteTopology`, `discreteAlgEquiv`: closed-ideal and Noetherian quotients and discrete
  specialization.
-/

public section

open Filter Topology TauCeti
open scoped TauCeti.IsAdicRing
open TauCeti.AdicRing (CompletedAway)
open TauCeti.AdicRing.CompletedAway

namespace AdicRing.CompletedAway

section QuotientAlgebra
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Canonical `A`-algebra structure on `CompletedAway (A ⧸ K) g` through `Ideal.Quotient.mk K`. -/
@[instance_reducible]
noncomputable def quotientAlgebra (K : Ideal A) [IsAdicRing (A ⧸ K)] (g : A ⧸ K) :
    Algebra A (CompletedAway (A ⧸ K) g) :=
  ((algebraMap (A ⧸ K) (CompletedAway (A ⧸ K) g)).comp (Ideal.Quotient.mk K)).toAlgebra

/-- Unfolding equation for `CompletedAway.quotientAlgebra`. -/
theorem quotientAlgebra_def (K : Ideal A) [IsAdicRing (A ⧸ K)] (g : A ⧸ K) :
    quotientAlgebra K g =
      ((algebraMap (A ⧸ K) (CompletedAway (A ⧸ K) g)).comp (Ideal.Quotient.mk K)).toAlgebra := by
  rfl

/-- Scalar tower `A → A ⧸ K → CompletedAway (A ⧸ K) g` for `quotientAlgebra`. -/
theorem isScalarTower_quotientAlgebra (K : Ideal A) [IsAdicRing (A ⧸ K)] (g : A ⧸ K) :
    let _ := quotientAlgebra K g
    IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) g) :=
  let _ := quotientAlgebra K g; IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
end QuotientAlgebra

section ProdLeftAlgebra
variable (A B : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B]

/-- Canonical `(A × B)`-algebra structure on `CompletedAway A f` via `RingHom.fst A B`. -/
@[instance_reducible]
noncomputable def prodLeftAlgebra (f : A) :
    Algebra (A × B) (CompletedAway A f) :=
  ((algebraMap A (CompletedAway A f)).comp (RingHom.fst A B)).toAlgebra

/-- Unfolding equation for `CompletedAway.prodLeftAlgebra`. -/
theorem prodLeftAlgebra_def (f : A) :
    prodLeftAlgebra A B f =
      ((algebraMap A (CompletedAway A f)).comp (RingHom.fst A B)).toAlgebra := by
  rfl

variable {A B} in
/-- The `(A × B)`-algebra map into `CompletedAway A f` acts through the first projection. -/
theorem algebraMap_prodLeft_apply (f : A) (x : A × B) :
    let _ := prodLeftAlgebra A B f
    algebraMap (A × B) (CompletedAway A f) x = algebraMap A (CompletedAway A f) x.1 := by rfl
end ProdLeftAlgebra

section ProdRightAlgebra
variable (A B : Type*) [CommRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsAdicRing B]

/-- Canonical `(A × B)`-algebra structure on `CompletedAway B g` via `RingHom.snd A B`. -/
@[instance_reducible]
noncomputable def prodRightAlgebra (g : B) :
    Algebra (A × B) (CompletedAway B g) :=
  ((algebraMap B (CompletedAway B g)).comp (RingHom.snd A B)).toAlgebra

/-- Unfolding equation for `CompletedAway.prodRightAlgebra`. -/
theorem prodRightAlgebra_def (g : B) :
    prodRightAlgebra A B g =
      ((algebraMap B (CompletedAway B g)).comp (RingHom.snd A B)).toAlgebra := by
  rfl

variable {A B} in
/-- The `(A × B)`-algebra map into `CompletedAway B g` acts through the second projection. -/
theorem algebraMap_prodRight_apply (g : B) (x : A × B) :
    let _ := prodRightAlgebra A B g
    algebraMap (A × B) (CompletedAway B g) x = algebraMap B (CompletedAway B g) x.2 := by rfl
end ProdRightAlgebra

section ProdAlgebra
variable (A B : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

/-- Canonical `(A × B)`-algebra structure on `CompletedAway A f × CompletedAway B g` via
`RingHom.prodMap`. -/
noncomputable scoped instance prodAlgebra (f : A) (g : B) :
    Algebra (A × B) (CompletedAway A f × CompletedAway B g) :=
  ((algebraMap A (CompletedAway A f)).prodMap (algebraMap B (CompletedAway B g))).toAlgebra

/-- Unfolding equation for `CompletedAway.prodAlgebra`. -/
theorem prodAlgebra_def (f : A) (g : B) :
    prodAlgebra A B f g =
      ((algebraMap A (CompletedAway A f)).prodMap
        (algebraMap B (CompletedAway B g))).toAlgebra := by
  rfl

variable {A B} in
/-- The `(A × B)`-algebra map into `CompletedAway A f × CompletedAway B g` acts componentwise. -/
theorem algebraMap_prod_apply (f : A) (g : B) (x : A × B) :
    let _ := prodAlgebra A B f g
    algebraMap (A × B) (CompletedAway A f × CompletedAway B g) x =
      (algebraMap A (CompletedAway A f) x.1, algebraMap B (CompletedAway B g) x.2) := by rfl
end ProdAlgebra

/-! ### 1. Covariant functoriality, isomorphism invariance, and adicness -/
section Functoriality
variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C]

section MapAPI
variable (φ : A →+* B) (hφ : Continuous φ) (f : A) (g : B)
  (hu : IsUnit (algebraMap B (CompletedAway B g) (φ f)))

/-- Induced continuous ring homomorphism `CompletedAway A f →+* CompletedAway B g` when `φ f` maps
to a unit in `CompletedAway B g`. -/
noncomputable def mapOfIsUnit : CompletedAway A f →+* CompletedAway B g :=
  lift ((algebraMap B (CompletedAway B g)).comp φ) ((continuous_algebraMap B g).comp hφ) hu

/-- Unfolding equation for `CompletedAway.mapOfIsUnit`. -/
theorem mapOfIsUnit_def :
    mapOfIsUnit φ hφ f g hu =
      lift ((algebraMap B (CompletedAway B g)).comp φ)
        ((continuous_algebraMap B g).comp hφ) hu := by rfl

/-- The induced homomorphism `mapOfIsUnit φ hφ f g hu` is continuous. -/
theorem continuous_mapOfIsUnit : Continuous (mapOfIsUnit φ hφ f g hu) :=
  continuous_lift ((algebraMap B (CompletedAway B g)).comp φ)
    ((continuous_algebraMap B g).comp hφ) hu

/-- `mapOfIsUnit φ hφ f g hu` intertwines the canonical algebra maps via `φ`. -/
@[simp, grind =] theorem mapOfIsUnit_algebraMap (a : A) :
    mapOfIsUnit φ hφ f g hu (algebraMap A (CompletedAway A f) a) =
      algebraMap B (CompletedAway B g) (φ a) :=
  lift_algebraMap ((algebraMap B (CompletedAway B g)).comp φ)
    ((continuous_algebraMap B g).comp hφ) hu a

/-- Composition of `mapOfIsUnit φ hφ f g hu` with `algebraMap A (CompletedAway A f)` equals
`(algebraMap B (CompletedAway B g)).comp φ`. -/
@[simp] theorem mapOfIsUnit_comp_algebraMap :
    (mapOfIsUnit φ hφ f g hu).comp (algebraMap A (CompletedAway A f)) =
      (algebraMap B (CompletedAway B g)).comp φ :=
  RingHom.ext (mapOfIsUnit_algebraMap φ hφ f g hu)

/-- Covariant functorial map `CompletedAway A f →+* CompletedAway B (φ f)`. -/
noncomputable def mapRingHom : CompletedAway A f →+* CompletedAway B (φ f) :=
  mapOfIsUnit φ hφ f (φ f) (isUnit_algebraMap_self B (φ f))

/-- Unfolding equation for `CompletedAway.mapRingHom`. -/
theorem mapRingHom_def :
    mapRingHom φ hφ f = mapOfIsUnit φ hφ f (φ f) (isUnit_algebraMap_self B (φ f)) := by rfl

/-- The covariant functorial map `mapRingHom φ hφ f` is continuous. -/
theorem continuous_mapRingHom : Continuous (mapRingHom φ hφ f) :=
  continuous_mapOfIsUnit φ hφ f (φ f) (isUnit_algebraMap_self B (φ f))

/-- `mapRingHom φ hφ f` intertwines the canonical algebra maps via `φ`. -/
@[simp, grind =] theorem mapRingHom_algebraMap (a : A) :
    mapRingHom φ hφ f (algebraMap A (CompletedAway A f) a) =
      algebraMap B (CompletedAway B (φ f)) (φ a) :=
  mapOfIsUnit_algebraMap φ hφ f (φ f) (isUnit_algebraMap_self B (φ f)) a

/-- Composition of `mapRingHom φ hφ f` with `algebraMap A (CompletedAway A f)` equals
`(algebraMap B (CompletedAway B (φ f))).comp φ`. -/
@[simp] theorem mapRingHom_comp_algebraMap :
    (mapRingHom φ hφ f).comp (algebraMap A (CompletedAway A f)) =
      (algebraMap B (CompletedAway B (φ f))).comp φ :=
  RingHom.ext (mapRingHom_algebraMap φ hφ f)
end MapAPI

/-- `mapOfIsUnit` on `RingHom.id A` with the same target localization is the identity ring
homomorphism. -/
@[simp] theorem mapOfIsUnit_id (f : A) (hu : IsUnit (algebraMap A (CompletedAway A f) f)) :
    mapOfIsUnit (RingHom.id A) continuous_id f f hu = RingHom.id (CompletedAway A f) :=
  ringHom_ext A f (continuous_mapOfIsUnit (RingHom.id A) continuous_id f f hu) continuous_id <|
    RingHom.ext fun _ ↦ by simp

/-- Identity law for `CompletedAway.mapRingHom`. -/
@[simp] theorem mapRingHom_id (f : A) :
    mapRingHom (RingHom.id A) continuous_id f = RingHom.id (CompletedAway A f) :=
  mapOfIsUnit_id f (isUnit_algebraMap_self A f)

omit [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A] in
/-- Invertibility of `ψ (φ f)` in `CompletedAway C h` from `φ f` in `CompletedAway B g` and `ψ g`
in `CompletedAway C h`. -/
theorem isUnit_algebraMap_comp_of_isUnit (φ : A →+* B) {ψ : B →+* C} (hψ : Continuous ψ)
    {f : A} {g : B} {h : C} (hu : IsUnit (algebraMap B (CompletedAway B g) (φ f)))
    (hv : IsUnit (algebraMap C (CompletedAway C h) (ψ g))) :
    IsUnit (algebraMap C (CompletedAway C h) (ψ (φ f))) := by
  simpa using hu.map (mapOfIsUnit ψ hψ g h hv)

section CompAPI
variable (φ : A →+* B) (hφ : Continuous φ) (ψ : B →+* C) (hψ : Continuous ψ)
  (f : A) (g : B) (h : C) (hu : IsUnit (algebraMap B (CompletedAway B g) (φ f)))
  (hv : IsUnit (algebraMap C (CompletedAway C h) (ψ g)))

/-- Composition law for `CompletedAway.mapOfIsUnit`. -/
theorem mapOfIsUnit_comp :
    (mapOfIsUnit ψ hψ g h hv).comp (mapOfIsUnit φ hφ f g hu) =
      mapOfIsUnit (ψ.comp φ) (hψ.comp hφ) f h (isUnit_algebraMap_comp_of_isUnit φ hψ hu hv) :=
  ringHom_ext A f ((continuous_mapOfIsUnit ψ hψ g h hv).comp (continuous_mapOfIsUnit φ hφ f g hu))
    (continuous_mapOfIsUnit (ψ.comp φ) (hψ.comp hφ) f h _) <| RingHom.ext fun _ ↦ by simp

/-- Pointwise composition law for `CompletedAway.mapOfIsUnit`. -/
@[simp] theorem mapOfIsUnit_mapOfIsUnit (x : CompletedAway A f) :
    mapOfIsUnit ψ hψ g h hv (mapOfIsUnit φ hφ f g hu x) =
      mapOfIsUnit (ψ.comp φ) (hψ.comp hφ) f h (isUnit_algebraMap_comp_of_isUnit φ hψ hu hv) x :=
  DFunLike.congr_fun (mapOfIsUnit_comp φ hφ ψ hψ f g h hu hv) x

/-- Composition law for `CompletedAway.mapRingHom`. -/
theorem mapRingHom_comp :
    (mapRingHom ψ hψ (φ f)).comp (mapRingHom φ hφ f) = mapRingHom (ψ.comp φ) (hψ.comp hφ) f :=
  mapOfIsUnit_comp φ hφ ψ hψ f (φ f) (ψ (φ f)) (isUnit_algebraMap_self B _)
    (isUnit_algebraMap_self C _)

/-- Pointwise composition law for `CompletedAway.mapRingHom`. -/
@[simp] theorem mapRingHom_mapRingHom (x : CompletedAway A f) :
    mapRingHom ψ hψ (φ f) (mapRingHom φ hφ f x) = mapRingHom (ψ.comp φ) (hψ.comp hφ) f x :=
  DFunLike.congr_fun (mapRingHom_comp φ hφ ψ hψ f) x
end CompAPI

/-- Homeomorphic ring equivalence `CompletedAway A f ≃+* CompletedAway B (e f)` induced by a
homeomorphic ring equivalence `e : A ≃+* B`. -/
noncomputable def congrRingEquiv (e : A ≃+* B) (he : IsHomeomorph e) (f : A) :
    CompletedAway A f ≃+* CompletedAway B (e f) :=
  have hc1 : Continuous e := (e.toEquiv.isHomeomorph_iff.mp he).1
  have hc2 : Continuous e.symm := (e.toEquiv.isHomeomorph_iff.mp he).2
  have hu : IsUnit (algebraMap A (CompletedAway A f) (e.symm (e f))) := by
    rw [e.symm_apply_apply]; exact isUnit_algebraMap_self A f
  RingEquiv.ofRingHom (mapRingHom e.toRingHom hc1 f) (mapOfIsUnit e.symm.toRingHom hc2 (e f) f hu)
    ((mapOfIsUnit_comp e.symm.toRingHom hc2 e.toRingHom hc1 (e f) f (e f) hu
      (isUnit_algebraMap_self B (e f))).trans
      (ringHom_ext B (e f) (continuous_mapOfIsUnit _ _ _ _ _) continuous_id
        (RingHom.ext fun _ ↦ by simp)))
    ((mapOfIsUnit_comp e.toRingHom hc1 e.symm.toRingHom hc2 f (e f) f
      (isUnit_algebraMap_self B (e f)) hu).trans
      (ringHom_ext A f (continuous_mapOfIsUnit _ _ _ _ _) continuous_id
        (RingHom.ext fun _ ↦ by simp)))

/-- Unfolding equation for `CompletedAway.congrRingEquiv`. -/
theorem congrRingEquiv_def (e : A ≃+* B) (he : IsHomeomorph e) (f : A) (x : CompletedAway A f) :
    congrRingEquiv e he f x = mapRingHom e.toRingHom (e.toEquiv.isHomeomorph_iff.mp he).1 f x := by
  rfl

/-- `congrRingEquiv e he f` sends `algebraMap A (CompletedAway A f) a` to
`algebraMap B (CompletedAway B (e f)) (e a)`. -/
@[simp, grind =] theorem congrRingEquiv_algebraMap (e : A ≃+* B) (he : IsHomeomorph e) (f a : A) :
    congrRingEquiv e he f (algebraMap A (CompletedAway A f) a) =
      algebraMap B (CompletedAway B (e f)) (e a) :=
  mapRingHom_algebraMap e.toRingHom (e.toEquiv.isHomeomorph_iff.mp he).1 f a

/-- `(congrRingEquiv e he f).symm` sends `algebraMap B (CompletedAway B (e f)) b` to
`algebraMap A (CompletedAway A f) (e.symm b)`. -/
@[simp, grind =]
theorem congrRingEquiv_symm_algebraMap (e : A ≃+* B) (he : IsHomeomorph e) (f : A) (b : B) :
    (congrRingEquiv e he f).symm (algebraMap B (CompletedAway B (e f)) b) =
      algebraMap A (CompletedAway A f) (e.symm b) := by
  apply (congrRingEquiv e he f).injective; simp

/-- The ring equivalence `congrRingEquiv e he f` is a homeomorphism. -/
theorem isHomeomorph_congrRingEquiv (e : A ≃+* B) (he : IsHomeomorph e) (f : A) :
    IsHomeomorph (congrRingEquiv e he f) :=
  (congrRingEquiv e he f).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_mapRingHom e.toRingHom (e.toEquiv.isHomeomorph_iff.mp he).1 f,
      continuous_mapOfIsUnit e.symm.toRingHom (e.toEquiv.isHomeomorph_iff.mp he).2 (e f) f _⟩

/-- Two elements `f, g : A` define the same basic formal open radical iff there exist `A`-algebra
homomorphisms in both directions between `CompletedAway A f` and `CompletedAway A g`. -/
theorem radical_sup_eq_iff_nonempty_algHom {f g : A} :
    (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical =
      (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical ↔
      Nonempty (CompletedAway A f →ₐ[A] CompletedAway A g) ∧
        Nonempty (CompletedAway A g →ₐ[A] CompletedAway A f) := by
  rw [nonempty_algHom_iff, nonempty_algHom_iff]
  refine ⟨fun h ↦ ⟨h ▸ Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self g)),
    h.symm ▸ Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self f))⟩,
    fun ⟨hg, hf⟩ ↦ le_antisymm ?_ ?_⟩ <;>
  · rw [Ideal.radical_le_radical_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    exact ⟨‹_›, le_sup_right.trans Ideal.le_radical⟩

section RestrictEquivAPI
variable {f g : A} (h : (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical =
  (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical)

/-- Canonical `A`-algebra isomorphism `CompletedAway A f ≃ₐ[A] CompletedAway A g` constructed from
mutual restriction maps when `f` and `g` generate the same radical modulo `IsAdicRing.ideal A`. -/
noncomputable def restrictAlgEquiv : CompletedAway A f ≃ₐ[A] CompletedAway A g :=
  have hfg : g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical :=
    h.symm ▸ Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self g))
  have hgf : f ∈ (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical :=
    h ▸ Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self f))
  AlgEquiv.ofAlgHom (restrict hfg) (restrict hgf)
    ((restrict_comp_restrict hgf hfg (Ideal.le_radical
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self g)))).trans (restrict_self _))
    ((restrict_comp_restrict hfg hgf (Ideal.le_radical
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self f)))).trans (restrict_self _))

/-- Unfolding equation for `CompletedAway.restrictAlgEquiv`. -/
theorem restrictAlgEquiv_def (x : CompletedAway A f) :
    restrictAlgEquiv h x =
      restrict (h.symm ▸ Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self g)))
        x := by rfl

/-- `restrictAlgEquiv h` intertwines the canonical `A`-algebra maps. -/
@[grind =] theorem restrictAlgEquiv_algebraMap (a : A) :
    restrictAlgEquiv h (algebraMap A (CompletedAway A f) a) = algebraMap A (CompletedAway A g) a :=
  (restrictAlgEquiv h).commutes a

/-- The inverse of `restrictAlgEquiv h` is `restrictAlgEquiv h.symm`. -/
@[simp]
theorem restrictAlgEquiv_symm : (restrictAlgEquiv h).symm = restrictAlgEquiv h.symm := by rfl

/-- The mutual restriction isomorphism `restrictAlgEquiv h` is a homeomorphism. -/
theorem isHomeomorph_restrictAlgEquiv : IsHomeomorph (restrictAlgEquiv h) :=
  (restrictAlgEquiv h).toEquiv.isHomeomorph_iff.mpr ⟨continuous_restrict _, continuous_restrict _⟩
end RestrictEquivAPI

/-- The canonical structure homomorphism `A →+* CompletedAway A f` is an adic ring homomorphism. -/
scoped instance isAdicHom_algebraMap (f : A) :
    Huber.IsAdicHom (algebraMap A (CompletedAway A f)) := by
  refine Huber.IsAdicHom.of_continuous_isOpen_map (continuous_algebraMap A f) fun I hI ↦ ?_
  obtain ⟨n, hn⟩ := (IsAdicRing.ideal_spec A).2.1.exists_pow_succ_le hI
  refine Submodule.isOpen_mono
    (U := (IsAdicRing.ideal A).map (algebraMap A (CompletedAway A f)) ^ (n + 1)) ?_
    ((isAdic A f).isOpen_pow (n + 1))
  rw [← Ideal.map_pow]; exact Ideal.map_mono hn

/-- If `φ : A →+* B` is an adic ring homomorphism between complete adic rings, then
`mapRingHom φ hφ.continuous f : CompletedAway A f →+* CompletedAway B (φ f)` is also adic. -/
theorem isAdicHom_mapRingHom {φ : A →+* B} (hφ : Huber.IsAdicHom φ) (f : A) :
    Huber.IsAdicHom (mapRingHom φ hφ.continuous f) := by
  refine Huber.IsAdicHom.of_continuous_isOpen_map (continuous_mapRingHom φ hφ.continuous f)
    fun I hI ↦ ?_
  obtain ⟨n, hn⟩ := (isAdic A f).exists_pow_succ_le hI
  refine Submodule.isOpen_mono ?_ ((isAdicHom_algebraMap (φ f)).isOpen_map
    (hφ.isOpen_map ((IsAdicRing.ideal_spec A).2.1.isOpen_pow (n + 1))))
  rw [Ideal.map_map, ← mapRingHom_comp_algebraMap φ hφ.continuous f, ← Ideal.map_map, Ideal.map_pow]
  exact Ideal.map_mono hn
end Functoriality

section LiftAdic
variable {A B : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]
  {f : A}

/-- Universal lift `CompletedAway A f →+* B` into a complete adic ring `B` equipped with its
canonical right uniformity. -/
noncomputable def liftAdic (u : A →+* B) (hu : Continuous u) (hf : IsUnit (u f)) :
    CompletedAway A f →+* B :=
  let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  lift u hu hf

/-- Unfolding equation for `CompletedAway.liftAdic`. -/
theorem liftAdic_def (u : A →+* B) (hu : Continuous u) (hf : IsUnit (u f)) :
    liftAdic u hu hf =
      let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
      have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
      lift u hu hf := by rfl

/-- The universal lift `liftAdic u hu hf` into a complete adic ring is continuous. -/
theorem continuous_liftAdic (u : A →+* B) (hu : Continuous u) (hf : IsUnit (u f)) :
    Continuous (liftAdic u hu hf) :=
  let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  continuous_lift u hu hf

/-- The universal lift `liftAdic u hu hf` extends `u` along `algebraMap A (CompletedAway A f)`. -/
@[simp, grind =] theorem liftAdic_algebraMap (u : A →+* B) (hu : Continuous u) (hf : IsUnit (u f))
    (a : A) : liftAdic u hu hf (algebraMap A (CompletedAway A f) a) = u a :=
  let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  lift_algebraMap u hu hf a
end LiftAdic

/-! ### 2. Closed-ideal quotients and discrete specialization -/
section Quotients
attribute [local instance 90] quotientAlgebra isScalarTower_quotientAlgebra

/-- Every closed-ideal quotient `A ⧸ K` of a complete adic ring `A` is a complete adic ring. -/
scoped instance (priority := 90) instIsAdicRingQuotientOfIsClosed
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
    (K : Ideal A) [hK : IsClosed (K : Set A)] : IsAdicRing (A ⧸ K) := by
  obtain ⟨I₀, hfg, hI₀, _⟩ := IsAdicRing.exists_isAdic (A := A)
  have hIq : IsAdic (I₀.map (Ideal.Quotient.mk K)) :=
    hI₀.map_of_isOpenQuotientMap _ (QuotientRing.isOpenQuotientMap_mk K)
  have _ : T2Space (A ⧸ K) := by
    have _ : T1Space (A ⧸ K) := (Ideal.Quotient.t1Space_iff K).mpr hK
    infer_instance
  have _ : IsAdicComplete I₀ A := hI₀.isAdicComplete
  have hprec : IsPrecomplete (I₀.map (Ideal.Quotient.mk K)) (A ⧸ K) := by
    have h := IsPrecomplete.of_finite I₀ (A ⧸ K)
    rwa [← IsPrecomplete.map_algebraMap_iff (S := A ⧸ K),
      Ideal.Quotient.algebraMap_eq] at h
  exact ⟨⟨I₀.map (Ideal.Quotient.mk K), hfg.map _, hIq,
    { hIq.isHausdorff_iff.mpr inferInstance, hprec with }⟩⟩

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

private noncomputable def quotientClosureToAlg (f : A) (K : Ideal A) [IsClosed (K : Set A)]
    [Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]
    [IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))] :
    CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure →ₐ[A]
      CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f) :=
  have hcont : Continuous (Ideal.Quotient.mk K) := continuous_quotient_mk'
  have hK_le : K.map (algebraMap A (CompletedAway A f)) ≤
      RingHom.ker (mapRingHom (Ideal.Quotient.mk K) hcont f) :=
    Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, mapRingHom_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  Ideal.Quotient.liftₐ _
    { toRingHom := mapRingHom (Ideal.Quotient.mk K) hcont f
      commutes' := fun a ↦
        (mapRingHom_algebraMap (Ideal.Quotient.mk K) hcont f a).trans
          (IsScalarTower.algebraMap_apply A (A ⧸ K) _ a).symm }
    (fun _ hx ↦ ((isClosed_singleton (x :=
      (0 : CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)))).preimage
      (continuous_mapRingHom (Ideal.Quotient.mk K) hcont f)).closure_subset_iff.mpr hK_le hx)

private noncomputable def quotientClosureInvAlg (f : A) (K : Ideal A) [IsClosed (K : Set A)]
    [Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]
    [IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))] :
    CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f) →ₐ[A]
      CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure :=
  have _ : IsClosed
      ((K.map (algebraMap A (CompletedAway A f))).closure : Set (CompletedAway A f)) := by
    rw [Ideal.coe_closure]; exact isClosed_closure
  let u : A ⧸ K →+* CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk _).comp (algebraMap A (CompletedAway A f))) fun _ h ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (subset_closure (Ideal.mem_map_of_mem _ h))
  have hc : Continuous u := continuous_coinduced_dom.mpr
    (continuous_quotient_mk'.comp (continuous_algebraMap A f))
  have hu : IsUnit (u (Ideal.Quotient.mk K f)) := by
    simp only [u, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    exact (isUnit_algebraMap_self A f).map _
  { toRingHom := liftAdic u hc hu
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A (A ⧸ K) _, Ideal.Quotient.algebraMap_eq]
      exact (liftAdic_algebraMap u hc hu (Ideal.Quotient.mk K a)).trans
        ((IsScalarTower.algebraMap_apply A (CompletedAway A f) _ a).symm) }

private theorem continuous_quotientClosureInvAlg (f : A) (K : Ideal A) [IsClosed (K : Set A)]
    [Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]
    [IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))] :
    Continuous (quotientClosureInvAlg f K) :=
  have _ : IsClosed
      ((K.map (algebraMap A (CompletedAway A f))).closure : Set (CompletedAway A f)) := by
    rw [Ideal.coe_closure]; exact isClosed_closure
  continuous_liftAdic _ (continuous_coinduced_dom.mpr
    (continuous_quotient_mk'.comp (continuous_algebraMap A f))) _

section QuotientClosureAPI
variable (f : A) (K : Ideal A) [IsClosed (K : Set A)]
  [Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]
  [IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]

private theorem quotientClosureToAlg_comp_invAlg :
    (quotientClosureToAlg f K).comp (quotientClosureInvAlg f K) = AlgHom.id A _ := by
  have _ : T2Space (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) :=
    IsAdicRing.t2Space (A := CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))
  have hto : Continuous (quotientClosureToAlg f K) :=
    continuous_coinduced_dom.mpr (continuous_mapRingHom _ continuous_quotient_mk' f)
  apply AlgHom.toRingHom_injective
  refine ringHom_ext (A ⧸ K) (Ideal.Quotient.mk K f)
    (hto.comp (continuous_quotientClosureInvAlg f K)) continuous_id
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_))
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.id_apply]
  have halg : algebraMap (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))
      (Ideal.Quotient.mk K a) = algebraMap A _ a :=
    (IsScalarTower.algebraMap_apply A (A ⧸ K) _ a).symm
  rw [halg, (quotientClosureInvAlg f K).commutes a, (quotientClosureToAlg f K).commutes a]

private theorem quotientClosureInvAlg_comp_toAlg :
    (quotientClosureInvAlg f K).comp (quotientClosureToAlg f K) = AlgHom.id A _ := by
  have _ : IsClosed
      ((K.map (algebraMap A (CompletedAway A f))).closure : Set (CompletedAway A f)) := by
    rw [Ideal.coe_closure]; exact isClosed_closure
  have _ : T2Space (CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure) :=
    IsAdicRing.t2Space (A := CompletedAway A f ⧸ _)
  have hto : Continuous (quotientClosureToAlg f K) :=
    continuous_coinduced_dom.mpr (continuous_mapRingHom _ continuous_quotient_mk' f)
  exact Ideal.Quotient.algHom_ext A (algHom_ext
    (((continuous_quotientClosureInvAlg f K).comp hto).comp continuous_quotient_mk')
    continuous_quotient_mk')

/-- Homeomorphic `A`-algebra isomorphism between
`CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure` and
`CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)` for a closed ideal `K` of `A`. -/
noncomputable def quotientClosureAlgEquiv :
    (CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure) ≃ₐ[A]
      CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f) :=
  AlgEquiv.ofAlgHom (quotientClosureToAlg f K) (quotientClosureInvAlg f K)
    (quotientClosureToAlg_comp_invAlg f K) (quotientClosureInvAlg_comp_toAlg f K)

/-- `quotientClosureAlgEquiv f K` sends `Ideal.Quotient.mk _ x` to
`mapRingHom (Ideal.Quotient.mk K) _ f x`. -/
@[simp, grind =] theorem quotientClosureAlgEquiv_mk (x : CompletedAway A f) :
    quotientClosureAlgEquiv f K (Ideal.Quotient.mk _ x) =
      mapRingHom (Ideal.Quotient.mk K) (QuotientRing.isOpenQuotientMap_mk K).continuous f x := by
  rfl

/-- `(quotientClosureAlgEquiv f K).symm` sends `algebraMap (A ⧸ K) _ q` to the induced quotient
class in `CompletedAway A f ⧸ (K.map (algebraMap A (CompletedAway A f))).closure`. -/
@[simp, grind =] theorem quotientClosureAlgEquiv_symm_algebraMap (q : A ⧸ K) :
    (quotientClosureAlgEquiv f K).symm
        (algebraMap (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) q) =
      Ideal.Quotient.lift K
        ((Ideal.Quotient.mk (K.map (algebraMap A (CompletedAway A f))).closure).comp
          (algebraMap A (CompletedAway A f)))
        (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (subset_closure (Ideal.mem_map_of_mem _ ha))) q := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply (quotientClosureAlgEquiv f K).injective
  rw [(quotientClosureAlgEquiv f K).apply_symm_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    quotientClosureAlgEquiv_mk, mapRingHom_algebraMap]

/-- The closed-ideal quotient comparison `quotientClosureAlgEquiv f K` is a homeomorphism. -/
theorem isHomeomorph_quotientClosureAlgEquiv : IsHomeomorph (quotientClosureAlgEquiv f K) :=
  (quotientClosureAlgEquiv f K).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_coinduced_dom.mpr (continuous_mapRingHom _ continuous_quotient_mk' f),
      continuous_quotientClosureInvAlg f K⟩
end QuotientClosureAPI

/-- For any closed ideal `K` of `A`, `mapRingHom (Ideal.Quotient.mk K) hcont f` is surjective. -/
theorem mapRingHom_quotientMk_surjective (f : A) (K : Ideal A) [IsClosed (K : Set A)]
    (hcont : Continuous (Ideal.Quotient.mk K) := (QuotientRing.isOpenQuotientMap_mk K).continuous) :
    Function.Surjective (mapRingHom (Ideal.Quotient.mk K) hcont f) := fun y ↦ by
  let _ : Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) := quotientAlgebra K _
  have _ : IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) :=
    isScalarTower_quotientAlgebra K _
  obtain ⟨q, hq⟩ := (quotientClosureAlgEquiv f K).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x, hq⟩

/-- For any closed ideal `K` of `A`, the kernel of `mapRingHom (Ideal.Quotient.mk K) hcont f` is
`(K.map (algebraMap A (CompletedAway A f))).closure`. -/
theorem ker_mapRingHom_quotientMk_eq_closure (f : A) (K : Ideal A) [IsClosed (K : Set A)]
    (hcont : Continuous (Ideal.Quotient.mk K) := (QuotientRing.isOpenQuotientMap_mk K).continuous) :
    RingHom.ker (mapRingHom (Ideal.Quotient.mk K) hcont f) =
      (K.map (algebraMap A (CompletedAway A f))).closure := by
  let _ : Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) := quotientAlgebra K _
  have _ : IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f)) :=
    isScalarTower_quotientAlgebra K _
  ext x
  change quotientClosureAlgEquiv f K (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (quotientClosureAlgEquiv f K).injective, Ideal.Quotient.eq_zero_iff_mem]

section NoetherianQuotient
variable [IsNoetherianRing A] (f : A) (K : Ideal A)

private theorem isClosed_ideal_noetherian {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsAdicRing R] [IsNoetherianRing R] (J : Ideal R) :
    IsClosed (J : Set R) :=
  have _ : T2Space (R ⧸ J) := IsAdicRing.t2Space (A := R ⧸ J)
  (Ideal.Quotient.t1Space_iff J).mp inferInstance

section NoethAlgEquiv
variable [Algebra A (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]
  [IsScalarTower A (A ⧸ K) (CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f))]

/-- Over a Noetherian complete adic ring `A`, completed localization commutes with quotients. -/
noncomputable def quotientAlgEquiv :
    (CompletedAway A f ⧸ K.map (algebraMap A (CompletedAway A f))) ≃ₐ[A]
      CompletedAway (A ⧸ K) (Ideal.Quotient.mk K f) :=
  have _ : IsClosed (K : Set A) := isClosed_ideal_noetherian K
  (Ideal.quotientEquivAlgOfEq A ((K.map (algebraMap A (CompletedAway A f))).closure_eq_of_isClosed
    (isClosed_ideal_noetherian _)).symm).trans (quotientClosureAlgEquiv f K)

/-- `quotientAlgEquiv f K` sends `Ideal.Quotient.mk _ x` to
`mapRingHom (Ideal.Quotient.mk K) _ f x`. -/
@[simp, grind =] theorem quotientAlgEquiv_mk (x : CompletedAway A f) :
    quotientAlgEquiv f K (Ideal.Quotient.mk _ x) =
      mapRingHom (Ideal.Quotient.mk K) (QuotientRing.isOpenQuotientMap_mk K).continuous f x := by
  rfl

/-- Over a Noetherian complete adic ring `A`, `quotientAlgEquiv f K` is a homeomorphism. -/
theorem isHomeomorph_quotientAlgEquiv : IsHomeomorph (quotientAlgEquiv f K) :=
  have _ : IsClosed (K : Set A) := isClosed_ideal_noetherian K
  (isHomeomorph_quotientClosureAlgEquiv f K).comp <|
    ((Ideal.quotientEquivAlgOfEq A
      ((K.map (algebraMap A (CompletedAway A f))).closure_eq_of_isClosed
        (isClosed_ideal_noetherian _)).symm).toEquiv.isHomeomorph_iff.mpr
      ⟨continuous_coinduced_dom.mpr continuous_quotient_mk',
        continuous_coinduced_dom.mpr continuous_quotient_mk'⟩)
end NoethAlgEquiv

/-- Over a Noetherian complete adic ring `A`, the kernel of
`mapRingHom (Ideal.Quotient.mk K) hcont f` equals `K.map (algebraMap A (CompletedAway A f))`. -/
@[simp] theorem ker_mapRingHom_quotientMk
    (hcont : Continuous (Ideal.Quotient.mk K) := (QuotientRing.isOpenQuotientMap_mk K).continuous) :
    RingHom.ker (mapRingHom (Ideal.Quotient.mk K) hcont f) =
      K.map (algebraMap A (CompletedAway A f)) :=
  have _ : IsClosed (K : Set A) := isClosed_ideal_noetherian K
  (ker_mapRingHom_quotientMk_eq_closure f K hcont).trans
    ((K.map (algebraMap A (CompletedAway A f))).closure_eq_of_isClosed
      (isClosed_ideal_noetherian _))
end NoetherianQuotient
end Quotients

section Discrete
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [DiscreteTopology A]

/-- When `A` carries the discrete topology, `CompletedAway A f` also carries the discrete
topology. -/
scoped instance instDiscreteTopology (f : A) : DiscreteTopology (CompletedAway A f) := by
  obtain ⟨n, -, hn⟩ := (IsAdicRing.ideal_spec A).2.1.hasBasis_nhds_zero.mem_iff.mp
    ((isOpen_discrete ({(0 : A)} : Set A)).mem_nhds rfl)
  have hpow_bot : IsAdicRing.ideal A ^ n = ⊥ :=
    le_bot_iff.mp fun x hx ↦ Set.mem_singleton_iff.mp (hn hx)
  have hmap_bot : (IsAdicRing.ideal A).map (algebraMap A (CompletedAway A f)) ^ n = ⊥ := by
    rw [← Ideal.map_pow, hpow_bot, Ideal.map_bot]
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hopen := (isAdic A f).isOpen_pow n
  rwa [hmap_bot, Submodule.bot_coe] at hopen

/-- When `A` is discrete, `CompletedAway A f` is canonically `A`-algebra isomorphic to
`Localization.Away f`. -/
noncomputable def discreteAlgEquiv (f : A) :
    CompletedAway A f ≃ₐ[A] Localization.Away f := by
  let _ : TopologicalSpace (Localization.Away f) := ⊥
  have _ : DiscreteTopology (Localization.Away f) := ⟨rfl⟩
  have _ : IsTopologicalRing (Localization.Away f) := inferInstance
  have _ : T2Space (CompletedAway A f) := inferInstance
  let toAlg : CompletedAway A f →ₐ[A] Localization.Away f :=
    { toRingHom := liftAdic (algebraMap A (Localization.Away f)) continuous_of_discreteTopology
        (IsLocalization.Away.algebraMap_isUnit f)
      commutes' := liftAdic_algebraMap _ _ _ }
  let invAlg : Localization.Away f →ₐ[A] CompletedAway A f :=
    IsScalarTower.toAlgHom A (Localization.Away f) (CompletedAway A f)
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ (algHom_ext continuous_of_discreteTopology continuous_id)
  apply AlgHom.toRingHom_injective
  exact IsLocalization.ringHom_ext (Submonoid.powers f)
    (RingHom.ext fun a ↦ by simp [toAlg, invAlg])

/-- Unfolding characterization of `CompletedAway.discreteAlgEquiv` via its inverse. -/
theorem discreteAlgEquiv_symm_def (f : A) :
    (discreteAlgEquiv f).symm.toAlgHom =
      IsScalarTower.toAlgHom A (Localization.Away f) (CompletedAway A f) := by rfl

/-- `discreteAlgEquiv f` is left-inverse to the canonical map
`Localization.Away f → CompletedAway A f`. -/
@[simp, grind =] theorem discreteAlgEquiv_algebraMap_away (f : A) (x : Localization.Away f) :
    discreteAlgEquiv f (algebraMap (Localization.Away f) (CompletedAway A f) x) = x :=
  (discreteAlgEquiv f).apply_symm_apply x

/-- `(discreteAlgEquiv f).symm` is the canonical algebra map
`Localization.Away f → CompletedAway A f`. -/
@[simp, grind =] theorem discreteAlgEquiv_symm_apply (f : A) (x : Localization.Away f) :
    (discreteAlgEquiv f).symm x = algebraMap (Localization.Away f) (CompletedAway A f) x := by rfl
end Discrete

end AdicRing.CompletedAway
end
