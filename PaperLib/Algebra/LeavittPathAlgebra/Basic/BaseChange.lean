module

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Universal
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Functorial Ring Change and Universal Scalar Extension for Leavitt Path Algebras

For a quiver `E` with finite vertex set (permitting arbitrary, possibly infinite arrow sets and
infinite emitters), this module establishes functorial coefficient ring change
`TauCeti.LeavittPathAlgebra.mapRingHom` / `TauCeti.LeavittPathAlgebra.mapRingEquiv` along any
ring homomorphism `f : R →+* S` between commutative rings, and constructs the canonical universal
scalar-extension `S`-algebra isomorphism
`TauCeti.LeavittPathAlgebra.scalarExtensionEquiv : S ⊗[R] leavittPathAlgebra R E ≃ₐ[S]
leavittPathAlgebra S E` for any commutative `R`-algebra `S`.

## Main declarations

* `TauCeti.LeavittPathAlgebra.mapRingHom`, `TauCeti.LeavittPathAlgebra.mapRingHom_unique`,
  `TauCeti.LeavittPathAlgebra.mapRingHom_id`, `TauCeti.LeavittPathAlgebra.mapRingHom_comp`,
  `TauCeti.LeavittPathAlgebra.mapRingEquiv`: functorial ring change along `R →+* S`.
* `TauCeti.LeavittPathAlgebra.scalarExtensionEquiv`: canonical `S`-algebra isomorphism
  `S ⊗[R] leavittPathAlgebra R E ≃ₐ[S] leavittPathAlgebra S E`.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra
open scoped TensorProduct

universe u v w z

namespace LeavittPathAlgebra

/-! ### 1. Functorial ring change -/

section BaseChange

variable {R : Type w} {S : Type z} (E : Type u) [CommRing R] [CommRing S] [Quiver.{v} E] [Finite E]

private noncomputable def mapRingHomAux (f : R →+* S) :
    let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
    leavittPathAlgebra R E →ₐ[R] leavittPathAlgebra S E := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  exact lift R (canonicalCKFamily S E)

/-- Functorial ring homomorphism `L_f(E) : leavittPathAlgebra R E →+* leavittPathAlgebra S E`
induced by `f : R →+* S`, fixing vertex, real-arrow, and ghost-arrow generators. -/
noncomputable def mapRingHom (f : R →+* S) :
    leavittPathAlgebra R E →+* leavittPathAlgebra S E := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  exact (mapRingHomAux E f).toRingHom

@[simp, grind =] theorem mapRingHom_vertex (f : R →+* S) (v : E) :
    mapRingHom E f (vertex R v) = vertex S v := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  change lift R (canonicalCKFamily S E) (vertex R v) = _
  rw [lift_vertex, canonicalCKFamily_vertex]

@[simp, grind =] theorem mapRingHom_realArrow (f : R →+* S) {u v : E} (e : u ⟶ v) :
    mapRingHom E f (realArrow R e) = realArrow S e := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  change lift R (canonicalCKFamily S E) (realArrow R e) = _
  rw [lift_realArrow, canonicalCKFamily_realArrow]

@[simp, grind =] theorem mapRingHom_ghostArrow (f : R →+* S) {u v : E} (e : u ⟶ v) :
    mapRingHom E f (ghostArrow R e) = ghostArrow S e := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  change lift R (canonicalCKFamily S E) (ghostArrow R e) = _
  rw [lift_ghostArrow, canonicalCKFamily_ghostArrow]

@[simp, grind =] theorem mapRingHom_mk_ofPath (f : R →+* S) (p : Quiver.TotalPath (Symmetrify E)) :
    mapRingHom E f (mk R E (ofPath p)) = mk S E (ofPath p) := by
  obtain ⟨a, b, q⟩ := p
  induction q with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, ← vertexIdempotent_eq_ofPath, mk_vertexIdempotent,
      mk_vertexIdempotent, mapRingHom_vertex]
  | @cons b' c' q' arr ih =>
    rw [← ofArrow_mul_ofPath, ← ofArrow_mul_ofPath, map_mul, map_mul, map_mul, ih]
    congr 1; rcases arr with e | e
    · have hR : mk R E (ofArrow (Sum.inl e : b' ⟶ c')) =
          realArrow R (e : (show E from b') ⟶ (show E from c')) :=
        (congrArg (mk R E)
          (doubledRealArrow_def R (e : (show E from b') ⟶ (show E from c'))).symm).trans
          (mk_doubledRealArrow R (e : (show E from b') ⟶ (show E from c')))
      have hS : mk S E (ofArrow (Sum.inl e : b' ⟶ c')) =
          realArrow S (e : (show E from b') ⟶ (show E from c')) :=
        (congrArg (mk S E)
          (doubledRealArrow_def S (e : (show E from b') ⟶ (show E from c'))).symm).trans
          (mk_doubledRealArrow S (e : (show E from b') ⟶ (show E from c')))
      rw [hR, hS]
      exact mapRingHom_realArrow E f e
    · have hR : mk R E (ofArrow (Sum.inr e : b' ⟶ c')) =
          ghostArrow R (e : (show E from c') ⟶ (show E from b')) :=
        (congrArg (mk R E)
          (doubledGhostArrow_def R (e : (show E from c') ⟶ (show E from b'))).symm).trans
          (mk_doubledGhostArrow R (e : (show E from c') ⟶ (show E from b')))
      have hS : mk S E (ofArrow (Sum.inr e : b' ⟶ c')) =
          ghostArrow S (e : (show E from c') ⟶ (show E from b')) :=
        (congrArg (mk S E)
          (doubledGhostArrow_def S (e : (show E from c') ⟶ (show E from b'))).symm).trans
          (mk_doubledGhostArrow S (e : (show E from c') ⟶ (show E from b')))
      rw [hR, hS]
      exact mapRingHom_ghostArrow E f e

@[simp] theorem mapRingHom_algebraMap (f : R →+* S) (r : R) :
    mapRingHom E f (algebraMap R (leavittPathAlgebra R E) r) =
      algebraMap S (leavittPathAlgebra S E) (f r) := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  exact (mapRingHomAux E f).commutes r

/-- Semilinearity of `mapRingHom E f` with respect to scalar multiplication by `R`. -/
theorem mapRingHom_smul (f : R →+* S) (r : R) (z : leavittPathAlgebra R E) :
    mapRingHom E f (r • z) = f r • mapRingHom E f z := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, ← Algebra.smul_def]

/-- Uniqueness of the semilinear ring homomorphism out of `leavittPathAlgebra R E` prescribed on
scalars and canonical generators. -/
theorem mapRingHom_unique (f : R →+* S) (ψ : leavittPathAlgebra R E →+* leavittPathAlgebra S E)
    (hscalar : ∀ r : R, ψ (algebraMap R (leavittPathAlgebra R E) r) =
      algebraMap S (leavittPathAlgebra S E) (f r))
    (hv : ∀ v : E, ψ (vertex R v) = vertex S v)
    (hx : ∀ {u v : E} (e : u ⟶ v), ψ (realArrow R e) = realArrow S e)
    (hy : ∀ {u v : E} (e : u ⟶ v), ψ (ghostArrow R e) = ghostArrow S e) :
    ψ = mapRingHom E f := by
  let _ : Algebra R (leavittPathAlgebra S E) := Algebra.compHom (leavittPathAlgebra S E) f
  let ψₐ : leavittPathAlgebra R E →ₐ[R] leavittPathAlgebra S E := { ψ with commutes' := hscalar }
  have hψ : ψₐ = mapRingHomAux E f := algHom_ext
    (fun v ↦ (hv v).trans (mapRingHom_vertex E f v).symm)
    (fun e ↦ (hx e).trans (mapRingHom_realArrow E f e).symm)
    (fun e ↦ (hy e).trans (mapRingHom_ghostArrow E f e).symm)
  exact RingHom.ext fun z ↦ AlgHom.congr_fun hψ z

/-- Identity functoriality of `mapRingHom`. -/
@[simp] theorem mapRingHom_id :
    mapRingHom E (RingHom.id R) = RingHom.id (leavittPathAlgebra R E) := by
  apply PathAlgebra.ringHom_ext_of_surjective (mk R E) (mk_surjective R E) <;> intro _ <;> simp

/-- Composition functoriality of `mapRingHom`. -/
@[simp] theorem mapRingHom_comp {T : Type*} [CommRing T] (g : S →+* T) (f : R →+* S) :
    mapRingHom E (g.comp f) = (mapRingHom E g).comp (mapRingHom E f) := by
  apply PathAlgebra.ringHom_ext_of_surjective (mk R E) (mk_surjective R E) <;> intro _ <;> simp

/-- Ring isomorphism `leavittPathAlgebra R E ≃+* leavittPathAlgebra S E` along `R ≃+* S`. -/
noncomputable def mapRingEquiv (e : R ≃+* S) :
    leavittPathAlgebra R E ≃+* leavittPathAlgebra S E :=
  RingEquiv.ofRingHom (mapRingHom E e.toRingHom) (mapRingHom E e.symm.toRingHom)
    (by rw [← mapRingHom_comp, e.toRingHom_comp_symm_toRingHom, mapRingHom_id])
    (by rw [← mapRingHom_comp, e.symm_toRingHom_comp_toRingHom, mapRingHom_id])

@[simp] theorem mapRingEquiv_apply (e : R ≃+* S) (z : leavittPathAlgebra R E) :
    mapRingEquiv E e z = mapRingHom E e.toRingHom z := by
  rw [mapRingEquiv, RingEquiv.ofRingHom_apply]

@[simp] theorem mapRingEquiv_symm (e : R ≃+* S) :
    (mapRingEquiv E e).symm = mapRingEquiv E e.symm := by
  ext z; rw [mapRingEquiv_apply, mapRingEquiv, RingEquiv.ofRingHom_symm_apply]

end BaseChange

/-! ### 2. Universal scalar extension -/

section ScalarExtension

variable (R : Type w) (S : Type z) (E : Type u)
  [CommRing R] [CommRing S] [Algebra R S] [Quiver.{v} E] [Finite E]

private noncomputable instance : Algebra R (leavittPathAlgebra S E) :=
  Algebra.compHom (leavittPathAlgebra S E) (algebraMap R S)

private instance : IsScalarTower R S (leavittPathAlgebra S E) := IsScalarTower.of_algebraMap_eq' rfl

private noncomputable def coeffAlgHom : leavittPathAlgebra R E →ₐ[R] leavittPathAlgebra S E where
  __ := mapRingHom E (algebraMap R S)
  commutes' r := mapRingHom_algebraMap E (algebraMap R S) r

private noncomputable def scalarExtForward :
    S ⊗[R] leavittPathAlgebra R E →ₐ[S] leavittPathAlgebra S E :=
  AlgHom.liftEquiv R S (leavittPathAlgebra R E) (leavittPathAlgebra S E) (coeffAlgHom R S E)

private noncomputable def scalarExtInverse :
    leavittPathAlgebra S E →ₐ[S] S ⊗[R] leavittPathAlgebra R E :=
  lift S ((canonicalCKFamily R E).map
    (Algebra.TensorProduct.includeRight : leavittPathAlgebra R E →ₐ[R]
      S ⊗[R] leavittPathAlgebra R E))

private theorem scalarExt_leftInverse :
    (scalarExtInverse R S E).comp (scalarExtForward R S E) =
      AlgHom.id S (S ⊗[R] leavittPathAlgebra R E) := by
  apply Algebra.TensorProduct.ext_ring
  refine algHom_ext (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
    simp [scalarExtForward, scalarExtInverse, coeffAlgHom]

private theorem scalarExt_rightInverse :
    (scalarExtForward R S E).comp (scalarExtInverse R S E) =
      AlgHom.id S (leavittPathAlgebra S E) := by
  refine algHom_ext (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
    simp [scalarExtForward, scalarExtInverse, coeffAlgHom]

/-- **Universal scalar-extension isomorphism for Leavitt path algebras**: for any commutative
`R`-algebra `S` and quiver `E` with finite vertex set, `S ⊗[R] leavittPathAlgebra R E` is
canonically isomorphic as an `S`-algebra to `leavittPathAlgebra S E`. -/
noncomputable def scalarExtensionEquiv :
    S ⊗[R] leavittPathAlgebra R E ≃ₐ[S] leavittPathAlgebra S E :=
  AlgEquiv.ofAlgHom (scalarExtForward R S E) (scalarExtInverse R S E)
    (scalarExt_rightInverse R S E) (scalarExt_leftInverse R S E)

@[simp] theorem scalarExtensionEquiv_tmul (s : S) (z : leavittPathAlgebra R E) :
    scalarExtensionEquiv R S E (s ⊗ₜ[R] z) = s • mapRingHom E (algebraMap R S) z := by
  rw [scalarExtensionEquiv, AlgEquiv.ofAlgHom_apply, scalarExtForward, AlgHom.liftEquiv_tmul]; rfl

@[simp] theorem scalarExtensionEquiv_symm_vertex (v : E) :
    (scalarExtensionEquiv R S E).symm (vertex S v) = 1 ⊗ₜ[R] vertex R v := by
  rw [scalarExtensionEquiv, AlgEquiv.ofAlgHom_symm_apply]; simp [scalarExtInverse]

@[simp] theorem scalarExtensionEquiv_symm_realArrow {u v : E} (e : u ⟶ v) :
    (scalarExtensionEquiv R S E).symm (realArrow S e) = 1 ⊗ₜ[R] realArrow R e := by
  rw [scalarExtensionEquiv, AlgEquiv.ofAlgHom_symm_apply]; simp [scalarExtInverse]

@[simp] theorem scalarExtensionEquiv_symm_ghostArrow {u v : E} (e : u ⟶ v) :
    (scalarExtensionEquiv R S E).symm (ghostArrow S e) = 1 ⊗ₜ[R] ghostArrow R e := by
  rw [scalarExtensionEquiv, AlgEquiv.ofAlgHom_symm_apply]; simp [scalarExtInverse]

@[simp] theorem scalarExtensionEquiv_symm_mapRingHom (z : leavittPathAlgebra R E) :
    (scalarExtensionEquiv R S E).symm (mapRingHom E (algebraMap R S) z) = 1 ⊗ₜ[R] z := by
  apply (scalarExtensionEquiv R S E).injective
  rw [AlgEquiv.apply_symm_apply, scalarExtensionEquiv_tmul, one_smul]

@[simp] theorem scalarExtensionEquiv_symm_mk_ofPath (p : Quiver.TotalPath (Symmetrify E)) :
    (scalarExtensionEquiv R S E).symm (mk S E (ofPath p)) = 1 ⊗ₜ[R] mk R E (ofPath p) := by
  rw [← mapRingHom_mk_ofPath E (algebraMap R S) p, scalarExtensionEquiv_symm_mapRingHom]

end ScalarExtension

end LeavittPathAlgebra

end TauCeti
