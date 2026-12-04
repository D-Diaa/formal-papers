module

public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.ParabolicProduct

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Cotensor Pushforward of Hopf–Galois Torsors and Normalized Brauer Invariants

Develops the (under standard Lean axioms) cotensor pushforward of commutative Hopf–Galois torsors
along bialgebra
homomorphisms `f : Q →ₐc[k] H` (corresponding to affine group-scheme homomorphisms
$\mathrm{Spec}\,H \to \mathrm{Spec}\,Q$), functoriality as a `TorsorFunctorMorphism`, normalized
Brauer invariants `NormBrauerInv`, and the (under standard Lean axioms) Brauer invariant descent
criterion.

## Main declarations (`namespace AlgebraicGeometry`)

- **Cotensor pushforward**: `coactAlgHomK`, `cotensorLeftMapK`, `cotensorRightMapK`,
  `cotensorCarrier`, `cotensorComoduleAlgebra`, `hopfTorsorPushforward`,
  `hopfTorsorPushforwardCongr`, `hopfTorsorPushforward_trivial`,
  `hopfTorsorPushforwardBaseChange`, `torsorPushforward`, `torsorPushforward_mk`,
  `torsorPushforward_one`, `torsorPushforwardMorphism`.
- **Normalized Brauer invariants and descent**: `NormBrauerInv`, `NormBrauerInv.eval`,
  `NormBrauerInv.eval_one`, `NormBrauerInv.eval_mul`, `NormBrauerInv.eval_triv`,
  `NormBrauerInv.evalHom`, `NormBrauerInv.pullbackHom`, `NormBrauerInv.pullbackHom_eval`,
  `HasInjectiveVersalBrauerEval`,
  `NormBrauerInv.eq_one_of_eval_versal_eq_one_of_pullback_injective`.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
open PaperLib.AlgebraicGeometry
section CotensorAndBrauer

variable {k H Q K L : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing Q] [HopfAlgebra k Q] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- Coaction of a `HopfGaloisTorsor k H K` lifted to a `K`-algebra homomorphism
`T.carrier →ₐ[K] T.carrier ⊗[k] H`. -/
@[expose]
noncomputable def coactAlgHomK (T : HopfGaloisTorsor k H K) :
    T.carrier →ₐ[K] T.carrier ⊗[k] H where
  toRingHom := (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier).toRingHom
  commutes' c := by
    change TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier (algebraMap K T.carrier c) =
      algebraMap K T.carrier c ⊗ₜ[k] (1 : H)
    rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp
        (T.isHopfGaloisOver.algebraMap_mem_coinvariants c)]

/-- Left equalizer map `T.carrier ⊗[k] Q →ₐ[K] (T.carrier ⊗[k] H) ⊗[k] Q` inducing the
cotensor product `(T ⊗[k] Q)^H`. -/
@[expose]
noncomputable def cotensorLeftMapK (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[k] Q →ₐ[K] (T.carrier ⊗[k] H) ⊗[k] Q where
  toRingHom := (Algebra.TensorProduct.map
    (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier) (AlgHom.id k Q)).toRingHom
  commutes' c := by
    change Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier)
      (AlgHom.id k Q) (algebraMap K T.carrier c ⊗ₜ[k] (1 : Q)) =
      (algebraMap K T.carrier c ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : Q)
    rw [Algebra.TensorProduct.map_tmul, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp
        (T.isHopfGaloisOver.algebraMap_mem_coinvariants c), map_one]

private lemma cotensorLeftMapK_tmul (T : HopfGaloisTorsor k H K) (a : T.carrier) (q : Q) :
    cotensorLeftMapK T (a ⊗ₜ[k] q) = TauCeti.Comodule.coact (R := k) (C := H) a ⊗ₜ[k] q := by
  change Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier)
    (AlgHom.id k Q) (a ⊗ₜ[k] q) = _
  rw [Algebra.TensorProduct.map_tmul, TauCeti.ComoduleAlgebra.coactAlgHom_apply, AlgHom.id_apply]

/-- Right equalizer map `T.carrier ⊗[k] Q →ₐ[K] (T.carrier ⊗[k] H) ⊗[k] Q` along
`f : Q →ₐc[k] H`. -/
@[expose]
noncomputable def cotensorRightMapK (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[k] Q →ₐ[K] (T.carrier ⊗[k] H) ⊗[k] Q where
  toRingHom := ((Algebra.TensorProduct.assoc k k k T.carrier H Q).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k T.carrier)
      ((Bialgebra.TensorProduct.map f (BialgHom.id k Q)).toAlgHom.comp
        (Bialgebra.comulAlgHom k Q)))).toRingHom
  commutes' c := by
    change (Algebra.TensorProduct.assoc k k k T.carrier H Q).symm
      (Algebra.TensorProduct.map (AlgHom.id k T.carrier)
        ((Bialgebra.TensorProduct.map f (BialgHom.id k Q)).toAlgHom.comp
          (Bialgebra.comulAlgHom k Q)) (algebraMap K T.carrier c ⊗ₜ[k] (1 : Q))) =
      (algebraMap K T.carrier c ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : Q)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul]

private lemma cotensorRightMapK_tmul (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (a : T.carrier) (q : Q) :
    cotensorRightMapK f T (a ⊗ₜ[k] q) =
      (Algebra.TensorProduct.assoc k k k T.carrier H Q).symm
        (a ⊗ₜ[k] (Bialgebra.TensorProduct.map f (BialgHom.id k Q))
          (Coalgebra.comul (R := k) q)) :=
  rfl

/-- Underlying `K`-subalgebra `(T.carrier ⊗[k] Q)^H` of the cotensor pushforward of `T` along
`f : Q →ₐc[k] H`. -/
@[expose]
noncomputable def cotensorCarrier (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    Subalgebra K (T.carrier ⊗[k] Q) :=
  AlgHom.equalizer (cotensorLeftMapK T) (cotensorRightMapK f T)

/-- Definitional unfolding of `cotensorCarrier`. -/
theorem cotensorCarrier_def (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    cotensorCarrier f T = AlgHom.equalizer (cotensorLeftMapK T) (cotensorRightMapK f T) :=
  rfl

private noncomputable def cotensorValAlgHomk (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    cotensorCarrier f T →ₐ[k] T.carrier ⊗[k] Q :=
  (cotensorCarrier f T).val.restrictScalars k

private noncomputable def cotensorAmbientCoact (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[k] Q →ₐ[k] (T.carrier ⊗[k] Q) ⊗[k] Q :=
  let hQ : ∀ r : k, algebraMap k Q r ∈ TauCeti.ComoduleAlgebra.coinvariants k Q Q :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k Q Q).algebraMap_mem r
  (TauCeti.ComoduleAlgebra.baseChangeCoact T.carrier hQ).restrictScalars k

private lemma cotensorAmbientCoact_tmul (T : HopfGaloisTorsor k H K) (a : T.carrier) (q : Q) :
    cotensorAmbientCoact T (a ⊗ₜ[k] q) =
      (Algebra.TensorProduct.assoc k k k T.carrier Q Q).symm
        (a ⊗ₜ[k] Coalgebra.comul (R := k) q) := by
  simp only [cotensorAmbientCoact, AlgHom.coe_restrictScalars',
    TauCeti.ComoduleAlgebra.baseChangeCoact_tmul]
  generalize Coalgebra.comul (R := k) q = c
  induction c using TensorProduct.inductionOn with
  | tmul q₁ q₂ => simp
  | add u v hu hv => simp [TensorProduct.tmul_add, hu, hv]

private noncomputable def cotensorMidAssoc (T : HopfGaloisTorsor k H K) :
    ((T.carrier ⊗[k] H) ⊗[k] Q) ⊗[k] Q ≃ₐ[k] (T.carrier ⊗[k] H) ⊗[k] (Q ⊗[k] Q) :=
  Algebra.TensorProduct.assoc k k k (T.carrier ⊗[k] H) Q Q

private lemma rTensor_ambientCoact_comm_left (T : HopfGaloisTorsor k H K)
    (y : T.carrier ⊗[k] Q) :
    cotensorMidAssoc T
        (((cotensorLeftMapK T).restrictScalars k).toLinearMap.rTensor Q
          (cotensorAmbientCoact T y)) =
      (Algebra.TensorProduct.map (AlgHom.id k (T.carrier ⊗[k] H))
        (Bialgebra.comulAlgHom k Q)) (cotensorLeftMapK T y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a q =>
    rw [cotensorAmbientCoact_tmul, cotensorLeftMapK_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
    generalize Coalgebra.comul (R := k) q = cq
    induction cq using TensorProduct.inductionOn with
    | tmul q₁ q₂ =>
      simp only [Algebra.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', cotensorLeftMapK_tmul,
        cotensorMidAssoc, Algebra.TensorProduct.assoc_tmul]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

private lemma rTensor_ambientCoact_comm_right (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (y : T.carrier ⊗[k] Q) :
    cotensorMidAssoc T
        (((cotensorRightMapK f T).restrictScalars k).toLinearMap.rTensor Q
          (cotensorAmbientCoact T y)) =
      (Algebra.TensorProduct.map (AlgHom.id k (T.carrier ⊗[k] H))
        (Bialgebra.comulAlgHom k Q)) (cotensorRightMapK f T y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a q =>
    have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := Q)) q
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hco
    have hco_eq : LinearMap.rTensor Q (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) q) =
        (TensorProduct.assoc k Q Q Q).symm
          (LinearMap.lTensor Q (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) q)) :=
      (TensorProduct.assoc k Q Q Q).eq_symm_apply.mpr hco
    let assocQ := (TensorProduct.assoc k Q Q Q).toLinearMap
    have hlhs : ∀ z : Q ⊗[k] Q,
        cotensorMidAssoc T (((cotensorRightMapK f T).restrictScalars k).toLinearMap.rTensor Q
          ((Algebra.TensorProduct.assoc k k k T.carrier Q Q).symm (a ⊗ₜ[k] z))) =
          (Algebra.TensorProduct.assoc k k k T.carrier H (Q ⊗[k] Q)).symm
            (a ⊗ₜ[k] TensorProduct.map f.toLinearMap (LinearMap.id : Q ⊗[k] Q →ₗ[k] Q ⊗[k] Q)
              (assocQ (LinearMap.rTensor Q (Coalgebra.comul (R := k)) z))) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul q₁ q₂ =>
        simp only [Algebra.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', cotensorRightMapK_tmul,
          assocQ, LinearEquiv.coe_toLinearMap]
        generalize Coalgebra.comul (R := k) q₁ = cq₁
        induction cq₁ using TensorProduct.inductionOn with
        | tmul x y => simp [cotensorMidAssoc]; rfl
        | add u v hu hv =>
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    rw [cotensorAmbientCoact_tmul, hlhs, hco_eq, cotensorRightMapK_tmul]
    simp only [assocQ, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    generalize Coalgebra.comul (R := k) q = cq
    induction cq using TensorProduct.inductionOn with
    | tmul q₁ q₂ =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
        Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
      generalize Coalgebra.comul (R := k) q₂ = cq₂
      induction cq₂ using TensorProduct.inductionOn with
      | tmul y₁ y₂ => rfl
      | add u v hu hv => simp only [TensorProduct.tmul_add, hu, hv]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

private lemma ambientCoact_mem_cotensor_tensor {f : Q →ₐc[k] H} {T : HopfGaloisTorsor k H K}
    (x : cotensorCarrier f T) :
    cotensorAmbientCoact T x.1 ∈
      LinearMap.range
        (TensorProduct.map (cotensorValAlgHomk f T).toLinearMap (LinearMap.id : Q →ₗ[k] Q)) := by
  have _ : Module.Free k Q := Module.Free.of_divisionRing k Q
  let Sk : Submodule k (T.carrier ⊗[k] Q) := (cotensorCarrier f T).toSubmodule.restrictScalars k
  have hrange : LinearMap.range
      (TensorProduct.map (cotensorValAlgHomk f T).toLinearMap (LinearMap.id : Q →ₗ[k] Q)) =
      LinearMap.range (TensorProduct.map Sk.subtype (LinearMap.id : Q →ₗ[k] Q)) := rfl
  rw [hrange, Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  intro φ
  let L : T.carrier ⊗[k] Q →ₗ[k] (T.carrier ⊗[k] H) ⊗[k] Q :=
    ((cotensorLeftMapK T).restrictScalars k).toLinearMap -
      ((cotensorRightMapK f T).restrictScalars k).toLinearMap
  have hLr : L.rTensor Q (cotensorAmbientCoact T x.1) = 0 := by
    apply (cotensorMidAssoc T).injective
    rw [map_zero, LinearMap.rTensor_sub]
    change cotensorMidAssoc T
        (((cotensorLeftMapK T).restrictScalars k).toLinearMap.rTensor Q
            (cotensorAmbientCoact T x.1) -
          ((cotensorRightMapK f T).restrictScalars k).toLinearMap.rTensor Q
            (cotensorAmbientCoact T x.1)) = 0
    rw [map_sub, rTensor_ambientCoact_comm_left, rTensor_ambientCoact_comm_right, ← map_sub]
    have hx' : cotensorLeftMapK T x.1 - cotensorRightMapK f T x.1 = 0 := sub_eq_zero.mpr x.2
    rw [hx', map_zero]
  change cotensorLeftMapK T (LinearMap.tensorComponent φ (cotensorAmbientCoact T x.1)) =
    cotensorRightMapK f T (LinearMap.tensorComponent φ (cotensorAmbientCoact T x.1))
  rw [← sub_eq_zero]
  change L (LinearMap.tensorComponent φ (cotensorAmbientCoact T x.1)) = 0
  rw [← LinearMap.tensorComponent_rTensor, hLr, map_zero]

/-- Right `Q`-comodule algebra structure on the cotensor carrier `cotensorCarrier f T`. -/
@[instance_reducible]
noncomputable def cotensorComoduleAlgebra (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    TauCeti.ComoduleAlgebra k Q (cotensorCarrier f T) :=
  let E := cotensorCarrier f T
  let hQ : ∀ r : k, algebraMap k Q r ∈ TauCeti.ComoduleAlgebra.coinvariants k Q Q :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k Q Q).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[k] Q) :=
    TauCeti.ComoduleAlgebra.baseChange T.carrier hQ
  let incl : E ⊗[k] Q →ₐ[k] (T.carrier ⊗[k] Q) ⊗[k] Q :=
    Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k Q)
  have hinj : Function.Injective incl := by
    change Function.Injective (LinearMap.rTensor Q (cotensorValAlgHomk f T).toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  let incl2 : E ⊗[k] (Q ⊗[k] Q) →ₐ[k] (T.carrier ⊗[k] Q) ⊗[k] (Q ⊗[k] Q) :=
    Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k (Q ⊗[k] Q))
  have hinj2 : Function.Injective incl2 := by
    change Function.Injective (LinearMap.rTensor (Q ⊗[k] Q) (cotensorValAlgHomk f T).toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  have hinjk : Function.Injective ((cotensorValAlgHomk f T).toLinearMap.rTensor k) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  let coactFun : E → E ⊗[k] Q := fun x ↦ (ambientCoact_mem_cotensor_tensor x).choose
  have hcoact_spec (x : E) : incl (coactFun x) = cotensorAmbientCoact T x.1 :=
    (ambientCoact_mem_cotensor_tensor x).choose_spec
  let coactLM : E →ₗ[k] E ⊗[k] Q :=
    { toFun := coactFun
      map_add' := fun x y ↦ hinj (by simp [map_add, hcoact_spec])
      map_smul' := fun r x ↦ hinj (by
        rw [map_smul, hcoact_spec, hcoact_spec]
        exact map_smul (cotensorAmbientCoact T) r x.1) }
  { coact := coactLM
    coassoc := LinearMap.ext fun x ↦ hinj2 <| by
      change incl2 ((TensorProduct.assoc k E Q Q) (coactLM.rTensor Q (coactLM x))) =
        incl2 (LinearMap.lTensor E (Coalgebra.comul (R := k)) (coactLM x))
      have h1 : ∀ z : E ⊗[k] Q,
          incl2 ((TensorProduct.assoc k E Q Q) (coactLM.rTensor Q z)) =
            (TensorProduct.assoc k (T.carrier ⊗[k] Q) Q Q)
              (LinearMap.rTensor Q (TauCeti.Comodule.coact (R := k) (C := Q)) (incl z)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a q =>
          simp only [LinearMap.rTensor_tmul, incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          have hia : ∀ w : E ⊗[k] Q,
              incl2 (TensorProduct.assoc k E Q Q (w ⊗ₜ[k] q)) =
                TensorProduct.assoc k (T.carrier ⊗[k] Q) Q Q ((incl w) ⊗ₜ[k] q) := by
            intro w
            induction w using TensorProduct.inductionOn with
            | tmul e q' => simp [incl, incl2]
            | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
          rw [hia]
          change _ = TensorProduct.assoc k (T.carrier ⊗[k] Q) Q Q
            (cotensorAmbientCoact T a.1 ⊗ₜ[k] q)
          rw [← hcoact_spec a]
          rfl
        | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]
      have h2 : ∀ z : E ⊗[k] Q,
          incl2 (LinearMap.lTensor E (Coalgebra.comul (R := k)) z) =
            LinearMap.lTensor (T.carrier ⊗[k] Q) (Coalgebra.comul (R := k)) (incl z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a q =>
          simp only [LinearMap.lTensor_tmul, incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          generalize Coalgebra.comul (R := k) q = cq
          induction cq using TensorProduct.inductionOn with
          | tmul q₁ q₂ => simp [incl2]
          | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
        | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]
      rw [h1 (coactLM x), h2 (coactLM x)]
      change (TensorProduct.assoc k (T.carrier ⊗[k] Q) Q Q)
          (LinearMap.rTensor Q (TauCeti.Comodule.coact (R := k) (C := Q))
            (incl (coactFun x))) =
        LinearMap.lTensor (T.carrier ⊗[k] Q) (Coalgebra.comul (R := k)) (incl (coactFun x))
      rw [hcoact_spec x]
      exact LinearMap.congr_fun
        (TauCeti.Comodule.coassoc (R := k) (C := Q) (M := T.carrier ⊗[k] Q)) x.1
    lTensor_counit_comp_coact := LinearMap.ext fun x ↦ hinjk <| by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply]
      have hcou : ∀ z : E ⊗[k] Q,
          ((cotensorValAlgHomk f T).toLinearMap.rTensor k)
            (LinearMap.lTensor E (Coalgebra.counit (R := k)) z) =
            LinearMap.lTensor (T.carrier ⊗[k] Q) (Coalgebra.counit (R := k)) (incl z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a q => simp [incl]
        | add u v hu hv => simp [map_add, hu, hv]
      rw [hcou (coactLM x)]
      change LinearMap.lTensor (T.carrier ⊗[k] Q) (Coalgebra.counit (R := k))
          (incl (coactFun x)) =
        x.1 ⊗ₜ[k] (1 : k)
      rw [hcoact_spec x]
      exact LinearMap.congr_fun
        (TauCeti.Comodule.lTensor_counit_comp_coact (R := k) (C := Q) (M := T.carrier ⊗[k] Q)) x.1
    coact_one := hinj (by
      change incl (coactFun 1) = incl 1
      rw [hcoact_spec, Subalgebra.coe_one, map_one, map_one])
    coact_mul := fun x y ↦ hinj (by
      change incl (coactFun (x * y)) = incl (coactFun x * coactFun y)
      rw [map_mul, hcoact_spec, hcoact_spec, hcoact_spec, Subalgebra.coe_mul, map_mul]) }

private lemma cotensorComoduleAlgebra_incl_coact (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (x : cotensorCarrier f T) :
    let _ := cotensorComoduleAlgebra f T
    Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k Q)
        (TauCeti.Comodule.coact (R := k) (C := Q) x) =
      cotensorAmbientCoact T x.1 := by
  dsimp only [cotensorComoduleAlgebra]
  change (TensorProduct.map (cotensorValAlgHomk f T).toLinearMap (LinearMap.id : Q →ₗ[k] Q))
      (ambientCoact_mem_cotensor_tensor x).choose = cotensorAmbientCoact T x.1
  exact (ambientCoact_mem_cotensor_tensor x).choose_spec

private lemma cotensor_algebraMap_mem_coinvariants (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (c : K) :
    let _ := cotensorComoduleAlgebra f T
    algebraMap K (cotensorCarrier f T) c ∈
      TauCeti.ComoduleAlgebra.coinvariants k Q (cotensorCarrier f T) := by
  let _ := cotensorComoduleAlgebra f T
  have incl_inj : Function.Injective
      (Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k Q)) := by
    change Function.Injective (LinearMap.rTensor Q (cotensorValAlgHomk f T).toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
  apply incl_inj
  rw [cotensorComoduleAlgebra_incl_coact]
  change cotensorAmbientCoact T (algebraMap K T.carrier c ⊗ₜ[k] 1) =
    (algebraMap K T.carrier c ⊗ₜ[k] 1) ⊗ₜ[k] 1
  rw [cotensorAmbientCoact_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_symm_tmul]

private lemma faithfullyFlat_of_field_nontrivial (A : Type u) [CommRing A] [Algebra K A]
    [Nontrivial A] : Module.FaithfullyFlat K A := by
  have _ : Module.Free K A := Module.Free.of_divisionRing K A
  refine Module.FaithfullyFlat.of_comap_surjective fun P ↦ ?_
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  refine ⟨⟨m, hm.isPrime⟩, PrimeSpectrum.ext ?_⟩
  have heq : ∀ I : Ideal K, I ≠ ⊤ → I = ⊥ := fun I hI ↦
    eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦
      hI (Ideal.eq_top_of_isUnit_mem I hx (Ne.isUnit hx0))
  exact (heq _ (hm.isPrime.comap (algebraMap K A)).ne_top).trans
    (heq _ P.isPrime.ne_top).symm

private lemma cotensor_nontrivial (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    Nontrivial (cotensorCarrier f T) := by
  have _ : Nontrivial T.carrier :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.nontrivial
      (F := k) (H := H) (K := K) (A := T.carrier)
  have _ : Nontrivial Q := (Bialgebra.counitAlgHom k Q).domain_nontrivial
  have _ : Module.Free k T.carrier := Module.Free.of_divisionRing k T.carrier
  have _ : Module.Free k Q := Module.Free.of_divisionRing k Q
  have _ : Nontrivial (T.carrier ⊗[k] Q) := inferInstance
  exact ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

private noncomputable def cotensorBaseChangeMul (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[K] (T.carrier ⊗[k] Q) →ₐ[T.carrier] T.carrier ⊗[k] Q :=
  Algebra.TensorProduct.lift
    (Algebra.ofId T.carrier (T.carrier ⊗[k] Q))
    { toRingHom := RingHom.id (T.carrier ⊗[k] Q), commutes' := fun _ ↦ rfl }
    (fun _ _ ↦ Commute.all _ _)

private noncomputable def cotensorGaloisEquiv (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[K] T.carrier ≃ₐ[T.carrier] T.carrier ⊗[k] H :=
  let hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let β := AlgEquiv.ofBijective (TauCeti.ComoduleAlgebra.galoisMap K hK)
    T.isHopfGaloisOver.bijective_galoisMap
  { toRingEquiv := β.toRingEquiv
    commutes' := fun a ↦ by
      change TauCeti.ComoduleAlgebra.galoisMap K hK (a ⊗ₜ[K] 1) =
        algebraMap T.carrier (T.carrier ⊗[k] H) a
      simp [TauCeti.ComoduleAlgebra.galoisMap_tmul, Algebra.TensorProduct.algebraMap_apply] }

private lemma exists_lTensor_eq_of_lTensor_ker {K₀ A E M N : Type u} [Field K₀]
    [AddCommGroup A] [Module K₀ A] [AddCommGroup E] [Module K₀ E]
    [AddCommGroup M] [Module K₀ M] [AddCommGroup N] [Module K₀ N]
    (ι : E →ₗ[K₀] M) (hι : Function.Injective ι) (L : M →ₗ[K₀] N)
    (hker : ∀ m : M, (∃ e : E, ι e = m) ↔ L m = 0)
    (y : A ⊗[K₀] M) (hy : L.lTensor A y = 0) :
    ∃ w : A ⊗[K₀] E, ι.lTensor A w = y := by
  classical
  let b := Module.Basis.ofVectorSpace K₀ A
  let eM := TensorProduct.equivFinsuppOfBasisLeft b (N := M)
  let eE := TensorProduct.equivFinsuppOfBasisLeft b (N := E)
  have hcoord : ∀ i, ∃ e : E, ι e = eM y i := fun i ↦
    (hker _).mpr ((b.lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft L y).mp hy i)
  let g : _ →₀ E :=
    Finsupp.onFinset (eM y).support (fun i ↦ (hcoord i).choose) fun i hi ↦ by
      by_contra hnot
      exact hi (hι ((hcoord i).choose_spec.trans
        ((Finsupp.notMem_support_iff.mp hnot).trans ι.map_zero.symm)))
  refine ⟨eE.symm g, eM.injective ?_⟩
  ext i
  rw [Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply, eE.apply_symm_apply]
  exact (hcoord i).choose_spec

private noncomputable def cotensorPsi0 (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[k] Q →ₐ[T.carrier] T.carrier ⊗[K] (T.carrier ⊗[k] Q) :=
  let β := cotensorGaloisEquiv T
  let ψ1 : T.carrier ⊗[k] Q →ₐ[T.carrier] T.carrier ⊗[k] (H ⊗[k] Q) :=
    { toRingHom := (Algebra.TensorProduct.map (AlgHom.id k T.carrier)
        ((Bialgebra.TensorProduct.map f (BialgHom.id k Q)).toAlgHom.comp
          (Bialgebra.comulAlgHom k Q))).toRingHom
      commutes' := fun a ↦ by
        change Algebra.TensorProduct.map (AlgHom.id k T.carrier)
          ((Bialgebra.TensorProduct.map f (BialgHom.id k Q)).toAlgHom.comp
            (Bialgebra.comulAlgHom k Q)) (a ⊗ₜ[k] (1 : Q)) =
          a ⊗ₜ[k] (1 : H ⊗[k] Q)
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] }
  let assocH : T.carrier ⊗[k] (H ⊗[k] Q) →ₐ[T.carrier] (T.carrier ⊗[k] H) ⊗[k] Q :=
    (Algebra.TensorProduct.assoc k k T.carrier T.carrier H Q).symm.toAlgHom
  let ψ2 : (T.carrier ⊗[k] H) ⊗[k] Q →ₐ[T.carrier] (T.carrier ⊗[K] T.carrier) ⊗[k] Q :=
    { toRingHom := (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k)
        (AlgHom.id k Q)).toRingHom
      commutes' := fun a ↦ by
        change Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k Q)
          ((algebraMap T.carrier (T.carrier ⊗[k] H) a) ⊗ₜ[k] (1 : Q)) =
          (algebraMap T.carrier (T.carrier ⊗[K] T.carrier) a) ⊗ₜ[k] (1 : Q)
        rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
          β.symm.commutes, AlgHom.id_apply] }
  let assocT : (T.carrier ⊗[K] T.carrier) ⊗[k] Q →ₐ[T.carrier]
      T.carrier ⊗[K] (T.carrier ⊗[k] Q) :=
    (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q).toAlgHom
  assocT.comp (ψ2.comp (assocH.comp ψ1))

private lemma cotensorPsi0_tmul (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (a : T.carrier) (q : Q) :
    cotensorPsi0 f T (a ⊗ₜ[k] q) =
      (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
        (Algebra.TensorProduct.map ((cotensorGaloisEquiv T).symm.toAlgHom.restrictScalars k)
          (AlgHom.id k Q)
          ((Algebra.TensorProduct.assoc k k T.carrier T.carrier H Q).symm
            (a ⊗ₜ[k] (Bialgebra.TensorProduct.map f (BialgHom.id k Q))
              (Coalgebra.comul (R := k) q)))) :=
  rfl

private lemma cotensorGaloisEquiv_coact (T : HopfGaloisTorsor k H K)
    (w : T.carrier ⊗[K] T.carrier) :
    (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm
        ((coactAlgHomK T).toLinearMap.lTensor T.carrier w) =
      (Algebra.TensorProduct.map ((cotensorGaloisEquiv T).symm.toAlgHom.restrictScalars k)
        (AlgHom.id k H))
        ((Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm
          ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier
            (cotensorGaloisEquiv T w))) := by
  let β := cotensorGaloisEquiv T
  have hco_lm : (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier).toLinearMap =
      TauCeti.Comodule.coact (R := k) (C := H) :=
    LinearMap.ext fun z ↦ TauCeti.ComoduleAlgebra.coactAlgHom_apply z
  have hcomul_lm : (Bialgebra.comulAlgHom k H).toLinearMap = Coalgebra.comul (R := k) :=
    LinearMap.ext fun z ↦ Bialgebra.comulAlgHom_apply k H z
  have hassoc_eq (z : T.carrier ⊗[k] (H ⊗[k] H)) :
      (TensorProduct.assoc k T.carrier H H).symm z =
        (Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm z := by
    induction z using TensorProduct.inductionOn with
    | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c => rfl
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    have hβxy : β (x ⊗ₜ[K] y) =
        (x ⊗ₜ[k] (1 : H)) * TauCeti.Comodule.coact (R := k) (C := H) y := by
      change TauCeti.ComoduleAlgebra.galoisMap K _ (x ⊗ₜ[K] y) = _
      simp [TauCeti.ComoduleAlgebra.galoisMap_tmul]
    have hco_y : (TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier).toLinearMap.rTensor H
        (TauCeti.Comodule.coact (R := k) (C := H) y) =
        (Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm
          ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier
            (TauCeti.Comodule.coact (R := k) (C := H) y)) := by
      rw [hco_lm, hcomul_lm, ← hassoc_eq]
      have h := LinearMap.congr_fun
        (TauCeti.Comodule.coassoc (R := k) (C := H) (M := T.carrier)) y
      exact (TensorProduct.assoc k T.carrier H H).eq_symm_apply.mpr h
    have key : (Algebra.TensorProduct.map (β.toAlgHom.restrictScalars k) (AlgHom.id k H))
        ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm
          ((coactAlgHomK T).toLinearMap.lTensor T.carrier (x ⊗ₜ[K] y))) =
        (Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm
          ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier (β (x ⊗ₜ[K] y))) := by
      rw [LinearMap.lTensor_tmul]
      have hco_eq : (coactAlgHomK T).toLinearMap y =
          TauCeti.Comodule.coact (R := k) (C := H) y := by
        change TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier y = _
        rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
      rw [hco_eq, hβxy]
      have hco1 : (Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier (x ⊗ₜ[k] (1 : H)) =
          x ⊗ₜ[k] (1 ⊗ₜ[k] (1 : H)) := by
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      have hl1 : ∀ u : T.carrier ⊗[k] H,
          (Algebra.TensorProduct.map (β.toAlgHom.restrictScalars k) (AlgHom.id k H))
            ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm
              (x ⊗ₜ[K] u)) =
          ((x ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) *
            ((TauCeti.ComoduleAlgebra.coactAlgHom k H T.carrier).toLinearMap.rTensor H u) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul y₁ h =>
          simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
            AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
            LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
            TauCeti.ComoduleAlgebra.coactAlgHom_apply]
          have hβxy₁ : β (x ⊗ₜ[K] y₁) =
              (x ⊗ₜ[k] (1 : H)) * TauCeti.Comodule.coact (R := k) (C := H) y₁ := by
            change TauCeti.ComoduleAlgebra.galoisMap K _ (x ⊗ₜ[K] y₁) = _
            simp [TauCeti.ComoduleAlgebra.galoisMap_tmul]
          rw [hβxy₁, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
      rw [hl1]
      have hl_mul : (Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier
          ((x ⊗ₜ[k] (1 : H)) * TauCeti.Comodule.coact (R := k) (C := H) y) =
          ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier (x ⊗ₜ[k] (1 : H))) *
            ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier
              (TauCeti.Comodule.coact (R := k) (C := H) y)) :=
        map_mul (Algebra.TensorProduct.map (AlgHom.id k T.carrier) (Bialgebra.comulAlgHom k H)) _ _
      rw [hl_mul, map_mul, hco_y, hco1]
      generalize TauCeti.Comodule.coact (R := k) (C := H) y = cy
      induction cy using TensorProduct.inductionOn with
      | tmul y₁ h =>
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply]
        generalize Coalgebra.comul (R := k) h = ch
        induction ch using TensorProduct.inductionOn with
        | tmul h₁ h₂ => simp
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
      | add u v hu hv => simp only [map_add, mul_add, hu, hv]
    have hcomp_id : (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k)
        (AlgHom.id k H)).comp (Algebra.TensorProduct.map (β.toAlgHom.restrictScalars k)
          (AlgHom.id k H)) = AlgHom.id k ((T.carrier ⊗[K] T.carrier) ⊗[k] H) := by
      ext z <;> simp
    have hinv := congrArg (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k)
      (AlgHom.id k H)) key
    rwa [← AlgHom.comp_apply, hcomp_id, AlgHom.id_apply] at hinv
  | add u v hu hv =>
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]

private lemma cotensorDiff_lTensor_psi0 (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (z : T.carrier ⊗[k] Q) :
    ((cotensorLeftMapK T).toLinearMap - (cotensorRightMapK f T).toLinearMap).lTensor T.carrier
      (cotensorPsi0 f T z) = 0 := by
  let β := cotensorGaloisEquiv T
  have hβ_symm (u : T.carrier ⊗[k] H) :
      (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm
          ((coactAlgHomK T).toLinearMap.lTensor T.carrier (β.symm u)) =
        (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k H))
          ((Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm
            ((Bialgebra.comulAlgHom k H).toLinearMap.lTensor T.carrier u)) := by
    have h := cotensorGaloisEquiv_coact T (β.symm u)
    rwa [β.apply_symm_apply] at h
  induction z using TensorProduct.inductionOn with
  | tmul a q =>
    let Φ1 :=
      AlgEquiv.restrictScalars k
        (Algebra.TensorProduct.assoc k K T.carrier T.carrier (T.carrier ⊗[k] H) Q).symm
    let Φ2 := Algebra.TensorProduct.congr
      ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm.restrictScalars k)
      (AlgEquiv.refl : Q ≃ₐ[k] Q)
    let Φ := Φ1.trans Φ2
    apply Φ.injective
    rw [map_zero, LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub, sub_eq_zero]
    let M_H : (H ⊗[k] H) ⊗[k] Q →ₗ[k] ((T.carrier ⊗[K] T.carrier) ⊗[k] H) ⊗[k] Q :=
      ((Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k)
        (AlgHom.id k H)).toLinearMap.rTensor Q).comp
        ((((Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm.toAlgHom.restrictScalars
          k).toLinearMap.rTensor Q).comp
          ((TensorProduct.assoc k T.carrier (H ⊗[k] H) Q).symm.toLinearMap.comp
            (TensorProduct.mk k T.carrier ((H ⊗[k] H) ⊗[k] Q) a)))
    let M_Q : (Q ⊗[k] Q) ⊗[k] Q →ₗ[k] ((T.carrier ⊗[K] T.carrier) ⊗[k] H) ⊗[k] Q :=
      M_H.comp ((TensorProduct.map f.toLinearMap f.toLinearMap).rTensor Q)
    have hM_Q_tmul (q₁ q₂ q₃ : Q) :
        M_Q ((q₁ ⊗ₜ[k] q₂) ⊗ₜ[k] q₃) =
          (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k H)
            ((Algebra.TensorProduct.assoc k k T.carrier T.carrier H H).symm
              (a ⊗ₜ[k] (f q₁ ⊗ₜ[k] f q₂)))) ⊗ₜ[k] q₃ := rfl
    have hleft_step (w : T.carrier ⊗[K] T.carrier) (q₃ : Q) :
        Φ ((cotensorLeftMapK T).toLinearMap.lTensor T.carrier
            ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q) (w ⊗ₜ[k] q₃))) =
          ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier H).symm
            ((coactAlgHomK T).toLinearMap.lTensor T.carrier w)) ⊗ₜ[k] q₃ := by
      induction w using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢; rw [hu, hv]
    have hright_step (w : T.carrier ⊗[K] T.carrier) (q₃ : Q) :
        Φ ((cotensorRightMapK f T).toLinearMap.lTensor T.carrier
            ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q) (w ⊗ₜ[k] q₃))) =
          (Algebra.TensorProduct.assoc k k (T.carrier ⊗[K] T.carrier)
            (T.carrier ⊗[K] T.carrier) H Q).symm
            ((Algebra.TensorProduct.map (AlgHom.id k (T.carrier ⊗[K] T.carrier))
              ((Bialgebra.TensorProduct.map f (BialgHom.id k Q)).toAlgHom.comp
                (Bialgebra.comulAlgHom k Q))) (w ⊗ₜ[k] q₃)) := by
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [Algebra.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply, cotensorRightMapK_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
        generalize Coalgebra.comul (R := k) q₃ = cq₃
        induction cq₃ using TensorProduct.inductionOn with
        | tmul z₁ z₂ =>
          simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
            Algebra.TensorProduct.assoc_symm_tmul]
          rfl
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢; rw [hu, hv]
    have hleft_eq :
        Φ ((cotensorLeftMapK T).toLinearMap.lTensor T.carrier (cotensorPsi0 f T (a ⊗ₜ[k] q))) =
          M_Q ((Coalgebra.comul (R := k)).rTensor Q (Coalgebra.comul (R := k) q)) := by
      rw [cotensorPsi0_tmul]
      generalize Coalgebra.comul (R := k) q = cq
      induction cq using TensorProduct.inductionOn with
      | tmul q₁ q₃ =>
        simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
          Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
          LinearMap.rTensor_tmul]
        rw [hleft_step, hβ_symm]
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply,
          ← CoalgHomClass.map_comp_comul_apply f q₁]
        generalize Coalgebra.comul (R := k) q₁ = cq₁
        induction cq₁ using TensorProduct.inductionOn with
        | tmul x₁ x₂ => simp only [TensorProduct.map_tmul, hM_Q_tmul]; rfl
        | add u v hu hv =>
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv =>
        simp only [map_add, TensorProduct.tmul_add] at hu hv ⊢
        rw [hu, hv]
    have hright_eq :
        Φ ((cotensorRightMapK f T).toLinearMap.lTensor T.carrier (cotensorPsi0 f T (a ⊗ₜ[k] q))) =
          M_Q ((TensorProduct.assoc k Q Q Q).symm
            ((Coalgebra.comul (R := k)).lTensor Q (Coalgebra.comul (R := k) q))) := by
      rw [cotensorPsi0_tmul]
      generalize Coalgebra.comul (R := k) q = cq
      induction cq using TensorProduct.inductionOn with
      | tmul q₁ q₃ =>
        simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
          Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
          LinearMap.lTensor_tmul]
        rw [hright_step]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          BialgHom.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
        generalize Coalgebra.comul (R := k) q₃ = cq₃
        induction cq₃ using TensorProduct.inductionOn with
        | tmul z₁ z₂ =>
          simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
            Algebra.TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, hM_Q_tmul,
            Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
            AlgHom.id_apply]
          generalize β.symm (a ⊗ₜ[k] f q₁) = w
          induction w using TensorProduct.inductionOn with
          | tmul x y => rfl
          | add u v hu hv => simp only [TensorProduct.add_tmul] at hu hv ⊢
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | add u v hu hv =>
        simp only [map_add, TensorProduct.tmul_add] at hu hv ⊢
        rw [hu, hv]
    rw [hleft_eq, hright_eq]
    have hco_q := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := Q)) q
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hco_q
    rw [(TensorProduct.assoc k Q Q Q).eq_symm_apply.mpr hco_q]
  | add u v hu hv =>
    simp only [map_add] at hu hv ⊢
    rw [hu, hv, add_zero]

private lemma cotensorBaseChangeMul_psi0 (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K)
    (z : T.carrier ⊗[k] Q) :
    cotensorBaseChangeMul T (cotensorPsi0 f T z) = z := by
  let β := cotensorGaloisEquiv T
  have hmul_β (u : T.carrier ⊗[k] H) :
      cotensorBaseChangeMul T
          ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
            ((β.symm u) ⊗ₜ[k] (1 : Q))) =
        ((Algebra.TensorProduct.rid k T.carrier T.carrier).toLinearMap
          ((LinearMap.lTensor T.carrier (Coalgebra.counit (R := k))) u)) ⊗ₜ[k] (1 : Q) := by
    obtain ⟨w, rfl⟩ := β.surjective u
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      rw [β.symm_apply_apply]
      have hβxy : β (x ⊗ₜ[K] y) =
          (x ⊗ₜ[k] (1 : H)) * TauCeti.Comodule.coact (R := k) (C := H) y := by
        change TauCeti.ComoduleAlgebra.galoisMap K _ (x ⊗ₜ[K] y) = _
        simp [TauCeti.ComoduleAlgebra.galoisMap_tmul]
      rw [hβxy]
      let m : T.carrier ⊗[k] H →ₐ[k] T.carrier :=
        ((Algebra.TensorProduct.rid k T.carrier T.carrier).toAlgHom.restrictScalars k).comp
          (Algebra.TensorProduct.map (AlgHom.id k T.carrier) (Bialgebra.counitAlgHom k H))
      have hm_eq : ∀ v : T.carrier ⊗[k] H,
          (Algebra.TensorProduct.rid k T.carrier T.carrier).toLinearMap
            (LinearMap.lTensor T.carrier (Coalgebra.counit (R := k)) v) = m v := fun _ ↦ rfl
      rw [hm_eq, map_mul]
      have hm1 : m (x ⊗ₜ[k] (1 : H)) = x := by simp [m]
      have hmy : m (TauCeti.Comodule.coact (R := k) (C := H) y) = y := by
        rw [← hm_eq]
        simp
      rw [hm1, hmy]
      simp [cotensorBaseChangeMul, Algebra.TensorProduct.algebraMap_apply]
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul] at hu hv ⊢; rw [hu, hv]
  have hmul_step (u : T.carrier ⊗[k] H) (q₂ : Q) :
      cotensorBaseChangeMul T
        ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q) (β.symm u ⊗ₜ[k] q₂)) =
        ((Algebra.TensorProduct.rid k T.carrier T.carrier).toLinearMap
          (LinearMap.lTensor T.carrier (Coalgebra.counit (R := k)) u)) ⊗ₜ[k] q₂ := by
    have hq₂ : ∀ w : T.carrier ⊗[K] T.carrier,
        cotensorBaseChangeMul T
          ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q) (w ⊗ₜ[k] q₂)) =
          (cotensorBaseChangeMul T
            ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
              (w ⊗ₜ[k] (1 : Q)))) * ((1 : T.carrier) ⊗ₜ[k] q₂) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul x y => simp [cotensorBaseChangeMul, Algebra.TensorProduct.algebraMap_apply]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.add_tmul, map_add, add_mul] at hu₁ hu₂ ⊢; rw [hu₁, hu₂]
    rw [hq₂, hmul_β u, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  induction z using TensorProduct.inductionOn with
  | tmul a q =>
    rw [cotensorPsi0_tmul]
    let L_cou : Q ⊗[k] Q →ₗ[k] T.carrier ⊗[k] Q :=
      (TensorProduct.mk k T.carrier Q a).comp
        ((TensorProduct.lid k Q).toLinearMap.comp ((Coalgebra.counit (R := k) (A := Q)).rTensor Q))
    have hNQ_eq : ∀ w : Q ⊗[k] Q,
        cotensorBaseChangeMul T
          ((Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
            (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k Q)
              ((Algebra.TensorProduct.assoc k k T.carrier T.carrier H Q).symm
                (a ⊗ₜ[k] (Bialgebra.TensorProduct.map f (BialgHom.id k Q)) w)))) = L_cou w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul q₁ q₂ =>
        simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
          Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
        rw [hmul_step]
        simp only [LinearMap.lTensor_tmul, CoalgHomClass.counit_comp_apply, L_cou,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, TensorProduct.mk_apply]
        exact TensorProduct.smul_tmul (Coalgebra.counit (R := k) q₁) a q₂
      | add u v hu hv =>
        simp only [map_add, TensorProduct.tmul_add] at hu hv ⊢
        rw [hu, hv]
    rw [hNQ_eq (Coalgebra.comul (R := k) q)]
    simp [L_cou]
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def cotensorPushforwardBaseEquiv (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) :
    T.carrier ⊗[K] cotensorCarrier f T ≃ₐ[T.carrier] T.carrier ⊗[k] Q := by
  classical
  let E := cotensorCarrier f T
  let μ_incl : T.carrier ⊗[K] E →ₐ[T.carrier] T.carrier ⊗[K] (T.carrier ⊗[k] Q) :=
    { toRingHom := (Algebra.TensorProduct.map (AlgHom.id K T.carrier) E.val).toRingHom
      commutes' := fun a ↦ by
        change a ⊗ₜ[K] (1 : E).1 = algebraMap T.carrier (T.carrier ⊗[K] (T.carrier ⊗[k] Q)) a
        simp [Algebra.TensorProduct.algebraMap_apply] }
  have hμ_incl_inj : Function.Injective μ_incl :=
    Module.Flat.lTensor_preserves_injective_linearMap E.val.toLinearMap Subtype.coe_injective
  let μ : T.carrier ⊗[K] E →ₐ[T.carrier] T.carrier ⊗[k] Q := (cotensorBaseChangeMul T).comp μ_incl
  have hμ_tmul (a : T.carrier) (x : E) : μ (a ⊗ₜ[K] x) = (a ⊗ₜ[k] (1 : Q)) * x.1 := by
    change cotensorBaseChangeMul T (a ⊗ₜ[K] x.1) = _
    simp [cotensorBaseChangeMul, Algebra.TensorProduct.algebraMap_apply]
  let L_K : T.carrier ⊗[k] Q →ₗ[K] (T.carrier ⊗[k] H) ⊗[k] Q :=
    (cotensorLeftMapK T).toLinearMap - (cotensorRightMapK f T).toLinearMap
  have hker_E : ∀ m : T.carrier ⊗[k] Q, (∃ e : E, E.val.toLinearMap e = m) ↔ L_K m = 0 :=
    fun m ↦ ⟨fun ⟨e, he⟩ ↦ he ▸ sub_eq_zero.mpr e.2, fun hm ↦ ⟨⟨m, sub_eq_zero.mp hm⟩, rfl⟩⟩
  have hmem_ψ0 (z : T.carrier ⊗[k] Q) : ∃ w : T.carrier ⊗[K] E, μ_incl w = cotensorPsi0 f T z :=
    exists_lTensor_eq_of_lTensor_ker E.val.toLinearMap Subtype.coe_injective L_K hker_E
      (cotensorPsi0 f T z) (cotensorDiff_lTensor_psi0 f T z)
  let ψFun : T.carrier ⊗[k] Q → T.carrier ⊗[K] E := fun z ↦ (hmem_ψ0 z).choose
  have hψ_spec (z : T.carrier ⊗[k] Q) : μ_incl (ψFun z) = cotensorPsi0 f T z :=
    (hmem_ψ0 z).choose_spec
  let ψ : T.carrier ⊗[k] Q →ₐ[T.carrier] T.carrier ⊗[K] E :=
    { toFun := ψFun
      map_one' := hμ_incl_inj (by rw [hψ_spec, map_one, map_one])
      map_mul' := fun x y ↦ hμ_incl_inj (by rw [map_mul, hψ_spec, hψ_spec, hψ_spec, map_mul])
      map_zero' := hμ_incl_inj (by rw [hψ_spec, map_zero, map_zero])
      map_add' := fun x y ↦ hμ_incl_inj (by rw [map_add, hψ_spec, hψ_spec, hψ_spec, map_add])
      commutes' := fun a ↦ hμ_incl_inj (by rw [hψ_spec, AlgHom.commutes, AlgHom.commutes]) }
  have hμψ (z : T.carrier ⊗[k] Q) : μ (ψ z) = z := by
    change cotensorBaseChangeMul T (μ_incl (ψFun z)) = z
    rw [hψ_spec]
    exact cotensorBaseChangeMul_psi0 f T z
  have hψμ (w : T.carrier ⊗[K] E) : ψ (μ w) = w := by
    apply hμ_incl_inj
    change μ_incl (ψFun (μ w)) = μ_incl w
    rw [hψ_spec]
    let β := cotensorGaloisEquiv T
    have hψ0_E (x : E) : cotensorPsi0 f T x.1 = (1 : T.carrier) ⊗ₜ[K] x.1 := by
      have hsub : ∀ y : T.carrier ⊗[k] Q,
          cotensorPsi0 f T y =
            (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
              (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k Q)
                (cotensorRightMapK f T y)) := by
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul a q => rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      have hleft : ∀ y : T.carrier ⊗[k] Q,
          (Algebra.TensorProduct.assoc k K T.carrier T.carrier T.carrier Q)
            (Algebra.TensorProduct.map (β.symm.toAlgHom.restrictScalars k) (AlgHom.id k Q)
              (cotensorLeftMapK T y)) = (1 : T.carrier) ⊗ₜ[K] y := by
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul b q =>
          rw [cotensorLeftMapK_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars',
            AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
          have hβb : β.symm (TauCeti.Comodule.coact (R := k) (C := H) b) =
              (1 : T.carrier) ⊗ₜ[K] b := by
            apply β.injective
            rw [β.apply_symm_apply]
            change _ = TauCeti.ComoduleAlgebra.galoisMap K _ ((1 : T.carrier) ⊗ₜ[K] b)
            simp [TauCeti.ComoduleAlgebra.galoisMap_tmul, ← Algebra.TensorProduct.one_def]
          rw [hβb, Algebra.TensorProduct.assoc_tmul]
        | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.tmul_add]
      rw [hsub x.1, ← x.2, hleft x.1]
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      rw [hμ_tmul]
      have hmul_alg : (a ⊗ₜ[k] (1 : Q)) * x.1 =
          algebraMap T.carrier (T.carrier ⊗[k] Q) a * x.1 := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [hmul_alg, map_mul, (cotensorPsi0 f T).commutes, hψ0_E x]
      change (algebraMap T.carrier (T.carrier ⊗[K] (T.carrier ⊗[k] Q)) a) *
          ((1 : T.carrier) ⊗ₜ[K] x.1) = a ⊗ₜ[K] x.1
      simp [Algebra.TensorProduct.algebraMap_apply]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact AlgEquiv.ofAlgHom μ ψ (AlgHom.ext hμψ) (AlgHom.ext hψμ)

private lemma cotensorPushforwardBaseEquiv_tmul (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) (a : T.carrier) (x : cotensorCarrier f T) :
    cotensorPushforwardBaseEquiv f T (a ⊗ₜ[K] x) = (a ⊗ₜ[k] (1 : Q)) * x.1 := by
  dsimp only [cotensorPushforwardBaseEquiv]
  change cotensorBaseChangeMul T (a ⊗ₜ[K] x.1) = _
  simp [cotensorBaseChangeMul, Algebra.TensorProduct.algebraMap_apply]

private lemma cotensorPushforwardBaseEquiv_coact (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) (w : T.carrier ⊗[K] cotensorCarrier f T) :
    let _ := cotensorComoduleAlgebra f T
    let hK_E := cotensor_algebraMap_mem_coinvariants f T
    let hQ : ∀ r : k, algebraMap k Q r ∈ TauCeti.ComoduleAlgebra.coinvariants k Q Q :=
      fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k Q Q).algebraMap_mem r
    let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[k] Q) :=
      TauCeti.ComoduleAlgebra.baseChange T.carrier hQ
    let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[K] cotensorCarrier f T) :=
      TauCeti.ComoduleAlgebra.baseChange T.carrier hK_E
    Algebra.TensorProduct.map
        ((cotensorPushforwardBaseEquiv f T).toAlgHom.restrictScalars k) (AlgHom.id k Q)
        (TauCeti.Comodule.coact (R := k) (C := Q) w) =
      TauCeti.Comodule.coact (R := k) (C := Q) (cotensorPushforwardBaseEquiv f T w) := by
  let _ := cotensorComoduleAlgebra f T
  let hK_E := cotensor_algebraMap_mem_coinvariants f T
  let hQ : ∀ r : k, algebraMap k Q r ∈ TauCeti.ComoduleAlgebra.coinvariants k Q Q :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k Q Q).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[k] Q) :=
    TauCeti.ComoduleAlgebra.baseChange T.carrier hQ
  let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[K] cotensorCarrier f T) :=
    TauCeti.ComoduleAlgebra.baseChange T.carrier hK_E
  let eμ := cotensorPushforwardBaseEquiv f T
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    change Algebra.TensorProduct.map (eμ.toAlgHom.restrictScalars k) (AlgHom.id k Q)
        (TauCeti.ComoduleAlgebra.baseChangeCoact T.carrier hK_E (a ⊗ₜ[K] x)) =
      TauCeti.ComoduleAlgebra.baseChangeCoact T.carrier hQ (eμ (a ⊗ₜ[K] x))
    rw [cotensorPushforwardBaseEquiv_tmul]
    have hmul_alg : (a ⊗ₜ[k] (1 : Q)) * x.1 =
        algebraMap T.carrier (T.carrier ⊗[k] Q) a * x.1 := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    have hco_a : TauCeti.ComoduleAlgebra.baseChangeCoact T.carrier hQ
        (algebraMap T.carrier (T.carrier ⊗[k] Q) a) =
        algebraMap T.carrier (T.carrier ⊗[k] Q) a ⊗ₜ[k] (1 : Q) :=
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp
        (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hQ a)
    rw [hmul_alg, map_mul, hco_a, TauCeti.ComoduleAlgebra.baseChangeCoact_tmul]
    have hstep : ∀ z : cotensorCarrier f T ⊗[k] Q,
        Algebra.TensorProduct.map (eμ.toAlgHom.restrictScalars k) (AlgHom.id k Q)
            ((Algebra.TensorProduct.assoc k K T.carrier T.carrier
              (cotensorCarrier f T) Q).symm (a ⊗ₜ[K] z)) =
          (algebraMap T.carrier (T.carrier ⊗[k] Q) a ⊗ₜ[k] (1 : Q)) *
            Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k Q) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul e q =>
        simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
        change eμ (a ⊗ₜ[K] e) ⊗ₜ[k] q = _
        rw [cotensorPushforwardBaseEquiv_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.algebraMap_apply]
        rfl
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, mul_add] at hu hv ⊢; rw [hu, hv]
    rw [hstep, cotensorComoduleAlgebra_incl_coact]
    induction x.1 using TensorProduct.inductionOn with
    | tmul b q =>
      rw [cotensorAmbientCoact_tmul]
      change _ = (algebraMap T.carrier (T.carrier ⊗[k] Q) a ⊗ₜ[k] (1 : Q)) *
        TauCeti.ComoduleAlgebra.baseChangeCoact T.carrier hQ (b ⊗ₜ[k] q)
      rw [TauCeti.ComoduleAlgebra.baseChangeCoact_tmul]
      rfl
    | add u v hu hv => simp only [map_add, mul_add] at hu hv ⊢; rw [hu, hv]
  | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]

private lemma cotensorPushforwardCarrierBijective (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) :
    let _ := cotensorComoduleAlgebra f T
    Function.Bijective
      (TauCeti.ComoduleAlgebra.galoisMap K (R := k) (H := Q) (A := cotensorCarrier f T)
        (cotensor_algebraMap_mem_coinvariants f T)) := by
  let _ := cotensorComoduleAlgebra f T
  let E := cotensorCarrier f T
  let hK_E := cotensor_algebraMap_mem_coinvariants f T
  rw [← TauCeti.ComoduleAlgebra.galoisMap_baseChange_bijective_iff T.carrier hK_E]
  let hQ : ∀ r : k, algebraMap k Q r ∈ TauCeti.ComoduleAlgebra.coinvariants k Q Q :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants k Q Q).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[k] Q) :=
    TauCeti.ComoduleAlgebra.baseChange T.carrier hQ
  let _ : TauCeti.ComoduleAlgebra k Q (T.carrier ⊗[K] E) :=
    TauCeti.ComoduleAlgebra.baseChange T.carrier hK_E
  let eμ := cotensorPushforwardBaseEquiv f T
  let eμ2 : (T.carrier ⊗[K] E) ⊗[T.carrier] (T.carrier ⊗[K] E) ≃ₐ[T.carrier]
      (T.carrier ⊗[k] Q) ⊗[T.carrier] (T.carrier ⊗[k] Q) :=
    Algebra.TensorProduct.congr eμ eμ
  let eμQ : (T.carrier ⊗[K] E) ⊗[k] Q ≃ₐ[k] (T.carrier ⊗[k] Q) ⊗[k] Q :=
    Algebra.TensorProduct.congr (eμ.restrictScalars k) (AlgEquiv.refl : Q ≃ₐ[k] Q)
  have hgal_comm : ∀ u : (T.carrier ⊗[K] E) ⊗[T.carrier] (T.carrier ⊗[K] E),
      eμQ (TauCeti.ComoduleAlgebra.galoisMap T.carrier
        (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hK_E) u) =
        TauCeti.ComoduleAlgebra.galoisMap T.carrier
          (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hQ) (eμ2 u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      change eμQ (TauCeti.ComoduleAlgebra.galoisMap T.carrier _ (w₁ ⊗ₜ[T.carrier] w₂)) =
        TauCeti.ComoduleAlgebra.galoisMap T.carrier _ (eμ w₁ ⊗ₜ[T.carrier] eμ w₂)
      rw [TauCeti.ComoduleAlgebra.galoisMap_tmul, TauCeti.ComoduleAlgebra.galoisMap_tmul, map_mul]
      have h1 : eμQ (w₁ ⊗ₜ[k] (1 : Q)) = eμ w₁ ⊗ₜ[k] (1 : Q) := rfl
      rw [h1]
      change eμ w₁ ⊗ₜ[k] (1 : Q) * Algebra.TensorProduct.map (eμ.toAlgHom.restrictScalars k)
          (AlgHom.id k Q) (TauCeti.Comodule.coact (R := k) (C := Q) w₂) =
        eμ w₁ ⊗ₜ[k] (1 : Q) * TauCeti.Comodule.coact (R := k) (C := Q) (eμ w₂)
      rw [cotensorPushforwardBaseEquiv_coact f T w₂]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add] at hu₁ hu₂ ⊢; rw [hu₁, hu₂]
  have hbijQ := TauCeti.ComoduleAlgebra.galoisMap_baseChange_self_bijective (R := k) (H := Q)
    T.carrier
  have hcomp : Function.Bijective (eμQ ∘ TauCeti.ComoduleAlgebra.galoisMap T.carrier
      (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hK_E)) := by
    have heq : (eμQ ∘ TauCeti.ComoduleAlgebra.galoisMap T.carrier
        (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hK_E)) =
        (TauCeti.ComoduleAlgebra.galoisMap T.carrier
          (TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hQ)) ∘ eμ2 :=
      funext hgal_comm
    rw [heq]
    exact hbijQ.comp eμ2.bijective
  exact (EquivLike.comp_bijective _ eμQ).mp hcomp

/-- Pushforward of a `HopfGaloisTorsor k H K` along a bialgebra homomorphism `f : Q →ₐc[k] H`
(corresponding to a group-scheme homomorphism `Spec H → Spec Q`), constructed via the cotensor
product `(T ⊗[k] Q)^H`. -/
noncomputable def hopfTorsorPushforward (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    HopfGaloisTorsor k Q K :=
  let _ := cotensorComoduleAlgebra f T
  have _ : Nontrivial (cotensorCarrier f T) := cotensor_nontrivial f T
  { carrier := cotensorCarrier f T
    isHopfGaloisOver :=
      { faithfullyFlat := faithfullyFlat_of_field_nontrivial (cotensorCarrier f T)
        algebraMap_mem_coinvariants := cotensor_algebraMap_mem_coinvariants f T
        bijective_galoisMap := cotensorPushforwardCarrierBijective f T } }

/-- Pushforward preserves equivariant isomorphism of torsors. -/
noncomputable def hopfTorsorPushforwardCongr (f : Q →ₐc[k] H) {T₁ T₂ : HopfGaloisTorsor k H K}
    (e : HopfGaloisTorsorEquiv T₁ T₂) :
    HopfGaloisTorsorEquiv (hopfTorsorPushforward f T₁) (hopfTorsorPushforward f T₂) := by
  let _ := cotensorComoduleAlgebra f T₁
  let _ := cotensorComoduleAlgebra f T₂
  let eAmb : T₁.carrier ⊗[k] Q ≃ₐ[K] T₂.carrier ⊗[k] Q :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr (e.toAlgEquiv.restrictScalars k)
        (AlgEquiv.refl : Q ≃ₐ[k] Q)).toRingEquiv)
      (fun c ↦ by
        change (e.toAlgEquiv (algebraMap K T₁.carrier c)) ⊗ₜ[k] (1 : Q) =
          (algebraMap K T₂.carrier c) ⊗ₜ[k] (1 : Q)
        rw [e.toAlgEquiv.commutes])
  let eMap : (T₁.carrier ⊗[k] H) ⊗[k] Q ≃ₐ[k] (T₂.carrier ⊗[k] H) ⊗[k] Q :=
    Algebra.TensorProduct.congr
      (Algebra.TensorProduct.congr (e.toAlgEquiv.restrictScalars k) (AlgEquiv.refl : H ≃ₐ[k] H))
      (AlgEquiv.refl : Q ≃ₐ[k] Q)
  have heL (z : T₁.carrier ⊗[k] Q) :
      cotensorLeftMapK T₂ (eAmb z) = eMap (cotensorLeftMapK T₁ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a q =>
      have hea : eAmb (a ⊗ₜ[k] q) = e.toAlgEquiv a ⊗ₜ[k] q := rfl
      rw [hea, cotensorLeftMapK_tmul, cotensorLeftMapK_tmul, e.map_coact]
      induction TauCeti.Comodule.coact (R := k) (C := H) a using TensorProduct.inductionOn with
      | tmul x h => rfl
      | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
    | add u v hu hv => simp [map_add, hu, hv]
  have heR (z : T₁.carrier ⊗[k] Q) :
      cotensorRightMapK f T₂ (eAmb z) = eMap (cotensorRightMapK f T₁ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a q =>
      have hea : eAmb (a ⊗ₜ[k] q) = e.toAlgEquiv a ⊗ₜ[k] q := rfl
      rw [hea, cotensorRightMapK_tmul, cotensorRightMapK_tmul]
      generalize (Bialgebra.TensorProduct.map f (BialgHom.id k Q)) (Coalgebra.comul (R := k) q) = w
      induction w using TensorProduct.inductionOn with
      | tmul h q' => rfl
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp [map_add, hu, hv]
  have he_mem (x : cotensorCarrier f T₁) : eAmb x.1 ∈ cotensorCarrier f T₂ := by
    change cotensorLeftMapK T₂ (eAmb x.1) = cotensorRightMapK f T₂ (eAmb x.1)
    rw [heL, heR, x.2]
  have he_symm_mem (y : cotensorCarrier f T₂) : eAmb.symm y.1 ∈ cotensorCarrier f T₁ := by
    change cotensorLeftMapK T₁ (eAmb.symm y.1) = cotensorRightMapK f T₁ (eAmb.symm y.1)
    apply eMap.injective
    rw [← heL, ← heR, eAmb.apply_symm_apply]
    exact y.2
  let eCot : cotensorCarrier f T₁ ≃ₐ[K] cotensorCarrier f T₂ :=
    { toFun := fun x ↦ ⟨eAmb x.1, he_mem x⟩
      invFun := fun y ↦ ⟨eAmb.symm y.1, he_symm_mem y⟩
      left_inv := fun x ↦ Subtype.ext (eAmb.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eAmb.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eAmb x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eAmb x.1 y.1)
      commutes' := fun c ↦ Subtype.ext (eAmb.commutes c) }
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (cotensorValAlgHomk f T₂) (AlgHom.id k Q)) := by
    change Function.Injective (LinearMap.rTensor Q (cotensorValAlgHomk f T₂).toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  have hmap_coact (x : cotensorCarrier f T₁) :
      TauCeti.Comodule.coact (R := k) (C := Q) (eCot x) =
        Algebra.TensorProduct.map (eCot.toAlgHom.restrictScalars k) (AlgHom.id k Q)
          (TauCeti.Comodule.coact (R := k) (C := Q) x) := by
    apply hinj
    rw [cotensorComoduleAlgebra_incl_coact]
    have hcomp : (Algebra.TensorProduct.map (cotensorValAlgHomk f T₂) (AlgHom.id k Q)).comp
        (Algebra.TensorProduct.map (eCot.toAlgHom.restrictScalars k) (AlgHom.id k Q)) =
        (Algebra.TensorProduct.map (eAmb.toAlgHom.restrictScalars k) (AlgHom.id k Q)).comp
          (Algebra.TensorProduct.map (cotensorValAlgHomk f T₁) (AlgHom.id k Q)) := by
      ext z <;> simp [eCot, cotensorValAlgHomk]
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, cotensorComoduleAlgebra_incl_coact]
    change cotensorAmbientCoact T₂ (eAmb x.1) =
      Algebra.TensorProduct.map (eAmb.toAlgHom.restrictScalars k) (AlgHom.id k Q)
        (cotensorAmbientCoact T₁ x.1)
    induction x.1 using TensorProduct.inductionOn with
    | tmul a q =>
      have hea : eAmb (a ⊗ₜ[k] q) = e.toAlgEquiv a ⊗ₜ[k] q := rfl
      rw [hea, cotensorAmbientCoact_tmul, cotensorAmbientCoact_tmul]
      generalize Coalgebra.comul (R := k) q = cq
      induction cq using TensorProduct.inductionOn with
      | tmul q₁ q₂ => rfl
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]
  exact { toAlgEquiv := eCot, map_coact' := hmap_coact }

/-- Pushforward of the trivial torsor is trivial. -/
theorem hopfTorsorPushforward_trivial (f : Q →ₐc[k] H) :
    HopfTorsorClass.mk (hopfTorsorPushforward f (HopfGaloisTorsor.trivial k H K)) = 1 := by
  rw [HopfTorsorClass.mk_eq_one_iff_nonempty_algHom]
  obtain ⟨εH⟩ := (HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom
    (HopfGaloisTorsor.trivial k H K)).mp ⟨.refl _⟩
  let εQ : (HopfGaloisTorsor.trivial k H K).carrier ⊗[k] Q →ₐ[K] K :=
    { toRingHom := (Algebra.TensorProduct.lift (εH.restrictScalars k)
        ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k Q))
        (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun c ↦ by
        change εH (algebraMap K _ c) *
          algebraMap k K ((Bialgebra.counitAlgHom k Q) (1 : Q)) = c
        rw [εH.commutes, map_one, map_one, mul_one, Algebra.algebraMap_self, RingHom.id_apply] }
  exact ⟨εQ.comp (cotensorCarrier f (HopfGaloisTorsor.trivial k H K)).val⟩

private noncomputable def cotensorBaseChangeAlgEquiv (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) [Algebra K L] [IsScalarTower k K L] :
    L ⊗[K] cotensorCarrier f T ≃ₐ[L]
      cotensorCarrier f (HopfGaloisTorsor.baseChangeOfAlgebra L T) := by
  let T' := HopfGaloisTorsor.baseChangeOfAlgebra L T
  let E := cotensorCarrier f T
  let E' := cotensorCarrier f T'
  let eAmb : L ⊗[K] (T.carrier ⊗[k] Q) ≃ₐ[L] T'.carrier ⊗[k] Q :=
    (Algebra.TensorProduct.assoc k K L L T.carrier Q).symm
  let eInner : (L ⊗[K] (T.carrier ⊗[k] H)) ⊗[k] Q ≃ₐ[k] (T'.carrier ⊗[k] H) ⊗[k] Q :=
    Algebra.TensorProduct.congr
      ((Algebra.TensorProduct.assoc k K L L T.carrier H).symm.restrictScalars k)
      (AlgEquiv.refl : Q ≃ₐ[k] Q)
  let eAmbHFun : L ⊗[K] ((T.carrier ⊗[k] H) ⊗[k] Q) →+ (T'.carrier ⊗[k] H) ⊗[k] Q :=
    eInner.toAddEquiv.toAddMonoidHom.comp
      (Algebra.TensorProduct.assoc k K L L (T.carrier ⊗[k] H) Q).symm.toAddEquiv.toAddMonoidHom
  have heAmbH_inj' : Function.Injective eAmbHFun :=
    eInner.injective.comp (Algebra.TensorProduct.assoc k K L L (T.carrier ⊗[k] H) Q).symm.injective
  let L_K : T.carrier ⊗[k] Q →ₗ[K] (T.carrier ⊗[k] H) ⊗[k] Q :=
    (cotensorLeftMapK T).toLinearMap - (cotensorRightMapK f T).toLinearMap
  let L_L : T'.carrier ⊗[k] Q →ₗ[L] (T'.carrier ⊗[k] H) ⊗[k] Q :=
    (cotensorLeftMapK T').toLinearMap - (cotensorRightMapK f T').toLinearMap
  have hL_comm (z : L ⊗[K] (T.carrier ⊗[k] Q)) :
      L_L (eAmb z) = eAmbHFun (L_K.lTensor L z) := by
    induction z using TensorProduct.inductionOn with
    | tmul l w =>
      induction w using TensorProduct.inductionOn with
      | tmul b q =>
        let xT' : T'.carrier := (l ⊗ₜ[K] b : L ⊗[K] T.carrier)
        change cotensorLeftMapK T' (xT' ⊗ₜ[k] q) -
            cotensorRightMapK f T' (xT' ⊗ₜ[k] q) =
          eAmbHFun (l ⊗ₜ[K] (cotensorLeftMapK T (b ⊗ₜ[k] q) - cotensorRightMapK f T (b ⊗ₜ[k] q)))
        rw [TensorProduct.tmul_sub, map_sub]
        congr 1
        · rw [cotensorLeftMapK_tmul, cotensorLeftMapK_tmul]
          change (TauCeti.ComoduleAlgebra.baseChangeCoact L
              T.isHopfGaloisOver.algebraMap_mem_coinvariants (l ⊗ₜ[K] b)) ⊗ₜ[k] q =
            eInner ((Algebra.TensorProduct.assoc k K L L (T.carrier ⊗[k] H) Q).symm
              (l ⊗ₜ[K] (TauCeti.Comodule.coact (R := k) (C := H) b ⊗ₜ[k] q)))
          rw [Algebra.TensorProduct.assoc_symm_tmul]
          exact congrArg (fun y : T'.carrier ⊗[k] H ↦ y ⊗ₜ[k] q)
            (TauCeti.ComoduleAlgebra.baseChangeCoact_tmul
              T.isHopfGaloisOver.algebraMap_mem_coinvariants l b)
        · rw [cotensorRightMapK_tmul, cotensorRightMapK_tmul]
          generalize (Bialgebra.TensorProduct.map f (BialgHom.id k Q))
            (Coalgebra.comul (R := k) q) = cq
          induction cq using TensorProduct.inductionOn with
          | tmul h q' => rfl
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
            rw [hu, hv]
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp [map_add, hu, hv]
  let μ_incl : L ⊗[K] E →ₐ[L] L ⊗[K] (T.carrier ⊗[k] Q) :=
    { toRingHom := (Algebra.TensorProduct.map (AlgHom.id K L) E.val).toRingHom
      commutes' := fun l ↦ by
        change l ⊗ₜ[K] (1 : E).1 = algebraMap L (L ⊗[K] (T.carrier ⊗[k] Q)) l
        simp [Algebra.TensorProduct.algebraMap_apply] }
  let μ : L ⊗[K] E →ₐ[L] T'.carrier ⊗[k] Q := eAmb.toAlgHom.comp μ_incl
  have hμ_mem (w : L ⊗[K] E) : μ w ∈ E' := by
    induction w using TensorProduct.inductionOn with
    | tmul l x =>
      change cotensorLeftMapK T' (eAmb (l ⊗ₜ[K] x.1)) =
        cotensorRightMapK f T' (eAmb (l ⊗ₜ[K] x.1))
      rw [← sub_eq_zero]
      change L_L (eAmb (l ⊗ₜ[K] x.1)) = 0
      rw [hL_comm, LinearMap.lTensor_tmul]
      rw [show L_K x.1 = 0 from sub_eq_zero.mpr x.2, TensorProduct.tmul_zero, map_zero]
    | add u v hu hv => rw [map_add]; exact E'.add_mem hu hv
  have hμ_inj : Function.Injective μ :=
    eAmb.injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap E.val.toLinearMap Subtype.coe_injective)
  have hker_E : ∀ m : T.carrier ⊗[k] Q, (∃ e : E, E.val.toLinearMap e = m) ↔ L_K m = 0 :=
    fun m ↦ ⟨fun ⟨e, he⟩ ↦ he ▸ sub_eq_zero.mpr e.2, fun hm ↦ ⟨⟨m, sub_eq_zero.mp hm⟩, rfl⟩⟩
  have hμ_surj (y : E') : ∃ w : L ⊗[K] E, μ w = y.1 := by
    have hy0 : L_L y.1 = 0 := sub_eq_zero.mpr y.2
    have hLK0 : L_K.lTensor L (eAmb.symm y.1) = 0 :=
      heAmbH_inj' (by rw [← hL_comm, eAmb.apply_symm_apply, hy0, map_zero])
    obtain ⟨w, hw⟩ := exists_lTensor_eq_of_lTensor_ker E.val.toLinearMap Subtype.coe_injective
      L_K hker_E (eAmb.symm y.1) hLK0
    refine ⟨w, ?_⟩
    change eAmb (E.val.toLinearMap.lTensor L w) = y.1
    rw [hw, eAmb.apply_symm_apply]
  exact AlgEquiv.ofBijective
    { toFun := fun w ↦ ⟨μ w, hμ_mem w⟩
      map_one' := Subtype.ext (map_one μ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul μ x y)
      map_zero' := Subtype.ext (map_zero μ)
      map_add' := fun x y ↦ Subtype.ext (map_add μ x y)
      commutes' := fun l ↦ Subtype.ext (μ.commutes l) }
    ⟨fun _ _ h ↦ hμ_inj (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨w, hw⟩ := hμ_surj y
      exact ⟨w, Subtype.ext hw⟩⟩

private lemma cotensorBaseChangeAlgEquiv_tmul (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) [Algebra K L] [IsScalarTower k K L]
    (l : L) (x : cotensorCarrier f T) :
    (cotensorBaseChangeAlgEquiv (L := L) f T (l ⊗ₜ[K] x)).1 =
      (Algebra.TensorProduct.assoc k K L L T.carrier Q).symm (l ⊗ₜ[K] x.1) :=
  rfl

private lemma cotensorBaseChangeAlgEquiv_coact (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) [Algebra K L] [IsScalarTower k K L]
    (w : L ⊗[K] cotensorCarrier f T) :
    let T' := HopfGaloisTorsor.baseChangeOfAlgebra L T
    let _ := cotensorComoduleAlgebra f T
    let _ := cotensorComoduleAlgebra f T'
    let _ : TauCeti.ComoduleAlgebra k Q (L ⊗[K] cotensorCarrier f T) :=
      TauCeti.ComoduleAlgebra.baseChange L (cotensor_algebraMap_mem_coinvariants f T)
    Algebra.TensorProduct.map
        ((cotensorBaseChangeAlgEquiv (L := L) f T).toAlgHom.restrictScalars k) (AlgHom.id k Q)
        (TauCeti.Comodule.coact (R := k) (C := Q) w) =
      TauCeti.Comodule.coact (R := k) (C := Q) (cotensorBaseChangeAlgEquiv (L := L) f T w) := by
  let T' := HopfGaloisTorsor.baseChangeOfAlgebra L T
  let _ := cotensorComoduleAlgebra f T
  let _ := cotensorComoduleAlgebra f T'
  let _ : TauCeti.ComoduleAlgebra k Q (L ⊗[K] cotensorCarrier f T) :=
    TauCeti.ComoduleAlgebra.baseChange L (cotensor_algebraMap_mem_coinvariants f T)
  let eAlg := cotensorBaseChangeAlgEquiv (L := L) f T
  let eAmb : L ⊗[K] (T.carrier ⊗[k] Q) ≃ₐ[L] T'.carrier ⊗[k] Q :=
    (Algebra.TensorProduct.assoc k K L L T.carrier Q).symm
  have hinjE' : Function.Injective
      (Algebra.TensorProduct.map (cotensorValAlgHomk f T') (AlgHom.id k Q)) := by
    change Function.Injective (LinearMap.rTensor Q (cotensorValAlgHomk f T').toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective
  apply hinjE'
  rw [cotensorComoduleAlgebra_incl_coact]
  induction w using TensorProduct.inductionOn with
  | tmul l x =>
    change (Algebra.TensorProduct.map (cotensorValAlgHomk f T') (AlgHom.id k Q))
        (Algebra.TensorProduct.map (eAlg.toAlgHom.restrictScalars k) (AlgHom.id k Q)
          (TauCeti.ComoduleAlgebra.baseChangeCoact L
            (cotensor_algebraMap_mem_coinvariants f T) (l ⊗ₜ[K] x))) =
      cotensorAmbientCoact T' (eAlg (l ⊗ₜ[K] x)).1
    rw [TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, cotensorBaseChangeAlgEquiv_tmul]
    let inclT : T.carrier ⊗[k] Q →ₐ[k] T'.carrier ⊗[k] Q :=
      Algebra.TensorProduct.map
        ((Algebra.TensorProduct.includeRight (R := K) (A := L)
          (B := T.carrier)).restrictScalars k)
        (AlgHom.id k Q)
    let oneT' : T'.carrier := (l ⊗ₜ[K] (1 : T.carrier) : L ⊗[K] T.carrier)
    have hstep : ∀ z : cotensorCarrier f T ⊗[k] Q,
        (Algebra.TensorProduct.map (cotensorValAlgHomk f T') (AlgHom.id k Q))
          (Algebra.TensorProduct.map (eAlg.toAlgHom.restrictScalars k) (AlgHom.id k Q)
            ((Algebra.TensorProduct.assoc k K L L (cotensorCarrier f T) Q).symm
              (l ⊗ₜ[K] z))) =
          ((oneT' ⊗ₜ[k] (1 : Q)) ⊗ₜ[k] (1 : Q)) *
            Algebra.TensorProduct.map inclT (AlgHom.id k Q)
              (Algebra.TensorProduct.map (cotensorValAlgHomk f T) (AlgHom.id k Q) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul e q =>
        simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        change (eAlg (l ⊗ₜ[K] e)).1 ⊗ₜ[k] q =
          ((oneT' ⊗ₜ[k] (1 : Q)) * inclT e.1) ⊗ₜ[k] q
        rw [cotensorBaseChangeAlgEquiv_tmul]
        congr 1
        change (Algebra.TensorProduct.assoc k K L L T.carrier Q).symm (l ⊗ₜ[K] e.1) =
          (oneT' ⊗ₜ[k] (1 : Q)) * inclT e.1
        generalize e.1 = y
        induction y using TensorProduct.inductionOn with
        | tmul b q' =>
          let oneB : T'.carrier := ((1 : L) ⊗ₜ[K] b : L ⊗[K] T.carrier)
          rw [Algebra.TensorProduct.assoc_symm_tmul]
          change ((l ⊗ₜ[K] b : L ⊗[K] T.carrier) : T'.carrier) ⊗ₜ[k] q' =
            (oneT' ⊗ₜ[k] (1 : Q)) * (oneB ⊗ₜ[k] q')
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          congr 1
          change (l ⊗ₜ[K] b : L ⊗[K] T.carrier) =
            (l ⊗ₜ[K] (1 : T.carrier)) * ((1 : L) ⊗ₜ[K] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add u v hu hv =>
          rw [TensorProduct.tmul_add, map_add, map_add, mul_add, hu, hv]
          rfl
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, mul_add] at hu hv ⊢; rw [hu, hv]
    rw [hstep, cotensorComoduleAlgebra_incl_coact]
    induction x.1 using TensorProduct.inductionOn with
    | tmul b q =>
      rw [cotensorAmbientCoact_tmul]
      let xT' : T'.carrier := (l ⊗ₜ[K] b : L ⊗[K] T.carrier)
      let oneB : T'.carrier := ((1 : L) ⊗ₜ[K] b : L ⊗[K] T.carrier)
      change _ = cotensorAmbientCoact T' (xT' ⊗ₜ[k] q)
      rw [cotensorAmbientCoact_tmul]
      generalize Coalgebra.comul (R := k) q = cq
      induction cq using TensorProduct.inductionOn with
      | tmul q₁ q₂ =>
        rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.assoc_symm_tmul]
        change ((oneT' ⊗ₜ[k] (1 : Q)) ⊗ₜ[k] (1 : Q)) *
            ((oneB ⊗ₜ[k] q₁) ⊗ₜ[k] q₂) =
          (xT' ⊗ₜ[k] q₁) ⊗ₜ[k] q₂
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        congr 2
        change (l ⊗ₜ[K] (1 : T.carrier)) * ((1 : L) ⊗ₜ[K] b) = (l ⊗ₜ[K] b : L ⊗[K] T.carrier)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, mul_add] at hu hv ⊢; rw [hu, hv]
    | add u v hu hv =>
      have haddT' : cotensorAmbientCoact T'
          ((Algebra.TensorProduct.assoc k K L L T.carrier Q).symm (l ⊗ₜ[K] (u + v))) =
          cotensorAmbientCoact T'
            ((Algebra.TensorProduct.assoc k K L L T.carrier Q).symm (l ⊗ₜ[K] u)) +
          cotensorAmbientCoact T'
            ((Algebra.TensorProduct.assoc k K L L T.carrier Q).symm (l ⊗ₜ[K] v)) := by
        rw [TensorProduct.tmul_add, map_add]
        exact map_add (cotensorAmbientCoact T') _ _
      simp only [map_add, mul_add] at hu hv ⊢
      rw [hu, hv, ← haddT']
  | add u v hu hv => simp only [map_add, Subalgebra.coe_add] at hu hv ⊢; rw [hu, hv]

/-- Pushforward commutes with scalar extension `σ : K →ₐ[k] L`. -/
noncomputable def hopfTorsorPushforwardBaseChange (f : Q →ₐc[k] H)
    (T : HopfGaloisTorsor k H K) (σ : K →ₐ[k] L) :
    HopfGaloisTorsorEquiv (hopfTorsorPushforward f (T.baseChange σ))
      ((hopfTorsorPushforward f T).baseChange σ) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower k K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  rw [HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra σ (fun _ ↦ rfl) T,
    HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra σ (fun _ ↦ rfl) (hopfTorsorPushforward f T)]
  let T' := HopfGaloisTorsor.baseChangeOfAlgebra L T
  let _ := cotensorComoduleAlgebra f T
  let _ := cotensorComoduleAlgebra f T'
  let _ : TauCeti.ComoduleAlgebra k Q (L ⊗[K] cotensorCarrier f T) :=
    TauCeti.ComoduleAlgebra.baseChange L (cotensor_algebraMap_mem_coinvariants f T)
  let eAlg := cotensorBaseChangeAlgEquiv (L := L) f T
  refine { toAlgEquiv := eAlg.symm, map_coact' := fun y ↦ ?_ }
  obtain ⟨w, rfl⟩ := eAlg.surjective y
  change TauCeti.Comodule.coact (R := k) (C := Q) (eAlg.symm (eAlg w)) =
    Algebra.TensorProduct.map (eAlg.symm.toAlgHom.restrictScalars k) (AlgHom.id k Q)
      (TauCeti.Comodule.coact (R := k) (C := Q) (eAlg w))
  rw [eAlg.symm_apply_apply, ← cotensorBaseChangeAlgEquiv_coact (L := L) f T w]
  symm
  have hcomp_id : (Algebra.TensorProduct.map (eAlg.symm.toAlgHom.restrictScalars k)
      (AlgHom.id k Q)).comp (Algebra.TensorProduct.map (eAlg.toAlgHom.restrictScalars k)
        (AlgHom.id k Q)) = AlgHom.id k ((L ⊗[K] cotensorCarrier f T) ⊗[k] Q) := by
    ext z <;> simp
  exact AlgHom.congr_fun hcomp_id _

end CotensorAndBrauer

end AlgebraicGeometry

@[expose] public section

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry

section PushforwardAndBrauer

section TorsorPushforwardDefs

variable {k H Q K L : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing Q] [HopfAlgebra k Q] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- Pushforward of `HopfTorsorClass` along `f : Q →ₐc[k] H`. -/
noncomputable def torsorPushforward (f : Q →ₐc[k] H) (z : HopfTorsorClass k H K) :
    HopfTorsorClass k Q K :=
  HopfTorsorClass.mk (hopfTorsorPushforward f (HopfTorsorClass.exists_rep z).choose)

@[simp]
theorem torsorPushforward_mk (f : Q →ₐc[k] H) (T : HopfGaloisTorsor k H K) :
    torsorPushforward f (HopfTorsorClass.mk T) =
      HopfTorsorClass.mk (hopfTorsorPushforward f T) := by
  obtain ⟨e⟩ := HopfTorsorClass.mk_eq_mk_iff.mp
    (HopfTorsorClass.exists_rep (HopfTorsorClass.mk T)).choose_spec
  exact HopfTorsorClass.mk_eq_mk_iff.mpr ⟨hopfTorsorPushforwardCongr f e⟩

@[simp]
theorem torsorPushforward_one (f : Q →ₐc[k] H) :
    torsorPushforward f (1 : HopfTorsorClass k H K) = 1 := by
  rw [HopfTorsorClass.one_def, torsorPushforward_mk, hopfTorsorPushforward_trivial]

end TorsorPushforwardDefs

/-- Pushforward of Hopf–Galois torsors packaged as a `TorsorFunctorMorphism`. -/
noncomputable def torsorPushforwardMorphism (k : Type u) [Field k]
    {H Q : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Q] [HopfAlgebra k Q]
    (f : Q →ₐc[k] H) :
    TorsorFunctorMorphism (hopfTorsorFunctor k H) (hopfTorsorFunctor k Q) where
  app _ _ _ := torsorPushforward f
  map_triv _ _ _ := torsorPushforward_one f
  naturality σ z := by
    obtain ⟨T, rfl⟩ := HopfTorsorClass.exists_rep z
    change torsorPushforward f (HopfTorsorClass.baseChange σ (HopfTorsorClass.mk T)) =
      HopfTorsorClass.baseChange σ (torsorPushforward f (HopfTorsorClass.mk T))
    rw [HopfTorsorClass.baseChange_mk, torsorPushforward_mk, torsorPushforward_mk,
      HopfTorsorClass.baseChange_mk]
    exact HopfTorsorClass.mk_eq_mk_iff.mpr ⟨hopfTorsorPushforwardBaseChange f T σ⟩

/-- Normalized Brauer invariants of `H`-torsors over `k`, equipped with a `CommGroup` structure. -/
abbrev NormBrauerInv (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] : Type (u + 1) :=
  Multiplicative ↥(normalizedInvariants (hopfTorsorFunctor k H) (brauerCohomologyFunctor k))

namespace NormBrauerInv

/-- Evaluate a normalized Brauer invariant on a torsor class over `K / k`. -/
def eval {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
    (α : NormBrauerInv k H) (z : HopfTorsorClass k H K) : BrauerGroup.{u, u} K :=
  Additive.toMul ((Multiplicative.toAdd α).1.eval K z)

@[simp]
theorem eval_one {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Field K] [Algebra k K] (z : HopfTorsorClass k H K) :
    eval (1 : NormBrauerInv k H) z = 1 :=
  rfl

@[simp]
theorem eval_mul {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Field K] [Algebra k K] (α β : NormBrauerInv k H) (z : HopfTorsorClass k H K) :
    eval (α * β) z = eval α z * eval β z :=
  rfl

@[simp]
theorem eval_triv {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Field K] [Algebra k K] (α : NormBrauerInv k H) :
    eval α (1 : HopfTorsorClass k H K) = 1 :=
  congrArg Additive.toMul (normalizedInvariants_eval_triv (Multiplicative.toAdd α) K)

/-- Evaluation at a fixed torsor class `z` as a group homomorphism
`NormBrauerInv k H →* BrauerGroup K`. -/
def evalHom {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
    (z : HopfTorsorClass k H K) : NormBrauerInv k H →* BrauerGroup.{u, u} K where
  toFun α := eval α z
  map_one' := eval_one z
  map_mul' α β := eval_mul α β z

/-- Contravariant pullback of normalized Brauer invariants along `f : Q →ₐc[k] H` (corresponding
to a homomorphism of algebraic groups `Spec H → Spec Q`). -/
noncomputable def pullbackHom (k : Type u) [Field k] {H Q : Type u} [CommRing H] [HopfAlgebra k H]
    [CommRing Q] [HopfAlgebra k Q] (f : Q →ₐc[k] H) :
    NormBrauerInv k Q →* NormBrauerInv k H :=
  AddMonoidHom.toMultiplicative (pullbackNormHom (torsorPushforwardMorphism k f))

@[simp]
theorem pullbackHom_eval {k H Q K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing Q] [HopfAlgebra k Q] [Field K] [Algebra k K]
    (f : Q →ₐc[k] H) (α : NormBrauerInv k Q) (z : HopfTorsorClass k H K) :
    eval (pullbackHom k f α) z = eval α (torsorPushforward f z) :=
  rfl

end NormBrauerInv

/-- A torsor `U` under `H` over `L / k` has **injective versal Brauer evaluation** when the
evaluation map `NormBrauerInv k H →* BrauerGroup L` at `U` is injective (equivalently, every
normalized Brauer invariant vanishing on `U` is trivial). -/
def HasInjectiveVersalBrauerEval (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (L : Type u) [Field L] [Algebra k L] (U : HopfTorsorClass k H L) : Prop :=
  Function.Injective (NormBrauerInv.evalHom U)

/-- **standard Lean axioms Brauer invariant descent criterion**: if `f : Q →ₐc[k] H` induces an
injective
pullback `NormBrauerInv k Q →* NormBrauerInv k H`, `U` has injective versal Brauer evaluation on
`H`, and `α : NormBrauerInv k Q` vanishes on the pushforward `torsorPushforward f U`, then
`α = 1`. -/
theorem NormBrauerInv.eq_one_of_eval_versal_eq_one_of_pullback_injective
    {k H Q L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Q] [HopfAlgebra k Q]
    [Field L] [Algebra k L] (f : Q →ₐc[k] H) (U : HopfTorsorClass k H L)
    (hU : HasInjectiveVersalBrauerEval k H L U)
    (hinj : Function.Injective (NormBrauerInv.pullbackHom k f))
    (α : NormBrauerInv k Q) (hval : NormBrauerInv.eval α (torsorPushforward f U) = 1) :
    α = 1 := by
  apply hinj
  apply hU
  rw [map_one, map_one]
  change NormBrauerInv.eval (NormBrauerInv.pullbackHom k f α) U = 1
  rw [NormBrauerInv.pullbackHom_eval, hval]

end PushforwardAndBrauer

end AlgebraicGeometry
