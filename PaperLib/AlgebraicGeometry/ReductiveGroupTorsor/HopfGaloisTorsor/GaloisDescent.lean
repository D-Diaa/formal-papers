module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.ConstantGroup
public import PaperLib.FieldTheory.GaloisCohomology.ConjContinuousHom
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Points
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RingTheory.Etale.Splitting
import TauCeti.RingTheory.TotallySplit

/-!
# Galois Descent Classification of Smooth Finite Hopf–Galois Torsors

Classifies fppf torsors under a smooth finite commutative Hopf algebra `H` over a field `F` across
any field extension `K/F` by continuous nonabelian Galois cohomology.

## Main declarations
- `HopfAlgebra.SepClosedPoints`, `HopfAlgebra.natCard_sepClosedPoints_eq_finrank`,
  `HopfAlgebra.sepClosedBaseChangeEquiv`, `HopfAlgebra.sepClosedPointsMapDomain`,
  `HopfAlgebra.sepClosedPointsMapValue`, `HopfAlgebra.sepClosedPointsMapValueEquiv`
- `AlgebraicGeometry.HopfGaloisTorsor.actPoint`,
  `AlgebraicGeometry.HopfGaloisTorsor.nonempty_algHom_separableClosure`,
  `AlgebraicGeometry.HopfGaloisTorsor.existsUnique_actPoint_eq`,
  `AlgebraicGeometry.HopfGaloisTorsor.cocycleOfPoint`
- `AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1`,
  `AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1_baseChange`
- `HopfAlgebra.sepClosedPointsCoordinateRingEquiv`,
  `AlgebraicGeometry.hopfTorsorClassCoordinateRingEquivConjContinuousHom`,
  `AlgebraicGeometry.HopfTorsorClass.pushforward`
- `AlgebraicGeometry.exists_hopfTorsorClass_ne_one_real`,
  `AlgebraicGeometry.nontrivial_hopfTorsorClass_real_zmodTwo`,
  `AlgebraicGeometry.subsingleton_hopfTorsorClass_algebraicClosure_rat`
-/

public section

open scoped TensorProduct PaperLib.HopfAlgebra PaperLib.ComoduleAlgebra
open TauCeti
open PaperLib.HopfAlgebra (IsSmoothFinite mapPoint ofConv_mapPoint)
open PaperLib.AlgebraicGeometry (HopfGaloisTorsorEquiv)

/-! ### 1. Separably closed geometric points of a smooth finite Hopf algebra -/

namespace HopfAlgebra

section SepClosedPointsDefs

variable (F H K : Type*) [Field F] [CommRing H] [HopfAlgebra F H] [Field K] [Algebra F K]

/-- Discrete topological group of `SeparableClosure K`-points of `Spec H` with the continuous
postcomposition action of `TauCeti.AbsoluteGaloisGroup K`. -/
@[expose]
def SepClosedPoints : Type _ := WithConv (H →ₐ[F] SeparableClosure K)

namespace SepClosedPoints
/-- Convolution group structure on `SepClosedPoints F H K`. -/
noncomputable instance instGroup : Group (SepClosedPoints F H K) :=
  inferInstanceAs (Group (WithConv (H →ₐ[F] SeparableClosure K)))
/-- Default geometric point given by the counit. -/
noncomputable instance instInhabited : Inhabited (SepClosedPoints F H K) := ⟨1⟩
/-- Discrete topology on `SepClosedPoints F H K`. -/
instance instTopologicalSpace : TopologicalSpace (SepClosedPoints F H K) := ⊥
/-- `SepClosedPoints F H K` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (SepClosedPoints F H K) := ⟨rfl⟩
/-- `SepClosedPoints F H K` is a discrete topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (SepClosedPoints F H K) where
  continuous_mul := continuous_of_discreteTopology; continuous_inv := continuous_of_discreteTopology
/-- Canonical multiplicative equivalence `SepClosedPoints F H K ≃* WithConv (H →ₐ[F] Kˢ)`. -/
noncomputable def mulEquiv : SepClosedPoints F H K ≃* WithConv (H →ₐ[F] SeparableClosure K) :=
  MulEquiv.refl _
variable {F H K}
/-- Underlying `F`-algebra homomorphism `H →ₐ[F] SeparableClosure K` of a geometric point. -/
noncomputable def toAlgHom (g : SepClosedPoints F H K) : H →ₐ[F] SeparableClosure K :=
  (mulEquiv F H K g).ofConv
/-- Constructor for a geometric point from `H →ₐ[F] SeparableClosure K`. -/
noncomputable def ofAlgHom (φ : H →ₐ[F] SeparableClosure K) : SepClosedPoints F H K :=
  (mulEquiv F H K).symm (WithConv.toConv φ)

@[simp, grind =] theorem toAlgHom_ofAlgHom (φ : H →ₐ[F] SeparableClosure K) :
    (ofAlgHom (K := K) φ).toAlgHom = φ := by simp [toAlgHom, ofAlgHom]
@[simp, grind =] theorem ofAlgHom_toAlgHom (g : SepClosedPoints F H K) :
    ofAlgHom g.toAlgHom = g := by simp [toAlgHom, ofAlgHom]
theorem ofConv_mulEquiv (g : SepClosedPoints F H K) :
    (mulEquiv F H K g).ofConv = g.toAlgHom := by rfl
@[simp, grind =] theorem mulEquiv_ofAlgHom (φ : H →ₐ[F] SeparableClosure K) :
    mulEquiv F H K (ofAlgHom (K := K) φ) = WithConv.toConv φ := by simp [ofAlgHom]
@[ext] theorem ext {g₁ g₂ : SepClosedPoints F H K}
    (h : ∀ x : H, g₁.toAlgHom x = g₂.toAlgHom x) : g₁ = g₂ :=
  (mulEquiv F H K).injective (WithConv.ofConv_injective (AlgHom.ext h))
@[simp, grind =] theorem toAlgHom_one : (1 : SepClosedPoints F H K).toAlgHom =
    (Algebra.ofId F (SeparableClosure K)).comp (Bialgebra.counitAlgHom F H) := by
  change (1 : WithConv (H →ₐ[F] SeparableClosure K)).ofConv = _; simp [AlgHom.convOne_def]
@[simp, grind =] theorem toAlgHom_mul (g₁ g₂ : SepClosedPoints F H K) (x : H) :
    (g₁ * g₂).toAlgHom x = Algebra.TensorProduct.lift g₁.toAlgHom g₂.toAlgHom
      (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := F) x) := by
  change (mulEquiv F H K (g₁ * g₂)).ofConv x = _; rw [map_mul, AlgHom.convMul_apply]; rfl
@[simp, grind =] theorem toAlgHom_inv (g : SepClosedPoints F H K) (x : H) :
    g⁻¹.toAlgHom x = g.toAlgHom (HopfAlgebra.antipode F x) := by
  change (mulEquiv F H K g⁻¹).ofConv x = _; rw [map_inv]; exact WithConv.algHom_inv_apply _ x
/-- Postcomposition action of `AbsoluteGaloisGroup K` on `SepClosedPoints F H K`. -/
noncomputable instance instSMulAbsoluteGaloisGroup :
    SMul (AbsoluteGaloisGroup K) (SepClosedPoints F H K) where
  smul σ g := (mulEquiv F H K).symm (mapPoint (σ.toAlgHom.restrictScalars F) (mulEquiv F H K g))
theorem smul_def (σ : AbsoluteGaloisGroup K) (g : SepClosedPoints F H K) :
    σ • g = (mulEquiv F H K).symm (mapPoint (σ.toAlgHom.restrictScalars F) (mulEquiv F H K g)) :=
  by rfl
theorem toAlgHom_smul (σ : AbsoluteGaloisGroup K) (g : SepClosedPoints F H K) :
    (σ • g).toAlgHom = (σ.toAlgHom.restrictScalars F).comp g.toAlgHom := by
  rw [toAlgHom, smul_def, MulEquiv.apply_symm_apply, ofConv_mapPoint, ofConv_mulEquiv]
@[simp, grind =] theorem toAlgHom_smul_apply (σ : AbsoluteGaloisGroup K)
    (g : SepClosedPoints F H K) (x : H) : (σ • g).toAlgHom x = σ (g.toAlgHom x) := by
  rw [toAlgHom_smul]; rfl
@[simp, grind =] theorem mulEquiv_smul (σ : AbsoluteGaloisGroup K) (g : SepClosedPoints F H K) :
    mulEquiv F H K (σ • g) = mapPoint (σ.toAlgHom.restrictScalars F) (mulEquiv F H K g) := by
  rw [smul_def, MulEquiv.apply_symm_apply]
/-- `AbsoluteGaloisGroup K` acts by group automorphisms on `SepClosedPoints F H K`. -/
noncomputable instance instMulDistribMulActionAbsoluteGaloisGroup :
    MulDistribMulAction (AbsoluteGaloisGroup K) (SepClosedPoints F H K) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp
  smul_one _ := by rw [smul_def, map_one, map_one, map_one]
  smul_mul _ _ _ := by rw [smul_def, map_mul, map_mul, map_mul]; rfl
/-- Finiteness of `SepClosedPoints F H K` when `H` is module-finite over `F`. -/
instance instFinite [Module.Finite F H] : Finite (SepClosedPoints F H K) := by
  have : Finite (SeparableClosure K ⊗[F] H →ₐ[SeparableClosure K] SeparableClosure K) :=
    Finite.algHom (SeparableClosure K) (SeparableClosure K ⊗[F] H) (SeparableClosure K)
  exact Finite.of_equiv _ (((AlgHom.liftEquiv F (SeparableClosure K) H (SeparableClosure K)).symm
    |>.trans (WithConv.equiv _).symm).trans (mulEquiv F H K).toEquiv.symm)

/-- Every geometric point has open stabilizer in `AbsoluteGaloisGroup K` when `H/F` is finite. -/
theorem isOpen_stabilizer [Module.Finite F H] (g : SepClosedPoints F H K) :
    IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup K) g : Set (AbsoluteGaloisGroup K)) := by
  let φ : K ⊗[F] H →ₐ[K] SeparableClosure K := Algebra.TensorProduct.lift
    (Algebra.ofId K (SeparableClosure K)) g.toAlgHom fun _ _ ↦ Commute.all _ _
  convert AlgHom.stabilizer_isOpen (K := K) (L := SeparableClosure K) φ using 1; ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, SepClosedPoints.ext_iff,
    toAlgHom_smul_apply, AlgEquiv.smul_algHom_eq_self_iff]
  refine ⟨fun h z ↦ ?_, fun h x ↦ by simpa [φ] using h (1 ⊗ₜ[F] x)⟩
  induction z using TensorProduct.inductionOn with
  | tmul _ x => simp [φ, AlgEquiv.commutes, h x]
  | add _ _ hu hv => simp [map_add, hu, hv]

/-- Continuity of the `AbsoluteGaloisGroup K`-action on discrete `SepClosedPoints F H K`. -/
instance instContinuousSMul [Module.Finite F H] :
    ContinuousSMul (AbsoluteGaloisGroup K) (SepClosedPoints F H K) :=
  continuousSMul_iff_stabilizer_isOpen.mpr isOpen_stabilizer
end SepClosedPoints
/-- For a smooth finite Hopf algebra `H/F`, `Nat.card (SepClosedPoints F H K) = finrank F H`. -/
theorem natCard_sepClosedPoints_eq_finrank [IsSmoothFinite F H] :
    Nat.card (SepClosedPoints F H K) = Module.finrank F H := by
  rw [Nat.card_congr ((SepClosedPoints.mulEquiv F H K).toEquiv.trans (WithConv.equiv _))]
  exact TauCeti.Algebra.Etale.card_algHom_eq_finrank F H (SeparableClosure K)
/-- Canonical `SeparableClosure K`-algebra isomorphism identifying `SeparableClosure K ⊗[F] H`
with the function algebra on `SepClosedPoints F H K` by evaluation. -/
noncomputable def sepClosedBaseChangeEquiv [IsSmoothFinite F H] :
    SeparableClosure K ⊗[F] H ≃ₐ[SeparableClosure K]
      (SepClosedPoints F H K → SeparableClosure K) := by
  let Ω := SeparableClosure K
  let liftPt (g : SepClosedPoints F H K) : Ω ⊗[F] H →ₐ[Ω] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id Ω Ω) g.toAlgHom fun _ _ ↦ Commute.all _ _
  have hlift_bij : Function.Bijective liftPt :=
    ⟨fun _ _ h ↦ SepClosedPoints.ext fun x ↦ by simpa [liftPt] using AlgHom.congr_fun h (1 ⊗ₜ[F] x),
     fun φ ↦ ⟨SepClosedPoints.ofAlgHom ((φ.restrictScalars F).comp
       Algebra.TensorProduct.includeRight), by ext x; simp [liftPt]⟩⟩
  have hle : Module.finrank Ω (Ω ⊗[F] H) ≤ Nat.card (Ω ⊗[F] H →ₐ[Ω] Ω) := by
    rw [Module.finrank_baseChange, ← Nat.card_congr (Equiv.ofBijective liftPt hlift_bij),
      natCard_sepClosedPoints_eq_finrank F H K]
  exact (AlgEquiv.ofBijective _ (TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card hle)).trans
    (AlgEquiv.piCongrLeft' Ω (fun _ ↦ Ω) (Equiv.ofBijective liftPt hlift_bij).symm)
@[simp, grind =] theorem sepClosedBaseChangeEquiv_tmul [IsSmoothFinite F H]
    (a : SeparableClosure K) (x : H) (g : SepClosedPoints F H K) :
    sepClosedBaseChangeEquiv F H K (a ⊗ₜ[F] x) g = a * g.toAlgHom x := by
  change (Algebra.TensorProduct.lift (AlgHom.id (SeparableClosure K) (SeparableClosure K))
    g.toAlgHom fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[F] x) = _; simp
theorem sepClosedBaseChangeEquiv_apply [IsSmoothFinite F H]
    (z : SeparableClosure K ⊗[F] H) (g : SepClosedPoints F H K) :
    sepClosedBaseChangeEquiv F H K z g = Algebra.TensorProduct.lift
      (AlgHom.id (SeparableClosure K) (SeparableClosure K)) g.toAlgHom
      (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp [hu, hv]
end SepClosedPointsDefs
section Functoriality
variable {F H₁ H₂ H₃ K L : Type*} [Field F] [CommRing H₁] [HopfAlgebra F H₁]
  [CommRing H₂] [HopfAlgebra F H₂] [CommRing H₃] [HopfAlgebra F H₃]
  [Field K] [Algebra F K] [Field L] [Algebra F L]

/-- Contravariant continuous group hom on `SepClosedPoints` induced by `φ : H₁ →ₐc[F] H₂`. -/
noncomputable def sepClosedPointsMapDomain (φ : H₁ →ₐc[F] H₂) :
    SepClosedPoints F H₂ K →ₜ* SepClosedPoints F H₁ K :=
  ⟨(SepClosedPoints.mulEquiv F H₁ K).symm.toMonoidHom.comp
    ((BialgHom.mapDomain φ).comp (SepClosedPoints.mulEquiv F H₂ K).toMonoidHom),
   continuous_of_discreteTopology⟩

@[simp, grind =] theorem toAlgHom_sepClosedPointsMapDomain (φ : H₁ →ₐc[F] H₂)
    (g : SepClosedPoints F H₂ K) :
    (sepClosedPointsMapDomain (K := K) φ g).toAlgHom = g.toAlgHom.comp φ.toAlgHom := by
  rw [SepClosedPoints.toAlgHom]
  change (SepClosedPoints.mulEquiv F H₁ K ((SepClosedPoints.mulEquiv F H₁ K).symm
    (BialgHom.mapDomain φ (SepClosedPoints.mulEquiv F H₂ K g)))).ofConv = _
  rw [MulEquiv.apply_symm_apply, BialgHom.mapDomain_apply, WithConv.ofConv_toConv,
    SepClosedPoints.ofConv_mulEquiv]
@[simp, grind =] theorem sepClosedPointsMapDomain_smul (φ : H₁ →ₐc[F] H₂)
    (σ : AbsoluteGaloisGroup K) (g : SepClosedPoints F H₂ K) :
    sepClosedPointsMapDomain (K := K) φ (σ • g) = σ • sepClosedPointsMapDomain (K := K) φ g :=
  SepClosedPoints.ext fun _ ↦ by simp
@[simp] theorem sepClosedPointsMapDomain_id :
    sepClosedPointsMapDomain (K := K) (BialgHom.id F H₁) =
      ContinuousMonoidHom.id (SepClosedPoints F H₁ K) :=
  ContinuousMonoidHom.ext fun _ ↦ SepClosedPoints.ext fun _ ↦ by simp
theorem sepClosedPointsMapDomain_comp (ψ : H₂ →ₐc[F] H₃) (φ : H₁ →ₐc[F] H₂) :
    sepClosedPointsMapDomain (K := K) (ψ.comp φ) =
      (sepClosedPointsMapDomain (K := K) φ).comp (sepClosedPointsMapDomain (K := K) ψ) :=
  ContinuousMonoidHom.ext fun _ ↦ SepClosedPoints.ext fun _ ↦ by simp
/-- Covariant continuous group hom on `SepClosedPoints` induced by
`τ : SeparableClosure K →ₐ[F] SeparableClosure L`. -/
noncomputable def sepClosedPointsMapValue (τ : SeparableClosure K →ₐ[F] SeparableClosure L) :
    SepClosedPoints F H₁ K →ₜ* SepClosedPoints F H₁ L :=
  ⟨(SepClosedPoints.mulEquiv F H₁ L).symm.toMonoidHom.comp
    ((mapPoint τ).comp (SepClosedPoints.mulEquiv F H₁ K).toMonoidHom),
   continuous_of_discreteTopology⟩

@[simp, grind =] theorem toAlgHom_sepClosedPointsMapValue
    (τ : SeparableClosure K →ₐ[F] SeparableClosure L) (g : SepClosedPoints F H₁ K) :
    (sepClosedPointsMapValue (H₁ := H₁) τ g).toAlgHom = τ.comp g.toAlgHom := by
  rw [SepClosedPoints.toAlgHom]
  change (SepClosedPoints.mulEquiv F H₁ L ((SepClosedPoints.mulEquiv F H₁ L).symm
    (mapPoint τ (SepClosedPoints.mulEquiv F H₁ K g)))).ofConv = _
  rw [MulEquiv.apply_symm_apply, ofConv_mapPoint, SepClosedPoints.ofConv_mulEquiv]

/-- For smooth finite `H₁/F`, any `F`-embedding `SeparableClosure K →ₐ[F] SeparableClosure L`
induces a group isomorphism on `SepClosedPoints`. -/
noncomputable def sepClosedPointsMapValueEquiv [IsSmoothFinite F H₁]
    (τ : SeparableClosure K →ₐ[F] SeparableClosure L) :
    SepClosedPoints F H₁ K ≃* SepClosedPoints F H₁ L :=
  MulEquiv.ofBijective (sepClosedPointsMapValue (H₁ := H₁) τ).toMonoidHom <| by
    have hinj : Function.Injective (sepClosedPointsMapValue (H₁ := H₁) τ) := fun _ _ h ↦
      SepClosedPoints.ext fun x ↦ τ.injective <| by
        simpa using congrArg (fun p : SepClosedPoints F H₁ L ↦ p.toAlgHom x) h
    let _ := Fintype.ofFinite (SepClosedPoints F H₁ K)
    let _ := Fintype.ofFinite (SepClosedPoints F H₁ L)
    have hcard : Fintype.card (SepClosedPoints F H₁ K) = Fintype.card (SepClosedPoints F H₁ L) := by
      simp only [← Nat.card_eq_fintype_card, natCard_sepClosedPoints_eq_finrank]
    exact ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj⟩

@[simp, grind =] theorem sepClosedPointsMapValueEquiv_apply [IsSmoothFinite F H₁]
    (τ : SeparableClosure K →ₐ[F] SeparableClosure L) (g : SepClosedPoints F H₁ K) :
    sepClosedPointsMapValueEquiv (H₁ := H₁) τ g = sepClosedPointsMapValue (H₁ := H₁) τ g := by rfl

end Functoriality

end HopfAlgebra

/-! ### 2. Simply transitive right action on torsor geometric points -/

namespace AlgebraicGeometry

open HopfAlgebra Comodule ComoduleAlgebra Algebra.TensorProduct

universe u

namespace HopfGaloisTorsor

section PointAction

variable {F H K : Type u} [Field F] [CommRing H] [HopfAlgebra F H] [Field K] [Algebra F K]

/-- Right action of `HopfAlgebra.SepClosedPoints F H K` on `T.carrier →ₐ[K] SeparableClosure K`. -/
noncomputable def actPoint (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x : T.carrier →ₐ[K] SeparableClosure K)
    (g : SepClosedPoints F H K) : T.carrier →ₐ[K] SeparableClosure K where
  toRingHom := ((lift (x.restrictScalars F) g.toAlgHom fun _ _ ↦ Commute.all _ _).comp
    (coactAlgHom F H T.carrier)).toRingHom
  commutes' c := by
    change lift (x.restrictScalars F) g.toAlgHom (fun _ _ ↦ Commute.all _ _)
      (coactAlgHom F H T.carrier (algebraMap K T.carrier c)) = _
    rw [coactAlgHom_apply, mem_coinvariants.mp (T.isHopfGaloisOver.algebraMap_mem_coinvariants c)]
    simp

@[simp, grind =] theorem actPoint_apply (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x : T.carrier →ₐ[K] SeparableClosure K) (g : SepClosedPoints F H K) (a : T.carrier) :
    actPoint T x g a = lift (x.restrictScalars F) g.toAlgHom (fun _ _ ↦ Commute.all _ _)
      (coact (R := F) (C := H) a) := by
  change lift (x.restrictScalars F) g.toAlgHom (fun _ _ ↦ Commute.all _ _)
    (coactAlgHom F H T.carrier a) = _; rw [coactAlgHom_apply]

@[simp, grind =] theorem actPoint_one (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x : T.carrier →ₐ[K] SeparableClosure K) : actPoint T x 1 = x := AlgHom.ext fun a ↦ by
  rw [actPoint_apply, SepClosedPoints.toAlgHom_one]
  have hcounit := LinearMap.congr_fun
    (lTensor_counit_comp_coact (R := F) (C := H) (M := T.carrier)) a
  have hlin : (lift (x.restrictScalars F) ((Algebra.ofId F (SeparableClosure K)).comp
      (Bialgebra.counitAlgHom F H)) fun _ _ ↦ Commute.all _ _).toLinearMap =
      (x.restrictScalars F).toLinearMap.comp ((TensorProduct.rid F T.carrier).toLinearMap.comp
        (Coalgebra.counit.lTensor T.carrier)) := by
    apply TensorProduct.ext'; intro b h
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_tmul,
      AlgHom.coe_restrictScalars', AlgHom.comp_apply, Algebra.ofId_apply,
      Bialgebra.counitAlgHom_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, Algebra.smul_def, map_mul]
    rw [mul_comm, ← AlgHom.coe_restrictScalars' F x, (x.restrictScalars F).commutes]
  have h1 := LinearMap.congr_fun hlin (coact (R := F) (C := H) a)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply] at hcounit h1
  exact h1.trans (by rw [hcounit]; simp)

@[simp, grind =] theorem actPoint_mul (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x : T.carrier →ₐ[K] SeparableClosure K) (g₁ g₂ : SepClosedPoints F H K) :
    actPoint T (actPoint T x g₁) g₂ = actPoint T x (g₁ * g₂) := AlgHom.ext fun a ↦ by
  rw [actPoint_apply, actPoint_apply]
  have hco := LinearMap.congr_fun (coassoc (R := F) (C := H) (M := T.carrier)) a
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hco
  let μ := lift (x.restrictScalars F)
    (lift g₁.toAlgHom g₂.toAlgHom fun _ _ ↦ Commute.all _ _) fun _ _ ↦ Commute.all _ _
  have hstep₁ : (lift ((actPoint T x g₁).restrictScalars F) g₂.toAlgHom
      fun _ _ ↦ Commute.all _ _).toLinearMap = μ.toLinearMap.comp
        ((TensorProduct.assoc F T.carrier H H).toLinearMap.comp
          ((coact (R := F) (C := H) (M := T.carrier)).rTensor H)) := by
    apply TensorProduct.ext'; intro b h
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_tmul,
      AlgHom.coe_restrictScalars', actPoint_apply, LinearMap.rTensor_tmul]
    induction coact (R := F) (C := H) b using TensorProduct.inductionOn with
    | tmul _ _ => simp [μ, mul_assoc]
    | add _ _ hu hv => simp [TensorProduct.add_tmul, hu, hv, add_mul]
  have hstep₂ : μ.toLinearMap.comp (Coalgebra.comul.lTensor T.carrier) =
      (lift (x.restrictScalars F) (g₁ * g₂).toAlgHom fun _ _ ↦ Commute.all _ _).toLinearMap := by
    apply TensorProduct.ext'; intro b h; simp [μ, SepClosedPoints.toAlgHom_mul]
  exact (LinearMap.congr_fun hstep₁ _).trans <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hco]
    exact LinearMap.congr_fun hstep₂ _

@[simp, grind =] theorem smul_actPoint
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K) (σ : AbsoluteGaloisGroup K)
    (x : T.carrier →ₐ[K] SeparableClosure K) (g : SepClosedPoints F H K) :
    σ • actPoint T x g = actPoint T (σ • x) (σ • g) := AlgHom.ext fun a ↦ by
  rw [AlgEquiv.smul_algHom_apply, actPoint_apply, actPoint_apply]
  induction coact (R := F) (C := H) a using TensorProduct.inductionOn with
  | tmul _ _ => simp [AlgEquiv.smul_algHom_apply]
  | add _ _ hu hv => simp [hu, hv]

theorem actPoint_comp_equiv {T₁ T₂ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K}
    (e : HopfGaloisTorsorEquiv T₁ T₂)
    (x : T₂.carrier →ₐ[K] SeparableClosure K) (g : SepClosedPoints F H K) :
    (actPoint T₂ x g).comp e.toAlgEquiv.toAlgHom =
      actPoint T₁ (x.comp e.toAlgEquiv.toAlgHom) g := AlgHom.ext fun a ↦ by
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, actPoint_apply, e.map_coact]
  induction coact (R := F) (C := H) a using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp [hu, hv]

/-- Every smooth finite `H`-Hopf–Galois torsor over `K` admits a `SeparableClosure K`-point. -/
theorem nonempty_algHom_separableClosure [IsSmoothFinite F H]
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K) :
    Nonempty (T.carrier →ₐ[K] SeparableClosure K) := by
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  have : Algebra.Etale K T.carrier := T.isHopfGaloisOver.etale
  have : Nontrivial T.carrier := T.isHopfGaloisOver.nontrivial
  have hpos : 0 < Nat.card (T.carrier →ₐ[K] SeparableClosure K) := by
    rw [TauCeti.Algebra.Etale.card_algHom_eq_finrank K T.carrier (SeparableClosure K)]
    exact Module.finrank_pos
  exact (Nat.card_pos_iff.mp hpos).1

/-- **Simple transitivity on geometric points**: for any `x, y : T.carrier →ₐ[K] Kˢ`,
there exists a unique `g : HopfAlgebra.SepClosedPoints F H K` with `actPoint T x g = y`. -/
theorem existsUnique_actPoint_eq (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x y : T.carrier →ₐ[K] SeparableClosure K) :
    ∃! g : SepClosedPoints F H K, actPoint T x g = y := by
  let β := AlgEquiv.ofBijective (galoisMap K T.isHopfGaloisOver.algebraMap_mem_coinvariants)
    T.isHopfGaloisOver.bijective_galoisMap
  let mxy : T.carrier ⊗[K] T.carrier →ₐ[K] SeparableClosure K := lift x y fun _ _ ↦ Commute.all _ _
  let g₀ : SepClosedPoints F H K := SepClosedPoints.ofAlgHom ((mxy.restrictScalars F).comp
    ((β.symm.toAlgHom.restrictScalars F).comp includeRight))
  have hlift (g : SepClosedPoints F H K) : actPoint T x g = y ↔
      lift (x.restrictScalars F) g.toAlgHom (fun _ _ ↦ Commute.all _ _) =
        (mxy.restrictScalars F).comp (β.symm.toAlgHom.restrictScalars F) := by
    refine ⟨fun h ↦ AlgHom.ext fun z ↦ ?_, fun h ↦ AlgHom.ext fun a ↦ ?_⟩
    · have hcomp (w : T.carrier ⊗[K] T.carrier) : lift (x.restrictScalars F) g.toAlgHom
          (fun _ _ ↦ Commute.all _ _) (β w) = mxy w := by
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          have hβ : β (a ⊗ₜ[K] b) = (a ⊗ₜ[F] 1) * coact (R := F) (C := H) b := by
            simp [β, galoisMap_tmul]
          rw [hβ, map_mul, lift_tmul, map_one, mul_one, ← actPoint_apply T x g b, h]; simp [mxy]
        | add _ _ hu hv => simp [hu, hv]
      simpa using hcomp (β.symm z)
    · have hβ : β (1 ⊗ₜ[K] a) = coact (R := F) (C := H) a := by
        simp [β, galoisMap_tmul, ← Algebra.TensorProduct.one_def]
      rw [actPoint_apply, AlgHom.congr_fun h _]
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, ← hβ,
        AlgEquiv.symm_apply_apply]; simp [mxy]
  refine ⟨g₀, (hlift g₀).mpr ?_, fun g hg ↦ SepClosedPoints.ext fun h ↦ by
      simpa [g₀] using AlgHom.congr_fun ((hlift g).mp hg) (1 ⊗ₜ[F] h)⟩
  apply ext'; intro a h
  have hsmul (z : T.carrier ⊗[F] H) : mxy (β.symm (a • z)) = x a * mxy (β.symm z) := by
    rw [map_smul]; induction β.symm z using TensorProduct.inductionOn with
    | tmul _ _ => simp [mxy, TensorProduct.smul_tmul', smul_eq_mul, mul_assoc]
    | add _ _ hu hv => simp [smul_add, hu, hv, mul_add]
  change x a * g₀.toAlgHom h = mxy (β.symm (a ⊗ₜ[F] h))
  rw [show a ⊗ₜ[F] h = a • ((1 : T.carrier) ⊗ₜ[F] h) by simp [TensorProduct.smul_tmul'], hsmul]
  simp [g₀]

end PointAction

end HopfGaloisTorsor

/-! ### 3. Galois descent bijection `HopfTorsorClass F H K ≃ NonabelianH1 G_K G(Kˢ)` -/

section GaloisDescent
open PaperLib.AlgebraicGeometry (HopfTorsorClass)

@[instance_reducible]
private noncomputable def comoduleAlgebraOfInjective {F H A B : Type*} [Field F] [CommRing H]
    [Bialgebra F H] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    [ComoduleAlgebra F H B] (ι : A →ₗ[F] B) (hι : Function.Injective ι) (ρ : A →ₐ[F] A ⊗[F] H)
    (hcomm : ∀ a : A, coact (R := F) (C := H) (ι a) = ι.rTensor H (ρ a)) :
    ComoduleAlgebra F H A where
  coact := ρ.toLinearMap
  coassoc := LinearMap.ext fun a ↦
    Module.Flat.rTensor_preserves_injective_linearMap (M := H ⊗[F] H) ι hι <| by
      have hco := LinearMap.congr_fun (coassoc (R := F) (C := H) (M := B)) (ι a)
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hco ⊢
      have hlhs : (ι.rTensor (H ⊗[F] H)).comp ((TensorProduct.assoc F A H H).toLinearMap.comp
          (ρ.toLinearMap.rTensor H)) = (TensorProduct.assoc F B H H).toLinearMap.comp
          (((coact (R := F) (C := H) (M := B)).rTensor H).comp (ι.rTensor H)) := by
        apply TensorProduct.ext'; intro b _
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hcomm,
          LinearEquiv.coe_toLinearMap]
        induction ρ b using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ hu hv => simp [TensorProduct.add_tmul, hu, hv]
      exact (LinearMap.congr_fun hlhs (ρ a)).trans <| by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hcomm, hco]
        rw [hcomm, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]; rfl
  lTensor_counit_comp_coact := LinearMap.ext fun a ↦
    Module.Flat.rTensor_preserves_injective_linearMap (M := F) ι hι <| by
      have hc := LinearMap.congr_fun (lTensor_counit_comp_coact (R := F) (C := H) (M := B)) (ι a)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply] at hc ⊢
      change ι.rTensor F (Coalgebra.counit.lTensor A (ρ a)) = ι.rTensor F (a ⊗ₜ[F] 1)
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, ← hcomm, hc]; simp
  coact_one := map_one ρ
  coact_mul := map_mul ρ

variable {F H K : Type u} [Field F] [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H]
  [Field K] [Algebra F K]

private theorem tensor_eq_of_evalPair_eq {B : Type u} [CommRing B] [Algebra K B]
    (eB : SeparableClosure K ⊗[K] B ≃ₐ[SeparableClosure K]
      (SepClosedPoints F H K → SeparableClosure K))
    {w₁ w₂ : (SeparableClosure K ⊗[K] B) ⊗[F] H}
    (h : ∀ g₁ g₂ : SepClosedPoints F H K,
      lift ((Pi.evalAlgHom (SeparableClosure K) (fun _ ↦ SeparableClosure K) g₁).comp eB.toAlgHom)
        g₂.toAlgHom (fun _ _ ↦ Commute.all _ _) w₁ =
      lift ((Pi.evalAlgHom (SeparableClosure K) (fun _ ↦ SeparableClosure K) g₁).comp eB.toAlgHom)
        g₂.toAlgHom (fun _ _ ↦ Commute.all _ _) w₂) : w₁ = w₂ := by
  let Ω := SeparableClosure K; let eH := sepClosedBaseChangeEquiv F H K
  let eSep := (cancelBaseChange F Ω Ω (Ω ⊗[K] B) H).symm; apply eSep.injective
  have hχ : Function.Bijective (AlgHom.pi fun g₁ : SepClosedPoints F H K ↦
      (Pi.evalAlgHom Ω (fun _ ↦ Ω) g₁).comp eB.toAlgHom) := by convert eB.bijective; ext; rfl
  have hψ : Function.Bijective (AlgHom.pi fun g₂ : SepClosedPoints F H K ↦
      (Pi.evalAlgHom Ω (fun _ ↦ Ω) g₂).comp eH.toAlgHom) := by convert eH.bijective; ext; rfl
  refine eq_of_pi_bijective hχ hψ fun g₁ g₂ ↦ ?_
  have hcomm : (lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g₁).comp eB.toAlgHom)
      ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g₂).comp eH.toAlgHom) fun _ _ ↦ Commute.all _ _).comp
      eSep.toAlgHom = lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g₁).comp eB.toAlgHom) g₂.toAlgHom
        fun _ _ ↦ Commute.all _ _ := by
    apply ext'; intro u x
    change eB u g₁ * eH (1 ⊗ₜ[F] x) g₂ = eB u g₁ * g₂.toAlgHom x
    rw [sepClosedBaseChangeEquiv_tmul, one_mul]
  exact (AlgHom.congr_fun hcomm w₁).trans ((h g₁ g₂).trans (AlgHom.congr_fun hcomm w₂).symm)

/-- Continuous `1`-cocycle `σ ↦ c σ` attached to a `HopfGaloisTorsor` `T` and basepoint
`x₀ : T.carrier →ₐ[K] SeparableClosure K`, satisfying `actPoint T x₀ (c σ) = σ • x₀`. -/
noncomputable def HopfGaloisTorsor.cocycleOfPoint
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) :
    NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (SepClosedPoints F H K) := by classical
  let cfun (σ : AbsoluteGaloisGroup K) := (existsUnique_actPoint_eq T x₀ (σ • x₀)).choose
  have hcfun (σ) : actPoint T x₀ (cfun σ) = σ • x₀ :=
    (existsUnique_actPoint_eq T x₀ (σ • x₀)).choose_spec.1
  have huniq (σ g) (hg : actPoint T x₀ g = σ • x₀) : g = cfun σ :=
    (existsUnique_actPoint_eq T x₀ (σ • x₀)).choose_spec.2 g hg
  have hmul (σ τ) : cfun (σ * τ) = cfun σ * σ • cfun τ :=
    (huniq (σ * τ) _ (by rw [← actPoint_mul T, hcfun σ, ← smul_actPoint T, hcfun τ, mul_smul])).symm
  refine ⟨cfun, ?_, hmul⟩
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  let U := MulAction.stabilizer (AbsoluteGaloisGroup K) x₀
  have hUopen : IsOpen (U : Set (AbsoluteGaloisGroup K)) :=
    AlgHom.stabilizer_isOpen (K := K) (L := SeparableClosure K) x₀
  rw [continuous_discrete_rng]; intro g
  refine isOpen_iff_mem_nhds.mpr fun σ hσ ↦ Filter.mem_of_superset
    (((Homeomorph.mulLeft σ).isOpenMap _ hUopen).mem_nhds ⟨1, one_mem _, mul_one σ⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  have h1 : cfun u = 1 := (huniq u 1 (by rw [actPoint_one T]; exact hu.symm)).symm
  change cfun (σ * u) = g; rw [hmul, h1, smul_one, mul_one]; exact hσ

@[simp, grind =] theorem HopfGaloisTorsor.actPoint_cocycleOfPoint
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) (σ : AbsoluteGaloisGroup K) :
    actPoint T x₀ (cocycleOfPoint T x₀ σ) = σ • x₀ :=
  (existsUnique_actPoint_eq T x₀ (σ • x₀)).choose_spec.1

theorem HopfGaloisTorsor.cocycleOfPoint_eq_iff
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) (σ : AbsoluteGaloisGroup K)
    (g : SepClosedPoints F H K) : cocycleOfPoint T x₀ σ = g ↔ actPoint T x₀ g = σ • x₀ :=
  ⟨fun h ↦ h ▸ actPoint_cocycleOfPoint T x₀ σ,
   fun h ↦ ((existsUnique_actPoint_eq T x₀ (σ • x₀)).choose_spec.2 g h).symm⟩

theorem HopfGaloisTorsor.cocycleOfPoint_actPoint
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) (g : SepClosedPoints F H K) :
    cocycleOfPoint T (actPoint T x₀ g) = (cocycleOfPoint T x₀).twist g :=
  NonabelianH1.Cocycle.ext fun σ ↦ by
    rw [NonabelianH1.Cocycle.twist_apply, cocycleOfPoint_eq_iff T, actPoint_mul T, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel, one_mul, ← actPoint_mul T, actPoint_cocycleOfPoint T,
      smul_actPoint T]

theorem HopfGaloisTorsor.cocycleOfPoint_comp_equiv
    {T₁ T₂ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K}
    (e : HopfGaloisTorsorEquiv T₁ T₂) (x₀ : T₂.carrier →ₐ[K] SeparableClosure K) :
    cocycleOfPoint T₁ (x₀.comp e.toAlgEquiv.toAlgHom) = cocycleOfPoint T₂ x₀ :=
  NonabelianH1.Cocycle.ext fun σ ↦ by
    rw [cocycleOfPoint_eq_iff T₁, ← actPoint_comp_equiv, actPoint_cocycleOfPoint T₂]; rfl

open AlgebraicGeometry.HopfGaloisTorsor (actPoint actPoint_apply actPoint_one actPoint_mul
  smul_actPoint actPoint_comp_equiv nonempty_algHom_separableClosure existsUnique_actPoint_eq
  cocycleOfPoint actPoint_cocycleOfPoint cocycleOfPoint_eq_iff cocycleOfPoint_actPoint
  cocycleOfPoint_comp_equiv)

variable (F H K) in
private noncomputable def hopfTorsorClassToNonabelianH1 (α : HopfTorsorClass F H K) :
    NonabelianH1 (AbsoluteGaloisGroup K) (SepClosedPoints F H K) :=
  let T := (HopfTorsorClass.exists_rep α).choose
  NonabelianH1.mk (cocycleOfPoint T (nonempty_algHom_separableClosure T).some)

private theorem hopfTorsorClassToNonabelianH1_mk
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) :
    hopfTorsorClassToNonabelianH1 F H K (HopfTorsorClass.mk T) =
      NonabelianH1.mk (cocycleOfPoint T x₀) := by
  let T₀ := (HopfTorsorClass.exists_rep (HopfTorsorClass.mk T)).choose
  obtain ⟨e⟩ := HopfTorsorClass.mk_eq_mk_iff.mp
    (HopfTorsorClass.exists_rep (HopfTorsorClass.mk T)).choose_spec
  let x₁ := (nonempty_algHom_separableClosure T₀).some
  obtain ⟨g, hg, _⟩ := existsUnique_actPoint_eq T₀ x₁ (x₀.comp e.toAlgEquiv.toAlgHom)
  change NonabelianH1.mk (cocycleOfPoint T₀ x₁) = _
  rw [← cocycleOfPoint_comp_equiv (T₁ := T₀) e x₀, ← hg,
    cocycleOfPoint_actPoint T₀, NonabelianH1.mk_twist]

section DescendTorsor

variable (c : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (SepClosedPoints F H K))

private noncomputable def twistedFunAct (σ : AbsoluteGaloisGroup K)
    (f : SepClosedPoints F H K → SeparableClosure K) :
    SepClosedPoints F H K → SeparableClosure K := fun g ↦ σ (f (c σ⁻¹ * σ⁻¹ • g))

private noncomputable def twistedSubalgebra :
    Subalgebra K (SepClosedPoints F H K → SeparableClosure K) where
  carrier := { f | ∀ σ : AbsoluteGaloisGroup K, twistedFunAct c σ f = f }
  mul_mem' {f₁ f₂} hf₁ hf₂ σ := funext fun g ↦ by
    change σ (f₁ _ * f₂ _) = f₁ g * f₂ g; rw [map_mul]
    exact congrArg₂ (· * ·) (congrFun (hf₁ σ) g) (congrFun (hf₂ σ) g)
  one_mem' σ := funext fun _ ↦ by simp [twistedFunAct]
  add_mem' {f₁ f₂} hf₁ hf₂ σ := funext fun g ↦ by
    change σ (f₁ _ + f₂ _) = f₁ g + f₂ g; rw [map_add]
    exact congrArg₂ (· + ·) (congrFun (hf₁ σ) g) (congrFun (hf₂ σ) g)
  zero_mem' σ := funext fun _ ↦ by simp [twistedFunAct]
  algebraMap_mem' r σ := funext fun _ ↦ by simp [twistedFunAct, AlgEquiv.commutes]

private noncomputable def twistedBaseChangeHom :
    SeparableClosure K ⊗[K] twistedSubalgebra c →ₐ[SeparableClosure K]
      (SepClosedPoints F H K → SeparableClosure K) :=
  lift (Algebra.ofId _ _) (twistedSubalgebra c).val fun _ _ ↦ Commute.all _ _

private theorem galoisDescent_pi_bijective {L P : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Algebra L (SeparableClosure K)]
    [IsScalarTower K L (SeparableClosure K)] [Finite P]
    (A : Subalgebra K (P → SeparableClosure K))
    (ρ : Representation K Gal(L/K) (P → L))
    (hsemi : ∀ (τ : Gal(L/K)) (a : L) (f : P → L), ρ τ (fun p ↦ a * f p) = fun p ↦ (τ a) * ρ τ f p)
    (embL : A →ₗ[K] (P → L))
    (hembL_val : ∀ (f : A) (g : P), algebraMap L (SeparableClosure K) (embL f g) = f.1 g)
    (hembL_inv : ∀ (f : A) (τ : Gal(L/K)), ρ τ (embL f) = embL f)
    (hinv_mem : ∀ f : P → L, (∀ τ : Gal(L/K), ρ τ f = f) →
      (fun g ↦ algebraMap L (SeparableClosure K) (f g)) ∈ A) :
    Function.Bijective (lift (Algebra.ofId (SeparableClosure K) (P → SeparableClosure K))
      A.val fun _ _ ↦ Commute.all _ _) := by classical
  let Ω := SeparableClosure K; let _ : Module L (P → L) := Pi.module P (fun _ ↦ L) L
  have hsemi' (τ : Gal(L/K)) (a : L) (f : P → L) : ρ τ (a • f) = (τ • a) • ρ τ f := hsemi τ a f
  have hL_inj : Function.Injective (embL.liftBaseChange L) :=
    GaloisDescent.liftBaseChange_injective_of_invariant
      (fun _ _ h ↦ Subtype.ext (funext fun g ↦ by rw [← hembL_val, ← hembL_val, congrFun h g]))
      fun τ a f ↦ by rw [hsemi', hembL_inv]
  have hL_surj : Function.Surjective (embL.liftBaseChange L) := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← GaloisDescent.span_invariants_eq_top hsemi',
      Submodule.span_le]
    intro f hf
    let fA : A := ⟨fun g ↦ algebraMap L Ω (f g),
      hinv_mem f ((Representation.mem_invariants _ _).mp hf)⟩
    refine ⟨1 ⊗ₜ[K] fA, funext fun g ↦ (algebraMap L Ω).injective ?_⟩
    simpa only [LinearMap.liftBaseChange_tmul, one_smul] using hembL_val fA g
  let eL := LinearEquiv.ofBijective (embL.liftBaseChange L) ⟨hL_inj, hL_surj⟩
  let _ := Fintype.ofFinite P; let eΩ : Ω ⊗[K] A ≃ₗ[Ω] (P → Ω) :=
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange K L Ω Ω A).symm.trans
      (eL.baseChange L Ω (L ⊗[K] A) (P → L))).trans
      ((TensorProduct.piRight L Ω Ω (fun _ : P ↦ L)).trans
        (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid L Ω Ω))
  have heq : (lift (Algebra.ofId Ω (P → Ω)) A.val fun _ _ ↦ Commute.all _ _).toLinearMap =
      eΩ.toLinearMap := by
    apply LinearMap.restrictScalars_injective K; apply TensorProduct.ext'; intro a f
    refine funext fun g ↦ ?_
    change a * f.1 g = eΩ (a ⊗ₜ[K] f) g
    have hstep1 : (TensorProduct.AlgebraTensorModule.cancelBaseChange K L Ω Ω A).symm
        (a ⊗ₜ[K] f) = a ⊗ₜ[L] (1 ⊗ₜ[K] f) := rfl
    have hstep2 : (eL.baseChange L Ω (L ⊗[K] A) (P → L)) (a ⊗ₜ[L] (1 ⊗ₜ[K] f)) =
        a ⊗ₜ[L] (embL.liftBaseChange L (1 ⊗ₜ[K] f)) := rfl
    have hstep3 : ((TensorProduct.piRight L Ω Ω (fun _ : P ↦ L)).trans
        (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid L Ω Ω))
        (a ⊗ₜ[L] (embL.liftBaseChange L (1 ⊗ₜ[K] f))) g =
        algebraMap L Ω ((embL.liftBaseChange L (1 ⊗ₜ[K] f)) g) * a := by
      change (embL.liftBaseChange L (1 ⊗ₜ[K] f)) g • a = _; rw [Algebra.smul_def]
    have hval : algebraMap L Ω ((embL.liftBaseChange L (1 ⊗ₜ[K] f)) g) = f.1 g := by
      simpa only [LinearMap.liftBaseChange_tmul, one_smul] using hembL_val f g
    change a * f.1 g = ((TensorProduct.piRight L Ω Ω (fun _ : P ↦ L)).trans
        (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid L Ω Ω))
        ((eL.baseChange L Ω (L ⊗[K] A) (P → L))
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange K L Ω Ω A).symm (a ⊗ₜ[K] f))) g
    rw [hstep1, hstep2, hstep3, hval, mul_comm]
  rw [show ⇑(lift (Algebra.ofId Ω (P → Ω)) A.val fun _ _ ↦ Commute.all _ _) = ⇑eΩ from
    congrArg DFunLike.coe heq]
  exact eΩ.bijective

private theorem twistedBaseChangeHom_bijective :
    Function.Bijective (twistedBaseChangeHom c) := by
  let G := AbsoluteGaloisGroup K; let P := SepClosedPoints F H K; let Ω := SeparableClosure K
  let S : Set G := (c ⁻¹' {1}) ∩ ⋂ g : P, (MulAction.stabilizer G g : Set G)
  have hS_clopen : IsClopen S := ((isClopen_discrete {1}).preimage c.continuous).inter
    ⟨isClosed_iInter fun g ↦ (MulAction.stabilizer G g).isClosed_of_isOpen
        (SepClosedPoints.isOpen_stabilizer g),
      isOpen_iInter_of_finite fun g ↦ SepClosedPoints.isOpen_stabilizer g⟩
  obtain ⟨U, hUS⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hS_clopen
    ⟨by simp, Set.mem_iInter.mpr fun _ ↦ one_mem _⟩
  have hUc (u) (hu : u ∈ U) : c u = 1 := (hUS hu).1
  have hUfix (u) (hu : u ∈ U) (g : P) : u • g = g := Set.mem_iInter.mp (hUS hu).2 g
  let Hcl : ClosedSubgroup G := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let L : IntermediateField K Ω := IntermediateField.fixedField U.toSubgroup
  have _ : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp
    (by rw [InfiniteGalois.fixingSubgroup_fixedField Hcl]; exact U.isOpen)
  let qEquiv : G ⧸ U.toSubgroup ≃* Gal(L/K) := InfiniteGalois.normalAutEquivQuotient Hcl
  have hmemL (f : twistedSubalgebra c) (g : P) : f.1 g ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]; intro u hu
    have hfix := congrFun (f.2 u) g; change u (f.1 (c u⁻¹ * u⁻¹ • g)) = f.1 g at hfix
    rwa [hUc u⁻¹ (inv_mem hu), one_mul, hUfix u⁻¹ (inv_mem hu)] at hfix
  have hact_memL (σ : G) (f : P → L) (g : P) : σ (f (c σ⁻¹ * σ⁻¹ • g) : Ω) ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]; intro u hu
    let v := σ⁻¹ * u * σ; have hv : v ∈ U := U.isNormal'.conj_mem' u hu σ
    have h1 : σ (f (c σ⁻¹ * σ⁻¹ • g) : Ω) = (σ * v) (f (c (σ * v)⁻¹ * (σ * v)⁻¹ • g) : Ω) := by
      rw [mul_inv_rev, c.apply_mul, hUc v⁻¹ (inv_mem hv), one_mul, hUfix v⁻¹ (inv_mem hv),
        mul_smul, hUfix v⁻¹ (inv_mem hv), AlgEquiv.mul_apply]
      congr 1; exact ((IntermediateField.mem_fixedField_iff U.toSubgroup _).mp (f _).2 v hv).symm
    symm; refine h1.trans ?_
    rw [show σ * v = u * σ by dsimp only [v]; group, mul_inv_rev, c.apply_mul,
      hUc u⁻¹ (inv_mem hu), smul_one, mul_one, mul_smul, hUfix u⁻¹ (inv_mem hu), AlgEquiv.mul_apply]
  let ρG : G →* Module.End K (P → L) :=
    { toFun σ :=
        { toFun f g := ⟨σ (f (c σ⁻¹ * σ⁻¹ • g) : Ω), hact_memL σ f g⟩
          map_add' f₁ f₂ := funext fun g ↦ Subtype.ext (map_add σ _ _)
          map_smul' r f := funext fun g ↦ Subtype.ext <| by
            simpa only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul] using map_smul σ r _ }
      map_one' := LinearMap.ext fun f ↦ funext fun g ↦ Subtype.ext <| by
        change (1 : G) (f (c (1 : G)⁻¹ * (1 : G)⁻¹ • g) : Ω) = f g
        rw [inv_one, c.apply_one, one_smul, one_mul, AlgEquiv.one_apply]
      map_mul' σ₁ σ₂ := LinearMap.ext fun f ↦ funext fun g ↦ Subtype.ext <| by
        change σ₁ (σ₂ _) = _; simp [mul_inv_rev, c.apply_mul, mul_smul, smul_mul', mul_assoc] }
  have hU_ker (u : G) (hu : u ∈ U.toSubgroup) : ρG u = 1 :=
    LinearMap.ext fun f ↦ funext fun g ↦ Subtype.ext <| by
      change u (f (c u⁻¹ * u⁻¹ • g) : Ω) = f g
      rw [hUc u⁻¹ (inv_mem hu), one_mul, hUfix u⁻¹ (inv_mem hu)]
      exact (IntermediateField.mem_fixedField_iff U.toSubgroup _).mp (f g).2 u hu
  let ρ : Representation K Gal(L/K) (P → L) :=
    (QuotientGroup.lift U.toSubgroup ρG hU_ker).comp qEquiv.symm.toMonoidHom
  have hρ_coe (σ : G) (f : P → L) (g : P) :
      (ρ (qEquiv σ) f g : Ω) = σ (f (c σ⁻¹ * σ⁻¹ • g) : Ω) := by simp [ρ, ρG]
  let embL : twistedSubalgebra c →ₗ[K] (P → L) :=
    { toFun f g := ⟨f.1 g, hmemL f g⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine galoisDescent_pi_bijective (L := L) (twistedSubalgebra c) ρ ?_ embL (fun _ _ ↦ rfl) ?_ ?_
  · intro τ a f
    obtain ⟨q, rfl⟩ := qEquiv.surjective τ; refine QuotientGroup.induction_on q fun σ ↦ ?_
    exact funext fun g ↦ Subtype.ext <| by
      change (ρ (qEquiv σ) (fun p ↦ a * f p) g : Ω) =
        ((qEquiv σ a : L) : Ω) * (ρ (qEquiv σ) f g : Ω)
      rw [hρ_coe, hρ_coe, InfiniteGalois.normalAutEquivQuotient_apply,
        AlgEquiv.restrictNormalHom_apply]; exact map_mul σ (a : Ω) _
  · intro f τ
    obtain ⟨q, rfl⟩ := qEquiv.surjective τ; refine QuotientGroup.induction_on q fun σ ↦ ?_
    exact funext fun g ↦ Subtype.ext ((hρ_coe σ (embL f) g).trans (congrFun (f.2 σ) g))
  · intro f hf σ; exact funext fun g ↦ (hρ_coe σ f g).symm.trans
      (congrArg Subtype.val (congrFun (hf (qEquiv σ)) g))

private noncomputable def twistedBaseChangeEquiv :
    SeparableClosure K ⊗[K] twistedSubalgebra c ≃ₐ[SeparableClosure K]
      (SepClosedPoints F H K → SeparableClosure K) :=
  AlgEquiv.ofBijective (twistedBaseChangeHom c) (twistedBaseChangeHom_bijective c)

@[simp] private theorem twistedBaseChangeEquiv_tmul (a : SeparableClosure K)
    (f : twistedSubalgebra c) (g : SepClosedPoints F H K) :
    twistedBaseChangeEquiv c (a ⊗ₜ[K] f) g = a * f.1 g := rfl

private theorem twistedBaseChangeEquiv_galois (σ : AbsoluteGaloisGroup K)
    (u : SeparableClosure K ⊗[K] twistedSubalgebra c) (g : SepClosedPoints F H K) :
    twistedBaseChangeEquiv c (TensorProduct.map σ.toLinearMap LinearMap.id u) g =
      twistedFunAct c σ (twistedBaseChangeEquiv c u) g := by
  let Ω := SeparableClosure K; let lhs : Ω ⊗[K] twistedSubalgebra c →ₐ[K] Ω :=
    (((Pi.evalAlgHom Ω (fun _ ↦ Ω) g).comp (twistedBaseChangeEquiv c).toAlgHom).restrictScalars
      K).comp (map σ.toAlgHom (AlgHom.id K (twistedSubalgebra c)))
  let rhs : Ω ⊗[K] twistedSubalgebra c →ₐ[K] Ω := σ.toAlgHom.comp
    (((Pi.evalAlgHom Ω (fun _ ↦ Ω) (c σ⁻¹ * σ⁻¹ • g)).comp
      (twistedBaseChangeEquiv c).toAlgHom).restrictScalars K)
  suffices h : lhs = rhs from AlgHom.congr_fun h u; apply ext'; intro a f
  have hf := congrFun (f.2 σ) g; change σ (f.1 (c σ⁻¹ * σ⁻¹ • g)) = f.1 g at hf
  change σ a * f.1 g = σ (a * f.1 (c σ⁻¹ * σ⁻¹ • g)); rw [map_mul, hf]

private theorem evalPair_galois_twisted (σ : AbsoluteGaloisGroup K)
    (g₁ g₂ : SepClosedPoints F H K) (z : SeparableClosure K ⊗[K] (twistedSubalgebra c ⊗[F] H)) :
    lift ((Pi.evalAlgHom (SeparableClosure K) (fun _ ↦ SeparableClosure K) g₁).comp
      (twistedBaseChangeEquiv c).toAlgHom) g₂.toAlgHom (fun _ _ ↦ Commute.all _ _)
      ((Algebra.TensorProduct.assoc F K (SeparableClosure K) (SeparableClosure K)
        (twistedSubalgebra c) H).symm (TensorProduct.map σ.toLinearMap LinearMap.id z)) =
    σ (lift ((Pi.evalAlgHom (SeparableClosure K) (fun _ ↦ SeparableClosure K)
      (c σ⁻¹ * σ⁻¹ • g₁)).comp (twistedBaseChangeEquiv c).toAlgHom) (σ⁻¹ • g₂).toAlgHom
      (fun _ _ ↦ Commute.all _ _) ((Algebra.TensorProduct.assoc F K (SeparableClosure K)
        (SeparableClosure K) (twistedSubalgebra c) H).symm z)) := by
  let Ω := SeparableClosure K; let A := twistedSubalgebra c
  let ev (p₁ p₂ : SepClosedPoints F H K) : (Ω ⊗[K] A) ⊗[F] H →ₐ[Ω] Ω :=
    lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) p₁).comp (twistedBaseChangeEquiv c).toAlgHom)
      p₂.toAlgHom fun _ _ ↦ Commute.all _ _
  let aS := (Algebra.TensorProduct.assoc F K Ω Ω A H).symm.toAlgHom.restrictScalars K
  let lhs : Ω ⊗[K] (A ⊗[F] H) →ₐ[K] Ω :=
    ((ev g₁ g₂).restrictScalars K).comp (aS.comp (map σ.toAlgHom (AlgHom.id K (A ⊗[F] H))))
  let rhs : Ω ⊗[K] (A ⊗[F] H) →ₐ[K] Ω :=
    σ.toAlgHom.comp (((ev (c σ⁻¹ * σ⁻¹ • g₁) (σ⁻¹ • g₂)).restrictScalars K).comp aS)
  suffices h : lhs = rhs from AlgHom.congr_fun h z; apply ext'; intro a t
  induction t using TensorProduct.inductionOn with
  | tmul f x =>
    have hf := congrFun (f.2 σ) g₁; change σ (f.1 (c σ⁻¹ * σ⁻¹ • g₁)) = f.1 g₁ at hf
    simp only [lhs, rhs, ev, aS, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      AlgEquiv.coe_toAlgHom, map_tmul, AlgHom.id_apply, assoc_symm_tmul, lift_tmul,
      Pi.evalAlgHom_apply, map_mul]
    rw [twistedBaseChangeEquiv_tmul, twistedBaseChangeEquiv_tmul,
      SepClosedPoints.toAlgHom_smul_apply, map_mul, hf]
    change σ a * f.1 g₁ * g₂.toAlgHom x = σ a * f.1 g₁ * σ (σ.symm (g₂.toAlgHom x))
    rw [AlgEquiv.apply_symm_apply]
  | add _ _ ht₁ ht₂ => rw [TensorProduct.tmul_add, map_add, map_add, ht₁, ht₂]

private noncomputable def twistedTrivEquiv :
    SeparableClosure K ⊗[K] twistedSubalgebra c ≃ₐ[SeparableClosure K]
      SeparableClosure K ⊗[F] H :=
  (twistedBaseChangeEquiv c).trans (sepClosedBaseChangeEquiv F H K).symm

private noncomputable def twistedTrivInvH :
    (SeparableClosure K ⊗[F] H) ⊗[F] H ≃ₐ[SeparableClosure K]
      (SeparableClosure K ⊗[K] twistedSubalgebra c) ⊗[F] H :=
  AlgEquiv.ofRingEquiv
    (f := (congr ((twistedTrivEquiv c).symm.restrictScalars F)
      (AlgEquiv.refl : H ≃ₐ[F] H)).toRingEquiv) fun a ↦ by
    change (twistedTrivEquiv c).symm (algebraMap _ _ a) ⊗ₜ[F] 1 = algebraMap _ _ a ⊗ₜ[F] 1
    rw [(twistedTrivEquiv c).symm.commutes]

private noncomputable def twistedCoactBaseChange :
    SeparableClosure K ⊗[K] twistedSubalgebra c →ₐ[SeparableClosure K]
      SeparableClosure K ⊗[K] (twistedSubalgebra c ⊗[F] H) :=
  (Algebra.TensorProduct.assoc F K (SeparableClosure K) (SeparableClosure K)
    (twistedSubalgebra c) H).toAlgHom.comp
    ((twistedTrivInvH c).toAlgHom.comp
      ((baseChangeCoact (SeparableClosure K)
          (fun r : F ↦ (coinvariants F H H).algebraMap_mem r)).comp
        (twistedTrivEquiv c).toAlgHom))

private theorem evalPair_twistedCoactBaseChange
    (u : SeparableClosure K ⊗[K] twistedSubalgebra c) (g₁ g₂ : SepClosedPoints F H K) :
    lift ((Pi.evalAlgHom (SeparableClosure K) (fun _ ↦ SeparableClosure K) g₁).comp
      (twistedBaseChangeEquiv c).toAlgHom) g₂.toAlgHom (fun _ _ ↦ Commute.all _ _)
      ((Algebra.TensorProduct.assoc F K (SeparableClosure K) (SeparableClosure K)
        (twistedSubalgebra c) H).symm (twistedCoactBaseChange c u)) =
    twistedBaseChangeEquiv c u (g₁ * g₂) := by
  let Ω := SeparableClosure K; let A := twistedSubalgebra c
  let eFun := twistedBaseChangeEquiv c; let eH := sepClosedBaseChangeEquiv F H K
  let hF : ∀ r : F, algebraMap F H r ∈ coinvariants F H H :=
    fun r ↦ (coinvariants F H H).algebraMap_mem r
  let evalPair : (Ω ⊗[K] A) ⊗[F] H →ₐ[Ω] Ω :=
    lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g₁).comp eFun.toAlgHom) g₂.toAlgHom fun _ _ ↦ Commute.all _ _
  have hstep : evalPair.comp ((twistedTrivInvH c).toAlgHom.comp (baseChangeCoact Ω hF)) =
      (Pi.evalAlgHom Ω (fun _ ↦ Ω) (g₁ * g₂)).comp eH.toAlgHom := by
    apply ext'; intro a x
    change evalPair ((twistedTrivInvH c).toAlgHom (baseChangeCoact Ω hF (a ⊗ₜ[F] x))) =
      eH (a ⊗ₜ[F] x) (g₁ * g₂)
    rw [baseChangeCoact_tmul, sepClosedBaseChangeEquiv_tmul, SepClosedPoints.toAlgHom_mul]
    have hcomul : (evalPair.restrictScalars F).comp
        ((((twistedTrivInvH c).toAlgHom.comp
          (Algebra.TensorProduct.assoc F F Ω Ω H H).symm.toAlgHom).restrictScalars F).comp
          (includeRight : H ⊗[F] H →ₐ[F] Ω ⊗[F] (H ⊗[F] H))) =
        lift g₁.toAlgHom g₂.toAlgHom fun _ _ ↦ Commute.all _ _ := by
      apply ext'; intro h₁ h₂
      have h1 : eFun ((twistedTrivEquiv c).symm (1 ⊗ₜ[F] h₁)) = eH (1 ⊗ₜ[F] h₁) := by
        change eFun (eFun.symm (eH (1 ⊗ₜ[F] h₁))) = _; rw [AlgEquiv.apply_symm_apply]
      change eFun ((twistedTrivEquiv c).symm (1 ⊗ₜ[F] h₁)) g₁ * g₂.toAlgHom h₂ =
        g₁.toAlgHom h₁ * g₂.toAlgHom h₂
      rw [h1, sepClosedBaseChangeEquiv_tmul, one_mul]
    have hmul : a ⊗ₜ[F] Coalgebra.comul (R := F) x = algebraMap Ω (Ω ⊗[F] (H ⊗[F] H)) a *
        includeRight (Coalgebra.comul (R := F) x) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    change evalPair ((twistedTrivInvH c).toAlgHom ((Algebra.TensorProduct.assoc F F Ω Ω H H).symm
      (a ⊗ₜ[F] Coalgebra.comul (R := F) x))) = _
    rw [hmul, map_mul, map_mul, map_mul, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
    exact congrArg (a * ·) (AlgHom.congr_fun hcomul (Coalgebra.comul (R := F) x))
  have h1 : (Algebra.TensorProduct.assoc F K Ω Ω A H).symm (twistedCoactBaseChange c u) =
      (twistedTrivInvH c).toAlgHom (baseChangeCoact Ω hF (twistedTrivEquiv c u)) :=
    (Algebra.TensorProduct.assoc F K Ω Ω A H).symm_apply_apply _
  have h3 : evalPair ((twistedTrivInvH c).toAlgHom (baseChangeCoact Ω hF (twistedTrivEquiv c u))) =
      eH (twistedTrivEquiv c u) (g₁ * g₂) := AlgHom.congr_fun hstep (twistedTrivEquiv c u)
  exact (congrArg evalPair h1).trans (h3.trans (congrFun (eH.apply_symm_apply (eFun u)) _))

private theorem twistedCoactBaseChange_galois (σ : AbsoluteGaloisGroup K)
    (u : SeparableClosure K ⊗[K] twistedSubalgebra c) :
    twistedCoactBaseChange c (TensorProduct.map σ.toLinearMap LinearMap.id u) =
      TensorProduct.map σ.toLinearMap LinearMap.id (twistedCoactBaseChange c u) :=
  (Algebra.TensorProduct.assoc F K (SeparableClosure K) (SeparableClosure K)
    (twistedSubalgebra c) H).symm.injective <|
    tensor_eq_of_evalPair_eq (twistedBaseChangeEquiv c) fun g₁ g₂ ↦ by
      have hgal := evalPair_galois_twisted c σ g₁ g₂ (twistedCoactBaseChange c u)
      refine (evalPair_twistedCoactBaseChange c _ g₁ g₂).trans <|
        (twistedBaseChangeEquiv_galois c σ u (g₁ * g₂)).trans <| ?_
      refine (show σ (twistedBaseChangeEquiv c u (c σ⁻¹ * σ⁻¹ • (g₁ * g₂))) =
        σ (twistedBaseChangeEquiv c u ((c σ⁻¹ * σ⁻¹ • g₁) * σ⁻¹ • g₂)) by
          rw [smul_mul', mul_assoc]).trans ?_
      exact (congrArg σ (evalPair_twistedCoactBaseChange c u _ _).symm).trans hgal.symm

private noncomputable def twistedCoact : twistedSubalgebra c →ₐ[K] twistedSubalgebra c ⊗[F] H :=
  (twistedCoactBaseChange c).galoisDescend (twistedCoactBaseChange_galois c)

@[instance_reducible]
private noncomputable def twistedComoduleAlgebra : ComoduleAlgebra F H (twistedSubalgebra c) := by
  let Ω := SeparableClosure K; let A := twistedSubalgebra c
  let eTriv := twistedTrivEquiv c; let eTrivInvH := twistedTrivInvH c
  let _ : ComoduleAlgebra F H (Ω ⊗[F] H) :=
    baseChange Ω fun r : F ↦ (coinvariants F H H).algebraMap_mem r
  let assocInv := Algebra.TensorProduct.assoc F K Ω Ω A H
  let ι : A →ₗ[F] Ω ⊗[F] H := ((eTriv.toAlgHom.restrictScalars F).comp
    ((includeRight : A →ₐ[K] Ω ⊗[K] A).restrictScalars F)).toLinearMap
  have hcomm (a : A) : coact (R := F) (C := H) (ι a) = ι.rTensor H (twistedCoact c a) := by
    apply eTrivInvH.injective
    have hrhs : (eTrivInvH.toAlgHom.restrictScalars F).toLinearMap.comp (ι.rTensor H) =
        (assocInv.symm.toAlgHom.restrictScalars F).toLinearMap.comp
          ((includeRight : A ⊗[F] H →ₐ[K] Ω ⊗[K] (A ⊗[F] H)).restrictScalars F).toLinearMap := by
      apply TensorProduct.ext'; intro b x
      change eTriv.symm (eTriv (1 ⊗ₜ[K] b)) ⊗ₜ[F] x = (1 ⊗ₜ[K] b) ⊗ₜ[F] x
      rw [AlgEquiv.symm_apply_apply]
    have h1 : eTrivInvH (ι.rTensor H (twistedCoact c a)) =
        assocInv.symm (1 ⊗ₜ[K] twistedCoact c a) := LinearMap.congr_fun hrhs (twistedCoact c a)
    rw [h1, twistedCoact,
      (twistedCoactBaseChange c).one_tmul_galoisDescend (twistedCoactBaseChange_galois c) a]
    exact (assocInv.symm_apply_apply _).symm
  have _ : Module.Free K A := Module.Free.of_divisionRing K A
  exact comoduleAlgebraOfInjective ι
    (eTriv.injective.comp (includeRight_injective (algebraMap K Ω).injective))
    ((twistedCoact c).restrictScalars F) hcomm

omit [IsSmoothFinite F H] in
private lemma twistedTorsor_galois_bijective_of_equiv {A : Type u} [CommRing A] [Algebra F A]
    [Algebra K A] [IsScalarTower F K A] [ComoduleAlgebra F H A]
    (hK : ∀ r : K, algebraMap K A r ∈ coinvariants F H A)
    (eTriv : SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K] SeparableClosure K ⊗[F] H)
    (eTrivInvH : (SeparableClosure K ⊗[F] H) ⊗[F] H ≃ₐ[SeparableClosure K]
      (SeparableClosure K ⊗[K] A) ⊗[F] H)
    (heTrivInvH : ∀ (z : SeparableClosure K ⊗[F] H) (h : H),
      eTrivInvH (z ⊗ₜ[F] h) = eTriv.symm z ⊗ₜ[F] h)
    (hcoact_eq : ∀ u : SeparableClosure K ⊗[K] A, baseChangeCoact (SeparableClosure K) hK u =
      eTrivInvH (baseChangeCoact (SeparableClosure K)
        (fun r : F ↦ (coinvariants F H H).algebraMap_mem r) (eTriv u))) :
    Function.Bijective (galoisMap K hK) := by
  let Ω := SeparableClosure K; let hF : ∀ r : F, algebraMap F H r ∈ coinvariants F H H :=
    fun r ↦ (coinvariants F H H).algebraMap_mem r
  have _ : Module.Free K A := Module.Free.of_divisionRing K A
  rw [← galoisMap_baseChange_bijective_iff Ω hK]
  let _ : ComoduleAlgebra F H (Ω ⊗[F] H) := baseChange Ω hF
  let _ : ComoduleAlgebra F H (Ω ⊗[K] A) := baseChange Ω hK; let eSq := congr eTriv eTriv
  have hdiag_hom : (eTrivInvH.symm.toAlgHom.restrictScalars Ω).comp
      ((galoisMap Ω (algebraMap_mem_coinvariants_baseChange hK)).restrictScalars Ω) =
      ((galoisMap Ω (algebraMap_mem_coinvariants_baseChange hF)).restrictScalars Ω).comp
        eSq.toAlgHom := by
    apply Algebra.TensorProduct.ext'; intro u v
    have hleft : eTrivInvH.symm (u ⊗ₜ[F] (1 : H)) = eTriv u ⊗ₜ[F] (1 : H) :=
      eTrivInvH.injective <| by rw [eTrivInvH.apply_symm_apply, heTrivInvH, eTriv.symm_apply_apply]
    change eTrivInvH.symm (galoisMap Ω (algebraMap_mem_coinvariants_baseChange hK) (u ⊗ₜ[Ω] v)) =
      galoisMap Ω (algebraMap_mem_coinvariants_baseChange hF) (eTriv u ⊗ₜ[Ω] eTriv v)
    rw [galoisMap_tmul, galoisMap_tmul, coact_baseChange, coact_baseChange, hcoact_eq, map_mul,
      hleft, eTrivInvH.symm_apply_apply]
  exact (EquivLike.comp_bijective _ eTrivInvH.symm).mp <| by
    rw [show ⇑eTrivInvH.symm ∘ ⇑(galoisMap Ω (algebraMap_mem_coinvariants_baseChange hK)) =
      ⇑(galoisMap Ω (algebraMap_mem_coinvariants_baseChange hF)) ∘ ⇑eSq from
      funext fun w ↦ AlgHom.congr_fun hdiag_hom w]
    exact (galoisMap_baseChange_self_bijective (R := F) (H := H) Ω).comp eSq.bijective

private noncomputable def twistedTorsor : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K :=
  { carrier := twistedSubalgebra c, comoduleAlgebra := twistedComoduleAlgebra c
    isHopfGaloisOver := by
      let Ω := SeparableClosure K; let A := twistedSubalgebra c
      let assocInv := Algebra.TensorProduct.assoc F K Ω Ω A H
      let _ : ComoduleAlgebra F H A := twistedComoduleAlgebra c
      have _ : Nontrivial A := ⟨1, 0, fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 1)⟩
      have _ : Module.Free K A := Module.Free.of_divisionRing K A
      have hK (r : K) : algebraMap K A r ∈ coinvariants F H A := by
        rw [mem_coinvariants]; exact ((twistedCoact c).commutes r).trans
          (by simp [Algebra.TensorProduct.algebraMap_apply, A])
      refine ⟨inferInstance, hK,
        twistedTorsor_galois_bijective_of_equiv hK (twistedTrivEquiv c) (twistedTrivInvH c)
          (fun _ _ ↦ rfl) fun u ↦ ?_⟩
      have hbase : baseChangeCoact Ω hK =
          assocInv.symm.toAlgHom.comp (map (AlgHom.id Ω Ω) (twistedCoact c)) := by
        apply ext'; intro a b
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseChangeCoact_tmul, map_tmul,
          AlgHom.id_apply]; rfl
      rw [AlgHom.congr_fun hbase u, AlgHom.comp_apply, twistedCoact,
        AlgHom.congr_fun ((twistedCoactBaseChange c).map_galoisDescend
          (twistedCoactBaseChange_galois c)) u]
      exact assocInv.symm_apply_apply _ }

private theorem hopfTorsorClassToNonabelianH1_surjective :
    Function.Surjective (hopfTorsorClassToNonabelianH1 F H K) := by
  intro cls; induction cls using NonabelianH1.induction_on with | mk c =>
  let Ω := SeparableClosure K; let A := twistedSubalgebra c; let T := twistedTorsor c
  let eFun := twistedBaseChangeEquiv c; let assocInv := Algebra.TensorProduct.assoc F K Ω Ω A H
  let ev (g : SepClosedPoints F H K) : T.carrier →ₐ[K] Ω :=
    (Pi.evalAlgHom K (fun _ ↦ Ω) g).comp A.val
  have hact (g) : actPoint T (ev 1) g = ev g := AlgHom.ext fun a ↦ by
    have h1 := evalPair_twistedCoactBaseChange c (1 ⊗ₜ[K] a) 1 g
    rw [← (twistedCoactBaseChange c).one_tmul_galoisDescend (twistedCoactBaseChange_galois c) a]
      at h1
    have hlhs : ((lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) 1).comp eFun.toAlgHom) g.toAlgHom
        fun _ _ ↦ Commute.all _ _).restrictScalars F).comp
        ((assocInv.symm.toAlgHom.restrictScalars F).comp
          ((includeRight : A ⊗[F] H →ₐ[K] Ω ⊗[K] (A ⊗[F] H)).restrictScalars F)) =
        lift ((ev 1).restrictScalars F) g.toAlgHom fun _ _ ↦ Commute.all _ _ := by
      apply ext'; intro b x; change 1 * b.1 1 * g.toAlgHom x = b.1 1 * g.toAlgHom x; rw [one_mul]
    exact (actPoint_apply T (ev 1) g a).trans <|
      (AlgHom.congr_fun hlhs (twistedCoact c a)).symm.trans <|
      h1.trans (by change 1 * a.1 (1 * g) = a.1 g; rw [one_mul, one_mul])
  have hcoc : cocycleOfPoint T (ev 1) = c := NonabelianH1.Cocycle.ext fun σ ↦ by
    rw [cocycleOfPoint_eq_iff T, hact]; refine AlgHom.ext fun a ↦ ?_
    have hfix := congrFun (a.2 σ) (c σ)
    have hcancel : c σ⁻¹ * σ⁻¹ • c σ = 1 := by rw [← c.apply_mul, inv_mul_cancel, c.apply_one]
    change σ (a.1 (c σ⁻¹ * σ⁻¹ • c σ)) = a.1 (c σ) at hfix
    rw [hcancel] at hfix; exact hfix.symm
  exact ⟨HopfTorsorClass.mk T, by rw [hopfTorsorClassToNonabelianH1_mk T (ev 1), hcoc]⟩

private noncomputable def torsorBaseChangeEquiv
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) :
    SeparableClosure K ⊗[K] T.carrier ≃ₐ[SeparableClosure K]
      (SepClosedPoints F H K → SeparableClosure K) := by
  let Ω := SeparableClosure K; have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  have : Algebra.Etale K T.carrier := T.isHopfGaloisOver.etale
  let liftPt (g : SepClosedPoints F H K) : Ω ⊗[K] T.carrier →ₐ[Ω] Ω :=
    lift (AlgHom.id Ω Ω) (actPoint T x₀ g) fun _ _ ↦ Commute.all _ _
  have hbij : Function.Bijective liftPt :=
    ⟨fun g₁ g₂ h ↦ (existsUnique_actPoint_eq T x₀ (actPoint T x₀ g₂)).unique
        (AlgHom.ext fun a ↦ by
          have ha := AlgHom.congr_fun h (1 ⊗ₜ[K] a)
          simpa only [liftPt, lift_tmul, AlgHom.id_apply, one_mul] using ha) rfl,
     fun φ ↦ by
      obtain ⟨g, hg, _⟩ := existsUnique_actPoint_eq T x₀ ((φ.restrictScalars K).comp includeRight)
      refine ⟨g, ?_⟩; apply ext'; intro a b
      rw [show a ⊗ₜ[K] b = a • ((1 : Ω) ⊗ₜ[K] b) by simp [TensorProduct.smul_tmul'], map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, lift_tmul, AlgHom.id_apply, one_mul, hg]; rfl⟩
  have hle : Module.finrank Ω (Ω ⊗[K] T.carrier) ≤ Nat.card (Ω ⊗[K] T.carrier →ₐ[Ω] Ω) := by
    rw [Module.finrank_baseChange, ← Nat.card_congr (AlgHom.liftEquiv K Ω T.carrier Ω),
      TauCeti.Algebra.Etale.card_algHom_eq_finrank K T.carrier Ω]
  exact (AlgEquiv.ofBijective (AlgHom.pi fun χ : Ω ⊗[K] T.carrier →ₐ[Ω] Ω ↦ χ)
    (TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card hle)).trans
    (AlgEquiv.piCongrLeft' Ω (fun _ ↦ Ω) (Equiv.ofBijective liftPt hbij).symm)

private theorem torsorBaseChangeEquiv_tmul (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) (a : SeparableClosure K) (b : T.carrier)
    (g : SepClosedPoints F H K) :
    torsorBaseChangeEquiv T x₀ (a ⊗ₜ[K] b) g = a * actPoint T x₀ g b := by
  change (lift (AlgHom.id (SeparableClosure K) (SeparableClosure K)) (actPoint T x₀ g)
    fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[K] b) = _; simp

private theorem torsorBaseChangeEquiv_galois (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) (σ : AbsoluteGaloisGroup K)
    (u : SeparableClosure K ⊗[K] T.carrier) (g : SepClosedPoints F H K) :
    torsorBaseChangeEquiv T x₀ (TensorProduct.map σ.toLinearMap LinearMap.id u) g =
      twistedFunAct (cocycleOfPoint T x₀) σ (torsorBaseChangeEquiv T x₀ u) g := by
  let Ω := SeparableClosure K; let c := cocycleOfPoint T x₀
  let lhs : Ω ⊗[K] T.carrier →ₐ[K] Ω := ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g).comp
    (torsorBaseChangeEquiv T x₀).toAlgHom |>.restrictScalars K).comp
    (map σ.toAlgHom (AlgHom.id K T.carrier))
  let rhs : Ω ⊗[K] T.carrier →ₐ[K] Ω := σ.toAlgHom.comp (((Pi.evalAlgHom Ω (fun _ ↦ Ω)
    (c σ⁻¹ * σ⁻¹ • g)).comp (torsorBaseChangeEquiv T x₀).toAlgHom).restrictScalars K)
  suffices h : lhs = rhs from AlgHom.congr_fun h u; apply ext'; intro a b
  change torsorBaseChangeEquiv T x₀ (σ a ⊗ₜ[K] b) g =
    σ (torsorBaseChangeEquiv T x₀ (a ⊗ₜ[K] b) (c σ⁻¹ * σ⁻¹ • g))
  rw [torsorBaseChangeEquiv_tmul, torsorBaseChangeEquiv_tmul, map_mul]; congr 1; symm
  change (σ • actPoint T x₀ (c σ⁻¹ * σ⁻¹ • g)) b = actPoint T x₀ g b
  rw [smul_actPoint T, ← actPoint_cocycleOfPoint T x₀ σ, actPoint_mul T, smul_mul',
    smul_inv_smul, ← mul_assoc, ← c.apply_mul, mul_inv_cancel, c.apply_one, one_mul]

private theorem hopfTorsorClassToNonabelianH1_injective :
    Function.Injective (hopfTorsorClassToNonabelianH1 F H K) := by
  intro α₁ α₂ h
  obtain ⟨T₁, rfl⟩ := HopfTorsorClass.exists_rep α₁
  obtain ⟨T₂, rfl⟩ := HopfTorsorClass.exists_rep α₂
  let x₁₀ := (nonempty_algHom_separableClosure T₁).some
  let x₂ := (nonempty_algHom_separableClosure T₂).some
  rw [hopfTorsorClassToNonabelianH1_mk T₁ x₁₀, hopfTorsorClassToNonabelianH1_mk T₂ x₂,
    NonabelianH1.mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h; let x₁ := actPoint T₁ x₁₀ g
  have hcoc : cocycleOfPoint T₁ x₁ = cocycleOfPoint T₂ x₂ := NonabelianH1.Cocycle.ext fun σ ↦ by
    rw [cocycleOfPoint_actPoint T₁, NonabelianH1.Cocycle.twist_apply, ← hg σ]
  let Ω := SeparableClosure K; let e₁ := torsorBaseChangeEquiv T₁ x₁
  let e₂ := torsorBaseChangeEquiv T₂ x₂
  let e : Ω ⊗[K] T₁.carrier ≃ₐ[Ω] Ω ⊗[K] T₂.carrier := e₁.trans e₂.symm
  have heq (σ : AbsoluteGaloisGroup K) (u : Ω ⊗[K] T₁.carrier) :
      e (TensorProduct.map σ.toLinearMap LinearMap.id u) =
        TensorProduct.map σ.toLinearMap LinearMap.id (e u) := e₂.injective <| funext fun p ↦ by
    have hl : e₂ (e (TensorProduct.map σ.toLinearMap LinearMap.id u)) p =
        e₁ (TensorProduct.map σ.toLinearMap LinearMap.id u) p :=
      congrFun (e₂.apply_symm_apply _) p
    rw [hl, torsorBaseChangeEquiv_galois, torsorBaseChangeEquiv_galois, hcoc]
    change twistedFunAct (cocycleOfPoint T₂ x₂) σ (e₁ u) p = _
    rw [← AlgEquiv.apply_symm_apply e₂ (e₁ u)]; rfl
  have heq' (σ : AbsoluteGaloisGroup K) (v : Ω ⊗[K] T₂.carrier) :
      e.symm (TensorProduct.map σ.toLinearMap LinearMap.id v) =
        TensorProduct.map σ.toLinearMap LinearMap.id (e.symm v) := e.injective <| by
    rw [AlgEquiv.apply_symm_apply, heq, AlgEquiv.apply_symm_apply]
  let φ := e.toAlgHom.galoisDescend heq; let ψ := e.symm.toAlgHom.galoisDescend heq'
  have hψφ : ψ.comp φ = AlgHom.id K T₁.carrier := AlgHom.ext fun a ↦
    includeRight_injective (algebraMap K Ω).injective <| by
      change (1 : Ω) ⊗ₜ[K] ψ (φ a) = 1 ⊗ₜ[K] a
      rw [e.symm.toAlgHom.one_tmul_galoisDescend heq', e.toAlgHom.one_tmul_galoisDescend heq]
      exact e.symm_apply_apply _
  have hφψ : φ.comp ψ = AlgHom.id K T₂.carrier := AlgHom.ext fun b ↦
    includeRight_injective (algebraMap K Ω).injective <| by
      change (1 : Ω) ⊗ₜ[K] φ (ψ b) = 1 ⊗ₜ[K] b
      rw [e.toAlgHom.one_tmul_galoisDescend heq, e.symm.toAlgHom.one_tmul_galoisDescend heq']
      exact e.apply_symm_apply _
  let eφ : T₁.carrier ≃ₐ[K] T₂.carrier := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have hφ_ev (a : T₁.carrier) (p : SepClosedPoints F H K) :
      actPoint T₂ x₂ p (eφ a) = actPoint T₁ x₁ p a := by
    have h1 := congrFun (congrArg e₂ (e.toAlgHom.one_tmul_galoisDescend heq a)) p
    rw [torsorBaseChangeEquiv_tmul, one_mul] at h1
    exact h1.trans (by change e₂ (e₂.symm (e₁ (1 ⊗ₜ[K] a))) p = _
                       rw [AlgEquiv.apply_symm_apply, torsorBaseChangeEquiv_tmul, one_mul])
  refine HopfTorsorClass.mk_eq_mk_iff.mpr ⟨{ toAlgEquiv := eφ, map_coact' := fun a ↦ ?_ }⟩
  let assoc₂ := Algebra.TensorProduct.assoc F K Ω Ω T₂.carrier H
  apply includeRight_injective (R := K) (A := Ω) (algebraMap K Ω).injective
  apply assoc₂.symm.injective; refine tensor_eq_of_evalPair_eq e₂ fun g₁ g₂ ↦ ?_
  have heval : ((lift ((Pi.evalAlgHom Ω (fun _ ↦ Ω) g₁).comp e₂.toAlgHom) g₂.toAlgHom
      fun _ _ ↦ Commute.all _ _).restrictScalars F).comp
      ((assoc₂.symm.toAlgHom.restrictScalars F).comp
        ((includeRight : T₂.carrier ⊗[F] H →ₐ[K] Ω ⊗[K] (T₂.carrier ⊗[F] H)).restrictScalars F)) =
      lift ((actPoint T₂ x₂ g₁).restrictScalars F) g₂.toAlgHom fun _ _ ↦ Commute.all _ _ := by
    apply ext'; intro b x
    change e₂ (1 ⊗ₜ[K] b) g₁ * g₂.toAlgHom x = actPoint T₂ x₂ g₁ b * g₂.toAlgHom x
    rw [torsorBaseChangeEquiv_tmul, one_mul]
  have hrhs : (lift ((actPoint T₂ x₂ g₁).restrictScalars F) g₂.toAlgHom
      fun _ _ ↦ Commute.all _ _).comp (map (eφ.toAlgHom.restrictScalars F) (AlgHom.id F H)) =
      lift ((actPoint T₁ x₁ g₁).restrictScalars F) g₂.toAlgHom fun _ _ ↦ Commute.all _ _ := by
    apply ext'; intro b h
    change actPoint T₂ x₂ g₁ (eφ b) * g₂.toAlgHom h = actPoint T₁ x₁ g₁ b * g₂.toAlgHom h
    rw [hφ_ev b g₁]
  have h1 := AlgHom.congr_fun heval (coact (R := F) (C := H) (eφ a))
  have h2 := AlgHom.congr_fun heval
    (map (eφ.toAlgHom.restrictScalars F) (AlgHom.id F H) (coact (R := F) (C := H) a))
  refine h1.trans <| (actPoint_apply T₂ (actPoint T₂ x₂ g₁) g₂ (eφ a)).symm.trans <| ?_
  rw [actPoint_mul T₂, hφ_ev a (g₁ * g₂), ← actPoint_mul T₁, actPoint_apply T₁]
  exact (AlgHom.congr_fun hrhs (coact (R := F) (C := H) a)).symm.trans h2.symm

end DescendTorsor

variable (F H K) in
/-- **Galois descent classification of smooth finite Hopf–Galois torsors**: canonical pointed
bijection `HopfTorsorClass F H K ≃ NonabelianH1 (AbsoluteGaloisGroup K) (SepClosedPoints F H K)`. -/
noncomputable def hopfTorsorClassEquivNonabelianH1 :
    HopfTorsorClass F H K ≃ NonabelianH1 (AbsoluteGaloisGroup K) (SepClosedPoints F H K) :=
  Equiv.ofBijective (hopfTorsorClassToNonabelianH1 F H K)
    ⟨hopfTorsorClassToNonabelianH1_injective, hopfTorsorClassToNonabelianH1_surjective⟩

theorem hopfTorsorClassEquivNonabelianH1_mk
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) :
    hopfTorsorClassEquivNonabelianH1 F H K (HopfTorsorClass.mk T) =
      NonabelianH1.mk (cocycleOfPoint T x₀) := hopfTorsorClassToNonabelianH1_mk T x₀

@[simp, grind =] theorem hopfTorsorClassEquivNonabelianH1_one :
    hopfTorsorClassEquivNonabelianH1 F H K 1 = 1 := by
  obtain ⟨ε⟩ := HopfTorsorClass.mk_eq_one_iff_nonempty_algHom.mp
    (rfl : HopfTorsorClass.mk (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.trivial F H K) = 1)
  let x₀ := (Algebra.ofId K (SeparableClosure K)).comp ε
  rw [HopfTorsorClass.one_def, hopfTorsorClassEquivNonabelianH1_mk _ x₀, NonabelianH1.one_def]
  congr 1; refine NonabelianH1.Cocycle.ext fun σ ↦ ?_
  rw [NonabelianH1.Cocycle.one_apply, cocycleOfPoint_eq_iff, actPoint_one]
  exact AlgHom.ext fun _ ↦ by simp [x₀, AlgEquiv.commutes]

@[simp, grind =] theorem hopfTorsorClassEquivNonabelianH1_symm_one :
    (hopfTorsorClassEquivNonabelianH1 F H K).symm 1 = 1 := by
  apply (hopfTorsorClassEquivNonabelianH1 F H K).injective; simp

omit [IsSmoothFinite F H] in
/-- Compatibility of `TauCeti.absoluteGaloisGroupMap` and `HopfAlgebra.sepClosedPointsMapValue`. -/
theorem sepClosedPointsMapValue_absoluteGaloisGroupMap_smul {L : Type u} [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K (SeparableClosure L)]
    (σs : SeparableClosure K →ₐ[K] SeparableClosure L) (τ : AbsoluteGaloisGroup L)
    (g : SepClosedPoints F H K) :
    sepClosedPointsMapValue (H₁ := H) (σs.restrictScalars F) (absoluteGaloisGroupMap σs τ • g) =
      τ • sepClosedPointsMapValue (H₁ := H) (σs.restrictScalars F) g :=
  SepClosedPoints.ext fun x ↦ by
    simp only [toAlgHom_sepClosedPointsMapValue, SepClosedPoints.toAlgHom_smul_apply,
      AlgHom.comp_apply, AlgHom.coe_restrictScalars']
    exact absoluteGaloisGroupMap_commutes σs τ (g.toAlgHom x)

private theorem cocycleOfPoint_baseChangeOfAlgebra {L : Type u} [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [IsScalarTower F K (SeparableClosure L)]
    (σs : SeparableClosure K →ₐ[K] SeparableClosure L)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K)
    (x₀ : T.carrier →ₐ[K] SeparableClosure K) :
    cocycleOfPoint (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T)
      (lift (Algebra.ofId L (SeparableClosure L)) (σs.comp x₀) fun _ _ ↦ Commute.all _ _) =
    (cocycleOfPoint T x₀).map (absoluteGaloisGroupMap σs)
      (sepClosedPointsMapValue (H₁ := H) (σs.restrictScalars F))
      (sepClosedPointsMapValue_absoluteGaloisGroupMap_smul σs) :=
  NonabelianH1.Cocycle.ext fun τ ↦ by
  let x₀L : L ⊗[K] T.carrier →ₐ[L] SeparableClosure L :=
    lift (Algebra.ofId L (SeparableClosure L)) (σs.comp x₀) fun _ _ ↦ Commute.all _ _
  let gτ := sepClosedPointsMapValue (H₁ := H) (σs.restrictScalars F)
    (cocycleOfPoint T x₀ (absoluteGaloisGroupMap σs τ))
  rw [NonabelianH1.Cocycle.map_apply]
  refine (cocycleOfPoint_eq_iff
    (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T) x₀L τ gτ).mpr ?_
  have heq : (actPoint
      (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T) x₀L gτ :
      L ⊗[K] T.carrier →ₐ[L] SeparableClosure L) = τ • x₀L := by
    apply ext'; intro l a
    have hstep : (lift (x₀L.restrictScalars F) gτ.toAlgHom
          fun _ _ ↦ Commute.all _ _).toLinearMap.comp
        (((TensorProduct.mk K L T.carrier l).restrictScalars F).rTensor H) =
        (algebraMap L (SeparableClosure L) l • (σs.restrictScalars F).toLinearMap).comp
          (lift (x₀.restrictScalars F) (cocycleOfPoint T x₀ (absoluteGaloisGroupMap σs τ)).toAlgHom
            fun _ _ ↦ Commute.all _ _).toLinearMap := by
      apply TensorProduct.ext'; intro b h
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars,
        TensorProduct.mk_apply, AlgHom.toLinearMap_apply, lift_tmul, AlgHom.coe_restrictScalars',
        LinearMap.smul_apply, smul_eq_mul, map_mul, x₀L, gτ, Algebra.ofId_apply,
        AlgHom.comp_apply, toAlgHom_sepClosedPointsMapValue]
      rw [mul_assoc]
    have hcoact := baseChangeCoact_tmul_eq_rTensor
      T.isHopfGaloisOver.algebraMap_mem_coinvariants l a
    have hact := actPoint_apply
      (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T) x₀L gτ (l ⊗ₜ[K] a)
    change actPoint
        (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T) x₀L gτ (l ⊗ₜ[K] a) =
      τ (x₀L (l ⊗ₜ[K] a))
    rw [hact]
    change lift (x₀L.restrictScalars F) gτ.toAlgHom (fun _ _ ↦ Commute.all _ _)
      (baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants (l ⊗ₜ[K] a)) = _
    rw [hcoact]; refine (LinearMap.congr_fun hstep _).trans ?_
    change algebraMap L (SeparableClosure L) l * σs (lift (x₀.restrictScalars F)
      (cocycleOfPoint T x₀ (absoluteGaloisGroupMap σs τ)).toAlgHom (fun _ _ ↦ Commute.all _ _)
      (coact (R := F) (C := H) a)) = _
    rw [← actPoint_apply T, actPoint_cocycleOfPoint T]
    change algebraMap L (SeparableClosure L) l * σs (absoluteGaloisGroupMap σs τ (x₀ a)) =
      τ (algebraMap L (SeparableClosure L) l * σs (x₀ a))
    rw [absoluteGaloisGroupMap_commutes, map_mul, AlgEquiv.commutes]
  exact heq

/-- **Naturality of the Galois descent bijection** under field extensions `σ : K →ₐ[F] L` and any
lifting `σs : SeparableClosure K →ₐ[K] SeparableClosure L`. -/
theorem hopfTorsorClassEquivNonabelianH1_baseChange {L : Type u} [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (σs : let _ : Algebra K L := σ.toRingHom.toAlgebra
      SeparableClosure K →ₐ[K] SeparableClosure L) (α : HopfTorsorClass F H K) :
    let _ : Algebra K L := σ.toRingHom.toAlgebra
    have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
    have _ : IsScalarTower F K (SeparableClosure L) := .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply F L (SeparableClosure L),
        IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply K L]
    hopfTorsorClassEquivNonabelianH1 F H L (α.baseChange σ) =
      NonabelianH1.map (absoluteGaloisGroupMap σs)
        (sepClosedPointsMapValue (H₁ := H) (σs.restrictScalars F))
        (sepClosedPointsMapValue_absoluteGaloisGroupMap_smul σs)
        (hopfTorsorClassEquivNonabelianH1 F H K α) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  have _ : IsScalarTower F K (SeparableClosure L) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F L (SeparableClosure L),
      IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply K L]
  obtain ⟨T, rfl⟩ := HopfTorsorClass.exists_rep α
  obtain ⟨x₀⟩ := nonempty_algHom_separableClosure T
  dsimp only
  rw [HopfTorsorClass.baseChange_mk, hopfTorsorClassEquivNonabelianH1_mk T x₀, NonabelianH1.map_mk]
  have hTL : T.baseChange σ = PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T :=
    T.baseChange_eq_baseChangeOfAlgebra σ fun _ ↦ rfl
  rw [show hopfTorsorClassEquivNonabelianH1 F H L (HopfTorsorClass.mk (T.baseChange σ)) =
      hopfTorsorClassEquivNonabelianH1 F H L
        (HopfTorsorClass.mk
          (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra L T)) from
      congrArg (fun X ↦ hopfTorsorClassEquivNonabelianH1 F H L (HopfTorsorClass.mk X)) hTL,
    hopfTorsorClassEquivNonabelianH1_mk _
      (lift (Algebra.ofId L (SeparableClosure L)) (σs.comp x₀) fun _ _ ↦ Commute.all _ _),
    cocycleOfPoint_baseChangeOfAlgebra]

end GaloisDescent

/-! ### 4. Constant group specialization and subgroup pushforward -/

section ConstantGroup
open PaperLib.AlgebraicGeometry (HopfTorsorClass)

open ConstantGroup

section PointsIso

variable (F K Γ : Type*) [Field F] [Field K] [Algebra F K] [Group Γ] [Finite Γ]

private noncomputable def coordinateRingToSepClosedPoints :
    Γ →* SepClosedPoints F (coordinateRing F Γ) K :=
  (SepClosedPoints.mulEquiv F _ K).symm.toMonoidHom.comp
    ((mapPoint (Algebra.ofId F (SeparableClosure K))).comp (toPoints F Γ))

/-- Canonical group isomorphism `SepClosedPoints F (coordinateRing F Γ) K ≃* Γ`. -/
noncomputable def _root_.HopfAlgebra.sepClosedPointsCoordinateRingEquiv :
    SepClosedPoints F (coordinateRing F Γ) K ≃* Γ :=
  have hinj : Function.Injective (coordinateRingToSepClosedPoints F K Γ) := fun _ _ h ↦
    toPoints_injective F Γ <| WithConv.ofConv_injective <| AlgHom.ext fun x ↦
      (algebraMap F (SeparableClosure K)).injective <| by
        have hval (g : Γ) : (coordinateRingToSepClosedPoints F K Γ g).toAlgHom x =
            algebraMap F (SeparableClosure K) ((toPoints F Γ g).ofConv x) := by
          rw [SepClosedPoints.toAlgHom]
          change (SepClosedPoints.mulEquiv F _ K ((SepClosedPoints.mulEquiv F _ K).symm
            (mapPoint (Algebra.ofId F (SeparableClosure K)) (toPoints F Γ g)))).ofConv x = _
          rw [MulEquiv.apply_symm_apply, ofConv_mapPoint]; rfl
        simpa only [hval] using congrArg (fun p : SepClosedPoints F _ K ↦ p.toAlgHom x) h
  let _ := Fintype.ofFinite Γ; let _ := Fintype.ofFinite (SepClosedPoints F (coordinateRing F Γ) K)
  have hcard : Fintype.card Γ = Fintype.card (SepClosedPoints F (coordinateRing F Γ) K) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_sepClosedPoints_eq_finrank,
      (functionAlgEquiv F Γ).toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
  (MulEquiv.ofBijective (coordinateRingToSepClosedPoints F K Γ)
    ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj⟩).symm

variable {F K Γ}

@[simp, grind =] theorem _root_.HopfAlgebra.toAlgHom_sepClosedPointsCoordinateRingEquiv_symm
    (g : Γ) : ((sepClosedPointsCoordinateRingEquiv F K Γ).symm g).toAlgHom =
      (Algebra.ofId F (SeparableClosure K)).comp (eval F Γ g) := by
  rw [SepClosedPoints.toAlgHom]; change (SepClosedPoints.mulEquiv F _ K
    (coordinateRingToSepClosedPoints F K Γ g)).ofConv = _
  dsimp only [coordinateRingToSepClosedPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [MulEquiv.apply_symm_apply, ofConv_mapPoint, toPoints_apply]

/-- `AbsoluteGaloisGroup K` acts trivially on `SepClosedPoints F (coordinateRing F Γ) K`. -/
@[simp, grind =] theorem _root_.HopfAlgebra.smul_sepClosedPoints_coordinateRing
    (σ : AbsoluteGaloisGroup K) (p : SepClosedPoints F (coordinateRing F Γ) K) : σ • p = p := by
  obtain ⟨g, rfl⟩ := (sepClosedPointsCoordinateRingEquiv F K Γ).symm.surjective p
  refine SepClosedPoints.ext fun x ↦ ?_
  rw [SepClosedPoints.toAlgHom_smul_apply, toAlgHom_sepClosedPointsCoordinateRingEquiv_symm,
    AlgHom.comp_apply, Algebra.ofId_apply, IsScalarTower.algebraMap_apply F K (SeparableClosure K),
    AlgEquiv.commutes]

end PointsIso

section ConjHomClassification

variable (F K : Type u) (Γ : Type) [Field F] [Field K] [Algebra F K] [Group Γ] [Finite Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Pointed bijection classifying constant finite group torsors
`HopfTorsorClass F (coordinateRing F Γ) K` by `Γ`-conjugacy classes of continuous homomorphisms
`AbsoluteGaloisGroup K →ₜ* Γ`. -/
noncomputable def hopfTorsorClassCoordinateRingEquivConjContinuousHom :
    HopfTorsorClass F (coordinateRing F Γ) K ≃
      NonabelianH1.ConjContinuousHom (AbsoluteGaloisGroup K) Γ :=
  let ePts := sepClosedPointsCoordinateRingEquiv F K Γ
  let ePtsCont : SepClosedPoints F _ K →ₜ* Γ := ⟨ePts.toMonoidHom, continuous_of_discreteTopology⟩
  let ePtsSymmCont : Γ →ₜ* SepClosedPoints F _ K :=
    ⟨ePts.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let eConj : NonabelianH1.ConjContinuousHom (AbsoluteGaloisGroup K)
        (SepClosedPoints F (coordinateRing F Γ) K) ≃
      NonabelianH1.ConjContinuousHom (AbsoluteGaloisGroup K) Γ :=
    { toFun := Quotient.map (fun φ ↦ ePtsCont.comp φ) fun _ _ ⟨γ, hγ⟩ ↦
        ⟨ePts γ, fun σ ↦ by simp [ePtsCont, hγ σ]⟩
      invFun := Quotient.map (fun ψ ↦ ePtsSymmCont.comp ψ) fun _ _ ⟨γ, hγ⟩ ↦
        ⟨ePts.symm γ, fun σ ↦ by simp [ePtsSymmCont, hγ σ]⟩
      left_inv q := by
        induction q using NonabelianH1.ConjContinuousHom.induction_on with | h φ =>
        exact congrArg NonabelianH1.ConjContinuousHom.mk (by ext σ; simp [ePtsCont, ePtsSymmCont])
      right_inv q := by
        induction q using NonabelianH1.ConjContinuousHom.induction_on with | h ψ =>
        exact congrArg NonabelianH1.ConjContinuousHom.mk (by ext σ; simp [ePtsCont, ePtsSymmCont]) }
  ((hopfTorsorClassEquivNonabelianH1 F (coordinateRing F Γ) K).trans
    (NonabelianH1.conjContinuousHomEquivNonabelianH1
      smul_sepClosedPoints_coordinateRing).symm).trans eConj

@[simp, grind =] theorem hopfTorsorClassCoordinateRingEquivConjContinuousHom_one :
    hopfTorsorClassCoordinateRingEquivConjContinuousHom F K Γ 1 = 1 := by
  simp only [hopfTorsorClassCoordinateRingEquivConjContinuousHom, Equiv.trans_apply,
    hopfTorsorClassEquivNonabelianH1_one, NonabelianH1.conjContinuousHomEquivNonabelianH1_symm_one]
  change NonabelianH1.ConjContinuousHom.mk _ = 1; rw [NonabelianH1.ConjContinuousHom.mk_eq_one_iff]
  ext σ; simp

variable {F K Γ} in
/-- Naturality of `hopfTorsorClassCoordinateRingEquivConjContinuousHom` under field extensions. -/
theorem hopfTorsorClassCoordinateRingEquivConjContinuousHom_baseChange {L : Type u}
    [Field L] [Algebra F L] (σ : K →ₐ[F] L)
    (σs : let _ : Algebra K L := σ.toRingHom.toAlgebra
      SeparableClosure K →ₐ[K] SeparableClosure L)
    (α : HopfTorsorClass F (coordinateRing F Γ) K) :
    let _ : Algebra K L := σ.toRingHom.toAlgebra
    hopfTorsorClassCoordinateRingEquivConjContinuousHom F L Γ (α.baseChange σ) =
      Quotient.map (sa := NonabelianH1.conjContinuousHomSetoid _ Γ)
        (sb := NonabelianH1.conjContinuousHomSetoid _ Γ)
        (fun φ : AbsoluteGaloisGroup K →ₜ* Γ ↦ φ.comp (absoluteGaloisGroupMap σs))
        (fun _ _ h ↦ let ⟨γ, hγ⟩ := NonabelianH1.isConjContinuousHom_iff.mp h
          NonabelianH1.isConjContinuousHom_iff.mpr ⟨γ, fun _ ↦ hγ _⟩)
        (hopfTorsorClassCoordinateRingEquivConjContinuousHom F K Γ α) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  have _ : IsScalarTower F K (SeparableClosure L) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F L (SeparableClosure L),
      IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply K L]
  have heq (p : SepClosedPoints F (coordinateRing F Γ) K) :
      sepClosedPointsCoordinateRingEquiv F L Γ
        (sepClosedPointsMapValue (σs.restrictScalars F) p) =
      sepClosedPointsCoordinateRingEquiv F K Γ p := by
    obtain ⟨g, rfl⟩ := (sepClosedPointsCoordinateRingEquiv F K Γ).symm.surjective p
    rw [MulEquiv.apply_symm_apply]
    apply (sepClosedPointsCoordinateRingEquiv F L Γ).symm.injective
    rw [MulEquiv.symm_apply_apply]; refine SepClosedPoints.ext fun x ↦ ?_
    rw [toAlgHom_sepClosedPointsMapValue, toAlgHom_sepClosedPointsCoordinateRingEquiv_symm,
      toAlgHom_sepClosedPointsCoordinateRingEquiv_symm]
    simp [IsScalarTower.algebraMap_apply F K (SeparableClosure K),
      IsScalarTower.algebraMap_apply F K (SeparableClosure L)]
  simp only [hopfTorsorClassCoordinateRingEquivConjContinuousHom, Equiv.trans_apply,
    hopfTorsorClassEquivNonabelianH1_baseChange σ σs α]
  generalize hopfTorsorClassEquivNonabelianH1 F _ K α = cls
  induction cls using NonabelianH1.induction_on with | mk f =>
  simp only [NonabelianH1.map_mk, NonabelianH1.conjContinuousHomEquivNonabelianH1_symm_mk]
  change NonabelianH1.ConjContinuousHom.mk _ = NonabelianH1.ConjContinuousHom.mk _; congr 1; ext τ
  change sepClosedPointsCoordinateRingEquiv F L Γ
      (NonabelianH1.Cocycle.map (absoluteGaloisGroupMap σs)
        (sepClosedPointsMapValue (σs.restrictScalars F)) _ f τ) =
    sepClosedPointsCoordinateRingEquiv F K Γ (f (absoluteGaloisGroupMap σs τ))
  rw [NonabelianH1.Cocycle.map_apply]; exact heq _

end ConjHomClassification
end ConstantGroup

section Pushforward

variable {F H₁ H₂ H₃ K L : Type u} [Field F]
  [CommRing H₁] [HopfAlgebra F H₁] [IsSmoothFinite F H₁]
  [CommRing H₂] [HopfAlgebra F H₂] [IsSmoothFinite F H₂]
  [CommRing H₃] [HopfAlgebra F H₃] [IsSmoothFinite F H₃]
  [Field K] [Algebra F K] [Field L] [Algebra F L]

/-- Functorial pushforward `HopfTorsorClass F H₂ K → HopfTorsorClass F H₁ K` along a bialgebra
morphism `φ : H₁ →ₐc[F] H₂` representing a morphism of smooth finite group schemes `S → G`. -/
noncomputable def HopfTorsorClass.pushforward (φ : H₁ →ₐc[F] H₂) :
    PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K →
      PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K :=
  (hopfTorsorClassEquivNonabelianH1 F H₁ K).symm ∘
    NonabelianH1.map (ContinuousMonoidHom.id _) (sepClosedPointsMapDomain (K := K) φ)
      (fun σ g ↦ by rw [ContinuousMonoidHom.coe_id, id_eq]
                    exact sepClosedPointsMapDomain_smul φ σ g) ∘
    hopfTorsorClassEquivNonabelianH1 F H₂ K

theorem HopfTorsorClass.pushforward_def (φ : H₁ →ₐc[F] H₂)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K) :
    pushforward φ α = (hopfTorsorClassEquivNonabelianH1 F H₁ K).symm
      (NonabelianH1.map (ContinuousMonoidHom.id _) (sepClosedPointsMapDomain (K := K) φ)
        (fun σ g ↦ by rw [ContinuousMonoidHom.coe_id, id_eq]
                      exact sepClosedPointsMapDomain_smul φ σ g)
        (hopfTorsorClassEquivNonabelianH1 F H₂ K α)) := by rfl

@[simp, grind =] theorem HopfTorsorClass.pushforward_one (φ : H₁ →ₐc[F] H₂) :
    pushforward φ (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K) = 1 := by
  rw [pushforward_def]; simp

@[simp, grind =] theorem HopfTorsorClass.pushforward_id
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K) :
    pushforward (BialgHom.id F H₁) α = α := by
  rw [pushforward_def]
  simp only [sepClosedPointsMapDomain_id, NonabelianH1.map_id, id_eq, Equiv.symm_apply_apply]

theorem HopfTorsorClass.pushforward_comp (ψ : H₂ →ₐc[F] H₃) (φ : H₁ →ₐc[F] H₂)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₃ K) :
    pushforward (ψ.comp φ) α = pushforward φ (pushforward ψ α) := by
  rw [pushforward_def, pushforward_def, pushforward_def, Equiv.apply_symm_apply,
    NonabelianH1.map_map]
  congr 1; induction hopfTorsorClassEquivNonabelianH1 F H₃ K α using NonabelianH1.induction_on
  with | mk f => simp only [NonabelianH1.map_mk]; congr 1; exact NonabelianH1.Cocycle.ext fun _ ↦
    SepClosedPoints.ext fun _ ↦ by simp

theorem HopfTorsorClass.pushforward_baseChange (φ : H₁ →ₐc[F] H₂) (σ : K →ₐ[F] L)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K) :
    (pushforward φ α).baseChange σ = pushforward φ (α.baseChange σ) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  let σs : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  apply (hopfTorsorClassEquivNonabelianH1 F H₁ L).injective
  rw [hopfTorsorClassEquivNonabelianH1_baseChange σ σs, pushforward_def, pushforward_def,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    hopfTorsorClassEquivNonabelianH1_baseChange σ σs, NonabelianH1.map_map, NonabelianH1.map_map]
  induction hopfTorsorClassEquivNonabelianH1 F H₂ K α using NonabelianH1.induction_on
  with | mk f => simp only [NonabelianH1.map_mk]; congr 1; exact NonabelianH1.Cocycle.ext fun _ ↦
    SepClosedPoints.ext fun _ ↦ by simp

end Pushforward

/-! ### 5. Non-vacuity and triviality witnesses -/

section Witnesses
open PaperLib.AlgebraicGeometry (HopfTorsorClass)

/-- Positive non-vacuity witness: over `ℝ`, complex conjugation on `ℂ/ℝ` yields a nontrivial
`(ZMod 2)`-Hopf–Galois torsor class via `hopfTorsorClassCoordinateRingEquivConjContinuousHom`. -/
theorem exists_hopfTorsorClass_ne_one_real :
    ∃ α : HopfTorsorClass ℝ (ConstantGroup.coordinateRing ℝ (Multiplicative (ZMod 2))) ℝ,
      α ≠ 1 := by
  have hcard : Nat.card Gal(ℂ/ℝ) = 2 := (IsGalois.card_aut_eq_finrank ℝ ℂ).trans
    Complex.finrank_real_complex
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Gal(ℂ/ℝ) ≃* Multiplicative (ZMod 2) := (mulEquivOfPrimeCardEq (p := 2)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hcard).symm
  let j : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  let f : AbsoluteGaloisGroup ℝ →* Multiplicative (ZMod 2) := e.toMonoidHom.comp j.restrictNormalHom
  have hker_open : IsOpen (f.ker : Set (AbsoluteGaloisGroup ℝ)) := by
    have hker : f.ker = j.fieldRange.fixingSubgroup := by
      rw [← j.ker_restrictNormalHom]; ext g
      simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff]
    rw [hker]; exact (InfiniteGalois.isOpen_iff_finite j.fieldRange).mpr
      (LinearEquiv.finiteDimensional j.equivFieldRange.toLinearEquiv)
  let φ : AbsoluteGaloisGroup ℝ →ₜ* Multiplicative (ZMod 2) :=
    ⟨f, f.continuous_of_isOpen_ker hker_open⟩
  have hφ_ne : φ ≠ 1 := by
    obtain ⟨g, hg⟩ := j.restrictNormalHom_surjective Complex.conjAe; intro h1
    have hconj1 : Complex.conjAe = 1 := e.injective <| by
      simpa [φ, f, hg] using congrArg (fun ψ : AbsoluteGaloisGroup ℝ →ₜ* _ ↦ ψ g) h1
    have hI := congrArg Complex.im (AlgEquiv.congr_fun hconj1 Complex.I); norm_num at hI
  let eCls := hopfTorsorClassCoordinateRingEquivConjContinuousHom ℝ ℝ (Multiplicative (ZMod 2))
  refine ⟨eCls.symm (NonabelianH1.ConjContinuousHom.mk φ), fun h ↦ hφ_ne ?_⟩
  have h1 := congrArg eCls h; rwa [Equiv.apply_symm_apply,
    hopfTorsorClassCoordinateRingEquivConjContinuousHom_one,
    NonabelianH1.ConjContinuousHom.mk_eq_one_iff] at h1

/-- `HopfTorsorClass ℝ (coordinateRing ℝ (Multiplicative (ZMod 2))) ℝ` is nontrivial. -/
theorem nontrivial_hopfTorsorClass_real_zmodTwo :
    Nontrivial (HopfTorsorClass ℝ (ConstantGroup.coordinateRing ℝ (Multiplicative (ZMod 2))) ℝ) :=
  let ⟨α, hα⟩ := exists_hopfTorsorClass_ne_one_real; ⟨α, 1, hα⟩

/-- Triviality witness: over `AlgebraicClosure ℚ`, every smooth finite Hopf–Galois torsor is
trivial and continuous `NonabelianH1` vanishes. -/
theorem subsingleton_hopfTorsorClass_algebraicClosure_rat (H : Type) [CommRing H] [HopfAlgebra ℚ H]
    [IsSmoothFinite ℚ H] :
    Subsingleton (HopfTorsorClass ℚ H (AlgebraicClosure ℚ)) ∧
      Subsingleton (NonabelianH1 (AbsoluteGaloisGroup (AlgebraicClosure ℚ))
        (SepClosedPoints ℚ H (AlgebraicClosure ℚ))) :=
  ⟨inferInstance,
    (hopfTorsorClassEquivNonabelianH1 ℚ H (AlgebraicClosure ℚ)).symm.injective.subsingleton⟩

end Witnesses

end AlgebraicGeometry
