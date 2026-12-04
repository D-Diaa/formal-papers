module

public import PaperLib.RingTheory.Dagger.HenselianLift.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.Dagger.DaggerAlgebra

import PaperLib.RingTheory.Dagger.HenselianLift.Henselian
import PaperLib.RingTheory.Smooth.Henselian
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Dagger.IntegralWashnitzer.ScalarExtension
import TauCeti.RingTheory.Dagger.WeakCompletion.FaithfullyFlat
import TauCeti.RingTheory.Dagger.WeakCompletion.Noetherian
import TauCeti.RingTheory.Henselian.Section

/-!
# Smooth and Étale Morphism Lifting, Flatness, Uniqueness, and Generic Fibre

This module establishes Monsky–Washnitzer lifting for standard smooth and étale algebras over
`K°`, regularity of `π` on flat weak completions (`isLeftRegular_algebraMap_of_flat`, building on
`flat_of_flat_unitClosedBall` from `TauCeti.RingTheory.Dagger.WeakCompletion.FaithfullyFlat`),
canonical uniqueness of standard smooth weak-completion lifts, generic-fibre `K`-dagger structure,
and domain-authentic nontrivial separation and torsion-sharpness witnesses.

## Main declarations

- `TauCeti.Dagger.weakCompletion.quotientMap_surjective_of_isStandardSmooth`,
  `TauCeti.Dagger.weakCompletion.quotientMap_bijective_of_etale`,
  `TauCeti.Dagger.weakCompletion.etaleLift`, `TauCeti.Dagger.weakCompletion.etaleLiftEquiv`.
- `TauCeti.Dagger.weakCompletion.isLeftRegular_algebraMap_of_flat`,
  `TauCeti.Dagger.weakCompletion.smoothLiftAlgEquiv`,
  `TauCeti.Dagger.weakCompletion.nonempty_algEquiv_iff_nonempty_quotient_algEquiv`,
  `TauCeti.Dagger.weakCompletion.isDaggerAlgebra_tensorProduct`.
- `TauCeti.Dagger.weakCompletion.quadPerturbPolyAlgHom`,
  `TauCeti.Dagger.weakCompletion.map_quadPerturbPolyAlgHom_bijective`,
  `TauCeti.Dagger.weakCompletion.not_surjective_quadPerturbPolyAlgHom`,
  `TauCeti.Dagger.weakCompletion.not_surjective_and_bijective_map_quadPerturb_int`,
  `TauCeti.Dagger.weakCompletion.bijective_quotientMap_and_not_injective_map_torsion_int`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Dagger

local notation "Ball" => Subring.unitClosedBall

namespace weakCompletion

/-! ### Smooth and Étale Morphism Lifting, Flatness, Uniqueness, and Generic Fibre -/

section SmoothEtaleLifting

variable {K A B : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra (Ball K) A] [CommRing B] [Algebra (Ball K) B]
  [Algebra.FiniteType (Ball K) B]

/-- Over `O = K°` with `π ≠ 0` and `‖(π : K)‖ < 1`, if `A` is standard smooth over `O` and `B` is
finitely generated over `O`, then `quotientMap π` is surjective onto `(A ⧸ π A) →ₐ[O] (B ⧸ π B)`. -/
theorem quotientMap_surjective_of_isStandardSmooth [Algebra.IsStandardSmooth (Ball K) A]
    {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Function.Surjective (quotientMap π : (weakCompletion π A →ₐ[Ball K] weakCompletion π B) →
      ((A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
        (B ⧸ Ideal.span {algebraMap (Ball K) B π}))) := by
  intro φbar
  let JB : Ideal (weakCompletion π B) := Ideal.span {algebraMap (Ball K) (weakCompletion π B) π}
  have : HenselianRing (weakCompletion π B) JB := henselianRing hπ hπ1
  let ψ₀ : A →ₐ[Ball K] weakCompletion π B ⧸ JB :=
    (quotientEquiv π (S := B)).symm.toAlgHom.comp
      (φbar.comp (Ideal.Quotient.mkₐ (Ball K) (Ideal.span {algebraMap (Ball K) A π})))
  obtain ⟨φ₀, hφ₀⟩ := TauCeti.HenselianRing.comp_surjective_of_isStandardSmooth JB ψ₀
  refine ⟨lift π φ₀, ?_⟩; ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha := congrArg (quotientEquiv π (S := B)) (AlgHom.congr_fun hφ₀ a)
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, quotientEquiv_mk] at ha
  rw [quotientMap_lift]; exact ha.trans (by simp [ψ₀])

/-- Over `O = K°` with `π ≠ 0` and `‖(π : K)‖ < 1`, if `A` is étale over `O` and `B` is finitely
generated over `O`, then `quotientMap π` is bijective onto `(A ⧸ π A) →ₐ[O] (B ⧸ π B)`. -/
theorem quotientMap_bijective_of_etale [Algebra.Etale (Ball K) A]
    {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Function.Bijective (quotientMap π : (weakCompletion π A →ₐ[Ball K] weakCompletion π B) →
      ((A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
        (B ⧸ Ideal.span {algebraMap (Ball K) B π}))) := by
  let JB : Ideal (weakCompletion π B) := Ideal.span {algebraMap (Ball K) (weakCompletion π B) π}
  have : HenselianRing (weakCompletion π B) JB := henselianRing hπ hπ1
  have hbij := TauCeti.HenselianRing.comp_bijective_of_algebra (R := Ball K) JB (A := A)
  refine ⟨fun Φ₁ Φ₂ h ↦ ?_, fun φbar ↦ ?_⟩
  · have hcomp : Φ₁.comp (of π A) = Φ₂.comp (of π A) := hbij.1 <| by
      ext a; apply (quotientEquiv π (S := B)).injective
      simpa [JB] using AlgHom.congr_fun h (Ideal.Quotient.mk _ a)
    exact algHom_ext π fun s ↦ AlgHom.congr_fun hcomp s
  · let ψ₀ : A →ₐ[Ball K] weakCompletion π B ⧸ JB :=
      (quotientEquiv π (S := B)).symm.toAlgHom.comp
        (φbar.comp (Ideal.Quotient.mkₐ (Ball K) (Ideal.span {algebraMap (Ball K) A π})))
    obtain ⟨φ₀, hφ₀⟩ := hbij.2 ψ₀
    refine ⟨lift π φ₀, ?_⟩; ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha := congrArg (quotientEquiv π (S := B)) (AlgHom.congr_fun hφ₀ a)
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, quotientEquiv_mk] at ha
    rw [quotientMap_lift]; exact ha.trans (by simp [ψ₀])

/-- Equivalence `(A† →ₐ[O] B†) ≃ ((A ⧸ π A) →ₐ[O] (B ⧸ π B))` when `A` is étale over `O`. -/
noncomputable def etaleLiftEquiv [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) :
    (weakCompletion π A →ₐ[Ball K] weakCompletion π B) ≃
      ((A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
        (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :=
  Equiv.ofBijective (quotientMap π) (quotientMap_bijective_of_etale hπ hπ1)

/-- Defining equation for `TauCeti.Dagger.weakCompletion.etaleLiftEquiv`. -/
theorem etaleLiftEquiv_def [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) : etaleLiftEquiv (A := A) (B := B) hπ hπ1 =
    Equiv.ofBijective (quotientMap π) (quotientMap_bijective_of_etale hπ hπ1) := by rfl

@[simp, grind =]
theorem etaleLiftEquiv_apply [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (Φ : weakCompletion π A →ₐ[Ball K] weakCompletion π B) :
    etaleLiftEquiv hπ hπ1 Φ = quotientMap π Φ := by rfl

/-- The unique weak-completion lift `A† →ₐ[O] B†` of `φbar` when `A` is étale over `O`. -/
noncomputable def etaleLift [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    weakCompletion π A →ₐ[Ball K] weakCompletion π B := (etaleLiftEquiv hπ hπ1).symm φbar

/-- Defining equation for `TauCeti.Dagger.weakCompletion.etaleLift`. -/
theorem etaleLift_def [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    etaleLift hπ hπ1 φbar = (etaleLiftEquiv hπ hπ1).symm φbar := by rfl

@[simp, grind =]
theorem etaleLiftEquiv_symm_apply [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    (etaleLiftEquiv hπ hπ1).symm φbar = etaleLift hπ hπ1 φbar := by rfl

@[simp, grind =]
theorem quotientMap_etaleLift [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    quotientMap π (etaleLift hπ hπ1 φbar) = φbar := by
  rw [etaleLift_def, ← etaleLiftEquiv_apply hπ hπ1, Equiv.apply_symm_apply]

/-- Uniqueness of `etaleLift`: any `Φ : A† →ₐ[O] B†` reducing to `φbar` equals `etaleLift`. -/
theorem eq_etaleLift [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {Φ : weakCompletion π A →ₐ[Ball K] weakCompletion π B}
    {φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})}
    (h : quotientMap π Φ = φbar) : Φ = etaleLift hπ hπ1 φbar :=
  (etaleLiftEquiv hπ hπ1).injective <| by
    rw [etaleLiftEquiv_apply, h, etaleLiftEquiv_apply, quotientMap_etaleLift]

@[simp, grind =]
theorem etaleLift_quotientMap [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (Φ : weakCompletion π A →ₐ[Ball K] weakCompletion π B) :
    etaleLift hπ hπ1 (quotientMap π Φ) = Φ :=
  (eq_etaleLift hπ hπ1 rfl).symm

@[simp, grind =]
theorem etaleLift_id [Algebra.Etale (Ball K) A] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) :
    etaleLift (A := A) (B := A) hπ hπ1
        (AlgHom.id (Ball K) (A ⧸ Ideal.span {algebraMap (Ball K) A π})) =
      AlgHom.id (Ball K) (weakCompletion π A) :=
  (eq_etaleLift hπ hπ1 (quotientMap_id π)).symm

end SmoothEtaleLifting

section EtaleComp

variable {K A B C : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra (Ball K) A] [Algebra.Etale (Ball K) A]
  [CommRing B] [Algebra (Ball K) B] [Algebra.Etale (Ball K) B]
  [CommRing C] [Algebra (Ball K) C] [Algebra.FiniteType (Ball K) C]

/-- Functoriality of `etaleLift` with respect to composition of modulo-`π` morphisms. -/
theorem etaleLift_comp {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (ψbar : (B ⧸ Ideal.span {algebraMap (Ball K) B π}) →ₐ[Ball K]
      (C ⧸ Ideal.span {algebraMap (Ball K) C π}))
    (φbar : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) →ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    (etaleLift hπ hπ1 ψbar).comp (etaleLift hπ hπ1 φbar) = etaleLift hπ hπ1 (ψbar.comp φbar) :=
  eq_etaleLift hπ hπ1 (by rw [quotientMap_comp, quotientMap_etaleLift, quotientMap_etaleLift])

end EtaleComp

section FlatnessAndUniqueness

section Noetherian

variable {K S A B : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsNoetherianRing (Ball K)]

section SingleAlgebra

variable [CommRing S] [Algebra (Ball K) S] [Algebra.FiniteType (Ball K) S]

/-- When `O = K°` is Noetherian, `π ≠ 0`, `‖(π : K)‖ < 1`, and `S` is a flat finitely generated
`O`-algebra, `π` is left regular on `weakCompletion π S`. -/
theorem isLeftRegular_algebraMap_of_flat [Module.Flat (Ball K) S] {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) : IsLeftRegular (algebraMap (Ball K) (weakCompletion π S) π) := by
  have : Module.Flat (Ball K) (weakCompletion π S) := flat_of_flat_unitClosedBall hπ hπ1
  have hregO : IsSMulRegular (Ball K) π := mul_right_injective₀ hπ
  exact hregO.of_flat (S := weakCompletion π S)

end SingleAlgebra

section SmoothUniqueness

variable [CommRing A] [Algebra (Ball K) A] [Algebra.IsStandardSmooth (Ball K) A]
  [CommRing B] [Algebra (Ball K) B] [Algebra.IsStandardSmooth (Ball K) B]

private theorem exists_algEquiv_quotientMap_eq_of_isStandardSmooth {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (e : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) ≃ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    ∃ E : weakCompletion π A ≃ₐ[Ball K] weakCompletion π B,
      quotientMap π E.toAlgHom = e.toAlgHom := by
  have : Algebra.Smooth (Ball K) B := inferInstance
  obtain ⟨Φ, hΦ⟩ := quotientMap_surjective_of_isStandardSmooth hπ hπ1 e.toAlgHom
  have hbij : Function.Bijective (quotientMap π Φ) := by rw [hΦ]; exact e.bijective
  exact ⟨algEquivOfQuotientMapBijective π Φ hbij (isLeftRegular_algebraMap_of_flat hπ hπ1), by
    rw [toAlgHom_algEquivOfQuotientMapBijective]; exact hΦ⟩

/-- **Canonical uniqueness of standard smooth Monsky–Washnitzer lifts**: over Noetherian `O = K°`
with `π ≠ 0` and `‖(π : K)‖ < 1`, any `e : (A ⧸ π A) ≃ₐ[O] (B ⧸ π B)` lifts to `A† ≃ₐ[O] B†`. -/
noncomputable def smoothLiftAlgEquiv {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) ≃ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    weakCompletion π A ≃ₐ[Ball K] weakCompletion π B :=
  (exists_algEquiv_quotientMap_eq_of_isStandardSmooth hπ hπ1 e).choose

@[simp, grind =]
theorem quotientMap_smoothLiftAlgEquiv {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) ≃ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    quotientMap π (smoothLiftAlgEquiv hπ hπ1 e).toAlgHom = e.toAlgHom :=
  (exists_algEquiv_quotientMap_eq_of_isStandardSmooth hπ hπ1 e).choose_spec

@[simp, grind =]
theorem quotientMap_smoothLiftAlgEquiv_symm {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (A ⧸ Ideal.span {algebraMap (Ball K) A π}) ≃ₐ[Ball K]
      (B ⧸ Ideal.span {algebraMap (Ball K) B π})) :
    quotientMap π (smoothLiftAlgEquiv hπ hπ1 e).symm.toAlgHom = e.symm.toAlgHom := by
  ext x
  apply e.injective
  have hcomp := AlgHom.congr_fun
    (quotientMap_comp π (smoothLiftAlgEquiv hπ hπ1 e).toAlgHom
      (smoothLiftAlgEquiv hπ hπ1 e).symm.toAlgHom) x
  rw [show (smoothLiftAlgEquiv hπ hπ1 e).toAlgHom.comp
        (smoothLiftAlgEquiv hπ hπ1 e).symm.toAlgHom = AlgHom.id _ _ from
      AlgHom.ext (smoothLiftAlgEquiv hπ hπ1 e).apply_symm_apply,
    quotientMap_id, quotientMap_smoothLiftAlgEquiv] at hcomp
  simpa using hcomp.symm

/-- Over Noetherian `O = K°` with `π ≠ 0` and `‖(π : K)‖ < 1`, standard smooth `O`-algebras `A, B`
satisfy `Nonempty (A† ≃ₐ[O] B†)` iff `Nonempty ((A ⧸ π A) ≃ₐ[O] (B ⧸ π B))`. -/
theorem nonempty_algEquiv_iff_nonempty_quotient_algEquiv {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) :
    Nonempty (weakCompletion π A ≃ₐ[Ball K] weakCompletion π B) ↔
      Nonempty ((A ⧸ Ideal.span {algebraMap (Ball K) A π}) ≃ₐ[Ball K]
        (B ⧸ Ideal.span {algebraMap (Ball K) B π})) := by
  refine ⟨fun ⟨E⟩ ↦ ⟨AlgEquiv.ofAlgHom (quotientMap π E.toAlgHom) (quotientMap π E.symm.toAlgHom)
    ?_ ?_⟩, fun ⟨e⟩ ↦ ⟨smoothLiftAlgEquiv hπ hπ1 e⟩⟩
  · rw [← quotientMap_comp, show E.toAlgHom.comp E.symm.toAlgHom = AlgHom.id _ _ from
      AlgHom.ext E.apply_symm_apply, quotientMap_id]
  · rw [← quotientMap_comp, show E.symm.toAlgHom.comp E.toAlgHom = AlgHom.id _ _ from
      AlgHom.ext E.symm_apply_apply, quotientMap_id]

end SmoothUniqueness

end Noetherian

section GenericFibre

variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing S] [Algebra (Ball K) S] [Algebra.FiniteType (Ball K) S]

/-- Over `O = K°` (without assuming `O` Noetherian), for `π ≠ 0` with `‖(π : K)‖ < 1` and finitely
generated `O`-algebra `S`, the generic fibre `K ⊗[O] weakCompletion π S` is a `K`-dagger algebra. -/
theorem isDaggerAlgebra_tensorProduct {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S) := by
  have hπK : (π : K) ≠ 0 := by simpa using hπ
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := Ball K) (A := S)
  have hx : Algebra.adjoin (Ball K) (Set.range ((↑) : s → S)) = ⊤ := by
    simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
  let : NontriviallyNormedField K :=
    { ‹NormedField K› with
      non_trivial := ⟨(π : K)⁻¹, by
        rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hπK, hπ1⟩⟩ }
  let W₀ := intWashnitzerAlgebra s K
  let e : (K ⊗[Ball K] W₀) ≃ₐ[K] washnitzerAlgebra s K :=
    intWashnitzerAlgebra.scalarExtensionEquiv s K
  let ψ := evalIntWashnitzerAlgebra hπ hπ1 ((↑) : s → S)
  let ψR : (K ⊗[Ball K] W₀) →ₐ[Ball K] (K ⊗[Ball K] weakCompletion π S) :=
    Algebra.TensorProduct.map (AlgHom.id (Ball K) K) ψ
  let ψK : (K ⊗[Ball K] W₀) →ₐ[K] (K ⊗[Ball K] weakCompletion π S) :=
    { ψR.toRingHom with
      commutes' := fun c ↦ by change ψR (c ⊗ₜ[Ball K] 1) = c ⊗ₜ[Ball K] 1; simp [ψR] }
  have hψK_surj : Function.Surjective ψK := fun u ↦
    TensorProduct.inductionOn u
      (fun c z ↦ by
        obtain ⟨w, hw⟩ := evalIntWashnitzerAlgebra_surjective hπ hπ1 _ hx z
        refine ⟨c ⊗ₜ[Ball K] w, ?_⟩; change ψR (c ⊗ₜ[Ball K] w) = _
        simp only [ψR, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]; rw [hw])
      (fun _ _ ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ ↦ ⟨x₀ + y₀, by rw [map_add, hx₀, hy₀]⟩)
  exact IsDaggerAlgebra.of_surjective_washnitzerAlgebra
    (ψK.comp e.symm.toAlgHom) (hψK_surj.comp e.symm.surjective)

end GenericFibre

end FlatnessAndUniqueness

/-! ### Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- The quadratic perturbation `O`-algebra endomorphism `X ↦ X - π X²` of `Polynomial O`. -/
noncomputable def quadPerturbPolyAlgHom {O : Type*} [CommRing O] (π : O) :
    Polynomial O →ₐ[O] Polynomial O :=
  Polynomial.aeval (Polynomial.X - Polynomial.C π * Polynomial.X ^ 2)

/-- Defining equation for `TauCeti.Dagger.weakCompletion.quadPerturbPolyAlgHom`. -/
theorem quadPerturbPolyAlgHom_def {O : Type*} [CommRing O] (π : O) : quadPerturbPolyAlgHom π =
    Polynomial.aeval (Polynomial.X - Polynomial.C π * Polynomial.X ^ 2) := by rfl

@[simp, grind =]
theorem quadPerturbPolyAlgHom_X {O : Type*} [CommRing O] (π : O) :
    quadPerturbPolyAlgHom π Polynomial.X = Polynomial.X - Polynomial.C π * Polynomial.X ^ 2 := by
  simp [quadPerturbPolyAlgHom]

@[simp, grind =]
theorem quadPerturbPolyAlgHom_C {O : Type*} [CommRing O] (π a : O) :
    quadPerturbPolyAlgHom π (Polynomial.C a) = Polynomial.C a := by
  simp [quadPerturbPolyAlgHom]

private theorem quotientMap_map_quadPerturbPolyAlgHom {O : Type*} [CommRing O] (π : O) :
    quotientMap π (map π (quadPerturbPolyAlgHom π)) =
      AlgHom.id O (Polynomial O ⧸ Ideal.span {algebraMap O (Polynomial O) π}) := by
  ext q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [quotientMap_map, AlgHom.id_apply]
  change ((Ideal.Quotient.mkₐ O (Ideal.span {algebraMap O (Polynomial O) π})).comp
      (quadPerturbPolyAlgHom π)) p =
    Ideal.Quotient.mkₐ O (Ideal.span {algebraMap O (Polynomial O) π}) p
  congr 1; refine Polynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, quadPerturbPolyAlgHom_X, Ideal.Quotient.mkₐ_eq_mk, map_sub,
    map_mul]
  have h0 : Ideal.Quotient.mk (Ideal.span {algebraMap O (Polynomial O) π}) (Polynomial.C π) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [← Polynomial.algebraMap_eq]; exact Ideal.subset_span rfl)
  rw [h0, zero_mul, sub_zero]

private theorem isLeftRegular_algebraMap_polynomial_of_isLeftRegular {O : Type*} [CommRing O]
    {π : O} (hπ : IsLeftRegular π) :
    IsLeftRegular (algebraMap O (weakCompletion π (Polynomial O)) π) := by
  have hCπ : IsLeftRegular (Polynomial.C π) := fun p q hpq ↦ by
    ext n; apply hπ
    simpa only [Polynomial.coeff_C_mul] using congrArg (fun r ↦ r.coeff n) hpq
  intro z₁ z₂ (hz : algebraMap O _ π * z₁ = algebraMap O _ π * z₂)
  have hsub : algebraMap O (weakCompletion π (Polynomial O)) π * (z₁ - z₂) = 0 := by
    rw [mul_sub, hz, sub_self]
  rw [← sub_eq_zero]; apply Subtype.ext; apply AdicCompletion.ext_evalₐ; intro n
  rw [Subalgebra.coe_zero, map_zero]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (eval π (n + 1) (z₁ - z₂ : weakCompletion π (Polynomial O)))
  have hmul0 : Ideal.Quotient.mk (Ideal.span {algebraMap O (Polynomial O) π} ^ (n + 1))
      (algebraMap O (Polynomial O) π * p) = 0 := by
    have hev0 := congrArg (eval π (n + 1)) hsub
    rwa [map_mul, map_zero, eval_algebraMap, ← hp, ← map_mul] at hev0
  have hp_mem : p ∈ Ideal.span {algebraMap O (Polynomial O) π} ^ n := by
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmul0
    rw [Polynomial.algebraMap_eq, Ideal.span_singleton_pow] at hmem ⊢
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    refine Ideal.mem_span_singleton.mpr ⟨r, hCπ ?_⟩; dsimp only; rw [← mul_assoc, ← pow_succ', ← hr]
  rw [← eval_eq, eval_eq π n, ← AdicCompletion.factor_evalₐ (Nat.le_succ n), ← eval_eq, ← hp,
    Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem

/-- Whenever `π` is left regular in `O`, `weakCompletion.map π (quadPerturbPolyAlgHom π)` is
bijective on `weakCompletion π (Polynomial O)`. -/
theorem map_quadPerturbPolyAlgHom_bijective {O : Type*} [CommRing O] {π : O}
    (hπ : IsLeftRegular π) : Function.Bijective (map π (quadPerturbPolyAlgHom π)) := by
  refine bijective_of_quotientMap_bijective π ?_
    (isLeftRegular_algebraMap_polynomial_of_isLeftRegular hπ)
  rw [quotientMap_map_quadPerturbPolyAlgHom]; exact Function.bijective_id

/-- Over an integral domain `O` with `π ≠ 0`, `quadPerturbPolyAlgHom π` (`X ↦ X - π X²`) is not
surjective on `Polynomial O`. -/
theorem not_surjective_quadPerturbPolyAlgHom {O : Type*} [CommRing O] [IsDomain O] {π : O}
    (hπ : π ≠ 0) : ¬ Function.Surjective (quadPerturbPolyAlgHom π) := by
  intro hsurj; obtain ⟨p, hp⟩ := hsurj Polynomial.X
  have heq : ∀ r : Polynomial O, quadPerturbPolyAlgHom π r =
      r.comp (Polynomial.X - Polynomial.C π * Polynomial.X ^ 2) := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp [map_add, Polynomial.add_comp, h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, quadPerturbPolyAlgHom_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      simp [quadPerturbPolyAlgHom_def]
  have hq_deg : (Polynomial.X - Polynomial.C π * Polynomial.X ^ 2).natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_le.trans (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl,
      mul_one, show (Polynomial.X : Polynomial O).coeff 2 = 0 by
        rw [Polynomial.coeff_X, ite_eq_right (by omega)], zero_sub, neg_ne_zero]
    exact hπ
  have hp_deg := congrArg Polynomial.natDegree ((heq p).symm.trans hp)
  rw [Polynomial.natDegree_comp, hq_deg, Polynomial.natDegree_X] at hp_deg; omega

/-- Concrete `[Nontrivial]` separation witness over `ℤ` at `π = 2`: `X ↦ X - 2 X²` is not
surjective on `ℤ[X]`, whereas `weakCompletion.map 2` of it is bijective. -/
theorem not_surjective_and_bijective_map_quadPerturb_int :
    ¬ Function.Surjective (quadPerturbPolyAlgHom (2 : ℤ)) ∧
      Function.Bijective (map (2 : ℤ) (quadPerturbPolyAlgHom (2 : ℤ))) :=
  ⟨not_surjective_quadPerturbPolyAlgHom two_ne_zero,
    map_quadPerturbPolyAlgHom_bijective (mul_right_injective₀ two_ne_zero)⟩

/-- Sharpness witness for `bijective_of_quotientMap_bijective`: the quotient map
`q : ℤ[X] →ₐ[ℤ] ℤ[X] ⧸ (2 X)` is bijective modulo `2`, yet `weakCompletion.map 2 q` is not
injective because the target weak completion has `2`-torsion. -/
theorem bijective_quotientMap_and_not_injective_map_torsion_int :
    let q : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⧸ Ideal.span {(2 : Polynomial ℤ) * Polynomial.X} :=
      Ideal.Quotient.mkₐ ℤ (Ideal.span {(2 : Polynomial ℤ) * Polynomial.X})
    Function.Bijective (quotientMap (2 : ℤ) (map (2 : ℤ) q)) ∧
      ¬ Function.Injective (map (2 : ℤ) q) := by
  intro q; let J : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ) * Polynomial.X}
  refine ⟨⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩, fun hinj ↦ ?_⟩
  · obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
    obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
    rw [quotientMap_map, quotientMap_map, Ideal.Quotient.eq] at hu
    apply Ideal.Quotient.eq.mpr; obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨g₀, rfl⟩ := Ideal.Quotient.mk_surjective g
    have hdiff : Ideal.Quotient.mk J (p₁ - p₂ - Polynomial.C 2 * g₀) = 0 := by
      rw [map_sub, map_sub, map_mul]
      have hqC2 : Ideal.Quotient.mk J (Polynomial.C 2) = algebraMap ℤ (Polynomial ℤ ⧸ J) 2 := rfl
      rw [hqC2]; exact sub_eq_zero.mpr hg
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdiff)
    refine Ideal.mem_span_singleton.mpr ⟨g₀ + Polynomial.X * h, ?_⟩; rw [Polynomial.algebraMap_eq]
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [h2] at hh; linear_combination hh
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk _ p, by rw [quotientMap_map]; rfl⟩
  · have hq0 : q ((2 : Polynomial ℤ) * Polynomial.X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmap0 : map (2 : ℤ) q (of (2 : ℤ) (Polynomial ℤ) ((2 : Polynomial ℤ) * Polynomial.X)) =
        0 := by rw [map_of, hq0, map_zero]
    have hev := congrArg (eval (2 : ℤ) 2) (hinj (hmap0.trans (map_zero _).symm))
    rw [eval_of, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow] at hev
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hev
    have hc1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hr
    simp only [Polynomial.algebraMap_eq, ← map_pow, Polynomial.coeff_C_mul,
      show ((2 : Polynomial ℤ) * Polynomial.X) = Polynomial.C 2 * Polynomial.X by simp,
      Polynomial.coeff_X_one, mul_one] at hc1
    omega

end Witnesses

end weakCompletion

end TauCeti.Dagger
