module

public import PaperLib.Algebra.QuantumGroup.Quasitriangular.Basic
public import PaperLib.Algebra.QuantumGroup.Quasitriangular.Examples
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# The Drinfeld Element, Inner Square of the Antipode, and Ribbon Hopf Algebras

Over a commutative semiring `R` and an `R`-Hopf algebra `H` equipped with a universal $R$-matrix
`𝓡 : Bialgebra.UniversalRMatrix R H`, we formalize Drinfeld's canonical element `u`
(`drinfeldElem`), its explicit inverse `v` (`drinfeldInvElem`), the inner-automorphism formula
`S(S(h)) = u * h * u⁻¹` and bijectivity of the antipode `S`, the coproduct and Casimir centrality
laws of `u` and `u * S(u)`, ribbon elements (`IsRibbonElement`, `RibbonElement`) and their charmed
group-like pivot `g_ν = u * ν⁻¹`, and explicit models on Sweedler's `H₄(R)` and the Klein
four-group Hopf algebra `R[C₂ × C₂]`.

## Main declarations

- `Bialgebra.UniversalRMatrix.drinfeldElem`, `Bialgebra.UniversalRMatrix.drinfeldInvElem`,
  `Bialgebra.UniversalRMatrix.drinfeldUnit`, `Bialgebra.UniversalRMatrix.antipodeDrinfeldUnit`.
- `Bialgebra.UniversalRMatrix.mul_antipode_drinfeldElem_comul`,
  `Bialgebra.UniversalRMatrix.antipode_antipode_mul_drinfeldElem`,
  `Bialgebra.UniversalRMatrix.antipode_antipode_eq_conj`,
  `Bialgebra.UniversalRMatrix.antipode_bijective`,
  `Bialgebra.UniversalRMatrix.comul_drinfeldElem`,
  `Bialgebra.UniversalRMatrix.drinfeldElem_mul_antipode_mem_center`,
  `Bialgebra.UniversalRMatrix.comul_drinfeldElem_mul_antipode`.
- `Bialgebra.UniversalRMatrix.IsRibbonElement`, `Bialgebra.UniversalRMatrix.isRibbonElement_iff`,
  `Bialgebra.UniversalRMatrix.RibbonElement`,
  `Bialgebra.UniversalRMatrix.RibbonElement.charmedUnit`,
  `Bialgebra.UniversalRMatrix.RibbonElement.isGroupLikeElem_charmedUnit`,
  `Bialgebra.UniversalRMatrix.RibbonElement.antipode_antipode_eq_charmedUnit_conj`.
- `HopfAlgebra.SweedlerFour.radfordRMatrix_drinfeldElem`,
  `HopfAlgebra.SweedlerFour.radfordRibbonOne`,
  `HopfAlgebra.SweedlerFour.not_isRibbonElement_neg_one`,
  `Bialgebra.UniversalRMatrix.kleinFourRMatrix_drinfeldElem`,
  `Bialgebra.UniversalRMatrix.kleinFourRibbon`.
-/

@[expose] public section
open scoped TensorProduct
open PaperLib.Algebra.TensorProduct
  (include12 include13 include23 include12_tmul include13_tmul include23_tmul)

namespace Bialgebra.UniversalRMatrix
section TriangularMonodromy
variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
/-- For a triangular universal $R$-matrix `𝓡`, the monodromy unit `𝓡.monodromyUnit` equals `1`. -/
theorem IsTriangular.monodromyUnit_eq_one {𝓡 : UniversalRMatrix R B} (h : 𝓡.IsTriangular) :
    𝓡.monodromyUnit = 1 := by rw [monodromyUnit_def, (isTriangular_iff 𝓡).mp h]
end TriangularMonodromy

section DrinfeldElement
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- The Drinfeld element `u = m_H((S ⊗ id_H)(τ(ℛ)))` of an `R`-Hopf algebra `H` equipped with a
universal $R$-matrix `𝓡`. -/
def drinfeldElem (𝓡 : UniversalRMatrix R H) : H :=
  LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H (_root_.TensorProduct.comm R H H 𝓡.rElem))

/-- Equational definition of `Bialgebra.UniversalRMatrix.drinfeldElem`. -/
theorem drinfeldElem_def (𝓡 : UniversalRMatrix R H) : 𝓡.drinfeldElem =
    LinearMap.mul' R H
      ((HopfAlgebra.antipode R).rTensor H (_root_.TensorProduct.comm R H H 𝓡.rElem)) := rfl

/-- The explicit inverse candidate `v = m_H((id_H ⊗ S²)(τ(ℛ)))` of `𝓡.drinfeldElem`. -/
def drinfeldInvElem (𝓡 : UniversalRMatrix R H) : H :=
  LinearMap.mul' R H (((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)).lTensor H
    (_root_.TensorProduct.comm R H H 𝓡.rElem))

/-- Equational definition of `Bialgebra.UniversalRMatrix.drinfeldInvElem`. -/
theorem drinfeldInvElem_def (𝓡 : UniversalRMatrix R H) : 𝓡.drinfeldInvElem =
    LinearMap.mul' R H (((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)).lTensor H
      (_root_.TensorProduct.comm R H H 𝓡.rElem)) := rfl

private def psiMap : H ⊗[R] H →ₗ[R] H :=
  LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H ∘ₗ
    (_root_.TensorProduct.comm R H H).toLinearMap

private lemma psiMap_tmul (a b : H) : psiMap (R := R) (a ⊗ₜ[R] b) = HopfAlgebra.antipode R b * a :=
  rfl

private lemma psiMap_rElem (𝓡 : UniversalRMatrix R H) : psiMap 𝓡.rElem = 𝓡.drinfeldElem := rfl

private lemma psiMap_mul_tmul (w : H ⊗[R] H) (a b : H) :
    psiMap (w * (a ⊗ₜ[R] b)) = HopfAlgebra.antipode R b * psiMap w * a := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, psiMap_tmul, psiMap_tmul,
      HopfAlgebra.antipode_mul_antidistrib, mul_assoc, mul_assoc, mul_assoc]
  | add u v hu hv => rw [add_mul, map_add, map_add, mul_add, add_mul, hu, hv]

/-- Sweedler contraction identity `∑_{(h)} S(h_{(2)}) * u * h_{(1)} = ε(h) • u` for the Drinfeld
element `u = 𝓡.drinfeldElem`. -/
theorem mul_antipode_drinfeldElem_comul (𝓡 : UniversalRMatrix R H) (h : H) :
    LinearMap.mul' R H (((LinearMap.mulRight R 𝓡.drinfeldElem).comp
      (HopfAlgebra.antipode R)).rTensor H (_root_.TensorProduct.comm R H H (Coalgebra.comul h))) =
      Coalgebra.counit (R := R) h • 𝓡.drinfeldElem := by
  have hL (w : H ⊗[R] H) :
      psiMap (_root_.TensorProduct.comm R H H (Coalgebra.comul h) * w) =
        Coalgebra.counit (R := R) h • psiMap w := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      have hc (z : H ⊗[R] H) : psiMap (_root_.TensorProduct.comm R H H z * (p ⊗ₜ[R] q)) =
          HopfAlgebra.antipode R q *
            LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H z) * p := by
        induction z using _root_.TensorProduct.inductionOn with
        | tmul a b =>
          rw [_root_.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, psiMap_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, HopfAlgebra.antipode_mul_antidistrib,
            mul_assoc, mul_assoc, mul_assoc]
        | add u v hu hv =>
          rw [map_add, add_mul, map_add, map_add, map_add, mul_add, add_mul, hu, hv]
      rw [hc, HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, smul_mul_assoc, psiMap_tmul]
    | add u v hu hv => rw [mul_add, map_add, map_add, smul_add, hu, hv]
  have hR (z : H ⊗[R] H) : psiMap (𝓡.rElem * z) = LinearMap.mul' R H
      (((LinearMap.mulRight R 𝓡.drinfeldElem).comp (HopfAlgebra.antipode R)).rTensor H
        (_root_.TensorProduct.comm R H H z)) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      rw [psiMap_mul_tmul, psiMap_rElem, _root_.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mul'_apply]
    | add u v hu hv => rw [mul_add, map_add, map_add, map_add, map_add, hu, hv]
  have hcomm := congrArg psiMap (𝓡.comulOp_mul_rElem h).symm
  rwa [hL, psiMap_rElem, hR] at hcomm

/-- Drinfeld's intertwining law `S(S(h)) * u = u * h` for every `h : H`. -/
theorem antipode_antipode_mul_drinfeldElem (𝓡 : UniversalRMatrix R H) (h : H) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R h) * 𝓡.drinfeldElem = 𝓡.drinfeldElem * h := by
  let S := HopfAlgebra.antipode R (A := H)
  let S2 := S.comp S
  let f : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ
    ((LinearMap.mulRight R 𝓡.drinfeldElem).comp S).rTensor H ∘ₗ
    (_root_.TensorProduct.comm R H H).toLinearMap
  let T : (H ⊗[R] H) ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ _root_.TensorProduct.map S2 f ∘ₗ
    (_root_.TensorProduct.comm R (H ⊗[R] H) H).toLinearMap
  have hL (z : H ⊗[R] H) : T (Coalgebra.comul.rTensor H z) =
      S2 (_root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H z)) * 𝓡.drinfeldElem := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      have hf : f (Coalgebra.comul p) = Coalgebra.counit (R := R) p • 𝓡.drinfeldElem :=
        𝓡.mul_antipode_drinfeldElem_comul p
      simp only [T, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        _root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        _root_.TensorProduct.lid_tmul, hf, map_smul, mul_smul_comm, smul_mul_assoc]
    | add u v hu hv => simp only [map_add, add_mul, hu, hv]
  have hR (z : H ⊗[R] H) :
      T ((_root_.TensorProduct.assoc R H H H).symm (Coalgebra.comul.lTensor H z)) =
        𝓡.drinfeldElem * _root_.TensorProduct.rid R H (Coalgebra.counit.lTensor H z) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      have hq (w : H ⊗[R] H) : T ((_root_.TensorProduct.assoc R H H H).symm (p ⊗ₜ[R] w)) =
          S (LinearMap.mul' R H (S.lTensor H w)) * 𝓡.drinfeldElem * p := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul y z =>
          simp only [T, f, S2, S, _root_.TensorProduct.assoc_symm_tmul, LinearMap.comp_apply,
            LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
            LinearMap.rTensor_tmul, LinearMap.mulRight_apply, LinearMap.mul'_apply,
            LinearMap.lTensor_tmul, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
        | add u v hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, add_mul, hu, hv]
      rw [LinearMap.lTensor_tmul, hq, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one, smul_mul_assoc,
        one_mul, smul_mul_assoc, ← mul_smul_comm, LinearMap.lTensor_tmul,
        _root_.TensorProduct.rid_tmul]
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
  have hco := congrArg T (Coalgebra.coassoc_symm_apply (R := R) h)
  rw [hR, hL, Coalgebra.lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul,
    Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul] at hco
  exact hco.symm

private def antipodeSqAlgHom : H →ₐ[R] H :=
  AlgHom.ofLinearMap ((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)) (by simp)
    (fun a b ↦ by simp [HopfAlgebra.antipode_mul_antidistrib])

/-- Left inverse law `v * u = 1` for `v = 𝓡.drinfeldInvElem` and `u = 𝓡.drinfeldElem`. -/
@[simp, grind =] theorem drinfeldInvElem_mul_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    𝓡.drinfeldInvElem * 𝓡.drinfeldElem = 1 := by
  let S := HopfAlgebra.antipode R (A := H)
  have hcomm : _root_.TensorProduct.comm R H H 𝓡.rElem =
      S.rTensor H (_root_.TensorProduct.comm R H H 𝓡.invElem) := by
    rw [← 𝓡.lTensor_antipode_invElem]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      (_root_.TensorProduct.comm R H H).toLinearMap ∘ₗ S.lTensor H =
        S.rTensor H ∘ₗ (_root_.TensorProduct.comm R H H).toLinearMap) 𝓡.invElem
  have hv (z : H ⊗[R] H) :
      LinearMap.mul' R H ((S.comp S).lTensor H (S.rTensor H (_root_.TensorProduct.comm R H H z))) *
          𝓡.drinfeldElem = psiMap (𝓡.rElem * z) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      rw [_root_.TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.comp_apply, LinearMap.mul'_apply, mul_assoc,
        𝓡.antipode_antipode_mul_drinfeldElem c, ← mul_assoc, psiMap_mul_tmul, psiMap_rElem]
    | add u v hu hv => simp only [map_add, add_mul, mul_add, hu, hv]
  rw [drinfeldInvElem_def, hcomm, hv, 𝓡.rElem_mul_invElem, Algebra.TensorProduct.one_def,
    psiMap_tmul, HopfAlgebra.antipode_one, one_mul]

/-- The inverse Drinfeld element `v = 𝓡.drinfeldInvElem` is fixed by `S²`. -/
@[simp, grind =] theorem antipode_antipode_drinfeldInvElem (𝓡 : UniversalRMatrix R H) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R 𝓡.drinfeldInvElem) = 𝓡.drinfeldInvElem := by
  let S2 : H →ₐ[R] H := antipodeSqAlgHom
  have hS2R : _root_.TensorProduct.map S2.toLinearMap S2.toLinearMap 𝓡.rElem = 𝓡.rElem := by
    change _root_.TensorProduct.map ((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R))
      ((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)) 𝓡.rElem = 𝓡.rElem
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply, 𝓡.map_antipode_rElem,
      𝓡.map_antipode_rElem]
  have hpush (z : H ⊗[R] H) :
      S2 (LinearMap.mul' R H (S2.toLinearMap.lTensor H (_root_.TensorProduct.comm R H H z))) =
        LinearMap.mul' R H (S2.toLinearMap.lTensor H (_root_.TensorProduct.comm R H H
          (_root_.TensorProduct.map S2.toLinearMap S2.toLinearMap z))) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      simp only [_root_.TensorProduct.comm_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        LinearMap.mul'_apply, map_mul, _root_.TensorProduct.map_tmul]
    | add u v hu hv => simp only [map_add, hu, hv]
  change S2 𝓡.drinfeldInvElem = 𝓡.drinfeldInvElem
  rw [drinfeldInvElem_def]
  exact (hpush 𝓡.rElem).trans (by rw [hS2R]; rfl)

/-- Right inverse law `u * v = 1` for `u = 𝓡.drinfeldElem` and `v = 𝓡.drinfeldInvElem`. -/
@[simp, grind =] theorem drinfeldElem_mul_drinfeldInvElem (𝓡 : UniversalRMatrix R H) :
    𝓡.drinfeldElem * 𝓡.drinfeldInvElem = 1 := by
  rw [← 𝓡.antipode_antipode_mul_drinfeldElem 𝓡.drinfeldInvElem,
    𝓡.antipode_antipode_drinfeldInvElem, 𝓡.drinfeldInvElem_mul_drinfeldElem]

/-- Bundled Drinfeld unit `u ∈ Hˣ` with `u⁻¹ = 𝓡.drinfeldInvElem`. -/
def drinfeldUnit (𝓡 : UniversalRMatrix R H) : Hˣ :=
  ⟨𝓡.drinfeldElem, 𝓡.drinfeldInvElem, 𝓡.drinfeldElem_mul_drinfeldInvElem,
    𝓡.drinfeldInvElem_mul_drinfeldElem⟩

/-- Coercion of `𝓡.drinfeldUnit` to `H` is `𝓡.drinfeldElem`. -/
@[simp, grind =] theorem coe_drinfeldUnit (𝓡 : UniversalRMatrix R H) :
    (𝓡.drinfeldUnit : H) = 𝓡.drinfeldElem := rfl

/-- Coercion of `𝓡.drinfeldUnit⁻¹` to `H` is `𝓡.drinfeldInvElem`. -/
@[simp, grind =] theorem coe_inv_drinfeldUnit (𝓡 : UniversalRMatrix R H) :
    ((𝓡.drinfeldUnit⁻¹ : Hˣ) : H) = 𝓡.drinfeldInvElem := rfl

/-- Drinfeld's inner-square theorem: `S(S(h)) = u * h * u⁻¹` for every `h : H`. -/
theorem antipode_antipode_eq_conj (𝓡 : UniversalRMatrix R H) (h : H) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R h) =
      (𝓡.drinfeldUnit : H) * h * ((𝓡.drinfeldUnit⁻¹ : Hˣ) : H) := by
  rw [coe_drinfeldUnit, coe_inv_drinfeldUnit, ← 𝓡.antipode_antipode_mul_drinfeldElem h,
    mul_assoc, 𝓡.drinfeldElem_mul_drinfeldInvElem, mul_one]

/-- The antipode `S : H →ₗ[R] H` of any quasitriangular `R`-Hopf algebra is bijective. -/
theorem antipode_bijective (𝓡 : UniversalRMatrix R H) :
    Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode 𝓡.antipode_antipode_eq_conj

/-- The Drinfeld element `u = 𝓡.drinfeldElem` is invariant under `S²`: `S(S(u)) = u`. -/
@[simp, grind =] theorem antipode_antipode_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R 𝓡.drinfeldElem) = 𝓡.drinfeldElem := by
  rw [𝓡.antipode_antipode_eq_conj, coe_drinfeldUnit, coe_inv_drinfeldUnit, mul_assoc,
    𝓡.drinfeldElem_mul_drinfeldInvElem, mul_one]

/-- Counit normalization `ε(u) = 1` of the Drinfeld element `u = 𝓡.drinfeldElem`. -/
@[simp, grind =] theorem counit_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    Coalgebra.counit (R := R) 𝓡.drinfeldElem = 1 := by
  have heq : Coalgebra.counit (R := R) ∘ₗ psiMap (H := H) =
      Coalgebra.counit ∘ₗ (_root_.TensorProduct.lid R H).toLinearMap ∘ₗ
        Coalgebra.counit.rTensor H :=
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, psiMap_tmul, Bialgebra.counit_mul,
        HopfAlgebra.counit_antipode, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        _root_.TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm]
  have h1 := LinearMap.congr_fun heq 𝓡.rElem
  simpa only [LinearMap.comp_apply, psiMap_rElem, LinearEquiv.coe_coe,
    𝓡.lid_rTensor_counit_rElem, Bialgebra.counit_one] using h1

/-- Counit normalization `ε(u⁻¹) = 1` of the inverse Drinfeld element `v = 𝓡.drinfeldInvElem`. -/
@[simp, grind =] theorem counit_drinfeldInvElem (𝓡 : UniversalRMatrix R H) :
    Coalgebra.counit (R := R) 𝓡.drinfeldInvElem = 1 := by
  have h := congrArg (Coalgebra.counit (R := R)) 𝓡.drinfeldElem_mul_drinfeldInvElem
  rwa [Bialgebra.counit_mul, Bialgebra.counit_one, 𝓡.counit_drinfeldElem, one_mul] at h

/-- Coproduct formula `Δ(u) = (ℛ₂₁ * ℛ)⁻¹ * (u ⊗ u)` for the Drinfeld element `u`. -/
theorem comul_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    Coalgebra.comul 𝓡.drinfeldElem =
      ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) *
        (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) := by
  let S := HopfAlgebra.antipode R (A := H)
  let ΔS : H →ₗ[R] H ⊗[R] H := Coalgebra.comul ∘ₗ S
  let Θ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    LinearMap.mul' R (H ⊗[R] H) ∘ₗ ΔS.rTensor (H ⊗[R] H) ∘ₗ
      (_root_.TensorProduct.comm R (H ⊗[R] H) H).toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc R H H H).symm.toLinearMap
  let W : H ⊗[R] H →ₗ[R] H ⊗[R] H := LinearMap.mul' R (H ⊗[R] H) ∘ₗ
    _root_.TensorProduct.map ΔS
      (Algebra.TensorProduct.includeLeft (R := R) (A := H) (B := H)).toLinearMap ∘ₗ
    (_root_.TensorProduct.comm R H H).toLinearMap
  have hΘL (z : H ⊗[R] H) : Θ (Algebra.TensorProduct.assoc R R R H H H
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) z)) =
      Coalgebra.comul (psiMap z) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      have hassoc : (_root_.TensorProduct.assoc R H H H).symm
          (Algebra.TensorProduct.assoc R R R H H H (Coalgebra.comul a ⊗ₜ[R] b)) =
          Coalgebra.comul a ⊗ₜ[R] b :=
        (_root_.TensorProduct.assoc R H H H).symm_apply_apply (Coalgebra.comul a ⊗ₜ[R] b)
      simp only [Θ, ΔS, S, psiMap_tmul, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
        AlgHom.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hassoc,
        _root_.TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        Bialgebra.comul_mul]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hW : W 𝓡.rElem = 𝓡.invElem * (𝓡.drinfeldElem ⊗ₜ[R] 1) := by
    let Κ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := _root_.TensorProduct.map psiMap S ∘ₗ
      (_root_.TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R H H).toLinearMap.lTensor H
    have hΚL (z : H ⊗[R] H) :
        Κ ((Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)) z) = W z := by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul a b =>
        have hw (w : H ⊗[R] H) : Κ (a ⊗ₜ[R] w) =
            _root_.TensorProduct.map S S (_root_.TensorProduct.comm R H H w) * (a ⊗ₜ[R] 1) := by
          induction w using _root_.TensorProduct.inductionOn with
          | tmul y z =>
            simp only [Κ, S, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
              _root_.TensorProduct.comm_tmul, _root_.TensorProduct.assoc_symm_tmul,
              _root_.TensorProduct.map_tmul, psiMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one]
          | add u v hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, add_mul, hu, hv]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
          hw, W, ΔS, S, LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
          _root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.includeLeft_apply, LinearMap.mul'_apply,
          TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
      | add u v hu hv => simp only [map_add, hu, hv]
    have hΚR (u₂ u₁ : H ⊗[R] H) :
        Κ (include13 H u₁ * include12 H u₂) =
          _root_.TensorProduct.map (LinearMap.mulLeft R (psiMap u₁)) S u₂ := by
      induction u₂ using _root_.TensorProduct.inductionOn with
      | tmul p₂ q₂ =>
        induction u₁ using _root_.TensorProduct.inductionOn with
        | tmul p₁ q₁ =>
          simp only [Κ, include13_tmul, include12_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.comp_apply,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
            _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.map_tmul, psiMap_tmul,
            LinearMap.mulLeft_apply, mul_assoc]
        | add w₁ w₂ hw₁ hw₂ =>
          rw [map_add, add_mul, map_add, hw₁, hw₂, map_add]
          simp only [_root_.TensorProduct.map_tmul, LinearMap.mulLeft_apply, add_mul,
            _root_.TensorProduct.add_tmul]
      | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, map_add]
    have hmul_u (z : H ⊗[R] H) : _root_.TensorProduct.map (LinearMap.mulLeft R 𝓡.drinfeldElem) S z =
        S.rTensor H (_root_.TensorProduct.map S S z) * (𝓡.drinfeldElem ⊗ₜ[R] 1) := by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul p q =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.rTensor_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, S, ← 𝓡.antipode_antipode_mul_drinfeldElem p]
      | add v₁ v₂ hv₁ hv₂ => rw [map_add, hv₁, hv₂, map_add, map_add, add_mul]
    have hstep := congrArg Κ 𝓡.comul_right_rElem
    rwa [hΚL, hΚR, psiMap_rElem, hmul_u, 𝓡.map_antipode_rElem, 𝓡.rTensor_antipode_rElem] at hstep
  have hW_comm : _root_.TensorProduct.comm R H H (W 𝓡.rElem) =
      _root_.TensorProduct.comm R H H 𝓡.invElem * (1 ⊗ₜ[R] 𝓡.drinfeldElem) := by
    have h := congrArg (Algebra.TensorProduct.comm R H H) hW; rw [map_mul] at h; exact h
  have hΘR (u₂ u₁ : H ⊗[R] H) :
      Θ (include13 H u₁ * include23 H u₂) =
        LinearMap.mul' R (H ⊗[R] H) (_root_.TensorProduct.map
          ((LinearMap.mulRight R (W u₁)).comp ΔS)
          (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H)).toLinearMap
          (_root_.TensorProduct.comm R H H u₂)) := by
    induction u₂ using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      induction u₁ using _root_.TensorProduct.inductionOn with
      | tmul a b =>
        have hΔS : ΔS (b * d) = ΔS d * ΔS b := by
          simp only [ΔS, S, LinearMap.comp_apply, HopfAlgebra.antipode_mul_antidistrib,
            Bialgebra.comul_mul]
        have hac : a ⊗ₜ[R] c = (a ⊗ₜ[R] (1 : H)) * (1 ⊗ₜ[R] c) := by simp
        simp only [Θ, W, include13_tmul, include23_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.comp_apply,
          _root_.TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, _root_.TensorProduct.map_tmul,
          LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, hΔS]
        rw [hac, mul_assoc, mul_assoc, ← mul_assoc (ΔS b)]
      | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add, add_mul, map_add, hw₁, hw₂, map_add]
        simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
          LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.includeRight_apply, LinearMap.mul'_apply, mul_add, add_mul]
    | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, ← map_add, ← map_add, ← map_add]
  have hEnd (z : H ⊗[R] H) :
      LinearMap.mul' R (H ⊗[R] H) (_root_.TensorProduct.map
          ((LinearMap.mulRight R (W 𝓡.rElem)).comp ΔS)
          (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H)).toLinearMap
          (_root_.TensorProduct.comm R H H z)) =
        𝓡.invElem * _root_.TensorProduct.comm R H H (W z) * (𝓡.drinfeldElem ⊗ₜ[R] 1) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      have hcomm_uc : (𝓡.drinfeldElem ⊗ₜ[R] (1 : H)) * (1 ⊗ₜ[R] c) =
          (1 ⊗ₜ[R] c) * (𝓡.drinfeldElem ⊗ₜ[R] 1) := by simp
      have hWcd : _root_.TensorProduct.comm R H H (W (c ⊗ₜ[R] d)) =
          _root_.TensorProduct.comm R H H (ΔS d) * (1 ⊗ₜ[R] c) := by
        change (Algebra.TensorProduct.comm R H H) (ΔS d * (c ⊗ₜ[R] 1)) = _; rw [map_mul]; rfl
      simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply, LinearMap.mul'_apply, hW, hWcd]
      calc ΔS d * (𝓡.invElem * (𝓡.drinfeldElem ⊗ₜ[R] 1)) * (1 ⊗ₜ[R] c)
          = (Coalgebra.comul (S d) * 𝓡.invElem) * ((𝓡.drinfeldElem ⊗ₜ[R] 1) * (1 ⊗ₜ[R] c)) := by
              simp only [ΔS, LinearMap.comp_apply, mul_assoc]
        _ = (𝓡.invElem * _root_.TensorProduct.comm R H H (ΔS d)) *
              ((1 ⊗ₜ[R] c) * (𝓡.drinfeldElem ⊗ₜ[R] 1)) := by
              rw [𝓡.comul_mul_invElem (S d), hcomm_uc]; rfl
        _ = 𝓡.invElem * (_root_.TensorProduct.comm R H H (ΔS d) * (1 ⊗ₜ[R] c)) *
              (𝓡.drinfeldElem ⊗ₜ[R] 1) := by simp only [mul_assoc]
    | add v₁ v₂ hv₁ hv₂ =>
      rw [map_add, map_add, map_add, hv₁, hv₂, map_add, map_add, mul_add, add_mul]
  have hmain := congrArg Θ 𝓡.comul_left_rElem
  rw [hΘL, psiMap_rElem, hΘR, hEnd, hW_comm] at hmain; rw [coe_inv_monodromyUnit]
  exact hmain.trans
    (by simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])

/-- Monodromy coproduct law `(ℛ₂₁ * ℛ) * Δ(u) = u ⊗ u` for the Drinfeld element `u`. -/
theorem monodromy_mul_comul_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul 𝓡.drinfeldElem =
      𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem := by
  rw [𝓡.comul_drinfeldElem, ← mul_assoc, Units.mul_inv, one_mul]

/-- Commuted coproduct formula `Δ(u) = (u ⊗ u) * (ℛ₂₁ * ℛ)⁻¹` for the Drinfeld element `u`. -/
theorem comul_drinfeldElem_eq_mul_inv (𝓡 : UniversalRMatrix R H) :
    Coalgebra.comul 𝓡.drinfeldElem =
      (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) *
        ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) :=
  (Units.mul_left_inj 𝓡.monodromyUnit).mp <| by
    rw [mul_assoc, Units.inv_mul, mul_one, ← 𝓡.monodromy_mul_comul,
      𝓡.monodromy_mul_comul_drinfeldElem]

/-- Bundled unit `S(u) ∈ Hˣ` with inverse `S(u⁻¹) = S(𝓡.drinfeldInvElem)`. -/
def antipodeDrinfeldUnit (𝓡 : UniversalRMatrix R H) : Hˣ where
  val := HopfAlgebra.antipode R 𝓡.drinfeldElem
  inv := HopfAlgebra.antipode R 𝓡.drinfeldInvElem
  val_inv := by rw [← HopfAlgebra.antipode_mul_antidistrib, 𝓡.drinfeldInvElem_mul_drinfeldElem,
    HopfAlgebra.antipode_one]
  inv_val := by rw [← HopfAlgebra.antipode_mul_antidistrib, 𝓡.drinfeldElem_mul_drinfeldInvElem,
    HopfAlgebra.antipode_one]

/-- Coercion of `𝓡.antipodeDrinfeldUnit` to `H` is `S(u)`. -/
@[simp, grind =] theorem coe_antipodeDrinfeldUnit (𝓡 : UniversalRMatrix R H) :
    (𝓡.antipodeDrinfeldUnit : H) = HopfAlgebra.antipode R 𝓡.drinfeldElem := rfl

/-- Coercion of `𝓡.antipodeDrinfeldUnit⁻¹` to `H` is `S(u⁻¹)`. -/
@[simp, grind =] theorem coe_inv_antipodeDrinfeldUnit (𝓡 : UniversalRMatrix R H) :
    ((𝓡.antipodeDrinfeldUnit⁻¹ : Hˣ) : H) = HopfAlgebra.antipode R 𝓡.drinfeldInvElem := rfl

/-- Intertwining law `S(u) * S(S(y)) = y * S(u)` for `S(u)` against `S²`. -/
theorem antipode_drinfeldElem_mul_antipode_sq (𝓡 : UniversalRMatrix R H) (y : H) :
    HopfAlgebra.antipode R 𝓡.drinfeldElem * HopfAlgebra.antipode R (HopfAlgebra.antipode R y) =
      y * HopfAlgebra.antipode R 𝓡.drinfeldElem := by
  obtain ⟨z, rfl⟩ := 𝓡.antipode_bijective.surjective y
  have h := congrArg (HopfAlgebra.antipode R) (𝓡.antipode_antipode_mul_drinfeldElem z)
  rwa [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib] at h

/-- `u` and `S(u)` commute: `u * S(u) = S(u) * u`. -/
theorem drinfeldElem_mul_antipode_comm (𝓡 : UniversalRMatrix R H) :
    𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem =
      HopfAlgebra.antipode R 𝓡.drinfeldElem * 𝓡.drinfeldElem := by
  have h := 𝓡.antipode_drinfeldElem_mul_antipode_sq 𝓡.drinfeldElem
  rwa [𝓡.antipode_antipode_drinfeldElem, eq_comm] at h

/-- The Drinfeld Casimir product `u * S(u)` commutes with every element `h : H`. -/
theorem commute_drinfeldElem_mul_antipode (𝓡 : UniversalRMatrix R H) (h : H) :
    Commute (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) h := by
  obtain ⟨z, rfl⟩ := 𝓡.antipode_bijective.surjective h
  obtain ⟨y, rfl⟩ := 𝓡.antipode_bijective.surjective z
  change (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) *
      HopfAlgebra.antipode R (HopfAlgebra.antipode R y) =
    HopfAlgebra.antipode R (HopfAlgebra.antipode R y) *
      (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem)
  rw [mul_assoc, 𝓡.antipode_drinfeldElem_mul_antipode_sq y, ← mul_assoc,
    ← 𝓡.antipode_antipode_mul_drinfeldElem y, mul_assoc]

/-- The Drinfeld Casimir product `u * S(u)` lies in `Subsemiring.center H`. -/
theorem drinfeldElem_mul_antipode_mem_center (𝓡 : UniversalRMatrix R H) :
    𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem ∈ Subsemiring.center H :=
  Subsemiring.mem_center_iff.mpr fun h ↦ (𝓡.commute_drinfeldElem_mul_antipode h).symm.eq

/-- Counit normalization `ε(u * S(u)) = 1` of the Drinfeld Casimir product. -/
theorem counit_drinfeldElem_mul_antipode (𝓡 : UniversalRMatrix R H) :
    Coalgebra.counit (R := R) (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) = 1 := by
  rw [Bialgebra.counit_mul, HopfAlgebra.counit_antipode, 𝓡.counit_drinfeldElem, mul_one]

/-- Coproduct formula `Δ(S(u)) = (ℛ₂₁ * ℛ)⁻¹ * (S(u) ⊗ S(u))` for `S(u)`. -/
theorem comul_antipode_drinfeldElem (𝓡 : UniversalRMatrix R H) :
    Coalgebra.comul (HopfAlgebra.antipode R 𝓡.drinfeldElem) =
      ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) *
        (HopfAlgebra.antipode R 𝓡.drinfeldElem ⊗ₜ[R] HopfAlgebra.antipode R 𝓡.drinfeldElem) := by
  let SS := _root_.TensorProduct.map
    (HopfAlgebra.antipode R (A := H)) (HopfAlgebra.antipode R (A := H))
  have hanti (u v : H ⊗[R] H) : SS (u * v) = SS v * SS u := by
    simpa only [SS, _root_.TensorProduct.antipode_def,
      _root_.TensorProduct.AlgebraTensorModule.map_eq]
      using HopfAlgebra.antipode_mul_antidistrib (R := R) u v
  have hcomm_SS : SS (_root_.TensorProduct.comm R H H 𝓡.invElem) =
      _root_.TensorProduct.comm R H H 𝓡.invElem := by
    have h1 : SS (_root_.TensorProduct.comm R H H 𝓡.invElem) =
        _root_.TensorProduct.comm R H H (SS 𝓡.invElem) :=
      LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
        SS ∘ₗ (_root_.TensorProduct.comm R H H).toLinearMap =
          (_root_.TensorProduct.comm R H H).toLinearMap ∘ₗ SS) 𝓡.invElem
    rw [h1, 𝓡.map_antipode_invElem]
  rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, 𝓡.comul_drinfeldElem_eq_mul_inv,
    coe_inv_monodromyUnit]
  have hswap : _root_.TensorProduct.comm R H H
      ((𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) *
        (𝓡.invElem * _root_.TensorProduct.comm R H H 𝓡.invElem)) =
      (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) *
        (_root_.TensorProduct.comm R H H 𝓡.invElem * 𝓡.invElem) := by
    change (Algebra.TensorProduct.comm R H H) _ = _; rw [map_mul, map_mul]
    change _root_.TensorProduct.comm R H H (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) *
      (_root_.TensorProduct.comm R H H 𝓡.invElem *
        _root_.TensorProduct.comm R H H (_root_.TensorProduct.comm R H H 𝓡.invElem)) = _
    rw [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.comm_comm]
  change SS (_root_.TensorProduct.comm R H H _) = _
  rw [hswap, hanti, hanti, 𝓡.map_antipode_invElem, hcomm_SS]; rfl

/-- Coproduct formula `Δ(u * S(u)) = ((ℛ₂₁ * ℛ)²)⁻¹ * (u * S(u) ⊗ u * S(u))`. -/
theorem comul_drinfeldElem_mul_antipode (𝓡 : UniversalRMatrix R H) :
    Coalgebra.comul (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) =
      (((𝓡.monodromyUnit ^ 2)⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) *
        ((𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) ⊗ₜ[R]
          (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem)) := by
  let Qinv : H ⊗[R] H := ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H)
  let uu : H ⊗[R] H := 𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem
  let SuSu : H ⊗[R] H :=
    HopfAlgebra.antipode R 𝓡.drinfeldElem ⊗ₜ[R] HopfAlgebra.antipode R 𝓡.drinfeldElem
  have hcomm_u : uu * Qinv = Qinv * uu := by
    change (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) * _ = _
    rw [← 𝓡.comul_drinfeldElem_eq_mul_inv, 𝓡.comul_drinfeldElem]
  have hsq : (((𝓡.monodromyUnit ^ 2)⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) = Qinv * Qinv := by
    rw [sq, mul_inv_rev, Units.val_mul]
  rw [Bialgebra.comul_mul, 𝓡.comul_drinfeldElem, 𝓡.comul_antipode_drinfeldElem, hsq]
  change (Qinv * uu) * (Qinv * SuSu) = (Qinv * Qinv) * _
  calc (Qinv * uu) * (Qinv * SuSu) = Qinv * (uu * Qinv) * SuSu := by simp only [mul_assoc]
    _ = (Qinv * Qinv) * ((𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem) ⊗ₜ[R]
          (𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem)) := by
          rw [hcomm_u]; simp only [uu, SuSu, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
end DrinfeldElement

section RibbonHopfAlgebra
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- Predicate asserting that a unit `ν : Hˣ` is a **ribbon element** for `(H, 𝓡)`: `ν` is central
in `H`, `ν² = u * S(u)`, `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν`, `ε(ν) = 1`, and `S(ν) = ν`. -/
def IsRibbonElement (𝓡 : UniversalRMatrix R H) (ν : Hˣ) : Prop :=
  (∀ h : H, (ν : H) * h = h * (ν : H)) ∧
    (ν : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem ∧
    (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul (ν : H) = (ν : H) ⊗ₜ[R] (ν : H) ∧
    Coalgebra.counit (R := R) (ν : H) = 1 ∧ HopfAlgebra.antipode R (ν : H) = (ν : H)

/-- Characterization of `Bialgebra.UniversalRMatrix.IsRibbonElement` by centrality, the Casimir
square law, the monodromy coproduct law, counit normalization, and antipode invariance. -/
@[simp, grind =] theorem isRibbonElement_iff (𝓡 : UniversalRMatrix R H) (ν : Hˣ) :
    𝓡.IsRibbonElement ν ↔ (∀ h : H, (ν : H) * h = h * (ν : H)) ∧
      (ν : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem ∧
      (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul (ν : H) = (ν : H) ⊗ₜ[R] (ν : H) ∧
      Coalgebra.counit (R := R) (ν : H) = 1 ∧ HopfAlgebra.antipode R (ν : H) = (ν : H) := Iff.rfl

/-- Equivalent characterization of `IsRibbonElement` phrased via `Subsemiring.center H`. -/
theorem isRibbonElement_iff_mem_center (𝓡 : UniversalRMatrix R H) (ν : Hˣ) :
    𝓡.IsRibbonElement ν ↔ (ν : H) ∈ Subsemiring.center H ∧
      (ν : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem ∧
      (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul (ν : H) = (ν : H) ⊗ₜ[R] (ν : H) ∧
      Coalgebra.counit (R := R) (ν : H) = 1 ∧ HopfAlgebra.antipode R (ν : H) = (ν : H) := by
  rw [isRibbonElement_iff, Subsemiring.mem_center_iff]
  exact and_congr_left' ⟨fun h x ↦ (h x).symm, fun h x ↦ (h x).symm⟩

/-- Equivalent characterization of `IsRibbonElement` with solved coproduct
`Δ(ν) = (ℛ₂₁ * ℛ)⁻¹ * (ν ⊗ ν)`. -/
theorem isRibbonElement_iff_comul_eq (𝓡 : UniversalRMatrix R H) (ν : Hˣ) :
    𝓡.IsRibbonElement ν ↔ (∀ h : H, (ν : H) * h = h * (ν : H)) ∧
      (ν : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem ∧
      Coalgebra.comul (ν : H) =
        ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * ((ν : H) ⊗ₜ[R] (ν : H)) ∧
      Coalgebra.counit (R := R) (ν : H) = 1 ∧ HopfAlgebra.antipode R (ν : H) = (ν : H) := by
  rw [isRibbonElement_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h ↦ by rw [← h, ← mul_assoc, Units.inv_mul, one_mul],
    fun h ↦ by rw [h, ← mul_assoc, Units.mul_inv, one_mul]⟩

namespace IsRibbonElement
/-- A ribbon element `ν` commutes with every element `h : H`. -/
theorem mul_comm {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) (h : H) :
    (ν : H) * h = h * (ν : H) := hν.1 h

/-- Commutativity predicate `Commute (ν : H) h` for a ribbon element `ν`. -/
theorem commute {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) (h : H) :
    Commute (ν : H) h := hν.1 h

/-- A ribbon element `ν` lies in `Subsemiring.center H`. -/
theorem mem_center {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) :
    (ν : H) ∈ Subsemiring.center H := Subsemiring.mem_center_iff.mpr fun h ↦ (hν.1 h).symm

/-- Casimir square identity `ν² = u * S(u)` for a ribbon element `ν`. -/
theorem sq_eq_drinfeld_mul_antipode {𝓡 : UniversalRMatrix R H} {ν : Hˣ}
    (hν : 𝓡.IsRibbonElement ν) :
    (ν : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem := hν.2.1

/-- Monodromy coproduct law `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν` for a ribbon element `ν`. -/
theorem monodromy_mul_comul_eq {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) :
    (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul (ν : H) = (ν : H) ⊗ₜ[R] (ν : H) := hν.2.2.1

/-- Solved coproduct law `Δ(ν) = (ℛ₂₁ * ℛ)⁻¹ * (ν ⊗ ν)` for a ribbon element `ν`. -/
theorem comul_eq {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) :
    Coalgebra.comul (ν : H) =
      ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * ((ν : H) ⊗ₜ[R] (ν : H)) :=
  ((𝓡.isRibbonElement_iff_comul_eq ν).mp hν).2.2.1

/-- Counit normalization `ε(ν) = 1` for a ribbon element `ν`. -/
theorem counit_eq_one {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) :
    Coalgebra.counit (R := R) (ν : H) = 1 := hν.2.2.2.1

/-- Antipode invariance `S(ν) = ν` for a ribbon element `ν`. -/
theorem antipode_eq_self {𝓡 : UniversalRMatrix R H} {ν : Hˣ} (hν : 𝓡.IsRibbonElement ν) :
    HopfAlgebra.antipode R (ν : H) = (ν : H) := hν.2.2.2.2
end IsRibbonElement

/-- Bundled ribbon element `ν ∈ Hˣ` on a quasitriangular `R`-Hopf algebra `(H, 𝓡)`. -/
@[ext] structure RibbonElement (𝓡 : UniversalRMatrix R H) where
  /-- Underlying central invertible ribbon unit `ν ∈ Hˣ`. -/
  ribbonUnit : Hˣ
  /-- Centrality of `ν` in `H`: `ν * h = h * ν` for every `h : H`. -/
  mul_comm (h : H) : (ribbonUnit : H) * h = h * (ribbonUnit : H)
  /-- Casimir square identity `ν² = u * S(u)`. -/
  sq_eq_drinfeld_mul_antipode :
    (ribbonUnit : H) ^ 2 = 𝓡.drinfeldElem * HopfAlgebra.antipode R 𝓡.drinfeldElem
  /-- Monodromy coproduct identity `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν`. -/
  monodromy_mul_comul_eq :
    (𝓡.monodromyUnit : H ⊗[R] H) * Coalgebra.comul (ribbonUnit : H) =
      (ribbonUnit : H) ⊗ₜ[R] (ribbonUnit : H)
  /-- Counit normalization `ε(ν) = 1`. -/
  counit_eq_one : Coalgebra.counit (R := R) (ribbonUnit : H) = 1
  /-- Antipode invariance `S(ν) = ν`. -/
  antipode_eq_self : HopfAlgebra.antipode R (ribbonUnit : H) = (ribbonUnit : H)

namespace RibbonElement
/-- Construct a bundled `RibbonElement` from a unit satisfying `IsRibbonElement`. -/
def ofIsRibbonElement {𝓡 : UniversalRMatrix R H} (ν : Hˣ) (hν : 𝓡.IsRibbonElement ν) :
    𝓡.RibbonElement := ⟨ν, hν.1, hν.2.1, hν.2.2.1, hν.2.2.2.1, hν.2.2.2.2⟩

/-- The underlying unit of `ofIsRibbonElement ν hν` is `ν`. -/
@[simp, grind =] theorem ofIsRibbonElement_ribbonUnit {𝓡 : UniversalRMatrix R H} (ν : Hˣ)
    (hν : 𝓡.IsRibbonElement ν) : (ofIsRibbonElement ν hν).ribbonUnit = ν := rfl

/-- The underlying unit of any bundled `RibbonElement` satisfies `IsRibbonElement`. -/
theorem isRibbonElement_ribbonUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    𝓡.IsRibbonElement ν.ribbonUnit :=
  ⟨ν.mul_comm, ν.sq_eq_drinfeld_mul_antipode, ν.monodromy_mul_comul_eq, ν.counit_eq_one,
    ν.antipode_eq_self⟩

/-- Underlying element `ν ∈ H` of a bundled `RibbonElement`. -/
def elem {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) : H := ν.ribbonUnit.val

/-- Underlying inverse element `ν⁻¹ ∈ H` of a bundled `RibbonElement`. -/
def invElem {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) : H := (ν.ribbonUnit⁻¹ : Hˣ).val

/-- Equational definition of `RibbonElement.elem`. -/
theorem elem_def {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) : ν.elem = ν.ribbonUnit.val :=
  rfl

/-- Equational definition of `RibbonElement.invElem`. -/
theorem invElem_def {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    ν.invElem = (ν.ribbonUnit⁻¹ : Hˣ).val := rfl

/-- Underlying element of `ofIsRibbonElement ν hν`. -/
@[simp, grind =] theorem elem_ofIsRibbonElement {𝓡 : UniversalRMatrix R H} (ν : Hˣ)
    (hν : 𝓡.IsRibbonElement ν) : (ofIsRibbonElement ν hν).elem = ν.val := rfl

/-- Underlying inverse element of `ofIsRibbonElement ν hν`. -/
@[simp, grind =] theorem invElem_ofIsRibbonElement {𝓡 : UniversalRMatrix R H} (ν : Hˣ)
    (hν : 𝓡.IsRibbonElement ν) : (ofIsRibbonElement ν hν).invElem = (ν⁻¹ : Hˣ).val := rfl

/-- Right inverse identity `ν * ν⁻¹ = 1` for a bundled `RibbonElement`. -/
@[simp, grind =] theorem elem_mul_invElem {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    ν.elem * ν.invElem = 1 := ν.ribbonUnit.val_inv

/-- Left inverse identity `ν⁻¹ * ν = 1` for a bundled `RibbonElement`. -/
@[simp, grind =] theorem invElem_mul_elem {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    ν.invElem * ν.elem = 1 := ν.ribbonUnit.inv_val

/-- Commutativity `Commute (ν.ribbonUnit : H) h` of a bundled ribbon element. -/
theorem commute {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) (h : H) :
    Commute (ν.ribbonUnit : H) h := ν.mul_comm h

/-- Any bundled ribbon element lies in `Subsemiring.center H`. -/
theorem mem_center {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    (ν.ribbonUnit : H) ∈ Subsemiring.center H := ν.isRibbonElement_ribbonUnit.mem_center

/-- The inverse `ν⁻¹` of a bundled ribbon element commutes with every `h : H`. -/
theorem inv_mul_comm {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) (h : H) :
    ((ν.ribbonUnit⁻¹ : Hˣ) : H) * h = h * ((ν.ribbonUnit⁻¹ : Hˣ) : H) :=
  (ν.commute h).units_inv_left.eq

/-- Solved coproduct law `Δ(ν) = (ℛ₂₁ * ℛ)⁻¹ * (ν ⊗ ν)` for a bundled ribbon element. -/
theorem comul_eq {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.comul (ν.ribbonUnit : H) =
      ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) *
        ((ν.ribbonUnit : H) ⊗ₜ[R] (ν.ribbonUnit : H)) := ν.isRibbonElement_ribbonUnit.comul_eq

/-- Counit normalization `ε(ν⁻¹) = 1` for the inverse of a bundled ribbon element. -/
theorem counit_inv {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.counit (R := R) ((ν.ribbonUnit⁻¹ : Hˣ) : H) = 1 := by
  have h := congrArg (Coalgebra.counit (R := R)) ν.ribbonUnit.val_inv
  rwa [Bialgebra.counit_mul, Bialgebra.counit_one, ν.counit_eq_one, one_mul] at h

/-- Antipode invariance `S(ν⁻¹) = ν⁻¹` for the inverse of a bundled ribbon element. -/
theorem antipode_inv {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    HopfAlgebra.antipode R ((ν.ribbonUnit⁻¹ : Hˣ) : H) = ((ν.ribbonUnit⁻¹ : Hˣ) : H) :=
  (Units.mul_right_inj ν.ribbonUnit).mp <| by
    nth_rw 1 [← ν.antipode_eq_self]
    rw [← HopfAlgebra.antipode_mul_antidistrib, Units.inv_mul, HopfAlgebra.antipode_one,
      Units.mul_inv]

/-- The charmed group-like pivot `g_ν = u * ν⁻¹ ∈ Hˣ` of a ribbon element `ν`. -/
def charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) : Hˣ :=
  𝓡.drinfeldUnit * ν.ribbonUnit⁻¹

/-- Equational definition of `Bialgebra.UniversalRMatrix.RibbonElement.charmedUnit`. -/
theorem charmedUnit_def {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    ν.charmedUnit = 𝓡.drinfeldUnit * ν.ribbonUnit⁻¹ := rfl

/-- Coercion of `ν.charmedUnit` to `H` is `u * ν⁻¹`. -/
@[simp, grind =] theorem coe_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    (ν.charmedUnit : H) = 𝓡.drinfeldElem * ((ν.ribbonUnit⁻¹ : Hˣ) : H) := rfl

/-- Coercion of `ν.charmedUnit⁻¹` to `H` is `ν * u⁻¹`. -/
@[simp, grind =] theorem coe_inv_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    ((ν.charmedUnit⁻¹ : Hˣ) : H) = (ν.ribbonUnit : H) * 𝓡.drinfeldInvElem := by
  rw [charmedUnit_def, mul_inv_rev, inv_inv, Units.val_mul, coe_inv_drinfeldUnit]

/-- Coproduct of `ν⁻¹` with left monodromy factor: `Δ(ν⁻¹) = (ℛ₂₁ * ℛ) * (ν⁻¹ ⊗ ν⁻¹)`. -/
theorem comul_invElem_eq_monodromy_mul {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.comul ((ν.ribbonUnit⁻¹ : Hˣ) : H) =
      (𝓡.monodromyUnit : H ⊗[R] H) *
        (((ν.ribbonUnit⁻¹ : Hˣ) : H) ⊗ₜ[R] ((ν.ribbonUnit⁻¹ : Hˣ) : H)) :=
  𝓡.comul_inv_eq_monodromy_mul ν.ribbonUnit ν.monodromy_mul_comul_eq

/-- Coproduct of `ν⁻¹` with right monodromy factor: `Δ(ν⁻¹) = (ν⁻¹ ⊗ ν⁻¹) * (ℛ₂₁ * ℛ)`. -/
theorem comul_invElem {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.comul ((ν.ribbonUnit⁻¹ : Hˣ) : H) =
      (((ν.ribbonUnit⁻¹ : Hˣ) : H) ⊗ₜ[R] ((ν.ribbonUnit⁻¹ : Hˣ) : H)) *
        (𝓡.monodromyUnit : H ⊗[R] H) := by
  rw [ν.comul_invElem_eq_monodromy_mul]
  let w : H := ((ν.ribbonUnit⁻¹ : Hˣ) : H)
  have hcomm (z : H ⊗[R] H) : z * (w ⊗ₜ[R] w) = (w ⊗ₜ[R] w) * z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, w, ν.inv_mul_comm]
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  exact hcomm (𝓡.monodromyUnit : H ⊗[R] H)

/-- The charmed unit `g_ν = u * ν⁻¹` satisfies `Δ(g_ν) = g_ν ⊗ g_ν`. -/
theorem comul_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.comul (ν.charmedUnit : H) = (ν.charmedUnit : H) ⊗ₜ[R] (ν.charmedUnit : H) := by
  let w : H ⊗[R] H := ((ν.ribbonUnit⁻¹ : Hˣ) : H) ⊗ₜ[R] ((ν.ribbonUnit⁻¹ : Hˣ) : H)
  rw [coe_charmedUnit, Bialgebra.comul_mul, 𝓡.comul_drinfeldElem_eq_mul_inv,
    ν.comul_invElem_eq_monodromy_mul]
  calc ((𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) * ((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H)) *
        ((𝓡.monodromyUnit : H ⊗[R] H) * w)
      = (𝓡.drinfeldElem ⊗ₜ[R] 𝓡.drinfeldElem) *
          (((𝓡.monodromyUnit⁻¹ : (H ⊗[R] H)ˣ) : H ⊗[R] H) * (𝓡.monodromyUnit : H ⊗[R] H)) * w := by
            simp only [mul_assoc]
    _ = (𝓡.drinfeldElem * ((ν.ribbonUnit⁻¹ : Hˣ) : H)) ⊗ₜ[R]
          (𝓡.drinfeldElem * ((ν.ribbonUnit⁻¹ : Hˣ) : H)) := by
          rw [Units.inv_mul, mul_one]; simp only [w, Algebra.TensorProduct.tmul_mul_tmul]

/-- The charmed unit `g_ν = u * ν⁻¹` satisfies `ε(g_ν) = 1`. -/
theorem counit_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    Coalgebra.counit (R := R) (ν.charmedUnit : H) = 1 := by
  rw [coe_charmedUnit, Bialgebra.counit_mul, 𝓡.counit_drinfeldElem, ν.counit_inv, mul_one]

/-- The charmed pivot `g_ν = u * ν⁻¹` of a ribbon Hopf algebra is group-like. -/
theorem isGroupLikeElem_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    IsGroupLikeElem R (ν.charmedUnit : H) := ⟨ν.counit_charmedUnit, ν.comul_charmedUnit⟩

/-- Antipode inversion `S(g_ν) = g_ν⁻¹` of the charmed group-like pivot `g_ν`. -/
theorem antipode_charmedUnit {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement) :
    HopfAlgebra.antipode R (ν.charmedUnit : H) = ((ν.charmedUnit⁻¹ : Hˣ) : H) :=
  (Units.mul_right_inj ν.charmedUnit).mp <| by
    change (ν.charmedUnit : H) * HopfAlgebra.antipode R (ν.charmedUnit : H) =
      (ν.charmedUnit : H) * ((ν.charmedUnit⁻¹ : Hˣ) : H)
    rw [ν.isGroupLikeElem_charmedUnit.mul_antipode_cancel, Units.mul_inv]

/-- The charmed group-like pivot `g_ν = u * ν⁻¹` implements `S²` by conjugation:
`S(S(h)) = g_ν * h * g_ν⁻¹` for all `h : H`. -/
theorem antipode_antipode_eq_charmedUnit_conj {𝓡 : UniversalRMatrix R H} (ν : 𝓡.RibbonElement)
    (h : H) : HopfAlgebra.antipode R (HopfAlgebra.antipode R h) =
      (ν.charmedUnit : H) * h * ((ν.charmedUnit⁻¹ : Hˣ) : H) := by
  rw [coe_charmedUnit, coe_inv_charmedUnit, 𝓡.antipode_antipode_eq_conj, coe_drinfeldUnit,
    coe_inv_drinfeldUnit]
  calc 𝓡.drinfeldElem * h * 𝓡.drinfeldInvElem
      = 𝓡.drinfeldElem * (h * (((ν.ribbonUnit⁻¹ : Hˣ) : H) * (ν.ribbonUnit : H))) *
          𝓡.drinfeldInvElem := by rw [Units.inv_mul, mul_one]
    _ = (𝓡.drinfeldElem * ((ν.ribbonUnit⁻¹ : Hˣ) : H)) * h *
          ((ν.ribbonUnit : H) * 𝓡.drinfeldInvElem) := by
          rw [← mul_assoc h, ← ν.inv_mul_comm h]; simp only [mul_assoc]
end RibbonElement
end RibbonHopfAlgebra
end Bialgebra.UniversalRMatrix

namespace HopfAlgebra.SweedlerFour
section NegOneProperties
variable {R : Type*} [CommRing R]
/-- The unit `-1 ∈ H₄(R)ˣ` lies in the center of `HopfAlgebra.SweedlerFour R`. -/
theorem neg_one_mem_center :
    ((-1 : (SweedlerFour R)ˣ) : SweedlerFour R) ∈ Subsemiring.center (SweedlerFour R) := by
  rw [Units.val_neg, Units.val_one]
  exact Subsemiring.mem_center_iff.mpr fun h ↦ by rw [mul_neg_one, neg_one_mul]

/-- The antipode on `HopfAlgebra.SweedlerFour R` fixes `-1`: `S(-1) = -1`. -/
theorem antipode_neg_one :
    HopfAlgebra.antipode R ((-1 : (SweedlerFour R)ˣ) : SweedlerFour R) =
      ((-1 : (SweedlerFour R)ˣ) : SweedlerFour R) := by
  rw [Units.val_neg, Units.val_one, map_neg, HopfAlgebra.antipode_one]
end NegOneProperties

section RadfordRibbon
open Bialgebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)]
/-- On `(SweedlerFour R, radfordRMatrix μ)`, the Drinfeld element equals `g` independently of `μ`.
-/
@[simp, grind =] theorem radfordRMatrix_drinfeldElem (μ : R) :
    (radfordRMatrix μ).drinfeldElem = (g : SweedlerFour R) := by
  rw [UniversalRMatrix.drinfeldElem_def, radfordRMatrix_rElem, radfordRZero_def]
  simp only [map_add, map_sub, map_smul, _root_.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
    HopfAlgebra.antipode_one, antipode_g, antipode_x, antipode_gx, LinearMap.mul'_apply, one_mul,
    mul_one, g_mul_g, neg_mul, gx_mul_x, gx_mul_gx, x_mul_x, x_mul_gx, neg_zero, sub_zero,
    add_zero, smul_zero]
  rw [show (1 : SweedlerFour R) + g + g - 1 = (2 : R) • g by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- On `(SweedlerFour R, radfordRMatrix μ)`, the inverse Drinfeld element equals `g`. -/
@[simp, grind =] theorem radfordRMatrix_drinfeldInvElem (μ : R) :
    (radfordRMatrix μ).drinfeldInvElem = (g : SweedlerFour R) := by
  have h1 := (radfordRMatrix μ).drinfeldInvElem_mul_drinfeldElem
  rw [radfordRMatrix_drinfeldElem] at h1
  calc (radfordRMatrix μ).drinfeldInvElem
      = (radfordRMatrix μ).drinfeldInvElem * (g * g) := by rw [g_mul_g, mul_one]
    _ = ((radfordRMatrix μ).drinfeldInvElem * g) * g := by rw [mul_assoc]
    _ = g := by rw [h1, one_mul]

/-- The identity unit `1 ∈ H₄(R)ˣ` is a ribbon element for `(SweedlerFour R, radfordRMatrix μ)`. -/
theorem isRibbonElement_one_radfordRMatrix (μ : R) :
    (radfordRMatrix μ).IsRibbonElement 1 := by
  rw [UniversalRMatrix.isRibbonElement_iff]
  refine ⟨fun h ↦ by simp, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_one, one_pow, radfordRMatrix_drinfeldElem, antipode_g, g_mul_g]
  · rw [Units.val_one, (isTriangular_radfordRMatrix μ).monodromyUnit_eq_one, Units.val_one,
      one_mul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  · rw [Units.val_one, Bialgebra.counit_one]
  · rw [Units.val_one, HopfAlgebra.antipode_one]

/-- Bundled identity ribbon element `1` on `(SweedlerFour R, radfordRMatrix μ)`. -/
noncomputable def radfordRibbonOne (μ : R) : (radfordRMatrix μ).RibbonElement :=
  UniversalRMatrix.RibbonElement.ofIsRibbonElement 1 (isRibbonElement_one_radfordRMatrix μ)

/-- The underlying ribbon unit of `radfordRibbonOne μ` is `1`. -/
@[simp, grind =] theorem radfordRibbonOne_ribbonUnit (μ : R) :
    (radfordRibbonOne μ).ribbonUnit = 1 := rfl

/-- The charmed group-like pivot of `radfordRibbonOne μ` on `SweedlerFour R` is `g`. -/
theorem radfordRibbonOne_charmedUnit (μ : R) :
    ((radfordRibbonOne μ).charmedUnit : SweedlerFour R) = g := by
  rw [UniversalRMatrix.RibbonElement.coe_charmedUnit, radfordRibbonOne_ribbonUnit, inv_one,
    Units.val_one, mul_one, radfordRMatrix_drinfeldElem]

/-- The central involution `-1 ∈ H₄(R)ˣ` satisfies the Casimir square law `(-1)² = u * S(u)` for
`radfordRMatrix μ`. -/
theorem neg_one_sq_eq_radfordRMatrix_drinfeld_mul_antipode (μ : R) :
    ((-1 : (SweedlerFour R)ˣ) : SweedlerFour R) ^ 2 =
      (radfordRMatrix μ).drinfeldElem *
        HopfAlgebra.antipode R (radfordRMatrix μ).drinfeldElem := by
  rw [Units.val_neg, Units.val_one, neg_one_sq, radfordRMatrix_drinfeldElem, antipode_g, g_mul_g]

/-- Over any nontrivial commutative ring `R` with `2 ∈ Rˣ`, `-1 ∈ H₄(R)ˣ` is not a ribbon element
for `radfordRMatrix μ` (since `ε(-1) = -1 ≠ 1`). -/
theorem not_isRibbonElement_neg_one [Nontrivial R] (μ : R) :
    ¬ (radfordRMatrix μ).IsRibbonElement (-1) := by
  intro h
  have hc := h.counit_eq_one
  rw [Units.val_neg, Units.val_one, map_neg, Bialgebra.counit_one] at hc
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [hc]
      _ = 0 := neg_add_cancel 1
  exact one_ne_zero (((mul_invOf_self (2 : R)).symm.trans (congrArg (· * ⅟(2 : R)) h2)).trans
    (zero_mul _))
end RadfordRibbon

section RibbonWitnesses
open Bialgebra
/-- Positive `[Nontrivial]` witness for `UniversalRMatrix.IsRibbonElement` on `SweedlerFour ℚ`. -/
theorem exists_isRibbonElement_sweedlerFour :
    ∃ (𝓡 : UniversalRMatrix ℚ (SweedlerFour ℚ)) (ν : (SweedlerFour ℚ)ˣ),
      𝓡.IsRibbonElement ν := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨radfordRMatrix (0 : ℚ), 1, isRibbonElement_one_radfordRMatrix 0⟩

/-- Negative `[Nontrivial]` witness for `UniversalRMatrix.IsRibbonElement` on `SweedlerFour ℚ`. -/
theorem exists_not_isRibbonElement_sweedlerFour :
    ∃ (𝓡 : UniversalRMatrix ℚ (SweedlerFour ℚ)) (ν : (SweedlerFour ℚ)ˣ),
      ¬ 𝓡.IsRibbonElement ν := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨radfordRMatrix (0 : ℚ), -1, not_isRibbonElement_neg_one 0⟩
end RibbonWitnesses
end HopfAlgebra.SweedlerFour

namespace Bialgebra
section KleinFourRibbon
/-- The antipode on `R[C₂ × C₂]` fixes the first generator `g₁`. -/
@[simp, grind =] theorem antipode_kleinFourGenLeft {R : Type*} [CommSemiring R] :
    HopfAlgebra.antipode R (kleinFourGenLeft R) = kleinFourGenLeft R := by
  rw [kleinFourGenLeft_def, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
    LinearMap.id_apply, ← ofAdd_neg, show -((1 : ZMod 2), (0 : ZMod 2)) = (1, 0) by ext <;> decide]

/-- The antipode on `R[C₂ × C₂]` fixes the second generator `g₂`. -/
@[simp, grind =] theorem antipode_kleinFourGenRight {R : Type*} [CommSemiring R] :
    HopfAlgebra.antipode R (kleinFourGenRight R) = kleinFourGenRight R := by
  rw [kleinFourGenRight_def, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
    LinearMap.id_apply, ← ofAdd_neg, show -((0 : ZMod 2), (1 : ZMod 2)) = (0, 1) by ext <;> decide]

namespace UniversalRMatrix
/-- Explicit formula `u = ½ (1 + g₁ + g₂ - g₁ g₂)` for the Drinfeld element of
`kleinFourRMatrix R` on `R[C₂ × C₂]`. -/
@[simp, grind =] theorem kleinFourRMatrix_drinfeldElem (R : Type*) [CommRing R]
    [Invertible (2 : R)] : (kleinFourRMatrix R).drinfeldElem =
      ⅟(2 : R) • (1 + kleinFourGenLeft R + kleinFourGenRight R -
        kleinFourGenLeft R * kleinFourGenRight R) := by
  rw [drinfeldElem_def, kleinFourRMatrix_rElem, bicharInvolutionElem_def]
  simp only [map_smul, map_sub, map_add, _root_.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
    HopfAlgebra.antipode_one, antipode_kleinFourGenRight, LinearMap.mul'_apply, one_mul, mul_one]
  congr 1; ring

/-- The Drinfeld element of `kleinFourRMatrix R` is involutive: `u² = 1`. -/
theorem kleinFourRMatrix_drinfeldElem_sq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (kleinFourRMatrix R).drinfeldElem ^ 2 = 1 := by
  rw [kleinFourRMatrix_drinfeldElem, smul_pow]
  have hsq : (1 + kleinFourGenLeft R + kleinFourGenRight R -
      kleinFourGenLeft R * kleinFourGenRight R) ^ 2 =
        (4 : R) • (1 : MonoidAlgebra R KleinFourGroup) := by
    rw [Algebra.smul_def, map_ofNat]
    calc (1 + kleinFourGenLeft R + kleinFourGenRight R -
            kleinFourGenLeft R * kleinFourGenRight R) ^ 2
        = 1 + kleinFourGenLeft R ^ 2 + kleinFourGenRight R ^ 2 +
            kleinFourGenLeft R ^ 2 * kleinFourGenRight R ^ 2 +
            2 * kleinFourGenLeft R * (1 - kleinFourGenRight R ^ 2) +
            2 * kleinFourGenRight R * (1 - kleinFourGenLeft R ^ 2) := by ring
      _ = 4 * 1 := by rw [kleinFourGenLeft_sq, kleinFourGenRight_sq]; ring
  rw [hsq, smul_smul, show ⅟(2 : R) ^ 2 * 4 = 1 by
    calc ⅟(2 : R) ^ 2 * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self, mul_one], one_smul]

/-- Antipode invariance `S(u) = u` of the Drinfeld element of `kleinFourRMatrix R`. -/
theorem antipode_kleinFourRMatrix_drinfeldElem (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    HopfAlgebra.antipode R (kleinFourRMatrix R).drinfeldElem =
      (kleinFourRMatrix R).drinfeldElem := by
  rw [kleinFourRMatrix_drinfeldElem]
  simp only [map_smul, map_sub, map_add, HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_distrib,
    antipode_kleinFourGenLeft, antipode_kleinFourGenRight]

/-- On `(R[C₂ × C₂], kleinFourRMatrix R)`, the Drinfeld unit `u` is itself a ribbon element. -/
theorem isRibbonElement_kleinFourRMatrix_drinfeldUnit (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    (kleinFourRMatrix R).IsRibbonElement (kleinFourRMatrix R).drinfeldUnit := by
  rw [isRibbonElement_iff, coe_drinfeldUnit]
  exact ⟨fun h ↦ mul_comm _ h, by rw [antipode_kleinFourRMatrix_drinfeldElem, sq],
    (kleinFourRMatrix R).monodromy_mul_comul_drinfeldElem,
    (kleinFourRMatrix R).counit_drinfeldElem, antipode_kleinFourRMatrix_drinfeldElem R⟩

/-- Non-identity ribbon element `ν = u` on `(MonoidAlgebra R KleinFourGroup, kleinFourRMatrix R)`.
-/
noncomputable def kleinFourRibbon (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (kleinFourRMatrix R).RibbonElement :=
  RibbonElement.ofIsRibbonElement (kleinFourRMatrix R).drinfeldUnit
    (isRibbonElement_kleinFourRMatrix_drinfeldUnit R)

/-- The underlying ribbon unit of `kleinFourRibbon R` is `(kleinFourRMatrix R).drinfeldUnit`. -/
@[simp, grind =] theorem kleinFourRibbon_ribbonUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (kleinFourRibbon R).ribbonUnit = (kleinFourRMatrix R).drinfeldUnit := rfl

/-- Over any nontrivial commutative ring `R` (`2 ∈ Rˣ`), `(kleinFourRibbon R).ribbonUnit ≠ 1`. -/
theorem kleinFourRibbon_ribbonUnit_ne_one {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] : (kleinFourRibbon R).ribbonUnit ≠ 1 := by
  intro heq
  have hval := congrArg Units.val heq
  rw [kleinFourRibbon_ribbonUnit, coe_drinfeldUnit, Units.val_one,
    kleinFourRMatrix_drinfeldElem] at hval
  let c10 : MonoidAlgebra R KleinFourGroup →ₗ[R] R :=
    Finsupp.lapply (Multiplicative.ofAdd (1, 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hprod : kleinFourGenLeft R * kleinFourGenRight R =
      MonoidAlgebra.single (Multiplicative.ofAdd (1, 1)) 1 := by
    rw [kleinFourGenLeft_def, kleinFourGenRight_def, MonoidAlgebra.single_mul_single, mul_one,
      ← ofAdd_add, show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by ext <;> decide]
  rw [hprod] at hval
  have hc1 : c10 1 = 0 := by simp [c10, MonoidAlgebra.one_def]
  have hcL : c10 (kleinFourGenLeft R) = 1 := by simp [c10, kleinFourGenLeft_def]
  have hcR : c10 (kleinFourGenRight R) = 0 := by simp [c10, kleinFourGenRight_def]
  have hcP : c10 (MonoidAlgebra.single (Multiplicative.ofAdd (1, 1)) 1) = 0 := by simp [c10]
  have hc := congrArg (fun z ↦ (2 : R) * c10 z) hval
  simp only [map_smul, map_sub, map_add, hc1, hcL, hcR, hcP, smul_eq_mul, zero_add, add_zero,
    sub_zero, mul_zero, mul_one, mul_invOf_self] at hc
  exact one_ne_zero hc

/-- The charmed group-like pivot of `kleinFourRibbon R` is `1`. -/
@[simp, grind =] theorem kleinFourRibbon_charmedUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (kleinFourRibbon R).charmedUnit = 1 := by
  rw [RibbonElement.charmedUnit_def, kleinFourRibbon_ribbonUnit, mul_inv_cancel]
end UniversalRMatrix
end KleinFourRibbon
end Bialgebra

end
