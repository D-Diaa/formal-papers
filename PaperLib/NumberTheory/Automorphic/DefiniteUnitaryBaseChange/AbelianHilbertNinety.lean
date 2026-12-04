/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Adelic Hilbert-90 Norm-One Ratio and CM Tensor `*-`Isomorphisms

Over any CM number field $E$ with maximal totally real subfield $F = E^+$, this module proves
quadratic Hilbert's Theorem 90, the archimedean and split non-archimedean CM tensor $*$-ring
isomorphisms at arbitrary rank $n$, positive-definite Hermitian frame trivialization over
$\mathbb{C}$, abelian unitary Schur's lemma on arbitrary complete Hilbert spaces, and the
continuous adelic norm-one ratio homomorphism
$\mathrm{GL}_1(\mathbb{A}_E) \to \mathrm{U}(J)(\mathbb{A}_F)$ under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.glOfDetIsUnit`: invertible matrix
  promotion $M \in M_n(K) \mapsto \mathrm{GL}_n(K)$ from `IsUnit M.det`.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmArchimedeanTensorEquiv`:
  archimedean $*$-ring isomorphism $E \otimes_F F_{v_\infty} \simeq+* \mathbb{C}$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmSplitPlaceTensorEquiv`:
  split-place $*$-ring isomorphism $\mathrm{SwapProd}(E_w) \simeq+* E \otimes_F F_v$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.localHermitianGL`: local invertible
  Hermitian matrix $\iota_w(J) \in \mathrm{GL}_n(E_w)$ from `IsUnit J.det`.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmAdeleTensorEquiv`:
  global adelic $*$-ring isomorphism $E \otimes_F \mathbb{A}_F \simeq+* \mathbb{A}_E$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmAdeleTensorTopology`:
  canonical $\mathbb{A}_F$-module topology on $E \otimes_F \mathbb{A}_F$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ideleComplexConj`:
  continuous CM complex-conjugation involution on $\mathbb{A}_E^\times$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ideleNormOneRatioHom`:
  idele-level norm-one ratio homomorphism $\mathbb{A}_E^\times \to* \mathrm{U}(J)(\mathbb{A}_F)$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.adelicNormOneRatioHom`:
  continuous adelic norm-one ratio homomorphism $\mathrm{GL}_1(\mathbb{A}_E) \to*
  \mathrm{U}(J)(\mathbb{A}_F)$ sending $g$ ($z = \det g = g_{0,0}$) to $z \bar{z}^{-1}$.

## Main results

* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_mul_complexConj_inv_eq`:
  quadratic Hilbert's Theorem 90 over $E / F$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_gl_conj_eq_one_of_posDef`:
  unitary frame trivialization $C_\tau \tau(J) C_\tau^{\mathsf{H}} = I_n$ from `PosDef (J.map τ)`.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.map_cmSplitPlaceTensorEquiv_pair`:
  unconditional split-place Hermitian form compatibility at every split prime $v$ of $F$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_unitary_char_of_commGroup`:
  abelian unitary Schur's lemma on arbitrary complete Hilbert spaces.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.adelicNormOneRatioHom_rationalGLHom`:
  factorization of `adelicNormOneRatioHom` on $\mathrm{GL}_1(E)$ through $\mathrm{U}(J)(E)$.

## References

* D. Hilbert, *Die Theorie der algebraischen Zahlkörper*, *Jahresber. Deutsch. Math.-Verein.* 4
  (1897), 175–546, Satz 90.
* E. Artin and J. Tate, *Class Field Theory*, W. A. Benjamin, New York, 1967.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. 123, Princeton Univ. Press, 1990.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, *Astérisque* 336 (2011), 1–116,
  Cor. 5.3.
-/

public noncomputable section

open AutomorphicForm PaperLib.AutomorphicForm
open Complex IsDedekindDomain Matrix Module NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields
open scoped AdeleExtension AdicCompletionExtension BigOperators ComplexConjugate ComplexOrder
open scoped FiniteAdeleExtension InfiniteAdeleExtension InnerProductSpace MatrixGroups NumberField
open scoped RestrictedProduct TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Quadratic Hilbert's Theorem 90 and Local CM Tensor `*-`Algebra Splittings -/

section LocalSplittings

@[simp]
theorem val_glOfDetIsUnit {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) :
    (glOfDetIsUnit M hM).val = M :=
  rfl

private def ringEquivOfSurjectiveQuadraticTensor {F₀ E₀ K₀ B₀ : Type*}
    [Field F₀] [CommRing E₀] [Algebra F₀ E₀] [Field K₀] [Algebra F₀ K₀]
    [CommRing B₀] [Algebra K₀ B₀]
    (hquad : finrank F₀ E₀ = 2) (φ : TensorProduct F₀ E₀ K₀ →+* B₀)
    (hφ_smul : ∀ (c y : K₀) (x : E₀),
      φ (x ⊗ₜ[F₀] (c * y)) = algebraMap K₀ B₀ c * φ (x ⊗ₜ[F₀] y))
    (hdimB : finrank K₀ B₀ = 2) (hsurj : Function.Surjective φ) :
    TensorProduct F₀ E₀ K₀ ≃+* B₀ :=
  let ψ_fn : K₀ ⊗[F₀] E₀ → B₀ := fun t ↦ φ (Algebra.TensorProduct.comm F₀ K₀ E₀ t)
  let ψ_lin : K₀ ⊗[F₀] E₀ →ₗ[K₀] B₀ :=
    { toFun := ψ_fn
      map_add' := fun u v ↦ by dsimp only [ψ_fn]; rw [map_add, map_add]
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, Algebra.smul_def (R := K₀) (A := B₀)]
        refine TensorProduct.inductionOn z (fun y x ↦ ?_) (fun u v ihu ihv ↦ ?_)
        · dsimp only [ψ_fn]
          rw [TensorProduct.smul_tmul', Algebra.TensorProduct.comm_tmul,
            Algebra.TensorProduct.comm_tmul, smul_eq_mul, hφ_smul]
        · have hadd : ∀ a b, ψ_fn (a + b) = ψ_fn a + ψ_fn b := fun a b ↦ by
            dsimp only [ψ_fn]; rw [map_add, map_add]
          rw [smul_add, hadd, ihu, ihv, hadd, mul_add] }
  have hdim1 : finrank K₀ (K₀ ⊗[F₀] E₀) = 2 := by rw [Module.finrank_baseChange, hquad]
  have _ : FiniteDimensional K₀ (K₀ ⊗[F₀] E₀) :=
    Module.finite_of_finrank_pos (by rw [hdim1]; exact zero_lt_two)
  have _ : FiniteDimensional K₀ B₀ :=
    Module.finite_of_finrank_pos (by rw [hdimB]; exact zero_lt_two)
  have hinj_ψ : Function.Injective ψ_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim1.trans hdimB.symm)).mpr
      (hsurj.comp (Algebra.TensorProduct.comm F₀ K₀ E₀).surjective)
  have hcomm_inv : ∀ w : TensorProduct F₀ E₀ K₀,
      Algebra.TensorProduct.comm F₀ K₀ E₀ (Algebra.TensorProduct.comm F₀ E₀ K₀ w) = w :=
    fun w ↦ TensorProduct.inductionOn w (fun _ _ ↦ rfl)
      (fun _ _ ih1 ih2 ↦ by rw [map_add, map_add, ih1, ih2])
  have hinj : Function.Injective φ := fun u v huv ↦
    (Algebra.TensorProduct.comm F₀ E₀ K₀).injective <| hinj_ψ <| by
      change ψ_fn (Algebra.TensorProduct.comm F₀ E₀ K₀ u) =
        ψ_fn (Algebra.TensorProduct.comm F₀ E₀ K₀ v)
      dsimp only [ψ_fn]; rwa [hcomm_inv u, hcomm_inv v]
  RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

private lemma exists_complexConj_ne_self : ∃ θ : E, IsCMField.complexConj E θ ≠ θ := by
  by_contra hall; push Not at hall
  exact IsCMField.complexConj_ne_one E (AlgEquiv.ext hall)

/-- **Quadratic Hilbert's Theorem 90 over a CM Extension**: every norm-one element $u \in E$
satisfying $u \cdot \bar{u} = 1$ is of the form $e \cdot \bar{e}^{-1}$ for some $e \in E^\times$. -/
theorem exists_mul_complexConj_inv_eq {u : E} (hu : u * IsCMField.complexConj E u = 1) :
    ∃ e : Eˣ, (e : E) * (IsCMField.complexConj E (e : E))⁻¹ = u := by
  by_cases h1 : 1 + u = 0
  · obtain ⟨x, hx⟩ := exists_complexConj_ne_self (E := E)
    have hdiff : x - IsCMField.complexConj E x ≠ 0 := sub_ne_zero.mpr hx.symm
    refine ⟨Units.mk0 (x - IsCMField.complexConj E x) hdiff, ?_⟩
    have hconj : IsCMField.complexConj E (x - IsCMField.complexConj E x) =
        -(x - IsCMField.complexConj E x) := by
      rw [map_sub, IsCMField.complexConj_apply_apply, neg_sub]
    rw [Units.val_mk0, hconj, inv_neg, mul_neg, mul_inv_cancel₀ hdiff,
      eq_neg_of_add_eq_zero_right h1]
  · refine ⟨Units.mk0 (1 + u) h1, ?_⟩
    have hmul_id : u * (1 + IsCMField.complexConj E u) = 1 + u := by
      calc u * (1 + IsCMField.complexConj E u)
          = u + u * IsCMField.complexConj E u := by ring
        _ = 1 + u := by rw [hu, add_comm]
    have hconj_ne : 1 + IsCMField.complexConj E u ≠ 0 := fun hc0 ↦
      h1 (by rw [hc0, mul_zero] at hmul_id; exact hmul_id.symm)
    rw [Units.val_mk0, map_add, map_one, ← div_eq_mul_inv, div_eq_iff hconj_ne]
    exact hmul_id.symm

omit [IsCMField E] in
/-- **Archimedean Place-Compatibility Characterization**: for a complex embedding
$\tau : E \to+* \mathbb{C}$ and an archimedean place $v_\infty$ of $E^+$, `(InfinitePlace.mk τ)`
lies over $v_\infty$ if and only if $\tau|_{E^+} = v_\infty.\mathrm{embedding}$. -/
theorem infinitePlace_mk_liesOver_iff (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E)) :
    (InfinitePlace.mk τ).LiesOver v_inf ↔
      τ.comp (algebraMap (maximalRealSubfield E) E) = v_inf.embedding := by
  have hconj_v : ComplexEmbedding.conjugate v_inf.embedding = v_inf.embedding :=
    InfinitePlace.conjugate_embedding_eq_of_isReal (IsTotallyReal.isReal v_inf)
  refine ⟨fun hlo ↦ ?_, fun hcomp ↦ ⟨?_⟩⟩
  · have hcomap := InfinitePlace.LiesOver.comap_eq (InfinitePlace.mk τ) v_inf
    have hmk : InfinitePlace.mk (τ.comp (algebraMap (maximalRealSubfield E) E)) =
        InfinitePlace.mk v_inf.embedding := by
      rw [InfinitePlace.mk_embedding]
      ext r; change ‖τ (algebraMap (maximalRealSubfield E) E r)‖ = v_inf r; rw [← hcomap]; rfl
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact heq
    · ext r
      have hr : star (τ (algebraMap (maximalRealSubfield E) E r)) = v_inf.embedding r :=
        RingHom.congr_fun hconj r
      have hvr : star (v_inf.embedding r) = v_inf.embedding r := RingHom.congr_fun hconj_v r
      have hsr := congrArg star hr
      rwa [star_star, hvr] at hsr
  · ext r
    have hr : τ (algebraMap (maximalRealSubfield E) E r) = v_inf.embedding r :=
      RingHom.congr_fun hcomp r
    change ‖τ (algebraMap (maximalRealSubfield E) E r)‖ = v_inf r
    rw [hr, InfinitePlace.norm_embedding_eq]

omit [IsCMField E] in
private def cmArchimedeanTensorHom (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) :
    TensorProduct (maximalRealSubfield E) E v_inf.Completion →+* ℂ :=
  let F := maximalRealSubfield E
  let _ : Algebra F ℂ := v_inf.embedding.toAlgebra
  have hcomp := (infinitePlace_mk_liesOver_iff τ v_inf).mp hτ
  let τ_alg : E →ₐ[F] ℂ := { τ with commutes' := fun r ↦ RingHom.congr_fun hcomp r }
  let ext_alg : v_inf.Completion →ₐ[F] ℂ :=
    { InfinitePlace.Completion.extensionEmbedding v_inf with
      commutes' := fun r ↦ by
        rw [InfinitePlace.Completion.algebraMap_apply_eq_coe]
        change InfinitePlace.Completion.extensionEmbedding v_inf
          (WithAbs.toAbs v_inf.1 r : v_inf.Completion) = v_inf.embedding r
        rw [InfinitePlace.Completion.extensionEmbedding_coe]; rfl }
  (Algebra.TensorProduct.lift τ_alg ext_alg fun _ _ ↦ mul_comm _ _).toRingHom

/-- **Archimedean CM Tensor `*-`Ring Isomorphism**: for every complex embedding
$\tau : E \to+* \mathbb{C}$ lying over an archimedean place $v_\infty$ of $E^+$, the tensor product
$E \otimes_{E^+} E^+_{v_\infty}$ is canonically isomorphic as a $*$-ring to $\mathbb{C}$ via
$x \otimes y \mapsto \tau(x) \cdot \iota_{v_\infty}(y)$. -/
def cmArchimedeanTensorEquiv (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) :
    TensorProduct (maximalRealSubfield E) E v_inf.Completion ≃+* ℂ :=
  let F := maximalRealSubfield E
  have hv_real : v_inf.IsReal := IsTotallyReal.isReal v_inf
  let eR : v_inf.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hv_real
  let _ : Algebra v_inf.Completion ℂ :=
    (InfinitePlace.Completion.extensionEmbedding v_inf).toAlgebra
  let _ : Algebra v_inf.Completion ℝ := eR.toRingHom.toAlgebra
  have hsurj : Function.Surjective (cmArchimedeanTensorHom τ v_inf hτ) := by
    obtain ⟨θ, hθ_im⟩ : ∃ θ : E, (τ θ).im ≠ 0 := by
      by_contra hall; push Not at hall
      exact IsTotallyComplex.complexEmbedding_not_isReal τ
        (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ Complex.ext rfl (by simp [hall x])))
    intro z
    let b : ℝ := z.im / (τ θ).im
    let a : ℝ := z.re - b * (τ θ).re
    refine ⟨1 ⊗ₜ[F] eR.symm a + θ ⊗ₜ[F] eR.symm b, ?_⟩
    have heR : ∀ r : ℝ,
        InfinitePlace.Completion.extensionEmbedding v_inf (eR.symm r) = (r : ℂ) := fun r ↦ by
      rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv_real]
      exact congrArg Complex.ofReal (eR.apply_symm_apply r)
    change τ 1 * InfinitePlace.Completion.extensionEmbedding v_inf (eR.symm a) +
      τ θ * InfinitePlace.Completion.extensionEmbedding v_inf (eR.symm b) = z
    rw [map_one, one_mul, heR a, heR b]
    refine Complex.ext (by simp [a, mul_comm]) ?_
    simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, mul_zero, b]
    exact mul_div_cancel₀ z.im hθ_im
  have hdim2 : finrank v_inf.Completion ℂ = 2 := by
    have hcomp_alg : RingHom.comp (algebraMap ℝ ℂ) eR.toRingHom =
        algebraMap v_inf.Completion ℂ := RingHom.ext fun y ↦
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv_real y
    have _ : IsScalarTower v_inf.Completion ℝ ℂ := IsScalarTower.of_algebraMap_eq' hcomp_alg.symm
    let e_lin : v_inf.Completion ≃ₗ[v_inf.Completion] ℝ :=
      { eR with map_smul' := fun c y ↦ map_mul eR c y }
    have hfr1 : finrank v_inf.Completion ℝ = 1 := by rw [← e_lin.finrank_eq, Module.finrank_self]
    have _ : FiniteDimensional v_inf.Completion ℝ :=
      Module.finite_of_finrank_pos (by rw [hfr1]; exact zero_lt_one)
    have _ : FiniteDimensional v_inf.Completion ℂ := Module.Finite.trans ℝ ℂ
    rw [← Module.finrank_mul_finrank v_inf.Completion ℝ ℂ, hfr1, one_mul,
      Complex.finrank_real_complex]
  ringEquivOfSurjectiveQuadraticTensor (Algebra.IsQuadraticExtension.finrank_eq_two F E)
    (cmArchimedeanTensorHom τ v_inf hτ)
    (fun c y x ↦ by
      change τ x * InfinitePlace.Completion.extensionEmbedding v_inf (c * y) =
        InfinitePlace.Completion.extensionEmbedding v_inf c *
          (τ x * InfinitePlace.Completion.extensionEmbedding v_inf y)
      rw [map_mul]; ring)
    hdim2 hsurj

theorem cmArchimedeanTensorEquiv_tmul (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) (x : E) (y : v_inf.Completion) :
    cmArchimedeanTensorEquiv τ v_inf hτ (x ⊗ₜ[maximalRealSubfield E] y) =
      τ x * InfinitePlace.Completion.extensionEmbedding v_inf y := by
  unfold cmArchimedeanTensorEquiv ringEquivOfSurjectiveQuadraticTensor cmArchimedeanTensorHom; rfl

theorem cmArchimedeanTensorEquiv_includeLeft (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) (x : E) :
    cmArchimedeanTensorEquiv τ v_inf hτ
      ((Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E v_inf.Completion) x) = τ x := by
  rw [Algebra.TensorProduct.includeLeft_apply, cmArchimedeanTensorEquiv_tmul, map_one, mul_one]

theorem cmArchimedeanTensorEquiv_symm_apply_embedding (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) (x : E) :
    (cmArchimedeanTensorEquiv τ v_inf hτ).symm (τ x) =
      (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E v_inf.Completion) x :=
  (cmArchimedeanTensorEquiv τ v_inf hτ).injective
    (by rw [RingEquiv.apply_symm_apply, cmArchimedeanTensorEquiv_includeLeft])

theorem cmArchimedeanTensorEquiv_star (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf)
    (z : TensorProduct (maximalRealSubfield E) E v_inf.Completion) :
    cmArchimedeanTensorEquiv τ v_inf hτ ((cmTensorStarRing E v_inf.Completion).star z) =
      star (cmArchimedeanTensorEquiv τ v_inf hτ z) := by
  let st := cmTensorStarRing E v_inf.Completion
  have hv_real : v_inf.IsReal := IsTotallyReal.isReal v_inf
  refine TensorProduct.inductionOn z (fun x y ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · change cmArchimedeanTensorEquiv τ v_inf hτ
        (IsCMField.complexConj E x ⊗ₜ[maximalRealSubfield E] y) =
      star (cmArchimedeanTensorEquiv τ v_inf hτ (x ⊗ₜ[maximalRealSubfield E] y))
    rw [cmArchimedeanTensorEquiv_tmul, cmArchimedeanTensorEquiv_tmul,
      IsCMField.complexEmbedding_complexConj, star_mul', Complex.star_def,
      ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv_real y,
      Complex.conj_ofReal, mul_comm]
  · change cmArchimedeanTensorEquiv τ v_inf hτ (st.star (u + v)) = _
    rw [st.star_add u v, map_add, ihu, ihv, map_add, star_add]

theorem cmArchimedeanTensorEquiv_symm_star (τ : E →+* ℂ)
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (hτ : (InfinitePlace.mk τ).LiesOver v_inf) (z : ℂ) :
    (cmArchimedeanTensorEquiv τ v_inf hτ).symm (star z) =
      (cmTensorStarRing E v_inf.Completion).star
        ((cmArchimedeanTensorEquiv τ v_inf hτ).symm z) :=
  (cmArchimedeanTensorEquiv τ v_inf hτ).injective
    (by rw [RingEquiv.apply_symm_apply, cmArchimedeanTensorEquiv_star, RingEquiv.apply_symm_apply])

/-- **Unitary Frame Trivialization of Positive-Definite Complex Matrices**: every positive-definite
Hermitian matrix $M \in M_n(\mathbb{C})$ admits $C \in \mathrm{GL}_n(\mathbb{C})$ satisfying
$C M C^{\mathsf{H}} = I_n$. -/
theorem exists_gl_conj_eq_one_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    ∃ C : GL (Fin n) ℂ, C.val * M * (C.val)ᴴ = 1 := by
  have hH : M.IsHermitian := hM.isHermitian
  let U := hH.eigenvectorUnitary
  let ev : Fin n → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ hM.eigenvalues_pos i
  have hU_star_mul : (star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  let d : Fin n → ℂˣ := fun i ↦
    Units.mk0 (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hev_pos i)).ne'))
  let D_inv : GL (Fin n) ℂ :=
    { val := Matrix.diagonal fun i ↦ (d i : ℂ)
      inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : ℂˣ)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  let U_inv : GL (Fin n) ℂ :=
    { val := (star U : Matrix (Fin n) (Fin n) ℂ)
      inv := (U : Matrix (Fin n) (Fin n) ℂ)
      val_inv := hU_star_mul
      inv_val := Unitary.coe_mul_star_self U }
  refine ⟨D_inv * U_inv, ?_⟩
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (ev i : ℂ)) *
      (star U : Matrix (Fin n) (Fin n) ℂ) := hH.spectral_theorem
  have hD_ct : (D_inv.val)ᴴ = D_inv.val := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [D_inv, d]
    · simp [D_inv, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hU_ct : (U_inv.val)ᴴ = (U : Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.conjTranspose_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ)
  calc (D_inv * U_inv).val * M * ((D_inv * U_inv).val)ᴴ
      = D_inv.val * U_inv.val * M * (U_inv.val)ᴴ * (D_inv.val)ᴴ := by
          simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = D_inv.val * ((star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
          Matrix.diagonal (fun i ↦ (ev i : ℂ)) *
          ((star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) * D_inv.val := by
          rw [hD_ct, hU_ct, hspec]; dsimp only [U_inv]; simp only [Matrix.mul_assoc]
    _ = D_inv.val * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * D_inv.val := by
          rw [hU_star_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by
          dsimp only [D_inv]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, Units.val_mk0]
            have hs0 : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
            have hsq : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 := by
              calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
                  = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) ^ 2) * (Real.sqrt (ev i))⁻¹ := by
                      rw [Real.sq_sqrt (hev_pos i).le]
                _ = 1 := by field_simp [hs0]
            exact_mod_cast hsq
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Corollary of `exists_gl_conj_eq_one_of_posDef` for any totally positive-definite Hermitian
matrix $J$ over a CM field $E$. -/
theorem exists_gl_conj_eq_one_of_isTotallyDefiniteHermitianMatrix {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsTotallyDefiniteHermitianMatrix J) (τ : E →+* ℂ) :
    ∃ C_τ : GL (Fin n) ℂ, C_τ.val * J.map τ * (C_τ.val)ᴴ = 1 :=
  exists_gl_conj_eq_one_of_posDef ((isTotallyDefiniteHermitianMatrix_iff J).mp hJ |>.2.2.2 τ)

/-- The conjugate prime $\bar{w}$ lies over the same prime $v$ of $E^+$ as $w$. -/
theorem liesOver_conjPrime {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    (conjPrime E w).asIdeal.LiesOver v.asIdeal := by
  refine ⟨?_⟩; rw [Ideal.under_def]; ext x
  rw [Ideal.mem_comap, mem_asIdeal_conjPrime_iff,
    AlgEquiv.commutes (IsCMField.ringOfIntegersComplexConj E) x,
    ← Ideal.mem_comap, ← Ideal.under_def, ← hw.over]

private def cmSplitPlaceInvHom {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)) →+*
      UnitarySimilitude.SwapProd (w.adicCompletion E) :=
  let F := maximalRealSubfield E
  have _ : w.asIdeal.LiesOver v.asIdeal := hw
  let i_wv : v.adicCompletion F →+* w.adicCompletion E :=
    HeightOneSpectrum.adicCompletionExtension F E v w
  let f_v : v.adicCompletion F →+* UnitarySimilitude.SwapProd (w.adicCompletion E) :=
    UnitarySimilitude.SwapProd.diagRingHom.comp i_wv
  let _ : Algebra F (UnitarySimilitude.SwapProd (w.adicCompletion E)) :=
    (f_v.comp (algebraMap F (v.adicCompletion F))).toAlgebra
  let f_E_hom : E →+* UnitarySimilitude.SwapProd (w.adicCompletion E) :=
    UnitarySimilitude.SwapProd.ringEquivProd.symm.toRingHom.comp
      (RingHom.prod (algebraMap E (w.adicCompletion E))
        ((algebraMap E (w.adicCompletion E)).comp (IsCMField.complexConj E).toRingHom))
  let f_E : E →ₐ[F] UnitarySimilitude.SwapProd (w.adicCompletion E) :=
    { f_E_hom with
      commutes' := fun r ↦ by
        have hc := AlgEquiv.commutes (IsCMField.complexConj E) r
        have hext := HeightOneSpectrum.adicCompletionExtension_coe F E v w r
        have hf : f_E_hom (algebraMap F E r) =
            UnitarySimilitude.SwapProd.ringEquivProd.symm
              (algebraMap E (w.adicCompletion E) (algebraMap F E r),
                algebraMap E (w.adicCompletion E)
                  (IsCMField.complexConj E (algebraMap F E r))) := rfl
        refine UnitarySimilitude.SwapProd.ext ?_ ?_
        · change (f_E_hom (algebraMap F E r)).fst =
            (UnitarySimilitude.SwapProd.diagRingHom
              (i_wv (algebraMap F (v.adicCompletion F) r))).fst
          rw [hf, UnitarySimilitude.SwapProd.ringEquivProd_symm_apply,
            UnitarySimilitude.SwapProd.fst_diagRingHom]
          exact hext.symm
        · change (f_E_hom (algebraMap F E r)).snd =
            (UnitarySimilitude.SwapProd.diagRingHom
              (i_wv (algebraMap F (v.adicCompletion F) r))).snd
          rw [hf, UnitarySimilitude.SwapProd.ringEquivProd_symm_apply,
            UnitarySimilitude.SwapProd.snd_diagRingHom, hc]
          exact hext.symm }
  let f_v_alg : v.adicCompletion F →ₐ[F] UnitarySimilitude.SwapProd (w.adicCompletion E) :=
    { f_v with commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift f_E f_v_alg fun _ _ ↦ mul_comm _ _).toRingHom

private lemma cmSplitPlaceInvHom_tmul {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (x : E) (y : v.adicCompletion (maximalRealSubfield E)) :
    have _ : w.asIdeal.LiesOver v.asIdeal := hw;
    cmSplitPlaceInvHom hw (x ⊗ₜ[maximalRealSubfield E] y) =
      ⟨(algebraMap E (w.adicCompletion E) x *
          HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y,
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x) *
          HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y)⟩ := by
  have _ : w.asIdeal.LiesOver v.asIdeal := hw
  have hmul : cmSplitPlaceInvHom hw (x ⊗ₜ[maximalRealSubfield E] y) =
      UnitarySimilitude.SwapProd.ringEquivProd.symm
        (algebraMap E (w.adicCompletion E) x,
          algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x)) *
      UnitarySimilitude.SwapProd.diagRingHom
        (HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y) := rfl
  rw [hmul]
  refine UnitarySimilitude.SwapProd.ext ?_ ?_
  · rw [← UnitarySimilitude.SwapProd.fstRingHom_apply, map_mul,
      UnitarySimilitude.SwapProd.fstRingHom_apply, UnitarySimilitude.SwapProd.fstRingHom_apply,
      UnitarySimilitude.SwapProd.ringEquivProd_symm_apply,
      UnitarySimilitude.SwapProd.fst_diagRingHom]
  · rw [← UnitarySimilitude.SwapProd.sndRingHom_apply, map_mul,
      UnitarySimilitude.SwapProd.sndRingHom_apply, UnitarySimilitude.SwapProd.sndRingHom_apply,
      UnitarySimilitude.SwapProd.ringEquivProd_symm_apply,
      UnitarySimilitude.SwapProd.snd_diagRingHom]

/-- At a finite prime $v$ of $E^+$ splitting in $E$ as $w \bar{w}$ ($w \neq \bar{w}$), $E_w$ has
degree $1$ over $E^+_v$ and $\{w, \bar{w}\}$ exhausts the primes of $\mathcal{O}_E$ above $v$. -/
theorem split_primes_above_info {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) :
    (have _ : w.asIdeal.LiesOver v.asIdeal := hw;
      finrank (v.adicCompletion (maximalRealSubfield E)) (w.adicCompletion E) = 1) ∧
    ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal → u = w ∨ u = conjPrime E w := by
  classical
  let F := maximalRealSubfield E
  have _ : w.asIdeal.LiesOver v.asIdeal := hw
  have hw' : (conjPrime E w).asIdeal.LiesOver v.asIdeal := liesOver_conjPrime hw
  let Q := {q : HeightOneSpectrum (𝓞 E) // q.asIdeal.LiesOver v.asIdeal}
  let _ : Fintype Q := Fintype.ofFinite Q
  let d : Q → ℕ := fun q ↦
    have _ : q.1.asIdeal.LiesOver v.asIdeal := q.2
    finrank (v.adicCompletion F) (q.1.adicCompletion E)
  have hd_pos : ∀ q : Q, 1 ≤ d q := fun q ↦ by
    have _ : q.1.asIdeal.LiesOver v.asIdeal := q.2
    exact Module.finrank_pos
  have hsum : ∑ q : Q, d q = 2 := by
    have hs := v.sum_finrank_adicCompletion_of_finite (K := F) (B := 𝓞 E) (L := E)
    rwa [Algebra.IsQuadraticExtension.finrank_eq_two F E] at hs
  let u₁ : Q := ⟨w, hw⟩
  let u₂ : Q := ⟨conjPrime E w, hw'⟩
  have h12 : u₁ ≠ u₂ := fun h ↦ hsplit (congrArg Subtype.val h)
  have hle12 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({u₁, u₂} : Finset Q))
    (f := d) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair h12, hsum] at hle12
  have hp1 := hd_pos u₁
  have hp2 := hd_pos u₂
  refine ⟨by change d u₁ = 1; omega, fun u hu ↦ ?_⟩
  by_contra hnot; push Not at hnot
  let u₃ : Q := ⟨u, hu⟩
  have h3_not : u₃ ∉ ({u₁, u₂} : Finset Q) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hnot.1 (congrArg Subtype.val h), fun h ↦ hnot.2 (congrArg Subtype.val h)⟩
  have hle3 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert u₃ ({u₁, u₂} : Finset Q))) (f := d) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_insert h3_not, Finset.sum_pair h12, hsum] at hle3
  have hp3 := hd_pos u₃
  omega

/-- **Split-Place CM Tensor `*-`Ring Isomorphism**: at every finite prime $v$ of $E^+$ splitting in
$E$ as $w \bar{w}$ ($w \neq \bar{w}$), $\mathrm{SwapProd}(E_w)$ is canonically isomorphic as a
$*$-ring to $E \otimes_{E^+} E^+_v$, sending $(\iota_w(x), \iota_w(\bar{x}))$ to $x \otimes 1$. -/
def cmSplitPlaceTensorEquiv {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) :
    UnitarySimilitude.SwapProd (w.adicCompletion E) ≃+*
      TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)) :=
  let F := maximalRealSubfield E
  have _ : w.asIdeal.LiesOver v.asIdeal := hw
  let i_wv : v.adicCompletion F →+* w.adicCompletion E :=
    HeightOneSpectrum.adicCompletionExtension F E v w
  have hfr1 : finrank (v.adicCompletion F) (w.adicCompletion E) = 1 :=
    (split_primes_above_info hw hsplit).1
  have hi_surj : Function.Surjective i_wv := by
    let f_lin : v.adicCompletion F →ₗ[v.adicCompletion F] w.adicCompletion E :=
      { toFun := i_wv
        map_add' := map_add i_wv
        map_smul' := fun c y ↦ by
          rw [smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
            HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] }
    have hdim : finrank (v.adicCompletion F) (v.adicCompletion F) =
        finrank (v.adicCompletion F) (w.adicCompletion E) := by rw [Module.finrank_self, hfr1]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f_lin)).mp
      i_wv.injective
  let e_wv : v.adicCompletion F ≃+* w.adicCompletion E :=
    RingEquiv.ofBijective i_wv ⟨i_wv.injective, hi_surj⟩
  let _ : Algebra (v.adicCompletion F) (UnitarySimilitude.SwapProd (w.adicCompletion E)) :=
    (UnitarySimilitude.SwapProd.diagRingHom.comp i_wv).toAlgebra
  have hsurj : Function.Surjective (cmSplitPlaceInvHom hw) := by
    obtain ⟨θ, hθ⟩ := exists_complexConj_ne_self (E := E)
    have hδ : algebraMap E (w.adicCompletion E) θ -
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E θ) ≠ 0 := by
      rw [← map_sub]
      exact (algebraMap E (w.adicCompletion E)).injective.ne (sub_ne_zero.mpr hθ.symm)
    intro z
    let t : w.adicCompletion E := (z.fst - z.snd) /
      (algebraMap E (w.adicCompletion E) θ -
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E θ))
    let u : w.adicCompletion E := z.fst - algebraMap E (w.adicCompletion E) θ * t
    refine ⟨1 ⊗ₜ[F] e_wv.symm u + θ ⊗ₜ[F] e_wv.symm t, ?_⟩
    have hu : i_wv (e_wv.symm u) = u := e_wv.apply_symm_apply u
    have ht : i_wv (e_wv.symm t) = t := e_wv.apply_symm_apply t
    rw [map_add, cmSplitPlaceInvHom_tmul, cmSplitPlaceInvHom_tmul]
    refine UnitarySimilitude.SwapProd.ext ?_ ?_
    · rw [← UnitarySimilitude.SwapProd.fstRingHom_apply, map_add,
        UnitarySimilitude.SwapProd.fstRingHom_apply, UnitarySimilitude.SwapProd.fstRingHom_apply]
      change algebraMap E (w.adicCompletion E) 1 * i_wv (e_wv.symm u) +
          algebraMap E (w.adicCompletion E) θ * i_wv (e_wv.symm t) = z.fst
      rw [map_one, one_mul, hu, ht]; dsimp only [u]; ring
    · rw [← UnitarySimilitude.SwapProd.sndRingHom_apply, map_add,
        UnitarySimilitude.SwapProd.sndRingHom_apply, UnitarySimilitude.SwapProd.sndRingHom_apply]
      change algebraMap E (w.adicCompletion E) (IsCMField.complexConj E 1) * i_wv (e_wv.symm u) +
          algebraMap E (w.adicCompletion E) (IsCMField.complexConj E θ) * i_wv (e_wv.symm t) = z.snd
      rw [map_one, map_one, one_mul, hu, ht]; dsimp only [u, t]
      linear_combination -(mul_div_cancel₀ (z.fst - z.snd) hδ)
  have hdim2 : finrank (v.adicCompletion F)
      (UnitarySimilitude.SwapProd (w.adicCompletion E)) = 2 := by
    let e_prod : UnitarySimilitude.SwapProd (w.adicCompletion E) ≃ₗ[v.adicCompletion F]
        w.adicCompletion E × w.adicCompletion E :=
      { UnitarySimilitude.SwapProd.ringEquivProd with
        map_smul' := fun c x ↦ Prod.ext
          (by
            rw [RingHom.id_apply, Prod.smul_fst, Algebra.smul_def (R := v.adicCompletion F),
              Algebra.smul_def (R := v.adicCompletion F),
              HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
            dsimp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe]
            rw [UnitarySimilitude.SwapProd.ringEquivProd_apply,
              UnitarySimilitude.SwapProd.ringEquivProd_apply]
            change (UnitarySimilitude.SwapProd.diagRingHom (i_wv c) * x).fst = i_wv c * x.fst
            rw [← UnitarySimilitude.SwapProd.fstRingHom_apply, map_mul,
              UnitarySimilitude.SwapProd.fstRingHom_apply,
              UnitarySimilitude.SwapProd.fst_diagRingHom,
              UnitarySimilitude.SwapProd.fstRingHom_apply])
          (by
            rw [RingHom.id_apply, Prod.smul_snd, Algebra.smul_def (R := v.adicCompletion F),
              Algebra.smul_def (R := v.adicCompletion F),
              HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
            dsimp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe]
            rw [UnitarySimilitude.SwapProd.ringEquivProd_apply,
              UnitarySimilitude.SwapProd.ringEquivProd_apply]
            change (UnitarySimilitude.SwapProd.diagRingHom (i_wv c) * x).snd = i_wv c * x.snd
            rw [← UnitarySimilitude.SwapProd.sndRingHom_apply, map_mul,
              UnitarySimilitude.SwapProd.sndRingHom_apply,
              UnitarySimilitude.SwapProd.snd_diagRingHom,
              UnitarySimilitude.SwapProd.sndRingHom_apply]) }
    have _ : FiniteDimensional (v.adicCompletion F) (w.adicCompletion E) :=
      Module.finite_of_finrank_pos (by rw [hfr1]; exact zero_lt_one)
    have _ : FiniteDimensional (v.adicCompletion F)
        (UnitarySimilitude.SwapProd (w.adicCompletion E)) := e_prod.symm.finiteDimensional
    rw [e_prod.finrank_eq, Module.finrank_prod, hfr1]
  (ringEquivOfSurjectiveQuadraticTensor (Algebra.IsQuadraticExtension.finrank_eq_two F E)
    (cmSplitPlaceInvHom hw)
    (fun c y x ↦ by
      rw [cmSplitPlaceInvHom_tmul, cmSplitPlaceInvHom_tmul]
      refine UnitarySimilitude.SwapProd.ext ?_ ?_
      · rw [← UnitarySimilitude.SwapProd.fstRingHom_apply (_ * _), map_mul, map_mul,
          UnitarySimilitude.SwapProd.fstRingHom_apply, UnitarySimilitude.SwapProd.fstRingHom_apply]
        change algebraMap E _ x * (i_wv c * i_wv y) =
          (UnitarySimilitude.SwapProd.diagRingHom (i_wv c)).fst * (algebraMap E _ x * i_wv y)
        rw [UnitarySimilitude.SwapProd.fst_diagRingHom]; ring
      · rw [← UnitarySimilitude.SwapProd.sndRingHom_apply (_ * _), map_mul, map_mul,
          UnitarySimilitude.SwapProd.sndRingHom_apply, UnitarySimilitude.SwapProd.sndRingHom_apply]
        change algebraMap E _ (IsCMField.complexConj E x) * (i_wv c * i_wv y) =
          (UnitarySimilitude.SwapProd.diagRingHom (i_wv c)).snd *
            (algebraMap E _ (IsCMField.complexConj E x) * i_wv y)
        rw [UnitarySimilitude.SwapProd.snd_diagRingHom]; ring)
    hdim2 hsurj).symm

theorem cmSplitPlaceTensorEquiv_symm_tmul {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) (x : E) (y : v.adicCompletion (maximalRealSubfield E)) :
    have _ : w.asIdeal.LiesOver v.asIdeal := hw;
    (cmSplitPlaceTensorEquiv hw hsplit).symm (x ⊗ₜ[maximalRealSubfield E] y) =
      ⟨(algebraMap E (w.adicCompletion E) x *
          HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y,
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x) *
          HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y)⟩ := by
  unfold cmSplitPlaceTensorEquiv ringEquivOfSurjectiveQuadraticTensor
  exact cmSplitPlaceInvHom_tmul hw x y

theorem cmSplitPlaceTensorEquiv_apply_algebraMap
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) (x : E) :
    cmSplitPlaceTensorEquiv hw hsplit
      ⟨(algebraMap E (w.adicCompletion E) x,
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x))⟩ =
      (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E
            (v.adicCompletion (maximalRealSubfield E))) x := by
  apply (cmSplitPlaceTensorEquiv hw hsplit).symm.injective
  rw [RingEquiv.symm_apply_apply, Algebra.TensorProduct.includeLeft_apply,
    cmSplitPlaceTensorEquiv_symm_tmul]
  exact UnitarySimilitude.SwapProd.ext (by simp) (by simp)

theorem cmSplitPlaceTensorEquiv_star {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) (z : UnitarySimilitude.SwapProd (w.adicCompletion E)) :
    cmSplitPlaceTensorEquiv hw hsplit (star z) =
      (cmTensorStarRing E (v.adicCompletion (maximalRealSubfield E))).star
        (cmSplitPlaceTensorEquiv hw hsplit z) := by
  let st := cmTensorStarRing E (v.adicCompletion (maximalRealSubfield E))
  apply (cmSplitPlaceTensorEquiv hw hsplit).symm.injective
  rw [RingEquiv.symm_apply_apply]
  set t := cmSplitPlaceTensorEquiv hw hsplit z
  rw [show z = (cmSplitPlaceTensorEquiv hw hsplit).symm t from
    (RingEquiv.symm_apply_apply _ z).symm]
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · change star ((cmSplitPlaceTensorEquiv hw hsplit).symm (x ⊗ₜ[maximalRealSubfield E] y)) =
      (cmSplitPlaceTensorEquiv hw hsplit).symm
        (IsCMField.complexConj E x ⊗ₜ[maximalRealSubfield E] y)
    rw [cmSplitPlaceTensorEquiv_symm_tmul, cmSplitPlaceTensorEquiv_symm_tmul,
      IsCMField.complexConj_apply_apply]
    exact UnitarySimilitude.SwapProd.ext rfl rfl
  · change star ((cmSplitPlaceTensorEquiv hw hsplit).symm (u₁ + u₂)) =
      (cmSplitPlaceTensorEquiv hw hsplit).symm (st.star (u₁ + u₂))
    rw [map_add, star_add, st.star_add u₁ u₂, map_add, ← ih₁, ← ih₂]

omit [IsCMField E] in
/-- Local invertible matrix $\iota_w(J) \in \mathrm{GL}_n(E_w)$ promoted from `IsUnit J.det`. -/
def localHermitianGL {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJdet : IsUnit J.det)
    (w : HeightOneSpectrum (𝓞 E)) : GL (Fin n) (w.adicCompletion E) :=
  glOfDetIsUnit (J.map (algebraMap E (w.adicCompletion E)))
    (by
      have hdet : (J.map (algebraMap E (w.adicCompletion E))).det =
          algebraMap E (w.adicCompletion E) J.det := by
        simpa only [RingHom.mapMatrix_apply] using
          (RingHom.map_det (algebraMap E (w.adicCompletion E)) J).symm
      rw [hdet]; exact hJdet.map (algebraMap E (w.adicCompletion E)))

omit [IsCMField E] in
@[simp]
theorem val_localHermitianGL {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJdet : IsUnit J.det)
    (w : HeightOneSpectrum (𝓞 E)) :
    (localHermitianGL hJdet w).val = J.map (algebraMap E (w.adicCompletion E)) := by
  unfold localHermitianGL
  exact val_glOfDetIsUnit _ _

/-- **Unconditional Split-Place Hermitian Form Matching**: for every nondegenerate Hermitian matrix
$J \in M_n(E)$ ($J^{\mathsf{H}} = J$, $\det J \in E^\times$) and every split prime $v$ of $E^+$
with $w \mid v$ ($w \neq \bar{w}$), $J_w := \iota_w(J) \in \mathrm{GL}_n(E_w)$ satisfies
`(pairMatrix J_w.val J_w.valᵀ).map (cmSplitPlaceTensorEquiv hw hsplit) = J.map includeLeft`. -/
theorem map_cmSplitPlaceTensorEquiv_pair {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJH : Jᴴ = J) (hJdet : IsUnit J.det)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) :
    let J_w : GL (Fin n) (w.adicCompletion E) := localHermitianGL hJdet w
    (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ).map
        (cmSplitPlaceTensorEquiv hw hsplit).toRingHom =
      J.map (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E
            (v.adicCompletion (maximalRealSubfield E))).toRingHom := by
  dsimp only
  ext i j
  have hJ_conj : IsCMField.complexConj E (J i j) = J j i := congrFun (congrFun hJH j) i
  have hp : UnitarySimilitude.SwapProd.pairMatrix (localHermitianGL hJdet w).val
      (localHermitianGL hJdet w).valᵀ i j =
      ⟨(algebraMap E (w.adicCompletion E) (J i j),
        algebraMap E (w.adicCompletion E) (IsCMField.complexConj E (J i j)))⟩ :=
    UnitarySimilitude.SwapProd.ext
      (by rw [UnitarySimilitude.SwapProd.fst_pairMatrix, val_localHermitianGL, Matrix.map_apply])
      (by
        rw [UnitarySimilitude.SwapProd.snd_pairMatrix, Matrix.transpose_apply,
          val_localHermitianGL, Matrix.map_apply, hJ_conj])
  rw [Matrix.map_apply, Matrix.map_apply, hp]
  exact cmSplitPlaceTensorEquiv_apply_algebraMap hw hsplit (J i j)

end LocalSplittings

/-! ### 2. Abelian Unitary Schur's Lemma and Adelic Norm-One Ratio Homomorphism -/

section AbelianUnitarySchur

private lemma selfAdjoint_eq_smul_one_of_commute_irreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    (S : H →L[ℂ] H) (hS_sa : IsSelfAdjoint S) (hS_comm : ∀ g : G, Commute S (π g)) :
    ∃ c : ℝ, S = (c : ℂ) • (1 : H →L[ℂ] H) := by
  by_cases hS0 : S = 0
  · exact ⟨0, by simp [hS0]⟩
  have hspec_ne : (spectrum ℝ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq_zero : Set.EqOn (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (0 : ℝ)) (spectrum ℝ S) := by
      rw [hemp]; exact Set.eqOn_empty _ _
    have hc_0 : cfc (fun _ : ℝ ↦ (0 : ℝ)) S = 0 := by rw [cfc_const (0 : ℝ) S hS_sa, map_zero]
    exact hS0 ((cfc_id' ℝ S hS_sa).symm.trans ((cfc_congr heq_zero).trans hc_0))
  obtain ⟨c, hc_mem⟩ := hspec_ne
  have hspec_sub : ∀ b ∈ spectrum ℝ S, b = c := fun b hb_mem ↦ by
    by_contra hbc
    let d : ℝ := |b - c| / 3
    have hd_pos : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hbc)) (by norm_num)
    let tent : ℝ → ℝ → ℝ := fun x t ↦ max 0 (1 - |t - x| / d)
    have htent_cont : ∀ x : ℝ, Continuous (tent x) := fun x ↦
      continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).abs.div_const d))
    have htent_ne : ∀ x ∈ spectrum ℝ S, cfc (tent x) S ≠ 0 := fun x hx h0 ↦ by
      have _ : Nontrivial H := hirr.nontrivial
      have h1 : (1 : ℝ) ∈ spectrum ℝ (cfc (tent x) S) := by
        rw [cfc_map_spectrum (tent x) S hS_sa (htent_cont x).continuousOn]
        exact ⟨x, hx, by simp [tent]⟩
      rw [h0, spectrum.zero_eq] at h1
      exact one_ne_zero (Set.mem_singleton_iff.mp h1)
    have hf_mul_zero : ∀ t : ℝ, tent c t * tent b t = 0 := fun t ↦ by
      by_cases htc : d ≤ |t - c|
      · have h1 : 1 ≤ |t - c| / d := (le_div_iff₀ hd_pos).mpr (by linarith)
        have hle0 : 1 - |t - c| / d ≤ 0 := by linarith
        simp [tent, max_eq_left hle0]
      · push Not at htc
        have htri : |b - c| ≤ |t - c| + |t - b| := by
          calc |b - c| = |(b - t) + (t - c)| := by ring_nf
            _ ≤ |b - t| + |t - c| := abs_add_le _ _
            _ = |t - c| + |t - b| := by rw [abs_sub_comm b t, add_comm]
        have h3d : |b - c| = 3 * d := by dsimp only [d]; ring
        have _htb : d ≤ |t - b| := by linarith
        have h1 : 1 ≤ |t - b| / d := (le_div_iff₀ hd_pos).mpr (by linarith)
        have hle0 : 1 - |t - b| / d ≤ 0 := by linarith
        simp [tent, max_eq_left hle0]
    let A₁ : H →L[ℂ] H := cfc (tent c) S
    let A₂ : H →L[ℂ] H := cfc (tent b) S
    have hA_mul : A₁ * A₂ = 0 := by
      dsimp only [A₁, A₂]
      rw [← cfc_mul (tent c) (tent b) S (htent_cont c).continuousOn (htent_cont b).continuousOn,
        funext hf_mul_zero, cfc_const (0 : ℝ) S hS_sa, map_zero]
    let K₁ : Submodule ℂ H := LinearMap.ker A₁.toLinearMap
    have hK₁_inv : ∀ g : G, ∀ v ∈ K₁, π g v ∈ K₁ := fun g v hv ↦ by
      have heq_ap : A₁ (π g v) = π g (A₁ v) :=
        congrArg (fun M : H →L[ℂ] H ↦ M v) ((hS_comm g).cfc_real (tent c))
      change A₁ (π g v) = 0
      have hv0 : A₁ v = 0 := hv
      rw [heq_ap, hv0, map_zero]
    rcases hirr.eq_bot_or_eq_top K₁ A₁.isClosed_ker hK₁_inv with hbot | htop
    · refine htent_ne b hb_mem (ContinuousLinearMap.ext fun w₀ ↦ ?_)
      have hmem : A₂ w₀ ∈ K₁ := by change (A₁ * A₂) w₀ = 0; rw [hA_mul]; rfl
      rwa [hbot, Submodule.mem_bot] at hmem
    · refine htent_ne c hc_mem (ContinuousLinearMap.ext fun v₀ ↦ ?_)
      have hmem : v₀ ∈ K₁ := by rw [htop]; exact Submodule.mem_top
      exact hmem
  refine ⟨c, ?_⟩
  rw [← cfc_id' ℝ S hS_sa, cfc_congr (fun b hb ↦ hspec_sub b hb), cfc_const c S hS_sa,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- **Abelian Unitary Schur's Lemma**: every topologically irreducible unitary representation of a
commutative group $G$ on a complete complex Hilbert space $H$ is one-dimensional and acts by a
continuous unitary character $\chi : G \to \mathbb{C}^\times$ ($\|\chi(g)\| = 1$). -/
theorem exists_unitary_char_of_commGroup {G H : Type*}
    [CommGroup G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) :
    finrank ℂ H = 1 ∧
    ∃ χ : ContinuousMonoidHom G ℂˣ,
      (∀ g : G, ‖(χ g : ℂ)‖ = 1) ∧
      ∀ (g : G) (x : H), π g x = (χ g : ℂ) • x := by
  have hstar_eq_inv : ∀ g : G, star (π g) = π g⁻¹ := fun g ↦ by
    have hmul : star (π g) * π g = 1 := (Unitary.mem_iff.mp (hunit g)).1
    calc star (π g) = star (π g) * (π g * π g⁻¹) := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = (star (π g) * π g) * π g⁻¹ := (mul_assoc _ _ _).symm
      _ = π g⁻¹ := by rw [hmul, one_mul]
  have hcomm_all : ∀ g₁ g₂ : G, Commute (π g₁) (π g₂) := fun g₁ g₂ ↦ by
    change π g₁ * π g₂ = π g₂ * π g₁; rw [← map_mul, ← map_mul, mul_comm]
  have hscalar : ∀ g : G, ∃ z : ℂ, π g = z • (1 : H →L[ℂ] H) := fun g ↦ by
    let S₁ : H →L[ℂ] H := ((2⁻¹ : ℝ) : ℂ) • (π g + star (π g))
    let S₂ : H →L[ℂ] H := (-(Complex.I * ((2⁻¹ : ℝ) : ℂ))) • (π g - star (π g))
    have hS₁_sa : IsSelfAdjoint S₁ := by
      change star S₁ = S₁; dsimp only [S₁]
      rw [star_smul, star_add, star_star, Complex.star_def, Complex.conj_ofReal, add_comm]
    have hS₂_sa : IsSelfAdjoint S₂ := by
      change star S₂ = S₂; dsimp only [S₂]
      have hc : star (-(Complex.I * ((2⁻¹ : ℝ) : ℂ))) = Complex.I * ((2⁻¹ : ℝ) : ℂ) := by
        rw [star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
          neg_mul, neg_neg, mul_comm]
      rw [star_smul, hc, star_sub, star_star]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change (Complex.I * ((2⁻¹ : ℝ) : ℂ)) • ((star (π g)) x - (π g) x) =
        (-(Complex.I * ((2⁻¹ : ℝ) : ℂ))) • ((π g) x - (star (π g)) x)
      rw [smul_sub, neg_smul, smul_sub]; abel
    have hS₁_comm : ∀ h : G, Commute S₁ (π h) := fun h ↦ by
      dsimp only [S₁]; rw [hstar_eq_inv g]
      exact ((hcomm_all g h).add_left (hcomm_all g⁻¹ h)).smul_left _
    have hS₂_comm : ∀ h : G, Commute S₂ (π h) := fun h ↦ by
      dsimp only [S₂]; rw [hstar_eq_inv g]
      exact ((hcomm_all g h).sub_left (hcomm_all g⁻¹ h)).smul_left _
    obtain ⟨c₁, hc₁⟩ := selfAdjoint_eq_smul_one_of_commute_irreducible π hirr S₁ hS₁_sa hS₁_comm
    obtain ⟨c₂, hc₂⟩ := selfAdjoint_eq_smul_one_of_commute_irreducible π hirr S₂ hS₂_sa hS₂_comm
    refine ⟨(c₁ : ℂ) + Complex.I * (c₂ : ℂ), ?_⟩
    have hI : Complex.I * -(Complex.I * ((2⁻¹ : ℝ) : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
      calc Complex.I * -(Complex.I * ((2⁻¹ : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * ((2⁻¹ : ℝ) : ℂ) := by ring
        _ = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    have hsum : S₁ + Complex.I • S₂ = π g := ContinuousLinearMap.ext fun x ↦ by
      change ((2⁻¹ : ℝ) : ℂ) • (π g x + star (π g) x) +
        Complex.I • (-(Complex.I * ((2⁻¹ : ℝ) : ℂ)) • (π g x - star (π g) x)) = π g x
      rw [smul_smul, hI, smul_add, smul_sub]
      have hhalf : ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
      calc ((2⁻¹ : ℝ) : ℂ) • π g x + ((2⁻¹ : ℝ) : ℂ) • star (π g) x +
              (((2⁻¹ : ℝ) : ℂ) • π g x - ((2⁻¹ : ℝ) : ℂ) • star (π g) x)
          = (((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ)) • π g x := by
              rw [add_smul]; abel
        _ = π g x := by rw [hhalf, one_smul]
    rw [← hsum, hc₁, hc₂]
    exact ContinuousLinearMap.ext fun x ↦ by
      change (c₁ : ℂ) • x + Complex.I • ((c₂ : ℂ) • x) = ((c₁ : ℂ) + Complex.I * (c₂ : ℂ)) • x
      rw [smul_smul, add_smul]
  have _ : Nontrivial H := hirr.nontrivial
  obtain ⟨v₁, hv₁_ne⟩ := exists_ne (0 : H)
  let v₀ : H := ((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hv₀_norm, h0, norm_zero])
  let W₀ : Submodule ℂ H := Submodule.span ℂ ({v₀} : Set H)
  have _ : FiniteDimensional ℂ W₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v₀)
  have hW₀_comp : IsComplete (W₀ : Set H) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.completeSpace ℂ W₀)
  have hW₀_inv : ∀ g : G, ∀ w ∈ W₀, π g w ∈ W₀ := fun g w hw ↦ by
    obtain ⟨z, hz⟩ := hscalar g
    rw [show π g w = z • w by rw [hz]; rfl]; exact W₀.smul_mem z hw
  have hW₀_ne_bot : W₀ ≠ ⊥ := fun hbot ↦ hv₀_ne <| by
    have hmem : v₀ ∈ W₀ := Submodule.subset_span (Set.mem_singleton v₀)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hW₀_top : W₀ = ⊤ :=
    (hirr.eq_bot_or_eq_top W₀ hW₀_comp.isClosed hW₀_inv).resolve_left hW₀_ne_bot
  have hfr : finrank ℂ H = 1 := by
    rw [← (LinearEquiv.ofTop W₀ hW₀_top).finrank_eq, finrank_span_singleton hv₀_ne]
  have hunit_norm : ∀ g : G, ∀ x : H, ‖π g x‖ = ‖x‖ :=
    (ContRepresentation.isUnitary_iff_norm_map π).mp
      ((ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit)
  have hinner_v₀ : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀_norm]; simp
  let zFun : G → ℂ := fun g ↦ ⟪v₀, π g v₀⟫_ℂ
  have hz_act : ∀ (g : G) (x : H), π g x = zFun g • x := fun g x ↦ by
    obtain ⟨z, hz⟩ := hscalar g
    have hz_eq : zFun g = z := by
      change ⟪v₀, π g v₀⟫_ℂ = z
      rw [show π g v₀ = z • v₀ by rw [hz]; rfl, inner_smul_right, hinner_v₀, mul_one]
    rw [hz_eq, hz]; rfl
  have hz_norm : ∀ g : G, ‖zFun g‖ = 1 := fun g ↦ by
    have h1 : ‖zFun g • v₀‖ = 1 := by rw [← hz_act g v₀, hunit_norm g v₀, hv₀_norm]
    rwa [norm_smul, hv₀_norm, mul_one] at h1
  have hz_cont : Continuous zFun := continuous_const.inner (hcont v₀)
  let χ : ContinuousMonoidHom G ℂˣ :=
    { toFun := fun g ↦
        { val := zFun g
          inv := star (zFun g)
          val_inv := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm g,
              one_pow, Complex.ofReal_one]
          inv_val := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm g,
              one_pow, Complex.ofReal_one] }
      map_one' := Units.ext (by change ⟪v₀, π 1 v₀⟫_ℂ = 1; rw [map_one]; exact hinner_v₀)
      map_mul' := fun g h ↦ Units.ext <| smul_left_injective ℂ hv₀_ne <| by
        calc zFun (g * h) • v₀ = π (g * h) v₀ := (hz_act (g * h) v₀).symm
          _ = π g (π h v₀) := by rw [map_mul]; rfl
          _ = (zFun g * zFun h) • v₀ := by
                rw [hz_act h v₀, map_smul, hz_act g v₀, smul_smul, mul_comm]
      continuous_toFun := Units.continuous_iff.mpr ⟨hz_cont, continuous_star.comp hz_cont⟩ }
  exact ⟨hfr, χ, hz_norm, hz_act⟩

/-- One-dimensionality projection of `exists_unitary_char_of_commGroup`. -/
theorem finrank_eq_one_of_commGroup_unitary_irreducible {G H : Type*}
    [CommGroup G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) :
    finrank ℂ H = 1 :=
  (exists_unitary_char_of_commGroup π hunit hcont hirr).1

end AbelianUnitarySchur

section AdelicNormOneRatio

/-- Determinant on $\mathrm{GL}_1(R)$ is continuous for any topological commutative ring $R$. -/
theorem continuous_det_fin_one {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (Matrix.GeneralLinearGroup.det : GL (Fin 1) R → Rˣ) := by
  have hid := Units.continuous_iff.mp (continuous_id : Continuous (id : GL (Fin 1) R → _))
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · rw [show (Units.val ∘ (Matrix.GeneralLinearGroup.det : GL (Fin 1) R → Rˣ)) =
        fun g ↦ g.val 0 0 from funext fun g ↦ Matrix.det_fin_one g.val]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hid.1)
  · rw [show (fun x : GL (Fin 1) R ↦ (((Matrix.GeneralLinearGroup.det x)⁻¹ : Rˣ) : R)) =
        fun g ↦ (g⁻¹ : GL (Fin 1) R).val 0 0 from
      funext fun g ↦ Matrix.det_fin_one (g⁻¹ : GL (Fin 1) R).val]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hid.2)

variable (E : Type*) [Field E] [NumberField E]

/-- **Global Adelic CM Tensor `*-`Ring Isomorphism**: $E \otimes_{E^+} \mathbb{A}_{E^+} \simeq+*
\mathbb{A}_E$, intertwining `cmTensorStarRing` with `adeleGaloisAction` of complex conjugation. -/
def cmAdeleTensorEquiv :
    TensorProduct (maximalRealSubfield E) E
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ≃+*
      AdeleRing (𝓞 E) E :=
  (Algebra.TensorProduct.comm (maximalRealSubfield E) E
    (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingEquiv.trans
    (adeleBaseChangeAlgEquiv (maximalRealSubfield E) E).toRingEquiv

theorem cmAdeleTensorEquiv_tmul (x : E)
    (a : AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    cmAdeleTensorEquiv E (x ⊗ₜ[maximalRealSubfield E] a) =
      adeleExtension (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) (𝓞 E) E a *
        algebraMap E (AdeleRing (𝓞 E) E) x := by
  unfold cmAdeleTensorEquiv
  rw [RingEquiv.trans_apply]
  change (adeleBaseChangeAlgEquiv (maximalRealSubfield E) E).toAlgHom
    (Algebra.TensorProduct.comm (maximalRealSubfield E) E _ (x ⊗ₜ[maximalRealSubfield E] a)) = _
  rw [adeleBaseChangeAlgEquiv_toAlgHom, Algebra.TensorProduct.comm_tmul, adeleBaseChangeHom_tmul]

theorem cmAdeleTensorEquiv_includeLeft (x : E) :
    cmAdeleTensorEquiv E
      ((Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) x) =
      algebraMap E (AdeleRing (𝓞 E) E) x := by
  rw [Algebra.TensorProduct.includeLeft_apply, cmAdeleTensorEquiv_tmul, map_one, one_mul]

theorem cmAdeleTensorEquiv_symm_algebraMap (x : E) :
    (cmAdeleTensorEquiv E).symm (algebraMap E (AdeleRing (𝓞 E) E) x) =
      (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) x :=
  (cmAdeleTensorEquiv E).injective
    (by rw [RingEquiv.apply_symm_apply, cmAdeleTensorEquiv_includeLeft])

theorem cmAdeleTensorEquiv_star [IsCMField E]
    (z : TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) :
    cmAdeleTensorEquiv E
      ((cmTensorStarRing E
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).star z) =
      adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)
        (cmAdeleTensorEquiv E z) := by
  let st := cmTensorStarRing E (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
  refine TensorProduct.inductionOn z (fun x a ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · change cmAdeleTensorEquiv E (IsCMField.complexConj E x ⊗ₜ[maximalRealSubfield E] a) =
      adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)
        (cmAdeleTensorEquiv E (x ⊗ₜ[maximalRealSubfield E] a))
    rw [cmAdeleTensorEquiv_tmul, cmAdeleTensorEquiv_tmul, map_mul,
      adeleGaloisAction_adeleExtension, adeleGaloisAction_algebraMap]
  · change cmAdeleTensorEquiv E (st.star (u + v)) = _
    rw [st.star_add u v, map_add, ihu, ihv, map_add, map_add]

theorem cmAdeleTensorEquiv_symm_adeleGaloisAction [IsCMField E] (z : AdeleRing (𝓞 E) E) :
    (cmAdeleTensorEquiv E).symm
      (adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E) z) =
      (cmTensorStarRing E
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).star
        ((cmAdeleTensorEquiv E).symm z) :=
  (cmAdeleTensorEquiv E).injective
    (by rw [RingEquiv.apply_symm_apply, cmAdeleTensorEquiv_star, RingEquiv.apply_symm_apply])

/-- Canonical $\mathbb{A}_{E^+}$-module topology on $E \otimes_{E^+} \mathbb{A}_{E^+}$. -/
abbrev cmAdeleTensorTopology :
    TopologicalSpace (TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) :=
  @moduleTopology (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) _
    (TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) _
    (Algebra.TensorProduct.includeRight :
      AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingHom.toModule.toSMul

theorem continuous_cmAdeleTensorEquiv_and_symm :
    let _ := cmAdeleTensorTopology E
    Continuous (cmAdeleTensorEquiv E) ∧ Continuous (cmAdeleTensorEquiv E).symm := by
  let F := maximalRealSubfield E
  let A_pos := AdeleRing (𝓞 F) F
  let : Algebra A_pos (TensorProduct F E A_pos) :=
    (Algebra.TensorProduct.includeRight : A_pos →ₐ[F] TensorProduct F E A_pos).toRingHom.toAlgebra
  let : TopologicalSpace (TensorProduct F E A_pos) := cmAdeleTensorTopology E
  let : TopologicalSpace (A_pos ⊗[F] E) := moduleTopology A_pos (A_pos ⊗[F] E)
  have : IsModuleTopology A_pos (TensorProduct F E A_pos) := ⟨rfl⟩
  have : IsModuleTopology A_pos (A_pos ⊗[F] E) := ⟨rfl⟩
  have : ContinuousAdd (TensorProduct F E A_pos) :=
    IsModuleTopology.toContinuousAdd A_pos (TensorProduct F E A_pos)
  have : ContinuousAdd (A_pos ⊗[F] E) := IsModuleTopology.toContinuousAdd A_pos (A_pos ⊗[F] E)
  let comm_lin : TensorProduct F E A_pos →ₗ[A_pos] (A_pos ⊗[F] E) :=
    { toFun := Algebra.TensorProduct.comm F E A_pos
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, Algebra.smul_def (A := TensorProduct F E A_pos)]
        exact TensorProduct.inductionOn z
          (fun x a ↦ by
            change Algebra.TensorProduct.comm F E A_pos (((1 : E) ⊗ₜ[F] c) * (x ⊗ₜ[F] a)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.comm_tmul,
              Algebra.TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul])
          (fun u v ihu ihv ↦ by rw [mul_add, map_add, map_add, smul_add, ihu, ihv]) }
  let comm_inv_lin : (A_pos ⊗[F] E) →ₗ[A_pos] TensorProduct F E A_pos :=
    { toFun := Algebra.TensorProduct.comm F A_pos E
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, Algebra.smul_def (A := TensorProduct F E A_pos)]
        exact TensorProduct.inductionOn z
          (fun a x ↦ by
            rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.comm_tmul,
              Algebra.TensorProduct.comm_tmul]
            change x ⊗ₜ[F] (c * a) = ((1 : E) ⊗ₜ[F] c) * (x ⊗ₜ[F] a)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul])
          (fun u v ihu ihv ↦ by rw [smul_add, map_add, map_add, mul_add, ihu, ihv]) }
  have hc_comm : Continuous comm_lin := IsModuleTopology.continuous_of_linearMap comm_lin
  have hc_comm_inv : Continuous comm_inv_lin :=
    IsModuleTopology.continuous_of_linearMap comm_inv_lin
  have hc_bc : Continuous (adeleBaseChangeAlgEquiv F E) := by
    rw [← adeleBaseChangeEquiv_toAlgEquiv]; exact (adeleBaseChangeEquiv F E).continuous
  have hc_bc_inv : Continuous (adeleBaseChangeAlgEquiv F E).symm := by
    rw [← adeleBaseChangeEquiv_toAlgEquiv]; exact (adeleBaseChangeEquiv F E).symm.continuous
  dsimp only
  unfold cmAdeleTensorEquiv
  exact ⟨hc_bc.comp hc_comm, hc_comm_inv.comp hc_bc_inv⟩

variable {E} [IsCMField E]

/-- Rank-one CM unitary group $\mathrm{U}(J)(E \otimes_{E^+} A)$ is commutative for every
commutative $E^+$-algebra $A$. -/
instance instCommGroupCmUnitaryGroupFinOne (J : Matrix (Fin 1) (Fin 1) E)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    CommGroup (cmUnitaryGroup E J A) where
  mul_comm a b := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    exact mul_comm _ _

/-- Continuous involution $\bar{z}$ on $\mathbb{A}_E^\times$ induced by CM complex conjugation. -/
def ideleComplexConj : IdeleGroup (𝓞 E) E ≃* IdeleGroup (𝓞 E) E :=
  Units.mapEquiv
    (adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)).toMulEquiv

@[simp]
theorem coe_ideleComplexConj (z : IdeleGroup (𝓞 E) E) :
    (ideleComplexConj z : AdeleRing (𝓞 E) E) =
      adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E) z := by
  unfold ideleComplexConj; rfl

@[simp]
theorem ideleComplexConj_involutive (z : IdeleGroup (𝓞 E) E) :
    ideleComplexConj (ideleComplexConj z) = z := by
  apply Units.ext
  change adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)
      (adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E) z) = z
  have hsq : IsCMField.complexConj E * IsCMField.complexConj E = 1 :=
    AlgEquiv.ext (IsCMField.complexConj_apply_apply E)
  have hact := RingEquiv.congr_fun
    ((adeleGaloisAction (maximalRealSubfield E) E).map_mul
      (IsCMField.complexConj E) (IsCMField.complexConj E)) z
  rw [hsq, map_one] at hact
  exact hact.symm

theorem continuous_ideleComplexConj : Continuous (ideleComplexConj (E := E)) := by
  have hc := continuous_adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)
  refine Units.continuous_iff.mpr ⟨hc.comp Units.continuous_val, ?_⟩
  rw [show (fun z : IdeleGroup (𝓞 E) E ↦ (((ideleComplexConj z)⁻¹ : IdeleGroup (𝓞 E) E) :
      AdeleRing (𝓞 E) E)) = fun z ↦ adeleGaloisAction (maximalRealSubfield E) E
        (IsCMField.complexConj E) ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E) from
    funext fun z ↦ by rw [← map_inv]; rfl]
  exact hc.comp Units.continuous_coe_inv

private lemma scalar_normOneRatio_mem_cmUnitaryGroup (J : Matrix (Fin 1) (Fin 1) E)
    (z : IdeleGroup (𝓞 E) E) :
    Matrix.GeneralLinearGroup.scalar (Fin 1)
      (Units.map (cmAdeleTensorEquiv E).symm.toRingHom.toMonoidHom
        (z * (ideleComplexConj z)⁻¹)) ∈
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) := by
  let A_pos := AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
  let _ : StarRing (TensorProduct (maximalRealSubfield E) E A_pos) := cmTensorStarRing E A_pos
  let inc := (Algebra.TensorProduct.includeLeft :
    E →ₐ[maximalRealSubfield E] TensorProduct (maximalRealSubfield E) E A_pos).toRingHom
  let r : IdeleGroup (𝓞 E) E := z * (ideleComplexConj z)⁻¹
  change Matrix.GeneralLinearGroup.scalar (Fin 1)
    (Units.map (cmAdeleTensorEquiv E).symm.toRingHom.toMonoidHom r) ∈
    UnitarySimilitude.U (J.map inc)
  rw [UnitarySimilitude.mem_U_iff]
  have hnorm_r : r * ideleComplexConj r = 1 := by
    dsimp only [r]; rw [map_mul, map_inv, ideleComplexConj_involutive]; group
  have hnorm_ae : (r : AdeleRing (𝓞 E) E) *
      adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E) r = 1 := by
    rw [← coe_ideleComplexConj, ← Units.val_mul, hnorm_r, Units.val_one]
  have hnorm_tp : (cmAdeleTensorEquiv E).symm r *
      (cmTensorStarRing E A_pos).star ((cmAdeleTensorEquiv E).symm r) = 1 := by
    rw [← cmAdeleTensorEquiv_symm_adeleGaloisAction E r, ← map_mul, hnorm_ae, map_one]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.conjTranspose_apply]
  change (cmAdeleTensorEquiv E).symm r * J.map inc 0 0 *
    (cmTensorStarRing E A_pos).star ((cmAdeleTensorEquiv E).symm r) = J.map inc 0 0
  rw [mul_right_comm, hnorm_tp, one_mul]

/-- Idele-level norm-one ratio homomorphism $\mathbb{A}_E^\times \to*
\mathrm{U}(J)(\mathbb{A}_{E^+})$ sending $z \mapsto z \bar{z}^{-1}$. -/
def ideleNormOneRatioHom (J : Matrix (Fin 1) (Fin 1) E) :
    IdeleGroup (𝓞 E) E →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) where
  toFun z := ⟨Matrix.GeneralLinearGroup.scalar (Fin 1)
    (Units.map (cmAdeleTensorEquiv E).symm.toRingHom.toMonoidHom (z * (ideleComplexConj z)⁻¹)),
    scalar_normOneRatio_mem_cmUnitaryGroup J z⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext <| by
    simp only [Subgroup.coe_mul, ← map_mul]
    congr 2; rw [map_mul, mul_inv]; simp only [mul_assoc, mul_left_comm]

/-- **Adelic Norm-One Ratio Homomorphism**: $\mathrm{GL}_1(\mathbb{A}_E) \to*
\mathrm{U}(J)(\mathbb{A}_{E^+})$ sending $g$ ($z = \det g = g_{0,0}$) to $z \bar{z}^{-1}$. -/
def adelicNormOneRatioHom (J : Matrix (Fin 1) (Fin 1) E) :
    GL (Fin 1) (AdeleRing (𝓞 E) E) →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  (ideleNormOneRatioHom J).comp Matrix.GeneralLinearGroup.det

theorem continuous_ideleNormOneRatioHom (J : Matrix (Fin 1) (Fin 1) E) :
    let _ := cmAdeleTensorTopology E
    Continuous (ideleNormOneRatioHom J) := by
  let _ := cmAdeleTensorTopology E
  have hsymm_cont := (continuous_cmAdeleTensorEquiv_and_symm E).2
  have hrat_cont : Continuous (fun z : IdeleGroup (𝓞 E) E ↦ z * (ideleComplexConj z)⁻¹) :=
    continuous_id.mul (continuous_inv.comp continuous_ideleComplexConj)
  have hu_cont : Continuous (fun z : IdeleGroup (𝓞 E) E ↦
      Units.map (cmAdeleTensorEquiv E).symm.toRingHom.toMonoidHom (z * (ideleComplexConj z)⁻¹)) :=
    Units.continuous_iff.mpr ⟨hsymm_cont.comp (Units.continuous_val.comp hrat_cont),
      hsymm_cont.comp (Units.continuous_coe_inv.comp hrat_cont)⟩
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i; fin_cases j; exact Units.continuous_val.comp hu_cont
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i; fin_cases j; exact Units.continuous_coe_inv.comp hu_cont

theorem continuous_adelicNormOneRatioHom (J : Matrix (Fin 1) (Fin 1) E) :
    let _ := cmAdeleTensorTopology E
    Continuous (adelicNormOneRatioHom J) := by
  let _ := cmAdeleTensorTopology E
  exact (continuous_ideleNormOneRatioHom J).comp continuous_det_fin_one

/-- Rational norm-one ratio $e \mapsto e \bar{e}^{-1}$ into $\mathrm{U}(J)(E)$ for $1 \times 1$
matrices $J$. -/
def rationalNormOneUnit (J : Matrix (Fin 1) (Fin 1) E) (e : Eˣ) : UnitarySimilitude.U J :=
  let u : Eˣ := e * (Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, by
    rw [UnitarySimilitude.mem_U_iff]
    have hinv_c : (((Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹ : Eˣ) : E) =
        IsCMField.complexConj E ((e⁻¹ : Eˣ) : E) := by rw [← map_inv]; rfl
    have hnorm : (u : E) * IsCMField.complexConj E (u : E) = 1 := by
      dsimp only [u]
      rw [Units.val_mul, hinv_c, map_mul, IsCMField.complexConj_apply_apply]
      calc (e : E) * IsCMField.complexConj E ((e⁻¹ : Eˣ) : E) *
              (IsCMField.complexConj E (e : E) * ((e⁻¹ : Eˣ) : E))
          = ((e : E) * ((e⁻¹ : Eˣ) : E)) *
              (IsCMField.complexConj E (e : E) * IsCMField.complexConj E ((e⁻¹ : Eˣ) : E)) := by
                ring
        _ = 1 := by rw [Units.mul_inv, ← map_mul, Units.mul_inv, map_one, one_mul]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply]
    change (u : E) * J 0 0 * IsCMField.complexConj E (u : E) = J 0 0
    rw [mul_right_comm, hnorm, one_mul]⟩

/-- Diagonal embedding $\mathrm{U}(J)(E) \to* \mathrm{U}(J)(\mathbb{A}_{E^+})$. -/
def rationalToAdelicUnitaryHom {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    UnitarySimilitude.U J →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  cmUnitaryMap E J J
    (Algebra.TensorProduct.includeLeft :
      E →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingHom
    (fun _ ↦ rfl) rfl

/-- **Rational Principal Triviality via $\mathrm{U}(J)(E)$**: on $\mathrm{GL}_1(E) \hookrightarrow
\mathrm{GL}_1(\mathbb{A}_E)$, `adelicNormOneRatioHom J` factors through
`rationalToAdelicUnitaryHom J`. -/
theorem adelicNormOneRatioHom_rationalGLHom (J : Matrix (Fin 1) (Fin 1) E) (γ : GL (Fin 1) E) :
    adelicNormOneRatioHom J (rationalGLHom (𝓞 E) E 1 γ) =
      rationalToAdelicUnitaryHom J (rationalNormOneUnit J (Matrix.GeneralLinearGroup.det γ)) := by
  let e : Eˣ := Matrix.GeneralLinearGroup.det γ
  have hdet_rat : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 E) E 1 γ) =
      IdeleGroup.unitEmbedding (𝓞 E) E e := Units.ext <| by
    change Matrix.det (rationalGLHom (𝓞 E) E 1 γ).val = algebraMap E (AdeleRing (𝓞 E) E) e
    rw [Matrix.det_fin_one, rationalGLHom_val_apply]
    exact congrArg (algebraMap E (AdeleRing (𝓞 E) E)) (Matrix.det_fin_one γ.val).symm
  have hconj_prin : ideleComplexConj (IdeleGroup.unitEmbedding (𝓞 E) E e) =
      IdeleGroup.unitEmbedding (𝓞 E) E
        (Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e) :=
    Units.ext (adeleGaloisAction_algebraMap (maximalRealSubfield E) E (IsCMField.complexConj E) e)
  refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  unfold adelicNormOneRatioHom ideleNormOneRatioHom rationalToAdelicUnitaryHom rationalNormOneUnit
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hdet_rat, hconj_prin, ← map_inv, ← map_mul]
  change (cmAdeleTensorEquiv E).symm
      (algebraMap E (AdeleRing (𝓞 E) E)
        ((e * (Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹ : Eˣ) : E)) =
    (Algebra.TensorProduct.includeLeft :
      E →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))
      ((e * (Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹ : Eˣ) : E)
  exact cmAdeleTensorEquiv_symm_algebraMap E _

theorem ideleNormOneRatioHom_ideleComplexConj (J : Matrix (Fin 1) (Fin 1) E)
    (z : IdeleGroup (𝓞 E) E) :
    ideleNormOneRatioHom J (ideleComplexConj z) = (ideleNormOneRatioHom J z)⁻¹ := by
  have hmul : ideleNormOneRatioHom J (z * ideleComplexConj z) = 1 := by
    have h1 : (z * ideleComplexConj z) * (ideleComplexConj (z * ideleComplexConj z))⁻¹ = 1 := by
      rw [map_mul, ideleComplexConj_involutive, mul_comm (ideleComplexConj z) z, mul_inv_cancel]
    unfold ideleNormOneRatioHom
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, h1]
    exact Subtype.ext (by simp)
  rw [map_mul] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

theorem cmAdeleTensorEquiv_adelicNormOneRatioHom_entry (J : Matrix (Fin 1) (Fin 1) E)
    (g : GL (Fin 1) (AdeleRing (𝓞 E) E)) :
    cmAdeleTensorEquiv E ((adelicNormOneRatioHom J g).1.val 0 0) =
      (Matrix.GeneralLinearGroup.det g : AdeleRing (𝓞 E) E) *
        (ideleComplexConj (Matrix.GeneralLinearGroup.det g)⁻¹ : AdeleRing (𝓞 E) E) := by
  unfold adelicNormOneRatioHom ideleNormOneRatioHom
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  change cmAdeleTensorEquiv E ((cmAdeleTensorEquiv E).symm _) = _
  rw [RingEquiv.apply_symm_apply, ← map_inv ideleComplexConj, Units.val_mul]

end AdelicNormOneRatio

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
