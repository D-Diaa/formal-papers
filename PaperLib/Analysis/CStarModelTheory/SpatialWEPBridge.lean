module

public import PaperLib.Analysis.CStarModelTheory.WEP
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Arveson Extension into $\mathcal{B}(\mathcal{H})$ and Equivalence of Spatial and Bidual WEP

This module proves Arveson's extension theorem for unital completely positive maps into
$\mathcal{B}(\mathcal{H}) = (\mathcal{H} \toL[\mathbb{C}] \mathcal{H})$ for an arbitrary complex
Hilbert space $\mathcal{H}$, establishes descent of the bidual weak expectation property (`HasWEP`)
along relatively weakly injective unital $*$-homomorphisms, and proves under standard Lean axioms
that the
Banach-bidual formulations `HasWEP` and `HasQWEP` are equivalent to Lance's spatial bicommutant
weak expectation property `HasLanceWEP` and Kirchberg's quotient weak expectation property
`HasKirchbergQWEP`, respectively.

## Main declarations

- `CStarAlgebra.arveson_extension_boundedOperators`: every unital completely positive map
  $\psi : C \to \mathcal{B}(\mathcal{H})$ extends along any injective unital $*$-homomorphism
  $j : C \hookrightarrow B$ to a unital completely positive map
  $E : B \to \mathcal{B}(\mathcal{H})$.
- `CStarAlgebra.hasWEP_of_isRelativelyWeaklyInjective_of_hasWEP`,
  `CStarAlgebra.HasWEP.of_isRelativelyWeaklyInjective`: descent of `HasWEP` along relatively weakly
  injective unital $*$-homomorphisms.
- `CStarAlgebra.hasWEP_iff_hasLanceWEP`: equivalence between Banach-bidual `HasWEP` and Lance's
  spatial `HasLanceWEP`.
- `CStarAlgebra.hasQWEP_iff_hasKirchbergQWEP`: equivalence between surjective-homomorphic `HasQWEP`
  and ideal-quotient `HasKirchbergQWEP`.
- `CStarAlgebra.kirchbergQWEPConjecture_iff_forall_hasQWEP`: characterization of
  `KirchbergQWEPConjecture` in terms of `HasQWEP` on separable unital $C^*$-algebras.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra NNReal Matrix InnerProductSpace lp
open Filter Topology TopologicalSpace

namespace CStarAlgebra

universe u

/-! ### 1. Matrix-Operator Isomorphism, Riesz Representation, and Arveson Extension -/

section ArvesonAndDescent

private lemma partialOrder_eq_of_starOrderedRing {R : Type*} [NonUnitalRing R] [StarRing R]
    (o₁ o₂ : PartialOrder R) (h₁ : @StarOrderedRing R _ o₁ _) (h₂ : @StarOrderedRing R _ o₂ _) :
    o₁ = o₂ :=
  PartialOrder.ext fun x y ↦ by
    rw [@StarOrderedRing.le_iff R _ o₁ _ h₁, @StarOrderedRing.le_iff R _ o₂ _ h₂]

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {n : ℕ} {f : Fin n → X → ℂ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero =>
    exact (continuous_const : Continuous fun _ : X ↦ (0 : ℂ)).congr fun x ↦
      (Fin.sum_univ_zero fun i ↦ f i x).symm
  | succ _ ih =>
    exact ((hf 0).add (ih fun i ↦ hf i.succ)).congr fun x ↦
      (Fin.sum_univ_succ fun i ↦ f i x).symm

private noncomputable def clmOfSesquilinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : H → H → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hq_norm : ∀ x y : H, ‖q x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hq_add_left : ∀ x₁ x₂ y : H, q (x₁ + x₂) y = q x₁ y + q x₂ y)
    (hq_smul_left : ∀ (c : ℂ) (x y : H), q (c • x) y = star c * q x y)
    (hq_add_right : ∀ x y₁ y₂ : H, q x (y₁ + y₂) = q x y₁ + q x y₂)
    (hq_smul_right : ∀ (c : ℂ) (x y : H), q x (c • y) = c * q x y) : H →L[ℂ] H :=
  let formDual (y : H) : StrongDual ℂ H :=
    ({ toFun := fun x ↦ star (q x y)
       map_add' := fun x₁ x₂ ↦ by rw [hq_add_left, star_add]
       map_smul' := fun c x ↦ by
         rw [hq_smul_left, star_mul', star_star, RingHom.id_apply, smul_eq_mul] } :
      H →ₗ[ℂ] ℂ).mkContinuous (C * ‖y‖) fun x ↦ by
        change ‖star (q x y)‖ ≤ C * ‖y‖ * ‖x‖; rw [norm_star]; linarith [hq_norm x y]
  let opFun (y : H) : H := (InnerProductSpace.toDual ℂ H).symm (formDual y)
  have hop (x y : H) : ⟪x, opFun y⟫_ℂ = q x y := by
    have h1 : ⟪opFun y, x⟫_ℂ = star (q x y) := InnerProductSpace.toDual_symm_apply
    simpa [inner_conj_symm] using congr_arg star h1
  ({ toFun := opFun
     map_add' := fun y₁ y₂ ↦ ext_inner_left ℂ fun x ↦ by
       rw [hop, inner_add_right, hop, hop, hq_add_right]
     map_smul' := fun c y ↦ ext_inner_left ℂ fun x ↦ by
       rw [hop, RingHom.id_apply, inner_smul_right, hop, hq_smul_right] } :
    H →ₗ[ℂ] H).mkContinuous C fun y ↦ by
      change ‖opFun y‖ ≤ C * ‖y‖
      rw [show ‖opFun y‖ = ‖formDual y‖ from (InnerProductSpace.toDual ℂ H).symm.norm_map _]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg y)) _

private lemma inner_clmOfSesquilinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : H → H → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hq_norm : ∀ x y : H, ‖q x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hq_add_left : ∀ x₁ x₂ y : H, q (x₁ + x₂) y = q x₁ y + q x₂ y)
    (hq_smul_left : ∀ (c : ℂ) (x y : H), q (c • x) y = star c * q x y)
    (hq_add_right : ∀ x y₁ y₂ : H, q x (y₁ + y₂) = q x y₁ + q x y₂)
    (hq_smul_right : ∀ (c : ℂ) (x y : H), q x (c • y) = c * q x y) (x y : H) :
    ⟪x, clmOfSesquilinear q hC hq_norm hq_add_left hq_smul_left hq_add_right hq_smul_right y⟫_ℂ =
      q x y := by
  have h1 : ⟪clmOfSesquilinear q hC hq_norm hq_add_left hq_smul_left hq_add_right
      hq_smul_right y, x⟫_ℂ = star (q x y) := InnerProductSpace.toDual_symm_apply
  simpa [inner_conj_symm] using congr_arg star h1

private noncomputable def cstarMatrixToCLM {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K) :=
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  ∑ i : Fin k, ∑ j : Fin k,
    (eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) i)).comp
      ((M i j).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ K) j).comp
        eLp.toContinuousLinearMap))

private lemma cstarMatrixToCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K))
    (v : PiLp 2 (fun _ : Fin k ↦ K)) (r : Fin k) :
    cstarMatrixToCLM M v r = ∑ j : Fin k, M r j (v j) := by
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  let ev : PiLp 2 (fun _ : Fin k ↦ K) →+ K :=
    { toFun := fun u ↦ u r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum : cstarMatrixToCLM M v r =
      ∑ i : Fin k, ∑ j : Fin k, Pi.single (M := fun _ : Fin k ↦ K) i (M i j (v j)) r := by
    simp only [cstarMatrixToCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    change ev (∑ i : Fin k, ∑ j : Fin k, (eLp.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) i)) (M i j (v j))) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_sum ev _ _
  rw [hsum, Fintype.sum_eq_single r]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · intro i hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi)]

private noncomputable def cstarMatrixCLMEquiv (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K) ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K)) :=
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  let singleCLM (j : Fin k) : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K) :=
    eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) j)
  let projCLM (i : Fin k) : PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] K :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ K) i).comp eLp.toContinuousLinearMap
  let ev (r : Fin k) : PiLp 2 (fun _ : Fin k ↦ K) →+ K :=
    { toFun := fun u ↦ u r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  { toFun := cstarMatrixToCLM
    invFun := fun T ↦
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (projCLM i).comp (T.comp (singleCLM j)))
    left_inv := fun M ↦ by
      ext i j x; change cstarMatrixToCLM M (singleCLM j x) i = M i j x
      rw [cstarMatrixToCLM_apply, Fintype.sum_eq_single j]
      · change M i j (Pi.single (M := fun _ : Fin k ↦ K) j x j) = M i j x; simp
      · intro r hr; change M i r (Pi.single (M := fun _ : Fin k ↦ K) j x r) = 0
        simp [Pi.single_eq_of_ne hr]
    right_inv := fun T ↦ by
      ext v r; rw [cstarMatrixToCLM_apply]
      have hv : v = ∑ j : Fin k, singleCLM j (v j) := by
        ext i; change v i = ev i (∑ j : Fin k, singleCLM j (v j))
        rw [map_sum, Fintype.sum_eq_single i]
        · change v i = Pi.single (M := fun _ : Fin k ↦ K) i (v i) i; simp
        · intro j hj; change Pi.single (M := fun _ : Fin k ↦ K) j (v j) i = 0
          simp [Pi.single_eq_of_ne (Ne.symm hj)]
      change ∑ j : Fin k, (T (singleCLM j (v j))) r = T v r
      conv_rhs => rw [hv, map_sum]
      exact (map_sum (ev r) (fun j ↦ T (singleCLM j (v j))) Finset.univ).symm
    map_mul' := fun M N ↦ by
      ext v i; change cstarMatrixToCLM (M * N) v i = cstarMatrixToCLM M (cstarMatrixToCLM N v) i
      rw [cstarMatrixToCLM_apply, cstarMatrixToCLM_apply]
      simp_rw [cstarMatrixToCLM_apply, CStarMatrix.mul_apply, FunLike.coe_sum, Finset.sum_apply,
        map_sum]; exact Finset.sum_comm
    map_add' := fun _ _ ↦ by
      ext v i; simp only [cstarMatrixToCLM_apply, CStarMatrix.add_apply, add_apply, PiLp.add_apply,
        Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      ext v i; simp only [cstarMatrixToCLM_apply, CStarMatrix.smul_apply, smul_apply,
        PiLp.smul_apply, Finset.smul_sum]
    map_star' := fun M ↦ by
      change cstarMatrixToCLM (star M) = ContinuousLinearMap.adjoint (cstarMatrixToCLM M)
      rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
      simp only [PiLp.inner_apply, cstarMatrixToCLM_apply, CStarMatrix.star_apply, sum_inner,
        inner_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        ContinuousLinearMap.adjoint_inner_left (M j i) (v i) (u j)).trans Finset.sum_comm }

private lemma cstarMatrixCLMEquiv_symm_apply {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {k : ℕ}
    (T : PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K)) (i j : Fin k) (x : K) :
    (cstarMatrixCLMEquiv K k).symm T i j x = T (PiLp.single 2 j x) i := rfl

private lemma cstarMatrix_clm_nonneg_iff {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [oK : PartialOrder (K →L[ℂ] K)]
    [sK : StarOrderedRing (K →L[ℂ] K)] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    0 ≤ M ↔ ∀ v : Fin k → K, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
  obtain rfl := partialOrder_eq_of_starOrderedRing ContinuousLinearMap.instLoewnerPartialOrder oK
    inferInstance sK
  rw [← NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixCLMEquiv K k)
      (cstarMatrixCLMEquiv K k).injective, map_zero,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hinner (v : Fin k → K) :
      ⟪WithLp.toLp 2 v, cstarMatrixCLMEquiv K k M (WithLp.toLp 2 v)⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
    simp only [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪v i, cstarMatrixToCLM M (WithLp.toLp 2 v) i⟫_ℂ = ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ
    rw [cstarMatrixToCLM_apply, inner_sum]
  have hcompl (z : ℂ) : (z.re : ℂ) = z ∧ 0 ≤ z.re ↔ 0 ≤ starRingEnd ℂ z := by
    rw [Complex.le_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    exact ⟨fun ⟨hre, h0⟩ ↦ ⟨h0, by
        have him : z.im = 0 := by simpa using (congr_arg Complex.im hre).symm
        simp [him]⟩,
      fun ⟨h0, him⟩ ↦ ⟨Complex.ext rfl (by simp [neg_eq_zero.mp him.symm]), h0⟩⟩
  refine ⟨fun h v ↦ ?_, fun h u ↦ ?_⟩
  · have hv := (hcompl _).mp (h (WithLp.toLp 2 v)); rwa [inner_conj_symm, hinner] at hv
  · have hu := h (WithLp.ofLp u); rw [← hinner, ← inner_conj_symm] at hu; exact (hcompl _).mpr hu

private noncomputable def finDimCLMEquivMatrix (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] :
    (F →L[ℂ] F) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  let toLinEquiv : (F →L[ℂ] F) ≃⋆ₐ[ℂ] (F →ₗ[ℂ] F) :=
    { LinearMap.toContinuousLinearMap.symm with
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun T ↦ congr_arg ContinuousLinearMap.toLinearMap
        (LinearMap.adjoint_toContinuousLinearMap (T : F →ₗ[ℂ] F)).symm }
  (toLinEquiv.trans (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ F))).trans
    CStarMatrix.ofMatrixStarAlgEquiv

private noncomputable def compressSubUCP {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : Submodule ℂ H) [CompleteSpace F] :
    UCPMap (H →L[ℂ] H) (F →L[ℂ] F) where
  toLinearMap :=
    { toFun := fun T ↦ F.orthogonalProjectionOnto.comp (T.comp F.subtypeL)
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  map_one' := ContinuousLinearMap.ext fun x ↦
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_clm_nonneg_iff]; intro v
    have hEq : (∑ i : Fin k, ∑ j : Fin k, ⟪v i, F.orthogonalProjectionOnto (M i j (v j : H))⟫_ℂ) =
        ∑ i : Fin k, ∑ j : Fin k, ⟪(v i : H), M i j (v j : H)⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (v i) (M i j (v j : H))
    simpa [hEq] using (cstarMatrix_clm_nonneg_iff M).mp hM (fun i ↦ (v i : H))

/-- **Arveson's Extension Theorem for $\mathcal{B}(\mathcal{H})$**: every unital completely positive
map $\psi : C \to \mathcal{B}(\mathcal{H})$ into the bounded operators on a complex Hilbert space
$\mathcal{H}$ extends along any injective unital $*$-homomorphism $j : C \hookrightarrow B$ to a
unital completely positive map $E : B \to \mathcal{B}(\mathcal{H})$. -/
theorem arveson_extension_boundedOperators {C B H : Type*} [CStarAlgebra C] [CStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : C →⋆ₐ[ℂ] B) (hj : Function.Injective j) (ψ : UCPMap C (H →L[ℂ] H)) :
    ∃ E : UCPMap B (H →L[ℂ] H), ∀ c : C, E (j c) = ψ c := by
  let FinSub := { F : Submodule ℂ H // FiniteDimensional ℂ F }
  have hex : ∀ F : FinSub,
      let _ := F.2; let _ := FiniteDimensional.completeSpace ℂ F.1
      ∃ Φ : UCPMap B (F.1 →L[ℂ] F.1), ∀ c : C, Φ (j c) = compressSubUCP F.1 (ψ c) := fun F ↦ by
    have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
    let eF := finDimCLMEquivMatrix F.1
    obtain ⟨Ψ, hΨ⟩ := arveson_extension_cstarMatrix j hj (Module.finrank ℂ F.1)
      ((UCPMap.ofStarAlgHom eF.toStarAlgHom).comp ((compressSubUCP F.1).comp ψ))
    exact ⟨(UCPMap.ofStarAlgHom eF.symm.toStarAlgHom).comp Ψ, fun c ↦ by simp [hΨ c]⟩
  choose Φ hΦ using hex
  have _ : Nonempty FinSub := ⟨⟨⊥, inferInstance⟩⟩
  have _ : IsDirectedOrder FinSub := ⟨fun F₁ F₂ ↦ by
    have _ := F₁.2; have _ := F₂.2
    exact ⟨⟨F₁.1 ⊔ F₂.1, inferInstance⟩,
      (le_sup_left : F₁.1 ≤ F₁.1 ⊔ F₂.1), (le_sup_right : F₂.1 ≤ F₁.1 ⊔ F₂.1)⟩⟩
  let 𝒰 : Ultrafilter FinSub := Ultrafilter.of Filter.atTop
  let g : B → H → H → FinSub → ℂ := fun b x y F ↦
    let _ := F.2; let _ := FiniteDimensional.completeSpace ℂ F.1
    ⟪F.1.orthogonalProjectionOnto x, Φ F b (F.1.orthogonalProjectionOnto y)⟫_ℂ
  have hg_bound (b : B) (x y : H) (F : FinSub) : ‖g b x y F‖ ≤ ‖b‖ * ‖x‖ * ‖y‖ := by
    have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
    have h2 : ‖Φ F b (F.1.orthogonalProjectionOnto y)‖ ≤ ‖b‖ * ‖y‖ := ((Φ F b).le_opNorm _).trans
      (mul_le_mul ((Φ F).norm_apply_le b) (F.1.norm_orthogonalProjectionOnto_apply_le y)
        (norm_nonneg _) (norm_nonneg _))
    calc ‖g b x y F‖ ≤ ‖x‖ * (‖b‖ * ‖y‖) := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul
        (F.1.norm_orthogonalProjectionOnto_apply_le x) h2 (norm_nonneg _) (norm_nonneg _))
      _ = ‖b‖ * ‖x‖ * ‖y‖ := by ring
  let q : B → H → H → ℂ := fun b x y ↦ limUnder (𝒰 : Filter FinSub) (g b x y)
  have hq_t (b : B) (x y : H) : Tendsto (g b x y) (𝒰 : Filter FinSub) (𝓝 (q b x y)) := by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (‖b‖ * ‖x‖ * ‖y‖)).ultrafilter_le_nhds'
      (𝒰.map (g b x y)) (Filter.mem_map.mpr (Filter.Eventually.of_forall fun F ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hg_bound b x y F))
    exact tendsto_nhds_limUnder ⟨z, hz⟩
  have hq_norm (b : B) (x y : H) : ‖q b x y‖ ≤ ‖b‖ * ‖x‖ * ‖y‖ :=
    le_of_tendsto (hq_t b x y).norm (Filter.Eventually.of_forall (hg_bound b x y))
  have hq_add {b b₁ b₂ : B} {x x₁ x₂ y y₁ y₂ : H}
      (h : ∀ F : FinSub, g b x y F = g b₁ x₁ y₁ F + g b₂ x₂ y₂ F) :
      q b x y = q b₁ x₁ y₁ + q b₂ x₂ y₂ := tendsto_nhds_unique (hq_t b x y) <| by
    convert (hq_t b₁ x₁ y₁).add (hq_t b₂ x₂ y₂) using 1; exact funext h
  have hq_smul {b b' : B} {x x' y y' : H} {s : ℂ}
      (h : ∀ F : FinSub, g b x y F = s * g b' x' y' F) : q b x y = s * q b' x' y' :=
    tendsto_nhds_unique (hq_t b x y) <| by
      convert (hq_t b' x' y').const_mul s using 1; exact funext h
  let EOp (b : B) : H →L[ℂ] H :=
    clmOfSesquilinear (q b) (norm_nonneg b) (hq_norm b)
      (fun x₁ x₂ y ↦ hq_add fun F ↦ by
        have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
        simp only [g, map_add, inner_add_left])
      (fun s x y ↦ hq_smul fun F ↦ by
        have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
        simp only [g, map_smul, inner_smul_left, starRingEnd_apply])
      (fun x y₁ y₂ ↦ hq_add fun F ↦ by
        have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
        simp only [g, map_add, inner_add_right])
      (fun s x y ↦ hq_smul fun F ↦ by
        have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
        simp only [g, map_smul, inner_smul_right])
  have hEOp (b : B) (x y : H) : ⟪x, EOp b y⟫_ℂ = q b x y :=
    inner_clmOfSesquilinear (q b) _ _ _ _ _ _ x y
  have hEOp_ext (c : C) : EOp (j c) = ψ c := by
    ext y; refine ext_inner_left ℂ fun x ↦ ?_; rw [hEOp]
    let F₀ : FinSub := ⟨Submodule.span ℂ ({x, y} : Set H),
      FiniteDimensional.span_of_finite ℂ (Set.toFinite ({x, y} : Set H))⟩
    have hev : ∀ᶠ F in (𝒰 : Filter FinSub), g (j c) x y F = ⟪x, ψ c y⟫_ℂ := by
      refine (Ultrafilter.of_le (Filter.atTop : Filter FinSub))
        (Filter.eventually_atTop.mpr ⟨F₀, fun F hF ↦ ?_⟩)
      have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
      have hxF : x ∈ F.1 := hF (Submodule.subset_span (by simp))
      have hyF : y ∈ F.1 := hF (Submodule.subset_span (by simp))
      change ⟪F.1.orthogonalProjectionOnto x, Φ F (j c) (F.1.orthogonalProjectionOnto y)⟫_ℂ = _
      rw [hΦ F c]
      change ⟪F.1.orthogonalProjectionOnto x,
        F.1.orthogonalProjectionOnto (ψ c (F.1.orthogonalProjectionOnto y : H))⟫_ℂ = ⟪x, ψ c y⟫_ℂ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        congr_arg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxF⟩),
        congr_arg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyF⟩)]
    exact tendsto_nhds_unique (hq_t (j c) x y)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  let EL : B →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := EOp
      map_add' := fun b₁ b₂ ↦ by
        ext y; exact ext_inner_left ℂ fun x ↦ by
          rw [hEOp, add_apply, inner_add_right, hEOp, hEOp]
          exact hq_add fun F ↦ by
            have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
            simp only [g, map_add, add_apply, inner_add_right]
      map_smul' := fun s b ↦ by
        ext y; exact ext_inner_left ℂ fun x ↦ by
          rw [hEOp, RingHom.id_apply, smul_apply, inner_smul_right, hEOp]
          exact hq_smul fun F ↦ by
            have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
            simp only [g, map_smul, smul_apply, inner_smul_right] }
  refine ⟨⟨EL, by change EOp 1 = 1; rw [← map_one j, hEOp_ext 1, map_one], fun k M hM ↦ ?_⟩,
    hEOp_ext⟩
  rw [cstarMatrix_clm_nonneg_iff]; intro v
  rw [show (∑ i : Fin k, ∑ r : Fin k, ⟪v i, (M.map EL) i r (v r)⟫_ℂ) =
      ∑ i : Fin k, ∑ r : Fin k, q (M i r) (v i) (v r) from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ hEOp (M i r) (v i) (v r)]
  have ht : Tendsto (fun F : FinSub ↦ ∑ i : Fin k, ∑ r : Fin k, g (M i r) (v i) (v r) F)
      (𝒰 : Filter FinSub) (𝓝 (∑ i : Fin k, ∑ r : Fin k, q (M i r) (v i) (v r))) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun r _ ↦ hq_t (M i r) (v i) (v r)
  refine ge_of_tendsto ht (Filter.Eventually.of_forall fun F ↦ ?_)
  have _ := F.2; have _ := FiniteDimensional.completeSpace ℂ F.1
  exact (cstarMatrix_clm_nonneg_iff (M.map (Φ F))).mp
    ((Φ F).map_cstarMatrix_nonneg k M hM) (fun i ↦ F.1.orthogonalProjectionOnto (v i))

/-- Unconditional descent of the bidual weak expectation property along relatively weakly injective
unital $*$-homomorphisms: if $\iota : C \to A$ is relatively weakly injective and $A$ has `HasWEP`,
then $C$ has `HasWEP`. -/
theorem hasWEP_of_isRelativelyWeaklyInjective_of_hasWEP
    {C A : Type u} [CStarAlgebra C] [CStarAlgebra A] {ι : C →⋆ₐ[ℂ] A}
    (hι : IsRelativelyWeaklyInjective ι) (hA : HasWEP A) : HasWEP C := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let Fam : StateIndex A → Type u := fun ω ↦ (ω.1.GNS →L[ℂ] ω.1.GNS)
  let k : A →⋆ₐ[ℂ] CStarLpProduct Fam :=
    CStarLpProduct.prodStarAlgHom fun ω : StateIndex A ↦ ω.1.gnsStarAlgHom
  have hk_inj : Function.Injective k := by
    rw [injective_iff_map_eq_zero]; intro a ha
    refine (injective_iff_map_eq_zero (unitalGelfandNaimarkRep A)).mp
      (injective_unitalGelfandNaimarkRep A) a ?_
    ext ξ ω
    have hω : ω.1.gnsStarAlgHom a = 0 := by
      have h1 := congr_arg (CStarLpProduct.projStarAlgHom ω) ha
      rwa [CStarLpProduct.projStarAlgHom_apply, CStarLpProduct.prodStarAlgHom_apply,
        map_zero] at h1
    rw [unitalGelfandNaimarkRep_apply, hω, zero_apply, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  obtain ⟨Ψ, hΨ⟩ := hasWEP_iff.mp hA k hk_inj
  obtain ⟨Φ, hΦ⟩ := isRelativelyWeaklyInjective_iff.mp hι
  rw [hasWEP_iff]; intro B _ j hj
  choose E hE using fun ω : StateIndex A ↦
    arveson_extension_boundedOperators j hj (UCPMap.ofStarAlgHom (ω.1.gnsStarAlgHom.comp ι))
  let EProdLin : B →ₗ[ℂ] CStarLpProduct Fam :=
    { toFun := fun b ↦
        CStarLpProduct.ofFun (fun ω ↦ E ω b) ⟨‖b‖, fun ω ↦ (E ω).norm_apply_le b⟩
      map_add' := fun _ _ ↦ CStarLpProduct.ext fun ω ↦ by
        rw [CStarLpProduct.add_apply, CStarLpProduct.ofFun_apply, CStarLpProduct.ofFun_apply,
          CStarLpProduct.ofFun_apply, map_add]
      map_smul' := fun _ _ ↦ CStarLpProduct.ext fun ω ↦ by
        rw [RingHom.id_apply, CStarLpProduct.smul_apply, CStarLpProduct.ofFun_apply,
          CStarLpProduct.ofFun_apply, map_smul] }
  have hEProdLin (b : B) (ω : StateIndex A) : EProdLin b ω = E ω b :=
    CStarLpProduct.ofFun_apply (fun g ↦ E g b) ⟨‖b‖, fun g ↦ (E g).norm_apply_le b⟩ ω
  let EProd : UCPMap B (CStarLpProduct Fam) :=
    { toLinearMap := EProdLin
      map_one' := CStarLpProduct.ext fun ω ↦ by rw [hEProdLin, CStarLpProduct.one_apply, map_one]
      map_cstarMatrix_nonneg' := fun n M hM ↦ by
        rw [cstarMatrix_cstarLpProduct_nonneg_iff]; intro ω
        have hmap : (M.map EProdLin).map (CStarLpProduct.projStarAlgHom ω) = M.map (E ω) :=
          CStarMatrix.ext fun p q ↦ hEProdLin (M p q) ω
        rw [hmap]; exact (E ω).map_cstarMatrix_nonneg n M hM }
  have hEProd (c : C) : EProd (j c) = k (ι c) := CStarLpProduct.ext fun ω ↦ by
    change EProdLin (j c) ω = k (ι c) ω
    rw [hEProdLin, CStarLpProduct.prodStarAlgHom_apply]; exact hE ω c
  refine isRelativelyWeaklyInjective_iff.mpr ⟨Φ.compUCP (Ψ.compUCPMap EProd),
    isWeakConditionalExpectation_iff.mpr fun c ↦ ?_⟩
  have h1 : (Ψ.compUCPMap EProd) (j c) = evalBidual A (ι c) := by
    change Ψ (EProd (j c)) = evalBidual A (ι c)
    rw [hEProd c, isWeakConditionalExpectation_iff.mp hΨ (ι c)]
  rw [Φ.compUCP_eq_of_eq_evalBidual (Ψ.compUCPMap EProd) (j c) (ι c) h1,
    isWeakConditionalExpectation_iff.mp hΦ c]

/-- Dot-notation alias for `hasWEP_of_isRelativelyWeaklyInjective_of_hasWEP`: if $\iota : C \to A$
is relatively weakly injective and $A$ has `HasWEP`, then $C$ has `HasWEP`. -/
theorem HasWEP.of_isRelativelyWeaklyInjective
    {C A : Type u} [CStarAlgebra C] [CStarAlgebra A] {ι : C →⋆ₐ[ℂ] A}
    (hι : IsRelativelyWeaklyInjective ι) (hA : HasWEP A) : HasWEP C :=
  hasWEP_of_isRelativelyWeaklyInjective_of_hasWEP hι hA

end ArvesonAndDescent

/-! ### 2. Forward Direction: Bidual `HasWEP` Implies Lance's Spatial `HasLanceWEP` -/

section BidualToSpatial

section VecDual
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private noncomputable def vecDual (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) : StrongDual ℂ A :=
  ({ toFun := fun a ↦ ⟪ξ, π a η⟫_ℂ
     map_add' := fun a₁ a₂ ↦ by rw [map_add, add_apply, inner_add_right]
     map_smul' := fun c a ↦ by
       rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] } :
    A →ₗ[ℂ] ℂ).mkContinuous (‖ξ‖ * ‖η‖) fun a ↦ by
      change ‖⟪ξ, π a η⟫_ℂ‖ ≤ ‖ξ‖ * ‖η‖ * ‖a‖
      have h1 : ‖π a η‖ ≤ ‖a‖ * ‖η‖ := ((π a).le_opNorm η).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg η))
      calc ‖⟪ξ, π a η⟫_ℂ‖ ≤ ‖ξ‖ * ‖π a η‖ := norm_inner_le_norm ξ (π a η)
        _ ≤ ‖ξ‖ * (‖a‖ * ‖η‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg ξ)
        _ = ‖ξ‖ * ‖η‖ * ‖a‖ := by ring

private lemma vecDual_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) (a : A) :
    vecDual π ξ η a = ⟪ξ, π a η⟫_ℂ := rfl

private lemma norm_vecDual_le (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) :
    ‖vecDual π ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η)) _

private noncomputable def bidualToCLM (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Λ : Bidual A) : H →L[ℂ] H :=
  clmOfSesquilinear (fun ξ η ↦ Λ (vecDual π ξ η)) (norm_nonneg Λ)
    (fun ξ η ↦ (Λ.le_opNorm _).trans <| by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (norm_vecDual_le π ξ η) (norm_nonneg Λ))
    (fun x₁ x₂ η ↦ by rw [← map_add]; congr 1; ext a; simp [vecDual_apply])
    (fun c x η ↦ by
      rw [← smul_eq_mul, ← map_smul]; congr 1; ext a; simp [vecDual_apply]; ring)
    (fun ξ y₁ y₂ ↦ by rw [← map_add]; congr 1; ext a; simp [vecDual_apply, map_add])
    (fun c ξ y ↦ by rw [← smul_eq_mul, ← map_smul]; congr 1; ext a; simp [vecDual_apply, map_smul])

private lemma inner_bidualToCLM (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Λ : Bidual A) (ξ η : H) :
    ⟪ξ, bidualToCLM π Λ η⟫_ℂ = Λ (vecDual π ξ η) :=
  inner_clmOfSesquilinear _ _ _ _ _ _ _ ξ η

open scoped Pointwise in
private lemma bidualToCLM_mem_adjoin (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Λ : Bidual A) :
    bidualToCLM π Λ ∈ VonNeumannAlgebra.adjoin (Set.range π) := by
  have hstar : star (Set.range π) ⊆ Set.range π := by
    intro x hx; rw [Set.mem_star] at hx; rcases hx with ⟨a, ha⟩
    exact ⟨star a, by rw [map_star, ha, star_star]⟩
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_adjoin_of_star_subset hstar]
  intro y hy; ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
  have hvec : vecDual π ξ (y η) = vecDual π ((star y) ξ) η := by
    ext a; have hcomm : π a * y = y * π a := hy (π a) ⟨a, rfl⟩
    calc vecDual π ξ (y η) a = ⟪ξ, (π a * y) η⟫_ℂ := rfl
      _ = ⟪ξ, y (π a η)⟫_ℂ := by rw [hcomm]; rfl
      _ = ⟪(star y) ξ, π a η⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = vecDual π ((star y) ξ) η a := rfl
  calc ⟪ξ, (y * bidualToCLM π Λ) η⟫_ℂ = ⟪(star y) ξ, bidualToCLM π Λ η⟫_ℂ := by
        change ⟪ξ, y (bidualToCLM π Λ η)⟫_ℂ = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = Λ (vecDual π ((star y) ξ) η) := inner_bidualToCLM π Λ ((star y) ξ) η
    _ = Λ (vecDual π ξ (y η)) := by rw [← hvec]
    _ = ⟪ξ, (bidualToCLM π Λ * y) η⟫_ℂ := (inner_bidualToCLM π Λ ξ (y η)).symm

end VecDual

private theorem hasLanceWEP_of_hasWEP {A : Type u} [CStarAlgebra A] (hA : HasWEP A) :
    HasLanceWEP A := by
  rw [hasLanceWEP_iff]; intro H _ _ _ π hπ
  obtain ⟨Φ, hΦ⟩ := hasWEP_iff.mp hA π hπ
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let N := VonNeumannAlgebra.adjoin (Set.range π)
  let ΨLin : (H →L[ℂ] H) →ₗ[ℂ] N :=
    { toFun := fun T ↦ ⟨bidualToCLM π (Φ T), bidualToCLM_mem_adjoin π (Φ T)⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext <| by
        ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
        change ⟪ξ, bidualToCLM π (Φ (T₁ + T₂)) η⟫_ℂ =
          ⟪ξ, (bidualToCLM π (Φ T₁) + bidualToCLM π (Φ T₂)) η⟫_ℂ
        rw [inner_bidualToCLM, map_add, add_apply, add_apply, inner_add_right,
          inner_bidualToCLM, inner_bidualToCLM]
      map_smul' := fun c T ↦ Subtype.ext <| by
        ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
        change ⟪ξ, bidualToCLM π (Φ (c • T)) η⟫_ℂ = ⟪ξ, (c • bidualToCLM π (Φ T)) η⟫_ℂ
        rw [inner_bidualToCLM, map_smul, smul_apply, smul_apply, inner_smul_right,
          inner_bidualToCLM, smul_eq_mul] }
  have hΨ_ext (a : A) : (ΨLin (π a) : H →L[ℂ] H) = π a := by
    change bidualToCLM π (Φ (π a)) = π a
    rw [isWeakConditionalExpectation_iff.mp hΦ a]
    ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
    rw [inner_bidualToCLM, evalBidual_apply, vecDual_apply]
  let Ψ : (H →L[ℂ] H) →CP N :=
    { toLinearMap := ΨLin
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hinj : Function.Injective
            (CStarMatrix.mapₙₐ N.toStarSubalgebra.subtype.toNonUnitalStarAlgHom :
              CStarMatrix (Fin k) (Fin k) N →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) :=
          CStarMatrix.map_injective Subtype.coe_injective
        rw [← NonUnitalStarAlgHom.map_le_map_iff _ hinj, map_zero]
        change 0 ≤ (M.map ΨLin).map N.toStarSubalgebra.subtype.toLinearMap
        rw [cstarMatrix_clm_nonneg_iff]; intro v
        let F_v : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
          { toFun := fun X ↦ ∑ p : Fin k, ∑ q : Fin k, ⟪v p, π (X p q) (v q)⟫_ℂ
            map_add' := fun X Y ↦ by
              simp only [CStarMatrix.add_apply, map_add, add_apply, inner_add_right,
                Finset.sum_add_distrib]
            map_smul' := fun c X ↦ by
              simp only [CStarMatrix.smul_apply, map_smul, smul_apply, inner_smul_right,
                RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum] }
          fun X hX ↦ (cstarMatrix_clm_nonneg_iff (X.map π)).mp
            (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' π k X hX) v
        have hentry (p q : Fin k) : matrixEntryFunctional F_v p q = vecDual π (v p) (v q) := by
          ext a
          change (∑ r : Fin k, ∑ s : Fin k, ⟪v r, π (cstarMatrixSingle k p q a r s) (v s)⟫_ℂ) =
            ⟪v p, π a (v q)⟫_ℂ
          rw [Fintype.sum_eq_single p, Fintype.sum_eq_single q]
          · simp
          · intro s hs; simp [hs]
          · intro r hr; simp [hr]
        have hsum : (∑ p : Fin k, ∑ q : Fin k,
            ⟪v p, ((M.map ΨLin).map N.toStarSubalgebra.subtype.toLinearMap) p q (v q)⟫_ℂ) =
            ∑ p : Fin k, ∑ q : Fin k, (M.map Φ) p q (matrixEntryFunctional F_v p q) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            change ⟪v p, bidualToCLM π (Φ (M p q)) (v q)⟫_ℂ =
              Φ (M p q) (matrixEntryFunctional F_v p q)
            rw [inner_bidualToCLM, hentry]
        rw [hsum]; exact Φ.map_matrix_nonneg k M hM F_v }
  refine ⟨Ψ, ?_, hΨ_ext⟩
  rw [CompletelyPositiveMap.isContractive_iff_map_one_le_one]
  have h1 : Ψ 1 = 1 := Subtype.ext <| by
    change (ΨLin 1 : H →L[ℂ] H) = 1; rw [← map_one π, hΨ_ext 1, map_one]
  rw [h1]

end BidualToSpatial

/-! ### 3. Reverse Direction: Lance's Spatial `HasLanceWEP` Implies Bidual `HasWEP` -/

section SpatialToBidual

section WeakDualEval

variable {A : Type u} [CStarAlgebra A]

private noncomputable def stateDiffComb (p : ℝ × (WeakDual ℂ A × WeakDual ℂ A)) : WeakDual ℂ A :=
  p.1 • p.2.1 - (1 - p.1) • p.2.2

private lemma stateDiffComb_apply (p : ℝ × (WeakDual ℂ A × WeakDual ℂ A)) (a : A) :
    stateDiffComb p a = (p.1 : ℂ) * p.2.1 a - ((1 - p.1 : ℝ) : ℂ) * p.2.2 a := by
  change (WeakDual.toStrongDual (p.1 • p.2.1 - (1 - p.1) • p.2.2)) a = _
  simp [Complex.real_smul]

private lemma exists_apply_eq_re_of_realWeakDual (L : StrongDual ℝ (WeakDual ℂ A)) :
    ∃ x : A, ∀ φ : WeakDual ℂ A, L φ = (φ x).re := by
  let Lc : StrongDual ℂ (WeakDual ℂ A) :=
    { toFun := fun φ ↦ (L φ : ℂ) - Complex.I * (L (Complex.I • φ) : ℂ)
      map_add' := fun φ ψ ↦ by simp only [smul_add, map_add, Complex.ofReal_add]; ring
      map_smul' := fun z φ ↦ by
        have hz1 : z • φ = z.re • φ + z.im • (Complex.I • φ) := by
          rw [WeakDual.real_smul_eq_coe_smul, WeakDual.real_smul_eq_coe_smul, smul_smul, ← add_smul]
          congr 1; apply Complex.ext <;> simp
        have hz2 : Complex.I • (z • φ) = (-z.im) • φ + z.re • (Complex.I • φ) := by
          rw [smul_smul, WeakDual.real_smul_eq_coe_smul, WeakDual.real_smul_eq_coe_smul, smul_smul,
            ← add_smul]
          congr 1; apply Complex.ext <;> simp
        rw [hz2, hz1, map_add, map_add, L.map_smul, L.map_smul, L.map_smul, L.map_smul,
          RingHom.id_apply, smul_eq_mul]
        apply Complex.ext <;> simp
      cont := (Complex.continuous_ofReal.comp L.continuous).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (L.continuous.comp (continuous_const_smul Complex.I)))) }
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply Lc
  exact ⟨x, fun φ ↦ by simpa [Lc] using congr_arg Complex.re (hx φ)⟩

end WeakDualEval

section StateDecomposition

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (A) in
private noncomputable def stateDiffSet : Set (WeakDual ℂ A) :=
  stateDiffComb '' (Set.Icc (0 : ℝ) 1 ×ˢ (TauCeti.stateSpace A ×ˢ TauCeti.stateSpace A))

private lemma isCompact_stateDiffSet : IsCompact (stateDiffSet A) := by
  have hcont : Continuous (stateDiffComb (A := A)) :=
    WeakDual.continuous_of_continuous_eval fun a ↦ by
      rw [show (fun p : ℝ × (WeakDual ℂ A × WeakDual ℂ A) ↦ stateDiffComb p a) =
          fun p ↦ (p.1 : ℂ) * p.2.1 a - ((1 - p.1 : ℝ) : ℂ) * p.2.2 a from
        funext fun p ↦ stateDiffComb_apply p a]
      exact ((Complex.continuous_ofReal.comp continuous_fst).mul
        ((WeakDual.eval_continuous a).comp (continuous_fst.comp continuous_snd))).sub
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
          ((WeakDual.eval_continuous a).comp (continuous_snd.comp continuous_snd)))
  exact (isCompact_Icc.prod
    (TauCeti.isCompact_stateSpace.prod TauCeti.isCompact_stateSpace)).image hcont

private lemma exists_mem_stateSpace_smul_eq_add {φ₁ φ₂ : WeakDual ℂ A}
    (hφ₁ : φ₁ ∈ TauCeti.stateSpace A) (hφ₂ : φ₂ ∈ TauCeti.stateSpace A)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ φ ∈ TauCeti.stateSpace A, (a + b) • φ = a • φ₁ + b • φ₂ := by
  by_cases hab : a + b = 0
  · refine ⟨φ₁, hφ₁, ?_⟩
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    refine ⟨(a / (a + b)) • φ₁ + (b / (a + b)) • φ₂, TauCeti.convex_stateSpace hφ₁ hφ₂
      (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
      (by rw [← add_div]; exact div_self hpos.ne'), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

private lemma convex_stateDiffSet : Convex ℝ (stateDiffSet A) := by
  rintro _ ⟨⟨t₁, φ₁, ψ₁⟩, ⟨ht₁, hφ₁, hψ₁⟩, rfl⟩ _ ⟨⟨t₂, φ₂, ψ₂⟩, ⟨ht₂, hφ₂, hψ₂⟩, rfl⟩
    u v hu hv huv
  let t : ℝ := u * t₁ + v * t₂
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht₁.1, ht₂.1],
    by nlinarith [ht₁.2, ht₂.2]⟩
  have h1t : 1 - t = u * (1 - t₁) + v * (1 - t₂) := by dsimp [t]; linarith
  obtain ⟨φ, hφ, hφ_eq⟩ := exists_mem_stateSpace_smul_eq_add hφ₁ hφ₂
    (mul_nonneg hu ht₁.1) (mul_nonneg hv ht₂.1)
  obtain ⟨ψ, hψ, hψ_eq⟩ := exists_mem_stateSpace_smul_eq_add hψ₁ hψ₂
    (mul_nonneg hu (sub_nonneg.mpr ht₁.2)) (mul_nonneg hv (sub_nonneg.mpr ht₂.2))
  rw [← h1t] at hψ_eq
  refine ⟨⟨t, φ, ψ⟩, ⟨ht_mem, hφ, hψ⟩, DFunLike.ext _ _ fun a ↦ ?_⟩
  have hφa : (t : ℂ) * φ a = ((u * t₁ : ℝ) : ℂ) * φ₁ a + ((v * t₂ : ℝ) : ℂ) * φ₂ a := by
    simpa [WeakDual.real_smul_apply, t] using DFunLike.congr_fun hφ_eq a
  have hψa : ((1 - t : ℝ) : ℂ) * ψ a =
      ((u * (1 - t₁) : ℝ) : ℂ) * ψ₁ a + ((v * (1 - t₂) : ℝ) : ℂ) * ψ₂ a := by
    simpa [WeakDual.real_smul_apply] using DFunLike.congr_fun hψ_eq a
  change stateDiffComb (t, φ, ψ) a =
    (u : ℂ) * stateDiffComb (t₁, φ₁, ψ₁) a + (v : ℂ) * stateDiffComb (t₂, φ₂, ψ₂) a
  rw [stateDiffComb_apply, stateDiffComb_apply, stateDiffComb_apply, hφa, hψa]
  push_cast; ring

private lemma map_star_of_mem_stateSpace {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (a : A) : φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

private lemma mem_stateDiffSet_of_isSelfAdjoint_contraction [Nontrivial A] (f : StrongDual ℂ A)
    (hf_sa : ∀ a : A, f (star a) = star (f a)) (hf_norm : ‖f‖ ≤ 1) :
    StrongDual.toWeakDual f ∈ stateDiffSet A := by
  by_contra hf_not
  obtain ⟨L, u, hLK, hu⟩ := geometric_hahn_banach_closed_point convex_stateDiffSet
    isCompact_stateDiffSet.isClosed hf_not
  obtain ⟨x, hx⟩ := exists_apply_eq_re_of_realWeakDual L
  let h : A := (2⁻¹ : ℂ) • (x + star x)
  have hh_sa : IsSelfAdjoint h :=
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (2⁻¹ : ℂ)).smul (.add_star_self x)
  have _ : IsStarNormal h := hh_sa.isStarNormal
  have hval_sa {φ : WeakDual ℂ A} (hφ : ∀ a : A, φ (star a) = star (φ a)) :
      φ h = (L φ : ℂ) := by
    change (WeakDual.toStrongDual φ) ((2⁻¹ : ℂ) • (x + star x)) = (L φ : ℂ)
    rw [map_smul, map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hφ x, hx φ]
    apply Complex.ext <;> simp; ring
  have hLf_le : L (StrongDual.toWeakDual f) ≤ ‖h‖ := by
    have hf_h : f h = (L (StrongDual.toWeakDual f) : ℂ) := hval_sa hf_sa
    have h1 : |L (StrongDual.toWeakDual f)| = ‖f h‖ := by simp [hf_h]
    have h2 : ‖f h‖ ≤ ‖h‖ := (f.le_opNorm h).trans
      ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg h)).trans_eq (one_mul _))
    exact (le_abs_self _).trans (h1.trans_le h2)
  obtain ⟨ω, hω_ext, hω_norm⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq h
  have hω : ω ∈ TauCeti.stateSpace A := hω_ext.1
  have hω_abs : |L ω| = ‖h‖ := by
    have hω_h : ω h = (L ω : ℂ) := hval_sa (map_star_of_mem_stateSpace hω)
    rw [← hω_norm, hω_h, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 (L ω) with hnonneg | hneg
  · have hmem : ω ∈ stateDiffSet A :=
      ⟨⟨1, ω, ω⟩, ⟨⟨zero_le_one, le_rfl⟩, hω, hω⟩, DFunLike.ext _ _ fun a ↦ by
        simp [stateDiffComb_apply]⟩
    have hLw : L ω = ‖h‖ := by rwa [abs_of_nonneg hnonneg] at hω_abs
    linarith [hLK ω hmem]
  · have hmem : -ω ∈ stateDiffSet A :=
      ⟨⟨0, ω, ω⟩, ⟨⟨le_rfl, zero_le_one⟩, hω, hω⟩, DFunLike.ext _ _ fun a ↦ by
        change stateDiffComb (0, ω, ω) a = -(ω a)
        simp [stateDiffComb_apply]⟩
    have hLw : L (-ω) = ‖h‖ := by rw [map_neg]; rwa [abs_of_neg hneg] at hω_abs
    linarith [hLK (-ω) hmem]

private lemma exists_states_of_isSelfAdjoint_strongDual [Nontrivial A] (f : StrongDual ℂ A)
    (hf_sa : ∀ a : A, f (star a) = star (f a)) :
    ∃ (c₁ c₂ : ℝ) (ω₁ ω₂ : WeakDual ℂ A),
      ω₁ ∈ TauCeti.stateSpace A ∧ ω₂ ∈ TauCeti.stateSpace A ∧
      ∀ a : A, f a = (c₁ : ℂ) * ω₁ a - (c₂ : ℂ) * ω₂ a := by
  by_cases hf0 : f = 0
  · obtain ⟨ω, hω⟩ := TauCeti.stateSpace_nonempty (A := A)
    exact ⟨0, 0, ω, ω, hω, hω, fun a ↦ by simp [hf0]⟩
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let f' : StrongDual ℂ A := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hf'_sa (a : A) : f' (star a) = star (f' a) := by simp [f', hf_sa a]
    have hf'_norm : ‖f'‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨⟨t, ω₁, ω₂⟩, ⟨_, hω₁, hω₂⟩, heq⟩ :=
      mem_stateDiffSet_of_isSelfAdjoint_contraction f' hf'_sa hf'_norm
    refine ⟨‖f‖ * t, ‖f‖ * (1 - t), ω₁, ω₂, hω₁, hω₂, fun a ↦ ?_⟩
    have ha : (t : ℂ) * ω₁ a - ((1 - t : ℝ) : ℂ) * ω₂ a = ((‖f‖⁻¹ : ℝ) : ℂ) * f a := by
      simpa [stateDiffComb_apply, f'] using DFunLike.congr_fun heq a
    have hmul := congr_arg ((‖f‖ : ℂ) * ·) ha
    have hne : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    rw [← hmul]; push_cast; ring

private lemma exists_four_vectors_of_state_rep [Nontrivial A] {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hstate : ∀ ω ∈ TauCeti.stateSpace A, ∃ ξ : H, ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = ω a)
    (f : StrongDual ℂ A) :
    ∃ (c : Fin 4 → ℂ) (ξ : Fin 4 → H), ∀ a : A, f a = ∑ r : Fin 4, c r * ⟪ξ r, π a (ξ r)⟫_ℂ := by
  let fStar : StrongDual ℂ A :=
    ({ toFun := fun a ↦ star (f (star a))
       map_add' := fun a₁ a₂ ↦ by rw [star_add, map_add, star_add]
       map_smul' := fun z a ↦ by
         rw [star_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply,
           smul_eq_mul] } : A →ₗ[ℂ] ℂ).mkContinuous ‖f‖ fun a ↦ by
      change ‖star (f (star a))‖ ≤ ‖f‖ * ‖a‖
      rw [norm_star, ← norm_star a]; exact f.le_opNorm (star a)
  have hfStar_apply (a : A) : fStar a = star (f (star a)) := rfl
  let f₁ : StrongDual ℂ A := (2⁻¹ : ℂ) • (f + fStar)
  let f₂ : StrongDual ℂ A := (-(2⁻¹ * Complex.I) : ℂ) • (f - fStar)
  have hf₁_sa (a : A) : f₁ (star a) = star (f₁ a) := by
    simp only [f₁, smul_apply, add_apply, hfStar_apply, star_star, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  have hf₂_sa (a : A) : f₂ (star a) = star (f₂ a) := by
    simp only [f₂, smul_apply, sub_apply, hfStar_apply, star_star, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  obtain ⟨c₁, c₂, ω₁, ω₂, hω₁, hω₂, hf₁_eq⟩ := exists_states_of_isSelfAdjoint_strongDual f₁ hf₁_sa
  obtain ⟨d₁, d₂, ω₃, ω₄, hω₃, hω₄, hf₂_eq⟩ := exists_states_of_isSelfAdjoint_strongDual f₂ hf₂_sa
  obtain ⟨ξ₀, hξ₀⟩ := hstate ω₁ hω₁; obtain ⟨ξ₁, hξ₁⟩ := hstate ω₂ hω₂
  obtain ⟨ξ₂, hξ₂⟩ := hstate ω₃ hω₃; obtain ⟨ξ₃, hξ₃⟩ := hstate ω₄ hω₄
  refine ⟨![(c₁ : ℂ), -(c₂ : ℂ), Complex.I * (d₁ : ℂ), -Complex.I * (d₂ : ℂ)],
    ![ξ₀, ξ₁, ξ₂, ξ₃], fun a ↦ ?_⟩
  have hsplit : f a = f₁ a + Complex.I * f₂ a := by
    simp only [f₁, f₂, smul_apply, add_apply, sub_apply, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  rw [hsplit, hf₁_eq a, hf₂_eq a, ← hξ₀ a, ← hξ₁ a, ← hξ₂ a, ← hξ₃ a, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma exists_gnsVector_apply_of_mem_stateSpace {ω : WeakDual ℂ A}
    (hω : ω ∈ TauCeti.stateSpace A) :
    ∃ ξ : UniversalGNSSpace A, ∀ a : A, ⟪ξ, unitalGelfandNaimarkRep A a ξ⟫_ℂ = ω a := by
  classical
  obtain ⟨ω₀, hω_norm, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hω
  let idx : StateIndex A := ⟨ω₀, hω_norm⟩
  refine ⟨lp.single 2 idx ω₀.gnsVector, fun a ↦ ?_⟩
  rw [lp.inner_single_left, unitalGelfandNaimarkRep_apply, lp.single_apply_self]
  change ⟪ω₀.gnsVector, ω₀.gnsNonUnitalStarAlgHom a ω₀.gnsVector⟫_ℂ = ω₀ a
  rw [ω₀.gnsNonUnitalStarAlgHom_apply_gnsVector, ω₀.inner_gnsVector_coe]

variable (A) in
private lemma exists_universal_state_rep :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π ∧
      ∀ ω ∈ TauCeti.stateSpace A, ∃ ξ : H, ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = ω a :=
  ⟨UniversalGNSSpace A, inferInstance, inferInstance, inferInstance,
    unitalGelfandNaimarkRep A, injective_unitalGelfandNaimarkRep A,
    fun _ hω ↦ exists_gnsVector_apply_of_mem_stateSpace hω⟩

end StateDecomposition

section MatrixCentralizer

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private lemma coe_adjoin_range (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (VonNeumannAlgebra.adjoin (Set.range π) : Set (H →L[ℂ] H)) =
      (π.range : Set (H →L[ℂ] H)).centralizer.centralizer := by
  have hrange : (π.range : Set (H →L[ℂ] H)) = Set.range π := rfl
  rw [hrange, VonNeumannAlgebra.coe_adjoin_of_star_subset]
  intro x hx; rw [Set.mem_star] at hx; rcases hx with ⟨a, ha⟩
  exact ⟨star a, by rw [map_star, ha, star_star]⟩

private noncomputable def matrixRep (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)) :=
  (cstarMatrixCLMEquiv H k).toStarAlgHom.comp
    { CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom with
      map_one' := by
        ext i j x
        change π ((1 : CStarMatrix (Fin k) (Fin k) A) i j) x =
          ((1 : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) i j) x
        simp only [CStarMatrix.one_apply]; split_ifs <;> simp
      commutes' := fun z ↦ by
        ext i j x
        change π ((algebraMap ℂ (CStarMatrix (Fin k) (Fin k) A) z) i j) x =
          ((algebraMap ℂ (CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) z) i j) x
        simp only [CStarMatrix.algebraMap_apply]; split_ifs <;>
          simp [Algebra.algebraMap_eq_smul_one] }

private lemma injective_matrixRep {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (k : ℕ) :
    Function.Injective (matrixRep π k) :=
  (cstarMatrixCLMEquiv H k).injective.comp (CStarMatrix.map_injective hπ)

private lemma mem_centralizer_centralizer_matrixRep (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (VonNeumannAlgebra.adjoin (Set.range π))) :
    cstarMatrixCLMEquiv H k
        (M.map (VonNeumannAlgebra.adjoin (Set.range π)).toStarSubalgebra.subtype) ∈
      ((matrixRep π k).range :
        Set (PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ]
          PiLp 2 (fun _ : Fin k ↦ H))).centralizer.centralizer := by
  let e_k := cstarMatrixCLMEquiv H k
  let Y : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) :=
    M.map (VonNeumannAlgebra.adjoin (Set.range π)).toStarSubalgebra.subtype
  intro Z hZ
  let W : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) := e_k.symm Z
  suffices hWY : W * Y = Y * W by
    have heq := congr_arg e_k hWY
    rwa [map_mul, map_mul, e_k.apply_symm_apply] at heq
  have hW_comm (p q : Fin k) (a : A) :
      cstarMatrixSingle k p q (π a) * W = W * cstarMatrixSingle k p q (π a) := by
    have hsingle :
        e_k (cstarMatrixSingle k p q (π a)) = matrixRep π k (cstarMatrixSingle k p q a) :=
      congr_arg e_k <| CStarMatrix.ext fun r s ↦ by
        change cstarMatrixSingle k p q (π a) r s = π (cstarMatrixSingle k p q a r s)
        simp only [cstarMatrixSingle_apply]; split_ifs <;> simp
    have hcomm := hZ (matrixRep π k (cstarMatrixSingle k p q a)) ⟨cstarMatrixSingle k p q a, rfl⟩
    rw [← hsingle] at hcomm
    have heq := congr_arg e_k.symm hcomm
    rwa [map_mul, map_mul, e_k.symm_apply_apply] at heq
  have hW_off {q s : Fin k} (hqs : q ≠ s) : W q s = 0 := by
    have h := congr_fun (congr_fun (hW_comm s q 1) s) s
    simp only [CStarMatrix.mul_apply, cstarMatrixSingle_apply, map_one] at h
    rw [Fintype.sum_eq_single q (fun t ht ↦ by simp [ht]),
      Finset.sum_eq_zero (fun t _ ↦ by simp [hqs.symm])] at h
    simpa using h
  have hW_diag (p r : Fin k) : W p p = W r r := by
    have h := congr_fun (congr_fun (hW_comm p r 1) p) r
    simp only [CStarMatrix.mul_apply, cstarMatrixSingle_apply, map_one] at h
    rw [Fintype.sum_eq_single r (fun t ht ↦ by simp [ht]),
      Fintype.sum_eq_single p (fun t ht ↦ by simp [ht])] at h
    simpa using h.symm
  have hW_cent (p : Fin k) : W p p ∈ (π.range : Set (H →L[ℂ] H)).centralizer := by
    rintro _ ⟨a, rfl⟩
    have h := congr_fun (congr_fun (hW_comm p p a) p) p
    simp only [CStarMatrix.mul_apply, cstarMatrixSingle_apply] at h
    rw [Fintype.sum_eq_single p (fun t ht ↦ by simp [ht]),
      Fintype.sum_eq_single p (fun t ht ↦ by simp [ht])] at h
    simpa using h
  refine CStarMatrix.ext fun p r ↦ ?_
  simp only [CStarMatrix.mul_apply]
  rw [Fintype.sum_eq_single p (fun t ht ↦ by rw [hW_off ht.symm, zero_mul]),
    Fintype.sum_eq_single r (fun t ht ↦ by rw [hW_off ht, mul_zero]), ← hW_diag p r]
  have hM_mem : (M p r : H →L[ℂ] H) ∈ (π.range : Set (H →L[ℂ] H)).centralizer.centralizer := by
    rw [← coe_adjoin_range π]; exact (M p r).2
  exact hM_mem (W p p) (hW_cent p)

private lemma exists_adjoinToBidualCLM (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ_inj : Function.Injective π)
    (cf : StrongDual ℂ A → Fin 4 → ℂ) (ξf : StrongDual ℂ A → Fin 4 → H)
    (hspec : ∀ (f : StrongDual ℂ A) (a : A), f a = ∑ r : Fin 4, cf f r * ⟪ξf f r, π a (ξf f r)⟫_ℂ) :
    ∃ ΥCLM : VonNeumannAlgebra.adjoin (Set.range π) →L[ℂ] Bidual A,
      (∀ T, ‖ΥCLM T‖ ≤ ‖T‖) ∧
      ∀ (f : StrongDual ℂ A) (T : VonNeumannAlgebra.adjoin (Set.range π)),
        ΥCLM T f = ∑ r : Fin 4, cf f r * ⟪ξf f r, (T : H →L[ℂ] H) (ξf f r)⟫_ℂ := by
  let N := VonNeumannAlgebra.adjoin (Set.range π)
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  let S := π.range
  let extSOT (f : StrongDual ℂ A) (T : H →Lₚₜ[ℂ] H) : ℂ :=
    ∑ r : Fin 4, cf f r * ⟪ξf f r, (T : H →L[ℂ] H) (ξf f r)⟫_ℂ
  have hcont (f : StrongDual ℂ A) : Continuous (extSOT f) :=
    continuous_sum_fin fun r ↦ continuous_const.mul <|
      continuous_const.inner (continuous_eval_const (ξf f r))
  let extF (f : StrongDual ℂ A) (T : N) : ℂ :=
    ∑ r : Fin 4, cf f r * ⟪ξf f r, (T : H →L[ℂ] H) (ξf f r)⟫_ℂ
  have hunique (f : StrongDual ℂ A) (g : (H →Lₚₜ[ℂ] H) → ℂ) (hg : Continuous g)
      (hrep : ∀ a : A, g (q (π a)) = f a) (T : N) : extF f T = g (q (T : H →L[ℂ] H)) := by
    have hT_cc : (T : H →L[ℂ] H) ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
      rw [← coe_adjoin_range π]; exact T.2
    have hmem : q (T : H →L[ℂ] H) ∈ closure (q '' (S : Set (H →L[ℂ] H))) := by
      rw [S.closure_image_toPointwiseConvergenceCLM]; exact ⟨T.1, hT_cc, rfl⟩
    exact closure_minimal
      (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact (hspec f a).symm.trans (hrep a).symm)
      (isClosed_eq (hcont f) hg) hmem
  have hext_add (f₁ f₂ : StrongDual ℂ A) (T : N) :
      extF (f₁ + f₂) T = extF f₁ T + extF f₂ T :=
    hunique (f₁ + f₂) (fun X ↦ extSOT f₁ X + extSOT f₂ X) ((hcont f₁).add (hcont f₂))
      (fun a ↦ by
        change (∑ r : Fin 4, cf f₁ r * ⟪ξf f₁ r, π a (ξf f₁ r)⟫_ℂ) +
          (∑ r : Fin 4, cf f₂ r * ⟪ξf f₂ r, π a (ξf f₂ r)⟫_ℂ) = f₁ a + f₂ a
        rw [← hspec f₁ a, ← hspec f₂ a]) T
  have hext_smul (z : ℂ) (f : StrongDual ℂ A) (T : N) : extF (z • f) T = z * extF f T :=
    hunique (z • f) (fun X ↦ z * extSOT f X) (continuous_const.mul (hcont f))
      (fun a ↦ by
        change z * ∑ r : Fin 4, cf f r * ⟪ξf f r, π a (ξf f r)⟫_ℂ = z * f a
        rw [← hspec f a]) T
  have hext_norm (f : StrongDual ℂ A) (T : N) : ‖extF f T‖ ≤ ‖f‖ * ‖T‖ := by
    have hunit (U : N) (hU : ‖U‖ ≤ 1) : ‖extF f U‖ ≤ ‖f‖ := by
      have hU_cc : (U : H →L[ℂ] H) ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
        rw [← coe_adjoin_range π]; exact U.2
      have hmem : q (U : H →L[ℂ] H) ∈
          closure (q '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
        rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
        exact ⟨U.1, ⟨hU_cc, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
      refine closure_minimal ?_
        (isClosed_le (continuous_norm.comp (hcont f)) continuous_const) hmem
      rintro _ ⟨x, ⟨⟨a, ha_eq⟩, hball⟩, rfl⟩
      have ha_x : π a = x := ha_eq; subst ha_x
      have ha_norm : ‖a‖ ≤ 1 := by
        rw [← NonUnitalStarAlgHom.norm_map π hπ_inj a]
        simpa [Metric.mem_closedBall, dist_zero_right] using hball
      change ‖extSOT f (q (π a))‖ ≤ ‖f‖
      rw [show extSOT f (q (π a)) = f a from (hspec f a).symm]
      exact (f.le_opNorm a).trans
        ((mul_le_mul_of_nonneg_left ha_norm (norm_nonneg f)).trans_eq (mul_one ‖f‖))
    by_cases hT0 : T = 0
    · subst hT0; simp [extF]
    · have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
      let U : N := ((‖T‖⁻¹ : ℝ) : ℂ) • T
      have hU_norm : ‖U‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le),
          inv_mul_cancel₀ hTpos.ne']
      have hU_eq : extF f U = ((‖T‖⁻¹ : ℝ) : ℂ) * extF f T := by
        simp only [extF, U, SetLike.val_smul, smul_apply, inner_smul_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have h1 := hunit U hU_norm
      rw [hU_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)] at h1
      exact ((inv_mul_le_iff₀ hTpos).mp h1).trans_eq (mul_comm ‖T‖ ‖f‖)
  let extDual (T : N) : Bidual A :=
    ({ toFun := fun f ↦ extF f T
       map_add' := fun f₁ f₂ ↦ hext_add f₁ f₂ T
       map_smul' := fun z f ↦ by rw [hext_smul, RingHom.id_apply, smul_eq_mul] } :
      StrongDual ℂ A →ₗ[ℂ] ℂ).mkContinuous ‖T‖ fun f ↦ by rw [mul_comm]; exact hext_norm f T
  have hextDual_norm (T : N) : ‖extDual T‖ ≤ ‖T‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  refine ⟨({ toFun := extDual
             map_add' := fun T₁ T₂ ↦ by
               ext f; change extF f (T₁ + T₂) = extF f T₁ + extF f T₂
               simp only [extF, AddMemClass.coe_add, add_apply, inner_add_right, mul_add,
                 Finset.sum_add_distrib]
             map_smul' := fun z T ↦ by
               ext f; change extF f (z • T) = z * extF f T
               simp only [extF, SetLike.val_smul, smul_apply, inner_smul_right, Finset.mul_sum]
               exact Finset.sum_congr rfl fun r _ ↦ by ring } :
      N →ₗ[ℂ] Bidual A).mkContinuous 1 fun T ↦ by simpa using hextDual_norm T,
    hextDual_norm, fun _ _ ↦ rfl⟩

end MatrixCentralizer

section KaplanskyBidualExtension

variable {A H : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_adjoinToBidualUCP (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ_inj : Function.Injective π)
    (hspan : ∀ f : StrongDual ℂ A,
      ∃ (c : Fin 4 → ℂ) (ξ : Fin 4 → H), ∀ a : A, f a = ∑ r : Fin 4, c r * ⟪ξ r, π a (ξ r)⟫_ℂ) :
    ∃ Υ : UCPBidualMap (VonNeumannAlgebra.adjoin (Set.range π)) A,
      ∀ a : A, Υ ⟨π a, VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ = evalBidual A a := by
  choose cf ξf hspec using hspan
  obtain ⟨ΥCLM, hΥ_norm, hΥ_apply⟩ := exists_adjoinToBidualCLM π hπ_inj cf ξf hspec
  let N := VonNeumannAlgebra.adjoin (Set.range π)
  let oN₀ : PartialOrder N := inferInstance
  let sN₀ : StarOrderedRing N := inferInstance
  refine ⟨{ toContinuousLinearMap := ΥCLM
            map_one' := by
              ext f
              have h1 : (1 : N) = ⟨π 1, VonNeumannAlgebra.subset_adjoin _ ⟨1, rfl⟩⟩ :=
                Subtype.ext (map_one π).symm
              rw [h1, hΥ_apply, ← hspec f 1]; rfl
            norm_apply_le' := hΥ_norm
            map_matrix_nonneg' := fun {oN sN} k M hM ↦ ?_ },
    fun a ↦ by
      ext f
      change ΥCLM ⟨π a, VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ f = f a
      rw [hΥ_apply, ← hspec f a]⟩
  obtain rfl := partialOrder_eq_of_starOrderedRing oN₀ oN sN₀ sN
  rw [isMatrixPositive_iff]; intro F
  let H_k := PiLp 2 (fun _ : Fin k ↦ H)
  let q_k := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H_k H_k
  let e_k := cstarMatrixCLMEquiv H k
  let S_k := (matrixRep π k).range
  let M_op : H_k →L[ℂ] H_k := e_k (M.map N.toStarSubalgebra.subtype)
  have hM_nonneg : 0 ≤ M_op := map_nonneg e_k.toNonUnitalStarAlgHom
    (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' N.toStarSubalgebra.subtype k M hM)
  have hM_cl : q_k M_op ∈ closure (q_k '' ((S_k : Set (H_k →L[ℂ] H_k)) ∩ {y | 0 ≤ y})) := by
    rw [S_k.closure_image_toPointwiseConvergenceCLM_inter_nonneg]
    exact ⟨M_op, ⟨mem_centralizer_centralizer_matrixRep π M, hM_nonneg⟩, rfl⟩
  let ΦF (T : H_k →Lₚₜ[ℂ] H_k) : ℂ :=
    ∑ p : Fin k, ∑ r : Fin k, ∑ m : Fin 4,
      cf (matrixEntryFunctional F p r) m *
        ⟪ξf (matrixEntryFunctional F p r) m,
          (T : H_k →L[ℂ] H_k) (PiLp.single 2 r (ξf (matrixEntryFunctional F p r) m)) p⟫_ℂ
  have hΦF_cont : Continuous ΦF :=
    continuous_sum_fin fun p ↦ continuous_sum_fin fun r ↦ continuous_sum_fin fun m ↦
      continuous_const.mul <| continuous_const.inner <|
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin k ↦ H) p).continuous.comp
          (continuous_eval_const
            (PiLp.single (β := fun _ : Fin k ↦ H) 2 r (ξf (matrixEntryFunctional F p r) m)))
  have hclosed_nonneg : IsClosed {z : ℂ | 0 ≤ z} := by
    have hset : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp [Complex.le_def, eq_comm]
    rw [hset]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hM_val : (∑ p : Fin k, ∑ r : Fin k, (M.map ΥCLM) p r (matrixEntryFunctional F p r)) =
      ΦF (q_k M_op) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      change ΥCLM (M p r) (matrixEntryFunctional F p r) = _
      rw [hΥ_apply]
      refine Finset.sum_congr rfl fun m _ ↦ congr_arg _ <| congr_arg _ ?_
      have hsymm : e_k.symm M_op p r = (M p r : H →L[ℂ] H) := by
        change (e_k.symm (e_k (M.map N.toStarSubalgebra.subtype))) p r = _
        rw [e_k.symm_apply_apply]; rfl
      exact DFunLike.congr_fun hsymm.symm (ξf (matrixEntryFunctional F p r) m)
  rw [hM_val]
  refine closure_minimal ?_ (hclosed_nonneg.preimage hΦF_cont) hM_cl
  rintro _ ⟨y, ⟨⟨X, hXy⟩, hX_pos⟩, rfl⟩
  have hXy' : matrixRep π k X = y := hXy
  subst hXy'
  have hX_nonneg : 0 ≤ X := by
    rwa [← NonUnitalStarAlgHom.map_le_map_iff (matrixRep π k).toNonUnitalStarAlgHom
      (injective_matrixRep hπ_inj k), map_zero]
  have hX_val : ΦF (q_k (matrixRep π k X)) = F X := by
    have hent (p r : Fin k) (v : H) :
        matrixRep π k X (PiLp.single 2 r v) p = π (X p r) v := by
      rw [← cstarMatrixCLMEquiv_symm_apply (matrixRep π k X) p r]
      change (e_k.symm (e_k (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom X))) p r v = _
      rw [e_k.symm_apply_apply]; rfl
    calc ΦF (q_k (matrixRep π k X))
        = ∑ p : Fin k, ∑ r : Fin k, matrixEntryFunctional F p r (X p r) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
            change (∑ m : Fin 4, cf (matrixEntryFunctional F p r) m *
              ⟪ξf (matrixEntryFunctional F p r) m,
                matrixRep π k X (PiLp.single 2 r (ξf (matrixEntryFunctional F p r) m)) p⟫_ℂ) = _
            simp_rw [hent]; exact (hspec (matrixEntryFunctional F p r) (X p r)).symm
      _ = F (∑ p : Fin k, ∑ r : Fin k, cstarMatrixSingle k p r (X p r)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun p _ ↦ (map_sum F _ _).symm
      _ = F X := by rw [sum_cstarMatrixSingle]
  change 0 ≤ ΦF (q_k (matrixRep π k X))
  rw [hX_val]; exact F.map_nonneg hX_nonneg

end KaplanskyBidualExtension

private theorem hasWEP_of_hasLanceWEP {A : Type u} [CStarAlgebra A] (hA : HasLanceWEP A) :
    HasWEP A := by
  by_cases hsub : Subsingleton A
  · exact hasWEP_of_subsingleton A
  · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    let _ := CStarAlgebra.spectralOrder A
    let _ := CStarAlgebra.spectralOrderedRing A
    obtain ⟨H, _, _, _, π_u, hπ_inj, hstate⟩ := exists_universal_state_rep A
    obtain ⟨Φ₀, -, hΦ₀_ext⟩ := (hasLanceWEP_iff A).mp hA H π_u hπ_inj
    have hΦ₀_one : Φ₀ 1 = 1 := Subtype.ext (by rw [← map_one π_u, hΦ₀_ext 1, map_one]; rfl)
    let Φ₀_ucp := UCPMap.ofCompletelyPositiveMap Φ₀ hΦ₀_one
    obtain ⟨Υ, hΥ_rep⟩ := exists_adjoinToBidualUCP π_u hπ_inj
      (exists_four_vectors_of_state_rep π_u hstate)
    rw [hasWEP_iff]; intro B _ j hj
    obtain ⟨E, hE⟩ := arveson_extension_boundedOperators j hj (UCPMap.ofStarAlgHom π_u)
    refine isRelativelyWeaklyInjective_iff.mpr ⟨(Υ.compUCPMap Φ₀_ucp).compUCPMap E,
      isWeakConditionalExpectation_iff.mpr fun a ↦ ?_⟩
    have hΦa : Φ₀_ucp (π_u a) = ⟨π_u a, VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ :=
      Subtype.ext (hΦ₀_ext a)
    change Υ (Φ₀_ucp (E (j a))) = evalBidual A a
    rw [hE a, UCPMap.ofStarAlgHom_apply, hΦa, hΥ_rep a]

end SpatialToBidual

/-! ### 4. Equivalence of WEP, QWEP, and Kirchberg's QWEP Conjecture -/

section Equivalences

/-- **Equivalence of Banach-bidual WEP and Lance's spatial WEP:** a unital $C^*$-algebra `A` has
the Banach-bidual weak expectation property `HasWEP A` if and only if it has Lance's spatial
bicommutant weak expectation property `HasLanceWEP A`. -/
theorem hasWEP_iff_hasLanceWEP {A : Type u} [CStarAlgebra A] :
    HasWEP A ↔ HasLanceWEP A :=
  ⟨hasLanceWEP_of_hasWEP, hasWEP_of_hasLanceWEP⟩

/-- **Equivalence of surjective-homomorphic QWEP and Kirchberg's ideal-quotient QWEP:** a unital
$C^*$-algebra `A` has `HasQWEP A` if and only if it has `HasKirchbergQWEP A`. -/
theorem hasQWEP_iff_hasKirchbergQWEP {A : Type u} [CStarAlgebra A] :
    HasQWEP A ↔ HasKirchbergQWEP A := by
  rw [hasQWEP_iff, hasKirchbergQWEP_iff A]
  constructor
  · rintro ⟨B, instB, π, hB_wep, hπ_surj⟩
    let _ := instB
    exact ⟨B, instB, TwoSidedIdeal.ker π, NonUnitalStarAlgHom.isClosed_ker π,
      hasWEP_iff_hasLanceWEP.mp hB_wep, ⟨StarAlgHom.quotientKerEquivOfSurjective hπ_surj⟩⟩
  · rintro ⟨B, instB, I, hI_closed, hB_lance, ⟨e⟩⟩
    let _ := instB; let _ := hI_closed
    exact ⟨B, instB, e.toStarAlgHom.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I),
      hasWEP_iff_hasLanceWEP.mpr hB_lance,
      e.surjective.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I)⟩

/-- **Characterization of Kirchberg's QWEP Conjecture via `HasQWEP`:** `KirchbergQWEPConjecture`
holds if and only if every separable unital $C^*$-algebra in `Type` satisfies `HasQWEP`. -/
theorem kirchbergQWEPConjecture_iff_forall_hasQWEP :
    KirchbergQWEPConjecture ↔ ∀ (A : Type) [CStarAlgebra A] [SeparableSpace A], HasQWEP A := by
  rw [kirchbergQWEPConjecture_iff]
  exact ⟨fun h A _ _ ↦ hasQWEP_iff_hasKirchbergQWEP.mpr (h A),
    fun h A _ _ ↦ hasQWEP_iff_hasKirchbergQWEP.mp (h A)⟩

end Equivalences

end CStarAlgebra
