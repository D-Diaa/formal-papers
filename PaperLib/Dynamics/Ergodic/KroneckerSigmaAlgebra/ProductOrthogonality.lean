module

public import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.Basic

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.ProductSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Product Orthogonality for the Kronecker Factor and Separation Witnesses

This module proves the product orthogonality theorem for the Kronecker factor on a $\sigma$-finite
measure-preserving system and translates it into vanishing conditional expectations onto
`MeasureTheory.kroneckerSigmaAlgebra` for Cartesian squares, together with `[Nontrivial]`
separation witnesses between discrete-spectrum rotations and weakly mixing Bernoulli shifts:

1. `MeasureTheory.prodMul_mem_kroneckerSubspace_orthogonal`: if `g ∈ (kroneckerSubspace T μ hT)ᗮ`,
   then `Lp.prodMul g (star g) ∈ (kroneckerSubspace (Prod.map T T) (μ.prod μ) (hT.prod hT))ᗮ`.
2. `MeasureTheory.kroneckerProjection_prodMul_star_eq_zero_of_kroneckerProjection_eq_zero`:
   projection formulation.
3. `MeasureTheory.condExp_kroneckerSigmaAlgebra_prod_mul_conj_ae_eq_zero` and
   `MeasureTheory.condExp_kroneckerSigmaAlgebra_prod_mul_ae_eq_zero`: conditional expectation onto
   `kroneckerSigmaAlgebra _ (Prod.map T T) (μ.prod μ)` vanishes a.e. whenever `μ[f | 𝒦_T] =ᵐ[μ] 0`.
4. `MeasureTheory.exists_nontrivial_kroneckerSigmaAlgebra_witnesses`: contrasts `AddCircle (1 : ℝ)`
   irrational rotations (`lpMeas ... = ⊤`) with the one-sided Bernoulli shift on `ℕ → Bool`.

## Main declarations

- `MeasureTheory.prodMul_mem_kroneckerSubspace_orthogonal`,
  `MeasureTheory.kroneckerProjection_prodMul_star_eq_zero_of_kroneckerProjection_eq_zero`,
  `MeasureTheory.condExp_kroneckerSigmaAlgebra_prod_mul_conj_ae_eq_zero`,
  `MeasureTheory.condExp_kroneckerSigmaAlgebra_prod_mul_ae_eq_zero`,
  `MeasureTheory.exists_nontrivial_kroneckerSigmaAlgebra_witnesses`.
-/

@[expose] public section

open Filter Finset Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace MeasureTheory

section KroneckerProductOrthogonal

variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {μ : Measure X}

private lemma inner_star_star_lp (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with _ hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]; simp [RCLike.inner_apply, map_mul]

private lemma compMeasurePreserving_prod_prodMul [SigmaFinite μ] (hT : MeasurePreserving T μ μ)
    (u v : Lp ℂ 2 μ) : Lp.compMeasurePreserving (Prod.map T T) (hT.prod hT) (Lp.prodMul u v) =
      Lp.prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (Lp.prodMul u v) (hT.prod hT)).trans
      ((hT.prod hT).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v)),
    Lp.coeFn_prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (Lp.coeFn_compMeasurePreserving u hT),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (Lp.coeFn_compMeasurePreserving v hT)] with
    z hz1 hz2 hzu hzv
  rw [hz1, hz2, hzu, hzv]; rfl

private lemma compMeasurePreserving_star (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving T hT (star v) = star (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (star v) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)),
    (Lp.coeFn_star (Lp.compMeasurePreserving T hT v)).trans
      ((Lp.coeFn_compMeasurePreserving v hT).mono fun _ hx ↦ congrArg star hx)] with x hx1 hx2
  rw [hx1, hx2]; rfl

private lemma comp_adjoint_self_of_orth_ker {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →ₗᵢ[ℂ] E) {y : E}
    (hy : ∀ w : E, U.toContinuousLinearMap.adjoint w = 0 → ⟪w, y⟫_ℂ = 0) :
    U.toContinuousLinearMap (U.toContinuousLinearMap.adjoint y) = y := by
  let R : Submodule ℂ E := LinearMap.range U.toLinearMap
  have : CompleteSpace (⊤ : Submodule ℂ E) := IsClosed.completeSpace_coe (hs := isClosed_univ)
  have : CompleteSpace R := by
    rw [show R = Submodule.map U.toLinearMap ⊤ from LinearMap.range_eq_map U.toLinearMap]
    exact U.completeSpace_map ⊤
  have hmem : y ∈ Rᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    exact hy w (ext_inner_right ℂ fun x ↦ by
      rw [inner_zero_left, U.toContinuousLinearMap.adjoint_inner_left, ← inner_eq_zero_symm]
      exact hw (U x) ⟨x, rfl⟩)
  rw [Submodule.orthogonal_orthogonal] at hmem; rcases hmem with ⟨z, rfl⟩
  change U (U.toContinuousLinearMap.adjoint (U z)) = U z
  rw [show U.toContinuousLinearMap.adjoint (U z) = z from ext_inner_right ℂ fun x ↦ by
    rw [U.toContinuousLinearMap.adjoint_inner_left]; exact U.inner_map_map z x]

private lemma inner_prodMul_eq_zero_of_eig_kernel [SigmaFinite μ] (hT : MeasurePreserving T μ μ)
    {Ψ : Lp ℂ 2 (μ.prod μ)} {c : ℂ} (hc : c ≠ 0)
    (hΨ : Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T T) (hT.prod hT) Ψ = c • Ψ)
    (u v : Lp ℂ 2 μ)
    (h0 : (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap.adjoint u = 0 ∨
      (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap.adjoint v = 0) :
    ⟪Lp.prodMul u (star v), Ψ⟫_ℂ = 0 := by
  classical
  set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set Wᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (Prod.map T T) (hT.prod hT)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let bStar : HilbertBasis _ ℂ (Lp ℂ 2 μ) :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ star (b i))
      (by have hb := orthonormal_iff_ite.mp b.orthonormal
          refine orthonormal_iff_ite (v := fun i ↦ star (b i)).mpr fun i j ↦ ?_
          rw [inner_star_star_lp, hb i j]; split_ifs <;> simp)
      (by refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_; rw [Submodule.mem_orthogonal] at hw
          have hsw : star w ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
            rw [Submodule.mem_orthogonal]; intro x hx
            refine Submodule.span_induction (p := fun x _ ↦ ⟪x, star w⟫_ℂ = 0) ?_ (by simp)
              (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
              (fun _ _ _ h₁ ↦ by rw [inner_smul_left, h₁, mul_zero]) hx
            rintro _ ⟨i, rfl⟩; have h1 := hw (star (b i)) (Submodule.subset_span ⟨i, rfl⟩)
            have h2 : ⟪star (b i), w⟫_ℂ = conj ⟪b i, star w⟫_ℂ := by
              simpa [star_star] using inner_star_star_lp (b i) (star w)
            exact (map_eq_zero (starRingEnd ℂ)).mp (h2 ▸ h1)
          rw [← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot,
            Submodule.mem_bot] at hsw; simpa using congrArg star hsw)
  let bProd := HilbertBasis.prod b bStar
  have hΨ_eq : Ψ = c⁻¹ • Wᵢ Ψ := by rw [hΨ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hΨ_eq, inner_smul_right, mul_eq_zero]; right
  refine ((Wᵢ.toContinuousLinearMap.hasSum (bProd.hasSum_repr Ψ)).mapL
    (innerSL ℂ (Lp.prodMul u (star v)))).unique ?_
  convert hasSum_zero using 1; ext ij
  simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul, bProd,
    HilbertBasis.prod_apply, bStar, HilbertBasis.coe_mkOfOrthogonalEqBot, Wᵢ,
    Lp.compMeasurePreservingₗᵢ_apply, compMeasurePreserving_prod_prodMul hT,
    compMeasurePreserving_star hT, Lp.inner_prodMul, inner_star_star_lp]
  rcases h0 with hu | hv
  · have h : ⟪u, Uᵢ.toContinuousLinearMap (b ij.1)⟫_ℂ = 0 := by
      rw [← Uᵢ.toContinuousLinearMap.adjoint_inner_left, hu, inner_zero_left]
    simp only [Uᵢ, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] at h
    simp [h]
  · have h : ⟪v, Uᵢ.toContinuousLinearMap (b ij.2)⟫_ℂ = 0 := by
      rw [← Uᵢ.toContinuousLinearMap.adjoint_inner_left, hv, inner_zero_left]
    simp only [Uᵢ, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] at h
    simp [h]

/-- **Product orthogonality for the Kronecker factor:** if `g ∈ (kroneckerSubspace T μ hT)ᗮ`,
then `Lp.prodMul g (star g) ∈ (kroneckerSubspace (Prod.map T T) (μ.prod μ) (hT.prod hT))ᗮ`. -/
theorem prodMul_mem_kroneckerSubspace_orthogonal [SigmaFinite μ] (hT : MeasurePreserving T μ μ)
    {g : Lp ℂ 2 μ} (hg : g ∈ (kroneckerSubspace T μ hT)ᗮ) :
    Lp.prodMul g (star g) ∈ (kroneckerSubspace (Prod.map T T) (μ.prod μ) (hT.prod hT))ᗮ := by
  rw [mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero]
  intro c Ψ hΨ
  by_contra hne
  have hΨ0 : Ψ ≠ 0 := fun h0 ↦ hne (by rw [h0, inner_zero_left])
  set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set UT := Uᵢ.toContinuousLinearMap
  set Wᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (Prod.map T T) (hT.prod hT)
  have hc1 : ‖c‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hΨ0) <| by
    have hn := Wᵢ.norm_map Ψ; rw [hΨ, norm_smul] at hn; exact hn.trans (one_mul ‖Ψ‖).symm
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc1.symm ▸ one_ne_zero)
  have hc_conj : c⁻¹ = conj c := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1, one_pow, Complex.ofReal_one]
  have hc_conj' : c * conj c = 1 := by rw [← hc_conj, mul_inv_cancel₀ hc0]
  set A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := hilbertSchmidtProdOp Ψ
  have hadj_A : ∀ u, UT.adjoint (A (UT u)) = c • A u := fun u ↦ ext_inner_right ℂ fun v ↦ by
    rw [UT.adjoint_inner_left, inner_hilbertSchmidtProdOp]
    have hprod : Lp.prodMul (UT u) (star (UT v)) = Wᵢ (Lp.prodMul u (star v)) := by
      simp only [UT, Uᵢ, Wᵢ, LinearIsometry.coe_toContinuousLinearMap,
        Lp.compMeasurePreservingₗᵢ_apply]
      rw [← compMeasurePreserving_star hT v, ← compMeasurePreserving_prod_prodMul hT]
    rw [hprod, show Ψ = c⁻¹ • Wᵢ Ψ by rw [hΨ, smul_smul, inv_mul_cancel₀ hc0, one_smul],
      inner_smul_right, Wᵢ.inner_map_map, ← inner_hilbertSchmidtProdOp Ψ u v,
      inner_smul_left, show conj c = c⁻¹ from hc_conj.symm]
  have hA_range : ∀ x, UT (UT.adjoint (A x)) = A x := fun x ↦
    comp_adjoint_self_of_orth_ker Uᵢ fun w hw ↦ by
      rw [← inner_eq_zero_symm, inner_hilbertSchmidtProdOp]
      exact inner_prodMul_eq_zero_of_eig_kernel hT hc0 hΨ x w (Or.inr hw)
  have hA_comm : ∀ u, A (UT u) = c • UT (A u) := fun u ↦ by
    rw [← hA_range (UT u), hadj_A u, map_smul]
  have hAadj_range : ∀ x, UT (UT.adjoint (A.adjoint x)) = A.adjoint x := fun x ↦
    comp_adjoint_self_of_orth_ker Uᵢ fun w hw ↦ by
      rw [← inner_eq_zero_symm, A.adjoint_inner_left, inner_eq_zero_symm,
        inner_hilbertSchmidtProdOp]
      exact inner_prodMul_eq_zero_of_eig_kernel hT hc0 hΨ w x (Or.inl hw)
  have hadj_Aadj : ∀ v, UT.adjoint (A.adjoint (UT v)) = conj c • A.adjoint v := fun v ↦
    ext_inner_right ℂ fun u ↦ by
      rw [UT.adjoint_inner_left, A.adjoint_inner_left, hA_comm u, inner_smul_right]
      rw [show UT v = Uᵢ v from rfl, show UT (A u) = Uᵢ (A u) from rfl, Uᵢ.inner_map_map,
        ← A.adjoint_inner_left, inner_smul_left, starRingEnd_self_apply]
  have hAadj_comm : ∀ v, A.adjoint (UT v) = conj c • UT (A.adjoint v) := fun v ↦ by
    rw [← hAadj_range (UT v), hadj_Aadj v, map_smul]
  set M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := A.adjoint ∘L A
  have hM_comm : M ∘L UT = UT ∘L M := ContinuousLinearMap.ext fun u ↦ by
    simp only [M, ContinuousLinearMap.comp_apply, hA_comm, map_smul, hAadj_comm, smul_smul,
      hc_conj', one_smul]
  set P := kroneckerProjection T μ hT
  set Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - P
  have hQ_mem : ∀ x, Q x ∈ (kroneckerSubspace T μ hT)ᗮ := fun x ↦
    sub_kroneckerProjection_mem_orthogonal hT x
  have hQ_self : ∀ w ∈ (kroneckerSubspace T μ hT)ᗮ, Q w = w := fun w hw ↦ by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply]
    rw [(kroneckerProjection_eq_zero_iff hT).mpr hw, sub_zero]
  have hQ_symm : ∀ u v, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := fun u v ↦ by
    have hP : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := by
      dsimp only [P]; rw [kroneckerProjection_def]
      exact Submodule.inner_starProjection_left_eq_right (kroneckerSubspace T μ hT) u v
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, hP]
  have hQ_comm : UT ∘L Q = Q ∘L UT := by
    have hP := compMeasurePreserving_comp_kroneckerProjection hT
    ext u
    simp only [Q, UT, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    rw [show UT (P u) = P (UT u) from DFunLike.congr_fun hP u]
  set M₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Q ∘L M ∘L Q
  have hM₀_comp : IsCompactOperator M₀ :=
    ((isCompactOperator_hilbertSchmidtProdOp Ψ).clm_comp A.adjoint).clm_comp Q |>.comp_clm Q
  have hM₀_symm : (M₀ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric := fun u v ↦ by
    simp only [M₀, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, M]
    rw [hQ_symm, A.adjoint_inner_left, ← A.adjoint_inner_right, ← hQ_symm]
  have hM₀_comm : M₀ ∘L UT = UT ∘L M₀ := by
    calc M₀ ∘L UT = Q ∘L M ∘L (Q ∘L UT) := by simp [M₀, ContinuousLinearMap.comp_assoc]
      _ = Q ∘L (M ∘L UT) ∘L Q := by rw [← hQ_comm]; simp [ContinuousLinearMap.comp_assoc]
      _ = Q ∘L (UT ∘L M) ∘L Q := by rw [hM_comm]
      _ = (Q ∘L UT) ∘L M ∘L Q := by simp [ContinuousLinearMap.comp_assoc]
      _ = UT ∘L M₀ := by rw [← hQ_comm]; simp [M₀, ContinuousLinearMap.comp_assoc]
  have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
    have hzero : ⟪M₀ g, g⟫_ℂ = 0 := by
      rw [h0, zero_apply, inner_zero_left]
    have hval : ⟪M₀ g, g⟫_ℂ = ‖A g‖ ^ 2 := by
      simp only [M₀, ContinuousLinearMap.comp_apply, M, hQ_self g hg, hQ_symm]
      rw [A.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; simp
    have hsq : ‖A g‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re (hzero.symm.trans hval)
      simpa [← Complex.ofReal_pow] using hre.symm
    have hAg0 : A g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hinner0 : ⟪Lp.prodMul g (star g), Ψ⟫_ℂ = 0 := by
      rw [← inner_hilbertSchmidtProdOp Ψ g g, hAg0, inner_zero_left]
    exact hne (by rw [inner_eq_zero_symm]; exact hinner0)
  have hex_ev : ¬ ∀ α : ℂ, Module.End.HasEigenvalue (M₀ : Module.End ℂ (Lp ℂ 2 μ)) α → α = 0 :=
    (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hM₀_comp hM₀_symm).not.mpr hM₀_ne
  push Not at hex_ev
  obtain ⟨α, hα_ev, hα_ne⟩ := hex_ev
  let Eα := Module.End.eigenspace (M₀ : Module.End ℂ (Lp ℂ 2 μ)) α
  have : FiniteDimensional ℂ Eα :=
    ContinuousLinearMap.finite_dimensional_eigenspace hM₀_comp α hα_ne
  have : Nontrivial Eα :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hα_ev)
  have hinv_Eα : ∀ v ∈ Eα, UT.toLinearMap v ∈ Eα := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change M₀ (UT v) = α • UT v
    rw [show M₀ (UT v) = (M₀ ∘L UT) v from rfl, hM₀_comm, ContinuousLinearMap.comp_apply,
      show M₀ v = α • v from hv, map_smul]
  obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue (UT.toLinearMap.restrict hinv_Eα)
  obtain ⟨⟨φ, hφ_Eα⟩, hφ_eig⟩ := hlam_ev.exists_hasEigenvector
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hφ_eig.right (Subtype.ext h0)
  have hφ_UT : Uᵢ φ = lam • φ := congrArg Subtype.val hφ_eig.apply_eq_smul
  have hφ_kr : φ ∈ kroneckerSubspace T μ hT :=
    mem_kroneckerSubspace_of_compMeasurePreserving_smul hT hφ_UT
  have hφ_orth : φ ∈ (kroneckerSubspace T μ hT)ᗮ := by
    have hMφ : M₀ φ = α • φ := Module.End.mem_eigenspace_iff.mp hφ_Eα
    have hmem : α • φ ∈ (kroneckerSubspace T μ hT)ᗮ := by
      rw [← hMφ]; exact hQ_mem (M (Q φ))
    simpa [inv_smul_smul₀ hα_ne] using (kroneckerSubspace T μ hT)ᗮ.smul_mem α⁻¹ hmem
  exact hφ_ne
    (inner_self_eq_zero.mp ((Submodule.mem_orthogonal (kroneckerSubspace T μ hT) φ).mp
      hφ_orth φ hφ_kr))

/-- Projection form of `prodMul_mem_kroneckerSubspace_orthogonal`. -/
theorem kroneckerProjection_prodMul_star_eq_zero_of_kroneckerProjection_eq_zero [SigmaFinite μ]
    (hT : MeasurePreserving T μ μ) {g : Lp ℂ 2 μ} (hg : kroneckerProjection T μ hT g = 0) :
    kroneckerProjection (Prod.map T T) (μ.prod μ) (hT.prod hT) (Lp.prodMul g (star g)) = 0 :=
  (kroneckerProjection_eq_zero_iff (hT.prod hT)).mpr
    (prodMul_mem_kroneckerSubspace_orthogonal hT ((kroneckerProjection_eq_zero_iff hT).mp hg))

/-- Conditional-expectation form of product orthogonality (`ℂ`-valued `L²` observables): if
`μ[f | kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0`, then
`(μ.prod μ)[fun p : X × X ↦ f p.1 * conj (f p.2) | kroneckerSigmaAlgebra _ (Prod.map T T) _]`
equals `0` almost everywhere with respect to `μ.prod μ`. -/
theorem condExp_kroneckerSigmaAlgebra_prod_mul_conj_ae_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (hcond : μ[f | kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0) :
    (μ.prod μ)[fun p : X × X ↦ f p.1 * conj (f p.2) |
      kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (X × X))
        (Prod.map T T) (μ.prod μ)] =ᵐ[μ.prod μ] 0 := by
  have hg_orth : hf.toLp f ∈ (kroneckerSubspace T μ hT)ᗮ :=
    (mem_kroneckerSubspace_orthogonal_iff_condExp_ae_eq_zero hT hf).mpr hcond
  have hprod_orth := prodMul_mem_kroneckerSubspace_orthogonal hT hg_orth
  have hf_conj : MemLp (fun x ↦ conj (f x)) 2 μ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hf
  have hprod_mem : MemLp (fun p : X × X ↦ f p.1 * conj (f p.2)) 2 (μ.prod μ) :=
    hf.mul_prod hf_conj
  have hprod_eq : hprod_mem.toLp (fun p : X × X ↦ f p.1 * conj (f p.2)) =
      Lp.prodMul (hf.toLp f) (star (hf.toLp f)) := by
    apply Lp.ext
    filter_upwards [hprod_mem.coeFn_toLp, Lp.coeFn_prodMul (hf.toLp f) (star (hf.toLp f)),
      Measure.quasiMeasurePreserving_fst.tendsto_ae hf.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.tendsto_ae
        ((Lp.coeFn_star (hf.toLp f)).trans (hf.coeFn_toLp.mono fun _ hx ↦ congrArg star hx))] with
      p h1 h2 hp1 hp2
    rw [h1, h2, hp1, hp2]; rfl
  rw [← hprod_eq] at hprod_orth
  exact (mem_kroneckerSubspace_orthogonal_iff_condExp_ae_eq_zero
    (hT.prod hT) hprod_mem).mp hprod_orth

/-- Real-valued conditional-expectation form of product orthogonality: if
`μ[f | kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0`, then
`(μ.prod μ)[fun p : X × X ↦ f p.1 * f p.2 | kroneckerSigmaAlgebra _ (Prod.map T T) (μ.prod μ)]`
equals `0` almost everywhere with respect to `μ.prod μ`. -/
theorem condExp_kroneckerSigmaAlgebra_prod_mul_ae_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (hcond : μ[f | kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0) :
    (μ.prod μ)[fun p : X × X ↦ f p.1 * f p.2 |
      kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (X × X))
        (Prod.map T T) (μ.prod μ)] =ᵐ[μ.prod μ] 0 := by
  have hfc : MemLp (Complex.ofRealCLM ∘ f) 2 μ := Complex.ofRealCLM.comp_memLp' hf
  have hcond_c : μ[Complex.ofRealCLM ∘ f | kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0 :=
    ((Complex.ofRealCLM.comp_condExp_comm (hf.integrable one_le_two)).symm.trans
      (hcond.mono fun x hx ↦ by simp [hx]))
  have hprod_c := condExp_kroneckerSigmaAlgebra_prod_mul_conj_ae_eq_zero hT hfc hcond_c
  have hcomm := Complex.ofRealCLM.comp_condExp_comm
    ((hf.mul_prod hf).integrable one_le_two)
      (m := kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (X × X))
        (Prod.map T T) (μ.prod μ))
  have heq : (fun p : X × X ↦ (Complex.ofRealCLM ∘ f) p.1 * conj ((Complex.ofRealCLM ∘ f) p.2)) =
      (Complex.ofRealCLM ∘ fun p : X × X ↦ f p.1 * f p.2) := by
    ext p; simp
  rw [heq] at hprod_c
  exact (hcomm.trans hprod_c).mono fun p hp ↦ Complex.ofReal_eq_zero.mp (by simpa using hp)

end KroneckerProductOrthogonal

section KroneckerWitnesses

/-- **Kronecker $\sigma$-algebra separation witness:** on `AddCircle (1 : ℝ)` with irrational
rotation `√2 + ·`, `kroneckerSubspace = ⊤` (so `lpMeas` of `kroneckerSigmaAlgebra` fills all
`L²`); by contrast, on `ℕ → Bool` with the strongly mixing one-sided Bernoulli shift,
`kroneckerSubspace` misses centered cylinder indicators (`kroneckerSigmaAlgebra` projects them to
`ν.real A` and is strictly coarser than the Borel $\sigma$-algebra). -/
theorem exists_nontrivial_kroneckerSigmaAlgebra_witnesses :
    (∃ (μ : Measure (AddCircle (1 : ℝ))) (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)),
      Nontrivial (AddCircle (1 : ℝ)) ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
        1 < Module.rank ℂ (Lp ℂ 2 μ) ∧
        lpMeas ℂ ℂ (kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (AddCircle (1 : ℝ)))
          T μ) 2 μ = ⊤) ∧
    (∃ (ν : Measure (ℕ → Bool)) (S : (ℕ → Bool) → (ℕ → Bool)) (A : Set (ℕ → Bool)),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
        MeasurableSet A ∧ ν A ≠ 0 ∧ ν Aᶜ ≠ 0 ∧
        (ν[A.indicator (fun _ ↦ (1 : ℝ)) |
          kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (ℕ → Bool)) S ν] =ᵐ[ν]
          fun _ ↦ ν.real A) ∧
        kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (ℕ → Bool)) S ν ≠
          (inferInstance : MeasurableSpace (ℕ → Bool))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, T, hnt, hprob, hrank, herg, hds, _⟩ := exists_nontrivial_hasDiscreteSpectrum
    have hT : MeasurePreserving T μ μ := herg.1
    refine ⟨μ, T, hnt, hprob, hT, hrank, ?_⟩
    rw [← kroneckerSubspace_eq_lpMeas_kroneckerSigmaAlgebra hT,
      ← hasDiscreteSpectrum_iff_kroneckerSubspace_eq_top hT]
    exact hds
  · obtain ⟨ν, S, hprob, ⟨A, hA_meas, hA_ne0, hAc_ne0⟩, hsm⟩ := exists_nontrivial_isStronglyMixing
    have hS : MeasurePreserving S ν ν := hsm.measurePreserving
    have hwm : IsWeaklyMixing S ν := hsm.isWeaklyMixing
    let f : (ℕ → Bool) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hf_mem : MemLp f 2 ν :=
      (memLp_top_of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])).mono_exponent le_top
    have hf_int : ∫ x, f x ∂ν = ν.real A := by
      dsimp only [f]; rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
    let g : (ℕ → Bool) → ℝ := fun x ↦ f x - ν.real A
    have hg_mem : MemLp g 2 ν := hf_mem.sub (memLp_const _)
    have hgc_mem : MemLp (Complex.ofRealCLM ∘ g) 2 ν := Complex.ofRealCLM.comp_memLp' hg_mem
    have hg_orth : hgc_mem.toLp (Complex.ofRealCLM ∘ g) ∈ (kroneckerSubspace S ν hS)ᗮ := by
      rw [mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero]
      intro c φ hφ
      rcases eq_or_ne φ 0 with rfl | hφ0
      · exact inner_zero_left _
      have hφ_eig := hS.isKoopmanEigenfunction_of_koopman_smul hφ0 hφ
      obtain ⟨rfl, d, _, hφ_const⟩ := hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction hφ_eig
      rw [L2.inner_def]
      have hae : (fun x ↦ inner ℂ (φ x) (hgc_mem.toLp (Complex.ofRealCLM ∘ g) x)) =ᵐ[ν]
          fun x ↦ conj d * ((f x - ν.real A : ℝ) : ℂ) := by
        filter_upwards [hφ_const, hgc_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, Function.const_apply, Function.comp_apply, Complex.ofRealCLM_apply,
          RCLike.inner_apply]
        simp [g, mul_comm]
      rw [integral_congr_ae hae, integral_const_mul]
      have hint0 : ∫ x, ((f x - ν.real A : ℝ) : ℂ) ∂ν = 0 := by
        change ∫ x, Complex.ofRealCLM (g x) ∂ν = 0
        rw [Complex.ofRealCLM.integral_comp_comm (hg_mem.integrable one_le_two)]
        change Complex.ofRealCLM (∫ x, (f x - ν.real A) ∂ν) = 0
        rw [integral_sub (hf_mem.integrable one_le_two) (integrable_const _),
          hf_int, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, map_zero]
      rw [hint0, mul_zero]
    have hg_cond0 :=
      (mem_kroneckerSubspace_orthogonal_iff_condExp_real_ae_eq_zero hS hg_mem).mp hg_orth
    have hf_cond : ν[f | kroneckerSigmaAlgebra inferInstance S ν] =ᵐ[ν] fun _ ↦ ν.real A := by
      have hadd := condExp_add (hf_mem.integrable one_le_two) (integrable_const (-ν.real A))
        (kroneckerSigmaAlgebra inferInstance S ν)
      have hrew : f + (fun _ ↦ -ν.real A) = g := by
        ext x; dsimp only [Pi.add_apply, g]; ring
      rw [hrew, condExp_const (kroneckerSigmaAlgebra_le inferInstance S ν) (-ν.real A)] at hadd
      filter_upwards [hg_cond0, hadd] with x h1 h2
      dsimp only [Pi.zero_apply, Pi.add_apply] at h1 h2; linarith
    refine ⟨ν, S, A, inferInstance, hprob, hS, hA_meas, hA_ne0, hAc_ne0, hf_cond, fun heq ↦ ?_⟩
    have hfc : f =ᵐ[ν] fun _ ↦ ν.real A := by
      have hid := condExp_of_stronglyMeasurable (m := inferInstance) (μ := ν) le_rfl
        (measurable_const.indicator hA_meas).stronglyMeasurable (hf_mem.integrable one_le_two)
      have hcond_eq : ν[f | inferInstance] = ν[f | kroneckerSigmaAlgebra inferInstance S ν] := by
        congr 1; exact heq.symm
      rw [hcond_eq] at hid
      exact (EventuallyEq.of_eq hid.symm).trans hf_cond
    have hlt1_A : ν.real A < 1 := by
      have hsum : ν.real A + ν.real Aᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self,
          probReal_univ]
      have hpos_c : 0 < ν.real Aᶜ := ENNReal.toReal_pos hAc_ne0 (measure_ne_top ν Aᶜ)
      linarith
    have hae_A : ∃ x ∈ A, f x = ν.real A := by
      have hnot : ¬ (A ⊆ {x | f x ≠ ν.real A}) := fun hsub ↦
        hA_ne0 (measure_mono_null hsub (ae_iff.mp hfc))
      obtain ⟨x, hxA, hxf⟩ := Set.not_subset.mp hnot
      exact ⟨x, hxA, not_ne_iff.mp hxf⟩
    obtain ⟨x, hxA, hfx⟩ := hae_A
    dsimp only [f] at hfx
    rw [Set.indicator_of_mem hxA] at hfx
    linarith

end KroneckerWitnesses

end MeasureTheory
