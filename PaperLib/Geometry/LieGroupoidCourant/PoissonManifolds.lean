module

public import PaperLib.Geometry.LieGroupoidCourant.PoissonBivector
public import PaperLib.Geometry.LieGroupoidCourant.PoissonCohomology
public import TauCeti.Geometry.Manifold.Distribution.FlatChart
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere

import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Symplectic Leaves, Regular Foliations, and Rank Lower Semicontinuity on Poisson Manifolds

This module develops the local and immersed-submanifold geometry of Hausdorff, finite-dimensional,
boundaryless smooth Poisson manifolds under standard Lean axioms:

1. **Rank lower semicontinuity and regular symplectic foliations**:
   openness of `{x | r ≤ P.rankAt x}`, `eventually_rankAt_le`, smoothness and involutivity of
   constant-rank characteristic distributions (`isContMDiffDistribution_characteristicDist`,
   `isInvolutiveDistribution_characteristicDist`), and Frobenius flat charts flattening the
   characteristic distribution (`exists_flatChart_characteristicDist`).
2. **Diffeomorphism transport, open restriction, and product rank**:
   pushforward `PoissonManifold.transport` and Poisson morphisms `transportHom`,
   `transportSymmHom`, open restriction `restrictOpens` with inclusion `subtypeValHom`, and the
   product rank formula `rankAt_prod`.
3. **Immersed symplectic leaves and concrete witnesses**:
   `IsSymplecticLeaf` and `SymplecticLeaf`, integral-manifold and rank characterizations
   (`IsSymplecticLeaf.isIntegralManifold`, `IsSymplecticLeaf.rankAt_eq`), equivalence with
   Poisson immersions whose tangent range equals the characteristic distribution
   (`isSymplecticLeaf_iff_isPoissonSmoothMap`), full-dimensional leaves on connected symplectic
   manifolds (`isSymplecticLeaf_id_ofSymplectic`), and concrete leaves of jumping dimensions (`0`
   at the origin and `2` on `S²`) for `𝔰𝔬(3)*` alongside the Darboux plane leaf (`ℝ²`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Manifold Metric Module Set TauCeti TopologicalSpace
  VectorField WithLp
open scoped ContDiff Manifold Topology NNReal InnerProductSpace Matrix EuclideanSpace

namespace Manifold

namespace PoissonManifold

/-! ### 1. Rank Lower Semicontinuity, Symplectic Leaves, and Regular Symplectic Foliation -/

section RankAndRegularFoliation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private theorem exists_local_hamiltonian_indep (P : PoissonManifold I M) (x₀ : M) :
    ∃ (f : Fin (P.rankAt x₀) → C^∞⟮I, M; ℝ⟯) (U : Set M),
      IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, (Matrix.of fun i j ↦ P.bracket (f i) (f j) x).det ≠ 0) ∧
      ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ P.hamiltonianVectorField (f i) x) := by
  have : FiniteDimensional ℝ (TangentSpace I x₀) := ‹FiniteDimensional ℝ E›
  let b := Module.finBasisOfFinrankEq ℝ (P.isPoissonBracket.characteristicDist x₀)
    (P.rankAt_def x₀).symm
  have hf_ex : ∀ i, ∃ g : C^∞⟮I, M; ℝ⟯,
      P.hamiltonianVectorField g x₀ = (b i : TangentSpace I x₀) := fun i ↦ by
    rw [P.hamiltonianVectorField_def,
      ← P.isPoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField]
    exact (b i).2
  choose f hf using hf_ex
  let A : M → Matrix (Fin (P.rankAt x₀)) (Fin (P.rankAt x₀)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ P.bracket (f i) (f j) x
  have hA_cont : Continuous fun x ↦ (A x).det :=
    Continuous.matrix_det <| continuous_pi fun i ↦ continuous_pi fun j ↦
      (P.bracket (f i) (f j)).contMDiff.continuous
  have hAx₀_det : (A x₀).det ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsep := LinearMap.separatingLeft_iff_linear_nontrivial.mp <|
      (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (P.leafSymplecticFormAt x₀).isAlt.isRefl).mp (P.leafSymplecticFormAt x₀).nondegenerate
    have hu : (∑ j, w j • b j : P.isPoissonBracket.characteristicDist x₀) = 0 := by
      refine hsep _ (b.ext fun i ↦ ?_)
      rw [LinearMap.zero_apply,
        ← LinearMap.IsAlt.neg (P.leafSymplecticFormAt x₀).isAlt (b i) (∑ j, w j • b j)]
      have hsum : (P.leafSymplecticFormAt x₀).toBilinForm (b i) (∑ j, w j • b j) =
          (A x₀ *ᵥ w) i := by
        rw [map_sum]; simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbi : b i = ⟨P.bivector.sharp x₀ (mvfderiv I (f i) x₀),
            P.sharp_mem_characteristicDist x₀ _⟩ :=
          Subtype.ext <| (hf i).symm.trans (P.hamiltonianVectorField_apply (f i) x₀)
        have hbj : b j = ⟨P.bivector.sharp x₀ (mvfderiv I (f j) x₀),
            P.sharp_mem_characteristicDist x₀ _⟩ :=
          Subtype.ext <| (hf j).symm.trans (P.hamiltonianVectorField_apply (f j) x₀)
        rw [hbi, hbj, P.leafSymplecticFormAt_sharp, P.bracket_apply, mul_comm]
      rw [hsum, congrFun hw0 i, Pi.zero_apply, neg_zero]
    exact hw_ne (funext fun j ↦ (Fintype.linearIndependent_iff.mp b.linearIndependent) w hu j)
  refine ⟨f, {x | (A x).det ≠ 0}, hA_cont.isOpen_preimage {0}ᶜ isOpen_compl_singleton, hAx₀_det,
    fun _ hx ↦ hx, fun x hx ↦ Fintype.linearIndependent_iff.mpr fun w hw j₀ ↦ ?_⟩
  have hmul : (A x)ᵀ *ᵥ w = 0 := by
    ext j; have hj := congrArg (mvfderiv I (f j) x) hw
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hj
    simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_comm,
      Pi.zero_apply, P.hamiltonianVectorField_def,
      P.isPoissonBracket.mvfderiv_hamiltonianVectorField] using hj
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hmul) j₀

/-- **Rank lower semicontinuity**: for any point `x₀` of a Hausdorff finite-dimensional
boundaryless smooth Poisson manifold `P`, `P.rankAt x₀ ≤ P.rankAt x` holds on a neighborhood of
`x₀`. -/
theorem eventually_rankAt_le (P : PoissonManifold I M) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, P.rankAt x₀ ≤ P.rankAt x := by
  obtain ⟨f, U, hU_open, hx₀U, _, hindep⟩ := P.exists_local_hamiltonian_indep x₀
  filter_upwards [hU_open.mem_nhds hx₀U] with x hx
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hle : Submodule.span ℝ (Set.range fun i ↦ P.hamiltonianVectorField (f i) x) ≤
      P.isPoissonBracket.characteristicDist x := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    simp [P.hamiltonianVectorField_apply, P.sharp_mem_characteristicDist]
  exact (((finrank_span_eq_card (hindep x hx)).trans (Fintype.card_fin _)).symm.le.trans
    (Submodule.finrank_mono hle)).trans_eq (P.rankAt_def x).symm

/-- For every `r : ℕ`, the superlevel locus `{x : M | r ≤ P.rankAt x}` is open in `M`. -/
theorem isOpen_le_rankAt (P : PoissonManifold I M) (r : ℕ) :
    IsOpen {x : M | r ≤ P.rankAt x} :=
  isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦
    (P.eventually_rankAt_le x₀).mono fun _ hx ↦ le_trans hx₀ hx

/-- If `P` has constant rank `r` everywhere on `M`, then its characteristic distribution
`P.isPoissonBracket.characteristicDist` is a smooth (`C^∞`) rank-`r` subbundle distribution. -/
theorem isContMDiffDistribution_characteristicDist (P : PoissonManifold I M) {r : ℕ}
    (hr : ∀ x : M, P.rankAt x = r) :
    IsContMDiffDistribution I ∞ r P.isPoissonBracket.characteristicDist := by
  rw [isContMDiffDistribution_iff]; intro x₀
  obtain ⟨f, U, hU_open, hx₀U, _, hindep⟩ := P.exists_local_hamiltonian_indep x₀
  let idx : Fin r ≃ Fin (P.rankAt x₀) := finCongr (hr x₀).symm
  have hindep' : ∀ x ∈ U,
      LinearIndependent ℝ (fun i : Fin r ↦ P.hamiltonianVectorField (f (idx i)) x) :=
    fun x hx ↦ (hindep x hx).comp idx idx.injective
  refine ⟨U, hU_open, hx₀U, fun i y ↦ P.hamiltonianVectorField (f (idx i)) y,
    fun i ↦ (P.hamiltonianVectorField (f (idx i))).contMDiff.contMDiffOn,
    fun {x} hx ↦ hindep' x hx, fun {x} hx ↦ ?_⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hle : Submodule.span ℝ (Set.range fun i : Fin r ↦
      P.hamiltonianVectorField (f (idx i)) x) ≤ P.isPoissonBracket.characteristicDist x := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    simp [P.hamiltonianVectorField_apply, P.sharp_mem_characteristicDist]
  exact Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [finrank_span_eq_card (hindep' x hx), Fintype.card_fin, ← P.rankAt_def, hr x]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private theorem mdifferentiableAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : M → Matrix ι ι ℝ} {x₀ : M} (hB : ∀ i j, MDiffAt (fun x ↦ B x i j) x₀) :
    MDiffAt (fun x ↦ (B x).det) x₀ := by
  rw [show (fun x ↦ (B x).det) = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ k : ι, fun x ↦ B x (σ k) k from
    funext fun x ↦ by simp [Matrix.det_apply']]
  exact MDifferentiableAt.sum fun σ _ ↦
    (MDifferentiableAt.prod fun k _ ↦ hB (σ k) k).const_smul _

/-- If `P` has constant rank `r` everywhere on `M`, then its characteristic distribution is
involutive under the manifold Lie bracket of vector fields. -/
theorem isInvolutiveDistribution_characteristicDist (P : PoissonManifold I M) {r : ℕ}
    (hr : ∀ x : M, P.rankAt x = r) :
    IsInvolutiveDistribution I P.isPoissonBracket.characteristicDist := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [isInvolutiveDistribution_iff]; intro U hU V W hV hW hVD hWD x₀ hx₀U
  obtain ⟨f, U₀, hU₀_open, hx₀U₀, hdet, hindep⟩ := P.exists_local_hamiltonian_indep x₀
  let A : M → Matrix (Fin (P.rankAt x₀)) (Fin (P.rankAt x₀)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ P.bracket (f i) (f j) x
  let X : Fin (P.rankAt x₀) → Π x : M, TangentSpace I x :=
    fun i x ↦ P.hamiltonianVectorField (f i) x
  have hspan : ∀ x ∈ U₀, Submodule.span ℝ (Set.range (X · x)) =
      P.isPoissonBracket.characteristicDist x := fun x hx ↦ by
    have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    have hle : Submodule.span ℝ (Set.range (X · x)) ≤ P.isPoissonBracket.characteristicDist x := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      simp [X, P.hamiltonianVectorField_apply, P.sharp_mem_characteristicDist]
    exact Submodule.eq_of_le_of_finrank_eq hle <| by
      rw [finrank_span_eq_card (hindep x hx), Fintype.card_fin, ← P.rankAt_def, hr x, hr x₀]
  let coeff (Z : Π x : M, TangentSpace I x) (i : Fin (P.rankAt x₀)) (x : M) : ℝ :=
    ((A x).det)⁻¹ * ∑ j, ((A x)ᵀ).adjugate i j * mvfderiv I (f j) x (Z x)
  have hcoeff_mdiff : ∀ {Z : Π x : M, TangentSpace I x}, MDiffAt (T% Z) x₀ →
      ∀ i, MDiffAt (coeff Z i) x₀ := fun {Z} hZ i ↦ by
    have hdet_mdiff : MDiffAt (fun x ↦ (A x).det) x₀ :=
      mdifferentiableAt_matrix_det fun k l ↦
        (P.bracket (f k) (f l)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hadj_mdiff : ∀ j, MDiffAt (fun x ↦ ((A x)ᵀ).adjugate i j) x₀ := fun j ↦ by
      rw [show (fun x ↦ ((A x)ᵀ).adjugate i j) =
        fun x ↦ (((A x)ᵀ).updateRow j (Pi.single i 1)).det from
          funext fun x ↦ Matrix.adjugate_apply (A x)ᵀ i j]
      refine mdifferentiableAt_matrix_det fun k l ↦ ?_
      by_cases hkj : k = j
      · simp [hkj, mdifferentiableAt_const]
      · rw [show (fun x ↦ (((A x)ᵀ).updateRow j (Pi.single i 1)) k l) = P.bracket (f l) (f k)
            from funext fun x ↦ by dsimp only [A]; rw [Matrix.updateRow_ne hkj]; rfl]
        exact (P.bracket (f l) (f k)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    refine (hdet_mdiff.inv (hdet x₀ hx₀U₀)).mul ?_
    rw [show (fun x ↦ ∑ j, ((A x)ᵀ).adjugate i j * mvfderiv I (f j) x (Z x)) =
        ∑ j : Fin (P.rankAt x₀), (fun x ↦ ((A x)ᵀ).adjugate i j) *
          fun x ↦ mvfderiv I (f j) x (Z x) from
      funext fun x ↦ by simp only [Finset.sum_apply, Pi.mul_apply]]
    exact MDifferentiableAt.sum fun j _ ↦ (hadj_mdiff j).mul <|
      TauCeti.mdifferentiableAt_mvfderiv_apply (f j).contMDiff.contMDiffAt (by simp) hZ
  have hexp : ∀ {Z : Π x : M, TangentSpace I x},
      (∀ x ∈ U, Z x ∈ P.isPoissonBracket.characteristicDist x) →
      Z =ᶠ[𝓝 x₀] ∑ i, coeff Z i • X i := fun {Z} hZD ↦ by
    filter_upwards [(hU.inter hU₀_open).mem_nhds ⟨hx₀U, hx₀U₀⟩] with x ⟨hxU, hxU₀⟩
    obtain ⟨w, hw⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp
      (hspan x hxU₀ ▸ hZD x hxU)
    have hmul : (A x)ᵀ *ᵥ w = fun j ↦ mvfderiv I (f j) x (Z x) := by
      ext j; rw [← hw]
      simp only [map_sum, map_smul, smul_eq_mul, A, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, X]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [P.hamiltonianVectorField_def, P.isPoissonBracket.mvfderiv_hamiltonianVectorField,
          mul_comm]
    have hw_eq : ∀ i, coeff Z i x = w i := fun i ↦ by
      have hvec := congrArg (fun Mv ↦ ((A x).det)⁻¹ • (((A x)ᵀ).adjugate *ᵥ Mv)) hmul
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at hvec
      have hi := congrFun hvec.symm i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
      dsimp only [coeff]; rw [hi, inv_mul_cancel₀ (hdet x hxU₀), one_mul]
    change Z x = (∑ i, coeff Z i • X i) x
    rw [Finset.sum_apply, ← hw]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change w i • X i x = coeff Z i x • X i x; rw [hw_eq i]
  rw [(hexp hVD).mlieBracket_vectorField_eq (hexp hWD)]
  refine TauCeti.mlieBracket_sum_smul_mem
    (fun i _ ↦ (P.hamiltonianVectorField (f i)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (fun i _ ↦ by
      change P.hamiltonianVectorField (f i) x₀ ∈ _
      rw [P.hamiltonianVectorField_apply]; exact P.sharp_mem_characteristicDist x₀ _)
    (fun i _ j _ ↦ ?_)
    (fun i _ ↦ hcoeff_mdiff (hV.mdifferentiableAt (hU.mem_nhds hx₀U)) i)
    (fun j _ ↦ hcoeff_mdiff (hW.mdifferentiableAt (hU.mem_nhds hx₀U)) j)
  change mlieBracket I (P.hamiltonianVectorField (f i)) (P.hamiltonianVectorField (f j)) x₀ ∈ _
  rw [P.hamiltonianVectorField_def, P.isPoissonBracket.mlieBracket_hamiltonianVectorField,
    ← P.hamiltonianVectorField_def, P.hamiltonianVectorField_apply]
  exact P.sharp_mem_characteristicDist x₀ _

/-- **Regular Symplectic Foliation Chart Theorem**: if `P` has constant rank `r` everywhere on `M`,
then around every point `x₀ : M` there exist a `C^∞` chart `e ∈ IsManifold.maximalAtlas I ∞ M`
containing `x₀` and an `r`-dimensional subspace `W ≤ E` such that `I ∘ e` flattens the
characteristic distribution `D_π` onto `W` throughout `e.source`. -/
theorem exists_flatChart_characteristicDist (P : PoissonManifold I M) {r : ℕ}
    (hr : ∀ x : M, P.rankAt x = r) (x₀ : M) :
    ∃ (e : OpenPartialHomeomorph M H) (W : Submodule ℝ E),
      e ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) M ∧ x₀ ∈ e.source ∧ Module.finrank ℝ W = r ∧
      ∀ y ∈ e.source,
        (P.isPoissonBracket.characteristicDist y).map
          (mfderiv I 𝓘(ℝ, E) (I ∘ e) y).toLinearMap = W := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (P.isInvolutiveDistribution_characteristicDist hr).exists_flatChart
    (m := (⊤ : ℕ∞)) (n := ∞) (by simp) (by simp)
    (P.isContMDiffDistribution_characteristicDist hr) BoundarylessManifold.isInteriorPoint

end RankAndRegularFoliation

/-! #### Open Restriction, Diffeomorphism Transport, and Product Rank -/

section OpenAndTransport
variable {E H M EJ HJ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [FiniteDimensional ℝ EJ]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ EJ HJ}
  [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ EJ] [T2Space N] [BoundarylessManifold J N] in
private def diffeoToContMDiffMap (e : M ≃ₘ⟮I, J⟯ N) : C^∞⟮I, M; J, N⟯ := ⟨e, e.contMDiff⟩

/-- Pushforward of a `PoissonManifold I M` along a `C^∞` diffeomorphism `e : M ≃ₘ⟮I, J⟯ N`. -/
def transport (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N) : PoissonManifold J N :=
  let φ : C^∞⟮I, M; J, N⟯ := diffeoToContMDiffMap e
  let ψ : C^∞⟮J, N; I, M⟯ := diffeoToContMDiffMap e.symm
  let B : C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ :=
    { toFun f :=
        { toFun g := (P.bracket (f.comp φ) (g.comp φ)).comp ψ
          map_add' g₁ g₂ := by ext y; simp [ContMDiffMap.add_comp, map_add]
          map_smul' c g := by ext y; simp [ContMDiffMap.smul_comp, map_smul] }
      map_add' f₁ f₂ := LinearMap.ext fun g ↦ by ext y; simp [ContMDiffMap.add_comp, map_add]
      map_smul' c f := LinearMap.ext fun g ↦ by ext y; simp [ContMDiffMap.smul_comp, map_smul] }
  ofPoissonBracket (B := B) (by
    rw [LinearMap.isPoissonBracket_iff]
    have hcomp : ∀ h : C^∞⟮I, M; ℝ⟯, (h.comp ψ).comp φ = h := fun h ↦ by
      ext x; exact congrArg h (e.symm_apply_apply x)
    refine ⟨fun f ↦ by ext y; simp [B, P.isPoissonBracket.apply_self], fun f g h ↦ ?_,
      fun f g h ↦ ?_⟩
    · ext y
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hcomp, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.comp_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
      exact congrFun (congrArg DFunLike.coe
        (P.isPoissonBracket.jacobi (f.comp φ) (g.comp φ) (h.comp φ))) (ψ y)
    · ext y
      have hmul : (g * h).comp φ = g.comp φ * h.comp φ := by ext x; rfl
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hmul, P.isPoissonBracket.leibniz_right,
        ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
        ContMDiffMap.comp_apply, show φ (ψ y) = y from e.apply_symm_apply y])

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Pointwise bracket formula for `P.transport e`. -/
@[grind =] theorem bracket_transport_apply (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N)
    (f g : C^∞⟮J, N; ℝ⟯) (y : N) :
    (P.transport e).bracket f g y =
      P.bracket (f.comp ⟨e, e.contMDiff⟩) (g.comp ⟨e, e.contMDiff⟩) (e.symm y) := by
  dsimp only [transport]; rw [bracket_ofPoissonBracket]; rfl

/-- A `C^∞` diffeomorphism `e : M ≃ₘ⟮I, J⟯ N` defines a morphism of Poisson manifolds
`P.Hom (P.transport e)`. -/
def transportHom (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N) : P.Hom (P.transport e) where
  toContMDiffMap := diffeoToContMDiffMap e
  isPoissonSmoothMap := (LinearMap.isPoissonSmoothMap_iff _ _ _).mpr fun f g ↦ by
    ext x; change P.bracket (f.comp ⟨e, e.contMDiff⟩) (g.comp ⟨e, e.contMDiff⟩) x =
      (P.transport e).bracket f g (e x)
    rw [bracket_transport_apply, e.symm_apply_apply]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Pointwise evaluation of `P.transportHom e` agrees with `e`. -/
@[simp, grind =] theorem transportHom_apply (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N)
    (x : M) : P.transportHom e x = e x := by
  rw [← Hom.coe_toContMDiffMap]; rfl

/-- The inverse diffeomorphism `e.symm` defines the inverse Poisson morphism
`(P.transport e).Hom P`. -/
def transportSymmHom (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N) : (P.transport e).Hom P where
  toContMDiffMap := diffeoToContMDiffMap e.symm
  isPoissonSmoothMap := (LinearMap.isPoissonSmoothMap_iff _ _ _).mpr fun f g ↦ by
    ext y
    have hf : (f.comp (diffeoToContMDiffMap e.symm)).comp ⟨e, e.contMDiff⟩ = f := by
      ext x; exact congrArg f (e.symm_apply_apply x)
    have hg : (g.comp (diffeoToContMDiffMap e.symm)).comp ⟨e, e.contMDiff⟩ = g := by
      ext x; exact congrArg g (e.symm_apply_apply x)
    change (P.transport e).bracket (f.comp (diffeoToContMDiffMap e.symm))
      (g.comp (diffeoToContMDiffMap e.symm)) y = P.bracket f g (e.symm y)
    rw [bracket_transport_apply, hf, hg]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Pointwise evaluation of `P.transportSymmHom e` agrees with `e.symm`. -/
@[simp, grind =] theorem transportSymmHom_apply (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N)
    (y : N) : P.transportSymmHom e y = e.symm y := by
  rw [← Hom.coe_toContMDiffMap]; rfl

/-- Pointwise sharp operator formula for the diffeomorphism transport `P.transport e`. -/
@[simp, grind =] theorem transport_sharp_apply (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N)
    (y : N) (β : TangentSpace J y →L[ℝ] ℝ) :
    (P.transport e).bivector.sharp y β =
      mfderiv I J e (e.symm y)
        (P.bivector.sharp (e.symm y) (β.comp (mfderiv I J e (e.symm y)))) := by
  have : FiniteDimensional ℝ (TangentSpace I (e.symm y)) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace J y) := ‹FiniteDimensional ℝ EJ›
  have hsharp := (isPoissonSmoothMap_iff_sharp (P := P) (Q := P.transport e)
    (diffeoToContMDiffMap e)).mp (P.transportHom e).isPoissonSmoothMap (e.symm y)
  have h0 : (P.transport e).bivector.sharp (e (e.symm y)) β =
      mfderiv I J e (e.symm y)
        (P.bivector.sharp (e.symm y) (β.comp (mfderiv I J e (e.symm y)))) :=
    (hsharp β).symm
  have hsubst : ∀ z : N, z = y →
      (P.transport e).bivector.sharp y β = (P.transport e).bivector.sharp z β := by
    rintro z rfl; rfl
  exact (hsubst (e (e.symm y)) (e.apply_symm_apply y)).trans h0

/-- Pointwise bivector formula for the diffeomorphism transport `P.transport e`. -/
@[grind =] theorem transport_bivectorAt_apply (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N)
    (y : N) (α β : TangentSpace J y →L[ℝ] ℝ) :
    (P.transport e).bivector.bivectorAt y α β =
      P.bivector.bivectorAt (e.symm y)
        (α.comp (mfderiv I J e (e.symm y))) (β.comp (mfderiv I J e (e.symm y))) := by
  rw [SmoothBivector.bivectorAt_apply, SmoothBivector.bivectorAt_apply, transport_sharp_apply]
  rfl

private theorem rankAt_transport_le (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N) (x : M) :
    (P.transport e).rankAt (e x) ≤ P.rankAt x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace J (e x)) := ‹FiniteDimensional ℝ EJ›
  have hsharp := (isPoissonSmoothMap_iff_sharp (P := P) (Q := P.transport e)
    (diffeoToContMDiffMap e)).mp (P.transportHom e).isPoissonSmoothMap x
  have hle : (P.transport e).isPoissonBracket.characteristicDist (e x) ≤
      (P.isPoissonBracket.characteristicDist x).map (mfderiv I J e x).toLinearMap := by
    intro w hw; obtain ⟨β, rfl⟩ := (P.transport e).isPoissonBracket.mem_characteristicDist_iff.mp hw
    rw [(P.transport e).sharpAt_isPoissonBracket, Submodule.mem_map]
    exact ⟨P.bivector.sharp x (β.comp (mfderiv I J e x)), P.sharp_mem_characteristicDist x _,
      hsharp β⟩
  rw [rankAt_def, rankAt_def]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- Diffeomorphism transport preserves pointwise Poisson rank:
`(P.transport e).rankAt (e x) = P.rankAt x`. -/
@[simp, grind =] theorem rankAt_transport (P : PoissonManifold I M) (e : M ≃ₘ⟮I, J⟯ N) (x : M) :
    (P.transport e).rankAt (e x) = P.rankAt x := by
  refine le_antisymm (P.rankAt_transport_le e x) ?_
  have hsymm : (P.transport e).transport e.symm = P := by
    apply (poissonManifoldEquivBracket I M).injective; apply Subtype.ext
    rw [poissonManifoldEquivBracket_apply, poissonManifoldEquivBracket_apply]; ext f g z
    rw [bracket_transport_apply, bracket_transport_apply]
    have hf : (f.comp ⟨e.symm, e.symm.contMDiff⟩).comp ⟨e, e.contMDiff⟩ = f := by
      ext w; exact congrArg f (e.symm_apply_apply w)
    have hg : (g.comp ⟨e.symm, e.symm.contMDiff⟩).comp ⟨e, e.contMDiff⟩ = g := by
      ext w; exact congrArg g (e.symm_apply_apply w)
    rw [hf, hg]; exact congrArg (P.bracket f g) (e.symm_apply_apply z)
  have hle := (P.transport e).rankAt_transport_le e.symm (e x)
  rwa [hsymm, e.symm_apply_apply] at hle

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def subtypeValContMDiffMap (U : Opens M) : C^∞⟮I, U; I, M⟯ :=
  ⟨Subtype.val, contMDiff_subtype_val⟩

omit [BoundarylessManifold I M] in
private theorem exists_global_eq_eventually (U : Opens M) (f : C^∞⟮I, U; ℝ⟯) (x₀ : U) :
    ∃ F : C^∞⟮I, M; ℝ⟯, (F.comp (subtypeValContMDiffMap (I := I) U) : U → ℝ) =ᶠ[𝓝 x₀] f := by
  obtain ⟨F, hF⟩ := (f.contMDiffOn_extend U 0).exists_contMDiffMap_eventuallyEq
    (U.isOpen.mem_nhds x₀.2)
  exact ⟨F, ((continuous_subtype_val.tendsto x₀).eventually hF).mono fun z hz ↦
    hz.trans (Subtype.val_injective.extend_apply f 0 z)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def restrictBracketRaw (P : PoissonManifold I M) (U : Opens M)
    (f g : C^∞⟮I, U; ℝ⟯) (x : U) : ℝ :=
  mvfderiv I g x ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
    (P.bivector.sharp (x : M) ((mvfderiv I f x).comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem restrictBracketRaw_comp (P : PoissonManifold I M) (U : Opens M)
    (F G : C^∞⟮I, M; ℝ⟯) (x : U) :
    restrictBracketRaw P U (F.comp (subtypeValContMDiffMap (I := I) U))
      (G.comp (subtypeValContMDiffMap (I := I) U)) x =
      P.bracket F G (x : M) := by
  have hm : ∀ H' : C^∞⟮I, M; ℝ⟯, mvfderiv I (H'.comp (subtypeValContMDiffMap (I := I) U)) x =
      (mvfderiv I H' (x : M)).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap := fun H' ↦ by
    rw [show ⇑(H'.comp (subtypeValContMDiffMap (I := I) U)) = (H' : M → ℝ) ∘ Subtype.val from rfl,
      mvfderiv_comp x (H'.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val]
  dsimp only [restrictBracketRaw]; rw [hm F, hm G, P.bracket_apply]
  have hcomp : ((mvfderiv I F (x : M)).comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap).comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap =
      mvfderiv I F (x : M) := by
    ext w; exact congrArg (mvfderiv I F (x : M)) (ContinuousLinearEquiv.apply_symm_apply _ w)
  rw [hcomp]
  exact congrArg (mvfderiv I G (x : M)) (ContinuousLinearEquiv.apply_symm_apply _ _)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem restrictBracketRaw_eventuallyEq (P : PoissonManifold I M) (U : Opens M)
    {a₁ a₂ b₁ b₂ : C^∞⟮I, U; ℝ⟯} {x₀ : U}
    (ha : (a₁ : U → ℝ) =ᶠ[𝓝 x₀] a₂) (hb : (b₁ : U → ℝ) =ᶠ[𝓝 x₀] b₂) :
    restrictBracketRaw P U a₁ b₁ =ᶠ[𝓝 x₀] restrictBracketRaw P U a₂ b₂ := by
  obtain ⟨V, hV_mem, hVab⟩ := (ha.and hb).exists_mem
  obtain ⟨W, hWV, hW_open, hx₀W⟩ := mem_nhds_iff.mp hV_mem
  filter_upwards [hW_open.mem_nhds hx₀W] with y hy
  dsimp only [restrictBracketRaw]
  rw [Filter.EventuallyEq.mvfderiv_eq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hy) fun z hz ↦ (hVab z (hWV hz)).1),
      Filter.EventuallyEq.mvfderiv_eq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hy) fun z hz ↦ (hVab z (hWV hz)).2)]

/-- Restriction of a smooth Poisson manifold `P : PoissonManifold I M` to an open subset
`U : Opens M`. -/
def restrictOpens (P : PoissonManifold I M) (U : Opens M) : PoissonManifold I U :=
  let : BoundarylessManifold I U :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U)).boundarylessManifold
      (by simp)
  let B : C^∞⟮I, U; ℝ⟯ →ₗ[ℝ] C^∞⟮I, U; ℝ⟯ →ₗ[ℝ] C^∞⟮I, U; ℝ⟯ :=
    { toFun f :=
        { toFun g := ⟨restrictBracketRaw P U f g, fun x₀ ↦ by
            obtain ⟨F, hF⟩ := exists_global_eq_eventually (I := I) U f x₀
            obtain ⟨G, hG⟩ := exists_global_eq_eventually (I := I) U g x₀
            exact (((P.bracket F G).contMDiff.comp
              contMDiff_subtype_val).contMDiffAt).congr_of_eventuallyEq
              ((restrictBracketRaw_eventuallyEq P U hF.symm hG.symm).trans
                (Filter.Eventually.of_forall (restrictBracketRaw_comp P U F G)))⟩
          map_add' g₁ g₂ := by
            ext x; change restrictBracketRaw P U f (g₁ + g₂) x = _
            dsimp only [restrictBracketRaw]
            rw [ContMDiffMap.coe_add, mvfderiv_add (g₁.contMDiff.mdifferentiableAt (by simp))
              (g₂.contMDiff.mdifferentiableAt (by simp))]; rfl
          map_smul' c g := by
            ext x; change restrictBracketRaw P U f (c • g) x = _
            dsimp only [restrictBracketRaw]
            rw [show ⇑(c • g) = fun y ↦ c • g y from rfl,
              mvfderiv_const_smul (g.contMDiff.mdifferentiableAt (by simp)) c]
            simp only [RingHom.id_apply, smul_apply, smul_eq_mul]; rfl }
      map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
        ext x; change restrictBracketRaw P U (f₁ + f₂) g x =
          restrictBracketRaw P U f₁ g x + restrictBracketRaw P U f₂ g x
        dsimp only [restrictBracketRaw]
        rw [ContMDiffMap.coe_add, mvfderiv_add (f₁.contMDiff.mdifferentiableAt (by simp))
          (f₂.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.add_comp, map_add,
          map_add, map_add]
      map_smul' c f := LinearMap.ext fun g ↦ by
        ext x; change restrictBracketRaw P U (c • f) g x = c * restrictBracketRaw P U f g x
        dsimp only [restrictBracketRaw]
        rw [show ⇑(c • f) = fun y ↦ c • f y from rfl,
          mvfderiv_const_smul (f.contMDiff.mdifferentiableAt (by simp)) c,
          ContinuousLinearMap.smul_comp, map_smul, map_smul, map_smul, smul_eq_mul] }
  ofPoissonBracket (B := B) (by
    rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun f ↦ by
        ext x; change restrictBracketRaw P U f f x = 0
        have hself := P.bivector.apply_sharp_self (x : M) ((mvfderiv I f x).comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)
        simpa [restrictBracketRaw] using hself,
      fun f g h ↦ ?_, fun f g h ↦ ?_⟩
    · ext x₀
      obtain ⟨F, hF⟩ := exists_global_eq_eventually (I := I) U f x₀
      obtain ⟨G, hG⟩ := exists_global_eq_eventually (I := I) U g x₀
      obtain ⟨H', hH⟩ := exists_global_eq_eventually (I := I) U h x₀
      let ι : C^∞⟮I, U; I, M⟯ := subtypeValContMDiffMap (I := I) U
      have hterm : ∀ (a b c : C^∞⟮I, U; ℝ⟯) (A' B' C' : C^∞⟮I, M; ℝ⟯),
          (⇑(A'.comp ι) =ᶠ[𝓝 x₀] ⇑a) → (⇑(B'.comp ι) =ᶠ[𝓝 x₀] ⇑b) →
          (⇑(C'.comp ι) =ᶠ[𝓝 x₀] ⇑c) →
          restrictBracketRaw P U a (B b c) x₀ = P.bracket A' (P.bracket B' C') (x₀ : M) := by
        intro a b c A' B' C' hA hB' hC
        have hBC : (⇑((P.bracket B' C').comp ι) : U → ℝ) =ᶠ[𝓝 x₀] ⇑(B b c) :=
          ((restrictBracketRaw_eventuallyEq P U hB'.symm hC.symm).trans
            (Filter.Eventually.of_forall (restrictBracketRaw_comp P U B' C'))).symm
        have h_all := (restrictBracketRaw_eventuallyEq P U hA.symm hBC.symm).trans
          (Filter.Eventually.of_forall (restrictBracketRaw_comp P U A' (P.bracket B' C')))
        exact h_all.self_of_nhds
      have h1 := hterm f g h F G H' hF hG hH
      have h2 := hterm g h f G H' F hG hH hF
      have h3 := hterm h f g H' F G hH hF hG
      change restrictBracketRaw P U f (B g h) x₀ + restrictBracketRaw P U g (B h f) x₀ +
        restrictBracketRaw P U h (B f g) x₀ = 0
      rw [h1, h2, h3]
      exact congrFun (congrArg DFunLike.coe (P.isPoissonBracket.jacobi F G H')) (x₀ : M)
    · ext x
      change restrictBracketRaw P U f (g * h) x =
        restrictBracketRaw P U f g x * h x + g x * restrictBracketRaw P U f h x
      dsimp only [restrictBracketRaw]
      rw [ContMDiffMap.coe_mul, mvfderiv_mul (g.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring)

/-- Explicit pointwise bracket formula for `P.restrictOpens U`. -/
@[grind =] theorem bracket_restrictOpens_apply (P : PoissonManifold I M) (U : Opens M)
    (f g : C^∞⟮I, U; ℝ⟯) (x : U) :
    (P.restrictOpens U).bracket f g x =
      mvfderiv I g x ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (P.bivector.sharp (x : M) ((mvfderiv I f x).comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap))) := by
  dsimp only [restrictOpens]; rw [bracket_ofPoissonBracket]; rfl

/-- Explicit formula for `(P.restrictOpens U).bivector.sharp x`. -/
@[simp, grind =] theorem restrictOpens_sharp_apply (P : PoissonManifold I M) (U : Opens M)
    (x : U) (α : TangentSpace I x →L[ℝ] ℝ) :
    (P.restrictOpens U).bivector.sharp x α =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (P.bivector.sharp (x : M) (α.comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)) := by
  have : BoundarylessManifold I U :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U)).boundarylessManifold
      (by simp)
  obtain ⟨f, -, hf⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  rw [← hf, ← (P.restrictOpens U).sharpAt_isPoissonBracket,
    (P.restrictOpens U).isPoissonBracket.sharpAt_mvfderiv]
  apply tangentToPointDerivation_injective x; ext (g : C^∞⟮I, U; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    (P.restrictOpens U).isPoissonBracket.mvfderiv_hamiltonianVectorField,
    bracket_restrictOpens_apply]

/-- Pointwise bivector formula for the open restriction `P.restrictOpens U`. -/
@[grind =] theorem restrictOpens_bivectorAt_apply (P : PoissonManifold I M) (U : Opens M)
    (x : U) (α β : TangentSpace I x →L[ℝ] ℝ) :
    (P.restrictOpens U).bivector.bivectorAt x α β =
      P.bivector.bivectorAt (x : M)
        (α.comp (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)
        (β.comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap) := by
  rw [SmoothBivector.bivectorAt_apply, SmoothBivector.bivectorAt_apply, restrictOpens_sharp_apply]
  rfl

/-- The open inclusion `Subtype.val : U → M` is a smooth morphism of Poisson manifolds
`(P.restrictOpens U).Hom P`. -/
def subtypeValHom (P : PoissonManifold I M) (U : Opens M) : (P.restrictOpens U).Hom P where
  toContMDiffMap := subtypeValContMDiffMap (I := I) U
  isPoissonSmoothMap := (isPoissonSmoothMap_iff_sharp (φ := subtypeValContMDiffMap (I := I) U)).mpr
    fun x α ↦ by
      change mfderiv I I (Subtype.val : U → M) x ((P.restrictOpens U).bivector.sharp x
        (α.comp (mfderiv I I (Subtype.val : U → M) x))) = P.bivector.sharp (x : M) α
      rw [TauCeti.Manifold.mfderiv_subtype_val, restrictOpens_sharp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      congr 1; ext w
      exact congrArg α (ContinuousLinearEquiv.apply_symm_apply _ w)

/-- Pointwise evaluation of `P.subtypeValHom U` is `Subtype.val`. -/
@[simp, grind =] theorem subtypeValHom_apply (P : PoissonManifold I M) (U : Opens M) (x : U) :
    P.subtypeValHom U x = (x : M) := by
  rw [← Hom.coe_toContMDiffMap]; rfl

/-- Restricting `P` to an open subset `U` preserves pointwise rank:
`(P.restrictOpens U).rankAt x = P.rankAt (x : M)`. -/
@[simp, grind =] theorem rankAt_restrictOpens (P : PoissonManifold I M) (U : Opens M) (x : U) :
    (P.restrictOpens U).rankAt x = P.rankAt (x : M) := by
  have : BoundarylessManifold I U :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U)).boundarylessManifold
      (by simp)
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I (x : M)) := ‹FiniteDimensional ℝ E›
  let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
  have hmap : ((P.restrictOpens U).isPoissonBracket.characteristicDist x).map e.toLinearMap =
      P.isPoissonBracket.characteristicDist (x : M) := by
    ext w; rw [Submodule.mem_map]; refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨α, rfl⟩ := (P.restrictOpens U).isPoissonBracket.mem_characteristicDist_iff.mp hv
      rw [(P.restrictOpens U).sharpAt_isPoissonBracket, restrictOpens_sharp_apply]
      change e (e.symm _) ∈ _; rw [ContinuousLinearEquiv.apply_symm_apply]
      exact P.sharp_mem_characteristicDist (x : M) _
    · obtain ⟨β, rfl⟩ := P.isPoissonBracket.mem_characteristicDist_iff.mp hw
      rw [P.sharpAt_isPoissonBracket]
      refine ⟨(P.restrictOpens U).bivector.sharp x (β.comp e.toContinuousLinearMap),
        (P.restrictOpens U).sharp_mem_characteristicDist x _, ?_⟩
      rw [restrictOpens_sharp_apply]
      change e (e.symm _) = _; rw [ContinuousLinearEquiv.apply_symm_apply]
      congr 1; ext z; exact congrArg β (e.apply_symm_apply z)
  rw [rankAt_def, rankAt_def, ← hmap]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

/-- Product Poisson rank is additive: `(P.prod Q).rankAt p = P.rankAt p.1 + Q.rankAt p.2`. -/
@[simp, grind =] theorem rankAt_prod (P : PoissonManifold I M) (Q : PoissonManifold J N)
    (p : M × N) : (P.prod Q).rankAt p = P.rankAt p.1 + Q.rankAt p.2 := by
  have : FiniteDimensional ℝ (TangentSpace I p.1) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace J p.2) := ‹FiniteDimensional ℝ EJ›
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  have hmap : ((P.prod Q).isPoissonBracket.characteristicDist p).map e.toLinearMap =
      (P.isPoissonBracket.characteristicDist p.1).prod
        (Q.isPoissonBracket.characteristicDist p.2) := by
    ext ⟨v₁, v₂⟩; rw [Submodule.mem_map, Submodule.mem_prod]; refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, hv_eq⟩; rw [← hv_eq]
      obtain ⟨α, rfl⟩ := (P.prod Q).isPoissonBracket.mem_characteristicDist_iff.mp hv
      rw [(P.prod Q).sharpAt_isPoissonBracket, prod_bivector, SmoothBivector.prod_sharp_apply]
      change (e (e.symm _)).1 ∈ _ ∧ (e (e.symm _)).2 ∈ _
      rw [e.apply_symm_apply]
      exact ⟨P.sharp_mem_characteristicDist p.1 _, Q.sharp_mem_characteristicDist p.2 _⟩
    · rintro ⟨hv₁, hv₂⟩
      obtain ⟨α₁, hα₁⟩ := P.isPoissonBracket.mem_characteristicDist_iff.mp hv₁
      obtain ⟨α₂, hα₂⟩ := Q.isPoissonBracket.mem_characteristicDist_iff.mp hv₂
      let α : TangentSpace (I.prod J) p →L[ℝ] ℝ :=
        (α₁.comp (ContinuousLinearMap.fst ℝ _ _)).comp e.toContinuousLinearMap +
          (α₂.comp (ContinuousLinearMap.snd ℝ _ _)).comp e.toContinuousLinearMap
      refine ⟨(P.prod Q).bivector.sharp p α, (P.prod Q).sharp_mem_characteristicDist p α, ?_⟩
      rw [prod_bivector, SmoothBivector.prod_sharp_apply]
      have h1 : α.comp ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm
          |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) = α₁ := by
        ext u
        change α₁ (e (e.symm (u, 0))).1 + α₂ (e (e.symm (u, 0))).2 = α₁ u
        rw [e.apply_symm_apply]; simp
      have h2 : α.comp ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm
          |>.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) = α₂ := by
        ext u
        change α₁ (e (e.symm (0, u))).1 + α₂ (e (e.symm (0, u))).2 = α₂ u
        rw [e.apply_symm_apply]; simp
      rw [h1, h2, ← P.sharpAt_isPoissonBracket, ← Q.sharpAt_isPoissonBracket, hα₁, hα₂]
      change e (e.symm (v₁, v₂)) = (v₁, v₂)
      exact e.apply_symm_apply (v₁, v₂)
  rw [rankAt_def, rankAt_def, rankAt_def,
    ← ((Submodule.prodEquiv (P.isPoissonBracket.characteristicDist p.1)
      (Q.isPoissonBracket.characteristicDist p.2)).finrank_eq.trans
      (Module.finrank_prod (R := ℝ))),
    ← hmap]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

end OpenAndTransport

/-! #### Immersed Symplectic Leaves -/

section SymplecticLeaves
variable {E H M EJ HJ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [FiniteDimensional ℝ EJ]
  [TopologicalSpace HJ]

/-- Predicate expressing that `(N, σ, ι)` is an immersed symplectic leaf of
`P : PoissonManifold I M`: `N` is connected (and nonempty), `σ` is a symplectic two-form on `N`,
`ι : N → M` is a smooth immersion whose tangent image at each `y : N` equals the characteristic
subspace `D_π(ι y)`, and `σ` pulls back the leafwise symplectic form
`P.leafSymplecticFormAt (ι y)` fiberwise. -/
structure IsSymplecticLeaf (P : PoissonManifold I M) (J : ModelWithCorners ℝ EJ HJ)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N]
    (σ : SmoothTwoForm J N) (ι : N → M) : Prop where
  /-- Connectedness (including nonemptiness) of the leaf carrier `N`. -/
  isConnected_univ : IsConnected (Set.univ : Set N)
  /-- Symplecticity of the two-form `σ` on `N`. -/
  isSymplectic : σ.IsSymplectic
  /-- Smooth immersion property of `ι : N → M`. -/
  isImmersion : Manifold.IsImmersion J I ∞ ι
  /-- Tangent range equality `dι_y(T_y N) = D_π(ι y)` at every `y : N`. -/
  range_mfderiv : ∀ y : N,
    LinearMap.range (mfderiv J I ι y).toLinearMap = P.isPoissonBracket.characteristicDist (ι y)
  /-- Fiberwise compatibility between `σ` and `P.leafSymplecticFormAt`. -/
  eval₂_eq : ∀ (y : N) (u v : TangentSpace J y),
    SmoothBundleForm.eval₂ σ y u v =
      (P.leafSymplecticFormAt (ι y)).toBilinForm
        ⟨mfderiv J I ι y u, range_mfderiv y ▸ LinearMap.mem_range_self _ u⟩
        ⟨mfderiv J I ι y v, range_mfderiv y ▸ LinearMap.mem_range_self _ v⟩

/-- Bundled immersed symplectic leaf of `P : PoissonManifold I M` modeled on `J`. -/
structure SymplecticLeaf (P : PoissonManifold I M) (J : ModelWithCorners ℝ EJ HJ) where
  /-- Underlying manifold carrier of the symplectic leaf. -/
  Carrier : Type*
  /-- Topology on `Carrier`. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- Charted structure on `Carrier`. -/
  [chartedSpace : ChartedSpace HJ Carrier]
  /-- Smooth manifold structure on `Carrier`. -/
  [isManifold : IsManifold J ∞ Carrier]
  /-- Hausdorffness of `Carrier`. -/
  [t2Space : T2Space Carrier]
  /-- Boundarylessness of `Carrier`. -/
  [boundaryless : BoundarylessManifold J Carrier]
  /-- Leaf symplectic two-form on `Carrier`. -/
  form : SmoothTwoForm J Carrier
  /-- Immersed inclusion map into `M`. -/
  map : Carrier → M
  /-- Proof that `(Carrier, form, map)` satisfies `P.IsSymplecticLeaf J`. -/
  isSymplecticLeaf : P.IsSymplecticLeaf J form map

attribute [instance] SymplecticLeaf.topologicalSpace SymplecticLeaf.chartedSpace
  SymplecticLeaf.isManifold SymplecticLeaf.t2Space SymplecticLeaf.boundaryless

section LeafProperties
variable {J : ModelWithCorners ℝ EJ HJ} {N : Type*} [TopologicalSpace N] [ChartedSpace HJ N]
  [IsManifold J ∞ N] {P : PoissonManifold I M} {σ : SmoothTwoForm J N} {ι : N → M}

omit [FiniteDimensional ℝ EJ] in
/-- Every symplectic leaf is an integral manifold (`TauCeti.IsIntegralManifold`) of the
characteristic distribution `P.isPoissonBracket.characteristicDist`. -/
theorem IsSymplecticLeaf.isIntegralManifold (h : P.IsSymplecticLeaf J σ ι) :
    TauCeti.IsIntegralManifold J ∞ P.isPoissonBracket.characteristicDist ι :=
  TauCeti.isIntegralManifold_iff.mpr ⟨nonempty_iff_univ_nonempty.mpr h.isConnected_univ.nonempty,
    h.isImmersion, h.range_mfderiv⟩

omit [FiniteDimensional ℝ EJ] in
/-- At every point `ι y` along a symplectic leaf modeled on `EJ`, the ambient Poisson rank equals
`Module.finrank ℝ EJ`. -/
theorem IsSymplecticLeaf.rankAt_eq (h : P.IsSymplecticLeaf J σ ι) (y : N) :
    P.rankAt (ι y) = Module.finrank ℝ EJ :=
  (h.isIntegralManifold.finrank_model_eq (by simp) y (P.rankAt_def (ι y)).symm).symm

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private theorem hamiltonianVectorField_ofSymplectic_apply [T2Space N] [BoundarylessManifold J N]
    (hσ : σ.IsSymplectic) (f : C^∞⟮J, N; ℝ⟯) (y : N) :
    (ofSymplectic σ hσ).hamiltonianVectorField f y = -σ.hamiltonianVectorField f y := by
  have heq := congrArg (fun R : PoissonManifold J N ↦ R.hamiltonianVectorField f y)
    (ofSymplectic_def σ hσ)
  rw [hamiltonianVectorField_ofPoissonBracket] at heq
  exact heq.trans (SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket
    σ hσ.isClosed hσ.isNondegenerate f y)

/-- Equivalence characterizing `IsSymplecticLeaf` among connected symplectic integral manifolds of
`D_π`: fiberwise agreement with `leafSymplecticFormAt` holds if and only if `ι` is a smooth
Poisson morphism `(ofSymplectic σ hσ).Hom P`. -/
theorem isSymplecticLeaf_iff_isPoissonSmoothMap [T2Space N] [BoundarylessManifold J N]
    (hconn : IsConnected (Set.univ : Set N)) (hσ : σ.IsSymplectic)
    (himm : Manifold.IsImmersion J I ∞ ι)
    (hrange : ∀ y : N,
      LinearMap.range (mfderiv J I ι y).toLinearMap = P.isPoissonBracket.characteristicDist (ι y)) :
    P.IsSymplecticLeaf J σ ι ↔
      LinearMap.IsPoissonSmoothMap P.bracket (ofSymplectic σ hσ).bracket
        (⟨ι, himm.contMDiff⟩ : C^∞⟮J, N; I, M⟯) := by
  let Q := ofSymplectic σ hσ
  let ιMap : C^∞⟮J, N; I, M⟯ := ⟨ι, himm.contMDiff⟩
  have hinj : ∀ y : N, Function.Injective (mfderiv J I ι y) := fun y ↦
    himm.mfderiv_injective (by simp) y
  change P.IsSymplecticLeaf J σ ι ↔ LinearMap.IsPoissonSmoothMap P.bracket Q.bracket ιMap
  rw [isPoissonSmoothMap_iff_hamiltonianVectorField (φ := ιMap)]
  refine ⟨fun hleaf f y ↦ ?_, fun hpoiss ↦ ⟨hconn, hσ, himm, hrange, fun y u v ↦ ?_⟩⟩
  · have hXf_mem : P.hamiltonianVectorField f (ι y) ∈
        LinearMap.range (mfderiv J I ι y).toLinearMap := by
      rw [hrange y, P.hamiltonianVectorField_apply]; exact P.sharp_mem_characteristicDist (ι y) _
    obtain ⟨u, hu⟩ := hXf_mem
    suffices hQ : Q.hamiltonianVectorField (f.comp ιMap) y = u by rw [hQ]; exact hu
    apply sub_eq_zero.mp; apply (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp
      hσ.isNondegenerate) y; intro w
    obtain ⟨g, hg⟩ := P.isPoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField.mp
      (hrange y ▸ LinearMap.mem_range_self _ w)
    have hσ_Q : SmoothBundleForm.eval₂ σ y (Q.hamiltonianVectorField (f.comp ιMap) y) w =
        -mvfderiv J (f.comp ιMap) y w := by
      rw [show Q = ofSymplectic σ hσ from rfl,
        hamiltonianVectorField_ofSymplectic_apply hσ (f.comp ιMap) y,
        SmoothBundleForm.eval₂_neg_left,
        SmoothTwoForm.isHamiltonianVectorField_iff.mp
          (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (f.comp ιMap)) y w]
    have hσ_u : SmoothBundleForm.eval₂ σ y u w = -mvfderiv J (f.comp ιMap) y w := by
      rw [hleaf.eval₂_eq y u w]
      have hwg : P.bivector.sharp (ι y) (mvfderiv I g (ι y)) = mfderiv J I ι y w :=
        (P.hamiltonianVectorField_apply g (ι y)).symm.trans (P.hamiltonianVectorField_def ▸ hg)
      have hu' : (⟨mfderiv J I ι y u, hrange y ▸ LinearMap.mem_range_self _ u⟩ :
          P.isPoissonBracket.characteristicDist (ι y)) =
          ⟨P.bivector.sharp (ι y) (mvfderiv I f (ι y)), P.sharp_mem_characteristicDist _ _⟩ :=
        Subtype.ext <| hu.trans (P.hamiltonianVectorField_apply f (ι y))
      have hw' : (⟨mfderiv J I ι y w, hrange y ▸ LinearMap.mem_range_self _ w⟩ :
          P.isPoissonBracket.characteristicDist (ι y)) =
          ⟨P.bivector.sharp (ι y) (mvfderiv I g (ι y)), P.sharp_mem_characteristicDist _ _⟩ :=
        Subtype.ext hwg.symm
      rw [hu', hw', P.leafSymplecticFormAt_sharp, P.bivector.sharp_skew, hwg]
      exact congrArg Neg.neg <| (congrFun (congrArg DFunLike.coe <| mvfderiv_comp y
        (f.contMDiff.mdifferentiableAt (by simp))
        (himm.contMDiff.mdifferentiableAt (by simp))) w).symm
    rw [sub_eq_add_neg, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_neg_left,
      hσ_Q, hσ_u, add_neg_cancel]
  · obtain ⟨f, hf⟩ :=
      P.isPoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField.mp
        (hrange y ▸ LinearMap.mem_range_self _ u)
    obtain ⟨g, hg⟩ :=
      P.isPoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField.mp
        (hrange y ▸ LinearMap.mem_range_self _ v)
    have hfu : mfderiv J I ι y u = P.hamiltonianVectorField f (ι y) := by
      rw [P.hamiltonianVectorField_def]; exact hf.symm
    have hgv : mfderiv J I ι y v = P.isPoissonBracket.hamiltonianVectorField g (ι y) := hg.symm
    have hσ_lhs : SmoothBundleForm.eval₂ σ y u v = P.bracket f g (ι y) := by
      rw [hinj y <| hfu.trans (hpoiss f y).symm, show Q = ofSymplectic σ hσ from rfl,
        hamiltonianVectorField_ofSymplectic_apply hσ (f.comp ιMap) y,
        SmoothBundleForm.eval₂_neg_left,
        SmoothTwoForm.isHamiltonianVectorField_iff.mp
          (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (f.comp ιMap)) y v,
        show ⇑(f.comp ιMap) = (f : M → ℝ) ∘ ι from rfl,
        congrFun (congrArg DFunLike.coe <| mvfderiv_comp y
          (f.contMDiff.mdifferentiableAt (by simp))
          (himm.contMDiff.mdifferentiableAt (by simp))) v,
        ContinuousLinearMap.comp_apply,
        hgv, P.isPoissonBracket.mvfderiv_hamiltonianVectorField, P.isPoissonBracket.skew g f,
        ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
    have hu' : (⟨mfderiv J I ι y u, hrange y ▸ LinearMap.mem_range_self _ u⟩ :
        P.isPoissonBracket.characteristicDist (ι y)) =
        ⟨P.bivector.sharp (ι y) (mvfderiv I f (ι y)), P.sharp_mem_characteristicDist _ _⟩ :=
      Subtype.ext <| hfu.trans (P.hamiltonianVectorField_apply f (ι y))
    have hv' : (⟨mfderiv J I ι y v, hrange y ▸ LinearMap.mem_range_self _ v⟩ :
        P.isPoissonBracket.characteristicDist (ι y)) =
        ⟨P.bivector.sharp (ι y) (mvfderiv I g (ι y)), P.sharp_mem_characteristicDist _ _⟩ :=
      Subtype.ext <| hgv.trans
        (by rw [← P.hamiltonianVectorField_def, P.hamiltonianVectorField_apply])
    rw [hu', hv', P.leafSymplecticFormAt_sharp, ← P.bracket_apply, hσ_lhs]

/-- Every immersed symplectic leaf `(N, σ, ι)` induces a canonical smooth Poisson morphism
`(ofSymplectic σ h.isSymplectic).Hom P`. -/
def IsSymplecticLeaf.toPoissonHom [T2Space N] [BoundarylessManifold J N]
    (h : P.IsSymplecticLeaf J σ ι) : (ofSymplectic σ h.isSymplectic).Hom P where
  toContMDiffMap := ⟨ι, h.isImmersion.contMDiff⟩
  isPoissonSmoothMap :=
    (isSymplecticLeaf_iff_isPoissonSmoothMap h.isConnected_univ h.isSymplectic h.isImmersion
      h.range_mfderiv).mp h

/-- Pointwise evaluation of `h.toPoissonHom` is `ι`. -/
@[simp, grind =] theorem IsSymplecticLeaf.toPoissonHom_apply [T2Space N] [BoundarylessManifold J N]
    (h : P.IsSymplecticLeaf J σ ι) (y : N) : h.toPoissonHom y = ι y := by
  rw [← Hom.coe_toContMDiffMap]; rfl

/-- Canonical smooth Poisson morphism `(ofSymplectic L.form L.isSymplecticLeaf.isSymplectic).Hom P`
associated to a bundled `SymplecticLeaf`. -/
def SymplecticLeaf.toPoissonHom (L : P.SymplecticLeaf J) :
    (ofSymplectic L.form L.isSymplecticLeaf.isSymplectic).Hom P :=
  L.isSymplecticLeaf.toPoissonHom

/-- Pointwise evaluation of `L.toPoissonHom` is `L.map`. -/
@[simp, grind =] theorem SymplecticLeaf.toPoissonHom_apply (L : P.SymplecticLeaf J)
    (y : L.Carrier) : L.toPoissonHom y = L.map y :=
  L.isSymplecticLeaf.toPoissonHom_apply y

omit [FiniteDimensional ℝ EJ] in
/-- At every point along a bundled `SymplecticLeaf`, the ambient Poisson rank equals the dimension
of the leaf model space `EJ`. -/
theorem SymplecticLeaf.rankAt_eq (L : P.SymplecticLeaf J) (y : L.Carrier) :
    P.rankAt (L.map y) = Module.finrank ℝ EJ :=
  L.isSymplecticLeaf.rankAt_eq y

/-- On any connected symplectic manifold `(M, σ)`, the identity map is a full-dimensional
symplectic leaf of `PoissonManifold.ofSymplectic σ hσ`. -/
theorem isSymplecticLeaf_id_ofSymplectic [ConnectedSpace M] (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) : (ofSymplectic σ hσ).IsSymplecticLeaf I σ id := by
  have hrange : ∀ y : M, LinearMap.range (mfderiv I I (@id M) y).toLinearMap =
      (ofSymplectic σ hσ).isPoissonBracket.characteristicDist y := fun y ↦ by
    rw [mfderiv_id, characteristicDist_ofSymplectic]; exact LinearMap.range_id
  exact (isSymplecticLeaf_iff_isPoissonSmoothMap isConnected_univ hσ Manifold.IsImmersion.id
    hrange).mpr (LinearMap.isPoissonSmoothMap_id _)

end LeafProperties

end SymplecticLeaves

end PoissonManifold

/-! #### Concrete Symplectic Leaf Witnesses on `ℝ²` (Darboux) and `𝔰𝔬(3)*` (`0` and `S²`) -/

section ConcreteLeaves

private theorem mvfderiv_eq_sum_smoothCoord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (h : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (x : V) :
    mvfderiv 𝓘(ℝ, V) h x =
      ∑ i : ι, (fderiv ℝ h x (b i)) • mvfderiv 𝓘(ℝ, V) (b.smoothCoord i) x := by
  ext v; simp only [mvfderiv_eq_fderiv, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  let u : V := NormedSpace.fromTangentSpace x v
  calc fderiv ℝ h x u = fderiv ℝ h x (∑ i : ι, b.repr u i • b i) :=
        congrArg (fderiv ℝ h x) (b.sum_repr u).symm
    _ = ∑ i : ι, fderiv ℝ h x (b i) * b.repr u i := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    _ = ∑ i : ι, fderiv ℝ h x (b i) * fderiv ℝ (b.smoothCoord i) x u :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hl : (b.smoothCoord i : V → ℝ) = ((LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).comp
              b.equivFun.toLinearMap).toContinuousLinearMap := by
            ext y; exact b.smoothCoord_apply i y
          rw [hl, ContinuousLinearMap.fderiv]; rfl

private theorem poissonManifold_ext_of_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ V)
    {P₁ P₂ : PoissonManifold 𝓘(ℝ, V) V}
    (hcoord : ∀ i j : ι, P₁.bracket (b.smoothCoord i) (b.smoothCoord j) =
      P₂.bracket (b.smoothCoord i) (b.smoothCoord j)) : P₁ = P₂ := by
  cases nonempty_fintype ι
  apply (poissonManifoldEquivBracket 𝓘(ℝ, V) V).injective; apply Subtype.ext
  rw [poissonManifoldEquivBracket_apply, poissonManifoldEquivBracket_apply]; ext f g x
  rw [P₁.bracket_apply, P₂.bracket_apply, mvfderiv_eq_sum_smoothCoord b f x,
    mvfderiv_eq_sum_smoothCoord b g x]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [← P₁.bracket_apply, ← P₂.bracket_apply, hcoord j i]

private def darbouxPlaneBilin : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℝ (Fin 2) ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Standard constant symplectic two-form `dq ∧ dp` on `EuclideanSpace ℝ (Fin 2)`. -/
def darbouxPlaneSymplecticForm :
    SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  (SymplecticForm.mk darbouxPlaneBilin (fun u ↦ by dsimp [darbouxPlaneBilin]; ring) (by
    have hAlt : darbouxPlaneBilin.IsAlt := fun u ↦ by dsimp [darbouxPlaneBilin]; ring
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr <|
      LinearMap.separatingLeft_iff_linear_nontrivial.mpr fun u hu ↦ ?_
    ext i; fin_cases i
    · simpa [darbouxPlaneBilin] using DFunLike.congr_fun hu !₂[0, 1]
    · simpa [darbouxPlaneBilin] using DFunLike.congr_fun hu !₂[1, 0])).constSmooth

/-- Pointwise two-form evaluation of `darbouxPlaneSymplecticForm`. -/
@[grind =] theorem darbouxPlaneSymplecticForm_eval₂ (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    SmoothBundleForm.eval₂ darbouxPlaneSymplecticForm x v w =
      NormedSpace.fromTangentSpace x v 0 * NormedSpace.fromTangentSpace x w 1 -
        NormedSpace.fromTangentSpace x v 1 * NormedSpace.fromTangentSpace x w 0 := by
  rw [darbouxPlaneSymplecticForm, SymplecticForm.fromTangentSpace_constSmooth_apply]
  rfl

/-- `darbouxPlaneSymplecticForm` is symplectic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymplectic_darbouxPlaneSymplecticForm : darbouxPlaneSymplecticForm.IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

/-- Full-dimensional symplectic leaf of `darbouxPoissonManifold` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def darbouxSymplecticLeaf :
    darbouxPoissonManifold.SymplecticLeaf 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) where
  Carrier := EuclideanSpace ℝ (Fin 2)
  form := darbouxPlaneSymplecticForm
  map := id
  isSymplecticLeaf := by
    have heq : PoissonManifold.ofSymplectic darbouxPlaneSymplecticForm
        isSymplectic_darbouxPlaneSymplecticForm = darbouxPoissonManifold := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      apply poissonManifold_ext_of_basis b; intro i j; ext x
      rw [PoissonManifold.bracket_ofSymplectic, bracket_darbouxPoissonManifold,
        SmoothTwoForm.symplecticPoissonBracket_apply, EuclideanSpace.darbouxPoissonBracket_apply]
      have hdf : ∀ (k : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
          fderiv ℝ (b.smoothCoord k : EuclideanSpace ℝ (Fin 2) → ℝ) y =
            EuclideanSpace.proj k := fun k y ↦ by
        rw [show (b.smoothCoord k : EuclideanSpace ℝ (Fin 2) → ℝ) = EuclideanSpace.proj k from
          funext fun z ↦ by simp [b, Module.Basis.smoothCoord_apply], ContinuousLinearMap.fderiv]
      have hX : ∀ (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2))
          (hv : ∀ y w, darbouxPlaneBilin v w = w k),
          darbouxPlaneSymplecticForm.hamiltonianVectorField (b.smoothCoord k) =
            fun y ↦ (NormedSpace.fromTangentSpace y).symm v := fun k v hv ↦ by
        symm; apply isSymplectic_darbouxPlaneSymplecticForm.isNondegenerate
          |>.isHamiltonianVectorField_iff_eq.mp
        rw [SmoothTwoForm.isHamiltonianVectorField_iff]; intro y w
        rw [darbouxPlaneSymplecticForm, SymplecticForm.fromTangentSpace_constSmooth_apply,
          ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv, hdf k y]
        exact hv (NormedSpace.fromTangentSpace y w) (NormedSpace.fromTangentSpace y w)
      have hX0 := hX 0 !₂[0, -1] fun _ w ↦ by dsimp [darbouxPlaneBilin]; simp
      have hX1 := hX 1 !₂[1, 0] fun _ w ↦ by dsimp [darbouxPlaneBilin]; simp
      fin_cases i <;> fin_cases j
      · simp [SmoothTwoForm.poissonBracket_self, hdf 0 x]
      · simp only [Fin.zero_eta, Fin.mk_one]
        rw [isSymplectic_darbouxPlaneSymplecticForm.isNondegenerate.poissonBracket_eq_neg_mvfderiv,
          hX0, mvfderiv_eq_fderiv, hdf 1 x, hdf 0 x]; simp [ContinuousLinearEquiv.apply_symm_apply]
      · simp only [Fin.zero_eta, Fin.mk_one]
        rw [isSymplectic_darbouxPlaneSymplecticForm.isNondegenerate.poissonBracket_eq_neg_mvfderiv,
          hX1, mvfderiv_eq_fderiv, hdf 0 x, hdf 1 x]; simp [ContinuousLinearEquiv.apply_symm_apply]
      · simp [SmoothTwoForm.poissonBracket_self, hdf 1 x]
    rw [← heq]
    exact PoissonManifold.isSymplecticLeaf_id_ofSymplectic darbouxPlaneSymplecticForm
      isSymplectic_darbouxPlaneSymplecticForm

theorem darbouxSymplecticLeaf_Carrier :
    darbouxSymplecticLeaf.Carrier = EuclideanSpace ℝ (Fin 2) := by rfl

@[simp, grind =] theorem darbouxSymplecticLeaf_form :
    darbouxSymplecticLeaf.form = darbouxPlaneSymplecticForm := by rfl

theorem darbouxSymplecticLeaf_map :
    (darbouxSymplecticLeaf.map : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id := by
  rfl

@[simp, grind =] theorem darbouxSymplecticLeaf_map_apply (x : darbouxSymplecticLeaf.Carrier) :
    darbouxSymplecticLeaf.map x = x := by rfl

/-- Zero two-form on the `0`-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)`, which is
vacuously closed and nondegenerate. -/
def zeroDimSymplecticForm :
    SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) :=
  (SymplecticForm.mk (0 : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 0))) (fun _ ↦ rfl)
    ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun _ _ _ ↦ rfl)).mpr <|
      LinearMap.separatingLeft_iff_linear_nontrivial.mpr fun v _ ↦
        Subsingleton.elim v 0)).constSmooth

/-- Pointwise two-form evaluation of `zeroDimSymplecticForm` vanishes identically. -/
@[grind =] theorem zeroDimSymplecticForm_eval₂ (x : EuclideanSpace ℝ (Fin 0))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) :
    SmoothBundleForm.eval₂ zeroDimSymplecticForm x v w = 0 := by
  rw [zeroDimSymplecticForm, SymplecticForm.fromTangentSpace_constSmooth_apply]
  rfl

/-- `zeroDimSymplecticForm` is symplectic on `EuclideanSpace ℝ (Fin 0)`. -/
theorem isSymplectic_zeroDimSymplecticForm : zeroDimSymplecticForm.IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

/-- Zero-dimensional symplectic leaf `{0} ↪ ℝ³` of `so3LiePoissonManifold`. -/
@[expose] def so3OriginSymplecticLeaf :
    so3LiePoissonManifold.SymplecticLeaf 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) where
  Carrier := EuclideanSpace ℝ (Fin 0)
  form := zeroDimSymplecticForm
  map := fun _ ↦ 0
  isSymplecticLeaf := by
    have himm : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      ContinuousLinearMap.HasLeftInverse.isImmersion
        ⟨0, fun x ↦ Subsingleton.elim _ x⟩
    have hrange : ∀ y : EuclideanSpace ℝ (Fin 0), LinearMap.range
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) y).toLinearMap =
        so3LiePoissonManifold.isPoissonBracket.characteristicDist 0 := fun y ↦ by
      have hsub : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) y) :=
        (NormedSpace.fromTangentSpace y).toEquiv.subsingleton
      rw [so3LiePoissonManifold_def, PoissonManifold.characteristicDist_ofPoissonBracket,
        EuclideanSpace.characteristicDist_so3LiePoissonBracket_zero]
      ext w; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (hsub.elim z 0 ▸ map_zero _), fun hw ↦ ⟨0, by simp [hw]⟩⟩
    refine ⟨isConnected_univ, isSymplectic_zeroDimSymplecticForm, himm, hrange, fun y u _ ↦ ?_⟩
    have hsub : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) y) :=
      (NormedSpace.fromTangentSpace y).toEquiv.subsingleton
    rw [hsub.elim u 0, SmoothBundleForm.eval₂_zero_left]
    have h0 : (⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) y 0,
        hrange y ▸ LinearMap.mem_range_self _ 0⟩ :
        so3LiePoissonManifold.isPoissonBracket.characteristicDist 0) = 0 :=
      Subtype.ext (map_zero _)
    rw [h0, map_zero, LinearMap.zero_apply]

theorem so3OriginSymplecticLeaf_Carrier :
    so3OriginSymplecticLeaf.Carrier = EuclideanSpace ℝ (Fin 0) := by rfl

@[simp, grind =] theorem so3OriginSymplecticLeaf_form :
    so3OriginSymplecticLeaf.form = zeroDimSymplecticForm := by rfl

@[simp, grind =] theorem so3OriginSymplecticLeaf_map_apply (p : so3OriginSymplecticLeaf.Carrier) :
    so3OriginSymplecticLeaf.map p = 0 := by rfl

/-- Two-dimensional unit-sphere symplectic leaf `S² ↪ ℝ³` of `so3LiePoissonManifold` equipped with
the Kirillov–Kostant–Souriau area form `TauCeti.sphereAreaForm`. -/
@[expose] def so3SphereSymplecticLeaf : so3LiePoissonManifold.SymplecticLeaf (𝓡 2) where
  Carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  form := TauCeti.sphereAreaForm
  map := Subtype.val
  isSymplecticLeaf := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by norm_num)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have himm : Manifold.IsImmersion (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
      contMDiff_coe_sphere.isImmersion_of_injective_mfderiv (by simp) fun v u₁ u₂ hu ↦ by
        let sub : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
        exact injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) v
          ((mvfderiv_apply_eq_mfderiv_apply sub v u₁).trans
            (hu.trans (mvfderiv_apply_eq_mfderiv_apply sub v u₂).symm))
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hb := b.lineDerivation_smoothCoord
    have hcoord_eval : ∀ (k : Fin 3) (y : EuclideanSpace ℝ (Fin 3)),
        b.smoothCoord k y = y k := fun k y ↦ by rw [b.smoothCoord_apply]; simp [b]
    let Q := PoissonManifold.ofSymplectic TauCeti.sphereAreaForm TauCeti.isSymplectic_sphereAreaForm
    let ιMap : C^∞⟮𝓡 2, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1;
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3)⟯ := ⟨Subtype.val, himm.contMDiff⟩
    have hpoiss : LinearMap.IsPoissonSmoothMap so3LiePoissonManifold.bracket Q.bracket ιMap := by
      rw [LinearMap.isPoissonSmoothMap_iff (φ := ιMap)]; intro f g; ext x
      let ξ : Fin 3 → ℝ := fun i ↦ fderiv ℝ f (x : EuclideanSpace ℝ (Fin 3)) (b i)
      let η : Fin 3 → ℝ := fun i ↦ fderiv ℝ g (x : EuclideanSpace ℝ (Fin 3)) (b i)
      let hξ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
        ∑ i : Fin 3, ξ i • b.smoothCoord i
      let hη : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
        ∑ i : Fin 3, η i • b.smoothCoord i
      have hlin_mvf : ∀ (w : Fin 3 → ℝ), mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (∑ i : Fin 3, w i • b.smoothCoord i :
            C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
          (x : EuclideanSpace ℝ (Fin 3)) =
          ∑ i : Fin 3, w i • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (b.smoothCoord i)
            (x : EuclideanSpace ℝ (Fin 3)) := fun w ↦ by
        rw [mvfderiv_eq_sum_smoothCoord b _ (x : EuclideanSpace ℝ (Fin 3))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hl : ((∑ j : Fin 3, w j • b.smoothCoord j :
            C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
            EuclideanSpace ℝ (Fin 3) → ℝ) =
            ∑ j : Fin 3, w j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
          ext y; simp [hcoord_eval]
        rw [hl, ContinuousLinearMap.fderiv]; congr 1; fin_cases i <;> simp [b, Fin.sum_univ_three]
      have hdf_eq := (mvfderiv_eq_sum_smoothCoord b f (x : EuclideanSpace ℝ (Fin 3))).trans
        (hlin_mvf ξ).symm
      have hdg_eq := (mvfderiv_eq_sum_smoothCoord b g (x : EuclideanSpace ℝ (Fin 3))).trans
        (hlin_mvf η).symm
      have hcomp_eq : ∀ {u₁ u₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯},
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u₁ (x : EuclideanSpace ℝ (Fin 3)) =
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u₂ (x : EuclideanSpace ℝ (Fin 3)) →
          mvfderiv (𝓡 2) (u₁.comp ιMap) x = mvfderiv (𝓡 2) (u₂.comp ιMap) x := fun {u₁ u₂} hu ↦ by
        rw [show ⇑(u₁.comp ιMap) = (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ Subtype.val from rfl,
          show ⇑(u₂.comp ιMap) = (u₂ : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ Subtype.val from rfl,
          mvfderiv_comp x (u₁.contMDiff.mdifferentiableAt (by simp))
            (himm.contMDiff.mdifferentiableAt (by simp)),
          mvfderiv_comp x (u₂.contMDiff.mdifferentiableAt (by simp))
            (himm.contMDiff.mdifferentiableAt (by simp)), hu]
      change Q.bracket (f.comp ιMap) (g.comp ιMap) x =
        so3LiePoissonManifold.bracket f g (x : EuclideanSpace ℝ (Fin 3))
      rw [Q.isPoissonBracket.apply_congr_of_mvfderiv_eq (hcomp_eq hdf_eq) (hcomp_eq hdg_eq),
        so3LiePoissonManifold.isPoissonBracket.apply_congr_of_mvfderiv_eq hdf_eq hdg_eq]
      have hh_coe : ∀ (w : Fin 3 → ℝ),
          ((∑ i : Fin 3, w i • b.smoothCoord i :
            C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯).comp ιMap :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) =
          fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ofLp (y : EuclideanSpace ℝ (Fin 3)) ⬝ᵥ w := fun w ↦ by
        ext y; change (∑ i : Fin 3, w i • b.smoothCoord i) (y : EuclideanSpace ℝ (Fin 3)) = _
        simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, hcoord_eval, dotProduct, mul_comm]
      rw [show Q = PoissonManifold.ofSymplectic _ _ from rfl,
        PoissonManifold.bracket_ofSymplectic, SmoothTwoForm.symplecticPoissonBracket_apply,
        hh_coe ξ, hh_coe η, congrFun (TauCeti.sphereAreaForm_poissonBracket ξ η) x,
        bracket_so3LiePoissonManifold, EuclideanSpace.so3LiePoissonBracket_def]
      dsimp only [hξ, hη, crossProduct]
      rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl]
      have hld : ∀ (k : Fin 3) (w : Fin 3 → ℝ),
          lineDerivation ℝ (b k) (∑ i : Fin 3, w i • b.smoothCoord i)
            (x : EuclideanSpace ℝ (Fin 3)) = w k := fun k w ↦ by
        rw [map_sum]
        simp only [Finset.sum_apply, ContMDiffMap.coe_sum]
        have hterm : ∀ c : Fin 3,
            ((lineDerivation ℝ (b k)) (w c • b.smoothCoord c))
              (x : EuclideanSpace ℝ (Fin 3)) = if c = k then w k else 0 := fun c ↦ by
          rw [Derivation.map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hb k c]
          split_ifs with h <;> simp [h]
        simp_rw [hterm]; simp
      have h0 := hld 0 η; have h1 := hld 1 η; have h2 := hld 2 η
      have g0 := hld 0 ξ; have g1 := hld 1 ξ; have g2 := hld 2 ξ
      simp only [Fin.sum_univ_three] at h0 h1 h2 g0 g1 g2
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.add_apply,
        Pi.mul_apply, Pi.sub_apply, hcoord_eval, dotProduct, Fin.sum_univ_three,
        h0, h1, h2, g0, g1, g2, LinearMap.mk₂_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
        Fin.succ_zero_eq_one]
      ring
    have hrange : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearMap.range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x).toLinearMap =
          so3LiePoissonManifold.isPoissonBracket.characteristicDist
            (x : EuclideanSpace ℝ (Fin 3)) := fun x ↦ by
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (x : EuclideanSpace ℝ (Fin 3))) := inferInstance
      have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) := inferInstance
      have hham := (PoissonManifold.isPoissonSmoothMap_iff_hamiltonianVectorField
        (P := Q) (Q := so3LiePoissonManifold) ιMap).mp hpoiss
      have hle : so3LiePoissonManifold.isPoissonBracket.characteristicDist
          (x : EuclideanSpace ℝ (Fin 3)) ≤
          LinearMap.range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            Subtype.val x).toLinearMap := fun v hv ↦ by
        obtain ⟨f, rfl⟩ := so3LiePoissonManifold.isPoissonBracket
          |>.mem_characteristicDist_iff_exists_hamiltonianVectorField.mp hv
        exact ⟨Q.hamiltonianVectorField (f.comp ιMap) x, (hham f x).trans <|
          congrArg (fun H ↦ H f (x : EuclideanSpace ℝ (Fin 3)))
            so3LiePoissonManifold.hamiltonianVectorField_def⟩
      have hdim_range : Module.finrank ℝ (LinearMap.range
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x).toLinearMap) = 2 :=
        (LinearMap.finrank_range_of_inj (himm.mfderiv_injective (by simp) x)).trans
          finrank_euclideanSpace_fin
      have hrank_pos : 0 < so3LiePoissonManifold.rankAt (x : EuclideanSpace ℝ (Fin 3)) := by
        by_contra hle0
        have hr0 : so3LiePoissonManifold.isPoissonBracket.characteristicDist
            (x : EuclideanSpace ℝ (Fin 3)) = ⊥ :=
          Submodule.finrank_eq_zero.mp <| (so3LiePoissonManifold.rankAt_def _).symm.trans
            (Nat.eq_zero_of_le_zero (not_lt.mp hle0))
        have hbr0 : ∀ i j : Fin 3,
            EuclideanSpace.so3LiePoissonBracket (b.smoothCoord i) (b.smoothCoord j)
              (x : EuclideanSpace ℝ (Fin 3)) = 0 := fun i j ↦ by
          have hmem := so3LiePoissonManifold.isPoissonBracket
            |>.mem_characteristicDist_iff_exists_hamiltonianVectorField
              (x := (x : EuclideanSpace ℝ (Fin 3)))
            |>.mpr ⟨b.smoothCoord i, rfl⟩
          rw [hr0, Submodule.mem_bot] at hmem
          have h0 : so3LiePoissonManifold.bracket (b.smoothCoord i) (b.smoothCoord j)
              (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
            rw [← so3LiePoissonManifold.isPoissonBracket.mvfderiv_hamiltonianVectorField,
              hmem, map_zero]
          simpa only [Manifold.bracket_so3LiePoissonManifold] using h0
        have hx0 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
          ext k; have h01 := hbr0 0 1; have h12 := hbr0 1 2; have h20 := hbr0 2 0
          rw [EuclideanSpace.so3LiePoissonBracket_def] at h01 h12 h20
          simp only [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl, hb,
            ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.add_apply,
            Pi.mul_apply, Pi.sub_apply, hcoord_eval] at h01 h12 h20
          fin_cases k
          · simpa using h12
          · simpa using h20
          · simpa using h01
        have hn := norm_eq_of_mem_sphere x; rw [hx0, norm_zero] at hn; norm_num at hn
      have hrank_le : so3LiePoissonManifold.rankAt (x : EuclideanSpace ℝ (Fin 3)) ≤ 2 := by
        rw [so3LiePoissonManifold.rankAt_def, ← hdim_range]; exact Submodule.finrank_mono hle
      obtain ⟨m, hm⟩ := so3LiePoissonManifold.even_rankAt (x : EuclideanSpace ℝ (Fin 3))
      have hrank2 : so3LiePoissonManifold.rankAt (x : EuclideanSpace ℝ (Fin 3)) = 2 := by omega
      exact (Submodule.eq_of_le_of_finrank_eq hle
        ((so3LiePoissonManifold.rankAt_def _).symm.trans (hrank2.trans hdim_range.symm))).symm
    exact (PoissonManifold.isSymplecticLeaf_iff_isPoissonSmoothMap isConnected_univ
      TauCeti.isSymplectic_sphereAreaForm himm hrange).mpr hpoiss

theorem so3SphereSymplecticLeaf_Carrier :
    so3SphereSymplecticLeaf.Carrier = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by rfl

@[simp, grind =] theorem so3SphereSymplecticLeaf_form :
    so3SphereSymplecticLeaf.form = TauCeti.sphereAreaForm := by rfl

theorem so3SphereSymplecticLeaf_map :
    (so3SphereSymplecticLeaf.map :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) = Subtype.val := by rfl

@[simp, grind =] theorem so3SphereSymplecticLeaf_map_apply
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3SphereSymplecticLeaf.map q = (q : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- On the connected Poisson manifold `so3LiePoissonManifold` (`ℝ³`), `so3OriginSymplecticLeaf`
and `so3SphereSymplecticLeaf` realize immersed symplectic leaves of distinct dimensions `0` and
`2`. -/
theorem exists_jumping_symplecticLeaves_so3LiePoissonManifold :
    (∀ p : so3OriginSymplecticLeaf.Carrier, so3LiePoissonManifold.rankAt
      (so3OriginSymplecticLeaf.map p) = 0) ∧
    (∀ q : so3SphereSymplecticLeaf.Carrier, so3LiePoissonManifold.rankAt
      (so3SphereSymplecticLeaf.map q) = 2) :=
  ⟨fun p ↦ (so3OriginSymplecticLeaf.rankAt_eq p).trans finrank_euclideanSpace_fin,
   fun q ↦ (so3SphereSymplecticLeaf.rankAt_eq q).trans finrank_euclideanSpace_fin⟩

end ConcreteLeaves

end Manifold
