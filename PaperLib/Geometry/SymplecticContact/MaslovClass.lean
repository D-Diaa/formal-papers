module

public import PaperLib.Geometry.Symplectic.LagrangianAngle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Correspondence
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.LinearAlgebra.TotallyReal.Maslov.Continuity

/-!
# Lagrangian Grassmannian and the Manifold Maslov Homomorphism

The Lagrangian Grassmannian $\Lambda(E)$ of a finite-dimensional complex inner product space $E$
with symplectic form $\sigma = \mathrm{Im}\langle \cdot, \cdot \rangle$, the squared-determinant
Gauss–Maslov phase map $x \mapsto \det^2_{\mathbb{C}}(\mathrm{im}\, df_x) \in \mathbb{S}^1$ for
smooth Lagrangian immersions $f \colon L \to E$, and the induced Maslov homomorphism
$\mu_f \colon \pi_1(L, x) \to \mathbb{Z}$, together with its homotopy invariance, additivity,
special-Lagrangian and exact-graph vanishing, and the $\mu_{\mathbb{S}^1} = 2$ circle witness,
proved under standard Lean axioms.

## Main declarations

- `TauCeti.SymplecticForm.IsLagrangian.isMaximalTotallyReal_ofComplexInner`: every Lagrangian
  subspace of $(E, \mathrm{Im}\langle \cdot, \cdot \rangle)$ satisfies
  $E = \Lambda \oplus i\Lambda$.
- `Symplectic.ComplexLagrangianGrassmannian`, `Symplectic.lagrangianMaslovPhaseCircle`: the
  Lagrangian Grassmannian $\Lambda(E)$ and its $\mathbb{S}^1$-valued squared-determinant phase.
- `Symplectic.lagrangianGaussPhaseMap`, `Symplectic.lagrangianMaslovIndex`,
  `Symplectic.lagrangianMaslovHom`: the continuous Gauss–Maslov map, loop index, and group
  homomorphism $\pi_1(L, x) \to \mathbb{Z}$.
- `Symplectic.lagrangianMaslovIndex_eq_of_homotopy`, `Symplectic.lagrangianMaslovIndex_trans`,
  `Symplectic.lagrangianMaslovIndex_eq_zero_of_const_phase`,
  `Symplectic.gradientLagrangianGraph`, `Symplectic.isLagrangianEmbedding_gradientLagrangianGraph`,
  `Symplectic.lagrangianMaslovIndex_gradientLagrangianGraph_eq_zero`,
  `Symplectic.unitCircleComplex`, `Symplectic.isLagrangianEmbedding_unitCircleComplex`,
  `Symplectic.lagrangianMaslovIndex_unitCircleComplex_expLoop`.
-/

@[expose] public section

noncomputable section

open Bundle Function Manifold Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold unitInterval

/-! ### 1. Lagrangian subspaces of Hermitian spaces are maximal totally real -/

namespace TauCeti.SymplecticForm

/-- Every Lagrangian subspace $\Lambda \subseteq E$ of a finite-dimensional complex inner product
space $(E, \mathrm{Im}\langle \cdot, \cdot \rangle)$ is maximal totally real ($E = \Lambda \oplus i
\Lambda$). -/
theorem IsLagrangian.isMaximalTotallyReal_ofComplexInner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Λ : Submodule ℝ E} (hΛ : (ofComplexInner E).IsLagrangian Λ) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) Λ := by
  let J : E →ₗ[ℝ] E := (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
  have hdisj : Disjoint Λ (Λ.map J) := by
    rw [Submodule.disjoint_def]
    intro v hv hvJ
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hvJ
    have hiso : (ofComplexInner E) w (Complex.I • w) = 0 :=
      (isIsotropic_iff.mp hΛ.isIsotropic) w hw (Complex.I • w) hv
    rw [ofComplexInner_apply, inner_smul_right, Complex.I_mul_im] at hiso
    have hw0 : w = 0 := by
      have hre : (inner ℂ w w).re = ‖w‖ ^ 2 := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      rw [hre] at hiso
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hiso)
    simp [J, hw0]
  let hJ_equiv : E ≃ₗ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hmap_eq : Λ.map J = Λ.map hJ_equiv.toLinearMap := by
    ext x
    simp [J, hJ_equiv]
  have hdim_J : finrank ℝ (Λ.map J) = finrank ℝ Λ := by
    rw [hmap_eq]
    exact LinearEquiv.finrank_map_eq hJ_equiv Λ
  have hcodisj : Codisjoint Λ (Λ.map J) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Λ (Λ.map J)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_J, ← two_mul, hΛ.two_mul_finrank] at hsup
    exact hsup
  rw [isMaximalTotallyReal_iff]
  exact ⟨hdisj, hcodisj⟩

end TauCeti.SymplecticForm

/-! ### 2. Lagrangian Grassmannian, Gauss–Maslov map, and Maslov homomorphism -/

namespace Symplectic

/-- The **Lagrangian Grassmannian** $\Lambda(E)$ of $\mathrm{Im}\langle \cdot, \cdot
\rangle$-Lagrangian real subspaces of a complex inner product space $E$. -/
def ComplexLagrangianGrassmannian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Type _ :=
  {Λ : Submodule ℝ E // (SymplecticForm.ofComplexInner E).IsLagrangian Λ}

/-- Definitional characterization of `Symplectic.ComplexLagrangianGrassmannian`. -/
theorem complexLagrangianGrassmannian_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    ComplexLagrangianGrassmannian E =
      {Λ : Submodule ℝ E // (SymplecticForm.ofComplexInner E).IsLagrangian Λ} := rfl

/-- The squared-determinant Maslov phase $\det^2_{\mathbb{C}} \colon \Lambda(E) \to \mathbb{S}^1$
relative to a maximal totally real reference subspace $L_0 \subseteq E$. -/
def lagrangianMaslovPhaseCircle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (Λ : ComplexLagrangianGrassmannian E) : Circle :=
  ⟨hL₀.maslovPhase Λ.2.isMaximalTotallyReal_ofComplexInner,
    mem_sphere_zero_iff_norm.mpr
      (hL₀.norm_maslovPhase Λ.2.isMaximalTotallyReal_ofComplexInner)⟩

/-- Pointwise complex value of `Symplectic.lagrangianMaslovPhaseCircle`. -/
@[simp, grind =]
theorem coe_lagrangianMaslovPhaseCircle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (Λ : ComplexLagrangianGrassmannian E) :
    (lagrangianMaslovPhaseCircle hL₀ Λ : ℂ) =
      hL₀.maslovPhase Λ.2.isMaximalTotallyReal_ofComplexInner := rfl

/-- At every point $x \in L$ of a Lagrangian map $f \colon L \to E$ into a finite-dimensional
complex inner product space, the vector-valued differential image $\mathrm{im}(df_x) \subseteq E$
is maximal totally real. -/
theorem isMaximalTotallyReal_range_mvfderiv
    {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L]
    {f : L → E}
    (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f)
    (x : L) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (LinearMap.range (mvfderiv JL f x).toLinearMap) := by
  have h1 := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hf_lag x
  change ((SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.symplecticFormAt
    (f x)).IsLagrangian _ at h1
  rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt] at h1
  have hrng := Submodule.map_mvfderiv_eq_map_mfderiv (⊤ : Submodule ℝ (TangentSpace JL x)) f
  rw [Submodule.map_top, Submodule.map_top] at hrng
  have h1' : (SymplecticForm.ofComplexInner E).IsLagrangian
      (LinearMap.range (mvfderiv JL f x).toLinearMap) := hrng.symm ▸ h1
  exact h1'.isMaximalTotallyReal_ofComplexInner

/-- **Continuous Gauss–Maslov phase map of a smooth Lagrangian map with injective differentials.**
For any smooth map $f \colon L \to E$ into $(E, \mathrm{Im}\langle \cdot, \cdot \rangle)$ with
injective differentials and Lagrangian tangent images $\mathrm{im}(df_x) \subseteq E$, the phase map
$x \mapsto \det^2_{\mathbb{C}}(\mathrm{im}\, df_x) \in \mathbb{S}^1$ relative to a maximal totally
real reference subspace $L_0 \subseteq E$ is continuous on $L$. -/
def lagrangianGaussPhaseMap
    {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    {f : L → E} (hf_smooth : ContMDiff JL 𝓘(ℝ, E) ∞ f)
    (hf_inj : ∀ x : L, Injective (mfderiv JL 𝓘(ℝ, E) f x))
    (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f) :
    C(L, Circle) := by
  refine ⟨fun x ↦ ⟨hL₀.maslovPhase (isMaximalTotallyReal_range_mvfderiv hf_lag x),
    mem_sphere_zero_iff_norm.mpr
      (hL₀.norm_maslovPhase (isMaximalTotallyReal_range_mvfderiv hf_lag x))⟩, ?_⟩
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_) _
  let hJ_equiv : E ≃ₗ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hmap_L₀ : L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) =
      L₀.map hJ_equiv.toLinearMap := by
    ext y
    simp [hJ_equiv]
  have htwo_L₀ : 2 * finrank ℝ L₀ = finrank ℝ E := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L₀
      (L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
    rw [hL₀.disjoint.eq_bot, hL₀.codisjoint.eq_top, finrank_bot, finrank_top, add_zero, hmap_L₀,
      LinearEquiv.finrank_map_eq hJ_equiv L₀, ← two_mul] at hsup
    exact hsup.symm
  have hdim_L₀_EL : finrank ℝ L₀ = finrank ℝ EL := by
    have h2 := hf_lag.two_mul_finrank (hf_inj x₀)
    omega
  let b₀ := Module.finBasis ℝ L₀
  have hdim_C : finrank ℂ E = finrank ℝ L₀ := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex] at hmul
    omega
  have hli_bE : LinearIndependent ℂ (fun i : Fin (finrank ℝ L₀) ↦ (b₀ i : E)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsplit : (∑ j, (c j).re • (b₀ j : E)) +
        Complex.I • (∑ j, (c j).im • (b₀ j : E)) = 0 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← hc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsm : Complex.I • ((c j).im • (b₀ j : E)) =
          (Complex.I * (c j).im) • (b₀ j : E) := by
        rw [← algebraMap_smul ℂ (c j).im (b₀ j : E), smul_smul]; rfl
      rw [hsm, ← algebraMap_smul ℂ (c j).re (b₀ j : E)]
      change ((c j).re : ℂ) • (b₀ j : E) + (Complex.I * ((c j).im : ℂ)) • (b₀ j : E) =
          c j • (b₀ j : E)
      rw [← add_smul]
      congr 1
      apply Complex.ext <;> simp
    have hre_mem : (∑ j, (c j).re • (b₀ j : E)) ∈ L₀ :=
      Submodule.sum_mem L₀ fun j _ ↦ Submodule.smul_mem L₀ _ (b₀ j).2
    have him_mem : (∑ j, (c j).im • (b₀ j : E)) ∈ L₀ :=
      Submodule.sum_mem L₀ fun j _ ↦ Submodule.smul_mem L₀ _ (b₀ j).2
    have hneg : -(∑ j, (c j).re • (b₀ j : E)) = Complex.I • (∑ j, (c j).im • (b₀ j : E)) :=
      neg_eq_of_add_eq_zero_right hsplit
    have hmem_inf : Complex.I • (∑ j, (c j).im • (b₀ j : E)) ∈
        L₀ ⊓ L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
      ⟨hneg ▸ L₀.neg_mem hre_mem, Submodule.mem_map_of_mem him_mem⟩
    rw [hL₀.disjoint.eq_bot, Submodule.mem_bot] at hmem_inf
    have him0 : ∑ j, (c j).im • b₀ j = 0 := by
      apply Subtype.ext
      have hI0 := (smul_eq_zero_iff_right Complex.I_ne_zero).mp hmem_inf
      simpa using hI0
    have hre0 : ∑ j, (c j).re • b₀ j = 0 := by
      apply Subtype.ext
      rw [hmem_inf, add_zero] at hsplit
      simpa using hsplit
    exact Complex.ext (Fintype.linearIndependent_iff.mp b₀.linearIndependent _ hre0 i)
      (Fintype.linearIndependent_iff.mp b₀.linearIndependent _ him0 i)
  let bE : Module.Basis (Fin (finrank ℝ L₀)) ℂ E :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ (b₀ i : E)) hli_bE
      (by rw [Fintype.card_fin, hdim_C])
  let bEL : Module.Basis (Fin (finrank ℝ L₀)) ℝ EL :=
    (Module.finBasis ℝ EL).reindex (finCongr hdim_L₀_EL.symm)
  let tr := trivializationAt EL (TangentSpace JL) x₀
  let U₀ : Set L := tr.baseSet
  have hU₀_open : IsOpen U₀ := tr.open_baseSet
  have hx₀_U₀ : x₀ ∈ U₀ := FiberBundle.mem_baseSet_trivializationAt' x₀
  let vec_j : Fin (finrank ℝ L₀) → U₀ → E := fun j x ↦
    mvfderiv JL f x.1 (tr.symmL ℝ x.1 (bEL j))
  have hvec_cont : ∀ j, Continuous (vec_j j) := by
    intro j
    have hsec : ContMDiffOn JL JL.tangent ∞
        (fun y : L ↦ (⟨y, tr.symmL ℝ y (bEL j)⟩ : TangentBundle JL L)) U₀ := by
      intro y hy
      have hsym := tr.contMDiffAt_symmL (IB := JL) (n := ∞) hy
      have hcst : ContMDiffAt JL (JL.prod 𝓘(ℝ, EL)) ∞
          (fun m ↦ TotalSpace.mk' EL (E := Trivial L EL) m (bEL j)) y :=
        (Bundle.contMDiffAt_section_iff (IB := JL) (E := Trivial L EL) y).mpr contMDiffAt_const
      simpa using (hsym.clm_bundle_apply hcst).contMDiffWithinAt
    have htm := ((hf_smooth.contMDiff_tangentMap le_rfl).comp_contMDiffOn hsec).continuousOn
    have hsub := htm.comp_continuous continuous_subtype_val fun x ↦ x.2
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous.comp hsub)
  let A_raw : U₀ → E →L[ℂ] E := fun x ↦
    ∑ j : Fin (finrank ℝ L₀), (bE.coord j).toContinuousLinearMap.smulRight (vec_j j x)
  have hA_cont : Continuous A_raw := by
    have hterm : ∀ j : Fin (finrank ℝ L₀), Continuous fun x : U₀ ↦
        (bE.coord j).toContinuousLinearMap.smulRight (vec_j j x) := fun j ↦
      (ContinuousLinearMap.smulRightL ℂ E E (bE.coord j).toContinuousLinearMap).continuous.comp
        (hvec_cont j)
    fun_prop
  have hA_map : ∀ x : U₀,
      L₀.map ((A_raw x).toLinearMap.restrictScalars ℝ) =
        LinearMap.range (mvfderiv JL f x.1).toLinearMap := by
    intro x
    have hbE_val : ∀ j, (bE j : E) = (b₀ j : E) := fun j ↦
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ (b₀ i : E)) hli_bE
        (by rw [Fintype.card_fin, hdim_C])) j
    have hA_bE : ∀ j, A_raw x (bE j) = vec_j j x := fun j ↦ by
      simp only [A_raw, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      have hcoord : ∀ i : Fin (finrank ℝ L₀),
          ((bE.coord i).toContinuousLinearMap) (bE j) = if i = j then (1 : ℂ) else 0 := fun i ↦ by
        change bE.coord i (bE j) = _
        rw [Module.Basis.coord_apply, bE.repr_self, Finsupp.single_apply]
        simp [eq_comm]
      simp [hcoord]
    have hL₀_span : L₀ = Submodule.span ℝ (range fun j ↦ (bE j : E)) := by
      simp_rw [hbE_val]
      have hsp := b₀.span_eq
      have hmap := Submodule.map_span L₀.subtype (range b₀)
      rw [hsp, Submodule.map_top, Submodule.range_subtype] at hmap
      have heq : (range fun j ↦ (b₀ j : E)) = ⇑L₀.subtype '' range b₀ := by
        rw [← Set.range_comp]
        rfl
      rw [heq, ← hmap]
    have hrange_span : LinearMap.range (mvfderiv JL f x.1).toLinearMap =
        Submodule.span ℝ (range fun j ↦ vec_j j x) := by
      let eqv_tr := tr.continuousLinearEquivAt ℝ x.1 x.2
      have h1 : Submodule.span ℝ (range fun j ↦ tr.symmL ℝ x.1 (bEL j)) = ⊤ := by
        have h_eq : (fun j ↦ tr.symmL ℝ x.1 (bEL j)) =
            (eqv_tr.symm.toLinearMap : EL →ₗ[ℝ] TangentSpace JL x.1) ∘ bEL := funext fun j ↦ by
          change tr.symmL ℝ x.1 (bEL j) = (tr.continuousLinearEquivAt ℝ x.1 x.2).symm (bEL j)
          rw [Trivialization.continuousLinearEquivAt_symm_apply]
          exact tr.symmL_apply x.2 (bEL j)
        rw [h_eq, range_comp, ← Submodule.map_span]
        have htop : Submodule.span ℝ (range ⇑bEL) = ⊤ := bEL.span_eq
        rw [htop, Submodule.map_top]
        exact LinearEquiv.range eqv_tr.symm.toLinearEquiv
      have h2 := Submodule.map_span (mvfderiv JL f x.1).toLinearMap
        (range fun j ↦ tr.symmL ℝ x.1 (bEL j))
      rw [h1, Submodule.map_top, ← Set.range_comp] at h2
      exact h2
    rw [hL₀_span, Submodule.map_span, ← Set.range_comp]
    have hcomp : (⇑((A_raw x).toLinearMap.restrictScalars ℝ) ∘ fun j ↦ (bE j : E)) =
        fun j ↦ vec_j j x := funext fun j ↦ hA_bE j
    rw [hcomp]
    exact hrange_span.symm
  have hA_bij : ∀ x : U₀, Bijective (A_raw x) := by
    intro x
    have hsurj : Surjective (A_raw x) := by
      change Surjective (A_raw x).toLinearMap
      rw [← LinearMap.range_eq_top]
      apply top_unique
      have hcod := (isMaximalTotallyReal_range_mvfderiv hf_lag x.1).codisjoint.eq_top
      have hsub_R : LinearMap.range (mvfderiv JL f x.1).toLinearMap ≤
          (LinearMap.range (A_raw x).toLinearMap).restrictScalars ℝ := by
        rw [← hA_map x]
        rintro _ ⟨u, _, rfl⟩
        exact ⟨u, rfl⟩
      have hsub_I : (LinearMap.range (mvfderiv JL f x.1).toLinearMap).map
          ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) ≤
          (LinearMap.range (A_raw x).toLinearMap).restrictScalars ℝ := by
        rintro _ ⟨w, hw, rfl⟩
        exact (LinearMap.range (A_raw x).toLinearMap).smul_mem Complex.I (hsub_R hw)
      have htop : (⊤ : Submodule ℝ E) ≤
          (LinearMap.range (A_raw x).toLinearMap).restrictScalars ℝ :=
        hcod ▸ sup_le hsub_R hsub_I
      intro v _
      exact htop trivial
    exact ⟨(LinearMap.injective_iff_surjective (f := (A_raw x).toLinearMap)).mpr hsurj, hsurj⟩
  let A_eqv : U₀ → E ≃L[ℂ] E := fun x ↦
    (LinearEquiv.ofBijective (A_raw x).toLinearMap (hA_bij x)).toContinuousLinearEquiv
  have hA_eqv_coe : (fun x : U₀ ↦ (A_eqv x : E →L[ℂ] E)) = A_raw := funext fun x ↦ by
    ext v; rfl
  have hcont_U₀ : Continuous
      (fun x : U₀ ↦ hL₀.maslovPhase (isMaximalTotallyReal_range_mvfderiv hf_lag x.1)) :=
    IsMaximalTotallyReal.continuous_maslovPhase_of_frame hL₀ hL₀
      (fun x : U₀ ↦ isMaximalTotallyReal_range_mvfderiv hf_lag x.1)
      (hA_eqv_coe.symm ▸ hA_cont) fun x ↦ (hA_map x).symm
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_U₀).continuousAt
    (hU₀_open.mem_nhds hx₀_U₀)

/-- Pointwise complex evaluation of `Symplectic.lagrangianGaussPhaseMap`. -/
@[simp, grind =]
theorem coe_lagrangianGaussPhaseMap_apply
    {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    {f : L → E} (hf_smooth : ContMDiff JL 𝓘(ℝ, E) ∞ f)
    (hf_inj : ∀ x : L, Injective (mfderiv JL 𝓘(ℝ, E) f x))
    (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f)
    (x : L) :
    (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag x : ℂ) =
      hL₀.maslovPhase (isMaximalTotallyReal_range_mvfderiv hf_lag x) := rfl

/-- The **Maslov index** $\mu_f(\gamma) \in \mathbb{Z}$ of a continuous loop
$\gamma \colon [0, 1] \to L$ ($\gamma(0) = \gamma(1) = x$) along a smooth Lagrangian map
$f \colon L \to E$ with injective differentials into $(E, \mathrm{Im}\langle \cdot, \cdot \rangle)$:
the winding degree of $t \mapsto \det^2_{\mathbb{C}}(\mathrm{im}\, df_{\gamma(t)}) \in
\mathbb{S}^1$. -/
def lagrangianMaslovIndex
    {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    {f : L → E} (hf_smooth : ContMDiff JL 𝓘(ℝ, E) ∞ f)
    (hf_inj : ∀ x : L, Injective (mfderiv JL 𝓘(ℝ, E) f x))
    (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f)
    {x : L} (γ : Path x x) : ℤ :=
  Circle.degree (γ.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous)

/-- Definitional formula for `Symplectic.lagrangianMaslovIndex`. -/
theorem lagrangianMaslovIndex_def
    {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    {f : L → E} (hf_smooth : ContMDiff JL 𝓘(ℝ, E) ∞ f)
    (hf_inj : ∀ x : L, Injective (mfderiv JL 𝓘(ℝ, E) f x))
    (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f)
    {x : L} (γ : Path x x) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ =
      Circle.degree (γ.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous) :=
  rfl

section MaslovProperties

variable {E EL HL L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
  [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
  {L₀ : Submodule ℝ E}
  (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
  {f : L → E} (hf_smooth : ContMDiff JL 𝓘(ℝ, E) ∞ f)
  (hf_inj : ∀ x : L, Injective (mfderiv JL 𝓘(ℝ, E) f x))
  (hf_lag : (SymplecticForm.ofComplexInner E).isNondegenerate_constSmooth.IsLagrangianMap JL f)

/-- Independence of `Symplectic.lagrangianMaslovIndex` from the reference maximal totally real
subspace. -/
theorem lagrangianMaslovIndex_indep_ref {L₁ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    {x : L} (γ : Path x x) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ =
      lagrangianMaslovIndex hL₁ hf_smooth hf_inj hf_lag γ := by
  let c : Circle := ⟨hL₀.maslovPhase hL₁,
    mem_sphere_zero_iff_norm.mpr (hL₀.norm_maslovPhase hL₁)⟩
  let β₁ := γ.map (lagrangianGaussPhaseMap hL₁ hf_smooth hf_inj hf_lag).continuous
  let β₀ := γ.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous
  have hmul : ∀ t : I, β₀ t = (Path.refl c).mul β₁ t := fun t ↦ by
    apply Circle.ext
    change (β₀ t : ℂ) = ((c * β₁ t : Circle) : ℂ)
    rw [Circle.coe_mul]
    exact (hL₀.maslovPhase_mul_maslovPhase hL₁ _).symm
  rw [lagrangianMaslovIndex_def, lagrangianMaslovIndex_def,
    Circle.degree_congr β₀ ((Path.refl c).mul β₁) hmul, Circle.degree_mul, Circle.degree_refl,
    zero_add]

/-- **Free homotopy invariance of the manifold Maslov index.**
If $F \colon [0, 1] \times [0, 1] \to L$ is a continuous free homotopy of loops ($F(s, 0) =
F(s, 1)$ for all $s$), then $\mu_f(\gamma_0) = \mu_f(\gamma_1)$. -/
theorem lagrangianMaslovIndex_eq_of_homotopy {x y : L} (γ₀ : Path x x) (γ₁ : Path y y)
    (F : C(I × I, L)) (h₀ : ∀ t, F (0, t) = γ₀ t) (h₁ : ∀ t, F (1, t) = γ₁ t)
    (hF : ∀ s, F (s, 0) = F (s, 1)) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₀ =
      lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₁ :=
  Circle.degree_eq_of_homotopy _ _
    ((lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).comp F)
    (fun t ↦ congrArg (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag) (h₀ t))
    (fun t ↦ congrArg (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag) (h₁ t))
    (fun s ↦ congrArg (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag) (hF s))

/-- Based homotopy invariance of the manifold Maslov index. -/
theorem lagrangianMaslovIndex_eq_of_homotopic {x : L} {γ₀ γ₁ : Path x x} (h : γ₀.Homotopic γ₁) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₀ =
      lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₁ := by
  obtain ⟨H⟩ := h
  exact lagrangianMaslovIndex_eq_of_homotopy hL₀ hf_smooth hf_inj hf_lag γ₀ γ₁ H.toContinuousMap
    H.apply_zero H.apply_one fun s ↦ by
      have h0 : H.toContinuousMap (s, 0) = γ₀ 0 := H.prop' s 0 (Or.inl rfl)
      have h1 : H.toContinuousMap (s, 1) = γ₀ 1 := H.prop' s 1 (Or.inr rfl)
      rw [h0, h1, γ₀.source, γ₀.target]

/-- Constant loops have Maslov index zero. -/
@[simp, grind =]
theorem lagrangianMaslovIndex_refl (x : L) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag (Path.refl x) = 0 := by
  rw [lagrangianMaslovIndex_def]
  exact (Circle.degree_congr _ (Path.refl _) fun _ ↦ rfl).trans (Circle.degree_refl _)

/-- **Concatenation additivity of the manifold Maslov index.** -/
@[simp, grind =]
theorem lagrangianMaslovIndex_trans {x : L} (γ₁ γ₂ : Path x x) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag (γ₁.trans γ₂) =
      lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₁ +
        lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ₂ := by
  rw [lagrangianMaslovIndex_def, Path.map_trans, Circle.degree_trans]
  rfl

/-- Reversing a loop negates its manifold Maslov index. -/
@[simp, grind =]
theorem lagrangianMaslovIndex_symm {x : L} (γ : Path x x) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ.symm =
      -lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ := by
  rw [lagrangianMaslovIndex_def]
  have hsymm : γ.symm.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous =
      (γ.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous).symm := by
    ext t; rfl
  rw [hsymm, Circle.degree_symm]
  rfl

/-- The **manifold Maslov homomorphism** $\mu_f \colon \pi_1(L, x) \to \mathbb{Z}$ on the
fundamental group of $L$. -/
def lagrangianMaslovHom (x : L) : Additive (FundamentalGroup L x) →+ ℤ where
  toFun g := Quotient.liftOn (g.toMul.toPath)
    (lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag)
    fun _ _ h ↦ lagrangianMaslovIndex_eq_of_homotopic hL₀ hf_smooth hf_inj hf_lag h
  map_zero' := lagrangianMaslovIndex_refl hL₀ hf_smooth hf_inj hf_lag x
  map_add' g₁ g₂ := by
    let p₁ := g₁.toMul
    let p₂ := g₂.toMul
    change Quotient.liftOn ((p₁ * p₂).toPath) _ _ = _
    rw [FundamentalGroup.mul_def]
    induction h₁ : p₁.toPath using Quotient.inductionOn with | _ γ₁ =>
    induction h₂ : p₂.toPath using Quotient.inductionOn with | _ γ₂ =>
    change Quotient.liftOn (Path.Homotopic.Quotient.trans p₂.toPath p₁.toPath) _ _ = _
    rw [h₁, h₂]
    exact (lagrangianMaslovIndex_trans hL₀ hf_smooth hf_inj hf_lag γ₂ γ₁).trans (add_comm _ _)

/-- Evaluation of `Symplectic.lagrangianMaslovHom` on the homotopy class of a based loop. -/
theorem lagrangianMaslovHom_apply_ofPath {x : L} (γ : Path x x) :
    lagrangianMaslovHom hL₀ hf_smooth hf_inj hf_lag x
        (Additive.ofMul (FundamentalGroup.fromPath ⟦γ⟧)) =
      lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ :=
  rfl

/-- **Special Lagrangian vanishing.** Whenever a smooth Lagrangian immersion has constant Maslov
phase on $L$ (special Lagrangian condition), every loop in $L$ has Maslov index $0$. -/
theorem lagrangianMaslovIndex_eq_zero_of_const_phase {c : Circle}
    (hconst : ∀ y : L, lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag y = c)
    {x : L} (γ : Path x x) :
    lagrangianMaslovIndex hL₀ hf_smooth hf_inj hf_lag γ = 0 := by
  rw [lagrangianMaslovIndex_def]
  have hcongr : ∀ t : I,
      (γ.map (lagrangianGaussPhaseMap hL₀ hf_smooth hf_inj hf_lag).continuous) t =
        Path.refl c t := fun t ↦ hconst (γ t)
  exact (Circle.degree_congr _ (Path.refl c) hcongr).trans (Circle.degree_refl c)

end MaslovProperties

/-! ### 3. Exact gradient Lagrangian graphs and Maslov vanishing -/

/-- The **exact gradient Lagrangian graph** $q \mapsto q + i\,\nabla S(q)$ in $\mathbb{C}^n$
generated by a function $S \colon \mathbb{R}^n \to \mathbb{R}$. -/
def gradientLagrangianGraph {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    (q.ofLp j : ℂ) + Complex.I * (fderiv ℝ S q (EuclideanSpace.single j 1) : ℂ)

/-- Definitional formula for `Symplectic.gradientLagrangianGraph`. -/
theorem gradientLagrangianGraph_def {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ) :
    gradientLagrangianGraph S = fun q ↦
      WithLp.toLp 2 fun j : Fin n ↦
        (q.ofLp j : ℂ) + Complex.I * (fderiv ℝ S q (EuclideanSpace.single j 1) : ℂ) := rfl

/-- Coordinate evaluation of `Symplectic.gradientLagrangianGraph`. -/
@[simp, grind =]
theorem gradientLagrangianGraph_ofLp_apply {n : ℕ} (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gradientLagrangianGraph S q).ofLp j =
      (q.ofLp j : ℂ) + Complex.I * (fderiv ℝ S q (EuclideanSpace.single j 1) : ℂ) := rfl

/-- **Every smooth generating function $S \in C^\infty(\mathbb{R}^n)$ defines a smooth Lagrangian
embedding $q \mapsto q + i\,\nabla S(q)$ in $(\mathbb{C}^n, \mathrm{Im}\langle \cdot, \cdot
\rangle)$.** -/
theorem isLagrangianEmbedding_gradientLagrangianGraph {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiff ℝ ∞ S) :
    (SymplecticForm.ofComplexInner (EuclideanSpace ℂ (Fin n))).isNondegenerate_constSmooth
      |>.IsLagrangianEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (gradientLagrangianGraph S) := by
  let reProj : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin n ↦
        Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ))
  have hleft : LeftInverse reProj (gradientLagrangianGraph S) := fun q ↦ by
    ext j
    simp [reProj, gradientLagrangianGraph]
  have hg_diff : ContDiff ℝ ∞ (gradientLagrangianGraph S) := by
    rw [gradientLagrangianGraph_def]
    refine PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun j ↦ ?_)
    have h1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ↦ (q.ofLp j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ S q (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))).contDiff.comp
        (hS.fderiv_right (m := ∞) (by simp))
    exact h1.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))
  have hg_mdiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (gradientLagrangianGraph S) := hg_diff.contMDiff
  have himm : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (gradientLagrangianGraph S) :=
    hg_mdiff.isImmersion_of_leftInverse (by simp)
      (fun _ ↦ reProj.contDiff.contMDiff.mdifferentiable one_ne_zero _) hleft
  have hemb : Topology.IsEmbedding (gradientLagrangianGraph S) :=
    Topology.IsEmbedding.of_leftInverse hleft reProj.continuous hg_diff.continuous
  have hse : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (gradientLagrangianGraph S) := ⟨himm, hemb⟩
  rw [(SymplecticForm.ofComplexInner (EuclideanSpace ℂ (Fin n))).isNondegenerate_constSmooth
    |>.isLagrangianEmbedding_iff_of_isSmoothEmbedding hse]
  have hiso : (SymplecticForm.ofComplexInner
      (EuclideanSpace ℂ (Fin n))).isNondegenerate_constSmooth.IsIsotropicMap
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (gradientLagrangianGraph S) := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
    intro q u w
    rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq]
    have hcoord_d : ∀ (v : EuclideanSpace ℝ (Fin n)) (j : Fin n),
        (fderiv ℝ (gradientLagrangianGraph S) q v).ofLp j =
          (v.ofLp j : ℂ) +
            Complex.I * ((fderiv ℝ (fderiv ℝ S) q v) (EuclideanSpace.single j 1) : ℂ) := by
      intro v j
      let pj : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
      have hpj : HasFDerivAt (pj ∘ gradientLagrangianGraph S)
          (pj.comp (fderiv ℝ (gradientLagrangianGraph S) q)) q :=
        pj.hasFDerivAt.comp q (hg_diff.differentiable (by simp) q).hasFDerivAt
      have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp j : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj j)) q :=
        Complex.ofRealCLM.hasFDerivAt.comp q (EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      have hdS2 : DifferentiableAt ℝ (fderiv ℝ S) q :=
        (hS.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero q
      let ev_j : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))
      have hd2_real : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
          (fderiv ℝ S x (EuclideanSpace.single j 1) : ℂ))
          (Complex.ofRealCLM.comp (ev_j.comp (fderiv ℝ (fderiv ℝ S) q))) q :=
        Complex.ofRealCLM.hasFDerivAt.comp q (ev_j.hasFDerivAt.comp q hdS2.hasFDerivAt)
      have hd2 := hd2_real.const_mul Complex.I
      have hd_sum : HasFDerivAt (pj ∘ gradientLagrangianGraph S) _ q := hd1.fun_add hd2
      have heq := DFunLike.congr_fun (hpj.unique hd_sum) v
      simpa [pj, ev_j] using heq
    have hsymm := ContDiffAt.isSymmSndFDerivAt (n := 2) ((hS.contDiffAt (x := q)).of_le (by simp))
      (by norm_num)
    have hexpand : ∀ (x : EuclideanSpace ℝ (Fin n)),
        x = ∑ j : Fin n, x.ofLp j • EuclideanSpace.single j 1 := fun x ↦ by
      ext k
      simp [Pi.single_apply]
    let u' : EuclideanSpace ℝ (Fin n) := NormedSpace.fromTangentSpace q u
    let w' : EuclideanSpace ℝ (Fin n) := NormedSpace.fromTangentSpace q w
    have hhess_u_w : ∑ j : Fin n, u'.ofLp j *
        (fderiv ℝ (fderiv ℝ S) q w') (EuclideanSpace.single j 1) =
        (fderiv ℝ (fderiv ℝ S) q w') u' := by
      conv_rhs => rw [hexpand u']
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hhess_w_u : ∑ j : Fin n, w'.ofLp j *
        (fderiv ℝ (fderiv ℝ S) q u') (EuclideanSpace.single j 1) =
        (fderiv ℝ (fderiv ℝ S) q u') w' := by
      conv_rhs => rw [hexpand w']
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    change (SymplecticForm.ofComplexInner (EuclideanSpace ℂ (Fin n)))
      (fderiv ℝ (gradientLagrangianGraph S) q u') (fderiv ℝ (gradientLagrangianGraph S) q w') = 0
    rw [SymplecticForm.ofComplexInner_apply, PiLp.inner_apply, Complex.im_sum]
    have hsymm_eq : (fderiv ℝ (fderiv ℝ S) q u') w' = (fderiv ℝ (fderiv ℝ S) q w') u' :=
      hsymm.eq u' w'
    have hvanish : ∀ j : Fin n,
        (inner ℂ ((fderiv ℝ (gradientLagrangianGraph S) q u').ofLp j)
          ((fderiv ℝ (gradientLagrangianGraph S) q w').ofLp j)).im =
        u'.ofLp j * (fderiv ℝ (fderiv ℝ S) q w') (EuclideanSpace.single j 1) -
          w'.ofLp j * (fderiv ℝ (fderiv ℝ S) q u') (EuclideanSpace.single j 1) := fun j ↦ by
      rw [RCLike.inner_apply', hcoord_d u' j, hcoord_d w' j]
      simp [Complex.mul_im]
      ring
    simp_rw [hvanish, Finset.sum_sub_distrib, hhess_u_w, hhess_w_u, hsymm_eq, sub_self]
  refine hiso.isLagrangianMap_of_finrank (himm.mfderiv_injective (by simp)) ?_
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have hfc := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hfc
  exact hfc

/-- **Every loop in an exact gradient Lagrangian graph $q \mapsto q + i\,\nabla S(q)$ has Maslov
index $0$.** -/
theorem lagrangianMaslovIndex_gradientLagrangianGraph_eq_zero {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiff ℝ ∞ S)
    {L₀ : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hL₀ : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) Complex.I).restrictScalars ℝ) L₀)
    {q₀ : EuclideanSpace ℝ (Fin n)} (γ : Path q₀ q₀) :
    lagrangianMaslovIndex hL₀
      (isLagrangianEmbedding_gradientLagrangianGraph hS).isImmersion.contMDiff
      ((isLagrangianEmbedding_gradientLagrangianGraph hS).isImmersion.mfderiv_injective (by simp))
      (isLagrangianEmbedding_gradientLagrangianGraph hS).isLagrangianMap γ = 0 := by
  let F : C(I × I, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) • q₀ + (p.1 : ℝ) • γ p.2, by fun_prop⟩
  have hhom := lagrangianMaslovIndex_eq_of_homotopy hL₀
    (isLagrangianEmbedding_gradientLagrangianGraph hS).isImmersion.contMDiff
    ((isLagrangianEmbedding_gradientLagrangianGraph hS).isImmersion.mfderiv_injective (by simp))
    (isLagrangianEmbedding_gradientLagrangianGraph hS).isLagrangianMap
    (Path.refl q₀) γ F (fun t ↦ by simp [F]) (fun t ↦ by simp [F]) (fun s ↦ by simp [F])
  rw [← hhom, lagrangianMaslovIndex_refl]

/-! ### 4. Unit circle witness ($\mu_{\mathbb{S}^1} = 2$) -/

section UnitCircleWitness

attribute [local instance] finrank_real_complex_fact'

/-- The real line $\mathbb{R} \subseteq \mathbb{C}$ is maximal totally real in $\mathbb{C}$. -/
theorem isMaximalTotallyReal_realSpanOne :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ)
      (Submodule.span ℝ {(1 : ℂ)}) := by
  have hlag : (SymplecticForm.ofComplexInner ℂ).IsLagrangian (Submodule.span ℝ {(1 : ℂ)}) := by
    have hiso : (SymplecticForm.ofComplexInner ℂ).IsIsotropic (Submodule.span ℝ {(1 : ℂ)}) := by
      rw [SymplecticForm.isIsotropic_iff]
      intro u hu w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp [SymplecticForm.ofComplexInner_apply]
    refine hiso.isLagrangian_of_finrank ?_
    rw [finrank_span_singleton one_ne_zero, Complex.finrank_real_complex]
  exact hlag.isMaximalTotallyReal_ofComplexInner

/-- The standard inclusion $\mathbb{S}^1 \hookrightarrow \mathbb{C}$ of the unit circle into the
complex line. -/
def unitCircleComplex (z : Circle) : ℂ :=
  (z : ℂ)

/-- Definitional formula for `Symplectic.unitCircleComplex`. -/
theorem unitCircleComplex_def : unitCircleComplex = fun z : Circle ↦ (z : ℂ) := rfl

/-- Pointwise evaluation of `Symplectic.unitCircleComplex`. -/
@[simp, grind =]
theorem unitCircleComplex_apply (z : Circle) : unitCircleComplex z = (z : ℂ) := rfl

/-- Smoothness of the unit circle inclusion $\mathbb{S}^1 \hookrightarrow \mathbb{C}$. -/
theorem contMDiff_unitCircleComplex {m : ℕ∞ω} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) m unitCircleComplex :=
  contMDiff_coe_sphere

private theorem hasDerivAt_unitCircleComplex_comp_exp (θ : ℝ) :
    HasDerivAt (unitCircleComplex ∘ Circle.exp)
      (Complex.I * Complex.exp (θ * Complex.I)) θ := by
  have h : unitCircleComplex ∘ Circle.exp =
      fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) := funext fun s ↦ Circle.coe_exp s
  rw [h]
  have hd := Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)
  have hm : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  exact (hd.comp θ hm).congr_deriv (by ring)

/-- Every differential of the unit circle inclusion $\mathbb{S}^1 \hookrightarrow \mathbb{C}$ is
injective. -/
theorem injective_mfderiv_unitCircleComplex (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) unitCircleComplex z) := by
  have hz : Circle.exp (Complex.arg z) = z := by
    apply Circle.ext
    have hnorm := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hnorm
    exact (Circle.coe_exp (Complex.arg z)).trans hnorm
  rw [← hz]
  refine TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero
    ((contMDiff_unitCircleComplex (m := 1)).mdifferentiableAt one_ne_zero) ?_
  rw [(hasDerivAt_unitCircleComplex_comp_exp (Complex.arg z)).deriv]
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

/-- **The unit circle inclusion $\mathbb{S}^1 \hookrightarrow \mathbb{C}$ is a smooth Lagrangian
embedding.** -/
theorem isLagrangianEmbedding_unitCircleComplex :
    (SymplecticForm.ofComplexInner ℂ).isNondegenerate_constSmooth.IsLagrangianEmbedding (𝓡 1)
      unitCircleComplex := by
  have himm : IsImmersion (𝓡 1) 𝓘(ℝ, ℂ) ∞ unitCircleComplex :=
    contMDiff_unitCircleComplex.isImmersion_of_injective_mfderiv (by simp)
      injective_mfderiv_unitCircleComplex
  have hemb : Topology.IsEmbedding unitCircleComplex :=
    (contMDiff_unitCircleComplex (m := ∞).continuous.isClosedEmbedding
      Circle.coe_injective).isEmbedding
  have hse : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ unitCircleComplex := ⟨himm, hemb⟩
  rw [(SymplecticForm.ofComplexInner ℂ).isNondegenerate_constSmooth
    |>.isLagrangianEmbedding_iff_of_isSmoothEmbedding hse]
  have hiso : (SymplecticForm.ofComplexInner ℂ).isNondegenerate_constSmooth.IsIsotropicMap (𝓡 1)
      unitCircleComplex := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
    intro z u w
    have hdim1 : finrank ℝ (TangentSpace (𝓡 1) z) = 1 := by
      rw [finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin]
    obtain ⟨v₀, _, hsp⟩ := finrank_eq_one_iff'.mp hdim1
    obtain ⟨a, rfl⟩ := hsp u
    obtain ⟨b, rfl⟩ := hsp w
    let ξ := mvfderiv (𝓡 1) unitCircleComplex z v₀
    rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq, map_smul, map_smul,
      SymplecticForm.ofComplexInner_apply, RCLike.inner_apply', Complex.real_smul,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hmul : (a : ℂ) * (starRingEnd ℂ) ξ * ((b : ℂ) * ξ) =
        ((a * b : ℝ) : ℂ) * ((starRingEnd ℂ) ξ * ξ) := by push_cast; ring
    rw [hmul, Complex.conj_mul']
    have hreal : ((a * b : ℝ) : ℂ) * ((‖ξ‖ : ℂ) ^ 2) =
        ((a * b * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  refine hiso.isLagrangianMap_of_finrank injective_mfderiv_unitCircleComplex ?_
  rw [finrank_euclideanSpace, Fintype.card_fin, Complex.finrank_real_complex]

/-- **Circle Maslov witness ($\mu_{\mathbb{S}^1} = 2$).**
Along the positive generator `Circle.expLoop` ($t \mapsto e^{2\pi i t}$) of the unit circle
$\mathbb{S}^1 \subset \mathbb{C}$, the manifold Maslov index equals $2$. -/
theorem lagrangianMaslovIndex_unitCircleComplex_expLoop :
    lagrangianMaslovIndex isMaximalTotallyReal_realSpanOne
      (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
      isLagrangianEmbedding_unitCircleComplex.isLagrangianMap Circle.expLoop = 2 := by
  have hphase_exp : ∀ θ : ℝ,
      (lagrangianGaussPhaseMap isMaximalTotallyReal_realSpanOne
        (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
        isLagrangianEmbedding_unitCircleComplex.isLagrangianMap (Circle.exp θ) : ℂ) =
      -Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    intro θ
    let z_θ := Complex.I * Complex.exp (θ * Complex.I)
    have hz_ne : z_θ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    have hrange : LinearMap.range
        (mvfderiv (𝓡 1) unitCircleComplex (Circle.exp θ)).toLinearMap =
        (Submodule.span ℝ {(1 : ℂ)}).map
          (((LinearEquiv.smulOfNeZero ℂ ℂ z_θ hz_ne) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) := by
      have hr_mv := Submodule.map_mvfderiv_eq_map_mfderiv
        (⊤ : Submodule ℝ (TangentSpace (𝓡 1) (Circle.exp θ))) unitCircleComplex
      rw [Submodule.map_top, Submodule.map_top] at hr_mv
      have hr_mf := (TauCeti.deriv_comp_circleExp_ne_zero_and_range_mfderiv
        (injective_mfderiv_unitCircleComplex (Circle.exp θ))).2
      rw [hr_mv, hr_mf, (hasDerivAt_unitCircleComplex_comp_exp θ).deriv, Submodule.map_span,
        image_singleton]
      ext w
      simp [z_θ, Submodule.mem_span_singleton]
    rw [coe_lagrangianGaussPhaseMap_apply,
      isMaximalTotallyReal_realSpanOne.maslovPhase_congr _
        (isMaximalTotallyReal_realSpanOne.map_linearEquiv
          (LinearEquiv.smulOfNeZero ℂ ℂ z_θ hz_ne)) hrange,
      isMaximalTotallyReal_realSpanOne.maslovPhase_map_lsmul hz_ne, Module.finrank_self, pow_one]
    simp only [z_θ, map_mul, Complex.conj_I, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rw [show (θ : ℂ) * -Complex.I = -(θ * Complex.I) by ring, Complex.exp_neg]
    field_simp [Complex.I_ne_zero, Complex.exp_ne_zero (θ * Complex.I)]
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [lagrangianMaslovIndex_def]
  let γ_phase := Circle.expLoop.map (lagrangianGaussPhaseMap isMaximalTotallyReal_realSpanOne
    (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
    isLagrangianEmbedding_unitCircleComplex.isLagrangianMap).continuous
  refine Circle.degree_eq_of_sub_eq γ_phase
    (θ := fun t : I ↦ Real.pi + 4 * Real.pi * (t : ℝ)) (by fun_prop) (fun t ↦ ?_) (n := 2)
    (by simp; ring)
  apply Circle.ext
  rw [Circle.coe_exp]
  have hγ : (γ_phase t : ℂ) = (lagrangianGaussPhaseMap isMaximalTotallyReal_realSpanOne
      (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
      isLagrangianEmbedding_unitCircleComplex.isLagrangianMap
      (Circle.exp (2 * Real.pi * (t : ℝ))) : ℂ) := by
    change (lagrangianGaussPhaseMap isMaximalTotallyReal_realSpanOne
      (contMDiff_unitCircleComplex (m := ∞)) injective_mfderiv_unitCircleComplex
      isLagrangianEmbedding_unitCircleComplex.isLagrangianMap
      (Circle.expLoop t) : ℂ) = _
    rw [Circle.expLoop_apply]
  rw [hγ, hphase_exp (2 * Real.pi * (t : ℝ))]
  have hexp_pi : Complex.exp (((Real.pi + 4 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Real.pi * Complex.I) *
        Complex.exp ((2 * (2 * Real.pi * (t : ℝ)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_pi, Complex.exp_pi_mul_I, neg_one_mul]

end UnitCircleWitness

end Symplectic
