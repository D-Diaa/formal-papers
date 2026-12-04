module

public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Probability.StochasticControl.LinearSDEVariation
public import PaperLib.Probability.StochasticControl.RiccatiODE

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Horizon Stochastic Linear-Quadratic Optimal Control and Normal Exponential Contraction

This module establishes the finite-horizon stochastic linear-quadratic (LQ) completion-of-squares
identity and optimal feedback synthesis for linear Itô stochastic differential equations driven by
cross-orthogonal Brownian motions, together with the spectral contraction bound for normal real
matrices, under standard Lean axioms:

1. **Normal-matrix exponential contraction (`Matrix`)**:
   - `Matrix.l2_opNorm_exp_smul_le_of_normal`: if `H : Matrix n n ℝ` is normal (`H * Hᵀ = Hᵀ * H`)
     and every eigenvalue `μ ∈ spectrum ℂ (H.map Complex.ofRealHom)` satisfies `μ.re ≤ -k`, then
     `‖NormedSpace.exp (t • H)‖ ≤ Real.exp (-k * t)` for all `t ≥ 0`.
2. **Finite-horizon stochastic LQ optimality (`ProbabilityTheory`)**:
   - `ProbabilityTheory.stochasticLQCost` and `ProbabilityTheory.stochasticLQCost_def`: expected
     quadratic running and terminal cost functional on `[0, T]`.
   - `ProbabilityTheory.stochasticLQ_completion_of_squares`: exact completion-of-squares identity
     in terms of `Matrix.backwardRiccati` and feedback gain `K_ric s = (R s)⁻¹ * (B s)ᵀ * P s`.
   - `ProbabilityTheory.le_stochasticLQCost`: universal lower bound on all admissible controls.
   - `ProbabilityTheory.isLinearItoProcessOn_lqOptimal` and
     `ProbabilityTheory.stochasticLQCost_lqOptimal_le`: closed-loop admissibility via
     `ProbabilityTheory.linearItoVariation` and global optimality of the Riccati feedback law
     `U_opt s ω = - (K_ric (s : ℝ) *ᵥ X_opt s ω)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Normal-Matrix Exponential Contraction -/

namespace Matrix

/-- **Spectral exponential contraction for normal real matrices**: if `H : Matrix n n ℝ` is normal
(`H * Hᵀ = Hᵀ * H`) and all complex eigenvalues `μ ∈ spectrum ℂ (H.map Complex.ofRealHom)` satisfy
`μ.re ≤ -k`, then `‖NormedSpace.exp (t • H)‖ ≤ Real.exp (-k * t)` for every `t ≥ 0`. -/
theorem l2_opNorm_exp_smul_le_of_normal {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hnorm : H * Hᵀ = Hᵀ * H) {k : ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (H.map Complex.ofRealHom), μ.re ≤ -k)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • H)‖ ≤ Real.exp (-k * t) := by
  rcases isEmpty_or_nonempty n with _ | hne
  · have hexp0 : NormedSpace.exp (t • H) = 0 := Subsingleton.elim _ _
    rw [hexp0, norm_zero]
    exact (Real.exp_pos _).le
  have hreac : H.reactivity ≤ -k := by
    rw [← Matrix.reactivity_toComplex, Matrix.reactivity_complex_eq_sSup_eigenvalues_hermitianPart]
    let A : Matrix n n ℂ := H.toComplex
    let S : Matrix n n ℂ := A.hermitianPart
    let hS := Matrix.isHermitian_hermitianPart A
    have hA_eq : A = H.map Complex.ofRealHom := by
      ext i j; simp [A, Matrix.toComplex_real]
    have hAc_eq : Aᴴ = (Hᵀ).toComplex := by
      rw [← Matrix.toComplex_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hA_normal : A * Aᴴ = Aᴴ * A := by
      dsimp only [A]
      rw [hAc_eq, ← Matrix.toComplex_mul, hnorm, Matrix.toComplex_mul]
    have hAS : A * S = S * A := by
      dsimp only [S]
      rw [Matrix.hermitianPart_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.add_mul, hA_normal]
    have hne_range : (Set.range hS.eigenvalues).Nonempty := ⟨_, Set.mem_range_self hne.some⟩
    refine csSup_le hne_range ?_
    rintro μ ⟨i, rfl⟩
    let μr : ℝ := hS.eigenvalues i
    let fA : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let fS : Module.End ℂ (EuclideanSpace ℂ n) := S.toEuclideanLin
    let V : Submodule ℂ (EuclideanSpace ℂ n) := LinearMap.ker (fS - (μr : ℂ) • LinearMap.id)
    have hV_nontriv : Nontrivial V := by
      let v₀ : EuclideanSpace ℂ n := hS.eigenvectorBasis i
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have h1 : ‖v₀‖ = 1 := hS.eigenvectorBasis.orthonormal.norm_eq_one i
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      have hv₀_mem : v₀ ∈ V := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        have hmul := hS.mulVec_eigenvectorBasis i
        ext j
        change (S *ᵥ v₀.ofLp) j = ((μr : ℂ) • v₀.ofLp) j
        simpa [μr, RCLike.real_smul_eq_coe_smul] using congrFun hmul j
      exact ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
    have hcomm : ∀ x : EuclideanSpace ℂ n, fA (fS x) = fS (fA x) := fun x ↦ by
      ext j
      dsimp only [fA, fS]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hAS]
    have hfA_pres : ∀ x ∈ V, fA x ∈ V := fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hx ⊢
      calc fS (fA x) = fA (fS x) := (hcomm x).symm
        _ = fA ((μr : ℂ) • x) := by rw [hx]
        _ = (μr : ℂ) • fA x := fA.map_smul (μr : ℂ) x
    let fA_V : Module.End ℂ V := fA.restrict hfA_pres
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fA_V
    obtain ⟨w, hw_eig, hw_ne⟩ := hlam.exists_hasEigenvector
    let x : EuclideanSpace ℂ n := w.1
    have hx_ne : x ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
    have hx_A : fA x = lam • x := by
      have hw' : fA_V w = lam • w := Module.End.mem_eigenspace_iff.mp hw_eig
      exact congrArg Subtype.val hw'
    have hx_S : fS x = (μr : ℂ) • x := by
      have hx_mem := w.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hx_mem
      exact hx_mem
    have hinner := Matrix.inner_hermitianPart_eq_re A x
    have hxx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    have hxx_eq : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hre_eq : μr * ‖x‖ ^ 2 = lam.re * ‖x‖ ^ 2 := by
      have h1 : ⟪x, fS x⟫_ℂ = ((μr * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪x, S.toEuclideanLin x⟫_ℂ = _
        rw [hx_S, inner_smul_right, hxx_eq, ← Complex.ofReal_mul]
      have h2 : ((⟪x, fA x⟫_ℂ).re : ℂ) = ((lam.re * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        change ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) = _
        rw [hx_A, inner_smul_right, hxx_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      have h3 : (((μr * ‖x‖ ^ 2 : ℝ) : ℂ)) = ((lam.re * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← h1, ← h2]; exact hinner
      exact Complex.ofReal_injective h3
    have hμ_eq : μr = lam.re := mul_right_cancel₀ hxx_pos.ne' hre_eq
    have hlam_mem : lam ∈ spectrum ℂ (H.map Complex.ofRealHom) := by
      rw [← hA_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      refine Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨x.ofLp, fun h0 ↦ hx_ne (by ext j; exact congrFun h0 j), ?_⟩
      ext j
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, sub_eq_zero]
      have hx_Aj := congrArg (fun v : EuclideanSpace ℂ n ↦ v.ofLp j) hx_A
      simpa [fA, Matrix.toLpLin_apply, mul_comm] using hx_Aj.symm
    change μr ≤ -k
    rw [hμ_eq]
    exact hspec lam hlam_mem
  refine (Matrix.l2_opNorm_exp_le_exp_smul_reactivity H ht).trans ?_
  rw [Real.exp_le_exp]
  calc t * H.reactivity ≤ t * (-k) := mul_le_mul_of_nonneg_left hreac ht
    _ = -k * t := by ring

end Matrix

/-! ### 2. Finite-Horizon Stochastic LQ Cost, Completion of Squares, and Optimal Feedback -/

namespace ProbabilityTheory

section CostDefinition

variable {Ω n m : Type*} {mΩ : MeasurableSpace Ω}

/-- **Finite-horizon stochastic linear-quadratic cost functional**:
$$J(X, U) = \mathbb{E}\Bigl[\int_{(0, T]} \bigl(X_s^\top Q(s) X_s
+ U_s^\top R(s) U_s\bigr)\,ds\Bigr] + \mathbb{E}[X_T^\top G X_T].$$ -/
def stochasticLQCost [Fintype n] [Fintype m] (P : Measure Ω) (T : ℝ≥0)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ)
    (X : ℝ≥0 → Ω → (n → ℝ)) (U : ℝ≥0 → Ω → (m → ℝ)) : ℝ :=
  (∫ ω, (∫ s in Set.Ioc 0 T,
    (X s ω ⬝ᵥ (Q (s : ℝ) *ᵥ X s ω) + U s ω ⬝ᵥ (R (s : ℝ) *ᵥ U s ω)) ∂nnvolume) ∂P) +
    ∫ ω, X T ω ⬝ᵥ (G *ᵥ X T ω) ∂P

/-- Definitional unfolding of `ProbabilityTheory.stochasticLQCost`. -/
theorem stochasticLQCost_def [Fintype n] [Fintype m] (P : Measure Ω) (T : ℝ≥0)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ)
    (X : ℝ≥0 → Ω → (n → ℝ)) (U : ℝ≥0 → Ω → (m → ℝ)) :
    stochasticLQCost P T Q R G X U =
      (∫ ω, (∫ s in Set.Ioc 0 T,
        (X s ω ⬝ᵥ (Q (s : ℝ) *ᵥ X s ω) + U s ω ⬝ᵥ (R (s : ℝ) *ᵥ U s ω)) ∂nnvolume) ∂P) +
        ∫ ω, X T ω ⬝ᵥ (G *ᵥ X T ω) ∂P := by
  rfl

end CostDefinition

section PrivateLQHelpers

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma comap_Ioc_eq_timeMeasure (S : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (S : ℝ))) = timeMeasure S := by
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]

private lemma timeMeasure_eq_nnvolume_restrict_local (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma nnvolume_map_coe_Ioc (a b : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b =
      ((↑) : ℝ≥0 → ℝ) ⁻¹' (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) := by
    ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [hpre, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc),
    TauCeti.map_coe_nnvolume, Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, a.coe_nonneg.trans h2.le⟩⟩

private lemma intervalIntegral_toNNReal_eq_setIntegral_Ioc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → E) :
    ∫ s in (a : ℝ)..(b : ℝ), g s = ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    ← nnvolume_map_coe_Ioc a b, hemb.integral_map]

private lemma ae_nnvolume_Ioc_of_ae_Icc {T : ℝ≥0} {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)), p u) :
    ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T), p (s : ℝ) := by
  have hvol : volume ({u : ℝ | ¬p u} ∩ Set.Icc (0 : ℝ) (T : ℝ)) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hp
  have hsub : (((↑) : ℝ≥0 → ℝ) '' ({s : ℝ≥0 | ¬p (s : ℝ)} ∩ Set.Ioc 0 T)) ⊆
      {u : ℝ | ¬p u} ∩ Set.Icc (0 : ℝ) (T : ℝ) := by
    rintro _ ⟨s, ⟨hs, hsT⟩, rfl⟩
    exact ⟨hs, s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.2⟩
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T)),
    TauCeti.nnvolume_apply]
  exact measure_mono_null hsub hvol

private lemma aestronglyMeasurable_of_indicator_Icc {E : Type*} [TopologicalSpace E] [Zero E]
    {a b : ℝ} {g : ℝ → E} (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact Set.indicator_of_mem hu g

private lemma aestronglyMeasurable_coe_nnvolume_Ioc {E : Type*} [TopologicalSpace E]
    {T : ℝ≥0} {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 (T : ℝ)))) :
    AEStronglyMeasurable (fun s : ℝ≥0 ↦ f (s : ℝ)) (nnvolume.restrict (Set.Ioc 0 T)) := by
  have hle : volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) ≤ volume.restrict (Set.Icc 0 (T : ℝ)) :=
    Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
  have hf' : AEStronglyMeasurable f ((nnvolume.restrict (Set.Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ)) := by
    rw [nnvolume_map_coe_Ioc, NNReal.coe_zero]
    exact hf.mono_measure hle
  exact hf'.comp_measurable NNReal.continuous_coe.measurable

private lemma aestronglyMeasurable_fst_prod_of_Icc {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} {T : ℝ≥0} {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 (T : ℝ)))) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ)) ((timeMeasure T).prod P) := by
  have hf_t : AEStronglyMeasurable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := by
    rw [timeMeasure_eq_nnvolume_restrict_local]
    exact aestronglyMeasurable_coe_nnvolume_Ioc hf
  exact hf_t.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := P))

private lemma integrableOn_nnvolume_of_bdd_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} {f : ℝ → E} {K : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hK : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖f u‖ ≤ K) :
    IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Set.Ioc 0 T) nnvolume := by
  have hfin : nnvolume (Set.Ioc (0 : ℝ≥0) T) < ∞ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top
  refine Integrable.mono' (integrableOn_const (C := max K 0) hfin.ne)
    (aestronglyMeasurable_coe_nnvolume_Ioc hf) ?_
  filter_upwards [ae_nnvolume_Ioc_of_ae_Icc hK] with s hs
  exact hs.trans (le_max_left K 0)

private lemma coercive_inv_props_local {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {c : ℝ} (hM_symm : M.IsSymm) (hc : 0 < c)
    (hcoerc : (M - c • 1).PosSemidef) :
    M.PosDef ∧ IsUnit M ∧ (M⁻¹).PosDef ∧ (M⁻¹).IsSymm ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have hM_pd : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · have hsub := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcoerc).2 x
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
      have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_self_star_pos_iff.mpr hx
      rw [star_trivial] at hxx ⊢; nlinarith
  have hM_unit : IsUnit M := hM_pd.isUnit
  have hMinv_pd : (M⁻¹).PosDef := hM_pd.inv
  have hMinv_symm : (M⁻¹).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hMinv_pd.isHermitian
  have hnorm : ‖M⁻¹‖ ≤ c⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
    let y : EuclideanSpace ℝ m := Matrix.toEuclideanCLM (𝕜 := ℝ) (M⁻¹) x
    have hy_mul : M *ᵥ y.ofLp = x.ofLp := by
      have hinv : M * M⁻¹ = 1 :=
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
      dsimp only [y]
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv,
        Matrix.one_mulVec]
    have hcoerc_y := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcoerc).2 y.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hy_mul] at hcoerc_y
    have hyy : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hyx : y.ofLp ⬝ᵥ x.ofLp = ⟪x, y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    rw [hyy, hyx] at hcoerc_y
    have hle : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · rw [← hy0]; positivity
    · have h1 : c * ‖y‖ ≤ ‖x‖ := by nlinarith [hy_pos]
      calc ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  exact ⟨hM_pd, hM_unit, hMinv_pd, hMinv_symm, hnorm⟩

private lemma stronglyMeasurable_indicator_inv {m : Type*} [Fintype m] [DecidableEq m]
    {a b : ℝ} {R : ℝ → Matrix m m ℝ}
    (hR : StronglyMeasurable ((Set.Icc a b).indicator R)) :
    StronglyMeasurable ((Set.Icc a b).indicator fun s ↦ (R s)⁻¹) := by
  have heq : ((Set.Icc a b).indicator fun s ↦ (R s)⁻¹) =
      fun s ↦ (((Set.Icc a b).indicator R s).det)⁻¹ •
        Matrix.adjugate ((Set.Icc a b).indicator R s) := by
    ext s i j
    by_cases hs : s ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, Matrix.zero_apply]
      have : Nonempty m := ⟨i⟩
      simp [Matrix.det_zero]
  rw [heq]
  have hdet : StronglyMeasurable (fun s ↦ (((Set.Icc a b).indicator R s).det)⁻¹) :=
    (measurable_inv.comp
      ((continuous_id.matrix_det).measurable.comp hR.measurable)).stronglyMeasurable
  have hadj : StronglyMeasurable (fun s ↦ Matrix.adjugate ((Set.Icc a b).indicator R s)) :=
    (continuous_id.matrix_adjugate).comp_stronglyMeasurable hR
  exact hdet.smul hadj

private lemma stronglyMeasurable_indicator_matrix_mul {p q r : Type*} [Fintype q]
    {a b : ℝ} {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ}
    (hF : StronglyMeasurable ((Set.Icc a b).indicator F))
    (hG : StronglyMeasurable ((Set.Icc a b).indicator G)) :
    StronglyMeasurable ((Set.Icc a b).indicator fun s ↦ F s * G s) := by
  have hmul : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 * P.2 :=
    continuous_pi fun i ↦ continuous_pi fun k ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 i j).mul
          (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.2 j k)
  have heq : ((Set.Icc a b).indicator fun s ↦ F s * G s) =
      fun s ↦ (Set.Icc a b).indicator F s * (Set.Icc a b).indicator G s := by
    ext s i k
    by_cases hs : s ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs,
        Matrix.zero_mul]
  rw [heq]
  exact hmul.comp_stronglyMeasurable (hF.prodMk hG)

private lemma aestronglyMeasurable_matrix_mul {α p q r : Type*} [MeasurableSpace α]
    {μ : Measure α} [Fintype q] {F : α → Matrix p q ℝ} {G : α → Matrix q r ℝ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x ↦ F x * G x) μ := by
  have hmul : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 * P.2 :=
    continuous_pi fun i ↦ continuous_pi fun k ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 i j).mul
          (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.2 j k)
  exact hmul.comp_aestronglyMeasurable (hF.prodMk hG)

private lemma aestronglyMeasurable_matrix_inv {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] [DecidableEq m] {R : α → Matrix m m ℝ} (hR : AEStronglyMeasurable R μ) :
    AEStronglyMeasurable (fun x ↦ (R x)⁻¹) μ := by
  have hfun : (fun x ↦ (R x)⁻¹) = fun x ↦ ((R x).det)⁻¹ • Matrix.adjugate (R x) := by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  have hdet : AEStronglyMeasurable (fun x ↦ ((R x).det)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable
      ((continuous_id.matrix_det).comp_aestronglyMeasurable hR).aemeasurable).aestronglyMeasurable
  exact hdet.smul ((continuous_id.matrix_adjugate).comp_aestronglyMeasurable hR)

private lemma isPredictableL2ProcessOn_memLp_coord {Ω r : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {Z : ℝ≥0 → Ω → (r → ℝ)}
    (hZ : IsPredictableL2ProcessOn ℱ P T Z) (k : r) :
    MemLp (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 k) 2 ((timeMeasure T).prod P) := by
  have hmem : MemLp (Function.uncurry fun t ω ↦ if t ≤ T then Z t ω k else 0) 2
      ((timeMeasure T).prod P) := by
    rw [← comap_Ioc_eq_timeMeasure T]
    exact (isPredictableL2ProcessOn_iff.mp hZ k).memLp T
  refine hmem.ae_eq ?_
  have hae : ∀ᵐ s ∂timeMeasure T, s ∈ Set.Ioc 0 T := by
    rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_restrict_mem measurableSet_Ioc
  have hae_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T :=
    (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae hae
  filter_upwards [hae_prod] with ⟨s, ω⟩ hs
  exact ite_left hs.2 _ _

private lemma integrable_bilinForm_prod {Ω r₁ r₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {P : Measure Ω}
    {T : ℝ≥0} {Z₁ : ℝ≥0 → Ω → (r₁ → ℝ)} {Z₂ : ℝ≥0 → Ω → (r₂ → ℝ)}
    (hZ₁ : ∀ i : r₁, MemLp (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 i) 2 ((timeMeasure T).prod P))
    (hZ₂ : ∀ j : r₂, MemLp (fun p : ℝ≥0 × Ω ↦ Z₂ p.1 p.2 j) 2 ((timeMeasure T).prod P))
    {M : ℝ → Matrix r₁ r₂ ℝ} {KM : ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hKM : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖M s‖ ≤ KM) :
    Integrable (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 ⬝ᵥ (M (p.1 : ℝ) *ᵥ Z₂ p.1 p.2))
      ((timeMeasure T).prod P) := by
  have heq : (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 ⬝ᵥ (M (p.1 : ℝ) *ᵥ Z₂ p.1 p.2)) =
      fun p ↦ ∑ i : r₁, ∑ j : r₂, (Z₁ p.1 p.2 i * Z₂ p.1 p.2 j) * M (p.1 : ℝ) i j := by
    ext p
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hM_prod := aestronglyMeasurable_fst_prod_of_Icc (P := P) hM
  have hKM_t : ∀ᵐ s : ℝ≥0 ∂timeMeasure T, ‖M (s : ℝ)‖ ≤ KM := by
    rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_nnvolume_Ioc_of_ae_Icc hKM
  have hKM_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖M (p.1 : ℝ)‖ ≤ KM :=
    (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae hKM_t
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hMij : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M (p.1 : ℝ) i j) ((timeMeasure T).prod P) :=
    (by fun_prop : Continuous fun A : Matrix r₁ r₂ ℝ ↦ A i j).comp_aestronglyMeasurable hM_prod
  have hZZ : Integrable (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 i * Z₂ p.1 p.2 j)
      ((timeMeasure T).prod P) :=
    (hZ₁ i).integrable_mul (hZ₂ j)
  refine (hZZ.bdd_mul (c := max KM 0) hMij ?_).congr (.of_forall fun p ↦ mul_comm _ _)
  filter_upwards [hKM_ae] with p hp
  exact (Matrix.norm_apply_le_l2_opNorm (M (p.1 : ℝ)) i j).trans (hp.trans (le_max_left KM 0))

private lemma memLp_nnvolume_of_brownianIntegrable_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {g : ℝ → ℝ} (hg : BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then g (s : ℝ) else 0)) :
    MemLp (fun s : ℝ≥0 ↦ g (s : ℝ)) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ T then g (s : ℝ) else 0
  have hH_mem : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
    rw [← comap_Ioc_eq_timeMeasure T]
    exact hg.memLp T
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    have hemp : IsEmpty Ω := not_nonempty_iff.mp h
    have h0 : P Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty]
    have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  have hH_sm : StronglyMeasurable (fun s : ℝ≥0 ↦ H s ω₀) :=
    (hg.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω₀)))
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (Function.uncurry H p) ^ 2)
      ((timeMeasure T).prod P) := hH_mem.integrable_sq
  have hsq_t : Integrable (fun s : ℝ≥0 ↦ (H s ω₀) ^ 2) (timeMeasure T) := by
    have h1 := hsq_prod.integral_prod_left
    refine h1.congr (.of_forall fun s ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [integral_const ((if s ≤ T then g (s : ℝ) else 0) ^ 2), probReal_univ, one_smul]
  have hmem_cut : MemLp (fun s : ℝ≥0 ↦ H s ω₀) 2 (timeMeasure T) :=
    (memLp_two_iff_integrable_sq hH_sm.aestronglyMeasurable).mpr hsq_t
  rw [timeMeasure_eq_nnvolume_restrict_local] at hmem_cut
  refine hmem_cut.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ite_left hs.2 _ _

private lemma memLp_mulVec_of_bdd_Icc {Ω r₁ r₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {P : Measure Ω} {T : ℝ≥0}
    {M : ℝ → Matrix r₁ r₂ ℝ} {KM : ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hKM : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖M u‖ ≤ KM)
    {Z : ℝ≥0 → Ω → (r₂ → ℝ)}
    (hZ : ∀ j : r₂, MemLp (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 j) 2 ((timeMeasure T).prod P)) :
    ∀ i : r₁,
      MemLp (fun p : ℝ≥0 × Ω ↦ (M (p.1 : ℝ) *ᵥ Z p.1 p.2) i) 2 ((timeMeasure T).prod P) := by
  intro i
  have hM_prod := aestronglyMeasurable_fst_prod_of_Icc (P := P) hM
  have hKM_t : ∀ᵐ s : ℝ≥0 ∂timeMeasure T, ‖M (s : ℝ)‖ ≤ KM := by
    rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_nnvolume_Ioc_of_ae_Icc hKM
  have hKM_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖M (p.1 : ℝ)‖ ≤ KM :=
    (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae hKM_t
  have hsum : (fun p : ℝ≥0 × Ω ↦ (M (p.1 : ℝ) *ᵥ Z p.1 p.2) i) =
      fun p ↦ ∑ j : r₂, M (p.1 : ℝ) i j * Z p.1 p.2 j := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have hMij : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M (p.1 : ℝ) i j) ((timeMeasure T).prod P) :=
    (by fun_prop : Continuous fun A : Matrix r₁ r₂ ℝ ↦ A i j).comp_aestronglyMeasurable hM_prod
  refine ((hZ j).const_mul (max KM 0)).mono
    (hMij.mul (hZ j).aestronglyMeasurable) ?_
  filter_upwards [hKM_ae] with p hp
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right KM 0)]
  exact mul_le_mul_of_nonneg_right
    ((Matrix.norm_apply_le_l2_opNorm (M (p.1 : ℝ)) i j).trans (hp.trans (le_max_left KM 0)))
    (norm_nonneg _)

private lemma trace_transpose_mul_mul_eq_sum {n ι : Type*} [Fintype n] [Fintype ι]
    (S : Matrix n ι ℝ) (P : Matrix n n ℝ) :
    (Sᵀ * P * S).trace = ∑ i : n, ∑ j : n, P i j * ∑ k : ι, S i k * S j k := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ j : n, ∑ k : ι, ∑ i : n, S i k * P i j * S j k =
      ∑ i : n, ∑ k : ι, P i j * (S i k * S j k) := fun j ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_comm]
  simp_rw [h1]
  exact Finset.sum_comm

private lemma integrableOn_nnvolume_trace_transpose_mul {Ω n ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {P_mat : ℝ → Matrix n n ℝ} (hP_cont : Continuous P_mat) :
    IntegrableOn (fun s : ℝ≥0 ↦ ((σ (s : ℝ))ᵀ * P_mat (s : ℝ) * σ (s : ℝ)).trace)
      (Set.Ioc 0 T) nnvolume ∧
      ∀ i j : n, IntegrableOn
        (fun s : ℝ≥0 ↦ P_mat (s : ℝ) i j * ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k)
        (Set.Ioc 0 T) nnvolume := by
  classical
  have hσ_lp : ∀ i : n, ∀ k : ι,
      MemLp (fun s : ℝ≥0 ↦ σ (s : ℝ) i k) 2 (nnvolume.restrict (Set.Ioc 0 T)) :=
    fun i k ↦ memLp_nnvolume_of_brownianIntegrable_det (g := fun u ↦ σ u i k) (hσ_bi i k)
  obtain ⟨KP, hKP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
    hP_cont.continuousOn
  have hterm : ∀ i j : n, IntegrableOn
      (fun s : ℝ≥0 ↦ P_mat (s : ℝ) i j * ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k)
      (Set.Ioc 0 T) nnvolume := fun i j ↦ by
    have hsum_int : Integrable (fun s : ℝ≥0 ↦ ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k)
        (nnvolume.restrict (Set.Ioc 0 T)) :=
      integrable_finsetSum Finset.univ fun k _ ↦ (hσ_lp i k).integrable_mul (hσ_lp j k)
    have hPij : AEStronglyMeasurable (fun s : ℝ≥0 ↦ P_mat (s : ℝ) i j)
        (nnvolume.restrict (Set.Ioc 0 T)) :=
      ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).comp
        (hP_cont.comp NNReal.continuous_coe)).aestronglyMeasurable
    refine hsum_int.bdd_mul (c := max KP 0) hPij ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem : (s : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    exact (Matrix.norm_apply_le_l2_opNorm (P_mat (s : ℝ)) i j).trans
      ((hKP (s : ℝ) hs_mem).trans (le_max_left KP 0))
  refine ⟨?_, hterm⟩
  simp_rw [trace_transpose_mul_mul_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hterm i j

private lemma mul_setIntegral_Ioc_nnvolume_eq {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : Integrable f (nnvolume.restrict (Set.Ioc 0 t)))
    (hg : Integrable g (nnvolume.restrict (Set.Ioc 0 t))) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
          (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂nnvolume ∧
      Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s)
        (nnvolume.restrict (Set.Ioc 0 t)) ∧
      Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s)
        (nnvolume.restrict (Set.Ioc 0 t)) := by
  let μ := nnvolume.restrict (Set.Ioc 0 t)
  have hfin : nnvolume (Set.Ioc (0 : ℝ≥0) t) < ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, s⟩ h1 h2 ↦ not_lt.mpr h1 h2
  have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s) ∂μ =
        (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    have hIic : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    change ∫ u in Set.Iic s, f u ∂μ = ∫ u in Set.Ioc 0 s, f u ∂nnvolume
    rw [Measure.restrict_restrict measurableSet_Iic, hIic]
  have hsec2 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u) ∂μ =
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s := fun s hs ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm]
    rw [hind, integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1
    have hIio : Set.Iio s ∩ Set.Ioc 0 t = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    change ∫ u in Set.Iio s, g u ∂μ = ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    rw [Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume ({s} : Set ℝ≥0) = 0 := by
      rw [TauCeti.nnvolume_apply, Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s ∂μ := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s ∂μ := by
    rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae_mem.mono hsec2)
  have hprod_mul : (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ p, f p.1 * g p.2 ∂(μ.prod μ) :=
    (integral_prod_mul (μ := μ) (ν := μ) f g).symm
  refine ⟨?_, hint1, hint2⟩
  rw [hprod_mul, hsplit, h1, h2, ← integral_add hint1 hint2]

private lemma nnvolume_Ioc_ibp_scalar {p dp m mdot : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hdp : Integrable dp (nnvolume.restrict (Set.Ioc 0 T)))
    (hmdot : Integrable mdot (nnvolume.restrict (Set.Ioc 0 T)))
    (hp : ∀ t ≤ T, p t = p 0 + ∫ s in Set.Ioc 0 t, dp s ∂nnvolume)
    (hm : ∀ t ≤ T, m t = m 0 + ∫ s in Set.Ioc 0 t, mdot s ∂nnvolume) :
    p T * m T - p 0 * m 0 =
      ∫ s in Set.Ioc 0 T, (p s * mdot s + dp s * m s) ∂nnvolume := by
  obtain ⟨hmul, hint1, hint2⟩ := mul_setIntegral_Ioc_nnvolume_eq hdp hmdot
  have hpT := hp T le_rfl
  have hmT := hm T le_rfl
  let Ip : ℝ≥0 → ℝ := fun s ↦ ∫ u in Set.Ioc 0 s, dp u ∂nnvolume
  let Im : ℝ≥0 → ℝ := fun s ↦ ∫ u in Set.Ioc 0 s, mdot u ∂nnvolume
  have hdiff : p T * m T - p 0 * m 0 = p 0 * Im T + Ip T * m 0 + Ip T * Im T := by
    rw [hpT, hmT]; dsimp only [Ip, Im]; ring
  have hlin1 : p 0 * Im T = ∫ s in Set.Ioc 0 T, p 0 * mdot s ∂nnvolume := by
    dsimp only [Im]; rw [← integral_const_mul]
  have hlin2 : Ip T * m 0 = ∫ s in Set.Ioc 0 T, dp s * m 0 ∂nnvolume := by
    dsimp only [Ip]; rw [← integral_mul_const]
  have hadd1 : (∫ s in Set.Ioc 0 T, p 0 * mdot s ∂nnvolume) +
      ∫ s in Set.Ioc 0 T, dp s * m 0 ∂nnvolume =
      ∫ s in Set.Ioc 0 T, (p 0 * mdot s + dp s * m 0) ∂nnvolume :=
    (integral_add (hmdot.const_mul (p 0)) (hdp.mul_const (m 0))).symm
  have h12 : Integrable (fun s ↦ p 0 * mdot s + dp s * m 0) (nnvolume.restrict (Set.Ioc 0 T)) :=
    (hmdot.const_mul (p 0)).add (hdp.mul_const (m 0))
  have h34 : Integrable (fun s ↦
      (∫ u in Set.Ioc 0 s, dp u ∂nnvolume) * mdot s +
        (∫ u in Set.Ioc 0 s, mdot u ∂nnvolume) * dp s) (nnvolume.restrict (Set.Ioc 0 T)) :=
    hint1.add hint2
  rw [hdiff, hlin1, hlin2, hmul, hadd1, ← integral_add h12 h34]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hps := hp s hs.2
  have hms := hm s hs.2
  rw [hps, hms]
  ring

private lemma posSemidef_of_sub_smul_pos {m : Type*} [DecidableEq m]
    {M : Matrix m m ℝ} {c : ℝ} (hc : 0 ≤ c) (h : (M - c • 1).PosSemidef) : M.PosSemidef := by
  have hM : M = (M - c • 1) + c • 1 := by abel
  rw [hM]
  exact h.add (Matrix.PosSemidef.one.smul hc)

private lemma bilin_eq_sum_entries {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (M : Matrix r₁ r₂ ℝ) (x : r₁ → ℝ) (y : r₂ → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = ∑ i : r₁, ∑ j : r₂, M i j * (x i * y j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma symm_dotProduct_mulVec {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma lq_completion_pointwise {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hR_unit : IsUnit R)
    (x : n → ℝ) (u : m → ℝ) :
    let K : Matrix m n ℝ := R⁻¹ * Bᵀ * P
    let D : Matrix n n ℝ := Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P
    (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) +
      ∑ i : n, ∑ j : n,
        (P i j * (x i * (A *ᵥ x + B *ᵥ u) j + x j * (A *ᵥ x + B *ᵥ u) i) -
          D i j * (x i * x j)) =
      (u + K *ᵥ x) ⬝ᵥ (R *ᵥ (u + K *ᵥ x)) := by
  intro K D
  let y : n → ℝ := A *ᵥ x + B *ᵥ u
  let w : m → ℝ := Bᵀ *ᵥ (P *ᵥ x)
  let z : m → ℝ := R⁻¹ *ᵥ w
  have hK_x : K *ᵥ x = z := by
    dsimp only [K, z, w]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hRz : R *ᵥ z = w := by
    have hinv : R * R⁻¹ = 1 :=
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hP_sum1 : ∑ i : n, ∑ j : n, P i j * (x i * y j) = x ⬝ᵥ (P *ᵥ y) :=
    (bilin_eq_sum_entries P x y).symm
  have hP_sum2 : ∑ i : n, ∑ j : n, P i j * (x j * y i) = x ⬝ᵥ (P *ᵥ y) := by
    have hcomm : ∑ i : n, ∑ j : n, P i j * (x j * y i) =
        ∑ i : n, ∑ j : n, P i j * (y i * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomm, ← bilin_eq_sum_entries P y x, symm_dotProduct_mulVec hP y x]
  have hD_sum : ∑ i : n, ∑ j : n, D i j * (x i * x j) = x ⬝ᵥ (D *ᵥ x) :=
    (bilin_eq_sum_entries D x x).symm
  have hsum_split : ∑ i : n, ∑ j : n,
      (P i j * (x i * y j + x j * y i) - D i j * (x i * x j)) =
      2 * (x ⬝ᵥ (P *ᵥ y)) - x ⬝ᵥ (D *ᵥ x) := by
    have h1 : ∀ i j : n,
        P i j * (x i * y j + x j * y i) - D i j * (x i * x j) =
          (P i j * (x i * y j) + P i j * (x j * y i)) - D i j * (x i * x j) := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP_sum1, hP_sum2, hD_sum]
    ring
  have hPy : x ⬝ᵥ (P *ᵥ y) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) + w ⬝ᵥ u := by
    dsimp only [y]
    rw [Matrix.mulVec_add, dotProduct_add]
    congr 1
    rw [symm_dotProduct_mulVec hP x (B *ᵥ u), dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hDx : x ⬝ᵥ (D *ᵥ x) =
      2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) + x ⬝ᵥ (Q *ᵥ x) - w ⬝ᵥ z := by
    dsimp only [D]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_add]
    have hAtP : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, symm_dotProduct_mulVec hP]
    have hPA : x ⬝ᵥ ((P * A) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec]
    have hQuad : x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) = w ⬝ᵥ z := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      change x ⬝ᵥ (P *ᵥ (B *ᵥ z)) = w ⬝ᵥ z
      rw [symm_dotProduct_mulVec hP x (B *ᵥ z), dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hAtP, hPA, hQuad]
    ring
  have hRHS : (u + z) ⬝ᵥ (R *ᵥ (u + z)) = u ⬝ᵥ (R *ᵥ u) + 2 * (w ⬝ᵥ u) + w ⬝ᵥ z := by
    rw [Matrix.mulVec_add, hRz, add_dotProduct, dotProduct_add, dotProduct_add,
      symm_dotProduct_mulVec hR z u, hRz, dotProduct_comm u w, dotProduct_comm z w]
    ring
  rw [hsum_split, hPy, hDx, hK_x, hRHS]
  ring

end PrivateLQHelpers

section StochasticLQTheorems

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Stochastic linear-quadratic completion of squares** on $[0, T]$: for any admissible
predictable $L^2$ control $U$ and corresponding state trajectory $X$ solving the linear Itô SDE
$dX_s = (A(s) X_s + B(s) U_s)\,ds + \sigma(s)\,dW_s$ driven by cross-orthogonal continuous
filtered Brownian motions $(W^{(j)})_{j \in \iota}$, letting $P_{\mathrm{ric}}$ denote the
Carathéodory backward matrix Riccati solution `Matrix.backwardRiccati A B Q R G (T : ℝ)` and
$K_{\mathrm{ric}}(s) := R(s)^{-1} B(s)^T P_{\mathrm{ric}}(s)$,
$$J(X, U) = \mathbb{E}[X_0^T P_{\mathrm{ric}}(0) X_0] +
\int_{(0, T]} \mathrm{tr}\bigl(\sigma(s)^T P_{\mathrm{ric}}(s) \sigma(s)\bigr)\,ds +
\mathbb{E}\Bigl[\int_{(0, T]} (U_s + K_{\mathrm{ric}}(s) X_s)^T R(s)
(U_s + K_{\mathrm{ric}}(s) X_s)\,ds\Bigr].$$ -/
theorem stochasticLQ_completion_of_squares
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {σ : ℝ → Matrix n ι ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hQ_meas : AEStronglyMeasurable Q (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KQ : ℝ} (hKQ : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖Q u‖ ≤ KQ)
    (hR_meas : AEStronglyMeasurable R (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KR : ℝ} (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hG : G.PosSemidef)
    (hQ_psd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (Q u).PosSemidef)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ) :
    let P_ric := Matrix.backwardRiccati A B Q R G (T : ℝ)
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    stochasticLQCost P T Q R G X U =
      (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) +
        (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) +
        ∫ ω, (∫ s in Set.Ioc 0 T,
          (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
            (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P := by
  intro P_ric K_ric
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, hX_pred, _, hX_lp, hBU_pred, hσ_bi, _⟩
  let D : ℝ → Matrix n n ℝ := fun s ↦
    (A s)ᵀ * P_ric s + P_ric s * A s + Q s - P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s
  let d : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ A (s : ℝ) *ᵥ X s ω + B (s : ℝ) *ᵥ U s ω
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hP_cont : Continuous P_ric := Matrix.continuous_backwardRiccati A B Q R G (T : ℝ)
  obtain ⟨KP, hKP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
  have hKP_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖P_ric s‖ ≤ KP := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hKP s hs
  have hG_symm : G.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.isHermitian
  have hP_symm : ∀ t, (P_ric t).IsSymm :=
    Matrix.isSymm_backwardRiccati A B Q R hG_symm (T : ℝ)
  have hP_term : P_ric (T : ℝ) = G := Matrix.backwardRiccati_terminal A B Q R G (T : ℝ)
  have hP_eq : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      P_ric t = G + ∫ s in t..(T : ℝ), D s := fun t ht ↦
    Matrix.backwardRiccati_eq_integral T.coe_nonneg hA_ae hKA hB_meas hKB hQ_meas hKQ hR_meas
      hG hQ_psd hR_symm hc hR_coerc ht
  have hR_props : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      IsUnit (R s) ∧ ((R s)⁻¹).IsSymm ∧ ‖(R s)⁻¹‖ ≤ c⁻¹ := by
    filter_upwards [hR_symm, hR_coerc] with s hs1 hs2
    obtain ⟨_, h2, _, h4, h5⟩ := coercive_inv_props_local hs1 hc hs2
    exact ⟨h2, h4, h5⟩
  have hRinv_meas := aestronglyMeasurable_matrix_inv hR_meas
  have hP_meas : AEStronglyMeasurable P_ric (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    hP_cont.aestronglyMeasurable
  have hAt_meas : AEStronglyMeasurable (fun s ↦ (A s)ᵀ) (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    (by fun_prop : Continuous (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ))
      |>.comp_aestronglyMeasurable hA_ae
  have hBt_meas : AEStronglyMeasurable (fun s ↦ (B s)ᵀ) (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    (by fun_prop : Continuous (Matrix.transpose : Matrix n m ℝ → Matrix m n ℝ))
      |>.comp_aestronglyMeasurable hB_meas
  have hK_meas : AEStronglyMeasurable K_ric (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    aestronglyMeasurable_matrix_mul (aestronglyMeasurable_matrix_mul hRinv_meas hBt_meas) hP_meas
  let KK : ℝ := c⁻¹ * max KB 0 * max KP 0
  have hK_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖K_ric s‖ ≤ KK := by
    filter_upwards [hR_props, hKB, hKP_ae] with s hsR hsB hsP
    have hR_le : ‖(R s)⁻¹‖ ≤ c⁻¹ := hsR.2.2
    have hBt_le : ‖(B s)ᵀ‖ ≤ max KB 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hsB.trans (le_max_left _ _)
    have hP_le : ‖P_ric s‖ ≤ max KP 0 := hsP.trans (le_max_left _ _)
    calc ‖K_ric s‖ = ‖(R s)⁻¹ * (B s)ᵀ * P_ric s‖ := rfl
      _ ≤ ‖(R s)⁻¹ * (B s)ᵀ‖ * ‖P_ric s‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(R s)⁻¹‖ * ‖(B s)ᵀ‖) * ‖P_ric s‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c⁻¹ * max KB 0) * max KP 0 :=
        mul_le_mul (mul_le_mul hR_le hBt_le (norm_nonneg _) (inv_nonneg.mpr hc.le))
          hP_le (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc.le) (le_max_right _ _))
      _ = KK := rfl
  have hD_meas : AEStronglyMeasurable D (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    (((aestronglyMeasurable_matrix_mul hAt_meas hP_meas).add
      (aestronglyMeasurable_matrix_mul hP_meas hA_ae)).add hQ_meas).sub
      (aestronglyMeasurable_matrix_mul (aestronglyMeasurable_matrix_mul
        (aestronglyMeasurable_matrix_mul (aestronglyMeasurable_matrix_mul hP_meas hB_meas)
          hRinv_meas) hBt_meas) hP_meas)
  let KD : ℝ := (max KA 0 * max KP 0 + max KP 0 * max KA 0 + max KQ 0) +
    max KP 0 * max KB 0 * KK
  have hD_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖D s‖ ≤ KD := by
    filter_upwards [hKA, hKB, hKQ, hKP_ae, hK_bdd] with s hsA hsB hsQ hsP hsK
    have hA_le : ‖A s‖ ≤ max KA 0 := hsA.trans (le_max_left _ _)
    have hAt_le : ‖(A s)ᵀ‖ ≤ max KA 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hA_le
    have hB_le : ‖B s‖ ≤ max KB 0 := hsB.trans (le_max_left _ _)
    have hQ_le : ‖Q s‖ ≤ max KQ 0 := hsQ.trans (le_max_left _ _)
    have hP_le : ‖P_ric s‖ ≤ max KP 0 := hsP.trans (le_max_left _ _)
    have hterm1 : ‖(A s)ᵀ * P_ric s + P_ric s * A s + Q s‖ ≤
        max KA 0 * max KP 0 + max KP 0 * max KA 0 + max KQ 0 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hAt_le hP_le (norm_nonneg _)
          (le_max_right _ _)))
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hP_le hA_le (norm_nonneg _)
          (le_max_right _ _))))) hQ_le)
    have hterm2 : ‖P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s‖ ≤
        max KP 0 * max KB 0 * KK := by
      have heq_ass : P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s =
          P_ric s * B s * K_ric s := by dsimp only [K_ric]; simp only [Matrix.mul_assoc]
      rw [heq_ass]
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hP_le hB_le (norm_nonneg _)
          (le_max_right _ _))) hsK (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
  have hD_int_Icc : IntegrableOn D (Set.Icc 0 (T : ℝ)) :=
    Integrable.mono' (integrableOn_const (C := max KD 0) isCompact_Icc.measure_lt_top.ne)
      hD_meas (hD_bdd.mono fun _ h ↦ h.trans (le_max_left _ _))
  have hD_int_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ (T : ℝ) →
      IntervalIntegrable D volume a b := fun ha hab hb ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hD_int_Icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  have hP_entry_eq : ∀ i j : n, ∀ t ≤ T,
      P_ric (t : ℝ) i j = P_ric 0 i j + ∫ s in Set.Ioc 0 t, (-D (s : ℝ) i j) ∂nnvolume := by
    intro i j t ht
    have ht_mem : (t : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
    have hP0 := hP_eq 0 h0_mem
    have hPt := hP_eq (t : ℝ) ht_mem
    have hsplit_int : ∫ s in (0 : ℝ)..(T : ℝ), D s =
        (∫ s in (0 : ℝ)..(t : ℝ), D s) + ∫ s in (t : ℝ)..(T : ℝ), D s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hD_int_sub le_rfl t.coe_nonneg (NNReal.coe_le_coe.mpr ht))
        (hD_int_sub t.coe_nonneg (NNReal.coe_le_coe.mpr ht) le_rfl)).symm
    have hPt_sub : P_ric (t : ℝ) = P_ric 0 + ∫ s in (0 : ℝ)..(t : ℝ), (-D s) := by
      have hneg : ∫ s in (0 : ℝ)..(t : ℝ), (-D s) = -∫ s in (0 : ℝ)..(t : ℝ), D s :=
        intervalIntegral.integral_neg
      rw [hneg, hP0, hPt, hsplit_int]
      abel
    have hentry_int : P_ric (t : ℝ) i j =
        P_ric 0 i j + ∫ s in (0 : ℝ)..(t : ℝ), (-D s i j) := by
      have happ : P_ric (t : ℝ) i j = P_ric 0 i j +
          (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap (∫ s in (0 : ℝ)..(t : ℝ), -D s) :=
        congrArg (fun M : Matrix n n ℝ ↦ M i j) hPt_sub
      have hcomm := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.intervalIntegral_comp_comm
        (hD_int_sub le_rfl t.coe_nonneg (NNReal.coe_le_coe.mpr ht)).neg
      exact happ.trans (congrArg (P_ric 0 i j + ·) hcomm.symm)
    rw [hentry_int, ← NNReal.coe_zero, intervalIntegral_toNNReal_eq_setIntegral_Ioc zero_le]
  have hX_min : ∀ i : n,
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ X (min t T) ω i) (fun ω ↦ X₀ ω i)
        (fun s ω ↦ if s ≤ T then d s ω i else 0) (fun k s _ ↦ if s ≤ T then σ (s : ℝ) i k else 0) :=
    fun i ↦ hX.isMultiItoProcess_min hW_cont hA_meas hKA i
  let m_cov : n → n → ℝ≥0 → ℝ := fun i j t ↦ ∫ ω, X (min t T) ω i * X (min t T) ω j ∂P
  let f_cov : n → n → ℝ≥0 → ℝ := fun i j s ↦
    ∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i +
      ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k) ∂P
  have hm0_eq : ∀ i j : n, m_cov i j 0 = ∫ ω, X₀ ω i * X₀ ω j ∂P := fun i j ↦ by
    dsimp only [m_cov]; rw [min_eq_left zero_le]
    refine integral_congr_ae ?_
    filter_upwards [hX.zero_ae_eq hW_cont] with ω hω
    rw [hω]
  have hm_eq : ∀ i j : n, ∀ t ≤ T,
      m_cov i j t = m_cov i j 0 + ∫ s in Set.Ioc 0 t, f_cov i j s ∂nnvolume := by
    intro i j t ht
    have hibp := (hX_min i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hX_min j) t
    have hm_init : (∫ ω, X₀ ω i * X₀ ω j ∂P) = m_cov i j 0 := (hm0_eq i j).symm
    change m_cov i j t - (∫ ω, X₀ ω i * X₀ ω j ∂P) = _ at hibp
    rw [hm_init] at hibp
    have hcongr : ∫ s in Set.Ioc 0 t,
        (∫ ω, (X (min s T) ω i * (if s ≤ T then d s ω j else 0) +
          X (min s T) ω j * (if s ≤ T then d s ω i else 0) +
          ∑ k : ι, (if s ≤ T then σ (s : ℝ) i k else 0) *
            (if s ≤ T then σ (s : ℝ) j k else 0)) ∂P) ∂nnvolume =
        ∫ s in Set.Ioc 0 t, f_cov i j s ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans ht
      simp only [min_eq_left hsT, ite_left hsT]
      rfl
    rw [hcongr] at hibp
    linarith
  have hX_prod : ∀ i : n, MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 i) 2 ((timeMeasure T).prod P) :=
    fun i ↦ isPredictableL2ProcessOn_memLp_coord hX_pred i
  have hU_prod : ∀ j : m, MemLp (fun p : ℝ≥0 × Ω ↦ U p.1 p.2 j) 2 ((timeMeasure T).prod P) :=
    fun j ↦ isPredictableL2ProcessOn_memLp_coord hU j
  have hd_prod : ∀ i : n, MemLp (fun p : ℝ≥0 × Ω ↦ d p.1 p.2 i) 2 ((timeMeasure T).prod P) := by
    have hAX := memLp_mulVec_of_bdd_Icc (P := P) hA_ae hKA hX_prod
    have hBU := isPredictableL2ProcessOn_memLp_coord hBU_pred
    intro i
    have heq : (fun p : ℝ≥0 × Ω ↦ d p.1 p.2 i) =
        fun p ↦ (A (p.1 : ℝ) *ᵥ X p.1 p.2) i + (B (p.1 : ℝ) *ᵥ U p.1 p.2) i := rfl
    rw [heq]
    exact (hAX i).add (hBU i)
  have hD_prod := aestronglyMeasurable_fst_prod_of_Icc (P := P) hD_meas
  have hP_prod := aestronglyMeasurable_fst_prod_of_Icc (P := P) hP_meas
  have hKD_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖D (p.1 : ℝ)‖ ≤ KD := by
    have ht : ∀ᵐ s : ℝ≥0 ∂timeMeasure T, ‖D (s : ℝ)‖ ≤ KD := by
      rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_nnvolume_Ioc_of_ae_Icc hD_bdd
    exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae ht
  have hKP_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖P_ric (p.1 : ℝ)‖ ≤ KP := by
    have ht : ∀ᵐ s : ℝ≥0 ∂timeMeasure T, ‖P_ric (s : ℝ)‖ ≤ KP := by
      rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_nnvolume_Ioc_of_ae_Icc hKP_ae
    exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae ht
  obtain ⟨htrace_int, htr_term_int⟩ := integrableOn_nnvolume_trace_transpose_mul hσ_bi hP_cont
  let c_cov : n → n → ℝ≥0 → ℝ := fun i j s ↦
    P_ric (s : ℝ) i j * ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k
  let g_ibp : n → n → ℝ≥0 × Ω → ℝ := fun i j p ↦
    P_ric (p.1 : ℝ) i j * (X p.1 p.2 i * d p.1 p.2 j + X p.1 p.2 j * d p.1 p.2 i) -
      D (p.1 : ℝ) i j * (X p.1 p.2 i * X p.1 p.2 j)
  have hg_int : ∀ i j : n, Integrable (g_ibp i j) ((timeMeasure T).prod P) := fun i j ↦ by
    have hPij : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ P_ric (p.1 : ℝ) i j)
        ((timeMeasure T).prod P) :=
      (by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).comp_aestronglyMeasurable hP_prod
    have hDij : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ D (p.1 : ℝ) i j)
        ((timeMeasure T).prod P) :=
      (by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).comp_aestronglyMeasurable hD_prod
    have hXd : Integrable (fun p : ℝ≥0 × Ω ↦
        X p.1 p.2 i * d p.1 p.2 j + X p.1 p.2 j * d p.1 p.2 i) ((timeMeasure T).prod P) :=
      ((hX_prod i).integrable_mul (hd_prod j)).add ((hX_prod j).integrable_mul (hd_prod i))
    have hXX : Integrable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 i * X p.1 p.2 j)
        ((timeMeasure T).prod P) :=
      (hX_prod i).integrable_mul (hX_prod j)
    have h1 := hXd.bdd_mul hPij (hKP_prod.mono fun p hp ↦
      Matrix.norm_apply_le_l2_opNorm (P_ric (p.1 : ℝ)) i j |>.trans hp)
    have h2 := hXX.bdd_mul hDij (hKD_prod.mono fun p hp ↦
      Matrix.norm_apply_le_l2_opNorm (D (p.1 : ℝ)) i j |>.trans hp)
    exact h1.sub h2
  have hibp_ij : ∀ i j : n,
      P_ric (T : ℝ) i j * m_cov i j T - P_ric 0 i j * m_cov i j 0 =
        (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) +
          ∫ p, g_ibp i j p ∂((timeMeasure T).prod P) := by
    intro i j
    have hdp_int : Integrable (fun s : ℝ≥0 ↦ -D (s : ℝ) i j) (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hD_nn : IntegrableOn (fun s : ℝ≥0 ↦ D (s : ℝ)) (Set.Ioc 0 T) nnvolume :=
        integrableOn_nnvolume_of_bdd_Icc hD_meas hD_bdd
      exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integrable_comp hD_nn).neg
    have hf_int : Integrable (f_cov i j) (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hraw := ((hX_min i).integrable_ibp_integrand hW_cont (hX_min j) T).integral_prod_left
      rw [timeMeasure_eq_nnvolume_restrict_local] at hraw
      refine hraw.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [min_eq_left hs.2, ite_left hs.2]
    have hibp := nnvolume_Ioc_ibp_scalar hdp_int hf_int (hP_entry_eq i j) (hm_eq i j)
    have hsplit_s : ∫ s in Set.Ioc 0 T,
        (P_ric (s : ℝ) i j * f_cov i j s + (-D (s : ℝ) i j) * m_cov i j s) ∂nnvolume =
        (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) +
          ∫ s in Set.Ioc 0 T, (∫ ω, g_ibp i j (s, ω) ∂P) ∂nnvolume := by
      have hprod_g := (hg_int i j).integral_prod_left
      have hXD_ae : ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T),
          Integrable (fun ω ↦ X s ω i * d s ω j + X s ω j * d s ω i) P ∧
          Integrable (fun ω ↦ X s ω i * X s ω j) P := by
        have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 i * d p.1 p.2 j +
            X p.1 p.2 j * d p.1 p.2 i) ((timeMeasure T).prod P) :=
          ((hX_prod i).integrable_mul (hd_prod j)).add ((hX_prod j).integrable_mul (hd_prod i))
        have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 i * X p.1 p.2 j)
            ((timeMeasure T).prod P) :=
          (hX_prod i).integrable_mul (hX_prod j)
        have ha1 := h1.prod_right_ae
        have ha2 := h2.prod_right_ae
        rw [timeMeasure_eq_nnvolume_restrict_local] at ha1 ha2
        exact ha1.and ha2
      have hcongr : (fun s : ℝ≥0 ↦
            P_ric (s : ℝ) i j * f_cov i j s + (-D (s : ℝ) i j) * m_cov i j s) =ᵐ[
            nnvolume.restrict (Set.Ioc 0 T)]
          fun s ↦ c_cov i j s + ∫ ω, g_ibp i j (s, ω) ∂P := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hXD_ae] with s hs ⟨hω1, hω2⟩
        have hf_eq : f_cov i j s =
            (∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i) ∂P) +
              ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k := by
          dsimp only [f_cov]
          rw [integral_add hω1 (integrable_const _), integral_const, probReal_univ, one_smul]
        have hm_eq_s : m_cov i j s = ∫ ω, X s ω i * X s ω j ∂P := by
          dsimp only [m_cov]; simp only [min_eq_left hs.2]
        have hg_eq : ∫ ω, g_ibp i j (s, ω) ∂P =
            P_ric (s : ℝ) i j * (∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i) ∂P) -
              D (s : ℝ) i j * (∫ ω, X s ω i * X s ω j ∂P) := by
          dsimp only [g_ibp]
          rw [integral_sub (hω1.const_mul _) (hω2.const_mul _),
            integral_const_mul, integral_const_mul]
        dsimp only [c_cov]
        rw [hf_eq, hm_eq_s, hg_eq]
        ring
      rw [integral_congr_ae hcongr, integral_add (htr_term_int i j)]
      simpa only [timeMeasure_eq_nnvolume_restrict_local] using hprod_g
    have hprod_eq : ∫ s in Set.Ioc 0 T, (∫ ω, g_ibp i j (s, ω) ∂P) ∂nnvolume =
        ∫ p, g_ibp i j p ∂((timeMeasure T).prod P) := by
      rw [integral_prod _ (hg_int i j), timeMeasure_eq_nnvolume_restrict_local]
    rw [NNReal.coe_zero] at hibp
    rw [hibp, hsplit_s, hprod_eq]
  have hterm_eq : ∑ i : n, ∑ j : n, P_ric (T : ℝ) i j * m_cov i j T =
      ∫ ω, X T ω ⬝ᵥ (G *ᵥ X T ω) ∂P := by
    have hint : ∀ i j : n, Integrable (fun ω ↦ P_ric (T : ℝ) i j * (X T ω i * X T ω j)) P :=
      fun i j ↦ ((hX_lp T le_rfl i).integrable_mul (hX_lp T le_rfl j)).const_mul _
    have hsum_int : ∀ i : n,
        Integrable (fun ω ↦ ∑ j : n, P_ric (T : ℝ) i j * (X T ω i * X T ω j)) P :=
      fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j
    have hswap2 : ∑ i : n, ∑ j : n, P_ric (T : ℝ) i j * m_cov i j T =
        ∑ i : n, ∫ ω, ∑ j : n, P_ric (T : ℝ) i j * (X T ω i * X T ω j) ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [m_cov, min_self, ← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    rw [hswap2, ← integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [hP_term, bilin_eq_sum_entries]
  have hinit_eq : ∑ i : n, ∑ j : n, P_ric 0 i j * m_cov i j 0 =
      ∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P := by
    have hint : ∀ i j : n, Integrable (fun ω ↦ P_ric 0 i j * (X₀ ω i * X₀ ω j)) P :=
      fun i j ↦ ((hX₀ i).2.integrable_mul (hX₀ j).2).const_mul _
    have hsum_int : ∀ i : n,
        Integrable (fun ω ↦ ∑ j : n, P_ric 0 i j * (X₀ ω i * X₀ ω j)) P :=
      fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j
    have hswap2 : ∑ i : n, ∑ j : n, P_ric 0 i j * m_cov i j 0 =
        ∑ i : n, ∫ ω, ∑ j : n, P_ric 0 i j * (X₀ ω i * X₀ ω j) ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [hm0_eq, ← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    rw [hswap2, ← integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [bilin_eq_sum_entries]
  have htr_sum : ∑ i : n, ∑ j : n, (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) =
      ∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume := by
    have hinner : ∀ i : n, ∑ j : n, (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) =
        ∫ s in Set.Ioc 0 T, (∑ j : n, c_cov i j s) ∂nnvolume := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ htr_term_int i j).symm
    simp_rw [hinner]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ htr_term_int i j]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact (trace_transpose_mul_mul_eq_sum (σ (s : ℝ)) (P_ric (s : ℝ))).symm
  have hg_sum : ∑ i : n, ∑ j : n, (∫ p, g_ibp i j p ∂((timeMeasure T).prod P)) =
      ∫ p, (∑ i : n, ∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := by
    have hinner : ∀ i : n, ∑ j : n, (∫ p, g_ibp i j p ∂((timeMeasure T).prod P)) =
        ∫ p, (∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm
  have hibp_tot : (∫ ω, X T ω ⬝ᵥ (G *ᵥ X T ω) ∂P) - (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) =
      (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) +
        ∫ p, (∑ i : n, ∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := by
    rw [← hterm_eq, ← hinit_eq, ← htr_sum, ← hg_sum]
    have hsum_lhs : (∑ i : n, ∑ j : n, P_ric (T : ℝ) i j * m_cov i j T) -
        ∑ i : n, ∑ j : n, P_ric 0 i j * m_cov i j 0 =
        ∑ i : n, ∑ j : n, (P_ric (T : ℝ) i j * m_cov i j T - P_ric 0 i j * m_cov i j 0) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsum_lhs]
    simp_rw [hibp_ij, Finset.sum_add_distrib]
  have hquad_int : Integrable (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 ⬝ᵥ (Q (p.1 : ℝ) *ᵥ X p.1 p.2) + U p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ U p.1 p.2))
      ((timeMeasure T).prod P) :=
    (integrable_bilinForm_prod hX_prod hX_prod hQ_meas hKQ).add
      (integrable_bilinForm_prod hU_prod hU_prod hR_meas hKR)
  have hg_sum_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ i : n, ∑ j : n, g_ibp i j p)
      ((timeMeasure T).prod P) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j
  have hcomp_int : Integrable (fun p : ℝ≥0 × Ω ↦
      (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2) ⬝ᵥ
        (R (p.1 : ℝ) *ᵥ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2)))
      ((timeMeasure T).prod P) := by
    have hUK_prod : ∀ j : m,
        MemLp (fun p : ℝ≥0 × Ω ↦ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2) j)
          2 ((timeMeasure T).prod P) := by
      have hKX := memLp_mulVec_of_bdd_Icc (P := P) hK_meas hK_bdd hX_prod
      intro j
      exact (hU_prod j).add (hKX j)
    exact integrable_bilinForm_prod
      (Z₁ := fun s ω ↦ U s ω + K_ric (s : ℝ) *ᵥ X s ω)
      (Z₂ := fun s ω ↦ U s ω + K_ric (s : ℝ) *ᵥ X s ω) hUK_prod hUK_prod hR_meas hKR
  have hR_prod_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      IsUnit (R (p.1 : ℝ)) ∧ ((R (p.1 : ℝ))⁻¹).IsSymm ∧ (R (p.1 : ℝ)).IsSymm := by
    have hIcc : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
        IsUnit (R s) ∧ ((R s)⁻¹).IsSymm ∧ (R s).IsSymm := by
      filter_upwards [hR_props, hR_symm] with s ⟨h1, h2, _⟩ h3
      exact ⟨h1, h2, h3⟩
    have ht : ∀ᵐ s : ℝ≥0 ∂timeMeasure T,
        IsUnit (R (s : ℝ)) ∧ ((R (s : ℝ))⁻¹).IsSymm ∧ (R (s : ℝ)).IsSymm := by
      rw [timeMeasure_eq_nnvolume_restrict_local]; exact ae_nnvolume_Ioc_of_ae_Icc hIcc
    exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae ht
  have hpw : (fun p : ℝ≥0 × Ω ↦
      (X p.1 p.2 ⬝ᵥ (Q (p.1 : ℝ) *ᵥ X p.1 p.2) + U p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ U p.1 p.2)) +
        ∑ i : n, ∑ j : n, g_ibp i j p) =ᵐ[(timeMeasure T).prod P]
      fun p ↦ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2) ⬝ᵥ
        (R (p.1 : ℝ) *ᵥ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2)) := by
    filter_upwards [hR_prod_ae] with p ⟨hunit, _, hsymm⟩
    exact lq_completion_pointwise (hP_symm (p.1 : ℝ)) hsymm hunit (X p.1 p.2) (U p.1 p.2)
  have hfub1 : ∫ ω, (∫ s in Set.Ioc 0 T,
      (X s ω ⬝ᵥ (Q (s : ℝ) *ᵥ X s ω) + U s ω ⬝ᵥ (R (s : ℝ) *ᵥ U s ω)) ∂nnvolume) ∂P =
      ∫ p, (X p.1 p.2 ⬝ᵥ (Q (p.1 : ℝ) *ᵥ X p.1 p.2) +
        U p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ U p.1 p.2)) ∂((timeMeasure T).prod P) := by
    rw [integral_prod_symm _ hquad_int]
    simp only [timeMeasure_eq_nnvolume_restrict_local]
  have hfub2 : ∫ ω, (∫ s in Set.Ioc 0 T,
      (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
        (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P =
      ∫ p, (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2) ⬝ᵥ
        (R (p.1 : ℝ) *ᵥ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2))
        ∂((timeMeasure T).prod P) := by
    rw [integral_prod_symm _ hcomp_int]
    simp only [timeMeasure_eq_nnvolume_restrict_local]
  rw [stochasticLQCost_def, hfub1, hfub2]
  have hterm_val : ∫ ω, X T ω ⬝ᵥ (G *ᵥ X T ω) ∂P =
      (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) +
        (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) +
        ∫ p, (∑ i : n, ∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := by
    linarith [hibp_tot]
  rw [hterm_val, ← integral_congr_ae hpw, integral_add hquad_int hg_sum_int]
  ring

/-- **Lower bound for the finite-horizon stochastic LQ cost**: for every admissible control
process $U$ and state trajectory $X$, the cost $J(X, U)$ is at least the Riccati value
$\mathbb{E}[X_0^T P_{\mathrm{ric}}(0) X_0] +
\int_{(0, T]} \mathrm{tr}(\sigma(s)^T P_{\mathrm{ric}}(s) \sigma(s))\,ds$. -/
theorem le_stochasticLQCost
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {σ : ℝ → Matrix n ι ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hQ_meas : AEStronglyMeasurable Q (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KQ : ℝ} (hKQ : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖Q u‖ ≤ KQ)
    (hR_meas : AEStronglyMeasurable R (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KR : ℝ} (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hG : G.PosSemidef)
    (hQ_psd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (Q u).PosSemidef)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ) :
    let P_ric := Matrix.backwardRiccati A B Q R G (T : ℝ)
    (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) +
        (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) ≤
      stochasticLQCost P T Q R G X U := by
  intro P_ric
  rw [stochasticLQ_completion_of_squares hW_cont hW_orth hA_meas hKA hB_meas hKB hQ_meas hKQ
    hR_meas hKR hG hQ_psd hR_symm hc hR_coerc hU hX]
  refine le_add_of_nonneg_right ?_
  let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
  have hR_psd_nn : ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T), (R (s : ℝ)).PosSemidef :=
    ae_nnvolume_Ioc_of_ae_Icc (hR_coerc.mono fun s hs ↦ posSemidef_of_sub_smul_pos hc.le hs)
  refine integral_nonneg_of_ae (.of_forall fun ω ↦ ?_)
  refine integral_nonneg_of_ae ?_
  filter_upwards [hR_psd_nn] with s hsR
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsR).2 (U s ω + K_ric (s : ℝ) *ᵥ X s ω)

/-- **Closed-loop admissibility of the Riccati feedback synthesis**: defining the closed-loop
matrix $A_{\mathrm{cl}}(s) := A(s) - B(s) K_{\mathrm{ric}}(s)$ with
$K_{\mathrm{ric}}(s) := R(s)^{-1} B(s)^T P_{\mathrm{ric}}(s)$, the variation-of-constants
process $X_{\mathrm{opt}} := \mathrm{linearItoVariation}\,T\,X_0\,A_{\mathrm{cl}}\,0\,\sigma$
and feedback control
$U_{\mathrm{opt}}(s, \omega) := -(K_{\mathrm{ric}}(s) X_{\mathrm{opt}}(s, \omega))$
form an admissible control-state pair for the original open-loop linear Itô SDE. -/
theorem isLinearItoProcessOn_lqOptimal
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {σ : ℝ → Matrix n ι ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R))
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    let P_ric := Matrix.backwardRiccati A B Q R G (T : ℝ)
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    IsPredictableL2ProcessOn ℱ P T U_opt ∧
      IsLinearItoProcessOn ℱ W P hW T X_opt X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U_opt s ω) σ := by
  intro P_ric K_ric X_opt U_opt
  have hP_cont : Continuous P_ric := Matrix.continuous_backwardRiccati A B Q R G (T : ℝ)
  have hP_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator P_ric) :=
    hP_cont.stronglyMeasurable.indicator measurableSet_Icc
  have hBt_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ (B s)ᵀ) := by
    have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ (B s)ᵀ) =
        fun s ↦ ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B s)ᵀ := by
      ext s i j
      by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, Matrix.transpose_zero]
    rw [heq]
    exact (by fun_prop : Continuous (Matrix.transpose : Matrix n m ℝ → Matrix m n ℝ))
      |>.comp_stronglyMeasurable hB_meas
  have hRinv_meas := stronglyMeasurable_indicator_inv hR_meas
  have hK_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator K_ric) :=
    stronglyMeasurable_indicator_matrix_mul
      (stronglyMeasurable_indicator_matrix_mul hRinv_meas hBt_meas) hP_meas
  obtain ⟨KP, hKP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
  let KK : ℝ := c⁻¹ * max KB 0 * max KP 0
  have hK_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖K_ric s‖ ≤ KK := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKB, hR_symm, hR_coerc] with
        s hs hBs hsR1 hsR2
    obtain ⟨_, _, _, _, hRinv_le⟩ := coercive_inv_props_local hsR1 hc hsR2
    have hBt_le : ‖(B s)ᵀ‖ ≤ max KB 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hBs.trans (le_max_left _ _)
    have hP_le : ‖P_ric s‖ ≤ max KP 0 := (hKP s hs).trans (le_max_left _ _)
    calc ‖K_ric s‖ ≤ ‖(R s)⁻¹ * (B s)ᵀ‖ * ‖P_ric s‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(R s)⁻¹‖ * ‖(B s)ᵀ‖) * ‖P_ric s‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c⁻¹ * max KB 0) * max KP 0 :=
        mul_le_mul (mul_le_mul hRinv_le hBt_le (norm_nonneg _) (inv_nonneg.mpr hc.le))
          hP_le (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc.le) (le_max_right _ _))
      _ = KK := rfl
  have hBK_meas := stronglyMeasurable_indicator_matrix_mul hB_meas hK_meas
  have hAcl_meas : StronglyMeasurable
      ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ A s - B s * K_ric s) := by
    have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ A s - B s * K_ric s) =
        ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A) -
          ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ B s * K_ric s) := by
      ext s i j
      by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)
      · rw [Pi.sub_apply, Set.indicator_of_mem hs, Set.indicator_of_mem hs,
          Set.indicator_of_mem hs, Matrix.sub_apply]
      · rw [Pi.sub_apply, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs,
          Set.indicator_of_notMem hs, sub_zero]
    rw [heq]
    exact hA_meas.sub hBK_meas
  have hAcl_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖A s - B s * K_ric s‖ ≤ max KA 0 + max KB 0 * KK := by
    filter_upwards [hKA, hKB, hK_bdd] with s hsA hsB hsK
    refine (norm_sub_le _ _).trans (add_le_add (hsA.trans (le_max_left _ _)) ?_)
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hsB.trans (le_max_left _ _)) hsK (norm_nonneg _) (le_max_right _ _))
  have hX_cl := isLinearItoProcessOn_linearItoVariation (hW := hW) hW_cont hX₀ hAcl_meas hAcl_bdd
    (IsPredictableL2ProcessOn.zero ℱ P T) hσ_bi
  rcases isLinearItoProcessOn_iff.mp hX_cl with ⟨_, hX_pred, hX_cont, hX_lp, _, _, hX_eq⟩
  have hU_opt : IsPredictableL2ProcessOn ℱ P T U_opt :=
    (hX_pred.mulVec_of_bounded hK_meas hK_bdd).neg
  refine ⟨hU_opt, isLinearItoProcessOn_iff.mpr
    ⟨hX₀, hX_pred, hX_cont, hX_lp, hU_opt.mulVec_of_bounded hB_meas hKB, hσ_bi, fun t ht i ↦ ?_⟩⟩
  filter_upwards [hX_eq t ht i] with ω hω
  dsimp only [X_opt] at hω ⊢
  rw [hω]
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have halg : (A (s : ℝ) - B (s : ℝ) * K_ric (s : ℝ)) *ᵥ X_opt s ω + 0 =
      A (s : ℝ) *ᵥ X_opt s ω + B (s : ℝ) *ᵥ U_opt s ω := by
    dsimp only [U_opt]
    rw [add_zero, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
  change ((A (s : ℝ) - B (s : ℝ) * K_ric (s : ℝ)) *ᵥ X_opt s ω + 0) i =
    (A (s : ℝ) *ᵥ X_opt s ω + B (s : ℝ) *ᵥ U_opt s ω) i
  rw [halg]

/-- **Global optimality of the Riccati feedback control**: the closed-loop Riccati feedback pair
$(X_{\mathrm{opt}}, U_{\mathrm{opt}})$ achieves the exact Riccati minimum cost and therefore
minimizes `stochasticLQCost P T Q R G X U` over all admissible pairs $(X, U)$. -/
theorem stochasticLQCost_lqOptimal_le
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {σ : ℝ → Matrix n ι ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hQ_meas : AEStronglyMeasurable Q (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KQ : ℝ} (hKQ : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖Q u‖ ≤ KQ)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R))
    {KR : ℝ} (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hG : G.PosSemidef)
    (hQ_psd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (Q u).PosSemidef)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ) :
    let P_ric := Matrix.backwardRiccati A B Q R G (T : ℝ)
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    stochasticLQCost P T Q R G X_opt U_opt ≤ stochasticLQCost P T Q R G X U := by
  intro P_ric K_ric X_opt U_opt
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, _, _, _, _, hσ_bi, _⟩
  have hB_ae := aestronglyMeasurable_of_indicator_Icc hB_meas
  have hR_ae := aestronglyMeasurable_of_indicator_Icc hR_meas
  obtain ⟨hU_opt, hX_opt⟩ := isLinearItoProcessOn_lqOptimal (Q := Q) (G := G) hW_cont hX₀
    hA_meas hKA hB_meas hKB hR_meas hR_symm hc hR_coerc hσ_bi
  have hcomp_opt := stochasticLQ_completion_of_squares hW_cont hW_orth hA_meas hKA hB_ae hKB
    hQ_meas hKQ hR_ae hKR hG hQ_psd hR_symm hc hR_coerc hU_opt hX_opt
  have hres0 : ∫ ω, (∫ s in Set.Ioc 0 T,
      (U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω) ⬝ᵥ
        (R (s : ℝ) *ᵥ (U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω)) ∂nnvolume) ∂P = 0 := by
    have hzero : ∀ s ω, U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω = 0 := fun s ω ↦ by
      dsimp only [U_opt]; exact neg_add_cancel _
    simp only [hzero, Matrix.mulVec_zero, dotProduct_zero, integral_zero]
  have hopt_val : stochasticLQCost P T Q R G X_opt U_opt =
      (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) +
        (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) := by
    dsimp only [P_ric, K_ric, X_opt, U_opt] at hcomp_opt hres0 ⊢
    rw [hcomp_opt, hres0, add_zero]
  rw [hopt_val]
  exact le_stochasticLQCost hW_cont hW_orth hA_meas hKA hB_ae hKB hQ_meas hKQ hR_ae hKR hG
    hQ_psd hR_symm hc hR_coerc hU hX

end StochasticLQTheorems

end ProbabilityTheory

end
