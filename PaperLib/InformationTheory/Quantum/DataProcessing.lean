module

public import PaperLib.InformationTheory.Quantum.ChannelMaps
public import PaperLib.InformationTheory.Quantum.Conditional
public import PaperLib.InformationTheory.Quantum.FannesAudenaert
public import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity

import PaperLib.InformationTheory.Entropy.FannesAudenaert
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantum Data Processing, Quantum Pinsker, and Alicki–Fannes–Winter Continuity

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
establishes:

1. **Lindblad–Uhlmann Data Processing Inequality**:
   - Kernel-inclusion preservation and monotonicity of Umegaki relative entropy under partial
     traces (`Matrix.PosSemidef.ker_partialTraceRight_le`,
     `Matrix.PosSemidef.partialTraceRight_relativeEntropy_le`,
     `Matrix.PosSemidef.partialTraceLeft_relativeEntropy_le`) for arbitrary positive semidefinite
     matrices via spectral regularization.
   - Kernel-inclusion preservation and full Lindblad–Uhlmann monotonicity of Umegaki relative
     entropy under arbitrary quantum channels (`Matrix.IsQuantumChannel.ker_mulVecLin_le`,
     `Matrix.IsQuantumChannel.relativeEntropy_le_of_posSemidef`,
     `Matrix.IsQuantumChannel.re_trace_mul_cfc_log_sub_le`), via Stinespring isometric dilation.
   - Quantum data processing inequality for bipartite mutual information under local channels on
     either register (`Matrix.IsQuantumChannel.quantumMutualInfo_idTensorMap_le`,
     `Matrix.IsQuantumChannel.quantumMutualInfoTwo_idTensorMap_le`,
     `Matrix.IsQuantumChannel.quantumMutualInfo_amplifyRight_le`,
     `Matrix.IsQuantumChannel.quantumMutualInfoTwo_amplifyRight_le`).
2. **Quantum Pinsker's Inequality**:
   - For density matrices `ρ, σ : Matrix m m 𝕜` over `[RCLike 𝕜]`,
     `traceDist ρ σ ^ 2 ≤ (1 / 2) * D(ρ ‖ σ)` (both `EReal`-valued unconditionally and
     `ℝ`-valued / base-2 under finite relative entropy), proved by diagonalizing `ρ - σ`, pinching
     via coherent classical copying + partial trace monotonicity, and applying classical Pinsker's
     inequality.
3. **Alicki–Fannes–Winter Continuity**:
   - Base-2 conditional entropy continuity for classical-quantum states with equal classical
     marginal (`Matrix.IsDensityMatrix.abs_condVonNeumannEntropyTwo_sub_le_of_classicalQuantum`).
   - Classical-classical mutual information continuity under matching marginals
     (`Matrix.IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classical_fst_eq`,
     `Matrix.IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classical_snd_eq`).
   - Winter's tight conditional-entropy continuity bound for block-diagonal and classical-quantum
     mutual information
     (`Matrix.IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_winter_of_blockDiagonal`,
     `Matrix.IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_winter_of_classicalQuantum`),
     together with the `+ 1`-bit small-distance regimes under `(1 + ε) h₂(ε / (1 + ε)) ≤ log 2`
     and `4 * traceDist ρ_AB σ_AB ≤ 1`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Lindblad–Uhlmann Data Processing Inequality -/

section LindbladUhlmann

section KernelAndPartialTrace

private lemma ker_krausChannel_le {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m]
    [Fintype n] (K : ι → Matrix n m 𝕜) {ρ σ : Matrix m m 𝕜} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (krausChannel K σ).mulVecLin ≤ LinearMap.ker (krausChannel K ρ).mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hre : ∑ s : ι, RCLike.re (star ((K s)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((K s)ᴴ *ᵥ v))) = 0 := by
    have hdot : star v ⬝ᵥ (krausChannel K σ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hsum : star v ⬝ᵥ (krausChannel K σ *ᵥ v) =
        ∑ s : ι, star ((K s)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((K s)ᴴ *ᵥ v)) := by
      rw [krausChannel_apply, sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      congr 1
      ext p
      simp [vecMul, dotProduct, mulVec, conjTranspose_apply, mul_comm]
    have hre0 := congrArg RCLike.re hdot
    rwa [hsum, map_sum, RCLike.zero_re] at hre0
  have hterm (s : ι) : RCLike.re (star ((K s)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((K s)ᴴ *ᵥ v))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      hσ.re_dotProduct_nonneg ((K t)ᴴ *ᵥ v)).mp hre s (Finset.mem_univ s)
  have hρs (s : ι) : (K s * ρ * (K s)ᴴ) *ᵥ v = 0 := by
    have hσu : σ *ᵥ ((K s)ᴴ *ᵥ v) = 0 :=
      hσ.dotProduct_mulVec_zero_iff.mp (RCLike.ext (by simpa using hterm s)
        (by simpa using hσ.isHermitian.im_star_dotProduct_mulVec_self ((K s)ᴴ *ᵥ v)))
    have hρu : ρ *ᵥ ((K s)ᴴ *ᵥ v) = 0 := hker hσu
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hρu, mulVec_zero]
  rw [krausChannel_apply, sum_mulVec]
  exact Finset.sum_eq_zero fun s _ ↦ hρs s

private lemma partialTraceRight_eq_krausChannel {𝕜 m E : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype E] [DecidableEq m] [DecidableEq E] (X : Matrix (m × E) (m × E) 𝕜) :
    X.partialTraceRight =
      krausChannel (fun e : E ↦ Matrix.of fun b (p : m × E) ↦ if b = p.1 ∧ e = p.2 then 1 else 0)
        X := by
  ext b₁ b₂
  simp only [partialTraceRight_apply, krausChannel_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  symm
  rw [Fintype.sum_eq_single (b₂, e)]
  · rw [Fintype.sum_eq_single (b₁, e)]
    · simp
    · rintro ⟨a, f⟩ hne
      simp [show ¬(b₁ = a ∧ e = f) from fun h ↦ hne (Prod.ext h.1.symm h.2.symm)]
  · rintro ⟨a, f⟩ hne
    simp [show ¬(b₂ = a ∧ e = f) from fun h ↦ hne (Prod.ext h.1.symm h.2.symm)]

/-- Right partial trace preserves kernel inclusion when `σ` is positive semidefinite. -/
theorem PosSemidef.ker_partialTraceRight_le {𝕜 m E : Type*} [RCLike 𝕜] [Fintype m] [Fintype E]
    {ρ σ : Matrix (m × E) (m × E) 𝕜} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker σ.partialTraceRight.mulVecLin ≤
      LinearMap.ker ρ.partialTraceRight.mulVecLin := by
  classical
  rw [partialTraceRight_eq_krausChannel σ, partialTraceRight_eq_krausChannel ρ]
  exact ker_krausChannel_le _ hσ hker

/-- Left partial trace preserves kernel inclusion when `σ` is positive semidefinite. -/
theorem PosSemidef.ker_partialTraceLeft_le {𝕜 m E : Type*} [RCLike 𝕜] [Fintype m] [Fintype E]
    {ρ σ : Matrix (m × E) (m × E) 𝕜} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker σ.partialTraceLeft.mulVecLin ≤ LinearMap.ker ρ.partialTraceLeft.mulVecLin := by
  let s : (E × m) ≃ (m × E) := Equiv.prodComm E m
  have hker_swap : LinearMap.ker (σ.submatrix s s).mulVecLin ≤
      LinearMap.ker (ρ.submatrix s s).mulVecLin := fun v hv ↦ by
    change (σ.submatrix s s) *ᵥ v = 0 at hv
    have hρv' : ρ *ᵥ (v ∘ s.symm) = 0 := hker <| funext fun p ↦ by
      simpa [mulVec, dotProduct, Function.comp_apply] using
        (Equiv.sum_comp s fun q ↦ σ p q * v (s.symm q)).symm.trans (congrFun hv (s.symm p))
    change (ρ.submatrix s s) *ᵥ v = 0
    ext q
    simpa [mulVec, dotProduct, Function.comp_apply] using
      (Equiv.sum_comp s fun p ↦ ρ (s q) p * v (s.symm p)).trans (congrFun hρv' (s q))
  rw [show σ.partialTraceLeft = (σ.submatrix s s).partialTraceRight by ext; simp [s],
    show ρ.partialTraceLeft = (ρ.submatrix s s).partialTraceRight by ext; simp [s]]
  exact (hσ.submatrix s).ker_partialTraceRight_le hker_swap

end KernelAndPartialTrace

section PartialTraceMonotonicity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves Umegaki relative
entropy. -/
theorem relativeEntropy_submatrix_equiv_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (ρ.submatrix e e) (σ.submatrix e e) = relativeEntropy ρ σ := by
  let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply, W]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      simp [show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
  have hsub (X : Matrix m m 𝕜) : X.submatrix e e = W * X * Wᴴ := by
    ext i j
    simp [W, Matrix.mul_apply, Matrix.one_apply]
  rw [hsub ρ, hsub σ]
  exact relativeEntropy_conj_of_conjTranspose_mul_self hW ρ σ

private def reRelEnt {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace

private lemma cfc_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (t : ℝ) :
    cfc f (A + t • (1 : Matrix n n 𝕜)) = cfc (fun x : ℝ ↦ f (x + t)) A := by
  have hfin := A.finite_real_spectrum
  rw [show A + t • (1 : Matrix n n 𝕜) = cfc (fun x : ℝ ↦ x + t) A by
      rw [cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ t) (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_id' ℝ A hA.isSelfAdjoint, cfc_const t A hA.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one],
    ← cfc_comp' f (fun x : ℝ ↦ x + t) A ((hfin.image (fun x : ℝ ↦ x + t)).continuousOn _)
      (hfin.continuousOn _) hA.isSelfAdjoint]

private lemma tendsto_reRelEnt_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun t : ℝ ↦ reRelEnt (A + t • (1 : Matrix n n 𝕜)) (B + t • (1 : Matrix n n 𝕜)))
      (𝓝 0) (𝓝 (reRelEnt A B)) := by
  have hexp (t : ℝ) : reRelEnt (A + t • (1 : Matrix n n 𝕜)) (B + t • (1 : Matrix n n 𝕜)) =
      ∑ i : n, ∑ j : n, (((hA.1.eigenvalues i + t) * Real.log (hA.1.eigenvalues i + t) -
          (hA.1.eigenvalues i + t) * Real.log (hB.1.eigenvalues j + t)) *
        ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
    have hAt : (A + t • (1 : Matrix n n 𝕜)).IsHermitian :=
      hA.1.add (isHermitian_one.smul (IsSelfAdjoint.all t))
    dsimp only [reRelEnt]
    rw [show (A + t • (1 : Matrix n n 𝕜)) *
          (cfc Real.log (A + t • 1) - cfc Real.log (B + t • 1)) =
        cfc (fun x : ℝ ↦ (x + t) * Real.log (x + t)) A * cfc (fun _ : ℝ ↦ (1 : ℝ)) B -
          cfc (fun x : ℝ ↦ x + t) A * cfc (fun y : ℝ ↦ Real.log (y + t)) B by
        rw [mul_sub, hAt.mul_cfc, cfc_add_smul_one hA.1 (fun x ↦ x * Real.log x) t,
          cfc_const_one ℝ B hB.1.isSelfAdjoint, Matrix.mul_one,
          ← cfc_id' ℝ (A + t • (1 : Matrix n n 𝕜)) hAt.isSelfAdjoint,
          cfc_add_smul_one hA.1 (fun x ↦ x) t, cfc_add_smul_one hB.1 Real.log t],
      trace_sub, map_sub, IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1,
      IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp0 := hexp 0
  simp only [zero_smul, add_zero] at hexp0
  simp_rw [hexp, hexp0]
  have hmulLog (c : ℝ) :
      Tendsto (fun t : ℝ ↦ (c + t) * Real.log (c + t)) (𝓝 0) (𝓝 (c * Real.log c)) := by
    rw [show (fun t : ℝ ↦ (c + t) * Real.log (c + t)) = fun t ↦ -Real.negMulLog (c + t) by
        ext t; simp only [Real.negMulLog]; ring,
      show c * Real.log c = -Real.negMulLog c by simp only [Real.negMulLog]; ring]
    simpa only [add_zero] using (show Continuous fun t : ℝ ↦ -Real.negMulLog (c + t) by
      have := Real.continuous_negMulLog; fun_prop).tendsto 0
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · refine Tendsto.mul_const _ (Tendsto.sub (hmulLog (hA.1.eigenvalues i)) ?_)
    rcases (hB.eigenvalues_nonneg j).eq_or_lt with hbj0 | hbj_pos
    · rw [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij hbj0.symm, ← hbj0]
      exact hmulLog 0
    · have hadd (c : ℝ) : Tendsto (fun t : ℝ ↦ c + t) (𝓝 0) (𝓝 c) := by
        simpa only [add_zero] using (by fun_prop : Continuous fun t : ℝ ↦ c + t).tendsto 0
      exact (hadd _).mul ((Real.continuousAt_log hbj_pos.ne').tendsto.comp (hadd _))

/-- **Data processing inequality for right partial trace**: `D(Tr_E ρ ‖ Tr_E σ) ≤ D(ρ ‖ σ)` for
all positive semidefinite matrices `ρ, σ`. -/
theorem PosSemidef.partialTraceRight_relativeEntropy_le {m E : Type*} [Fintype m] [DecidableEq m]
    [Fintype E] [DecidableEq E] {ρ σ : Matrix (m × E) (m × E) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty m with _ | _
  · rw [Subsingleton.elim ρ 0, Subsingleton.elim σ 0]; simp
  rcases isEmpty_or_nonempty E with _ | _
  · rw [Subsingleton.elim ρ 0, Subsingleton.elim σ 0]; simp
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]; exact le_top
  have hker_pt := hσ.ker_partialTraceRight_le hker
  rw [relativeEntropy_of_ker_le hker_pt, relativeEntropy_of_ker_le hker, EReal.coe_le_coe_iff]
  change reRelEnt ρ.partialTraceRight σ.partialTraceRight ≤ reRelEnt ρ σ
  have hpd (δ : ℝ) (hδ : 0 < δ) :
      reRelEnt (ρ.partialTraceRight + (δ * Fintype.card E) • 1)
          (σ.partialTraceRight + (δ * Fintype.card E) • 1) ≤
        reRelEnt (ρ + δ • 1) (σ + δ • 1) := by
    have hρδ : (ρ + δ • (1 : Matrix (m × E) (m × E) 𝕜)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hδ).add_posSemidef hρ
    have hσδ : (σ + δ • (1 : Matrix (m × E) (m × E) 𝕜)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hδ).add_posSemidef hσ
    have hpt_δ (Z : Matrix (m × E) (m × E) 𝕜) :
        (Z + δ • 1).partialTraceRight =
          Z.partialTraceRight + (δ * Fintype.card E) • (1 : Matrix m m 𝕜) := by
      ext a₁ a₂
      simp only [partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul, Finset.sum_add_distrib]
      congr 1
      by_cases ha : a₁ = a₂
      · subst ha; simp [mul_comm, RCLike.ofReal_mul]
      · simp [ha]
    have hstep := hρδ.re_relativeEntropy_partialTraceRight_le hσδ
    rwa [hpt_δ ρ, hpt_δ σ] at hstep
  have hmul0 : Tendsto (fun δ : ℝ ↦ δ * (Fintype.card E : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (by fun_prop : Continuous fun δ : ℝ ↦ δ * (Fintype.card E : ℝ)).tendsto 0
  exact le_of_tendsto_of_tendsto
    (((tendsto_reRelEnt_add_smul_one hρ.partialTraceRight hσ.partialTraceRight
      hker_pt).comp hmul0).mono_left nhdsWithin_le_nhds)
    ((tendsto_reRelEnt_add_smul_one hρ hσ hker).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun δ hδ ↦ hpd δ (Set.mem_Ioi.mp hδ))

/-- **Data processing inequality for left partial trace**: `D(Tr_m ρ ‖ Tr_m σ) ≤ D(ρ ‖ σ)` for
all positive semidefinite matrices `ρ, σ`. -/
theorem PosSemidef.partialTraceLeft_relativeEntropy_le {m E : Type*} [Fintype m] [DecidableEq m]
    [Fintype E] [DecidableEq E] {ρ σ : Matrix (m × E) (m × E) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ := by
  let s : (E × m) ≃ (m × E) := Equiv.prodComm E m
  rw [show ρ.partialTraceLeft = (ρ.submatrix s s).partialTraceRight by ext; simp [s],
    show σ.partialTraceLeft = (σ.submatrix s s).partialTraceRight by ext; simp [s],
    ← relativeEntropy_submatrix_equiv_self (𝕜 := 𝕜) s ρ σ]
  exact (hρ.submatrix s).partialTraceRight_relativeEntropy_le (hσ.submatrix s)

end PartialTraceMonotonicity

section ChannelMonotonicity

/-- Every quantum channel preserves kernel inclusion when `σ` is positive semidefinite. -/
theorem IsQuantumChannel.ker_mulVecLin_le {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) {ρ σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (Φ σ).mulVecLin ≤ LinearMap.ker (Φ ρ).mulVecLin := by
  obtain ⟨K, hK⟩ := (isCompletelyPositiveMap_iff_exists_kraus_prod Φ).mp hΦ.1
  rw [show Φ = krausChannel K from
    LinearMap.ext fun X ↦ (hK X).trans (krausChannel_apply K X).symm]
  exact ker_krausChannel_le K hσ hker

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Lindblad–Uhlmann Data Processing Inequality**: `D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)` for every quantum
channel `Φ` and positive semidefinite matrices `ρ, σ`. -/
theorem IsQuantumChannel.relativeEntropy_le_of_posSemidef {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ := by
  obtain ⟨W, hW, hΦW⟩ := (isQuantumChannel_iff_exists_stinespring Φ).mp hΦ
  rw [hΦW ρ, hΦW σ]
  exact ((hρ.mul_mul_conjTranspose_same W).partialTraceRight_relativeEntropy_le
    (hσ.mul_mul_conjTranspose_same W)).trans_eq
    (relativeEntropy_conj_of_conjTranspose_mul_self hW ρ σ)

/-- Real-valued Lindblad–Uhlmann data processing inequality under `ker σ ≤ ker ρ`. -/
theorem IsQuantumChannel.re_trace_mul_cfc_log_sub_le {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    RCLike.re (Φ ρ * (cfc Real.log (Φ ρ) - cfc Real.log (Φ σ))).trace ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have h := hΦ.relativeEntropy_le_of_posSemidef hρ hσ
  rwa [relativeEntropy_of_ker_le (hΦ.ker_mulVecLin_le hσ hker), relativeEntropy_of_ker_le hker,
    EReal.coe_le_coe_iff] at h

end ChannelMonotonicity

section MutualInfoDPI

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- **Data processing inequality for quantum mutual information** under a local channel on the
second subsystem: `I(A : C)_{(id ⊗ Φ)(θ)} ≤ I(A : B)_θ`. -/
theorem IsQuantumChannel.quantumMutualInfo_idTensorMap_le
    {Φ : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hΦ : IsQuantumChannel Φ)
    {θ : Matrix (α × β) (α × β) ℂ} (hθ : θ.IsDensityMatrix) :
    (Matrix.idTensorMap α Φ θ).quantumMutualInfo ≤ θ.quantumMutualInfo := by
  have hΦθ : (Matrix.idTensorMap α Φ θ).IsDensityMatrix := (hΦ.idTensorMap α).isDensityMatrix hθ
  have hprod_psd : (θ.partialTraceRight ⊗ₖ θ.partialTraceLeft).PosSemidef :=
    hθ.partialTraceRight.posSemidef.kronecker hθ.partialTraceLeft.posSemidef
  have hdpi := (hΦ.idTensorMap α).relativeEntropy_le_of_posSemidef hθ.posSemidef hprod_psd
  have h1 : ((Matrix.idTensorMap α Φ θ).quantumMutualInfo : EReal) =
      (Matrix.idTensorMap α Φ θ).relativeEntropy (θ.partialTraceRight ⊗ₖ Φ θ.partialTraceLeft) :=
    by
      rw [hΦθ.quantumMutualInfo_eq_relativeEntropy,
        partialTraceRight_idTensorMap hΦ.isTracePreservingMap θ, partialTraceLeft_idTensorMap Φ θ]
  rw [idTensorMap_kronecker, ← h1, ← hθ.quantumMutualInfo_eq_relativeEntropy,
    EReal.coe_le_coe_iff] at hdpi
  exact hdpi

/-- **Data processing inequality for base-2 quantum mutual information** under a local channel on
the second subsystem: `I₂(A : C)_{(id ⊗ Φ)(θ)} ≤ I₂(A : B)_θ`. -/
theorem IsQuantumChannel.quantumMutualInfoTwo_idTensorMap_le
    {Φ : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hΦ : IsQuantumChannel Φ)
    {θ : Matrix (α × β) (α × β) ℂ} (hθ : θ.IsDensityMatrix) :
    (Matrix.idTensorMap α Φ θ).quantumMutualInfoTwo ≤ θ.quantumMutualInfoTwo := by
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfoTwo_eq_div_log_two]
  exact div_le_div_of_nonneg_right (hΦ.quantumMutualInfo_idTensorMap_le hθ)
    (Real.log_pos one_lt_two).le

/-- **Data processing inequality for quantum mutual information** under a local channel on the
first subsystem: `I(C : B)_{(Φ ⊗ id)(θ)} ≤ I(A : B)_θ`. -/
theorem IsQuantumChannel.quantumMutualInfo_amplifyRight_le
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hΦ : IsQuantumChannel Φ)
    {θ : Matrix (α × β) (α × β) ℂ} (hθ : θ.IsDensityMatrix) :
    (Matrix.amplifyRight β Φ θ).quantumMutualInfo ≤ θ.quantumMutualInfo := by
  have hΦθ : (Matrix.amplifyRight β Φ θ).IsDensityMatrix :=
    (hΦ.amplifyRight β).isDensityMatrix hθ
  have hprod_psd : (θ.partialTraceRight ⊗ₖ θ.partialTraceLeft).PosSemidef :=
    hθ.partialTraceRight.posSemidef.kronecker hθ.partialTraceLeft.posSemidef
  have hdpi := (hΦ.amplifyRight β).relativeEntropy_le_of_posSemidef hθ.posSemidef hprod_psd
  have h1 : ((Matrix.amplifyRight β Φ θ).quantumMutualInfo : EReal) =
      (Matrix.amplifyRight β Φ θ).relativeEntropy
        (Φ θ.partialTraceRight ⊗ₖ θ.partialTraceLeft) := by
    rw [hΦθ.quantumMutualInfo_eq_relativeEntropy, partialTraceRight_amplifyRight Φ θ,
      partialTraceLeft_amplifyRight hΦ.isTracePreservingMap θ]
  rw [amplifyRight_kronecker, ← h1, ← hθ.quantumMutualInfo_eq_relativeEntropy,
    EReal.coe_le_coe_iff] at hdpi
  exact hdpi

/-- **Data processing inequality for base-2 quantum mutual information** under a local channel on
the first subsystem: `I₂(C : B)_{(Φ ⊗ id)(θ)} ≤ I₂(A : B)_θ`. -/
theorem IsQuantumChannel.quantumMutualInfoTwo_amplifyRight_le
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hΦ : IsQuantumChannel Φ)
    {θ : Matrix (α × β) (α × β) ℂ} (hθ : θ.IsDensityMatrix) :
    (Matrix.amplifyRight β Φ θ).quantumMutualInfoTwo ≤ θ.quantumMutualInfoTwo := by
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfoTwo_eq_div_log_two]
  exact div_le_div_of_nonneg_right (hΦ.quantumMutualInfo_amplifyRight_le hθ)
    (Real.log_pos one_lt_two).le

end MutualInfoDPI

end LindbladUhlmann

/-! ### Section 2: Quantum Pinsker's Inequality -/

section QuantumPinsker

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

omit [Fintype m] in
private lemma isHermitian_diagonal_ofReal (d : m → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma cfc_log_diagonal_ofReal (d : m → ℝ) :
    cfc Real.log (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ (Real.log (d i) : 𝕜) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun m 𝕜).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal fun i ↦ (d i : 𝕜)) (EuclideanSpace.basisFun m 𝕜 k) =
      (d k : 𝕜) • EuclideanSpace.basisFun m 𝕜 k := by
    ext j
    by_cases hjk : j = k <;>
      simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply, hjk,
        RCLike.real_smul_eq_coe_mul]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_ofReal d).toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log heig]
  ext j
  by_cases hjk : j = k <;>
    simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply, hjk,
      RCLike.real_smul_eq_coe_mul]

private lemma ker_diagonal_ofReal_le_iff (p q : m → ℝ) :
    LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin ≤
      LinearMap.ker (diagonal fun i ↦ (p i : 𝕜)).mulVecLin ↔
      ∀ i, q i = 0 → p i = 0 := by
  refine ⟨fun h i hqi ↦ ?_, fun h v hv ↦ ?_⟩
  · have hq0 : Pi.single i (1 : 𝕜) ∈
        LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j
      rw [mulVec_diagonal]
      by_cases hij : j = i
      · subst hij; simp [hqi]
      · simp [hij]
    have hp0 := congrFun (h hq0) i
    change ((diagonal fun k ↦ (p k : 𝕜)) *ᵥ Pi.single i (1 : 𝕜)) i = 0 at hp0
    rw [mulVec_diagonal] at hp0
    simpa using hp0
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    ext i
    have hqi := congrFun hv i
    rw [mulVec_diagonal] at hqi ⊢
    simp only [Pi.zero_apply, mul_eq_zero, RCLike.ofReal_eq_zero] at hqi ⊢
    exact hqi.imp (h i) id

private lemma classical_pinsker_diagonal_ofReal {p q : m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1) :
    ((traceDist (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) ^ 2 : ℝ) : EReal) ≤
      ((2⁻¹ : ℝ) : EReal) *
        relativeEntropy (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) := by
  by_cases hsupp : ∀ i, q i = 0 → p i = 0
  swap
  · have hker : ¬ LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin ≤
        LinearMap.ker (diagonal fun i ↦ (p i : 𝕜)).mulVecLin := by
      rwa [ker_diagonal_ofReal_le_iff]
    rw [relativeEntropy_of_not_ker_le hker, EReal.mul_top_of_pos (by norm_num)]
    exact le_top
  have hker : LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin ≤
      LinearMap.ker (diagonal fun i ↦ (p i : 𝕜)).mulVecLin :=
    (ker_diagonal_ofReal_le_iff p q).mpr hsupp
  let _ : MeasurableSpace m := ⊤
  have _ : MeasurableSingletonClass m := ⟨fun _ ↦ trivial⟩
  let μp : PMF m := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp i, hp₁, ENNReal.ofReal_one])
  let μq : PMF m := PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hq i, hq₁, ENNReal.ofReal_one])
  let μ := μp.toMeasure
  let ν := μq.toMeasure
  have hμ_sing (i : m) : μ.real {i} = p i := by
    rw [MeasureTheory.Measure.real, μp.toMeasure_apply_singleton i (measurableSet_singleton i),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp i)]
  have hν_sing (i : m) : ν.real {i} = q i := by
    rw [MeasureTheory.Measure.real, μq.toMeasure_apply_singleton i (measurableSet_singleton i),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i)]
  have hac : MeasureTheory.Measure.AbsolutelyContinuous μ ν := by
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hν0 : ν {i} = 0 := MeasureTheory.measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hi)) hs
    have hq0 : q i = 0 := by
      rw [← hν_sing i, MeasureTheory.Measure.real, hν0, ENNReal.toReal_zero]
    have hp0 : p i = 0 := hsupp i hq0
    rw [← hμ_sing i, MeasureTheory.Measure.real] at hp0
    exact ((ENNReal.toReal_eq_zero_iff _).mp hp0).resolve_right (MeasureTheory.measure_ne_top _ _)
  let d : ℝ := ∑ i : m, p i * (Real.log (p i) - Real.log (q i))
  have hrel_eq : relativeEntropy (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      (d : EReal) := by
    rw [relativeEntropy_of_ker_le hker, cfc_log_diagonal_ofReal, cfc_log_diagonal_ofReal]
    have hmat : (diagonal fun i ↦ (p i : 𝕜)) *
        ((diagonal fun i ↦ (Real.log (p i) : 𝕜)) - (diagonal fun i ↦ (Real.log (q i) : 𝕜))) =
        diagonal fun i ↦ ((p i * (Real.log (p i) - Real.log (q i)) : ℝ) : 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [RCLike.ofReal_mul, RCLike.ofReal_sub]
      · simp [hij]
    rw [hmat, trace_diagonal, map_sum]
    simp [d]
  have hkl_eq : InformationTheory.klDiv μ ν = ENNReal.ofReal d := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_fintype (μ := μ) MeasureTheory.Integrable.of_finite]
    have hsum : (∑ i : m, μ.real {i} • MeasureTheory.llr μ ν i) = d := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, hμ_sing i]
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hqi : q i ≠ 0 := fun h0 ↦ hpi (hsupp i h0)
        have hνne : ν {i} ≠ 0 := fun h0 ↦ hqi <| by
          rw [← hν_sing i, MeasureTheory.Measure.real, h0, ENNReal.toReal_zero]
        rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton μ ν i hνne
          (MeasureTheory.measure_ne_top ν _), hμ_sing i, hν_sing i, Real.log_div hpi hqi]
    rw [hsum]
    simp [MeasureTheory.probReal_univ]
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have hpinsker_real : MeasureTheory.tvDist μ ν ^ 2 ≤ 2 * (ENNReal.ofReal d).toReal := by
    rw [← hkl_eq, MeasureTheory.tvDist, ← ENNReal.toReal_pow]
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by rw [hkl_eq]; exact ENNReal.ofReal_ne_top))
      hpinsker
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hle
  have hd_nn : 0 ≤ d := by
    have hrel_nn :=
      ((isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) p).mpr ⟨hp, hp₁⟩).relativeEntropy_nonneg
        ((isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) q).mpr ⟨hq, hq₁⟩)
    rwa [hrel_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hrel_nn
  have htv_eq : MeasureTheory.tvDist μ ν =
      2 * traceDist (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) := by
    rw [InformationTheory.tvDist_eq_sum_abs, traceDist_diagonal_ofReal]
    have hsum_eq : ∑ i : m, |μ.real {i} - ν.real {i}| = ∑ i : m, |p i - q i| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hμ_sing i, hν_sing i]
    rw [hsum_eq]
    ring
  rw [ENNReal.toReal_ofReal hd_nn, htv_eq] at hpinsker_real
  rw [hrel_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  linarith

/-- **Quantum Pinsker's inequality (`EReal` form)**: for density matrices `ρ, σ : Matrix m m 𝕜`
over `[RCLike 𝕜]`, `traceDist ρ σ ^ 2 ≤ 2⁻¹ * relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.traceDist_sq_le_half_relativeEntropy_ereal {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((traceDist ρ σ ^ 2 : ℝ) : EReal) ≤ ((2⁻¹ : ℝ) : EReal) * relativeEntropy ρ σ := by
  let H : Matrix m m 𝕜 := ρ - σ
  have hH : H.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let U : Matrix m m 𝕜 := hH.eigenvectorUnitary
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let ρ' : Matrix m m 𝕜 := Uᴴ * ρ * U
  let σ' : Matrix m m 𝕜 := Uᴴ * σ * U
  have hρ' : ρ'.IsDensityMatrix := by
    simpa [ρ', conjTranspose_conjTranspose] using hρ.conj_of_conjTranspose_mul_self hUU
  have hσ' : σ'.IsDensityMatrix := by
    simpa [σ', conjTranspose_conjTranspose] using hσ.conj_of_conjTranspose_mul_self hUU
  have htd_eq : traceDist ρ' σ' = traceDist ρ σ := by
    simpa [ρ', σ', conjTranspose_conjTranspose] using
      traceDist_conj_of_conjTranspose_mul_self hUU ρ σ
  have hrel_eq : relativeEntropy ρ' σ' = relativeEntropy ρ σ := by
    simpa [ρ', σ', conjTranspose_conjTranspose] using
      relativeEntropy_conj_of_conjTranspose_mul_self hUU ρ σ
  have hdiff_diag : ρ' - σ' = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    calc ρ' - σ' = Uᴴ * H * U := by
          simp only [ρ', σ', H, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by rw [hU1, one_mul, mul_one]
  let p : m → ℝ := fun i ↦ RCLike.re (ρ' i i)
  let q : m → ℝ := fun i ↦ RCLike.re (σ' i i)
  have hdiag_ofReal {τ : Matrix m m 𝕜} (hτ : τ.IsDensityMatrix) (i : m) :
      ((RCLike.re (τ i i) : ℝ) : 𝕜) = τ i i := by
    have him := (RCLike.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := i))).2
    exact RCLike.ext (by simp) (by simp [him])
  have hp_nn (i : m) : 0 ≤ p i := (RCLike.nonneg_iff.mp (hρ'.posSemidef.diag_nonneg (i := i))).1
  have hq_nn (i : m) : 0 ≤ q i := (RCLike.nonneg_iff.mp (hσ'.posSemidef.diag_nonneg (i := i))).1
  have hp_sum : ∑ i : m, p i = 1 := by
    simpa [p, Matrix.trace] using hρ'.re_trace
  have hq_sum : ∑ i : m, q i = 1 := by
    simpa [q, Matrix.trace] using hσ'.re_trace
  have hdp_eq :
      diagonal (fun i ↦ (p i : 𝕜)) = (classicalCopyLinearMap 𝕜 m ρ').partialTraceRight := by
    rw [partialTraceRight_classicalCopyLinearMap]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [p, hdiag_ofReal hρ']
    · simp [hij]
  have hdq_eq :
      diagonal (fun i ↦ (q i : 𝕜)) = (classicalCopyLinearMap 𝕜 m σ').partialTraceRight := by
    rw [partialTraceRight_classicalCopyLinearMap]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [q, hdiag_ofReal hσ']
    · simp [hij]
  have htd_diag :
      traceDist (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) = traceDist ρ σ := by
    rw [← htd_eq, traceDist_def, traceDist_def]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [p, q, hdiag_ofReal hρ', hdiag_ofReal hσ']
    · have hij_diff : (ρ' - σ') i j = 0 := by
        rw [hdiff_diag]; simp [hij]
      simp [hij, sub_eq_zero.mp (by simpa using hij_diff)]
  have hdpi_pinch :
      relativeEntropy (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) ≤
        relativeEntropy ρ σ := by
    rw [hdp_eq, hdq_eq, ← hrel_eq, classicalCopyLinearMap_def, unitaryChannel_apply,
      unitaryChannel_apply]
    have hW := conjTranspose_mul_self_classicalCopyIsometry 𝕜 m
    have h1 := (hρ'.posSemidef.mul_mul_conjTranspose_same
      (classicalCopyIsometry 𝕜 m)).partialTraceRight_relativeEntropy_le
      (hσ'.posSemidef.mul_mul_conjTranspose_same (classicalCopyIsometry 𝕜 m))
    exact h1.trans_eq (relativeEntropy_conj_of_conjTranspose_mul_self hW ρ' σ')
  have hp_cl := classical_pinsker_diagonal_ofReal (𝕜 := 𝕜) hp_nn hp_sum hq_nn hq_sum
  rw [htd_diag] at hp_cl
  exact hp_cl.trans (mul_le_mul_of_nonneg_left hdpi_pinch (by norm_num))

/-- **Quantum Pinsker's inequality (`ℝ` form)**: for density matrices `ρ, σ : Matrix m m 𝕜` with
finite relative entropy `relativeEntropy ρ σ ≠ ⊤`,
`traceDist ρ σ ^ 2 ≤ (1 / 2) * (relativeEntropy ρ σ).toReal`. -/
theorem IsDensityMatrix.traceDist_sq_le_half_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    traceDist ρ σ ^ 2 ≤ (1 / 2 : ℝ) * (relativeEntropy ρ σ).toReal := by
  have hnn : 0 ≤ relativeEntropy ρ σ := hρ.relativeEntropy_nonneg hσ
  have hbot : relativeEntropy ρ σ ≠ ⊥ := fun h ↦ by simp [h] at hnn
  have hcoe : ((relativeEntropy ρ σ).toReal : EReal) = relativeEntropy ρ σ :=
    EReal.coe_toReal hfin hbot
  have h := hρ.traceDist_sq_le_half_relativeEntropy_ereal hσ
  rw [← hcoe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  simpa [one_div] using h

/-- **Base-2 quantum Pinsker's inequality**: for density matrices `ρ, σ : Matrix m m 𝕜` with
finite relative entropy `relativeEntropy ρ σ ≠ ⊤`,
`traceDist ρ σ ^ 2 ≤ (1 / 2) * ((relativeEntropy ρ σ).toReal / Real.log 2)`. -/
theorem IsDensityMatrix.traceDist_sq_le_half_relativeEntropyTwo {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    traceDist ρ σ ^ 2 ≤ (1 / 2 : ℝ) * ((relativeEntropy ρ σ).toReal / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrel_nn : 0 ≤ (relativeEntropy ρ σ).toReal :=
    EReal.toReal_nonneg (hρ.relativeEntropy_nonneg hσ)
  have hdiv : (relativeEntropy ρ σ).toReal ≤ (relativeEntropy ρ σ).toReal / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hrel_nn hlog2_le)
  exact (hρ.traceDist_sq_le_half_relativeEntropy hσ hfin).trans
    (mul_le_mul_of_nonneg_left hdiv (by norm_num))

end QuantumPinsker

/-! ### Section 3: Alicki–Fannes–Winter Continuity Inequalities -/

section AlickiFannesWinter

variable {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Alicki–Fannes–Winter continuity for classical-quantum conditional entropy**: for ensembles
`p : β → ℝ` (`0 ≤ p b`, `∑ b, p b = 1`) and density matrices `ρ b, σ b : Matrix α α 𝕜`,
`|S₂(A | B)_{ρ_AB} - S₂(A | B)_{σ_AB}| ≤ traceDist ρ_AB σ_AB * logb 2 |A| + 1`. -/
theorem IsDensityMatrix.abs_condVonNeumannEntropyTwo_sub_le_of_classicalQuantum
    {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    {ρ σ : β → Matrix α α 𝕜} (hρ : ∀ b, (ρ b).IsDensityMatrix)
    (hσ : ∀ b, (σ b).IsDensityMatrix) :
    let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    |ρ_AB.condVonNeumannEntropyTwo - σ_AB.condVonNeumannEntropyTwo| ≤
      traceDist ρ_AB σ_AB * Real.logb 2 (Fintype.card α) + 1 := by
  intro ρ_AB σ_AB
  have hSρ : ρ_AB.condVonNeumannEntropyTwo = ∑ b : β, p b * (ρ b).vonNeumannEntropyTwo := by
    rw [condVonNeumannEntropyTwo_def, condVonNeumannEntropy_classicalQuantumState p hρ,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [vonNeumannEntropyTwo_def, mul_div_assoc]
  have hSσ : σ_AB.condVonNeumannEntropyTwo = ∑ b : β, p b * (σ b).vonNeumannEntropyTwo := by
    rw [condVonNeumannEntropyTwo_def, condVonNeumannEntropy_classicalQuantumState p hσ,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [vonNeumannEntropyTwo_def, mul_div_assoc]
  have htd : traceDist ρ_AB σ_AB = ∑ b : β, p b * traceDist (ρ b) (σ b) := by
    dsimp only [ρ_AB, σ_AB]
    rw [traceDist_submatrix_equiv, classicalQuantumState_def, classicalQuantumState_def,
      traceDist_sum_smul_single_kronecker hp ρ σ]
  rw [hSρ, hSσ, htd, ← Finset.sum_sub_distrib]
  calc |∑ b : β, (p b * (ρ b).vonNeumannEntropyTwo - p b * (σ b).vonNeumannEntropyTwo)|
      ≤ ∑ b : β, |p b * (ρ b).vonNeumannEntropyTwo - p b * (σ b).vonNeumannEntropyTwo| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : β, p b * |(ρ b).vonNeumannEntropyTwo - (σ b).vonNeumannEntropyTwo| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp b)]
    _ ≤ ∑ b : β, p b * (traceDist (ρ b) (σ b) * Real.logb 2 (Fintype.card α) + 1) := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hp b)
        exact (hρ b).abs_vonNeumannEntropyTwo_sub_le (hσ b)
    _ = (∑ b : β, p b * traceDist (ρ b) (σ b)) * Real.logb 2 (Fintype.card α) + 1 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hp₁]

section ClassicalMutualInfoBridge

private lemma mutualInfo_toReal_diagonal_ofReal {u : α × β → ℝ}
    (hu : (diagonal fun z : α × β ↦ (u z : 𝕜)).IsDensityMatrix) :
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
    let hu' := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) u).mp hu
    let p : PMF (α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (u z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hu'.1 z, hu'.2, ENNReal.ofReal_one])
    (diagonal fun z : α × β ↦ (u z : 𝕜)).quantumMutualInfo =
      (InformationTheory.mutualInfo p.toMeasure).toReal := by
  intro _ _ _ _ hu' p
  have hptR : (diagonal fun z : α × β ↦ (u z : 𝕜)).partialTraceRight =
      diagonal fun a : α ↦ ((∑ b : β, u (a, b) : ℝ) : 𝕜) := by
    ext a₁ a₂
    simp only [partialTraceRight_apply, diagonal_apply]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · simp [ha]
  have hptL : (diagonal fun z : α × β ↦ (u z : 𝕜)).partialTraceLeft =
      diagonal fun b : β ↦ ((∑ a : α, u (a, b) : ℝ) : 𝕜) := by
    ext b₁ b₂
    simp only [partialTraceLeft_apply, diagonal_apply]
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · simp [hb]
  have hp_sing (a : α) (b : β) : p.toMeasure.real {(a, b)} = u (a, b) := by
    rw [MeasureTheory.Measure.real,
      p.toMeasure_apply_singleton (a, b) (measurableSet_singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hu'.1 (a, b))]
  have hp_fst (a : α) : p.toMeasure.fst.real {a} = ∑ b : β, u (a, b) := by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.fst_apply (measurableSet_singleton a)]
    have hpre : Prod.fst ⁻¹' ({a} : Set α) =
        ((Finset.univ.map ⟨fun b : β ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ :
          Finset (α × β)) : Set (α × β)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
        Finset.mem_univ, true_and, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨y, h.symm, rfl⟩, fun ⟨_, h, _⟩ ↦ h.symm⟩
    rw [hpre, ← MeasureTheory.sum_measure_singleton]
    simp only [Finset.sum_map,
      ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top p.toMeasure _]
    exact Finset.sum_congr rfl fun b _ ↦ hp_sing a b
  have hp_snd (b : β) : p.toMeasure.snd.real {b} = ∑ a : α, u (a, b) := by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.snd_apply (measurableSet_singleton b)]
    have hpre : Prod.snd ⁻¹' ({b} : Set β) =
        ((Finset.univ.map ⟨fun a : α ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ :
          Finset (α × β)) : Set (α × β)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
        Finset.mem_univ, true_and, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    rw [hpre, ← MeasureTheory.sum_measure_singleton]
    simp only [Finset.sum_map,
      ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top p.toMeasure _]
    exact Finset.sum_congr rfl fun a _ ↦ hp_sing a b
  rw [quantumMutualInfo_def, hptR, hptL, vonNeumannEntropy_diagonal_ofReal,
    vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_diagonal_ofReal,
    InformationTheory.toReal_mutualInfo_eq p.toMeasure,
    InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ by rw [hp_fst a]
    · exact Finset.sum_congr rfl fun b _ ↦ by rw [hp_snd b]
  · exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by rw [hp_sing a b]

/-- **Classical-classical mutual-information continuity under matching first marginal**: for
diagonal density matrices `ρ, σ` on `α × β` with `ρ.partialTraceRight = σ.partialTraceRight`,
`|I₂(A : B)_ρ - I₂(A : B)_σ| ≤ traceDist ρ σ * logb 2 |A| + 1`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classical_fst_eq
    {u v : α × β → ℝ}
    (hρ : (diagonal fun z : α × β ↦ (u z : 𝕜)).IsDensityMatrix)
    (hσ : (diagonal fun z : α × β ↦ (v z : 𝕜)).IsDensityMatrix)
    (hfst : (diagonal fun z : α × β ↦ (u z : 𝕜)).partialTraceRight =
      (diagonal fun z : α × β ↦ (v z : 𝕜)).partialTraceRight) :
    let ρ := diagonal fun z : α × β ↦ (u z : 𝕜)
    let σ := diagonal fun z : α × β ↦ (v z : 𝕜)
    |ρ.quantumMutualInfoTwo - σ.quantumMutualInfoTwo| ≤
      traceDist ρ σ * Real.logb 2 (Fintype.card α) + 1 := by
  intro ρ σ
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hu := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) u).mp hρ
  have hv := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) v).mp hσ
  let p : PMF (α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (u z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hu.1 z, hu.2, ENNReal.ofReal_one])
  let q : PMF (α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (v z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hv.1 z, hv.2, ENNReal.ofReal_one])
  have hfst_meas : p.toMeasure.fst = q.toMeasure.fst := by
    have hsum_eq (a : α) : ∑ b : β, u (a, b) = ∑ b : β, v (a, b) := by
      have ha := congr_fun₂ hfst a a
      simp only [partialTraceRight_apply, diagonal_apply, ↓reduceIte, ← RCLike.ofReal_sum] at ha
      simpa using RCLike.ofReal_injective (K := 𝕜) ha
    refine MeasureTheory.Measure.ext fun s _ ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← MeasureTheory.sum_measure_singleton,
      ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpre (r : PMF (α × β)) : r.toMeasure.fst {a} = ∑ b : β, r (a, b) := by
      rw [MeasureTheory.Measure.fst_apply (measurableSet_singleton a)]
      have hs : Prod.fst ⁻¹' ({a} : Set α) =
          ((Finset.univ.map ⟨fun b : β ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ :
            Finset (α × β)) : Set (α × β)) := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
          Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨y, h.symm, rfl⟩, fun ⟨_, h, _⟩ ↦ h.symm⟩
      rw [hs, ← MeasureTheory.sum_measure_singleton]
      simp [r.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      rfl
    rw [hpre p, hpre q]
    simp only [p, q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hu.1 (a, b),
      ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hv.1 (a, b), hsum_eq a]
  have htv : InformationTheory.pmfTVDist p q = traceDist ρ σ := by
    rw [InformationTheory.pmfTVDist_def, traceDist_diagonal_ofReal u v]
    have hsum : ∑ z : α × β, |(p z).toReal - (q z).toReal| = ∑ z : α × β, |u z - v z| :=
      Finset.sum_congr rfl fun z _ ↦ by
        simp [p, q, ENNReal.toReal_ofReal (hu.1 z), ENNReal.toReal_ofReal (hv.1 z)]
    rw [hsum]
    ring
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfoTwo_eq_div_log_two,
    mutualInfo_toReal_diagonal_ofReal (𝕜 := 𝕜) hρ,
    mutualInfo_toReal_diagonal_ofReal (𝕜 := 𝕜) hσ, ← htv]
  exact InformationTheory.abs_toReal_mutualInfo_div_log_two_sub_le_of_fst_eq hfst_meas

/-- **Classical-classical mutual-information continuity under matching second marginal**: for
diagonal density matrices `ρ, σ` on `α × β` with `ρ.partialTraceLeft = σ.partialTraceLeft`,
`|I₂(A : B)_ρ - I₂(A : B)_σ| ≤ traceDist ρ σ * logb 2 |B| + 1`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classical_snd_eq
    {u v : α × β → ℝ}
    (hρ : (diagonal fun z : α × β ↦ (u z : 𝕜)).IsDensityMatrix)
    (hσ : (diagonal fun z : α × β ↦ (v z : 𝕜)).IsDensityMatrix)
    (hsnd : (diagonal fun z : α × β ↦ (u z : 𝕜)).partialTraceLeft =
      (diagonal fun z : α × β ↦ (v z : 𝕜)).partialTraceLeft) :
    let ρ := diagonal fun z : α × β ↦ (u z : 𝕜)
    let σ := diagonal fun z : α × β ↦ (v z : 𝕜)
    |ρ.quantumMutualInfoTwo - σ.quantumMutualInfoTwo| ≤
      traceDist ρ σ * Real.logb 2 (Fintype.card β) + 1 := by
  intro ρ σ
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hu := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) u).mp hρ
  have hv := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) v).mp hσ
  let p : PMF (α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (u z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hu.1 z, hu.2, ENNReal.ofReal_one])
  let q : PMF (α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (v z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hv.1 z, hv.2, ENNReal.ofReal_one])
  have hsnd_meas : p.toMeasure.snd = q.toMeasure.snd := by
    have hsum_eq (b : β) : ∑ a : α, u (a, b) = ∑ a : α, v (a, b) := by
      have hb := congr_fun₂ hsnd b b
      simp only [partialTraceLeft_apply, diagonal_apply, ↓reduceIte, ← RCLike.ofReal_sum] at hb
      simpa using RCLike.ofReal_injective (K := 𝕜) hb
    refine MeasureTheory.Measure.ext fun s _ ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← MeasureTheory.sum_measure_singleton,
      ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpre (r : PMF (α × β)) : r.toMeasure.snd {b} = ∑ a : α, r (a, b) := by
      rw [MeasureTheory.Measure.snd_apply (measurableSet_singleton b)]
      have hs : Prod.snd ⁻¹' ({b} : Set β) =
          ((Finset.univ.map ⟨fun a : α ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ :
            Finset (α × β)) : Set (α × β)) := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
          Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
      rw [hs, ← MeasureTheory.sum_measure_singleton]
      simp [r.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      rfl
    rw [hpre p, hpre q]
    simp only [p, q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hu.1 (a, b),
      ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hv.1 (a, b), hsum_eq b]
  have htv : InformationTheory.pmfTVDist p q = traceDist ρ σ := by
    rw [InformationTheory.pmfTVDist_def, traceDist_diagonal_ofReal u v]
    have hsum : ∑ z : α × β, |(p z).toReal - (q z).toReal| = ∑ z : α × β, |u z - v z| :=
      Finset.sum_congr rfl fun z _ ↦ by
        simp [p, q, ENNReal.toReal_ofReal (hu.1 z), ENNReal.toReal_ofReal (hv.1 z)]
    rw [hsum]
    ring
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfoTwo_eq_div_log_two,
    mutualInfo_toReal_diagonal_ofReal (𝕜 := 𝕜) hρ,
    mutualInfo_toReal_diagonal_ofReal (𝕜 := 𝕜) hσ, ← htv]
  exact InformationTheory.abs_toReal_mutualInfo_div_log_two_sub_le_of_snd_eq hsnd_meas

end ClassicalMutualInfoBridge

section WinterContinuity

private lemma schattenNorm_one_eq_re_trace_pos_add_neg {H : Matrix α α 𝕜} (hH : H.IsHermitian) :
    schattenNorm 1 H =
      RCLike.re hH.posSemidefPart.trace + RCLike.re hH.neg.posSemidefPart.trace := by
  let S : Matrix α α 𝕜 := hH.posSemidefPart + hH.neg.posSemidefPart
  have hS : S.PosSemidef := hH.posSemidef_posSemidefPart.add hH.neg.posSemidef_posSemidefPart
  have hsq : Hᴴ * H = S * S := by
    dsimp only [S]
    conv_lhs => rw [hH.eq, ← hH.posSemidefPart_sub_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, hH.posSemidefPart_mul_neg, hH.neg_mul_posSemidefPart]
    abel
  have habs : CFC.sqrt (Hᴴ * H) = S := by
    rw [hsq]
    exact CFC.sqrt_mul_self S hS.nonneg
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, habs]
  simp only [S, trace_add, map_add]

private lemma condVonNeumannEntropy_swap_nonneg_of_blockDiagonal {Δ : Matrix (α × β) (α × β) 𝕜}
    (hΔ : Δ.PosSemidef)
    (hblock : ∀ a₁ a₂ b₁ b₂, b₁ ≠ b₂ → Δ (a₁, b₁) (a₂, b₂) = 0) :
    0 ≤ (Δ.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)).condVonNeumannEntropy := by
  let e : (β × α) ≃ (α × β) := Equiv.prodComm β α
  let M : β → Matrix α α 𝕜 := fun b ↦ Δ.submatrix (·, b) (·, b)
  have hM_psd (b : β) : (M b).PosSemidef := hΔ.submatrix _
  have hΔ'_eq : Δ.submatrix e e = ∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ M b := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [submatrix_apply, e, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.sum_apply,
      kronecker_apply, Matrix.single_apply, M]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_eq_single b₁ (fun c _ hc ↦ by simp [hc]) (by simp)]
      simp
    · rw [hblock a₁ a₂ b₁ b₂ hb]
      symm
      exact Finset.sum_eq_zero fun c _ ↦ by by_cases h1 : c = b₁ <;> simp [h1, hb]
  have hΔ'_L : (Δ.submatrix e e).partialTraceLeft = ∑ b : β, M b := by
    rw [hΔ'_eq]
    ext a₁ a₂
    simp only [partialTraceLeft_apply, Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp
  have hS_joint : (Δ.submatrix e e).vonNeumannEntropy = ∑ b : β, (M b).vonNeumannEntropy := by
    rw [hΔ'_eq]
    let W : β → Matrix (β × α) α 𝕜 := fun b ↦ Matrix.of fun p a ↦
      if p.1 = b ∧ p.2 = a then 1 else 0
    have hW_iso (b : β) : (W b)ᴴ * W b = 1 := by
      ext a₁ a₂
      simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp),
        Finset.sum_eq_single a₁ (fun a _ ha ↦ by simp [ha]) (by simp)]
      by_cases ha : a₁ = a₂ <;> simp [ha]
    have hM_mul_W (b : β) : (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c) * W b = W b * M b := by
      ext ⟨c, a⟩ a'
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply, W, Matrix.of_apply]
      by_cases hc : c = b
      · subst hc
        rw [Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
            (by simp),
          Finset.sum_eq_single a' (fun y _ hy ↦ by simp [hy]) (by simp),
          Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx]) (by simp),
          Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
            by_cases hxb : x = b
            · by_cases hy : y = a'
              · rw [hxb, hy, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, mul_one]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hc, zero_mul]
              · simp [hy]
            · simp [hxb],
          Finset.sum_eq_zero fun j _ ↦ by simp [hc]]
    have hsum_WW : ∑ b : β, W b * (W b)ᴴ = 1 := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply,
        Matrix.one_apply, Prod.ext_iff]
      rw [Finset.sum_eq_single b₁ (fun c _ hc ↦ by simp [hc.symm]) (by simp),
        Finset.sum_eq_single a₁ (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      by_cases hb : b₁ = b₂ <;> by_cases ha : a₁ = a₂ <;> simp [hb, ha, eq_comm]
    have hsum_herm : (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c).IsHermitian :=
      (hΔ'_eq ▸ (hΔ.submatrix e).isHermitian)
    have hcfc : cfc Real.negMulLog (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c) =
        ∑ b : β, W b * cfc Real.negMulLog (M b) * (W b)ᴴ := by
      calc cfc Real.negMulLog (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c)
          = cfc Real.negMulLog (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c) *
              ∑ b : β, W b * (W b)ᴴ := by rw [hsum_WW, Matrix.mul_one]
        _ = ∑ b : β, (cfc Real.negMulLog (∑ c : β, Matrix.single c c (1 : 𝕜) ⊗ₖ M c) *
              W b) * (W b)ᴴ := by simp only [Matrix.mul_sum, Matrix.mul_assoc]
        _ = _ := Finset.sum_congr rfl fun b _ ↦ by
            rw [hsum_herm.cfc_mul_eq_mul_cfc (hM_psd b).isHermitian (hM_mul_W b) Real.negMulLog]
    rw [vonNeumannEntropy_def, hcfc, trace_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [trace_conj_of_conjTranspose_mul_self (hW_iso b), ← vonNeumannEntropy_def]
  have hsum_le : (∑ b : β, M b).vonNeumannEntropy ≤ ∑ b : β, (M b).vonNeumannEntropy :=
    vonNeumannEntropy_sum_le Finset.univ fun b _ ↦ hM_psd b
  rw [condVonNeumannEntropy_def, hΔ'_L, hS_joint]
  linarith

private lemma condVonNeumannEntropy_swap_convex_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ρ Δ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) (hΔ : Δ.IsDensityMatrix) :
    let e : (β × α) ≃ (α × β) := Equiv.prodComm β α
    let ω : Matrix (α × β) (α × β) 𝕜 := (1 - s) • ρ + s • Δ
    (1 - s) * (ρ.submatrix e e).condVonNeumannEntropy +
        s * (Δ.submatrix e e).condVonNeumannEntropy ≤
      (ω.submatrix e e).condVonNeumannEntropy ∧
    (ω.submatrix e e).condVonNeumannEntropy ≤
      (1 - s) * (ρ.submatrix e e).condVonNeumannEntropy +
        s * (Δ.submatrix e e).condVonNeumannEntropy + Real.binEntropy s := by
  intro e ω
  let q : Bool → ℝ := fun c ↦ if c then s else 1 - s
  have hq_nn (c : Bool) : 0 ≤ q c := by cases c <;> simp [q] <;> linarith
  have hq_sum : ∑ c : Bool, q c = 1 := by simp [q]
  let M : Bool → Matrix (β × α) (β × α) 𝕜 :=
    fun c ↦ if c then Δ.submatrix e e else ρ.submatrix e e
  have hM_dm (c : Bool) : (M c).IsDensityMatrix := by
    cases c
    · simpa [M] using (isDensityMatrix_submatrix_equiv e).mpr hρ
    · simpa [M] using (isDensityMatrix_submatrix_equiv e).mpr hΔ
  let Ξ₀ : Matrix (Bool × (β × α)) (Bool × (β × α)) 𝕜 := classicalQuantumState q M
  let eΞ : (β × Bool × α) ≃ (Bool × (β × α)) :=
    (Equiv.prodAssoc β Bool α).symm.trans
      (((Equiv.prodComm β Bool).prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc Bool β α))
  let Ξ : Matrix (β × Bool × α) (β × Bool × α) 𝕜 := Ξ₀.submatrix eΞ eΞ
  have hΞ_dm : Ξ.IsDensityMatrix :=
    (isDensityMatrix_submatrix_equiv eΞ).mpr
      (isDensityMatrix_classicalQuantumState hq_nn hq_sum hM_dm)
  have heΞ_apply (b : β) (c : Bool) (a : α) : eΞ (b, c, a) = (c, (b, a)) := rfl
  have hΞ_ac : Ξ.marginalAC = ω.submatrix e e := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [marginalAC_apply, Ξ, submatrix_apply, heΞ_apply, Ξ₀, classicalQuantumState_apply,
      Fintype.sum_bool, ω, Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, q, M,
      ↓reduceIte, Bool.false_eq_true]
    ring
  have hΞ_bc : Ξ.marginalBC = classicalQuantumState q fun c ↦ (M c).partialTraceLeft := by
    ext ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
    simp only [marginalBC_apply, Ξ, submatrix_apply, heΞ_apply, Ξ₀, classicalQuantumState_apply,
      partialTraceLeft_apply]
    by_cases hc : c₁ = c₂
    · subst hc; simp [Finset.mul_sum]
    · simp [hc]
  have hΞ_L : Ξ.partialTraceLeft = Ξ.marginalBC := (marginalBC_def Ξ).symm
  have hS_Ξ : Ξ.vonNeumannEntropy =
      Real.binEntropy s + ((1 - s) * (ρ.submatrix e e).vonNeumannEntropy +
        s * (Δ.submatrix e e).vonNeumannEntropy) := by
    rw [vonNeumannEntropy_submatrix_equiv, vonNeumannEntropy_classicalQuantumState q hM_dm,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [q, M, ↓reduceIte, Bool.false_eq_true,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hS_bc : Ξ.marginalBC.vonNeumannEntropy =
      Real.binEntropy s + ((1 - s) * (ρ.submatrix e e).partialTraceLeft.vonNeumannEntropy +
        s * (Δ.submatrix e e).partialTraceLeft.vonNeumannEntropy) := by
    rw [hΞ_bc, vonNeumannEntropy_classicalQuantumState q fun c ↦ (hM_dm c).partialTraceLeft,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [q, M, ↓reduceIte, Bool.false_eq_true,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hΞ_cond : Ξ.condVonNeumannEntropy =
      (1 - s) * (ρ.submatrix e e).condVonNeumannEntropy +
        s * (Δ.submatrix e e).condVonNeumannEntropy := by
    rw [condVonNeumannEntropy_def, hΞ_L, hS_Ξ, hS_bc, condVonNeumannEntropy_def,
      condVonNeumannEntropy_def]
    ring
  have hlow := hΞ_dm.condQuantumMutualInfo_nonneg
  rw [condQuantumMutualInfo_eq_condVonNeumannEntropy_sub, hΞ_ac, hΞ_cond] at hlow
  refine ⟨by linarith, ?_⟩
  have hswap := condQuantumMutualInfo_eq_condVonNeumannEntropy_sub_swap Ξ
  dsimp only at hswap
  let e_swap : Bool × β × α ≃ β × Bool × α :=
    (Equiv.prodAssoc Bool β α).symm.trans
      (((Equiv.prodComm Bool β).prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc β Bool α))
  have he_swap_apply (c : Bool) (b : β) (a : α) : e_swap (c, b, a) = (b, c, a) := rfl
  have hS_bool : 0 ≤ (Ξ.submatrix e_swap e_swap).condVonNeumannEntropy := by
    have hΞs_eq : Ξ.submatrix e_swap e_swap = Ξ₀ := by
      ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
      simp only [Ξ, submatrix_apply, he_swap_apply, heΞ_apply]
    have hL : Ξ₀.partialTraceLeft = ∑ c : Bool, q c • M c := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp [Ξ₀, partialTraceLeft_apply, classicalQuantumState_apply, RCLike.real_smul_eq_coe_mul]
    rw [hΞs_eq, condVonNeumannEntropy_def, hL, vonNeumannEntropy_classicalQuantumState q hM_dm]
    have hmix := vonNeumannEntropy_sum_smul_le Finset.univ (fun c _ ↦ hq_nn c)
      (fun c _ ↦ (hM_dm c).posSemidef)
    simp_rw [(hM_dm _).re_trace, mul_one, Finset.sum_add_distrib] at hmix
    linarith
  have hbc_le : Ξ.marginalBC.condVonNeumannEntropy ≤ Real.binEntropy s := by
    have hbc_ptr : Ξ.marginalBC.partialTraceRight = diagonal fun c : Bool ↦ (q c : 𝕜) := by
      rw [hΞ_bc, partialTraceRight_classicalQuantumState]
      ext c₁ c₂
      by_cases hc : c₁ = c₂ <;> simp [hc, (hM_dm _).partialTraceLeft.trace]
    have hle := hΞ_dm.marginalBC.condVonNeumannEntropy_le_left
    rw [hbc_ptr, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_bool] at hle
    simpa [q, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm] using hle
  rw [condQuantumMutualInfo_eq_condVonNeumannEntropy_sub, hΞ_ac, hΞ_cond] at hswap
  linarith

/-- **Winter (2016) continuity bound for block-diagonal quantum mutual information**:
for density matrices `ρ, σ : Matrix (α × β) (α × β) 𝕜` that are `β`-block-diagonal and share
the same `B` marginal (`ρ.partialTraceLeft = σ.partialTraceLeft`),
`|I₂(A : B)_ρ - I₂(A : B)_σ| ≤ ε * logb 2 |B| + (1 + ε) * binEntropy (ε / (1 + ε)) / log 2`
where `ε = traceDist ρ σ`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_winter_of_blockDiagonal
    {ρ σ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hsnd : ρ.partialTraceLeft = σ.partialTraceLeft)
    (hblock_ρ : ∀ a₁ a₂ b₁ b₂, b₁ ≠ b₂ → ρ (a₁, b₁) (a₂, b₂) = 0)
    (hblock_σ : ∀ a₁ a₂ b₁ b₂, b₁ ≠ b₂ → σ (a₁, b₁) (a₂, b₂) = 0) :
    let ε := traceDist ρ σ
    |ρ.quantumMutualInfoTwo - σ.quantumMutualInfoTwo| ≤
      ε * Real.logb 2 (Fintype.card β) +
        (1 + ε) * (Real.binEntropy (ε / (1 + ε)) / Real.log 2) := by
  intro ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases (traceDist_nonneg ρ σ).eq_or_lt with hε0 | hε_pos
  · have htd0 : traceDist ρ σ = 0 := hε0.symm
    have hρσ : ρ = σ := traceDist_eq_zero_iff.mp htd0
    subst hρσ
    dsimp only [ε]
    rw [htd0]
    simp
  have hε : 0 < ε := hε_pos
  have h1ε : 0 < 1 + ε := by linarith
  let e : (β × α) ≃ (α × β) := Equiv.prodComm β α
  let H : Matrix (α × β) (α × β) 𝕜 := ρ - σ
  let Hb : β → Matrix α α 𝕜 := fun b ↦ H.submatrix (·, b) (·, b)
  have hHb (b : β) : (Hb b).IsHermitian := (hρ.isHermitian.sub hσ.isHermitian).submatrix _
  let Hplus : Matrix (α × β) (α × β) 𝕜 :=
    (∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ (hHb b).posSemidefPart).submatrix e.symm e.symm
  let Hminus : Matrix (α × β) (α × β) 𝕜 :=
    (∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ (hHb b).neg.posSemidefPart).submatrix e.symm e.symm
  have hHplus_psd : Hplus.PosSemidef := by
    refine (posSemidef_sum Finset.univ fun b _ ↦ ?_).submatrix _
    have hs : (Matrix.single b b (1 : 𝕜)).PosSemidef :=
      (show (Matrix.single b b (1 : 𝕜))ᴴ * Matrix.single b b 1 = Matrix.single b b 1 by
        rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]) ▸
        posSemidef_conjTranspose_mul_self _
    exact hs.kronecker (hHb b).posSemidef_posSemidefPart
  have hHminus_psd : Hminus.PosSemidef := by
    refine (posSemidef_sum Finset.univ fun b _ ↦ ?_).submatrix _
    have hs : (Matrix.single b b (1 : 𝕜)).PosSemidef :=
      (show (Matrix.single b b (1 : 𝕜))ᴴ * Matrix.single b b 1 = Matrix.single b b 1 by
        rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]) ▸
        posSemidef_conjTranspose_mul_self _
    exact hs.kronecker (hHb b).neg.posSemidef_posSemidefPart
  have hHplus_block (a₁ a₂ b₁ b₂) (hb : b₁ ≠ b₂) : Hplus (a₁, b₁) (a₂, b₂) = 0 := by
    simp only [Hplus, submatrix_apply, Matrix.sum_apply, e]
    exact Finset.sum_eq_zero fun b _ ↦ by by_cases h1 : b = b₁ <;> simp [h1, hb]
  have hHminus_block (a₁ a₂ b₁ b₂) (hb : b₁ ≠ b₂) : Hminus (a₁, b₁) (a₂, b₂) = 0 := by
    simp only [Hminus, submatrix_apply, Matrix.sum_apply, e]
    exact Finset.sum_eq_zero fun b _ ↦ by by_cases h1 : b = b₁ <;> simp [h1, hb]
  have hdiff_eq : Hplus - Hminus = ρ - σ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [Hplus, Hminus, Matrix.sub_apply, submatrix_apply, Matrix.sum_apply,
        kronecker_apply, Matrix.single_apply, e, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      rw [Finset.sum_eq_single b₁ (fun c _ hc ↦ by simp [hc]) (by simp),
        Finset.sum_eq_single b₁ (fun c _ hc ↦ by simp [hc]) (by simp)]
      simp only [↓reduceIte, and_self, one_mul]
      have hsub := congr_fun₂ (hHb b₁).posSemidefPart_sub_neg a₁ a₂
      simpa [Hb, H] using hsub
    · simp [hHplus_block a₁ a₂ b₁ b₂ hb, hHminus_block a₁ a₂ b₁ b₂ hb,
        hblock_ρ a₁ a₂ b₁ b₂ hb, hblock_σ a₁ a₂ b₁ b₂ hb]
  have htr_plus_sub_minus :
      RCLike.re Hplus.trace - RCLike.re Hminus.trace = 0 := by
    rw [← map_sub, ← trace_sub, hdiff_eq, trace_sub, hρ.trace, hσ.trace, sub_self, map_zero]
  have htr_plus_add_minus :
      RCLike.re Hplus.trace + RCLike.re Hminus.trace = 2 * ε := by
    have hH_block : H.submatrix e e = ∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ Hb b := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [submatrix_apply, e, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.sum_apply,
        kronecker_apply, Matrix.single_apply, Hb]
      by_cases hb : b₁ = b₂
      · subst hb
        rw [Finset.sum_eq_single b₁ (fun c _ hc ↦ by simp [hc]) (by simp)]
        simp
      · have hH0 : H (a₁, b₁) (a₂, b₂) = 0 := by
          simp [H, hblock_ρ a₁ a₂ b₁ b₂ hb, hblock_σ a₁ a₂ b₁ b₂ hb]
        rw [hH0]
        symm
        exact Finset.sum_eq_zero fun c _ ↦ by by_cases h1 : c = b₁ <;> simp [h1, hb]
    have hnorm : schattenNorm 1 H = ∑ b : β, schattenNorm 1 (Hb b) := by
      have htd : traceDist (H.submatrix e e) 0 = traceDist H 0 := by
        simpa using traceDist_submatrix_equiv e H (0 : Matrix (α × β) (α × β) 𝕜)
      rw [traceDist_def, traceDist_def, sub_zero, sub_zero, div_eq_div_iff (by norm_num)
        (by norm_num)] at htd
      have h1 : schattenNorm 1 H = schattenNorm 1 (H.submatrix e e) := by linarith
      rw [h1, hH_block, schattenNorm_one_sum_single_kronecker]
    have h2ε : 2 * ε = schattenNorm 1 H := by
      dsimp only [ε]
      rw [traceDist_def]
      change 2 * (schattenNorm 1 H / 2) = schattenNorm 1 H
      ring
    have htr_sum {M : β → Matrix α α 𝕜} :
        RCLike.re ((∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ M b).submatrix e.symm e.symm).trace =
          ∑ b : β, RCLike.re (M b).trace := by
      have hsub_tr : ((∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ M b).submatrix
          e.symm e.symm).trace = (∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ M b).trace := by
        simp only [Matrix.trace, diag_apply, submatrix_apply]
        exact e.symm.sum_comp fun p ↦ (∑ b : β, Matrix.single b b (1 : 𝕜) ⊗ₖ M b) p p
      rw [hsub_tr, trace_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [trace_kronecker, trace_single_eq_same, one_mul]
    rw [h2ε, hnorm]
    dsimp only [Hplus, Hminus]
    rw [htr_sum, htr_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ (schattenNorm_one_eq_re_trace_pos_add_neg (hHb b)).symm
  have htr_plus : Hplus.trace = (ε : 𝕜) := by
    have hre : RCLike.re Hplus.trace = ε := by linarith
    have him := (RCLike.le_iff_re_im.mp hHplus_psd.trace_nonneg).2
    exact RCLike.ext (by simpa using hre) (by simpa using him.symm)
  have htr_minus : Hminus.trace = (ε : 𝕜) := by
    have hre : RCLike.re Hminus.trace = ε := by linarith
    have him := (RCLike.le_iff_re_im.mp hHminus_psd.trace_nonneg).2
    exact RCLike.ext (by simpa using hre) (by simpa using him.symm)
  let Δplus : Matrix (α × β) (α × β) 𝕜 := ε⁻¹ • Hplus
  let Δminus : Matrix (α × β) (α × β) 𝕜 := ε⁻¹ • Hminus
  have hΔplus_dm : Δplus.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hHplus_psd.smul (inv_nonneg.mpr hε.le), ?_⟩
    rw [trace_smul, htr_plus, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hε.ne', RCLike.ofReal_one]
  have hΔminus_dm : Δminus.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hHminus_psd.smul (inv_nonneg.mpr hε.le), ?_⟩
    rw [trace_smul, htr_minus, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hε.ne', RCLike.ofReal_one]
  have hΔplus_nn : 0 ≤ (Δplus.submatrix e e).condVonNeumannEntropy :=
    condVonNeumannEntropy_swap_nonneg_of_blockDiagonal hΔplus_dm.posSemidef fun a₁ a₂ b₁ b₂ hb ↦
      by simp [Δplus, hHplus_block a₁ a₂ b₁ b₂ hb]
  have hΔminus_nn : 0 ≤ (Δminus.submatrix e e).condVonNeumannEntropy :=
    condVonNeumannEntropy_swap_nonneg_of_blockDiagonal hΔminus_dm.posSemidef fun a₁ a₂ b₁ b₂ hb ↦
      by simp [Δminus, hHminus_block a₁ a₂ b₁ b₂ hb]
  have hΔplus_le : (Δplus.submatrix e e).condVonNeumannEntropy ≤ Real.log (Fintype.card β) :=
    ((isDensityMatrix_submatrix_equiv e).mpr hΔplus_dm).condVonNeumannEntropy_le_log_card
  have hΔminus_le : (Δminus.submatrix e e).condVonNeumannEntropy ≤ Real.log (Fintype.card β) :=
    ((isDensityMatrix_submatrix_equiv e).mpr hΔminus_dm).condVonNeumannEntropy_le_log_card
  let s : ℝ := ε / (1 + ε)
  have hs0 : 0 < s := div_pos hε h1ε
  have hs1 : s < 1 := (div_lt_one h1ε).mpr (by linarith)
  have h1s_eq : 1 - s = (1 + ε)⁻¹ := by dsimp only [s]; field_simp [h1ε.ne']; ring
  have hω_eq : (1 - s) • ρ + s • Δminus = (1 - s) • σ + s • Δplus := by
    have hsm : s • Δminus = (1 + ε)⁻¹ • Hminus := by
      dsimp only [s, Δminus]
      rw [smul_smul, show ε / (1 + ε) * ε⁻¹ = (1 + ε)⁻¹ by field_simp [hε.ne', h1ε.ne']]
    have hsp : s • Δplus = (1 + ε)⁻¹ • Hplus := by
      dsimp only [s, Δplus]
      rw [smul_smul, show ε / (1 + ε) * ε⁻¹ = (1 + ε)⁻¹ by field_simp [hε.ne', h1ε.ne']]
    rw [h1s_eq, hsm, hsp, ← smul_add, ← smul_add]
    congr 1
    calc ρ + Hminus = σ + (ρ - σ) + Hminus := by abel
      _ = σ + (Hplus - Hminus) + Hminus := by rw [hdiff_eq]
      _ = σ + Hplus := by abel
  have hb1 := condVonNeumannEntropy_swap_convex_bounds hs0 hs1 hρ hΔminus_dm
  have hb2 := condVonNeumannEntropy_swap_convex_bounds hs0 hs1 hσ hΔplus_dm
  dsimp only at hb1 hb2
  rw [hω_eq] at hb1
  have hsub_nat :
      |(ρ.submatrix e e).condVonNeumannEntropy - (σ.submatrix e e).condVonNeumannEntropy| ≤
        ε * Real.log (Fintype.card β) + (1 + ε) * Real.binEntropy (ε / (1 + ε)) := by
    have hmul_bound (A B Δ₁ Δ₂ : Matrix (α × β) (α × β) 𝕜)
        (hlo : (1 - s) * (A.submatrix e e).condVonNeumannEntropy +
          s * (Δ₁.submatrix e e).condVonNeumannEntropy ≤
          (((1 - s) • σ + s • Δplus).submatrix e e).condVonNeumannEntropy)
        (hhi : (((1 - s) • σ + s • Δplus).submatrix e e).condVonNeumannEntropy ≤
          (1 - s) * (B.submatrix e e).condVonNeumannEntropy +
            s * (Δ₂.submatrix e e).condVonNeumannEntropy + Real.binEntropy s)
        (h1nn : 0 ≤ (Δ₁.submatrix e e).condVonNeumannEntropy)
        (h2le : (Δ₂.submatrix e e).condVonNeumannEntropy ≤ Real.log (Fintype.card β)) :
        (A.submatrix e e).condVonNeumannEntropy - (B.submatrix e e).condVonNeumannEntropy ≤
          ε * Real.log (Fintype.card β) + (1 + ε) * Real.binEntropy s := by
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
      have hstep1 : (1 - s) * ((A.submatrix e e).condVonNeumannEntropy -
          (B.submatrix e e).condVonNeumannEntropy) ≤
          s * Real.log (Fintype.card β) + Real.binEntropy s := by
        nlinarith [mul_le_mul_of_nonneg_left h1nn hs0.le,
          mul_le_mul_of_nonneg_left h2le hs0.le]
      have hmul := mul_le_mul_of_nonneg_left hstep1 h1ε.le
      have hleft : (1 + ε) * ((1 - s) * ((A.submatrix e e).condVonNeumannEntropy -
          (B.submatrix e e).condVonNeumannEntropy)) =
          (A.submatrix e e).condVonNeumannEntropy - (B.submatrix e e).condVonNeumannEntropy := by
        rw [h1s_eq, ← mul_assoc, mul_inv_cancel₀ h1ε.ne', one_mul]
      have hright : (1 + ε) * (s * Real.log (Fintype.card β) + Real.binEntropy s) =
          ε * Real.log (Fintype.card β) + (1 + ε) * Real.binEntropy s := by
        dsimp only [s]
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1ε.ne']
      linarith
    have hupper := hmul_bound ρ σ Δminus Δplus hb1.1 hb2.2 hΔminus_nn hΔplus_le
    have hlower := hmul_bound σ ρ Δplus Δminus hb2.1 hb1.2 hΔplus_nn hΔminus_le
    rw [abs_sub_le_iff]
    exact ⟨hupper, hlower⟩
  have hmi_eq (τ : Matrix (α × β) (α × β) 𝕜) :
      τ.quantumMutualInfo = τ.partialTraceLeft.vonNeumannEntropy -
        (τ.submatrix e e).condVonNeumannEntropy := by
    rw [quantumMutualInfo_def, condVonNeumannEntropy_def, vonNeumannEntropy_submatrix_equiv e]
    have hL : (τ.submatrix e e).partialTraceLeft = τ.partialTraceRight := by
      ext a₁ a₂; simp [e]
    rw [hL]
    ring
  have hdiff_mi : |ρ.quantumMutualInfo - σ.quantumMutualInfo| =
      |(ρ.submatrix e e).condVonNeumannEntropy - (σ.submatrix e e).condVonNeumannEntropy| := by
    rw [hmi_eq ρ, hmi_eq σ, hsnd]
    have hneg : (σ.partialTraceLeft.vonNeumannEntropy - (ρ.submatrix e e).condVonNeumannEntropy) -
        (σ.partialTraceLeft.vonNeumannEntropy - (σ.submatrix e e).condVonNeumannEntropy) =
        -((ρ.submatrix e e).condVonNeumannEntropy - (σ.submatrix e e).condVonNeumannEntropy) := by
      ring
    rw [hneg, abs_neg]
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfoTwo_eq_div_log_two, ← sub_div,
    abs_div, abs_of_pos hlog2, div_le_iff₀ hlog2, hdiff_mi]
  calc |(ρ.submatrix e e).condVonNeumannEntropy - (σ.submatrix e e).condVonNeumannEntropy|
      ≤ ε * Real.log (Fintype.card β) + (1 + ε) * Real.binEntropy (ε / (1 + ε)) := hsub_nat
    _ = (ε * Real.logb 2 (Fintype.card β) +
          (1 + ε) * (Real.binEntropy (ε / (1 + ε)) / Real.log 2)) * Real.log 2 := by
        rw [Real.logb]
        field_simp [hlog2.ne']

/-- **Winter (2016) continuity bound for classical-quantum mutual information**: for ensembles
`p : β → ℝ` (`0 ≤ p b`, `∑ b, p b = 1`) and density matrices `ρ b, σ b : Matrix α α 𝕜`,
`|I₂(A : B)_{ρ_AB} - I₂(A : B)_{σ_AB}| ≤`
`ε * logb 2 |B| + (1 + ε) * binEntropy (ε / (1 + ε)) / log 2` where `ε = traceDist ρ_AB σ_AB`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_winter_of_classicalQuantum
    {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    {ρ σ : β → Matrix α α 𝕜} (hρ : ∀ b, (ρ b).IsDensityMatrix)
    (hσ : ∀ b, (σ b).IsDensityMatrix) :
    let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    let ε := traceDist ρ_AB σ_AB
    |ρ_AB.quantumMutualInfoTwo - σ_AB.quantumMutualInfoTwo| ≤
      ε * Real.logb 2 (Fintype.card β) +
        (1 + ε) * (Real.binEntropy (ε / (1 + ε)) / Real.log 2) := by
  intro ρ_AB σ_AB ε
  have hρ_dm : ρ_AB.IsDensityMatrix := (isDensityMatrix_submatrix_equiv _).mpr
    (isDensityMatrix_classicalQuantumState hp hp₁ hρ)
  have hσ_dm : σ_AB.IsDensityMatrix := (isDensityMatrix_submatrix_equiv _).mpr
    (isDensityMatrix_classicalQuantumState hp hp₁ hσ)
  have hsnd : ρ_AB.partialTraceLeft = σ_AB.partialTraceLeft := by
    ext b₁ b₂
    simp only [ρ_AB, σ_AB, partialTraceLeft_apply, submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, classicalQuantumState_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, ← Finset.mul_sum]
      have htrρ : ∑ a : α, ρ b₁ a a = 1 := (hρ b₁).trace
      have htrσ : ∑ a : α, σ b₁ a a = 1 := (hσ b₁).trace
      rw [htrρ, htrσ]
    · simp [hb]
  have hblock (τ : β → Matrix α α 𝕜) (a₁ a₂ b₁ b₂) (hb : b₁ ≠ b₂) :
      ((classicalQuantumState p τ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β))
        (a₁, b₁) (a₂, b₂) = 0 := by
    simp [hb]
  exact hρ_dm.abs_quantumMutualInfoTwo_sub_le_winter_of_blockDiagonal hσ_dm hsnd
    (hblock ρ) (hblock σ)

/-- **Small-distance Alicki–Fannes–Winter bound (`+ 1` bit form)** for classical-quantum mutual
information whenever `(1 + ε) * (binEntropy (ε / (1 + ε)) / log 2) ≤ 1`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classicalQuantum_small
    {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    {ρ σ : β → Matrix α α 𝕜} (hρ : ∀ b, (ρ b).IsDensityMatrix)
    (hσ : ∀ b, (σ b).IsDensityMatrix)
    (hsmall :
      let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
      let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
      let ε := traceDist ρ_AB σ_AB
      (1 + ε) * (Real.binEntropy (ε / (1 + ε)) / Real.log 2) ≤ 1) :
    let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    |ρ_AB.quantumMutualInfoTwo - σ_AB.quantumMutualInfoTwo| ≤
      traceDist ρ_AB σ_AB * Real.logb 2 (Fintype.card β) + 1 := by
  intro ρ_AB σ_AB
  exact (abs_quantumMutualInfoTwo_sub_le_winter_of_classicalQuantum hp hp₁ hρ hσ).trans
    (add_le_add le_rfl hsmall)

private lemma mul_binEntropy_div_le_log_two_of_four_mul_le_one {ε : ℝ}
    (h0 : 0 ≤ ε) (h4 : 4 * ε ≤ 1) :
    (1 + ε) * Real.binEntropy (ε / (1 + ε)) ≤ Real.log 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.negMulLog x - Real.negMulLog (1 + x)
  have hg_eq {x : ℝ} (hx : 0 ≤ x) :
      (1 + x) * Real.binEntropy (x / (1 + x)) = g x := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [g]
    have h1x : 0 < 1 + x := by linarith
    have h1sub : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp [h1x.ne']; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub, Real.negMulLog, Real.negMulLog,
      Real.log_div hx_pos.ne' h1x.ne', Real.log_div one_ne_zero h1x.ne', Real.log_one]
    dsimp only [g]
    simp only [Real.negMulLog]
    field_simp [h1x.ne']
    ring
  have hg_cont : Continuous g :=
    Real.continuous_negMulLog.sub
      (Real.continuous_negMulLog.comp (continuous_const.add continuous_id))
  have hderiv {x : ℝ} (hx : x ∈ interior (Set.Icc (0 : ℝ) (1 / 4))) :
      HasDerivAt g (Real.log (1 + x) - Real.log x) x := by
    rw [interior_Icc, Set.mem_Ioo] at hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 := Real.hasDerivAt_negMulLog hx.1.ne'
    have hd2 := (Real.hasDerivAt_negMulLog h1x).comp x ((hasDerivAt_id x).const_add 1)
    exact (hd1.fun_sub hd2).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) hg_cont.continuousOn ?_ ?_
    · intro x hx
      exact (hderiv hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv hx).deriv]
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact sub_nonneg.mpr (Real.log_le_log hx.1 (by linarith))
  have hε_le : g ε ≤ g (1 / 4) :=
    hg_mono ⟨h0, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  have hg14 : g (1 / 4) ≤ Real.log 2 := by
    have h4eq : 4 * g (1 / 4) = Real.log (3125 / 256) := by
      have h5 : Real.log ((5 / 4 : ℝ) ^ 5) = 5 * Real.log (5 / 4) := by
        simp [Real.log_pow]
      dsimp only [g]
      simp only [Real.negMulLog]
      calc 4 * (-(1 / 4 : ℝ) * Real.log (1 / 4) -
              -(1 + 1 / 4 : ℝ) * Real.log (1 + 1 / 4))
          = 5 * Real.log (5 / 4) - Real.log (1 / 4) := by
              rw [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num]; ring
        _ = Real.log ((5 / 4 : ℝ) ^ 5) - Real.log (1 / 4) := by rw [h5]
        _ = Real.log ((5 / 4 : ℝ) ^ 5 / (1 / 4)) :=
            (Real.log_div (by positivity) (by norm_num)).symm
        _ = Real.log (3125 / 256) := by norm_num
    have hlog_le : Real.log (3125 / 256) ≤ 4 * Real.log 2 := by
      have h2 : Real.log ((2 : ℝ) ^ 4) = 4 * Real.log 2 := by simp [Real.log_pow]
      rw [← h2]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  exact (hg_eq h0).trans_le (hε_le.trans hg14)

/-- **Small-distance Alicki–Fannes–Winter bound (`4 ε ≤ 1` form)** for classical-quantum mutual
information: if `4 * traceDist ρ_AB σ_AB ≤ 1`, then
`|I₂(A : B)_{ρ_AB} - I₂(A : B)_{σ_AB}| ≤ traceDist ρ_AB σ_AB * logb 2 |B| + 1`. -/
theorem IsDensityMatrix.abs_quantumMutualInfoTwo_sub_le_of_classicalQuantum_of_four_mul_le_one
    {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    {ρ σ : β → Matrix α α 𝕜} (hρ : ∀ b, (ρ b).IsDensityMatrix)
    (hσ : ∀ b, (σ b).IsDensityMatrix)
    (hsmall :
      let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
      let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
      4 * traceDist ρ_AB σ_AB ≤ 1) :
    let ρ_AB := (classicalQuantumState p ρ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    let σ_AB := (classicalQuantumState p σ).submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
    |ρ_AB.quantumMutualInfoTwo - σ_AB.quantumMutualInfoTwo| ≤
      traceDist ρ_AB σ_AB * Real.logb 2 (Fintype.card β) + 1 := by
  refine abs_quantumMutualInfoTwo_sub_le_of_classicalQuantum_small hp hp₁ hρ hσ ?_
  dsimp only
  rw [← mul_div_assoc, div_le_one (Real.log_pos one_lt_two)]
  exact mul_binEntropy_div_le_log_two_of_four_mul_le_one (traceDist_nonneg _ _) hsmall

end WinterContinuity

end AlickiFannesWinter

end Matrix

end

end
