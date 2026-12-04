module

public import PaperLib.Geometry.CRHypersurface.SegreMatrix

/-!
# Smoothness of Real Graphed Hypersurfaces and Segre--Levi Nondegeneracy Equivalence

Layer 3 bridge between the intrinsic CR geometry of a real graphed hypersurface
$\Gamma_{n, \Theta}(U_0) \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ (under the
intrinsic reality identity `TauCeti.IsRealGraphingFunCn1At`) and the holomorphic differential
algebra of its $(n + 1) \times (n + 1)$ Segre--Levi matrix:
1. Unit-modulus identity $|\partial_{\underline{t}_{n+1}} \Theta(\kappa_n(p))| = 1$
   (`TauCeti.norm_partialDerivTBarCn1_last_eq_one`) and local smooth real-analytic CR hypersurface
   regularity (`TauCeti.exists_isRealAnalyticCRHypersurface_graphedHypersurfaceTBar_nhd`).
2. Equivalence between intrinsic CR Levi nondegeneracy `PaperLib.IsCRLeviNondegenerateAt` at
   $p \in \Gamma_{n, \Theta}(U_0)$ and Segre--Levi nondegeneracy
   `TauCeti.IsLeviNondegenerateCn1At` at $\kappa_n(p)$
   (`TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At`),
   together with its scalar $n = 1$ specialization on $\mathbb{C}^2$
   (`TauCeti.isCRLeviNondegenerateAt_graphedHypersurface_iff_isLeviNondegenerateC2At`).

## Main declarations

- `TauCeti.norm_partialDerivTBarCn1_last_eq_one`,
  `TauCeti.exists_isRealAnalyticCRHypersurface_graphedHypersurfaceTBar_nhd`.
- `TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At`,
  `TauCeti.isCRLeviNondegenerateAt_graphedHypersurface_iff_isLeviNondegenerateC2At`.
-/

@[expose] public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ContDiff

namespace TauCeti

open PaperLib

/-! ### Part 1: Holomorphic/Antiholomorphic Splitting of `conjTBar` -/

section ConjTBarSplitting

private noncomputable def κPlusCLM (n : ℕ) :
    ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
  (ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ)).comp
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)

private lemma κPlusCLM_apply (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κPlusCLM n q = (q.1, 0) := rfl

private noncomputable def κMinusCLM (n : ℕ) :
    ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (0, (conjTBar n q).2)
      map_add' := fun p q ↦ Prod.ext (add_zero 0).symm (by rw [conjTBar_add]; rfl)
      map_smul' := fun r q ↦ Prod.ext (smul_zero r).symm (funext fun μ ↦
        Fin.lastCases
          (by simp only [conjTBar_snd_last, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
                star_mul', Complex.star_def, Complex.conj_ofReal, RingHom.id_apply])
          (fun j ↦ by
            simp only [conjTBar_snd_castSucc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
              Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
              RingHom.id_apply]) μ) }
    1 fun q ↦ by
      rw [one_mul]
      exact max_le (by simp [norm_nonneg q]) ((le_max_right _ _).trans (norm_conjTBar n q).le)

private lemma κMinusCLM_apply (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κMinusCLM n q = (0, (conjTBar n q).2) := rfl

private noncomputable def κCLM (n : ℕ) :
    ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
  (κPlusCLM n).restrictScalars ℝ + κMinusCLM n

private lemma κCLM_apply (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κCLM n q = conjTBar n q := by
  change (q.1, (0 : Fin (n + 1) → ℂ)) + ((0 : Fin n → ℂ), (conjTBar n q).2) = conjTBar n q
  rw [Prod.mk_add_mk, add_zero, zero_add, conjTBar_def]

private lemma κMinusCLM_I_smul (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κMinusCLM n (Complex.I • q) = -(Complex.I • κMinusCLM n q) := by
  refine Prod.ext (by simp [κMinusCLM_apply]) (funext fun μ ↦ ?_)
  exact Fin.lastCases (by simp [κMinusCLM_apply, smul_eq_mul, star_mul'])
    (fun j ↦ by simp [κMinusCLM_apply, smul_eq_mul, star_mul']) μ

private lemma κCLM_I_smul (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κCLM n (Complex.I • q) = Complex.I • κPlusCLM n q - Complex.I • κMinusCLM n q := by
  change κPlusCLM n (Complex.I • q) + κMinusCLM n (Complex.I • q) = _
  rw [(κPlusCLM n).map_smul, κMinusCLM_I_smul, sub_eq_add_neg]

private lemma κPlusCLM_eq_sum_dirZCn1 (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κPlusCLM n q = ∑ k : Fin n, q.1 k • dirZCn1 k := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun μ ↦ ?_)
  · rw [κPlusCLM_apply, Prod.fst_sum, Finset.sum_apply]; simp [Pi.single_apply]
  · rw [κPlusCLM_apply, Prod.snd_sum, Finset.sum_apply]; simp

private lemma κMinusCLM_eq_sum_dirTBarCn1 (n : ℕ) (q : (Fin n → ℂ) × ℂ) :
    κMinusCLM n q = ∑ μ : Fin (n + 1), (conjTBar n q).2 μ • dirTBarCn1 μ := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun ν ↦ ?_)
  · rw [κMinusCLM_apply, Prod.fst_sum, Finset.sum_apply]; simp
  · rw [κMinusCLM_apply, Prod.snd_sum, Finset.sum_apply]; simp [Pi.single_apply]

private lemma κCLM_zero_snd (n : ℕ) (δ : ℂ) :
    κCLM n (0, δ) = star δ • dirTBarCn1 (Fin.last n) := by
  rw [κCLM_apply]
  refine Prod.ext (funext fun _ ↦ by simp)
    (funext fun μ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) μ)

/-- Bijection between $(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ and
$\mathrm{Fin}\, (n + 1) \to \mathbb{C}$ given by $v \mapsto (\kappa_n(v))_2$. -/
private def conjSndEquiv (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃ (Fin (n + 1) → ℂ) where
  toFun v := (conjTBar n v).2
  invFun η := (fun j ↦ star (η (Fin.castSucc j)), star (η (Fin.last n)))
  left_inv v := Prod.ext (funext fun j ↦ by simp) (by simp)
  right_inv η := funext fun μ ↦ Fin.lastCases (by simp) (fun j ↦ by simp) μ

private lemma conjSndEquiv_zero (n : ℕ) : conjSndEquiv n 0 = 0 := by
  change (conjTBar n 0).2 = 0
  rw [conjTBar_zero]
  rfl

end ConjTBarSplitting

/-! ### Part 2: Origin Involution, Multiplier `c`, and Local Defining Function -/

section OriginAnalysis

private def graphInvolution (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (q : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (q.1, Θ (conjTBar n q))

private lemma graphInvolution_zero {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) :
    graphInvolution n Θ 0 = 0 := by
  simp [graphInvolution, hΘ0]

private lemma analyticAt_graphInvolution {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ : AnalyticAt ℂ Θ 0) :
    AnalyticAt ℝ (graphInvolution n Θ) 0 :=
  analyticAt_fst.prod
    (hΘ.restrictScalars.comp_of_eq (analyticAt_real_conjTBar n 0) (conjTBar_zero n))

private lemma graphInvolution_comp_self_eventuallyEq {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hreal : IsRealGraphingFunCn1At n Θ 0) :
    (graphInvolution n Θ ∘ graphInvolution n Θ) =ᶠ[𝓝 0] id := by
  have ht : Tendsto (conjTBar n) (𝓝 0) (𝓝 0) := by
    simpa [conjTBar_zero] using (continuous_conjTBar n).tendsto 0
  filter_upwards [ht.eventually (isRealGraphingFunCn1At_iff.mp hreal)] with q hq
  have harg :
      ((fun j ↦ star ((conjTBar n q).2 (Fin.castSucc j)),
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) (conjTBar n q).1 (Θ (conjTBar n q)) μ)) :
          (Fin n → ℂ) × (Fin (n + 1) → ℂ)) =
        conjTBar n (graphInvolution n Θ q) := by
    refine Prod.ext (funext fun j ↦ by simp [graphInvolution])
      (funext fun μ ↦ Fin.lastCases (by simp [graphInvolution])
        (fun j ↦ by simp [graphInvolution]) μ)
  rw [conjGraphingFunCn1_def, harg, conjTBar_snd_last] at hq
  exact Prod.ext rfl (star_inj.mp hq)

private noncomputable def graphInvolutionFDeriv (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) :
    ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ).prod
    (((fderiv ℂ Θ 0).restrictScalars ℝ).comp (κCLM n))

private lemma graphInvolutionFDeriv_apply (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (v : (Fin n → ℂ) × ℂ) :
    graphInvolutionFDeriv n Θ v = (v.1, fderiv ℂ Θ 0 (κCLM n v)) := rfl

private lemma hasFDerivAt_graphInvolution_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0) :
    HasFDerivAt (graphInvolution n Θ) (graphInvolutionFDeriv n Θ) 0 := by
  have hΘ_fd : HasFDerivAt Θ ((fderiv ℂ Θ 0).restrictScalars ℝ) (κCLM n 0) := by
    rw [map_zero]
    exact hΘ.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun q ↦ Θ (conjTBar n q))
      (((fderiv ℂ Θ 0).restrictScalars ℝ).comp (κCLM n)) 0 := by
    simpa only [Function.comp_def, κCLM_apply] using hΘ_fd.comp 0 (κCLM n).hasFDerivAt
  exact (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ).hasFDerivAt.prodMk hcomp

private lemma graphInvolutionFDeriv_comp_self {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    (graphInvolutionFDeriv n Θ).comp (graphInvolutionFDeriv n Θ) =
      ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) := by
  have hd0 := hasFDerivAt_graphInvolution_zero hΘ
  have hd0' : HasFDerivAt (graphInvolution n Θ) (graphInvolutionFDeriv n Θ)
      (graphInvolution n Θ 0) := by
    rwa [graphInvolution_zero hΘ0]
  have hdc := hd0'.comp 0 hd0
  exact hdc.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq
    (graphInvolution_comp_self_eventuallyEq hreal))

private lemma graphInvolutionFDeriv_involutive {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    graphInvolutionFDeriv n Θ (graphInvolutionFDeriv n Θ v) = v := by
  simpa using ContinuousLinearMap.ext_iff.mp (graphInvolutionFDeriv_comp_self hΘ0 hΘ hreal) v

private lemma graphInvolutionFDeriv_zero_snd (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (δ : ℂ) :
    graphInvolutionFDeriv n Θ (0, δ) =
      (0, partialDerivTBarCn1 (Fin.last n) Θ 0 * star δ) := by
  rw [graphInvolutionFDeriv_apply, κCLM_zero_snd, map_smul, smul_eq_mul, mul_comm,
    partialDerivTBarCn1_def, dirDeriv_def]

private lemma mul_star_partialDerivTBarCn1_last_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    partialDerivTBarCn1 (Fin.last n) Θ 0 * star (partialDerivTBarCn1 (Fin.last n) Θ 0) = 1 := by
  have hinv := graphInvolutionFDeriv_involutive hΘ0 hΘ hreal (0, 1)
  rw [graphInvolutionFDeriv_zero_snd, star_one, mul_one, graphInvolutionFDeriv_zero_snd] at hinv
  exact (Prod.ext_iff.mp hinv).2

private lemma norm_partialDerivTBarCn1_last_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    ‖partialDerivTBarCn1 (Fin.last n) Θ 0‖ = 1 := by
  have h1 := congr_arg norm (mul_star_partialDerivTBarCn1_last_zero hΘ0 hΘ hreal)
  rw [norm_mul, norm_star, norm_one, ← sq] at h1
  nlinarith [norm_nonneg (partialDerivTBarCn1 (Fin.last n) Θ 0)]

private lemma partialDerivTBarCn1_last_zero_ne_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    partialDerivTBarCn1 (Fin.last n) Θ 0 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_partialDerivTBarCn1_last_zero hΘ0 hΘ hreal]; exact one_ne_zero)

private lemma mul_star_sub_graphInvolutionFDeriv_snd {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    partialDerivTBarCn1 (Fin.last n) Θ 0 * star (v - graphInvolutionFDeriv n Θ v).2 =
      -(v - graphInvolutionFDeriv n Θ v).2 := by
  let L₀ := graphInvolutionFDeriv n Θ
  let y := v - L₀ v
  have hLy1 : L₀ y = -y := by
    dsimp only [y]; rw [map_sub, graphInvolutionFDeriv_involutive hΘ0 hΘ hreal v, neg_sub]
  have hLy2 : L₀ y = (0, partialDerivTBarCn1 (Fin.last n) Θ 0 * star y.2) := by
    conv_lhs => rw [show y = (0, y.2) from Prod.ext (sub_self v.1) rfl]
    exact graphInvolutionFDeriv_zero_snd n Θ y.2
  exact (Prod.ext_iff.mp (hLy2.symm.trans hLy1)).2

/-- Key identity relating the holomorphic and antiholomorphic parts of $L_0$ at the origin:
$u \cdot \overline{v_2 - D\Theta(0)(\kappa_n^+ v)} = D\Theta(0)(\kappa_n^- v)$. -/
private lemma mul_star_holo_residual_eq_anti {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    partialDerivTBarCn1 (Fin.last n) Θ 0 * star (v.2 - fderiv ℂ Θ 0 (κPlusCLM n v)) =
      fderiv ℂ Θ 0 (κMinusCLM n v) := by
  let u := partialDerivTBarCn1 (Fin.last n) Θ 0
  let α := v.2 - fderiv ℂ Θ 0 (κPlusCLM n v)
  let β := fderiv ℂ Θ 0 (κMinusCLM n v)
  have h1 : (v - graphInvolutionFDeriv n Θ v).2 = α - β := by
    change v.2 - fderiv ℂ Θ 0 (κPlusCLM n v + κMinusCLM n v) = α - β
    rw [map_add]
    dsimp only [α, β]
    ring
  have h2 : (Complex.I • v - graphInvolutionFDeriv n Θ (Complex.I • v)).2 =
      Complex.I * (α + β) := by
    change Complex.I * v.2 - fderiv ℂ Θ 0 (κCLM n (Complex.I • v)) = Complex.I * (α + β)
    rw [κCLM_I_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [α, β]
    ring
  have eq1 := mul_star_sub_graphInvolutionFDeriv_snd hΘ0 hΘ hreal v
  have eq2 := mul_star_sub_graphInvolutionFDeriv_snd hΘ0 hΘ hreal (Complex.I • v)
  rw [h1, star_sub] at eq1
  rw [h2, star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, star_add] at eq2
  have hsum : Complex.I * (2 * (u * star α - β)) = 0 := by
    linear_combination Complex.I * eq1 - eq2
  have h2I : (Complex.I : ℂ) * 2 ≠ 0 := mul_ne_zero Complex.I_ne_zero two_ne_zero
  have hzero : u * star α - β = 0 := by
    apply (mul_eq_zero.mp (show (Complex.I * 2) * (u * star α - β) = 0 by
      linear_combination hsum)).resolve_left h2I
  exact sub_eq_zero.mp hzero

private noncomputable def graphMultiplier (u : ℂ) : ℂ :=
  @ite _ (u = 1) (Classical.propDecidable _) (-Complex.I) (1 - star u)

private lemma graphMultiplier_ne_zero (u : ℂ) : graphMultiplier u ≠ 0 := by
  classical
  dsimp only [graphMultiplier]
  split_ifs with hu
  · exact neg_ne_zero.mpr Complex.I_ne_zero
  · intro h0
    have hst : star u = 1 := (sub_eq_zero.mp h0).symm
    exact hu (by simpa using congr_arg star hst)

private lemma graphMultiplier_mul {u : ℂ} (hu : u * star u = 1) :
    graphMultiplier u * u = -star (graphMultiplier u) := by
  classical
  dsimp only [graphMultiplier]
  split_ifs with h1
  · subst h1
    simp
  · rw [sub_mul, one_mul, mul_comm (star u) u, hu, star_sub, star_one, star_star, neg_sub]

private lemma star_graphMultiplier_mul_residual {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    star (graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      (v - graphInvolutionFDeriv n Θ v).2) =
      graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
        (v - graphInvolutionFDeriv n Θ v).2 := by
  let u := partialDerivTBarCn1 (Fin.last n) Θ 0
  let c := graphMultiplier u
  have hcu : star c = -(c * u) := by
    dsimp only [c, u]
    linear_combination
      graphMultiplier_mul (mul_star_partialDerivTBarCn1_last_zero hΘ0 hΘ hreal)
  change star (c * (v - graphInvolutionFDeriv n Θ v).2) = c * (v - graphInvolutionFDeriv n Θ v).2
  rw [star_mul', hcu]
  linear_combination -c * mul_star_sub_graphInvolutionFDeriv_snd hΘ0 hΘ hreal v

private lemma im_graphMultiplier_mul_residual_eq_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    (graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      (v - graphInvolutionFDeriv n Θ v).2).im = 0 := by
  have h := congr_arg Complex.im (star_graphMultiplier_mul_residual hΘ0 hΘ hreal v)
  simp only [Complex.star_def, conj_im] at h
  linarith

private noncomputable def graphComplexDefFun (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (q : (Fin n → ℂ) × ℂ) : ℂ :=
  graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) * (q.2 - Θ (conjTBar n q))

private noncomputable def graphRealDefFun (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (q : (Fin n → ℂ) × ℂ) : ℝ :=
  (graphComplexDefFun n Θ q).re

private noncomputable def graphImagDefFun (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (q : (Fin n → ℂ) × ℂ) : ℝ :=
  (graphComplexDefFun n Θ q).im

private lemma graphRealDefFun_zero {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) :
    graphRealDefFun n Θ 0 = 0 := by
  simp [graphRealDefFun, graphComplexDefFun, hΘ0]

private lemma analyticOnNhd_graphComplexDefFun {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {U : Set ((Fin n → ℂ) × (Fin (n + 1) → ℂ))} (hΘ : AnalyticOnNhd ℂ Θ U) :
    AnalyticOnNhd ℝ (graphComplexDefFun n Θ) (conjTBar n ⁻¹' U) := by
  intro q hq
  have hΘq : AnalyticAt ℝ (fun y ↦ Θ (conjTBar n y)) q :=
    (hΘ (conjTBar n q) hq).restrictScalars.comp (analyticAt_real_conjTBar n q)
  exact analyticAt_const.mul (analyticAt_snd.sub hΘq)

private lemma hasFDerivAt_graphComplexDefFun_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0) :
    HasFDerivAt (graphComplexDefFun n Θ)
      ((ContinuousLinearMap.mulLeftRight ℝ ℂ
          (graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0)) 1).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).comp
          (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) - graphInvolutionFDeriv n Θ))) 0 := by
  have hd_diff : HasFDerivAt (fun q ↦ q - graphInvolution n Θ q)
      (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) - graphInvolutionFDeriv n Θ) 0 :=
    (hasFDerivAt_id 0).sub (hasFDerivAt_graphInvolution_zero hΘ)
  have hd_snd := (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).hasFDerivAt.comp 0 hd_diff
  have hd_mul := (ContinuousLinearMap.mulLeftRight ℝ ℂ
    (graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0)) 1).hasFDerivAt.comp 0 hd_snd
  exact hd_mul.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ by simp [graphComplexDefFun, graphInvolution])

private lemma fderiv_graphRealDefFun_zero_apply {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0)
    (v : (Fin n → ℂ) × ℂ) :
    fderiv ℝ (graphRealDefFun n Θ) 0 v =
      (graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
        (v - graphInvolutionFDeriv n Θ v).2).re := by
  have hd : HasFDerivAt (graphRealDefFun n Θ) _ 0 :=
    Complex.reCLM.hasFDerivAt.comp 0 (hasFDerivAt_graphComplexDefFun_zero hΘ)
  rw [hd.fderiv]
  change (graphMultiplier _ * (v - graphInvolutionFDeriv n Θ v).2 * 1).re = _
  rw [mul_one]

private lemma fderiv_graphImagDefFun_zero_eq_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    fderiv ℝ (graphImagDefFun n Θ) 0 = 0 := by
  have hd : HasFDerivAt (graphImagDefFun n Θ) _ 0 :=
    Complex.imCLM.hasFDerivAt.comp 0 (hasFDerivAt_graphComplexDefFun_zero hΘ)
  rw [hd.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [zero_apply]
  change (graphMultiplier _ * (v - graphInvolutionFDeriv n Θ v).2 * 1).im = 0
  rw [mul_one]
  exact im_graphMultiplier_mul_residual_eq_zero hΘ0 hΘ hreal v

private lemma fderiv_graphRealDefFun_zero_ne_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    fderiv ℝ (graphRealDefFun n Θ) 0 ≠ 0 := by
  let u := partialDerivTBarCn1 (Fin.last n) Θ 0
  let c := graphMultiplier u
  have hc_ne : c ≠ 0 := graphMultiplier_ne_zero u
  have hcu : c * u = -star c :=
    graphMultiplier_mul (mul_star_partialDerivTBarCn1_last_zero hΘ0 hΘ hreal)
  intro h0
  have heval : fderiv ℝ (graphRealDefFun n Θ) 0 (0, star c) = 0 := by rw [h0]; rfl
  rw [fderiv_graphRealDefFun_zero_apply hΘ, graphInvolutionFDeriv_zero_snd, star_star] at heval
  have hprod : c * ((0, star c) - ((0 : Fin n → ℂ), u * c)).2 = 2 * (c * star c) := by
    change c * (star c - u * c) = 2 * (c * star c)
    linear_combination -(hcu * c)
  change (c * ((0, star c) - ((0 : Fin n → ℂ), u * c)).2).re = 0 at heval
  rw [hprod, Complex.star_def, Complex.mul_conj] at heval
  have hpos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc_ne
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero] at heval
  linarith

/-- Existence of an open neighborhood $W \subseteq U_0$ of $0$ on which `graphRealDefFun n Θ` is
real-analytic and cuts out `graphedHypersurfaceTBar n Θ W` exactly. -/
private lemma exists_open_defining_nhd_zero {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0U₀ : (0 : (Fin n → ℂ) × ℂ) ∈ U₀)
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    ∃ W ⊆ U₀, IsOpen W ∧ (0 : (Fin n → ℂ) × ℂ) ∈ W ∧
      AnalyticOnNhd ℝ (graphRealDefFun n Θ) W ∧
      AnalyticOnNhd ℝ (graphImagDefFun n Θ) W ∧
      graphedHypersurfaceTBar n Θ W = {q ∈ W | graphRealDefFun n Θ q = 0} := by
  let σ := graphInvolution n Θ
  let L₀ := graphInvolutionFDeriv n Θ
  let Ψ : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun q ↦ q + L₀ (σ q)
  have hΨ_an : AnalyticAt ℝ Ψ 0 :=
    analyticAt_id.add ((L₀.analyticAt (σ 0)).comp (analyticAt_graphInvolution hΘ))
  let twoEquiv : ((Fin n → ℂ) × ℂ) ≃L[ℝ] ((Fin n → ℂ) × ℂ) :=
    Units.mk0 (2 : ℝ) two_ne_zero • ContinuousLinearEquiv.refl ℝ ((Fin n → ℂ) × ℂ)
  have hΨ_fd : fderiv ℝ Ψ 0 = (twoEquiv : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ)) := by
    have hd : HasFDerivAt Ψ
        (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) + L₀.comp L₀) 0 :=
      (hasFDerivAt_id 0).add (L₀.hasFDerivAt.comp 0 (hasFDerivAt_graphInvolution_zero hΘ))
    rw [hd.fderiv, graphInvolutionFDeriv_comp_self hΘ0 hΘ hreal]
    ext v <;> simp [twoEquiv, two_smul]
  obtain ⟨eΨ, heΨ_coe, h0_src, _, _, _⟩ :=
    hΨ_an.exists_openPartialHomeomorph hΨ_fd univ_mem
  obtain ⟨UΘ, hUΘ_nhds, hΘ_on⟩ := hΘ.exists_mem_nhds_analyticOnNhd
  obtain ⟨UΘ', hUΘ'_sub, hUΘ'_open, h0UΘ'⟩ := _root_.mem_nhds_iff.mp hUΘ_nhds
  obtain ⟨U_inv, hU_inv_sub, hU_inv_open, h0_inv⟩ :=
    _root_.mem_nhds_iff.mp (graphInvolution_comp_self_eventuallyEq hreal)
  have hσ0_src : σ 0 ∈ eΨ.source := by dsimp only [σ]; rwa [graphInvolution_zero hΘ0]
  obtain ⟨U_σ, hU_σ_sub, hU_σ_open, h0_σ⟩ := _root_.mem_nhds_iff.mp
    ((analyticAt_graphInvolution hΘ).continuousAt.preimage_mem_nhds
      (eΨ.open_source.mem_nhds hσ0_src))
  let W : Set ((Fin n → ℂ) × ℂ) :=
    U₀ ∩ (conjTBar n ⁻¹' UΘ') ∩ eΨ.source ∩ U_σ ∩ U_inv
  have hWo : IsOpen W :=
    ((((hU₀.inter (hUΘ'_open.preimage (continuous_conjTBar n))).inter eΨ.open_source).inter
      hU_σ_open).inter hU_inv_open)
  have h0W : (0 : (Fin n → ℂ) × ℂ) ∈ W :=
    ⟨⟨⟨⟨h0U₀, by simpa using h0UΘ'⟩, h0_src⟩, h0_σ⟩, h0_inv⟩
  have hF_an : AnalyticOnNhd ℝ (graphComplexDefFun n Θ) W :=
    (analyticOnNhd_graphComplexDefFun hΘ_on).mono fun q hq ↦ hUΘ'_sub hq.1.1.1.2
  refine ⟨W, fun q hq ↦ hq.1.1.1.1, hWo, h0W,
    fun q hq ↦ (Complex.reCLM.analyticAt _).comp (hF_an q hq),
    fun q hq ↦ (Complex.imCLM.analyticAt _).comp (hF_an q hq), ?_⟩
  ext q
  simp only [mem_graphedHypersurfaceTBar_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hqW
  refine ⟨fun hq_eq ↦ by simp [graphRealDefFun, graphComplexDefFun, ← hq_eq], fun hρ0 ↦ ?_⟩
  let u := partialDerivTBarCn1 (Fin.last n) Θ 0
  let c := graphMultiplier u
  let δ : ℂ := q.2 - Θ (conjTBar n q)
  have hσσ : σ (σ q) = q := hU_inv_sub hqW.2
  have hq_sub_σ : q - σ q = (0, δ) := Prod.ext (sub_self q.1) rfl
  have hΨ_diff : Ψ q - Ψ (σ q) = (0, δ - u * star δ) := by
    have h1 : Ψ q - Ψ (σ q) = (q - σ q) - L₀ (q - σ q) := by
      dsimp only [Ψ]; rw [hσσ, map_sub]; abel
    rw [h1, hq_sub_σ, graphInvolutionFDeriv_zero_snd]
    exact Prod.ext (sub_zero 0) rfl
  have hcu : c * u = -star c :=
    graphMultiplier_mul (mul_star_partialDerivTBarCn1_last_zero hΘ0 hΘ hreal)
  have hc_prod : c * (δ - u * star δ) = 2 * (graphRealDefFun n Θ q : ℂ) := by
    have hre2 : c * δ + star (c * δ) = 2 * ((c * δ).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]; push_cast; ring
    have hlin : c * (δ - u * star δ) = c * δ + star (c * δ) := by
      rw [star_mul']; linear_combination -(hcu * star δ)
    exact hlin.trans hre2
  rw [hρ0, ofReal_zero, mul_zero] at hc_prod
  have hδ0 : δ - u * star δ = 0 :=
    (mul_eq_zero.mp hc_prod).resolve_left (graphMultiplier_ne_zero u)
  rw [hδ0] at hΨ_diff
  have hΨ_eq : eΨ q = eΨ (σ q) := by
    rw [heΨ_coe]
    exact sub_eq_zero.mp (hΨ_diff.trans (Prod.mk_zero_zero))
  exact (Prod.ext_iff.mp (eΨ.injOn hqW.1.1.2 (hU_σ_sub hqW.1.2) hΨ_eq)).2

end OriginAnalysis

/-! ### Part 3: CR Tangent Space, Levi Form Identity, and Origin Nondegeneracy Equivalence -/

section OriginLeviEquivalence

private lemma mem_crHypersurfaceTangent_zero_iff_holo_and_anti {n : ℕ}
    {U₀ W : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hWo : IsOpen W) (h0W : (0 : (Fin n → ℂ) × ℂ) ∈ W) (hWU₀ : W ⊆ U₀)
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (hρ_an : AnalyticOnNhd ℝ (graphRealDefFun n Θ) W)
    (hset : graphedHypersurfaceTBar n Θ W = {q ∈ W | graphRealDefFun n Θ q = 0})
    (v : (Fin n → ℂ) × ℂ) :
    (v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 ↔
      v.2 = fderiv ℂ Θ 0 (κPlusCLM n v)) ∧
    (v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 ↔
      (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) 0 = 0) := by
  have hset_U₀ : graphedHypersurfaceTBar n Θ U₀ ∩ W = {q ∈ W | graphRealDefFun n Θ q = 0} := by
    rw [← hset]
    ext q
    simp only [mem_inter_iff, mem_graphedHypersurfaceTBar_iff]
    exact ⟨fun ⟨⟨_, hq⟩, hqW⟩ ↦ ⟨hqW, hq⟩, fun ⟨hqW, hq⟩ ↦ ⟨⟨hWU₀ hqW, hq⟩, hqW⟩⟩
  have hrtan := realTangentSpaceCn1_eq_ker_fderiv hWo h0W hρ_an hset_U₀
    (graphRealDefFun_zero hΘ0) (fderiv_graphRealDefFun_zero_ne_zero hΘ0 hΘ hreal)
  have hmem_real : ∀ w : (Fin n → ℂ) × ℂ,
      w ∈ realTangentSpaceCn1 n (graphedHypersurfaceTBar n Θ U₀) 0 ↔
        (w - graphInvolutionFDeriv n Θ w).2 = 0 := by
    intro w
    rw [hrtan, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      fderiv_graphRealDefFun_zero_apply hΘ]
    let z := graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      (w - graphInvolutionFDeriv n Θ w).2
    have hz_im : z.im = 0 := im_graphMultiplier_mul_residual_eq_zero hΘ0 hΘ hreal w
    have hz_iff : z.re = 0 ↔ z = 0 :=
      ⟨fun hre ↦ Complex.ext hre hz_im, fun hz ↦ by simp [hz]⟩
    rw [hz_iff, mul_eq_zero]
    exact or_iff_right (graphMultiplier_ne_zero _)
  let u := partialDerivTBarCn1 (Fin.last n) Θ 0
  let α := v.2 - fderiv ℂ Θ 0 (κPlusCLM n v)
  let β := fderiv ℂ Θ 0 (κMinusCLM n v)
  have hu_ne : u ≠ 0 := partialDerivTBarCn1_last_zero_ne_zero hΘ0 hΘ hreal
  have hrel : u * star α = β := mul_star_holo_residual_eq_anti hΘ0 hΘ hreal v
  have hαβ : α = 0 ↔ β = 0 := by
    rw [← hrel, mul_eq_zero, or_iff_right hu_ne, star_eq_zero]
  have h1 : (v - graphInvolutionFDeriv n Θ v).2 = α - β := by
    change v.2 - fderiv ℂ Θ 0 (κPlusCLM n v + κMinusCLM n v) = α - β
    rw [map_add]
    ring
  have h2 : (Complex.I • v - graphInvolutionFDeriv n Θ (Complex.I • v)).2 =
      Complex.I * (α + β) := by
    change Complex.I * v.2 - fderiv ℂ Θ 0 (κCLM n (Complex.I • v)) = Complex.I * (α + β)
    rw [κCLM_I_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcr_α : v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 ↔ α = 0 := by
    rw [mem_crHypersurfaceTangent_iff, hmem_real v, hmem_real (Complex.I • v), h1, h2,
      mul_eq_zero, or_iff_right Complex.I_ne_zero]
    constructor
    · rintro ⟨hsub, hadd⟩
      linear_combination (hsub + hadd) / 2
    · intro hα0
      have hβ0 : β = 0 := hαβ.mp hα0
      simp [hα0, hβ0]
  have hβ_mat : β = (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) 0 := by
    dsimp only [β]
    rw [κMinusCLM_eq_sum_dirTBarCn1, map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, smul_eq_mul, leviMatrixCn1_zero, partialDerivTBarCn1_def, dirDeriv_def, mul_comm]
    rfl
  exact ⟨hcr_α.trans sub_eq_zero, hcr_α.trans (hαβ.trans (by rw [hβ_mat]))⟩

private lemma leviForm_graphImagDefFun_eq_zero {n : ℕ}
    {U₀ W : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hWo : IsOpen W) (h0W : (0 : (Fin n → ℂ) × ℂ) ∈ W) (hWU₀ : W ⊆ U₀)
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0)
    (hρ_an : AnalyticOnNhd ℝ (graphRealDefFun n Θ) W)
    (hρ_im_an : AnalyticOnNhd ℝ (graphImagDefFun n Θ) W)
    (hset : graphedHypersurfaceTBar n Θ W = {q ∈ W | graphRealDefFun n Θ q = 0})
    {v w : (Fin n → ℂ) × ℂ}
    (hv : v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0)
    (hw : w ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0) :
    leviForm (graphImagDefFun n Θ) 0 v w = 0 := by
  have hfd_ne := fderiv_graphRealDefFun_zero_ne_zero hΘ0 hΘ hreal
  have hρ0 := graphRealDefFun_zero hΘ0
  have hzero : ∀ᶠ y in 𝓝 0, graphRealDefFun n Θ y = 0 → graphImagDefFun n Θ y = 0 := by
    filter_upwards [hWo.mem_nhds h0W] with y hyW hy0
    have hy_gr : y ∈ graphedHypersurfaceTBar n Θ W := hset.symm ▸ ⟨hyW, hy0⟩
    simp [graphImagDefFun, graphComplexDefFun, ← hy_gr.2]
  obtain ⟨h, hh_an, hmul⟩ := exists_analyticAt_mul_eq_of_zero_on_levelSet hWo h0W hρ_an hρ0
    hfd_ne (hρ_im_an 0 h0W) hzero
  have hh0 : h 0 = 0 := by
    have hd_prod : HasFDerivAt (h * graphRealDefFun n Θ)
        (h 0 • fderiv ℝ (graphRealDefFun n Θ) 0 +
          graphRealDefFun n Θ 0 • fderiv ℝ h 0) 0 := by
      simpa [add_comm] using hh_an.differentiableAt.hasFDerivAt.mul
        (hρ_an 0 h0W).differentiableAt.hasFDerivAt
    have hd_im := hd_prod.congr_of_eventuallyEq hmul
    have hfeq := hd_im.fderiv.symm.trans (fderiv_graphImagDefFun_zero_eq_zero hΘ0 hΘ hreal)
    rw [hρ0, zero_smul, add_zero, smul_eq_zero] at hfeq
    exact hfeq.resolve_right hfd_ne
  have hset_U₀ : graphedHypersurfaceTBar n Θ U₀ ∩ W = {q ∈ W | graphRealDefFun n Θ q = 0} := by
    rw [← hset]
    ext q
    simp only [mem_inter_iff, mem_graphedHypersurfaceTBar_iff]
    exact ⟨fun ⟨⟨_, hq⟩, hqW⟩ ↦ ⟨hqW, hq⟩, fun ⟨hqW, hq⟩ ↦ ⟨⟨hWU₀ hqW, hq⟩, hqW⟩⟩
  have hker := crHypersurfaceTangent_eq_ker_extendRCLike hWo h0W hρ_an hset_U₀ hρ0 hfd_ne
  have hv0 : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphRealDefFun n Θ) 0) v = 0 :=
    LinearMap.mem_ker.mp (hker ▸ hv)
  have hw0 : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphRealDefFun n Θ) 0) w = 0 :=
    LinearMap.mem_ker.mp (hker ▸ hw)
  rw [leviForm_congr_of_eventuallyEq hmul,
    leviForm_mul_apply hh_an.contDiffAt (hρ_an 0 h0W).contDiffAt]
  simp [hh0, hρ0, hv0, hw0]

private lemma fderiv_fderiv_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : E) :
    fderiv ℝ (fderiv ℝ T) x = 0 :=
  ((hasFDerivAt_const T x).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ T.fderiv)).fderiv

private lemma fderiv_fderiv_comp_clm_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) {φ : E → F} {x : E} (hφ : ContDiffAt ℝ 2 φ x) (a b : E) :
    fderiv ℝ (fderiv ℝ (T ∘ φ)) x a b = T (fderiv ℝ (fderiv ℝ φ) x a b) := by
  have hc := fderiv_fderiv_comp_apply T.contDiff.contDiffAt hφ a b
  rw [fderiv_fderiv_clm, T.fderiv] at hc
  simpa using hc

private lemma fderiv_fderiv_graphComplexDefFun_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0)
    (x y : (Fin n → ℂ) × ℂ) :
    fderiv ℝ (fderiv ℝ (graphComplexDefFun n Θ)) 0 x y =
      -graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
        fderiv ℂ (fderiv ℂ Θ) 0 (κCLM n x) (κCLM n y) := by
  let c := graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0)
  let L_c : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ c 1
  let L_snd : ((Fin n → ℂ) × ℂ) →L[ℝ] ℂ := L_c.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ)
  have hΘ_c2 : ContDiffAt ℂ 2 Θ 0 := hΘ.contDiffAt
  have hκ0 : κCLM n 0 = 0 := map_zero (κCLM n)
  have hΘκ_c2 : ContDiffAt ℝ 2 (Θ ∘ κCLM n) 0 :=
    (hκ0.symm ▸ hΘ_c2.restrict_scalars ℝ).comp 0 (κCLM n).contDiff.contDiffAt
  have hL_Θκ : ContDiffAt ℝ 2 (L_c ∘ (Θ ∘ κCLM n)) 0 :=
    L_c.contDiff.contDiffAt.comp 0 hΘκ_c2
  have hfn_eq : graphComplexDefFun n Θ = fun q ↦ -((L_c ∘ (Θ ∘ κCLM n)) q) - (-L_snd) q := by
    ext q
    change c * (q.2 - Θ (conjTBar n q)) = -(c * Θ (κCLM n q) * 1) - -(c * q.2 * 1)
    rw [κCLM_apply]
    ring
  have hdiff_ev : ∀ᶠ q in 𝓝 (0 : (Fin n → ℂ) × ℂ),
      DifferentiableAt ℝ (fun z ↦ -((L_c ∘ (Θ ∘ κCLM n)) z)) q :=
    (hL_Θκ.neg.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  rw [hfn_eq, fderiv_fderiv_sub_clm hdiff_ev (-L_snd)]
  have hneg2 : fderiv ℝ (fderiv ℝ (fun q ↦ -((L_c ∘ (Θ ∘ κCLM n)) q))) 0 =
      -fderiv ℝ (fderiv ℝ (L_c ∘ (Θ ∘ κCLM n))) 0 := by
    have hfd1 : fderiv ℝ (fun q ↦ -((L_c ∘ (Θ ∘ κCLM n)) q)) =
        -fderiv ℝ (L_c ∘ (Θ ∘ κCLM n)) := funext fun _ ↦ fderiv_neg
    rw [hfd1, fderiv_neg]
  rw [hneg2, neg_apply, neg_apply, fderiv_fderiv_comp_clm_left L_c hΘκ_c2]
  have hc2 := fderiv_fderiv_comp_apply (f := Θ) (φ := κCLM n) (b := 0)
    (hκ0.symm ▸ hΘ_c2.restrict_scalars ℝ) (κCLM n).contDiff.contDiffAt x y
  rw [fderiv_fderiv_clm, (κCLM n).fderiv, hκ0, zero_apply, zero_apply, map_zero, add_zero,
    hΘ_c2.fderiv_fderiv_restrictScalars_apply] at hc2
  rw [hc2]
  change -(c * fderiv ℂ (fderiv ℂ Θ) 0 (κCLM n x) (κCLM n y) * 1) = _
  ring

private lemma leviForm_real_add_I_imag_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0)
    (v w : (Fin n → ℂ) × ℂ) :
    leviForm (graphRealDefFun n Θ) 0 v w +
        Complex.I * leviForm (graphImagDefFun n Θ) 0 v w =
      -graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
        fderiv ℂ (fderiv ℂ Θ) 0 (κMinusCLM n v) (κPlusCLM n w) := by
  let F := graphComplexDefFun n Θ
  have hF_c2 : ContDiffAt ℝ 2 F 0 :=
    (analyticAt_const.mul (analyticAt_snd.sub
      (hΘ.restrictScalars.comp_of_eq (analyticAt_real_conjTBar n 0) (conjTBar_zero n)))).contDiffAt
  have hre2 : ∀ a b, fderiv ℝ (fderiv ℝ (graphRealDefFun n Θ)) 0 a b =
      (fderiv ℝ (fderiv ℝ F) 0 a b).re :=
    fun a b ↦ fderiv_fderiv_comp_clm_left Complex.reCLM hF_c2 a b
  have him2 : ∀ a b, fderiv ℝ (fderiv ℝ (graphImagDefFun n Θ)) 0 a b =
      (fderiv ℝ (fderiv ℝ F) 0 a b).im :=
    fun a b ↦ fderiv_fderiv_comp_clm_left Complex.imCLM hF_c2 a b
  have hcomb : leviForm (graphRealDefFun n Θ) 0 v w +
      Complex.I * leviForm (graphImagDefFun n Θ) 0 v w =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) 0 v w +
        fderiv ℝ (fderiv ℝ F) 0 (Complex.I • v) (Complex.I • w) +
        Complex.I * fderiv ℝ (fderiv ℝ F) 0 (Complex.I • v) w -
        Complex.I * fderiv ℝ (fderiv ℝ F) 0 v (Complex.I • w)) := by
    apply Complex.ext
    · simp only [add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
        re_leviForm_apply, im_leviForm_apply, hre2, him2]
      simp; ring
    · simp only [add_im, mul_im, I_re, I_im, zero_mul, one_mul,
        re_leviForm_apply, im_leviForm_apply, hre2, him2]
      simp; ring
  rw [hcomb,
    fderiv_fderiv_graphComplexDefFun_zero hΘ v w,
    fderiv_fderiv_graphComplexDefFun_zero hΘ (Complex.I • v) (Complex.I • w),
    fderiv_fderiv_graphComplexDefFun_zero hΘ (Complex.I • v) w,
    fderiv_fderiv_graphComplexDefFun_zero hΘ v (Complex.I • w),
    κCLM_I_smul n v, κCLM_I_smul n w]
  change (4 : ℂ)⁻¹ * (-graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      fderiv ℂ (fderiv ℂ Θ) 0 (κPlusCLM n v + κMinusCLM n v) (κPlusCLM n w + κMinusCLM n w) +
    -graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      fderiv ℂ (fderiv ℂ Θ) 0 (Complex.I • κPlusCLM n v - Complex.I • κMinusCLM n v)
        (Complex.I • κPlusCLM n w - Complex.I • κMinusCLM n w) +
    Complex.I * (-graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      fderiv ℂ (fderiv ℂ Θ) 0 (Complex.I • κPlusCLM n v - Complex.I • κMinusCLM n v)
        (κPlusCLM n w + κMinusCLM n w)) -
    Complex.I * (-graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
      fderiv ℂ (fderiv ℂ Θ) 0 (κPlusCLM n v + κMinusCLM n v)
        (Complex.I • κPlusCLM n w - Complex.I • κMinusCLM n w))) = _
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma sndFDeriv_κMinus_κPlus_eq_leviMatrix {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hΘ : AnalyticAt ℂ Θ 0)
    (v w : (Fin n → ℂ) × ℂ) :
    fderiv ℂ (fderiv ℂ Θ) 0 (κMinusCLM n v) (κPlusCLM n w) =
      ∑ k : Fin n, w.1 k * (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) k.succ := by
  have hsymm := hΘ.contDiffAt.isSymmSndFDerivAt le_top
  have hentry : ∀ (k : Fin n) (μ : Fin (n + 1)),
      fderiv ℂ (fderiv ℂ Θ) 0 (dirTBarCn1 μ) (dirZCn1 k) =
        leviMatrixCn1 n Θ 0 k.succ μ := by
    intro k μ
    rw [hsymm.eq (dirTBarCn1 μ) (dirZCn1 k), leviMatrixCn1_succ,
      partialDerivZCn1_def, partialDerivTBarCn1_def]
    have hd := hΘ.contDiffAt.hasFDerivAt_fderiv_apply (n := ω) (by simp) (dirTBarCn1 μ)
    have hd' : HasFDerivAt (dirDeriv ℂ (dirTBarCn1 μ) Θ)
        ((fderiv ℂ (fderiv ℂ Θ) 0).flip (dirTBarCn1 μ)) 0 := hd
    rw [dirDeriv_of_hasFDerivAt hd']
    rfl
  rw [κPlusCLM_eq_sum_dirZCn1, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, κMinusCLM_eq_sum_dirTBarCn1, map_sum,
    FunLike.coe_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, hentry k μ]
  change conjSndEquiv n v μ * leviMatrixCn1 n Θ 0 k.succ μ =
    leviMatrixCn1 n Θ 0 k.succ μ * conjSndEquiv n v μ
  ring

private lemma isCRLeviNondegenerateAt_graphedHypersurfaceTBar_zero_iff {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0U₀ : (0 : (Fin n → ℂ) × ℂ) ∈ U₀)
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hreal : IsRealGraphingFunCn1At n Θ 0) :
    IsCRLeviNondegenerateAt (graphedHypersurfaceTBar n Θ U₀) 0 ↔
      IsLeviNondegenerateCn1At n Θ 0 := by
  obtain ⟨W, hWU₀, hWo, h0W, hρ_an, hρ_im_an, hset⟩ :=
    exists_open_defining_nhd_zero hU₀ h0U₀ hΘ0 hΘ hreal
  have hset_U₀ : graphedHypersurfaceTBar n Θ U₀ ∩ W = {q ∈ W | graphRealDefFun n Θ q = 0} := by
    rw [← hset]
    ext q
    simp only [mem_inter_iff, mem_graphedHypersurfaceTBar_iff]
    exact ⟨fun ⟨⟨_, hq⟩, hqW⟩ ↦ ⟨hqW, hq⟩, fun ⟨hqW, hq⟩ ↦ ⟨⟨hWU₀ hqW, hq⟩, hqW⟩⟩
  rw [isCRLeviNondegenerateAt_iff_crHypersurfaceTangent_of_definingFun hWo h0W hρ_an hset_U₀
    (graphRealDefFun_zero hΘ0) (fderiv_graphRealDefFun_zero_ne_zero hΘ0 hΘ hreal)]
  have htan := fun v ↦ mem_crHypersurfaceTangent_zero_iff_holo_and_anti
    hWo h0W hWU₀ hΘ0 hΘ hreal hρ_an hset v
  have hsymm_ρ := isSymm_leviForm (hρ_an 0 h0W).contDiffAt
  have hlevi_eval : ∀ {v w : (Fin n → ℂ) × ℂ},
      v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 →
      w ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 →
      leviForm (graphRealDefFun n Θ) 0 v w =
        -graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) *
          ∑ k : Fin n, w.1 k * (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) k.succ := by
    intro v w hv hw
    have him0 := leviForm_graphImagDefFun_eq_zero hWo h0W hWU₀ hΘ0 hΘ hreal hρ_an hρ_im_an
      hset hv hw
    have hcomb := leviForm_real_add_I_imag_zero hΘ v w
    rw [him0, mul_zero, add_zero, sndFDeriv_κMinus_κPlus_eq_leviMatrix hΘ] at hcomb
    exact hcomb
  have hc_ne : -graphMultiplier (partialDerivTBarCn1 (Fin.last n) Θ 0) ≠ 0 :=
    neg_ne_zero.mpr (graphMultiplier_ne_zero _)
  have hrad_iff : ∀ {v : (Fin n → ℂ) × ℂ},
      v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 →
      ((∀ w ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0,
        leviForm (graphRealDefFun n Θ) 0 w v = 0) ↔
        (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) = 0) := by
    intro v hv
    constructor
    · intro hall
      ext i
      refine Fin.cases ((htan v).2.mp hv) (fun k ↦ ?_) i
      let wk : (Fin n → ℂ) × ℂ :=
        (Pi.single k 1, fderiv ℂ Θ 0 (κPlusCLM n (Pi.single k 1, 0)))
      have hwk : wk ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 :=
        (htan wk).1.mpr rfl
      have h0 : leviForm (graphRealDefFun n Θ) 0 v wk = 0 :=
        hsymm_ρ.eq_iff.mp (hall wk hwk)
      rw [hlevi_eval hv hwk, mul_eq_zero, or_iff_right hc_ne] at h0
      have hsum : (∑ j : Fin n, wk.1 j *
          (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) j.succ) =
          (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) k.succ := by
        rw [Finset.sum_eq_single k]
        · simp [wk]
        · intro j _ hjk
          simp [wk, Pi.single_eq_of_ne hjk]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      rwa [hsum] at h0
    · intro hmv w hw
      rw [hsymm_ρ.eq_iff, hlevi_eval hv hw, hmv]
      simp
  rw [← isUnit_leviMatrixCn1_iff_isLeviNondegenerateCn1At, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hnd η₁ η₂ hη
    have hsub0 : (leviMatrixCn1 n Θ 0).mulVec (η₁ - η₂) = 0 := by
      rw [Matrix.mulVec_sub, hη, sub_self]
    let v : (Fin n → ℂ) × ℂ := (conjSndEquiv n).symm (η₁ - η₂)
    have hv_eq : conjSndEquiv n v = η₁ - η₂ := (conjSndEquiv n).apply_symm_apply _
    have hv_tan : v ∈ crHypersurfaceTangent n (graphedHypersurfaceTBar n Θ U₀) 0 := by
      rw [(htan v).2, hv_eq, hsub0]
      rfl
    have hv0 : v = 0 := hnd v hv_tan ((hrad_iff hv_tan).mpr (by rw [hv_eq, hsub0]))
    have hdiff0 : η₁ - η₂ = 0 := by
      rw [← hv_eq, hv0, conjSndEquiv_zero]
    exact sub_eq_zero.mp hdiff0
  · intro hinj v hv hall
    have hmv0 : (leviMatrixCn1 n Θ 0).mulVec (conjSndEquiv n v) =
        (leviMatrixCn1 n Θ 0).mulVec 0 := by
      rw [Matrix.mulVec_zero, (hrad_iff hv).mp hall]
    have hξ0 : conjSndEquiv n v = conjSndEquiv n 0 := by
      rw [conjSndEquiv_zero]
      exact hinj hmv0
    exact (conjSndEquiv n).injective hξ0

end OriginLeviEquivalence

/-! ### Part 4: Public Theorems at Arbitrary Basepoints and Scalar `ℂ²` Specialization -/

/-- **Unit-modulus normal partial on a real graphed hypersurface.** At any point
$p \in \Gamma_{n, \Theta}(U_0)$ where $\Theta$ is complex-analytic at $\kappa_n(p)$ and satisfies
the intrinsic reality condition `IsRealGraphingFunCn1At`, one has
$\|\partial_{\underline{t}_{n+1}} \Theta(\kappa_n(p))\| = 1$. -/
theorem norm_partialDerivTBarCn1_last_eq_one {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {p : (Fin n → ℂ) × ℂ}
    (hp : p ∈ graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar n p))
    (hreal : IsRealGraphingFunCn1At n Θ (conjTBar n p)) :
    ‖partialDerivTBarCn1 (Fin.last n) Θ (conjTBar n p)‖ = 1 := by
  let Θ₀ := recenterGraphingFun Θ (conjTBar n p)
  have hΘ₀_0 : Θ₀ 0 = 0 := recenterGraphingFun_zero Θ (conjTBar n p)
  have hΘ₀_an : AnalyticAt ℂ Θ₀ 0 :=
    analyticAt_recenterGraphingFun (by simpa using hΘ)
  have hreal₀ : IsRealGraphingFunCn1At n Θ₀ 0 :=
    isRealGraphingFunCn1At_recenterGraphingFun_zero (mem_graphedHypersurfaceTBar_iff.mp hp).2 hreal
  have hpart : partialDerivTBarCn1 (Fin.last n) Θ₀ 0 =
      partialDerivTBarCn1 (Fin.last n) Θ (conjTBar n p) := by
    rw [partialDerivTBarCn1_recenterGraphingFun, zero_add]
  rw [← hpart]
  exact norm_partialDerivTBarCn1_last_zero hΘ₀_0 hΘ₀_an hreal₀

/-- **Smooth CR hypersurface regularity of real graphed hypersurfaces.** Around any point
$p \in \Gamma_{n, \Theta}(U_0)$ (with $U_0$ open) where $\Theta$ is complex-analytic and satisfies
`IsRealGraphingFunCn1At` at $\kappa_n(p)$, there exists an open neighborhood $V \subseteq U_0$ of
$p$ such that $\Gamma_{n, \Theta}(V)$ is a smooth real-analytic CR hypersurface. -/
theorem exists_isRealAnalyticCRHypersurface_graphedHypersurfaceTBar_nhd {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {p : (Fin n → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar n p))
    (hreal : IsRealGraphingFunCn1At n Θ (conjTBar n p)) :
    ∃ V ⊆ U₀, IsOpen V ∧ p ∈ V ∧
      IsRealAnalyticCRHypersurface n (graphedHypersurfaceTBar n Θ V) := by
  obtain ⟨hpU₀, hp_eq⟩ := mem_graphedHypersurfaceTBar_iff.mp hp
  let U₀' : Set ((Fin n → ℂ) × ℂ) := {q | q + p ∈ U₀}
  have hU₀'o : IsOpen U₀' := hU₀.preimage (continuous_id.add continuous_const)
  have h0U₀' : (0 : (Fin n → ℂ) × ℂ) ∈ U₀' := by simpa [U₀'] using hpU₀
  let Θ₀ := recenterGraphingFun Θ (conjTBar n p)
  have hΘ₀_0 : Θ₀ 0 = 0 := recenterGraphingFun_zero Θ (conjTBar n p)
  have hΘ₀_an : AnalyticAt ℂ Θ₀ 0 := analyticAt_recenterGraphingFun (by simpa using hΘ)
  have hreal₀ : IsRealGraphingFunCn1At n Θ₀ 0 :=
    isRealGraphingFunCn1At_recenterGraphingFun_zero hp_eq hreal
  obtain ⟨W₀, hW₀_sub, hW₀_open, h0W₀, hρ₀_an, _, hset₀⟩ :=
    exists_open_defining_nhd_zero hU₀'o h0U₀' hΘ₀_0 hΘ₀_an hreal₀
  let ρ₀ := graphRealDefFun n Θ₀
  have hcont_fd : ContinuousOn (fun y ↦ fderiv ℝ ρ₀ y) W₀ :=
    fun y hy ↦ (hρ₀_an y hy).fderiv.continuousAt.continuousWithinAt
  let V₀ : Set ((Fin n → ℂ) × ℂ) := {y ∈ W₀ | fderiv ℝ ρ₀ y ≠ 0}
  have hV₀_open : IsOpen V₀ := hcont_fd.isOpen_inter_preimage hW₀_open isOpen_ne
  have h0V₀ : (0 : (Fin n → ℂ) × ℂ) ∈ V₀ :=
    ⟨h0W₀, fderiv_graphRealDefFun_zero_ne_zero hΘ₀_0 hΘ₀_an hreal₀⟩
  let V : Set ((Fin n → ℂ) × ℂ) := {q | q - p ∈ V₀}
  have hVo : IsOpen V := hV₀_open.preimage (continuous_id.sub continuous_const)
  have hpV : p ∈ V := by simpa [V] using h0V₀
  have hVU₀ : V ⊆ U₀ := fun q hq ↦ by
    have h1 : (q - p) + p ∈ U₀ := hW₀_sub hq.1
    rwa [sub_add_cancel] at h1
  let ρ : (Fin n → ℂ) × ℂ → ℝ := fun q ↦ ρ₀ (q - p)
  have hρ_an : AnalyticOnNhd ℝ ρ V := fun q hq ↦
    (hρ₀_an (q - p) hq.1).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  have hgr_eq : graphedHypersurfaceTBar n Θ V = {q ∈ V | ρ q = 0} := by
    ext q
    simp only [mem_graphedHypersurfaceTBar_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hqV
    rw [graphedTBar_eq_recenterGraphingFun_iff n Θ hp_eq q]
    have hmem₀ := Set.ext_iff.mp hset₀ (q - p)
    simp only [mem_graphedHypersurfaceTBar_iff, mem_ofPred_eq] at hmem₀
    exact ⟨fun h ↦ (hmem₀.mp ⟨hqV.1, h⟩).2, fun h ↦ (hmem₀.mpr ⟨hqV.1, h⟩).2⟩
  refine ⟨V, hVU₀, hVo, hpV, isRealAnalyticCRHypersurface_iff_exists_definingFun.mpr ?_⟩
  refine ⟨⟨p, mem_graphedHypersurfaceTBar_iff.mpr ⟨hpV, hp_eq⟩⟩, fun x hx ↦ ?_⟩
  have hxV : x ∈ V := (mem_graphedHypersurfaceTBar_iff.mp hx).1
  refine ⟨V, ρ, hVo, hxV, hρ_an, ?_, ?_⟩
  · rw [inter_eq_self_of_subset_left (graphedHypersurfaceTBar_subset n Θ V), hgr_eq]
  · have hd := (hρ₀_an (x - p) hxV.1).differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
    change HasFDerivAt ρ ((fderiv ℝ ρ₀ (x - p)).comp (ContinuousLinearMap.id ℝ _)) x at hd
    rw [hd.fderiv, ContinuousLinearMap.comp_id]
    exact hxV.2

/-- **Segre--Levi nondegeneracy equivalence for bundled real graphed hypersurfaces.** For any open
$U_0 \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ and
$p \in \Gamma_{n, \Theta}(U_0)$ where $\Theta$ is complex-analytic and satisfies
`IsRealGraphingFunCn1At` at $\kappa_n(p)$, $\Gamma_{n, \Theta}(U_0)$ is CR Levi nondegenerate at $p$
if and only if $\Theta$ is Segre--Levi nondegenerate at $\kappa_n(p)$
($\Delta_n(\Theta)(\kappa_n(p)) \ne 0$). -/
theorem isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {p : (Fin n → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar n p))
    (hreal : IsRealGraphingFunCn1At n Θ (conjTBar n p)) :
    IsCRLeviNondegenerateAt (graphedHypersurfaceTBar n Θ U₀) p ↔
      IsLeviNondegenerateCn1At n Θ (conjTBar n p) := by
  obtain ⟨hpU₀, hp_eq⟩ := mem_graphedHypersurfaceTBar_iff.mp hp
  let U₀' : Set ((Fin n → ℂ) × ℂ) := {q | q + p ∈ U₀}
  have hU₀'o : IsOpen U₀' := hU₀.preimage (continuous_id.add continuous_const)
  have h0U₀' : (0 : (Fin n → ℂ) × ℂ) ∈ U₀' := by simpa [U₀'] using hpU₀
  let Θ₀ := recenterGraphingFun Θ (conjTBar n p)
  have hΘ₀_0 : Θ₀ 0 = 0 := recenterGraphingFun_zero Θ (conjTBar n p)
  have hΘ₀_an : AnalyticAt ℂ Θ₀ 0 := analyticAt_recenterGraphingFun (by simpa using hΘ)
  have hreal₀ : IsRealGraphingFunCn1At n Θ₀ 0 :=
    isRealGraphingFunCn1At_recenterGraphingFun_zero hp_eq hreal
  have himg : (fun x ↦ x - p) '' graphedHypersurfaceTBar n Θ U₀ =
      graphedHypersurfaceTBar n Θ₀ U₀' := by
    ext y
    simp only [mem_image, mem_graphedHypersurfaceTBar_iff, U₀', mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hqU₀, hq_eq⟩, rfl⟩
      exact ⟨by simpa using hqU₀,
        (graphedTBar_eq_recenterGraphingFun_iff n Θ hp_eq q).mp hq_eq⟩
    · rintro ⟨hyU₀, hy_eq⟩
      refine ⟨y + p, ⟨hyU₀, ?_⟩, add_sub_cancel_right y p⟩
      rw [graphedTBar_eq_recenterGraphingFun_iff n Θ hp_eq (y + p), add_sub_cancel_right]
      exact hy_eq
  have haff := isCRLeviNondegenerateAt_affine_image_iff
    (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × ℂ)) p
    (M := graphedHypersurfaceTBar n Θ U₀) (p := p)
  simp only [ContinuousLinearEquiv.refl_apply, sub_self, himg] at haff
  rw [← haff,
    isCRLeviNondegenerateAt_graphedHypersurfaceTBar_zero_iff hU₀'o h0U₀' hΘ₀_0 hΘ₀_an hreal₀,
    isLeviNondegenerateCn1At_recenterGraphingFun_zero_iff]

/-- **Scalar $n = 1$ Segre--Levi nondegeneracy equivalence on $\mathbb{C}^2$.** For any open
$U \subseteq \mathbb{C} \times \mathbb{C}$ and $p \in \Gamma_\Theta(U)$ where
$\Theta : \mathbb{C}^3 \to \mathbb{C}$ is complex-analytic and satisfies `IsRealGraphingFunC2At` at
$\kappa_{(1)}(p)$, $\Gamma_\Theta(U)$ is CR Levi nondegenerate at $p$ (under `equivFinOneCn1`) if
and only if $\Theta$ is Segre--Levi nondegenerate at $\kappa_{(1)}(p)$
($\Delta_{(1)}(\Theta)(\kappa_{(1)}(p)) \ne 0$). -/
theorem isCRLeviNondegenerateAt_graphedHypersurface_iff_isLeviNondegenerateC2At
    {U : Set (ℂ × ℂ)} {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hU : IsOpen U) (hp : p ∈ graphedHypersurface Θ U)
    (hΘ : AnalyticAt ℂ Θ (conjPtC2 p))
    (hreal : IsRealGraphingFunC2At Θ (conjPtC2 p)) :
    IsCRLeviNondegenerateAt (equivFinOneCn1.symm '' graphedHypersurface Θ U)
      (equivFinOneCn1.symm p) ↔
      IsLeviNondegenerateC2At Θ (conjPtC2 p) := by
  let p₁ : (Fin 1 → ℂ) × ℂ := equivFinOneCn1.symm p
  let U₀ : Set ((Fin 1 → ℂ) × ℂ) := equivFinOneCn1 ⁻¹' U
  let Θ₁ : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ := Θ ∘ equivFinOneGraphArg
  have hset : equivFinOneCn1.symm '' graphedHypersurface Θ U =
      graphedHypersurfaceTBar 1 Θ₁ U₀ := by
    rw [← equivFinOneCn1_image_graphedHypersurfaceTBar Θ U]
    exact equivFinOneCn1.toEquiv.symm_image_image _
  have hpt : equivFinOneGraphArg (conjTBar 1 p₁) = conjPtC2 p := by
    rw [equivFinOneGraphArg_conjTBar, equivFinOneCn1.apply_symm_apply]
  have hp₁ : p₁ ∈ graphedHypersurfaceTBar 1 Θ₁ U₀ :=
    equivFinOneCn1_mem_graphedHypersurface_iff.mp (by simpa [p₁] using hp)
  have hΘ₁ : AnalyticAt ℂ Θ₁ (conjTBar 1 p₁) :=
    hΘ.comp_of_eq (equivFinOneGraphArg.analyticAt _) hpt
  have hreal₁ : IsRealGraphingFunCn1At 1 Θ₁ (conjTBar 1 p₁) :=
    isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff.mpr (hpt.symm ▸ hreal)
  rw [hset, isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
    (hU.preimage equivFinOneCn1.continuous) hp₁ hΘ₁ hreal₁,
    isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff, hpt]

end TauCeti
