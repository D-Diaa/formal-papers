module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.AtomMoment
public import PaperLib.Analysis.HomogeneousHardy.AtomicEmbedding

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform Atomic Fourier Bounds and Canonical Atomic Fourier Consistency

This module establishes uniform Bargmann-basis Fourier estimates for $(p, q, s)$-atoms on
`CRHeisenberg n` independent of the atom center and radius, unconditional summability of
$\ell^p$-weighted atomic Fourier series on every Bargmann basis vector, consistency with the
classical group Fourier transform on $H^p(\mathbb{H}^n) \cap L^1(\mathbb{H}^n)$, and
representation independence across distinct atomic decompositions of the same tempered
distribution, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CRHeisenberg.norm_heisenbergFourierTransform_atom_basis_uniform_le`:
  uniform Bargmann-basis Fourier bound for any $(p, q, s)$-atom `a` on `CRHeisenberg n`,
  independent of the atom center `x₀` and radius `R`.
- `CRHeisenberg.summable_heisenbergFourierTransform_atom_basis`:
  unconditional summability of `fun k ↦ β k • heisenbergFourierTransform lam n (a k) F_α`
  for any $\ell^p$-weighted sequence of admissible atoms ($0 < p \le 1$).
- `CRHeisenberg.hasSum_heisenbergFourierTransform_atom_basis_of_integrable`:
  canonical atomic Fourier consistency on $H^p(\mathbb{H}^n) \cap L^1(\mathbb{H}^n)$.
- `CRHeisenberg.tsum_heisenbergFourierTransform_atom_basis_congr`:
  representation independence of atomic Bargmann–Fourier series across any two admissible atomic
  decompositions of the same tempered distribution `f : TemperedDist n`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology PaperLib.CRHeisenberg
open scoped ENNReal InnerProductSpace NNReal Pointwise SchwartzMap

namespace CRHeisenberg

section AtomicFourierConsistency

/-- Uniform Bargmann-basis Fourier bound for any $(p, q, s)$-atom `a` on `CRHeisenberg n`,
independent of the atom center `x₀` and radius `R`. -/
theorem norm_heisenbergFourierTransform_atom_basis_uniform_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
    {a : CRHeisenberg n → ℂ} (ha : IsAtom n p q s x₀ R a) {J : ℕ}
    (hJ_lo : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ (J : ℤ)) (hJ_hi : (J : ℤ) ≤ s)
    (α : Fin n → ℕ) :
    ‖heisenbergFourierTransform lam n a (bargmannBasis lam hlam n α)‖ ≤
      max 1 (2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J) *
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
        (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^
          ((homogDim n : ℝ) * (p⁻¹ - 1) / 2) := by
  let Q : ℕ := homogDim n
  let V₁ : ℝ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  let M : ℝ := ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (abs_pos.mpr hlam)
  have hR : 0 < R := ha.radius_pos
  have hp0 : 0 < p := ha.admissible.p_pos
  have h1p : 1 - p⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hp0).mpr ha.admissible.p_le_one)
  have hV₁_nn : 0 ≤ V₁ ^ (1 - p⁻¹) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let R₀ : ℝ := M ^ (-(1 / 2 : ℝ))
  by_cases hRle : R ≤ R₀
  · have he_pos : 0 < (Q : ℝ) * (1 - p⁻¹) + ((J + 1 : ℕ) : ℝ) := by
      have hlt := Int.lt_floor_add_one ((Q : ℝ) * (1 / p - 1))
      have hle : (Int.floor ((Q : ℝ) * (1 / p - 1)) : ℝ) ≤ (J : ℝ) := Int.cast_le.mpr hJ_lo
      rw [one_div] at hlt hle; push_cast; linarith
    have hRpow : R ^ ((Q : ℝ) * (1 - p⁻¹) + ((J + 1 : ℕ) : ℝ)) * M ^ (((J + 1 : ℕ) : ℝ) / 2) ≤
        M ^ ((Q : ℝ) * (p⁻¹ - 1) / 2) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRle he_pos.le)
        (Real.rpow_nonneg hM_pos.le _)).trans_eq (by
          dsimp [R₀]; rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos]; congr 1; ring)
    have hC_nn : 0 ≤ 2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J :=
      mul_nonneg (by positivity) (bargmannTaylorConst_pos n J).le
    exact ((norm_heisenbergFourierTransform_atom_basis_le hlam hn ha hJ_hi α).trans_eq
      (by ring)).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hV₁_nn) hRpow
        (by positivity) (by positivity))
  · push Not at hRle
    have hRpow : R ^ ((Q : ℝ) * (1 - p⁻¹)) ≤ M ^ ((Q : ℝ) * (p⁻¹ - 1) / 2) :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM_pos _) hRle.le
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1p)).trans_eq (by
          rw [← Real.rpow_mul hM_pos.le]; congr 1; ring)
    have hop : ‖heisenbergFourierTransform lam n a (bargmannBasis lam hlam n α)‖ ≤
        ∫ x, ‖a x‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
      (((heisenbergFourierTransform lam n a).le_opNorm _).trans_eq
        (by rw [(bargmannBasis lam hlam n).orthonormal.1 α, mul_one])).trans
        (opNorm_heisenbergFourierTransform_le lam n a)
    exact ((hop.trans ha.integral_norm_le).trans (mul_le_mul_of_nonneg_left hRpow hV₁_nn)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hV₁_nn (le_max_left _ _))
        (Real.rpow_nonneg hM_pos.le _))

private def gaussianFourierDiagCoeff (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (r : ℝ)
    (α : Fin n → ℕ) : ℂ :=
  ⟪bargmannBasis lam hlam n α,
    heisenbergFourierTransform lam n
      (HomogeneousGroup.dilatedKernel r (schwartzEval (gaussianSchwartz n)))
      (bargmannBasis lam hlam n α)⟫_ℂ

private lemma distConv_eq_haarConv_dilatedKernel {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    distConv (toTemperedDistOfIntegrable g hg) φ hr =
      HomogeneousGroup.haarConv g (HomogeneousGroup.dilatedKernel r (schwartzEval φ)) := by
  ext x; rw [distConv_toTemperedDistOfIntegrable, HomogeneousGroup.haarConv_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [HomogeneousGroup.dilatedKernel_apply, smul_eq_mul, homDim_eq,
      homogeneousGroup_dilation_eq (inv_pos.mpr hr).le])

private lemma heisenbergFourierTransform_distConv_gaussian_basis {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {r : ℝ} (hr : 0 < r) (α : Fin n → ℕ) :
    heisenbergFourierTransform lam n
        (distConv (toTemperedDistOfIntegrable g hg) (gaussianSchwartz n) hr)
        (bargmannBasis lam hlam n α) =
      gaussianFourierDiagCoeff lam hlam n r α •
        heisenbergFourierTransform lam n g (bargmannBasis lam hlam n α) := by
  let Φr : CRHeisenberg n → ℂ :=
    HomogeneousGroup.dilatedKernel r (schwartzEval (gaussianSchwartz n))
  have hΦr_int : Integrable Φr (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    HomogeneousGroup.integrable_dilatedKernel hr (integrable_schwartzEval (gaussianSchwartz n))
  have hΦr_inv : ∀ (u : Fin n → ℂ) (_ : ∀ j, ‖u j‖ = 1) (z : EuclideanSpace ℂ (Fin n)) (t : ℝ),
      Φr ⟨WithLp.toLp 2 (fun j ↦ u j * z j), t⟩ = Φr ⟨z, t⟩ := fun u hu z t ↦ by
    change ((r ^ (-HomogeneousGroup.homDim (CRHeisenberg n)) : ℝ) : ℂ) *
        schwartzEval (gaussianSchwartz n) (HomogeneousGroup.dilation r⁻¹ _) =
      ((r ^ (-HomogeneousGroup.homDim (CRHeisenberg n)) : ℝ) : ℂ) *
        schwartzEval (gaussianSchwartz n) (HomogeneousGroup.dilation r⁻¹ _)
    rw [homogeneousGroup_dilation_eq (inv_pos.mpr hr).le,
      homogeneousGroup_dilation_eq (inv_pos.mpr hr).le]
    congr 1
    have hd : dilation r⁻¹ (⟨WithLp.toLp 2 (fun j ↦ u j * z j), t⟩ : CRHeisenberg n) =
        ⟨WithLp.toLp 2 (fun j ↦ u j * (r⁻¹ • z) j), (r⁻¹) ^ 2 * t⟩ := by
      ext j
      · change ((r⁻¹ : ℝ) : ℂ) * (u j * z j) = u j * (((r⁻¹ : ℝ) : ℂ) * z j); ring
      · rfl
    rw [hd, schwartzEval_gaussianSchwartz_circleInvariant n u hu (r⁻¹ • z) ((r⁻¹) ^ 2 * t)]; rfl
  rw [distConv_eq_haarConv_dilatedKernel hg (gaussianSchwartz n) hr,
    heisenbergFourierTransform_haarConv lam n hg hΦr_int, ContinuousLinearMap.comp_apply,
    heisenbergFourierTransform_apply_basis_diag_of_circleInvariant hlam hΦr_int hΦr_inv α,
    map_smul]; rfl

private lemma exists_gaussianFourierDiagCoeff_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ)
    (α : Fin n → ℕ) :
    ∃ r : ℝ, 0 < r ∧ gaussianFourierDiagCoeff lam hlam n r α ≠ 0 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let e := bargmannBasis lam hlam n α
  let rseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  have hr_pos : ∀ m : ℕ, 0 < rseq m := fun m ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hr_tendsto : Filter.Tendsto rseq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hcoeff_eq : ∀ m : ℕ,
      gaussianFourierDiagCoeff lam hlam n (rseq m) α =
        ∫ u : CRHeisenberg n, schwartzEval (gaussianSchwartz n) u *
          ⟪e, bargmannRep lam n (dilation (rseq m) u) e⟫_ℂ ∂μ := fun m ↦ by
    let Φr := HomogeneousGroup.dilatedKernel (rseq m) (schwartzEval (gaussianSchwartz n))
    have hΦr_int : Integrable Φr μ := HomogeneousGroup.integrable_dilatedKernel (hr_pos m)
      (integrable_schwartzEval (gaussianSchwartz n))
    have hsmul_int : Integrable (fun x : CRHeisenberg n ↦ Φr x • bargmannRep lam n x e) μ := by
      have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
      exact (hΦr_int.norm.mul_const ‖e‖).mono'
        (hΦr_int.aestronglyMeasurable.smul
          ((bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply e).aestronglyMeasurable)
        (.of_forall fun x ↦ by rw [norm_smul, norm_bargmannRep_apply])
    dsimp [gaussianFourierDiagCoeff]
    rw [heisenbergFourierTransform_apply hΦr_int e, ← integral_inner hsmul_int e]
    simp_rw [inner_smul_right]
    have hcomp := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) (hr_pos m)
      (fun x ↦ Φr x * ⟪e, bargmannRep lam n x e⟫_ℂ)
    have hfun : (fun u : CRHeisenberg n ↦ Φr (HomogeneousGroup.dilation (rseq m) u) *
        ⟪e, bargmannRep lam n (HomogeneousGroup.dilation (rseq m) u) e⟫_ℂ) =
        fun u ↦ ((rseq m ^ (-HomogeneousGroup.homDim (CRHeisenberg n)) : ℝ)) •
          (schwartzEval (gaussianSchwartz n) u *
            ⟪e, bargmannRep lam n (dilation (rseq m) u) e⟫_ℂ) := funext fun u ↦ by
      change ((rseq m ^ (-HomogeneousGroup.homDim (CRHeisenberg n)) : ℝ) : ℂ) *
          schwartzEval (gaussianSchwartz n)
            (HomogeneousGroup.dilation (rseq m)⁻¹ (HomogeneousGroup.dilation (rseq m) u)) *
          ⟪e, bargmannRep lam n (HomogeneousGroup.dilation (rseq m) u) e⟫_ℂ = _
      rw [HomogeneousGroup.dilation_inv_dilation (hr_pos m),
        homogeneousGroup_dilation_eq (hr_pos m).le u, Complex.real_smul, mul_assoc]
    rw [hfun, integral_smul] at hcomp
    exact smul_right_injective ℂ (Real.rpow_pos_of_pos (hr_pos m) _).ne' hcomp.symm
  have htendsto : Filter.Tendsto
      (fun m : ℕ ↦ gaussianFourierDiagCoeff lam hlam n (rseq m) α) Filter.atTop (nhds 1) := by
    simp_rw [hcoeff_eq]; rw [← integral_schwartzEval_gaussianSchwartz n]
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ ‖schwartzEval (gaussianSchwartz n) u‖) ?_
      (integrable_schwartzEval (gaussianSchwartz n)).norm ?_ ?_
    · intro m
      have hdil : Continuous (dilation (n := n) (rseq m)) :=
        (HomogeneousGroup.continuous_dilation (rseq m)).congr fun u ↦
          homogeneousGroup_dilation_eq (hr_pos m).le u
      exact ((continuous_schwartzEval (gaussianSchwartz n)).mul (continuous_const.inner
        (((bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply e).comp
          hdil))).aestronglyMeasurable
    · exact fun m ↦ ae_of_all _ fun u ↦ by
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq ?_)
        rw [norm_bargmannRep_apply, (bargmannBasis lam hlam n).orthonormal.1 α, mul_one]
    · refine ae_of_all _ fun u ↦ ?_
      have hdil_lim : Filter.Tendsto (fun m : ℕ ↦ dilation (rseq m) u) Filter.atTop
          (nhds (1 : CRHeisenberg n)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have hmul0 : Filter.Tendsto (fun m : ℕ ↦ rseq m * koranyiNorm u) Filter.atTop (nhds 0) := by
          simpa using hr_tendsto.mul_const (koranyiNorm u)
        filter_upwards [hmul0.eventually (Metric.ball_mem_nhds 0 hε)] with m hm
        rw [dist_one_right, koranyiNorm_dilation, abs_of_pos (hr_pos m)]
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (hr_pos m).le (koranyiNorm_nonneg u))] at hm
        exact hm
      have hrep_lim : Filter.Tendsto
          (fun m : ℕ ↦ ⟪e, bargmannRep lam n (dilation (rseq m) u) e⟫_ℂ) Filter.atTop (nhds 1) := by
        have h1 : ⟪e, bargmannRep lam n (1 : CRHeisenberg n) e⟫_ℂ = 1 := by
          rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
            (bargmannBasis lam hlam n).orthonormal.1 α]; simp
        rw [← h1]
        have hcont_e := (bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply e
        exact (continuous_const.inner hcont_e).continuousAt.tendsto.comp hdil_lim
      simpa using tendsto_const_nhds.mul hrep_lim
  obtain ⟨m, hm⟩ := (htendsto.eventually (isOpen_ne.mem_nhds one_ne_zero)).exists
  exact ⟨rseq m, hr_pos m, hm⟩

/-- Unconditional summability of the $\ell^p$-weighted atomic Bargmann–Fourier series on every
monomial basis vector `bargmannBasis lam hlam n α`. -/
theorem summable_heisenbergFourierTransform_atom_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} {s : ℤ} (hadm : IsAdmissibleTriple n p q s)
    {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ} {a : ℕ → CRHeisenberg n → ℂ}
    (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)) {β : ℕ → ℂ}
    (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) (α : Fin n → ℕ) :
    Summable (fun k ↦ β k • heisenbergFourierTransform lam n (a k)
      (bargmannBasis lam hlam n α)) := by
  let J : ℕ := Int.toNat ⌊(homogDim n : ℝ) * (1 / p - 1)⌋
  have hJ_eq : (J : ℤ) = ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ := Int.toNat_of_nonneg
    (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (one_le_one_div hadm.p_pos hadm.p_le_one))))
  let C : ℝ := max 1 (2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J) *
    (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
    (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ ((homogDim n : ℝ) * (p⁻¹ - 1) / 2)
  refine Summable.of_norm_bounded
    ((summable_norm_of_summable_norm_rpow hadm.p_pos hadm.p_le_one hβ).mul_right C) fun k ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_heisenbergFourierTransform_atom_basis_uniform_le hlam hn
        (ha k) hJ_eq.ge (hJ_eq ▸ hadm.floor_le_s) α) (norm_nonneg _)

private lemma heisenbergFourierTransform_distConv_gaussian_of_hasSum_atoms {lam : ℝ}
    (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ}
    {a : ℕ → CRHeisenberg n → ℂ} (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    {β : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) {f : TemperedDist n}
    (hf : HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f)
    {r : ℝ} (hr : 0 < r) (α : Fin n → ℕ) :
    heisenbergFourierTransform lam n (distConv f (gaussianSchwartz n) hr)
        (bargmannBasis lam hlam n α) =
      gaussianFourierDiagCoeff lam hlam n r α •
        ∑' k : ℕ, β k • heisenbergFourierTransform lam n (a k) (bargmannBasis lam hlam n α) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Φ : SchwartzSpace n := gaussianSchwartz n
  let e : bargmannSpace lam n := bargmannBasis lam hlam n α
  let g : ℕ → CRHeisenberg n → ℂ := fun k ↦
    distConv (toTemperedDistOfIntegrable (a k) (ha k).integrable) Φ hr
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
    integrable_distConv_of_integrable (ha k).integrable Φ hr
  obtain ⟨Cr, _, hCr⟩ := exists_atom_conv_gaussian_l1_bound n hadm hr
  have hβ1 := summable_norm_of_summable_norm_rpow hadm.p_pos hadm.p_le_one hβ
  have hpt_hasSum : ∀ x, HasSum (fun k ↦ β k * g k x) (distConv f Φ hr x) := fun x ↦ by
    have hcont := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
      (schwartzConvKernel Φ hr x)).continuous.tendsto f
    refine (hcont.comp hf).congr fun t ↦ ?_
    change (∑ k ∈ t, β k • toTemperedDistOfIntegrable (a k) (ha k).integrable)
      (schwartzConvKernel Φ hr x) = _
    simp [distConv_def, g]
  have hsum_norm_g : Summable (fun k ↦ ∫ x, ‖β k * g k x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      simp_rw [norm_mul]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCr (ha k)) (norm_nonneg _)) (hβ1.mul_right Cr)
  have hfconv_int : Integrable (distConv f Φ hr) μ := by
    refine ⟨(continuous_distConv f Φ hr).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt_enorm : ∀ x, ‖distConv f Φ hr x‖ₑ ≤ ∑' k : ℕ, ‖β k * g k x‖ₑ := fun x ↦
      le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp (hpt_hasSum x))
        (Eventually.of_forall fun t ↦ (eNorm_sum_le t _).trans (sum_le_tsum t))
    calc ∫⁻ x, ‖distConv f Φ hr x‖ₑ ∂μ
        ≤ ∑' k : ℕ, ∫⁻ x, ‖β k * g k x‖ₑ ∂μ := (lintegral_mono hpt_enorm).trans_eq
          (lintegral_tsum fun k ↦ ((hg_int k).const_mul (β k)).aestronglyMeasurable.eNorm)
      _ = ENNReal.ofReal (∑' k : ℕ, ∫ x, ‖β k * g k x‖ ∂μ) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            hsum_norm_g]
          exact tsum_congr fun k ↦ by
            rw [integral_norm_eq_lintegral_eNorm ((hg_int k).const_mul (β k)).aestronglyMeasurable,
              ENNReal.ofReal_toReal ((hg_int k).const_mul (β k)).2.ne]
      _ < ⊤ := ENNReal.ofReal_lt_top
  let F : ℕ → CRHeisenberg n → bargmannSpace lam n :=
    fun k x ↦ (β k * g k x) • bargmannRep lam n x e
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦ by
    have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
    exact (((hg_int k).const_mul (β k)).norm.mul_const ‖e‖).mono'
      (((hg_int k).const_mul (β k)).aestronglyMeasurable.smul
        ((bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply e).aestronglyMeasurable)
      (.of_forall fun x ↦ by dsimp [F]; rw [norm_smul, norm_bargmannRep_apply])
  have hF_sum : Summable (fun k ↦ ∫ x, ‖F k x‖ ∂μ) :=
    hsum_norm_g.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
      dsimp [F]; rw [norm_smul, norm_bargmannRep_apply,
        (bargmannBasis lam hlam n).orthonormal.1 α, mul_one])
  have hhasSum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hint_rhs : ∫ x, (∑' k : ℕ, F k x) ∂μ =
      heisenbergFourierTransform lam n (distConv f Φ hr) e := by
    rw [heisenbergFourierTransform_apply hfconv_int e]
    exact integral_congr_ae (.of_forall fun x ↦
      ((hpt_hasSum x).smul_const (bargmannRep lam n x e)).tsum_eq)
  have hint_term : ∀ k, gaussianFourierDiagCoeff lam hlam n r α •
        (β k • heisenbergFourierTransform lam n (a k) e) = ∫ x, F k x ∂μ := fun k ↦ by
    rw [show F k = fun x ↦ β k • (g k x • bargmannRep lam n x e) from
        funext fun x ↦ by dsimp [F]; rw [mul_smul],
      integral_smul, ← heisenbergFourierTransform_apply (hg_int k) e,
      heisenbergFourierTransform_distConv_gaussian_basis hlam (ha k).integrable hr α, smul_comm]
  rw [hint_rhs] at hhasSum_int
  exact (hhasSum_int.congr_fun hint_term).unique
    ((summable_heisenbergFourierTransform_atom_basis hlam hn hadm ha hβ α).hasSum.const_smul _)

/-- Canonical atomic Fourier consistency on $H^p(\mathbb{H}^n) \cap L^1(\mathbb{H}^n)$: if an
$\ell^p$-weighted atomic series converges in `TemperedDist n` to `toTemperedDistOfIntegrable f₀`,
then its Bargmann-basis Fourier series converges unconditionally to
`heisenbergFourierTransform lam n f₀ (bargmannBasis lam hlam n α)`. -/
theorem hasSum_heisenbergFourierTransform_atom_basis_of_integrable {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} {s : ℤ} (hadm : IsAdmissibleTriple n p q s)
    {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ} {a : ℕ → CRHeisenberg n → ℂ}
    (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)) {β : ℕ → ℂ}
    (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) {f₀ : CRHeisenberg n → ℂ}
    (hf₀ : Integrable f₀ (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hsum : HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable)
      (toTemperedDistOfIntegrable f₀ hf₀))
    (α : Fin n → ℕ) :
    HasSum (fun k ↦ β k • heisenbergFourierTransform lam n (a k) (bargmannBasis lam hlam n α))
      (heisenbergFourierTransform lam n f₀ (bargmannBasis lam hlam n α)) := by
  obtain ⟨r, hr, hcr⟩ := exists_gaussianFourierDiagCoeff_ne_zero hlam n α
  have h1 := heisenbergFourierTransform_distConv_gaussian_of_hasSum_atoms hlam hn hadm ha hβ hsum
    hr α
  have h2 := heisenbergFourierTransform_distConv_gaussian_basis hlam hf₀ hr α
  rw [← smul_right_injective (bargmannSpace lam n) hcr (h1.symm.trans h2)]
  exact (summable_heisenbergFourierTransform_atom_basis hlam hn hadm ha hβ α).hasSum

/-- Representation independence of atomic Fourier series: any two $\ell^p$-weighted atomic
decompositions of the same tempered distribution `f : TemperedDist n` yield identical Bargmann
Fourier sums on every monomial basis vector `bargmannBasis lam hlam n α`. -/
theorem tsum_heisenbergFourierTransform_atom_basis_congr {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {p p' : ℝ} {q q' : ℝ≥0∞} {s s' : ℤ}
    (hadm : IsAdmissibleTriple n p q s) (hadm' : IsAdmissibleTriple n p' q' s')
    {x₀ y₀ : ℕ → CRHeisenberg n} {R S : ℕ → ℝ} {a b : ℕ → CRHeisenberg n → ℂ}
    (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    (hb : ∀ k, IsAtom n p' q' s' (y₀ k) (S k) (b k))
    {β γ : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) (hγ : Summable (fun k ↦ ‖γ k‖ ^ p'))
    {f : TemperedDist n}
    (hf : HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f)
    (hf' : HasSum (fun k ↦ γ k • toTemperedDistOfIntegrable (b k) (hb k).integrable) f)
    (α : Fin n → ℕ) :
    ∑' k : ℕ, β k • heisenbergFourierTransform lam n (a k) (bargmannBasis lam hlam n α) =
      ∑' k : ℕ, γ k • heisenbergFourierTransform lam n (b k) (bargmannBasis lam hlam n α) := by
  obtain ⟨r, hr, hcr⟩ := exists_gaussianFourierDiagCoeff_ne_zero hlam n α
  have h1 := heisenbergFourierTransform_distConv_gaussian_of_hasSum_atoms hlam hn hadm ha hβ hf hr α
  have h2 := heisenbergFourierTransform_distConv_gaussian_of_hasSum_atoms hlam hn hadm' hb hγ hf'
    hr α
  exact smul_right_injective (bargmannSpace lam n) hcr (h1.symm.trans h2)

end AtomicFourierConsistency

end CRHeisenberg
