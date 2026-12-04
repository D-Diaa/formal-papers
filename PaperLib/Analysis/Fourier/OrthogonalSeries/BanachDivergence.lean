module

public import PaperLib.Analysis.Fourier.OrthogonalSeries.CesaroMean

import PaperLib.Analysis.Fourier.OrthogonalSeries.MenchoffBlock
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Banach's Divergence Theorem for General Orthogonal Series

This module proves Stefan Banach's 1940 divergence theorem for Cesàro means of general real
orthogonal series on `(unitInterval, volume)`: for every summability order $\alpha > 0$ and every
square-integrable function $f \in L^2([0, 1])$ that does not vanish almost everywhere, there exists
an orthonormal system $\varphi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ on $[0, 1]$ whose
order-$\alpha$ Cesàro means of the Fourier series of $f$ satisfy
$$\limsup_{n \to \infty} |\sigma_n^\alpha(x, f)| = +\infty$$
at every (hence almost every) point $x \in [0, 1]$.

The proof proceeds in three modular stages:

1. **Riesz–Fischer synthesis and sharpness at zero**:
   - `PaperLib.MeasureTheory.orthCesaroMean_eq_zero_of_ae_eq_zero` and
     `PaperLib.MeasureTheory.limsup_orthCesaroMean_eq_zero_of_ae_eq_zero`: when $f = 0$ almost
     everywhere, every Cesàro mean $\sigma_n^\alpha(x, f)$ vanishes identically, witnessing
     sharpness of the hypothesis $\neg (f =^{\mathrm{a.e.}} 0)$.
   - `PaperLib.unitInterval.IsOrthonormalSystem.exists_memLp_orthFourierCoeff_eq`: for any
     orthonormal system $\psi$ on $[0, 1]$ and any sequence $a \in \ell^2(\mathbb{N}, \mathbb{R})$,
     there exists $u \in L^2([0, 1])$ with $\langle u, \psi_k \rangle = a_k$ for all
     $k \in \mathbb{N}$ and $\int_{[0, 1]} u(x)^2\,dx = \sum_{k=0}^\infty a_k^2$.

2. **Universal unit-norm model via Menchoff blocks, Rademacher boosts, and zero-padding**:
   - Using `PaperLib.unitInterval.menchoffBlock` at orders $q_m = 64 \cdot 4^m$ with geometric
     $\ell^2$ weights $w_m = \sqrt{3} \cdot 2^{-(m + 1)}$ ($\sum_{m=0}^\infty w_m^2 = 1$), boosting
     each block by a fresh high-frequency `PaperLib.unitInterval.rademacherSign` factor, and
     inserting finite runs of zero-coefficient Rademacher functions after each active term so that
     the Cesàro kernel weights `PaperLib.Real.cesaroWeight` approach $1$ uniformly on all
     previously placed step functions, we construct a unit-norm function $u \in L^2([0, 1])$ and
     an orthonormal system $\psi$ whose order-$\alpha$ Cesàro means diverge unboundedly at every
     $x \in [0, 1]$ (`PaperLib.MeasureTheory.`-prefixed
     `exists_unit_l2_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top` and
     `exists_unit_l2_isOrthonormalSystem_limsup_orthCesaroMean_eq_top`).

3. **Householder $L^2$-reflection transfer to an arbitrary nonzero $f \in L^2([0, 1])$**:
   - Rescaling $f$ to unit $L^2$ norm $f_1 = \|f\|_2^{-1} f$ and applying the Householder
     reflection along $v = u - f_1$ when $\|v\|_2 > 0$ produces an orthonormal system $\varphi$ with
     $\langle f_1, \varphi_k \rangle = \langle u, \psi_k \rangle$ for all $k$ and uniformly bounded
     pointwise Cesàro-mean perturbation $|\sigma_n^\alpha(x, f_1; \varphi) -
     \sigma_n^\alpha(x, u; \psi)|$, establishing Banach's divergence theorem
     (`PaperLib.MeasureTheory.exists_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top`,
     `PaperLib.MeasureTheory.exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top`, and
     `PaperLib.MeasureTheory.`-prefixed
     `exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top_of_integral_sq_pos`).

## Main declarations

* `PaperLib.MeasureTheory.orthCesaroMean_eq_zero_of_ae_eq_zero`,
  `PaperLib.MeasureTheory.limsup_orthCesaroMean_eq_zero_of_ae_eq_zero`: vanishing of Cesàro means
  for almost-everywhere zero functions.
* `PaperLib.unitInterval.IsOrthonormalSystem.exists_memLp_orthFourierCoeff_eq`: Riesz–Fischer $L^2$
  synthesis for orthonormal systems on `unitInterval`.
* `PaperLib.MeasureTheory.exists_unit_l2_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top`,
  `PaperLib.MeasureTheory.exists_unit_l2_isOrthonormalSystem_limsup_orthCesaroMean_eq_top`:
  universal unit-$L^2$-norm divergence model for order-$\alpha$ Cesàro means ($\alpha > 0$).
* `PaperLib.MeasureTheory.exists_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top`,
  `PaperLib.MeasureTheory.exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top`, and
  `exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top_of_integral_sq_pos` (in
  `PaperLib.MeasureTheory`): Banach's 1940 divergence theorem for general orthogonal series on
  $[0, 1]$.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace PaperLib.MeasureTheory

/-! ### 1. Sharpness at Zero and Riesz–Fischer Synthesis -/

/-- Sharpness witness for Banach's divergence theorem: if $f = 0$ almost everywhere on
`unitInterval`, then every Cesàro mean $\sigma_n^\alpha(x, f)$ vanishes identically for every
system $\varphi$, order $\alpha \in \mathbb{R}$, degree $n \in \mathbb{N}$, and point
$x \in [0, 1]$. -/
theorem orthCesaroMean_eq_zero_of_ae_eq_zero (φ : ℕ → unitInterval → ℝ) (α : ℝ)
    {f : unitInterval → ℝ} (hf : f =ᵐ[volume] 0) (n : ℕ) (x : unitInterval) :
    orthCesaroMean φ α f n x = 0 := by
  rw [orthCesaroMean_congr_ae hf α n x, orthCesaroMean_zero_fun]

/-- When $f = 0$ almost everywhere on `unitInterval`, the upper limit
$\limsup_{n \to \infty} \|\sigma_n^\alpha(x, f)\| \in [0, \infty]$ vanishes for every system
$\varphi$, order $\alpha \in \mathbb{R}$, and point $x \in [0, 1]$. -/
theorem limsup_orthCesaroMean_eq_zero_of_ae_eq_zero (φ : ℕ → unitInterval → ℝ) (α : ℝ)
    {f : unitInterval → ℝ} (hf : f =ᵐ[volume] 0) (x : unitInterval) :
    Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean φ α f n x‖₊ : ℝ≥0∞)) Filter.atTop = 0 := by
  simp_rw [orthCesaroMean_eq_zero_of_ae_eq_zero φ α hf _ x, nnNorm_zero, ENNReal.coe_zero,
    Filter.limsup_const]

private lemma inner_toLp_left_eq_integral_mul {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval))
    (U : Lp ℝ 2 (volume : Measure unitInterval)) :
    ⟪hf.toLp f, U⟫ = ∫ x : unitInterval, f x * U x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hfx
  simp only [RCLike.inner_apply, conj_trivial, hfx, mul_comm]

private lemma integrable_mul_of_memLp_two_local {f g : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval))
    (hg : MemLp g 2 (volume : Measure unitInterval)) :
    Integrable (fun x ↦ f x * g x) (volume : Measure unitInterval) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]

end PaperLib.MeasureTheory

namespace PaperLib.unitInterval

open PaperLib.MeasureTheory

/-- **Riesz–Fischer synthesis for orthonormal systems on `unitInterval`**: for any orthonormal
system $\psi$ on $[0, 1]$ and any square-summable coefficient sequence $a : \mathbb{N} \to
\mathbb{R}$, there exists $u \in L^2([0, 1])$ such that $\langle u, \psi_k \rangle = a_k$ for all
$k \in \mathbb{N}$ and $\int_{[0, 1]} u(x)^2\,dx = \sum_{k=0}^\infty a_k^2$. -/
theorem IsOrthonormalSystem.exists_memLp_orthFourierCoeff_eq {ψ : ℕ → unitInterval → ℝ}
    (hψ : IsOrthonormalSystem ψ) {a : ℕ → ℝ} (ha : Summable (fun k ↦ (a k) ^ 2)) :
    ∃ u : unitInterval → ℝ,
      MemLp u 2 (volume : Measure unitInterval) ∧
      (∀ k : ℕ, orthFourierCoeff ψ u k = a k) ∧
      (∫ x : unitInterval, (u x) ^ 2) = ∑' k, (a k) ^ 2 := by
  have hv := hψ.orthonormal
  have hV := hv.orthogonalFamily
  have hmem : Memℓp a 2 := by
    refine memℓp_gen ?_
    refine ha.congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨a, hmem⟩
  let U : Lp ℝ 2 (volume : Measure unitInterval) := hV.linearIsometry w
  let u : unitInterval → ℝ := ⇑U
  have hu : MemLp u 2 (volume : Measure unitInterval) := Lp.memLp U
  refine ⟨u, hu, fun k ↦ ?_, ?_⟩
  · have hvk : hV.linearIsometry (lp.single 2 k (1 : ℝ)) = (hψ.memLp k).toLp (ψ k) := by
      rw [hV.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]
    calc
      orthFourierCoeff ψ u k
          = ∫ x : unitInterval, ψ k x * u x := by
            rw [orthFourierCoeff_def]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
      _ = ⟪(hψ.memLp k).toLp (ψ k), U⟫ := (inner_toLp_left_eq_integral_mul (hψ.memLp k) U).symm
      _ = ⟪hV.linearIsometry (lp.single 2 k (1 : ℝ)), hV.linearIsometry w⟫ := by rw [hvk]
      _ = ⟪lp.single 2 k (1 : ℝ), w⟫ := hV.linearIsometry.inner_map_map _ _
      _ = a k := by
            rw [lp.inner_single_left]
            simp [w]
  · calc
      (∫ x : unitInterval, (u x) ^ 2)
          = ⟪U, U⟫ := by
            rw [L2.inner_def]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp [u, sq]
      _ = ⟪w, w⟫ := hV.linearIsometry.inner_map_map w w
      _ = ∑' k, (a k) ^ 2 := by
            rw [lp.inner_eq_tsum]
            refine tsum_congr fun k ↦ ?_
            simp [w, sq]

end PaperLib.unitInterval

namespace PaperLib.MeasureTheory

/-! ### 2. Extended-Nonnegative-Real Upper-Limit Criteria -/

private lemma limsup_coe_nnnorm_eq_top_of_forall_exists {g : ℕ → ℝ}
    (h : ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, C ≤ |g n|) :
    Filter.limsup (fun n : ℕ ↦ (‖g n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ?_)
  obtain ⟨n, hn, hle⟩ := h (r : ℝ) N
  refine ⟨n, hn, ENNReal.coe_le_coe.mpr ?_⟩
  rwa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]

private lemma forall_exists_le_abs_of_limsup_coe_nnnorm_eq_top {g : ℕ → ℝ}
    (h : Filter.limsup (fun n : ℕ ↦ (‖g n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤) (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C ≤ |g n| := by
  by_contra! hlt
  let M : ℝ≥0 := Real.toNNReal (max C 0)
  have hle : Filter.limsup (fun n : ℕ ↦ (‖g n‖₊ : ℝ≥0∞)) Filter.atTop ≤ (M : ℝ≥0∞) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    refine ENNReal.coe_le_coe.mpr ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (le_max_right C 0)]
    exact (hlt n hn).le.trans (le_max_left C 0)
  rw [h, top_le_iff] at hle
  exact ENNReal.coe_ne_top hle

private lemma limsup_coe_nnnorm_eq_top_of_sub_le {g₁ g₂ : ℕ → ℝ} {B : ℝ}
    (h₁ : Filter.limsup (fun n : ℕ ↦ (‖g₁ n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤)
    (hsub : ∀ n : ℕ, |g₂ n - g₁ n| ≤ B) :
    Filter.limsup (fun n : ℕ ↦ (‖g₂ n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  refine limsup_coe_nnnorm_eq_top_of_forall_exists fun C N ↦ ?_
  obtain ⟨n, hn, hgn⟩ := forall_exists_le_abs_of_limsup_coe_nnnorm_eq_top h₁ (C + B) N
  refine ⟨n, hn, ?_⟩
  have htri := abs_sub_le (g₁ n) (g₂ n) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  linarith [hsub n]

private lemma limsup_coe_nnnorm_const_mul_eq_top {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Filter.limsup (fun n : ℕ ↦ (‖g n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤) :
    Filter.limsup (fun n : ℕ ↦ (‖c * g n‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  refine limsup_coe_nnnorm_eq_top_of_forall_exists fun C N ↦ ?_
  obtain ⟨n, hn, hgn⟩ := forall_exists_le_abs_of_limsup_coe_nnnorm_eq_top hg (C / c) N
  refine ⟨n, hn, ?_⟩
  rw [abs_mul, abs_of_pos hc]
  calc
    C = c * (C / c) := (mul_div_cancel₀ C hc.ne').symm
    _ ≤ c * |g n| := mul_le_mul_of_nonneg_left hgn hc.le

/-! ### 3. Zero-Padded Dyadic Step Prefixes and Boosted Menchoff Stages -/

private structure OrthPrefix where
  len : ℕ
  mesh : ℕ
  sys : ℕ → unitInterval → ℝ
  coeff : ℕ → ℝ

private def IsOrthPrefix (S : OrthPrefix) : Prop :=
  (∀ i < S.len, unitInterval.IsDyadicStep S.mesh (S.sys i)) ∧
    ∀ i < S.len, ∀ j < S.len,
      (∫ x : unitInterval, S.sys i x * S.sys j x) = if i = j then 1 else 0

private def ExtendsPrefix (S T : OrthPrefix) : Prop :=
  S.len ≤ T.len ∧ (∀ i < S.len, T.sys i = S.sys i) ∧ ∀ i < S.len, T.coeff i = S.coeff i

private lemma ExtendsPrefix.refl (S : OrthPrefix) : ExtendsPrefix S S :=
  ⟨le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma ExtendsPrefix.trans {S T U : OrthPrefix}
    (hST : ExtendsPrefix S T) (hTU : ExtendsPrefix T U) : ExtendsPrefix S U :=
  ⟨hST.1.trans hTU.1,
    fun i hi ↦ (hTU.2.1 i (lt_of_lt_of_le hi hST.1)).trans (hST.2.1 i hi),
    fun i hi ↦ (hTU.2.2 i (lt_of_lt_of_le hi hST.1)).trans (hST.2.2 i hi)⟩

private noncomputable def prefixPartialSum (S : OrthPrefix) (x : unitInterval) : ℝ :=
  ∑ i ∈ Finset.range S.len, S.coeff i * S.sys i x

private noncomputable def prefixCesaroSum (α : ℝ) (S : OrthPrefix) (x : unitInterval) : ℝ :=
  ∑ i ∈ Finset.range S.len, Real.cesaroWeight α S.len i * S.coeff i * S.sys i x

private noncomputable def prefixCoeffEnergy (S : OrthPrefix) : ℝ :=
  ∑ i ∈ Finset.range S.len, (S.coeff i) ^ 2

private def bumpMesh (S : OrthPrefix) (M : ℕ) : OrthPrefix :=
  { S with mesh := max S.mesh M }

private lemma extendsPrefix_bumpMesh (S : OrthPrefix) (M : ℕ) :
    ExtendsPrefix S (bumpMesh S M) :=
  ⟨le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma isOrthPrefix_bumpMesh {S : OrthPrefix} (hS : IsOrthPrefix S) (M : ℕ) :
    IsOrthPrefix (bumpMesh S M) :=
  ⟨fun i hi ↦ (hS.1 i hi).mono (le_max_left S.mesh M), hS.2⟩

private def appendTerm (S : OrthPrefix) (g : unitInterval → ℝ) (c : ℝ) : OrthPrefix where
  len := S.len + 1
  mesh := S.mesh
  sys := fun i ↦ if i < S.len then S.sys i else g
  coeff := fun i ↦ if i < S.len then S.coeff i else c

private lemma extendsPrefix_appendTerm (S : OrthPrefix) (g : unitInterval → ℝ) (c : ℝ) :
    ExtendsPrefix S (appendTerm S g c) :=
  ⟨Nat.le_succ S.len,
    fun i hi ↦ by simp [appendTerm, hi],
    fun i hi ↦ by simp [appendTerm, hi]⟩

private lemma isOrthPrefix_appendTerm {S : OrthPrefix} (hS : IsOrthPrefix S)
    {g : unitInterval → ℝ} (hg_step : unitInterval.IsDyadicStep S.mesh g)
    (hg_norm : (∫ x : unitInterval, g x * g x) = 1)
    (hg_orth : ∀ i < S.len, (∫ x : unitInterval, S.sys i x * g x) = 0) (c : ℝ) :
    IsOrthPrefix (appendTerm S g c) := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · dsimp only [appendTerm] at hi ⊢
    split_ifs with hlt
    · exact hS.1 i hlt
    · exact hg_step
  · dsimp only [appendTerm] at hi hj ⊢
    by_cases hiS : i < S.len <;> by_cases hjS : j < S.len
    · simp only [hiS, hjS, ↓reduceIte]
      exact hS.2 i hiS j hjS
    · have hne : i ≠ j := by omega
      simp only [hiS, hjS, hne, ↓reduceIte]
      exact hg_orth i hiS
    · have hne : i ≠ j := by omega
      simp only [hiS, hjS, hne, ↓reduceIte]
      rw [show (fun x : unitInterval ↦ g x * S.sys j x) = fun x ↦ S.sys j x * g x from
        funext fun _ ↦ mul_comm _ _]
      exact hg_orth j hjS
    · have hij : i = j := by omega
      simp only [hjS, hij, ↓reduceIte]
      exact hg_norm

private lemma prefixPartialSum_appendTerm (S : OrthPrefix) (g : unitInterval → ℝ) (c : ℝ)
    (x : unitInterval) :
    prefixPartialSum (appendTerm S g c) x = prefixPartialSum S x + c * g x := by
  rw [prefixPartialSum, prefixPartialSum]
  dsimp only [appendTerm]
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_range.mp hi]
  · simp

private lemma prefixCoeffEnergy_appendTerm (S : OrthPrefix) (g : unitInterval → ℝ) (c : ℝ) :
    prefixCoeffEnergy (appendTerm S g c) = prefixCoeffEnergy S + c ^ 2 := by
  rw [prefixCoeffEnergy, prefixCoeffEnergy]
  dsimp only [appendTerm]
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_range.mp hi]
  · simp

private noncomputable def padZeros (S : OrthPrefix) (Z : ℕ) : OrthPrefix where
  len := S.len + Z
  mesh := S.mesh + Z
  sys := fun i ↦
    if i < S.len then S.sys i else unitInterval.rademacherSign (S.mesh + (i - S.len))
  coeff := fun i ↦ if i < S.len then S.coeff i else 0

private lemma extendsPrefix_padZeros (S : OrthPrefix) (Z : ℕ) :
    ExtendsPrefix S (padZeros S Z) :=
  ⟨Nat.le_add_right S.len Z,
    fun i hi ↦ by simp [padZeros, hi],
    fun i hi ↦ by simp [padZeros, hi]⟩

private lemma isOrthPrefix_padZeros {S : OrthPrefix} (hS : IsOrthPrefix S) (Z : ℕ) :
    IsOrthPrefix (padZeros S Z) := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · dsimp only [padZeros] at hi ⊢
    split_ifs with hlt
    · exact (hS.1 i hlt).mono (Nat.le_add_right S.mesh Z)
    · exact (unitInterval.isDyadicStep_rademacherSign _).mono (by omega)
  · dsimp only [padZeros] at hi hj ⊢
    by_cases hiS : i < S.len <;> by_cases hjS : j < S.len
    · simp only [hiS, hjS, ↓reduceIte]
      exact hS.2 i hiS j hjS
    · have hne : i ≠ j := by omega
      simp only [hiS, hjS, hne, ↓reduceIte]
      exact (hS.1 i hiS).integral_mul_rademacherSign (Nat.le_add_right S.mesh _)
    · have hne : i ≠ j := by omega
      simp only [hiS, hjS, hne, ↓reduceIte]
      exact (hS.1 j hjS).integral_rademacherSign_mul (Nat.le_add_right S.mesh _)
    · simp only [hiS, hjS, ↓reduceIte]
      split_ifs with hij
      · subst hij
        exact unitInterval.integral_rademacherSign_mul_self _
      · exact unitInterval.integral_rademacherSign_mul_of_ne (by omega)

private lemma integral_padZeros_mul_eq_zero {S : OrthPrefix} {Z M : ℕ} {g : unitInterval → ℝ}
    (hM : M ≤ S.mesh) (hg : unitInterval.IsDyadicStep M g)
    (horth : ∀ i < S.len, (∫ x : unitInterval, S.sys i x * g x) = 0) :
    ∀ i < (padZeros S Z).len, (∫ x : unitInterval, (padZeros S Z).sys i x * g x) = 0 := by
  intro i hi
  dsimp only [padZeros] at hi ⊢
  split_ifs with hlt
  · exact horth i hlt
  · exact hg.integral_rademacherSign_mul (hM.trans (Nat.le_add_right S.mesh _))

private lemma prefixPartialSum_padZeros (S : OrthPrefix) (Z : ℕ) (x : unitInterval) :
    prefixPartialSum (padZeros S Z) x = prefixPartialSum S x := by
  rw [prefixPartialSum, prefixPartialSum]
  dsimp only [padZeros]
  rw [Finset.sum_range_add]
  have hhead :
      (∑ i ∈ Finset.range S.len,
        (if i < S.len then S.coeff i else 0) *
          (if i < S.len then S.sys i else unitInterval.rademacherSign (S.mesh + (i - S.len))) x) =
        ∑ i ∈ Finset.range S.len, S.coeff i * S.sys i x := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_range.mp hi]
  have htail :
      (∑ k ∈ Finset.range Z,
        (if S.len + k < S.len then S.coeff (S.len + k) else 0) *
          (if S.len + k < S.len then S.sys (S.len + k)
           else unitInterval.rademacherSign (S.mesh + (S.len + k - S.len))) x) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ S.len + k < S.len := by omega
    simp [hnot]
  rw [hhead, htail, add_zero]

private lemma prefixCesaroSum_padZeros (α : ℝ) (S : OrthPrefix) (Z : ℕ) (x : unitInterval) :
    prefixCesaroSum α (padZeros S Z) x =
      ∑ i ∈ Finset.range S.len, Real.cesaroWeight α (S.len + Z) i * S.coeff i * S.sys i x := by
  rw [prefixCesaroSum]
  dsimp only [padZeros]
  rw [Finset.sum_range_add]
  have hhead :
      (∑ i ∈ Finset.range S.len,
        Real.cesaroWeight α (S.len + Z) i * (if i < S.len then S.coeff i else 0) *
          (if i < S.len then S.sys i else unitInterval.rademacherSign (S.mesh + (i - S.len))) x) =
        ∑ i ∈ Finset.range S.len, Real.cesaroWeight α (S.len + Z) i * S.coeff i * S.sys i x := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_range.mp hi]
  have htail :
      (∑ k ∈ Finset.range Z,
        Real.cesaroWeight α (S.len + Z) (S.len + k) *
          (if S.len + k < S.len then S.coeff (S.len + k) else 0) *
          (if S.len + k < S.len then S.sys (S.len + k)
           else unitInterval.rademacherSign (S.mesh + (S.len + k - S.len))) x) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ S.len + k < S.len := by omega
    simp [hnot]
  rw [hhead, htail, add_zero]

private lemma prefixCoeffEnergy_padZeros (S : OrthPrefix) (Z : ℕ) :
    prefixCoeffEnergy (padZeros S Z) = prefixCoeffEnergy S := by
  rw [prefixCoeffEnergy, prefixCoeffEnergy]
  dsimp only [padZeros]
  rw [Finset.sum_range_add]
  have hhead :
      (∑ i ∈ Finset.range S.len, (if i < S.len then S.coeff i else 0) ^ 2) =
        ∑ i ∈ Finset.range S.len, (S.coeff i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_range.mp hi]
  have htail :
      (∑ k ∈ Finset.range Z, (if S.len + k < S.len then S.coeff (S.len + k) else 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ S.len + k < S.len := by omega
    simp [hnot]
  rw [hhead, htail, add_zero]

private lemma tendsto_finset_sum_zero {s : Finset ℕ} {F : ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Filter.Tendsto (fun Z ↦ F Z i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun Z ↦ ∑ i ∈ s, F Z i) Filter.atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma exists_padZeros_cesaro_approx {α : ℝ} (hα : 0 < α) {S : OrthPrefix}
    (hS : IsOrthPrefix S) :
    ∃ Z : ℕ, 1 ≤ Z ∧ ∀ x : unitInterval,
      |prefixCesaroSum α (padZeros S Z) x - prefixPartialSum (padZeros S Z) x| ≤ 1 := by
  have hbound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : unitInterval, i < S.len → |S.sys i x| ≤ B := by
    intro i
    by_cases hi : i < S.len
    · obtain ⟨B, hB⟩ := (hS.1 i hi).exists_abs_le
      exact ⟨max B 0, le_max_right B 0, fun x _ ↦ (hB x).trans (le_max_left B 0)⟩
    · exact ⟨0, le_rfl, fun _ hlt ↦ absurd hlt hi⟩
  choose B _ hB_le using hbound
  let E : ℕ → ℝ := fun Z ↦
    ∑ i ∈ Finset.range S.len, |Real.cesaroWeight α (S.len + Z) i - 1| * |S.coeff i| * B i
  have hE_tendsto : Filter.Tendsto E Filter.atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero fun i _ ↦ ?_
    have hw : Filter.Tendsto (fun Z : ℕ ↦ Real.cesaroWeight α (S.len + Z) i) Filter.atTop (𝓝 1) :=
      ((Real.tendsto_cesaroWeight_atTop hα i).comp (Filter.tendsto_add_atTop_nat S.len)).congr
        fun Z ↦ congrArg (fun n ↦ Real.cesaroWeight α n i) (Nat.add_comm Z S.len)
    have hsub : Filter.Tendsto (fun Z : ℕ ↦ |Real.cesaroWeight α (S.len + Z) i - 1|)
        Filter.atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hw.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    simpa only [zero_mul] using (hsub.mul_const |S.coeff i|).mul_const (B i)
  have hev := (hE_tendsto.eventually (gt_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨Z, hEZ, hZ1⟩ := hev.exists
  refine ⟨Z, hZ1, fun x ↦ ?_⟩
  rw [prefixCesaroSum_padZeros, prefixPartialSum_padZeros, prefixPartialSum,
    ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ Finset.range S.len,
        (Real.cesaroWeight α (S.len + Z) i * S.coeff i * S.sys i x - S.coeff i * S.sys i x)|
        ≤ ∑ i ∈ Finset.range S.len,
            |Real.cesaroWeight α (S.len + Z) i * S.coeff i * S.sys i x -
              S.coeff i * S.sys i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ E Z := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [show Real.cesaroWeight α (S.len + Z) i * S.coeff i * S.sys i x -
              S.coeff i * S.sys i x =
              (Real.cesaroWeight α (S.len + Z) i - 1) * S.coeff i * S.sys i x by ring,
            abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hB_le i x (Finset.mem_range.mp hi)) (by positivity)
    _ ≤ 1 := hEZ.le

private noncomputable def padCount (α : ℝ) (S : OrthPrefix) : ℕ :=
  by
    classical
    exact if h : 0 < α ∧ IsOrthPrefix S then
      Classical.choose (exists_padZeros_cesaro_approx h.1 h.2)
    else 1

private lemma one_le_padCount (α : ℝ) (S : OrthPrefix) : 1 ≤ padCount α S := by
  classical
  dsimp only [padCount]
  split_ifs with h
  · exact (Classical.choose_spec (exists_padZeros_cesaro_approx h.1 h.2)).1
  · exact le_rfl

private noncomputable def padCheckpoint (α : ℝ) (S : OrthPrefix) : OrthPrefix :=
  padZeros S (padCount α S)

private lemma lt_len_padCheckpoint (α : ℝ) (S : OrthPrefix) :
    S.len < (padCheckpoint α S).len := by
  have h1 := one_le_padCount α S
  dsimp only [padCheckpoint, padZeros]
  omega

private lemma mesh_le_padCheckpoint (α : ℝ) (S : OrthPrefix) :
    S.mesh ≤ (padCheckpoint α S).mesh :=
  Nat.le_add_right S.mesh (padCount α S)

private lemma extendsPrefix_padCheckpoint (α : ℝ) (S : OrthPrefix) :
    ExtendsPrefix S (padCheckpoint α S) :=
  extendsPrefix_padZeros S (padCount α S)

private lemma isOrthPrefix_padCheckpoint (α : ℝ) {S : OrthPrefix} (hS : IsOrthPrefix S) :
    IsOrthPrefix (padCheckpoint α S) :=
  isOrthPrefix_padZeros hS (padCount α S)

private lemma prefixPartialSum_padCheckpoint (α : ℝ) (S : OrthPrefix) (x : unitInterval) :
    prefixPartialSum (padCheckpoint α S) x = prefixPartialSum S x :=
  prefixPartialSum_padZeros S (padCount α S) x

private lemma prefixCoeffEnergy_padCheckpoint (α : ℝ) (S : OrthPrefix) :
    prefixCoeffEnergy (padCheckpoint α S) = prefixCoeffEnergy S :=
  prefixCoeffEnergy_padZeros S (padCount α S)

private lemma abs_prefixCesaroSum_sub_le_one {α : ℝ} (hα : 0 < α) {S : OrthPrefix}
    (hS : IsOrthPrefix S) (x : unitInterval) :
    |prefixCesaroSum α (padCheckpoint α S) x - prefixPartialSum (padCheckpoint α S) x| ≤ 1 := by
  classical
  have hcond : 0 < α ∧ IsOrthPrefix S := ⟨hα, hS⟩
  have hspec := (Classical.choose_spec (exists_padZeros_cesaro_approx hα hS)).2 x
  have hcnt : padCount α S = Classical.choose (exists_padZeros_cesaro_approx hα hS) := by
    dsimp only [padCount]
    split_ifs
    rfl
  simpa only [padCheckpoint, hcnt] using hspec

private def blockOrder (m : ℕ) : ℕ := 64 * 4 ^ m

private lemma two_le_blockOrder (m : ℕ) : 2 ≤ blockOrder m := by
  have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  dsimp only [blockOrder]
  omega

private abbrev blockLen (m : ℕ) : ℕ := 8 * 2 ^ blockOrder m

private noncomputable def blockWeight (m : ℕ) : ℝ :=
  Real.sqrt 3 * (1 / 2 : ℝ) ^ (m + 1)

private lemma blockWeight_nonneg (m : ℕ) : 0 ≤ blockWeight m := by
  rw [blockWeight]
  positivity

private lemma blockWeight_sq (m : ℕ) :
    (blockWeight m) ^ 2 = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
  rw [blockWeight, mul_pow, Real.sq_sqrt (by norm_num)]
  have hpow : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ (1 / 2 : ℝ) (m + 1), mul_pow, ih]
      ring
  rw [hpow]
  ring

private lemma hasSum_blockWeight_sq : HasSum (fun m : ℕ ↦ (blockWeight m) ^ 2) 1 := by
  simp_rw [blockWeight_sq]
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) ((1 - (1 / 4 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul := hgeom.mul_left (3 / 4 : ℝ)
  simpa only [show (3 / 4 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ = 1 by norm_num] using hmul

private lemma le_blockWeight_mul_blockOrder (m : ℕ) :
    (m : ℝ) ≤ blockWeight m * ((blockOrder m : ℝ) / 32) := by
  have hpow : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((blockOrder k : ℝ) / 32) = (2 : ℝ) ^ k := by
    intro k
    rw [blockOrder]
    push_cast
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        (1 / 2 : ℝ) ^ (k + 1 + 1) * (64 * (4 : ℝ) ^ (k + 1) / 32)
            = ((1 / 2 : ℝ) ^ (k + 1) * (64 * (4 : ℝ) ^ k / 32)) * 2 := by
              rw [pow_succ (1 / 2 : ℝ) (k + 1), pow_succ (4 : ℝ) k]
              ring
        _ = (2 : ℝ) ^ (k + 1) := by rw [ih, pow_succ]
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm_lt.le
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hprod : blockWeight m * ((blockOrder m : ℝ) / 32) = Real.sqrt 3 * (2 : ℝ) ^ m := by
    rw [blockWeight, mul_assoc, hpow m]
  rw [hprod]
  calc
    (m : ℝ) ≤ 1 * (2 : ℝ) ^ m := by linarith
    _ ≤ Real.sqrt 3 * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hsqrt3 (by positivity)

private noncomputable def boostedMenchoff (m L : ℕ) (j : Fin (blockLen m))
    (x : unitInterval) : ℝ :=
  unitInterval.rademacherSign L x * unitInterval.menchoffBlock (blockOrder m) j x

private noncomputable def scaledMenchoffCoeff (m : ℕ) (j : Fin (blockLen m)) : ℝ :=
  blockWeight m * unitInterval.menchoffCoeff (blockOrder m) j

private lemma isDyadicStep_boostedMenchoff {m L : ℕ}
    (hL : unitInterval.menchoffMeshLevel (blockOrder m) ≤ L) (j : Fin (blockLen m)) :
    unitInterval.IsDyadicStep (L + 1) (boostedMenchoff m L j) :=
  (unitInterval.isDyadicStep_menchoffBlock (blockOrder m) j).rademacherSign_mul
    (hL.trans (Nat.le_succ L))

private lemma integral_boostedMenchoff_mul (m L : ℕ) (i j : Fin (blockLen m)) :
    (∫ x : unitInterval, boostedMenchoff m L i x * boostedMenchoff m L j x) =
      if i = j then 1 else 0 := by
  dsimp only [boostedMenchoff]
  rw [unitInterval.integral_rademacherSign_mul_mul_rademacherSign_mul,
    unitInterval.integral_menchoffBlock_mul (two_le_blockOrder m)]

private noncomputable def blockLoop (α : ℝ) (m L : ℕ) (T₀ : OrthPrefix) : ℕ → OrthPrefix
  | 0 => T₀
  | r + 1 =>
    if hr : r < blockLen m then
      padCheckpoint α
        (appendTerm (blockLoop α m L T₀ r)
          (boostedMenchoff m L ⟨r, hr⟩)
          (scaledMenchoffCoeff m ⟨r, hr⟩))
    else
      blockLoop α m L T₀ r

private lemma extendsPrefix_blockLoop_succ (α : ℝ) (m L : ℕ) (T₀ : OrthPrefix) (r : ℕ) :
    ExtendsPrefix (blockLoop α m L T₀ r) (blockLoop α m L T₀ (r + 1)) := by
  dsimp only [blockLoop]
  split_ifs with hr
  · exact (extendsPrefix_appendTerm _ _ _).trans (extendsPrefix_padCheckpoint α _)
  · exact ExtendsPrefix.refl _

private lemma extendsPrefix_blockLoop_of_le (α : ℝ) (m L : ℕ) (T₀ : OrthPrefix)
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    ExtendsPrefix (blockLoop α m L T₀ r₁) (blockLoop α m L T₀ r₂) := by
  induction r₂, hle using Nat.le_induction with
  | base => exact ExtendsPrefix.refl _
  | succ k _ ih => exact ih.trans (extendsPrefix_blockLoop_succ α m L T₀ k)

private lemma mesh_le_blockLoop (α : ℝ) (m L : ℕ) {T₀ : OrthPrefix} (hL : L + 1 ≤ T₀.mesh)
    (r : ℕ) : L + 1 ≤ (blockLoop α m L T₀ r).mesh := by
  induction r with
  | zero => exact hL
  | succ r ih =>
    dsimp only [blockLoop]
    split_ifs with hr
    · exact ih.trans (mesh_le_padCheckpoint α
        (appendTerm (blockLoop α m L T₀ r)
          (boostedMenchoff m L ⟨r, hr⟩) (scaledMenchoffCoeff m ⟨r, hr⟩)))
    · exact ih

private lemma isOrthPrefix_blockLoop (α : ℝ) (m : ℕ) {S : OrthPrefix} (hS : IsOrthPrefix S) :
    let S₀ := padCheckpoint α S
    let L := max S₀.mesh (unitInterval.menchoffMeshLevel (blockOrder m))
    let T₀ := bumpMesh S₀ (L + 1)
    ∀ r ≤ blockLen m,
      IsOrthPrefix (blockLoop α m L T₀ r) ∧
        ∀ i < (blockLoop α m L T₀ r).len, ∀ j : Fin (blockLen m), r ≤ (j : ℕ) →
          (∫ x : unitInterval, (blockLoop α m L T₀ r).sys i x * boostedMenchoff m L j x) = 0 := by
  intro S₀ L T₀ r hr_le
  have hS₀ : IsOrthPrefix S₀ := isOrthPrefix_padCheckpoint α hS
  have hL_men : unitInterval.menchoffMeshLevel (blockOrder m) ≤ L := le_max_right _ _
  have hL_S₀ : S₀.mesh ≤ L := le_max_left _ _
  have hT₀_mesh : L + 1 ≤ T₀.mesh := le_max_right S₀.mesh (L + 1)
  induction r with
  | zero =>
    refine ⟨isOrthPrefix_bumpMesh hS₀ (L + 1), fun i hi j _ ↦ ?_⟩
    exact unitInterval.integral_mul_rademacherSign_mul_eq_zero hL_S₀ hL_men (hS₀.1 i hi)
      (unitInterval.isDyadicStep_menchoffBlock (blockOrder m) j)
  | succ r ih =>
    have hr_lt : r < blockLen m := Nat.lt_of_succ_le hr_le
    obtain ⟨hTr, horth_r⟩ := ih hr_lt.le
    have hmesh_r : L + 1 ≤ (blockLoop α m L T₀ r).mesh := mesh_le_blockLoop α m L hT₀_mesh r
    let j₀ : Fin (blockLen m) := ⟨r, hr_lt⟩
    let U := appendTerm (blockLoop α m L T₀ r) (boostedMenchoff m L j₀) (scaledMenchoffCoeff m j₀)
    have hU_mesh : L + 1 ≤ U.mesh := hmesh_r
    have hU_orth : IsOrthPrefix U := by
      refine isOrthPrefix_appendTerm hTr
        ((isDyadicStep_boostedMenchoff hL_men j₀).mono hmesh_r) ?_
        (fun i hi ↦ horth_r i hi j₀ le_rfl) _
      simpa using integral_boostedMenchoff_mul m L j₀ j₀
    have hU_rem : ∀ j : Fin (blockLen m), r + 1 ≤ (j : ℕ) →
        ∀ i < U.len, (∫ x : unitInterval, U.sys i x * boostedMenchoff m L j x) = 0 := by
      intro j hj i hi
      dsimp only [U, appendTerm] at hi ⊢
      split_ifs with hlt
      · exact horth_r i hlt j (by omega)
      · have hne : j₀ ≠ j := fun heq ↦ by
          have hv : (j₀ : ℕ) = (j : ℕ) := congrArg Fin.val heq
          dsimp only [j₀] at hv
          omega
        simpa [hne] using integral_boostedMenchoff_mul m L j₀ j
    have hstep_eq : blockLoop α m L T₀ (r + 1) = padCheckpoint α U := by
      simp [blockLoop, hr_lt, U, j₀]
    rw [hstep_eq]
    refine ⟨isOrthPrefix_padCheckpoint α hU_orth, fun i hi j hj ↦ ?_⟩
    exact integral_padZeros_mul_eq_zero hU_mesh (isDyadicStep_boostedMenchoff hL_men j)
      (hU_rem j hj) i hi

private lemma sum_fin_ite_lt_succ {N r : ℕ} (hr : r < N) (F : Fin N → ℝ) :
    (∑ j : Fin N, if (j : ℕ) < r + 1 then F j else 0) =
      (∑ j : Fin N, if (j : ℕ) < r then F j else 0) + F ⟨r, hr⟩ := by
  let j₀ : Fin N := ⟨r, hr⟩
  have hsplit : ∀ j : Fin N,
      (if (j : ℕ) < r + 1 then F j else 0) =
        (if (j : ℕ) < r then F j else 0) + if j = j₀ then F j else 0 := by
    intro j
    rcases eq_or_ne j j₀ with rfl | hne
    · simp [j₀]
    · have hval : (j : ℕ) ≠ r := fun h ↦ hne (Fin.ext h)
      have hiff : ((j : ℕ) < r + 1) ↔ (j : ℕ) < r := by omega
      simp [hne, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp [j₀]

private lemma prefixPartialSum_blockLoop (α : ℝ) (m L : ℕ) (S : OrthPrefix) :
    let S₀ := padCheckpoint α S
    let T₀ := bumpMesh S₀ (L + 1)
    ∀ r ≤ blockLen m, ∀ x : unitInterval,
      prefixPartialSum (blockLoop α m L T₀ r) x =
        prefixPartialSum S x +
          ∑ j : Fin (blockLen m),
            if (j : ℕ) < r then scaledMenchoffCoeff m j * boostedMenchoff m L j x else 0 := by
  intro S₀ T₀ r hr_le x
  induction r with
  | zero =>
    simp only [blockLoop, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    exact prefixPartialSum_padCheckpoint α S x
  | succ r ih =>
    have hr_lt : r < blockLen m := Nat.lt_of_succ_le hr_le
    have hstep : blockLoop α m L T₀ (r + 1) =
        padCheckpoint α (appendTerm (blockLoop α m L T₀ r)
          (boostedMenchoff m L ⟨r, hr_lt⟩) (scaledMenchoffCoeff m ⟨r, hr_lt⟩)) := by
      simp [blockLoop, hr_lt]
    rw [hstep, prefixPartialSum_padCheckpoint, prefixPartialSum_appendTerm, ih hr_lt.le, add_assoc,
      sum_fin_ite_lt_succ hr_lt (fun j ↦ scaledMenchoffCoeff m j * boostedMenchoff m L j x)]

private lemma prefixCoeffEnergy_blockLoop (α : ℝ) (m L : ℕ) (S : OrthPrefix) :
    let S₀ := padCheckpoint α S
    let T₀ := bumpMesh S₀ (L + 1)
    ∀ r ≤ blockLen m,
      prefixCoeffEnergy (blockLoop α m L T₀ r) =
        prefixCoeffEnergy S +
          ∑ j : Fin (blockLen m), if (j : ℕ) < r then (scaledMenchoffCoeff m j) ^ 2 else 0 := by
  intro S₀ T₀ r hr_le
  induction r with
  | zero =>
    simp only [blockLoop, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    exact prefixCoeffEnergy_padCheckpoint α S
  | succ r ih =>
    have hr_lt : r < blockLen m := Nat.lt_of_succ_le hr_le
    have hstep : blockLoop α m L T₀ (r + 1) =
        padCheckpoint α (appendTerm (blockLoop α m L T₀ r)
          (boostedMenchoff m L ⟨r, hr_lt⟩) (scaledMenchoffCoeff m ⟨r, hr_lt⟩)) := by
      simp [blockLoop, hr_lt]
    rw [hstep, prefixCoeffEnergy_padCheckpoint, prefixCoeffEnergy_appendTerm, ih hr_lt.le,
      add_assoc, sum_fin_ite_lt_succ hr_lt (fun j ↦ (scaledMenchoffCoeff m j) ^ 2)]

private lemma abs_prefixCesaroSum_blockLoop_sub_le_one {α : ℝ} (hα : 0 < α) (m : ℕ)
    {S : OrthPrefix} (hS : IsOrthPrefix S) :
    let S₀ := padCheckpoint α S
    let L := max S₀.mesh (unitInterval.menchoffMeshLevel (blockOrder m))
    let T₀ := bumpMesh S₀ (L + 1)
    ∀ r ≤ blockLen m, ∀ x : unitInterval,
      |prefixCesaroSum α (blockLoop α m L T₀ r) x -
        prefixPartialSum (blockLoop α m L T₀ r) x| ≤ 1 := by
  intro S₀ L T₀ r hr_le x
  rcases r with _ | r
  · exact abs_prefixCesaroSum_sub_le_one hα hS x
  · have hr_lt : r < blockLen m := Nat.lt_of_succ_le hr_le
    obtain ⟨hTr, horth_r⟩ := isOrthPrefix_blockLoop α m hS r hr_lt.le
    have hL_men : unitInterval.menchoffMeshLevel (blockOrder m) ≤ L := le_max_right _ _
    have hT₀_mesh : L + 1 ≤ T₀.mesh := le_max_right S₀.mesh (L + 1)
    have hmesh_r : L + 1 ≤ (blockLoop α m L T₀ r).mesh := mesh_le_blockLoop α m L hT₀_mesh r
    let j₀ : Fin (blockLen m) := ⟨r, hr_lt⟩
    let U := appendTerm (blockLoop α m L T₀ r) (boostedMenchoff m L j₀) (scaledMenchoffCoeff m j₀)
    have hU : IsOrthPrefix U := by
      refine isOrthPrefix_appendTerm hTr
        ((isDyadicStep_boostedMenchoff hL_men j₀).mono hmesh_r) ?_
        (fun i hi ↦ horth_r i hi j₀ le_rfl) _
      simpa using integral_boostedMenchoff_mul m L j₀ j₀
    have hstep : blockLoop α m L T₀ (r + 1) = padCheckpoint α U := by
      simp [blockLoop, hr_lt, U, j₀]
    rw [hstep]
    exact abs_prefixCesaroSum_sub_le_one hα hU x

private noncomputable def runBlock (α : ℝ) (m : ℕ) (S : OrthPrefix) : OrthPrefix :=
  let S₀ := padCheckpoint α S
  let L := max S₀.mesh (unitInterval.menchoffMeshLevel (blockOrder m))
  blockLoop α m L (bumpMesh S₀ (L + 1)) (blockLen m)

private noncomputable def orthStage (α : ℝ) : ℕ → OrthPrefix
  | 0 => { len := 0, mesh := 0, sys := fun _ _ ↦ 0, coeff := fun _ ↦ 0 }
  | m + 1 => runBlock α m (orthStage α m)

private lemma isOrthPrefix_orthStage (α : ℝ) (m : ℕ) : IsOrthPrefix (orthStage α m) := by
  induction m with
  | zero =>
    dsimp only [orthStage]
    exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih => exact (isOrthPrefix_blockLoop α m ih (blockLen m) le_rfl).1

private lemma extendsPrefix_orthStage_succ (α : ℝ) (m : ℕ) :
    ExtendsPrefix (orthStage α m) (orthStage α (m + 1)) := by
  dsimp only [orthStage, runBlock]
  exact (extendsPrefix_padCheckpoint α _).trans
    ((extendsPrefix_bumpMesh _ _).trans (extendsPrefix_blockLoop_of_le α m _ _ (Nat.zero_le _)))

private lemma extendsPrefix_orthStage_of_le (α : ℝ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    ExtendsPrefix (orthStage α m₁) (orthStage α m₂) := by
  induction m₂, hle using Nat.le_induction with
  | base => exact ExtendsPrefix.refl _
  | succ k _ ih => exact ih.trans (extendsPrefix_orthStage_succ α k)

private lemma lt_len_orthStage_succ (α : ℝ) (m : ℕ) :
    (orthStage α m).len < (orthStage α (m + 1)).len := by
  let S₀ := padCheckpoint α (orthStage α m)
  let L := max S₀.mesh (unitInterval.menchoffMeshLevel (blockOrder m))
  have h1 : (orthStage α m).len < S₀.len := lt_len_padCheckpoint α (orthStage α m)
  have h2 : (bumpMesh S₀ (L + 1)).len ≤
      (blockLoop α m L (bumpMesh S₀ (L + 1)) (blockLen m)).len :=
    (extendsPrefix_blockLoop_of_le α m L (bumpMesh S₀ (L + 1)) (Nat.zero_le _)).1
  exact lt_of_lt_of_le h1 h2

private lemma le_len_orthStage (α : ℝ) (m : ℕ) : m ≤ (orthStage α m).len := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_len_orthStage_succ α m))

private lemma prefixCoeffEnergy_orthStage (α : ℝ) (m : ℕ) :
    prefixCoeffEnergy (orthStage α m) = ∑ r ∈ Finset.range m, (blockWeight r) ^ 2 := by
  induction m with
  | zero => simp [prefixCoeffEnergy, orthStage]
  | succ m ih =>
    dsimp only [orthStage, runBlock]
    rw [prefixCoeffEnergy_blockLoop α m _ (orthStage α m) (blockLen m) le_rfl, ih,
      Finset.sum_range_succ]
    congr 1
    have hall :
        (∑ j : Fin (blockLen m),
          if (j : ℕ) < blockLen m then (scaledMenchoffCoeff m j) ^ 2 else 0) =
          (blockWeight m) ^ 2 * ∑ j : Fin (blockLen m),
            (unitInterval.menchoffCoeff (blockOrder m) j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.isLt, ↓reduceIte, scaledMenchoffCoeff, mul_pow]
    rw [hall, unitInterval.sum_menchoffCoeff_sq, mul_one]

/-! ### 4. Universal Unit-Norm $L^2$ Divergence Model -/

private noncomputable def modelSys (α : ℝ) (i : ℕ) : unitInterval → ℝ :=
  (orthStage α (i + 1)).sys i

private noncomputable def modelCoeff (α : ℝ) (i : ℕ) : ℝ :=
  (orthStage α (i + 1)).coeff i

private lemma modelSys_eq_of_lt (α : ℝ) {M i : ℕ} (hi : i < (orthStage α M).len) :
    modelSys α i = (orthStage α M).sys i := by
  have hi1 : i < (orthStage α (i + 1)).len :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (le_len_orthStage α (i + 1))
  have h1 := (extendsPrefix_orthStage_of_le α (le_max_right M (i + 1))).2.1 i hi1
  have h2 := (extendsPrefix_orthStage_of_le α (le_max_left M (i + 1))).2.1 i hi
  exact h1.symm.trans h2

private lemma modelCoeff_eq_of_lt (α : ℝ) {M i : ℕ} (hi : i < (orthStage α M).len) :
    modelCoeff α i = (orthStage α M).coeff i := by
  have hi1 : i < (orthStage α (i + 1)).len :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (le_len_orthStage α (i + 1))
  have h1 := (extendsPrefix_orthStage_of_le α (le_max_right M (i + 1))).2.2 i hi1
  have h2 := (extendsPrefix_orthStage_of_le α (le_max_left M (i + 1))).2.2 i hi
  exact h1.symm.trans h2

private lemma isOrthonormalSystem_modelSys (α : ℝ) :
    unitInterval.IsOrthonormalSystem (modelSys α) := by
  rw [unitInterval.isOrthonormalSystem_iff]
  refine ⟨fun n ↦ ?_, fun m n ↦ ?_⟩
  · have hn : n < (orthStage α (n + 1)).len :=
      lt_of_lt_of_le (Nat.lt_succ_self n) (le_len_orthStage α (n + 1))
    have hstep : unitInterval.IsDyadicStep (orthStage α (n + 1)).mesh (modelSys α n) :=
      (isOrthPrefix_orthStage α (n + 1)).1 n hn
    obtain ⟨B, hB⟩ := hstep.exists_abs_le
    refine MemLp.of_bound hstep.measurable.aestronglyMeasurable B (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hB x
  · let M := max (m + 1) (n + 1)
    have hm : m < (orthStage α M).len :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _))
        (le_len_orthStage α M)
    have hn : n < (orthStage α M).len :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
        (le_len_orthStage α M)
    rw [modelSys_eq_of_lt α hm, modelSys_eq_of_lt α hn]
    exact (isOrthPrefix_orthStage α M).2 m hm n hn

private lemma hasSum_modelCoeff_sq (α : ℝ) :
    HasSum (fun i : ℕ ↦ (modelCoeff α i) ^ 2) 1 := by
  have henergy : ∀ m : ℕ,
      (∑ i ∈ Finset.range (orthStage α m).len, (modelCoeff α i) ^ 2) =
        ∑ r ∈ Finset.range m, (blockWeight r) ^ 2 := by
    intro m
    rw [← prefixCoeffEnergy_orthStage α m, prefixCoeffEnergy]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [modelCoeff_eq_of_lt α (Finset.mem_range.mp hi)]
  have hsum : Summable (fun i : ℕ ↦ (modelCoeff α i) ^ 2) := by
    refine summable_of_sum_range_le (c := 1) (fun i ↦ sq_nonneg _) fun N ↦ ?_
    calc
      (∑ i ∈ Finset.range N, (modelCoeff α i) ^ 2)
          ≤ ∑ i ∈ Finset.range (orthStage α N).len, (modelCoeff α i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_len_orthStage α N))
              fun _ _ _ ↦ sq_nonneg _
      _ = ∑ r ∈ Finset.range N, (blockWeight r) ^ 2 := henergy N
      _ ≤ ∑' r : ℕ, (blockWeight r) ^ 2 :=
            hasSum_blockWeight_sq.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
      _ = 1 := hasSum_blockWeight_sq.tsum_eq
  have hlim_sub : Filter.Tendsto
      (fun m : ℕ ↦ ∑ i ∈ Finset.range (orthStage α m).len, (modelCoeff α i) ^ 2)
      Filter.atTop (𝓝 (∑' i : ℕ, (modelCoeff α i) ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (le_len_orthStage α) Filter.tendsto_id)
  have hlim_one : Filter.Tendsto
      (fun m : ℕ ↦ ∑ i ∈ Finset.range (orthStage α m).len, (modelCoeff α i) ^ 2)
      Filter.atTop (𝓝 1) := by
    simp_rw [henergy]
    exact hasSum_blockWeight_sq.tendsto_sum_nat
  rw [← tendsto_nhds_unique hlim_sub hlim_one]
  exact hsum.hasSum

private lemma exists_stage_cesaro_oscillation {α : ℝ} (hα : 0 < α) {u : unitInterval → ℝ}
    (hu_coeff : ∀ k : ℕ, orthFourierCoeff (modelSys α) u k = modelCoeff α k)
    (m : ℕ) (x : unitInterval) :
    ∃ n ≥ m, (m : ℝ) / 2 - 1 ≤ |orthCesaroMean (modelSys α) α u n x| := by
  let S := orthStage α m
  have hS : IsOrthPrefix S := isOrthPrefix_orthStage α m
  let S₀ := padCheckpoint α S
  let L := max S₀.mesh (unitInterval.menchoffMeshLevel (blockOrder m))
  let T₀ := bumpMesh S₀ (L + 1)
  let T : ℕ → OrthPrefix := blockLoop α m L T₀
  have hT_ext_stage : ∀ r ≤ blockLen m, ExtendsPrefix (T r) (orthStage α (m + 1)) := by
    intro r hr
    exact extendsPrefix_blockLoop_of_le α m L T₀ hr
  have hcesaro_eq : ∀ r ≤ blockLen m,
      orthCesaroMean (modelSys α) α u (T r).len x = prefixCesaroSum α (T r) x := by
    intro r hr
    have hext := hT_ext_stage r hr
    rw [orthCesaroMean_eq_sum_of_orthFourierCoeff_eq (fun k _ ↦ hu_coeff k) x, prefixCesaroSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_Tr : i < (T r).len := Finset.mem_range.mp hi
    have hi_M : i < (orthStage α (m + 1)).len := lt_of_lt_of_le hi_Tr hext.1
    rw [modelCoeff_eq_of_lt α hi_M, modelSys_eq_of_lt α hi_M, hext.2.2 i hi_Tr, hext.2.1 i hi_Tr]
  have hm_le_T : ∀ r ≤ blockLen m, m ≤ (T r).len := by
    intro r _
    calc
      m ≤ S.len := le_len_orthStage α m
      _ ≤ S₀.len := (extendsPrefix_padCheckpoint α S).1
      _ = (T 0).len := rfl
      _ ≤ (T r).len := (extendsPrefix_blockLoop_of_le α m L T₀ (Nat.zero_le r)).1
  obtain ⟨k, hk_osc⟩ :=
    unitInterval.exists_le_abs_partialSum_menchoffBlock (two_le_blockOrder m) x
  let r : ℕ := (k : ℕ) + 1
  have hr_le : r ≤ blockLen m := k.isLt
  let A : ℝ := prefixPartialSum S x
  let B : ℝ := ∑ j : Fin (blockLen m),
    if j ≤ k then scaledMenchoffCoeff m j * boostedMenchoff m L j x else 0
  have hT0_part : prefixPartialSum (T 0) x = A := by
    simpa [T, A] using prefixPartialSum_blockLoop α m L S 0 (Nat.zero_le _) x
  have hTr_part : prefixPartialSum (T r) x = A + B := by
    rw [prefixPartialSum_blockLoop α m L S r hr_le x]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_iff : ((j : ℕ) < r) ↔ j ≤ k := by
      rw [Fin.le_iff_val_le_val]
      dsimp only [r]
      omega
    simp only [hj_iff]
  have hB_ge : (m : ℝ) ≤ |B| := by
    have hB_fac : B = (blockWeight m * unitInterval.rademacherSign L x) *
        ∑ j : Fin (blockLen m),
          if j ≤ k then
            unitInterval.menchoffCoeff (blockOrder m) j *
              unitInterval.menchoffBlock (blockOrder m) j x
          else 0 := by
      dsimp only [B, scaledMenchoffCoeff, boostedMenchoff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · ring
      · ring
    rw [hB_fac, abs_mul, abs_mul, abs_of_nonneg (blockWeight_nonneg m),
      unitInterval.abs_rademacherSign, mul_one]
    exact (le_blockWeight_mul_blockOrder m).trans
      (mul_le_mul_of_nonneg_left hk_osc (blockWeight_nonneg m))
  have htri : |B| ≤ |A + B| + |A| := by
    simpa only [add_sub_cancel_left] using abs_sub (A + B) A
  have happrox0 : |orthCesaroMean (modelSys α) α u (T 0).len x - A| ≤ 1 := by
    rw [hcesaro_eq 0 (Nat.zero_le _), ← hT0_part]
    exact abs_prefixCesaroSum_blockLoop_sub_le_one hα m hS 0 (Nat.zero_le _) x
  have happroxr : |orthCesaroMean (modelSys α) α u (T r).len x - (A + B)| ≤ 1 := by
    rw [hcesaro_eq r hr_le, ← hTr_part]
    exact abs_prefixCesaroSum_blockLoop_sub_le_one hα m hS r hr_le x
  rcases le_or_gt (|B| / 2) |A| with hcaseA | hcaseB
  · refine ⟨(T 0).len, hm_le_T 0 (Nat.zero_le _), ?_⟩
    have hrev : |A| - |orthCesaroMean (modelSys α) α u (T 0).len x| ≤
        |orthCesaroMean (modelSys α) α u (T 0).len x - A| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub A _
    linarith
  · refine ⟨(T r).len, hm_le_T r hr_le, ?_⟩
    have hrev : |A + B| - |orthCesaroMean (modelSys α) α u (T r).len x| ≤
        |orthCesaroMean (modelSys α) α u (T r).len x - (A + B)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub (A + B) _
    linarith

/-- **Universal unit-$L^2$-norm everywhere divergence model**: for every Cesàro order $\alpha > 0$,
there exist an orthonormal system $\psi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ and a function
$u \in L^2([0, 1])$ of unit $L^2$ norm ($\int_{[0, 1]} u(x)^2\,dx = 1$) such that at **every**
point $x \in [0, 1]$,
$$\limsup_{n \to \infty} \|\sigma_n^\alpha(x, u; \psi)\| = \top.$$ -/
theorem exists_unit_l2_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top
    {α : ℝ} (hα : 0 < α) :
    ∃ (ψ : ℕ → unitInterval → ℝ) (u : unitInterval → ℝ),
      unitInterval.IsOrthonormalSystem ψ ∧
      MemLp u 2 (volume : Measure unitInterval) ∧
      (∫ x : unitInterval, (u x) ^ 2) = 1 ∧
      ∀ x : unitInterval,
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean ψ α u n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  have hψ : unitInterval.IsOrthonormalSystem (modelSys α) := isOrthonormalSystem_modelSys α
  have hsum := hasSum_modelCoeff_sq α
  obtain ⟨u, hu_mem, hu_coeff, hu_sq⟩ := hψ.exists_memLp_orthFourierCoeff_eq hsum.summable
  rw [hsum.tsum_eq] at hu_sq
  refine ⟨modelSys α, u, hψ, hu_mem, hu_sq, fun x ↦ ?_⟩
  refine limsup_coe_nnnorm_eq_top_of_forall_exists fun C N ↦ ?_
  let m : ℕ := max N (Nat.ceil (2 * (C + 1)))
  obtain ⟨n, hnm, hosc⟩ := exists_stage_cesaro_oscillation hα hu_coeff m x
  have hmN : N ≤ m := le_max_left _ _
  have hmC : 2 * (C + 1) ≤ (m : ℝ) :=
    (Nat.le_ceil (2 * (C + 1))).trans (by exact_mod_cast le_max_right N _)
  exact ⟨n, hmN.trans hnm, by linarith⟩

/-- **Universal unit-$L^2$-norm almost-everywhere divergence model**: for every Cesàro order
$\alpha > 0$, there exist an orthonormal system $\psi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ and
$u \in L^2([0, 1])$ with $\int_{[0, 1]} u(x)^2\,dx = 1$ whose order-$\alpha$ Cesàro means satisfy
$\limsup_{n \to \infty} \|\sigma_n^\alpha(x, u; \psi)\| = \top$ almost everywhere on
`unitInterval`. -/
theorem exists_unit_l2_isOrthonormalSystem_limsup_orthCesaroMean_eq_top {α : ℝ} (hα : 0 < α) :
    ∃ (ψ : ℕ → unitInterval → ℝ) (u : unitInterval → ℝ),
      unitInterval.IsOrthonormalSystem ψ ∧
      MemLp u 2 (volume : Measure unitInterval) ∧
      (∫ x : unitInterval, (u x) ^ 2) = 1 ∧
      ∀ᵐ x ∂(volume : Measure unitInterval),
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean ψ α u n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  obtain ⟨ψ, u, hψ, hu, hnorm, hdiv⟩ :=
    exists_unit_l2_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top hα
  exact ⟨ψ, u, hψ, hu, hnorm, Eventually.of_forall hdiv⟩

/-! ### 5. Householder $L^2$-Reflection Transfer and Banach's Divergence Theorem -/

private lemma integral_sq_pos_iff_not_ae_eq_zero {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval)) :
    (0 < ∫ x : unitInterval, (f x) ^ 2) ↔ ¬ (f =ᵐ[volume] 0) := by
  have hnonneg : 0 ≤ ∫ x : unitInterval, (f x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg (f x)
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, Ne,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg (f x))
      hf.integrable_sq]
  refine not_congr ⟨fun hsq ↦ ?_, fun hf0 ↦ ?_⟩
  · filter_upwards [hsq] with x hx
    exact sq_eq_zero_iff.mp hx
  · filter_upwards [hf0] with x hx
    simp [hx]

private noncomputable def householderSystem (ψ : ℕ → unitInterval → ℝ) (v : unitInterval → ℝ)
    (nv2 : ℝ) (k : ℕ) (x : unitInterval) : ℝ :=
  ψ k x - (2 * orthFourierCoeff ψ v k / nv2) * v x

private lemma isOrthonormalSystem_householderSystem {ψ : ℕ → unitInterval → ℝ}
    (hψ : unitInterval.IsOrthonormalSystem ψ) {v : unitInterval → ℝ}
    (hv : MemLp v 2 (volume : Measure unitInterval))
    {nv2 : ℝ} (hnv2 : nv2 = ∫ x : unitInterval, (v x) ^ 2) (hnv2_pos : 0 < nv2) :
    unitInterval.IsOrthonormalSystem (householderSystem ψ v nv2) := by
  rw [unitInterval.isOrthonormalSystem_iff]
  refine ⟨fun k ↦ (hψ.memLp k).sub (hv.const_mul _), fun j k ↦ ?_⟩
  let cj : ℝ := orthFourierCoeff ψ v j
  let ck : ℝ := orthFourierCoeff ψ v k
  let βj : ℝ := 2 * cj / nv2
  let βk : ℝ := 2 * ck / nv2
  have hrew : (fun x : unitInterval ↦
        householderSystem ψ v nv2 j x * householderSystem ψ v nv2 k x) =
      fun x ↦
        ((ψ j x * ψ k x - βk * (v x * ψ j x)) - βj * (v x * ψ k x)) +
          (βj * βk) * (v x) ^ 2 := by
    ext x
    dsimp only [householderSystem, cj, ck, βj, βk]
    ring
  have hint_jk : Integrable (fun x : unitInterval ↦ ψ j x * ψ k x) := hψ.integrable_mul j k
  have hint_vj : Integrable (fun x : unitInterval ↦ v x * ψ j x) :=
    integrable_mul_of_memLp_two_local hv (hψ.memLp j)
  have hint_vk : Integrable (fun x : unitInterval ↦ v x * ψ k x) :=
    integrable_mul_of_memLp_two_local hv (hψ.memLp k)
  have hint_vv : Integrable (fun x : unitInterval ↦ (v x) ^ 2) := hv.integrable_sq
  have hint1 : Integrable (fun x : unitInterval ↦ ψ j x * ψ k x - βk * (v x * ψ j x)) :=
    hint_jk.sub (hint_vj.const_mul βk)
  have hint2 : Integrable (fun x : unitInterval ↦
      (ψ j x * ψ k x - βk * (v x * ψ j x)) - βj * (v x * ψ k x)) :=
    hint1.sub (hint_vk.const_mul βj)
  rw [hrew,
    integral_add hint2 (hint_vv.const_mul (βj * βk)),
    integral_sub hint1 (hint_vk.const_mul βj),
    integral_sub hint_jk (hint_vj.const_mul βk),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hψ.integral_mul j k, ← orthFourierCoeff_def ψ v j, ← orthFourierCoeff_def ψ v k, ← hnv2]
  change (((if j = k then (1 : ℝ) else 0) - βk * cj) - βj * ck) + (βj * βk) * nv2 =
    if j = k then 1 else 0
  have hcancel : -βk * cj - βj * ck + (βj * βk) * nv2 = 0 := by
    dsimp only [βj, βk]
    have hne : nv2 ≠ 0 := hnv2_pos.ne'
    field_simp [hne]
    ring
  linarith

private lemma orthFourierCoeff_householderSystem {ψ : ℕ → unitInterval → ℝ}
    (hψ : unitInterval.IsOrthonormalSystem ψ) {u f₁ : unitInterval → ℝ}
    (hu : MemLp u 2 (volume : Measure unitInterval))
    (hf₁ : MemLp f₁ 2 (volume : Measure unitInterval))
    (hu_sq : (∫ x : unitInterval, (u x) ^ 2) = 1)
    (hf₁_sq : (∫ x : unitInterval, (f₁ x) ^ 2) = 1)
    {nv2 : ℝ} (hnv2 : nv2 = ∫ x : unitInterval, (u x - f₁ x) ^ 2) (hnv2_pos : 0 < nv2)
    (k : ℕ) :
    orthFourierCoeff (householderSystem ψ (fun x ↦ u x - f₁ x) nv2) f₁ k =
      orthFourierCoeff ψ u k := by
  let v : unitInterval → ℝ := fun x ↦ u x - f₁ x
  have hv : MemLp v 2 (volume : Measure unitInterval) := hu.sub hf₁
  have hfv_int : Integrable (fun x : unitInterval ↦ f₁ x * v x) :=
    integrable_mul_of_memLp_two_local hf₁ hv
  have hfv_val : (∫ x : unitInterval, f₁ x * v x) = -nv2 / 2 := by
    have hpt : (fun x : unitInterval ↦ f₁ x * v x) =
        fun x ↦ (((u x) ^ 2 - (f₁ x) ^ 2) - (v x) ^ 2) / 2 := by
      ext x
      dsimp only [v]
      ring
    have hu_sub_f₁ : Integrable (fun x ↦ (u x) ^ 2 - (f₁ x) ^ 2) :=
      hu.integrable_sq.sub hf₁.integrable_sq
    rw [hpt, integral_div,
      integral_sub hu_sub_f₁ hv.integrable_sq,
      integral_sub hu.integrable_sq hf₁.integrable_sq, hu_sq, hf₁_sq, ← hnv2]
    ring
  let βk : ℝ := 2 * orthFourierCoeff ψ v k / nv2
  have hexp : orthFourierCoeff (householderSystem ψ v nv2) f₁ k =
      orthFourierCoeff ψ f₁ k - βk * ∫ x : unitInterval, f₁ x * v x := by
    rw [orthFourierCoeff_def, orthFourierCoeff_def]
    have hpt : (fun x : unitInterval ↦ f₁ x * householderSystem ψ v nv2 k x) =
        fun x ↦ f₁ x * ψ k x - βk * (f₁ x * v x) := by
      ext x
      dsimp only [householderSystem, βk]
      ring
    rw [hpt, integral_sub (integrable_mul_of_memLp_two_local hf₁ (hψ.memLp k))
      (hfv_int.const_mul βk), integral_const_mul]
  have hsum_uv : orthFourierCoeff ψ f₁ k + orthFourierCoeff ψ v k = orthFourierCoeff ψ u k := by
    rw [← orthFourierCoeff_add (integrable_mul_of_memLp_two_local hf₁ (hψ.memLp k))
      (integrable_mul_of_memLp_two_local hv (hψ.memLp k))]
    refine congrArg (fun g ↦ orthFourierCoeff ψ g k) ?_
    ext x
    dsimp only [Pi.add_apply, v]
    ring
  rw [hexp, hfv_val, ← hsum_uv]
  dsimp only [βk]
  have hne : nv2 ≠ 0 := hnv2_pos.ne'
  field_simp [hne]
  ring

private lemma abs_orthCesaroMean_householderSystem_sub_le {α : ℝ} (hα : 0 < α)
    {ψ : ℕ → unitInterval → ℝ} (hψ : unitInterval.IsOrthonormalSystem ψ) {u f₁ : unitInterval → ℝ}
    (hu : MemLp u 2 (volume : Measure unitInterval))
    (hf₁ : MemLp f₁ 2 (volume : Measure unitInterval))
    (hu_sq : (∫ x : unitInterval, (u x) ^ 2) = 1)
    (hf₁_sq : (∫ x : unitInterval, (f₁ x) ^ 2) = 1)
    {nv2 : ℝ} (hnv2 : nv2 = ∫ x : unitInterval, (u x - f₁ x) ^ 2) (hnv2_pos : 0 < nv2)
    (n : ℕ) (x : unitInterval) :
    |orthCesaroMean (householderSystem ψ (fun y ↦ u y - f₁ y) nv2) α f₁ n x -
        orthCesaroMean ψ α u n x| ≤
      |2 * (u x - f₁ x) / nv2| * ((1 + nv2) / 2) := by
  let v : unitInterval → ℝ := fun y ↦ u y - f₁ y
  have hv : MemLp v 2 (volume : Measure unitInterval) := hu.sub hf₁
  have hcoeff : ∀ k : ℕ, orthFourierCoeff (householderSystem ψ v nv2) f₁ k =
      orthFourierCoeff ψ u k :=
    orthFourierCoeff_householderSystem hψ hu hf₁ hu_sq hf₁_sq hnv2 hnv2_pos
  have hdiff : orthCesaroMean (householderSystem ψ v nv2) α f₁ n x - orthCesaroMean ψ α u n x =
      -(2 * v x / nv2) * ∑ k ∈ Finset.range n,
        Real.cesaroWeight α n k * orthFourierCoeff ψ u k * orthFourierCoeff ψ v k := by
    rw [orthCesaroMean_def, orthCesaroMean_def]
    simp_rw [hcoeff]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [householderSystem]
    ring
  rw [hdiff, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |∑ k ∈ Finset.range n,
        Real.cesaroWeight α n k * orthFourierCoeff ψ u k * orthFourierCoeff ψ v k|
        ≤ ∑ k ∈ Finset.range n,
            |Real.cesaroWeight α n k * orthFourierCoeff ψ u k * orthFourierCoeff ψ v k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n,
          ((orthFourierCoeff ψ u k) ^ 2 + (orthFourierCoeff ψ v k) ^ 2) / 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hw0 : 0 ≤ Real.cesaroWeight α n k := Real.cesaroWeight_nonneg (by linarith) n k
          have hw1 : Real.cesaroWeight α n k ≤ 1 := Real.cesaroWeight_le_one hα.le n k
          rw [abs_mul, abs_mul, abs_of_nonneg hw0]
          have hprod : |orthFourierCoeff ψ u k| * |orthFourierCoeff ψ v k| ≤
              ((orthFourierCoeff ψ u k) ^ 2 + (orthFourierCoeff ψ v k) ^ 2) / 2 := by
            have hsq := sq_nonneg (|orthFourierCoeff ψ u k| - |orthFourierCoeff ψ v k|)
            have hu2 : |orthFourierCoeff ψ u k| ^ 2 = (orthFourierCoeff ψ u k) ^ 2 := sq_abs _
            have hv2 : |orthFourierCoeff ψ v k| ^ 2 = (orthFourierCoeff ψ v k) ^ 2 := sq_abs _
            linarith
          calc
            Real.cesaroWeight α n k * |orthFourierCoeff ψ u k| * |orthFourierCoeff ψ v k|
                = Real.cesaroWeight α n k *
                    (|orthFourierCoeff ψ u k| * |orthFourierCoeff ψ v k|) := by ring
            _ ≤ 1 * (|orthFourierCoeff ψ u k| * |orthFourierCoeff ψ v k|) :=
                  mul_le_mul_of_nonneg_right hw1 (by positivity)
            _ ≤ ((orthFourierCoeff ψ u k) ^ 2 + (orthFourierCoeff ψ v k) ^ 2) / 2 := by linarith
    _ = ((∑ k ∈ Finset.range n, (orthFourierCoeff ψ u k) ^ 2) +
          ∑ k ∈ Finset.range n, (orthFourierCoeff ψ v k) ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ((∫ y : unitInterval, (u y) ^ 2) + ∫ y : unitInterval, (v y) ^ 2) / 2 := by
          have hbu := hψ.sum_sq_orthFourierCoeff_le hu (Finset.range n)
          have hbv := hψ.sum_sq_orthFourierCoeff_le hv (Finset.range n)
          linarith
    _ = (1 + nv2) / 2 := by rw [hu_sq, ← hnv2]

/-- **Banach's 1940 Divergence Theorem (everywhere form)**: for every Cesàro order $\alpha > 0$
and every function $f \in L^2([0, 1])$ that is not almost-everywhere zero on `unitInterval`, there
exists an orthonormal system $\varphi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ such that
$$\limsup_{n \to \infty} \|\sigma_n^\alpha(x, f; \varphi)\| = \top$$
at every point $x \in [0, 1]$. -/
theorem exists_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top {α : ℝ} (hα : 0 < α)
    {f : unitInterval → ℝ} (hf : MemLp f 2 (volume : Measure unitInterval))
    (hne : ¬ (f =ᵐ[volume] 0)) :
    ∃ φ : ℕ → unitInterval → ℝ, unitInterval.IsOrthonormalSystem φ ∧
      ∀ x : unitInterval,
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean φ α f n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  have hfsq_pos : 0 < ∫ x : unitInterval, (f x) ^ 2 :=
    (integral_sq_pos_iff_not_ae_eq_zero hf).mpr hne
  let nf : ℝ := Real.sqrt (∫ x : unitInterval, (f x) ^ 2)
  have hnf_pos : 0 < nf := Real.sqrt_pos.mpr hfsq_pos
  have hnf_sq : nf ^ 2 = ∫ x : unitInterval, (f x) ^ 2 := Real.sq_sqrt hfsq_pos.le
  let f₁ : unitInterval → ℝ := fun x ↦ nf⁻¹ * f x
  have hf₁ : MemLp f₁ 2 (volume : Measure unitInterval) := hf.const_mul nf⁻¹
  have hf_eq : f = fun x ↦ nf * f₁ x := by
    ext x
    dsimp only [f₁]
    rw [← mul_assoc, mul_inv_cancel₀ hnf_pos.ne', one_mul]
  have hf₁_sq : (∫ x : unitInterval, (f₁ x) ^ 2) = 1 := by
    have hpt : (fun x : unitInterval ↦ (f₁ x) ^ 2) = fun x ↦ (nf ^ 2)⁻¹ * (f x) ^ 2 := by
      ext x
      dsimp only [f₁]
      ring
    rw [hpt, integral_const_mul, hnf_sq, inv_mul_cancel₀ hfsq_pos.ne']
  obtain ⟨ψ, u, hψ, hu, hu_sq, hu_div⟩ :=
    exists_unit_l2_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top hα
  let v : unitInterval → ℝ := fun x ↦ u x - f₁ x
  have hv : MemLp v 2 (volume : Measure unitInterval) := hu.sub hf₁
  let nv2 : ℝ := ∫ x : unitInterval, (v x) ^ 2
  have hnv2_nonneg : 0 ≤ nv2 := integral_nonneg fun x ↦ sq_nonneg (v x)
  rcases eq_or_lt_of_le hnv2_nonneg with hnv2_zero | hnv2_pos
  · have hv_zero : v =ᵐ[volume] 0 := by
      by_contra hv_ne
      have hpos := (integral_sq_pos_iff_not_ae_eq_zero hv).mpr hv_ne
      change 0 < nv2 at hpos
      linarith
    have hf₁_ae : f₁ =ᵐ[volume] u := by
      filter_upwards [hv_zero] with x hx
      dsimp only [v, Pi.zero_apply] at hx
      linarith
    refine ⟨ψ, hψ, fun x ↦ ?_⟩
    have hmean_eq : ∀ n : ℕ, orthCesaroMean ψ α f n x = nf * orthCesaroMean ψ α u n x := by
      intro n
      rw [hf_eq, orthCesaroMean_const_mul, orthCesaroMean_congr_ae hf₁_ae α n x]
    simp_rw [hmean_eq]
    exact limsup_coe_nnnorm_const_mul_eq_top hnf_pos (hu_div x)
  · let φ := householderSystem ψ v nv2
    have hφ : unitInterval.IsOrthonormalSystem φ :=
      isOrthonormalSystem_householderSystem hψ hv rfl hnv2_pos
    refine ⟨φ, hφ, fun x ↦ ?_⟩
    have hf₁_div :
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean φ α f₁ n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ :=
      limsup_coe_nnnorm_eq_top_of_sub_le (hu_div x) fun n ↦
        abs_orthCesaroMean_householderSystem_sub_le hα hψ hu hf₁ hu_sq hf₁_sq rfl hnv2_pos n x
    have hmean_eq : ∀ n : ℕ, orthCesaroMean φ α f n x = nf * orthCesaroMean φ α f₁ n x := by
      intro n
      rw [hf_eq, orthCesaroMean_const_mul]
    simp_rw [hmean_eq]
    exact limsup_coe_nnnorm_const_mul_eq_top hnf_pos hf₁_div

/-- **Banach's Divergence Theorem for General Orthogonal Series (1940)**: for every Cesàro order
$\alpha > 0$ and every square-integrable function $f \in L^2([0, 1])$ that does not vanish almost
everywhere on `unitInterval`, there exists an orthonormal system
$\varphi : \mathbb{N} \to [0, 1] \to \mathbb{R}$ whose order-$\alpha$ Cesàro means of the Fourier
series of $f$ satisfy
$$\limsup_{n \to \infty} \|\sigma_n^\alpha(x, f; \varphi)\| = \top$$
at almost every $x \in [0, 1]$. -/
theorem exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top {α : ℝ} (hα : 0 < α)
    {f : unitInterval → ℝ} (hf : MemLp f 2 (volume : Measure unitInterval))
    (hne : ¬ (f =ᵐ[volume] 0)) :
    ∃ φ : ℕ → unitInterval → ℝ, unitInterval.IsOrthonormalSystem φ ∧
      ∀ᵐ x ∂(volume : Measure unitInterval),
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean φ α f n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ := by
  obtain ⟨φ, hφ, hdiv⟩ :=
    exists_isOrthonormalSystem_forall_limsup_orthCesaroMean_eq_top hα hf hne
  exact ⟨φ, hφ, Eventually.of_forall hdiv⟩

/-- Positive-energy formulation of **Banach's Divergence Theorem**: for every $\alpha > 0$ and
$f \in L^2([0, 1])$ with $\int_{[0, 1]} f(x)^2\,dx > 0$, there exists an orthonormal system
$\varphi$ on $[0, 1]$ such that $\limsup_{n \to \infty} \|\sigma_n^\alpha(x, f; \varphi)\| = \top$
almost everywhere. -/
theorem exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top_of_integral_sq_pos
    {α : ℝ} (hα : 0 < α) {f : unitInterval → ℝ}
    (hf : MemLp f 2 (volume : Measure unitInterval))
    (hpos : 0 < ∫ x : unitInterval, (f x) ^ 2) :
    ∃ φ : ℕ → unitInterval → ℝ, unitInterval.IsOrthonormalSystem φ ∧
      ∀ᵐ x ∂(volume : Measure unitInterval),
        Filter.limsup (fun n : ℕ ↦ (‖orthCesaroMean φ α f n x‖₊ : ℝ≥0∞)) Filter.atTop = ⊤ :=
  exists_isOrthonormalSystem_limsup_orthCesaroMean_eq_top hα hf
    ((integral_sq_pos_iff_not_ae_eq_zero hf).mp hpos)

end PaperLib.MeasureTheory
