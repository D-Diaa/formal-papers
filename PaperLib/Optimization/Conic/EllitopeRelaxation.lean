module

public import PaperLib.Optimization.Conic.Spectratope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Ellitope Semidefinite Relaxations and Rounding Bounds

Conic Slater duality, quadratic maximization rounding bounds (Juditsky & Nemirovski 2020, Ch. 4,
Prop. 4.6), and ellitope-to-Euclidean operator-norm bounds (Juditsky, Kotsalis & Nemirovski 2022,
Thm. 3.1), proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section
open Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped InnerProductSpace Matrix MatrixOrder NNReal
namespace Optimization

private lemma posSemidefRpow_half_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    {Y : Matrix d d ℝ} (hY : Y.PosSemidef) :
    Matrix.posSemidefRpow (1 / 2) Y * Matrix.posSemidefRpow (1 / 2) Y = Y := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hY (1 / 2) (1 / 2),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Matrix.posSemidefRpow_one hY.isHermitian]

private lemma bilinear_proj_eq {q n M N : Type*} [Fintype q] [Fintype n] [Fintype M] [Fintype N]
    (P : Matrix q M ℝ) (C : Matrix q n ℝ) (Q : Matrix n N ℝ) (u : M → ℝ) (y : N → ℝ) :
    (P *ᵥ u) ⬝ᵥ (C *ᵥ (Q *ᵥ y)) = u ⬝ᵥ ((Pᵀ * C * Q) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  simp only [Matrix.mul_assoc, mulVec_mulVec]

private lemma nonneg_of_forall_pos_add {a b : ℝ} (h : ∀ t > 0, 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra hb; push Not at hb
  have hle := h ((|a| + 1) / (-b)) (div_pos (by positivity) (neg_pos.mpr hb))
  have hc : (|a| + 1) / (-b) * b = -(|a| + 1) := by have := hb.ne; field_simp
  linarith [le_abs_self a]

private lemma isSymm_proj_mul {m n : Type*} [Fintype m] (P : Matrix m n ℝ) {C : Matrix m m ℝ}
    (hC : C.IsSymm) : (Pᵀ * C * P).IsSymm := by
  change (Pᵀ * C * P)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, hC.eq, Matrix.mul_assoc]

private lemma exists_smul_posDef_sub {m : Type*} [Finite m] {S C₀ : Matrix m m ℝ}
    (hS : S.PosDef) (hC₀ : C₀.IsSymm) : ∃ c : ℝ, 0 < c ∧ (c • S - C₀).PosDef := by
  classical
  cases nonempty_fintype m
  obtain ⟨ω, hω, hpsd⟩ := hS.exists_nonneg_posSemidef_add_smul (isHermitian_iff_isSymm.mpr hC₀.neg)
  have hsub : ((ω + 1) • S - C₀ - S).PosSemidef := by
    convert hpsd using 1; rw [add_smul, one_smul]; abel
  refine ⟨ω + 1, by positivity, PosDef.of_dotProduct_mulVec_pos
    (((hS.smul (by positivity)).isHermitian).sub (isHermitian_iff_isSymm.mpr hC₀)) fun y hy ↦ ?_⟩
  have h1 := hsub.dotProduct_mulVec_nonneg y; have h2 := hS.dotProduct_mulVec_pos hy
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h1
  rw [star_trivial] at h2 ⊢; linarith

private lemma exists_sInf_mem_of_isClosed {E : Type*} [TopologicalSpace E] {F K : Set E}
    (hFc : IsClosed F) (hKc : IsCompact K) {p₀ : E} (hp₀ : p₀ ∈ F) {φ : E → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ p ∈ F, 0 ≤ φ p) (hsub : ∀ p ∈ F, φ p ≤ φ p₀ → p ∈ K) :
    ∃ p ∈ F, φ p = sInf (φ '' F) := by
  have hp₀KF : p₀ ∈ K ∩ F := ⟨hsub p₀ hp₀ le_rfl, hp₀⟩
  obtain ⟨p, hpKF, hmin⟩ := (hKc.inter_right hFc).exists_isMinOn ⟨p₀, hp₀KF⟩ hφc.continuousOn
  refine ⟨p, hpKF.2, le_antisymm (le_csInf ⟨φ p₀, p₀, hp₀, rfl⟩ ?_)
    (csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hφ0 q hq⟩ ⟨p, hpKF.2, rfl⟩)⟩
  rintro _ ⟨q, hq, rfl⟩
  exact if hv : φ q ≤ φ p₀ then hmin ⟨hsub q hq hv, hq⟩ else (hmin hp₀KF).trans (le_of_not_ge hv)

/-- **Conic Slater duality for sublinear objectives under LMI constraints**. -/
theorem exists_psd_dual_of_bound {E m : Type*} [AddCommGroup E] [Module ℝ E] [Fintype m]
    {P : Set E} (hP0 : (0 : E) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hPsmul : ∀ (c : ℝ) {x : E}, 0 ≤ c → x ∈ P → c • x ∈ P) (L : E →ₗ[ℝ] Matrix m m ℝ)
    (hLs : ∀ x ∈ P, (L x).IsSymm) {φ : E → ℝ} (hφadd : ∀ x ∈ P, ∀ y ∈ P, φ (x + y) ≤ φ x + φ y)
    (hφsmul : ∀ (c : ℝ) {x : E}, 0 ≤ c → x ∈ P → φ (c • x) = c * φ x)
    {A₀ : Matrix m m ℝ} (hA₀s : A₀.IsSymm) {p₀ : E} (hp₀ : p₀ ∈ P)
    (hslater : (L p₀ - A₀).PosDef) {B : ℝ} (hB_le : ∀ p ∈ P, (L p - A₀).PosSemidef → B ≤ φ p) :
    ∃ W : Matrix m m ℝ, W.PosSemidef ∧ B ≤ (A₀ * W).trace ∧ ∀ p ∈ P, (L p * W).trace ≤ φ p := by
  classical
  have hφ0 : φ 0 = 0 := by simpa using hφsmul 0 le_rfl hP0
  let Sf := Matrix.SymmFrobenius m; let K := ProperCone.psdCone m
  let Wset : Set (WithLp 2 (Sf × ℝ)) :=
    {w | ∃ p ∈ P, ∃ Z ∈ K, w.fst.toMatrix = A₀ - L p + Z.toMatrix ∧ φ p - B < w.snd}
  have hW_conv : Convex ℝ Wset := fun w₁ ⟨p₁, hp₁, Z₁, hZ₁, hM₁, hlt₁⟩ w₂
      ⟨p₂, hp₂, Z₂, hZ₂, hM₂, hlt₂⟩ u v hu hv huv ↦
    ⟨u • p₁ + v • p₂, hPadd _ (hPsmul u hu hp₁) _ (hPsmul v hv hp₂), u • Z₁ + v • Z₂,
      K.convex hZ₁ hZ₂ hu hv huv, by
      change (u • w₁.fst + v • w₂.fst).toMatrix = _; simp only [map_add, map_smul, hM₁, hM₂]
      rw [show u • (A₀ - L p₁ + Z₁.toMatrix) + v • (A₀ - L p₂ + Z₂.toMatrix) =
        (u + v) • A₀ - (u • L p₁ + v • L p₂) + (u • Z₁.toMatrix + v • Z₂.toMatrix) by
          simp only [smul_add, smul_sub, add_smul]; abel, huv, one_smul], by
      have hφle := (hφadd _ (hPsmul u hu hp₁) _ (hPsmul v hv hp₂)).trans_eq
        (by rw [hφsmul u hu hp₁, hφsmul v hv hp₂])
      have hBeq : u * B + v * B = B := by rw [← add_mul, huv, one_mul]
      change φ (u • p₁ + v • p₂) - B < u * w₁.snd + v * w₂.snd
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · linarith [mul_lt_mul_of_pos_left hlt₁ hu', mul_le_mul_of_nonneg_left hlt₂.le hv]⟩
  have h0_not : (0 : WithLp 2 (Sf × ℝ)) ∉ Wset := by
    rintro ⟨p, hp, Z, hZ, h1, h2⟩; change (0 : Matrix m m ℝ) = _ at h1; change _ < (0 : ℝ) at h2
    linarith [hB_le p hp (by rw [show L p - A₀ = -(A₀ - L p) by abel,
      eq_neg_of_add_eq_zero_left h1.symm, neg_neg]; exact hZ)]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg ⟨WithLp.toLp 2
    (.ofIsSymm (A₀ - L p₀) (hA₀s.sub (hLs p₀ hp₀)), φ p₀ - B + 1), p₀, hp₀, 0, K.zero_mem,
    by simp, by change _ < φ p₀ - B + 1; linarith⟩ h0_not
  let V : Matrix m m ℝ := v.fst.toMatrix; let α : ℝ := v.snd
  have hv_ne : v.fst ≠ 0 ∨ α ≠ 0 := by
    by_contra! h0; exact hv0 ((WithLp.equiv 2 (Sf × ℝ)).injective (Prod.ext h0.1 h0.2))
  have hsep {p : E} (hp : p ∈ P) {Z : Sf} (hZ : Z ∈ K) {r : ℝ} (hr : 0 < r) :
      0 ≤ (V * A₀).trace - (V * L p).trace + (V * Z.toMatrix).trace + α * (φ p - B + r) := by
    have hle := hvW (WithLp.toLp 2 (.ofIsSymm (A₀ - L p + Z.toMatrix)
      ((hA₀s.sub (hLs p hp)).add Z.isSymm_toMatrix), φ p - B + r))
      ⟨p, hp, Z, hZ, by simp, by change φ p - B < φ p - B + r; linarith⟩
    rw [WithLp.prod_inner_apply, Matrix.SymmFrobenius.inner_eq_trace_mul, RCLike.inner_apply,
      conj_trivial, mul_comm (φ p - B + r)] at hle
    simpa [V, α, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub] using hle
  have hα_nn : 0 ≤ α := nonneg_of_forall_pos_add
    (a := (V * A₀).trace - (V * L p₀).trace + α * (φ p₀ - B)) fun r hr ↦ by
      have hle := hsep hp₀ K.zero_mem hr; simp at hle; linarith
  have hV_psd : V.PosSemidef := by
    change v.fst.toMatrix.PosSemidef
    rw [← ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro Z hZ; rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    refine nonneg_of_forall_pos_add (a := (V * A₀).trace - (V * L p₀).trace + α * (φ p₀ - B + 1))
      fun t ht ↦ ?_
    have hle := hsep hp₀ (K.smul_mem hZ ht.le) zero_lt_one
    change 0 ≤ _ + _ + (V * (t • Z.toMatrix)).trace + _ at hle
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at hle; linarith
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun h0 ↦ by
    have hle := hsep hp₀ K.zero_mem zero_lt_one
    rw [← h0, zero_mul, add_zero, map_zero, Matrix.mul_zero, trace_zero, add_zero, ← trace_sub,
      ← Matrix.mul_sub, show A₀ - L p₀ = -(L p₀ - A₀) by abel, Matrix.mul_neg, trace_neg] at hle
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual
      ((ProperCone.mem_interior_psdCone_iff (X := .ofIsSymm (L p₀ - A₀)
        hslater.isHermitian.isSymm)).mpr hslater)
      (by rw [ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff]; exact hV_psd)
      (hv_ne.resolve_right (not_not.mpr h0.symm))
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, trace_mul_comm] at hpos
    change 0 < (V * (L p₀ - A₀)).trace at hpos; linarith
  refine ⟨α⁻¹ • V, hV_psd.smul (inv_nonneg.mpr hα_pos.le), ?_, fun p hp ↦ ?_⟩
  · rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm A₀, ← div_eq_inv_mul,
      le_div_iff₀' hα_pos]
    linarith [nonneg_of_forall_pos_add (a := α) (b := (V * A₀).trace - α * B) fun t ht ↦ by
      have hle := hsep hP0 K.zero_mem (inv_pos.mpr ht)
      simp only [map_zero, hφ0, Matrix.mul_zero, trace_zero, sub_zero, add_zero, zero_sub] at hle
      have := mul_nonneg ht.le hle
      linarith [show t * ((V * A₀).trace + α * (-B + t⁻¹)) = t * ((V * A₀).trace - α * B) + α by
        have := ht.ne'; field_simp; ring]]
  · rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm (L p), ← div_eq_inv_mul,
      div_le_iff₀' hα_pos]
    linarith [nonneg_of_forall_pos_add (a := (V * A₀).trace + α * (-B + 1))
      (b := α * φ p - (V * L p).trace) fun t ht ↦ by
        have hle := hsep (hPsmul t ht.le hp) K.zero_mem zero_lt_one
        simp [map_smul, hφsmul t ht.le hp, trace_smul] at hle; linarith]

private lemma diag_quadForm_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hHs : H.IsSymm) {z : n → ℝ} (hz : ∀ i, z i ^ 2 = 1) :
    let U : Matrix n n ℝ := ((isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary : Matrix n n ℝ)
    z ⬝ᵥ ((Uᵀ * H * U) *ᵥ z) = H.trace := by
  intro U; let hH := isHermitian_iff_isSymm.mpr hHs
  have hU1 : Uᵀ * U = 1 := by simpa [U, star_eq_conjTranspose] using hH.eigenvectorUnitary.2.1
  have hsp := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hsp
  change H = U * diagonal hH.eigenvalues * Uᵀ at hsp
  rw [show Uᵀ * H * U = diagonal hH.eigenvalues by
    rw [show Uᵀ * H * U = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) by
      nth_rw 1 [hsp]; simp [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one],
    hH.trace_eq_sum_eigenvalues]
  simp only [dotProduct, mulVec_diagonal, RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by linear_combination hH.eigenvalues i * hz i

private lemma pi_gaussian_prod_exp {n : Type*} [Fintype n] (α β : n → ℝ) (hα : ∀ j, 2 * α j < 1) :
    Integrable (fun ζ : n → ℝ ↦ ∏ j, Real.exp (α j * ζ j ^ 2 + β j * ζ j))
        (Measure.pi fun _ : n ↦ gaussianReal 0 1) ∧
      ∫ ζ : n → ℝ, (∏ j, Real.exp (α j * ζ j ^ 2 + β j * ζ j))
          ∂(Measure.pi fun _ : n ↦ gaussianReal 0 1) =
        ∏ j, ((1 - 2 * α j) ^ (-1 / 2 : ℝ) * Real.exp (β j ^ 2 / (2 * (1 - 2 * α j)))) := by
  have hlaw : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := ⟨aemeasurable_id, Measure.map_id⟩
  have hf : ∀ j, Integrable (fun x : ℝ ↦ Real.exp (α j * x ^ 2 + β j * x)) (gaussianReal 0 1) := by
    intro j
    simpa only [one_mul] using
      PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
        (α := α j) (β := β j) (lam := 1) (by linarith [hα j])
  refine ⟨MeasureTheory.Integrable.fintype_prod hf, ?_⟩
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j x ↦ Real.exp (α j * x ^ 2 + β j * x))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [one_mul, mul_one, id_eq] using
    PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_gaussianReal hlaw
      (α := α j) (β := β j) (lam := 1) (by linarith [hα j])

private lemma rademacher_quad_exp_le_sqrt_three {n : Type*} [Fintype n] [DecidableEq n]
    {Abar : Matrix n n ℝ} (hAbar : Abar.PosSemidef) (htr : Abar.trace = 1) :
    (2 ^ Fintype.card n : ℝ)⁻¹ * ∑ ε : n → Bool, Real.exp ((1 / 3 : ℝ) *
      ((fun i ↦ if ε i then (1 : ℝ) else -1) ⬝ᵥ
        (Abar *ᵥ (fun i ↦ if ε i then (1 : ℝ) else -1)))) ≤ Real.sqrt 3 := by
  classical
  let sgn (ε : n → Bool) (i : n) : ℝ := if ε i then 1 else -1
  let hAH := hAbar.isHermitian; let ρ := hAH.eigenvalues
  let Q : Matrix n n ℝ := hAH.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal fun j ↦ Real.sqrt (ρ j); let B : Matrix n n ℝ := D * Qᵀ
  have hQQ : Qᵀ * Q = 1 := by simpa [Q, star_eq_conjTranspose] using hAH.eigenvectorUnitary.2.1
  have hDD : D * D = diagonal ρ := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j ↦ Real.mul_self_sqrt (hAbar.eigenvalues_nonneg j))
  have hBt : Bᵀ = Q * D := by rw [transpose_mul, transpose_transpose, (isSymm_diagonal _).eq]
  have hBtB : Bᵀ * B = Abar := by
    have hsp := hAH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hsp
    exact (by simp [B, hBt, Matrix.mul_assoc] : Bᵀ * B = Q * (D * D) * Qᵀ).trans (hDD ▸ hsp.symm)
  have hBBt : B * Bᵀ = diagonal ρ := by
    rw [show B * Bᵀ = D * (Qᵀ * Q) * D by simp [B, hBt, Matrix.mul_assoc], hQQ, Matrix.mul_one, hDD]
  have hquadB (u : n → ℝ) : u ⬝ᵥ (Abar *ᵥ u) = ∑ j, (B *ᵥ u) j ^ 2 := by
    rw [← hBtB, ← Matrix.mul_one Bᵀ, ← bilinear_proj_eq B 1 B u u, one_mulVec]
    simp [dotProduct, sq]
  have hquadBt (ζ : n → ℝ) : ∑ i, (Bᵀ *ᵥ ζ) i ^ 2 = ∑ j, ρ j * ζ j ^ 2 := by
    rw [show ∑ i, (Bᵀ *ᵥ ζ) i ^ 2 = (Bᵀ *ᵥ ζ) ⬝ᵥ (1 *ᵥ (Bᵀ *ᵥ ζ)) by simp [dotProduct, sq],
      bilinear_proj_eq Bᵀ 1 Bᵀ, transpose_transpose, Matrix.mul_one, hBBt]
    simp only [dotProduct, mulVec_diagonal, sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let c : ℝ := Real.sqrt (2 / 3); have hc2 : c ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hprod_eq (ζ u : n → ℝ) : ∏ i, Real.exp (c * (Bᵀ *ᵥ ζ) i * u i) =
      ∏ j, Real.exp (0 * ζ j ^ 2 + (c * (B *ᵥ u) j) * ζ j) := by
    have hd : ζ ⬝ᵥ (B *ᵥ u) = (Bᵀ *ᵥ ζ) ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [← Real.exp_sum, ← Real.exp_sum]; congr 1
    simpa [dotProduct, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using
      congrArg (c * ·) hd.symm
  let μG : Measure (n → ℝ) := Measure.pi fun _ : n ↦ gaussianReal 0 1
  have hhs (ε : n → Bool) := pi_gaussian_prod_exp (fun _ ↦ 0) (fun j ↦ c * (B *ᵥ sgn ε) j) (by simp)
  have hexp_hs (ε : n → Bool) : Real.exp ((1 / 3 : ℝ) * (sgn ε ⬝ᵥ (Abar *ᵥ sgn ε))) =
      ∫ ζ, (∏ i, Real.exp (c * (Bᵀ *ᵥ ζ) i * sgn ε i)) ∂μG := by
    rw [integral_congr_ae (.of_forall fun ζ ↦ hprod_eq ζ (sgn ε)), (hhs ε).2, hquadB,
      Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [mul_pow, hc2]; ring_nf
  have havg_eq : (2 ^ Fintype.card n : ℝ)⁻¹ *
        ∑ ε : n → Bool, Real.exp ((1 / 3 : ℝ) * (sgn ε ⬝ᵥ (Abar *ᵥ sgn ε))) =
      ∫ ζ, (∏ i, Real.cosh (c * (Bᵀ *ᵥ ζ) i)) ∂μG := by
    simp_rw [hexp_hs]; rw [← integral_finsetSum Finset.univ fun ε _ ↦
      (hhs ε).1.congr (.of_forall fun ζ ↦ (hprod_eq ζ (sgn ε)).symm), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only [sgn]
    have hprod := (Fintype.prod_sum
      fun (i : n) (b : Bool) ↦ Real.exp (c * (Bᵀ *ᵥ ζ) i * if b then 1 else -1)).symm
    have hbool (i : n) : (∑ b : Bool, Real.exp (c * (Bᵀ *ᵥ ζ) i * if b then 1 else -1)) =
        2 * Real.cosh (c * (Bᵀ *ᵥ ζ) i) := by simp [Real.cosh_eq]; ring
    simp_rw [hbool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hprod
    rw [hprod, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hρ_sum : ∑ j, ρ j = 1 := by simpa [ρ, htr] using hAH.trace_eq_sum_eigenvalues.symm
  have hρ_le1 (j : n) : ρ j ≤ 1 :=
    hρ_sum ▸ Finset.single_le_sum (fun i _ ↦ hAbar.eigenvalues_nonneg i) (Finset.mem_univ j)
  obtain ⟨hint1, hid1⟩ :=
    pi_gaussian_prod_exp (fun j ↦ (1 / 3) * ρ j) (fun _ ↦ 0) (fun j ↦ by linarith [hρ_le1 j])
  have hfun_eq (ζ : n → ℝ) : Real.exp ((1 / 3 : ℝ) * ∑ i, (Bᵀ *ᵥ ζ) i ^ 2) =
      ∏ j, Real.exp ((1 / 3) * ρ j * ζ j ^ 2 + 0 * ζ j) := by
    rw [hquadBt, Finset.mul_sum, Real.exp_sum]; exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
  have hgauss_id : ∫ ζ, Real.exp ((1 / 3 : ℝ) * ∑ i, (Bᵀ *ᵥ ζ) i ^ 2) ∂μG =
      ∏ j, (1 - (2 / 3 : ℝ) * ρ j) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_congr_ae (.of_forall hfun_eq), hid1]
    exact Finset.prod_congr rfl fun j _ ↦ by simp; congr 1 <;> ring
  have hcosh_le (ζ : n → ℝ) :
      ∏ i, Real.cosh (c * (Bᵀ *ᵥ ζ) i) ≤ Real.exp ((1 / 3 : ℝ) * ∑ i, (Bᵀ *ᵥ ζ) i ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]; gcongr with i
    exact (Real.cosh_le_exp_half_sq _).trans_eq (by congr 1; rw [mul_pow, hc2]; ring)
  have hle_int := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦
    (Real.cosh_pos _).le) (hint1.congr (.of_forall fun ζ ↦ (hfun_eq ζ).symm)) (.of_forall hcosh_le)
  have hprod_ge : ∀ s : Finset n, ∑ j ∈ s, ρ j ≤ 1 →
      1 - (2 / 3 : ℝ) * ∑ j ∈ s, ρ j ≤ ∏ j ∈ s, (1 - (2 / 3 : ℝ) * ρ j) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs; rw [Finset.sum_insert ha] at hs ⊢; rw [Finset.prod_insert ha]
      have hs0 : 0 ≤ ∑ j ∈ s, ρ j := Finset.sum_nonneg fun j _ ↦ hAbar.eigenvalues_nonneg j
      nlinarith [ih ((le_add_of_nonneg_left (hAbar.eigenvalues_nonneg a)).trans hs),
        (le_add_of_nonneg_right hs0).trans hs, mul_nonneg (hAbar.eigenvalues_nonneg a) hs0]
  have hprod_le : ∏ j, (1 - (2 / 3 : ℝ) * ρ j) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 3 := by
    rw [Real.finsetProd_rpow _ _ (fun j _ ↦ by linarith [hρ_le1 j])]
    have h3 : (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
        Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hprod_ge Finset.univ hρ_sum.le])
      (by norm_num)).trans_eq h3
  linarith [havg_eq, hle_int, hgauss_id, hprod_le]

section EllitopeQuad
variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
/-- Maximum of a quadratic form `xᵀ C x` over an ellitope `X`. -/
def ellitopeQuadMax (X : Ellitope m n ι) (C : Matrix m m ℝ) : ℝ :=
  sSup ((fun x ↦ x ⬝ᵥ (C *ᵥ x)) '' X.toSet)

@[simp] theorem ellitopeQuadMax_zero (X : Ellitope m n ι) : ellitopeQuadMax X 0 = 0 := by
  have himg : ((fun x ↦ x ⬝ᵥ ((0 : Matrix m m ℝ) *ᵥ x)) '' X.toSet) = {0} := by
    ext z; simp only [zero_mulVec, dotProduct_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, X.zero_mem_toSet, h.symm⟩⟩
  rw [ellitopeQuadMax, himg, csSup_singleton]

/-- Semidefinite upper bound `inf {φ_T(μ) | μ ≥ 0, ∑ k μ_k Q_k ⪰ Pᵀ C P}` on an ellitope `X`. -/
def ellitopeQuadBound (X : Ellitope m n ι) (C : Matrix m m ℝ) : ℝ :=
  sInf {v : ℝ | ∃ μ : ι → ℝ, (∀ k, 0 ≤ μ k) ∧
    (∑ k, μ k • X.base.quad k - X.projᵀ * C * X.proj).PosSemidef ∧ v = X.base.bound.supportFun μ}

/-- Maximum of a quadratic form `yᵀ C y` over a basic ellitope `Y`. -/
def basicEllitopeQuadMax [DecidableEq n] (Y : EllitopeBase n ι) (C : Matrix n n ℝ) : ℝ :=
  ellitopeQuadMax Y.toEllitope C

@[simp] theorem basicEllitopeQuadMax_eq [DecidableEq n] (Y : EllitopeBase n ι)
    (C : Matrix n n ℝ) : basicEllitopeQuadMax Y C = ellitopeQuadMax Y.toEllitope C := rfl

/-- Semidefinite upper bound `ellitopeQuadBound Y.toEllitope C` on a basic ellitope `Y`. -/
def basicEllitopeQuadBound [DecidableEq n] (Y : EllitopeBase n ι) (C : Matrix n n ℝ) : ℝ :=
  ellitopeQuadBound Y.toEllitope C

@[simp] theorem basicEllitopeQuadBound_eq [DecidableEq n] (Y : EllitopeBase n ι)
    (C : Matrix n n ℝ) : basicEllitopeQuadBound Y C = ellitopeQuadBound Y.toEllitope C := rfl

/-- Attainment of the semidefinite upper bound `ellitopeQuadBound X C`. -/
theorem exists_mem_ellitopeQuadBound (X : Ellitope m n ι) {C : Matrix m m ℝ} (hC : C.IsSymm) :
    ∃ μ : ι → ℝ, (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k • X.base.quad k - X.projᵀ * C * X.proj).PosSemidef ∧
      X.base.bound.supportFun μ = ellitopeQuadBound X C := by
  let C₀ := X.projᵀ * C * X.proj
  obtain ⟨M, hM, hsl⟩ := exists_smul_posDef_sub X.base.sum_posDef (isSymm_proj_mul X.proj hC)
  obtain ⟨r, hr, hco⟩ := X.base.bound.exists_pos_mul_sum_le_supportFun
  let F : Set (ι → ℝ) := {μ | (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k • X.base.quad k - C₀).PosSemidef}
  have hFc : IsClosed F := (isClosed_le continuous_const continuous_id).inter
    (isClosed_setOfPred_posSemidef.preimage (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop))
  obtain ⟨μ, ⟨hμ, hpsd⟩, heq⟩ := exists_sInf_mem_of_isClosed hFc
    (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ ↦ X.base.bound.supportFun (fun _ ↦ M) / r))
    (⟨fun _ ↦ hM.le, by simpa [Finset.smul_sum] using hsl.posSemidef⟩ : (fun _ ↦ M) ∈ F)
    X.base.bound.continuous_supportFun (fun ν _ ↦ X.base.bound.supportFun_nonneg ν)
    fun ν ⟨hν, _⟩ hv ↦ ⟨hν, fun k ↦ (le_div_iff₀' hr).mpr
      (by nlinarith [hco ν hν, Finset.single_le_sum (fun j _ ↦ hν j) (Finset.mem_univ k)])⟩
  refine ⟨μ, hμ, hpsd, heq.trans (congrArg sInf ?_)⟩; ext; simp [F, C₀, eq_comm, and_assoc]

/-- Weak duality `ellitopeQuadMax X C ≤ ellitopeQuadBound X C`. -/
theorem ellitopeQuadMax_le_ellitopeQuadBound (X : Ellitope m n ι) {C : Matrix m m ℝ}
    (hC : C.IsSymm) : ellitopeQuadMax X C ≤ ellitopeQuadBound X C := by
  obtain ⟨μ, hμ, hpsd, hμeq⟩ := exists_mem_ellitopeQuadBound X hC
  rw [ellitopeQuadMax, ← hμeq]; refine csSup_le ⟨_, ⟨0, X.zero_mem_toSet, rfl⟩⟩ ?_
  rintro _ ⟨_, ⟨y, ⟨t, ht, hle⟩, rfl⟩, rfl⟩
  have hq : 0 ≤ y ⬝ᵥ ((∑ k, μ k • X.base.quad k - X.projᵀ * C * X.proj) *ᵥ y) := by
    simpa using hpsd.dotProduct_mulVec_nonneg y
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hq
  calc (X.proj *ᵥ y) ⬝ᵥ (C *ᵥ (X.proj *ᵥ y)) = y ⬝ᵥ ((X.projᵀ * C * X.proj) *ᵥ y) :=
        bilinear_proj_eq X.proj C X.proj y y
    _ ≤ y ⬝ᵥ ((∑ k, μ k • X.base.quad k) *ᵥ y) := hq
    _ = ∑ k, μ k * (y ⬝ᵥ (X.base.quad k *ᵥ y)) := by
          simp [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul]
    _ ≤ μ ⬝ᵥ t := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hμ k)
    _ ≤ X.base.bound.supportFun μ := X.base.bound.dotProduct_le_supportFun ht μ

/-- Tightness of the semidefinite quadratic bound on an ellitope:
`ellitopeQuadBound X C ≤ 3 * log(√3 * |ι|) * ellitopeQuadMax X C`. -/
theorem ellitopeQuadBound_le_mul_ellitopeQuadMax [Nonempty ι] (X : Ellitope m n ι)
    {C : Matrix m m ℝ} (hC : C.IsSymm) :
    ellitopeQuadBound X C ≤ 3 * Real.log (Real.sqrt 3 * Fintype.card ι) * ellitopeQuadMax X C := by
  classical
  set B := ellitopeQuadBound X C; set Opt := ellitopeQuadMax X C
  have hbdd : BddAbove ((fun x ↦ x ⬝ᵥ (C *ᵥ x)) '' X.toSet) :=
    (X.isCompact_toSet.image (by simp only [dotProduct, mulVec]; fun_prop)).bddAbove
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlog_pos : 0 < Real.log (Real.sqrt 3 * Fintype.card ι) := Real.log_pos (by nlinarith)
  by_cases hB : B ≤ 0
  · exact hB.trans (mul_nonneg (by positivity)
      (by simpa [Opt, ellitopeQuadMax] using le_csSup hbdd ⟨0, X.zero_mem_toSet, rfl⟩))
  push Not at hB; let C₀ := X.projᵀ * C * X.proj; have hC₀ := isSymm_proj_mul X.proj hC
  obtain ⟨M, hM, hsl⟩ := exists_smul_posDef_sub X.base.sum_posDef hC₀
  let L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun μ ↦ ∑ k, μ k • X.base.quad k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  obtain ⟨W, hW, hBW, hLW⟩ := exists_psd_dual_of_bound (P := {μ : ι → ℝ | ∀ k, 0 ≤ μ k})
    (fun _ ↦ le_rfl) (fun _ h₁ _ h₂ k ↦ add_nonneg (h₁ k) (h₂ k))
    (fun _ _ hc h k ↦ mul_nonneg hc (h k)) L
    (fun μ _ ↦ isSymm_symmPencilEval (fun k ↦ (X.base.posSemidef k).isHermitian.isSymm) μ)
    (fun μ₁ _ μ₂ _ ↦ X.base.bound.supportFun_add_le μ₁ μ₂)
    (fun _ _ hc _ ↦ X.base.bound.supportFun_smul_of_nonneg hc _) hC₀ (p₀ := fun _ ↦ M)
    (fun _ ↦ hM.le) (by simpa [L, Finset.smul_sum] using hsl) (B := B)
    (fun μ hμ hpsd ↦ csInf_le ⟨0, fun _ ⟨ν, _, _, h⟩ ↦ h ▸ X.base.bound.supportFun_nonneg ν⟩
      ⟨μ, hμ, hpsd, rfl⟩)
  let t (k : ι) := (X.base.quad k * W).trace
  have ht_nn (k : ι) : 0 ≤ t k := (X.base.posSemidef k).trace_mul_nonneg hW
  have ht_mem : t ∈ X.base.bound.carrier :=
    X.base.bound.mem_of_nonneg_of_forall_le_supportFun ht_nn fun μ hμ ↦ by
      rw [show μ ⬝ᵥ t = ((∑ k, μ k • X.base.quad k) * W).trace by
        simp [t, dotProduct, Finset.sum_mul, trace_sum, trace_smul]]; exact hLW μ hμ
  let R := Matrix.posSemidefRpow (1 / 2) W; have hRs := Matrix.isSymm_posSemidefRpow (1 / 2) W
  have hRR : R * R = W := posSemidefRpow_half_mul_self hW
  let H := R * C₀ * R; have hRsR : Rᵀ = R := hRs.eq
  have hHs : H.IsSymm := by simpa [H, hRsR] using isSymm_proj_mul R hC₀
  let U : Matrix n n ℝ := (isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary
  let γ := 3 * Real.log (Real.sqrt 3 * Fintype.card ι); have hγ : 0 < γ := by dsimp [γ]; positivity
  let sgn (ε : n → Bool) (i : n) : ℝ := if ε i then 1 else -1
  let A (k : ι) := Uᵀ * (R * X.base.quad k * R) * U
  have hA_psd (k : ι) : (A k).PosSemidef := by
    simpa [A, conjTranspose_eq_transpose_of_trivial, hRsR] using
      ((X.base.posSemidef k).conjTranspose_mul_mul_same R).conjTranspose_mul_mul_same U
  have hA_tr (k : ι) : (A k).trace = t k := by
    have hU : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose] using (isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary.2.2
    rw [show A k = Uᵀ * (R * X.base.quad k * R) * U from rfl, Matrix.mul_assoc Uᵀ,
      trace_mul_comm Uᵀ, show R * X.base.quad k * R * U * Uᵀ = R * (X.base.quad k * R) * (U * Uᵀ)
        by simp [Matrix.mul_assoc], hU, Matrix.mul_one, trace_mul_comm R, Matrix.mul_assoc, hRR]
  let bad (k : ι) := Finset.univ.filter fun ε : n → Bool ↦ γ * t k < sgn ε ⬝ᵥ (A k *ᵥ sgn ε)
  have hbad_card (k : ι) : ((bad k).card : ℝ) * Fintype.card ι < (2 ^ Fintype.card n : ℝ) := by
    rcases (bad k).eq_empty_or_nonempty with hemp | hne; · simp [hemp]
    have htk_pos : 0 < t k := lt_of_le_of_ne (ht_nn k) fun h0 ↦ by
      obtain ⟨_, hε₀⟩ := hne; have hlt0 := (Finset.mem_filter.mp hε₀).2
      have hA0 : A k = 0 := (hA_psd k).trace_eq_zero_iff.mp ((hA_tr k).trans h0.symm)
      simp [hA0, ← h0] at hlt0
    have hmgf := rademacher_quad_exp_le_sqrt_three ((hA_psd k).smul (inv_nonneg.mpr htk_pos.le))
      (by simp [trace_smul, hA_tr k, inv_mul_cancel₀ htk_pos.ne'])
    have hmarkov : ((bad k).card : ℝ) * (Real.sqrt 3 * Fintype.card ι) <
        ∑ ε : n → Bool, Real.exp ((1 / 3 : ℝ) * (sgn ε ⬝ᵥ (((t k)⁻¹ • A k) *ᵥ sgn ε))) := by
      have hbd : ((bad k).card : ℝ) * (Real.sqrt 3 * Fintype.card ι) =
          ∑ _ ∈ bad k, Real.exp (γ / 3) := by
        rw [show γ / 3 = Real.log (Real.sqrt 3 * Fintype.card ι) by dsimp [γ]; ring,
          Real.exp_log (by positivity)]; simp
      refine hbd ▸ (Finset.sum_lt_sum_of_nonempty hne fun ε hε ↦ Real.exp_lt_exp.mpr ?_).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ (Real.exp_pos _).le)
      have hlt := (Finset.mem_filter.mp hε).2
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hdiv : γ < (t k)⁻¹ * (sgn ε ⬝ᵥ (A k *ᵥ sgn ε)) := by
        rw [inv_mul_eq_div, lt_div_iff₀' htk_pos]; linarith
      linarith
    rw [inv_mul_le_iff₀ (by positivity)] at hmgf
    exact lt_of_mul_lt_mul_right (by linarith) (Real.sqrt_nonneg 3)
  have hex : ∃ epsStar : n → Bool, ∀ k, sgn epsStar ⬝ᵥ (A k *ᵥ sgn epsStar) ≤ γ * t k := by
    by_contra! hall
    have hc : (2 ^ Fintype.card n : ℝ) ≤ ∑ k, ((bad k).card : ℝ) := by
      have hsub := Finset.card_le_card (s := Finset.univ) fun ε _ ↦ let ⟨k, hk⟩ := hall ε
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hsub
      exact (by exact_mod_cast hsub : (2 ^ Fintype.card n : ℝ) ≤
        ((Finset.univ.biUnion bad).card : ℝ)).trans (by exact_mod_cast Finset.card_biUnion_le)
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hbad_card k
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hsum
    nlinarith
  obtain ⟨epsStar, hok⟩ := hex; let yStar : n → ℝ := (Real.sqrt γ)⁻¹ • ((R * U) *ᵥ sgn epsStar)
  have hsq_inv : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, Real.sq_sqrt hγ.le]
  have hyStar_mem : yStar ∈ X.base.toSet := ⟨t, ht_mem, fun k ↦ by
    have hq : yStar ⬝ᵥ (X.base.quad k *ᵥ yStar) = γ⁻¹ * (sgn epsStar ⬝ᵥ (A k *ᵥ sgn epsStar)) := by
      simp only [yStar, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
        bilinear_proj_eq (R * U) (X.base.quad k) (R * U), transpose_mul, A, Matrix.mul_assoc]
      rw [hRs.eq, ← mul_assoc, ← sq, hsq_inv]
    rw [hq, inv_mul_le_iff₀' hγ, mul_comm (t k) γ]; exact hok k⟩
  have hobj_eq : (X.proj *ᵥ yStar) ⬝ᵥ (C *ᵥ (X.proj *ᵥ yStar)) = γ⁻¹ * (C₀ * W).trace := by
    have hdiag := diag_quadForm_of_sq_eq_one hHs (z := sgn epsStar) fun i ↦ by
      dsimp [sgn]; split_ifs <;> norm_num
    have hH_tr : H.trace = (C₀ * W).trace := by
      rw [show H = R * C₀ * R from rfl, Matrix.mul_assoc R, trace_mul_comm R, Matrix.mul_assoc, hRR]
    rw [bilinear_proj_eq X.proj C X.proj]; change yStar ⬝ᵥ (C₀ *ᵥ yStar) = _
    simp only [yStar, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      bilinear_proj_eq (R * U) C₀ (R * U), transpose_mul]
    rw [hRs.eq, show Uᵀ * R * C₀ * (R * U) = Uᵀ * H * U by simp [H, Matrix.mul_assoc], hdiag,
      hH_tr, ← mul_assoc, ← sq, hsq_inv]
  have hOpt_ge : γ⁻¹ * B ≤ Opt := (mul_le_mul_of_nonneg_left hBW (inv_nonneg.mpr hγ.le)).trans
    (hobj_eq ▸ le_csSup hbdd ⟨X.proj *ᵥ yStar, ⟨yStar, hyStar_mem, rfl⟩, rfl⟩)
  rw [inv_mul_le_iff₀' hγ, mul_comm Opt] at hOpt_ge; exact hOpt_ge
end EllitopeQuad

private lemma posSemidef_fromBlocks_euclid_iff {ν n : Type*} [Fintype ν] [Finite n]
    [DecidableEq ν] (A : Matrix ν n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) : (Matrix.fromBlocks (lam • (1 : Matrix ν ν ℝ))
      ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • Aᵀ) S).PosSemidef ↔ ((4 * lam) • S - Aᵀ * A).PosSemidef := by
  classical
  cases nonempty_fintype n
  rw [← transpose_smul (1 / 2 : ℝ) A,
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_smul, Matrix.hermitianPseudoInverse_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, Matrix.one_mul, mul_zero, zero_sub, PosSemidef.zero, true_and]
    have hA0 : (1 / 2 : ℝ) • A = 0 ↔ A = 0 :=
      ⟨fun h ↦ by simpa using congrArg ((2 : ℝ) • ·) h, fun h ↦ by simp [h]⟩
    refine ⟨fun ⟨h1, _⟩ ↦ by simp [hA0.mp h1, PosSemidef.zero], fun hneg ↦ ⟨hA0.mpr ?_, hS⟩⟩
    refine Matrix.ext fun i j ↦ sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum
      (fun r _ ↦ sq_nonneg (A r j)) (Finset.mem_univ i)).trans ?_) (sq_nonneg _))
    have h0 := hneg.dotProduct_mulVec_nonneg (Pi.single j 1)
    simp only [star_trivial, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at h0
    linarith
  · have hpd : (lam • (1 : Matrix ν ν ℝ)).PosDef := PosDef.one.smul hlam_pos
    have hinv : (lam • (1 : Matrix ν ν ℝ)).hermitianPseudoInverse = lam⁻¹ • 1 := by
      rw [Matrix.hermitianPseudoInverse_of_posDef hpd]
      exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam_pos.ne',
        one_smul, Matrix.mul_one])
    have hsch : S - ((1 / 2 : ℝ) • A)ᵀ * (lam⁻¹ • (1 : Matrix ν ν ℝ)) * ((1 / 2 : ℝ) • A) =
        (4 * lam)⁻¹ • ((4 * lam) • S - Aᵀ * A) := by
      rw [transpose_smul, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        _root_.mul_inv_rev]; congr 1; ring
    rw [hinv, smul_mul_smul_comm, mul_inv_cancel₀ hlam_pos.ne', one_smul, Matrix.mul_one,
      sub_self, Matrix.zero_mul, hsch]
    have hmul : (4 * lam) * (lam⁻¹ * (4 : ℝ)⁻¹) = 1 := by field_simp
    exact ⟨fun ⟨_, _, h⟩ ↦ by
        simpa [smul_smul, hmul] using h.smul (by positivity : (0 : ℝ) ≤ 4 * lam),
      fun h ↦ ⟨hpd.posSemidef, rfl, h.smul (inv_nonneg.mpr (by positivity))⟩⟩

section EllitopeOpNorm
variable {m n ι ν : Type*} [Fintype m] [Fintype n] [Fintype ι] [Fintype ν]
/-- Ellitope-to-Euclidean operator norm `‖Q‖_{X, 2} = sup_{x ∈ X} ‖Q x‖₂`. -/
def ellitopeEuclidOpNorm (X : Ellitope m n ι) (Q : Matrix ν m ℝ) : ℝ :=
  sSup ((fun x ↦ ‖WithLp.toLp 2 (Q *ᵥ x)‖) '' X.toSet)

/-- Unfolding lemma for `ellitopeEuclidOpNorm`. -/
theorem ellitopeEuclidOpNorm_def (X : Ellitope m n ι) (Q : Matrix ν m ℝ) :
    ellitopeEuclidOpNorm X Q = sSup ((fun x ↦ ‖WithLp.toLp 2 (Q *ᵥ x)‖) '' X.toSet) := rfl

/-- Semidefinite operator-norm upper bound on an ellitope `X`. -/
def ellitopeEuclidOpBound [DecidableEq ν] (X : Ellitope m n ι) (Q : Matrix ν m ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (lam : ℝ) (μ : ι → ℝ), 0 ≤ lam ∧ (∀ k, 0 ≤ μ k) ∧
    (Matrix.fromBlocks (lam • (1 : Matrix ν ν ℝ)) ((1 / 2 : ℝ) • (Q * X.proj))
      ((1 / 2 : ℝ) • (Q * X.proj)ᵀ) (∑ k, μ k • X.base.quad k)).PosSemidef ∧
    v = lam + X.base.bound.supportFun μ}

private lemma ellitopeEuclidOpNorm_eq_sqrt_quadMax (X : Ellitope m n ι)
    (Q : Matrix ν m ℝ) : ellitopeEuclidOpNorm X Q = Real.sqrt (ellitopeQuadMax X (Qᵀ * Q)) := by
  have hsq (x : m → ℝ) : ‖WithLp.toLp 2 (Q *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) :=
    PaperLib.Matrix.norm_toLp_mulVec_sq Q x
  have hcomp_op : IsCompact ((fun x ↦ ‖WithLp.toLp 2 (Q *ᵥ x)‖) '' X.toSet) :=
    X.isCompact_toSet.image (by
      rw [show (fun x : m → ℝ ↦ ‖WithLp.toLp 2 (Q *ᵥ x)‖) =
          fun x ↦ Real.sqrt (x ⬝ᵥ ((Qᵀ * Q) *ᵥ x)) by
        ext x; rw [← Real.sqrt_sq (norm_nonneg _), hsq]]
      simp only [dotProduct, mulVec]; fun_prop)
  have hcomp_q : IsCompact ((fun x ↦ x ⬝ᵥ ((Qᵀ * Q) *ᵥ x)) '' X.toSet) :=
    X.isCompact_toSet.image (by simp only [dotProduct, mulVec]; fun_prop)
  have h0q : 0 ≤ ellitopeQuadMax X (Qᵀ * Q) := by
    simpa [ellitopeQuadMax] using le_csSup hcomp_q.bddAbove ⟨0, X.zero_mem_toSet, rfl⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, X.zero_mem_toSet, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [Real.le_sqrt (norm_nonneg _) h0q, hsq]
    exact le_csSup hcomp_q.bddAbove ⟨x, hx, rfl⟩
  · obtain ⟨x₀, hx₀, hxeq⟩ := hcomp_q.sSup_mem ⟨_, ⟨0, X.zero_mem_toSet, rfl⟩⟩
    dsimp only at hxeq; rw [ellitopeQuadMax, ← hxeq, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    exact le_csSup hcomp_op.bddAbove ⟨x₀, hx₀, rfl⟩

private lemma ellitopeEuclidOpBound_eq_sqrt_quadBound_and_exists [DecidableEq ν]
    (X : Ellitope m n ι) (Q : Matrix ν m ℝ) :
    ellitopeEuclidOpBound X Q = Real.sqrt (ellitopeQuadBound X (Qᵀ * Q)) ∧
      ∃ (lam : ℝ) (μ : ι → ℝ), 0 ≤ lam ∧ (∀ k, 0 ≤ μ k) ∧
        (Matrix.fromBlocks (lam • (1 : Matrix ν ν ℝ)) ((1 / 2 : ℝ) • (Q * X.proj))
          ((1 / 2 : ℝ) • (Q * X.proj)ᵀ) (∑ k, μ k • X.base.quad k)).PosSemidef ∧
        lam + X.base.bound.supportFun μ = ellitopeEuclidOpBound X Q := by
  let A := Q * X.proj
  have hAtA : Aᵀ * A = X.projᵀ * (Qᵀ * Q) * X.proj := by simp [A, transpose_mul, Matrix.mul_assoc]
  obtain ⟨muStar, hmuStar, hpsdStar, hvalStar⟩ :=
    exists_mem_ellitopeQuadBound X (by simpa using isSymm_proj_mul Q isSymm_one)
  set u := ellitopeQuadBound X (Qᵀ * Q)
  have hu_nn : 0 ≤ u := hvalStar ▸ X.base.bound.supportFun_nonneg muStar
  have hS_psd {μ : ι → ℝ} (hμ : ∀ k, 0 ≤ μ k) : (∑ k, μ k • X.base.quad k).PosSemidef :=
    posSemidef_sum Finset.univ fun k _ ↦ (X.base.posSemidef k).smul (hμ k)
  have hex : ∃ (lam : ℝ) (μ : ι → ℝ), 0 ≤ lam ∧ (∀ k, 0 ≤ μ k) ∧
      (Matrix.fromBlocks (lam • (1 : Matrix ν ν ℝ)) ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • Aᵀ)
        (∑ k, μ k • X.base.quad k)).PosSemidef ∧ lam + X.base.bound.supportFun μ = Real.sqrt u := by
    rcases eq_or_lt_of_le hu_nn with hu0 | hupos
    · refine ⟨0, 0, le_rfl, fun _ ↦ le_rfl, ?_, by simp [← hu0]⟩
      rw [posSemidef_fromBlocks_euclid_iff A (by simp [PosSemidef.zero]) le_rfl, mul_zero,
        zero_smul, hAtA]
      obtain ⟨r, hr, hcoerc⟩ := X.base.bound.exists_pos_mul_sum_le_supportFun
      have hsum0 : ∑ k, muStar k = 0 := le_antisymm (nonpos_of_mul_nonpos_right
        (by linarith [hcoerc muStar hmuStar, hvalStar.trans hu0.symm]) hr)
        (Finset.sum_nonneg fun k _ ↦ hmuStar k)
      have hmk0 (k : ι) : muStar k = 0 := le_antisymm
        (hsum0 ▸ Finset.single_le_sum (fun j _ ↦ hmuStar j) (Finset.mem_univ k)) (hmuStar k)
      simpa [hmk0] using hpsdStar
    · let lamStar := Real.sqrt u / 2; let muDiam := (2 * Real.sqrt u)⁻¹ • muStar
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hupos).ne'
      refine ⟨lamStar, muDiam, by dsimp [lamStar]; positivity,
        fun k ↦ mul_nonneg (by positivity) (hmuStar k), ?_, ?_⟩
      · rw [posSemidef_fromBlocks_euclid_iff A (S := ∑ k, muDiam k • X.base.quad k)
          (hS_psd fun k ↦ mul_nonneg (by positivity) (hmuStar k))
          (show 0 ≤ lamStar by dsimp [lamStar]; positivity), hAtA,
          show (4 * lamStar) • ∑ k, muDiam k • X.base.quad k = ∑ k, muStar k • X.base.quad k by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [muDiam]; rw [Pi.smul_apply, smul_eq_mul, smul_smul]
            congr 1; dsimp only [lamStar]; field_simp; ring]
        exact hpsdStar
      · rw [X.base.bound.supportFun_smul_of_nonneg (by positivity), hvalStar]
        change Real.sqrt u / 2 + _ * u = _; field_simp; rw [Real.sq_sqrt hupos.le]; ring
  obtain ⟨lamStar, muDiam, hlamS, hmuD, hpsdD, hvalD⟩ := hex
  have hge : Real.sqrt u ≤ ellitopeEuclidOpBound X Q := by
    refine le_csInf ⟨Real.sqrt u, lamStar, muDiam, hlamS, hmuD, hpsdD, hvalD.symm⟩ ?_
    rintro v ⟨lam, μ, hlam, hμ, hblk, rfl⟩
    rw [Real.sqrt_le_iff]; refine ⟨by linarith [X.base.bound.supportFun_nonneg μ], ?_⟩
    rw [posSemidef_fromBlocks_euclid_iff A (hS_psd hμ) hlam, hAtA, Finset.smul_sum] at hblk
    have hle1 : u ≤ X.base.bound.supportFun ((4 * lam) • μ) :=
      csInf_le ⟨0, fun _ ⟨ν, _, _, h⟩ ↦ h ▸ X.base.bound.supportFun_nonneg ν⟩
        ⟨(4 * lam) • μ, fun k ↦ mul_nonneg (by positivity) (hμ k),
          by simpa [mul_smul] using hblk, rfl⟩
    rw [X.base.bound.supportFun_smul_of_nonneg (by positivity)] at hle1
    nlinarith [sq_nonneg (lam - X.base.bound.supportFun μ)]
  have heq : ellitopeEuclidOpBound X Q = Real.sqrt u := le_antisymm
    (csInf_le ⟨0, fun _ ⟨lam, μ, _, _, _, h⟩ ↦ h ▸ by linarith [X.base.bound.supportFun_nonneg μ]⟩
      ⟨lamStar, muDiam, hlamS, hmuD, hpsdD, hvalD.symm⟩) hge
  exact ⟨heq, lamStar, muDiam, hlamS, hmuD, hpsdD, hvalD.trans heq.symm⟩

/-- Exact identity `ellitopeEuclidOpBound X Q = Real.sqrt (ellitopeQuadBound X (Qᵀ * Q))`. -/
theorem ellitopeEuclidOpBound_eq_sqrt_quadBound [DecidableEq ν] (X : Ellitope m n ι)
    (Q : Matrix ν m ℝ) : ellitopeEuclidOpBound X Q = Real.sqrt (ellitopeQuadBound X (Qᵀ * Q)) :=
  (ellitopeEuclidOpBound_eq_sqrt_quadBound_and_exists X Q).1

/-- Weak duality `ellitopeEuclidOpNorm X Q ≤ ellitopeEuclidOpBound X Q`. -/
theorem ellitopeEuclidOpNorm_le_bound [DecidableEq ν] (X : Ellitope m n ι)
    (Q : Matrix ν m ℝ) : ellitopeEuclidOpNorm X Q ≤ ellitopeEuclidOpBound X Q := by
  rw [ellitopeEuclidOpNorm_eq_sqrt_quadMax, ellitopeEuclidOpBound_eq_sqrt_quadBound]
  exact Real.sqrt_le_sqrt
    (ellitopeQuadMax_le_ellitopeQuadBound X (by simpa using isSymm_proj_mul Q isSymm_one))

/-- Tightness of the semidefinite operator-norm bound on an ellitope:
`ellitopeEuclidOpBound X Q ≤ (12 / 5) * √(log (4 * |ι|)) * ellitopeEuclidOpNorm X Q`. -/
theorem ellitopeEuclidOpBound_le_mul_opNorm [DecidableEq ν] [Nonempty ι]
    (X : Ellitope m n ι) (Q : Matrix ν m ℝ) : ellitopeEuclidOpBound X Q ≤
      (12 / 5 : ℝ) * Real.sqrt (Real.log (4 * Fintype.card ι)) * ellitopeEuclidOpNorm X Q := by
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hlog_le : Real.log (Real.sqrt 3 * Fintype.card ι) ≤ Real.log (4 * Fintype.card ι) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by positivity))
  have hlog_nn : 0 ≤ Real.log (Real.sqrt 3 * Fintype.card ι) := Real.log_nonneg (by nlinarith)
  rw [ellitopeEuclidOpBound_eq_sqrt_quadBound, ellitopeEuclidOpNorm_eq_sqrt_quadMax]
  calc Real.sqrt (ellitopeQuadBound X (Qᵀ * Q))
      ≤ Real.sqrt (3 * Real.log (Real.sqrt 3 * Fintype.card ι) * ellitopeQuadMax X (Qᵀ * Q)) :=
        Real.sqrt_le_sqrt (ellitopeQuadBound_le_mul_ellitopeQuadMax X
          (by simpa using isSymm_proj_mul Q isSymm_one))
    _ = Real.sqrt 3 * Real.sqrt (Real.log (Real.sqrt 3 * Fintype.card ι)) *
          Real.sqrt (ellitopeQuadMax X (Qᵀ * Q)) := by
        rw [Real.sqrt_mul (mul_nonneg (by norm_num) hlog_nn), Real.sqrt_mul (by norm_num)]
    _ ≤ (12 / 5 : ℝ) * Real.sqrt (Real.log (4 * Fintype.card ι)) *
          Real.sqrt (ellitopeQuadMax X (Qᵀ * Q)) := by
        have hs3 : Real.sqrt 3 ≤ 12 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        gcongr
end EllitopeOpNorm
section EllitopeOpNormAttainment
variable {m n ι ν : Type*} [Fintype m] [Fintype n] [Fintype ι] [Finite ν] [DecidableEq ν]
/-- Attainment of the semidefinite operator-norm bound `ellitopeEuclidOpBound X Q`. -/
theorem exists_mem_ellitopeEuclidOpBound (X : Ellitope m n ι) (Q : Matrix ν m ℝ) :
    ∃ (lam : ℝ) (μ : ι → ℝ), 0 ≤ lam ∧ (∀ k, 0 ≤ μ k) ∧
      (Matrix.fromBlocks (lam • (1 : Matrix ν ν ℝ)) ((1 / 2 : ℝ) • (Q * X.proj))
        ((1 / 2 : ℝ) • (Q * X.proj)ᵀ) (∑ k, μ k • X.base.quad k)).PosSemidef ∧
      lam + X.base.bound.supportFun μ = ellitopeEuclidOpBound X Q := by
  cases nonempty_fintype ν; exact (ellitopeEuclidOpBound_eq_sqrt_quadBound_and_exists X Q).2
end EllitopeOpNormAttainment

/-- Exactness of the SDP bound on the planar unit square: `Opt(I_2) = Bound(I_2) = 2`. -/
theorem basicEllitopeQuadMax_unitSquare_one :
    basicEllitopeQuadMax unitSquareBasicEllitope 1 = 2 ∧
      basicEllitopeQuadBound unitSquareBasicEllitope 1 = 2 := by
  have hmax : basicEllitopeQuadMax unitSquareBasicEllitope 1 = 2 := by
    rw [basicEllitopeQuadMax, ellitopeQuadMax, Ellitope.toSet_toEllitope]
    refine le_antisymm (csSup_le ⟨_, ⟨0, unitSquareBasicEllitope.zero_mem_toSet, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩; rw [mem_unitSquareBasicEllitope_iff] at hy
      have := abs_le.mp (hy 0); have := abs_le.mp (hy 1)
      simp only [dotProduct, one_mulVec, Fin.sum_univ_two]; nlinarith
    · have hbdd := (unitSquareBasicEllitope.isCompact_toSet.image (by
        simp only [dotProduct, one_mulVec]; fun_prop : Continuous fun x : Fin 2 → ℝ ↦
          x ⬝ᵥ (1 *ᵥ x))).bddAbove
      simpa [dotProduct] using
        le_csSup hbdd ⟨1, (mem_unitSquareBasicEllitope_iff _).mpr fun _ ↦ by norm_num, rfl⟩
  refine ⟨hmax, le_antisymm ?_
    (hmax ▸ ellitopeQuadMax_le_ellitopeQuadBound unitSquareBasicEllitope.toEllitope isSymm_one)⟩
  have hsup1 : unitSquareBasicEllitope.bound.supportFun 1 = 2 :=
    le_antisymm (unitSquareBasicEllitope.bound.supportFun_le_iff.mpr fun t ht ↦ by
      have ht' := EllitopeBoundingSet.mem_unitCube_iff.mp ht
      simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul]
      linarith [(ht' 0).2, (ht' 1).2])
      (by simpa [dotProduct] using unitSquareBasicEllitope.bound.dotProduct_le_supportFun
            (EllitopeBoundingSet.mem_unitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩) 1)
  exact csInf_le ⟨0, fun _ ⟨μ, _, _, h⟩ ↦ h ▸ unitSquareBasicEllitope.bound.supportFun_nonneg μ⟩
    ⟨1, fun _ ↦ zero_le_one, by
      rw [show (∑ k : Fin 2, (1 : Fin 2 → ℝ) k • unitSquareBasicEllitope.toEllitope.base.quad k -
          unitSquareBasicEllitope.toEllitope.projᵀ * 1 *
            unitSquareBasicEllitope.toEllitope.proj) = 0 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_two]]
      exact PosSemidef.zero, hsup1.symm⟩
end Optimization
