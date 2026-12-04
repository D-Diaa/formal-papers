module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Periodic-Point Cardinalities and Topological Entropy of Arnold's Hyperbolic Cat Map

Exact periodic-point counting and Bowen–Dinaburg topological entropy of Arnold's hyperbolic cat
automorphism $F_P : \mathbb{T}^2 \simeq_t \mathbb{T}^2$ on the two-dimensional Euclidean torus
$\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ induced by $P = \bigl(\begin{smallmatrix} 2 & 1 \\
1 & 1 \end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{Z})$: exact fixed-point cardinality
$\# \mathrm{Fix}(F_P^n) = |\det(I_2 - P^n)| = \lambda_+^n + \lambda_-^n - 2$ for every $n \ge 1$,
exact topological entropy $h_{\mathrm{top}}(F_P, \mathbb{T}^2) =
h_{\mathrm{top}}(F_P^{-1}, \mathbb{T}^2) = \log \lambda_+ = 2 \log \varphi > 0$, and coincidence
with the upper and lower exponential growth rates of $\# \mathrm{Fix}(F_P^n)$.

## Main declarations
- `Dynamics.catEigenvaluePos`, `Dynamics.catEigenvalueNeg`, `Dynamics.one_lt_catEigenvaluePos`,
  `Dynamics.catEigenvalueNeg_mem_Ioo`, `Dynamics.catEigenvalueNeg_eq_inv`.
- `Dynamics.finite_fixedPoints_catMap`, `Dynamics.ncard_fixedPoints_catMap`,
  `Dynamics.ncard_fixedPoints_catMap_real`.
- `Dynamics.coverEntropy_catMap`, `Dynamics.coverEntropy_catMap_symm`,
  `Dynamics.coverEntropy_catMap_eq_two_mul_log_goldenRatio`, `Dynamics.coverEntropy_catMap_pos`,
  `Dynamics.expGrowthSup_fixedPoints_catMap`, `Dynamics.expGrowthInf_fixedPoints_catMap`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Matrix Metric Set UniformSpace
open scoped Finset SetRel Topology Uniformity

namespace Dynamics

/-- Expanding eigenvalue $\lambda_+ = \frac{3 + \sqrt{5}}{2}$ of Arnold's cat matrix `catMap`. -/
noncomputable def catEigenvaluePos : ℝ := (3 + Real.sqrt 5) / 2

/-- Definitional unfolding of `catEigenvaluePos`. -/
theorem catEigenvaluePos_def : catEigenvaluePos = (3 + Real.sqrt 5) / 2 := rfl

/-- Contracting eigenvalue $\lambda_- = \frac{3 - \sqrt{5}}{2}$ of Arnold's cat matrix `catMap`. -/
noncomputable def catEigenvalueNeg : ℝ := (3 - Real.sqrt 5) / 2

/-- Definitional unfolding of `catEigenvalueNeg`. -/
theorem catEigenvalueNeg_def : catEigenvalueNeg = (3 - Real.sqrt 5) / 2 := rfl

private lemma cat_eigenvalue_props :
    2 < catEigenvaluePos ∧ catEigenvaluePos < 3 ∧
      0 < catEigenvalueNeg ∧ catEigenvalueNeg < 1 ∧
      catEigenvaluePos * catEigenvalueNeg = 1 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by dsimp [catEigenvaluePos]; linarith, by dsimp [catEigenvaluePos]; linarith,
    by dsimp [catEigenvalueNeg]; linarith, by dsimp [catEigenvalueNeg]; linarith, ?_⟩
  dsimp [catEigenvaluePos, catEigenvalueNeg]; nlinarith [hsq]

/-- Strict expansion bound $1 < \lambda_+$ for `catEigenvaluePos`. -/
theorem one_lt_catEigenvaluePos : 1 < catEigenvaluePos := by
  linarith [cat_eigenvalue_props.1]

/-- Strict contraction bounds $\lambda_- \in (0, 1)$ for `catEigenvalueNeg`. -/
theorem catEigenvalueNeg_mem_Ioo : catEigenvalueNeg ∈ Set.Ioo 0 1 :=
  ⟨cat_eigenvalue_props.2.2.1, cat_eigenvalue_props.2.2.2.1⟩

/-- Unimodular reciprocal relation $\lambda_- = \lambda_+^{-1}$. -/
theorem catEigenvalueNeg_eq_inv : catEigenvalueNeg = catEigenvaluePos⁻¹ := by
  obtain ⟨_, _, _, _, hprod⟩ := cat_eigenvalue_props
  exact eq_inv_of_mul_eq_one_right hprod

/-- For every $n \ge 1$, the fixed-point set $\mathrm{Fix}(F_P^n)$ of Arnold's cat map is finite. -/
theorem finite_fixedPoints_catMap {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).Finite :=
  isTwoSidedExpansive_toralAuto_catMap.finite_isPeriodicPt hn

/-- For every $n \ge 1$, $\# \mathrm{Fix}(F_P^n) = |\det(I_2 - P^n)|$. -/
theorem ncard_fixedPoints_catMap {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard =
      (1 - TauCeti.catMap ^ n).det.natAbs := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := TauCeti.catMap ^ n - 1
  have hdet_eq : B.det = (1 - TauCeti.catMap ^ n).det := by
    rw [show B = -(1 - TauCeti.catMap ^ n) by simp [B], det_neg, Fintype.card_fin,
      even_two.neg_one_pow, one_mul]
  have hdet_ne : B.det ≠ 0 := by
    linarith [TauCeti.det_one_sub_catMap_pow_neg (Nat.one_le_iff_ne_zero.mp hn)]
  let f := Matrix.mulVecLin B
  have hinj : Function.Injective f := fun u v huv ↦ by
    have h0 : B *ᵥ (u - v) = 0 := (map_sub f u v).trans (sub_eq_zero.mpr huv)
    have hadj : B.adjugate *ᵥ (B *ᵥ (u - v)) = 0 := by rw [h0, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at hadj
    ext i; simpa [hdet_ne, sub_eq_zero] using congrFun hadj i
  let N := LinearMap.range f; let b := Pi.basisFun ℤ (Fin 2)
  have hquot : Nat.card ((Fin 2 → ℤ) ⧸ N) = (1 - TauCeti.catMap ^ n).det.natAbs := by
    rw [← Submodule.natAbs_det_basis_change b N (b.map (LinearEquiv.ofInjective f hinj)),
      ← hdet_eq, Module.Basis.det_apply]; congr 2; ext i j
    simp [Module.Basis.toMatrix_apply, b, show ((LinearEquiv.ofInjective f hinj) (Pi.single j 1) :
      Fin 2 → ℤ) = B *ᵥ Pi.single j 1 from rfl, mulVec_single]
  let BR : Matrix (Fin 2) (Fin 2) ℝ := B.map Int.cast
  have hBR : BR.det ≠ 0 := (by simpa using (RingHom.map_det (Int.castRingHom ℝ) B).symm :
    BR.det = (B.det : ℝ)) ▸ Int.cast_ne_zero.mpr hdet_ne
  let L := euclideanMatrixCLM B
  let cle := LinearEquiv.ofBijective L.toLinearMap <| Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ WithLp.toLp 2 (((BR.det)⁻¹ • BR.adjugate) *ᵥ x.ofLp),
      fun x ↦ by ext i; change (((BR.det)⁻¹ • BR.adjugate) *ᵥ (BR *ᵥ x.ofLp)) i = x.ofLp i
                 rw [mulVec_mulVec, smul_mul_assoc, adjugate_mul, smul_smul,
                   inv_mul_cancel₀ hBR, one_smul, one_mulVec],
      fun x ↦ by ext i; change (BR *ᵥ (((BR.det)⁻¹ • BR.adjugate) *ᵥ x.ofLp)) i = x.ofLp i
                 rw [mulVec_mulVec, mul_smul_comm, mul_adjugate, smul_smul,
                   inv_mul_cancel₀ hBR, one_smul, one_mulVec]⟩
  have hfix : ∀ x : EuclideanSpace ℝ (Fin 2),
      euclideanTorusMk 2 x ∈ Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n]) ↔
        L x ∈ euclideanIntLattice 2 := fun x ↦ by
    change (⇑(toralEndo TauCeti.catMap))^[n] (euclideanTorusMk 2 x) = euclideanTorusMk 2 x ↔ _
    rw [← toralEndo_pow, toralEndo_mk, euclideanTorusMk_eq_iff, ← show L x =
      euclideanMatrixCLM (TauCeti.catMap ^ n) x - x from by
        ext i; change ((B.map Int.cast) *ᵥ x.ofLp) i =
          (((TauCeti.catMap ^ n).map Int.cast) *ᵥ x.ofLp) i - x.ofLp i
        rw [show B.map (Int.cast : ℤ → ℝ) = (TauCeti.catMap ^ n).map Int.cast - 1 by
          ext r s; by_cases hrs : r = s <;> simp [B, hrs], sub_mulVec, one_mulVec, Pi.sub_apply]]
  let fwd : (Fin 2 → ℤ) → Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n]) :=
    fun k ↦ ⟨euclideanTorusMk 2 (cle.symm (euclideanIntCastHom 2 k)),
      (hfix _).mpr (by change cle (cle.symm _) ∈ _; rw [cle.apply_symm_apply]; exact ⟨k, rfl⟩)⟩
  have hker : ∀ k₁ k₂ : Fin 2 → ℤ,
      fwd k₁ = fwd k₂ ↔ Submodule.Quotient.mk (p := N) k₁ = Submodule.Quotient.mk k₂ := fun k₁ k₂ ↦
    by
      rw [Subtype.ext_iff, Submodule.Quotient.eq]; dsimp [fwd]
      rw [euclideanTorusMk_eq_iff, ← map_sub, ← map_sub]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, injective_euclideanIntCastHom 2 ?_⟩,
        fun ⟨m, hm⟩ ↦ ⟨m, cle.injective ?_⟩⟩
      · have h1 := congrArg cle hm
        rwa [cle.apply_symm_apply, show cle (euclideanIntCastHom 2 m) = L _ from rfl,
          euclideanMatrixCLM_euclideanIntCastHom] at h1
      · rw [cle.apply_symm_apply, show cle (euclideanIntCastHom 2 m) = L _ from rfl,
          euclideanMatrixCLM_euclideanIntCastHom]; exact congrArg _ hm
  have hsurj : Function.Surjective fwd := fun ⟨q, hq⟩ ↦ by
    obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 q; obtain ⟨k, hk⟩ := (hfix x).mp hq
    exact ⟨k, Subtype.ext (by dsimp [fwd]; rw [show cle.symm (euclideanIntCastHom 2 k) = x from
      cle.injective (by rw [cle.apply_symm_apply]; exact hk)])⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective
    (Quotient.lift fwd fun k₁ k₂ h ↦ (hker k₁ k₂).mpr (Quotient.sound h))
    ⟨Quotient.ind₂ fun k₁ k₂ h ↦ (hker k₁ k₂).mp h,
     fun y ↦ ⟨Submodule.Quotient.mk (hsurj y).choose, (hsurj y).choose_spec⟩⟩ :
    ((Fin 2 → ℤ) ⧸ N) ≃ _), hquot]

/-- Real eigenvalue formula $(\# \mathrm{Fix}(F_P^n) : \mathbb{R}) = \lambda_+^n + \lambda_-^n - 2$
for every $n \ge 1$. -/
theorem ncard_fixedPoints_catMap_real {n : ℕ} (hn : 1 ≤ n) :
    (((Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard : ℕ) : ℝ) =
      catEigenvaluePos ^ n + catEigenvalueNeg ^ n - 2 := by
  have htr : ∀ r : ℕ, (((TauCeti.catMap ^ r) 0 0 + (TauCeti.catMap ^ r) 1 1 : ℤ) : ℝ) =
      catEigenvaluePos ^ r + catEigenvalueNeg ^ r := fun r ↦ by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hcat_sq : TauCeti.catMap ^ 2 = 3 • TauCeti.catMap - 1 := by
      ext i j; rw [sq]
      change ∑ k : Fin 2, TauCeti.catMap i k * TauCeti.catMap k j =
        3 * TauCeti.catMap i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
      rw [Fin.sum_univ_two, TauCeti.catMap_def]; fin_cases i <;> fin_cases j <;> rfl
    have hp_rec : catEigenvaluePos ^ 2 = 3 * catEigenvaluePos - 1 := by
      dsimp [catEigenvaluePos]; nlinarith [hsq5]
    have hn_rec : catEigenvalueNeg ^ 2 = 3 * catEigenvalueNeg - 1 := by
      dsimp [catEigenvalueNeg]; nlinarith [hsq5]
    induction r using Nat.strongRecOn with
    | ind r ih =>
      match r with
      | 0 => simp [catEigenvaluePos, catEigenvalueNeg]; norm_num
      | 1 => rw [pow_one, TauCeti.catMap_def]; simp [catEigenvaluePos, catEigenvalueNeg]; ring
      | m + 2 =>
        have hpow : TauCeti.catMap ^ (m + 2) =
            3 • TauCeti.catMap ^ (m + 1) - TauCeti.catMap ^ m := by
          rw [pow_add, hcat_sq, mul_sub, mul_smul_comm, mul_one, ← pow_succ]
        have e00 : (TauCeti.catMap ^ (m + 2)) 0 0 =
            3 * (TauCeti.catMap ^ (m + 1)) 0 0 - (TauCeti.catMap ^ m) 0 0 := by rw [hpow]; rfl
        have e11 : (TauCeti.catMap ^ (m + 2)) 1 1 =
            3 * (TauCeti.catMap ^ (m + 1)) 1 1 - (TauCeti.catMap ^ m) 1 1 := by rw [hpow]; rfl
        rw [show (TauCeti.catMap ^ (m + 2)) 0 0 + (TauCeti.catMap ^ (m + 2)) 1 1 =
            3 * ((TauCeti.catMap ^ (m + 1)) 0 0 + (TauCeti.catMap ^ (m + 1)) 1 1) -
              ((TauCeti.catMap ^ m) 0 0 + (TauCeti.catMap ^ m) 1 1) by linarith,
          Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ih (m + 1) (by omega), ih m (by omega)]
        have hp : catEigenvaluePos ^ (m + 2) =
            3 * catEigenvaluePos ^ (m + 1) - catEigenvaluePos ^ m := by
          linear_combination catEigenvaluePos ^ m * hp_rec
        have hn : catEigenvalueNeg ^ (m + 2) =
            3 * catEigenvalueNeg ^ (m + 1) - catEigenvalueNeg ^ m := by
          linear_combination catEigenvalueNeg ^ m * hn_rec
        linarith
  rw [ncard_fixedPoints_catMap hn]
  let P_n : Matrix (Fin 2) (Fin 2) ℤ := TauCeti.catMap ^ n
  have hnatAbs := Int.ofNat_natAbs_of_nonpos
    (TauCeti.det_one_sub_catMap_pow_neg (Nat.one_le_iff_ne_zero.mp hn)).le
  have hdet_Pn : P_n.det = 1 := by dsimp [P_n]; rw [det_pow, TauCeti.det_catMap, one_pow]
  have h1 := det_fin_two (1 - P_n); have h2 := det_fin_two P_n
  rw [show (1 - P_n) 0 0 = 1 - P_n 0 0 from rfl, show (1 - P_n) 0 1 = -P_n 0 1 from zero_sub _,
    show (1 - P_n) 1 0 = -P_n 1 0 from zero_sub _, show (1 - P_n) 1 1 = 1 - P_n 1 1 from rfl] at h1
  have hz : (((1 - P_n).det.natAbs : ℕ) : ℤ) = P_n 0 0 + P_n 1 1 - 2 := by linarith
  exact_mod_cast (by rw [← Int.cast_natCast, hz, Int.cast_sub, Int.cast_ofNat, htr n])

private lemma cat_eig_pow (k : ℕ) :
    euclideanMatrixCLM (TauCeti.catMap ^ k) catUnstableVec = catEigenvaluePos ^ k • catUnstableVec ∧
    euclideanMatrixCLM (TauCeti.catMap ^ k) catStableVec = catEigenvalueNeg ^ k • catStableVec ∧
    ‖catUnstableVec‖ ≤ 2 ∧ ‖catStableVec‖ ≤ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu1 : euclideanMatrixCLM TauCeti.catMap catUnstableVec =
      catEigenvaluePos • catUnstableVec := by
    rw [TauCeti.catMap_def]; ext i; fin_cases i <;>
      simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, catEigenvaluePos]
    · nlinarith
    · ring
  have hs1 : euclideanMatrixCLM TauCeti.catMap catStableVec =
      catEigenvalueNeg • catStableVec := by
    rw [TauCeti.catMap_def]; ext i; fin_cases i <;>
      simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, catEigenvalueNeg]
    · ring
    · nlinarith
  have hpow : ∀ {w : EuclideanSpace ℝ (Fin 2)} {c : ℝ},
      euclideanMatrixCLM TauCeti.catMap w = c • w →
      euclideanMatrixCLM (TauCeti.catMap ^ k) w = c ^ k • w := fun hw ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, ih,
        map_smul, hw, smul_smul, pow_succ]
  have hnu : ‖catUnstableVec‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, catUnstableVec_zero, norm_div, Real.norm_eq_abs,
      catUnstableVec_one, norm_one, one_pow]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 5)]; nlinarith
  have hns : ‖catStableVec‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, catStableVec_zero, norm_one, one_pow, catStableVec_one, norm_neg,
      norm_div, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 5)]; nlinarith
  exact ⟨hpow hu1, hpow hs1, by nlinarith [norm_nonneg catUnstableVec],
    by nlinarith [norm_nonneg catStableVec]⟩

private lemma cat_cover_upper {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    coverMincard (toralAuto abs_det_catMap) Set.univ
        {p : EuclideanTorus 2 × EuclideanTorus 2 | dist p.1 p.2 < ε} n ≤
      ((⌈16 * catEigenvaluePos ^ (n - 1) / ε⌉₊ * ⌈16 / ε⌉₊ : ℕ) : ℕ∞) := by
  classical
  obtain ⟨hpos_gt2, _, hneg0, hneg1, _⟩ := cat_eigenvalue_props
  obtain ⟨_, _, hnu, hns⟩ := cat_eig_pow 0
  have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos1 : 1 < catEigenvaluePos := by linarith
  let Mu : ℕ := ⌈16 * catEigenvaluePos ^ (n - 1) / ε⌉₊; let Ms : ℕ := ⌈16 / ε⌉₊
  have hMu : (0 : ℝ) < Mu := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hMs : (0 : ℝ) < Ms := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  let grid : Fin Mu × Fin Ms → EuclideanTorus 2 := fun p ↦
    euclideanTorusMk 2 (((-1 : ℝ) + 2 * p.1.1 / Mu) • catUnstableVec +
      ((-1 : ℝ) + 2 * p.2.1 / Ms) • catStableVec)
  have h1d : ∀ {M : ℕ} (hM : (0 : ℝ) < M) {t : ℝ}, -1 ≤ t → t < 1 →
      ∃ j : Fin M, _root_.abs (t - ((-1 : ℝ) + 2 * j.1 / M)) ≤ 2 / M := fun {M} hM {t} ht0 ht1 ↦ by
    let x : ℝ := (t + 1) * M / 2
    have hx0 : 0 ≤ x := _root_.div_nonneg (mul_nonneg (by linarith) hM.le) (by norm_num)
    refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx0).mpr ((_root_.div_lt_iff₀ (by norm_num)).mpr (by nlinarith))⟩,
      ?_⟩
    rw [show t - (-1 + 2 * ((⌊x⌋₊ : ℕ) : ℝ) / M) = 2 * (x - ⌊x⌋₊) / M by
      dsimp [x]; field_simp [hM.ne']; ring, abs_div, abs_of_pos hM]
    exact _root_.div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [Nat.floor_le hx0],
      by linarith [Nat.lt_floor_add_one x]⟩) hM.le
  have hs_cov : IsDynCoverOf (toralAuto abs_det_catMap) Set.univ
      {p : EuclideanTorus 2 × EuclideanTorus 2 | dist p.1 p.2 < ε} n
      (Finset.univ.image grid) := fun q _ ↦ by
    obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk 2 q
    let m : Fin 2 → ℤ := fun i ↦ ⌊v.ofLp i⌋
    let u : EuclideanSpace ℝ (Fin 2) := v - euclideanIntCastHom 2 m
    have hu_q : euclideanTorusMk 2 u = euclideanTorusMk 2 v :=
      euclideanTorusMk_eq_iff.mpr ⟨-m, by rw [map_neg, sub_sub_cancel_left]⟩
    have hc : ∀ i : Fin 2, 0 ≤ u.ofLp i ∧ u.ofLp i < 1 := fun i ↦
      ⟨sub_nonneg.mpr (Int.floor_le (v.ofLp i)),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (v.ofLp i))⟩
    let g : ℝ := (1 + Real.sqrt 5) / 2; let D : ℝ := g ^ 2 + 1; have hD : 0 < D := by positivity
    let a : ℝ := (g * u.ofLp 0 + u.ofLp 1) / D; let b : ℝ := (u.ofLp 0 - g * u.ofLp 1) / D
    have hu_ab : u = a • catUnstableVec + b • catStableVec := by
      ext i; fin_cases i
      · change u.ofLp 0 = a * catUnstableVec.ofLp 0 + b * catStableVec.ofLp 0
        rw [catUnstableVec_zero, catStableVec_zero]; dsimp [a, b, D, g]; field_simp [hD.ne']; ring
      · change u.ofLp 1 = a * catUnstableVec.ofLp 1 + b * catStableVec.ofLp 1
        rw [catUnstableVec_one, catStableVec_one]; dsimp [a, b, D, g]; field_simp [hD.ne']; ring
    have hg_ge1 : 1 < g := by dsimp [g]; linarith
    have hg_sq : g ^ 2 = g + 1 := by dsimp [g]; nlinarith
    have ⟨h00', h01'⟩ := hc 0; have ⟨h10', h11'⟩ := hc 1
    obtain ⟨ju, hju⟩ := h1d hMu (t := a) ((_root_.le_div_iff₀ hD).mpr (by dsimp [D]; nlinarith))
      ((_root_.div_lt_iff₀ hD).mpr (by dsimp [D]; nlinarith))
    obtain ⟨js, hjs⟩ := h1d hMs (t := b) ((_root_.le_div_iff₀ hD).mpr (by dsimp [D]; nlinarith))
      ((_root_.div_lt_iff₀ hD).mpr (by dsimp [D]; nlinarith))
    refine ⟨grid (ju, js), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    rw [← hu_q, mem_dynEntourage]; intro k hk
    change dist ((⇑(toralEndo TauCeti.catMap))^[k] (euclideanTorusMk 2 u))
      ((⇑(toralEndo TauCeti.catMap))^[k] (grid (ju, js))) < ε
    rw [← toralEndo_pow, ← toralEndo_pow, dist_eq_norm, ← map_sub]
    dsimp [grid]; rw [← map_sub, toralEndo_mk]
    let da := a - ((-1 : ℝ) + 2 * ju.1 / Mu); let db := b - ((-1 : ℝ) + 2 * js.1 / Ms)
    obtain ⟨hu_pow, hs_pow, -, -⟩ := cat_eig_pow k
    rw [show u - (((-1 : ℝ) + 2 * ju.1 / Mu) • catUnstableVec +
        ((-1 : ℝ) + 2 * js.1 / Ms) • catStableVec) = da • catUnstableVec + db • catStableVec by
          rw [hu_ab]; dsimp [da, db]; module,
      map_add, map_smul, map_smul, hu_pow, hs_pow, smul_smul, smul_smul]
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ((norm_add_le _ _).trans_lt ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, _root_.abs_mul, _root_.abs_mul,
      abs_of_pos (pow_pos (by linarith : 0 < catEigenvaluePos) k), abs_of_pos (pow_pos hneg0 k)]
    have h1 : _root_.abs da * catEigenvaluePos ^ k * ‖catUnstableVec‖ ≤ ε / 4 :=
      calc _root_.abs da * catEigenvaluePos ^ k * ‖catUnstableVec‖
          ≤ (2 / Mu) * catEigenvaluePos ^ (n - 1) * 2 := mul_le_mul
            (mul_le_mul hju (pow_le_pow_right₀ hpos1.le (by omega)) (by positivity) (by positivity))
            hnu (norm_nonneg _) (by positivity)
        _ ≤ (2 / (16 * catEigenvaluePos ^ (n - 1) / ε)) * catEigenvaluePos ^ (n - 1) * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.le_ceil _))
              (by positivity)) (by norm_num)
        _ = ε / 4 := by
            field_simp [(pow_pos (by linarith : 0 < catEigenvaluePos) (n - 1)).ne', hε.ne']; ring
    have h2 : _root_.abs db * catEigenvalueNeg ^ k * ‖catStableVec‖ ≤ ε / 4 :=
      calc _root_.abs db * catEigenvalueNeg ^ k * ‖catStableVec‖
          ≤ (2 / Ms) * 1 * 2 := mul_le_mul
            (mul_le_mul hjs (pow_le_one₀ hneg0.le hneg1.le) (by positivity) (by positivity))
            hns (norm_nonneg _) (by positivity)
        _ ≤ (2 / (16 / ε)) * 1 * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.le_ceil _))
              zero_le_one) (by norm_num)
        _ = ε / 4 := by field_simp [hε.ne']; ring
    linarith
  refine hs_cov.coverMincard_le_card.trans ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq
    (WithTop.coe_inj.mpr ?_))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma fixedPoints_le_netMaxcard_of_twoSidedExpansive {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ((Function.fixedPoints ((⇑f)^[n])).ncard : ℕ∞) ≤
      netMaxcard (⇑f) Set.univ {p : X × X | dist p.1 p.2 < c / 2} n := by
  obtain ⟨c, hc, hexp⟩ := isTwoSidedExpansive_iff.mp hf; refine ⟨c, hc, fun n hn ↦ ?_⟩
  have hfin := hf.finite_isPeriodicPt hn
  have hp : ∀ (g : X ≃ₜ X) (k : ℕ) (w : X), (g ^ k) w = (⇑g)^[k] w := fun g k w ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']
  have hmod : ∀ (m : ℤ) (z : X), Function.IsPeriodicPt (⇑f) n z →
      (f ^ m) z = (⇑f)^[(m % (n : ℤ)).toNat] z := fun m z hz ↦ by
    have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
    have hgn : (f ^ n) z = z := (hp f n z).trans hz.eq
    have hfix_q : ∀ q : ℤ, ((f ^ n) ^ q) z = z := fun q ↦ by
      cases q with
      | ofNat k =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, hp]; exact Function.IsFixedPt.iterate hgn k
      | negSucc k =>
        rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, _root_.zpow_neg, ← _root_.inv_zpow,
          show (f ^ n)⁻¹ = (f ^ n).symm from rfl, zpow_natCast, hp]
        exact Function.IsFixedPt.iterate
          ((f ^ n).injective (by rw [(f ^ n).apply_symm_apply, hgn])) _
    conv_lhs => rw [show m = ((m % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (m / (n : ℤ)) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg m hn_pos.ne'), Int.emod_add_mul_ediv]]
    rw [_root_.zpow_add, Homeomorph.mul_apply, _root_.zpow_mul, zpow_natCast, zpow_natCast,
      hfix_q (m / (n : ℤ)), hp]
  have hs : IsDynNetIn (⇑f) Set.univ {p : X × X | dist p.1 p.2 < c / 2} n hfin.toFinset :=
    ⟨subset_univ _, fun x hx y hy hxy ↦ by
      obtain ⟨m, hm⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp ⟨hc, hexp⟩).2 hxy
      rw [hmod m x (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)),
        hmod m y (hfin.mem_toFinset.mp (Finset.mem_coe.mp hy))] at hm
      have hr : (m % (n : ℤ)).toNat < n := by
        have hnp : (0 : ℤ) < n := Nat.cast_pos.mpr hn
        have := Int.emod_nonneg m hnp.ne'; have := Int.emod_lt_of_pos m hnp; omega
      refine Set.disjoint_left.mpr fun w hwx hwy ↦ ?_
      simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] at hwx hwy
      linarith [dist_triangle_right ((⇑f)^[(m % (n : ℤ)).toNat] x)
        ((⇑f)^[(m % (n : ℤ)).toNat] y) ((⇑f)^[(m % (n : ℤ)).toNat] w), hwx _ hr, hwy _ hr]⟩
  exact (WithTop.coe_inj.mpr (Set.ncard_eq_toFinset_card _ hfin)).trans_le hs.card_le_netMaxcard

private lemma cat_fixedPoints_eventually_ge :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal catEigenvaluePos) ^ n ≤
        ((Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard : ℝ≥0∞) := by
  obtain ⟨hpos_gt2, _, hneg_gt0, _, _⟩ := cat_eigenvalue_props
  have hlam : 1 < catEigenvaluePos := by linarith
  have hpos : 0 < catEigenvaluePos := by linarith
  refine ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hlam) 4).and
    (eventually_ge_atTop 1)).mono fun n ⟨hge4, hn⟩ ↦ ?_
  rw [← ENNReal.ofReal_pow hpos.le, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_natCast, ncard_fixedPoints_catMap_real hn]
  exact ENNReal.ofReal_le_ofReal (by linarith [pow_pos hneg_gt0 n])

/-- Exact topological entropy $h_{\mathrm{top}}(F_P, \mathbb{T}^2) =
\log\bigl(\frac{3 + \sqrt{5}}{2}\bigr)$ of Arnold's hyperbolic cat map on $\mathbb{T}^2$. -/
theorem coverEntropy_catMap :
    coverEntropy ⇑(toralAuto abs_det_catMap) Set.univ =
      ENNReal.log (ENNReal.ofReal catEigenvaluePos) := by
  obtain ⟨hpos_gt2, _, _, _, _⟩ := cat_eigenvalue_props
  have hlam : 1 < catEigenvaluePos := by linarith
  have hpos : 0 < catEigenvaluePos := by linarith
  apply le_antisymm
  · rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
    refine iSup₂_le fun ε hε ↦ ?_
    let C : ℝ := ((16 / ε) + 1) * ((⌈16 / ε⌉₊ : ℝ) + 1)
    have hC_pos : 0 < C := by positivity
    have hev : ∀ᶠ n : ℕ in atTop,
        (coverMincard ⇑(toralAuto abs_det_catMap) Set.univ
          {p : EuclideanTorus 2 × EuclideanTorus 2 | dist p.1 p.2 < ε} n).toENNReal ≤
          ENNReal.ofReal C * (ENNReal.ofReal catEigenvaluePos) ^ n := by
      refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
      have hcov := ENat.toENNReal_mono (cat_cover_upper hε n hn1)
      rw [ENat.toENNReal_coe] at hcov; refine hcov.trans ?_
      have hpow_le : catEigenvaluePos ^ (n - 1) ≤ catEigenvaluePos ^ n :=
        pow_le_pow_right₀ hlam.le (by omega)
      have hpow_ge1 : 1 ≤ catEigenvaluePos ^ n := one_le_pow₀ hlam.le
      have hc1 : (⌈16 * catEigenvaluePos ^ (n - 1) / ε⌉₊ : ℝ) ≤
          (16 / ε + 1) * catEigenvaluePos ^ n := by
        have hlt := (Nat.ceil_lt_add_one
          (by positivity : 0 ≤ 16 * catEigenvaluePos ^ (n - 1) / ε)).le
        have hle2 : 16 * catEigenvaluePos ^ (n - 1) / ε ≤ (16 / ε) * catEigenvaluePos ^ n := by
          rw [mul_comm (16 : ℝ), div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.mpr hε]
        nlinarith
      have hprod : ((⌈16 * catEigenvaluePos ^ (n - 1) / ε⌉₊ * ⌈16 / ε⌉₊ : ℕ) : ℝ) ≤
          C * catEigenvaluePos ^ n := by
        rw [Nat.cast_mul]
        calc (⌈16 * catEigenvaluePos ^ (n - 1) / ε⌉₊ : ℝ) * (⌈16 / ε⌉₊ : ℝ)
            ≤ ((16 / ε + 1) * catEigenvaluePos ^ n) * ((⌈16 / ε⌉₊ : ℝ) + 1) :=
              mul_le_mul hc1 (by linarith) (Nat.cast_nonneg _) (by positivity)
          _ = C * catEigenvaluePos ^ n := by dsimp [C]; ring
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hpos.le, ← ENNReal.ofReal_mul hC_pos.le]
      exact ENNReal.ofReal_le_ofReal hprod
    exact (expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev).trans_eq expGrowthSup_pow
  · obtain ⟨c, hc_pos, hfix_le_net⟩ :=
      fixedPoints_le_netMaxcard_of_twoSidedExpansive isTwoSidedExpansive_toralAuto_catMap
    rw [coverEntropy_eq_iSup_netEntropyEntourage]
    refine le_trans ?_ (le_iSup₂ (f := fun U (_ : U ∈ 𝓤 (EuclideanTorus 2)) ↦
      netEntropyEntourage ⇑(toralAuto abs_det_catMap) Set.univ U) _
      (Metric.uniformity_basis_dist.mem_of_mem (half_pos hc_pos)))
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal catEigenvaluePos) ^ n ≤
          (netMaxcard ⇑(toralAuto abs_det_catMap) Set.univ
            {p : EuclideanTorus 2 × EuclideanTorus 2 | dist p.1 p.2 < c / 2} n).toENNReal :=
      (cat_fixedPoints_eventually_ge.and (eventually_ge_atTop 1)).mono fun n ⟨hge, hn1⟩ ↦
        hge.trans (by simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono (hfix_le_net n hn1))
    exact expGrowthSup_pow.symm.trans_le
      (expGrowthSup_of_eventually_ge (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hev)

/-- Exact topological entropy $h_{\mathrm{top}}(F_P^{-1}, \mathbb{T}^2) = \log \lambda_+$ of the
inverse cat map on $\mathbb{T}^2$. -/
theorem coverEntropy_catMap_symm :
    coverEntropy ⇑(toralAuto abs_det_catMap).symm Set.univ =
      ENNReal.log (ENNReal.ofReal catEigenvaluePos) := by
  let J : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  have hJ_det : _root_.abs J.det = 1 := by rw [det_fin_two]; decide
  have hJP : J * TauCeti.catMap = unimodularInvMatrix TauCeti.catMap * J := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      unimodularInvMatrix_def, TauCeti.det_catMap, one_smul, adjugate_fin_two, TauCeti.catMap_def]
    fin_cases i <;> fin_cases j <;> simp [J]
  let φ := toralAuto hJ_det
  have hconj : Semiconj φ ⇑(toralAuto abs_det_catMap) ⇑(toralAuto abs_det_catMap).symm := fun q ↦ by
    rw [toralAuto_symm]
    change toralEndo J (toralEndo TauCeti.catMap q) =
      toralEndo (unimodularInvMatrix TauCeti.catMap) (toralEndo J q)
    rw [← AddMonoidHom.comp_apply, ← toralEndo_mul, hJP, toralEndo_mul, AddMonoidHom.comp_apply]
  have hconj_symm : Semiconj φ.symm ⇑(toralAuto abs_det_catMap).symm ⇑(toralAuto abs_det_catMap) :=
    fun q ↦ φ.injective (by rw [φ.apply_symm_apply, hconj.eq (φ.symm q), φ.apply_symm_apply])
  have hle1 := coverEntropy_image_le_of_uniformContinuous hconj
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) Set.univ
  have hle2 := coverEntropy_image_le_of_uniformContinuous hconj_symm
    (CompactSpace.uniformContinuous_of_continuous φ.symm.continuous) Set.univ
  rw [Set.image_univ, φ.surjective.range_eq] at hle1
  rw [Set.image_univ, φ.symm.surjective.range_eq] at hle2
  exact (le_antisymm hle1 hle2).trans coverEntropy_catMap

/-- Golden-ratio doubling relation
$\log\bigl(\frac{3 + \sqrt{5}}{2}\bigr) = 2 \log\bigl(\frac{1 + \sqrt{5}}{2}\bigr)$. -/
theorem coverEntropy_catMap_eq_two_mul_log_goldenRatio :
    ENNReal.log (ENNReal.ofReal catEigenvaluePos) =
      (2 : EReal) * ENNReal.log (ENNReal.ofReal ((1 + Real.sqrt 5) / 2)) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show catEigenvaluePos = ((1 + Real.sqrt 5) / 2) ^ 2 by dsimp [catEigenvaluePos]; nlinarith,
    ENNReal.ofReal_pow (by positivity), ENNReal.log_pow, Nat.cast_ofNat]

/-- Strict positivity $0 < h_{\mathrm{top}}(F_P, \mathbb{T}^2)$ of the topological entropy of
Arnold's cat map. -/
theorem coverEntropy_catMap_pos :
    0 < coverEntropy ⇑(toralAuto abs_det_catMap) Set.univ := by
  obtain ⟨hpos_gt2, _, _, _, _⟩ := cat_eigenvalue_props
  rw [coverEntropy_catMap, ENNReal.zero_lt_log_iff, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- Upper exponential growth rate of $\# \mathrm{Fix}(F_P^n)$ equals
$h_{\mathrm{top}}(F_P, \mathbb{T}^2)$. -/
theorem expGrowthSup_fixedPoints_catMap :
    expGrowthSup (fun n ↦
      ((Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard : ℝ≥0∞)) =
      coverEntropy ⇑(toralAuto abs_det_catMap) Set.univ := by
  obtain ⟨hpos_gt2, _, hneg_gt0, hneg_lt1, _⟩ := cat_eigenvalue_props
  have hpos : 0 < catEigenvaluePos := by linarith
  rw [coverEntropy_catMap]; apply le_antisymm
  · have hev : ∀ᶠ n : ℕ in atTop,
        ((Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard : ℝ≥0∞) ≤
          (1 : ℝ≥0∞) * (ENNReal.ofReal catEigenvaluePos) ^ n :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        rw [one_mul, ← ENNReal.ofReal_natCast, ncard_fixedPoints_catMap_real hn,
          ← ENNReal.ofReal_pow hpos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [pow_le_one₀ hneg_gt0.le hneg_lt1.le (n := n)])
    simpa only [expGrowthSup_pow] using expGrowthSup_le_of_eventually_le one_ne_top hev
  · simpa only [expGrowthSup_pow] using expGrowthSup_of_eventually_ge
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' cat_fixedPoints_eventually_ge

/-- Lower exponential growth rate of $\# \mathrm{Fix}(F_P^n)$ also equals
$h_{\mathrm{top}}(F_P, \mathbb{T}^2)$. -/
theorem expGrowthInf_fixedPoints_catMap :
    expGrowthInf (fun n ↦
      ((Function.fixedPoints ((⇑(toralAuto abs_det_catMap))^[n])).ncard : ℝ≥0∞)) =
      coverEntropy ⇑(toralAuto abs_det_catMap) Set.univ := by
  refine le_antisymm (expGrowthInf_le_expGrowthSup.trans expGrowthSup_fixedPoints_catMap.le) ?_
  rw [coverEntropy_catMap]
  simpa only [expGrowthInf_pow] using expGrowthInf_of_eventually_ge
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' cat_fixedPoints_eventually_ge

end Dynamics
