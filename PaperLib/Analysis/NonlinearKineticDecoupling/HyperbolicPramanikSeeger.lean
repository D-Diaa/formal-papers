module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceSignature
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.PerturbedDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.SpectralReduction

import PaperLib.Analysis.NonlinearKineticDecoupling.HyperbolicModelDecoupling
import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidRescaling

/-!
# Pramanik–Seeger Scale Induction and Spectral Reduction for Signature-$(m - k, k)$ Hypersurfaces

Under standard Lean axioms, proves the Pramanik–Seeger $C^3$ scale induction and coarse cover-cell
spectral reduction for Bourgain–Demeter $\ell^2(L^p(\mathbb{R}^{m + 1}))$ decoupling on
$C^3([-1, 1]^m)$ hypersurfaces of nondegenerate pinched Hessian signature $(m - k, k)$ ($1 \le k$,
$2 k \le m$) across $2 \le p \le \frac{2(m + 2 - k)}{m - k}$, following Section 7 of Bourgain and
Demeter (*Ann. of Math.* (2) **182** (2015), 351–389):

1. `symmetric_diagonalize_of_pinched`: quantitative spectral diagonalization of symmetric Hessians
   with pinched eigenvalues $c_1 \le \lvert \gamma_i \rvert \le c_2$, identifying either $H(x_0)$
   or $-H(x_0)$ with `modelQuadInvolution m (m - k)`.
2. `pramanikSeeger_signature_grid_l2`: Pramanik–Seeger $C^3$ scale induction in $\ell^2(L^p)$
   reducing normalized $C^3$ phases of signature $s = m - k$ on level-$M$ grids to
   `modelQuad_grid_l2_decoupling` with worst-case $k$-dimensional flat loss
   $M^{\varepsilon + k(1 / 2 - 1 / p)}$.
3. `signature_cover_bucket`: coarse cover-cell spectral diagonalization and vertical sign
   reflection `(ξ', τ) ↦ (ξ', -τ)` when $n_-(H(x_0)) = m - k$, reducing each active cover cell at
   scale $\delta$ to `pramanikSeeger_signature_grid_l2` at grid scale
   $M_{\mathrm{grid}} = \lfloor (A N_{\mathrm{cov}} \sqrt{\delta})^{-1} \rfloor$.

## Main declarations

* `MeasureTheory.symmetric_diagonalize_of_pinched`
* `MeasureTheory.pramanikSeeger_signature_grid_l2`
* `MeasureTheory.signature_cover_bucket`

## Source correspondence

Companion TeX file `HyperbolicPramanikSeeger.tex`:
* `\label{sec:nkd-hyperbolic-pramanik-seeger}`, `\label{prop:hypps-pinched-diagonalize}`:
  `MeasureTheory.symmetric_diagonalize_of_pinched`.
* `\label{thm:hypps-pramanik-seeger-l2}`:
  `MeasureTheory.pramanikSeeger_signature_grid_l2`.
* `\label{lem:hypps-signature-cover-bucket}`:
  `MeasureTheory.signature_cover_bucket`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform ContinuousLinearMap
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace ContDiff

/-! ### Section 1: Spectral Diagonalization of Pinched-Signature Symmetric Hessians -/

section PinchedSpectralDiagonalization

/-- Quantitative spectral diagonalization of a symmetric $m \times m$ matrix $H$ whose symmetrized
eigenvalues satisfy $c_1 \le \lvert \gamma_i \rvert \le c_2$ ($0 < c_1$, $0 \le c_2$): produces a
linear automorphism $T$ conjugating $H$ to `modelQuadInvolution m (hypersurfaceNumPosEigenvalues H)`
with $\lVert T u \rVert \le c_1^{-1 / 2} \lVert u \rVert$ and $\lVert T^{-1} v \rVert \le
c_2^{1 / 2} \lVert v \rVert$. -/
theorem symmetric_diagonalize_of_pinched {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hspec : ∀ k : Fin m,
      c₁ ≤ |hypersurfaceSymmEigenvalues H k| ∧ |hypersurfaceSymmEigenvalues H k| ≤ c₂) :
    ∃ T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ u v, ⟪T u, matMulLp H (T v)⟫ =
        ⟪modelQuadInvolution m (hypersurfaceNumPosEigenvalues H) u, v⟫) ∧
      (∀ u, ‖T u‖ ≤ (Real.sqrt c₁)⁻¹ * ‖u‖) ∧
      (∀ v, ‖T.symm v‖ ≤ Real.sqrt c₂ * ‖v‖) := by
  classical
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  let lam : Fin m → ℝ := hHerm.eigenvalues
  have hlam_eq : hypersurfaceSymmEigenvalues H = lam :=
    hypersurfaceSymmEigenvalues_eq_of_isSymm hH
  let w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := hHerm.eigenvectorBasis
  let P_pos : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 0 < lam k
  let s : ℕ := P_pos.card
  have hs_eq : hypersurfaceNumPosEigenvalues H = s := by
    rw [hypersurfaceNumPosEigenvalues_def, hlam_eq]
  have hs_le : s ≤ m :=
    (Finset.card_le_card (Finset.subset_univ P_pos)).trans_eq (Fintype.card_fin m)
  have hP_compl_card : (P_posᶜ : Finset (Fin m)).card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e_pos : Fin s ≃ {k : Fin m // k ∈ P_pos} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let e_neg : Fin (m - s) ≃ {k : Fin m // k ∉ P_pos} :=
    (Fintype.equivFinOfCardEq (by
      have hc : Fintype.card {k : Fin m // k ∉ P_pos} = (P_posᶜ : Finset (Fin m)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mpr hx⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mp hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hc, hP_compl_card])).symm
  let σ : Fin m ≃ Fin m :=
    (finCongr (by omega : m = s + (m - s))).trans (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr e_pos e_neg).trans (Equiv.sumCompl (· ∈ P_pos))))
  have hσ_pos_iff : ∀ i : Fin m, 0 < lam (σ i) ↔ i.1 < s := fun i ↦ by
    have hmem : σ i ∈ P_pos ↔ i.1 < s := by
      dsimp [σ]
      by_cases hlt : i.1 < s
      · have hsum : finSumFinEquiv.symm (finCongr (by omega : m = s + (m - s)) i) =
            Sum.inl ⟨i.1, hlt⟩ := by
          apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_left]
        rw [hsum]; simp [hlt, (e_pos ⟨i.1, hlt⟩).2]
      · have hsum : finSumFinEquiv.symm (finCongr (by omega : m = s + (m - s)) i) =
            Sum.inr ⟨i.1 - s, by omega⟩ := by
          apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_right]; omega
        rw [hsum]; simp [hlt, (e_neg ⟨i.1 - s, by omega⟩).2]
    simpa [P_pos] using hmem
  have hspec' : ∀ k : Fin m, c₁ ≤ |lam k| ∧ |lam k| ≤ c₂ := fun k ↦ by
    simpa only [hlam_eq] using hspec k
  have hlam_ne : ∀ k : Fin m, lam k ≠ 0 := fun k hk ↦ by
    have h1 := (hspec' k).1; rw [hk, abs_zero] at h1; linarith
  have hsqrt_pos : ∀ k : Fin m, 0 < Real.sqrt |lam k| :=
    fun k ↦ Real.sqrt_pos.mpr (abs_pos.mpr (hlam_ne k))
  have hw_mul : ∀ k : Fin m, matMulLp H (w k) = lam k • w k := fun k ↦ by
    ext j; simpa [matMulLp_apply, w, lam] using congrFun (hHerm.mulVec_eigenvectorBasis k) j
  let T_le : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun u ↦ ∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i)
      invFun := fun v ↦ WithLp.toLp 2 fun i : Fin m ↦ Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring
      left_inv := fun u ↦ by
        ext j
        simp only [inner_sum, inner_smul_right, w.inner_eq_ite]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one, ← mul_assoc,
            mul_inv_cancel₀ (hsqrt_pos (σ j)).ne', one_mul]
        · intro i _ hij
          have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      right_inv := fun v ↦ by
        have h1 : ∀ i : Fin m,
            ((Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫)) • w (σ i) =
              ⟪w (σ i), v⟫ • w (σ i) := fun i ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ (hsqrt_pos (σ i)).ne', one_mul]
        simp_rw [h1]
        rw [Equiv.sum_comp σ (fun k ↦ ⟪w k, v⟫ • w k)]
        simpa [OrthonormalBasis.repr_apply_apply] using w.sum_repr v }
  let T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := T_le.toContinuousLinearEquiv
  rw [hs_eq]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v
    have hHTv : matMulLp H (T v) =
        ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j) := by
      change matMulLp H (∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j) • w (σ j)) = _
      rw [matMulLp_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [matMulLp_smul, hw_mul, smul_smul]
    rw [hHTv]
    change ⟪∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
        ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j)⟫ = _
    rw [sum_inner]
    have hterm : ∀ i : Fin m,
        ⟪((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
            ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j)⟫ =
          (if i.1 < s then (1 : ℝ) else -1) * u i * v i := fun i ↦ by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, w.inner_eq_one, RCLike.conj_to_real, mul_one]
        have hsq : (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ = |lam (σ i)|⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
        have hsign : |lam (σ i)|⁻¹ * lam (σ i) = if i.1 < s then (1 : ℝ) else -1 := by
          by_cases hlt : i.1 < s
          · have hpos : 0 < lam (σ i) := (hσ_pos_iff i).mpr hlt
            rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']; simp [hlt]
          · have hle : lam (σ i) ≤ 0 := not_lt.mp fun hp ↦ hlt ((hσ_pos_iff i).mp hp)
            have hneg : lam (σ i) < 0 := lt_of_le_of_ne hle (hlam_ne (σ i))
            rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]; simp [hlt]
        calc (Real.sqrt |lam (σ i)|)⁻¹ * u i * ((Real.sqrt |lam (σ i)|)⁻¹ * v i * lam (σ i))
            = (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ * lam (σ i) * u i * v i := by
              ring
          _ = |lam (σ i)|⁻¹ * lam (σ i) * u i * v i := by rw [hsq]
          _ = (if i.1 < s then (1 : ℝ) else -1) * u i * v i := by rw [hsign]
      · intro j _ hji
        have hne : σ i ≠ σ j := fun h ↦ hji (σ.injective h).symm
        rw [inner_smul_left, inner_smul_right, w.inner_eq_zero hne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hterm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_trivial, modelQuadInvolution_apply, modelQuadSign_def]
    split_ifs <;> ring
  · intro u
    have hsq : ‖T u‖ ^ 2 ≤ ((Real.sqrt c₁)⁻¹ * ‖u‖) ^ 2 := by
      have hT_norm : ‖T u‖ ^ 2 = ∑ i : Fin m, |lam (σ i)|⁻¹ * (u i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
            ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * u j) • w (σ j)⟫ = _
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, w.inner_eq_one, RCLike.conj_to_real, mul_one]
          have hsq' : (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ = |lam (σ i)|⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
          calc (Real.sqrt |lam (σ i)|)⁻¹ * u i * ((Real.sqrt |lam (σ i)|)⁻¹ * u i)
              = ((Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹) * (u i) ^ 2 := by ring
            _ = |lam (σ i)|⁻¹ * (u i) ^ 2 := by rw [hsq']
        · intro j _ hji
          have hne : σ i ≠ σ j := fun h ↦ hji (σ.injective h).symm
          rw [inner_smul_left, inner_smul_right, w.inner_eq_zero hne, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hT_norm, mul_pow, inv_pow, Real.sq_sqrt hc₁.le, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀ hc₁ (hspec' (σ i)).1) (sq_nonneg _)
    nlinarith [norm_nonneg (T u), show 0 ≤ (Real.sqrt c₁)⁻¹ * ‖u‖ by positivity]
  · intro v
    have hsq : ‖T.symm v‖ ^ 2 ≤ (Real.sqrt c₂ * ‖v‖) ^ 2 := by
      have hTs_norm : ‖T.symm v‖ ^ 2 = ∑ i : Fin m, |lam (σ i)| * ⟪w (σ i), v⟫ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      have hparseval : ∑ i : Fin m, ⟪w (σ i), v⟫ ^ 2 = ‖v‖ ^ 2 := by
        rw [Equiv.sum_comp σ (fun k ↦ ⟪w k, v⟫ ^ 2)]
        have hrepr := EuclideanSpace.real_norm_sq_eq (w.repr v)
        rw [w.repr.norm_map] at hrepr
        simpa [OrthonormalBasis.repr_apply_apply] using hrepr.symm
      rw [hTs_norm, mul_pow, Real.sq_sqrt hc₂, ← hparseval, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hspec' (σ i)).2 (sq_nonneg _)
    nlinarith [norm_nonneg (T.symm v), show 0 ≤ Real.sqrt c₂ * ‖v‖ by positivity]

/-- Under nonvanishing eigenvalue pinching $c_1 \le \lvert \gamma_i \rvert$ and unordered signature
$\sigma(H) = k$, either $H$ or $-H$ has exactly $m - k$ strictly positive eigenvalues. -/
private lemma pinchedSignature_pos_or_neg_eq {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hpinch : ∀ i : Fin m, c₁ ≤ |hypersurfaceSymmEigenvalues H i|)
    (hsig : hypersurfaceSignature H = k) :
    hypersurfaceNumPosEigenvalues H = m - k ∨ hypersurfaceNumPosEigenvalues (-H) = m - k := by
  have hsum : hypersurfaceNumNegEigenvalues H + hypersurfaceNumPosEigenvalues H = m := by
    rw [hypersurfaceNumNegEigenvalues_def, hypersurfaceNumPosEigenvalues_def]
    have hunion : (Finset.univ.filter fun i : Fin m ↦ hypersurfaceSymmEigenvalues H i < 0) ∪
        (Finset.univ.filter fun i : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : hypersurfaceSymmEigenvalues H i ≠ 0 := fun h0 ↦ by
        have := hpinch i; rw [h0, abs_zero] at this; linarith
      exact lt_or_gt_of_ne hne
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin m ↦ hypersurfaceSymmEigenvalues H i < 0)
        (Finset.univ.filter fun i : Fin m ↦ 0 < hypersurfaceSymmEigenvalues H i) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [hypersurfaceSignature_def] at hsig
  rw [hypersurfaceNumPosEigenvalues_neg]
  omega

end PinchedSpectralDiagonalization

/-! ### Section 2: Pramanik–Seeger $C^3$ Scale Induction in $\ell^2(L^p)$ -/

section PramanikSeegerSignatureL2

/-- Single coarse-bucket rescaling and re-binning step in $\ell^2(L^p)$ for
`IsNormalizedC3Phase m s η₀ U φ G H`. -/
private lemma pramanikSeeger_signature_step_rebin {m s L M : ℕ} (hm : 1 ≤ m) (hs : s ≤ m)
    (hL_pos : 0 < L) (hL_big : 64 * m + 1 ≤ L) (hM_ge : 2 * L ≤ M)
    {η₀ p D' : ℝ} (hη₀_pos : 0 < η₀) (hη₀_1 : η₀ * Real.sqrt (m : ℝ) ≤ 1 / 4) (hp : 2 ≤ p)
    (hD'_nn : 0 ≤ D')
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hφ : IsNormalizedC3Phase m s η₀ U φ G H)
    (f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ a : Fin m → Fin (2 * M),
      tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
          (U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹)))
    (hIH : ∀ (U' : Set (EuclideanSpace ℝ (Fin m)))
      (φ' : EuclideanSpace ℝ (Fin m) → ℝ)
      (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
      IsNormalizedC3Phase m s η₀ U' φ' G' H' →
      ∀ (g : (Fin m → Fin (2 * (M / L))) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ b, tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
          hypersurfaceVerticalNbhd φ' (4 * (((M / L : ℕ) : ℝ)⁻¹) ^ 2)
            (U' ∩ unitFreqCube m ∩
              hypersurfaceCube (gridCenter m (M / L) b) (4 * ((M / L : ℕ) : ℝ)⁻¹))) →
        HypersurfaceDecouplingBound Finset.univ g p 2 D')
    (τ : Fin m → Fin (2 * L)) :
    let bucket := Finset.univ.filter fun a : Fin m → Fin (2 * M) ↦
      gridIdx m L hL_pos (gridCenter m M a) = τ
    HypersurfaceDecouplingBound bucket f p 2 ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') := by
  classical
  intro bucket
  have hM_pos : 0 < M := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hp1 : 1 ≤ p := by linarith
  have hbucket_cube : ∀ a ∈ bucket, ∀ x ∈ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹),
      x ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) := by
    intro a ha x hx i
    have hidx : gridIdx m L hL_pos (gridCenter m M a) = τ := (Finset.mem_filter.mp ha).2
    have h1 := mem_gridCube_gridIdx hL_pos (gridCenter_mem_unitFreqCube hM_pos a) i
    rw [hidx] at h1
    have h2 := hx i
    have hinv : (M : ℝ)⁻¹ ≤ (2 * (L : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hM_ge)
    have htri : |x i - gridCenter m L τ i| ≤
        |x i - gridCenter m M a i| + |gridCenter m M a i - gridCenter m L τ i| := by
      have heq : x i - gridCenter m L τ i =
          (x i - gridCenter m M a i) + (gridCenter m M a i - gridCenter m L τ i) := by ring
      rw [heq]; exact abs_add_le _ _
    have h2M : 4 * (M : ℝ)⁻¹ / 2 ≤ (L : ℝ)⁻¹ := by
      calc 4 * (M : ℝ)⁻¹ / 2 = 2 * (M : ℝ)⁻¹ := by ring
        _ ≤ 2 * (2 * (L : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = (L : ℝ)⁻¹ := by field_simp [hLr.ne']
    linarith [inv_pos.mpr hLr]
  set Ω_τ : Set (EuclideanSpace ℝ (Fin m)) :=
    U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹)
  by_cases hne : Ω_τ.Nonempty
  swap
  · refine eLpNorm_sum_zero_family_le bucket f (fun a ha ↦ ?_) p 2 _
    refine schwartz_eq_zero_of_tsupport_fourier_eq_empty (f a) ?_
    rw [Set.eq_empty_iff_forall_notMem]
    intro ξ hξ
    have hmem := hsupp a hξ
    exact hne ⟨hypersurfaceHorizProj ξ, ⟨hmem.1.1, hbucket_cube a ha _ hmem.1.2⟩⟩
  rcases hne with ⟨c₀, hc₀⟩
  have hc₀_U : c₀ ∈ U := hc₀.1.1
  have hc₀_norm : ‖c₀‖ ≤ Real.sqrt (m : ℝ) := by
    simpa only [mul_one] using
      hpNorm_le_sqrt_mul_ofAbsLe zero_le_one (mem_unitFreqCube_iff_abs_le.mp hc₀.1.2)
  have hclose : ∀ u v, |⟪u, matMulLp (H c₀) v⟫ - ⟪modelQuadInvolution m s u, v⟫| ≤
      (1 / 4 : ℝ) * ‖u‖ * ‖v‖ := fun u v ↦ by
    rw [← hφ.2.2.2.1 u v]
    have hlip := hφ.2.2.2.2.2.2 0 hφ.1 c₀ hc₀_U u v
    rw [sub_zero] at hlip
    calc |⟪u, matMulLp (H c₀) v⟫ - ⟪u, matMulLp (H 0) v⟫|
        ≤ η₀ * ‖c₀‖ * ‖u‖ * ‖v‖ := hlip
      _ ≤ (η₀ * Real.sqrt (m : ℝ)) * (‖u‖ * ‖v‖) := by
          have h1 := mul_le_mul_of_nonneg_left hc₀_norm hη₀_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg u) (norm_nonneg v))
          linarith
      _ ≤ (1 / 4 : ℝ) * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hη₀_1 (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      _ = (1 / 4 : ℝ) * ‖u‖ * ‖v‖ := by ring
  obtain ⟨T, hT_diag, hT_le, hTs_le⟩ :=
    perturbed_involution_diagonalize hs (hφ.2.2.2.2.1 c₀ hc₀_U) hclose
  let ρ : ℝ := 8 * Real.sqrt (m : ℝ) * (L : ℝ)⁻¹
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hscale_η : (2 : ℝ) ^ 3 * ρ * η₀ ≤ η₀ := by
    have h8ρ : (2 : ℝ) ^ 3 * ρ ≤ 1 := by
      dsimp [ρ]
      have hL_ge : 64 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 64 * m ≤ L)
      have hsm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        simpa [Real.sqrt_sq (Nat.cast_nonneg m)] using Real.sqrt_le_sqrt h1
      have h64 : 64 * Real.sqrt (m : ℝ) ≤ (L : ℝ) := by linarith
      calc (2 : ℝ) ^ 3 * (8 * Real.sqrt (m : ℝ) * (L : ℝ)⁻¹)
          = (64 * Real.sqrt (m : ℝ)) * (L : ℝ)⁻¹ := by ring
        _ ≤ (L : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h64 (inv_nonneg.mpr hLr.le)
        _ = 1 := mul_inv_cancel₀ hLr.ne'
    nlinarith
  obtain ⟨G', H', hφ'⟩ := isNormalizedC3Phase_rescale hc₀_U T hρ_pos (by norm_num : (0 : ℝ) ≤ 2)
    hη₀_pos.le hscale_η hT_diag hT_le hφ.2.2.2.2.1 hφ.2.2.2.2.2.1 hφ.2.2.2.2.2.2
  let M' : ℕ := M / L
  have hM'_pos : 0 < M' := Nat.div_pos (by omega) hL_pos
  have hM'r_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have hLM'_le : (L : ℝ) * (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M L
  have hM_lt_2LM' : (M : ℝ) ≤ 2 * (L : ℝ) * (M' : ℝ) := by
    have h1 : M < L * (M' + 1) := by
      have := Nat.lt_div_mul_add (a := M) hL_pos
      dsimp [M']; linarith
    have h2 : L * (M' + 1) ≤ 2 * L * M' := by
      calc L * (M' + 1) ≤ L * (2 * M') := Nat.mul_le_mul_left L (by omega)
        _ = 2 * L * M' := by ring
    exact_mod_cast (h1.trans_le h2).le
  have hL_div_M : (L : ℝ) * (M : ℝ)⁻¹ ≤ (M' : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hMr, inv_mul_eq_div, le_div_iff₀ hM'r_pos]
    exact hLM'_le
  let A_cle := affinePhaseCLE T (G c₀) hρ_pos
  let b₀ := liftHoriz c₀ (φ c₀)
  let h : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun a ↦ schwartzFreqAffine A_cle.symm (-A_cle.symm b₀) (f a)
  let y_ctr : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin m) :=
    fun a ↦ ρ⁻¹ • T.symm (gridCenter m M a - c₀)
  have hy_ctr_cube : ∀ a ∈ bucket, y_ctr a ∈ unitFreqCube m := by
    intro a ha
    have ha_in : gridCenter m M a ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) :=
      hbucket_cube a ha _ fun i ↦ by simp only [sub_self, abs_zero]; positivity
    have hdiff : ∀ i, |(gridCenter m M a - c₀) i| ≤ 4 * (L : ℝ)⁻¹ := fun i ↦ by
      have h1 := ha_in i; have h2 := hc₀.2 i
      have heq : (gridCenter m M a - c₀) i =
          (gridCenter m M a i - gridCenter m L τ i) - (c₀ i - gridCenter m L τ i) := by
        simp only [PiLp.sub_apply]; ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have hnorm : ‖y_ctr a‖ ≤ 1 := by
      dsimp [y_ctr]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      have h1 := hTs_le (gridCenter m M a - c₀)
      have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff
      calc ρ⁻¹ * ‖T.symm (gridCenter m M a - c₀)‖
          ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (4 * (L : ℝ)⁻¹))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
              (inv_nonneg.mpr hρ_pos.le)
        _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
    rw [mem_unitFreqCube_iff_abs_le]
    exact fun i ↦ (PiLp.norm_apply_le (y_ctr a) i).trans hnorm
  let fiber : (Fin m → Fin (2 * M')) → Finset (Fin m → Fin (2 * M)) :=
    fun b ↦ bucket.filter fun a ↦ gridIdx m M' hM'_pos (y_ctr a) = b
  let g : (Fin m → Fin (2 * M')) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun b ↦ ∑ a ∈ fiber b, h a
  have hg_supp : ∀ b : Fin m → Fin (2 * M'),
      tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd
          (fun y ↦ ρ⁻¹ ^ 2 * (φ (c₀ + ρ • T y) - φ c₀ - G c₀ (ρ • T y)))
          (4 * ((M' : ℝ)⁻¹) ^ 2)
          ({y | c₀ + ρ • T y ∈ U} ∩ unitFreqCube m ∩
            hypersurfaceCube (gridCenter m M' b) (4 * (M' : ℝ)⁻¹)) := by
    intro b ξ hξ
    have hmem_u := tsupport_fourier_sum_subset_biUnion (fiber b) h hξ
    rw [Set.mem_iUnion₂] at hmem_u
    rcases hmem_u with ⟨a, ha_fib, hξ_a⟩
    have ha_buck : a ∈ bucket := (Finset.mem_filter.mp ha_fib).1
    have ha_idx : gridIdx m M' hM'_pos (y_ctr a) = b := (Finset.mem_filter.mp ha_fib).2
    have hpb := tsupport_fourier_affinePhase_pullback (G c₀) c₀ T hρ_pos (hsupp a) hξ_a
    set y : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ξ
    have hx_mem : c₀ + ρ • T y ∈
        U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹) := hpb.1
    have hy_cube : y ∈ unitFreqCube m := by
      have hx_in := hbucket_cube a ha_buck _ hx_mem.2
      have hdiff : ∀ i, |(ρ • T y) i| ≤ 4 * (L : ℝ)⁻¹ := fun i ↦ by
        have h1 := hx_in i; have h2 := hc₀.2 i
        have heq : (ρ • T y) i =
            ((c₀ + ρ • T y) i - gridCenter m L τ i) - (c₀ i - gridCenter m L τ i) := by
          simp [PiLp.add_apply]
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hnorm : ‖y‖ ≤ 1 := by
        have hy_eq : y = ρ⁻¹ • T.symm (ρ • T y) := by
          rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
            inv_mul_cancel₀ hρ_pos.ne', one_smul]
        rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        have h1 := hTs_le (ρ • T y)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff
        calc ρ⁻¹ * ‖T.symm (ρ • T y)‖
            ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (4 * (L : ℝ)⁻¹))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                (inv_nonneg.mpr hρ_pos.le)
          _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
          _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
      rw [mem_unitFreqCube_iff_abs_le]
      exact fun i ↦ (PiLp.norm_apply_le y i).trans hnorm
    have hy_near : y ∈ hypersurfaceCube (gridCenter m M' b) (4 * (M' : ℝ)⁻¹) := by
      have hdiff_x : ∀ i, |(c₀ + ρ • T y - gridCenter m M a) i| ≤ 2 * (M : ℝ)⁻¹ := fun i ↦ by
        have h1 := hx_mem.2 i
        simpa [PiLp.sub_apply] using (by linarith : |(c₀ + ρ • T y) i - gridCenter m M a i| ≤ _)
      have hy_sub : y - y_ctr a = ρ⁻¹ • T.symm (c₀ + ρ • T y - gridCenter m M a) := by
        dsimp [y_ctr]
        have hy_id : y = ρ⁻¹ • T.symm (ρ • T y) := by
          rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
            inv_mul_cancel₀ hρ_pos.ne', one_smul]
        conv_lhs => rw [hy_id]
        rw [← smul_sub, ← map_sub]; congr 2; abel
      have hnorm_y : ‖y - y_ctr a‖ ≤ (M' : ℝ)⁻¹ / 2 := by
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        have h1 := hTs_le (c₀ + ρ • T y - gridCenter m M a)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff_x
        calc ρ⁻¹ * ‖T.symm (c₀ + ρ • T y - gridCenter m M a)‖
            ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (2 * (M : ℝ)⁻¹))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                (inv_nonneg.mpr hρ_pos.le)
          _ = ((L : ℝ) * (M : ℝ)⁻¹) / 2 := by
              dsimp [ρ]; field_simp [hsm_pos.ne', hLr.ne', hMr.ne']; ring
          _ ≤ (M' : ℝ)⁻¹ / 2 := by linarith
      intro i
      have h1 : |y i - y_ctr a i| ≤ (M' : ℝ)⁻¹ / 2 :=
        (PiLp.norm_apply_le (y - y_ctr a) i).trans hnorm_y
      have h2 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a ha_buck) i
      rw [ha_idx] at h2
      have htri : |y i - gridCenter m M' b i| ≤
          |y i - y_ctr a i| + |y_ctr a i - gridCenter m M' b i| := by
        have heq : y i - gridCenter m M' b i =
            (y i - y_ctr a i) + (y_ctr a i - gridCenter m M' b i) := by ring
        rw [heq]; exact abs_add_le _ _
      linarith [inv_pos.mpr hM'r_pos]
    refine ⟨⟨⟨hx_mem.1.1, hy_cube⟩, hy_near⟩, hpb.2.trans ?_⟩
    have hρ_inv_le : ρ⁻¹ ≤ (L : ℝ) / 8 := by
      dsimp [ρ]; rw [mul_inv, mul_inv, inv_inv]
      have hsm_inv : (Real.sqrt (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsm_ge1
      have h1 : (8 : ℝ)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsm_inv (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hLr.le
      linarith
    have h1 : ρ⁻¹ ^ 2 ≤ ((L : ℝ) / 8) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) hρ_inv_le 2
    have h2 : ((L : ℝ) * (M : ℝ)⁻¹) ^ 2 ≤ ((M' : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL_div_M 2
    calc ρ⁻¹ ^ 2 * (4 * ((M : ℝ)⁻¹) ^ 2)
        ≤ ((L : ℝ) / 8) ^ 2 * (4 * ((M : ℝ)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 16 : ℝ) * ((L : ℝ) * (M : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ 4 * ((M' : ℝ)⁻¹) ^ 2 := by nlinarith
  have hfib_card : ∀ b : Fin m → Fin (2 * M'), (fiber b).card ≤ (64 * m + 1) ^ m := by
    intro b
    rcases (fiber b).eq_empty_or_nonempty with hemp | ⟨a₀, ha₀⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hcoord_diff : ∀ a ∈ fiber b, ∀ i : Fin m,
        (a₀ i).1 ≤ (a i).1 + 32 * m ∧ (a i).1 ≤ (a₀ i).1 + 32 * m := by
      intro a ha
      have ha_buck : a ∈ bucket := (Finset.mem_filter.mp ha).1
      have ha₀_buck : a₀ ∈ bucket := (Finset.mem_filter.mp ha₀).1
      have ha_idx : gridIdx m M' hM'_pos (y_ctr a) = b := (Finset.mem_filter.mp ha).2
      have ha₀_idx : gridIdx m M' hM'_pos (y_ctr a₀) = b := (Finset.mem_filter.mp ha₀).2
      have hy_diff : ∀ i, |(y_ctr a - y_ctr a₀) i| ≤ (M' : ℝ)⁻¹ := fun i ↦ by
        have h1 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a ha_buck) i
        have h2 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a₀ ha₀_buck) i
        rw [ha_idx] at h1; rw [ha₀_idx] at h2
        have heq : (y_ctr a - y_ctr a₀) i =
            (y_ctr a i - gridCenter m M' b i) - (y_ctr a₀ i - gridCenter m M' b i) := by
          simp only [PiLp.sub_apply]; ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hx_sub : gridCenter m M a - gridCenter m M a₀ = ρ • T (y_ctr a - y_ctr a₀) := by
        dsimp [y_ctr]
        rw [← smul_sub, ← map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hρ_pos.ne', one_smul]; abel
      have hx_norm : ‖gridCenter m M a - gridCenter m M a₀‖ ≤ 32 * (m : ℝ) * (M : ℝ)⁻¹ := by
        rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have h1 := hT_le (y_ctr a - y_ctr a₀)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (inv_nonneg.mpr hM'r_pos.le) hy_diff
        have hinv_le : ((L : ℝ) * (M' : ℝ))⁻¹ ≤ 2 * (M : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          calc (1 : ℝ) = (M : ℝ) * (M : ℝ)⁻¹ := (mul_inv_cancel₀ hMr.ne').symm
            _ ≤ (2 * (L : ℝ) * (M' : ℝ)) * (M : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hM_lt_2LM' (inv_nonneg.mpr hMr.le)
            _ = 2 * (M : ℝ)⁻¹ * ((L : ℝ) * (M' : ℝ)) := by ring
        calc ρ * ‖T (y_ctr a - y_ctr a₀)‖
            ≤ ρ * (2 * (Real.sqrt (m : ℝ) * (M' : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                hρ_pos.le
          _ = 16 * (Real.sqrt (m : ℝ) ^ 2) * ((L : ℝ) * (M' : ℝ))⁻¹ := by
              dsimp [ρ]; rw [mul_inv]; ring
          _ = 16 * (m : ℝ) * ((L : ℝ) * (M' : ℝ))⁻¹ := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          _ ≤ 16 * (m : ℝ) * (2 * (M : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = 32 * (m : ℝ) * (M : ℝ)⁻¹ := by ring
      intro i
      have hi := (PiLp.norm_apply_le (gridCenter m M a - gridCenter m M a₀) i).trans hx_norm
      have hcoord : |(a i : ℝ) - (a₀ i : ℝ)| ≤ 32 * (m : ℝ) := by
        have heq : (gridCenter m M a - gridCenter m M a₀) i =
            ((a i : ℝ) - (a₀ i : ℝ)) * (M : ℝ)⁻¹ := by
          simp only [PiLp.sub_apply, gridCenter_apply]; field_simp [hMr.ne']; ring
        rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hMr)] at hi
        exact le_of_mul_le_mul_right hi (inv_pos.mpr hMr)
      have habs := abs_le.mp hcoord
      have hle1 : ((a₀ i).1 : ℝ) ≤ ((a i).1 + 32 * m : ℕ) := by push_cast; linarith
      have hle2 : ((a i).1 : ℝ) ≤ ((a₀ i).1 + 32 * m : ℕ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
    let emb : (Fin m → Fin (2 * M)) → (Fin m → Fin (64 * m + 1)) := fun a i ↦
      if hmem : a ∈ fiber b then ⟨(a i).1 + 32 * m - (a₀ i).1, by
        have := hcoord_diff a hmem i; omega⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb (fiber b : Set (Fin m → Fin (2 * M))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have ha₁' : a₁ ∈ fiber b := Finset.mem_coe.mp ha₁
      have ha₂' : a₂ ∈ fiber b := Finset.mem_coe.mp ha₂
      ext i
      have h1 := congrArg (fun u : Fin m → Fin (64 * m + 1) ↦ (u i).1) heq
      have hd1 := hcoord_diff a₁ ha₁' i; have hd2 := hcoord_diff a₂ ha₂' i
      simp only [emb, ha₁', ha₂', ↓reduceDIte] at h1; omega
    have hcard_le := Finset.card_le_card_of_injOn emb (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard_le
  -- Combine level-`M'` `ℓ²(L^p)` IH with Cauchy–Schwarz on fibers and pull back via `A_cle`.
  have hIH_g := (hypersurfaceDecouplingBound_iff).mp (hIH _ _ G' H' hφ' g hg_supp)
  have hgb_sq : ∀ b : Fin m → Fin (2 * M'),
      eLpNorm (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) *
          ∑ a ∈ fiber b,
            eLpNorm (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun b ↦ by
    have hcoe : (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ a ∈ fiber b, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by ext x; simp [g]
    rw [hcoe]
    have hcs := eLpNorm_finset_sum_le_cs (fiber b)
      (fun a ↦ (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    have hsq := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one] at hsq
    exact hsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hfib_card b)) _)
  have hsum_h : (∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ b : Fin m → Fin (2 * M'), (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x; simp only [Finset.sum_apply, g, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hsum_sq : ∑ b : Fin m → Fin (2 * M'),
        ∑ a ∈ fiber b,
          eLpNorm (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ a ∈ bucket,
        eLpNorm (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hbound_h : eLpNorm (∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') *
        (∑ a ∈ bucket,
          eLpNorm (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [hsum_h]
    calc eLpNorm (∑ b : Fin m → Fin (2 * M'), (g b : _ → ℂ)) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal D' *
            (∑ b : Fin m → Fin (2 * M'),
              eLpNorm (g b : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hIH_g
      _ ≤ ENNReal.ofReal D' *
            (∑ b : Fin m → Fin (2 * M'),
              ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) *
                ∑ a ∈ fiber b,
                  eLpNorm (h a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun b _ ↦ hgb_sq b) (by positivity)) _
      _ ≤ ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') *
            (∑ a ∈ bucket,
              eLpNorm (h a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Finset.mul_sum, hsum_sq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
            ← ENNReal.ofReal_mul hD'_nn]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hge1 : (1 : ℝ) ≤ (((64 * m + 1) ^ m : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow m (64 * m + 1) (by omega)
          have hpow : (((64 * m + 1) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
              (((64 * m + 1) ^ m : ℕ) : ℝ) := by
            calc (((64 * m + 1) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
                ≤ (((64 * m + 1) ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
              _ = (((64 * m + 1) ^ m : ℕ) : ℝ) := Real.rpow_one _
          nlinarith
  rw [hypersurfaceDecouplingBound_iff]
  exact (decoupling_schwartzFreqAffine_iff A_cle.symm (-A_cle.symm b₀)
    (ENNReal.ofReal p) two_pos _ bucket f).mp hbound_h

/-- **Pramanik–Seeger $C^3$ perturbed $\ell^2(L^p)$ decoupling for signature $(m - k, k)$ on
level-$M$ grids** ($1 \le k$, $2 k \le m$, $2 \le p \le \frac{2(m + 2 - k)}{m - k}$): produces
$\eta_0 > 0$ and $C_{\mathrm{ps}} > 0$ such that any normalized $C^3$ phase of signature $s = m - k$
and cubic defect $\le \eta_0$ obeys $\ell^2(L^p)$ decoupling on level-$M$ grids with constant
$C_{\mathrm{ps}} M^\varepsilon M^{k(1 / 2 - 1 / p)}$. -/
theorem pramanikSeeger_signature_grid_l2 {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    {ε p : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ))) :
    ∃ (η₀ C_ps : ℝ), 0 < η₀ ∧ 0 < C_ps ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin m)))
        (φ : EuclideanSpace ℝ (Fin m) → ℝ)
        (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
        IsNormalizedC3Phase m (m - k) η₀ U φ G H →
        ∀ (M : ℕ), 0 < M →
          ∀ f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
            (∀ a : Fin m → Fin (2 * M),
              tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
                hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
                  (U ∩ unitFreqCube m ∩
                    hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹))) →
            HypersurfaceDecouplingBound Finset.univ f p 2
              (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
  classical
  have hm : 1 ≤ m := by omega
  have hs : m - k ≤ m := Nat.sub_le m k
  have hp1 : 1 ≤ p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp2)
  have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨C_mod, hCmod_pos, hmod⟩ := modelQuad_grid_l2_decoupling hk hkm
    (ε := ε / 2) (B_h := 4) (B_v := 5) (by positivity) hp2 hp_hi (by norm_num) (by norm_num)
  let B_rebin : ℕ := (64 * m + 1) ^ m
  have hBrebin_pos : (0 : ℝ) < (B_rebin : ℝ) := by
    dsimp [B_rebin]; exact_mod_cast Nat.pow_pos (by omega : 0 < 64 * m + 1)
  let L : ℕ := max (64 * m + 1) (⌈(C_mod * (B_rebin : ℝ)) ^ (2 / ε)⌉₊ + 1)
  have hL_big : 64 * m + 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_absorb : C_mod * (B_rebin : ℝ) * (L : ℝ) ^ (-(ε / 2)) ≤ 1 := by
    have hL_ge : (C_mod * (B_rebin : ℝ)) ^ (2 / ε) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _))
    have hpow := Real.rpow_le_rpow (by positivity) hL_ge (by positivity : (0 : ℝ) ≤ ε / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
      Real.rpow_one] at hpow
    rw [Real.rpow_neg hLr_pos.le]
    calc C_mod * (B_rebin : ℝ) * ((L : ℝ) ^ (ε / 2))⁻¹
        ≤ (L : ℝ) ^ (ε / 2) * ((L : ℝ) ^ (ε / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let η₀ : ℝ := min (1 / (4 * Real.sqrt (m : ℝ))) (((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_1 : η₀ * Real.sqrt (m : ℝ) ≤ 1 / 4 := by
    have h1 : η₀ ≤ 1 / (4 * Real.sqrt (m : ℝ)) := min_le_left _ _
    calc η₀ * Real.sqrt (m : ℝ)
        ≤ (1 / (4 * Real.sqrt (m : ℝ))) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hsm_pos.le
      _ = 1 / 4 := by field_simp [hsm_pos.ne']
  have hη₀_2 : η₀ * (Real.sqrt (m : ℝ)) ^ 3 ≤ ((L : ℝ)⁻¹) ^ 2 := by
    have h1 : η₀ ≤ ((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹ := min_le_right _ _
    calc η₀ * (Real.sqrt (m : ℝ)) ^ 3
        ≤ ((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹ * (Real.sqrt (m : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((L : ℝ)⁻¹) ^ 2 := by field_simp [hsm_pos.ne', hLr_pos.ne']
  let C_ps : ℝ := (4 * (L : ℝ)) ^ m
  have hCps_pos : 0 < C_ps := by dsimp [C_ps]; positivity
  refine ⟨η₀, C_ps, hη₀_pos, hCps_pos, ?_⟩
  have hind : ∀ M : ℕ, 0 < M →
      ∀ (U : Set (EuclideanSpace ℝ (Fin m)))
        (φ : EuclideanSpace ℝ (Fin m) → ℝ)
        (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
        IsNormalizedC3Phase m (m - k) η₀ U φ G H →
        ∀ f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          (∀ a : Fin m → Fin (2 * M),
            tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
                (U ∩ unitFreqCube m ∩
                  hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹))) →
          HypersurfaceDecouplingBound Finset.univ f p 2
            (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro hM U φ G H hφ f hsupp
      have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hMr_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      by_cases hbase : M < 2 * L
      · rw [hypersurfaceDecouplingBound_iff]
        refine (eLpNorm_finset_sum_le_cs Finset.univ
          (fun a : Fin m → Fin (2 * M) ↦ (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have hcard : (Finset.univ : Finset (Fin m → Fin (2 * M))).card = (2 * M) ^ m := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [hcard]
        have hcard_ge1 : (1 : ℝ) ≤ (((2 * M) ^ m : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow m (2 * M) (by omega)
        have hcard_le : (((2 * M) ^ m : ℕ) : ℝ) ≤ C_ps := by
          dsimp [C_ps]; push_cast
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * M ≤ 4 * L)) m
        calc (((2 * M) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (((2 * M) ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hcard_ge1 (by norm_num)
          _ = (((2 * M) ^ m : ℕ) : ℝ) := Real.rpow_one _
          _ ≤ C_ps := hcard_le
          _ ≤ C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) := by
              have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMr_ge1 hε.le
              have h2 : (1 : ℝ) ≤ (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) :=
                Real.one_le_rpow hMr_ge1 (by positivity)
              have h3 := one_le_mul_of_one_le_of_one_le h1 h2
              nlinarith
      · have hM_ge : 2 * L ≤ M := not_lt.mp hbase
        let M' : ℕ := M / L
        have hM'_pos : 0 < M' := Nat.div_pos (by omega) hL_pos
        have hM'_lt : M' < M := Nat.div_lt_self hM (by omega)
        let bucket : (Fin m → Fin (2 * L)) → Finset (Fin m → Fin (2 * M)) :=
          fun τ ↦ Finset.univ.filter fun a ↦ gridIdx m L hL_pos (gridCenter m M a) = τ
        let gL : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
          fun τ ↦ ∑ a ∈ bucket τ, f a
        have hgL_supp : ∀ τ : Fin m → Fin (2 * L),
            tsupport (𝓕 (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelQuadPhase m (m - k)) (5 * ((L : ℝ)⁻¹) ^ 2)
                (hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹)) := by
          intro τ ξ hξ
          have hu := tsupport_fourier_sum_subset_biUnion (bucket τ) f hξ
          rw [Set.mem_iUnion₂] at hu
          rcases hu with ⟨a, ha, hξa⟩
          have hmem := hsupp a hξa
          set x : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ξ
          have hx_cube : x ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) := by
            intro i
            have hidx : gridIdx m L hL_pos (gridCenter m M a) = τ := (Finset.mem_filter.mp ha).2
            have h1 := mem_gridCube_gridIdx hL_pos (gridCenter_mem_unitFreqCube hM a) i
            rw [hidx] at h1
            have h2 := hmem.1.2 i
            have hinv : (M : ℝ)⁻¹ ≤ (2 * (L : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) (by exact_mod_cast hM_ge)
            have h2M : 4 * (M : ℝ)⁻¹ / 2 ≤ (L : ℝ)⁻¹ := by
              calc 4 * (M : ℝ)⁻¹ / 2 = 2 * (M : ℝ)⁻¹ := by ring
                _ ≤ 2 * (2 * (L : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
                _ = (L : ℝ)⁻¹ := by field_simp [hLr_pos.ne']
            have htri : |x i - gridCenter m L τ i| ≤
                |x i - gridCenter m M a i| + |gridCenter m M a i - gridCenter m L τ i| := by
              have heq : x i - gridCenter m L τ i =
                  (x i - gridCenter m M a i) + (gridCenter m M a i - gridCenter m L τ i) := by ring
              rw [heq]; exact abs_add_le _ _
            linarith [inv_pos.mpr hLr_pos]
          have hx_norm : ‖x‖ ≤ Real.sqrt (m : ℝ) := by
            simpa only [mul_one] using
              hpNorm_le_sqrt_mul_ofAbsLe zero_le_one (mem_unitFreqCube_iff_abs_le.mp hmem.1.1.2)
          have hφ_dev : |φ x - modelQuadPhase m (m - k) x| ≤ ((L : ℝ)⁻¹) ^ 2 := by
            calc |φ x - modelQuadPhase m (m - k) x|
                ≤ η₀ * ‖x‖ ^ 3 := hφ.abs_sub_modelQuadPhase hmem.1.1.1
              _ ≤ η₀ * (Real.sqrt (m : ℝ)) ^ 3 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_norm 3) hη₀_pos.le
              _ ≤ ((L : ℝ)⁻¹) ^ 2 := hη₀_2
          have hM_inv_le : ((M : ℝ)⁻¹) ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hMr_pos.le)
              (inv_anti₀ hLr_pos (by exact_mod_cast (by omega : L ≤ M))) 2
          refine ⟨hx_cube, ?_⟩
          have htri : |ξ (Fin.last m) - modelQuadPhase m (m - k) x| ≤
              |ξ (Fin.last m) - φ x| + |φ x - modelQuadPhase m (m - k) x| := by
            have heq : ξ (Fin.last m) - modelQuadPhase m (m - k) x =
                (ξ (Fin.last m) - φ x) + (φ x - modelQuadPhase m (m - k) x) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith [hmem.2]
        have houter := (hypersurfaceDecouplingBound_iff).mp (hmod L hL_pos gL hgL_supp)
        let D' : ℝ := C_ps * (M' : ℝ) ^ ε * (M' : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
        have hD'_pos : 0 < D' := by dsimp [D']; positivity
        have hinner_sq : ∀ τ : Fin m → Fin (2 * L),
            eLpNorm (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
              ENNReal.ofReal ((B_rebin : ℝ) * D') ^ (2 : ℝ) *
                ∑ a ∈ bucket τ,
                  eLpNorm (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun τ ↦ by
          have hb := (hypersurfaceDecouplingBound_iff).mp <|
            pramanikSeeger_signature_step_rebin hm hs hL_pos hL_big hM_ge hη₀_pos hη₀_1 hp2
              hD'_pos.le hφ f hsupp
              (fun U' φ' G' H' hφ' g hg ↦ ih M' hM'_lt hM'_pos U' φ' G' H' hφ' g hg) τ
          have hcoe : (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
              ∑ a ∈ bucket τ, (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
            ext x; simp [gL]
          rw [hcoe]
          have hsq := ENNReal.rpow_le_rpow hb zero_le_two
          rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
        have hsum_lhs : (∑ a : Fin m → Fin (2 * M),
              (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
            ∑ τ : Fin m → Fin (2 * L), (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
          ext x; simp only [Finset.sum_apply, gL, sum_apply]
          exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        have hsum_rhs : ∑ τ : Fin m → Fin (2 * L),
              ∑ a ∈ bucket τ,
                eLpNorm (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ) =
            ∑ a : Fin m → Fin (2 * M),
              eLpNorm (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hypersurfaceDecouplingBound_iff, hsum_lhs]
        calc eLpNorm (∑ τ : Fin m → Fin (2 * L), (gL τ : _ → ℂ)) (ENNReal.ofReal p) volume
            ≤ ENNReal.ofReal (C_mod * (L : ℝ) ^ (ε / 2) *
                (L : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) *
                (∑ τ : Fin m → Fin (2 * L),
                  ENNReal.ofReal ((B_rebin : ℝ) * D') ^ (2 : ℝ) *
                    ∑ a ∈ bucket τ,
                      eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
                  ((1 : ℝ) / 2) :=
              houter.trans (mul_le_mul_right
                (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun τ _ ↦ hinner_sq τ) (by positivity)) _)
          _ ≤ ENNReal.ofReal (C_ps * (M : ℝ) ^ ε *
                (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) *
                (∑ a : Fin m → Fin (2 * M),
                  eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Finset.mul_sum, hsum_rhs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hM'r_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
              have hLM'_le : (L : ℝ) * (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M L
              have hLM_eps : (L : ℝ) ^ (ε / 2) * (M' : ℝ) ^ ε ≤
                  (L : ℝ) ^ (-(ε / 2)) * (M : ℝ) ^ ε := by
                have h1 : (L : ℝ) ^ ε * (M' : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by
                  rw [← Real.mul_rpow hLr_pos.le hM'r_pos.le]
                  exact Real.rpow_le_rpow (by positivity) hLM'_le hε.le
                have h2 : (L : ℝ) ^ (ε / 2) = (L : ℝ) ^ (-(ε / 2)) * (L : ℝ) ^ ε := by
                  rw [← Real.rpow_add hLr_pos]; congr 1; ring
                rw [h2, mul_assoc]
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
              have hLM_p : (L : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) *
                  (M' : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) ≤
                  (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) := by
                rw [← Real.mul_rpow hLr_pos.le hM'r_pos.le]
                exact Real.rpow_le_rpow (by positivity) hLM'_le (by positivity)
              dsimp [D']
              calc C_mod * (L : ℝ) ^ (ε / 2) * (L : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) *
                    ((B_rebin : ℝ) * (C_ps * (M' : ℝ) ^ ε *
                      (M' : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))))
                  = (C_mod * (B_rebin : ℝ)) * C_ps *
                      ((L : ℝ) ^ (ε / 2) * (M' : ℝ) ^ ε) *
                      ((L : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) *
                        (M' : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by ring
                _ ≤ (C_mod * (B_rebin : ℝ)) * C_ps *
                      ((L : ℝ) ^ (-(ε / 2)) * (M : ℝ) ^ ε) *
                      (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) := by
                    have h1 := mul_le_mul_of_nonneg_left hLM_eps
                      (by positivity : 0 ≤ C_mod * (B_rebin : ℝ) * C_ps)
                    exact mul_le_mul h1 hLM_p (by positivity) (by positivity)
                _ = (C_mod * (B_rebin : ℝ) * (L : ℝ) ^ (-(ε / 2))) *
                      (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by ring
                _ ≤ 1 * (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) :=
                    mul_le_mul_of_nonneg_right hL_absorb (by positivity)
                _ = _ := one_mul _
  exact fun U φ G H hφ M hM f hsupp ↦ hind M hM U φ G H hφ f hsupp

end PramanikSeegerSignatureL2

/-! ### Section 3: Spectral Reduction and Main Signature-$(m - k, k)$ Decoupling Proof -/

section SignatureSpectralReduction

/-- Vertical-coordinate reflection `(ξ', τ) ↦ (ξ', -τ)` on `ℝ^{m + 1}`. -/
private noncomputable def vertReflectCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ liftHoriz (hypersurfaceHorizProj ξ) (-ξ (Fin.last m))
      invFun := fun ξ ↦ liftHoriz (hypersurfaceHorizProj ξ) (-ξ (Fin.last m))
      map_add' := fun a b ↦ by
        have hp : hypersurfaceHorizProj (a + b) =
            hypersurfaceHorizProj a + hypersurfaceHorizProj b := rfl
        rw [hp, PiLp.add_apply, neg_add, ← liftHoriz_add]
      map_smul' := fun c a ↦ by
        have hp : hypersurfaceHorizProj (c • a) = c • hypersurfaceHorizProj a := rfl
        rw [hp, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_neg, ← liftHoriz_smul]
      left_inv := fun ξ ↦ by simp
      right_inv := fun ξ ↦ by simp }

/-- Single cover-cell $\ell^2(L^p)$ decoupling when `H(x₀)` has `m - k` positive eigenvalues. -/
private lemma signature_cover_bucket_pos {m k N_cov : ℕ} (hm : 1 ≤ m) (hN_pos : 0 < N_cov)
    (τ : Fin m → Fin (2 * N_cov))
    {ε_g p M c₁ c₂ A δ η₀ C_ps : ℝ} (hp : 2 ≤ p) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hδ0 : 0 < δ) (hCps_pos : 0 < C_ps)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : HasBoundedC3NormOnUnitCube m φ M)
    (hpinch_x₀ : ∀ i : Fin m,
      c₁ ≤ |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ (gridCenter m N_cov τ)) i| ∧
      |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix φ (gridCenter m N_cov τ)) i| ≤ c₂)
    (hpos_x₀ : hypersurfaceNumPosEigenvalues
      (hypersurfaceHessianMatrix φ (gridCenter m N_cov τ)) = m - k)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsHypersurfaceDecouplingSupported φ δ A 𝓣 f)
    (hps : ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (φ' : EuclideanSpace ℝ (Fin m) → ℝ)
      (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
      IsNormalizedC3Phase m (m - k) η₀ U φ' G' H' →
      ∀ (M_g : ℕ), 0 < M_g →
        ∀ g : (Fin m → Fin (2 * M_g)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          (∀ b : Fin m → Fin (2 * M_g),
            tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd φ' (4 * ((M_g : ℝ)⁻¹) ^ 2)
                (U ∩ unitFreqCube m ∩
                  hypersurfaceCube (gridCenter m M_g b) (4 * (M_g : ℝ)⁻¹))) →
          HypersurfaceDecouplingBound Finset.univ g p 2
            (C_ps * (M_g : ℝ) ^ ε_g * (M_g : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))))
    (hN_scale : (max 1 (Real.sqrt c₁)⁻¹) ^ 3 *
      (Real.sqrt (max 1 c₂) * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * max 1 M ≤ η₀)
    (hsmall : A * Real.sqrt δ < (2 * (N_cov : ℝ))⁻¹)
    (bucket : Finset (EuclideanSpace ℝ (Fin m)))
    (hbucket_𝓣 : ∀ c ∈ bucket, c ∈ 𝓣)
    (hbucket_ne : ∀ c ∈ bucket,
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty)
    (hbucket_idx : ∀ c ∈ bucket,
      gridIdx m N_cov hN_pos (cubeAnchor m (A * Real.sqrt δ) c) = τ) :
    HypersurfaceDecouplingBound bucket f p 2
      ((7 * (m : ℝ) * A * max 1 (Real.sqrt c₁)⁻¹ * Real.sqrt (max 1 c₂)) ^ m *
        (C_ps * (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^ ε_g *
          (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^
            ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  classical
  set M_H : ℝ := max 1 M
  set C_T : ℝ := max 1 (Real.sqrt c₁)⁻¹
  set C_Ts : ℝ := Real.sqrt (max 1 c₂)
  set M_grid : ℕ := ⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊
  set B_fib : ℝ := (7 * (m : ℝ) * A * C_T * C_Ts) ^ m
  set D_grid : ℝ := C_ps * (M_grid : ℝ) ^ ε_g * (M_grid : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
  have hp1 : 1 ≤ p := by linarith
  have hMH_ge1 : 1 ≤ M_H := le_max_left 1 M
  have hMH_geM : M ≤ M_H := le_max_right 1 M
  have hCT_ge1 : 1 ≤ C_T := le_max_left _ _
  have hCTs_ge1 : 1 ≤ C_Ts := Real.one_le_sqrt.mpr (le_max_left 1 c₂)
  have hsm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hNr_pos : (0 : ℝ) < (N_cov : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hAδ_pos : 0 < A * (N_cov : ℝ) * Real.sqrt δ := by positivity
  have hAδ_lt_half : A * (N_cov : ℝ) * Real.sqrt δ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right hsmall hNr_pos
    have hrhs : (2 * (N_cov : ℝ))⁻¹ * (N_cov : ℝ) = 1 / 2 := by field_simp [hNr_pos.ne']
    linarith
  have hq_gt2 : 2 < (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hAδ_pos]; linarith
  have hMg_ge2 : 2 ≤ M_grid := Nat.le_floor hq_gt2.le
  have hMg_pos : 0 < M_grid := by omega
  have hMgr_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hMg_pos
  have hAδ_le_invMg : A * (N_cov : ℝ) * Real.sqrt δ ≤ (M_grid : ℝ)⁻¹ :=
    (le_inv_comm₀ hAδ_pos hMgr_pos).mpr (Nat.floor_le (by positivity))
  have hinvMg_lt : (M_grid : ℝ)⁻¹ < 2 * A * (N_cov : ℝ) * Real.sqrt δ := by
    have hlt1 : (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ < (M_grid : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle2 : (M_grid : ℝ) + 1 ≤ 2 * (M_grid : ℝ) := by
      have : (1 : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_grid)
      linarith
    have hinv := inv_lt_inv₀ (by positivity : (0 : ℝ) < 2 * (M_grid : ℝ))
      (by positivity : (0 : ℝ) < (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹) |>.mpr (hlt1.trans_le hle2)
    rw [inv_inv, mul_inv] at hinv; linarith
  have hBfib_ge1 : 1 ≤ B_fib := by
    dsimp [B_fib]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hA) hCT_ge1) hCTs_ge1
    exact one_le_pow₀ (by linarith)
  have hDgrid_pos : 0 < D_grid := by dsimp [D_grid]; positivity
  let x₀ : EuclideanSpace ℝ (Fin m) := gridCenter m N_cov τ
  have hx₀ : x₀ ∈ unitFreqCube m := gridCenter_mem_unitFreqCube hN_pos τ
  let r_cov : ℝ := (N_cov : ℝ)⁻¹
  let ρ : ℝ := C_Ts * Real.sqrt (m : ℝ) * r_cov
  have hr_cov_pos : 0 < r_cov := inv_pos.mpr hNr_pos
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_inv_le : ρ⁻¹ ≤ (N_cov : ℝ) := by
    have h1 : r_cov ≤ ρ := by
      dsimp [ρ]
      have hge1 := one_le_mul_of_one_le_of_one_le hCTs_ge1 hsm_ge1
      nlinarith
    calc ρ⁻¹ ≤ r_cov⁻¹ := inv_anti₀ hr_cov_pos h1
      _ = (N_cov : ℝ) := inv_inv _
  have hsymm_all : ∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).IsSymm := fun x hx ↦
    isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hφ.2.1.of_le (by norm_num)) hx
  obtain ⟨T, hT_form0, hT_le0, hTs_le⟩ := symmetric_diagonalize_of_pinched (hsymm_all x₀ hx₀)
    hc₁ (by positivity : 0 ≤ max 1 c₂) fun i ↦
      ⟨(hpinch_x₀ i).1, (hpinch_x₀ i).2.trans (le_max_right 1 c₂)⟩
  have hT_form : ∀ u v, ⟪T u, matMulLp (hypersurfaceHessianMatrix φ x₀) (T v)⟫ =
      ⟪modelQuadInvolution m (m - k) u, v⟫ := by
    have hpos' : hypersurfaceNumPosEigenvalues (hypersurfaceHessianMatrix φ x₀) = m - k := hpos_x₀
    simpa only [hpos'] using hT_form0
  have hT_le : ∀ u, ‖T u‖ ≤ C_T * ‖u‖ := fun u ↦
    (hT_le0 u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
  let G := fderivWithin ℝ φ (unitFreqCube m)
  let H := hypersurfaceHessianMatrix φ
  obtain ⟨G', H', hφ'⟩ := isNormalizedC3Phase_rescale (U := unitFreqCube m) (φ := φ)
    (G := G) (H := H) hx₀ T hρ_pos (by positivity) (by positivity) hN_scale hT_form hT_le
    hsymm_all
    (fun y₁ hy₁ y₂ hy₂ ↦ (hypersurface_cubic_taylor hφ hy₁ hy₂).trans
      (mul_le_mul_of_nonneg_right hMH_geM (by positivity)))
    (fun y₁ hy₁ y₂ hy₂ u v ↦ (hypersurfaceHessianMatrix_inner_lip hφ hy₁ hy₂ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMH_geM (norm_nonneg _)) (norm_nonneg u)) (norm_nonneg v)))
  set U' : Set (EuclideanSpace ℝ (Fin m)) := {y | x₀ + ρ • T y ∈ unitFreqCube m}
  set φ' : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ ρ⁻¹ ^ 2 * (φ (x₀ + ρ • T y) - φ x₀ - G x₀ (ρ • T y))
  let A_cle := affinePhaseCLE T (G x₀) hρ_pos
  let b₀ := liftHoriz x₀ (φ x₀)
  let h : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun c ↦ schwartzFreqAffine A_cle.symm (-A_cle.symm b₀) (f c)
  let anchor : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun c ↦ cubeAnchor m (A * Real.sqrt δ) c
  let y_c : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun c ↦ ρ⁻¹ • T.symm (anchor c - x₀)
  have hanchor_x₀ : ∀ c ∈ bucket, ∀ i : Fin m, |anchor c i - x₀ i| ≤ r_cov / 2 := fun c hc i ↦ by
    have hmem := mem_gridCube_gridIdx hN_pos (cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c)
    simpa [hbucket_idx c hc, x₀, r_cov, anchor] using hmem i
  have hy_c_cube : ∀ c ∈ bucket, y_c c ∈ unitFreqCube m := fun c hc ↦ by
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    have hnorm_sub : ‖anchor c - x₀‖ ≤ Real.sqrt (m : ℝ) * r_cov :=
      hpNorm_le_sqrt_mul_ofAbsLe hr_cov_pos.le fun j ↦ by
        simp only [PiLp.sub_apply]; exact (hanchor_x₀ c hc j).trans (by linarith)
    have hnorm_y : ‖y_c c‖ ≤ 1 := by
      dsimp [y_c]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      calc ρ⁻¹ * ‖T.symm (anchor c - x₀)‖
          ≤ ρ⁻¹ * (C_Ts * ‖anchor c - x₀‖) :=
            mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
        _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * r_cov)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sub (by positivity))
              (inv_nonneg.mpr hρ_pos.le)
        _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
    exact (PiLp.norm_apply_le (y_c c) i).trans hnorm_y
  let fiber : (Fin m → Fin (2 * M_grid)) → Finset (EuclideanSpace ℝ (Fin m)) :=
    fun b ↦ bucket.filter fun c ↦ gridIdx m M_grid hMg_pos (y_c c) = b
  let g : (Fin m → Fin (2 * M_grid)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun b ↦ ∑ c ∈ fiber b, h c
  have hg_supp : ∀ b : Fin m → Fin (2 * M_grid),
      tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd φ' (4 * ((M_grid : ℝ)⁻¹) ^ 2)
          (U' ∩ unitFreqCube m ∩
            hypersurfaceCube (gridCenter m M_grid b) (4 * (M_grid : ℝ)⁻¹)) := by
    intro b
    refine (tsupport_fourier_sum_subset_biUnion (fiber b) h).trans
      (Set.iUnion₂_subset fun c hc ↦ ?_)
    have hc_b : c ∈ bucket := (Finset.mem_filter.mp hc).1
    have hc_idx : gridIdx m M_grid hMg_pos (y_c c) = b := (Finset.mem_filter.mp hc).2
    have hh_supp := tsupport_fourier_affinePhase_pullback (G x₀) x₀ T hρ_pos
      (hf c (hbucket_𝓣 c hc_b))
    refine hh_supp.trans (hypersurfaceVerticalNbhd_mono ?_ ?_)
    · calc ρ⁻¹ ^ 2 * (A * δ)
          ≤ (N_cov : ℝ) ^ 2 * (A * δ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) hρ_inv_le 2) (by positivity)
        _ ≤ (N_cov : ℝ) ^ 2 * (A ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by nlinarith) hδ0.le) (by positivity)
        _ = (A * (N_cov : ℝ) * Real.sqrt δ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hδ0.le]; ring
        _ ≤ ((M_grid : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hAδ_pos.le hAδ_le_invMg 2
        _ ≤ 4 * ((M_grid : ℝ)⁻¹) ^ 2 := by nlinarith [sq_nonneg (M_grid : ℝ)⁻¹]
    · intro y hy
      set x : EuclideanSpace ℝ (Fin m) := x₀ + ρ • T y
      have hx_cube : x ∈ unitFreqCube m := hy.1
      have hx_c : x ∈ hypersurfaceCube c (A * Real.sqrt δ) := hy.2
      have hanch_c := cubeAnchor_mem_cube (hbucket_ne c hc_b)
      have hx_anch : ∀ i : Fin m, |x i - anchor c i| ≤ A * Real.sqrt δ := fun i ↦ by
        have h1 := hx_c i; have h2 := hanch_c i
        have heq : x i - anchor c i = (x i - c i) - (anchor c i - c i) := by ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hy_id : y = ρ⁻¹ • T.symm (x - x₀) := by
        have hsub : x - x₀ = ρ • T y := by dsimp [x]; abel
        rw [hsub, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hρ_pos.ne', one_smul]
      have hy_in_unit : y ∈ unitFreqCube m := by
        rw [mem_unitFreqCube_iff_abs_le]
        intro i
        have hx_x₀ : ∀ j : Fin m, |(x - x₀) j| ≤ r_cov := fun j ↦ by
          simp only [PiLp.sub_apply]
          have h1 := hx_anch j; have h2 := hanchor_x₀ c hc_b j
          have hsmall' : A * Real.sqrt δ < r_cov / 2 := by
            have : (2 * (N_cov : ℝ))⁻¹ = r_cov / 2 := by dsimp [r_cov]; field_simp [hNr_pos.ne']
            linarith
          have heq : x j - x₀ j = (x j - anchor c j) + (anchor c j - x₀ j) := by ring
          rw [heq]; exact (abs_add_le _ _).trans (by linarith)
        have hnorm_x := hpNorm_le_sqrt_mul_ofAbsLe hr_cov_pos.le hx_x₀
        have hnorm_y : ‖y‖ ≤ 1 := by
          rw [hy_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
          calc ρ⁻¹ * ‖T.symm (x - x₀)‖
              ≤ ρ⁻¹ * (C_Ts * ‖x - x₀‖) :=
                mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
            _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * r_cov)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_x (by positivity))
                  (inv_nonneg.mpr hρ_pos.le)
            _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
            _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
        exact (PiLp.norm_apply_le y i).trans hnorm_y
      refine ⟨⟨hx_cube, hy_in_unit⟩, fun i ↦ ?_⟩
      have hy_sub : y - y_c c = ρ⁻¹ • T.symm (x - anchor c) := by
        rw [hy_id]; dsimp [y_c]; rw [← smul_sub, ← map_sub]; congr 2; abel
      have hnorm_xa : ‖x - anchor c‖ ≤ Real.sqrt (m : ℝ) * (A * Real.sqrt δ) :=
        hpNorm_le_sqrt_mul_ofAbsLe (by positivity) fun j ↦ by
          simpa [PiLp.sub_apply] using hx_anch j
      have hdist_yyc : ‖y - y_c c‖ ≤ (M_grid : ℝ)⁻¹ := by
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        calc ρ⁻¹ * ‖T.symm (x - anchor c)‖
            ≤ ρ⁻¹ * (C_Ts * ‖x - anchor c‖) :=
              mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
          _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * (A * Real.sqrt δ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_xa (by positivity))
                (inv_nonneg.mpr hρ_pos.le)
          _ = A * (N_cov : ℝ) * Real.sqrt δ := by
              dsimp [ρ, r_cov]; field_simp [show C_Ts ≠ 0 by linarith, hsm_pos.ne', hNr_pos.ne']
          _ ≤ (M_grid : ℝ)⁻¹ := hAδ_le_invMg
      have hyc_b : |y_c c i - gridCenter m M_grid b i| ≤ (M_grid : ℝ)⁻¹ / 2 := by
        simpa [hc_idx] using (mem_gridCube_gridIdx hMg_pos (hy_c_cube c hc_b)) i
      have hy_diff : |y i - y_c c i| ≤ (M_grid : ℝ)⁻¹ := by
        simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (y - y_c c) i).trans hdist_yyc
      have htri : |y i - gridCenter m M_grid b i| ≤
          |y i - y_c c i| + |y_c c i - gridCenter m M_grid b i| := by
        have : y i - gridCenter m M_grid b i =
            (y i - y_c c i) + (y_c c i - gridCenter m M_grid b i) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
  have hfiber_card : ∀ b : Fin m → Fin (2 * M_grid), ((fiber b).card : ℝ) ≤ B_fib := by
    intro b
    rcases (fiber b).eq_empty_or_nonempty with hemp | ⟨c₁_f, hc₁_f⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
    have hsub_𝓣 : fiber b ⊆ 𝓣 := fun c hc ↦ hbucket_𝓣 c (Finset.mem_filter.mp hc).1
    have hc₁_b : c₁_f ∈ bucket := (Finset.mem_filter.mp hc₁_f).1
    have hc₁_idx : gridIdx m M_grid hMg_pos (y_c c₁_f) = b := (Finset.mem_filter.mp hc₁_f).2
    have hnear : ∀ c ∈ fiber b, ∀ i : Fin m,
        |c i - c₁_f i| ≤ (2 * (m : ℝ) * A * C_T * C_Ts + A) * Real.sqrt δ := by
      intro c hc i
      have hc_b : c ∈ bucket := (Finset.mem_filter.mp hc).1
      have hc_idx : gridIdx m M_grid hMg_pos (y_c c) = b := (Finset.mem_filter.mp hc).2
      have hy_diff : ∀ j : Fin m, |(y_c c - y_c c₁_f) j| ≤ (M_grid : ℝ)⁻¹ := fun j ↦ by
        have h1 : |y_c c j - gridCenter m M_grid b j| ≤ (M_grid : ℝ)⁻¹ / 2 := by
          simpa [hc_idx] using (mem_gridCube_gridIdx hMg_pos (hy_c_cube c hc_b)) j
        have h2 : |y_c c₁_f j - gridCenter m M_grid b j| ≤ (M_grid : ℝ)⁻¹ / 2 := by
          simpa [hc₁_idx] using (mem_gridCube_gridIdx hMg_pos (hy_c_cube c₁_f hc₁_b)) j
        have heq : (y_c c - y_c c₁_f) j =
            (y_c c j - gridCenter m M_grid b j) - (y_c c₁_f j - gridCenter m M_grid b j) := by
          simp only [PiLp.sub_apply]; ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hnorm_y := hpNorm_le_sqrt_mul_ofAbsLe (inv_nonneg.mpr hMgr_pos.le) hy_diff
      have hanch_eq : anchor c - anchor c₁_f = ρ • T (y_c c - y_c c₁_f) := by
        dsimp [y_c]
        rw [← smul_sub, ← map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hρ_pos.ne', one_smul]; abel
      have hnorm_a : ‖anchor c - anchor c₁_f‖ ≤
          (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
        rw [hanch_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        calc ρ * ‖T (y_c c - y_c c₁_f)‖
            ≤ ρ * (C_T * ‖y_c c - y_c c₁_f‖) :=
              mul_le_mul_of_nonneg_left (hT_le _) hρ_pos.le
          _ ≤ ρ * (C_T * (Real.sqrt (m : ℝ) * (M_grid : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_y (by positivity))
                hρ_pos.le
          _ ≤ ρ * (C_T * (Real.sqrt (m : ℝ) * (2 * A * (N_cov : ℝ) * Real.sqrt δ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinvMg_lt.le hsm_pos.le) (by positivity)) hρ_pos.le
          _ = (2 * (Real.sqrt (m : ℝ)) ^ 2 * A * C_T * C_Ts) * Real.sqrt δ := by
              dsimp [ρ, r_cov]; field_simp [hNr_pos.ne']
          _ = (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
              rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      have ha_i : |anchor c i - anchor c₁_f i| ≤
          (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
        simpa [PiLp.sub_apply] using (PiLp.norm_apply_le (anchor c - anchor c₁_f) i).trans hnorm_a
      have hc_a := cubeAnchor_mem_cube (hbucket_ne c hc_b) i
      have hc₁_a := cubeAnchor_mem_cube (hbucket_ne c₁_f hc₁_b) i
      have heq : c i - c₁_f i =
          (anchor c i - anchor c₁_f i) - (anchor c i - c i) + (anchor c₁_f i - c₁_f i) := by ring
      rw [heq]
      have htri1 := abs_add_le ((anchor c i - anchor c₁_f i) - (anchor c i - c i))
        (anchor c₁_f i - c₁_f i)
      have htri2 := abs_sub (anchor c i - anchor c₁_f i) (anchor c i - c i)
      linarith
    have hcard := tiling_overlap_card_le h𝓣 hsub_𝓣 (by positivity) c₁_f hnear
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hprod_ge1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hm1 hCT_ge1) hCTs_ge1
    have hA_le : A ≤ (m : ℝ) * A * C_T * C_Ts := by nlinarith
    linarith [hA.trans hA_le]
  have hdec := (hypersurfaceDecouplingBound_iff).mp (hps U' φ' G' H' hφ' M_grid hMg_pos g hg_supp)
  have hgb_sq : ∀ b : Fin m → Fin (2 * M_grid),
      eLpNorm (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal B_fib *
          ∑ c ∈ fiber b,
            eLpNorm (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun b ↦ by
    have hcoe : (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ c ∈ fiber b, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by ext x; simp [g]
    rw [hcoe]
    have hcs := eLpNorm_finset_sum_le_cs (fiber b)
      (fun c ↦ (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    have hsq := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one] at hsq
    exact hsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfiber_card b)) _)
  have hsum_h : (∑ c ∈ bucket, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ b : Fin m → Fin (2 * M_grid), (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x; simp only [Finset.sum_apply, g, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hsum_sq : ∑ b : Fin m → Fin (2 * M_grid),
        ∑ c ∈ fiber b,
          eLpNorm (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ c ∈ bucket,
        eLpNorm (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hcomb_h : eLpNorm (∑ c ∈ bucket, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B_fib * D_grid) *
        (∑ c ∈ bucket,
          eLpNorm (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [hsum_h]
    calc eLpNorm (∑ b : Fin m → Fin (2 * M_grid), (g b : _ → ℂ)) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal D_grid *
            (∑ b : Fin m → Fin (2 * M_grid),
              ENNReal.ofReal B_fib *
                ∑ c ∈ fiber b,
                  eLpNorm (h c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          hdec.trans (mul_le_mul_right
            (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun b _ ↦ hgb_sq b) (by positivity)) _)
      _ ≤ ENNReal.ofReal (B_fib * D_grid) *
            (∑ c ∈ bucket,
              eLpNorm (h c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Finset.mul_sum, hsum_sq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hDgrid_pos.le]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow : B_fib ^ ((1 : ℝ) / 2) ≤ B_fib := by
            calc B_fib ^ ((1 : ℝ) / 2) ≤ B_fib ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hBfib_ge1 (by norm_num)
              _ = B_fib := Real.rpow_one _
          nlinarith
  rw [hypersurfaceDecouplingBound_iff]
  exact (decoupling_schwartzFreqAffine_iff A_cle.symm (-A_cle.symm b₀)
    (ENNReal.ofReal p) two_pos _ bucket f).mp hcomb_h

/-- Single cover-cell $\ell^2(L^p)$ decoupling for either inertia orientation under
`HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂`. -/
theorem signature_cover_bucket {m k N_cov : ℕ} (hm : 1 ≤ m) (hN_pos : 0 < N_cov)
    {ε_g p M c₁ c₂ A δ η₀ C_ps : ℝ} (hp : 2 ≤ p) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hδ0 : 0 < δ) (hCps_pos : 0 < C_ps)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : HasBoundedC3NormOnUnitCube m φ M)
    (hsig : HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsHypersurfaceDecouplingSupported φ δ A 𝓣 f)
    (hps : ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (φ' : EuclideanSpace ℝ (Fin m) → ℝ)
      (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
      IsNormalizedC3Phase m (m - k) η₀ U φ' G' H' →
      ∀ (M_g : ℕ), 0 < M_g →
        ∀ g : (Fin m → Fin (2 * M_g)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          (∀ b : Fin m → Fin (2 * M_g),
            tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd φ' (4 * ((M_g : ℝ)⁻¹) ^ 2)
                (U ∩ unitFreqCube m ∩
                  hypersurfaceCube (gridCenter m M_g b) (4 * (M_g : ℝ)⁻¹))) →
          HypersurfaceDecouplingBound Finset.univ g p 2
            (C_ps * (M_g : ℝ) ^ ε_g * (M_g : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))))
    (hN_scale : (max 1 (Real.sqrt c₁)⁻¹) ^ 3 *
      (Real.sqrt (max 1 c₂) * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * max 1 M ≤ η₀)
    (hsmall : A * Real.sqrt δ < (2 * (N_cov : ℝ))⁻¹)
    (τ : Fin m → Fin (2 * N_cov))
    (bucket : Finset (EuclideanSpace ℝ (Fin m)))
    (hbucket_𝓣 : ∀ c ∈ bucket, c ∈ 𝓣)
    (hbucket_ne : ∀ c ∈ bucket,
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty)
    (hbucket_idx : ∀ c ∈ bucket,
      gridIdx m N_cov hN_pos (cubeAnchor m (A * Real.sqrt δ) c) = τ) :
    HypersurfaceDecouplingBound bucket f p 2
      ((7 * (m : ℝ) * A * max 1 (Real.sqrt c₁)⁻¹ * Real.sqrt (max 1 c₂)) ^ m *
        (C_ps * (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^ ε_g *
          (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^
            ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  let x₀ := gridCenter m N_cov τ
  have hx₀ : x₀ ∈ unitFreqCube m := gridCenter_mem_unitFreqCube hN_pos τ
  have hdich := pinchedSignature_pos_or_neg_eq hc₁
    (fun i ↦ ((hsig.2.2 x₀ hx₀).1 i).1) (hsig.2.2 x₀ hx₀).2
  rcases hdich with hpos | hneg_pos
  · exact signature_cover_bucket_pos hm hN_pos τ hp hc₁ hA hδ0 hCps_pos hφ
      (hsig.2.2 x₀ hx₀).1 hpos h𝓣 hf hps hN_scale hsmall bucket hbucket_𝓣 hbucket_ne hbucket_idx
  · -- Negate `φ ↦ -φ` and reflect `f c` vertically via `vertReflectCLE m`.
    have hH_neg_x₀ : hypersurfaceHessianMatrix (-φ) x₀ = -hypersurfaceHessianMatrix φ x₀ := by
      ext i j
      simp only [hypersurfaceHessianMatrix_apply, Matrix.neg_apply]
      rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx₀, neg_apply]
    have hφ_neg : HasBoundedC3NormOnUnitCube m (-φ) M := by
      refine ⟨hφ.1, hφ.2.1.neg, fun x hx ↦ ?_⟩
      have hbd := hφ.2.2 x hx
      refine ⟨by simpa using hbd.1, ?_, ?_, ?_⟩
      · rw [fderivWithin_neg (uniqueDiffOn_unitFreqCube m x hx), norm_neg]; exact hbd.2.1
      · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx, norm_neg]
        exact hbd.2.2.1
      · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx, norm_neg]
        exact hbd.2.2.2
    have hpinch_neg : ∀ i : Fin m,
        c₁ ≤ |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix (-φ) x₀) i| ∧
        |hypersurfaceSymmEigenvalues (hypersurfaceHessianMatrix (-φ) x₀) i| ≤ c₂ := fun i ↦ by
      rw [hH_neg_x₀]
      obtain ⟨j, hj⟩ := exists_hypersurfaceSymmEigenvalues_neg_eq
        (hypersurfaceHessianMatrix φ x₀) i
      rw [hj, abs_neg]
      exact (hsig.2.2 x₀ hx₀).1 j
    have hpos_neg : hypersurfaceNumPosEigenvalues (hypersurfaceHessianMatrix (-φ) x₀) = m - k := by
      rwa [hH_neg_x₀]
    let R := vertReflectCLE m
    let fR : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun c ↦ schwartzFreqAffine R 0 (f c)
    have hfR : IsHypersurfaceDecouplingSupported (-φ) δ A 𝓣 fR := by
      intro c hc ξ hξ
      rw [tsupport_fourier_schwartzFreqAffine] at hξ
      rcases hξ with ⟨ζ, hζ, rfl⟩
      simp only [add_zero]
      have hmem := hf c hc hζ
      refine ⟨by simpa [R, vertReflectCLE] using hmem.1, ?_⟩
      have hproj : hypersurfaceHorizProj (R ζ) = hypersurfaceHorizProj ζ := by
        ext i; simp [R, vertReflectCLE]
      have hlast : (R ζ) (Fin.last m) = -ζ (Fin.last m) := by simp [R, vertReflectCLE]
      rw [hproj, hlast]
      have heq : -ζ (Fin.last m) - (-φ) (hypersurfaceHorizProj ζ) =
          -(ζ (Fin.last m) - φ (hypersurfaceHorizProj ζ)) := by simp only [Pi.neg_apply]; ring
      rw [heq, abs_neg]
      exact hmem.2
    have hb_R := (hypersurfaceDecouplingBound_iff).mp <|
      signature_cover_bucket_pos hm hN_pos τ hp hc₁ hA hδ0 hCps_pos hφ_neg
        hpinch_neg hpos_neg h𝓣 hfR hps hN_scale hsmall bucket hbucket_𝓣 hbucket_ne hbucket_idx
    rw [hypersurfaceDecouplingBound_iff]
    exact (decoupling_schwartzFreqAffine_iff R 0 (ENNReal.ofReal p) two_pos _ bucket f).mp hb_R

end SignatureSpectralReduction

end MeasureTheory
