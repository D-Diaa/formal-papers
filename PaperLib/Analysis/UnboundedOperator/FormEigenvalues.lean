/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Order.Northcott.Enumeration

/-!
# Monotone Eigenvalue Enumeration, Glazman's Lemma, and Asymptotic Inversion for Closed Forms

Spectral enumeration and variational counting theory for the self-adjoint operator
`MagneticSchrodinger.formOperator ι q` associated with a closed coercive Hermitian sesquilinear
form `q : V →L⋆[ℂ] V →L[ℂ] ℂ` and a compact injective dense-range embedding `ι : V →L[ℂ] H` into an
infinite-dimensional complex Hilbert space `H`:

1. **Eigenvalue counting function**: `MagneticSchrodinger.eigenvalueCount`.
2. **Monotone eigenbasis enumeration**:
   `MagneticSchrodinger.exists_monotone_eigenbasis_formOperator` constructs a Hilbert basis
   `e : HilbertBasis ℕ ℂ H`, form-domain preimages `v : ℕ → V`, and monotone eigenvalues
   `E : ℕ → ℝ` diverging to `+∞`.
3. **Spectral form expansion**: `MagneticSchrodinger.hasSum_form_re_of_eigenbasis` identifies
   `(q u u).re` with `∑' n, E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2`.
4. **Glazman's spectral counting lemma**: `MagneticSchrodinger.le_eigenvalueCount_of_subspace` and
   `MagneticSchrodinger.eigenvalueCount_le_of_linearMap`.
5. **Uniqueness and canonical eigenvalues**: `MagneticSchrodinger.eq_of_eigenvalueCount_eq` and
   `MagneticSchrodinger.formEigenvalue` with its full API.
6. **Counting-to-eigenvalue asymptotic inversion**:
   `MagneticSchrodinger.isEquivalent_of_tendsto_eigenvalueCount_div_rpow`.
7. **Concrete witnesses**: `MagneticSchrodinger.eigenvalueCount_nat_succ` and
   `MagneticSchrodinger.isEquivalent_rpow_witness`.

All results depend only on standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace MagneticSchrodinger

/-! ### Eigenvalue Counting Function -/

section Counting

/-- Number of indices `n : ℕ` where the real sequence `E` is strictly below `Λ`. -/
@[expose] def eigenvalueCount (E : ℕ → ℝ) (Λ : ℝ) : ℕ :=
  {n : ℕ | E n < Λ}.ncard

/-- Unfolding lemma for `eigenvalueCount`. -/
theorem eigenvalueCount_def (E : ℕ → ℝ) (Λ : ℝ) :
    eigenvalueCount E Λ = {n : ℕ | E n < Λ}.ncard :=
  rfl

private theorem finite_setOf_lt_of_tendsto_atTop {E : ℕ → ℝ} (hE_top : Tendsto E atTop atTop)
    (Λ : ℝ) : {n : ℕ | E n < Λ}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE_top.eventually_ge_atTop Λ)
  exact (Set.finite_Iio N).subset fun n hn ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hn (hN n hge)

private theorem setOf_lt_eq_Iio_eigenvalueCount {E : ℕ → ℝ} (hE_mono : Monotone E)
    (hE_top : Tendsto E atTop atTop) (Λ : ℝ) :
    {n : ℕ | E n < Λ} = Set.Iio (eigenvalueCount E Λ) := by
  have hfin := finite_setOf_lt_of_tendsto_atTop hE_top Λ
  ext n
  rw [Set.mem_Iio, eigenvalueCount_def]
  constructor
  · intro hn
    have hsub : Set.Iic n ⊆ {m : ℕ | E m < Λ} := fun m hm ↦ lt_of_le_of_lt (hE_mono hm) hn
    have hcard := Set.ncard_le_ncard hsub hfin
    have hIic : (Set.Iic n).ncard = n + 1 := by
      rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    omega
  · intro hn
    by_contra hnot
    have hsub : {m : ℕ | E m < Λ} ⊆ Set.Iio n := fun m hm ↦
      lt_of_not_ge fun hge ↦ hnot (lt_of_le_of_lt (hE_mono hge) hm)
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio n)
    have hIio : (Set.Iio n).ncard = n := by
      rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    omega

private theorem lt_eigenvalueCount_iff {E : ℕ → ℝ} (hE_mono : Monotone E)
    (hE_top : Tendsto E atTop atTop) {n : ℕ} {Λ : ℝ} :
    n < eigenvalueCount E Λ ↔ E n < Λ := by
  have h := congrArg (n ∈ ·) (setOf_lt_eq_Iio_eigenvalueCount hE_mono hE_top Λ)
  simpa using h.symm

private theorem eigenvalueCount_le_iff {E : ℕ → ℝ} (hE_mono : Monotone E)
    (hE_top : Tendsto E atTop atTop) {n : ℕ} {Λ : ℝ} :
    eigenvalueCount E Λ ≤ n ↔ Λ ≤ E n := by
  rw [← not_lt, ← not_lt, lt_eigenvalueCount_iff hE_mono hE_top]

/-- Two monotone real sequences diverging to `+∞` with identical strict counting functions
are equal. -/
theorem eq_of_eigenvalueCount_eq {E₁ E₂ : ℕ → ℝ}
    (h₁_mono : Monotone E₁) (h₁_top : Tendsto E₁ atTop atTop)
    (h₂_mono : Monotone E₂) (h₂_top : Tendsto E₂ atTop atTop)
    (hcount : ∀ Λ : ℝ, eigenvalueCount E₁ Λ = eigenvalueCount E₂ Λ) :
    E₁ = E₂ := by
  funext n
  have hlt : ∀ Λ : ℝ, E₁ n < Λ ↔ E₂ n < Λ := fun Λ ↦ by
    rw [← lt_eigenvalueCount_iff h₁_mono h₁_top, hcount Λ,
      lt_eigenvalueCount_iff h₂_mono h₂_top]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl (E₂ n) ((hlt (E₂ n)).mp h)
  · exact lt_irrefl (E₁ n) ((hlt (E₁ n)).mpr h)

end Counting

/-! ### Monotone Eigenbasis Enumeration -/

section Eigenbasis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem exists_lowerBound_of_isSesqCoercive {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H) (hι_dense : DenseRange ι) (hq_coer : q.IsSesqCoercive) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖ι v‖ ^ 2 ≤ (q v v).re := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hH inferInstance
  obtain ⟨v₀, hv₀⟩ := exists_map_ne_zero_of_denseRange hι_dense
  have hι_pos : 0 < ‖ι‖ := by
    by_contra hle
    have h0 : ‖ι‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg ι)
    have hι0 : ι = 0 := norm_eq_zero.mp h0
    exact hv₀ (by simp [hι0])
  obtain ⟨α, hα, hqα⟩ := ContinuousLinearMap.isSesqCoercive_iff.mp hq_coer
  refine ⟨α / ‖ι‖ ^ 2, by positivity, fun v ↦ ?_⟩
  have h1 : ‖ι v‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm v) 2
  have h2 : α / ‖ι‖ ^ 2 * ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2 := by
    have hι2 : 0 < ‖ι‖ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hι2]
    nlinarith
  exact h2.trans (hqα v)

omit [CompleteSpace H] in
private theorem infinite_of_hilbertBasis_not_finiteDimensional {κ : Type*}
    (hH : ¬ FiniteDimensional ℂ H) (b : HilbertBasis κ ℂ H) : Infinite κ := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have : Fintype κ := Fintype.ofFinite κ
  let T : H →ₗ[ℂ] (κ → ℂ) :=
    { toFun := fun x k ↦ b.repr x k
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun a x ↦ by ext k; simp }
  have hT_inj : Function.Injective T := fun x y hxy ↦ b.repr.injective <| by
    ext k
    exact congrFun hxy k
  exact hH (FiniteDimensional.of_injective T hT_inj)

omit [CompleteSpace H] in
private theorem finite_setOf_le_of_compact_formInv {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {κ : Type*} (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hι_comp : IsCompactOperator ι) (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    (hq_coer : q.IsSesqCoercive) {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis κ ℂ H) {lam : κ → ℝ} (hlam_lb : ∀ k, c ≤ lam k)
    (hb : ∀ k, ∃ hk : b k ∈ (formOperator ι q hι_inj hι_dense).domain,
      formOperator ι q hι_inj hι_dense ⟨b k, hk⟩ = (lam k : ℂ) • b k) (Λ : ℝ) :
    {k : κ | lam k ≤ Λ}.Finite := by
  by_contra hinf
  have hΛ : c ≤ Λ := by
    obtain ⟨k₀, hk₀⟩ := Set.Infinite.nonempty hinf
    exact (hlam_lb k₀).trans hk₀
  have hΛ_pos : 0 < Λ := hc.trans_le hΛ
  have : Infinite {k : κ | lam k ≤ Λ} := Set.Infinite.to_subtype hinf
  let f : ℕ → κ := fun n ↦ (Infinite.natEmbedding {k : κ | lam k ≤ Λ} n).1
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (Infinite.natEmbedding _).injective
  have hf_le : ∀ n, lam (f n) ≤ Λ := fun n ↦ (Infinite.natEmbedding {k : κ | lam k ≤ Λ} n).2
  let R : H →L[ℂ] H := formInv ι q hq_herm hq_coer
  have hRb : ∀ k : κ, R (b k) = ((lam k)⁻¹ : ℂ) • b k := fun k ↦ by
    obtain ⟨hk, hAk⟩ := hb k
    have h1 := formInv_formOperator hq_herm hq_coer hι_inj hι_dense ⟨b k, hk⟩
    rw [hAk, map_smul] at h1
    have hne : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hc.trans_le (hlam_lb k)))
    have h2 := congrArg (((lam k : ℂ)⁻¹) • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
    exact h2
  have hcomp : IsCompact (closure (R '' Metric.closedBall (0 : H) 1)) :=
    (isCompactOperator_formInv hι_comp hq_herm hq_coer).isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, R (b (f n)) ∈ closure (R '' Metric.closedBall (0 : H) 1) := fun n ↦
    subset_closure ⟨b (f n), by simp [b.orthonormal.1 (f n)], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  have h_cauchy := hφ_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at h_cauchy
  obtain ⟨N, hN⟩ := h_cauchy (Λ⁻¹) (inv_pos.mpr hΛ_pos)
  have hdist : dist (R (b (f (φ N)))) (R (b (f (φ (N + 1))))) < Λ⁻¹ :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne_idx : f (φ N) ≠ f (φ (N + 1)) :=
    fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self N) (hφ_mono.injective (hf_inj h))
  have horth : ⟪b (f (φ N)), b (f (φ (N + 1)))⟫_ℂ = 0 :=
    b.orthonormal.2 hne_idx
  have hnorm_sq : ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 =
      ((lam (f (φ N)))⁻¹) ^ 2 + ((lam (f (φ (N + 1))))⁻¹) ^ 2 := by
    rw [hRb, hRb, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h1 : ⟪((lam (f (φ N)))⁻¹ : ℂ) • b (f (φ N)) -
          ((lam (f (φ (N + 1))))⁻¹ : ℂ) • b (f (φ (N + 1))),
        ((lam (f (φ N)))⁻¹ : ℂ) • b (f (φ N)) -
          ((lam (f (φ (N + 1))))⁻¹ : ℂ) • b (f (φ (N + 1)))⟫_ℂ =
        (((lam (f (φ N)))⁻¹) ^ 2 + ((lam (f (φ (N + 1))))⁻¹) ^ 2 : ℝ) := by
      have horth' : ⟪b (f (φ (N + 1))), b (f (φ N))⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      have hself1 : ⟪b (f (φ N)), b (f (φ N))⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp
      have hself2 : ⟪b (f (φ (N + 1))), b (f (φ (N + 1)))⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        horth, horth', hself1, hself2, map_inv₀, Complex.conj_ofReal, mul_zero, mul_one,
        sub_zero, zero_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_inv]
      ring
    rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
  have hge1 : Λ⁻¹ ≤ (lam (f (φ N)))⁻¹ :=
    inv_anti₀ (hc.trans_le (hlam_lb _)) (hf_le _)
  have hge2 : Λ⁻¹ ≤ (lam (f (φ (N + 1))))⁻¹ :=
    inv_anti₀ (hc.trans_le (hlam_lb _)) (hf_le _)
  have hsq_ge : (Λ⁻¹) ^ 2 ≤ ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : (Λ⁻¹) ^ 2 ≤ ((lam (f (φ N)))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge1 2
    have h2 : 0 ≤ ((lam (f (φ (N + 1))))⁻¹) ^ 2 := sq_nonneg _
    linarith
  have hdist_ge : Λ⁻¹ ≤ dist (R (b (f (φ N)))) (R (b (f (φ (N + 1))))) := by
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  exact not_lt_of_ge hdist_ge hdist

/-- **Monotone eigenbasis enumeration for a closed coercive form with compact embedding.**
The self-adjoint operator `formOperator ι q` on an infinite-dimensional Hilbert space `H`
admits a Hilbert basis `e : HilbertBasis ℕ ℂ H` with form-domain preimages `v : ℕ → V` and
nondecreasing eigenvalues `E : ℕ → ℝ` bounded below by `c` and diverging to `+∞`. -/
theorem exists_monotone_eigenbasis_formOperator
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {c : ℝ} (hc : 0 < c) (hq_lb : ∀ v : V, c * ‖ι v‖ ^ 2 ≤ (q v v).re) :
    ∃ (e : HilbertBasis ℕ ℂ H) (v : ℕ → V) (E : ℕ → ℝ),
      Monotone E ∧
      (∀ n, c ≤ E n) ∧
      Tendsto E atTop atTop ∧
      (∀ n, ι (v n) = e n) ∧
      (∀ n, ∃ h : e n ∈ (formOperator ι q hι_inj hι_dense).domain,
        formOperator ι q hι_inj hι_dense ⟨e n, h⟩ = (E n : ℂ) • e n) ∧
      (∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ) := by
  have hq_nonneg : ∀ u : V, 0 ≤ (q u u).re := fun u ↦
    le_trans (mul_nonneg hc.le (sq_nonneg _)) (hq_lb u)
  have hq_shift : ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ (q u u).re + ‖ι u‖ ^ 2 := by
    obtain ⟨α, hα, hqα⟩ := ContinuousLinearMap.isSesqCoercive_iff.mp hq_coer
    exact ⟨α, hα, fun u ↦ le_trans (hqα u) (le_add_of_nonneg_right (sq_nonneg _))⟩
  have hA_sa := isSelfAdjoint_formOperator hι_inj hι_dense hq_herm hq_nonneg hq_shift
  have hA_comp := hasCompactResolvent_formOperator hι_inj hι_dense hι_comp hq_herm hq_nonneg
    hq_shift
  obtain ⟨κ, b, lam, hb⟩ := hA_sa.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    hA_comp
  have : Infinite κ := infinite_of_hilbertBasis_not_finiteDimensional hH b
  have hlam_lb : ∀ k, c ≤ lam k := fun k ↦ by
    obtain ⟨hk, hAk⟩ := hb k
    obtain ⟨x, hx_map, hx_form⟩ := exists_preimage_formOperator hι_inj hι_dense ⟨b k, hk⟩
    have hqxx : (q x x).re = lam k := by
      have h1 := hx_form x
      rw [hx_map, hAk, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1] at h1
      simpa using congrArg Complex.re h1
    have h2 := hq_lb x
    rw [hx_map, b.orthonormal.1, one_pow, mul_one, hqxx] at h2
    exact h2
  have hfin : ∀ Λ : ℝ, {k : κ | lam k ≤ Λ}.Finite :=
    finite_setOf_le_of_compact_formInv hι_inj hι_dense hι_comp hq_herm hq_coer hc b hlam_lb hb
  obtain ⟨σ, hσ_mono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le lam hfin
  have hσ_top : Tendsto (lam ∘ σ) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin σ.injective
  let e : HilbertBasis ℕ ℂ H := HilbertBasis.mk (b.orthonormal.comp σ σ.injective)
    (by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge)
  let E : ℕ → ℝ := lam ∘ σ
  let v : ℕ → V := fun n ↦ formInvV ι q hq_herm hq_coer ((E n : ℂ) • e n)
  have he_eq : ∀ n, e n = b (σ n) := fun n ↦ by simp [e]
  have heig : ∀ n, ∃ h : e n ∈ (formOperator ι q hι_inj hι_dense).domain,
      formOperator ι q hι_inj hι_dense ⟨e n, h⟩ = (E n : ℂ) • e n := fun n ↦ by
    simpa [he_eq n, E] using hb (σ n)
  refine ⟨e, v, E, hσ_mono, fun n ↦ hlam_lb (σ n), hσ_top, ?_, heig, ?_⟩
  · intro n
    obtain ⟨hn, hAn⟩ := heig n
    have h1 := formInv_formOperator hq_herm hq_coer hι_inj hι_dense ⟨e n, hn⟩
    rw [hAn, formInv_apply] at h1
    exact h1
  · intro n u
    rw [apply_formInvV, inner_smul_right]

end Eigenbasis

/-! ### Spectral Form Expansion -/

section FormExpansion

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem form_sum_eigenvectors {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hv_map : ∀ n, ι (v n) = e n) (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    q (∑ n ∈ s, c n • v n) (∑ n ∈ s, c n • v n) =
      ∑ n ∈ s, ((E n * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
  have hq1 : q (∑ n ∈ s, c n • v n) = ∑ m ∈ s, q (c m • v m) := map_sum q _ s
  rw [hq1, sum_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_smulₛₗ, smul_apply, map_sum, Finset.smul_sum]
  have hterm : ∀ n ∈ s,
      conj (c m) * q (v m) (c n • v n) = if n = m then ((E m * ‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro n _
    rw [map_smul, smul_eq_mul, hv_form, hv_map]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1]
      have hcc : conj (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      simp only [RCLike.ofReal_one, one_pow, mul_one]
      calc conj (c n) * (c n * (E n : ℂ))
          = (E n : ℂ) * (conj (c n) * c n) := by ring
        _ = (E n : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
        _ = ((E n * ‖c n‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm), e.orthonormal.2 (Ne.symm hnm),
        mul_zero, mul_zero, mul_zero]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s m]
  simp only [hm, ↓reduceIte]

private theorem form_sub_partialSum_re {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hv_map : ∀ n, ι (v n) = e n) (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ)
    (u : V) (s : Finset ℕ) :
    (q (u - ∑ n ∈ s, ⟪e n, ι u⟫_ℂ • v n) (u - ∑ n ∈ s, ⟪e n, ι u⟫_ℂ • v n)).re =
      (q u u).re - ∑ n ∈ s, E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 := by
  set uS : V := ∑ n ∈ s, ⟪e n, ι u⟫_ℂ • v n
  have hcross : q u uS = ∑ n ∈ s, ((E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, hv_form]
    have hcc : ⟪e n, ι u⟫_ℂ * ⟪ι u, e n⟫_ℂ = ((‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (ι u) (e n), mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    calc ⟪e n, ι u⟫_ℂ * ((E n : ℂ) * ⟪ι u, e n⟫_ℂ)
        = (E n : ℂ) * (⟪e n, ι u⟫_ℂ * ⟪ι u, e n⟫_ℂ) := by ring
      _ = (E n : ℂ) * ((‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
      _ = ((E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
  have hcross' : q uS u = ∑ n ∈ s, ((E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hq_herm, hcross, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Complex.conj_ofReal _
  have hself : q uS uS = ∑ n ∈ s, ((E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    form_sum_eigenvectors hv_map hv_form s (fun n ↦ ⟪e n, ι u⟫_ℂ)
  have hexp : q (u - uS) (u - uS) = q u u - ∑ n ∈ s, ((E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [map_sub, sub_apply, hcross, hcross', hself]
    ring
  rw [hexp, Complex.sub_re, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- **Spectral expansion of a closed coercive sesquilinear form.**
For every `u : V`, the real quadratic form `(q u u).re` equals the absolutely convergent series
`∑' n, E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2`. -/
theorem hasSum_form_re_of_eigenbasis [CompleteSpace V]
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hE_pos : ∀ n, 0 < E n) (hv_map : ∀ n, ι (v n) = e n)
    (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ) (u : V) :
    HasSum (fun n : ℕ ↦ E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2) (q u u).re := by
  obtain ⟨α, hα, hqα⟩ := ContinuousLinearMap.isSesqCoercive_iff.mp hq_coer
  have hq_nonneg : ∀ w : V, 0 ≤ (q w w).re := fun w ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (hqα w)
  let f : ℕ → ℝ := fun n ↦ E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (hE_pos n).le (sq_nonneg _)
  have hsumm : Summable f := by
    refine summable_of_sum_le (c := (q u u).re) hf_nonneg fun s ↦ ?_
    have hdiff := form_sub_partialSum_re hq_herm hv_map hv_form u s
    have h0 := hq_nonneg (u - ∑ n ∈ s, ⟪e n, ι u⟫_ℂ • v n)
    linarith
  let uN : ℕ → V := fun N ↦ ∑ n ∈ Finset.range N, ⟪e n, ι u⟫_ℂ • v n
  have h_cauchy : CauchySeq uN := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsum_cauchy := hsumm.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hsum_cauchy
    obtain ⟨N₀, hN₀⟩ := hsum_cauchy (α * ε ^ 2) (by positivity)
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    wlog hMN : M ≤ N generalizing M N
    · rw [dist_comm]
      exact this N hN M hM (le_of_not_ge hMN)
    have hsub : uN N - uN M = ∑ n ∈ Finset.Ico M N, ⟪e n, ι u⟫_ℂ • v n := by
      simp only [uN]
      rw [← Finset.sum_range_add_sum_Ico _ hMN]
      abel
    have hq_diff : (q (uN N - uN M) (uN N - uN M)).re = ∑ n ∈ Finset.Ico M N, f n := by
      rw [hsub, form_sum_eigenvectors hv_map hv_form, Complex.re_sum]
      simp only [Complex.ofReal_re, f]
    have hsum_diff : ∑ n ∈ Finset.Ico M N, f n < α * ε ^ 2 := by
      have h1 := hN₀ N hN M hM
      rw [Real.dist_eq] at h1
      have h2 : ∑ n ∈ Finset.range N, f n - ∑ n ∈ Finset.range M, f n =
          ∑ n ∈ Finset.Ico M N, f n := by
        rw [← Finset.sum_range_add_sum_Ico f hMN]
        ring
      rw [h2, abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ hf_nonneg n)] at h1
      exact h1
    have hnorm_sq : α * ‖uN N - uN M‖ ^ 2 < α * ε ^ 2 :=
      lt_of_le_of_lt (hq_diff ▸ hqα (uN N - uN M)) hsum_diff
    have hnorm : ‖uN N - uN M‖ < ε := by
      have hsq : ‖uN N - uN M‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hnorm_sq hα.le
      nlinarith [norm_nonneg (uN N - uN M)]
    rwa [dist_eq_norm, norm_sub_rev]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hι_tend1 : Tendsto (fun N ↦ ι (uN N)) atTop (𝓝 (ι u_lim)) :=
    (ι.continuous.tendsto u_lim).comp hu_lim
  have hι_tend2 : Tendsto (fun N ↦ ι (uN N)) atTop (𝓝 (ι u)) := by
    have hrep : HasSum (fun n ↦ ⟪e n, ι u⟫_ℂ • e n) (ι u) := by
      simpa only [e.repr_apply_apply] using e.hasSum_repr (ι u)
    have heq : (fun N ↦ ι (uN N)) = fun N ↦ ∑ n ∈ Finset.range N, ⟪e n, ι u⟫_ℂ • e n := by
      funext N
      simp only [uN, map_sum, map_smul, hv_map]
    rw [heq]
    exact hrep.tendsto_sum_nat
  have hu_eq : u_lim = u := hι_inj (tendsto_nhds_unique hι_tend1 hι_tend2)
  rw [hu_eq] at hu_lim
  have hq_cont : Continuous (fun w : V ↦ (q w w).re) :=
    Complex.continuous_re.comp (q.continuous.clm_apply continuous_id)
  have hq_tend : Tendsto (fun N ↦ (q (uN N) (uN N)).re) atTop (𝓝 (q u u).re) :=
    (hq_cont.tendsto u).comp hu_lim
  have hsum_eq : (fun N ↦ (q (uN N) (uN N)).re) = fun N ↦ ∑ n ∈ Finset.range N, f n := by
    funext N
    rw [form_sum_eigenvectors hv_map hv_form, Complex.re_sum]
    simp only [Complex.ofReal_re, f]
  rw [hsum_eq] at hq_tend
  have hval : ∑' n, f n = (q u u).re :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hq_tend
  exact hval ▸ hsumm.hasSum

end FormExpansion

/-! ### Glazman's Spectral Counting Lemma -/

section Glazman

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Glazman's spectral counting lemma (lower bound).**
If `W ⊆ V` is a finite-dimensional subspace on which `(q u u).re < Λ * ‖ι u‖ ^ 2` for all
nonzero `u ∈ W`, then `dim W ≤ eigenvalueCount E Λ`. -/
theorem le_eigenvalueCount_of_subspace [CompleteSpace V]
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hE_pos : ∀ n, 0 < E n) (hE_top : Tendsto E atTop atTop)
    (hv_map : ∀ n, ι (v n) = e n) (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ)
    {Λ : ℝ} (W : Submodule ℂ V)
    (hW : ∀ u ∈ W, u ≠ 0 → (q u u).re < Λ * ‖ι u‖ ^ 2) :
    Module.finrank ℂ W ≤ eigenvalueCount E Λ := by
  have hfin := finite_setOf_lt_of_tendsto_atTop hE_top Λ
  set S : Finset ℕ := hfin.toFinset
  have hcount : eigenvalueCount E Λ = S.card := by
    rw [eigenvalueCount_def, Set.ncard_eq_toFinset_card _ hfin]
  rw [hcount]
  by_contra hlt
  push Not at hlt
  let T : W →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u k ↦ ⟪e k.1, ι u.1⟫_ℂ
      map_add' := fun x y ↦ by ext k; simp [inner_add_right]
      map_smul' := fun a x ↦ by ext k; simp [inner_smul_right] }
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    exact not_lt_of_ge hle hlt
  have hker : ∃ u : W, u ≠ 0 ∧ T u = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    intro x y hxy
    have hsub : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_contra hne
    exact hall (x - y) (sub_ne_zero.mpr hne) hsub
  obtain ⟨⟨u, huW⟩, hu0_sub, hTu⟩ := hker
  have hu0 : u ≠ 0 := fun h ↦ hu0_sub (Subtype.ext h)
  have horth : ∀ n, E n < Λ → ⟪e n, ι u⟫_ℂ = 0 := fun n hn ↦ by
    have hnS : n ∈ S := (Set.Finite.mem_toFinset hfin).mpr hn
    exact congrFun hTu ⟨n, hnS⟩
  have hparseval : HasSum (fun n : ℕ ↦ ‖⟪e n, ι u⟫_ℂ‖ ^ 2) (‖ι u‖ ^ 2) := by
    have h1 := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner (ι u) (ι u))
    have hterm : (fun n : ℕ ↦ Complex.reCLM (⟪ι u, e n⟫_ℂ * ⟪e n, ι u⟫_ℂ)) =
        fun n : ℕ ↦ ‖⟪e n, ι u⟫_ℂ‖ ^ 2 := by
      funext n
      rw [Complex.reCLM_apply, ← inner_conj_symm (ι u) (e n), Complex.conj_mul']
      norm_cast
    have hval : Complex.reCLM ⟪ι u, ι u⟫_ℂ = ‖ι u‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rwa [hterm, hval] at h1
  have hqsum := hasSum_form_re_of_eigenbasis hι_inj hq_herm hq_coer hE_pos hv_map hv_form u
  have hterm_le : ∀ n : ℕ, Λ * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 ≤ E n * ‖⟪e n, ι u⟫_ℂ‖ ^ 2 := fun n ↦ by
    by_cases hn : E n < Λ
    · simp [horth n hn]
    · exact mul_le_mul_of_nonneg_right (le_of_not_gt hn) (sq_nonneg _)
  have hle : Λ * ‖ι u‖ ^ 2 ≤ (q u u).re :=
    hasSum_le hterm_le (hparseval.mul_left Λ) hqsum
  exact not_lt_of_ge hle (hW u huW hu0)

/-- **Glazman's spectral counting lemma (upper bound).**
If `L : V →ₗ[ℂ] (Fin M → ℂ)` is a finite-codimension constraint such that
`Λ * ‖ι u‖ ^ 2 ≤ (q u u).re` on `ker L`, then `eigenvalueCount E Λ ≤ M`. -/
theorem eigenvalueCount_le_of_linearMap
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hE_top : Tendsto E atTop atTop)
    (hv_map : ∀ n, ι (v n) = e n) (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ)
    {Λ : ℝ} {M : ℕ} (L : V →ₗ[ℂ] (Fin M → ℂ))
    (hL : ∀ u ∈ LinearMap.ker L, Λ * ‖ι u‖ ^ 2 ≤ (q u u).re) :
    eigenvalueCount E Λ ≤ M := by
  have hfin := finite_setOf_lt_of_tendsto_atTop hE_top Λ
  set S : Finset ℕ := hfin.toFinset
  have hcount : eigenvalueCount E Λ = S.card := by
    rw [eigenvalueCount_def, Set.ncard_eq_toFinset_card _ hfin]
  rw [hcount]
  by_contra hlt
  push Not at hlt
  let Φ : (S → ℂ) →ₗ[ℂ] V :=
    { toFun := fun c ↦ ∑ k : S, c k • v k.1
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
        RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective (L.comp Φ) := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_fin] at hle
    exact not_lt_of_ge hle hlt
  have hker : ∃ c : S → ℂ, c ≠ 0 ∧ L (Φ c) = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    intro c₁ c₂ hc
    have hsub : L (Φ (c₁ - c₂)) = 0 := by
      change (L.comp Φ) (c₁ - c₂) = 0
      rw [map_sub, hc, sub_self]
    by_contra hne
    exact hall (c₁ - c₂) (sub_ne_zero.mpr hne) hsub
  obtain ⟨c, hc0, hLc⟩ := hker
  let c' : ℕ → ℂ := fun n ↦ if h : n ∈ S then c ⟨n, h⟩ else 0
  have hΦ_eq : Φ c = ∑ n ∈ S, c' n • v n := by
    change ∑ k : S, c k • v k.1 = ∑ n ∈ S, c' n • v n
    rw [← Finset.sum_attach S (fun n ↦ c' n • v n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [c', k.2]
  have hq_val : (q (Φ c) (Φ c)).re = ∑ k : S, E k.1 * ‖c k‖ ^ 2 := by
    rw [hΦ_eq, form_sum_eigenvectors hv_map hv_form, Complex.re_sum,
      ← Finset.sum_attach S (fun n ↦ ((((E n * ‖c' n‖ ^ 2 : ℝ) : ℂ)).re))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c', k.2, ↓reduceDIte, Complex.ofReal_re]
  have hnorm_val : ‖ι (Φ c)‖ ^ 2 = ∑ k : S, ‖c k‖ ^ 2 := by
    have hιΦ : ι (Φ c) = ∑ k : S, c k • e k.1 := by
      change ι (∑ k : S, c k • v k.1) = _
      simp only [map_sum, map_smul, hv_map]
    rw [hιΦ, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hinner : ⟪∑ k : S, c k • e k.1, ∑ k : S, c k • e k.1⟫_ℂ =
        ∑ k : S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_sum]
      have hterm : ∀ n : S, ⟪c m • e m.1, c n • e n.1⟫_ℂ =
          if n = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n ↦ by
        rw [inner_smul_left, inner_smul_right]
        by_cases hnm : n = m
        · subst hnm
          simp only [↓reduceIte]
          rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1, RCLike.ofReal_one,
            one_pow, mul_one, Complex.conj_mul', Complex.ofReal_pow]
        · have hne : m.1 ≠ n.1 := fun h ↦ hnm (Subtype.ext h.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm), e.orthonormal.2 hne, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq' Finset.univ m]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hinner, RCLike.re_to_complex, Complex.re_sum]
    simp only [Complex.ofReal_re]
  obtain ⟨k₀, hk₀⟩ : ∃ k : S, c k ≠ 0 := Function.ne_iff.mp hc0
  have hstrict : ∑ k : S, E k.1 * ‖c k‖ ^ 2 < ∑ k : S, Λ * ‖c k‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hk_lt : E k.1 < Λ := (Set.Finite.mem_toFinset hfin).mp k.2
      exact mul_le_mul_of_nonneg_right hk_lt.le (sq_nonneg _)
    · have hk₀_lt : E k₀.1 < Λ := (Set.Finite.mem_toFinset hfin).mp k₀.2
      exact mul_lt_mul_of_pos_right hk₀_lt (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
  rw [← Finset.mul_sum, ← hnorm_val, ← hq_val] at hstrict
  exact not_lt_of_ge (hL (Φ c) hLc) hstrict

end Glazman

/-! ### Canonical Eigenvalues of a Closed Form -/

section CanonicalEigenvalues

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_monotone_eigenbasis_of_coercive
    (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) :
    ∃ (e : HilbertBasis ℕ ℂ H) (v : ℕ → V) (E : ℕ → ℝ),
      Monotone E ∧
      (∀ n, 0 < E n) ∧
      Tendsto E atTop atTop ∧
      (∀ n, ι (v n) = e n) ∧
      (∀ n, ∃ h : e n ∈ (formOperator ι q hι_inj hι_dense).domain,
        formOperator ι q hι_inj hι_dense ⟨e n, h⟩ = (E n : ℂ) • e n) ∧
      (∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ) := by
  obtain ⟨c, hc, hq_lb⟩ := exists_lowerBound_of_isSesqCoercive hH hι_dense hq_coer
  obtain ⟨e, v, E, hmono, hlb, htop, hmap, heig, hform⟩ :=
    exists_monotone_eigenbasis_formOperator hH hι_inj hι_dense hι_comp hq_herm hq_coer hc hq_lb
  exact ⟨e, v, E, hmono, fun n ↦ hc.trans_le (hlb n), htop, hmap, heig, hform⟩

/-- Canonical nondecreasing sequence of eigenvalues of `formOperator ι q`, counting
multiplicity. -/
def formEigenvalue (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) : ℕ → ℝ :=
  (exists_monotone_eigenbasis_of_coercive ι q hH hι_inj hι_dense hι_comp hq_herm
    hq_coer).choose_spec.choose_spec.choose

/-- There exists a Hilbert basis of eigenfunctions realizing `formEigenvalue`. -/
theorem exists_hilbertBasis_formEigenvalue
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) :
    ∃ (e : HilbertBasis ℕ ℂ H) (v : ℕ → V),
      (∀ n, ι (v n) = e n) ∧
      (∀ n, ∃ h : e n ∈ (formOperator ι q hι_inj hι_dense).domain,
        formOperator ι q hι_inj hι_dense ⟨e n, h⟩ =
          (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer n : ℂ) • e n) ∧
      (∀ n u, q u (v n) =
        (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer n : ℂ) *
          ⟪ι u, e n⟫_ℂ) := by
  have hspec := (exists_monotone_eigenbasis_of_coercive ι q hH hι_inj hι_dense hι_comp hq_herm
    hq_coer).choose_spec.choose_spec.choose_spec
  exact ⟨_, _, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

/-- The canonical eigenvalue sequence `formEigenvalue` is monotone nondecreasing. -/
theorem monotone_formEigenvalue
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) :
    Monotone (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer) :=
  (exists_monotone_eigenbasis_of_coercive ι q hH hι_inj hι_dense hι_comp hq_herm
    hq_coer).choose_spec.choose_spec.choose_spec.1

/-- Every canonical eigenvalue of a coercive form is strictly positive. -/
theorem formEigenvalue_pos
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) (n : ℕ) :
    0 < formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer n :=
  (exists_monotone_eigenbasis_of_coercive ι q hH hι_inj hι_dense hι_comp hq_herm
    hq_coer).choose_spec.choose_spec.choose_spec.2.1 n

/-- The canonical eigenvalue sequence diverges to `+∞`. -/
theorem tendsto_formEigenvalue_atTop
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive) :
    Tendsto (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer) atTop atTop :=
  (exists_monotone_eigenbasis_of_coercive ι q hH hι_inj hι_dense hι_comp hq_herm
    hq_coer).choose_spec.choose_spec.choose_spec.2.2.1

/-- Every quadratic-form lower bound `c * ‖ι v‖ ^ 2 ≤ (q v v).re` bounds all eigenvalues from
below. -/
theorem le_formEigenvalue
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {c : ℝ} (hq_lb : ∀ v : V, c * ‖ι v‖ ^ 2 ≤ (q v v).re) (n : ℕ) :
    c ≤ formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer n := by
  obtain ⟨e, v, hv_map, _, hv_form⟩ :=
    exists_hilbertBasis_formEigenvalue hH hι_inj hι_dense hι_comp hq_herm hq_coer
  have h1 := hq_lb (v n)
  have hqvn : (q (v n) (v n)).re =
      formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer n := by
    have h2 := hv_form n (v n)
    rw [hv_map n, inner_self_eq_norm_sq_to_K, e.orthonormal.1] at h2
    simpa using congrArg Complex.re h2
  rw [hv_map n, e.orthonormal.1, one_pow, mul_one, hqvn] at h1
  exact h1

/-- Glazman lower bound specialized to `formEigenvalue`. -/
theorem le_eigenvalueCount_formEigenvalue_of_subspace
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {Λ : ℝ} (W : Submodule ℂ V)
    (hW : ∀ u ∈ W, u ≠ 0 → (q u u).re < Λ * ‖ι u‖ ^ 2) :
    Module.finrank ℂ W ≤
      eigenvalueCount (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer) Λ := by
  obtain ⟨e, v, hv_map, _, hv_form⟩ :=
    exists_hilbertBasis_formEigenvalue hH hι_inj hι_dense hι_comp hq_herm hq_coer
  exact le_eigenvalueCount_of_subspace hι_inj hq_herm hq_coer
    (formEigenvalue_pos hH hι_inj hι_dense hι_comp hq_herm hq_coer)
    (tendsto_formEigenvalue_atTop hH hι_inj hι_dense hι_comp hq_herm hq_coer)
    hv_map hv_form W hW

/-- Glazman upper bound specialized to `formEigenvalue`. -/
theorem eigenvalueCount_formEigenvalue_le_of_linearMap
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {Λ : ℝ} {M : ℕ} (L : V →ₗ[ℂ] (Fin M → ℂ))
    (hL : ∀ u ∈ LinearMap.ker L, Λ * ‖ι u‖ ^ 2 ≤ (q u u).re) :
    eigenvalueCount (formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer) Λ ≤ M := by
  obtain ⟨e, v, hv_map, _, hv_form⟩ :=
    exists_hilbertBasis_formEigenvalue hH hι_inj hι_dense hι_comp hq_herm hq_coer
  exact eigenvalueCount_le_of_linearMap
    (tendsto_formEigenvalue_atTop hH hι_inj hι_dense hι_comp hq_herm hq_coer)
    hv_map hv_form L hL

omit [CompleteSpace H] in
private theorem eigenvalueCount_le_of_two_eigenbases
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {e₁ : HilbertBasis ℕ ℂ H} {v₁ : ℕ → V} {E₁ : ℕ → ℝ}
    (hE₁_top : Tendsto E₁ atTop atTop)
    (hv₁_map : ∀ n, ι (v₁ n) = e₁ n) (hv₁_form : ∀ n u, q u (v₁ n) = (E₁ n : ℂ) * ⟪ι u, e₁ n⟫_ℂ)
    {e₂ : HilbertBasis ℕ ℂ H} {v₂ : ℕ → V} {E₂ : ℕ → ℝ}
    (hE₂_pos : ∀ n, 0 < E₂ n) (hE₂_top : Tendsto E₂ atTop atTop)
    (hv₂_map : ∀ n, ι (v₂ n) = e₂ n) (hv₂_form : ∀ n u, q u (v₂ n) = (E₂ n : ℂ) * ⟪ι u, e₂ n⟫_ℂ)
    (Λ : ℝ) :
    eigenvalueCount E₁ Λ ≤ eigenvalueCount E₂ Λ := by
  have hfin := finite_setOf_lt_of_tendsto_atTop hE₁_top Λ
  set S : Finset ℕ := hfin.toFinset
  let Φ : (S → ℂ) →ₗ[ℂ] V :=
    { toFun := fun c ↦ ∑ k : S, c k • v₁ k.1
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
        RingHom.id_apply] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext k
    have h1 : ⟪e₁ k.1, ι (Φ c)⟫_ℂ = 0 := by rw [hc, map_zero, inner_zero_right]
    have h2 : ⟪e₁ k.1, ι (Φ c)⟫_ℂ = c k := by
      change ⟪e₁ k.1, ι (∑ m : S, c m • v₁ m.1)⟫_ℂ = c k
      simp only [map_sum, map_smul, hv₁_map, inner_sum, inner_smul_right]
      have hterm : ∀ m : S, c m * ⟪e₁ k.1, e₁ m.1⟫_ℂ = if m = k then c k else 0 := fun m ↦ by
        by_cases hmk : m = k
        · subst hmk
          simp only [↓reduceIte]
          rw [inner_self_eq_norm_sq_to_K, e₁.orthonormal.1]
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk),
            e₁.orthonormal.2 (fun h ↦ hmk (Subtype.ext h.symm)), mul_zero]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq' Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte]
    exact h2.symm.trans h1
  let W : Submodule ℂ V := LinearMap.range Φ
  have hfinW : Module.finrank ℂ W = S.card := by
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ hΦ_inj)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    exact h1.symm
  have hW : ∀ u ∈ W, u ≠ 0 → (q u u).re < Λ * ‖ι u‖ ^ 2 := by
    rintro u ⟨c, rfl⟩ hu0
    have hc0 : c ≠ 0 := fun h ↦ hu0 (by simp [h])
    let c' : ℕ → ℂ := fun n ↦ if h : n ∈ S then c ⟨n, h⟩ else 0
    have hΦ_eq : Φ c = ∑ n ∈ S, c' n • v₁ n := by
      change ∑ k : S, c k • v₁ k.1 = ∑ n ∈ S, c' n • v₁ n
      rw [← Finset.sum_attach S (fun n ↦ c' n • v₁ n)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [c', k.2]
    have hq_val : (q (Φ c) (Φ c)).re = ∑ k : S, E₁ k.1 * ‖c k‖ ^ 2 := by
      rw [hΦ_eq, form_sum_eigenvectors hv₁_map hv₁_form, Complex.re_sum,
        ← Finset.sum_attach S (fun n ↦ ((((E₁ n * ‖c' n‖ ^ 2 : ℝ) : ℂ)).re))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [c', k.2, ↓reduceDIte, Complex.ofReal_re]
    have hnorm_val : ‖ι (Φ c)‖ ^ 2 = ∑ k : S, ‖c k‖ ^ 2 := by
      have hιΦ : ι (Φ c) = ∑ k : S, c k • e₁ k.1 := by
        change ι (∑ k : S, c k • v₁ k.1) = _
        simp only [map_sum, map_smul, hv₁_map]
      rw [hιΦ, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hinner : ⟪∑ k : S, c k • e₁ k.1, ∑ k : S, c k • e₁ k.1⟫_ℂ =
          ∑ k : S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_sum]
        have hterm : ∀ n : S, ⟪c m • e₁ m.1, c n • e₁ n.1⟫_ℂ =
            if n = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n ↦ by
          rw [inner_smul_left, inner_smul_right]
          by_cases hnm : n = m
          · subst hnm
            simp only [↓reduceIte]
            rw [inner_self_eq_norm_sq_to_K, e₁.orthonormal.1, RCLike.ofReal_one,
              one_pow, mul_one, Complex.conj_mul', Complex.ofReal_pow]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
              e₁.orthonormal.2 (fun h ↦ hnm (Subtype.ext h.symm)), mul_zero, mul_zero]
        rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq' Finset.univ m]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hinner, RCLike.re_to_complex, Complex.re_sum]
      simp only [Complex.ofReal_re]
    obtain ⟨k₀, hk₀⟩ : ∃ k : S, c k ≠ 0 := Function.ne_iff.mp hc0
    have hstrict : ∑ k : S, E₁ k.1 * ‖c k‖ ^ 2 < ∑ k : S, Λ * ‖c k‖ ^ 2 := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · exact mul_le_mul_of_nonneg_right ((Set.Finite.mem_toFinset hfin).mp k.2).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right ((Set.Finite.mem_toFinset hfin).mp k₀.2)
          (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
    rw [hq_val, hnorm_val, Finset.mul_sum]
    exact hstrict
  have hcount1 : eigenvalueCount E₁ Λ = S.card := by
    rw [eigenvalueCount_def, Set.ncard_eq_toFinset_card _ hfin]
  rw [hcount1, ← hfinW]
  exact le_eigenvalueCount_of_subspace hι_inj hq_herm hq_coer hE₂_pos hE₂_top hv₂_map hv₂_form
    W hW

/-- **Uniqueness of the monotone eigenvalue sequence.**
Any monotone eigenbasis enumeration of `formOperator ι q` produces the canonical sequence
`formEigenvalue`. -/
theorem formEigenvalue_eq_of_monotone_eigenbasis
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hH : ¬ FiniteDimensional ℂ H)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hι_comp : IsCompactOperator ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) (hq_coer : q.IsSesqCoercive)
    {e : HilbertBasis ℕ ℂ H} {v : ℕ → V} {E : ℕ → ℝ}
    (hE_mono : Monotone E) (hE_pos : ∀ n, 0 < E n) (hE_top : Tendsto E atTop atTop)
    (hv_map : ∀ n, ι (v n) = e n) (hv_form : ∀ n u, q u (v n) = (E n : ℂ) * ⟪ι u, e n⟫_ℂ) :
    formEigenvalue ι q hH hι_inj hι_dense hι_comp hq_herm hq_coer = E := by
  obtain ⟨e₀, v₀, hv₀_map, _, hv₀_form⟩ :=
    exists_hilbertBasis_formEigenvalue hH hι_inj hι_dense hι_comp hq_herm hq_coer
  refine eq_of_eigenvalueCount_eq
    (monotone_formEigenvalue hH hι_inj hι_dense hι_comp hq_herm hq_coer)
    (tendsto_formEigenvalue_atTop hH hι_inj hι_dense hι_comp hq_herm hq_coer)
    hE_mono hE_top fun Λ ↦ le_antisymm ?_ ?_
  · exact eigenvalueCount_le_of_two_eigenbases hι_inj hq_herm hq_coer
      (tendsto_formEigenvalue_atTop hH hι_inj hι_dense hι_comp hq_herm hq_coer)
      hv₀_map hv₀_form hE_pos hE_top hv_map hv_form Λ
  · exact eigenvalueCount_le_of_two_eigenbases hι_inj hq_herm hq_coer
      hE_top hv_map hv_form
      (formEigenvalue_pos hH hι_inj hι_dense hι_comp hq_herm hq_coer)
      (tendsto_formEigenvalue_atTop hH hι_inj hι_dense hι_comp hq_herm hq_coer)
      hv₀_map hv₀_form Λ

end CanonicalEigenvalues

/-! ### Counting-to-Eigenvalue Asymptotic Inversion -/

section Asymptotics

/-- **Counting-to-eigenvalue asymptotic inversion.**
If a monotone diverging sequence `E : ℕ → ℝ` satisfies `N(Λ) / Λ ^ r → C` with `r, C > 0`,
then `E n ~ C ^ (-r⁻¹) * n ^ r⁻¹` as `n → ∞`. -/
theorem isEquivalent_of_tendsto_eigenvalueCount_div_rpow {E : ℕ → ℝ}
    (hE_mono : Monotone E) (hE_top : Tendsto E atTop atTop)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hN : Tendsto (fun Λ : ℝ ↦ (eigenvalueCount E Λ : ℝ) / Λ ^ r) atTop (𝓝 C)) :
    Asymptotics.IsEquivalent atTop E (fun n : ℕ ↦ C ^ (-r⁻¹) * (n : ℝ) ^ r⁻¹) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (E n) ^ r) atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_pow : Tendsto (fun δ : ℝ ↦ C * (1 + δ) ^ r) (𝓝 0) (𝓝 C) := by
      have h1 : ContinuousAt (fun δ : ℝ ↦ C * (1 + δ) ^ r) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by norm_num)))
      simpa using h1.tendsto
    have h_ev_δ : ∀ᶠ δ in 𝓝 (0 : ℝ), C * (1 + δ) ^ r < C + ε / 2 :=
      hcont_pow.eventually (gt_mem_nhds (by linarith))
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp h_ev_δ
    set δ : ℝ := ρ / 2
    have hδ_pos : 0 < δ := half_pos hρ_pos
    have hδ_lt : C * (1 + δ) ^ r < C + ε / 2 := hρ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hρ_pos)
    have h1 : ∀ᶠ n : ℕ in atTop, 0 < E n := hE_top.eventually_gt_atTop 0
    have h2 : ∀ᶠ n : ℕ in atTop,
        C - ε < (eigenvalueCount E (E n) : ℝ) / (E n) ^ r :=
      (hN.comp hE_top).eventually (lt_mem_nhds (by linarith))
    have h3 : ∀ᶠ n : ℕ in atTop,
        (eigenvalueCount E ((1 + δ) * E n) : ℝ) / ((1 + δ) * E n) ^ r * (1 + δ) ^ r <
          C + ε := by
      have hscale : Tendsto (fun n : ℕ ↦ (1 + δ) * E n) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) hE_top
      have hlim : Tendsto
          (fun n : ℕ ↦ (eigenvalueCount E ((1 + δ) * E n) : ℝ) / ((1 + δ) * E n) ^ r *
            (1 + δ) ^ r) atTop (𝓝 (C * (1 + δ) ^ r)) :=
        (hN.comp hscale).mul_const ((1 + δ) ^ r)
      exact hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN_ev⟩ := eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hEn_pos, hlo, hhi⟩ := hN_ev n hn
    have hpow_pos : 0 < (E n) ^ r := Real.rpow_pos_of_pos hEn_pos r
    have hcnt_le : eigenvalueCount E (E n) ≤ n :=
      (eigenvalueCount_le_iff hE_mono hE_top).mpr le_rfl
    have hle_cnt : n < eigenvalueCount E ((1 + δ) * E n) :=
      (lt_eigenvalueCount_iff hE_mono hE_top).mpr (by nlinarith)
    have hlower : (eigenvalueCount E (E n) : ℝ) / (E n) ^ r ≤ (n : ℝ) / (E n) ^ r :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) hpow_pos.le
    have hupper : (n : ℝ) / (E n) ^ r ≤
        (eigenvalueCount E ((1 + δ) * E n) : ℝ) / ((1 + δ) * E n) ^ r * (1 + δ) ^ r := by
      have hmul_pow : ((1 + δ) * E n) ^ r = (1 + δ) ^ r * (E n) ^ r :=
        Real.mul_rpow (by linarith) hEn_pos.le
      have h1d_pos : 0 < (1 + δ) ^ r := Real.rpow_pos_of_pos (by linarith) r
      rw [hmul_pow, div_mul_eq_mul_div, mul_comm ((1 + δ) ^ r) ((E n) ^ r),
        mul_div_mul_right _ _ h1d_pos.ne']
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_cnt.le) hpow_pos.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpow_tend : Tendsto (fun n : ℕ ↦ C ^ r⁻¹ * ((n : ℝ) / (E n) ^ r) ^ (-r⁻¹)) atTop
      (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ C ^ r⁻¹ * x ^ (-r⁻¹)) C :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hC.ne'))
    have hlim : C ^ r⁻¹ * C ^ (-r⁻¹) = 1 := by
      rw [← Real.rpow_add hC, add_neg_cancel, Real.rpow_zero]
    simpa [Function.comp_def, hlim] using (hcont.tendsto).comp hratio
  have hdiv_tend : Tendsto (fun n : ℕ ↦ E n / (C ^ (-r⁻¹) * (n : ℝ) ^ r⁻¹)) atTop (𝓝 1) := by
    refine hpow_tend.congr' ?_
    filter_upwards [hE_top.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hEn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hEn_rpow : ((E n) ^ r) ^ (-r⁻¹) = (E n)⁻¹ := by
      rw [← Real.rpow_mul hEn.le, mul_neg, mul_inv_cancel₀ hr.ne', Real.rpow_neg_one]
    rw [Real.div_rpow hn_pos.le (Real.rpow_pos_of_pos hEn r).le, hEn_rpow,
      Real.rpow_neg hC.le, Real.rpow_neg hn_pos.le]
    field_simp
  exact Asymptotics.isEquivalent_of_tendsto_one hdiv_tend

end Asymptotics

/-! ### Non-degenerate Witnesses -/

section Witnesses

/-- Exact eigenvalue counting function for the model sequence `E n = n + 1`. -/
theorem eigenvalueCount_nat_succ (Λ : ℝ) :
    eigenvalueCount (fun n : ℕ ↦ (n : ℝ) + 1) Λ = ⌈Λ⌉₊ - 1 := by
  have hset : {n : ℕ | (n : ℝ) + 1 < Λ} = Set.Iio (⌈Λ⌉₊ - 1) := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    have hceil : ∀ m : ℕ, (m : ℝ) < Λ ↔ m < ⌈Λ⌉₊ := fun m ↦ by
      rw [← not_le, ← not_le, Nat.ceil_le]
    have h1 := hceil (n + 1)
    push_cast at h1
    rw [h1]
    omega
  rw [eigenvalueCount_def, hset, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- Concrete asymptotic inversion witness for `E n = (n + 1) ^ (4 / 3)`. -/
theorem isEquivalent_rpow_witness :
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((4 : ℝ) / 3))
      (fun n : ℕ ↦ (1 : ℝ) ^ (-((3 : ℝ) / 4)⁻¹) * (n : ℝ) ^ ((3 : ℝ) / 4)⁻¹) := by
  have hmono : Monotone (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((4 : ℝ) / 3)) := fun m n hmn ↦
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((4 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine isEquivalent_of_tendsto_eigenvalueCount_div_rpow hmono htop (r := 3 / 4) (C := 1)
    (by norm_num) (by norm_num) ?_
  have heq : ∀ᶠ Λ : ℝ in atTop,
      eigenvalueCount (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((4 : ℝ) / 3)) Λ =
        ⌈Λ ^ ((3 : ℝ) / 4)⌉₊ - 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    have hset : {n : ℕ | ((n : ℝ) + 1) ^ ((4 : ℝ) / 3) < Λ} =
        {n : ℕ | (n : ℝ) + 1 < Λ ^ ((3 : ℝ) / 4)} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        have h1 := Real.rpow_lt_rpow (by positivity) h (show (0 : ℝ) < 3 / 4 by norm_num)
        rw [← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      · intro h
        have h1 := Real.rpow_lt_rpow (by positivity) h (show (0 : ℝ) < 4 / 3 by norm_num)
        rw [← Real.rpow_mul hΛ.le] at h1
        norm_num at h1
        exact h1
    rw [eigenvalueCount_def, hset, ← eigenvalueCount_def, eigenvalueCount_nat_succ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun Λ : ℝ ↦ 1 - 1 / Λ ^ ((3 : ℝ) / 4))
    (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hzero : Tendsto (fun Λ : ℝ ↦ 1 / Λ ^ ((3 : ℝ) / 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    simpa using tendsto_const_nhds.sub hzero
  · filter_upwards [heq, eventually_ge_atTop (1 : ℝ)] with Λ hΛeq hΛ1
    have hΛp : 1 ≤ Λ ^ ((3 : ℝ) / 4) := Real.one_le_rpow hΛ1 (by norm_num)
    have hpos : 0 < Λ ^ ((3 : ℝ) / 4) := by linarith
    have hceil_ge : Λ ^ ((3 : ℝ) / 4) ≤ (⌈Λ ^ ((3 : ℝ) / 4)⌉₊ : ℝ) := Nat.le_ceil _
    have hceil_pos : 1 ≤ ⌈Λ ^ ((3 : ℝ) / 4)⌉₊ := by
      exact_mod_cast hΛp.trans hceil_ge
    rw [hΛeq, Nat.cast_sub hceil_pos, Nat.cast_one, sub_div]
    gcongr
    exact (one_le_div hpos).mpr hceil_ge
  · filter_upwards [heq, eventually_gt_atTop (1 : ℝ)] with Λ hΛeq hΛ1
    have hΛp : 1 < Λ ^ ((3 : ℝ) / 4) := Real.one_lt_rpow hΛ1 (by norm_num)
    have hpos : 0 < Λ ^ ((3 : ℝ) / 4) := by linarith
    have hceil_lt : (⌈Λ ^ ((3 : ℝ) / 4)⌉₊ : ℝ) < Λ ^ ((3 : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one hpos.le
    have hceil_pos : 1 ≤ ⌈Λ ^ ((3 : ℝ) / 4)⌉₊ := by
      exact_mod_cast (hΛp.le).trans (Nat.le_ceil _)
    rw [hΛeq, Nat.cast_sub hceil_pos, Nat.cast_one, div_le_one hpos]
    linarith

end Witnesses

end MagneticSchrodinger

end
