module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Dichotomy

/-!
# Reed--Simon Minimax Dichotomy and Eigenvalue Multiplicity Counting

Completion of `\label{thm:birman-schwinger-minimax}`(iii): finiteness of eigenvalues strictly below
`Λ`, exact eigenvalue multiplicity counting `∑_{λ < Λ} finrank (ker (L_γ - λ I)) =
#{k | pencilMinimax A S k γ < Λ}`, and the Reed--Simon Theorem XIII.1 Courant--Fischer--Weyl
dichotomy below `LinearPMap.pencilEssentialInf A`.

## Main declarations

* `LinearPMap.finite_pencilEigenvaluesBelow`
* `LinearPMap.sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt`
* `LinearPMap.pencilMinimax_dichotomy`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section CountingAndDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma shifted_resolvent_props_pencil {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) {γ c : ℝ} (hγ : 0 < γ)
    (hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c) :
    -c ∈ (birmanSchwingerPencil A S γ).resolventSet ∧
      IsSelfAdjoint (-(birmanSchwingerPencil A S γ).resolvent (-c)) ∧
      (∀ y : H, 0 ≤ ⟪y, (-(birmanSchwingerPencil A S γ).resolvent (-c)) y⟫_ℝ) := by
  let P := birmanSchwingerPencil A S γ
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  have hδL : 0 < ε + c - γ⁻¹ * ‖S.comp S‖ := by linarith
  have hgapL : ∀ x : P.domain,
      (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
    intro x; let xA : A.domain := ⟨x.1, x.2⟩
    have hg := hA_gap xA
    have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by
      calc ⟪(x : H), S (S x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
        _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
        _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
    rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
    change _ ≤ c * ‖(x : H)‖ ^ 2 + (⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ)
    linarith
  obtain ⟨hc_res, hW_sa, hW_pos, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
  exact ⟨hc_res, hW_sa, hW_pos⟩

/-- **Finiteness of eigenvalues of `birmanSchwingerPencil A S γ` strictly below `Λ`**:
whenever `Λ ≤ 0`, or `Λ < ε`, or `(pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A`,
`pencilEigenvaluesBelow (birmanSchwingerPencil A S γ) Λ` is finite. -/
theorem finite_pencilEigenvaluesBelow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ Λ : ℝ} (hγ : 0 < γ)
    (hΛ : Λ ≤ 0 ∨ Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)) :
    (pencilEigenvaluesBelow (birmanSchwingerPencil A S γ) Λ).Finite := by
  by_cases hfd : FiniteDimensional ℝ H
  · exact (finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right
      hS γ).2.choose_spec.choose_spec.2.2.2.2.2 Λ
  · have hΛ' : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A) := by
      rcases hΛ with hΛ0 | hΛε | hess
      · exact Or.inl (lt_of_le_of_lt hΛ0 hε)
      · exact Or.inl hΛε
      · exact Or.inr hess
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) + 1
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have hΛc : 0 < Λ + c := by
      have : -Λ ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have ha_ess := neg_inv_lt_essentialInf_neg_resolvent hfd hA hε hA_gap hAinv_left hS hcomp
      hγ hc_bd hΛc hΛ'
    have hP_sa := isSelfAdjoint_birmanSchwingerPencil hA hS γ
    obtain ⟨hc_res, hW_sa, hW_pos⟩ := shifted_resolvent_props_pencil hA hA_gap hS hγ hc_bd
    exact (realSpectrum_neg_resolvent_below_correspondence hfd hP_sa.isFormalAdjoint hc_res
      hW_sa hW_pos hΛc ha_ess).1

/-- **Eigenvalue multiplicity counting formula below `Λ`**
(`\label{thm:birman-schwinger-minimax}`(iii)):
For `0 < γ`, suppose `Λ ≤ 0`, OR (`¬ FiniteDimensional ℝ H` and `Λ < ε`), OR
(`(pencilEssentialSpectrum A).Nonempty` and `Λ < pencilEssentialInf A`). Then the set
`{k : ℕ | pencilMinimax A S k γ < Λ}` is finite, and its cardinality equals the sum of geometric
multiplicities
`∑ lam ∈ hfin.toFinset, Module.finrank ℝ ((birmanSchwingerPencil A S γ).subScalar lam).ker`. -/
theorem sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ Λ : ℝ} (hγ : 0 < γ)
    (hΛ : Λ ≤ 0 ∨ (¬ FiniteDimensional ℝ H ∧ Λ < ε) ∨
      ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A))
    (hfin : (pencilEigenvaluesBelow (birmanSchwingerPencil A S γ) Λ).Finite) :
    {k : ℕ | pencilMinimax A S k γ < Λ}.Finite ∧
      ∀ hfin_idx : {k : ℕ | pencilMinimax A S k γ < Λ}.Finite,
        ∑ lam ∈ hfin.toFinset,
            Module.finrank ℝ ((birmanSchwingerPencil A S γ).subScalar lam).ker =
          hfin_idx.toFinset.card := by
  classical
  by_cases hfd : FiniteDimensional ℝ H
  · have hΛ0 : Λ ≤ 0 := by
      rcases hΛ with h0 | ⟨hnfd, _⟩ | ⟨⟨lam, c, _, _, hmem⟩, _⟩
      · exact h0
      · exact (hnfd hfd).elim
      · exfalso
        have : FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
          finiteDimensional_complexifyL2_iff.mpr hfd
        rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
          ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at hmem
        exact hmem
    obtain ⟨_, b, ev, _, _, hmin_lt, hmin_ge_zero, hfinrank_ker, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
    let d := Module.finrank ℝ H
    have hidx_sub : {k : ℕ | pencilMinimax A S k γ < Λ} ⊆ Finset.range d := by
      intro k hk
      rw [mem_ofPred_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      linarith [hmin_ge_zero k (not_lt.mp hge)]
    have hfin_idx₀ : {k : ℕ | pencilMinimax A S k γ < Λ}.Finite :=
      (Finset.finite_toSet (Finset.range d)).subset hidx_sub
    refine ⟨hfin_idx₀, fun hfin_idx ↦ ?_⟩
    have hcard_idx : hfin_idx.toFinset.card =
        (Finset.univ.filter fun i : Fin d ↦ ev i < Λ).card := by
      refine Finset.card_bij
        (fun k hk ↦ ⟨k, Finset.mem_range.mp (hidx_sub (hfin_idx.mem_toFinset.mp hk))⟩)
        (fun k hk ↦ by
          have hk' := hfin_idx.mem_toFinset.mp hk
          have hkd : k < d := Finset.mem_range.mp (hidx_sub hk')
          rw [mem_ofPred_eq, hmin_lt k hkd] at hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
        (fun _ _ _ _ h ↦ Fin.mk.inj h)
        (fun i hi ↦ ⟨i.1, hfin_idx.mem_toFinset.mpr (by
          rw [mem_ofPred_eq, hmin_lt i.1 i.2]
          exact (Finset.mem_filter.mp hi).2), Fin.eta i i.2⟩)
    rw [hcard_idx]
    have hsum_fibers : ∑ lam ∈ hfin.toFinset,
        (Finset.univ.filter fun i : Fin d ↦ ev i = lam).card =
        (Finset.univ.filter fun i : Fin d ↦ ev i < Λ).card := by
      rw [← Finset.card_biUnion (fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))]
      congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨lam, hlam, heq⟩ ↦ heq ▸ (hfin.mem_toFinset.mp hlam).1, fun hi ↦ ⟨ev i,
        hfin.mem_toFinset.mpr ⟨hi, fun hbot ↦ ?_⟩, rfl⟩⟩
      have h0 := hfinrank_ker (ev i)
      rw [hbot, finrank_bot] at h0
      have hemp := Finset.card_eq_zero.mp h0.symm
      rw [Finset.filter_eq_empty_iff] at hemp
      exact hemp (Finset.mem_univ i) rfl
    calc ∑ lam ∈ hfin.toFinset,
          Module.finrank ℝ ((birmanSchwingerPencil A S γ).subScalar lam).ker
        = ∑ lam ∈ hfin.toFinset, (Finset.univ.filter fun i : Fin d ↦ ev i = lam).card :=
          Finset.sum_congr rfl fun lam _ ↦ hfinrank_ker lam
      _ = (Finset.univ.filter fun i : Fin d ↦ ev i < Λ).card := hsum_fibers
  · have hΛ' : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A) := by
      rcases hΛ with h0 | ⟨_, hΛε⟩ | hess
      · exact Or.inl (lt_of_le_of_lt h0 hε)
      · exact Or.inl hΛε
      · exact Or.inr hess
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) + 1
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have hΛc : 0 < Λ + c := by
      have : -Λ ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have ha_ess := neg_inv_lt_essentialInf_neg_resolvent hfd hA hε hA_gap hAinv_left hS hcomp
      hγ hc_bd hΛc hΛ'
    let P := birmanSchwingerPencil A S γ
    have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
    obtain ⟨hc_res, hW_sa, hW_pos⟩ := shifted_resolvent_props_pencil hA hA_gap hS hγ hc_bd
    have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
      mt finiteDimensional_complexifyL2_iff.mp hfd
    let T := -((-P.resolvent (-c)).complexifyL2)
    have hT_sa : IsSelfAdjoint T :=
      (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
    obtain ⟨_, hcorr⟩ := realSpectrum_neg_resolvent_below_correspondence hfd hP_sa.isFormalAdjoint
      hc_res hW_sa hW_pos hΛc ha_ess
    obtain ⟨_, hsum_eq, _, _, _⟩ := hcorr hfin
    let N := Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow T hT_sa (-(Λ + c)⁻¹))
    have hiff : ∀ k : ℕ, pencilMinimax A S k γ < Λ ↔ k < N := fun k ↦
      (pencilMinimax_lt_iff_courantMinimax_lt hfd hA hA_gap hAinv_mem hAinv_right hS hγ hc_bd
        hΛc ha_ess k).trans
        (ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hHC hT_sa
          ha_ess k)
    have hset_eq : {k : ℕ | pencilMinimax A S k γ < Λ} = (Finset.range N : Set ℕ) := by
      ext k; simp [hiff k]
    have hfin_idx₀ : {k : ℕ | pencilMinimax A S k γ < Λ}.Finite := by
      rw [hset_eq]; exact Finset.finite_toSet _
    refine ⟨hfin_idx₀, fun hfin_idx ↦ ?_⟩
    have htoFinset_eq : hfin_idx.toFinset = Finset.range N := by ext k; simp [hiff k]
    rw [htoFinset_eq, Finset.card_range, ← hsum_eq]

/-- **Reed--Simon Theorem XIII.1 Courant--Fischer--Weyl dichotomy below `pencilEssentialInf A`**
(`\label{thm:birman-schwinger-minimax}`(iii)):
When `¬ FiniteDimensional ℝ H` and `(pencilEssentialSpectrum A).Nonempty`, for every `0 < γ` and
`n : ℕ`:
1. Either `pencilMinimax A S n γ < pencilEssentialInf A` or
   `pencilMinimax A S n γ = pencilEssentialInf A` (exclusively).
2. If `pencilMinimax A S n γ < pencilEssentialInf A`, there exist orthonormal vectors
   `e : Fin (n + 1) → A.domain` with `L_γ (e i) = pencilMinimax A S i γ • (e i : H)`.
3. If `pencilMinimax A S n γ = pencilEssentialInf A`, then
   `pencilMinimax A S (n + k) γ = pencilEssentialInf A` for all `k : ℕ`,
   `pencilEigenvaluesBelow (birmanSchwingerPencil A S γ) (pencilEssentialInf A)` is finite, and the
   sum of geometric multiplicities of eigenvalues of `L_γ` strictly below `pencilEssentialInf A` is
   at most `n`. -/
theorem pencilMinimax_dichotomy (hH : ¬ FiniteDimensional ℝ H)
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (hne : (pencilEssentialSpectrum A).Nonempty) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    let P := birmanSchwingerPencil A S γ
    Xor (pencilMinimax A S n γ < pencilEssentialInf A)
        (pencilMinimax A S n γ = pencilEssentialInf A) ∧
      (pencilMinimax A S n γ < pencilEssentialInf A →
        ∃ e : Fin (n + 1) → A.domain, Orthonormal ℝ (fun i ↦ (e i : H)) ∧
          ∀ i : Fin (n + 1), P (e i) = pencilMinimax A S i γ • (e i : H)) ∧
      (pencilMinimax A S n γ = pencilEssentialInf A →
        (∀ k : ℕ, pencilMinimax A S (n + k) γ = pencilEssentialInf A) ∧
        (pencilEigenvaluesBelow P (pencilEssentialInf A)).Finite ∧
        ∀ hfin : (pencilEigenvaluesBelow P (pencilEssentialInf A)).Finite,
          ∑ lam ∈ hfin.toFinset, Module.finrank ℝ (P.subScalar lam).ker ≤ n) := by
  classical
  intro P
  have hle_ess : ∀ m : ℕ, pencilMinimax A S m γ ≤ pencilEssentialInf A := by
    intro m
    by_contra hgt
    push Not at hgt
    have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
      mt finiteDimensional_complexifyL2_iff.mp hH
    let c := max 0 (γ⁻¹ * ‖S.comp S‖ - ε) + 1
    have hc0 : 0 < c := by dsimp [c]; positivity
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have := le_max_right 0 (γ⁻¹ * ‖S.comp S‖ - ε); dsimp [c]; linarith
    obtain ⟨hresA, hresL, hK⟩ :=
      isCompactOperator_sub_neg_resolvent_pencil hA hA_gap hAinv_left hS hcomp hγ hc_bd
    obtain ⟨_, hWL_sa, _⟩ := shifted_resolvent_props_pencil hA hA_gap hS hγ hc_bd
    let WA := (-A.resolvent (-c)).complexifyL2
    let WL := (-P.resolvent (-c)).complexifyL2
    have hT_sa : IsSelfAdjoint (-WL) :=
      (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hWL_sa).neg
    let mid := (pencilEssentialInf A + pencilMinimax A S m γ) / 2
    have hmid_gt : pencilEssentialInf A < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < pencilMinimax A S m γ := by dsimp [mid]; linarith
    rw [pencilEssentialInf_def] at hmid_gt
    obtain ⟨lam, hlam_ess, hlam_lt⟩ := (csInf_lt_iff
      ⟨ε, fun _ hl ↦ le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hl⟩ hne).mp hmid_gt
    have hlam_ge_ε : ε ≤ lam := le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hlam_ess
    have hlam_c_pos : 0 < lam + c := by linarith
    have hWL_eq : WL = WA + ((-P.resolvent (-c)) - (-A.resolvent (-c))).complexifyL2 := by
      dsimp [WL, WA]; rw [← ContinuousLinearMap.complexifyL2_add]; congr 1; abel
    have hmem_WA : (lam + c)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum WA :=
      (mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hresA hlam_c_pos.ne').mp hlam_ess
    have hmem_negWL : -(lam + c)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum (-WL) := by
      rw [ContinuousLinearMap.realEssentialSpectrum_neg, hWL_eq,
        ContinuousLinearMap.realEssentialSpectrum_add_of_isCompactOperator WA
          (isCompactOperator_complexifyL2 hK)]
      exact ⟨(lam + c)⁻¹, hmem_WA, rfl⟩
    have hmid_c_pos : 0 < mid + c := by linarith
    let a_mid : ℝ := -(mid + c)⁻¹
    have hess_le : ContinuousLinearMap.essentialInf (-WL) ≤ -(lam + c)⁻¹ :=
      (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hHC hT_sa).2 hmem_negWL
    have ha_mid_gt : ContinuousLinearMap.essentialInf (-WL) < a_mid :=
      lt_of_le_of_lt hess_le (neg_lt_neg (inv_strictAnti₀ hlam_c_pos (by linarith)))
    have hS_inf :=
      ContinuousLinearMap.not_finiteDimensional_spectralSubspaceBelow_of_essentialInf_lt
        hHC hT_sa ha_mid_gt
    have hmin_le_mid : pencilMinimax A S m γ ≤ mid := by
      rw [pencilMinimax_def]
      refine csSup_le (nonempty_pencilMinimaxSet A S m γ) fun _ ⟨V, hV, _, hr⟩ ↦ ?_
      have := hV
      rw [hr, pencilSubspaceRayleighInf_def]
      let Wop : H →L[ℝ] H := -P.resolvent (-c)
      have hW_sym : ∀ u v : H, ⟪Wop u, v⟫_ℝ = ⟪u, Wop v⟫_ℝ := fun u v ↦
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hWL_sa) u v
      let U : Submodule ℝ H := V.map Wop.toLinearMap
      have : FiniteDimensional ℝ U := Module.Finite.map V Wop.toLinearMap
      have : FiniteDimensional ℂ U.complexifyL2 := (finrank_complexifyL2_submodule U).1
      set S_mid := ContinuousLinearMap.spectralSubspaceBelow (-WL) hT_sa a_mid
      have hex_z : ∃ z : WithLp 2 (Complexification H),
          z ∈ S_mid ∧ z ∈ (U.complexifyL2)ᗮ ∧ z ≠ 0 := by
        let kU := Module.finrank ℂ U.complexifyL2
        have hex_li : ∀ j : ℕ, ∃ f : Fin j → S_mid, LinearIndependent ℂ f := by
          intro j; induction j with
          | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
          | succ j ih =>
            obtain ⟨f, hf⟩ := ih
            have hne_top : Submodule.span ℂ (Set.range f) ≠ ⊤ := fun htop ↦ hS_inf <| by
              have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
                FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
              have : FiniteDimensional ℂ (⊤ : Submodule ℂ S_mid) := htop ▸ this
              exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := S_mid))
            obtain ⟨w, _, hw⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
            exact ⟨Fin.cons w f, linearIndependent_finCons.mpr ⟨hf, hw⟩⟩
        obtain ⟨f, hf⟩ := hex_li (kU + 1)
        let Z : Submodule ℂ (WithLp 2 (Complexification H)) :=
          Submodule.span ℂ (Set.range fun i ↦ (f i : WithLp 2 (Complexification H)))
        have : FiniteDimensional ℂ Z := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
        have hZ_li : LinearIndependent ℂ (fun i ↦ (f i : WithLp 2 (Complexification H))) :=
          hf.map' S_mid.subtype S_mid.ker_subtype
        have hZ_dim : Module.finrank ℂ Z = kU + 1 := by
          rw [finrank_span_eq_card hZ_li, Fintype.card_fin]
        let bU := Module.finBasis ℂ U.complexifyL2
        let φ : Z →ₗ[ℂ] (Fin kU → ℂ) :=
          { toFun := fun z i ↦ ⟪(bU i : WithLp 2 (Complexification H)), z.1⟫_ℂ
            map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
            map_smul' := fun _ _ ↦ funext fun _ ↦ inner_smul_right _ _ _ }
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ kU :=
            (Submodule.finrank_le _).trans (by simp [kU])
          omega
        have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
        obtain ⟨zZ, hz_ker, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hz_S : zZ.1 ∈ S_mid := by
          refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ (f i).2) S_mid.zero_mem
            (fun _ _ _ _ h1 h2 ↦ S_mid.add_mem h1 h2) (fun r _ _ h1 ↦ S_mid.smul_mem r h1) zZ.2
        have hz_orth : zZ.1 ∈ (U.complexifyL2)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          have hu_eq : (⟨u, hu⟩ : U.complexifyL2) = ∑ i, bU.repr ⟨u, hu⟩ i • bU i :=
            (bU.sum_repr ⟨u, hu⟩).symm
          have huH : u = ∑ i, bU.repr ⟨u, hu⟩ i • (bU i : WithLp 2 (Complexification H)) := by
            calc u = ((⟨u, hu⟩ : U.complexifyL2) : WithLp 2 (Complexification H)) := rfl
              _ = ((∑ i, bU.repr ⟨u, hu⟩ i • bU i : U.complexifyL2) : _) :=
                    congrArg Subtype.val hu_eq
              _ = _ := by push_cast; rfl
          rw [huH, sum_inner]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [inner_smul_left,
            show ⟪(bU i : WithLp 2 (Complexification H)), zZ.1⟫_ℂ = 0 from congrFun hz_ker i,
            mul_zero]
        exact ⟨zZ.1, hz_S, hz_orth, fun h ↦ hz0 (Subtype.ext h)⟩
      obtain ⟨z, hzS, hzU, hz0⟩ := hex_z
      have hre_lo : (mid + c)⁻¹ * ‖z‖ ^ 2 ≤ (⟪WL z, z⟫_ℂ).re := by
        have h1 := ContinuousLinearMap.re_inner_le_of_mem_spectralSubspaceBelow (-WL) hT_sa
          a_mid hzS
        have hneg : (⟪(-WL) z, z⟫_ℂ).re = -(⟪WL z, z⟫_ℂ).re := by
          rw [_root_.neg_apply, inner_neg_left, Complex.neg_re]
        rw [hneg] at h1; dsimp [a_mid] at h1; linarith
      have hre_cs : (⟪WL z, z⟫_ℂ).re ≤ ‖WL z‖ * ‖z‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm (WL z) z)
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hnorm_z_le : ‖z‖ ≤ (mid + c) * ‖WL z‖ := by
        have h1 : (mid + c)⁻¹ * ‖z‖ ≤ ‖WL z‖ := by nlinarith [hre_lo, hre_cs]
        rwa [inv_mul_le_iff₀ hmid_c_pos] at h1
      have hWL_quad : (⟪WL z, z⟫_ℂ).re ≤ (mid + c) * ‖WL z‖ ^ 2 := by
        calc (⟪WL z, z⟫_ℂ).re ≤ ‖WL z‖ * ‖z‖ := hre_cs
          _ ≤ ‖WL z‖ * ((mid + c) * ‖WL z‖) :=
              mul_le_mul_of_nonneg_left hnorm_z_le (norm_nonneg _)
          _ = (mid + c) * ‖WL z‖ ^ 2 := by ring
      have hdom_W : ∀ y : H, Wop y ∈ P.domain := fun y ↦
        P.domain.neg_mem (resolvent_mem_domain hresL y)
      let p₁ : P.domain := ⟨Wop z.ofLp.re, hdom_W z.ofLp.re⟩
      let p₂ : P.domain := ⟨Wop z.ofLp.im, hdom_W z.ofLp.im⟩
      have happly_W : ∀ y : H, c • Wop y + P ⟨Wop y, hdom_W y⟩ = y := fun y ↦ by
        have hr := smul_sub_apply_resolvent hresL y
        have hsub : (⟨Wop y, hdom_W y⟩ : P.domain) =
            -(⟨P.resolvent (-c) y, resolvent_mem_domain hresL y⟩ : P.domain) := rfl
        rw [hsub, P.map_neg]; dsimp [Wop]
        calc c • (-P.resolvent (-c) y) + -P ⟨P.resolvent (-c) y, resolvent_mem_domain hresL y⟩
            = (-c) • P.resolvent (-c) y - P ⟨P.resolvent (-c) y, resolvent_mem_domain hresL y⟩ := by
                module
          _ = y := hr
      obtain ⟨hzU_re, hzU_im⟩ := (Submodule.mem_complexifyL2 _ z).mp
        ((orthogonal_complexifyL2_eq U) ▸ hzU)
      have hp₁_V : (p₁ : H) ∈ Vᗮ := (Submodule.mem_orthogonal V (p₁ : H)).mpr fun v hv ↦ by
        change ⟪v, Wop z.ofLp.re⟫_ℝ = 0
        rw [← hW_sym v z.ofLp.re]
        exact (Submodule.mem_orthogonal U z.ofLp.re).mp hzU_re (Wop v) ⟨v, hv, rfl⟩
      have hp₂_V : (p₂ : H) ∈ Vᗮ := (Submodule.mem_orthogonal V (p₂ : H)).mpr fun v hv ↦ by
        change ⟪v, Wop z.ofLp.im⟫_ℝ = 0
        rw [← hW_sym v z.ofLp.im]
        exact (Submodule.mem_orthogonal U z.ofLp.im).mp hzU_im (Wop v) ⟨v, hv, rfl⟩
      have hWL_norm_sq : ‖WL z‖ ^ 2 = ‖(p₁ : H)‖ ^ 2 + ‖(p₂ : H)‖ ^ 2 := by
        rw [WithLp.complexification_norm_sq_eq]; simp [WL, Wop, p₁, p₂]
      have hWL_re : (⟪WL z, z⟫_ℂ).re =
          (c * ‖(p₁ : H)‖ ^ 2 + ⟪(p₁ : H), P p₁⟫_ℝ) +
            (c * ‖(p₂ : H)‖ ^ 2 + ⟪(p₂ : H), P p₂⟫_ℝ) := by
        rw [WithLp.complexification_re_inner]
        have hr1 : (WL z).ofLp.re = (p₁ : H) := by simp [WL, Wop, p₁]
        have hr2 : (WL z).ofLp.im = (p₂ : H) := by simp [WL, Wop, p₂]
        have hz1 : z.ofLp.re = c • (p₁ : H) + P p₁ := (happly_W z.ofLp.re).symm
        have hz2 : z.ofLp.im = c • (p₂ : H) + P p₂ := (happly_W z.ofLp.im).symm
        rw [hr1, hr2, hz1, hz2, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rw [hWL_re, hWL_norm_sq] at hWL_quad
      have hWL_nz : ‖(p₁ : H)‖ ^ 2 + ‖(p₂ : H)‖ ^ 2 ≠ 0 := by
        rw [← hWL_norm_sq]
        have hpos_prod : 0 < (mid + c) * ‖WL z‖ := lt_of_lt_of_le hz_norm_pos hnorm_z_le
        have : 0 < ‖WL z‖ := pos_of_mul_pos_right hpos_prod hmid_c_pos.le
        exact (sq_pos_of_pos this).ne'
      have hex_one : ∃ (x : P.domain), (x : H) ∈ Vᗮ ∧ (x : H) ≠ 0 ∧
          ⟪(x : H), P x⟫_ℝ ≤ mid * ‖(x : H)‖ ^ 2 := by
        by_cases hp₁0 : (p₁ : H) = 0
        · have hp₂0 : (p₂ : H) ≠ 0 := fun h2 ↦ hWL_nz (by rw [hp₁0, h2]; norm_num)
          have h1z : P p₁ = 0 := by rw [show p₁ = 0 from Subtype.ext hp₁0, P.map_zero]
          have h1n : ‖(p₁ : H)‖ = 0 := by rw [hp₁0, norm_zero]
          have h1i : ⟪(p₁ : H), P p₁⟫_ℝ = 0 := by rw [hp₁0, inner_zero_left]
          rw [h1n, h1i] at hWL_quad
          exact ⟨p₂, hp₂_V, hp₂0, by linarith⟩
        · by_cases hp₂0 : (p₂ : H) = 0
          · have h2z : P p₂ = 0 := by rw [show p₂ = 0 from Subtype.ext hp₂0, P.map_zero]
            have h2n : ‖(p₂ : H)‖ = 0 := by rw [hp₂0, norm_zero]
            have h2i : ⟪(p₂ : H), P p₂⟫_ℝ = 0 := by rw [hp₂0, inner_zero_left]
            rw [h2n, h2i] at hWL_quad
            exact ⟨p₁, hp₁_V, hp₁0, by linarith⟩
          · by_cases hq1 : ⟪(p₁ : H), P p₁⟫_ℝ ≤ mid * ‖(p₁ : H)‖ ^ 2
            · exact ⟨p₁, hp₁_V, hp₁0, hq1⟩
            · exact ⟨p₂, hp₂_V, hp₂0, by linarith⟩
      obtain ⟨w, hwV, hw0, hw_quad⟩ := hex_one
      let u : P.domain := ‖(w : H)‖⁻¹ • w
      have huV : (u : H) ∈ Vᗮ := Vᗮ.smul_mem _ hwV
      have hu1 : ‖(u : H)‖ = 1 := by
        change ‖‖(w : H)‖⁻¹ • (w : H)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ Vᗮ)
        ⟨u, huV, hu1, rfl⟩).trans ?_
      have hPu : P u = ‖(w : H)‖⁻¹ • P w := P.map_smul _ w
      change ⟪‖(w : H)‖⁻¹ • (w : H), P u⟫_ℝ ≤ mid
      rw [hPu, real_inner_smul_left, real_inner_smul_right]
      have hpos_sq : 0 < ‖(w : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      calc ‖(w : H)‖⁻¹ * (‖(w : H)‖⁻¹ * ⟪(w : H), P w⟫_ℝ)
          = ⟪(w : H), P w⟫_ℝ / ‖(w : H)‖ ^ 2 := by ring
        _ ≤ (mid * ‖(w : H)‖ ^ 2) / ‖(w : H)‖ ^ 2 := by gcongr
        _ = mid := mul_div_cancel_right₀ mid hpos_sq.ne'
    linarith
  have hxor : Xor (pencilMinimax A S n γ < pencilEssentialInf A)
      (pencilMinimax A S n γ = pencilEssentialInf A) :=
    (hle_ess n).lt_or_eq.imp (fun h ↦ ⟨h, h.ne⟩) (fun h ↦ ⟨h, h.not_lt⟩)
  refine ⟨hxor, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · let Λ' := (pencilMinimax A S n γ + pencilEssentialInf A) / 2
    have hn' : pencilMinimax A S n γ < Λ' := by dsimp [Λ']; linarith
    have hΛ' : Λ' < pencilEssentialInf A := by dsimp [Λ']; linarith
    exact exists_orthonormal_eigenvectors_pencilMinimax hA hε hA_gap hAinv_mem hAinv_right
      hAinv_left hS hcomp hγ hn' (Or.inr (Or.inr ⟨hne, hΛ'⟩))
  · have htail : ∀ k : ℕ, pencilMinimax A S (n + k) γ = pencilEssentialInf A := fun k ↦
      le_antisymm (hle_ess (n + k))
        (heq ▸ pencilMinimax_mono_index hAinv_mem hAinv_right S γ (Nat.le_add_right n k))
    have hbound_below : ∀ a : ℝ, a < pencilEssentialInf A →
        ∀ hfin_a : (pencilEigenvaluesBelow P a).Finite,
          ∑ lam ∈ hfin_a.toFinset, Module.finrank ℝ (P.subScalar lam).ker ≤ n := by
      intro a ha hfin_a
      obtain ⟨hfin_idx, hsum⟩ := sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt hA hε hA_gap
        hAinv_mem hAinv_right hAinv_left hS hcomp hγ (Or.inr (Or.inr ⟨hne, ha⟩)) hfin_a
      rw [hsum hfin_idx]
      have hsub : hfin_idx.toFinset ⊆ Finset.range n := by
        intro j hj
        rw [Finset.mem_range]
        by_contra hjn
        have hge : n ≤ j := not_lt.mp hjn
        have hle_j : pencilEssentialInf A ≤ pencilMinimax A S j γ :=
          heq ▸ pencilMinimax_mono_index hAinv_mem hAinv_right S γ hge
        have hlt_a : pencilMinimax A S j γ < a := hfin_idx.mem_toFinset.mp hj
        linarith
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
    have hfin_ess : (pencilEigenvaluesBelow P (pencilEssentialInf A)).Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let M := s.max' hs_ne
      have hM_lt : M < pencilEssentialInf A := (hs_sub (Finset.max'_mem s hs_ne)).1
      let a := (M + pencilEssentialInf A) / 2
      have hM_lt_a : M < a := by dsimp [a]; linarith
      have ha_lt : a < pencilEssentialInf A := by dsimp [a]; linarith
      have hfin_a := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
        hS hcomp hγ (Or.inr (Or.inr ⟨hne, ha_lt⟩))
      have hs_to : s ⊆ hfin_a.toFinset := fun lam hlam ↦ hfin_a.mem_toFinset.mpr
        ⟨(Finset.le_max' s lam hlam).trans_lt hM_lt_a, (hs_sub hlam).2⟩
      have hpos_each : ∀ lam ∈ s, 1 ≤ Module.finrank ℝ (P.subScalar lam).ker := fun lam hlam ↦ by
        have hne_bot := (hs_sub hlam).2
        have hfd_ker : FiniteDimensional ℝ (P.subScalar lam).ker := by
          let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-a)) + 1
          have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
            have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-a)) :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            dsimp [c]; linarith
          have hac : 0 < a + c := by
            have : -a ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-a)) :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            dsimp [c]; linarith
          have ha_ess := neg_inv_lt_essentialInf_neg_resolvent hH hA hε hA_gap hAinv_left hS hcomp
            hγ hc_bd hac (Or.inr ⟨hne, ha_lt⟩)
          have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
          have hδL : 0 < ε + c - γ⁻¹ * ‖S.comp S‖ := by linarith
          have hgapL : ∀ x : P.domain, (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤
              c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
            intro x; let xA : A.domain := ⟨x.1, x.2⟩
            have hg := hA_gap xA
            have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by
              calc ⟪(x : H), S (S x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
                _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
                _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring
            have hmul := mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
            rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
            change _ ≤ c * ‖(x : H)‖ ^ 2 + (⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ)
            linarith
          obtain ⟨hc_res, hW_sa, hW_pos, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
          exact ((realSpectrum_neg_resolvent_below_correspondence hH hP_sa.isFormalAdjoint hc_res
            hW_sa hW_pos hac ha_ess).2 hfin_a).1 lam (hs_to hlam)
        have := hfd_ker
        exact Nat.succ_le_of_lt (@Module.finrank_pos_iff_of_free ℝ _ _ _ _ |>.mpr
          (Submodule.nontrivial_iff_ne_bot.mpr hne_bot))
      have hcard_le_sum : n + 1 ≤ ∑ lam ∈ hfin_a.toFinset,
          Module.finrank ℝ (P.subScalar lam).ker := by
        calc n + 1 = ∑ _ ∈ s, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hs_card]
          _ ≤ ∑ lam ∈ s, Module.finrank ℝ (P.subScalar lam).ker := Finset.sum_le_sum hpos_each
          _ ≤ ∑ lam ∈ hfin_a.toFinset, Module.finrank ℝ (P.subScalar lam).ker :=
              Finset.sum_le_sum_of_subset_of_nonneg hs_to fun _ _ _ ↦ Nat.zero_le _
      have hle_n := hbound_below a ha_lt hfin_a
      omega
    refine ⟨htail, hfin_ess, fun hfin ↦ ?_⟩
    by_cases hne_s : hfin.toFinset.Nonempty
    · let M := hfin.toFinset.max' hne_s
      have hM_lt : M < pencilEssentialInf A :=
        (hfin.mem_toFinset.mp (Finset.max'_mem _ hne_s)).1
      let a := (M + pencilEssentialInf A) / 2
      have hM_lt_a : M < a := by dsimp [a]; linarith
      have ha_lt : a < pencilEssentialInf A := by dsimp [a]; linarith
      have hfin_a := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
        hS hcomp hγ (Or.inr (Or.inr ⟨hne, ha_lt⟩))
      have heq_set : hfin.toFinset = hfin_a.toFinset := by
        ext lam
        rw [hfin.mem_toFinset, hfin_a.mem_toFinset]
        refine ⟨fun h ↦ ⟨(Finset.le_max' _ lam (hfin.mem_toFinset.mpr h)).trans_lt hM_lt_a, h.2⟩,
          fun h ↦ ⟨h.1.trans ha_lt, h.2⟩⟩
      rw [heq_set]
      exact hbound_below a ha_lt hfin_a
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_s, Finset.sum_empty]
      exact Nat.zero_le n

end CountingAndDichotomy

end LinearPMap
