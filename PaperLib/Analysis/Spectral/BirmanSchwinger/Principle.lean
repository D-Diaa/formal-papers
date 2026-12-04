module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Threshold

/-!
# Birman--Schwinger Zero-Mode Equivalence and Negative-Eigenvalue Counting Formula

Parts (i)--(ii) of `\label{thm:birman-schwinger-principle}`:
* Zero-mode linear isomorphism `LinearPMap.birmanSchwingerKerEquiv` between
  `(birmanSchwingerPencil A S γ).ker` and `Module.End.eigenspace (birmanSchwingerOp Ainv S) γ`
  for `0 < γ`, with explicit inverse `g ↦ γ⁻¹ • Ainv (S g)`, unscaled eigenfunction transform
  `g ↦ Ainv (S g) ∈ ker L_γ`, and equal geometric multiplicities.
* Finiteness of negative eigenvalues of `L_1 = birmanSchwingerPencil A S 1` and of eigenvalues
  exceeding `1` of `Q = birmanSchwingerOp Ainv S`, together with the exact multiplicity counting
  identity
  `∑_{λ < 0} finrank ker(L_1 - λ I) = #{n : ℕ | 1 < γ_n^*} = ∑_{γ > 1} finrank ker(Q - γ I)`.

## Main declarations

* `LinearPMap.birmanSchwingerKerEquiv`, `LinearPMap.birmanSchwingerKerEquiv_def`,
  `LinearPMap.birmanSchwingerKerEquiv_apply`, `LinearPMap.birmanSchwingerKerEquiv_symm_apply`,
  `LinearPMap.apply_mem_ker_birmanSchwingerPencil_of_mem_eigenspace`,
  `LinearPMap.ker_birmanSchwingerPencil_ne_bot_iff`,
  `LinearPMap.finrank_ker_birmanSchwingerPencil_eq`
* `LinearPMap.birmanSchwingerEigenvaluesAbove`, `LinearPMap.birmanSchwingerEigenvaluesAbove_def`,
  `LinearPMap.mem_birmanSchwingerEigenvaluesAbove_iff`,
  `LinearPMap.finite_birmanSchwingerEigenvaluesAbove`
* `LinearPMap.card_birmanSchwingerThreshold_eq`,
  `LinearPMap.finite_one_lt_birmanSchwingerThreshold`,
  `LinearPMap.sum_finrank_ker_neg_eq_card_one_lt_threshold`,
  `LinearPMap.card_one_lt_threshold_eq_sum_finrank_eigenspace_gt_one`,
  `LinearPMap.sum_finrank_ker_neg_eq_sum_finrank_eigenspace_gt_one`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section ZeroModeEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward action of `S` mapping `ker (birmanSchwingerPencil A S γ)` into the `γ`-eigenspace of
`birmanSchwingerOp Ainv S` for `0 < γ`. -/
lemma apply_mem_eigenspace_birmanSchwingerOp_of_mem_ker {A : H →ₗ.[ℝ] H}
    {Ainv S : H →L[ℝ] H} (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ) {f : H} (hf : f ∈ (birmanSchwingerPencil A S γ).ker) :
    S f ∈ Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ ∧
      f = γ⁻¹ • Ainv (S (S f)) := by
  obtain ⟨xf, rfl, hxf⟩ := LinearPMap.mem_ker_iff.mp hf
  rw [birmanSchwingerPencil_apply, sub_eq_zero] at hxf
  let xA : A.domain := ⟨xf.1, xf.2⟩
  have hAx : A xA = γ⁻¹ • S (S (xf : H)) := hxf
  have hxf_eq : (xf : H) = γ⁻¹ • Ainv (S (S (xf : H))) := by
    calc (xf : H) = Ainv (A xA) := (hAinv_left xA).symm
      _ = Ainv (γ⁻¹ • S (S (xf : H))) := by rw [hAx]
      _ = γ⁻¹ • Ainv (S (S (xf : H))) := Ainv.map_smul _ _
  refine ⟨?_, hxf_eq⟩
  rw [Module.End.mem_eigenspace_iff]
  change birmanSchwingerOp Ainv S (S (xf : H)) = γ • S (xf : H)
  rw [birmanSchwingerOp_apply]
  have hAinv_SS : Ainv (S (S (xf : H))) = γ • (xf : H) := by
    conv_rhs => rw [hxf_eq]
    rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  rw [hAinv_SS, S.map_smul]

/-- Unscaled eigenfunction transform (`\label{thm:birman-schwinger-principle}`(i)): if `g` belongs
to the `γ`-eigenspace of `birmanSchwingerOp Ainv S` (`0 < γ`), then `Ainv (S g)` belongs to
`ker (birmanSchwingerPencil A S γ)` and `S (γ⁻¹ • Ainv (S g)) = g`. -/
theorem apply_mem_ker_birmanSchwingerPencil_of_mem_eigenspace {A : H →ₗ.[ℝ] H}
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    {γ : ℝ} (hγ : 0 < γ) {g : H}
    (hg : g ∈ Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ) :
    Ainv (S g) ∈ (birmanSchwingerPencil A S γ).ker ∧
      γ⁻¹ • Ainv (S g) ∈ (birmanSchwingerPencil A S γ).ker ∧
      S (γ⁻¹ • Ainv (S g)) = g := by
  have hQg : S (Ainv (S g)) = γ • g := by
    have h := Module.End.mem_eigenspace_iff.mp hg
    simpa [birmanSchwingerOp_apply] using h
  let u : (birmanSchwingerPencil A S γ).domain := ⟨Ainv (S g), hAinv_mem (S g)⟩
  have hu_ker : Ainv (S g) ∈ (birmanSchwingerPencil A S γ).ker := by
    refine LinearPMap.mem_ker_iff.mpr ⟨u, rfl, ?_⟩
    rw [birmanSchwingerPencil_apply]
    change A ⟨Ainv (S g), hAinv_mem (S g)⟩ - γ⁻¹ • S (S (Ainv (S g))) = 0
    rw [hAinv_right (S g), hQg, S.map_smul, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, sub_self]
  have hS_inv : S (γ⁻¹ • Ainv (S g)) = g := by
    rw [S.map_smul, hQg, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  exact ⟨hu_ker, Submodule.smul_mem _ γ⁻¹ hu_ker, hS_inv⟩

/-- **Birman--Schwinger zero-mode linear isomorphism**
(`\label{thm:birman-schwinger-principle}`(i)):
for `0 < γ`, `f ↦ S f` restricts to a linear equivalence
`(birmanSchwingerPencil A S γ).ker ≃ₗ[ℝ] Module.End.eigenspace (birmanSchwingerOp Ainv S) γ`
with explicit inverse `g ↦ γ⁻¹ • Ainv (S g)`. -/
def birmanSchwingerKerEquiv {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ) :
    (birmanSchwingerPencil A S γ).ker ≃ₗ[ℝ]
      Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ where
  toFun f := ⟨S (f : H),
    (apply_mem_eigenspace_birmanSchwingerOp_of_mem_ker hAinv_left hγ f.2).1⟩
  map_add' f₁ f₂ := Subtype.ext (S.map_add (f₁ : H) (f₂ : H))
  map_smul' r f := Subtype.ext (S.map_smul r (f : H))
  invFun g := ⟨γ⁻¹ • Ainv (S (g : H)),
    (apply_mem_ker_birmanSchwingerPencil_of_mem_eigenspace hAinv_mem hAinv_right hγ g.2).2.1⟩
  left_inv f := Subtype.ext
    (apply_mem_eigenspace_birmanSchwingerOp_of_mem_ker hAinv_left hγ f.2).2.symm
  right_inv g := Subtype.ext
    (apply_mem_ker_birmanSchwingerPencil_of_mem_eigenspace hAinv_mem hAinv_right hγ g.2).2.2

/-- Definitional characterization of `LinearPMap.birmanSchwingerKerEquiv` on underlying vectors. -/
theorem birmanSchwingerKerEquiv_def {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ)
    (f : (birmanSchwingerPencil A S γ).ker) :
    (birmanSchwingerKerEquiv hAinv_mem hAinv_right hAinv_left hγ f : H) = S (f : H) := (rfl)

@[simp]
theorem birmanSchwingerKerEquiv_apply {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ)
    (f : (birmanSchwingerPencil A S γ).ker) :
    (birmanSchwingerKerEquiv hAinv_mem hAinv_right hAinv_left hγ f : H) = S (f : H) := (rfl)

@[simp]
theorem birmanSchwingerKerEquiv_symm_apply {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ)
    (g : Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ) :
    ((birmanSchwingerKerEquiv hAinv_mem hAinv_right hAinv_left hγ).symm g : H) =
      γ⁻¹ • Ainv (S (g : H)) := (rfl)

/-- `0` is an eigenvalue of `birmanSchwingerPencil A S γ` (`0 < γ`) if and only if `γ` is an
eigenvalue of `birmanSchwingerOp Ainv S` (`\label{thm:birman-schwinger-principle}`(i)). -/
theorem ker_birmanSchwingerPencil_ne_bot_iff {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ) :
    (birmanSchwingerPencil A S γ).ker ≠ ⊥ ↔
      Module.End.HasEigenvalue (birmanSchwingerOp Ainv S : Module.End ℝ H) γ := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Submodule.nontrivial_iff_ne_bot]
  exact (birmanSchwingerKerEquiv hAinv_mem hAinv_right hAinv_left hγ).toEquiv.nontrivial_congr

/-- Equality of geometric multiplicities (`\label{thm:birman-schwinger-principle}`(i)):
`finrank ℝ (birmanSchwingerPencil A S γ).ker = finrank ℝ (eigenspace Q γ)` for `0 < γ`. -/
theorem finrank_ker_birmanSchwingerPencil_eq {A : H →ₗ.[ℝ] H} {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    {γ : ℝ} (hγ : 0 < γ) :
    Module.finrank ℝ (birmanSchwingerPencil A S γ).ker =
      Module.finrank ℝ (Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ) :=
  (birmanSchwingerKerEquiv hAinv_mem hAinv_right hAinv_left hγ).finrank_eq

end ZeroModeEquivalence

section MultiplicityIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The set `σ_p^{> c}(Q)` of real eigenvalues of `Q : H →L[ℝ] H` strictly exceeding `c`. -/
def birmanSchwingerEigenvaluesAbove (Q : H →L[ℝ] H) (c : ℝ) : Set ℝ :=
  {γ : ℝ | c < γ ∧ Module.End.HasEigenvalue (Q : Module.End ℝ H) γ}

omit [CompleteSpace H] in
/-- Definitional unfolding of `LinearPMap.birmanSchwingerEigenvaluesAbove`. -/
theorem birmanSchwingerEigenvaluesAbove_def (Q : H →L[ℝ] H) (c : ℝ) :
    birmanSchwingerEigenvaluesAbove Q c =
      {γ : ℝ | c < γ ∧ Module.End.HasEigenvalue (Q : Module.End ℝ H) γ} := (rfl)

omit [CompleteSpace H] in
@[simp]
theorem mem_birmanSchwingerEigenvaluesAbove_iff (Q : H →L[ℝ] H) (c γ : ℝ) :
    γ ∈ birmanSchwingerEigenvaluesAbove Q c ↔
      c < γ ∧ Module.End.HasEigenvalue (Q : Module.End ℝ H) γ := Iff.rfl

omit [CompleteSpace H] in
/-- For any compact operator `Q : H →L[ℝ] H` and `0 < c`, `birmanSchwingerEigenvaluesAbove Q c` is
finite. -/
theorem finite_birmanSchwingerEigenvaluesAbove {Q : H →L[ℝ] H} (hQ : IsCompactOperator Q)
    {c : ℝ} (hc : 0 < c) :
    (birmanSchwingerEigenvaluesAbove Q c).Finite := by
  refine (hQ.finite_eigenvalues_norm_ge hc).subset fun γ ⟨hγ, heig⟩ ↦ ⟨heig, ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (lt_trans hc hγ)]
  exact hγ.le

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma subScalar_zero_ker {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E →ₗ.[ℝ] E) :
    (P.subScalar 0).ker = P.ker := by
  ext x
  rw [LinearPMap.mem_ker_iff, LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    rw [subScalar_apply, zero_smul, sub_zero] at hu
    exact ⟨⟨u.1, (subScalar_domain P 0) ▸ u.2⟩, rfl, hu⟩
  · rintro ⟨u, rfl, hu⟩
    refine ⟨⟨u.1, (subScalar_domain P 0).symm ▸ u.2⟩, rfl, ?_⟩
    rw [subScalar_apply, zero_smul, sub_zero]
    exact hu

/-- **Fiber cardinality of `birmanSchwingerThreshold` at `γ > 0`**
(`\label{thm:birman-schwinger-principle}`(ii)):
for every `0 < γ`, `{n : ℕ | birmanSchwingerThreshold A S n = γ}` is finite and its cardinality
equals `Module.finrank ℝ (birmanSchwingerPencil A S γ).ker` (and hence
`Module.finrank ℝ (eigenspace (birmanSchwingerOp Ainv S) γ)`). -/
theorem card_birmanSchwingerThreshold_eq {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ : ℝ} (hγ : 0 < γ) :
    {n : ℕ | birmanSchwingerThreshold A S n = γ}.Finite ∧
      ∀ hfin : {n : ℕ | birmanSchwingerThreshold A S n = γ}.Finite,
        hfin.toFinset.card = Module.finrank ℝ (birmanSchwingerPencil A S γ).ker := by
  classical
  let P := birmanSchwingerPencil A S γ
  by_cases hfd : FiniteDimensional ℝ H
  · obtain ⟨_, _, ev, _, _, hmin_lt, _, hfinrank_ker, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
    let d := Module.finrank ℝ H
    have hsub : {n : ℕ | birmanSchwingerThreshold A S n = γ} ⊆ Set.Iio d := fun n hn ↦
      ((birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp
        n hγ).mp hn).2 hfd
    have hfin_set : {n : ℕ | birmanSchwingerThreshold A S n = γ}.Finite :=
      (Set.finite_Iio d).subset hsub
    refine ⟨hfin_set, fun hfin ↦ ?_⟩
    rw [← subScalar_zero_ker P, hfinrank_ker 0]
    refine Finset.card_bij (fun n hn ↦ ⟨n, hsub (hfin.mem_toFinset.mp hn)⟩)
      (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ Fin.mk.inj h) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 := ((birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left
        hS hcomp n hγ).mp (hfin.mem_toFinset.mp hn)).1
      rwa [hmin_lt n (hsub (hfin.mem_toFinset.mp hn))] at h0
    · rw [Finset.mem_filter] at hi
      refine ⟨i.1, hfin.mem_toFinset.mpr ?_, rfl⟩
      exact (birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp
        i.1 hγ).mpr ⟨by rw [hmin_lt i.1 i.2]; exact hi.2, fun _ ↦ i.2⟩
  · have hfin_half := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
      hS hcomp hγ (Or.inr (Or.inl (half_lt_self hε)))
    let posEv : Finset ℝ := hfin_half.toFinset.filter fun lam ↦ 0 < lam
    let a : ℝ := if hne : posEv.Nonempty then min (ε / 2) (posEv.min' hne / 2) else ε / 2
    have ha_pos : 0 < a := by
      dsimp [a]
      split_ifs with hne
      · refine lt_min (half_pos hε) (half_pos ?_)
        exact (Finset.mem_filter.mp (posEv.min'_mem hne)).2
      · exact half_pos hε
    have ha_le : a ≤ ε / 2 := by
      dsimp [a]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have ha_lt_ε : a < ε := ha_le.trans_lt (half_lt_self hε)
    have hno_pos : ∀ lam : ℝ, lam ∈ pencilEigenvaluesBelow P a → lam ≤ 0 := by
      intro lam hlam
      obtain ⟨hlam_a, hker⟩ := (mem_pencilEigenvaluesBelow_iff P a lam).mp hlam
      by_contra hgt
      push Not at hgt
      have hmem_pos : lam ∈ posEv := by
        rw [Finset.mem_filter, hfin_half.mem_toFinset, mem_pencilEigenvaluesBelow_iff]
        exact ⟨⟨hlam_a.trans_le ha_le, hker⟩, hgt⟩
      have hne : posEv.Nonempty := ⟨lam, hmem_pos⟩
      have hmin_le : posEv.min' hne ≤ lam := posEv.min'_le lam hmem_pos
      have ha_le_half : a ≤ posEv.min' hne / 2 := by
        dsimp [a]
        split_ifs
        exact min_le_right _ _
      have hmin_pos : 0 < posEv.min' hne := (Finset.mem_filter.mp (posEv.min'_mem hne)).2
      linarith
    have hfin_a := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
      hS hcomp hγ (Or.inr (Or.inl ha_lt_ε))
    have hfin_0 := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
      hS hcomp hγ (Or.inl le_rfl)
    obtain ⟨hidx_a, hcard_a⟩ := sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp hγ (Or.inr (Or.inl ⟨hfd, ha_lt_ε⟩)) hfin_a
    obtain ⟨hidx_0, hcard_0⟩ := sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp hγ (Or.inl le_rfl) hfin_0
    have hμ_lt_a_iff : ∀ k : ℕ, pencilMinimax A S k γ < a ↔ pencilMinimax A S k γ ≤ 0 := by
      intro k
      constructor
      · intro hk
        obtain ⟨e, he_orth, he_eig⟩ := exists_orthonormal_eigenvectors_pencilMinimax hA hε hA_gap
          hAinv_mem hAinv_right hAinv_left hS hcomp hγ hk
          (Or.inr (Or.inl ⟨ha_lt_ε, fun h ↦ (hfd h).elim⟩))
        let ek := e (Fin.last k)
        have hek_ne : (ek : H) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [he_orth.1 (Fin.last k)]; norm_num)
        have hek_ker : (ek : H) ∈ (P.subScalar (pencilMinimax A S k γ)).ker := by
          refine LinearPMap.mem_ker_iff.mpr ⟨⟨ek.1, (subScalar_domain P _).symm ▸ ek.2⟩, rfl, ?_⟩
          rw [subScalar_apply, sub_eq_zero]
          exact he_eig (Fin.last k)
        have hne_bot : (P.subScalar (pencilMinimax A S k γ)).ker ≠ ⊥ :=
          fun hb ↦ hek_ne ((Submodule.mem_bot ℝ).mp (hb ▸ hek_ker))
        exact hno_pos _ ⟨hk, hne_bot⟩
      · exact fun hk ↦ hk.trans_lt ha_pos
    have hthr_sub : {n : ℕ | birmanSchwingerThreshold A S n = γ} ⊆
        {n : ℕ | pencilMinimax A S n γ < a} := fun n hn ↦ by
      have h0 := ((birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left
        hS hcomp n hγ).mp hn).1
      change pencilMinimax A S n γ < a
      rw [h0]; exact ha_pos
    have hfin_thr : {n : ℕ | birmanSchwingerThreshold A S n = γ}.Finite := hidx_a.subset hthr_sub
    refine ⟨hfin_thr, fun hfin ↦ ?_⟩
    have hunion_idx : hidx_a.toFinset = hidx_0.toFinset ∪ hfin.toFinset := by
      ext k
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq,
        birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp k
          hγ,
        hμ_lt_a_iff k]
      constructor
      · intro hk
        rcases hk.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, fun h ↦ (hfd h).elim⟩
      · rintro (hlt | ⟨heq, _⟩)
        · exact hlt.le
        · exact heq.le
    have hdisj_idx : Disjoint hidx_0.toFinset hfin.toFinset := by
      rw [Finset.disjoint_left]
      intro k hk0 hkf
      have hlt : pencilMinimax A S k γ < 0 := hidx_0.mem_toFinset.mp hk0
      have heq : pencilMinimax A S k γ = 0 := ((birmanSchwingerThreshold_eq_iff hA hε hA_gap
        hAinv_mem hAinv_right hAinv_left hS hcomp k hγ).mp (hfin.mem_toFinset.mp hkf)).1
      linarith
    have hcard_idx_split : hidx_a.toFinset.card = hidx_0.toFinset.card + hfin.toFinset.card := by
      rw [hunion_idx, Finset.card_union_of_disjoint hdisj_idx]
    have hsub_ev : hfin_0.toFinset ⊆ hfin_a.toFinset := fun lam hlam ↦ by
      rw [hfin_0.mem_toFinset, mem_pencilEigenvaluesBelow_iff] at hlam
      rw [hfin_a.mem_toFinset, mem_pencilEigenvaluesBelow_iff]
      exact ⟨hlam.1.trans ha_pos, hlam.2⟩
    have hsum_split :
        ∑ lam ∈ hfin_a.toFinset \ hfin_0.toFinset,
          Module.finrank ℝ (P.subScalar lam).ker +
        ∑ lam ∈ hfin_0.toFinset,
          Module.finrank ℝ (P.subScalar lam).ker =
        ∑ lam ∈ hfin_a.toFinset,
          Module.finrank ℝ (P.subScalar lam).ker :=
      Finset.sum_sdiff hsub_ev
    have hsdiff_sum : ∑ lam ∈ hfin_a.toFinset \ hfin_0.toFinset,
        Module.finrank ℝ (P.subScalar lam).ker = Module.finrank ℝ P.ker := by
      by_cases h0_ker : (P.subScalar 0).ker = ⊥
      · have hempty : hfin_a.toFinset \ hfin_0.toFinset = ∅ := by
          ext lam
          simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, mem_pencilEigenvaluesBelow_iff,
            Finset.notMem_empty, iff_false]
          rintro ⟨hlam, hnot0⟩
          have hle0 : lam ≤ 0 := hno_pos lam hlam
          rcases hle0.lt_or_eq with hlt0 | rfl
          · exact hnot0 ⟨hlt0, hlam.2⟩
          · exact hlam.2 h0_ker
        rw [hempty, Finset.sum_empty, ← subScalar_zero_ker P, h0_ker, finrank_bot]
      · have hsdiff_eq : hfin_a.toFinset \ hfin_0.toFinset = {0} := by
          ext lam
          simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, mem_pencilEigenvaluesBelow_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hlam, hnot0⟩
            have hle0 : lam ≤ 0 := hno_pos lam hlam
            rcases hle0.lt_or_eq with hlt0 | rfl
            · exact (hnot0 ⟨hlt0, hlam.2⟩).elim
            · rfl
          · rintro rfl
            exact ⟨⟨ha_pos, h0_ker⟩, fun ⟨hlt, _⟩ ↦ (lt_irrefl 0 hlt).elim⟩
        rw [hsdiff_eq, Finset.sum_singleton, subScalar_zero_ker]
    have ha_eq := hcard_a hidx_a
    have h0_eq := hcard_0 hidx_0
    dsimp [P] at hsum_split hsdiff_sum
    omega

/-- Finiteness of `{n : ℕ | 1 < birmanSchwingerThreshold A S n}`
(`\label{thm:birman-schwinger-principle}`(ii)). -/
theorem finite_one_lt_birmanSchwingerThreshold {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    {n : ℕ | 1 < birmanSchwingerThreshold A S n}.Finite := by
  have hfin_ev := finite_pencilEigenvaluesBelow hA hε hA_gap hAinv_mem hAinv_right hAinv_left
    hS hcomp zero_lt_one (Or.inl le_rfl)
  obtain ⟨hfin_idx, _⟩ := sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt hA hε hA_gap
    hAinv_mem hAinv_right hAinv_left hS hcomp zero_lt_one (Or.inl le_rfl) hfin_ev
  refine hfin_idx.subset fun n hn ↦ ?_
  exact (pencilMinimax_one_lt_zero_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp
    n).mpr hn

/-- **First Birman--Schwinger multiplicity counting identity**
(`\label{thm:birman-schwinger-principle}`(ii)):
the total geometric multiplicity of negative eigenvalues of `birmanSchwingerPencil A S 1` equals
`#{n : ℕ | 1 < birmanSchwingerThreshold A S n}`. -/
theorem sum_finrank_ker_neg_eq_card_one_lt_threshold {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (hfin_neg : (pencilEigenvaluesBelow (birmanSchwingerPencil A S 1) 0).Finite)
    (hfin_thr : {n : ℕ | 1 < birmanSchwingerThreshold A S n}.Finite) :
    ∑ lam ∈ hfin_neg.toFinset,
        Module.finrank ℝ ((birmanSchwingerPencil A S 1).subScalar lam).ker =
      hfin_thr.toFinset.card := by
  have hset_eq : {n : ℕ | pencilMinimax A S n 1 < 0} =
      {n : ℕ | 1 < birmanSchwingerThreshold A S n} := by
    ext n
    exact pencilMinimax_one_lt_zero_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp n
  obtain ⟨hfin_idx, hcard⟩ := sum_finrank_ker_subScalar_eq_card_pencilMinimax_lt hA hε hA_gap
    hAinv_mem hAinv_right hAinv_left hS hcomp zero_lt_one (Or.inl le_rfl) hfin_neg
  rw [hcard hfin_idx]
  congr 1
  ext n
  simp [hset_eq]

/-- **Second Birman--Schwinger multiplicity counting identity**
(`\label{thm:birman-schwinger-principle}`(ii)):
`#{n : ℕ | 1 < birmanSchwingerThreshold A S n}` equals the total geometric multiplicity of
eigenvalues exceeding `1` of `birmanSchwingerOp Ainv S`. -/
theorem card_one_lt_threshold_eq_sum_finrank_eigenspace_gt_one
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (hfin_thr : {n : ℕ | 1 < birmanSchwingerThreshold A S n}.Finite)
    (hfin_Q : (birmanSchwingerEigenvaluesAbove (birmanSchwingerOp Ainv S) 1).Finite) :
    hfin_thr.toFinset.card =
      ∑ γ ∈ hfin_Q.toFinset,
        Module.finrank ℝ
          (Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ) := by
  classical
  let Q := birmanSchwingerOp Ainv S
  let fib : ℝ → Finset ℕ := fun γ ↦
    hfin_thr.toFinset.filter fun n ↦ birmanSchwingerThreshold A S n = γ
  have hpart : hfin_thr.toFinset = hfin_Q.toFinset.biUnion fib := by
    ext n
    simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_ofPred_eq, mem_birmanSchwingerEigenvaluesAbove_iff]
    constructor
    · intro hn
      have hpos : 0 < birmanSchwingerThreshold A S n := lt_trans zero_lt_one hn
      have hker := ker_birmanSchwingerPencil_threshold_ne_bot hA hε hA_gap hAinv_mem hAinv_right
        hAinv_left hS hcomp hpos
      have heig := (ker_birmanSchwingerPencil_ne_bot_iff hAinv_mem hAinv_right hAinv_left
        hpos).mp hker
      exact ⟨birmanSchwingerThreshold A S n, ⟨hn, heig⟩, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩
      exact hn
  have hdisj : (hfin_Q.toFinset : Set ℝ).PairwiseDisjoint fib := by
    intro γ₁ _ γ₂ _ hne
    change Disjoint (fib γ₁) (fib γ₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne (((Finset.mem_filter.mp hn₁).2).symm.trans (Finset.mem_filter.mp hn₂).2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun γ hγQ ↦ ?_
  have hγ_gt_1 : 1 < γ := (hfin_Q.mem_toFinset.mp hγQ).1
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ_gt_1
  obtain ⟨hfin_fib, hcard_fib⟩ := card_birmanSchwingerThreshold_eq hA hε hA_gap hAinv_mem
    hAinv_right hAinv_left hS hcomp hγ_pos
  have hfib_eq : fib γ = hfin_fib.toFinset := by
    ext n
    simp only [fib, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hγ_gt_1, h⟩⟩
  rw [hfib_eq, hcard_fib hfin_fib,
    finrank_ker_birmanSchwingerPencil_eq hAinv_mem hAinv_right hAinv_left hγ_pos]

/-- **Birman--Schwinger negative-eigenvalue counting formula**
(`\label{thm:birman-schwinger-principle}`(ii)):
`∑_{λ < 0} finrank ker(L_1 - λ I) = ∑_{γ > 1} finrank (eigenspace Q γ)`. -/
theorem sum_finrank_ker_neg_eq_sum_finrank_eigenspace_gt_one
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (hfin_neg : (pencilEigenvaluesBelow (birmanSchwingerPencil A S 1) 0).Finite)
    (hfin_Q : (birmanSchwingerEigenvaluesAbove (birmanSchwingerOp Ainv S) 1).Finite) :
    ∑ lam ∈ hfin_neg.toFinset,
        Module.finrank ℝ ((birmanSchwingerPencil A S 1).subScalar lam).ker =
      ∑ γ ∈ hfin_Q.toFinset,
        Module.finrank ℝ
          (Module.End.eigenspace (birmanSchwingerOp Ainv S : Module.End ℝ H) γ) := by
  have hfin_thr := finite_one_lt_birmanSchwingerThreshold hA hε hA_gap hAinv_mem hAinv_right
    hAinv_left hS hcomp
  rw [sum_finrank_ker_neg_eq_card_one_lt_threshold hA hε hA_gap hAinv_mem hAinv_right hAinv_left
      hS hcomp hfin_neg hfin_thr,
    card_one_lt_threshold_eq_sum_finrank_eigenspace_gt_one hA hε hA_gap hAinv_mem hAinv_right
      hAinv_left hS hcomp hfin_thr hfin_Q]

end MultiplicityIdentity

end LinearPMap
