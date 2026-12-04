module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Principle

/-!
# Operator-Norm Stability Trichotomy for Self-Adjoint Operator Pencils

Completion of `\label{thm:birman-schwinger-principle}`(iii):
* Spectral norm eigenvalue attainment for compact self-adjoint nonnegative operators and the
  unbounded ground-state spectrum identity `sInf (birmanSchwingerPencil A S γ).spectrum =
  pencilMinimax A S 0 γ`.
* Operator-norm stability trichotomy (`[Nontrivial H]`):
  - **(a) Supercritical instability:** `(pencilEigenvaluesBelow L_1 0).Nonempty ↔
    pencilMinimax A S 0 1 < 0 ↔ 1 < ‖birmanSchwingerOp Ainv S‖`.
  - **(b) Critical threshold:** `pencilMinimax A S 0 1 = 0 ↔ (L_1.ker ≠ ⊥ ∧ ∀ x, 0 ≤ ⟪x, L_1 x⟫_ℝ) ↔
    ‖birmanSchwingerOp Ainv S‖ = 1`.
  - **(c) Subcritical stability:** `0 < pencilMinimax A S 0 1 ↔ (∃ δ > 0, ∀ x, δ * ‖x‖ ^ 2 ≤
    ⟪x, L_1 x⟫_ℝ) ↔ (∃ δ > 0, Set.Iio δ ⊆ L_1.resolventSet) ↔ 0 < sInf L_1.spectrum ↔
    ‖birmanSchwingerOp Ainv S‖ < 1`.

## Main declarations

* `LinearPMap.pencilMinimax_zero_mul_norm_sq_le`,
  `LinearPMap.Iio_pencilMinimax_zero_subset_resolventSet`,
  `LinearPMap.isLeast_spectrum_pencilMinimax_zero`,
  `LinearPMap.csInf_spectrum_eq_pencilMinimax_zero`
* `LinearPMap.pencilEigenvaluesBelow_zero_nonempty_iff_pencilMinimax_lt_zero`,
  `LinearPMap.pencilMinimax_zero_one_lt_zero_iff_one_lt_norm`,
  `LinearPMap.pencilEigenvaluesBelow_zero_nonempty_iff_one_lt_norm`
* `LinearPMap.pencilMinimax_zero_one_eq_zero_iff_ker_ne_bot_and_nonneg`,
  `LinearPMap.pencilMinimax_zero_one_eq_zero_iff_norm_eq_one`
* `LinearPMap.pencilMinimax_zero_one_pos_iff_coercive`,
  `LinearPMap.pencilMinimax_zero_one_pos_iff_exists_Iio_subset_resolventSet`,
  `LinearPMap.pencilMinimax_zero_one_pos_iff_csInf_spectrum_pos`,
  `LinearPMap.pencilMinimax_zero_one_pos_iff_norm_lt_one`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section StabilityTrichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Spectral norm of compact nonnegative self-adjoint operators & unbounded spectrum -/

omit [CompleteSpace H] in
/-- Every eigenvalue `γ` of a bounded nonnegative operator `Q : H →L[ℝ] H` satisfies
`0 ≤ γ ∧ γ ≤ ‖Q‖`. -/
lemma nonneg_and_le_opNorm_of_hasEigenvalue {Q : H →L[ℝ] H}
    (hQ_nonneg : ∀ y : H, 0 ≤ ⟪y, Q y⟫_ℝ) {γ : ℝ}
    (hγ : Module.End.HasEigenvalue (Q : Module.End ℝ H) γ) :
    0 ≤ γ ∧ γ ≤ ‖Q‖ := by
  obtain ⟨v, hv_eig, hv0⟩ := hγ.exists_hasEigenvector
  have hQv : Q v = γ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have h0 : 0 ≤ γ * ‖v‖ ^ 2 := by
    have h := hQ_nonneg v
    rwa [hQv, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hγ_nonneg : 0 ≤ γ := nonneg_of_mul_nonneg_left h0 hv_pos
  have hnorm : γ * ‖v‖ ≤ ‖Q‖ * ‖v‖ := by
    have h := Q.le_opNorm v
    rwa [hQv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nonneg] at h
  exact ⟨hγ_nonneg, le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hv0)⟩

/-- If `Q : H →L[ℝ] H` is compact, self-adjoint, nonnegative, and nonzero, then `‖Q‖` is an
eigenvalue of `Q`. -/
lemma hasEigenvalue_opNorm_of_compact_nonneg {Q : H →L[ℝ] H} (hQ_comp : IsCompactOperator Q)
    (hQ_sa : IsSelfAdjoint Q) (hQ_nonneg : ∀ y : H, 0 ≤ ⟪y, Q y⟫_ℝ) (hQ_ne : Q ≠ 0) :
    Module.End.HasEigenvalue (Q : Module.End ℝ H) ‖Q‖ := by
  classical
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  have hQ_sym : (Q : H →ₗ[ℝ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ_sa
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hQ_comp hQ_sym
  have hnu_bounds : ∀ i : s, 0 ≤ nu i ∧ nu i ≤ ‖Q‖ := fun i ↦
    nonneg_and_le_opNorm_of_hasEigenvalue hQ_nonneg
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
  by_contra hnot_eig
  have hfin := hQ_comp.finite_eigenvalues_norm_ge (half_pos hQ_pos)
  let M : ℝ := max (‖Q‖ / 2)
    (if hne : hfin.toFinset.Nonempty then hfin.toFinset.max' hne else 0)
  have hM_lt : M < ‖Q‖ := by
    dsimp [M]
    refine max_lt (half_lt_self hQ_pos) ?_
    split_ifs with hne
    · have hμ_mem := hfin.toFinset.max'_mem hne
      obtain ⟨hμ_eig, -⟩ := hfin.mem_toFinset.mp hμ_mem
      exact lt_of_le_of_ne (nonneg_and_le_opNorm_of_hasEigenvalue hQ_nonneg hμ_eig).2
        fun heq ↦ hnot_eig (heq ▸ hμ_eig)
    · exact hQ_pos
  have hnu_le_M : ∀ i : s, nu i ≤ M := fun i ↦ by
    by_cases hge : ‖Q‖ / 2 ≤ nu i
    · have hmem : nu i ∈ hfin.toFinset := by
        rw [hfin.mem_toFinset]
        exact ⟨Module.End.hasEigenvalue_of_hasEigenvector (hev i),
          by rw [Real.norm_eq_abs, abs_of_nonneg (hnu_bounds i).1]; exact hge⟩
      have hne : hfin.toFinset.Nonempty := ⟨nu i, hmem⟩
      refine le_trans (hfin.toFinset.le_max' (nu i) hmem) ?_
      dsimp [M]
      rw [dite_eq_left hne]
      exact le_max_right _ _
    · exact le_trans (le_of_not_ge hge) (le_max_left _ _)
  have hM_nonneg : 0 ≤ M := le_trans (half_pos hQ_pos).le (le_max_left _ _)
  have hQ_le_M : ‖Q‖ ≤ M := by
    refine Q.opNorm_le_bound hM_nonneg fun y ↦ ?_
    have hb_eig : ∀ i : s, Q (b i) = nu i • b i := fun i ↦ by
      rw [hb_coe]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
    have hsum_Qy := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul Q b nu hb_eig y
    have hsum_Qy_norm : HasSum (fun i : s ↦ (nu i * b.repr y i) ^ 2) (‖Q y‖ ^ 2) := by
      have hrepr_Qy : ∀ i : s, b.repr (Q y) i = nu i * b.repr y i := fun i ↦ by
        rw [b.repr_apply_apply]
        have h := hsum_Qy.mapL (innerSL ℝ (b i))
        have hsum_i : HasSum (fun j : s ↦ if j = i then nu i * b.repr y i else 0)
            ⟪b i, Q y⟫_ℝ := by
          refine h.congr_fun fun j ↦ ?_
          change _ = ⟪b i, nu j • b.repr y j • b j⟫_ℝ
          rw [real_inner_smul_right, real_inner_smul_right]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
              mul_one]
          · rw [ite_eq_right hji, b.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
        exact hsum_i.unique (hasSum_ite_eq i (nu i * b.repr y i))
      have hparseval : HasSum (fun i : s ↦ (b.repr (Q y) i) ^ 2) (‖Q y‖ ^ 2) := by
        have h := (b.hasSum_repr (Q y)).mapL (innerSL ℝ (Q y))
        have h1 : HasSum (fun i : s ↦ (b.repr (Q y) i) ^ 2) ⟪Q y, Q y⟫_ℝ := by
          refine h.congr_fun fun i ↦ ?_
          change (b.repr (Q y) i) ^ 2 = ⟪Q y, b.repr (Q y) i • b i⟫_ℝ
          have hr : ⟪Q y, b i⟫_ℝ = b.repr (Q y) i := by rw [real_inner_comm, b.repr_apply_apply]
          rw [real_inner_smul_right, hr, sq]
        rwa [real_inner_self_eq_norm_sq] at h1
      exact hparseval.congr_fun fun i ↦ by rw [hrepr_Qy i]
    have hsum_norm : HasSum (fun i : s ↦ (b.repr y i) ^ 2) (‖y‖ ^ 2) := by
      have h := (b.hasSum_repr y).mapL (innerSL ℝ y)
      have h1 : HasSum (fun i : s ↦ (b.repr y i) ^ 2) ⟪y, y⟫_ℝ := by
        refine h.congr_fun fun i ↦ ?_
        change (b.repr y i) ^ 2 = ⟪y, b.repr y i • b i⟫_ℝ
        have hrepr : ⟪y, b i⟫_ℝ = b.repr y i := by rw [real_inner_comm, b.repr_apply_apply]
        rw [real_inner_smul_right, hrepr, sq]
      rwa [real_inner_self_eq_norm_sq] at h1
    have hsum_M2 : HasSum (fun i : s ↦ M ^ 2 * (b.repr y i) ^ 2) (M ^ 2 * ‖y‖ ^ 2) :=
      hsum_norm.mul_left (M ^ 2)
    have hsq_le : ‖Q y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
      refine hasSum_le (fun i ↦ ?_) hsum_Qy_norm hsum_M2
      rw [mul_pow]
      have hnu2 : (nu i) ^ 2 ≤ M ^ 2 := by
        nlinarith [(hnu_bounds i).1, hnu_le_M i]
      exact mul_le_mul_of_nonneg_right hnu2 (sq_nonneg _)
    have h2 : ‖Q y‖ * ‖Q y‖ ≤ (M * ‖y‖) * (M * ‖y‖) := by nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) h2
  linarith

omit [CompleteSpace H] in
/-- Ground-state quadratic form lower bound: for every `x : A.domain`,
`pencilMinimax A S 0 γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ`. -/
theorem pencilMinimax_zero_mul_norm_sq_le {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    (S : H →L[ℝ] H) (γ : ℝ) (x : A.domain) :
    pencilMinimax A S 0 γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ := by
  by_cases hx0 : (x : H) = 0
  · rw [hx0, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    let u : (birmanSchwingerPencil A S γ).domain :=
      ⟨‖(x : H)‖⁻¹ • (x : H), A.domain.smul_mem _ x.2⟩
    have hu1 : ‖(u : H)‖ = 1 := by
      change ‖‖(x : H)‖⁻¹ • (x : H)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have htop : (u : H) ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top
    have hlo : pencilMinimax A S 0 γ ≤ ⟪(u : H), birmanSchwingerPencil A S γ u⟫_ℝ := by
      rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
      exact csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ ⊤) ⟨u, htop, hu1, rfl⟩
    have hu_eq : u = ‖(x : H)‖⁻¹ • (⟨x.1, x.2⟩ : (birmanSchwingerPencil A S γ).domain) := rfl
    have hLu : birmanSchwingerPencil A S γ u = ‖(x : H)‖⁻¹ • birmanSchwingerPencil A S γ x := by
      change (birmanSchwingerPencil A S γ).toFun u = _
      rw [hu_eq, (birmanSchwingerPencil A S γ).toFun.map_smul]
      rfl
    have hinner_u : ⟪(u : H), birmanSchwingerPencil A S γ u⟫_ℝ =
        (‖(x : H)‖ ^ 2)⁻¹ * ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ := by
      rw [hLu]
      change ⟪‖(x : H)‖⁻¹ • (x : H), ‖(x : H)‖⁻¹ • birmanSchwingerPencil A S γ x⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner_u] at hlo
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖(x : H)‖)
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at hmul

/-- Every scalar strictly below `pencilMinimax A S 0 γ` lies in the resolvent set of
`birmanSchwingerPencil A S γ`. -/
theorem Iio_pencilMinimax_zero_subset_resolventSet {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (γ : ℝ) :
    Set.Iio (pencilMinimax A S 0 γ) ⊆ (birmanSchwingerPencil A S γ).resolventSet := by
  intro z hz
  rw [Set.mem_Iio] at hz
  let P := birmanSchwingerPencil A S γ
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  refine hP_sa.mem_resolventSet_of_norm_le (sub_pos.mpr hz) fun x ↦ ?_
  by_cases hx0 : (x : H) = 0
  · have hx_sub : x = 0 := Subtype.ext hx0
    subst hx_sub
    simp
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    have hlo : pencilMinimax A S 0 γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), P x⟫_ℝ :=
      pencilMinimax_zero_mul_norm_sq_le hA_gap S γ ⟨x.1, x.2⟩
    have hinner : (pencilMinimax A S 0 γ - z) * ‖(x : H)‖ ^ 2 ≤
        ⟪(x : H), P x - z • (x : H)⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    have hcs : ⟪(x : H), P x - z • (x : H)⟫_ℝ ≤ ‖(x : H)‖ * ‖z • (x : H) - P x‖ := by
      rw [norm_sub_rev]
      exact real_inner_le_norm _ _
    nlinarith

omit [CompleteSpace H] in
private lemma exists_apply_right_inv_ne_zero [Nontrivial H] {A : H →ₗ.[ℝ] H}
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) :
    ∃ y₀ : H, Ainv y₀ ≠ 0 := by
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u; have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1; exact h1.symm.trans h2
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  exact ⟨y₀, fun h0 ↦ hy₀ (hinj (by rw [h0, Ainv.map_zero]))⟩

omit [CompleteSpace H] in
private lemma le_pencilMinimax_zero_of_forall_unit [Nontrivial H] {A : H →ₗ.[ℝ] H}
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) (γ c : ℝ)
    (hc : ∀ x : (birmanSchwingerPencil A S γ).domain, ‖(x : H)‖ = 1 →
      c ≤ ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ) :
    c ≤ pencilMinimax A S 0 γ := by
  obtain ⟨y₀, hAy₀⟩ := exists_apply_right_inv_ne_zero hAinv_mem hAinv_right
  let u₀ : (birmanSchwingerPencil A S γ).domain :=
    ⟨‖Ainv y₀‖⁻¹ • Ainv y₀, A.domain.smul_mem _ (hAinv_mem y₀)⟩
  have hu₀1 : ‖(u₀ : H)‖ = 1 := by
    change ‖‖Ainv y₀‖⁻¹ • Ainv y₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAy₀)]
  rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
  refine le_csInf ⟨_, u₀, Submodule.mem_top, hu₀1, rfl⟩ ?_
  rintro _ ⟨x, -, hx1, rfl⟩
  exact hc x hx1

/-- **Least element of the unbounded operator spectrum**: on `[Nontrivial H]`,
`pencilMinimax A S 0 γ` is the least element of `(birmanSchwingerPencil A S γ).spectrum`. -/
theorem isLeast_spectrum_pencilMinimax_zero [Nontrivial H] {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (γ : ℝ) :
    IsLeast (birmanSchwingerPencil A S γ).spectrum (pencilMinimax A S 0 γ) := by
  let P := birmanSchwingerPencil A S γ
  let μ := pencilMinimax A S 0 γ
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [P.mem_spectrum_iff]
    intro hres
    let R : H →L[ℝ] H := -P.resolvent μ
    have hR_sa : IsSelfAdjoint R := (hP_sa.isSelfAdjoint_resolvent hres rfl).neg
    have hR_pos : ∀ y : H, 0 ≤ ⟪y, R y⟫_ℝ := fun y ↦ by
      let u : P.domain := ⟨P.resolvent μ y, P.resolvent_mem_domain hres y⟩
      have hu_eq : P u - μ • (u : H) = -y := by
        have h := P.smul_sub_apply_resolvent hres y
        change μ • (u : H) - P u = y at h
        rw [← h]; abel
      have hlo : μ * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), P u⟫_ℝ :=
        pencilMinimax_zero_mul_norm_sq_le hA_gap S γ ⟨u.1, u.2⟩
      have hinner : 0 ≤ ⟪(u : H), P u - μ • (u : H)⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith
      rw [hu_eq, inner_neg_right] at hinner
      change 0 ≤ ⟪y, -(P.resolvent μ y)⟫_ℝ
      rw [inner_neg_right, real_inner_comm]
      exact hinner
    obtain ⟨y₀, hAy₀⟩ := exists_apply_right_inv_ne_zero hAinv_mem hAinv_right
    have hR_ne : R ≠ 0 := by
      intro hR0
      let x₀ : P.domain := ⟨Ainv y₀, hAinv_mem y₀⟩
      have hleft := P.resolvent_smul_sub_apply hres x₀
      have hneg : R (μ • (x₀ : H) - P x₀) = -(x₀ : H) := by
        change -(P.resolvent μ (μ • (x₀ : H) - P x₀)) = -(x₀ : H)
        rw [hleft]
      rw [hR0, _root_.zero_apply, eq_comm, neg_eq_zero] at hneg
      exact hAy₀ hneg
    have hR_norm_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR_ne
    let δ : ℝ := (2 * ‖R‖)⁻¹
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hquad_strict : ∀ x : P.domain, ‖(x : H)‖ = 1 →
        (μ + δ) ≤ ⟪(x : H), P x⟫_ℝ := by
      intro x hx1
      let y : H := P x - μ • (x : H)
      have hRy : R y = (x : H) := by
        dsimp [R, y]
        rw [← neg_sub, ContinuousLinearMap.map_neg, _root_.neg_apply, neg_neg]
        exact P.resolvent_smul_sub_apply hres x
      have hcs := norm_apply_sq_le_opNorm_mul_inner hR_sa hR_pos y
      have hinner_Ry : ⟪y, R y⟫_ℝ = ⟪(x : H), P x⟫_ℝ - μ := by
        rw [hRy, real_inner_comm]
        dsimp [y]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1]
        ring
      rw [hinner_Ry, hRy, hx1, one_pow] at hcs
      have hinv : (2 * ‖R‖)⁻¹ ≤ ‖R‖⁻¹ :=
        inv_anti₀ hR_norm_pos (by linarith)
      have hge : ‖R‖⁻¹ ≤ ⟪(x : H), P x⟫_ℝ - μ :=
        (inv_le_iff_one_le_mul₀ hR_norm_pos).mpr (by linarith)
      dsimp [δ]
      linarith
    have hμ_ge : μ + δ ≤ μ :=
      le_pencilMinimax_zero_of_forall_unit hAinv_mem hAinv_right γ (μ + δ) hquad_strict
    linarith
  · by_contra hlt
    push Not at hlt
    exact (P.mem_spectrum_iff z).mp hz
      (Iio_pencilMinimax_zero_subset_resolventSet hA hA_gap hS γ hlt)

/-- **Infimum of the unbounded operator spectrum equals `pencilMinimax A S 0 γ`**
(`[Nontrivial H]`):
`sInf (birmanSchwingerPencil A S γ).spectrum = pencilMinimax A S 0 γ`. -/
theorem csInf_spectrum_eq_pencilMinimax_zero [Nontrivial H] {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (γ : ℝ) :
    sInf (birmanSchwingerPencil A S γ).spectrum = pencilMinimax A S 0 γ :=
  (isLeast_spectrum_pencilMinimax_zero hA hA_gap hAinv_mem hAinv_right hS γ).csInf_eq

/-! ### Operator-norm stability trichotomy (`\label{thm:birman-schwinger-principle}`(iii)) -/

/-- **(a.1) Negative-eigenvalue criterion via `pencilMinimax A S 0 1`**
(`\label{thm:birman-schwinger-principle}`(iii)(a)):
`birmanSchwingerPencil A S 1` has a negative eigenvalue if and only if
`pencilMinimax A S 0 1 < 0`. -/
theorem pencilEigenvaluesBelow_zero_nonempty_iff_pencilMinimax_lt_zero
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    (pencilEigenvaluesBelow (birmanSchwingerPencil A S 1) 0).Nonempty ↔
      pencilMinimax A S 0 1 < 0 := by
  let L1 := birmanSchwingerPencil A S 1
  constructor
  · rintro ⟨lam, hlam_lt, hker_ne⟩
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨xu, hxu_coe, hxu_eq⟩ := LinearPMap.mem_ker_iff.mp hv_ker
    rw [subScalar_apply, sub_eq_zero] at hxu_eq
    let xA : A.domain := ⟨xu.1, (subScalar_domain L1 lam) ▸ xu.2⟩
    have hxA_ne : (xA : H) ≠ 0 := by rw [show (xA : H) = v from hxu_coe.symm]; exact hv0
    have hpos : 0 < ‖(xA : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxA_ne)
    have hlo := pencilMinimax_zero_mul_norm_sq_le hA_gap S 1 xA
    have hLx : birmanSchwingerPencil A S 1 xA = lam • (xA : H) := hxu_eq
    rw [hLx, real_inner_smul_right, real_inner_self_eq_norm_sq] at hlo
    have hle : pencilMinimax A S 0 1 ≤ lam := le_of_mul_le_mul_right hlo hpos
    exact hle.trans_lt hlam_lt
  · intro hlt
    obtain ⟨e, he_orth, he_eig⟩ := exists_orthonormal_eigenvectors_pencilMinimax hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp zero_lt_one hlt (Or.inl le_rfl)
    let e0 := e 0
    have he0_ne : (e0 : H) ≠ 0 := norm_ne_zero_iff.mp (by rw [he_orth.1 0]; norm_num)
    have he0_ker : (e0 : H) ∈ (L1.subScalar (pencilMinimax A S 0 1)).ker := by
      refine LinearPMap.mem_ker_iff.mpr
        ⟨⟨e0.1, (subScalar_domain L1 (pencilMinimax A S 0 1)).symm ▸ e0.2⟩, rfl, ?_⟩
      rw [subScalar_apply, sub_eq_zero]
      exact he_eig 0
    exact ⟨pencilMinimax A S 0 1, hlt,
      fun hb ↦ he0_ne ((Submodule.mem_bot ℝ).mp (hb ▸ he0_ker))⟩

/-- **(a.2) Supercritical instability criterion**
(`\label{thm:birman-schwinger-principle}`(iii)(a)):
`pencilMinimax A S 0 1 < 0 ↔ 1 < ‖birmanSchwingerOp Ainv S‖`. -/
theorem pencilMinimax_zero_one_lt_zero_iff_one_lt_norm
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    pencilMinimax A S 0 1 < 0 ↔ 1 < ‖birmanSchwingerOp Ainv S‖ := by
  let Q := birmanSchwingerOp Ainv S
  have hA_nonneg : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ := fun x ↦
    le_trans (by positivity) (hA_gap x)
  have hQ_sa := isSelfAdjoint_birmanSchwingerOp hA hAinv_mem hAinv_right hS
  have hQ_nonneg := inner_birmanSchwingerOp_nonneg hA_nonneg hAinv_mem hAinv_right hS
  have hQ_comp := isCompactOperator_birmanSchwingerOp hcomp
  rw [pencilMinimax_one_lt_zero_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp 0]
  constructor
  · intro hgt1
    have hpos : 0 < birmanSchwingerThreshold A S 0 := lt_trans zero_lt_one hgt1
    have hker := ker_birmanSchwingerPencil_threshold_ne_bot hA hε hA_gap hAinv_mem hAinv_right
      hAinv_left hS hcomp hpos
    have heig := (ker_birmanSchwingerPencil_ne_bot_iff hAinv_mem hAinv_right hAinv_left
      hpos).mp hker
    exact hgt1.trans_le (nonneg_and_le_opNorm_of_hasEigenvalue hQ_nonneg heig).2
  · intro hnorm_gt
    have hQ_ne : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hnorm_gt)
    have heig_norm := hasEigenvalue_opNorm_of_compact_nonneg hQ_comp hQ_sa hQ_nonneg hQ_ne
    have hfin_thr := finite_one_lt_birmanSchwingerThreshold hA hε hA_gap hAinv_mem hAinv_right
      hAinv_left hS hcomp
    have hfin_Q := finite_birmanSchwingerEigenvaluesAbove hQ_comp zero_lt_one
    have hcard := card_one_lt_threshold_eq_sum_finrank_eigenspace_gt_one hA hε hA_gap hAinv_mem
      hAinv_right hAinv_left hS hcomp hfin_thr hfin_Q
    have hmem_Q : ‖Q‖ ∈ hfin_Q.toFinset :=
      hfin_Q.mem_toFinset.mpr ⟨hnorm_gt, heig_norm⟩
    have hfd_eig : FiniteDimensional ℝ (Module.End.eigenspace (Q : Module.End ℝ H) ‖Q‖) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hQ_comp ‖Q‖
        (lt_trans zero_lt_one hnorm_gt).ne'
    have hpos_eig : 0 < Module.finrank ℝ (Module.End.eigenspace (Q : Module.End ℝ H) ‖Q‖) :=
      @Module.finrank_pos_iff_of_free ℝ _ _ _ _ |>.mpr
        (Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp heig_norm))
    have hle_sum : Module.finrank ℝ (Module.End.eigenspace (Q : Module.End ℝ H) ‖Q‖) ≤
        ∑ γ ∈ hfin_Q.toFinset,
          Module.finrank ℝ (Module.End.eigenspace (Q : Module.End ℝ H) γ) :=
      Finset.single_le_sum
        (f := fun γ ↦ Module.finrank ℝ (Module.End.eigenspace (Q : Module.End ℝ H) γ))
        (fun _ _ ↦ Nat.zero_le _) hmem_Q
    have hsum_pos : 0 < ∑ γ ∈ hfin_Q.toFinset,
        Module.finrank ℝ (Module.End.eigenspace (Q : Module.End ℝ H) γ) :=
      lt_of_lt_of_le hpos_eig hle_sum
    rw [← hcard, Finset.card_pos] at hsum_pos
    obtain ⟨n, hn⟩ := hsum_pos
    have hn_gt : 1 < birmanSchwingerThreshold A S n := hfin_thr.mem_toFinset.mp hn
    exact hn_gt.trans_le
      (birmanSchwingerThreshold_anti hA hε hA_gap hAinv_mem hAinv_right hS (Nat.zero_le n))

/-- **(a.3) Negative-eigenvalue existence via `‖Q‖ > 1`**
(`\label{thm:birman-schwinger-principle}`(iii)(a)). -/
theorem pencilEigenvaluesBelow_zero_nonempty_iff_one_lt_norm
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    (pencilEigenvaluesBelow (birmanSchwingerPencil A S 1) 0).Nonempty ↔
      1 < ‖birmanSchwingerOp Ainv S‖ :=
  (pencilEigenvaluesBelow_zero_nonempty_iff_pencilMinimax_lt_zero hA hε hA_gap hAinv_mem
    hAinv_right hAinv_left hS hcomp).trans
    (pencilMinimax_zero_one_lt_zero_iff_one_lt_norm hA hε hA_gap hAinv_mem hAinv_right hAinv_left
      hS hcomp)

/-- **(b.1) Critical ground-state characterization**
(`\label{thm:birman-schwinger-principle}`(iii)(b)):
on `[Nontrivial H]`, `pencilMinimax A S 0 1 = 0` if and only if `0` is the least eigenvalue of `L_1`
(`(birmanSchwingerPencil A S 1).ker ≠ ⊥` and `0 ≤ ⟪x, L_1 x⟫_ℝ` on `A.domain`). -/
theorem pencilMinimax_zero_one_eq_zero_iff_ker_ne_bot_and_nonneg [Nontrivial H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    pencilMinimax A S 0 1 = 0 ↔
      (birmanSchwingerPencil A S 1).ker ≠ ⊥ ∧
        ∀ x : A.domain, 0 ≤ ⟪(x : H), birmanSchwingerPencil A S 1 x⟫_ℝ := by
  constructor
  · intro h0
    have hn_dim : FiniteDimensional ℝ H → 0 < Module.finrank ℝ H := fun _ ↦
      Module.finrank_pos
    have hthr1 : birmanSchwingerThreshold A S 0 = 1 :=
      (birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp
        0 zero_lt_one).mpr ⟨h0, hn_dim⟩
    have hker := ker_birmanSchwingerPencil_threshold_ne_bot hA hε hA_gap hAinv_mem hAinv_right
      hAinv_left hS hcomp (n := 0) (by rw [hthr1]; exact zero_lt_one)
    rw [hthr1] at hker
    refine ⟨hker, fun x ↦ ?_⟩
    have hlo := pencilMinimax_zero_mul_norm_sq_le hA_gap S 1 x
    rwa [h0, zero_mul] at hlo
  · rintro ⟨hker, hnonneg⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      obtain ⟨xu, hxu_coe, hxu_eq⟩ := LinearPMap.mem_ker_iff.mp hv_ker
      have hpos : 0 < ‖(xu : H)‖ := norm_pos_iff.mpr (by rw [← hxu_coe]; exact hv0)
      let u : (birmanSchwingerPencil A S 1).domain :=
        ⟨‖(xu : H)‖⁻¹ • (xu : H), (birmanSchwingerPencil A S 1).domain.smul_mem _ xu.2⟩
      have hu1 : ‖(u : H)‖ = 1 := by
        change ‖‖(xu : H)‖⁻¹ • (xu : H)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hxu0 : (birmanSchwingerPencil A S 1).toFun xu = 0 := hxu_eq
      have hLu : birmanSchwingerPencil A S 1 u = 0 := by
        change (birmanSchwingerPencil A S 1).toFun (‖(xu : H)‖⁻¹ • xu) = 0
        rw [(birmanSchwingerPencil A S 1).toFun.map_smul, hxu0, smul_zero]
      have htop : (u : H) ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top
      rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
      refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S 1 ⊤)
        ⟨u, htop, hu1, rfl⟩).trans ?_
      rw [hLu, inner_zero_right]
    · exact le_pencilMinimax_zero_of_forall_unit hAinv_mem hAinv_right 1 0 fun x _ ↦
        hnonneg ⟨x.1, x.2⟩

/-- **(b.2) Critical threshold norm criterion**
(`\label{thm:birman-schwinger-principle}`(iii)(b)):
`pencilMinimax A S 0 1 = 0 ↔ ‖birmanSchwingerOp Ainv S‖ = 1` on `[Nontrivial H]`. -/
theorem pencilMinimax_zero_one_eq_zero_iff_norm_eq_one [Nontrivial H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    pencilMinimax A S 0 1 = 0 ↔ ‖birmanSchwingerOp Ainv S‖ = 1 := by
  let Q := birmanSchwingerOp Ainv S
  have hA_nonneg : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ := fun x ↦
    le_trans (by positivity) (hA_gap x)
  have hQ_sa := isSelfAdjoint_birmanSchwingerOp hA hAinv_mem hAinv_right hS
  have hQ_nonneg := inner_birmanSchwingerOp_nonneg hA_nonneg hAinv_mem hAinv_right hS
  have hQ_comp := isCompactOperator_birmanSchwingerOp hcomp
  constructor
  · intro h0
    have hle1 : ‖Q‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hneg := (pencilMinimax_zero_one_lt_zero_iff_one_lt_norm hA hε hA_gap hAinv_mem
        hAinv_right hAinv_left hS hcomp).mpr hgt
      linarith
    obtain ⟨hker, -⟩ := (pencilMinimax_zero_one_eq_zero_iff_ker_ne_bot_and_nonneg hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp).mp h0
    have heig1 := (ker_birmanSchwingerPencil_ne_bot_iff hAinv_mem hAinv_right hAinv_left
      zero_lt_one).mp hker
    have hge1 : 1 ≤ ‖Q‖ := (nonneg_and_le_opNorm_of_hasEigenvalue hQ_nonneg heig1).2
    exact le_antisymm hle1 hge1
  · intro hnorm1
    have hQ_ne : Q ≠ 0 := norm_pos_iff.mp (by rw [hnorm1]; exact zero_lt_one)
    have heig1 : Module.End.HasEigenvalue (Q : Module.End ℝ H) 1 := by
      rw [← hnorm1]
      exact hasEigenvalue_opNorm_of_compact_nonneg hQ_comp hQ_sa hQ_nonneg hQ_ne
    have hker := (ker_birmanSchwingerPencil_ne_bot_iff hAinv_mem hAinv_right hAinv_left
      zero_lt_one).mpr heig1
    have hnot_neg : ¬ (pencilMinimax A S 0 1 < 0) := by
      rw [pencilMinimax_zero_one_lt_zero_iff_one_lt_norm hA hε hA_gap hAinv_mem hAinv_right
        hAinv_left hS hcomp]
      change ¬ (1 < ‖Q‖)
      rw [hnorm1]; exact lt_irrefl 1
    have hnonneg_min : 0 ≤ pencilMinimax A S 0 1 := not_lt.mp hnot_neg
    refine (pencilMinimax_zero_one_eq_zero_iff_ker_ne_bot_and_nonneg hA hε hA_gap hAinv_mem
      hAinv_right hAinv_left hS hcomp).mpr ⟨hker, fun x ↦ ?_⟩
    exact le_trans (mul_nonneg hnonneg_min (sq_nonneg _))
      (pencilMinimax_zero_mul_norm_sq_le hA_gap S 1 x)

omit [CompleteSpace H] in
/-- **(c.1) Coercivity characterization of `0 < pencilMinimax A S 0 1`**
(`\label{thm:birman-schwinger-principle}`(iii)(c)):
`0 < pencilMinimax A S 0 1` if and only if `birmanSchwingerPencil A S 1` is uniformly strictly
positive on `A.domain`. -/
theorem pencilMinimax_zero_one_pos_iff_coercive [Nontrivial H]
    {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) :
    0 < pencilMinimax A S 0 1 ↔
      ∃ δ > 0, ∀ x : A.domain, δ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), birmanSchwingerPencil A S 1 x⟫_ℝ := by
  constructor
  · intro hpos
    exact ⟨pencilMinimax A S 0 1, hpos, pencilMinimax_zero_mul_norm_sq_le hA_gap S 1⟩
  · rintro ⟨δ, hδ, hcoer⟩
    refine lt_of_lt_of_le hδ
      (le_pencilMinimax_zero_of_forall_unit hAinv_mem hAinv_right 1 δ fun x hx1 ↦ ?_)
    have hc := hcoer ⟨x.1, x.2⟩
    rwa [hx1, one_pow, mul_one] at hc

/-- **(c.2) Resolvent-ray characterization of `0 < pencilMinimax A S 0 1`**
(`\label{thm:birman-schwinger-principle}`(iii)(c)):
`0 < pencilMinimax A S 0 1 ↔ ∃ δ > 0, Set.Iio δ ⊆ (birmanSchwingerPencil A S 1).resolventSet`. -/
theorem pencilMinimax_zero_one_pos_iff_exists_Iio_subset_resolventSet [Nontrivial H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) :
    0 < pencilMinimax A S 0 1 ↔
      ∃ δ > 0, Set.Iio δ ⊆ (birmanSchwingerPencil A S 1).resolventSet := by
  constructor
  · intro hpos
    exact ⟨pencilMinimax A S 0 1, hpos,
      Iio_pencilMinimax_zero_subset_resolventSet hA hA_gap hS 1⟩
  · rintro ⟨δ, hδ, hsub⟩
    have hspec := (isLeast_spectrum_pencilMinimax_zero hA hA_gap hAinv_mem hAinv_right hS 1).1
    by_contra hle
    push Not at hle
    have hmem_res : pencilMinimax A S 0 1 ∈ (birmanSchwingerPencil A S 1).resolventSet :=
      hsub (lt_of_le_of_lt hle hδ)
    exact ((birmanSchwingerPencil A S 1).mem_spectrum_iff _).mp hspec hmem_res

/-- **(c.3) Unbounded-spectrum gap characterization of `0 < pencilMinimax A S 0 1`**
(`\label{thm:birman-schwinger-principle}`(iii)(c)):
`0 < pencilMinimax A S 0 1 ↔ 0 < sInf (birmanSchwingerPencil A S 1).spectrum`. -/
theorem pencilMinimax_zero_one_pos_iff_csInf_spectrum_pos [Nontrivial H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) :
    0 < pencilMinimax A S 0 1 ↔ 0 < sInf (birmanSchwingerPencil A S 1).spectrum := by
  rw [csInf_spectrum_eq_pencilMinimax_zero hA hA_gap hAinv_mem hAinv_right hS 1]

/-- **(c.4) Subcritical stability norm criterion**
(`\label{thm:birman-schwinger-principle}`(iii)(c)):
`0 < pencilMinimax A S 0 1 ↔ ‖birmanSchwingerOp Ainv S‖ < 1` on `[Nontrivial H]`. -/
theorem pencilMinimax_zero_one_pos_iff_norm_lt_one [Nontrivial H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) :
    0 < pencilMinimax A S 0 1 ↔ ‖birmanSchwingerOp Ainv S‖ < 1 := by
  have hlt := pencilMinimax_zero_one_lt_zero_iff_one_lt_norm hA hε hA_gap hAinv_mem hAinv_right
    hAinv_left hS hcomp
  have heq := pencilMinimax_zero_one_eq_zero_iff_norm_eq_one hA hε hA_gap hAinv_mem hAinv_right
    hAinv_left hS hcomp
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with h1 | hgt1
    · have := heq.mpr h1.symm; linarith
    · have := hlt.mpr hgt1; linarith
  · intro hnorm_lt
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hneg | h0
    · have := hlt.mp hneg; linarith
    · have := heq.mp h0; linarith

end StabilityTrichotomy

end LinearPMap
