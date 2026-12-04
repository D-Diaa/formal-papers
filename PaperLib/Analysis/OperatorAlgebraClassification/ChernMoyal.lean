module

public import PaperLib.Analysis.OperatorAlgebraClassification.ChernDeriv

/-!
# Exact Algebraic Moyal ODE for the Chern Character

Proves `SmoothTraceAlg.moyal_chernDeg_identity`: for an alternating matrix `θ`, an idempotent
`p * p = p`, and a tangent vector `q'` satisfying the Moyal-deformed idempotent tangent equation
`q' * p + p * q' + S.moyalB θ p p = q'`, the formal Moyal derivative `S.chernDerivExpr θ r p q'`
equals `-extContrOp θ (S.chernDeg (r + 1) p)`.

## Main declarations

* `CStarAlgebra.SmoothTraceAlg.moyal_chernDeg_identity`: exact algebraic Moyal ODE relating the
  formal Moyal derivative of the degree-`r` Chern form to the interior contraction operator
  `-extContrOp θ` applied to the degree-`(r + 1)` Chern form.
-/

@[expose] public section

namespace CStarAlgebra

section ChernMoyal

private lemma formTr_mul_of0_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) (y : E) :
    S.formTr (formMul α (formOf0 y)) = S.formTr (formMul (formOf0 y) α) := by
  ext u
  rw [SmoothTraceAlg.formTr_apply, SmoothTraceAlg.formTr_apply,
    formMul_of0_right, formMul_of0_left]
  exact S.tr_mul_comm (α u) y

private lemma formProdDeriv_const {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α₀ α₀' ω ω' : DiffForm n E) : ∀ k : ℕ,
    formProdDeriv S θ α₀ α₀' (fun _ : Fin k ↦ ω) (fun _ : Fin k ↦ ω') =
      formMul α₀' (formPow ω k) +
      ∑ m ∈ Finset.range k,
        formMul (formMul (formMul α₀ (formPow ω m)) ω') (formPow ω (k - 1 - m)) +
      ∑ m ∈ Finset.range k,
        formMul (S.formMoyalB θ (formMul α₀ (formPow ω m)) ω) (formPow ω (k - 1 - m))
  | 0 => by simp [formPow_zero, formMul_one_right]
  | k + 1 => by
    rw [formProdDeriv_succ]
    change formMul (formProdDeriv S θ α₀ α₀' (fun _ : Fin k ↦ ω) (fun _ : Fin k ↦ ω')) ω +
      formMul (formProdFrom α₀ (fun _ : Fin k ↦ ω)) ω' +
      S.formMoyalB θ (formProdFrom α₀ (fun _ : Fin k ↦ ω)) ω = _
    rw [formProdDeriv_const S θ α₀ α₀' ω ω' k, formProdFrom_const,
      formMul_add_left, formMul_add_left, formMul_sum_left, formMul_sum_left,
      formMul_assoc α₀' (formPow ω k) ω, ← formPow_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hs1 : ∑ m ∈ Finset.range k,
        formMul (formMul (formMul (formMul α₀ (formPow ω m)) ω') (formPow ω (k - 1 - m))) ω =
        ∑ m ∈ Finset.range k,
          formMul (formMul (formMul α₀ (formPow ω m)) ω') (formPow ω (k + 1 - 1 - m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      rw [formMul_assoc, ← formPow_succ, show k - 1 - m + 1 = k + 1 - 1 - m by omega]
    have hs2 : ∑ m ∈ Finset.range k,
        formMul (formMul (S.formMoyalB θ (formMul α₀ (formPow ω m)) ω)
          (formPow ω (k - 1 - m))) ω =
        ∑ m ∈ Finset.range k,
          formMul (S.formMoyalB θ (formMul α₀ (formPow ω m)) ω) (formPow ω (k + 1 - 1 - m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      rw [formMul_assoc, ← formPow_succ, show k - 1 - m + 1 = k + 1 - 1 - m by omega]
    rw [hs1, hs2, Nat.add_sub_cancel, Nat.sub_self, formPow_zero, formMul_one_right,
      formMul_one_right]
    abel

private lemma neg_one_pow_step_sign (r i : ℕ) (hi : i < 2 * r) :
    -((-1 : ℂ) ^ i * (-1 : ℂ) ^ ((i + 1) * (2 * r - 1 - i))) = 1 := by
  have heven : Even (1 + i + (i + 1) * (2 * r - 1 - i)) := by
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hsub : 2 * r - 1 - (k + k) = 2 * (r - 1 - k) + 1 := by omega
      rw [hsub]
      refine ⟨1 + k + k + (2 * k + 1) * (r - 1 - k), ?_⟩
      ring
    · refine ⟨k + 1 + (k + 1) * (2 * r - 1 - (2 * k + 1)), ?_⟩
      ring
  calc -((-1 : ℂ) ^ i * (-1 : ℂ) ^ ((i + 1) * (2 * r - 1 - i)))
      = (-1 : ℂ) ^ (1 + i + (i + 1) * (2 * r - 1 - i)) := by
          rw [pow_add, pow_add, pow_one]; ring
    _ = 1 := heven.neg_one_pow

private lemma idemp_swap_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p : E} (hp : p * p = p) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    formMul P ω = formMul ω P' ∧ formMul P' ω = formMul ω P ∧
    (∀ m : ℕ, formMul P (formPow ω m) = formMul (formPow ω m) (if Even m then P else P')) ∧
    (∀ m : ℕ, formMul P' (formPow ω m) = formMul (formPow ω m) (if Even m then P' else P)) := by
  intro P P' ω
  have hP'_eq : P' = formOf0 (1 - p) := by rw [formOf0_sub]; rfl
  have h1 : formMul P ω = formMul ω P' := by
    rw [hP'_eq]; exact (S.formOf0_idemp_comm_diff_sq hp).1
  have h2 : formMul P' ω = formMul ω P := by
    have h1' : formMul P ω = ω - formMul ω P := by
      simpa only [P', formMul_sub_right, formMul_one_right] using h1
    dsimp only [P']
    rw [formMul_sub_left, formMul_one_left, h1', sub_sub_cancel]
  have hboth : ∀ m : ℕ,
      formMul P (formPow ω m) = formMul (formPow ω m) (if Even m then P else P') ∧
      formMul P' (formPow ω m) = formMul (formPow ω m) (if Even m then P' else P) := fun m ↦ by
    induction m with
    | zero => simp [formPow_zero, formMul_one_left, formMul_one_right]
    | succ m ih =>
      constructor
      · rw [formPow_succ, ← formMul_assoc, ih.1, formMul_assoc]
        by_cases hm : Even m
        · have hodd : ¬Even (m + 1) := by intro h; exact (Nat.even_add_one.mp h) hm
          rw [ite_eq_left hm, ite_eq_right hodd, h1, ← formMul_assoc]
        · have hev : Even (m + 1) := Nat.even_add_one.mpr hm
          rw [ite_eq_right hm, ite_eq_left hev, h2, ← formMul_assoc]
      · rw [formPow_succ, ← formMul_assoc, ih.2, formMul_assoc]
        by_cases hm : Even m
        · have hodd : ¬Even (m + 1) := by intro h; exact (Nat.even_add_one.mp h) hm
          rw [ite_eq_left hm, ite_eq_right hodd, h2, ← formMul_assoc]
        · have hev : Even (m + 1) := Nat.even_add_one.mpr hm
          rw [ite_eq_right hm, ite_eq_left hev, h1, ← formMul_assoc]
  exact ⟨h1, h2, fun m ↦ (hboth m).1, fun m ↦ (hboth m).2⟩

private lemma idemp_swap_contr {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p : E} (hp : p * p = p) (a : Fin n) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    let ιa : DiffForm n E := formContr a ω
    formMul P ιa = formMul ιa P' ∧ formMul P' ιa = formMul ιa P ∧
    formMul (formMul P (S.formLie a ω)) P =
      -formMul (formMul P (formMul ιa ω + formMul ω ιa)) P ∧
    formMul (formMul P' (S.formLie a ω)) P' =
      formMul (formMul P' (formMul ιa ω + formMul ω ιa)) P' := by
  intro P P' ω ιa
  let W : DiffForm n E := formMul ιa ω + formMul ω ιa
  have hPP : formMul P P = P := by rw [← formOf0_mul, hp]
  have hP'P : formMul P' P = 0 := by
    dsimp only [P']; rw [formMul_sub_left, formMul_one_left, hPP, sub_self]
  have hPP' : formMul P P' = 0 := by
    dsimp only [P']; rw [formMul_sub_right, formMul_one_right, hPP, sub_self]
  have hι_eq : ιa = S.formLie a P := by
    rw [show ιa = formContr a (S.formDiff (formOf0 p)) from rfl, S.formContr_diff_of0,
      S.formLie_of0]
  have hleib : ιa = formMul ιa P + formMul P ιa := by
    have h := S.formLie_mul a P P
    rw [hPP, ← hι_eq] at h
    exact h
  have h1 : formMul P ιa = formMul ιa P' := by
    dsimp only [P']
    rw [formMul_sub_right, formMul_one_right]
    exact eq_sub_of_add_eq' hleib.symm
  have h2 : formMul P' ιa = formMul ιa P := by
    dsimp only [P']
    rw [formMul_sub_left, formMul_one_left]
    exact sub_eq_of_eq_add hleib
  have hdι : S.formDiff ιa = S.formLie a ω := by
    rw [hι_eq, ← S.formLie_diff]
  have hι_hom : IsHomogForm 0 ιa := by
    rw [hι_eq, S.formLie_of0]; exact isHomogForm_of0 _
  have hdleib : S.formLie a ω =
      formMul (S.formLie a ω) P + W + formMul P (S.formLie a ω) := by
    have h := congrArg S.formDiff hleib
    rw [hdι, S.formDiff_add, S.formDiff_mul hι_hom P, S.formDiff_mul (isHomogForm_of0 p) ιa,
      hdι, pow_zero, one_smul, one_smul] at h
    exact h.trans (by
      change formMul (S.formLie a ω) P + formMul ιa ω + (formMul ω ιa + formMul P (S.formLie a ω)) =
        formMul (S.formLie a ω) P + (formMul ιa ω + formMul ω ιa) + formMul P (S.formLie a ω)
      abel)
  have h3 : formMul (formMul P (S.formLie a ω)) P = -formMul (formMul P W) P := by
    have h := congrArg (fun X ↦ formMul (formMul P X) P) hdleib
    simp only [formMul_add_right, formMul_add_left] at h
    have ht1 : formMul (formMul P (formMul (S.formLie a ω) P)) P =
        formMul (formMul P (S.formLie a ω)) P := by
      rw [← formMul_assoc P (S.formLie a ω) P, formMul_assoc (formMul P (S.formLie a ω)) P P, hPP]
    have ht2 : formMul (formMul P (formMul P (S.formLie a ω))) P =
        formMul (formMul P (S.formLie a ω)) P := by
      rw [← formMul_assoc P P (S.formLie a ω), hPP]
    rw [ht1, ht2] at h
    have h0 : formMul (formMul P W) P + formMul (formMul P (S.formLie a ω)) P = 0 :=
      add_left_cancel (a := formMul (formMul P (S.formLie a ω)) P)
        (by rw [add_zero, ← add_assoc]; exact h.symm)
    exact eq_neg_of_add_eq_zero_right h0
  have h4 : formMul (formMul P' (S.formLie a ω)) P' = formMul (formMul P' W) P' := by
    have h := congrArg (fun X ↦ formMul (formMul P' X) P') hdleib
    simp only [formMul_add_right, formMul_add_left] at h
    have ht1 : formMul (formMul P' (formMul (S.formLie a ω) P)) P' = 0 := by
      rw [← formMul_assoc P' (S.formLie a ω) P, formMul_assoc (formMul P' (S.formLie a ω)) P P',
        hPP', formMul_zero_right]
    have ht2 : formMul (formMul P' (formMul P (S.formLie a ω))) P' = 0 := by
      rw [← formMul_assoc P' P (S.formLie a ω), hP'P, formMul_zero_left, formMul_zero_left]
    rw [ht1, ht2, zero_add, add_zero] at h
    exact h
  exact ⟨h1, h2, h3, h4⟩

private lemma telescope_alt_identity {V : Type*} [AddCommGroup V] [Module ℂ V] (x : ℕ → V) :
    ∀ M : ℕ,
    -((M + 1 : ℂ) • x 0) +
      ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k • (x k + x (k + 1))) =
      -∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • x k
  | 0 => by simp
  | M + 1 => by
    have ih := telescope_alt_identity x M
    have hstep :
        ∑ k ∈ Finset.range (M + 1), ((M + 1 - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k • (x k + x (k + 1))) =
        (∑ k ∈ Finset.range M, ((M - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k • (x k + x (k + 1)))) +
        ∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • (x k + x (k + 1)) := by
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_smul]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl
      have hkm : k < M := Finset.mem_range.mp hk
      have hnat : M + 1 - k = (M - k) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have htel : ∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • (x k + x (k + 1)) =
        x 0 - (-1 : ℂ) ^ (M + 1) • x (M + 1) := by
      have hsplit : ∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • (x k + x (k + 1)) =
          (∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • x k) -
          ∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ (k + 1) • x (k + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add, smul_add]
      rw [hsplit]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ']
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ]
      simp only [pow_zero, one_smul]
      abel
    have hhead : -(((M + 1 : ℕ) + 1 : ℂ) • x 0) = -((M + 1 : ℂ) • x 0) - x 0 := by
      rw [Nat.cast_add, Nat.cast_one, add_smul ((M : ℂ) + 1) 1 (x 0), one_smul]; abel
    calc -(((M + 1 : ℕ) + 1 : ℂ) • x 0) +
            ∑ k ∈ Finset.range (M + 1),
              ((M + 1 - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k • (x k + x (k + 1)))
        = (-((M + 1 : ℂ) • x 0) +
            ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k • (x k + x (k + 1)))) +
          (∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • (x k + x (k + 1)) - x 0) := by
            rw [hhead, hstep]; abel
      _ = (-∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k • x k) +
          (-((-1 : ℂ) ^ (M + 1) • x (M + 1))) := by
            rw [ih, htel]; abel
      _ = -∑ k ∈ Finset.range (M + 1 + 1), (-1 : ℂ) ^ k • x k := by
            conv_rhs => rw [Finset.sum_range_succ, neg_add]

private lemma formContr_pow_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (x : E) : ∀ M : ℕ,
    let ω := S.formDiff (formOf0 x)
    formContr a (formPow ω M) =
      ∑ j ∈ Finset.range M, (-1 : ℂ) ^ j •
        formMul (formMul (formPow ω j) (formContr a ω)) (formPow ω (M - 1 - j))
  | 0 => by
    simp only [formPow_zero, formOne_def, formContr_of0, Finset.range_zero, Finset.sum_empty]
  | M + 1 => by
    intro ω
    have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff (isHomogForm_of0 x)
    have hpow_hom : IsHomogForm M (formPow ω M) := by
      simpa using isHomogForm_pow hω_hom M
    rw [formPow_succ, formContr_mul a hpow_hom ω, formContr_pow_diff S a x M,
      formMul_sum_left, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j < M := Finset.mem_range.mp hj
      rw [formMul_smul_left, formMul_assoc, ← formPow_succ,
        show M - 1 - j + 1 = M + 1 - 1 - j by omega]
    · simp [formPow_zero, formMul_one_right]

private lemma formContr_contr_pow_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a b : Fin n) (x : E) (M : ℕ) :
    let ω := S.formDiff (formOf0 x)
    let after : Fin n → Fin n → DiffForm n E := fun c d ↦
      ∑ j ∈ Finset.range (M - 1), ∑ k ∈ Finset.range (M - 1 - j), (-1 : ℂ) ^ k •
        formMul (formMul (formMul (formMul (formPow ω j) (formContr c ω)) (formPow ω k))
          (formContr d ω)) (formPow ω (M - 2 - j - k))
    formContr b (formContr a (formPow ω M)) = after a b - after b a := by
  intro ω after
  have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff (isHomogForm_of0 x)
  have hιa_hom : IsHomogForm 0 (formContr a ω) := by
    rw [show formContr a ω = formOf0 (S.deriv a x) from S.formContr_diff_of0 a x]
    exact isHomogForm_of0 _
  have hιb_ιa : formContr b (formContr a ω) = 0 := by
    rw [show formContr a ω = formOf0 (S.deriv a x) from S.formContr_diff_of0 a x, formContr_of0]
  rw [formContr_pow_diff S a x M, formContr_sum]
  have hterm : ∀ j ∈ Finset.range M,
      formContr b ((-1 : ℂ) ^ j •
        formMul (formMul (formPow ω j) (formContr a ω)) (formPow ω (M - 1 - j))) =
      (∑ i ∈ Finset.range j, (-1 : ℂ) ^ (j + i) •
        formMul (formMul (formMul (formMul (formPow ω i) (formContr b ω))
          (formPow ω (j - 1 - i))) (formContr a ω)) (formPow ω (M - 1 - j))) +
      (∑ k ∈ Finset.range (M - 1 - j), (-1 : ℂ) ^ k •
        formMul (formMul (formMul (formMul (formPow ω j) (formContr a ω)) (formPow ω k))
          (formContr b ω)) (formPow ω (M - 2 - j - k))) := fun j _ ↦ by
    have hpowj : IsHomogForm j (formPow ω j) := by simpa using isHomogForm_pow hω_hom j
    have hprod_hom : IsHomogForm j (formMul (formPow ω j) (formContr a ω)) := by
      simpa using isHomogForm_mul hpowj hιa_hom
    rw [formContr_smul, formContr_mul b hprod_hom, formContr_mul b hpowj, hιb_ιa,
      formMul_zero_right, smul_zero, add_zero, formContr_pow_diff S b x j,
      formContr_pow_diff S b x (M - 1 - j), formMul_sum_left, formMul_sum_left,
      formMul_sum_right, smul_add, Finset.smul_sum, smul_smul, Finset.smul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [formMul_smul_left, formMul_smul_left, smul_smul, pow_add]
    · have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsq, one_smul, formMul_smul_right, show M - 1 - j - 1 - k = M - 2 - j - k by omega]
      simp only [formMul_assoc]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_comm, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · cases M with
    | zero => simp [after]
    | succ M =>
      simp only [after, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
  · rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    dsimp only [after]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2, p.1 - 1 - p.2⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        have h2 : p₁.1 - 1 - p₁.2 = p₂.1 - 1 - p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        exact Sigma.ext (by omega) (heq_of_eq h1))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2 + 1, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · refine Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hpow : -((-1 : ℂ) ^ (p.1 + p.2)) = (-1 : ℂ) ^ (p.1 - 1 - p.2) := by
          have h1 : p.1 + p.2 = 2 * p.2 + (p.1 - 1 - p.2) + 1 := by omega
          rw [h1, pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]; ring
        rw [← neg_smul, hpow, show M - 2 - p.2 - (p.1 - 1 - p.2) = M - 1 - p.1 by omega])

private lemma even_odd_sum_count {V : Type*} [AddCommGroup V] [Module ℂ V] (c d : V) :
    ∀ M : ℕ,
    ∑ j ∈ Finset.range (M + 1), (if Even j then c else -d) =
      (((M / 2 + 1 : ℕ) : ℂ) • c) - ((((M + 1) / 2 : ℕ) : ℂ) • d)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, even_odd_sum_count c d M]
    by_cases hM : Even (M + 1)
    · rw [ite_eq_left hM]
      obtain ⟨k, hk⟩ := hM
      have h1 : (M + 1) / 2 = k := by omega
      have h2 : M / 2 = k - 1 := by omega
      have h3 : (M + 1 + 1) / 2 = k := by omega
      have hkpos : 1 ≤ k := by omega
      rw [h1, h2, h3, show (k - 1 + 1 : ℕ) = k by omega, Nat.cast_add, Nat.cast_one,
        add_smul (k : ℂ) 1 c, one_smul]
      abel
    · rw [ite_eq_right hM]
      have hodd : Odd (M + 1) := Nat.not_even_iff_odd.mp hM
      obtain ⟨k, hk⟩ := hodd
      have h1 : (M + 1) / 2 = k := by omega
      have h2 : M / 2 = k := by omega
      have h3 : (M + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h3, Nat.cast_add, Nat.cast_one, add_smul (k : ℂ) 1 d, one_smul]
      abel

private lemma moyal_dQ_term_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p q' : E) {m : ℕ} (hm : m < 2 * r) :
    let P : DiffForm n E := formOf0 p
    let Q' : DiffForm n E := formOf0 q'
    let ω : DiffForm n E := S.formDiff P
    S.formTr (formMul (formMul (formMul P (formPow ω m)) (S.formDiff Q'))
        (formPow ω (2 * r - 1 - m))) =
      S.formTr (formMul Q' (formPow ω (2 * r))) := by
  intro P Q' ω
  have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff (isHomogForm_of0 p)
  have hpow_hom : ∀ k, IsHomogForm k (formPow ω k) := fun k ↦ by
    simpa using isHomogForm_pow hω_hom k
  have hPωm_hom : IsHomogForm m (formMul P (formPow ω m)) := by
    simpa using isHomogForm_mul (isHomogForm_of0 p) (hpow_hom m)
  have hQω_hom : IsHomogForm (2 * r - 1 - m) (formMul Q' (formPow ω (2 * r - 1 - m))) := by
    simpa using isHomogForm_mul (isHomogForm_of0 q') (hpow_hom (2 * r - 1 - m))
  have hdPωm : S.formDiff (formMul P (formPow ω m)) = formPow ω (m + 1) := by
    rw [S.formDiff_mul (isHomogForm_of0 p), S.formDiff_pow_diff p m, formMul_zero_right,
      smul_zero, add_zero, formPow_succ']
  have hdQω : S.formDiff (formMul Q' (formPow ω (2 * r - 1 - m))) =
      formMul (S.formDiff Q') (formPow ω (2 * r - 1 - m)) := by
    rw [S.formDiff_mul (isHomogForm_of0 q'), S.formDiff_pow_diff p (2 * r - 1 - m),
      formMul_zero_right, smul_zero, add_zero]
  have h0 : S.formTr (S.formDiff (formMul (formMul P (formPow ω m))
      (formMul Q' (formPow ω (2 * r - 1 - m))))) = 0 := S.formTr_diff _
  rw [S.formDiff_mul hPωm_hom, hdPωm, hdQω, S.formTr_add, S.formTr_smul] at h0
  have h1 : ((-1 : ℂ) ^ m) • S.formTr (formMul (formMul P (formPow ω m))
        (formMul (S.formDiff Q') (formPow ω (2 * r - 1 - m)))) =
      -S.formTr (formMul (formPow ω (m + 1)) (formMul Q' (formPow ω (2 * r - 1 - m)))) :=
    eq_neg_of_add_eq_zero_right h0
  have h2 := congrArg (fun z ↦ ((-1 : ℂ) ^ m) • z) h1
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [smul_smul, hsq, one_smul, smul_neg] at h2
  rw [formMul_assoc (formMul P (formPow ω m)) (S.formDiff Q') (formPow ω (2 * r - 1 - m)), h2,
    S.formTr_mul_comm (hpow_hom (m + 1)) hQω_hom, smul_smul, ← neg_smul,
    neg_one_pow_step_sign r m hm, one_smul, formMul_assoc, ← formPow_add,
    show 2 * r - 1 - m + (m + 1) = 2 * r by omega]

private lemma moyal_B_inner_term_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p : E) (a b : Fin n) {i m : ℕ} (hi : i < m)
    (hm : m < 2 * r) :
    let P : DiffForm n E := formOf0 p
    let ω : DiffForm n E := S.formDiff P
    S.formTr (formMul (formMul (formMul (formMul (formMul P (formPow ω i)) (S.formLie a ω))
        (formPow ω (m - 1 - i))) (S.formLie b ω)) (formPow ω (2 * r - 1 - m))) =
      S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω (m - 1 - i)))
        (S.formLie b ω)) (formPow ω (2 * r - 1 - (m - 1 - i)))) := by
  intro P ω
  have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff (isHomogForm_of0 p)
  have hpow_hom : ∀ k, IsHomogForm k (formPow ω k) := fun k ↦ by
    simpa using isHomogForm_pow hω_hom k
  have hιa_hom : IsHomogForm 0 (formContr a ω) := by
    rw [show formContr a ω = formOf0 (S.deriv a p) from S.formContr_diff_of0 a p]
    exact isHomogForm_of0 _
  have hLa_eq : S.formLie a ω = S.formDiff (formContr a ω) := by
    rw [show formContr a ω = formOf0 (S.deriv a p) from S.formContr_diff_of0 a p,
      ← S.formLie_of0, ← S.formLie_diff]
  have hLb_eq : S.formLie b ω = S.formDiff (formContr b ω) := by
    rw [show formContr b ω = formOf0 (S.deriv b p) from S.formContr_diff_of0 b p,
      ← S.formLie_of0, ← S.formLie_diff]
  have hLb_hom : IsHomogForm 1 (S.formLie b ω) := S.isHomogForm_lie b hω_hom
  let tail : DiffForm n E :=
    formMul (formMul (formPow ω (m - 1 - i)) (S.formLie b ω)) (formPow ω (2 * r - 1 - m))
  have htail_hom : IsHomogForm (2 * r - 1 - i) tail := by
    have h1 := isHomogForm_mul (isHomogForm_mul (hpow_hom (m - 1 - i)) hLb_hom)
      (hpow_hom (2 * r - 1 - m))
    convert h1 using 1; omega
  have hdtail : S.formDiff tail = 0 := by
    have h1 : IsHomogForm (m - 1 - i + 1) (formMul (formPow ω (m - 1 - i)) (S.formLie b ω)) :=
      isHomogForm_mul (hpow_hom (m - 1 - i)) hLb_hom
    rw [show tail = formMul (formMul (formPow ω (m - 1 - i)) (S.formLie b ω))
          (formPow ω (2 * r - 1 - m)) from rfl,
      S.formDiff_mul h1, S.formDiff_mul (hpow_hom (m - 1 - i)),
      S.formDiff_pow_diff p (m - 1 - i), hLb_eq, S.formDiff_diff,
      S.formDiff_pow_diff p (2 * r - 1 - m),
      formMul_zero_left, formMul_zero_right, smul_zero, add_zero, formMul_zero_left,
      formMul_zero_right, smul_zero, add_zero]
  have hPωi_hom : IsHomogForm i (formMul P (formPow ω i)) := by
    simpa using isHomogForm_mul (isHomogForm_of0 p) (hpow_hom i)
  have hdPωi : S.formDiff (formMul P (formPow ω i)) = formPow ω (i + 1) := by
    rw [S.formDiff_mul (isHomogForm_of0 p), S.formDiff_pow_diff p i, formMul_zero_right,
      smul_zero, add_zero, formPow_succ']
  have hdι_tail : S.formDiff (formMul (formContr a ω) tail) = formMul (S.formLie a ω) tail := by
    rw [S.formDiff_mul hιa_hom, ← hLa_eq, hdtail, formMul_zero_right, smul_zero, add_zero]
  have hιtail_hom : IsHomogForm (2 * r - 1 - i) (formMul (formContr a ω) tail) := by
    simpa using isHomogForm_mul hιa_hom htail_hom
  have h0 : S.formTr (S.formDiff (formMul (formMul P (formPow ω i))
      (formMul (formContr a ω) tail))) = 0 := S.formTr_diff _
  rw [S.formDiff_mul hPωi_hom, hdPωi, hdι_tail, S.formTr_add, S.formTr_smul] at h0
  have h1 : ((-1 : ℂ) ^ i) • S.formTr (formMul (formMul P (formPow ω i))
        (formMul (S.formLie a ω) tail)) =
      -S.formTr (formMul (formPow ω (i + 1)) (formMul (formContr a ω) tail)) :=
    eq_neg_of_add_eq_zero_right h0
  have h2 := congrArg (fun z ↦ ((-1 : ℂ) ^ i) • z) h1
  have hsq : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [smul_smul, hsq, one_smul, smul_neg] at h2
  have hlhs : formMul (formMul (formMul (formMul (formMul P (formPow ω i)) (S.formLie a ω))
        (formPow ω (m - 1 - i))) (S.formLie b ω)) (formPow ω (2 * r - 1 - m)) =
      formMul (formMul P (formPow ω i)) (formMul (S.formLie a ω) tail) := by
    simp only [tail, formMul_assoc]
  rw [hlhs, h2, S.formTr_mul_comm (hpow_hom (i + 1)) hιtail_hom, smul_smul, ← neg_smul,
    neg_one_pow_step_sign r i (by omega), one_smul]
  congr 1
  simp only [tail, formMul_assoc]
  rw [← formPow_add, show 2 * r - 1 - m + (i + 1) = 2 * r - 1 - (m - 1 - i) by omega]

private lemma moyal_E_sandwich {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (Q R A B X Y : DiffForm n E) (c : ℂ)
    (hcyc : ∀ Z : DiffForm n E, S.formTr (formMul Q Z) = S.formTr (formMul (formMul Q Z) Q))
    (hQA : formMul Q A = formMul A R) (hBQ : formMul B Q = formMul R B)
    (hRXR : formMul (formMul R X) R = c • formMul (formMul R Y) R) :
    S.formTr (formMul Q (formMul (formMul A X) B)) =
      c • S.formTr (formMul Q (formMul (formMul A Y) B)) := by
  rw [hcyc, hcyc (formMul (formMul A Y) B), ← S.formTr_smul]
  congr 1
  calc formMul (formMul Q (formMul (formMul A X) B)) Q
      = formMul (formMul (formMul Q A) X) (formMul B Q) := by simp only [formMul_assoc]
    _ = formMul A (formMul (formMul (formMul R X) R) B) := by
          rw [hQA, hBQ]; simp only [formMul_assoc]
    _ = c • formMul A (formMul (formMul (formMul R Y) R) B) := by
          rw [hRXR, formMul_smul_left, formMul_smul_right]
    _ = c • formMul (formMul (formMul Q A) Y) (formMul B Q) := by
          rw [hQA, hBQ]; simp only [formMul_assoc]
    _ = c • formMul (formMul Q (formMul (formMul A Y) B)) Q := by simp only [formMul_assoc]

private lemma moyal_E_term_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) {p : E} (hp : p * p = p) (a b : Fin n) {k : ℕ}
    (hk : k < 2 * r) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω k))
        (S.formLie b ω)) (formPow ω (2 * r - 1 - k))) =
      (-1 : ℂ) ^ k •
        ((S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k))) -
          S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k)))) +
         (S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω (k + 1)))
            (formContr b ω)) (formPow ω (2 * r - (k + 1)))) -
          S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω (k + 1)))
            (formContr b ω)) (formPow ω (2 * r - (k + 1)))))) := by
  intro P P' ω
  have hPP : formMul P P = P := by rw [← formOf0_mul, hp]
  have hP'_eq : P' = formOf0 (1 - p) := by rw [formOf0_sub]; rfl
  have hP'P' : formMul P' P' = P' := by
    dsimp only [P']
    rw [formMul_sub_left, formMul_one_left, formMul_sub_right, formMul_one_right, hPP, sub_self,
      sub_zero]
  have h1_split : P + P' = formOne := add_sub_cancel P formOne
  obtain ⟨_, _, hPpow, hP'pow⟩ := idemp_swap_diff S hp
  obtain ⟨hPιa, hP'ιa, _, _⟩ := idemp_swap_contr S hp a
  obtain ⟨_, _, hPLbP, hP'LbP'⟩ := idemp_swap_contr S hp b
  let A : DiffForm n E := formMul (formContr a ω) (formPow ω k)
  let B : DiffForm n E := formPow ω (2 * r - 1 - k)
  let W : DiffForm n E := formMul (formContr b ω) ω + formMul ω (formContr b ω)
  have hP_cyc : ∀ Z : DiffForm n E,
      S.formTr (formMul P Z) = S.formTr (formMul (formMul P Z) P) := fun Z ↦ by
    rw [formTr_mul_of0_right S (formMul P Z) p, ← formMul_assoc, hPP]
  have hP'_cyc : ∀ Z : DiffForm n E,
      S.formTr (formMul P' Z) = S.formTr (formMul (formMul P' Z) P') := fun Z ↦ by
    rw [hP'_eq, formTr_mul_of0_right S (formMul (formOf0 (1 - p)) Z) (1 - p),
      ← formMul_assoc, ← hP'_eq, hP'P']
  have hW_expand : ∀ Q : DiffForm n E,
      S.formTr (formMul Q (formMul (formMul A W) B)) =
        S.formTr (formMul (formMul (formMul (formMul Q (formContr a ω)) (formPow ω k))
          (formContr b ω)) (formPow ω (2 * r - k))) +
        S.formTr (formMul (formMul (formMul (formMul Q (formContr a ω)) (formPow ω (k + 1)))
          (formContr b ω)) (formPow ω (2 * r - (k + 1)))) := fun Q ↦ by
    simp only [W, A, B, formMul_add_right, formMul_add_left, S.formTr_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · congr 1
      simp only [formMul_assoc]
      rw [← formPow_succ', show 2 * r - 1 - k + 1 = 2 * r - k by omega]
    · congr 1
      simp only [formMul_assoc]
      rw [← formMul_assoc (formPow ω k) ω, ← formPow_succ,
        show 2 * r - 1 - k = 2 * r - (k + 1) by omega]
  have hsplit : S.formTr (formMul (formMul A (S.formLie b ω)) B) =
      S.formTr (formMul P (formMul (formMul A (S.formLie b ω)) B)) +
      S.formTr (formMul P' (formMul (formMul A (S.formLie b ω)) B)) := by
    rw [← S.formTr_add, ← formMul_add_left, h1_split, formMul_one_left]
  rw [show formMul (formMul (formMul (formContr a ω) (formPow ω k)) (S.formLie b ω))
      (formPow ω (2 * r - 1 - k)) = formMul (formMul A (S.formLie b ω)) B from rfl, hsplit]
  by_cases hke : Even k
  · have hodd : ¬Even (2 * r - 1 - k) := by obtain ⟨m, rfl⟩ := hke; intro ⟨t, ht⟩; omega
    have hPA : formMul P A = formMul A P' := by
      dsimp only [A]; rw [← formMul_assoc, hPιa, formMul_assoc, hP'pow k, ite_eq_left hke,
        ← formMul_assoc]
    have hP'A : formMul P' A = formMul A P := by
      dsimp only [A]; rw [← formMul_assoc, hP'ιa, formMul_assoc, hPpow k, ite_eq_left hke,
        ← formMul_assoc]
    have hBP : formMul B P = formMul P' B := by
      dsimp only [B]; rw [hP'pow (2 * r - 1 - k), ite_eq_right hodd]
    have hBP' : formMul B P' = formMul P B := by
      dsimp only [B]; rw [hPpow (2 * r - 1 - k), ite_eq_right hodd]
    have h1 := moyal_E_sandwich S P P' A B (S.formLie b ω) W 1 hP_cyc hPA hBP
      (by rw [one_smul]; exact hP'LbP')
    have h2 := moyal_E_sandwich S P' P A B (S.formLie b ω) W (-1) hP'_cyc hP'A hBP'
      (by rw [neg_one_smul]; exact hPLbP)
    rw [h1, h2, one_smul, neg_one_smul, hW_expand P, hW_expand P', hke.neg_one_pow, one_smul]
    ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  · have hev : Even (2 * r - 1 - k) := by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hke; exact ⟨r - 1 - m, by omega⟩
    have hPA : formMul P A = formMul A P := by
      dsimp only [A]; rw [← formMul_assoc, hPιa, formMul_assoc, hP'pow k, ite_eq_right hke,
        ← formMul_assoc]
    have hP'A : formMul P' A = formMul A P' := by
      dsimp only [A]; rw [← formMul_assoc, hP'ιa, formMul_assoc, hPpow k, ite_eq_right hke,
        ← formMul_assoc]
    have hBP : formMul B P = formMul P B := by
      dsimp only [B]; rw [hPpow (2 * r - 1 - k), ite_eq_left hev]
    have hBP' : formMul B P' = formMul P' B := by
      dsimp only [B]; rw [hP'pow (2 * r - 1 - k), ite_eq_left hev]
    have h1 := moyal_E_sandwich S P P A B (S.formLie b ω) W (-1) hP_cyc hPA hBP
      (by rw [neg_one_smul]; exact hPLbP)
    have h2 := moyal_E_sandwich S P' P' A B (S.formLie b ω) W 1 hP'_cyc hP'A hBP'
      (by rw [one_smul]; exact hP'LbP')
    rw [h1, h2, one_smul, neg_one_smul, hW_expand P, hW_expand P',
      (Nat.not_even_iff_odd.mp hke).neg_one_pow, neg_one_smul]
    ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

/-- Auxiliary degree-`2r` contraction sum with left projection `Q`. -/
private noncomputable def moyalSumQ {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (p : E)
    (Q : DiffForm n E) (k : ℕ) : ExtForm n :=
  let ω := S.formDiff (formOf0 p)
  ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) •
    S.formTr (formMul (formMul (formMul (formMul Q (formContr a ω)) (formPow ω k))
      (formContr b ω)) (formPow ω (2 * r - k)))

private lemma moyal_Q'_tr_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) {p q' : E}
    (hp : p * p = p) (hq' : q' * p + p * q' + S.moyalB θ p p = q') :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    S.formTr (formMul (formOf0 q') (formPow ω (2 * r))) =
      (Real.pi * Complex.I) • (moyalSumQ S θ r p P' 0 - moyalSumQ S θ r p P 0) := by
  intro P P' ω
  let Q' : DiffForm n E := formOf0 q'
  let M : DiffForm n E := S.formMoyalB θ P P
  have hPP : formMul P P = P := by rw [← formOf0_mul, hp]
  have hP'_eq : P' = formOf0 (1 - p) := by rw [formOf0_sub]; rfl
  have hP'P : formMul P' P = 0 := by
    dsimp only [P']; rw [formMul_sub_left, formMul_one_left, hPP, sub_self]
  have hPP' : formMul P P' = 0 := by
    dsimp only [P']; rw [formMul_sub_right, formMul_one_right, hPP, sub_self]
  have hP'P' : formMul P' P' = P' := by
    dsimp only [P']; rw [formMul_sub_left, formMul_one_left, hPP', sub_zero]
  have hP_add_P' : P + P' = formOne := add_sub_cancel P formOne
  obtain ⟨_, _, hPpow, hP'pow⟩ := idemp_swap_diff S hp
  have hQM : formMul Q' P + formMul P Q' + M = Q' := by
    rw [show M = formOf0 (S.moyalB θ p p) from S.formMoyalB_of0 θ p p,
      ← formOf0_mul, ← formOf0_mul, ← formOf0_add, ← formOf0_add, hq']
  have hPQP : formMul (formMul P Q') P = -formMul (formMul P M) P := by
    have h := congrArg (fun X ↦ formMul (formMul P X) P) hQM
    simp only [formMul_add_right, formMul_add_left] at h
    have ht1 : formMul (formMul P (formMul Q' P)) P = formMul (formMul P Q') P := by
      rw [← formMul_assoc P Q' P, formMul_assoc (formMul P Q') P P, hPP]
    have ht2 : formMul (formMul P (formMul P Q')) P = formMul (formMul P Q') P := by
      rw [← formMul_assoc P P Q', hPP]
    rw [ht1, ht2] at h
    have h0 : formMul (formMul P Q') P + formMul (formMul P M) P = 0 :=
      add_left_cancel (a := formMul (formMul P Q') P) (by rw [add_zero, ← add_assoc]; exact h)
    exact eq_neg_of_add_eq_zero_left h0
  have hP'QP' : formMul (formMul P' Q') P' = formMul (formMul P' M) P' := by
    have h := congrArg (fun X ↦ formMul (formMul P' X) P') hQM
    simp only [formMul_add_right, formMul_add_left] at h
    have ht1 : formMul (formMul P' (formMul Q' P)) P' = 0 := by
      rw [← formMul_assoc P' Q' P, formMul_assoc (formMul P' Q') P P', hPP', formMul_zero_right]
    have ht2 : formMul (formMul P' (formMul P Q')) P' = 0 := by
      rw [← formMul_assoc P' P Q', hP'P, formMul_zero_left, formMul_zero_left]
    rw [ht1, ht2, zero_add, zero_add] at h
    exact h.symm
  have hP_comm2r : formMul P (formPow ω (2 * r)) = formMul (formPow ω (2 * r)) P := by
    simpa [even_two_mul] using hPpow (2 * r)
  have hP'_comm2r : formMul P' (formPow ω (2 * r)) = formMul (formPow ω (2 * r)) P' := by
    simpa [even_two_mul] using hP'pow (2 * r)
  have htr_PP : ∀ X : DiffForm n E,
      S.formTr (formMul (formMul (formMul P X) P) (formPow ω (2 * r))) =
        S.formTr (formMul (formMul P X) (formPow ω (2 * r))) := fun X ↦ by
    rw [formMul_assoc (formMul P X) P, hP_comm2r, ← formMul_assoc,
      formTr_mul_of0_right S _ p, ← formMul_assoc, ← formMul_assoc, hPP]
  have htr_P'P' : ∀ X : DiffForm n E,
      S.formTr (formMul (formMul (formMul P' X) P') (formPow ω (2 * r))) =
        S.formTr (formMul (formMul P' X) (formPow ω (2 * r))) := fun X ↦ by
    rw [formMul_assoc (formMul P' X) P', hP'_comm2r, ← formMul_assoc, hP'_eq,
      formTr_mul_of0_right S _ (1 - p), ← hP'_eq, ← formMul_assoc, ← formMul_assoc, hP'P']
  have htr_PP' : S.formTr (formMul (formMul (formMul P Q') P') (formPow ω (2 * r))) = 0 := by
    rw [formMul_assoc (formMul P Q') P', hP'_comm2r, ← formMul_assoc, hP'_eq,
      formTr_mul_of0_right S _ (1 - p), ← hP'_eq, ← formMul_assoc, ← formMul_assoc, hP'P,
      formMul_zero_left, formMul_zero_left, S.formTr_zero]
  have htr_P'P : S.formTr (formMul (formMul (formMul P' Q') P) (formPow ω (2 * r))) = 0 := by
    rw [formMul_assoc (formMul P' Q') P, hP_comm2r, ← formMul_assoc,
      formTr_mul_of0_right S _ p, ← formMul_assoc, ← formMul_assoc, hPP',
      formMul_zero_left, formMul_zero_left, S.formTr_zero]
  have hQ_decomp : Q' =
      formMul (formMul P Q') P + formMul (formMul P Q') P' +
      formMul (formMul P' Q') P + formMul (formMul P' Q') P' := by
    calc Q' = formMul (formMul formOne Q') formOne := by
            rw [formMul_one_left, formMul_one_right]
      _ = formMul (formMul (P + P') Q') (P + P') := by rw [hP_add_P']
      _ = _ := by simp only [formMul_add_left, formMul_add_right]; abel
  have hQM_sum : ∀ Q : DiffForm n E,
      S.formTr (formMul (formMul Q M) (formPow ω (2 * r))) =
        (Real.pi * Complex.I) • moyalSumQ S θ r p Q 0 := fun Q ↦ by
    simp only [M, SmoothTraceAlg.formMoyalB_def, formMul_smul_right, formMul_smul_left,
      formMul_sum_right, formMul_sum_left, S.formTr_smul, S.formTr_sum, moyalSumQ,
      formPow_zero, formMul_one_right, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 2
    have hLa : S.formLie a P = formContr a ω := by rw [S.formLie_of0, S.formContr_diff_of0]
    have hLb : S.formLie b P = formContr b ω := by rw [S.formLie_of0, S.formContr_diff_of0]
    rw [hLa, hLb]; simp only [formMul_assoc]; rfl
  conv_lhs => change S.formTr (formMul Q' (formPow ω (2 * r))); rw [hQ_decomp]
  simp only [formMul_add_left, S.formTr_add, htr_PP', htr_P'P, add_zero]
  rw [hPQP, hP'QP', formMul_neg_left, ← neg_one_smul ℂ, S.formTr_smul, neg_one_smul,
    htr_PP M, htr_P'P' M, hQM_sum P, hQM_sum P', smul_sub]
  ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

private lemma moyal_LHS_tr_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) {p q' : E}
    (hp : p * p = p) (hq' : q' * p + p * q' + S.moyalB θ p p = q') :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    S.formTr (formProdDeriv S θ P (formOf0 q') (fun _ : Fin (2 * r) ↦ ω)
        (fun _ : Fin (2 * r) ↦ S.formDiff (formOf0 q'))) =
      -(Real.pi * Complex.I) • ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k • (moyalSumQ S θ r p P k - moyalSumQ S θ r p P' k) := by
  intro P P' ω
  let Q' : DiffForm n E := formOf0 q'
  let dQ' : DiffForm n E := S.formDiff Q'
  let moyalE : ℕ → ExtForm n := fun k ↦
    ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) •
      S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω k))
        (S.formLie b ω)) (formPow ω (2 * r - 1 - k)))
  rw [formProdDeriv_const, S.formTr_add, S.formTr_add, S.formTr_sum, S.formTr_sum]
  have hT1 : S.formTr (formMul Q' (formPow ω (2 * r))) +
      ∑ m ∈ Finset.range (2 * r),
        S.formTr (formMul (formMul (formMul P (formPow ω m)) dQ') (formPow ω (2 * r - 1 - m))) =
      (Real.pi * Complex.I) •
        (-(((2 * r : ℕ) + 1 : ℂ) • (moyalSumQ S θ r p P 0 - moyalSumQ S θ r p P' 0))) := by
    have hsum : ∑ m ∈ Finset.range (2 * r),
        S.formTr (formMul (formMul (formMul P (formPow ω m)) dQ') (formPow ω (2 * r - 1 - m))) =
        ((2 * r : ℕ) : ℂ) • S.formTr (formMul Q' (formPow ω (2 * r))) := by
      rw [Finset.sum_congr rfl fun m hm ↦ moyal_dQ_term_eq S r p q' (Finset.mem_range.mp hm),
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, moyal_Q'_tr_eq S θ r hp hq']
    ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hT2_term : ∀ m ∈ Finset.range (2 * r),
      S.formTr (formMul (S.formMoyalB θ (formMul P (formPow ω m)) ω) (formPow ω (2 * r - 1 - m))) =
      (Real.pi * Complex.I) • ∑ j ∈ Finset.range (m + 1), moyalE j := fun m hm ↦ by
    have hm_lt : m < 2 * r := Finset.mem_range.mp hm
    rw [SmoothTraceAlg.formMoyalB_def, formMul_smul_left, S.formTr_smul,
      formMul_sum_left, S.formTr_sum]
    congr 1
    have hLaP : ∀ a : Fin n, S.formLie a (formMul P (formPow ω m)) =
        formMul (formContr a ω) (formPow ω m) +
        ∑ i ∈ Finset.range m, formMul (formMul (formMul P (formPow ω i)) (S.formLie a ω))
          (formPow ω (m - 1 - i)) := fun a ↦ by
      rw [S.formLie_mul, S.formLie_of0, ← S.formContr_diff_of0 a p, S.formLie_pow,
        formMul_sum_right]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [formMul_assoc]
    have hinner : ∀ a : Fin n,
        S.formTr (formMul (∑ b : Fin n, (θ a b : ℂ) •
            formMul (S.formLie a (formMul P (formPow ω m))) (S.formLie b ω))
          (formPow ω (2 * r - 1 - m))) =
        ∑ b : Fin n, (θ a b : ℂ) •
          (S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω m)) (S.formLie b ω))
              (formPow ω (2 * r - 1 - m))) +
           ∑ j ∈ Finset.range m,
            S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω j)) (S.formLie b ω))
              (formPow ω (2 * r - 1 - j)))) := fun a ↦ by
      rw [formMul_sum_left, S.formTr_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [formMul_smul_left, S.formTr_smul]
      congr 1
      rw [hLaP a, formMul_add_left, formMul_add_left, S.formTr_add,
        formMul_sum_left, formMul_sum_left, S.formTr_sum]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.sum_congr rfl fun i hi ↦
        moyal_B_inner_term_eq S r p a b (Finset.mem_range.mp hi) hm_lt]
      refine Finset.sum_bij (fun i _ ↦ m - 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
        (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
    simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_range_succ, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    have hcomm2 : ∀ a : Fin n,
        ∑ b : Fin n, ∑ j ∈ Finset.range m, (θ a b : ℂ) •
          S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω j)) (S.formLie b ω))
            (formPow ω (2 * r - 1 - j))) =
        ∑ j ∈ Finset.range m, ∑ b : Fin n, (θ a b : ℂ) •
          S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω j)) (S.formLie b ω))
            (formPow ω (2 * r - 1 - j))) := fun _ ↦ Finset.sum_comm
    simp_rw [hcomm2]
    rw [Finset.sum_comm]
  have hT2 : ∑ m ∈ Finset.range (2 * r),
      S.formTr (formMul (S.formMoyalB θ (formMul P (formPow ω m)) ω) (formPow ω (2 * r - 1 - m))) =
      (Real.pi * Complex.I) • ∑ k ∈ Finset.range (2 * r),
        ((2 * r - k : ℕ) : ℂ) • ((-1 : ℂ) ^ k •
          ((moyalSumQ S θ r p P k - moyalSumQ S θ r p P' k) +
           (moyalSumQ S θ r p P (k + 1) - moyalSumQ S θ r p P' (k + 1)))) := by
    rw [Finset.sum_congr rfl hT2_term, ← Finset.smul_sum]
    congr 1
    have hcount : ∑ m ∈ Finset.range (2 * r), ∑ j ∈ Finset.range (m + 1), moyalE j =
        ∑ k ∈ Finset.range (2 * r), ((2 * r - k : ℕ) : ℂ) • moyalE k := by
      have h1 : ∑ m ∈ Finset.range (2 * r), ∑ j ∈ Finset.range (m + 1), moyalE j =
          ∑ m ∈ Finset.range (2 * r), ∑ j ∈ Finset.range (2 * r),
            if j ≤ m then moyalE j else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < 2 * r := Finset.mem_range.mp hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < 2 * r := Finset.mem_range.mp hk
      rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      congr 1
      have hsub : (Finset.range (2 * r)).filter (fun m ↦ k ≤ m) = Finset.Ico k (2 * r) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsub, Nat.card_Ico]
    rw [hcount]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    simp only [moyalE, moyalSumQ]
    have hterm_k : ∀ a b : Fin n,
        (θ a b : ℂ) • S.formTr (formMul (formMul (formMul (formContr a ω) (formPow ω k))
          (S.formLie b ω)) (formPow ω (2 * r - 1 - k))) =
        (-1 : ℂ) ^ k • ((θ a b : ℂ) •
          ((S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k))) -
            S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k)))) +
           (S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω (k + 1)))
              (formContr b ω)) (formPow ω (2 * r - (k + 1)))) -
            S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω (k + 1)))
              (formContr b ω)) (formPow ω (2 * r - (k + 1))))))) := fun a b ↦ by
      rw [moyal_E_term_eq S r hp a b (Finset.mem_range.mp hk), smul_comm (θ a b : ℂ)]
    simp_rw [hterm_k, ← Finset.smul_sum]
    congr 1
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
  rw [hT1, hT2, ← smul_add,
    telescope_alt_identity (fun k ↦ moyalSumQ S θ r p P k - moyalSumQ S θ r p P' k) (2 * r),
    smul_neg, neg_smul]

private lemma moyal_CD_symm {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (r : ℕ) {p : E} (hp : p * p = p) {k : ℕ} (hk : k ≤ 2 * r) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    (Even k → moyalSumQ S θ r p P (2 * r - k) = -moyalSumQ S θ r p P' k ∧
      moyalSumQ S θ r p P' (2 * r - k) = -moyalSumQ S θ r p P k) ∧
    (¬Even k → moyalSumQ S θ r p P (2 * r - k) = moyalSumQ S θ r p P k ∧
      moyalSumQ S θ r p P' (2 * r - k) = moyalSumQ S θ r p P' k) := by
  intro P P'
  let ω : DiffForm n E := S.formDiff P
  have hP'_eq : P' = formOf0 (1 - p) := by rw [formOf0_sub]; rfl
  have hP_hom : IsHomogForm 0 P := isHomogForm_of0 p
  have hP'_hom : IsHomogForm 0 P' := by rw [hP'_eq]; exact isHomogForm_of0 _
  have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff hP_hom
  have hpow_hom : ∀ m, IsHomogForm m (formPow ω m) := fun m ↦ by
    simpa using isHomogForm_pow hω_hom m
  have hι_hom : ∀ a : Fin n, IsHomogForm 0 (formContr a ω) := fun a ↦ by
    rw [show formContr a ω = formOf0 (S.deriv a p) from S.formContr_diff_of0 a p]
    exact isHomogForm_of0 _
  obtain ⟨_, _, hPpow, hP'pow⟩ := idemp_swap_diff S hp
  have hswap : ∀ (Q Q' : DiffForm n E),
      (∀ a : Fin n, formMul Q (formContr a ω) = formMul (formContr a ω) Q') →
      (∀ m : ℕ, formMul Q' (formPow ω m) = formMul (formPow ω m) (if Even m then Q' else Q)) →
      IsHomogForm 0 Q → IsHomogForm 0 Q' →
      moyalSumQ S θ r p Q (2 * r - k) =
      (-((-1 : ℂ) ^ ((2 * r - k) * k))) • moyalSumQ S θ r p (if Even k then Q' else Q) k := by
    intro Q Q' hQι hQ'pow hQ_hom hQ'_hom
    simp only [moyalSumQ, Nat.sub_sub_self hk]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hev_iff : Even (2 * r - k) ↔ Even k := by
      constructor <;> intro ⟨t, ht⟩
      · exact ⟨r - t, by omega⟩
      · exact ⟨r - t, by omega⟩
    let Qk : DiffForm n E := if Even k then Q' else Q
    have hQk_hom : IsHomogForm 0 Qk := by
      by_cases hke : Even k <;> simp [Qk, hke, hQ_hom, hQ'_hom]
    have hmove : formMul (formMul (formMul (formMul Q (formContr a ω))
        (formPow ω (2 * r - k))) (formContr b ω)) (formPow ω k) =
        formMul (formMul (formContr a ω) (formPow ω (2 * r - k)))
          (formMul (formMul Qk (formContr b ω)) (formPow ω k)) := by
      have h1 : formMul (formMul Q (formContr a ω)) (formPow ω (2 * r - k)) =
          formMul (formMul (formContr a ω) (formPow ω (2 * r - k))) Qk := by
        rw [hQι a, formMul_assoc, hQ'pow (2 * r - k)]
        have hite : (if Even (2 * r - k) then Q' else Q) = Qk := by simp [Qk, hev_iff]
        rw [hite, ← formMul_assoc]
      rw [h1]; simp only [formMul_assoc]
    have hL_hom : IsHomogForm (2 * r - k) (formMul (formContr a ω) (formPow ω (2 * r - k))) := by
      simpa using isHomogForm_mul (hι_hom a) (hpow_hom (2 * r - k))
    have hR_hom : IsHomogForm k (formMul (formMul Qk (formContr b ω)) (formPow ω k)) := by
      simpa using isHomogForm_mul (isHomogForm_mul hQk_hom (hι_hom b)) (hpow_hom k)
    have htr_eq : S.formTr (formMul (formMul (formContr a ω) (formPow ω (2 * r - k)))
          (formMul (formMul Qk (formContr b ω)) (formPow ω k))) =
        ((-1 : ℂ) ^ ((2 * r - k) * k)) • S.formTr (formMul (formMul (formMul (formMul Qk
          (formContr b ω)) (formPow ω k)) (formContr a ω)) (formPow ω (2 * r - k))) := by
      rw [S.formTr_mul_comm hL_hom hR_hom]; simp only [formMul_assoc]
    change (θ a b : ℂ) • S.formTr (formMul (formMul (formMul (formMul Q (formContr a ω))
        (formPow ω (2 * r - k))) (formContr b ω)) (formPow ω k)) =
      (-((-1 : ℂ) ^ ((2 * r - k) * k))) • ((θ b a : ℂ) • S.formTr (formMul (formMul (formMul
        (formMul Qk (formContr b ω)) (formPow ω k)) (formContr a ω)) (formPow ω (2 * r - k))))
    rw [hmove, htr_eq, show θ a b = -θ b a by have := hθ.apply_symm a b; linarith]
    push_cast
    rw [smul_smul, smul_smul]
    congr 1; ring
  have hP_swap := hswap P P' (fun a ↦ (idemp_swap_contr S hp a).1) hP'pow hP_hom hP'_hom
  have hP'_swap := hswap P' P (fun a ↦ (idemp_swap_contr S hp a).2.1) hPpow hP'_hom hP_hom
  constructor
  · intro hke
    have hprod_ev : Even ((2 * r - k) * k) := hke.mul_left _
    simp only [hP_swap, hP'_swap, ite_eq_left hke, hprod_ev.neg_one_pow, neg_smul, one_smul,
      and_self]
  · intro hko
    have hodd_k : Odd k := Nat.not_even_iff_odd.mp hko
    have hodd_rk : Odd (2 * r - k) := by
      obtain ⟨m, rfl⟩ := hodd_k; exact ⟨r - 1 - m, by omega⟩
    have hprod_odd : Odd ((2 * r - k) * k) := hodd_rk.mul hodd_k
    simp only [hP_swap, hP'_swap, ite_eq_right hko, hprod_odd.neg_one_pow, neg_neg, one_smul,
      and_self]

private lemma moyal_RHS_after_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) {p : E} (hp : p * p = p) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    let after : Fin n → Fin n → DiffForm n E := fun c d ↦
      ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j), (-1 : ℂ) ^ k •
        formMul (formMul (formMul (formMul (formPow ω j) (formContr c ω)) (formPow ω k))
          (formContr d ω)) (formPow ω (2 * r - j - k))
    ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • S.formTr (formMul P (after a b)) =
      ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k •
        ∑ j ∈ Finset.range (2 * r + 1 - k),
          if Even j then moyalSumQ S θ r p P k else -moyalSumQ S θ r p P' k := by
  intro P P' ω after
  have hP'_eq : P' = formOf0 (1 - p) := by rw [formOf0_sub]; rfl
  have hP_hom : IsHomogForm 0 P := isHomogForm_of0 p
  have hP'_hom : IsHomogForm 0 P' := by rw [hP'_eq]; exact isHomogForm_of0 _
  have hω_hom : IsHomogForm 1 ω := S.isHomogForm_diff hP_hom
  have hpow_hom : ∀ m, IsHomogForm m (formPow ω m) := fun m ↦ by
    simpa using isHomogForm_pow hω_hom m
  have hι_hom : ∀ a : Fin n, IsHomogForm 0 (formContr a ω) := fun a ↦ by
    rw [show formContr a ω = formOf0 (S.deriv a p) from S.formContr_diff_of0 a p]
    exact isHomogForm_of0 _
  obtain ⟨_, _, hPpow, _⟩ := idemp_swap_diff S hp
  have hjk : ∀ a b : Fin n, ∀ j ∈ Finset.range (2 * r + 1),
      ∀ k ∈ Finset.range (2 * r + 1 - j),
      S.formTr (formMul P (formMul (formMul (formMul (formMul (formPow ω j)
          (formContr a ω)) (formPow ω k)) (formContr b ω)) (formPow ω (2 * r - j - k)))) =
      if Even j then
        S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
          (formContr b ω)) (formPow ω (2 * r - k)))
      else
        -S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
          (formContr b ω)) (formPow ω (2 * r - k))) := fun a b j hj k hk ↦ by
    have hj_le : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk_le : j + k ≤ 2 * r := by have := Finset.mem_range.mp hk; omega
    let Qj : DiffForm n E := if Even j then P else P'
    have hQj_hom : IsHomogForm 0 Qj := by
      by_cases hje : Even j <;> simp [Qj, hje, hP_hom, hP'_hom]
    let R : DiffForm n E := formMul (formMul (formMul (formMul Qj (formContr a ω))
      (formPow ω k)) (formContr b ω)) (formPow ω (2 * r - j - k))
    have hR_hom : IsHomogForm (2 * r - j) R := by
      have h1 := isHomogForm_mul (isHomogForm_mul (isHomogForm_mul (isHomogForm_mul
        hQj_hom (hι_hom a)) (hpow_hom k)) (hι_hom b)) (hpow_hom (2 * r - j - k))
      convert h1 using 1; omega
    have hmove : formMul P (formMul (formMul (formMul (formMul (formPow ω j)
          (formContr a ω)) (formPow ω k)) (formContr b ω)) (formPow ω (2 * r - j - k))) =
        formMul (formPow ω j) R := by
      calc _ = formMul (formMul (formMul (formMul (formMul P (formPow ω j))
            (formContr a ω)) (formPow ω k)) (formContr b ω)) (formPow ω (2 * r - j - k)) := by
            simp only [formMul_assoc]
        _ = formMul (formPow ω j) R := by
            rw [hPpow j]; simp only [R, Qj, formMul_assoc]; rfl
    rw [hmove, S.formTr_mul_comm (hpow_hom j) hR_hom]
    have hRpow : formMul R (formPow ω j) =
        formMul (formMul (formMul (formMul Qj (formContr a ω)) (formPow ω k))
          (formContr b ω)) (formPow ω (2 * r - k)) := by
      simp only [R, formMul_assoc]
      rw [← formPow_add, show 2 * r - j - k + j = 2 * r - k by omega]
    rw [hRpow]
    by_cases hje : Even j
    · have hprod_ev : Even (j * (2 * r - j)) := hje.mul_right _
      simp only [Qj, ite_eq_left hje, hprod_ev.neg_one_pow, one_smul]
    · have hodd_j : Odd j := Nat.not_even_iff_odd.mp hje
      have hodd_rj : Odd (2 * r - j) := by
        obtain ⟨m, rfl⟩ := hodd_j; exact ⟨r - 1 - m, by omega⟩
      have hprod_odd : Odd (j * (2 * r - j)) := hodd_j.mul hodd_rj
      simp only [Qj, ite_eq_right hje, hprod_odd.neg_one_pow, neg_one_smul]
  have hexp : ∀ a b : Fin n,
      S.formTr (formMul P (after a b)) =
      ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j), (-1 : ℂ) ^ k •
        (if Even j then
          S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k)))
        else
          -S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k)))) := fun a b ↦ by
    simp only [after, formMul_sum_right, S.formTr_sum]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [formMul_smul_right, S.formTr_smul, hjk a b j hj k hk]
  simp_rw [hexp, Finset.smul_sum]
  have hpull : ∑ a : Fin n, ∑ b : Fin n, ∑ j ∈ Finset.range (2 * r + 1),
      ∑ k ∈ Finset.range (2 * r + 1 - j), (θ a b : ℂ) • ((-1 : ℂ) ^ k •
        (if Even j then
          S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k)))
        else
          -S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
            (formContr b ω)) (formPow ω (2 * r - k))))) =
      ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j),
        (-1 : ℂ) ^ k • (if Even j then moyalSumQ S θ r p P k else -moyalSumQ S θ r p P' k) := by
    rw [Finset.sum_comm]
    have h1 : ∀ b : Fin n,
        ∑ a : Fin n, ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j),
          (θ a b : ℂ) • ((-1 : ℂ) ^ k • (if Even j then
            S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k)))
          else
            -S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k))))) =
        ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j), ∑ a : Fin n,
          (θ a b : ℂ) • ((-1 : ℂ) ^ k • (if Even j then
            S.formTr (formMul (formMul (formMul (formMul P (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k)))
          else
            -S.formTr (formMul (formMul (formMul (formMul P' (formContr a ω)) (formPow ω k))
              (formContr b ω)) (formPow ω (2 * r - k))))) := fun _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [smul_comm (θ _ _ : ℂ) ((-1 : ℂ) ^ k), ← Finset.smul_sum]
    congr 1
    by_cases hje : Even j
    · simp only [ite_eq_left hje, moyalSumQ]; rfl
    · simp only [ite_eq_right hje, moyalSumQ, smul_neg, Finset.sum_neg_distrib]; rfl
  rw [hpull]
  have hswap_jk : ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j),
      (-1 : ℂ) ^ k • (if Even j then moyalSumQ S θ r p P k else -moyalSumQ S θ r p P' k) =
      ∑ k ∈ Finset.range (2 * r + 1), ∑ j ∈ Finset.range (2 * r + 1 - k),
        (-1 : ℂ) ^ k • (if Even j then moyalSumQ S θ r p P k else -moyalSumQ S θ r p P' k) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ ⟨q.2, q.1⟩)
      (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
      (fun q₁ _ q₂ _ heq ↦
        Sigma.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (heq_of_eq (congrArg Sigma.fst heq)))
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap_jk]

private lemma moyal_RHS_tr_eq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (r : ℕ) {p : E} (hp : p * p = p) :
    let P : DiffForm n E := formOf0 p
    let P' : DiffForm n E := formOne - P
    let ω : DiffForm n E := S.formDiff P
    ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) •
        S.formTr (formContr b (formContr a (formMul P (formPow ω (2 * (r + 1)))))) =
      ((r + 1 : ℕ) : ℂ) • ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k • (moyalSumQ S θ r p P k - moyalSumQ S θ r p P' k) := by
  intro P P' ω
  have hP_hom : IsHomogForm 0 P := isHomogForm_of0 p
  let after : Fin n → Fin n → DiffForm n E := fun c d ↦
    ∑ j ∈ Finset.range (2 * r + 1), ∑ k ∈ Finset.range (2 * r + 1 - j), (-1 : ℂ) ^ k •
      formMul (formMul (formMul (formMul (formPow ω j) (formContr c ω)) (formPow ω k))
        (formContr d ω)) (formPow ω (2 * r - j - k))
  have hcontr_eq : ∀ a b : Fin n,
      formContr b (formContr a (formMul P (formPow ω (2 * (r + 1))))) =
      formMul P (after a b) - formMul P (after b a) := fun a b ↦ by
    rw [formContr_mul a hP_hom, formContr_of0, formMul_zero_left, zero_add, pow_zero, one_smul,
      formContr_mul b hP_hom, formContr_of0, formMul_zero_left, zero_add, pow_zero, one_smul,
      formContr_contr_pow_diff S a b p (2 * (r + 1)), formMul_sub_right]
    have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have h2 : 2 * (r + 1) - 2 = 2 * r := by omega
    simp only [after, h1, h2]; rfl
  have h2after : ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) •
      S.formTr (formContr b (formContr a (formMul P (formPow ω (2 * (r + 1)))))) =
      (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • S.formTr (formMul P (after a b)) := by
    simp_rw [hcontr_eq, S.formTr_sub, smul_sub, Finset.sum_sub_distrib]
    have hneg : ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • S.formTr (formMul P (after b a)) =
        -∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • S.formTr (formMul P (after a b)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show θ b a = -θ a b from hθ.apply_symm a b]; push_cast; rw [neg_smul]
    rw [hneg, sub_neg_eq_add, two_smul]
  let f : ℕ → ExtForm n := fun k ↦
    ∑ j ∈ Finset.range (2 * r + 1 - k),
      if Even j then moyalSumQ S θ r p P k else -moyalSumQ S θ r p P' k
  have hpair : ∀ k ∈ Finset.range (2 * r + 1),
      f k + f (2 * r - k) =
        ((r + 1 : ℕ) : ℂ) • (moyalSumQ S θ r p P k - moyalSumQ S θ r p P' k) := fun k hk ↦ by
    have hk_le : k ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hf_eq : ∀ t ≤ 2 * r, f t =
        ((((2 * r - t) / 2 + 1 : ℕ) : ℂ) • moyalSumQ S θ r p P t) -
        (((((2 * r - t) + 1) / 2 : ℕ) : ℂ) • moyalSumQ S θ r p P' t) := fun t ht ↦ by
      simp only [f, show 2 * r + 1 - t = (2 * r - t) + 1 by omega]
      exact even_odd_sum_count (moyalSumQ S θ r p P t) (moyalSumQ S θ r p P' t) (2 * r - t)
    rw [hf_eq k hk_le, hf_eq (2 * r - k) (Nat.sub_le _ _), Nat.sub_sub_self hk_le]
    by_cases hke : Even k
    · obtain ⟨hC, hD⟩ := (moyal_CD_symm S hθ r hp hk_le).1 hke
      rw [hC, hD]
      obtain ⟨m, rfl⟩ := hke
      have h1 : (2 * r - (m + m)) / 2 + 1 = r - m + 1 := by omega
      have h2 : (2 * r - (m + m) + 1) / 2 = r - m := by omega
      have h3 : (m + m) / 2 + 1 = m + 1 := by omega
      have h4 : (m + m + 1) / 2 = m := by omega
      rw [h1, h2, h3, h4]
      ext u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hnat1 : ((r - m + 1 : ℕ) : ℂ) + (m : ℂ) = ((r + 1 : ℕ) : ℂ) := by
        exact_mod_cast show (r - m + 1) + m = r + 1 by omega
      have hnat2 : ((r - m : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) = ((r + 1 : ℕ) : ℂ) := by
        exact_mod_cast show (r - m) + (m + 1) = r + 1 by omega
      linear_combination (moyalSumQ S θ r p P (m + m) u) * hnat1 -
        (moyalSumQ S θ r p P' (m + m) u) * hnat2
    · obtain ⟨hC, hD⟩ := (moyal_CD_symm S hθ r hp hk_le).2 hke
      rw [hC, hD]
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hke
      have h1 : (2 * r - (2 * m + 1)) / 2 + 1 = r - m := by omega
      have h2 : (2 * r - (2 * m + 1) + 1) / 2 = r - m := by omega
      have h3 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
      have h4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3, h4]
      ext u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hnat : ((r - m : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) = ((r + 1 : ℕ) : ℂ) := by
        exact_mod_cast show (r - m) + (m + 1) = r + 1 by omega
      linear_combination
        (moyalSumQ S θ r p P (2 * m + 1) u - moyalSumQ S θ r p P' (2 * m + 1) u) * hnat
  have hrev : ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k • f k =
      ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k • f (2 * r - k) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * r - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨2 * r - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk ↦ ?_)
    have hk_le : k ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (2 * r - k) := by
      have hmul : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * r - k) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hk_le, pow_mul, neg_one_sq, one_pow]
      have hsq : (-1 : ℂ) ^ (2 * r - k) * (-1 : ℂ) ^ (2 * r - k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℂ) ^ k
          = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (2 * r - k) * (-1 : ℂ) ^ (2 * r - k)) := by
              rw [hsq, mul_one]
        _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * r - k)) * (-1 : ℂ) ^ (2 * r - k) := by ring
        _ = (-1 : ℂ) ^ (2 * r - k) := by rw [hmul, one_mul]
    rw [hpow, Nat.sub_sub_self hk_le]
  rw [h2after, moyal_RHS_after_eq S θ r hp, two_smul]
  change (∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k • f k) +
      (∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k • f k) = _
  conv_lhs =>
    arg 2
    rw [hrev]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← smul_add, hpair k hk, smul_comm]

/-- **Exact Algebraic Moyal ODE**: for an alternating matrix `θ`, an idempotent `p * p = p`, and
a tangent vector `q'` satisfying the Moyal-deformed idempotent tangent equation
`q' * p + p * q' + S.moyalB θ p p = q'`, the formal Moyal derivative of `S.chernDeg r p` equals
`-extContrOp θ (S.chernDeg (r + 1) p)`. -/
theorem SmoothTraceAlg.moyal_chernDeg_identity {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (r : ℕ) {p q' : E} (hp : p * p = p)
    (hq' : q' * p + p * q' + S.moyalB θ p p = q') :
    S.chernDerivExpr θ r p q' = -extContrOp θ (S.chernDeg (r + 1) p) := by
  rw [SmoothTraceAlg.chernDerivExpr_def, moyal_LHS_tr_eq S θ r hp hq',
    SmoothTraceAlg.chernDeg_def, extContrOp_smul, extContrOp_def]
  simp_rw [S.formTr_contr]
  rw [moyal_RHS_tr_eq S hθ r hp, smul_smul, smul_smul, ← neg_smul, smul_smul]
  congr 1
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hr1, hrf]

end ChernMoyal

end CStarAlgebra
