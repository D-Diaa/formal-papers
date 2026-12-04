module

public import PaperLib.Probability.RandomMatrixUniversality.ResolventExpansion

/-!
# Lone-Index Decoupling Expansion for Resolvent Products

This module establishes global `L^{4p}` moment bounds for symbolic resolvent factors and proves the
iterative lone-index Schur decoupling bound for products of `2p` row/column fluctuations
`Q_{i_r}((G_{i_r i_r})⁻¹)`.

## Main Definitions and Results
* `ProbabilityTheory.atomGlobalScale`: uniform polynomial scale controlling global `L^{4p}` moments.
* `ProbabilityTheory.TermWF`, `ProbabilityTheory.termEffDeg`: well-formedness and effective
  off-diagonal degree of `2p`-factor terms.
* `ProbabilityTheory.integral_norm_expandTermLoneList_le`: iterative decoupling over all lone
  positions, increasing effective off-diagonal degree by the number of lone indices.
-/

open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

variable {N : ℕ}

/-! ### Global Moment Bounds and Lone-Index Expansion of Factor Products -/

/-- Worst-case deterministic `L^{4p}` scale bound for a single resolvent atom. -/
noncomputable def atomGlobalScale (z : ℂ) (M : ℝ) : ℝ :=
  9 * (2 + M + ‖z‖ + z.im⁻¹ * (2 + M))

theorem one_le_atomGlobalScale {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : 0 ≤ M) :
    1 ≤ atomGlobalScale z M := by
  rw [atomGlobalScale]
  have : 0 ≤ z.im⁻¹ * (2 + M) := by positivity
  linarith [norm_nonneg z]

private lemma inv_im_le_atomGlobalScale {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : 0 ≤ M) :
    z.im⁻¹ ≤ atomGlobalScale z M := by
  rw [atomGlobalScale]
  have h0 : 0 < z.im⁻¹ := inv_pos.mpr hz
  have h1 : z.im⁻¹ ≤ z.im⁻¹ * (2 + M) := by nlinarith
  linarith [norm_nonneg z]

private lemma integral_norm_evalAtom_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {r_max q d : ℕ} (hq : 1 ≤ q) (hqr : 2 * q ≤ r_max)
    {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((2 * r_max : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (2 * r_max) ∂μ u ≤ M * (N : ℝ)⁻¹ ^ r_max)
    {z : ℂ} (hz : 0 < z.im) {a : ResAtom N} (hwf : AtomWF d a) :
    Integrable (fun x ↦ ‖evalAtom z x a‖ ^ (2 * q)) (Measure.pi μ) ∧
      ∫ x, ‖evalAtom z x a‖ ^ (2 * q) ∂Measure.pi μ ≤ atomGlobalScale z M ^ (2 * q) := by
  cases a with
  | entry T u v =>
    have hpt (x : UpperIdx N → ℂ) : ‖evalAtom z x (.entry T u v)‖ ^ (2 * q) ≤
        atomGlobalScale z M ^ (2 * q) := by
      rw [evalAtom_entry]
      have h1 : ‖minorResEntry (hermOfUpper x) z T u v‖ ≤ z.im⁻¹ :=
        norm_minorResEntry_le (isHermitian_hermOfUpper x) hz T u v
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (inv_im_le_atomGlobalScale hz hM)) _
    have hint : Integrable (fun x ↦ ‖evalAtom z x (.entry T u v)‖ ^ (2 * q)) (Measure.pi μ) :=
      (integrable_const (atomGlobalScale z M ^ (2 * q))).mono'
        ((measurable_evalAtom z (.entry T u v)).norm.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt x)
    refine ⟨hint, ?_⟩
    calc ∫ x, ‖evalAtom z x (.entry T u v)‖ ^ (2 * q) ∂Measure.pi μ
        ≤ ∫ _x, atomGlobalScale z M ^ (2 * q) ∂Measure.pi μ :=
          integral_mono hint (integrable_const _) hpt
      _ = atomGlobalScale z M ^ (2 * q) := by
          rw [integral_const, probReal_univ, one_smul]
  | invDiag T u =>
    have hstats (k : UpperIdx N) :=
      mom_le_of_higher (N := N) (m := 2 * q) (r := r_max) (by omega) hqr hN (hlp k) (hmom k)
    have hinv := integral_norm_inv_minorResEntry_self_pow_le (μ := μ) (p := q) hq (M := 1 + M)
      (by linarith) hN
      (fun k ↦ by convert (hstats k).1 using 2; omega)
      (fun k ↦ by convert (hstats k).2 using 1; congr 1; ext c; congr 1; ring)
      hz hwf.1
    simp_rw [evalAtom_invDiag]
    refine ⟨hinv.1, hinv.2.trans ?_⟩
    set S := 2 + M + ‖z‖ + z.im⁻¹ * (2 + M)
    have hS1 : 1 ≤ S := by
      have : 0 ≤ z.im⁻¹ * (2 + M) := by positivity
      linarith [norm_nonneg z]
    have h1 : 1 + (1 + M) ≤ S ^ (2 * q) := by
      have hle : 1 + (1 + M) ≤ S := by
        have : 0 ≤ z.im⁻¹ * (2 + M) := by positivity
        linarith [norm_nonneg z]
      exact hle.trans (le_self_pow₀ hS1 (by omega))
    have h2 : ‖z‖ ^ (2 * q) ≤ S ^ (2 * q) :=
      pow_le_pow_left₀ (norm_nonneg _) (by
        have : 0 ≤ z.im⁻¹ * (2 + M) := by positivity
        linarith) _
    have h3 : z.im⁻¹ ^ (2 * q) * (1 + M) ≤ S ^ (2 * q) := by
      have hMle : 1 + M ≤ (2 + M) ^ (2 * q) := by
        have h2M : 1 ≤ 2 + M := by linarith
        exact (by linarith : 1 + M ≤ 2 + M).trans (le_self_pow₀ h2M (by omega))
      calc z.im⁻¹ ^ (2 * q) * (1 + M)
          ≤ z.im⁻¹ ^ (2 * q) * (2 + M) ^ (2 * q) :=
            mul_le_mul_of_nonneg_left hMle (by positivity)
        _ = (z.im⁻¹ * (2 + M)) ^ (2 * q) := (mul_pow _ _ _).symm
        _ ≤ S ^ (2 * q) := pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) _
    have hsum : (1 + (1 + M)) + ‖z‖ ^ (2 * q) + z.im⁻¹ ^ (2 * q) * (1 + M) ≤
        3 ^ (2 * q) * S ^ (2 * q) := by
      have h3le : (3 : ℝ) ≤ 3 ^ (2 * q) := le_self_pow₀ (by norm_num) (by omega)
      nlinarith [pow_nonneg (by linarith : 0 ≤ S) (2 * q)]
    calc 3 ^ (2 * q) * ((1 + (1 + M)) + ‖z‖ ^ (2 * q) + z.im⁻¹ ^ (2 * q) * (1 + M))
        ≤ 3 ^ (2 * q) * (3 ^ (2 * q) * S ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (9 * S) ^ (2 * q) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ = atomGlobalScale z M ^ (2 * q) := rfl

private lemma norm_list_evalAtom_prod_le {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : 0 ≤ M)
    (x : UpperIdx N → ℂ) (atoms : List (ResAtom N)) :
    ‖(atoms.map (evalAtom z x)).prod‖ ≤
      atomGlobalScale z M ^ (atoms.length - atoms.countP isInvDiagAtom) *
        ‖((atoms.filter isInvDiagAtom).map (evalAtom z x)).prod‖ := by
  have hW0 : 0 ≤ atomGlobalScale z M := by linarith [one_le_atomGlobalScale hz hM]
  induction atoms with
  | nil => simp
  | cons a rest ih =>
    have hcnt_le : rest.countP isInvDiagAtom ≤ rest.length := List.countP_le_length
    cases a with
    | entry T u v =>
      have ha_le : ‖evalAtom z x (.entry T u v)‖ ≤ atomGlobalScale z M := by
        rw [evalAtom_entry]
        exact (norm_minorResEntry_le (isHermitian_hermOfUpper x) hz T u v).trans
          (inv_im_le_atomGlobalScale hz hM)
      have his : isInvDiagAtom (.entry T u v) = false := rfl
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, List.countP_cons,
        his, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Nat.add_zero]
      have hsub : rest.length + 1 - rest.countP isInvDiagAtom =
          (rest.length - rest.countP isInvDiagAtom) + 1 := by omega
      rw [hsub, pow_succ']
      calc ‖evalAtom z x (.entry T u v)‖ * ‖(rest.map (evalAtom z x)).prod‖
          ≤ atomGlobalScale z M *
              (atomGlobalScale z M ^ (rest.length - rest.countP isInvDiagAtom) *
                ‖((rest.filter isInvDiagAtom).map (evalAtom z x)).prod‖) :=
            mul_le_mul ha_le ih (norm_nonneg _) hW0
        _ = _ := by ring
    | invDiag T u =>
      have his : isInvDiagAtom (.invDiag T u) = true := rfl
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, List.countP_cons,
        his, ↓reduceIte, List.filter_cons, Nat.add_sub_add_right]
      calc ‖evalAtom z x (.invDiag T u)‖ * ‖(rest.map (evalAtom z x)).prod‖
          ≤ ‖evalAtom z x (.invDiag T u)‖ *
              (atomGlobalScale z M ^ (rest.length - rest.countP isInvDiagAtom) *
                ‖((rest.filter isInvDiagAtom).map (evalAtom z x)).prod‖) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = _ := by ring

private lemma integral_norm_list_evalAtom_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p d : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) (atoms : List (ResAtom N))
    (hwf : ∀ a ∈ atoms, AtomWF d a)
    (hinv : atoms.countP isInvDiagAtom ≤ 4 * p + 1) (hlen : atoms.length ≤ 1 + 8 * p) :
    Integrable (fun x ↦ ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p)) (Measure.pi μ) ∧
      ∫ x, ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p) ∂Measure.pi μ ≤
        atomGlobalScale z M ^ (4 * p * (1 + 8 * p)) := by
  have hW1 : 1 ≤ atomGlobalScale z M := one_le_atomGlobalScale hz hM
  have hWpos : 0 < atomGlobalScale z M := by linarith
  have hmeas_prod : Measurable (fun x : UpperIdx N → ℂ ↦ (atoms.map (evalAtom z x)).prod) := by
    clear hwf hinv hlen
    induction atoms with
    | nil => simp [measurable_const]
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (measurable_evalAtom z a).mul ih
  set invL := atoms.filter isInvDiagAtom
  have hinvL_len : invL.length = atoms.countP isInvDiagAtom := by
    change (atoms.filter isInvDiagAtom).length = atoms.countP isInvDiagAtom
    clear invL hwf hinv hlen hmeas_prod
    induction atoms with
    | nil => simp
    | cons a rest ih =>
      cases h : isInvDiagAtom a <;> simp [h, ih]
  have hcnt_le : invL.length ≤ atoms.length := by rw [hinvL_len]; exact List.countP_le_length
  have hinvL_bound :
      Integrable (fun x ↦ ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p)) (Measure.pi μ) ∧
        ∫ x, ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) ∂Measure.pi μ ≤
          atomGlobalScale z M ^ (4 * p * invL.length) := by
    by_cases hk0 : invL.length = 0
    · have hnil : invL = [] := List.eq_nil_of_length_eq_zero hk0
      simp only [hnil, List.map_nil, List.prod_nil, norm_one, one_pow, List.length_nil, mul_zero,
        pow_zero]
      exact ⟨integrable_const 1, by rw [integral_const, probReal_univ, one_smul]⟩
    · set k := invL.length
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_le : k ≤ 4 * p + 1 := by omega
      let F : Fin k → (UpperIdx N → ℂ) → ℂ :=
        fun r x ↦ (evalAtom z x (invL.get r)) ^ (4 * p)
      have hF_meas (r : Fin k) : AEStronglyMeasurable (F r) (Measure.pi μ) :=
        ((measurable_evalAtom z (invL.get r)).pow_const (4 * p)).aestronglyMeasurable
      have hF_atom (r : Fin k) :
          Integrable (fun x ↦ ‖F r x‖ ^ k) (Measure.pi μ) ∧
            ∫ x, ‖F r x‖ ^ k ∂Measure.pi μ ≤ (atomGlobalScale z M ^ (4 * p)) ^ k := by
        have hmem : invL.get r ∈ atoms := (List.mem_filter.mp (List.get_mem invL r)).1
        have hq_le : 2 * (2 * p * k) ≤ 4 * p * (4 * p + 1) := by nlinarith
        have hexp_eq : 2 * (4 * p * (4 * p + 1)) = 8 * p * (4 * p + 1) := by ring
        have hlp' : ∀ u, MemLp (id : ℂ → ℂ) ((2 * (4 * p * (4 * p + 1)) : ℕ) : ℝ≥0∞) (μ u) :=
          fun u ↦ by rw [hexp_eq]; exact hlp u
        have hmom' : ∀ u, ∫ c : ℂ, ‖c‖ ^ (2 * (4 * p * (4 * p + 1))) ∂μ u ≤
            M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)) :=
          fun u ↦ by rw [hexp_eq]; exact hmom u
        have ha := integral_norm_evalAtom_pow_le (μ := μ) (r_max := 4 * p * (4 * p + 1))
          (q := 2 * p * k) (by nlinarith) hq_le hM hN hlp' hmom' hz (hwf _ hmem)
        have hpow_eq : ∀ x, ‖F r x‖ ^ k = ‖evalAtom z x (invL.get r)‖ ^ (2 * (2 * p * k)) :=
          fun x ↦ by
            simp only [F, norm_pow, ← pow_mul]
            congr 1; ring
        simp_rw [hpow_eq]
        refine ⟨ha.1, ha.2.trans_eq ?_⟩
        rw [← pow_mul]; congr 1; ring
      have hprod := integral_norm_prod_le_of_pow_le hk
        (B := fun _ : Fin k ↦ atomGlobalScale z M ^ (4 * p))
        (fun _ ↦ by positivity) hF_meas (fun r ↦ (hF_atom r).1) (fun r ↦ (hF_atom r).2)
      have hprod_eq (x : UpperIdx N → ℂ) :
          ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) = ‖∏ r : Fin k, F r x‖ := by
        have hlist : (invL.map (evalAtom z x)).prod = ∏ r : Fin k, evalAtom z x (invL.get r) := by
          rw [← List.prod_ofFn]
          congr 1
          exact List.ext_get (by simp [k]) (fun n h1 h2 ↦ by simp)
        rw [hlist, norm_prod, Finset.prod_pow]
        simp only [norm_prod, norm_pow]
      refine ⟨hprod.1.norm.congr (ae_of_all _ fun x ↦ (hprod_eq x).symm), ?_⟩
      simp_rw [hprod_eq]
      have hpos_int : ∫ x, ‖∏ r : Fin k, F r x‖ ∂Measure.pi μ =
          ‖∫ x, ((‖∏ r : Fin k, F r x‖ : ℝ) : ℂ) ∂Measure.pi μ‖ := by
        have hcomm := Complex.ofRealCLM.integral_comp_comm hprod.1.norm
        simp only [Complex.ofRealCLM_apply] at hcomm
        rw [hcomm, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hprod_abs := integral_norm_prod_le_of_pow_le hk
        (F := fun r x ↦ ((‖F r x‖ : ℝ) : ℂ))
        (B := fun _ : Fin k ↦ atomGlobalScale z M ^ (4 * p))
        (fun _ ↦ by positivity)
        (fun r ↦ Complex.continuous_ofReal.comp_aestronglyMeasurable (hF_meas r).norm)
        (fun r ↦ by
          convert (hF_atom r).1 using 1; ext x
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
        (fun r ↦ by
          convert (hF_atom r).2 using 1; congr 1; ext x
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
      have hrew : (fun x ↦ ((‖∏ r : Fin k, F r x‖ : ℝ) : ℂ)) =
          fun x ↦ ∏ r : Fin k, ((‖F r x‖ : ℝ) : ℂ) := by
        ext x; rw [norm_prod, ← Complex.ofReal_prod]
      rw [hpos_int, hrew]
      refine hprod_abs.2.trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hpt (x : UpperIdx N → ℂ) :
      ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p) ≤
        atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
          ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) := by
    have h1 := norm_list_evalAtom_prod_le hz hM x atoms
    rw [← hinvL_len] at h1
    calc ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p)
        ≤ (atomGlobalScale z M ^ (atoms.length - invL.length) *
            ‖(invL.map (evalAtom z x)).prod‖) ^ (4 * p) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
            ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) := by
          rw [mul_pow, ← pow_mul, mul_comm (atoms.length - invL.length) (4 * p)]
  have hdom : Integrable (fun x ↦
      atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
        ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p)) (Measure.pi μ) :=
    hinvL_bound.1.const_mul _
  have hint : Integrable (fun x ↦ ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p)) (Measure.pi μ) :=
    hdom.mono' (hmeas_prod.norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x, ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p) ∂Measure.pi μ
      ≤ ∫ x, atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
          ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) ∂Measure.pi μ :=
        integral_mono hint hdom hpt
    _ = atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
          ∫ x, ‖(invL.map (evalAtom z x)).prod‖ ^ (4 * p) ∂Measure.pi μ :=
        integral_const_mul _ _
    _ ≤ atomGlobalScale z M ^ (4 * p * (atoms.length - invL.length)) *
          atomGlobalScale z M ^ (4 * p * invL.length) :=
        mul_le_mul_of_nonneg_left hinvL_bound.2 (by positivity)
    _ = atomGlobalScale z M ^ (4 * p * atoms.length) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel hcnt_le]
    _ ≤ atomGlobalScale z M ^ (4 * p * (1 + 8 * p)) :=
        pow_le_pow_right₀ hW1 (Nat.mul_le_mul_left (4 * p) hlen)

theorem evalBody_L4p_bound {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p d : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {f : ResFactor N} (hwf : FactorWF d f)
    (hinv : factorInvCount f ≤ 4 * p + 1) (hlen : factorAtomLen f ≤ 1 + 8 * p) :
    Integrable (fun x ↦ ‖evalBody z x f‖ ^ (4 * p)) (Measure.pi μ) ∧
      ∫ x, ‖evalBody z x f‖ ^ (4 * p) ∂Measure.pi μ ≤
        atomGlobalScale z M ^ (4 * p * (1 + 8 * p)) ∧
      Integrable (fun x ↦ evalBody z x f) (Measure.pi μ) := by
  have hW1 : 1 ≤ atomGlobalScale z M := one_le_atomGlobalScale hz hM
  have h4p : Integrable (fun x ↦ ‖evalBody z x f‖ ^ (4 * p)) (Measure.pi μ) ∧
      ∫ x, ‖evalBody z x f‖ ^ (4 * p) ∂Measure.pi μ ≤
        atomGlobalScale z M ^ (4 * p * (1 + 8 * p)) := by
    rcases f with ⟨i, c, kind⟩
    cases kind with
    | base T =>
      rw [factorWF_base] at hwf
      have hexp_eq : 2 * (4 * p * (4 * p + 1)) = 8 * p * (4 * p + 1) := by ring
      have hlp' : ∀ u, MemLp (id : ℂ → ℂ) ((2 * (4 * p * (4 * p + 1)) : ℕ) : ℝ≥0∞) (μ u) :=
        fun u ↦ by rw [hexp_eq]; exact hlp u
      have hmom' : ∀ u, ∫ c : ℂ, ‖c‖ ^ (2 * (4 * p * (4 * p + 1))) ∂μ u ≤
          M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)) :=
        fun u ↦ by rw [hexp_eq]; exact hmom u
      have ha := integral_norm_evalAtom_pow_le (μ := μ) (r_max := 4 * p * (4 * p + 1))
        (q := 2 * p) (by omega) (by nlinarith) hM hN hlp' hmom' hz
        (a := .invDiag T i) hwf
      have heq : ∀ x, ‖evalBody z x ⟨i, c, .base T⟩‖ ^ (4 * p) =
          ‖evalAtom z x (.invDiag T i)‖ ^ (2 * (2 * p)) := fun x ↦ by
        rw [evalBody_base, evalAtom_invDiag]; congr 1; ring
      simp_rw [heq]
      refine ⟨ha.1, ha.2.trans ?_⟩
      exact pow_le_pow_right₀ hW1 (by nlinarith)
    | expanded s atoms =>
      rw [factorWF_expanded] at hwf
      simp only [factorInvCount_expanded] at hinv
      simp only [factorAtomLen_expanded] at hlen
      have hl := integral_norm_list_evalAtom_pow_le hp hM hN hlp hmom hz atoms hwf.2.1 hinv hlen
      have heq : ∀ x, ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ^ (4 * p) =
          ‖(atoms.map (evalAtom z x)).prod‖ ^ (4 * p) := fun x ↦ by
        rw [evalBody_expanded, norm_mul, hwf.1, one_mul]
      simp_rw [heq]
      exact hl
  have hint1 : Integrable (fun x ↦ evalBody z x f) (Measure.pi μ) := by
    refine ((integrable_const (1 : ℝ)).add h4p.1).mono'
      (measurable_evalBody z f).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    by_cases h1 : ‖evalBody z x f‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg (evalBody z x f)) (4 * p)]
    · push Not at h1
      linarith [le_self_pow₀ h1.le (show 4 * p ≠ 0 by omega)]
  exact ⟨h4p.1, h4p.2, hint1⟩

theorem evalFactor_L4p_L2p {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p d : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {f : ResFactor N} (hwf : FactorWF d f)
    (hinv : factorInvCount f ≤ 4 * p + 1) (hlen : factorAtomLen f ≤ 1 + 8 * p) :
    Integrable (fun x ↦ ‖evalFactor μ z f x‖ ^ (4 * p)) (Measure.pi μ) ∧
      ∫ x, ‖evalFactor μ z f x‖ ^ (4 * p) ∂Measure.pi μ ≤
        (2 * atomGlobalScale z M ^ (1 + 8 * p)) ^ (4 * p) ∧
      Integrable (fun x ↦ ‖evalFactor μ z f x‖ ^ (2 * p)) (Measure.pi μ) := by
  have hb := evalBody_L4p_bound hp hM hN hlp hmom hz hwf hinv hlen
  have hfl := integral_norm_rowColFluct_pow_le (μ := μ) f.idx (k := 4 * p) (by omega)
    (measurable_evalBody z f).stronglyMeasurable hb.1
  have hnorm_eq (x : UpperIdx N → ℂ) :
      ‖evalFactor μ z f x‖ = ‖rowColFluct μ f.idx (fun y ↦ evalBody z y f) x‖ := by
    rw [evalFactor_def, norm_conjBool]
  simp_rw [hnorm_eq]
  have h4p_bd : ∫ x, ‖rowColFluct μ f.idx (fun y ↦ evalBody z y f) x‖ ^ (4 * p) ∂Measure.pi μ ≤
      (2 * atomGlobalScale z M ^ (1 + 8 * p)) ^ (4 * p) := by
    calc ∫ x, ‖rowColFluct μ f.idx (fun y ↦ evalBody z y f) x‖ ^ (4 * p) ∂Measure.pi μ
        ≤ (2 : ℝ) ^ (4 * p) * ∫ x, ‖evalBody z x f‖ ^ (4 * p) ∂Measure.pi μ := hfl.2
      _ ≤ (2 : ℝ) ^ (4 * p) * atomGlobalScale z M ^ (4 * p * (1 + 8 * p)) :=
          mul_le_mul_of_nonneg_left hb.2.1 (by positivity)
      _ = (2 * atomGlobalScale z M ^ (1 + 8 * p)) ^ (4 * p) := by
          rw [mul_pow, ← pow_mul, mul_comm (1 + 8 * p) (4 * p)]
  have h2p_int : Integrable (fun x ↦ ‖rowColFluct μ f.idx (fun y ↦ evalBody z y f) x‖ ^ (2 * p))
      (Measure.pi μ) := by
    refine ((integrable_const (1 : ℝ)).add hfl.1).mono'
      ((stronglyMeasurable_rowColFluct μ f.idx
        (measurable_evalBody z f).stronglyMeasurable).norm.pow _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    set u := ‖rowColFluct μ f.idx (fun y ↦ evalBody z y f) x‖
    have hu0 : 0 ≤ u := norm_nonneg _
    by_cases h1 : u ≤ 1
    · linarith [pow_le_one₀ hu0 h1 (n := 2 * p), pow_nonneg hu0 (4 * p)]
    · push Not at h1
      have := pow_le_pow_right₀ h1.le (show 2 * p ≤ 4 * p by omega)
      linarith
  exact ⟨hfl.1, h4p_bd, h2p_int⟩

private lemma evalFactor_ae_eq_addT_add_sum_rem {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p k : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {j : Fin N} {f : ResFactor N}
    (hwf : FactorWF k f) (hne : FactorNoEndpoint j f)
    (hinv : factorInvCount f + 2 ≤ 4 * p + 1) (hlen : factorAtomLen f + 4 ≤ 1 + 8 * p) :
    evalFactor μ z f =ᵐ[Measure.pi μ] fun x ↦
      evalFactor μ z (factorAddT j f) x +
        ((expandFactorRem j f).map (fun g ↦ evalFactor μ z g x)).sum := by
  have hadd_p := factorAddT_props hwf hne
  have hrem_p := expandFactorRem_props hwf hne
  have hint_lead : Integrable (fun x ↦ evalBody z x (factorAddT j f)) (Measure.pi μ) :=
    (evalBody_L4p_bound hp hM hN hlp hmom hz hadd_p.2.1 (by omega) (by omega)).2.2
  have hint_rem (g : ResFactor N) (hg : g ∈ expandFactorRem j f) :
      Integrable (fun x ↦ evalBody z x g) (Measure.pi μ) := by
    have hgp := hrem_p.2 g hg
    exact (evalBody_L4p_bound hp hM hN hlp hmom hz hgp.1 (by omega) (by omega)).2.2
  have hsum_int : Integrable (fun x ↦ ((expandFactorRem j f).map (fun g ↦ evalBody z x g)).sum)
      (Measure.pi μ) := by
    have : ∀ L : List (ResFactor N),
        (∀ g ∈ L, Integrable (fun x ↦ evalBody z x g) (Measure.pi μ)) →
        Integrable (fun x ↦ (L.map (fun g ↦ evalBody z x g)).sum) (Measure.pi μ) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
        intro hL
        exact ((hL g (List.mem_cons_self ..)).add
          (ih fun u hu ↦ hL u (List.mem_cons_of_mem g hu))).congr
          (ae_of_all _ fun x ↦ by simp)
    exact this _ hint_rem
  have hbody_eq : (fun x ↦ evalBody z x f) =
      fun x ↦ evalBody z x (factorAddT j f) +
        ((expandFactorRem j f).map (fun g ↦ evalBody z x g)).sum :=
    funext fun x ↦ evalBody_eq_addT_add_sum_rem hz.ne' x hwf hne
  have hfl_add := rowColFluct_add_ae (μ := μ) f.idx hint_lead hsum_int
  have hfl_list := rowColFluct_listSum_ae (μ := μ) f.idx
    ((expandFactorRem j f).map fun g ↦ (fun x ↦ evalBody z x g))
    (fun φ hφ ↦ by
      rcases List.mem_map.mp hφ with ⟨g, hg, rfl⟩
      exact hint_rem g hg)
  filter_upwards [hfl_add, hfl_list] with x hx_add hx_list
  have h1 : rowColFluct μ f.idx (fun y ↦ evalBody z y f) x =
      rowColFluct μ f.idx (fun y ↦ evalBody z y (factorAddT j f)) x +
        ((expandFactorRem j f).map fun g ↦ rowColFluct μ f.idx (fun y ↦ evalBody z y g) x).sum := by
    rw [hbody_eq, hx_add]
    congr 1
    simpa only [List.map_map, Function.comp_def] using hx_list
  rw [evalFactor_def, evalFactor_def, h1, conjBool_add, conjBool_listSum,
    factorAddT_conj, factorAddT_idx, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
  simp only [Function.comp_apply, evalFactor_def, expandFactorRem_conj hg, expandFactorRem_idx hg]

/-- Well-formedness of a `2p`-factor product term after at most `k` lone-index expansions. -/
def TermWF (p k : ℕ) (T : Fin (2 * p) → ResFactor N) : Prop :=
  ∀ r : Fin (2 * p),
    FactorWF k (T r) ∧ factorInvCount (T r) ≤ 1 + 2 * k ∧ factorAtomLen (T r) ≤ 1 + 4 * k

/-- Total effective `Φ`-degree of a `2p`-factor product term. -/
def termEffDeg {p : ℕ} (T : Fin (2 * p) → ResFactor N) : ℕ :=
  ∑ r : Fin (2 * p), factorEffDeg (T r)

theorem termWF_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T : Fin (2 * p) → ResFactor N}
    (hT : TermWF p k₁ T) : TermWF p k₂ T :=
  fun r ↦ ⟨factorWF_mono hk (hT r).1, by have := (hT r).2.1; omega, by have := (hT r).2.2; omega⟩

theorem integrable_evalTerm {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p k : ℕ} (hp : 1 ≤ p) (hk : k ≤ 2 * p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {T : Fin (2 * p) → ResFactor N} (hT : TermWF p k T) :
    Integrable (fun x ↦ ∏ r : Fin (2 * p), evalFactor μ z (T r) x) (Measure.pi μ) := by
  have hfac (r : Fin (2 * p)) :=
    evalFactor_L4p_L2p hp hM hN hlp hmom hz (hT r).1
      (by have := (hT r).2.1; omega) (by have := (hT r).2.2; omega)
  let B : Fin (2 * p) → ℝ := fun r ↦
    1 + (∫ x, ‖evalFactor μ z (T r) x‖ ^ (2 * p) ∂Measure.pi μ)
  have hB_pos (r : Fin (2 * p)) : 0 < B r := by
    have : 0 ≤ ∫ x, ‖evalFactor μ z (T r) x‖ ^ (2 * p) ∂Measure.pi μ :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
    linarith
  have hB_bd (r : Fin (2 * p)) :
      ∫ x, ‖evalFactor μ z (T r) x‖ ^ (2 * p) ∂Measure.pi μ ≤ B r ^ (2 * p) := by
    have h1 : 1 ≤ B r := by
      have : 0 ≤ ∫ x, ‖evalFactor μ z (T r) x‖ ^ (2 * p) ∂Measure.pi μ :=
        integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
      linarith
    have hle : ∫ x, ‖evalFactor μ z (T r) x‖ ^ (2 * p) ∂Measure.pi μ ≤ B r := by
      dsimp only [B]; linarith
    exact hle.trans (le_self_pow₀ h1 (by omega))
  exact (integral_norm_prod_le_of_pow_le (by omega) hB_pos
    (fun r ↦ (stronglyMeasurable_evalFactor μ z (T r)).aestronglyMeasurable)
    (fun r ↦ (hfac r).2.2) hB_bd).1

/-- Telescoping remainder list from expanding index `j` out of a list of factor positions. -/
def expandPosList {p : ℕ} (j : Fin N) :
    List (Fin (2 * p)) → (Fin (2 * p) → ResFactor N) → List (Fin (2 * p) → ResFactor N)
  | [], _ => []
  | r :: rs, T =>
    let T_lead := Function.update T r (factorAddT j (T r))
    let headRem := (expandFactorRem j (T r)).map fun g ↦ Function.update T r g
    headRem ++ expandPosList j rs T_lead

private def updateAddTList {p : ℕ} (j : Fin N) :
    List (Fin (2 * p)) → (Fin (2 * p) → ResFactor N) → (Fin (2 * p) → ResFactor N)
  | [], T => T
  | r :: rs, T => updateAddTList j rs (Function.update T r (factorAddT j (T r)))

private lemma updateAddTList_apply {p : ℕ} (j : Fin N) (L : List (Fin (2 * p)))
    (T : Fin (2 * p) → ResFactor N) (hnd : L.Nodup) (s : Fin (2 * p)) :
    updateAddTList j L T s = if s ∈ L then factorAddT j (T s) else T s := by
  induction L generalizing T with
  | nil => simp [updateAddTList]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hrs_nd⟩
    simp only [updateAddTList, List.mem_cons]
    rw [ih _ hrs_nd]
    by_cases hs : s = r
    · subst hs; simp [hr_not]
    · by_cases hrs : s ∈ rs <;> simp [hs, hrs]

private lemma expandPosList_props {p k : ℕ} (j : Fin N) (L : List (Fin (2 * p)))
    (hnd : L.Nodup) (T : Fin (2 * p) → ResFactor N)
    (hT_all : TermWF p (k + 1) T)
    (hT_L : ∀ s ∈ L,
      FactorWF k (T s) ∧ factorInvCount (T s) ≤ 1 + 2 * k ∧ factorAtomLen (T s) ≤ 1 + 4 * k)
    (hne : ∀ s ∈ L, FactorNoEndpoint j (T s)) :
    (expandPosList j L T).length ≤ L.length * (1 + 4 * k) ∧
    ∀ T' ∈ expandPosList j L T,
      TermWF p (k + 1) T' ∧
      termEffDeg T' ≥ termEffDeg T + 1 ∧
      (∀ s : Fin (2 * p), (T' s).idx = (T s).idx) ∧
      (∀ j' : Fin N, j' ≠ j → ∀ r' : Fin (2 * p),
        (∀ s : Fin (2 * p), s ≠ r' → FactorNoEndpoint j' (T s)) →
        (∀ s : Fin (2 * p), s ≠ r' → FactorNoEndpoint j' (T' s))) := by
  induction L generalizing T with
  | nil => simp [expandPosList]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hrs_nd⟩
    have hr_k := hT_L r (List.mem_cons_self ..)
    have hr_ne := hne r (List.mem_cons_self ..)
    have hadd_p := factorAddT_props hr_k.1 hr_ne
    have hrem_p := expandFactorRem_props hr_k.1 hr_ne
    set T_lead := Function.update T r (factorAddT j (T r))
    have hT_lead_all : TermWF p (k + 1) T_lead := fun s ↦ by
      by_cases hs : s = r
      · subst hs; simp only [T_lead, Function.update_self]
        exact ⟨hadd_p.2.1, by omega, by omega⟩
      · simp only [T_lead, Function.update_of_ne hs]; exact hT_all s
    have hT_lead_rs : ∀ s ∈ rs,
        FactorWF k (T_lead s) ∧ factorInvCount (T_lead s) ≤ 1 + 2 * k ∧
          factorAtomLen (T_lead s) ≤ 1 + 4 * k := by
      intro s hs
      have hsr : s ≠ r := fun h ↦ hr_not (h ▸ hs)
      simpa only [T_lead, Function.update_of_ne hsr] using hT_L s (List.mem_cons_of_mem r hs)
    have hT_lead_ne : ∀ s ∈ rs, FactorNoEndpoint j (T_lead s) := by
      intro s hs
      have hsr : s ≠ r := fun h ↦ hr_not (h ▸ hs)
      simpa only [T_lead, Function.update_of_ne hsr] using hne s (List.mem_cons_of_mem r hs)
    obtain ⟨hlen_rs, hmem_rs⟩ := ih hrs_nd T_lead hT_lead_all hT_lead_rs hT_lead_ne
    have hdeg_lead : termEffDeg T_lead = termEffDeg T := by
      simp only [termEffDeg]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s = r
      · subst hs; simp [T_lead, hadd_p.2.2.2.1]
      · simp [T_lead, Function.update_of_ne hs]
    refine ⟨?_, ?_⟩
    · simp only [expandPosList, List.length_append, List.length_map, List.length_cons]
      have h1 : (expandFactorRem j (T r)).length ≤ 1 + 4 * k := hrem_p.1.trans hr_k.2.2
      nlinarith
    · intro T' hT'
      simp only [expandPosList, List.mem_append, List.mem_map] at hT'
      rcases hT' with ⟨g, hg, rfl⟩ | htail
      · have hgp := hrem_p.2 g hg
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s
          by_cases hs : s = r
          · subst hs; simp only [Function.update_self]
            exact ⟨hgp.1, by omega, by omega⟩
          · simp only [Function.update_of_ne hs]; exact hT_all s
        · have hdeg_eq : termEffDeg (Function.update T r g) + factorEffDeg (T r) =
              termEffDeg T + factorEffDeg g := by
            simp only [termEffDeg]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            have hrest : ∑ s ∈ Finset.univ.erase r, factorEffDeg (Function.update T r g s) =
                ∑ s ∈ Finset.univ.erase r, factorEffDeg (T s) :=
              Finset.sum_congr rfl fun s hs ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
            rw [Function.update_self, hrest]; omega
          omega
        · intro s
          by_cases hs : s = r
          · subst hs; simp [expandFactorRem_idx hg]
          · simp [Function.update_of_ne hs]
        · intro j' hj' r' hne' s hs
          by_cases hsr : s = r
          · subst hsr; simp only [Function.update_self]
            exact hgp.2.1 j' hj' (hne' s hs)
          · simp only [Function.update_of_ne hsr]; exact hne' s hs
      · obtain ⟨hwf', hdeg', hidx', hne_rs⟩ := hmem_rs T' htail
        refine ⟨hwf', by omega, ?_, ?_⟩
        · intro s
          rw [hidx' s]
          by_cases hs : s = r
          · subst hs; simp [T_lead, factorAddT_idx]
          · simp [T_lead, Function.update_of_ne hs]
        · intro j' hj' r' hne'
          refine hne_rs j' hj' r' fun s hs ↦ ?_
          by_cases hsr : s = r
          · subst hsr; simp only [T_lead, Function.update_self]
            exact hadd_p.2.2.1 j' (hne' s hs)
          · simp only [T_lead, Function.update_of_ne hsr]; exact hne' s hs

private lemma expandPosList_ae_eq {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p k : ℕ} (hp : 1 ≤ p) (hk : k + 1 ≤ 2 * p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) (j : Fin N) (L : List (Fin (2 * p)))
    (hnd : L.Nodup) (T : Fin (2 * p) → ResFactor N)
    (hT_all : TermWF p (k + 1) T)
    (hT_L : ∀ s ∈ L,
      FactorWF k (T s) ∧ factorInvCount (T s) ≤ 1 + 2 * k ∧ factorAtomLen (T s) ≤ 1 + 4 * k)
    (hne : ∀ s ∈ L, FactorNoEndpoint j (T s)) :
    (fun x ↦ ∏ s : Fin (2 * p), evalFactor μ z (T s) x) =ᵐ[Measure.pi μ] fun x ↦
      (∏ s : Fin (2 * p), evalFactor μ z (updateAddTList j L T s) x) +
        ((expandPosList j L T).map
          fun T' ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x).sum := by
  induction L generalizing T with
  | nil =>
    filter_upwards with x
    simp [updateAddTList, expandPosList]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hrs_nd⟩
    have hr_k := hT_L r (List.mem_cons_self ..)
    have hr_ne := hne r (List.mem_cons_self ..)
    have hadd_p := factorAddT_props hr_k.1 hr_ne
    set T_lead := Function.update T r (factorAddT j (T r))
    have hT_lead_all : TermWF p (k + 1) T_lead := fun s ↦ by
      by_cases hs : s = r
      · subst hs; simp only [T_lead, Function.update_self]
        exact ⟨hadd_p.2.1, by omega, by omega⟩
      · simp only [T_lead, Function.update_of_ne hs]; exact hT_all s
    have hT_lead_rs : ∀ s ∈ rs,
        FactorWF k (T_lead s) ∧ factorInvCount (T_lead s) ≤ 1 + 2 * k ∧
          factorAtomLen (T_lead s) ≤ 1 + 4 * k := by
      intro s hs
      have hsr : s ≠ r := fun h ↦ hr_not (h ▸ hs)
      simpa only [T_lead, Function.update_of_ne hsr] using hT_L s (List.mem_cons_of_mem r hs)
    have hT_lead_ne : ∀ s ∈ rs, FactorNoEndpoint j (T_lead s) := by
      intro s hs
      have hsr : s ≠ r := fun h ↦ hr_not (h ▸ hs)
      simpa only [T_lead, Function.update_of_ne hsr] using hne s (List.mem_cons_of_mem r hs)
    have hae_r := evalFactor_ae_eq_addT_add_sum_rem (μ := μ) hp hM hN hlp hmom hz hr_k.1 hr_ne
      (by omega) (by omega)
    have hae_rs := ih hrs_nd T_lead hT_lead_all hT_lead_rs hT_lead_ne
    filter_upwards [hae_r, hae_rs] with x hx_r hx_rs
    set P_rest := ∏ s ∈ Finset.univ.erase r, evalFactor μ z (T s) x
    have hprod_upd (g : ResFactor N) :
        ∏ s : Fin (2 * p), evalFactor μ z (Function.update T r g s) x =
          evalFactor μ z g x * P_rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    have hprod_T : ∏ s : Fin (2 * p), evalFactor μ z (T s) x =
        evalFactor μ z (T r) x * P_rest :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ r)).symm
    have hhead_sum :
        (((expandFactorRem j (T r)).map fun g ↦ Function.update T r g).map
          fun T' ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x).sum =
        ((expandFactorRem j (T r)).map fun g ↦ evalFactor μ z g x).sum * P_rest := by
      rw [List.map_map]
      induction expandFactorRem j (T r) with
      | nil => simp
      | cons g gs ihg =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, hprod_upd, add_mul, ihg]
    simp only [updateAddTList, expandPosList, List.map_append, List.sum_append]
    rw [hprod_T, hx_r, add_mul, ← hprod_upd (factorAddT j (T r)), ← hhead_sum]
    change (∏ s : Fin (2 * p), evalFactor μ z (T_lead s) x) + _ = _
    rw [hx_rs]
    ring

private lemma integral_norm_expandTermAtPos_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p k : ℕ} (hp : 1 ≤ p) (hk : k + 1 ≤ 2 * p)
    {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) (r₀ : Fin (2 * p)) (T : Fin (2 * p) → ResFactor N)
    (hT : TermWF p k T)
    (hne : ∀ s : Fin (2 * p), s ≠ r₀ → FactorNoEndpoint (T r₀).idx (T s)) :
    let L := (List.finRange (2 * p)).erase r₀
    let rem := expandPosList (T r₀).idx L T
    rem.length ≤ 2 * p * (1 + 4 * k) ∧
    (∀ T' ∈ rem,
      TermWF p (k + 1) T' ∧ termEffDeg T' ≥ termEffDeg T + 1 ∧
      (∀ s : Fin (2 * p), (T' s).idx = (T s).idx) ∧
      (∀ j' : Fin N, j' ≠ (T r₀).idx → ∀ r' : Fin (2 * p),
        (∀ s : Fin (2 * p), s ≠ r' → FactorNoEndpoint j' (T s)) →
        (∀ s : Fin (2 * p), s ≠ r' → FactorNoEndpoint j' (T' s)))) ∧
    ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T s) x) ∂Measure.pi μ‖ ≤
      (rem.map fun T' ↦ ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ‖).sum := by
  intro L rem
  have hL_nd : L.Nodup := (List.nodup_finRange (2 * p)).erase r₀
  have hL_mem (s : Fin (2 * p)) : s ∈ L ↔ s ≠ r₀ := by
    simp only [L, (List.nodup_finRange (2 * p)).mem_erase_iff, List.mem_finRange, and_true]
  have hL_len : L.length ≤ 2 * p :=
    (List.length_erase_le).trans (by simp)
  have hprops := expandPosList_props (T r₀).idx L hL_nd T (termWF_mono (Nat.le_succ k) hT)
    (fun s _ ↦ hT s) (fun s hs ↦ hne s ((hL_mem s).mp hs))
  refine ⟨hprops.1.trans (Nat.mul_le_mul_right _ hL_len), hprops.2, ?_⟩
  have hae := expandPosList_ae_eq (μ := μ) hp hk hM hN hlp hmom hz (T r₀).idx L hL_nd T
    (termWF_mono (Nat.le_succ k) hT) (fun s _ ↦ hT s) (fun s hs ↦ hne s ((hL_mem s).mp hs))
  set T_top := updateAddTList (T r₀).idx L T
  have hT_top_wf : TermWF p (k + 1) T_top := fun s ↦ by
    dsimp only [T_top]
    rw [updateAddTList_apply (T r₀).idx L T hL_nd s]
    by_cases hs : s ∈ L
    · simp only [hs, ↓reduceIte]
      have hap := factorAddT_props (hT s).1 (hne s ((hL_mem s).mp hs))
      exact ⟨hap.2.1, by have := (hT s).2.1; omega, by have := (hT s).2.2; omega⟩
    · simp only [hs, ↓reduceIte]
      exact termWF_mono (Nat.le_succ k) hT s
  have hlead_zero : ∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T_top s) x) ∂Measure.pi μ = 0 := by
    let g (x : UpperIdx N → ℂ) : ℂ :=
      ∏ s ∈ Finset.univ.erase r₀, evalFactor μ z (T_top s) x
    let f (x : UpperIdx N → ℂ) : ℂ := conjBool (T r₀).conj (evalBody z x (T r₀))
    have hT_top_r0 : T_top r₀ = T r₀ := by
      dsimp only [T_top]
      rw [updateAddTList_apply (T r₀).idx L T hL_nd r₀]
      simp [hL_mem]
    have hprod_eq (x : UpperIdx N → ℂ) :
        ∏ s : Fin (2 * p), evalFactor μ z (T_top s) x =
          g x * rowColFluct μ (T r₀).idx f x := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀), mul_comm, hT_top_r0, evalFactor_def,
        conjBool_rowColFluct]
    simp_rw [hprod_eq]
    have hg_ind : IndepOfRowCol (T r₀).idx g := by
      rw [indepOfRowCol_def]
      intro x x' heq
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsL : s ∈ L := (hL_mem s).mpr (Finset.ne_of_mem_erase hs)
      have hTs : T_top s = factorAddT (T r₀).idx (T s) := by
        dsimp only [T_top]
        rw [updateAddTList_apply (T r₀).idx L T hL_nd s]
        simp only [hsL, ↓reduceIte]
      rw [hTs]
      have hind := indepOfRowCol_evalFactor μ z
        (factorAddT_props (hT s).1 (hne s (Finset.ne_of_mem_erase hs))).1
      exact (indepOfRowCol_def (T r₀).idx _).mp hind x x' heq
    have hf_sm : StronglyMeasurable f :=
      ((measurable_conjBool (T r₀).conj).comp (measurable_evalBody z (T r₀))).stronglyMeasurable
    have hb_r0 := evalBody_L4p_bound (μ := μ) hp hM hN hlp hmom hz (hT r₀).1
      (by have := (hT r₀).2.1; omega) (by have := (hT r₀).2.2; omega)
    have hf_2p : Integrable (fun x ↦ ‖f x‖ ^ (2 * p)) (Measure.pi μ) := by
      refine ((integrable_const (1 : ℝ)).add hb_r0.1).mono'
        (hf_sm.norm.pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hnf : ‖f x‖ = ‖evalBody z x (T r₀)‖ := norm_conjBool _ _
      rw [hnf]
      by_cases h1 : ‖evalBody z x (T r₀)‖ ≤ 1
      · linarith [pow_le_one₀ (norm_nonneg _) h1 (n := 2 * p),
          pow_nonneg (norm_nonneg (evalBody z x (T r₀))) (4 * p)]
      · push Not at h1
        linarith [pow_le_pow_right₀ h1.le (show 2 * p ≤ 4 * p by omega)]
    have hEf_2p : Integrable (fun x ↦ ‖rowColExp μ (T r₀).idx f x‖ ^ (2 * p)) (Measure.pi μ) :=
      (integral_norm_rowColExp_pow_le (T r₀).idx (by omega) hf_sm hf_2p).1
    have h_int_with (h : (UpperIdx N → ℂ) → ℂ) (hh_sm : AEStronglyMeasurable h (Measure.pi μ))
        (hh_2p : Integrable (fun x ↦ ‖h x‖ ^ (2 * p)) (Measure.pi μ)) :
        Integrable (fun x ↦ g x * h x) (Measure.pi μ) := by
      let F : Fin (2 * p) → (UpperIdx N → ℂ) → ℂ := fun s x ↦
        if s = r₀ then h x else evalFactor μ z (T_top s) x
      have hF_2p (s : Fin (2 * p)) : Integrable (fun x ↦ ‖F s x‖ ^ (2 * p)) (Measure.pi μ) := by
        by_cases hs : s = r₀
        · subst hs; simpa [F] using hh_2p
        · simp only [F, hs, ↓reduceIte]
          exact (evalFactor_L4p_L2p hp hM hN hlp hmom hz (hT_top_wf s).1
            (by have := (hT_top_wf s).2.1; omega) (by have := (hT_top_wf s).2.2; omega)).2.2
      have hF_meas (s : Fin (2 * p)) : AEStronglyMeasurable (F s) (Measure.pi μ) := by
        by_cases hs : s = r₀
        · subst hs; simpa [F] using hh_sm
        · simp only [F, hs, ↓reduceIte]
          exact (stronglyMeasurable_evalFactor μ z (T_top s)).aestronglyMeasurable
      let B : Fin (2 * p) → ℝ := fun s ↦ 1 + ∫ x, ‖F s x‖ ^ (2 * p) ∂Measure.pi μ
      have hB_pos (s : Fin (2 * p)) : 0 < B s := by
        linarith [integral_nonneg (μ := Measure.pi μ) fun x ↦
          pow_nonneg (norm_nonneg (F s x)) (2 * p)]
      have hB_bd (s : Fin (2 * p)) : ∫ x, ‖F s x‖ ^ (2 * p) ∂Measure.pi μ ≤ B s ^ (2 * p) := by
        have h1 : 1 ≤ B s := by
          linarith [integral_nonneg (μ := Measure.pi μ) fun x ↦
            pow_nonneg (norm_nonneg (F s x)) (2 * p)]
        have hle : ∫ x, ‖F s x‖ ^ (2 * p) ∂Measure.pi μ ≤ B s := by
          dsimp only [B]; linarith
        exact hle.trans (le_self_pow₀ h1 (by omega))
      have hint_prod := (integral_norm_prod_le_of_pow_le (by omega) hB_pos hF_meas hF_2p hB_bd).1
      refine hint_prod.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀), mul_comm]
      have hF_r0 : F r₀ x = h x := by simp [F]
      have hF_rest : ∏ s ∈ Finset.univ.erase r₀, F s x = g x :=
        Finset.prod_congr rfl fun s hs ↦ by simp [F, Finset.ne_of_mem_erase hs]
      rw [hF_r0, hF_rest]
    exact integral_mul_rowColFluct_eq_zero hg_ind
      (h_int_with f hf_sm.aestronglyMeasurable hf_2p)
      (h_int_with (rowColExp μ (T r₀).idx f)
        (stronglyMeasurable_rowColExp μ (T r₀).idx hf_sm).aestronglyMeasurable hEf_2p)
  have htop_int : Integrable (fun x ↦ ∏ s : Fin (2 * p), evalFactor μ z (T_top s) x)
      (Measure.pi μ) := integrable_evalTerm hp hk hM hN hlp hmom hz hT_top_wf
  have hrem_int (T' : Fin (2 * p) → ResFactor N) (hT' : T' ∈ rem) :
      Integrable (fun x ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x) (Measure.pi μ) :=
    integrable_evalTerm hp hk hM hN hlp hmom hz (hprops.2 T' hT').1
  have hlist_int : ∀ R : List (Fin (2 * p) → ResFactor N),
      (∀ T' ∈ R, Integrable (fun x ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x) (Measure.pi μ)) →
      Integrable (fun x ↦ (R.map fun T' ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x).sum)
        (Measure.pi μ) ∧
      ∫ x, (R.map fun T' ↦ ∏ s : Fin (2 * p), evalFactor μ z (T' s) x).sum ∂Measure.pi μ =
        (R.map fun T' ↦ ∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ).sum := by
    intro R
    induction R with
    | nil => intro _; exact ⟨by simp, by simp⟩
    | cons T' Rs ih =>
      intro hR
      have h1 := hR T' (List.mem_cons_self ..)
      have h2 := ih fun U hU ↦ hR U (List.mem_cons_of_mem T' hU)
      refine ⟨(h1.add h2.1).congr (ae_of_all _ fun x ↦ by simp), ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add h1 h2.1, h2.2]
  have hsum := hlist_int rem hrem_int
  rw [integral_congr_ae hae, integral_add htop_int hsum.1, hlead_zero, zero_add, hsum.2]
  have hnorm_sum : ∀ Cs : List ℂ, ‖Cs.sum‖ ≤ (Cs.map norm).sum := by
    intro Cs
    induction Cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le c cs.sum).trans (add_le_add le_rfl ih)
  simpa only [List.map_map, Function.comp_def] using hnorm_sum
    (rem.map fun T' ↦ ∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ)

/-- Iteratively expand a list of lone-index positions out of all other factors in a `2p`-term. -/
def expandTermLoneList {p : ℕ} :
    List (Fin (2 * p)) → (Fin (2 * p) → ResFactor N) → List (Fin (2 * p) → ResFactor N)
  | [], T => [T]
  | r₀ :: rs, T =>
    (expandPosList (T r₀).idx ((List.finRange (2 * p)).erase r₀) T).flatMap
      (expandTermLoneList rs)

theorem integral_norm_expandTermLoneList_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) (loneL : List (Fin (2 * p))) :
    ∀ (k : ℕ) (T : Fin (2 * p) → ResFactor N),
      loneL.Nodup →
      k + loneL.length ≤ 2 * p →
      TermWF p k T →
      (∀ r ∈ loneL, ∀ s : Fin (2 * p), s ≠ r → FactorNoEndpoint (T r).idx (T s)) →
      (∀ r ∈ loneL, ∀ r' ∈ loneL, r ≠ r' → (T r).idx ≠ (T r').idx) →
      (expandTermLoneList loneL T).length ≤ (2 * p * (1 + 8 * p)) ^ loneL.length ∧
      (∀ T' ∈ expandTermLoneList loneL T,
        TermWF p (k + loneL.length) T' ∧ termEffDeg T' ≥ termEffDeg T + loneL.length) ∧
      ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T s) x) ∂Measure.pi μ‖ ≤
        ((expandTermLoneList loneL T).map
          fun T' ↦ ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ‖).sum := by
  induction loneL with
  | nil =>
    intro k T _ _ hT _ _
    simp [expandTermLoneList, hT]
  | cons r₀ rs ih =>
    intro k T hnd hklen hT hne huniq
    rcases List.nodup_cons.mp hnd with ⟨hr0_not, hrs_nd⟩
    have hk1 : k + 1 ≤ 2 * p := by simp only [List.length_cons] at hklen; omega
    have hstep := integral_norm_expandTermAtPos_le hp hk1 hM hN hlp hmom hz r₀ T hT
      (hne r₀ (List.mem_cons_self ..))
    set rem := expandPosList (T r₀).idx ((List.finRange (2 * p)).erase r₀) T
    have hchild (T' : Fin (2 * p) → ResFactor N) (hT' : T' ∈ rem) := by
      have hp' := hstep.2.1 T' hT'
      refine ih (k + 1) T' hrs_nd (by simp only [List.length_cons] at hklen; omega) hp'.1 ?_ ?_
      · intro r hr s hs
        have hrr0 : r ≠ r₀ := fun heq ↦ hr0_not (heq ▸ hr)
        rw [hp'.2.2.1 r]
        exact hp'.2.2.2 (T r).idx (huniq r (List.mem_cons_of_mem r₀ hr) r₀ (List.mem_cons_self ..)
          hrr0) r (hne r (List.mem_cons_of_mem r₀ hr)) s hs
      · intro r hr r' hr' hrr'
        rw [hp'.2.2.1 r, hp'.2.2.1 r']
        exact huniq r (List.mem_cons_of_mem r₀ hr) r' (List.mem_cons_of_mem r₀ hr') hrr'
    refine ⟨?_, ?_, ?_⟩
    · simp only [expandTermLoneList, List.length_flatMap, List.length_cons, pow_succ']
      have hlen_rem : rem.length ≤ 2 * p * (1 + 8 * p) :=
        hstep.1.trans (Nat.mul_le_mul_left (2 * p) (by omega))
      have hsum_le : (rem.map fun T' ↦ (expandTermLoneList rs T').length).sum ≤
          rem.length * (2 * p * (1 + 8 * p)) ^ rs.length := by
        have hgen : ∀ L : List (Fin (2 * p) → ResFactor N),
            (∀ T' ∈ L, (expandTermLoneList rs T').length ≤ (2 * p * (1 + 8 * p)) ^ rs.length) →
            (L.map fun T' ↦ (expandTermLoneList rs T').length).sum ≤
              L.length * (2 * p * (1 + 8 * p)) ^ rs.length := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons u us ihu =>
            intro hL
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hL u (List.mem_cons_self ..)
            have h2 := ihu fun v hv ↦ hL v (List.mem_cons_of_mem u hv)
            nlinarith
        exact hgen rem fun T' hT' ↦ (hchild T' hT').1
      exact hsum_le.trans (Nat.mul_le_mul_right _ hlen_rem)
    · intro T'' hT''
      simp only [expandTermLoneList, List.mem_flatMap] at hT''
      rcases hT'' with ⟨T', hT', hT''⟩
      have hp' := hstep.2.1 T' hT'
      have hc := (hchild T' hT').2.1 T'' hT''
      simp only [List.length_cons]
      exact ⟨by convert hc.1 using 1; omega, by omega⟩
    · refine hstep.2.2.trans ?_
      simp only [expandTermLoneList, List.map_flatMap]
      have hgen : ∀ L : List (Fin (2 * p) → ResFactor N),
          (∀ T' ∈ L, ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ‖ ≤
            ((expandTermLoneList rs T').map
              fun U ↦ ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (U s) x) ∂Measure.pi μ‖).sum) →
          (L.map fun T' ↦ ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (T' s) x) ∂Measure.pi μ‖).sum ≤
            (L.flatMap (fun T' ↦ (expandTermLoneList rs T').map
              fun U ↦ ‖∫ x, (∏ s : Fin (2 * p), evalFactor μ z (U s) x) ∂Measure.pi μ‖)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons u us ihu =>
          intro hL
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
          exact add_le_add (hL u (List.mem_cons_self ..))
            (ihu fun v hv ↦ hL v (List.mem_cons_of_mem u hv))
      exact hgen rem fun T' hT' ↦ (hchild T' hT').2.2


theorem termEffDeg_def {p : ℕ} (T : Fin (2 * p) → ResFactor N) :
    termEffDeg T = ∑ r : Fin (2 * p), factorEffDeg (T r) := rfl

@[simp] theorem expandTermLoneList_nil {p : ℕ} (T : Fin (2 * p) → ResFactor N) :
    expandTermLoneList ([] : List (Fin (2 * p))) T = [T] := rfl

end

end ProbabilityTheory
