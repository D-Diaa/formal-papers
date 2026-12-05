module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Tsirelson

/-!
# Dyadic Symmetrization of `p`-Convexified Tsirelson Spaces

Constructs the Davis / Figiel–Johnson–Tzafriri dyadic symmetrization `SymmetrizedTsirelson 𝕜 p`
(`S(T^{(p)})(𝕜)` for `1 ≤ p < ∞`) over `[RCLike 𝕜]` under standard Lean axioms, establishing
completeness,
vanishing at infinity, the canonical normalized `1`-unconditional `1`-symmetric Schauder basis,
the isometric dyadic bridge `SymmetrizedTsirelson.dyadicVec` into `TsirelsonConvexified ℝ p`,
and positive/negative domain witnesses.

## Main declarations

- `Tsirelson.kyFanENorm`, `Tsirelson.symmDyadicSeq`, `Tsirelson.symmNormConst`,
  `Tsirelson.symmetrizedENorm`
- `SymmetrizedTsirelson`, `SymmetrizedTsirelson.tendsto_zero`, `SymmetrizedTsirelson.dyadicVec`,
  `SymmetrizedTsirelson.norm_dyadicVec`
- `SymmetrizedTsirelson.basisVec`, `SymmetrizedTsirelson.coordCLM`,
  `SymmetrizedTsirelson.unconditionalBasis`, `SymmetrizedTsirelson.isNormalized_unconditionalBasis`,
  `SymmetrizedTsirelson.norm_unconditionalBasis_proj_le`, `SymmetrizedTsirelson.permLI`,
  `SymmetrizedTsirelson.isSymmetric_unconditionalBasis`
- `Tsirelson.symmetrizedENorm_const_one`, `Tsirelson.symmetrizedENorm_natCast`
-/

public section

open Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Ky Fan extended norms and dyadic symmetrization extended norm -/

namespace Tsirelson

/-- The Ky Fan `m`-extended norm `⨆ (A : Finset ℕ) (_ : A.card ≤ m), ∑ j ∈ A, ‖x j‖ₑ` of a
sequence `x : ℕ → 𝕜`. -/
noncomputable def kyFanENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (m : ℕ) (x : ℕ → 𝕜) :
    ℝ≥0∞ :=
  ⨆ (A : Finset ℕ) (_ : A.card ≤ m), ∑ j ∈ A, ‖x j‖ₑ

/-- Definitional formula for `Tsirelson.kyFanENorm`. -/
theorem kyFanENorm_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (m : ℕ) (x : ℕ → 𝕜) :
    kyFanENorm m x = ⨆ (A : Finset ℕ) (_ : A.card ≤ m), ∑ j ∈ A, ‖x j‖ₑ := by rfl

section KyFanProps

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The Ky Fan `m`-extended norm vanishes at the zero sequence. -/
@[simp]
theorem kyFanENorm_zero (m : ℕ) : kyFanENorm m (0 : ℕ → 𝕜) = 0 := by
  simp [kyFanENorm]

/-- Coordinatewise monotonicity of `Tsirelson.kyFanENorm`. -/
theorem kyFanENorm_mono {m : ℕ} {x y : ℕ → 𝕜} (h : ∀ j, ‖x j‖ ≤ ‖y j‖) :
    kyFanENorm m x ≤ kyFanENorm m y :=
  iSup_mono fun A ↦ iSup_mono fun _ ↦ Finset.sum_le_sum fun j _ ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h j)

/-- Triangle inequality for `Tsirelson.kyFanENorm`. -/
theorem kyFanENorm_add_le (m : ℕ) (x y : ℕ → 𝕜) :
    kyFanENorm m (x + y) ≤ kyFanENorm m x + kyFanENorm m y := by
  refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
  calc ∑ j ∈ A, ‖(x + y) j‖ₑ
      ≤ ∑ j ∈ A, (‖x j‖ₑ + ‖y j‖ₑ) := Finset.sum_le_sum fun j _ ↦ eNorm_add_le (x j) (y j)
    _ = (∑ j ∈ A, ‖x j‖ₑ) + (∑ j ∈ A, ‖y j‖ₑ) := Finset.sum_add_distrib
    _ ≤ kyFanENorm m x + kyFanENorm m y :=
        add_le_add (le_iSup_of_le A <| le_iSup_of_le hA le_rfl)
          (le_iSup_of_le A <| le_iSup_of_le hA le_rfl)

private lemma kyFanENorm_perm_le (m : ℕ) (x : ℕ → 𝕜) (e : ℕ ≃ ℕ) :
    kyFanENorm m (x ∘ e) ≤ kyFanENorm m x := by
  refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
  refine le_iSup₂_of_le (A.map e.toEmbedding) (by simpa using hA) ?_
  simp [Finset.sum_map]

/-- Permutation invariance of `Tsirelson.kyFanENorm`. -/
theorem kyFanENorm_perm (m : ℕ) (x : ℕ → 𝕜) (e : ℕ ≃ ℕ) :
    kyFanENorm m (x ∘ e) = kyFanENorm m x :=
  le_antisymm (kyFanENorm_perm_le m x e)
    (by simpa [Function.comp_assoc] using kyFanENorm_perm_le m (x ∘ e) e.symm)

/-- For `1 ≤ m`, every coordinate extended norm is bounded by `Tsirelson.kyFanENorm m`. -/
theorem enorm_coord_le_kyFanENorm {m : ℕ} (hm : 1 ≤ m) (x : ℕ → 𝕜) (j : ℕ) :
    ‖x j‖ₑ ≤ kyFanENorm m x :=
  le_iSup₂_of_le ({j} : Finset ℕ) (by simpa using hm) (by simp)

/-- `Tsirelson.kyFanENorm m x` is bounded by `m` times the supremum coordinate extended norm. -/
theorem kyFanENorm_le_mul_enorm (m : ℕ) (x : ℕ → 𝕜) :
    kyFanENorm m x ≤ (m : ℝ≥0∞) * ⨆ j, ‖x j‖ₑ := by
  refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
  calc ∑ j ∈ A, ‖x j‖ₑ
      ≤ ∑ _ ∈ A, ⨆ k, ‖x k‖ₑ := Finset.sum_le_sum fun j _ ↦ le_iSup (fun k ↦ ‖x k‖ₑ) j
    _ = (A.card : ℝ≥0∞) * ⨆ k, ‖x k‖ₑ := by simp
    _ ≤ (m : ℝ≥0∞) * ⨆ k, ‖x k‖ₑ := by gcongr

private lemma kyFanENorm_le_mul_of_norm_le (m : ℕ) {x : ℕ → 𝕜} {C : ℝ} (hC : ∀ j, ‖x j‖ ≤ C) :
    kyFanENorm m x ≤ (m : ℝ≥0∞) * ENNReal.ofReal C :=
  (kyFanENorm_le_mul_enorm m x).trans <| mul_le_mul_right (iSup_le fun j ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC j)) _

/-- Any coordinatewise norm-bounded sequence has finite Ky Fan `m`-extended norm. -/
theorem kyFanENorm_lt_top_of_bdd (m : ℕ) {x : ℕ → 𝕜} (hb : ∃ C : ℝ, ∀ j, ‖x j‖ ≤ C) :
    kyFanENorm m x < ⊤ :=
  let ⟨_, hC⟩ := hb
  lt_of_le_of_lt (kyFanENorm_le_mul_of_norm_le m hC)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.ofReal_lt_top)

/-- `Tsirelson.kyFanENorm m x` equals the supremum over initial coordinate restrictions. -/
theorem kyFanENorm_eq_iSup_restrict_range (m : ℕ) (x : ℕ → 𝕜) :
    kyFanENorm m x = ⨆ N : ℕ, kyFanENorm m (restrict (Finset.range N) x) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ kyFanENorm_mono fun j ↦ by
    simp only [restrict_apply]; split_ifs <;> simp)
  refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
  let N := A.sup id + 1
  refine le_iSup_of_le N <| le_iSup₂_of_le A hA ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjN : j ∈ Finset.range N :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  simp [restrict_apply, hjN]

end KyFanProps

section KyFanFieldProps

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Scalar homogeneity of `Tsirelson.kyFanENorm`. -/
theorem kyFanENorm_smul (m : ℕ) (c : 𝕜) (x : ℕ → 𝕜) :
    kyFanENorm m (c • x) = ‖c‖ₑ * kyFanENorm m x := by
  simp only [kyFanENorm, Pi.smul_apply, smul_eq_mul, eNorm_mul, ← Finset.mul_sum, ENNReal.mul_iSup]

/-- For `1 ≤ m`, every standard unit coordinate vector has Ky Fan `m`-extended norm `1`. -/
@[simp]
theorem kyFanENorm_single {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    kyFanENorm m (Pi.single k (1 : 𝕜) : ℕ → 𝕜) = 1 := by
  classical
  refine le_antisymm ?_ ((by simp : (1 : ℝ≥0∞) = ‖(Pi.single k (1 : 𝕜) : ℕ → 𝕜) k‖ₑ).trans_le
    (enorm_coord_le_kyFanENorm hm _ k))
  refine iSup_le fun A ↦ iSup_le fun _ ↦ ?_
  have hsum : ∑ j ∈ A, ‖(Pi.single k (1 : 𝕜) : ℕ → 𝕜) j‖ₑ = if k ∈ A then 1 else 0 := by
    simp only [Pi.single_apply]
    have hite : ∀ j : ℕ, ‖if j = k then (1 : 𝕜) else 0‖ₑ = if j = k then 1 else 0 := fun j ↦ by
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_eq']
  rw [hsum]; split_ifs <;> simp

end KyFanFieldProps

/-- The dyadic Ky Fan sequence `n ↦ 2^{-(n + 1)} * (kyFanENorm (4 ^ (n + 1)) x).toReal`. -/
noncomputable def symmDyadicSeq {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (x : ℕ → 𝕜) (n : ℕ) :
    ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1) * (kyFanENorm (4 ^ (n + 1)) x).toReal

/-- Definitional formula for `Tsirelson.symmDyadicSeq`. -/
theorem symmDyadicSeq_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (x : ℕ → 𝕜) (n : ℕ) :
    symmDyadicSeq x n = (2⁻¹ : ℝ) ^ (n + 1) * (kyFanENorm (4 ^ (n + 1)) x).toReal := by rfl

section DyadicSeqProps

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- Every entry of `Tsirelson.symmDyadicSeq x` is nonnegative. -/
theorem symmDyadicSeq_nonneg (x : ℕ → 𝕜) (n : ℕ) : 0 ≤ symmDyadicSeq x n :=
  mul_nonneg (pow_nonneg (by norm_num) _) ENNReal.toReal_nonneg

/-- `Tsirelson.symmDyadicSeq` vanishes on the zero sequence. -/
@[simp]
theorem symmDyadicSeq_zero : symmDyadicSeq (0 : ℕ → 𝕜) = 0 := by
  ext n; simp [symmDyadicSeq]

/-- Permutation invariance of `Tsirelson.symmDyadicSeq`. -/
theorem symmDyadicSeq_perm (x : ℕ → 𝕜) (e : ℕ ≃ ℕ) :
    symmDyadicSeq (x ∘ e) = symmDyadicSeq x := by
  ext n; simp only [symmDyadicSeq, kyFanENorm_perm]

private lemma ofReal_two_inv : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

private lemma symmDyadicSeq_enorm_of_lt_top {x : ℕ → 𝕜} (hx : ∀ n, kyFanENorm (4 ^ (n + 1)) x < ⊤)
    (n : ℕ) : ‖symmDyadicSeq x n‖ₑ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * kyFanENorm (4 ^ (n + 1)) x := by
  rw [Real.eNorm_eq_ofReal (symmDyadicSeq_nonneg x n), symmDyadicSeq_def,
    ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ENNReal.ofReal_pow (by norm_num),
    ofReal_two_inv, ENNReal.ofReal_toReal (hx n).ne]

end DyadicSeqProps

/-- Normalization constant `‖(2^{-(n + 1)})_{n ∈ ℕ}‖_{T^{(p)}}` of the dyadic symmetrization. -/
noncomputable def symmNormConst (p : ℝ) : ℝ≥0∞ :=
  convexENorm p (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ (n + 1) : ℝ))

/-- Definitional formula for `Tsirelson.symmNormConst`. -/
theorem symmNormConst_def (p : ℝ) :
    symmNormConst p = convexENorm p (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ (n + 1) : ℝ)) := by rfl

/-- Lower bound `1 / 2 ≤ symmNormConst p`. -/
theorem symmNormConst_ge_half (p : ℝ) : (1 / 2 : ℝ≥0∞) ≤ symmNormConst p := by
  have h0 : (1 / 2 : ℝ≥0∞) = ‖((2⁻¹ : ℝ) ^ (0 + 1) : ℝ)‖ₑ := by
    rw [Real.eNorm_eq_ofReal (by norm_num), zero_add, pow_one, ofReal_two_inv, one_div]
  exact h0.trans_le (enorm_coord_le_convexENorm (p := p) (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ (n + 1) : ℝ)) 0)

/-- `Tsirelson.symmNormConst p` is strictly positive (`≠ 0`). -/
theorem symmNormConst_ne_zero (p : ℝ) : symmNormConst p ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (symmNormConst_ge_half p))

/-- Upper bound `symmNormConst p ≤ 1` for `1 ≤ p`. -/
theorem symmNormConst_le_one (p : ℝ) [Fact (1 ≤ p)] : symmNormConst p ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  refine (convexENorm_le_lp (p := p) (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ (n + 1) : ℝ))).trans ?_
  have hsum : ∑' n : ℕ, ‖((2⁻¹ : ℝ) ^ (n + 1) : ℝ)‖ₑ ^ p ≤ 1 := by
    have hle (n : ℕ) : ‖((2⁻¹ : ℝ) ^ (n + 1) : ℝ)‖ₑ ^ p ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      rw [Real.eNorm_eq_ofReal (pow_nonneg (by norm_num) _),
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by norm_num) _) hp0.le]
      have hr : ((2⁻¹ : ℝ) ^ (n + 1)) ^ p ≤ (2⁻¹ : ℝ) ^ (n + 1) :=
        (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num)) hp1).trans_eq (Real.rpow_one _)
      refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num), ofReal_two_inv]
    refine (tsum_le_tsum hle).trans_eq ?_
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
      rw [← ENNReal.ofReal_one, ← ofReal_two_inv, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  exact (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq (ENNReal.one_rpow _)

/-- `Tsirelson.symmNormConst p` is finite (`≠ ⊤`) for `1 ≤ p`. -/
theorem symmNormConst_ne_top (p : ℝ) [Fact (1 ≤ p)] : symmNormConst p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (symmNormConst_le_one p)

/-- The symmetrized `p`-convexified Tsirelson extended norm on scalar sequences `ℕ → 𝕜`, guarded
against `(⊤ : ℝ≥0∞).toReal = 0` by checking finiteness of every Ky Fan `4^{n + 1}`-extended
norm. -/
noncomputable def symmetrizedENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) (x : ℕ → 𝕜) :
    ℝ≥0∞ := by
  classical
  exact if ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤ then
    (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x)
  else ⊤

/-- Definitional formula for `Tsirelson.symmetrizedENorm`. -/
theorem symmetrizedENorm_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) (x : ℕ → 𝕜)
    [Decidable (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤)] :
    symmetrizedENorm p x =
      if ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤ then
        (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x)
      else ⊤ := by
  classical
  change @ite ℝ≥0∞ (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤) (Classical.propDecidable _)
    ((symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x)) ⊤ = _
  split_ifs <;> simp

/-- Evaluation formula for `Tsirelson.symmetrizedENorm` when every Ky Fan `4^{n + 1}`-extended
norm of `x` is finite. -/
theorem symmetrizedENorm_eq_of_bdd {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ) {x : ℕ → 𝕜}
    (hx : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤) :
    symmetrizedENorm p x = (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x) := by
  classical
  simp [symmetrizedENorm_def, hx]

/-- When some Ky Fan `4^{n + 1}`-extended norm of `x` is infinite, `symmetrizedENorm p x = ⊤`. -/
theorem symmetrizedENorm_eq_top_of_not_bdd {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (p : ℝ)
    {x : ℕ → 𝕜} (hx : ¬ ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤) :
    symmetrizedENorm p x = ⊤ := by
  classical
  simp [symmetrizedENorm_def, hx]

section SymmetrizedENormProps

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- Permutation invariance of `Tsirelson.symmetrizedENorm`. -/
theorem symmetrizedENorm_perm (p : ℝ) (x : ℕ → 𝕜) (e : ℕ ≃ ℕ) :
    symmetrizedENorm p (x ∘ e) = symmetrizedENorm p x := by
  classical
  simp only [symmetrizedENorm_def, kyFanENorm_perm, symmDyadicSeq_perm]

/-- Finiteness of `symmetrizedENorm p x` forces finiteness of every Ky Fan `4^{n + 1}`-extended
norm of `x`. -/
theorem forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top {p : ℝ} {x : ℕ → 𝕜}
    (hx : symmetrizedENorm p x < ⊤) (n : ℕ) : kyFanENorm (4 ^ (n + 1)) x < ⊤ := by
  by_contra hnot
  have h : ¬ ∀ m : ℕ, kyFanENorm (4 ^ (m + 1)) x < ⊤ := fun hall ↦ hnot (hall n)
  rw [symmetrizedENorm_eq_top_of_not_bdd p h] at hx
  exact lt_irrefl ⊤ hx

variable {p : ℝ} [Fact (1 ≤ p)]

/-- `Tsirelson.symmetrizedENorm` vanishes at the zero sequence. -/
@[simp]
theorem symmetrizedENorm_zero : symmetrizedENorm p (0 : ℕ → 𝕜) = 0 := by
  rw [symmetrizedENorm_eq_of_bdd p fun n ↦ by simp, symmDyadicSeq_zero, convexENorm_zero,
    mul_zero]

/-- Coordinatewise monotonicity of `Tsirelson.symmetrizedENorm`. -/
theorem symmetrizedENorm_mono {x y : ℕ → 𝕜} (h : ∀ j, ‖x j‖ ≤ ‖y j‖) :
    symmetrizedENorm p x ≤ symmetrizedENorm p y := by
  by_cases hy : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) y < ⊤
  · have hx : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤ := fun n ↦
      lt_of_le_of_lt (kyFanENorm_mono h) (hy n)
    rw [symmetrizedENorm_eq_of_bdd p hx, symmetrizedENorm_eq_of_bdd p hy]
    refine mul_le_mul_right (convexENorm_mono fun n ↦ ?_) _
    rw [Real.norm_of_nonneg (symmDyadicSeq_nonneg x n),
      Real.norm_of_nonneg (symmDyadicSeq_nonneg y n)]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hy n).ne (kyFanENorm_mono h)) (pow_nonneg (by norm_num) _)
  · rw [symmetrizedENorm_eq_top_of_not_bdd p hy]; exact le_top

/-- Triangle inequality for `Tsirelson.symmetrizedENorm`. -/
theorem symmetrizedENorm_add_le (x y : ℕ → 𝕜) :
    symmetrizedENorm p (x + y) ≤ symmetrizedENorm p x + symmetrizedENorm p y := by
  by_cases hxy : (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤) ∧
      (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) y < ⊤)
  · obtain ⟨hx, hy⟩ := hxy
    have hadd : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) (x + y) < ⊤ := fun n ↦
      lt_of_le_of_lt (kyFanENorm_add_le _ x y) (ENNReal.add_lt_top.2 ⟨hx n, hy n⟩)
    rw [symmetrizedENorm_eq_of_bdd p hadd, symmetrizedENorm_eq_of_bdd p hx,
      symmetrizedENorm_eq_of_bdd p hy, ← mul_add]
    refine mul_le_mul_right ((convexENorm_mono fun n ↦ ?_).trans (convexENorm_add_le _ _)) _
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (symmDyadicSeq_nonneg (x + y) n),
      Real.norm_of_nonneg (add_nonneg (symmDyadicSeq_nonneg x n) (symmDyadicSeq_nonneg y n))]
    simp only [symmDyadicSeq_def, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hx n).ne, (hy n).ne⟩)
      (kyFanENorm_add_le _ x y)).trans_eq (ENNReal.toReal_add (hx n).ne (hy n).ne)
  · rw [not_and_or] at hxy
    rcases hxy with hx | hy
    · rw [symmetrizedENorm_eq_top_of_not_bdd p hx, top_add]; exact le_top
    · rw [symmetrizedENorm_eq_top_of_not_bdd p hy, add_top]; exact le_top

/-- Every coordinate extended norm is bounded by `2 * symmetrizedENorm p x`. -/
theorem enorm_coord_le_two_mul_symmetrizedENorm (x : ℕ → 𝕜) (j : ℕ) :
    ‖x j‖ₑ ≤ 2 * symmetrizedENorm p x := by
  by_cases hx : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤
  · rw [symmetrizedENorm_eq_of_bdd p hx]
    have h4 : 1 ≤ 4 ^ (0 + 1) := by decide
    have h1 : ‖x j‖ₑ ≤ 2 * ‖symmDyadicSeq x 0‖ₑ := by
      refine (enorm_coord_le_kyFanENorm h4 x j).trans_eq ?_
      rw [symmDyadicSeq_enorm_of_lt_top hx 0, zero_add, pow_one, pow_one, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have h2 : ‖symmDyadicSeq x 0‖ₑ ≤ (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x) := by
      have hinv : 1 ≤ (symmNormConst p)⁻¹ := ENNReal.one_le_inv.2 (symmNormConst_le_one p)
      calc ‖symmDyadicSeq x 0‖ₑ
          ≤ convexENorm p (symmDyadicSeq x) := enorm_coord_le_convexENorm _ 0
        _ = 1 * convexENorm p (symmDyadicSeq x) := (one_mul _).symm
        _ ≤ (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq x) := mul_le_mul_left hinv _
    exact h1.trans (mul_le_mul_right h2 2)
  · rw [symmetrizedENorm_eq_top_of_not_bdd p hx, ENNReal.mul_top (by norm_num)]; exact le_top

/-- Rescaling `symmDyadicSeq x` by `(symmNormConst p).toReal⁻¹` has `p`-convexified Tsirelson
extended norm equal to `symmetrizedENorm p x`. -/
theorem convexENorm_inv_mul_symmDyadicSeq_eq {x : ℕ → 𝕜} (hx : symmetrizedENorm p x < ⊤) :
    convexENorm p (fun n ↦ (symmNormConst p).toReal⁻¹ * symmDyadicSeq x n) =
      symmetrizedENorm p x := by
  have hbdd := forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top hx
  rw [symmetrizedENorm_eq_of_bdd p hbdd]
  change convexENorm p ((symmNormConst p).toReal⁻¹ • symmDyadicSeq x) = _
  rw [convexENorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg),
    ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (symmNormConst_ne_zero p))]

private lemma lt_top_of_mul_lt_top {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a * b < ⊤) : b < ⊤ := by
  by_contra h
  have hb : b = ⊤ := top_le_iff.1 (not_lt.1 h)
  rw [hb, ENNReal.mul_top ha] at hab
  exact lt_irrefl ⊤ hab

private lemma convexENorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    convexENorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, convexENorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (convexENorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma symmetrizedENorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → 𝕜) :
    symmetrizedENorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, symmetrizedENorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (symmetrizedENorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma convexENorm_restrict_le (s : Finset ℕ) (x : ℕ → ℝ) :
    convexENorm p (restrict s x) ≤ ∑ j ∈ s, ‖x j‖ₑ := by
  have hreq : restrict s x = ∑ j ∈ s, x j • (Pi.single j (1 : ℝ) : ℕ → ℝ) := by
    ext n
    simp only [restrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq s n x).symm
  rw [hreq]
  refine (convexENorm_finset_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [convexENorm_smul, convexENorm_single, mul_one]

private lemma convexENorm_le_iSup_of_tendsto {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n, Tendsto (fun N ↦ f N n) atTop (𝓝 (g n))) :
    convexENorm p g ≤ ⨆ N : ℕ, convexENorm p (f N) := by
  rw [convexENorm_eq_iSup_restrict_range]
  refine iSup_le fun M ↦ ?_
  by_cases htop : (⨆ N : ℕ, convexENorm p (f N)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hM : ∀ n ∈ Finset.range M, ∃ N₀ : ℕ, ∀ N ≥ N₀, |g n - f N n| < (ε : ℝ) / (M + 1) :=
    fun n _ ↦ by
      simpa [sub_self, Real.dist_eq] using
        Metric.tendsto_atTop.1 ((tendsto_const_nhds (x := g n)).sub (hf n))
          ((ε : ℝ) / (M + 1)) (by positivity)
  choose N₀ hN₀ using fun n (hn : n ∈ Finset.range M) ↦ hM n hn
  let N := (Finset.range M).attach.sup fun n ↦ N₀ n.1 n.2
  have hsplit : restrict (Finset.range M) g =
      restrict (Finset.range M) (f N) + restrict (Finset.range M) (g - f N) := by
    ext n; simp only [restrict_apply, Pi.add_apply, Pi.sub_apply]; split_ifs <;> ring
  rw [hsplit]
  refine (convexENorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (convexENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp).trans
      (le_iSup (fun K ↦ convexENorm p (f K)) N)
  · refine (convexENorm_restrict_le (Finset.range M) (g - f N)).trans ?_
    have hterm : ∀ n ∈ Finset.range M, ‖(g - f N) n‖ₑ ≤ (ε : ℝ≥0∞) / (M + 1) := fun n hn ↦ by
      have hNle : N₀ n hn ≤ N := Finset.le_sup (f := fun m : Finset.range M ↦ N₀ m.1 m.2)
        (Finset.mem_attach _ ⟨n, hn⟩)
      have hlt := hN₀ n hn N hNle
      rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
        show ((ε : ℝ≥0∞) / (M + 1)) = ENNReal.ofReal ((ε : ℝ) / (M + 1)) by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]]
      exact ENNReal.ofReal_le_ofReal hlt.le
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (M : ℝ≥0∞) * ((ε : ℝ≥0∞) / (M + 1))
        ≤ ((M : ℝ≥0∞) + 1) * ((ε : ℝ≥0∞) / (M + 1)) := by
          gcongr; exact le_add_of_nonneg_right zero_le_one
      _ ≤ (ε : ℝ≥0∞) := ENNReal.mul_div_le

/-- `Tsirelson.symmetrizedENorm` equals the supremum over initial coordinate restrictions. -/
theorem symmetrizedENorm_eq_iSup_restrict_range (x : ℕ → 𝕜) :
    symmetrizedENorm p x = ⨆ N : ℕ, symmetrizedENorm p (restrict (Finset.range N) x) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ symmetrizedENorm_mono fun j ↦ by
    simp only [restrict_apply]; split_ifs <;> simp)
  have hres_bdd (N n : ℕ) : kyFanENorm (4 ^ (n + 1)) (restrict (Finset.range N) x) < ⊤ :=
    kyFanENorm_lt_top_of_bdd _ ⟨∑ j ∈ Finset.range N, ‖x j‖, fun j ↦ by
      simp only [restrict_apply]; split_ifs with hj
      · exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k)) hj
      · rw [norm_zero]; exact Finset.sum_nonneg fun k _ ↦ norm_nonneg (x k)⟩
  by_cases hx : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤
  · rw [symmetrizedENorm_eq_of_bdd p hx]
    have hsup_eq (N : ℕ) : symmetrizedENorm p (restrict (Finset.range N) x) =
        (symmNormConst p)⁻¹ * convexENorm p (symmDyadicSeq (restrict (Finset.range N) x)) :=
      symmetrizedENorm_eq_of_bdd p (hres_bdd N)
    simp_rw [hsup_eq, ← ENNReal.mul_iSup]
    refine mul_le_mul_right (convexENorm_le_iSup_of_tendsto fun n ↦ ?_) _
    have hky : Tendsto (fun N ↦ kyFanENorm (4 ^ (n + 1)) (restrict (Finset.range N) x))
        atTop (𝓝 (kyFanENorm (4 ^ (n + 1)) x)) := by
      rw [kyFanENorm_eq_iSup_restrict_range (4 ^ (n + 1)) x]
      exact tendsto_atTop_iSup fun N₁ N₂ hN ↦ kyFanENorm_mono fun j ↦ by
        simp only [restrict_apply]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Finset.range_mono hN h1) h2
        · simp
        · simp
    have hto := (ENNReal.continuousAt_toReal (hx n).ne).tendsto.comp hky
    simpa [symmDyadicSeq] using hto.const_mul ((2⁻¹ : ℝ) ^ (n + 1))
  · push Not at hx
    obtain ⟨n₀, hn₀⟩ := hx
    have hn₀_top : kyFanENorm (4 ^ (n₀ + 1)) x = ⊤ := top_le_iff.1 hn₀
    have hsup_top : ⨆ N : ℕ, kyFanENorm (4 ^ (n₀ + 1)) (restrict (Finset.range N) x) = ⊤ := by
      rw [← kyFanENorm_eq_iSup_restrict_range, hn₀_top]
    have htop_le : ⊤ ≤ ⨆ N : ℕ, symmetrizedENorm p (restrict (Finset.range N) x) := by
      calc (⊤ : ℝ≥0∞)
          = (2⁻¹ : ℝ≥0∞) ^ (n₀ + 1) * ⊤ :=
              (ENNReal.mul_top (pow_ne_zero _ (by norm_num))).symm
        _ = (2⁻¹ : ℝ≥0∞) ^ (n₀ + 1) *
              ⨆ N : ℕ, kyFanENorm (4 ^ (n₀ + 1)) (restrict (Finset.range N) x) := by
            rw [hsup_top]
        _ = ⨆ N : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n₀ + 1) *
              kyFanENorm (4 ^ (n₀ + 1)) (restrict (Finset.range N) x) := ENNReal.mul_iSup _ _
        _ ≤ ⨆ N : ℕ, symmetrizedENorm p (restrict (Finset.range N) x) := by
            refine iSup_mono fun N ↦ ?_
            rw [← symmDyadicSeq_enorm_of_lt_top (hres_bdd N) n₀,
              symmetrizedENorm_eq_of_bdd p (hres_bdd N)]
            have hinv : 1 ≤ (symmNormConst p)⁻¹ := ENNReal.one_le_inv.2 (symmNormConst_le_one p)
            calc ‖symmDyadicSeq (restrict (Finset.range N) x) n₀‖ₑ
                ≤ convexENorm p (symmDyadicSeq (restrict (Finset.range N) x)) :=
                  enorm_coord_le_convexENorm _ n₀
              _ = 1 * convexENorm p (symmDyadicSeq (restrict (Finset.range N) x)) :=
                  (one_mul _).symm
              _ ≤ (symmNormConst p)⁻¹ *
                    convexENorm p (symmDyadicSeq (restrict (Finset.range N) x)) :=
                  mul_le_mul_left hinv _
    exact le_top.trans htop_le

private lemma exists_finset_card_of_forall_exists_ge {x : ℕ → 𝕜} {ε : ℝ}
    (hinf : ∀ N : ℕ, ∃ j ≥ N, ε ≤ ‖x j‖) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ ∀ j ∈ A, ε ≤ ‖x j‖ := by
  induction k with
  | zero => exact ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    obtain ⟨A, hAcard, hA⟩ := ih
    obtain ⟨j, hjge, hjε⟩ := hinf (A.sup id + 1)
    have hjnot : j ∉ A := fun hjA ↦ by
      have := Finset.le_sup (f := id) hjA
      change j ≤ A.sup id at this; omega
    refine ⟨insert j A, by rw [Finset.card_insert_of_notMem hjnot, hAcard], fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hmA
    · exact hjε
    · exact hA m hmA

/-- Every sequence with finite symmetrized Tsirelson extended norm vanishes at infinity. -/
theorem tendsto_zero_of_symmetrizedENorm_lt_top {x : ℕ → 𝕜} (hx : symmetrizedENorm p x < ⊤) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hbdd := forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top hx
  have hnorm_ge : ∀ N : ℕ, ∃ j ≥ N, ε ≤ ‖x j‖ := fun N ↦ by
    obtain ⟨j, hj, hge⟩ := hnot N
    exact ⟨j, hj, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (x j))] using hge⟩
  have hdyadic (n : ℕ) : (2 : ℝ) ^ (n + 1) * ε ≤ symmDyadicSeq x n := by
    obtain ⟨A, hAcard, hA⟩ := exists_finset_card_of_forall_exists_ge hnorm_ge (4 ^ (n + 1))
    have hsum_le : (4 ^ (n + 1) : ℝ≥0∞) * ENNReal.ofReal ε ≤ kyFanENorm (4 ^ (n + 1)) x := by
      have h1 : (4 ^ (n + 1) : ℝ≥0∞) * ENNReal.ofReal ε ≤ ∑ j ∈ A, ‖x j‖ₑ := by
        calc (4 ^ (n + 1) : ℝ≥0∞) * ENNReal.ofReal ε
            = ∑ _ ∈ A, ENNReal.ofReal ε := by simp [hAcard]
          _ ≤ ∑ j ∈ A, ‖x j‖ₑ := Finset.sum_le_sum fun j hj ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA j hj)
      exact h1.trans (le_iSup₂_of_le A hAcard.le le_rfl)
    have hreal : (4 ^ (n + 1) : ℝ) * ε ≤ (kyFanENorm (4 ^ (n + 1)) x).toReal := by
      have hto := ENNReal.toReal_mono (hbdd n).ne hsum_le
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] using hto
    have hpow : (2 : ℝ) ^ (n + 1) = (2⁻¹ : ℝ) ^ (n + 1) * (4 ^ (n + 1) : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    rw [symmDyadicSeq_def, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hreal (pow_nonneg (by norm_num) _)
  have hconv_ne : convexENorm p (symmDyadicSeq x) ≠ ⊤ := by
    rw [symmetrizedENorm_eq_of_bdd p hbdd] at hx
    exact (lt_top_of_mul_lt_top (ENNReal.inv_ne_zero.2 (symmNormConst_ne_top p)) hx).ne
  let C : ℝ := (convexENorm p (symmDyadicSeq x)).toReal
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ε) (by norm_num : (1 : ℝ) < 2)
  have hlt : C < (2 : ℝ) ^ (n + 1) * ε := by
    have hn' : C / ε < (2 : ℝ) ^ (n + 1) := hn.trans (by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
    exact (div_lt_iff₀ hε).1 hn'
  have hle : (2 : ℝ) ^ (n + 1) * ε ≤ C := by
    have henorm : ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ε) ≤ convexENorm p (symmDyadicSeq x) := by
      calc ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ε)
          ≤ ENNReal.ofReal (symmDyadicSeq x n) := ENNReal.ofReal_le_ofReal (hdyadic n)
        _ = ‖symmDyadicSeq x n‖ₑ := (Real.eNorm_eq_ofReal (symmDyadicSeq_nonneg x n)).symm
        _ ≤ convexENorm p (symmDyadicSeq x) := enorm_coord_le_convexENorm _ n
    have hto := ENNReal.toReal_mono hconv_ne henorm
    rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by norm_num) _) hε.le)] at hto
  linarith

end SymmetrizedENormProps

section SymmetrizedFieldProps

variable {𝕜 : Type*} [NormedField 𝕜] {p : ℝ} [Fact (1 ≤ p)]

/-- Scalar homogeneity of `Tsirelson.symmetrizedENorm` (handling `c = 0` explicitly). -/
theorem symmetrizedENorm_smul (c : 𝕜) (x : ℕ → 𝕜) :
    symmetrizedENorm p (c • x) = ‖c‖ₑ * symmetrizedENorm p x := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
    have hiff : (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) (c • x) < ⊤) ↔
        (∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤) := by
      refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
      · have hn := h n
        rw [kyFanENorm_smul] at hn
        exact lt_top_of_mul_lt_top hc0 hn
      · rw [kyFanENorm_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top (h n)
    by_cases hx : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) x < ⊤
    · have hcx := hiff.2 hx
      rw [symmetrizedENorm_eq_of_bdd p hcx, symmetrizedENorm_eq_of_bdd p hx]
      have hseq : symmDyadicSeq (c • x) = ‖c‖ • symmDyadicSeq x := by
        ext n
        simp only [symmDyadicSeq, kyFanENorm_smul, ENNReal.toReal_mul, toReal_eNorm,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hseq, convexENorm_smul, mul_left_comm]
      congr 1; rw [← ofReal_norm, ← ofReal_norm, norm_norm]
    · have hcx : ¬ ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) (c • x) < ⊤ := fun h ↦ hx (hiff.1 h)
      rw [symmetrizedENorm_eq_top_of_not_bdd p hcx, symmetrizedENorm_eq_top_of_not_bdd p hx,
        ENNReal.mul_top hc0]

/-- Every standard unit coordinate vector has symmetrized extended norm `1`. -/
@[simp]
theorem symmetrizedENorm_single (k : ℕ) :
    symmetrizedENorm p (Pi.single k (1 : 𝕜) : ℕ → 𝕜) = 1 := by
  have hbdd : ∀ n : ℕ, kyFanENorm (4 ^ (n + 1)) (Pi.single k (1 : 𝕜) : ℕ → 𝕜) < ⊤ := fun n ↦ by
    rw [kyFanENorm_single (Nat.one_le_pow _ _ (by decide)) k]; exact ENNReal.one_lt_top
  rw [symmetrizedENorm_eq_of_bdd p hbdd]
  have hseq : symmDyadicSeq (Pi.single k (1 : 𝕜) : ℕ → 𝕜) =
      fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ (n + 1) : ℝ) := by
    ext n
    rw [symmDyadicSeq_def, kyFanENorm_single (Nat.one_le_pow _ _ (by decide)) k]
    simp
  rw [hseq, ← symmNormConst_def]
  exact ENNReal.inv_mul_cancel (symmNormConst_ne_zero p) (symmNormConst_ne_top p)

private lemma symmetrizedENorm_restrict_le (s : Finset ℕ) (x : ℕ → 𝕜) :
    symmetrizedENorm p (restrict s x) ≤ ∑ j ∈ s, ‖x j‖ₑ := by
  have hreq : restrict s x = ∑ j ∈ s, x j • (Pi.single j (1 : 𝕜) : ℕ → 𝕜) := by
    ext n
    simp only [restrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq s n x).symm
  rw [hreq]
  refine (symmetrizedENorm_finset_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [symmetrizedENorm_smul, symmetrizedENorm_single, mul_one]

end SymmetrizedFieldProps

end Tsirelson

/-! ### Part 2: The Banach space `SymmetrizedTsirelson 𝕜 p` and its `1`-symmetric basis -/

/-- The dyadic symmetrization `S(T^{(p)})(𝕜)` (`1 ≤ p < ∞`) of the `p`-convexified
Figiel–Johnson Tsirelson space, consisting of scalar sequences with finite symmetrized extended
norm. -/
structure SymmetrizedTsirelson (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Finiteness of the symmetrized `p`-convexified Tsirelson extended norm. -/
  mem_symmetrized : Tsirelson.symmetrizedENorm p toFun < ⊤

namespace SymmetrizedTsirelson

section BanachStructure

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 ≤ p)]

/-- Coercion from `SymmetrizedTsirelson 𝕜 p` to sequences `ℕ → 𝕜`. -/
instance : FunLike (SymmetrizedTsirelson 𝕜 p) ℕ 𝕜 where
  coe := SymmetrizedTsirelson.toFun
  coe_injective x y h := by cases x; cases y; congr

@[ext] theorem ext {x y : SymmetrizedTsirelson 𝕜 p} (h : ∀ n, x n = y n) : x = y :=
  DFunLike.ext x y h

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf : Tsirelson.symmetrizedENorm p f < ⊤) :
    ⇑(⟨f, hf⟩ : SymmetrizedTsirelson 𝕜 p) = f := by rfl

/-- Zero vector of `SymmetrizedTsirelson 𝕜 p`. -/
instance : Zero (SymmetrizedTsirelson 𝕜 p) := ⟨⟨0, by simp⟩⟩

/-- Pointwise addition on `SymmetrizedTsirelson 𝕜 p`. -/
instance : Add (SymmetrizedTsirelson 𝕜 p) :=
  ⟨fun x y ↦ ⟨x + y, lt_of_le_of_lt (Tsirelson.symmetrizedENorm_add_le x y)
    (ENNReal.add_lt_top.2 ⟨x.mem_symmetrized, y.mem_symmetrized⟩)⟩⟩

/-- Pointwise negation on `SymmetrizedTsirelson 𝕜 p`. -/
instance : Neg (SymmetrizedTsirelson 𝕜 p) :=
  ⟨fun x ↦ ⟨-x, lt_of_le_of_lt
    (Tsirelson.symmetrizedENorm_mono (x := -x.toFun) (y := x.toFun) fun n ↦ by simp)
    x.mem_symmetrized⟩⟩

/-- Pointwise subtraction on `SymmetrizedTsirelson 𝕜 p`. -/
instance : Sub (SymmetrizedTsirelson 𝕜 p) := ⟨fun x y ↦ x + -y⟩

/-- Pointwise scalar multiplication on `SymmetrizedTsirelson 𝕜 p`. -/
instance : SMul 𝕜 (SymmetrizedTsirelson 𝕜 p) :=
  ⟨fun c x ↦ ⟨c • x, by
    rw [Tsirelson.symmetrizedENorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top x.mem_symmetrized⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : SymmetrizedTsirelson 𝕜 p) n = 0 := by rfl

@[simp] theorem add_apply (x y : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    (x + y) n = x n + y n := by rfl

@[simp] theorem neg_apply (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) : (-x) n = -x n := by rfl

@[simp] theorem sub_apply (x y : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    (x - y) n = x n - y n := (sub_eq_add_neg (x n) (y n)).symm

@[simp] theorem smul_apply (c : 𝕜) (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    (c • x) n = c * x n := by rfl

/-- Additive commutative group structure on `SymmetrizedTsirelson 𝕜 p`. -/
instance : AddCommGroup (SymmetrizedTsirelson 𝕜 p) where
  add_assoc x y z := by ext n; exact add_assoc (x n) (y n) (z n)
  zero_add x := by ext n; exact zero_add (x n)
  add_zero x := by ext n; exact add_zero (x n)
  add_comm x y := by ext n; exact add_comm (x n) (y n)
  neg_add_cancel x := by ext n; exact neg_add_cancel (x n)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `𝕜`-module structure on `SymmetrizedTsirelson 𝕜 p`. -/
instance : Module 𝕜 (SymmetrizedTsirelson 𝕜 p) where
  one_smul x := by ext n; exact one_mul (x n)
  mul_smul a b x := by ext n; exact mul_assoc a b (x n)
  smul_zero a := by ext n; exact mul_zero a
  smul_add a x y := by ext n; exact mul_add a (x n) (y n)
  add_smul a b x := by ext n; exact add_mul a b (x n)
  zero_smul x := by ext n; exact zero_mul (x n)

@[simp] theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SymmetrizedTsirelson 𝕜 p)
    (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Norm on `SymmetrizedTsirelson 𝕜 p` given by the real value of `Tsirelson.symmetrizedENorm`. -/
noncomputable instance : Norm (SymmetrizedTsirelson 𝕜 p) :=
  ⟨fun x ↦ (Tsirelson.symmetrizedENorm p x).toReal⟩

/-- Definitional formula for the norm on `SymmetrizedTsirelson 𝕜 p`. -/
theorem norm_def (x : SymmetrizedTsirelson 𝕜 p) :
    ‖x‖ = (Tsirelson.symmetrizedENorm p x).toReal := by rfl

/-- Normed additive commutative group structure on `SymmetrizedTsirelson 𝕜 p`. -/
noncomputable instance : NormedAddCommGroup (SymmetrizedTsirelson 𝕜 p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, show ⇑(0 : SymmetrizedTsirelson 𝕜 p) = 0 from rfl,
          Tsirelson.symmetrizedENorm_zero]
        simp
      add_le' := fun x y ↦ (ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨x.mem_symmetrized.ne, y.mem_symmetrized.ne⟩)
        (Tsirelson.symmetrizedENorm_add_le x y)).trans_eq
        (ENNReal.toReal_add x.mem_symmetrized.ne y.mem_symmetrized.ne)
      neg' := fun x ↦ congrArg ENNReal.toReal <| le_antisymm
        (Tsirelson.symmetrizedENorm_mono fun n ↦ by simp)
        (Tsirelson.symmetrizedENorm_mono fun n ↦ by simp)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : Tsirelson.symmetrizedENorm p x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.mem_symmetrized.ne
        refine ext fun n ↦ ?_
        have hle : ‖x n‖ₑ ≤ 0 := by
          simpa [h0] using Tsirelson.enorm_coord_le_two_mul_symmetrizedENorm (p := p) x n
        simpa [zero_apply] using le_antisymm hle bot_le }

/-- Identification of the extended norm of `x : SymmetrizedTsirelson 𝕜 p` with
`Tsirelson.symmetrizedENorm p x`. -/
theorem enorm_eq_symmetrizedENorm (x : SymmetrizedTsirelson 𝕜 p) :
    ‖x‖ₑ = Tsirelson.symmetrizedENorm p x := by
  rw [← ofReal_norm, norm_def]; exact ENNReal.ofReal_toReal x.mem_symmetrized.ne

/-- Normed `𝕜`-vector space structure on `SymmetrizedTsirelson 𝕜 p`. -/
noncomputable instance : NormedSpace 𝕜 (SymmetrizedTsirelson 𝕜 p) where
  norm_smul_le c x := by
    change (Tsirelson.symmetrizedENorm p ⇑(c • x)).toReal ≤
      ‖c‖ * (Tsirelson.symmetrizedENorm p ⇑x).toReal
    rw [show ⇑(c • x) = c • ⇑x by ext n; exact smul_apply c x n,
      Tsirelson.symmetrizedENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Coordinatewise domination implies norm domination in `SymmetrizedTsirelson 𝕜 p`. -/
theorem norm_le_of_norm_coord_le {x y : SymmetrizedTsirelson 𝕜 p} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    ‖x‖ ≤ ‖y‖ := ENNReal.toReal_mono y.mem_symmetrized.ne (Tsirelson.symmetrizedENorm_mono h)

/-- Each coordinate of `x : SymmetrizedTsirelson 𝕜 p` satisfies `‖x j‖ ≤ 2 * ‖x‖`. -/
theorem coord_norm_le_two_mul_norm (x : SymmetrizedTsirelson 𝕜 p) (j : ℕ) :
    ‖x j‖ ≤ 2 * ‖x‖ := by
  rw [← toReal_eNorm, norm_def, ← show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) x.mem_symmetrized.ne)
    (Tsirelson.enorm_coord_le_two_mul_symmetrizedENorm (p := p) x j)

/-- Completeness of `SymmetrizedTsirelson 𝕜 p`. -/
instance : CompleteSpace (SymmetrizedTsirelson 𝕜 p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (n : ℕ) : ∃ l : 𝕜, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 2 (fun z : SymmetrizedTsirelson 𝕜 p ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_ofNat, edist_dist, dist_eq_norm]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by simpa using coord_norm_le_two_mul_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      Tsirelson.symmetrizedENorm p (x - ⇑(u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha ↦ ?_⟩
    rw [Tsirelson.symmetrizedENorm_eq_iSup_restrict_range]
    refine iSup_le fun N ↦ ?_
    have htend : Tendsto (fun b ↦ ∑ n ∈ Finset.range N, ‖x n - u b n‖ₑ) atTop (𝓝 0) := by
      have hterm (n : ℕ) : Tendsto (fun b ↦ ‖x n - u b n‖ₑ) atTop (𝓝 0) := by
        have hsub : Tendsto (fun b ↦ x n - u b n) atTop (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := x n)).sub (hx n)
        simpa using hsub.eNorm
      clear hx hA
      induction N with
      | zero => simp
      | succ N ih => simpa [Finset.sum_range_succ] using ih.add (hterm N)
    have hsplit (b : ℕ) :
        Tsirelson.symmetrizedENorm p (Tsirelson.restrict (Finset.range N) (x - ⇑(u a))) ≤
        (∑ n ∈ Finset.range N, ‖x n - u b n‖ₑ) +
        Tsirelson.symmetrizedENorm p (⇑(u b) - ⇑(u a)) := by
      rw [show Tsirelson.restrict (Finset.range N) (x - ⇑(u a)) =
          Tsirelson.restrict (Finset.range N) (x - ⇑(u b)) +
          Tsirelson.restrict (Finset.range N) (⇑(u b) - ⇑(u a)) by
        ext n; simp only [Tsirelson.restrict_apply, Pi.add_apply, Pi.sub_apply]; split_ifs <;> abel]
      refine (Tsirelson.symmetrizedENorm_add_le _ _).trans (add_le_add
        (Tsirelson.symmetrizedENorm_restrict_le (Finset.range N) (x - ⇑(u b)))
        (Tsirelson.symmetrizedENorm_mono fun n ↦ by
          simp only [Tsirelson.restrict_apply]; split_ifs <;> simp))
    refine ge_of_tendsto (by simpa only [zero_add] using htend.add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    refine (hsplit b).trans (add_le_add le_rfl ?_)
    rw [show ⇑(u b) - ⇑(u a) = ⇑(u b - u a) by ext n; exact (sub_apply (u b) (u a) n).symm,
      ← enorm_eq_symmetrizedENorm (u b - u a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : Tsirelson.symmetrizedENorm p x < ⊤ := by
    rw [show x = (x - ⇑(u A₀)) + ⇑(u A₀) by ext n; simp]
    exact lt_of_le_of_lt (Tsirelson.symmetrizedENorm_add_le _ _)
      (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hA₀ A₀ le_rfl) ENNReal.ofReal_lt_top,
        (u A₀).mem_symmetrized⟩)
  refine ⟨⟨x, hxmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def,
    show ⇑((⟨x, hxmem⟩ : SymmetrizedTsirelson 𝕜 p) - u a) = x - ⇑(u a) by
      ext n; exact sub_apply ⟨x, hxmem⟩ (u a) n]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

/-- Every element of `SymmetrizedTsirelson 𝕜 p` vanishes at infinity. -/
theorem tendsto_zero (x : SymmetrizedTsirelson 𝕜 p) : Tendsto x atTop (𝓝 0) :=
  Tsirelson.tendsto_zero_of_symmetrizedENorm_lt_top x.mem_symmetrized

/-- The normalized dyadic Ky Fan vector of `x : SymmetrizedTsirelson 𝕜 p` inside the real
`p`-convexified Tsirelson space `TsirelsonConvexified ℝ p`. -/
noncomputable def dyadicVec (x : SymmetrizedTsirelson 𝕜 p) : TsirelsonConvexified ℝ p :=
  ⟨fun n ↦ (Tsirelson.symmNormConst p).toReal⁻¹ * Tsirelson.symmDyadicSeq x n, by
    rw [Tsirelson.convexENorm_inv_mul_symmDyadicSeq_eq (x := ⇑x) x.mem_symmetrized]
    exact x.mem_symmetrized⟩

@[simp] theorem dyadicVec_apply (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    dyadicVec x n = (Tsirelson.symmNormConst p).toReal⁻¹ * Tsirelson.symmDyadicSeq x n := by rfl

/-- The dyadic vector map `SymmetrizedTsirelson.dyadicVec` is isometric (`‖dyadicVec x‖ = ‖x‖`). -/
theorem norm_dyadicVec (x : SymmetrizedTsirelson 𝕜 p) : ‖dyadicVec x‖ = ‖x‖ := by
  rw [TsirelsonConvexified.norm_def, dyadicVec, TsirelsonConvexified.coe_mk,
    Tsirelson.convexENorm_inv_mul_symmDyadicSeq_eq (x := ⇑x) x.mem_symmetrized, norm_def]

/-- Every coordinate of `SymmetrizedTsirelson.dyadicVec x` is nonnegative. -/
theorem dyadicVec_nonneg (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) : 0 ≤ dyadicVec x n :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (Tsirelson.symmDyadicSeq_nonneg x n)

/-- Coordinatewise monotonicity of `SymmetrizedTsirelson.dyadicVec`. -/
theorem dyadicVec_mono {x y : SymmetrizedTsirelson 𝕜 p} (h : ∀ j, ‖x j‖ ≤ ‖y j‖) (n : ℕ) :
    dyadicVec x n ≤ dyadicVec y n := by
  have hy := Tsirelson.forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top y.mem_symmetrized n
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hy.ne (Tsirelson.kyFanENorm_mono h)) (pow_nonneg (by norm_num) _))
    (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- Coordinatewise subadditivity of `SymmetrizedTsirelson.dyadicVec`. -/
theorem dyadicVec_add_le (x y : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    dyadicVec (x + y) n ≤ dyadicVec x n + dyadicVec y n := by
  have hx := Tsirelson.forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top x.mem_symmetrized n
  have hy := Tsirelson.forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top y.mem_symmetrized n
  simp only [dyadicVec_apply, Tsirelson.symmDyadicSeq_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _))
    (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hcoe : (⇑(x + y) : ℕ → 𝕜) = ⇑x + ⇑y := by ext j; exact add_apply x y j
  rw [hcoe]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx.ne, hy.ne⟩)
    (Tsirelson.kyFanENorm_add_le _ x y)).trans_eq (ENNReal.toReal_add hx.ne hy.ne)

/-- Coordinatewise scalar homogeneity of `SymmetrizedTsirelson.dyadicVec`. -/
theorem dyadicVec_smul (c : 𝕜) (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    dyadicVec (c • x) n = ‖c‖ * dyadicVec x n := by
  have hcoe : (⇑(c • x) : ℕ → 𝕜) = c • ⇑x := by ext j; exact smul_apply c x j
  simp only [dyadicVec_apply, Tsirelson.symmDyadicSeq_def, hcoe, Tsirelson.kyFanENorm_smul,
    ENNReal.toReal_mul, toReal_eNorm]
  ring

/-- Uniform coordinate bound on `SymmetrizedTsirelson.dyadicVec x` in terms of `‖x j‖ ≤ C`. -/
theorem dyadicVec_le_of_norm_le (x : SymmetrizedTsirelson 𝕜 p) {C : ℝ} (hC : ∀ j, ‖x j‖ ≤ C)
    (n : ℕ) : dyadicVec x n ≤ (Tsirelson.symmNormConst p).toReal⁻¹ * (2 : ℝ) ^ (n + 1) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  rw [dyadicVec_apply, Tsirelson.symmDyadicSeq_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hky : (Tsirelson.kyFanENorm (4 ^ (n + 1)) x).toReal ≤ (4 ^ (n + 1) : ℝ) * C := by
    have h1 := Tsirelson.kyFanENorm_le_mul_of_norm_le (4 ^ (n + 1)) hC
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) h1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] using h2
  have hpow : (2⁻¹ : ℝ) ^ (n + 1) * ((4 ^ (n + 1) : ℝ) * C) = (2 : ℝ) ^ (n + 1) * C := by
    rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]
    norm_num
  exact (mul_le_mul_of_nonneg_left hky (pow_nonneg (by norm_num) _)).trans_eq hpow

end BanachStructure

section Basis

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)]

/-- The `n`-th standard unit basis vector of `SymmetrizedTsirelson 𝕜 p`. -/
noncomputable def basisVec (n : ℕ) : SymmetrizedTsirelson 𝕜 p :=
  ⟨Pi.single n (1 : 𝕜), by rw [Tsirelson.symmetrizedENorm_single]; exact ENNReal.one_lt_top⟩

@[simp] theorem basisVec_apply (n m : ℕ) :
    basisVec 𝕜 p n m = (Pi.single n (1 : 𝕜) : ℕ → 𝕜) m := by rfl

@[simp] theorem norm_basisVec (n : ℕ) : ‖basisVec 𝕜 p n‖ = 1 := by simp [norm_def, basisVec]

/-- The `n`-th coordinate continuous linear functional on `SymmetrizedTsirelson 𝕜 p`. -/
noncomputable def coordCLM (n : ℕ) : StrongDual 𝕜 (SymmetrizedTsirelson 𝕜 p) :=
  LinearMap.mkContinuous
    { toFun := fun (x : SymmetrizedTsirelson 𝕜 p) ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    2 (fun x ↦ coord_norm_le_two_mul_norm x n)

@[simp] theorem coordCLM_apply (n : ℕ) (x : SymmetrizedTsirelson 𝕜 p) :
    coordCLM 𝕜 p n x = x n := by rfl

/-- Every coordinate functional on `SymmetrizedTsirelson 𝕜 p` has norm at most `2`. -/
theorem norm_coordCLM_le (n : ℕ) : ‖coordCLM 𝕜 p n‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ coord_norm_le_two_mul_norm x n

private lemma finset_sum_smul_basisVec_apply (s : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ s, a i • basisVec 𝕜 p i) n = Tsirelson.restrict s a n := by
  classical
  simp only [finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Tsirelson.restrict_apply]
  exact Finset.sum_ite_eq s n a

private lemma tendsto_unconditional_expansion (x : SymmetrizedTsirelson 𝕜 p) :
    HasSum (fun i ↦ coordCLM 𝕜 p i x • basisVec 𝕜 p i) x
      (SummationFilter.unconditional ℕ) := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  let v : TsirelsonConvexified ℝ p := dyadicVec x
  let b := (TsirelsonConvexified.unconditionalBasis ℝ p).toSchauderBasis
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (b.tendsto_proj v)) (ε / 2) (half_pos hε)
  have hv_tail : Tsirelson.convexENorm p (fun n ↦ if N₀ ≤ n then v n else 0) <
      ENNReal.ofReal (ε / 2) := by
    have heq : (fun n ↦ if N₀ ≤ n then v n else 0) = ⇑(v - b.proj N₀ v) := by
      ext n
      rw [TsirelsonConvexified.sub_apply, UnconditionalSchauderBasis.toSchauderBasis_proj,
        TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
      by_cases hn : n < N₀ <;> simp [hn, not_le]
    rw [heq, ← TsirelsonConvexified.enorm_eq_convexENorm, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2 (by
      simpa [dist_eq_norm, norm_sub_rev] using hN₀ N₀ le_rfl)
  let C₀ : ℝ := (Tsirelson.symmNormConst p).toReal⁻¹ * ∑ n ∈ Finset.range N₀, (2 : ℝ) ^ (n + 1)
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _)
  let δ : ℝ := (ε / 2) / (C₀ + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by linarith)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_zero x) δ hδ_pos
  refine ⟨Finset.range M, fun s hs ↦ ?_⟩
  let r : SymmetrizedTsirelson 𝕜 p := x - ∑ i ∈ s, coordCLM 𝕜 p i x • basisVec 𝕜 p i
  have hr_apply (j : ℕ) : r j = if j ∈ s then 0 else x j := by
    simp only [r, sub_apply, coordCLM_apply, finset_sum_smul_basisVec_apply,
      Tsirelson.restrict_apply]
    split_ifs <;> simp
  have hr_le_x (j : ℕ) : ‖r j‖ ≤ ‖x j‖ := by rw [hr_apply]; split_ifs <;> simp
  have hr_le_δ (j : ℕ) : ‖r j‖ ≤ δ := by
    by_cases hj : j < M
    · have hjs : j ∈ s := hs (Finset.mem_range.2 hj)
      simp [hr_apply, hjs, hδ_pos.le]
    · have hlt := hM j (not_lt.1 hj)
      exact (hr_le_x j).trans (by simpa [dist_eq_norm] using hlt.le)
  let wHead : ℕ → ℝ := Tsirelson.restrict (Finset.range N₀) (dyadicVec r)
  let wTail : ℕ → ℝ := fun n ↦ if N₀ ≤ n then dyadicVec r n else 0
  have hw_split : ⇑(dyadicVec r) = wHead + wTail := by
    ext n; dsimp only [wHead, wTail, Pi.add_apply]; rw [Tsirelson.restrict_apply]
    by_cases hn : n < N₀ <;> simp [hn, not_le]
  have htail_le : Tsirelson.convexENorm p wTail ≤
      Tsirelson.convexENorm p (fun n ↦ if N₀ ≤ n then v n else 0) :=
    Tsirelson.convexENorm_mono fun n ↦ by
      dsimp only [wTail, v]
      split_ifs with hn
      · have hrx := Tsirelson.forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top
          x.mem_symmetrized n
        have hnn1 : 0 ≤ dyadicVec r n :=
          mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (Tsirelson.symmDyadicSeq_nonneg r n)
        have hnn2 : 0 ≤ dyadicVec x n :=
          mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (Tsirelson.symmDyadicSeq_nonneg x n)
        rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hrx.ne (Tsirelson.kyFanENorm_mono hr_le_x))
          (pow_nonneg (by norm_num) _)) (inv_nonneg.2 ENNReal.toReal_nonneg)
      · simp
  have htail_norm : (Tsirelson.convexENorm p wTail).toReal < ε / 2 :=
    (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (lt_of_le_of_lt htail_le hv_tail)).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  have hhead_le : Tsirelson.convexENorm p wHead ≤ ∑ n ∈ Finset.range N₀, ‖dyadicVec r n‖ₑ :=
    Tsirelson.convexENorm_restrict_le (Finset.range N₀) (dyadicVec r)
  have hhead_norm : (Tsirelson.convexENorm p wHead).toReal < ε / 2 := by
    have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top).ne hhead_le
    rw [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hto
    have hbound_n (n : ℕ) : ‖dyadicVec r n‖ ≤
        (Tsirelson.symmNormConst p).toReal⁻¹ * (2 : ℝ) ^ (n + 1) * δ := by
      have hnn : 0 ≤ dyadicVec r n :=
        mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (Tsirelson.symmDyadicSeq_nonneg r n)
      rw [Real.norm_of_nonneg hnn, dyadicVec_apply, Tsirelson.symmDyadicSeq_def, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
      have hky : (Tsirelson.kyFanENorm (4 ^ (n + 1)) r).toReal ≤ (4 ^ (n + 1) : ℝ) * δ := by
        have h1 := Tsirelson.kyFanENorm_le_mul_of_norm_le (4 ^ (n + 1)) hr_le_δ
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          ENNReal.ofReal_ne_top) h1
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le] using h2
      have hpow : (2⁻¹ : ℝ) ^ (n + 1) * ((4 ^ (n + 1) : ℝ) * δ) = (2 : ℝ) ^ (n + 1) * δ := by
        rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]
        norm_num
      exact (mul_le_mul_of_nonneg_left hky (pow_nonneg (by norm_num) _)).trans_eq hpow
    have hsum_le : ∑ n ∈ Finset.range N₀, ‖dyadicVec r n‖ₑ.toReal ≤ C₀ * δ := by
      simp_rw [toReal_eNorm]
      calc ∑ n ∈ Finset.range N₀, ‖dyadicVec r n‖
          ≤ ∑ n ∈ Finset.range N₀, (Tsirelson.symmNormConst p).toReal⁻¹ * (2 : ℝ) ^ (n + 1) * δ :=
            Finset.sum_le_sum fun n _ ↦ hbound_n n
        _ = C₀ * δ := by
            simp only [C₀, ← Finset.sum_mul, ← Finset.mul_sum]
    have hlt_half : C₀ * δ < ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact (hto.trans hsum_le).trans_lt hlt_half
  have hhead_top : Tsirelson.convexENorm p wHead ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top).ne hhead_le
  have htail_top : Tsirelson.convexENorm p wTail ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lt_of_le_of_lt htail_le hv_tail).le
  rw [dist_eq_norm, norm_sub_rev]
  change ‖r‖ < ε
  rw [← norm_dyadicVec r, TsirelsonConvexified.norm_def, hw_split]
  have hr_sum := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hhead_top, htail_top⟩)
    (Tsirelson.convexENorm_add_le (p := p) wHead wTail)
  rw [ENNReal.toReal_add hhead_top htail_top] at hr_sum
  linarith

/-- The canonical normalized `1`-unconditional `1`-symmetric Schauder basis of
`SymmetrizedTsirelson 𝕜 p`. -/
noncomputable def unconditionalBasis :
    UnconditionalSchauderBasis ℕ 𝕜 (SymmetrizedTsirelson 𝕜 p) where
  basis := basisVec 𝕜 p
  coord := coordCLM 𝕜 p
  ortho i j := by classical simp [coordCLM_apply, basisVec_apply, Pi.single_apply]
  expansion := tendsto_unconditional_expansion 𝕜 p

@[simp] theorem unconditionalBasis_apply (n : ℕ) :
    unconditionalBasis 𝕜 p n = basisVec 𝕜 p n := by rfl

@[simp] theorem unconditionalBasis_coord (n : ℕ) :
    (unconditionalBasis 𝕜 p).coord n = coordCLM 𝕜 p n := by rfl

/-- The canonical unconditional basis of `SymmetrizedTsirelson 𝕜 p` is normalized. -/
theorem isNormalized_unconditionalBasis : (unconditionalBasis 𝕜 p).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.2 fun n ↦ by simp

/-- Finite projections of the canonical basis retain exactly the selected coordinates. -/
theorem unconditionalBasis_proj_apply (s : Finset ℕ) (x : SymmetrizedTsirelson 𝕜 p) (n : ℕ) :
    (unconditionalBasis 𝕜 p).proj s x n = Tsirelson.restrict s x n := by
  rw [GeneralSchauderBasis.proj_apply]; exact finset_sum_smul_basisVec_apply 𝕜 p s x n

/-- All finite coordinate projections of `SymmetrizedTsirelson 𝕜 p` have norm at most `1`
(`1`-unconditionality). -/
theorem norm_unconditionalBasis_proj_le (s : Finset ℕ) :
    ‖(unconditionalBasis 𝕜 p).proj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; refine norm_le_of_norm_coord_le (p := p) fun n ↦ ?_
    rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply]; split_ifs <;> simp

/-- Isometric coordinate permutation on `SymmetrizedTsirelson 𝕜 p` sending `basisVec 𝕜 p i` to
`basisVec 𝕜 p (e i)` via `x ↦ x ∘ e.symm`. -/
noncomputable def permLI (e : ℕ ≃ ℕ) :
    SymmetrizedTsirelson 𝕜 p ≃ₗᵢ[𝕜] SymmetrizedTsirelson 𝕜 p where
  toFun x := ⟨x ∘ e.symm, by
    rw [Tsirelson.symmetrizedENorm_perm]; exact x.mem_symmetrized⟩
  invFun y := ⟨y ∘ e, by
    rw [Tsirelson.symmetrizedENorm_perm]; exact y.mem_symmetrized⟩
  left_inv x := by ext n; simp
  right_inv y := by ext n; simp
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  norm_map' x := by
    change (Tsirelson.symmetrizedENorm p (⇑x ∘ ⇑e.symm)).toReal =
      (Tsirelson.symmetrizedENorm p ⇑x).toReal
    rw [Tsirelson.symmetrizedENorm_perm]

@[simp] theorem permLI_apply (e : ℕ ≃ ℕ) (x : SymmetrizedTsirelson 𝕜 p) (k : ℕ) :
    permLI 𝕜 p e x k = x (e.symm k) := by rfl

@[simp] theorem permLI_symm_apply (e : ℕ ≃ ℕ) (x : SymmetrizedTsirelson 𝕜 p) (k : ℕ) :
    (permLI 𝕜 p e).symm x k = x (e k) := by rfl

@[simp] theorem permLI_basisVec (e : ℕ ≃ ℕ) (i : ℕ) :
    permLI 𝕜 p e (basisVec 𝕜 p i) = basisVec 𝕜 p (e i) := by
  ext k
  classical
  simp only [permLI_apply, basisVec_apply, Pi.single_apply, e.symm_apply_eq]

/-- The canonical unconditional basis of `SymmetrizedTsirelson 𝕜 p` is `1`-symmetric. -/
theorem isSymmetric_unconditionalBasis : (unconditionalBasis 𝕜 p).IsSymmetric := by
  rw [UnconditionalSchauderBasis.isSymmetric_def]
  intro e
  rw [GeneralSchauderBasis.isEquivalent_def]
  refine ⟨(permLI 𝕜 p e).toContinuousLinearEquiv, fun i ↦ ?_⟩
  simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply, unconditionalBasis_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, permLI_basisVec, Equiv.apply_symm_apply]

end Basis

end SymmetrizedTsirelson

/-! ### Part 3: Intended-domain non-vacuity and negative witnesses -/

namespace Tsirelson

/-- **Negative anti-junk witness.** The constant sequence `fun _ : ℕ ↦ (1 : 𝕜)` does not vanish at
infinity, so its symmetrized extended norm is `⊤`. -/
theorem symmetrizedENorm_const_one (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 ≤ p)] :
    symmetrizedENorm p (fun _ : ℕ ↦ (1 : 𝕜)) = ⊤ := by
  by_contra hne
  have h0 := tendsto_zero_of_symmetrizedENorm_lt_top (lt_top_iff_ne_top.2 hne)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- **Negative anti-junk witness.** The unbounded sequence `fun n : ℕ ↦ (n : 𝕜)` has infinite
Ky Fan `4`-extended norm and hence symmetrized extended norm `⊤`. -/
theorem symmetrizedENorm_natCast (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] :
    symmetrizedENorm p (fun n : ℕ ↦ (n : 𝕜)) = ⊤ := by
  by_contra hne
  have hlt : symmetrizedENorm p (fun n : ℕ ↦ (n : 𝕜)) < ⊤ := lt_top_iff_ne_top.2 hne
  have h4 : kyFanENorm 4 (fun n : ℕ ↦ (n : 𝕜)) < ⊤ :=
    forall_kyFanENorm_lt_top_of_symmetrizedENorm_lt_top hlt 0
  obtain ⟨k, hk⟩ := exists_nat_gt (kyFanENorm 4 (fun n : ℕ ↦ (n : 𝕜))).toReal
  have hk_le : (k : ℝ) ≤ (kyFanENorm 4 (fun n : ℕ ↦ (n : 𝕜))).toReal := by
    have hle : ENNReal.ofReal (k : ℝ) ≤ kyFanENorm 4 (fun n : ℕ ↦ (n : 𝕜)) := by
      have h1 : ENNReal.ofReal (k : ℝ) = ‖(k : 𝕜)‖ₑ := by
        rw [← ofReal_norm, norm_natCast]
      exact h1.trans_le (enorm_coord_le_kyFanENorm (by decide : 1 ≤ 4) (fun n : ℕ ↦ (n : 𝕜)) k)
    simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg k)] using ENNReal.toReal_mono h4.ne hle
  linarith

/-- **Positive non-vacuity witness.** `SymmetrizedTsirelson ℝ 1` admits a normalized symmetric
unconditional Schauder basis. -/
theorem exists_normalized_isSymmetric_unconditionalBasis_real_one :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ (SymmetrizedTsirelson ℝ 1),
      b.IsNormalized ∧ b.IsSymmetric :=
  ⟨SymmetrizedTsirelson.unconditionalBasis ℝ 1,
    SymmetrizedTsirelson.isNormalized_unconditionalBasis ℝ 1,
    SymmetrizedTsirelson.isSymmetric_unconditionalBasis ℝ 1⟩

end Tsirelson
