module

public import PaperLib.Analysis.GreedyBasis.Basic
public import PaperLib.Analysis.Asymptotics.WeightDilation.Regularity

/-!
# Weighted Nonlinear and Greedy Approximation Classes

Weighted nonlinear approximation quasi-norms, approximation classes, and continuous embeddings for
semi-normalized Markushevich bases in quasi-normed spaces over `𝕜 ∈ {ℝ, ℂ}`. Quasi-norms and
integrability exponents `q ∈ (0, ∞]` are modeled in `ENNReal` (`ℝ≥0∞`) so divergent series and
unbounded suprema are represented faithfully without finite-codomain junk values.

## Main declarations

- `GreedyBasis.approxClassSemiNorm`, `GreedyBasis.approxClassNorm`, `GreedyBasis.approxClass`,
  `GreedyBasis.HasApproxEmbedding`, `GreedyBasis.HasApproxEquiv`,
  `GreedyBasis.hasApproxEmbedding_iff_subset`,
  `GreedyBasis.not_hasApproxEmbedding_of_ratio_unbounded`
- `GreedyBasis.approxClassSemiNorm_mono`, `GreedyBasis.approxClassNorm_le_of_pointwise`,
  `GreedyBasis.hasApproxEmbedding_of_pointwise`, `GreedyBasis.approxClassSemiNorm_ge_finset_sum`,
  `GreedyBasis.approxClassSemiNorm_eq_finset_sum`,
  `GreedyBasis.ofReal_mul_le_approxClassSemiNorm_top`,
  `GreedyBasis.approxClassSemiNorm_top_eq_finset_sup`
- `GreedyBasis.MarkushevichBasis.approxNorm`, `GreedyBasis.MarkushevichBasis.greedyNorm`,
  `GreedyBasis.MarkushevichBasis.chebyshevGreedyNorm`,
  `GreedyBasis.MarkushevichBasis.partiallyGreedyNorm`,
  `GreedyBasis.MarkushevichBasis.approxClass`, `GreedyBasis.MarkushevichBasis.greedyClass`,
  `GreedyBasis.MarkushevichBasis.chebyshevGreedyClass`,
  `GreedyBasis.MarkushevichBasis.partiallyGreedyClass`,
  and classical power-weight specializations (`classicalApproxNorm`, `classicalGreedyNorm`,
  `classicalChebyshevGreedyNorm`, `classicalPartiallyGreedyNorm`, and corresponding classes)
- `GreedyBasis.MarkushevichBasis.hasApproxEmbedding_greedy_chebyshevGreedy`,
  `GreedyBasis.MarkushevichBasis.hasApproxEmbedding_chebyshevGreedy_approx`,
  `GreedyBasis.MarkushevichBasis.hasApproxEmbedding_greedy_approx`,
  `GreedyBasis.MarkushevichBasis.IsSemiGreedy.hasApproxEquiv_approx_chebyshevGreedy`,
  `GreedyBasis.MarkushevichBasis.IsGreedy.hasApproxEquiv_approx_greedy`,
  `GreedyBasis.MarkushevichBasis.IsPartiallyGreedy.hasApproxEmbedding_partiallyGreedy_greedy`,
  `GreedyBasis.MarkushevichBasis.not_hasApproxEmbedding_greedy_partiallyGreedy`
- `ZeroAtInftyContinuousMap.markushevichBasis_hasApproxEquiv_powerWeight_one_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_hasApproxEquiv_powerWeight_one_top`,
  `ZeroAtInftyContinuousMap.markushevichBasis_not_hasApproxEmbedding_greedy_partiallyGreedy`
-/

public section

open Filter Finset Function Set
open PaperLib
open scoped Topology ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Generic weighted approximation quasi-norms, classes, and embeddings -/

/-- The weighted `q`-approximation semi-quasi-norm of an error sequence `err : ℕ → ℝ` with respect
to a weight `ω : ℕ → ℝ` and exponent `q ∈ (0, ∞]`, taking values in `ℝ≥0∞`. -/
noncomputable def approxClassSemiNorm (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) : ENNReal :=
  if q = ⊤ then
    ⨆ n : ℕ+, ENNReal.ofReal (ω n * err n)
  else
    (∑' n : ℕ+, ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal)) ^ (1 / q.toReal)

theorem approxClassSemiNorm_def (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    approxClassSemiNorm err ω q =
      if q = ⊤ then
        ⨆ n : ℕ+, ENNReal.ofReal (ω n * err n)
      else
        (∑' n : ℕ+, ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal)) ^ (1 / q.toReal) :=
  (rfl)

@[simp, grind =]
theorem approxClassSemiNorm_top (err : ℕ → ℝ) (ω : ℕ → ℝ) :
    approxClassSemiNorm err ω ⊤ = ⨆ n : ℕ+, ENNReal.ofReal (ω n * err n) := by
  simp [approxClassSemiNorm_def]

theorem approxClassSemiNorm_of_ne_top (err : ℕ → ℝ) (ω : ℕ → ℝ) {q : ENNReal} (hq : q ≠ ⊤) :
    approxClassSemiNorm err ω q =
      (∑' n : ℕ+, ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal)) ^ (1 / q.toReal) := by
  simp [approxClassSemiNorm_def, hq]

private lemma ofReal_rpow_div_natCast {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal a ^ r / (n : ENNReal) = ENNReal.ofReal (a ^ r / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg ha hr.le, ENNReal.ofReal_div_of_pos hn_pos,
    ENNReal.ofReal_natCast]

/-- For `0 < q < ⊤` and nonnegative weighted errors `ω n * err n`, the semi-quasi-norm equals the
real-expression `tsum` formula in `ℝ≥0∞`. -/
theorem approxClassSemiNorm_eq_tsum_ofReal {err ω : ℕ → ℝ} {q : ENNReal}
    (hq0 : 0 < q) (hqt : q ≠ ⊤) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n * err n) :
    approxClassSemiNorm err ω q =
      (∑' n : ℕ+, ENNReal.ofReal ((ω n * err n) ^ q.toReal / (n : ℝ))) ^ (1 / q.toReal) := by
  rw [approxClassSemiNorm_of_ne_top err ω hqt]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
  congr 1; exact tsum_congr fun n ↦ ofReal_rpow_div_natCast (hnn n n.pos) hr n.pos

/-- Congruence of `approxClassSemiNorm` on positive indices `n ≥ 1`. -/
theorem approxClassSemiNorm_congr {err₁ err₂ ω₁ ω₂ : ℕ → ℝ} {q : ENNReal}
    (herr : ∀ n : ℕ, 1 ≤ n → err₁ n = err₂ n) (hω : ∀ n : ℕ, 1 ≤ n → ω₁ n = ω₂ n) :
    approxClassSemiNorm err₁ ω₁ q = approxClassSemiNorm err₂ ω₂ q := by
  by_cases hqt : q = ⊤
  · subst hqt; simp only [approxClassSemiNorm_top]
    exact iSup_congr fun n ↦ by rw [hω n n.pos, herr n n.pos]
  · simp only [approxClassSemiNorm_of_ne_top _ _ hqt]
    congr 1; exact tsum_congr fun n ↦ by rw [hω n n.pos, herr n n.pos]

/-- If `err n = 0` for all `n ≥ 1` and `0 < q`, the approximation semi-quasi-norm vanishes. -/
theorem approxClassSemiNorm_eq_zero_of_forall_eq_zero {err ω : ℕ → ℝ} {q : ENNReal}
    (hq : 0 < q) (h0 : ∀ n : ℕ, 1 ≤ n → err n = 0) :
    approxClassSemiNorm err ω q = 0 := by
  by_cases hqt : q = ⊤
  · subst hqt; simp only [approxClassSemiNorm_top]
    exact le_antisymm (iSup_le fun n ↦ by simp [h0 n n.pos]) zero_le
  · rw [approxClassSemiNorm_of_ne_top err ω hqt]
    have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    have hsum : (∑' n : ℕ+, ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal)) = 0 := by
      have hterm : (fun n : ℕ+ ↦ ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal)) =
          fun _ ↦ 0 := by
        ext n
        rw [h0 n n.pos, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr,
          ENNReal.zero_div]
      rw [hterm, tsum_zero]
    rw [hsum, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]

/-- The zero error sequence has zero approximation semi-quasi-norm for every `q > 0`. -/
theorem approxClassSemiNorm_zero (ω : ℕ → ℝ) {q : ENNReal} (hq : 0 < q) :
    approxClassSemiNorm (fun _ ↦ 0) ω q = 0 :=
  approxClassSemiNorm_eq_zero_of_forall_eq_zero hq fun _ _ ↦ rfl

section NormedCarrier

variable {X : Type*} [Norm X]

/-- The full weighted approximation quasi-norm `‖x‖ + approxClassSemiNorm err ω q` in `ℝ≥0∞`. -/
noncomputable def approxClassNorm (x : X) (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) : ENNReal :=
  ENNReal.ofReal ‖x‖ + approxClassSemiNorm err ω q

theorem approxClassNorm_def (x : X) (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    approxClassNorm x err ω q = ENNReal.ofReal ‖x‖ + approxClassSemiNorm err ω q := (rfl)

theorem ofReal_norm_le_approxClassNorm (x : X) (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    ENNReal.ofReal ‖x‖ ≤ approxClassNorm x err ω q := le_self_add

theorem approxClassSemiNorm_le_approxClassNorm (x : X) (err : ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    approxClassSemiNorm err ω q ≤ approxClassNorm x err ω q := le_add_self

/-- The weighted approximation class `{x : X | approxClassNorm x (err x) ω q < ⊤}`. -/
noncomputable def approxClass (err : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) : Set X :=
  {x | approxClassNorm x (err x) ω q < ⊤}

theorem approxClass_def (err : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    approxClass err ω q = {x | approxClassNorm x (err x) ω q < ⊤} := (rfl)

@[simp, grind =] theorem mem_approxClass_iff {x : X} {err : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal} :
    x ∈ approxClass err ω q ↔ approxClassNorm x (err x) ω q < ⊤ := Iff.rfl

/-- Membership in `approxClass` is equivalent to finiteness of the semi-quasi-norm. -/
theorem mem_approxClass_iff_semiNorm_lt_top {x : X} {err : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal} :
    x ∈ approxClass err ω q ↔ approxClassSemiNorm (err x) ω q < ⊤ := by
  rw [mem_approxClass_iff, approxClassNorm_def, ENNReal.add_lt_top]; simp

/-- Continuous embedding `approxClass err₁ ω q ↪ approxClass err₂ ω q`: there exists `C > 0` such
that `‖x‖_{err₂} ≤ C * ‖x‖_{err₁}` for all `x : X`. -/
def HasApproxEmbedding (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : X,
    approxClassNorm x (err₂ x) ω q ≤ ENNReal.ofReal C * approxClassNorm x (err₁ x) ω q

theorem hasApproxEmbedding_def (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEmbedding err₁ err₂ ω q =
      (∃ C : ℝ, 0 < C ∧ ∀ x : X,
        approxClassNorm x (err₂ x) ω q ≤ ENNReal.ofReal C * approxClassNorm x (err₁ x) ω q) :=
  (rfl)

@[simp, grind =] theorem hasApproxEmbedding_iff (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEmbedding err₁ err₂ ω q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : X,
        approxClassNorm x (err₂ x) ω q ≤ ENNReal.ofReal C * approxClassNorm x (err₁ x) ω q :=
  Iff.rfl

/-- A continuous embedding induces set inclusion of approximation classes. -/
theorem HasApproxEmbedding.subset {err₁ err₂ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h : HasApproxEmbedding err₁ err₂ ω q) : approxClass err₁ ω q ⊆ approxClass err₂ ω q := by
  obtain ⟨C, _, hle⟩ := h
  exact fun x hx ↦ lt_of_le_of_lt (hle x) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)

/-- Exact equivalence between the global `ℝ≥0∞` inequality definition of `HasApproxEmbedding` and
the classical subset-plus-bounded-inclusion definition. -/
theorem hasApproxEmbedding_iff_subset (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEmbedding err₁ err₂ ω q ↔
      approxClass err₁ ω q ⊆ approxClass err₂ ω q ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x ∈ approxClass err₁ ω q,
          approxClassNorm x (err₂ x) ω q ≤ ENNReal.ofReal C * approxClassNorm x (err₁ x) ω q := by
  refine ⟨fun h ↦ ⟨h.subset, let ⟨C, hC, hle⟩ := h; ⟨C, hC, fun x _ ↦ hle x⟩⟩, ?_⟩
  rintro ⟨_, C, hC, hle⟩; refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : approxClassNorm x (err₁ x) ω q < ⊤
  · exact hle x hx
  · have htop : approxClassNorm x (err₁ x) ω q = ⊤ := top_le_iff.mp (not_lt.mp hx)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top

theorem HasApproxEmbedding.refl (err : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEmbedding err err ω q := ⟨1, zero_lt_one, fun x ↦ by simp⟩

theorem HasApproxEmbedding.trans {err₁ err₂ err₃ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h₁₂ : HasApproxEmbedding err₁ err₂ ω q) (h₂₃ : HasApproxEmbedding err₂ err₃ ω q) :
    HasApproxEmbedding err₁ err₃ ω q := by
  obtain ⟨C₁, hC₁, hle₁⟩ := h₁₂; obtain ⟨C₂, hC₂, hle₂⟩ := h₂₃
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun x ↦ ?_⟩
  calc approxClassNorm x (err₃ x) ω q
      ≤ ENNReal.ofReal C₂ * approxClassNorm x (err₂ x) ω q := hle₂ x
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * approxClassNorm x (err₁ x) ω q) :=
        mul_le_mul_right (hle₁ x) _
    _ = ENNReal.ofReal (C₂ * C₁) * approxClassNorm x (err₁ x) ω q := by
        rw [← mul_assoc, ENNReal.ofReal_mul hC₂.le]

/-- Criterion for refuting a continuous embedding by exhibiting vectors with unbounded norm
ratio. -/
theorem not_hasApproxEmbedding_of_ratio_unbounded {err₁ err₂ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h : ∀ M : ℝ, 0 < M → ∃ x : X,
      ENNReal.ofReal M * approxClassNorm x (err₁ x) ω q < approxClassNorm x (err₂ x) ω q) :
    ¬ HasApproxEmbedding err₁ err₂ ω q := by
  rintro ⟨C, hC, hle⟩; obtain ⟨x, hlt⟩ := h C hC; exact not_lt_of_ge (hle x) hlt

/-- Equivalence of two weighted approximation classes (`HasApproxEmbedding` in both directions). -/
def HasApproxEquiv (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) : Prop :=
  HasApproxEmbedding err₁ err₂ ω q ∧ HasApproxEmbedding err₂ err₁ ω q

theorem hasApproxEquiv_def (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEquiv err₁ err₂ ω q =
      (HasApproxEmbedding err₁ err₂ ω q ∧ HasApproxEmbedding err₂ err₁ ω q) := (rfl)

@[simp, grind =] theorem hasApproxEquiv_iff (err₁ err₂ : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEquiv err₁ err₂ ω q ↔
      HasApproxEmbedding err₁ err₂ ω q ∧ HasApproxEmbedding err₂ err₁ ω q := Iff.rfl

theorem HasApproxEquiv.refl (err : X → ℕ → ℝ) (ω : ℕ → ℝ) (q : ENNReal) :
    HasApproxEquiv err err ω q := ⟨HasApproxEmbedding.refl err ω q, HasApproxEmbedding.refl err ω q⟩

theorem HasApproxEquiv.symm {err₁ err₂ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h : HasApproxEquiv err₁ err₂ ω q) : HasApproxEquiv err₂ err₁ ω q := ⟨h.2, h.1⟩

theorem HasApproxEquiv.trans {err₁ err₂ err₃ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h₁₂ : HasApproxEquiv err₁ err₂ ω q) (h₂₃ : HasApproxEquiv err₂ err₃ ω q) :
    HasApproxEquiv err₁ err₃ ω q := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

theorem HasApproxEquiv.set_eq {err₁ err₂ : X → ℕ → ℝ} {ω : ℕ → ℝ} {q : ENNReal}
    (h : HasApproxEquiv err₁ err₂ ω q) : approxClass err₁ ω q = approxClass err₂ ω q :=
  Subset.antisymm h.1.subset h.2.subset

end NormedCarrier

/-! ### Section 2: Monotonicity, comparison, and finite-sum evaluation lemmas -/

/-- Monotonicity and positive homogeneity of `approxClassSemiNorm` under pointwise domination
`e₁ n ≤ C * e₂ n` for `n ≥ 1`. -/
theorem approxClassSemiNorm_mono {e₁ e₂ ω : ℕ → ℝ} {C : ℝ} {q : ENNReal}
    (hq : 0 < q) (hC : 0 ≤ C) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n)
    (hle : ∀ n : ℕ, 1 ≤ n → e₁ n ≤ C * e₂ n) :
    approxClassSemiNorm e₁ ω q ≤ ENNReal.ofReal C * approxClassSemiNorm e₂ ω q := by
  have hpoint : ∀ n : ℕ+,
      ENNReal.ofReal (ω n * e₁ n) ≤ ENNReal.ofReal C * ENNReal.ofReal (ω n * e₂ n) := fun n ↦ by
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ω n * e₁ n ≤ ω n * (C * e₂ n) := mul_le_mul_of_nonneg_left (hle n n.pos) (hω n n.pos)
      _ = C * (ω n * e₂ n) := by ring
  by_cases hqt : q = ⊤
  · subst hqt; simp only [approxClassSemiNorm_top]
    exact iSup_le fun n ↦ (hpoint n).trans
      (mul_le_mul_right (le_iSup (fun k : ℕ+ ↦ ENNReal.ofReal (ω k * e₂ k)) n) _)
  · rw [approxClassSemiNorm_of_ne_top e₁ ω hqt, approxClassSemiNorm_of_ne_top e₂ ω hqt]
    have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    have hsum :
        (∑' n : ℕ+, ENNReal.ofReal (ω n * e₁ n) ^ q.toReal / (n : ENNReal)) ≤
          ENNReal.ofReal C ^ q.toReal *
            ∑' n : ℕ+, ENNReal.ofReal (ω n * e₂ n) ^ q.toReal / (n : ENNReal) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      rw [← mul_div_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (hpoint n) hr.le) _
    calc (∑' n : ℕ+, ENNReal.ofReal (ω n * e₁ n) ^ q.toReal / (n : ENNReal)) ^ (1 / q.toReal)
        ≤ (ENNReal.ofReal C ^ q.toReal *
            ∑' n : ℕ+, ENNReal.ofReal (ω n * e₂ n) ^ q.toReal / (n : ENNReal)) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hsum (one_div_pos.mpr hr).le
      _ = (ENNReal.ofReal C ^ q.toReal) ^ (1 / q.toReal) *
            (∑' n : ℕ+, ENNReal.ofReal (ω n * e₂ n) ^ q.toReal / (n : ENNReal)) ^
              (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr).le
      _ = ENNReal.ofReal C *
            (∑' n : ℕ+, ENNReal.ofReal (ω n * e₂ n) ^ q.toReal / (n : ENNReal)) ^
              (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Pointwise comparison `e₁ n ≤ C * e₂ n` with `1 ≤ C` lifts to the full approximation
quasi-norm. -/
theorem approxClassNorm_le_of_pointwise {X : Type*} [Norm X] (x : X) {e₁ e₂ ω : ℕ → ℝ} {C : ℝ}
    {q : ENNReal} (hq : 0 < q) (hC : 1 ≤ C) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n)
    (hle : ∀ n : ℕ, 1 ≤ n → e₁ n ≤ C * e₂ n) :
    approxClassNorm x e₁ ω q ≤ ENNReal.ofReal C * approxClassNorm x e₂ ω q := by
  have hC1 : (1 : ENNReal) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC
  rw [approxClassNorm_def, approxClassNorm_def, mul_add]
  refine add_le_add ?_ (approxClassSemiNorm_mono hq (zero_le_one.trans hC) hω hle)
  calc ENNReal.ofReal ‖x‖ = 1 * ENNReal.ofReal ‖x‖ := (one_mul _).symm
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖x‖ := mul_le_mul_left hC1 _

/-- Pointwise domination `err₂ x n ≤ C * err₁ x n` (for nonnegative `err₁`) yields a continuous
embedding `HasApproxEmbedding err₁ err₂ ω q`. -/
theorem hasApproxEmbedding_of_pointwise {X : Type*} [Norm X] {err₁ err₂ : X → ℕ → ℝ} {ω : ℕ → ℝ}
    {C : ℝ} {q : ENNReal} (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n)
    (hnn₁ : ∀ (x : X) (n : ℕ), 1 ≤ n → 0 ≤ err₁ x n)
    (hle : ∀ (x : X) (n : ℕ), 1 ≤ n → err₂ x n ≤ C * err₁ x n) :
    HasApproxEmbedding err₁ err₂ ω q := by
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x ↦ ?_⟩
  refine approxClassNorm_le_of_pointwise x hq (le_max_right C 1) hω fun n hn ↦ ?_
  exact (hle x n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hnn₁ x n hn))

private def pnatIcc (N : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 N).attach.map
    ⟨fun x : {n // n ∈ Finset.Icc 1 N} ↦ (⟨x.1, (Finset.mem_Icc.mp x.2).1⟩ : ℕ+),
     fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩

private lemma mem_pnatIcc {N : ℕ} {k : ℕ+} : k ∈ pnatIcc N ↔ (k : ℕ) ≤ N := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨n, hn⟩, hkn⟩; have h1 : n = k := congrArg PNat.val hkn
    exact h1 ▸ (Finset.mem_Icc.mp hn).2
  · intro hkN; exact ⟨⟨k, Finset.mem_Icc.mpr ⟨k.pos, hkN⟩⟩, rfl⟩

private lemma sum_pnatIcc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ pnatIcc N, f k = ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [pnatIcc, Finset.sum_map]
  exact Finset.sum_attach (Finset.Icc 1 N) f

/-- Lower bound for `approxClassSemiNorm` (`0 < q < ⊤`) by any initial finite sum `1 ≤ n ≤ N`. -/
theorem approxClassSemiNorm_ge_finset_sum {err ω : ℕ → ℝ} {q : ENNReal}
    (hq0 : 0 < q) (hqt : q ≠ ⊤) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n)
    (herr : ∀ n : ℕ, 1 ≤ n → 0 ≤ err n) (N : ℕ) :
    ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 N, (ω n * err n) ^ q.toReal / (n : ℝ)) ^ (1 / q.toReal)) ≤
      approxClassSemiNorm err ω q := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
  have hterm_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (ω n * err n) ^ q.toReal / (n : ℝ) := fun n hn ↦
    div_nonneg (Real.rpow_nonneg (mul_nonneg (hω n (Finset.mem_Icc.mp hn).1)
      (herr n (Finset.mem_Icc.mp hn).1)) _) (Nat.cast_nonneg n)
  rw [approxClassSemiNorm_of_ne_top err ω hqt,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg hterm_nn) (one_div_pos.mpr hr).le]
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hr).le
  rw [ENNReal.ofReal_sum_of_nonneg hterm_nn]
  have hcongr :
      ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal ((ω n * err n) ^ q.toReal / (n : ℝ)) =
        ∑ k ∈ pnatIcc N, ENNReal.ofReal (ω k * err k) ^ q.toReal / (k : ENNReal) := by
    rw [sum_pnatIcc N (fun n ↦ ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact (ofReal_rpow_div_natCast (mul_nonneg (hω n hn1) (herr n hn1)) hr hn1).symm
  rw [hcongr]
  exact sum_le_tsum (pnatIcc N)

/-- Exact finite-sum evaluation of `approxClassSemiNorm` (`0 < q < ⊤`) when `err n = 0` for all
`n > N`. -/
theorem approxClassSemiNorm_eq_finset_sum {err ω : ℕ → ℝ} {q : ENNReal}
    (hq0 : 0 < q) (hqt : q ≠ ⊤) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n)
    (herr : ∀ n : ℕ, 1 ≤ n → 0 ≤ err n) {N : ℕ} (hzero : ∀ n : ℕ, N < n → err n = 0) :
    approxClassSemiNorm err ω q =
      ENNReal.ofReal
        ((∑ n ∈ Finset.Icc 1 N, (ω n * err n) ^ q.toReal / (n : ℝ)) ^ (1 / q.toReal)) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
  have hterm_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (ω n * err n) ^ q.toReal / (n : ℝ) := fun n hn ↦
    div_nonneg (Real.rpow_nonneg (mul_nonneg (hω n (Finset.mem_Icc.mp hn).1)
      (herr n (Finset.mem_Icc.mp hn).1)) _) (Nat.cast_nonneg n)
  rw [approxClassSemiNorm_of_ne_top err ω hqt,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg hterm_nn) (one_div_pos.mpr hr).le]
  congr 1
  rw [tsum_eq_sum (s := pnatIcc N)]
  · rw [ENNReal.ofReal_sum_of_nonneg hterm_nn,
      sum_pnatIcc N (fun n ↦ ENNReal.ofReal (ω n * err n) ^ q.toReal / (n : ENNReal))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact ofReal_rpow_div_natCast (mul_nonneg (hω n hn1) (herr n hn1)) hr hn1
  · intro k hk
    have hgt : N < (k : ℕ) := Nat.lt_of_not_ge (mt mem_pnatIcc.mpr hk)
    rw [hzero k hgt, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr, ENNReal.zero_div]

/-- Lower bound for `approxClassSemiNorm err ω ⊤` at any positive index `n ≥ 1`. -/
theorem ofReal_mul_le_approxClassSemiNorm_top (err ω : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (ω n * err n) ≤ approxClassSemiNorm err ω ⊤ := by
  rw [approxClassSemiNorm_top]
  exact le_iSup (fun k : ℕ+ ↦ ENNReal.ofReal (ω k * err k)) ⟨n, hn⟩

/-- Upper-bound characterization of `approxClassSemiNorm err ω ⊤`. -/
theorem approxClassSemiNorm_top_le_iff {err ω : ℕ → ℝ} {c : ENNReal} :
    approxClassSemiNorm err ω ⊤ ≤ c ↔ ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (ω n * err n) ≤ c := by
  rw [approxClassSemiNorm_top, iSup_le_iff]
  exact ⟨fun h n hn ↦ h ⟨n, hn⟩, fun h k ↦ h k k.pos⟩

/-- Exact finite-supremum evaluation of `approxClassSemiNorm err ω ⊤` when `err n = 0` for all
`n > N`. -/
theorem approxClassSemiNorm_top_eq_finset_sup {err ω : ℕ → ℝ} {N : ℕ}
    (hzero : ∀ n : ℕ, N < n → err n = 0) :
    approxClassSemiNorm err ω ⊤ = (Finset.Icc 1 N).sup (fun n ↦ ENNReal.ofReal (ω n * err n)) := by
  refine le_antisymm ?_ (Finset.sup_le fun n hn ↦
    ofReal_mul_le_approxClassSemiNorm_top err ω (Finset.mem_Icc.mp hn).1)
  rw [approxClassSemiNorm_top_le_iff]
  intro n hn
  by_cases hnN : n ≤ N
  · exact Finset.le_sup (f := fun k ↦ ENNReal.ofReal (ω k * err k)) (Finset.mem_Icc.mpr ⟨hn, hnN⟩)
  · rw [hzero n (Nat.lt_of_not_ge hnN), mul_zero, ENNReal.ofReal_zero]; exact zero_le

/-! ### Section 3: Canonical weighted and classical approximation classes on a Markushevich basis -/

namespace MarkushevichBasis

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-- The weighted nonlinear approximation quasi-norm `‖x‖_{\mathcal{A}_q^\omega}`. -/
noncomputable def approxNorm (ω : ℕ → ℝ) (q : ENNReal) (x : X) : ENNReal :=
  approxClassNorm x (fun n ↦ b.sigmaError n x) ω q

theorem approxNorm_def (ω : ℕ → ℝ) (q : ENNReal) (x : X) :
    b.approxNorm ω q x = approxClassNorm x (fun n ↦ b.sigmaError n x) ω q := (rfl)

/-- The weighted greedy approximation quasi-norm `‖x‖_{\mathcal{G}_q^\omega}`. -/
noncomputable def greedyNorm (ω : ℕ → ℝ) (q : ENNReal) (x : X) : ENNReal :=
  approxClassNorm x (fun n ↦ b.gammaError n x) ω q

theorem greedyNorm_def (ω : ℕ → ℝ) (q : ENNReal) (x : X) :
    b.greedyNorm ω q x = approxClassNorm x (fun n ↦ b.gammaError n x) ω q := (rfl)

/-- The weighted Chebyshev-greedy approximation quasi-norm `‖x‖_{\mathcal{CG}_q^\omega}`. -/
noncomputable def chebyshevGreedyNorm (ω : ℕ → ℝ) (q : ENNReal) (x : X) : ENNReal :=
  approxClassNorm x (fun n ↦ b.thetaError n x) ω q

theorem chebyshevGreedyNorm_def (ω : ℕ → ℝ) (q : ENNReal) (x : X) :
    b.chebyshevGreedyNorm ω q x = approxClassNorm x (fun n ↦ b.thetaError n x) ω q := (rfl)

/-- The weighted partially greedy approximation quasi-norm `‖x‖_{\mathcal{PG}_q^\omega}`. -/
noncomputable def partiallyGreedyNorm (ω : ℕ → ℝ) (q : ENNReal) (x : X) : ENNReal :=
  approxClassNorm x (fun n ↦ b.betaError n x) ω q

theorem partiallyGreedyNorm_def (ω : ℕ → ℝ) (q : ENNReal) (x : X) :
    b.partiallyGreedyNorm ω q x = approxClassNorm x (fun n ↦ b.betaError n x) ω q := (rfl)

/-- The weighted nonlinear approximation class `\mathcal{A}_q^\omega`. -/
noncomputable def approxClass (ω : ℕ → ℝ) (q : ENNReal) : Set X :=
  GreedyBasis.approxClass (fun x n ↦ b.sigmaError n x) ω q

theorem approxClass_def (ω : ℕ → ℝ) (q : ENNReal) :
    b.approxClass ω q = GreedyBasis.approxClass (fun x n ↦ b.sigmaError n x) ω q := (rfl)

@[simp, grind =] theorem mem_approxClass_iff {ω : ℕ → ℝ} {q : ENNReal} {x : X} :
    x ∈ b.approxClass ω q ↔ b.approxNorm ω q x < ⊤ := Iff.rfl

/-- The weighted greedy approximation class `\mathcal{G}_q^\omega`. -/
noncomputable def greedyClass (ω : ℕ → ℝ) (q : ENNReal) : Set X :=
  GreedyBasis.approxClass (fun x n ↦ b.gammaError n x) ω q

theorem greedyClass_def (ω : ℕ → ℝ) (q : ENNReal) :
    b.greedyClass ω q = GreedyBasis.approxClass (fun x n ↦ b.gammaError n x) ω q := (rfl)

@[simp, grind =] theorem mem_greedyClass_iff {ω : ℕ → ℝ} {q : ENNReal} {x : X} :
    x ∈ b.greedyClass ω q ↔ b.greedyNorm ω q x < ⊤ := Iff.rfl

/-- The weighted Chebyshev-greedy approximation class `\mathcal{CG}_q^\omega`. -/
noncomputable def chebyshevGreedyClass (ω : ℕ → ℝ) (q : ENNReal) : Set X :=
  GreedyBasis.approxClass (fun x n ↦ b.thetaError n x) ω q

theorem chebyshevGreedyClass_def (ω : ℕ → ℝ) (q : ENNReal) :
    b.chebyshevGreedyClass ω q = GreedyBasis.approxClass (fun x n ↦ b.thetaError n x) ω q := (rfl)

@[simp, grind =] theorem mem_chebyshevGreedyClass_iff {ω : ℕ → ℝ} {q : ENNReal} {x : X} :
    x ∈ b.chebyshevGreedyClass ω q ↔ b.chebyshevGreedyNorm ω q x < ⊤ := Iff.rfl

/-- The weighted partially greedy approximation class `\mathcal{PG}_q^\omega`. -/
noncomputable def partiallyGreedyClass (ω : ℕ → ℝ) (q : ENNReal) : Set X :=
  GreedyBasis.approxClass (fun x n ↦ b.betaError n x) ω q

theorem partiallyGreedyClass_def (ω : ℕ → ℝ) (q : ENNReal) :
    b.partiallyGreedyClass ω q = GreedyBasis.approxClass (fun x n ↦ b.betaError n x) ω q := (rfl)

@[simp, grind =] theorem mem_partiallyGreedyClass_iff {ω : ℕ → ℝ} {q : ENNReal} {x : X} :
    x ∈ b.partiallyGreedyClass ω q ↔ b.partiallyGreedyNorm ω q x < ⊤ := Iff.rfl

/-- Classical nonlinear approximation quasi-norm `‖x‖_{\mathcal{A}_q^\alpha}` for `n ↦ n ^ α`. -/
noncomputable def classicalApproxNorm (α : ℝ) (q : ENNReal) (x : X) : ENNReal :=
  b.approxNorm (WeightDilation.powerWeight α) q x

@[simp, grind =] theorem classicalApproxNorm_eq (α : ℝ) (q : ENNReal) (x : X) :
    b.classicalApproxNorm α q x = b.approxNorm (WeightDilation.powerWeight α) q x := (rfl)

/-- Classical greedy approximation quasi-norm `‖x‖_{\mathcal{G}_q^\alpha}` for `n ↦ n ^ α`. -/
noncomputable def classicalGreedyNorm (α : ℝ) (q : ENNReal) (x : X) : ENNReal :=
  b.greedyNorm (WeightDilation.powerWeight α) q x

@[simp, grind =] theorem classicalGreedyNorm_eq (α : ℝ) (q : ENNReal) (x : X) :
    b.classicalGreedyNorm α q x = b.greedyNorm (WeightDilation.powerWeight α) q x := (rfl)

/-- Classical Chebyshev-greedy approximation quasi-norm `‖x‖_{\mathcal{CG}_q^\alpha}`. -/
noncomputable def classicalChebyshevGreedyNorm (α : ℝ) (q : ENNReal) (x : X) : ENNReal :=
  b.chebyshevGreedyNorm (WeightDilation.powerWeight α) q x

@[simp, grind =] theorem classicalChebyshevGreedyNorm_eq (α : ℝ) (q : ENNReal) (x : X) :
    b.classicalChebyshevGreedyNorm α q x =
      b.chebyshevGreedyNorm (WeightDilation.powerWeight α) q x := (rfl)

/-- Classical partially greedy approximation quasi-norm `‖x‖_{\mathcal{PG}_q^\alpha}`. -/
noncomputable def classicalPartiallyGreedyNorm (α : ℝ) (q : ENNReal) (x : X) : ENNReal :=
  b.partiallyGreedyNorm (WeightDilation.powerWeight α) q x

@[simp, grind =] theorem classicalPartiallyGreedyNorm_eq (α : ℝ) (q : ENNReal) (x : X) :
    b.classicalPartiallyGreedyNorm α q x =
      b.partiallyGreedyNorm (WeightDilation.powerWeight α) q x := (rfl)

/-- Classical nonlinear approximation class `\mathcal{A}_q^\alpha` for `n ↦ n ^ α`. -/
noncomputable def classicalApproxClass (α : ℝ) (q : ENNReal) : Set X :=
  b.approxClass (WeightDilation.powerWeight α) q

@[simp, grind =] theorem classicalApproxClass_eq (α : ℝ) (q : ENNReal) :
    b.classicalApproxClass α q = b.approxClass (WeightDilation.powerWeight α) q := (rfl)

/-- Classical greedy approximation class `\mathcal{G}_q^\alpha` for `n ↦ n ^ α`. -/
noncomputable def classicalGreedyClass (α : ℝ) (q : ENNReal) : Set X :=
  b.greedyClass (WeightDilation.powerWeight α) q

@[simp, grind =] theorem classicalGreedyClass_eq (α : ℝ) (q : ENNReal) :
    b.classicalGreedyClass α q = b.greedyClass (WeightDilation.powerWeight α) q := (rfl)

/-- Classical Chebyshev-greedy approximation class `\mathcal{CG}_q^\alpha` for `n ↦ n ^ α`. -/
noncomputable def classicalChebyshevGreedyClass (α : ℝ) (q : ENNReal) : Set X :=
  b.chebyshevGreedyClass (WeightDilation.powerWeight α) q

@[simp, grind =] theorem classicalChebyshevGreedyClass_eq (α : ℝ) (q : ENNReal) :
    b.classicalChebyshevGreedyClass α q =
      b.chebyshevGreedyClass (WeightDilation.powerWeight α) q := (rfl)

/-- Classical partially greedy approximation class `\mathcal{PG}_q^\alpha` for `n ↦ n ^ α`. -/
noncomputable def classicalPartiallyGreedyClass (α : ℝ) (q : ENNReal) : Set X :=
  b.partiallyGreedyClass (WeightDilation.powerWeight α) q

@[simp, grind =] theorem classicalPartiallyGreedyClass_eq (α : ℝ) (q : ENNReal) :
    b.classicalPartiallyGreedyClass α q =
      b.partiallyGreedyClass (WeightDilation.powerWeight α) q := (rfl)

/-! ### Section 4: Universal embeddings, direct implications, and non-embedding remark -/

theorem thetaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.thetaError m x :=
  (b.sigmaError_nonneg hX m x).trans (b.sigmaError_le_thetaError hX m x)

theorem gammaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.gammaError m x :=
  (b.thetaError_nonneg hX m x).trans (b.thetaError_le_gammaError hX m x)

theorem betaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.betaError m x := by
  rw [betaError_def]; exact hX.norm_nonneg _

/-- Pointwise quasi-norm inequality `‖x‖_{\mathcal{A}_q^\omega} ≤ ‖x‖_{\mathcal{CG}_q^\omega}`. -/
theorem approxNorm_le_chebyshevGreedyNorm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ω : ℕ → ℝ} {q : ENNReal} (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) (x : X) :
    b.approxNorm ω q x ≤ b.chebyshevGreedyNorm ω q x := by
  have h := approxClassNorm_le_of_pointwise x hq le_rfl hω
    (fun n _ ↦ by simpa only [one_mul] using b.sigmaError_le_thetaError hX n x)
  simpa [approxNorm_def, chebyshevGreedyNorm_def] using h

/-- Pointwise quasi-norm inequality `‖x‖_{\mathcal{CG}_q^\omega} ≤ ‖x‖_{\mathcal{G}_q^\omega}`. -/
theorem chebyshevGreedyNorm_le_greedyNorm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ω : ℕ → ℝ} {q : ENNReal} (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) (x : X) :
    b.chebyshevGreedyNorm ω q x ≤ b.greedyNorm ω q x := by
  have h := approxClassNorm_le_of_pointwise x hq le_rfl hω
    (fun n _ ↦ by simpa only [one_mul] using b.thetaError_le_gammaError hX n x)
  simpa [chebyshevGreedyNorm_def, greedyNorm_def] using h

/-- Universal continuous embedding `\mathcal{G}_q^\omega ↪ \mathcal{CG}_q^\omega`. -/
theorem hasApproxEmbedding_greedy_chebyshevGreedy {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {ω : ℕ → ℝ} {q : ENNReal}
    (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEmbedding (fun x n ↦ b.gammaError n x) (fun x n ↦ b.thetaError n x) ω q :=
  hasApproxEmbedding_of_pointwise (C := 1) hq hω (fun x n _ ↦ b.gammaError_nonneg hX n x)
    (fun x n _ ↦ by simpa only [one_mul] using b.thetaError_le_gammaError hX n x)

/-- Universal continuous embedding `\mathcal{CG}_q^\omega ↪ \mathcal{A}_q^\omega`. -/
theorem hasApproxEmbedding_chebyshevGreedy_approx {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {ω : ℕ → ℝ} {q : ENNReal}
    (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEmbedding (fun x n ↦ b.thetaError n x) (fun x n ↦ b.sigmaError n x) ω q :=
  hasApproxEmbedding_of_pointwise (C := 1) hq hω (fun x n _ ↦ b.thetaError_nonneg hX n x)
    (fun x n _ ↦ by simpa only [one_mul] using b.sigmaError_le_thetaError hX n x)

/-- Universal continuous embedding `\mathcal{G}_q^\omega ↪ \mathcal{A}_q^\omega`. -/
theorem hasApproxEmbedding_greedy_approx {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ω : ℕ → ℝ} {q : ENNReal} (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEmbedding (fun x n ↦ b.gammaError n x) (fun x n ↦ b.sigmaError n x) ω q :=
  (b.hasApproxEmbedding_greedy_chebyshevGreedy hX hq hω).trans
    (b.hasApproxEmbedding_chebyshevGreedy_approx hX hq hω)

/-- If a Markushevich basis is semi-greedy, then `\mathcal{A}_q^\omega ≈ \mathcal{CG}_q^\omega`
for every `q ∈ (0, ∞]` and every nonnegative weight `ω`. -/
theorem IsSemiGreedy.hasApproxEquiv_approx_chebyshevGreedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hsg : b.IsSemiGreedy) {ω : ℕ → ℝ} {q : ENNReal}
    (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEquiv (fun x n ↦ b.sigmaError n x) (fun x n ↦ b.thetaError n x) ω q := by
  obtain ⟨C, hCw⟩ := b.isSemiGreedy_iff.mp hsg
  obtain ⟨_, hbound⟩ := (b.isSemiGreedyWith_iff C).mp hCw
  exact ⟨hasApproxEmbedding_of_pointwise hq hω (fun x n _ ↦ b.sigmaError_nonneg hX n x)
    (fun x n _ ↦ hbound n x), b.hasApproxEmbedding_chebyshevGreedy_approx hX hq hω⟩

/-- If a Markushevich basis is greedy, then `\mathcal{A}_q^\omega ≈ \mathcal{G}_q^\omega`
for every `q ∈ (0, ∞]` and every nonnegative weight `ω`. -/
theorem IsGreedy.hasApproxEquiv_approx_greedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hg : b.IsGreedy) {ω : ℕ → ℝ} {q : ENNReal}
    (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEquiv (fun x n ↦ b.sigmaError n x) (fun x n ↦ b.gammaError n x) ω q := by
  obtain ⟨C, hCw⟩ := b.isGreedy_iff.mp hg
  obtain ⟨_, hbound⟩ := (b.isGreedyWith_iff C).mp hCw
  exact ⟨hasApproxEmbedding_of_pointwise hq hω (fun x n _ ↦ b.sigmaError_nonneg hX n x)
    (fun x n _ ↦ hbound n x), b.hasApproxEmbedding_greedy_approx hX hq hω⟩

/-- If a Markushevich basis is partially greedy, then `\mathcal{PG}_q^\omega ↪ \mathcal{G}_q^\omega`
for every `q ∈ (0, ∞]` and every nonnegative weight `ω`. -/
theorem IsPartiallyGreedy.hasApproxEmbedding_partiallyGreedy_greedy {b : MarkushevichBasis 𝕜 X}
    {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hpg : b.IsPartiallyGreedy)
    {ω : ℕ → ℝ} {q : ENNReal} (hq : 0 < q) (hω : ∀ n : ℕ, 1 ≤ n → 0 ≤ ω n) :
    HasApproxEmbedding (fun x n ↦ b.betaError n x) (fun x n ↦ b.gammaError n x) ω q := by
  obtain ⟨C, hCw⟩ := b.isPartiallyGreedy_iff.mp hpg
  obtain ⟨_, hbound⟩ := (b.isPartiallyGreedyWith_iff C).mp hCw
  exact hasApproxEmbedding_of_pointwise hq hω (fun x n _ ↦ b.betaError_nonneg hX n x)
    (fun x n _ ↦ hbound n x)

/-- Coordinate projection onto a finite set containing `m` fixes the basis vector `b m`. -/
theorem proj_basis_of_mem {A : Finset ℕ} {m : ℕ} (hm : m ∈ A) : b.proj A (b m) = b m := by
  classical
  rw [proj_def]
  have hterm : ∀ k ∈ A, b.coord k (b m) • b k = if k = m then b m else 0 := fun k _ ↦ by
    rw [b.biorthogonal]; split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' A m (fun _ ↦ b m), ite_eq_left hm]

/-- Every basis vector has zero `n`-th greedy error for all `n ≥ 1`. -/
theorem gammaError_basis_eq_zero {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : b.gammaError n (b m) = 0 := by
  obtain ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX n (b m)
  refine le_antisymm ?_ (b.gammaError_nonneg hX n (b m))
  rw [gammaError_def]
  refine csSup_le ⟨‖b m - b.proj A₀ (b m)‖, A₀, hA₀c, hA₀g, rfl⟩ ?_
  rintro _ ⟨A, hAc, hAg, rfl⟩
  have hmA : m ∈ A := by
    by_contra hm_not
    obtain ⟨k, hkA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hne_km : k ≠ m := fun h ↦ hm_not (h ▸ hkA)
    have hle := (b.isGreedySet_iff (b m) A).mp hAg k hkA m hm_not
    rw [b.biorthogonal_self, b.biorthogonal_ne hne_km, norm_one, norm_zero] at hle
    linarith
  rw [b.proj_basis_of_mem hmA, sub_self, hX.norm_zero]

/-- On every basis vector `b m`, the weighted greedy quasi-norm equals `ENNReal.ofReal ‖b m‖`. -/
theorem greedyNorm_basis {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (ω : ℕ → ℝ) {q : ENNReal} (hq : 0 < q) (m : ℕ) :
    b.greedyNorm ω q (b m) = ENNReal.ofReal ‖b m‖ := by
  rw [greedyNorm_def, approxClassNorm_def,
    approxClassSemiNorm_eq_zero_of_forall_eq_zero hq
      (fun n hn ↦ b.gammaError_basis_eq_zero hX hn m),
    add_zero]

/-- Partial sums `S_n(b m)` vanish whenever `n ≤ m`. -/
theorem partialSum_basis_eq_zero {n m : ℕ} (hnm : n ≤ m) : b.partialSum n (b m) = 0 := by
  rw [partialSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hne : k ≠ m := by have := Finset.mem_range.mp hk; omega
  rw [b.biorthogonal_ne hne, zero_smul]

/-- Partial-sum error `β_n(b m)` equals `‖b m‖` whenever `n ≤ m`. -/
theorem betaError_basis_of_le {n m : ℕ} (hnm : n ≤ m) : b.betaError n (b m) = ‖b m‖ := by
  rw [betaError_def, b.partialSum_basis_eq_zero hnm, sub_zero]

/-- For every Markushevich basis in any quasi-normed space, every weight `ω`, and every
`q ∈ (0, ∞]`, the greedy class `\mathcal{G}_q^\omega` never embeds continuously into the partially
greedy class `\mathcal{PG}_q^\omega`. -/
theorem not_hasApproxEmbedding_greedy_partiallyGreedy {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {ω : ℕ → ℝ} (hω : WeightDilation.IsWeight ω)
    {q : ENNReal} (hq : 0 < q) :
    ¬ HasApproxEmbedding (fun x n ↦ b.gammaError n x) (fun x n ↦ b.betaError n x) ω q := by
  refine not_hasApproxEmbedding_of_ratio_unbounded fun M hM ↦ ?_
  by_cases hqt : q = ⊤
  · subst hqt
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hω.tendsto_atTop (M + 1)
    let m : ℕ := max N 1
    have hm1 : 1 ≤ m := le_max_right N 1
    have hM_lt : M < ω m := lt_of_lt_of_le (by linarith) (hN m (le_max_left N 1))
    have hbm_ne : ENNReal.ofReal ‖b m‖ ≠ 0 := (ENNReal.ofReal_pos.mpr (b.norm_basis_pos m)).ne'
    refine ⟨b m, ?_⟩
    have hgn : approxClassNorm (b m) (fun n ↦ b.gammaError n (b m)) ω ⊤ = ENNReal.ofReal ‖b m‖ :=
      b.greedyNorm_basis hX ω hq m
    rw [hgn]
    calc ENNReal.ofReal M * ENNReal.ofReal ‖b m‖
        < ENNReal.ofReal (ω m) * ENNReal.ofReal ‖b m‖ :=
          ENNReal.mul_lt_mul_left hbm_ne ENNReal.ofReal_ne_top
            ((ENNReal.ofReal_lt_ofReal_iff (hω.pos hm1)).mpr hM_lt)
      _ = ENNReal.ofReal (ω m * b.betaError m (b m)) := by
          rw [b.betaError_basis_of_le le_rfl, ENNReal.ofReal_mul (hω.nonneg hm1)]
      _ ≤ approxClassSemiNorm (fun n ↦ b.betaError n (b m)) ω ⊤ :=
          ofReal_mul_le_approxClassSemiNorm_top (fun n ↦ b.betaError n (b m)) ω hm1
      _ ≤ approxClassNorm (b m) (fun n ↦ b.betaError n (b m)) ω ⊤ :=
          approxClassSemiNorm_le_approxClassNorm _ _ ω ⊤
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    have htend :
        Tendsto (fun m : ℕ ↦
            (WeightDilation.summingWeight (fun n ↦ (ω n) ^ q.toReal) m) ^ (1 / q.toReal))
          atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hr)).comp (hω.rpow hr).summingWeight.tendsto_atTop
    obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp htend (M + 1)
    let m' : ℕ := max m 1
    let S : ℝ := (WeightDilation.summingWeight (fun n ↦ (ω n) ^ q.toReal) m') ^ (1 / q.toReal)
    have hS_gt : M < S := lt_of_lt_of_le (by linarith) (hm m' (le_max_left m 1))
    have hS_pos : 0 < S := lt_trans hM hS_gt
    have hbm_pos : 0 < ‖b m'‖ := b.norm_basis_pos m'
    have hbm_ne : ENNReal.ofReal ‖b m'‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hbm_pos).ne'
    refine ⟨b m', ?_⟩
    have hgn : approxClassNorm (b m') (fun n ↦ b.gammaError n (b m')) ω q = ENNReal.ofReal ‖b m'‖ :=
      b.greedyNorm_basis hX ω hq m'
    rw [hgn]
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 m', (ω n * b.betaError n (b m')) ^ q.toReal / (n : ℝ) =
          WeightDilation.summingWeight (fun n ↦ (ω n) ^ q.toReal) m' * ‖b m'‖ ^ q.toReal := by
      rw [WeightDilation.summingWeight_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [b.betaError_basis_of_le (Finset.mem_Icc.mp hn).2,
        Real.mul_rpow (hω.nonneg (Finset.mem_Icc.mp hn).1) hbm_pos.le, div_mul_eq_mul_div]
    have hrpow_eq :
        (∑ n ∈ Finset.Icc 1 m', (ω n * b.betaError n (b m')) ^ q.toReal / (n : ℝ)) ^
            (1 / q.toReal) = S * ‖b m'‖ := by
      have hsw_nn : 0 ≤ WeightDilation.summingWeight (fun n ↦ (ω n) ^ q.toReal) m' :=
        ((hω.rpow hr).summingWeight_pos (le_max_right m 1)).le
      rw [hsum_eq, Real.mul_rpow hsw_nn (Real.rpow_nonneg hbm_pos.le _),
        ← Real.rpow_mul hbm_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one]
    calc ENNReal.ofReal M * ENNReal.ofReal ‖b m'‖
        < ENNReal.ofReal S * ENNReal.ofReal ‖b m'‖ :=
          ENNReal.mul_lt_mul_left hbm_ne ENNReal.ofReal_ne_top
            ((ENNReal.ofReal_lt_ofReal_iff hS_pos).mpr hS_gt)
      _ = ENNReal.ofReal
            ((∑ n ∈ Finset.Icc 1 m', (ω n * b.betaError n (b m')) ^ q.toReal / (n : ℝ)) ^
              (1 / q.toReal)) := by
          rw [hrpow_eq, ENNReal.ofReal_mul hS_pos.le]
      _ ≤ approxClassSemiNorm (fun n ↦ b.betaError n (b m')) ω q :=
          approxClassSemiNorm_ge_finset_sum hq hqt (fun n hn ↦ hω.nonneg hn)
            (fun n _ ↦ b.betaError_nonneg hX n (b m')) m'
      _ ≤ approxClassNorm (b m') (fun n ↦ b.betaError n (b m')) ω q :=
          approxClassSemiNorm_le_approxClassNorm _ _ ω q

end MarkushevichBasis

end GreedyBasis

/-! ### Section 5: Concrete `C₀(ℕ, ℝ)` witnesses -/

namespace ZeroAtInftyContinuousMap

/-- Positive witness: for the canonical greedy basis of `C₀(ℕ, ℝ)`, the weighted approximation and
greedy classes coincide for `powerWeight 1` and `q = 1`. -/
theorem markushevichBasis_hasApproxEquiv_powerWeight_one_one :
    GreedyBasis.HasApproxEquiv
      (fun x n ↦ markushevichBasis.sigmaError n x)
      (fun x n ↦ markushevichBasis.gammaError n x)
      (WeightDilation.powerWeight 1) 1 :=
  GreedyBasis.MarkushevichBasis.IsGreedy.hasApproxEquiv_approx_greedy
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))
    (markushevichBasis.isGreedy_iff.mpr ⟨1, markushevichBasis_isGreedyWith_one⟩) zero_lt_one
    (fun _ hn ↦ (WeightDilation.isDoublingWeight_powerWeight zero_lt_one).isWeight.nonneg hn)

/-- Positive witness: for the canonical greedy basis of `C₀(ℕ, ℝ)`, the weighted approximation and
greedy classes coincide for `powerWeight 1` and `q = ⊤`. -/
theorem markushevichBasis_hasApproxEquiv_powerWeight_one_top :
    GreedyBasis.HasApproxEquiv
      (fun x n ↦ markushevichBasis.sigmaError n x)
      (fun x n ↦ markushevichBasis.gammaError n x)
      (WeightDilation.powerWeight 1) ⊤ :=
  GreedyBasis.MarkushevichBasis.IsGreedy.hasApproxEquiv_approx_greedy
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))
    (markushevichBasis.isGreedy_iff.mpr ⟨1, markushevichBasis_isGreedyWith_one⟩) ENNReal.zero_lt_top
    (fun _ hn ↦ (WeightDilation.isDoublingWeight_powerWeight zero_lt_one).isWeight.nonneg hn)

/-- Negative witness: for the canonical basis of `C₀(ℕ, ℝ)` and `powerWeight 1`, the greedy class
never embeds continuously into the partially greedy class for any `q ∈ (0, ∞]`. -/
theorem markushevichBasis_not_hasApproxEmbedding_greedy_partiallyGreedy {q : ENNReal} (hq : 0 < q) :
    ¬ GreedyBasis.HasApproxEmbedding
      (fun x n ↦ markushevichBasis.gammaError n x)
      (fun x n ↦ markushevichBasis.betaError n x)
      (WeightDilation.powerWeight 1) q :=
  markushevichBasis.not_hasApproxEmbedding_greedy_partiallyGreedy
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))
    (WeightDilation.isDoublingWeight_powerWeight zero_lt_one).isWeight hq

end ZeroAtInftyContinuousMap
