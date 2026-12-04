module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jacquet--Shalika Minimal-Shift Peeling and Rightmost-Pole Multiplicity Detection

For general non-unitary real-shifted isobaric automorphic representations
$\Pi = \boxplus_{a=1}^k (\pi_a \otimes |\det|^{t_a})$ of $\mathrm{GL}_n(\mathbb{A}_F)$ with
unitary cuspidal summands $\pi_a$ and arbitrary real shifts $t_a \in \mathbb{R}$, the rightmost
candidate pole of the partial Rankin--Selberg $L$-function $L^S(s, \Pi \times \widetilde{\tau})$
against a unitary cuspidal probe $\tau$ lies at $s_0 = 1 - t_{\min}$, where $t_{\min} = \min_a t_a$.
At $s_0$, every higher-shift summand ($t_b > t_{\min}$) is evaluated at
$s_0 + t_b = 1 + (t_b - t_{\min})$ strictly inside $\mathrm{Re}(w) > 1$, preventing zero-pole
cancellation against minimal-shift poles.

## References

* H. Jacquet and J. A. Shalika (1981), *On Euler products and the classification of automorphic
  forms II*, Amer. J. Math. 103, 777--815, Corollary 2.5 and Theorem 4.4.
* J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, Chapter 3, Section 3.
-/

@[expose] public section

noncomputable section

namespace NumberTheory.Automorphic.MinimalShiftDetector

private theorem cite_true (P : Prop) :
    @ite Bool P (Classical.propDecidable P) true false = true ↔ P := by
  by_cases h : P
  · simp [h]
  · simp [h]
private theorem cite_false (P : Prop) :
    @ite Bool P (Classical.propDecidable P) true false = false ↔ ¬ P := by
  by_cases h : P
  · simp [h]
  · simp [h]
private theorem tendsto_punctured_of_continuousAt {f : ℂ → ℂ} {s₀ : ℂ} (hcont : ContinuousAt f s₀) :
    Filter.Tendsto f (nhdsWithin s₀ {s₀}ᶜ) (nhds (f s₀)) :=
  hcont.tendsto.mono_left inf_le_left

/-! ### 1. Local Jacquet--Shalika Unitary Bound and Shifted Euler Factor Nonvanishing -/

/-- Smooth branch-cut-free local shifted Dirichlet exponential $\exp(-(s + t)\log q)$. -/
def localDirichletExp (q t : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(s + (t : ℂ)) * (Real.log q : ℂ))
private theorem continuous_local_dirichlet_exp_raw (q t : ℝ) :
    Continuous (localDirichletExp q t) :=
  Complex.continuous_exp.comp (((continuous_id.add continuous_const).neg).mul continuous_const)
/-- Unshifted evaluation and strict nonvanishing of `localDirichletExp` for $1 < q$. -/
theorem local_dirichlet_exp_zero_and_ne_zero (q t : ℝ) (hq : 1 < q) (s : ℂ) :
    0 < Real.log q ∧ localDirichletExp q 0 s = Complex.exp (-s * (Real.log q : ℂ)) ∧
      localDirichletExp q t s ≠ 0 :=
  ⟨Real.log_pos hq, by simp [localDirichletExp],
   Complex.exp_ne_zero (-(s + (t : ℂ)) * (Real.log q : ℂ))⟩
/-- Shift-addition law and continuity of `localDirichletExp` for $1 < q$. -/
theorem local_dirichlet_exp_shift_add (q t₁ t₂ : ℝ) (hq : 1 < q) (s : ℂ) :
    0 < q ∧ localDirichletExp q (t₁ + t₂) s = localDirichletExp q t₂ (s + (t₁ : ℂ)) ∧
      Continuous (localDirichletExp q t₁) := by
  refine ⟨by linarith, ?_, continuous_local_dirichlet_exp_raw q t₁⟩
  unfold localDirichletExp
  congr 1
  push_cast
  ring
/-- Exact complex norm $\|\exp(-(s + t)\log q)\| = q^{-(\mathrm{Re}(s) + t)}$ for $q > 0$. -/
theorem norm_local_dirichlet_exp (q t : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖localDirichletExp q t s‖ = q ^ (-(s.re + t)) := by
  unfold localDirichletExp
  rw [Complex.norm_exp, Real.rpow_def_of_pos hq]
  congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  ring
/-- Single-pair local Rankin--Selberg Satake monomial $\alpha \beta \exp(-(s + t)\log q)$. -/
def localShiftTerm (q t : ℝ) (α β s : ℂ) : ℂ := α * β * localDirichletExp q t s
/-- Single-pair local Rankin--Selberg inverse factor $1 - \alpha \beta \exp(-(s + t)\log q)$. -/
def localInvFactor (q t : ℝ) (α β s : ℂ) : ℂ := 1 - localShiftTerm q t α β s
/-- Trivial evaluation of `localInvFactor` when the left Satake parameter vanishes. -/
@[scoped simp] theorem local_inv_factor_zero_left (q t : ℝ) (β s : ℂ) :
    localInvFactor q t 0 β s = 1 := by simp [localInvFactor, localShiftTerm]
/-- Trivial evaluation of `localInvFactor` when the right Satake parameter vanishes. -/
@[scoped simp] theorem local_inv_factor_zero_right (q t : ℝ) (α s : ℂ) :
    localInvFactor q t α 0 s = 1 := by simp [localInvFactor, localShiftTerm]
/-- Symmetry and global continuity of `localShiftTerm` and `localInvFactor` for $1 < q$. -/
theorem local_inv_factor_comm_and_continuous (q t : ℝ) (hq : 1 < q) (α β s : ℂ) :
    0 < q ∧ localShiftTerm q t α β s = localShiftTerm q t β α s ∧
      localInvFactor q t α β s = localInvFactor q t β α s ∧
      Continuous (localInvFactor q t α β) := by
  have hcomm : localShiftTerm q t α β s = localShiftTerm q t β α s := by
    unfold localShiftTerm
    ring
  refine ⟨by linarith, hcomm, ?_, ?_⟩
  · unfold localInvFactor
    rw [hcomm]
  · unfold localInvFactor localShiftTerm
    exact continuous_const.sub (continuous_const.mul (continuous_local_dirichlet_exp_raw q t))
private theorem continuous_local_inv_factor_raw (q t : ℝ) (α β : ℂ) :
    Continuous (localInvFactor q t α β) :=
  continuous_const.sub (continuous_const.mul (continuous_local_dirichlet_exp_raw q t))
private theorem mul_lt_mul_nonneg {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a < A) (hB : b < B) : a * b < A * B :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt hA) hb)
    (mul_lt_mul_of_pos_left hB (lt_of_le_of_lt ha hA))
/-- Product norm bound $\|\alpha \beta\| < q$ under $\|\alpha\|, \|\beta\| < q^{1/2}$. -/
theorem norm_satake_mul_lt (q : ℝ) (α β : ℂ) (hq : 0 < q)
    (hα : ‖α‖ < q ^ (1 / 2 : ℝ)) (hβ : ‖β‖ < q ^ (1 / 2 : ℝ)) : ‖α * β‖ < q := by
  rw [norm_mul]
  have hprod := mul_lt_mul_nonneg (norm_nonneg α) (norm_nonneg β) hα hβ
  have hpow : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q := by
    rw [← Real.rpow_add hq]
    have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    rw [hhalf, Real.rpow_one]
  rwa [hpow] at hprod
/-- Jacquet--Shalika local shift-term contraction: when $1 < q$, $\|\alpha\|, \|\beta\| < q^{1/2}$,
and $\mathrm{Re}(s) + t \ge 1$, $\|\alpha \beta \exp(-(s + t)\log q)\| < q^{1 - (\mathrm{Re}(s)+t)}
\le 1$. -/
theorem norm_local_shift_term_lt (q t : ℝ) (α β s : ℂ) (hq : 1 < q)
    (hα : ‖α‖ < q ^ (1 / 2 : ℝ)) (hβ : ‖β‖ < q ^ (1 / 2 : ℝ)) (hs : 1 ≤ s.re + t) :
    ‖localShiftTerm q t α β s‖ < q ^ (1 - (s.re + t)) ∧ q ^ (1 - (s.re + t)) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have hab : ‖α * β‖ < q := norm_satake_mul_lt q α β hq0 hα hβ
  have hexp_pos : 0 < q ^ (-(s.re + t)) := Real.rpow_pos_of_pos hq0 (-(s.re + t))
  have hlt : ‖localShiftTerm q t α β s‖ < q ^ (1 - (s.re + t)) := by
    unfold localShiftTerm
    rw [norm_mul, norm_local_dirichlet_exp q t hq0 s]
    calc ‖α * β‖ * q ^ (-(s.re + t))
      _ < q * q ^ (-(s.re + t)) := mul_lt_mul_of_pos_right hab hexp_pos
      _ = q ^ (1 : ℝ) * q ^ (-(s.re + t)) := by rw [Real.rpow_one]
      _ = q ^ ((1 : ℝ) + -(s.re + t)) := (Real.rpow_add hq0 1 (-(s.re + t))).symm
      _ = q ^ (1 - (s.re + t)) := by ring_nf
  exact ⟨hlt, Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hq) (by linarith)⟩
private theorem one_sub_norm_le_norm_one_sub (z : ℂ) : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
  have htri : ‖((1 : ℂ) - z) + z‖ ≤ ‖(1 : ℂ) - z‖ + ‖z‖ := norm_add_le (1 - z) z
  rw [sub_add_cancel, norm_one] at htri
  linarith
private theorem norm_one_sub_le_one_add_norm (z : ℂ) : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by
  calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
    _ = 1 + ‖z‖ := by rw [norm_one]
/-- Nonvanishing and norm upper bound $\|1 - \alpha \beta \exp(-(s + t)\log q)\| \le 2$ across
$\mathrm{Re}(s) + t \ge 1$ under $\|\alpha\|, \|\beta\| < q^{1/2}$. -/
theorem local_inv_factor_ne_zero (q t : ℝ) (α β s : ℂ) (hq : 1 < q)
    (hα : ‖α‖ < q ^ (1 / 2 : ℝ)) (hβ : ‖β‖ < q ^ (1 / 2 : ℝ)) (hs : 1 ≤ s.re + t) :
    localInvFactor q t α β s ≠ 0 ∧ ‖localInvFactor q t α β s‖ ≤ 2 := by
  have hbd := norm_local_shift_term_lt q t α β s hq hα hβ hs
  have hlt1 : ‖localShiftTerm q t α β s‖ < 1 := lt_of_lt_of_le hbd.1 hbd.2
  have hlow := one_sub_norm_le_norm_one_sub (localShiftTerm q t α β s)
  have hupp := norm_one_sub_le_one_add_norm (localShiftTerm q t α β s)
  have hpos : 0 < ‖localInvFactor q t α β s‖ := by
    unfold localInvFactor
    linarith
  unfold localInvFactor at hupp ⊢
  exact ⟨norm_pos_iff.mp hpos, by linarith⟩
/-- Explicit quantitative bounds away from zero for higher shifts $t > t_0$ on
$\mathrm{Re}(s) \ge 1 - t_0$:
$0 < 1 - q^{-(t - t_0)} < \|1 - \alpha \beta \exp(-(s + t)\log q)\| < 1 + q^{-(t - t_0)}$. -/
theorem local_inv_factor_higher_shift_bound (q t₀ t : ℝ) (α β s : ℂ) (hq : 1 < q)
    (hα : ‖α‖ < q ^ (1 / 2 : ℝ)) (hβ : ‖β‖ < q ^ (1 / 2 : ℝ))
    (ht : t₀ < t) (hs : 1 - t₀ ≤ s.re) :
    0 < 1 - q ^ (-(t - t₀)) ∧ 1 - q ^ (-(t - t₀)) < ‖localInvFactor q t α β s‖ ∧
      ‖localInvFactor q t α β s‖ < 1 + q ^ (-(t - t₀)) := by
  have hbd := norm_local_shift_term_lt q t α β s hq hα hβ (by linarith)
  have hexp_le : q ^ (1 - (s.re + t)) ≤ q ^ (-(t - t₀)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) (by linarith)
  have hterm_lt : ‖localShiftTerm q t α β s‖ < q ^ (-(t - t₀)) := lt_of_lt_of_le hbd.1 hexp_le
  have hgap_lt : q ^ (-(t - t₀)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hlow := one_sub_norm_le_norm_one_sub (localShiftTerm q t α β s)
  have hupp := norm_one_sub_le_one_add_norm (localShiftTerm q t α β s)
  unfold localInvFactor
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Row product $\prod_{\beta \in \beta_s} (1 - \alpha \beta \exp(-(s + t)\log q))$. -/
def rowInvFactor (q t : ℝ) (α : ℂ) (βs : List ℂ) (s : ℂ) : ℂ :=
  (βs.map (fun β => localInvFactor q t α β s)).prod
/-- Cons-step expansion of `rowInvFactor`. -/
@[scoped simp] theorem row_inv_factor_cons (q t : ℝ) (α β : ℂ) (βs : List ℂ) (s : ℂ) :
    rowInvFactor q t α (β :: βs) s = localInvFactor q t α β s * rowInvFactor q t α βs s := by
  simp [rowInvFactor]
/-- Full local Rankin--Selberg inverse Satake polynomial over Satake lists $\alpha_s, \beta_s$. -/
def satakeInvPoly (q t : ℝ) (αs βs : List ℂ) (s : ℂ) : ℂ :=
  (αs.map (fun α => rowInvFactor q t α βs s)).prod
/-- Cons-step expansion of `satakeInvPoly`. -/
@[scoped simp] theorem satake_inv_poly_cons (q t : ℝ) (α : ℂ) (αs βs : List ℂ) (s : ℂ) :
    satakeInvPoly q t (α :: αs) βs s = rowInvFactor q t α βs s * satakeInvPoly q t αs βs s := by
  simp [satakeInvPoly]
private theorem continuous_row_inv_factor (q t : ℝ) (α : ℂ) (βs : List ℂ) :
    Continuous (rowInvFactor q t α βs) := by
  induction βs with
  | nil => exact continuous_const
  | cons β rest ih =>
      have heq : rowInvFactor q t α (β :: rest) =
          fun s => localInvFactor q t α β s * rowInvFactor q t α rest s := by
        funext s
        simp
      rw [heq]
      exact (continuous_local_inv_factor_raw q t α β).mul ih
private theorem continuous_satake_inv_poly_raw (q t : ℝ) (αs βs : List ℂ) :
    Continuous (satakeInvPoly q t αs βs) := by
  induction αs with
  | nil => exact continuous_const
  | cons α rest ih =>
      have heq : satakeInvPoly q t (α :: rest) βs =
          fun s => rowInvFactor q t α βs s * satakeInvPoly q t rest βs s := by
        funext s
        simp
      rw [heq]
      exact (continuous_row_inv_factor q t α βs).mul ih
private theorem row_inv_factor_bounds (q t c C : ℝ) (α : ℂ) (βs : List ℂ) (s : ℂ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hlow : ∀ β ∈ βs, c ≤ ‖localInvFactor q t α β s‖)
    (hupp : ∀ β ∈ βs, ‖localInvFactor q t α β s‖ ≤ C) :
    c ^ βs.length ≤ ‖rowInvFactor q t α βs s‖ ∧ ‖rowInvFactor q t α βs s‖ ≤ C ^ βs.length := by
  induction βs with
  | nil => simp [rowInvFactor]
  | cons β rest ih =>
      have hrest := ih (fun x hx => hlow x (List.mem_cons_of_mem β hx))
        (fun x hx => hupp x (List.mem_cons_of_mem β hx))
      rw [row_inv_factor_cons, norm_mul, List.length_cons, pow_succ', pow_succ']
      exact ⟨mul_le_mul (hlow β List.mem_cons_self) hrest.1 (pow_nonneg hc rest.length)
        (norm_nonneg _), mul_le_mul (hupp β List.mem_cons_self) hrest.2 (norm_nonneg _) hC⟩
private theorem satake_inv_poly_bounds (q t c C : ℝ) (αs βs : List ℂ) (s : ℂ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hlow : ∀ α ∈ αs, ∀ β ∈ βs, c ≤ ‖localInvFactor q t α β s‖)
    (hupp : ∀ α ∈ αs, ∀ β ∈ βs, ‖localInvFactor q t α β s‖ ≤ C) :
    c ^ (αs.length * βs.length) ≤ ‖satakeInvPoly q t αs βs s‖ ∧
      ‖satakeInvPoly q t αs βs s‖ ≤ C ^ (αs.length * βs.length) := by
  induction αs with
  | nil => simp [satakeInvPoly]
  | cons α rest ih =>
      have hrow := row_inv_factor_bounds q t c C α βs s hc hC
        (hlow α List.mem_cons_self) (hupp α List.mem_cons_self)
      have hrest := ih (fun x hx => hlow x (List.mem_cons_of_mem α hx))
        (fun x hx => hupp x (List.mem_cons_of_mem α hx))
      rw [satake_inv_poly_cons, norm_mul, List.length_cons, Nat.succ_mul, add_comm, pow_add,
        pow_add]
      exact ⟨mul_le_mul hrow.1 hrest.1 (pow_nonneg hc (rest.length * βs.length)) (norm_nonneg _),
        mul_le_mul hrow.2 hrest.2 (norm_nonneg _) (pow_nonneg hC βs.length)⟩
private theorem row_inv_factor_ne_zero (q t : ℝ) (α : ℂ) (βs : List ℂ) (s : ℂ)
    (hne : ∀ β ∈ βs, localInvFactor q t α β s ≠ 0) : rowInvFactor q t α βs s ≠ 0 := by
  induction βs with
  | nil => simp [rowInvFactor]
  | cons β rest ih =>
      rw [row_inv_factor_cons]
      exact mul_ne_zero (hne β List.mem_cons_self)
        (ih (fun x hx => hne x (List.mem_cons_of_mem β hx)))
private theorem satake_inv_poly_ne_zero (q t : ℝ) (αs βs : List ℂ) (s : ℂ)
    (hne : ∀ α ∈ αs, ∀ β ∈ βs, localInvFactor q t α β s ≠ 0) :
    satakeInvPoly q t αs βs s ≠ 0 := by
  induction αs with
  | nil => simp [satakeInvPoly]
  | cons α rest ih =>
      rw [satake_inv_poly_cons]
      exact mul_ne_zero (row_inv_factor_ne_zero q t α βs s (hne α List.mem_cons_self))
        (ih (fun x hx => hne x (List.mem_cons_of_mem α hx)))
/-- Local unramified Satake pair at a non-archimedean place $v \notin S$, recording residue
cardinality $q_v \in \mathbb{R}$ and left/right Satake parameter lists in $\mathbb{C}$. -/
structure LocalSatakePair where
  /-- Residue field cardinality $q_v$ at an unramified finite place $v \notin S$. -/
  normQ : ℝ
  /-- Unramified Satake parameters $\alpha = (\alpha_1, \dots, \alpha_r)$ of $\pi_{b, v}$. -/
  leftSatake : List ℂ
  /-- Unramified Satake parameters $\beta = (\beta_1, \dots, \beta_d)$ of $\widetilde{\tau}_v$. -/
  rightSatake : List ℂ
/-- Canonical inhabited instance on `LocalSatakePair` with $q_v = 2$ and zero Satake roots. -/
scoped instance instLocalSatakePairInhabited : Inhabited LocalSatakePair := ⟨⟨2, [0], [0]⟩⟩
/-- Extensionality of `LocalSatakePair` across residue norm and left/right Satake lists. -/
@[scoped ext] theorem local_satake_pair_ext {P₁ P₂ : LocalSatakePair}
    (hq : P₁.normQ = P₂.normQ) (hl : P₁.leftSatake = P₂.leftSatake)
    (hr : P₁.rightSatake = P₂.rightSatake) : P₁ = P₂ := by
  cases P₁
  cases P₂
  cases hq
  cases hl
  cases hr
  rfl
/-- Jacquet--Shalika Corollary 2.5 local unitary Satake bound $L \neq []$ and $\|z\| < q^{1/2}$. -/
def SatakeUnitaryBound (q : ℝ) (params : List ℂ) : Prop :=
  params ≠ [] ∧ ∀ z ∈ params, ‖z‖ < q ^ (1 / 2 : ℝ)
/-- Unitary local Satake pair admissibility: $2 \le q_v$ and strict $q_v^{1/2}$ norm bounds. -/
def UnitarySatakePair (P : LocalSatakePair) : Prop :=
  2 ≤ P.normQ ∧ SatakeUnitaryBound P.normQ P.leftSatake ∧
    SatakeUnitaryBound P.normQ P.rightSatake
/-- Local Rankin--Selberg inverse Euler polynomial $L_v(s + t, \pi_b \times \widetilde{\tau})^{-1}$
associated to `P : LocalSatakePair` at real shift $t$. -/
def pairInvFactor (P : LocalSatakePair) (t : ℝ) (s : ℂ) : ℂ :=
  satakeInvPoly P.normQ t P.leftSatake P.rightSatake s
/-- Local Rankin--Selberg Euler factor $L_v(s + t, \pi_b \times \widetilde{\tau})$ associated to
`P : LocalSatakePair` at real shift $t$. -/
def pairEulerFactor (P : LocalSatakePair) (t : ℝ) (s : ℂ) : ℂ := (pairInvFactor P t s)⁻¹
/-- Global continuity of `pairInvFactor P t` on $\mathbb{C}$. -/
theorem continuous_pair_inv_factor (P : LocalSatakePair) (t : ℝ) :
    Continuous (pairInvFactor P t) :=
  continuous_satake_inv_poly_raw P.normQ t P.leftSatake P.rightSatake
private theorem inv_le_inv_of_pos_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  calc y⁻¹ = y⁻¹ * (x * x⁻¹) := by rw [mul_inv_cancel₀ (ne_of_gt hx), mul_one]
    _ ≤ y⁻¹ * (y * x⁻¹) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxy (inv_nonneg.mpr (le_of_lt hx)))
        (inv_nonneg.mpr (le_of_lt hy))
    _ = (y⁻¹ * y) * x⁻¹ := by ring
    _ = x⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt hy), one_mul]
/-- Nonvanishing and uniform lower bound away from zero on $\mathrm{Re}(s) + t \ge 1$ for both
`pairInvFactor` and `pairEulerFactor` under `UnitarySatakePair P`. -/
theorem pair_euler_factor_ne_zero (P : LocalSatakePair) (t : ℝ) (s : ℂ)
    (hP : UnitarySatakePair P) (hs : 1 ≤ s.re + t) :
    pairInvFactor P t s ≠ 0 ∧ pairEulerFactor P t s ≠ 0 ∧
      ((2 : ℝ) ^ (P.leftSatake.length * P.rightSatake.length))⁻¹ ≤
        ‖pairEulerFactor P t s‖ := by
  have hq : 1 < P.normQ := by linarith [hP.1]
  have hne : pairInvFactor P t s ≠ 0 :=
    satake_inv_poly_ne_zero P.normQ t P.leftSatake P.rightSatake s
      (fun α hα β hβ => (local_inv_factor_ne_zero P.normQ t α β s hq
        (hP.2.1.2 α hα) (hP.2.2.2 β hβ) hs).1)
  have hpoly_bd := satake_inv_poly_bounds P.normQ t 0 2 P.leftSatake P.rightSatake s
    le_rfl (by norm_num) (fun _α _hα _β _hβ => norm_nonneg _)
    (fun α hα β hβ => (local_inv_factor_ne_zero P.normQ t α β s hq
      (hP.2.1.2 α hα) (hP.2.2.2 β hβ) hs).2)
  have heuler_low : ((2 : ℝ) ^ (P.leftSatake.length * P.rightSatake.length))⁻¹ ≤
      ‖pairEulerFactor P t s‖ := by
    unfold pairEulerFactor
    rw [norm_inv]
    exact inv_le_inv_of_pos_le (norm_pos_iff.mpr hne) hpoly_bd.2
  exact ⟨hne, inv_ne_zero hne, heuler_low⟩
/-- Continuity of `pairEulerFactor P t` at every $s$ with $\mathrm{Re}(s) + t \ge 1$. -/
theorem continuousAt_pair_euler_factor (P : LocalSatakePair) (t : ℝ) (s : ℂ)
    (hP : UnitarySatakePair P) (hs : 1 ≤ s.re + t) : ContinuousAt (pairEulerFactor P t) s :=
  ((continuous_pair_inv_factor P t).continuousAt).inv₀
    (pair_euler_factor_ne_zero P t s hP hs).1
/-- Quantitative higher-shift two-sided norm bounds away from zero for `pairInvFactor` and
`pairEulerFactor` whenever $t > t_0$ and $\mathrm{Re}(s) \ge 1 - t_0$. -/
theorem pair_euler_higher_shift_bounds (P : LocalSatakePair) (t₀ t : ℝ) (s : ℂ)
    (hP : UnitarySatakePair P) (ht : t₀ < t) (hs : 1 - t₀ ≤ s.re) :
    0 < (1 - P.normQ ^ (-(t - t₀))) ^ (P.leftSatake.length * P.rightSatake.length) ∧
      (1 - P.normQ ^ (-(t - t₀))) ^ (P.leftSatake.length * P.rightSatake.length) ≤
        ‖pairInvFactor P t s‖ ∧
      ((1 + P.normQ ^ (-(t - t₀))) ^ (P.leftSatake.length * P.rightSatake.length))⁻¹ ≤
        ‖pairEulerFactor P t s‖ ∧
      ‖pairEulerFactor P t s‖ ≤
        ((1 - P.normQ ^ (-(t - t₀))) ^ (P.leftSatake.length * P.rightSatake.length))⁻¹ := by
  have hq : 1 < P.normQ := by linarith [hP.1]
  have hgap_lt : P.normQ ^ (-(t - t₀)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hc_pos : 0 < 1 - P.normQ ^ (-(t - t₀)) := by linarith
  have hC_pos : 0 < 1 + P.normQ ^ (-(t - t₀)) := by
    have hnn := Real.rpow_nonneg (by linarith [hP.1] : 0 ≤ P.normQ) (-(t - t₀))
    linarith
  have hpoly := satake_inv_poly_bounds P.normQ t (1 - P.normQ ^ (-(t - t₀)))
    (1 + P.normQ ^ (-(t - t₀))) P.leftSatake P.rightSatake s (le_of_lt hc_pos) (le_of_lt hC_pos)
    (fun α hα β hβ => le_of_lt (local_inv_factor_higher_shift_bound P.normQ t₀ t α β s hq
      (hP.2.1.2 α hα) (hP.2.2.2 β hβ) ht hs).2.1)
    (fun α hα β hβ => le_of_lt (local_inv_factor_higher_shift_bound P.normQ t₀ t α β s hq
      (hP.2.1.2 α hα) (hP.2.2.2 β hβ) ht hs).2.2)
  have hpow_pos := pow_pos hc_pos (P.leftSatake.length * P.rightSatake.length)
  unfold pairEulerFactor
  rw [norm_inv]
  exact ⟨hpow_pos, hpoly.1, inv_le_inv_of_pos_le (lt_of_lt_of_le hpow_pos hpoly.1) hpoly.2,
    inv_le_inv_of_pos_le hpow_pos hpoly.1⟩

/-! ### 2. Punctured Pole Order and Finite-Place-Set Modification Outside `S` -/

/-- Exact punctured pole order $m \in \mathbb{N}$ with nonzero leading coefficient $c \neq 0$ at
$s_0 \in \mathbb{C}$, formulated multiplicatively along `nhdsWithin s₀ {s₀}ᶜ` with zero division. -/
def PuncturedPoleOrder (L : ℂ → ℂ) (s₀ : ℂ) (m : ℕ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ Filter.Tendsto (fun s => (s - s₀) ^ m * L s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c)
/-- Definitional characterization of `PuncturedPoleOrder` along `nhdsWithin s₀ {s₀}ᶜ`. -/
@[scoped simp] theorem punctured_pole_order_iff (L : ℂ → ℂ) (s₀ : ℂ) (m : ℕ) (c : ℂ) :
    PuncturedPoleOrder L s₀ m c ↔
      c ≠ 0 ∧ Filter.Tendsto (fun s => (s - s₀) ^ m * L s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c) :=
  Iff.rfl
/-- Order-$0$ `PuncturedPoleOrder` from continuity and nonvanishing at $s_0$. -/
theorem punctured_pole_order_of_continuousAt (L : ℂ → ℂ) (s₀ : ℂ)
    (hcont : ContinuousAt L s₀) (hne : L s₀ ≠ 0) : PuncturedPoleOrder L s₀ 0 (L s₀) :=
  ⟨hne, by simpa using tendsto_punctured_of_continuousAt hcont⟩
/-- Congruence of `PuncturedPoleOrder` for functions agreeing on `{s : ℂ | s ≠ s₀}`. -/
theorem punctured_pole_order_congr (L₁ L₂ : ℂ → ℂ) (s₀ : ℂ) (m : ℕ) (c : ℂ)
    (heq : ∀ s : ℂ, s ≠ s₀ → L₁ s = L₂ s) :
    PuncturedPoleOrder L₁ s₀ m c ↔ PuncturedPoleOrder L₂ s₀ m c := by
  have hev : (fun s => (s - s₀) ^ m * L₁ s) =ᶠ[nhdsWithin s₀ {s₀}ᶜ]
      (fun s => (s - s₀) ^ m * L₂ s) := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [heq s (Set.mem_compl_singleton_iff.mp hs)]
  exact and_congr_right (fun _hc => Filter.tendsto_congr' hev)
/-- Multiplicativity of `PuncturedPoleOrder` adding pole orders and multiplying coefficients. -/
theorem punctured_pole_order_mul (L₁ L₂ : ℂ → ℂ) (s₀ : ℂ) (m₁ m₂ : ℕ) (c₁ c₂ : ℂ)
    (h₁ : PuncturedPoleOrder L₁ s₀ m₁ c₁) (h₂ : PuncturedPoleOrder L₂ s₀ m₂ c₂) :
    PuncturedPoleOrder (fun s => L₁ s * L₂ s) s₀ (m₁ + m₂) (c₁ * c₂) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, (h₁.2.mul h₂.2).congr (fun s => ?_)⟩
  rw [pow_add]
  ring
private theorem not_punctured_pole_order_lt (L : ℂ → ℂ) (s₀ : ℂ) (m₁ m₂ : ℕ) (c₁ c₂ : ℂ)
    (hm : m₁ < m₂) (h₁ : PuncturedPoleOrder L s₀ m₁ c₁)
    (h₂ : PuncturedPoleOrder L s₀ m₂ c₂) : False := by
  have hsub_zero : Filter.Tendsto (fun s : ℂ => s - s₀) (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℂ => s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    simpa using tendsto_punctured_of_continuousAt hcont
  have hpow_zero : Filter.Tendsto (fun s : ℂ => (s - s₀) ^ (m₂ - m₁))
      (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
    have hp := hsub_zero.pow (m₂ - m₁)
    rwa [zero_pow (Nat.sub_ne_zero_of_lt hm)] at hp
  have hmul_zero : Filter.Tendsto
      (fun s : ℂ => (s - s₀) ^ (m₂ - m₁) * ((s - s₀) ^ m₁ * L s))
      (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by simpa using hpow_zero.mul h₁.2
  have hzero : Filter.Tendsto (fun s : ℂ => (s - s₀) ^ m₂ * L s)
      (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
    refine hmul_zero.congr (fun s => ?_)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hm)]
  exact h₂.1 (tendsto_nhds_unique h₂.2 hzero)
/-- Uniqueness of punctured pole order and nonzero leading coefficient on `nhdsWithin s₀ {s₀}ᶜ`. -/
theorem pole_order_unique (L : ℂ → ℂ) (s₀ : ℂ) (m₁ m₂ : ℕ) (c₁ c₂ : ℂ)
    (h₁ : PuncturedPoleOrder L s₀ m₁ c₁) (h₂ : PuncturedPoleOrder L s₀ m₂ c₂) :
    m₁ = m₂ ∧ c₁ = c₂ := by
  have hm_eq : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact False.elim (not_punctured_pole_order_lt L s₀ m₁ m₂ c₁ c₂ hlt h₁ h₂)
    · exact heq
    · exact False.elim (not_punctured_pole_order_lt L s₀ m₂ m₁ c₂ c₁ hgt h₂ h₁)
  subst hm_eq
  exact ⟨rfl, tendsto_nhds_unique h₁.2 h₂.2⟩
/-- Finite-place product $\prod_{v \in S} f_v(s)$ over `(Set.toFinite S).toFinset`. -/
def finitePlaceProd {Place : Type*} (S : Set Place) [Finite S]
    (locFactor : Place → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ (Set.toFinite S).toFinset, locFactor v s
/-- Modification $L(s) \cdot \prod_{v \in S} f_v(s)$ over a finite place set `S` (`[Finite S]`). -/
def modifyOutsideSet {Place : Type*} (S : Set Place) [Finite S]
    (baseL : ℂ → ℂ) (locFactor : Place → ℂ → ℂ) (s : ℂ) : ℂ :=
  baseL s * finitePlaceProd S locFactor s
/-- Empty-set identity for `finitePlaceProd`. -/
@[scoped simp] theorem finite_place_prod_empty {Place : Type*}
    (locFactor : Place → ℂ → ℂ) (s : ℂ) : finitePlaceProd (∅ : Set Place) locFactor s = 1 := by
  simp [finitePlaceProd]
/-- Empty-set identity for `modifyOutsideSet`. -/
@[scoped simp] theorem modify_outside_set_empty {Place : Type*} (baseL : ℂ → ℂ)
    (locFactor : Place → ℂ → ℂ) (s : ℂ) :
    modifyOutsideSet (∅ : Set Place) baseL locFactor s = baseL s := by simp [modifyOutsideSet]
/-- Nonvanishing of `finitePlaceProd` and equivalence for `modifyOutsideSet` when factors on $S$
are nonzero at $s$. -/
theorem modify_outside_set_ne_zero {Place : Type*} (S : Set Place) [Finite S]
    (baseL : ℂ → ℂ) (locFactor : Place → ℂ → ℂ) (s : ℂ) (hne : ∀ v ∈ S, locFactor v s ≠ 0) :
    finitePlaceProd S locFactor s ≠ 0 ∧
      (modifyOutsideSet S baseL locFactor s ≠ 0 ↔ baseL s ≠ 0) := by
  have hprod : finitePlaceProd S locFactor s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v hv => hne v ((Set.Finite.mem_toFinset _).mp hv))
  exact ⟨hprod, mul_ne_zero_iff_right hprod⟩
private theorem tendsto_finset_prod_complex {ι : Type*} (I : Finset ι) (F : ι → ℂ → ℂ)
    (lim : ι → ℂ) (l : Filter ℂ) (hF : ∀ i ∈ I, Filter.Tendsto (F i) l (nhds (lim i))) :
    Filter.Tendsto (fun s => ∏ i ∈ I, F i s) l (nhds (∏ i ∈ I, lim i)) := by
  induction I using Finset.cons_induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | cons a B ha ih =>
      simp only [Finset.prod_cons]
      exact (hF a (Finset.mem_cons_self a B)).mul
        (ih (fun i hi => hF i (Finset.mem_cons.mpr (Or.inr hi))))
/-- Exact preservation of punctured pole order $m$ when modifying `baseL` over `S : Set Place`
(`[Finite S]`) by local factors with nonzero punctured limits at $s_0$. -/
theorem punctured_pole_order_modify_set {Place : Type*} (S : Set Place) [Finite S]
    (baseL : ℂ → ℂ) (locFactor : Place → ℂ → ℂ) (locLim : Place → ℂ)
    (s₀ : ℂ) (m : ℕ) (c : ℂ) (hbase : PuncturedPoleOrder baseL s₀ m c)
    (hloc : ∀ v ∈ S, PuncturedPoleOrder (locFactor v) s₀ 0 (locLim v)) :
    PuncturedPoleOrder (modifyOutsideSet S baseL locFactor) s₀ m
      (c * ∏ v ∈ (Set.toFinite S).toFinset, locLim v) := by
  have hprod_ne : (∏ v ∈ (Set.toFinite S).toFinset, locLim v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v hv => (hloc v ((Set.Finite.mem_toFinset _).mp hv)).1)
  have hprod_tendsto : Filter.Tendsto (finitePlaceProd S locFactor)
      (nhdsWithin s₀ {s₀}ᶜ) (nhds (∏ v ∈ (Set.toFinite S).toFinset, locLim v)) :=
    tendsto_finset_prod_complex (Set.toFinite S).toFinset locFactor locLim (nhdsWithin s₀ {s₀}ᶜ)
      (fun v hv => by simpa using (hloc v ((Set.Finite.mem_toFinset _).mp hv)).2)
  exact punctured_pole_order_mul baseL (finitePlaceProd S locFactor) s₀ m 0 c
    (∏ v ∈ (Set.toFinite S).toFinset, locLim v) hbase ⟨hprod_ne, by simpa using hprod_tendsto⟩
/-- Stripping unramified local Euler factors across `S : Set Place` (`[Finite S]`) preserves exact
punctured pole order whenever $\mathrm{Re}(s_0) + t \ge 1$ and every $v \in S$ is unitary. -/
theorem strip_euler_factors_preserves_pole {Place : Type*} (S : Set Place) [Finite S]
    (baseL : ℂ → ℂ) (P : Place → LocalSatakePair) (t : ℝ) (s₀ : ℂ) (m : ℕ) (c : ℂ)
    (hbase : PuncturedPoleOrder baseL s₀ m c) (hP : ∀ v ∈ S, UnitarySatakePair (P v))
    (hs₀ : 1 ≤ s₀.re + t) :
    PuncturedPoleOrder (modifyOutsideSet S baseL (fun v => pairInvFactor (P v) t)) s₀ m
      (c * ∏ v ∈ (Set.toFinite S).toFinset, pairInvFactor (P v) t s₀) :=
  punctured_pole_order_modify_set S baseL (fun v => pairInvFactor (P v) t)
    (fun v => pairInvFactor (P v) t s₀) s₀ m c hbase (fun v hv =>
      punctured_pole_order_of_continuousAt (pairInvFactor (P v) t) s₀
        (continuous_pair_inv_factor (P v) t).continuousAt
        (pair_euler_factor_ne_zero (P v) t s₀ (hP v hv) hs₀).1)

/-! ### 3. Nonempty Real-Shifted Isobaric Families, Minimal Shift, and Strata -/

/-- A single real-shifted cuspidal summand $\pi_a \otimes |\det|^{t_a}$, recording cuspidal
identifier `cusp`, general-linear rank `rank`, and real spectral shift `shift`. -/
structure ShiftedSummand (Cusp : Type*) where
  /-- Unitary cuspidal automorphic representation identifier $\pi_a$. -/
  cusp : Cusp
  /-- General-linear rank $r_a \in \mathbb{N}$ of the cuspidal summand $\pi_a$. -/
  rank : ℕ
  /-- Real spectral exponent shift $t_a \in \mathbb{R}$. -/
  shift : ℝ
/-- Canonical inhabited instance on `ShiftedSummand Cusp` of rank $2$ and shift $0$. -/
scoped instance instShiftedSummandInhabited {Cusp : Type*} [Inhabited Cusp] :
    Inhabited (ShiftedSummand Cusp) := ⟨⟨default, 2, 0⟩⟩
/-- Extensionality of `ShiftedSummand` across cuspidal identifier, rank, and real shift. -/
@[scoped ext] theorem shifted_summand_ext {Cusp : Type*} {u₁ u₂ : ShiftedSummand Cusp}
    (hcusp : u₁.cusp = u₂.cusp) (hrank : u₁.rank = u₂.rank)
    (hshift : u₁.shift = u₂.shift) : u₁ = u₂ := by
  cases u₁
  cases u₂
  cases hcusp
  cases hrank
  cases hshift
  rfl
/-- Positive general-linear rank admissibility $1 \le r_a$ on a shifted cuspidal summand. -/
def PositiveRankSummand {Cusp : Type*} (u : ShiftedSummand Cusp) : Prop := 1 ≤ u.rank
/-- Definitional characterization of `PositiveRankSummand`. -/
@[scoped simp] theorem positive_rank_summand_iff {Cusp : Type*} (u : ShiftedSummand Cusp) :
    PositiveRankSummand u ↔ 1 ≤ u.rank := Iff.rfl
/-- Nonempty admissible real-shifted isobaric summand family. -/
def IsobaricSummands {Cusp : Type*} (summands : List (ShiftedSummand Cusp)) : Prop :=
  summands ≠ [] ∧ ∀ u ∈ summands, PositiveRankSummand u
/-- Definitional characterization of `IsobaricSummands`. -/
@[scoped simp] theorem isobaric_summands_iff {Cusp : Type*}
    (summands : List (ShiftedSummand Cusp)) :
    IsobaricSummands summands ↔ summands ≠ [] ∧ ∀ u ∈ summands, PositiveRankSummand u := Iff.rfl
/-- Total ambient rank $\sum_{u \in \mathrm{summands}} r_u$ of an isobaric summand list. -/
def isobaricRank {Cusp : Type*} (summands : List (ShiftedSummand Cusp)) : ℕ :=
  (summands.map ShiftedSummand.rank).sum
/-- Empty-list evaluation of `isobaricRank`. -/
@[scoped simp] theorem isobaric_rank_nil {Cusp : Type*} :
    isobaricRank ([] : List (ShiftedSummand Cusp)) = 0 := rfl
/-- Cons-step evaluation of `isobaricRank`. -/
@[scoped simp] theorem isobaric_rank_cons {Cusp : Type*} (u : ShiftedSummand Cusp)
    (us : List (ShiftedSummand Cusp)) : isobaricRank (u :: us) = u.rank + isobaricRank us := by
  simp [isobaricRank]
/-- Additivity of `isobaricRank` under list concatenation. -/
@[scoped simp] theorem isobaric_rank_append {Cusp : Type*} (L₁ L₂ : List (ShiftedSummand Cusp)) :
    isobaricRank (L₁ ++ L₂) = isobaricRank L₁ + isobaricRank L₂ := by
  simp [isobaricRank, List.map_append, List.sum_append]
/-- Strict positivity $1 \le \mathrm{isobaricRank}(\mathrm{summands})$ for `IsobaricSummands`. -/
theorem one_le_isobaric_rank {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hiso : IsobaricSummands summands) : 1 ≤ isobaricRank summands := by
  rcases summands with _ | ⟨u, rest⟩
  · exact False.elim (hiso.1 rfl)
  · have hu : 1 ≤ u.rank := hiso.2 u List.mem_cons_self
    simp only [isobaricRank, List.map_cons, List.sum_cons]
    omega
/-- Guarded minimal real shift $t_{\min} = \min_{u \in \mathrm{summands}} u.\mathrm{shift}$ of a
nonempty real-shifted isobaric summand list (`hne : summands ≠ []`). -/
def minimalShift {Cusp : Type*} (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) : ℝ :=
  (summands.tail.map ShiftedSummand.shift).foldr min (summands.head hne).shift
/-- Singleton evaluation of `minimalShift`. -/
@[scoped simp] theorem minimal_shift_singleton {Cusp : Type*} (u : ShiftedSummand Cusp) :
    minimalShift [u] (List.cons_ne_nil u []) = u.shift := by simp [minimalShift]
private theorem foldr_min_le_init (xs : List ℝ) (a : ℝ) : xs.foldr min a ≤ a := by
  induction xs with
  | nil => exact le_rfl
  | cons x rest ih => exact (min_le_right x (rest.foldr min a)).trans ih
private theorem foldr_min_le_mem (xs : List ℝ) (a x : ℝ) (hx : x ∈ xs) : xs.foldr min a ≤ x := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left x (rest.foldr min a)
      · exact (min_le_right y (rest.foldr min a)).trans (ih hmem)
private theorem foldr_min_eq_or_mem (xs : List ℝ) (a : ℝ) :
    xs.foldr min a = a ∨ xs.foldr min a ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
      simp only [List.foldr_cons]
      rcases min_choice x (rest.foldr min a) with hleft | hright
      · rw [hleft]
        exact Or.inr List.mem_cons_self
      · rw [hright]
        rcases ih with hinit | hmem
        · exact Or.inl hinit
        · exact Or.inr (List.mem_cons_of_mem x hmem)
/-- Lower bound `minimalShift summands hne ≤ u.shift` for every summand `u ∈ summands`. -/
theorem minimal_shift_le {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (u : ShiftedSummand Cusp) (hu : u ∈ summands) :
    minimalShift summands hne ≤ u.shift := by
  unfold minimalShift
  rw [← List.cons_head_tail hne] at hu
  rcases List.mem_cons.mp hu with rfl | htail
  · exact foldr_min_le_init (summands.tail.map ShiftedSummand.shift) (summands.head hne).shift
  · exact foldr_min_le_mem (summands.tail.map ShiftedSummand.shift) (summands.head hne).shift
      u.shift (List.mem_map_of_mem htail)
/-- Attainment of `minimalShift` by at least one summand `u ∈ summands`. -/
theorem exists_mem_minimal_shift {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : ∃ u ∈ summands, u.shift = minimalShift summands hne := by
  unfold minimalShift
  rcases foldr_min_eq_or_mem (summands.tail.map ShiftedSummand.shift)
      (summands.head hne).shift with hhead | htail
  · exact ⟨summands.head hne, List.head_mem hne, hhead.symm⟩
  · rcases List.mem_map.mp htail with ⟨u, hu_tail, hu_eq⟩
    have hu_mem : u ∈ summands := by
      rw [← List.cons_head_tail hne]
      exact List.mem_cons_of_mem (summands.head hne) hu_tail
    exact ⟨u, hu_mem, hu_eq⟩
/-- Characterization of `minimalShift` by attainment and lower bound, plus `Perm` invariance. -/
theorem minimal_shift_eq_iff_and_perm {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (t : ℝ) :
    (minimalShift summands hne = t ↔
      (∃ u ∈ summands, u.shift = t) ∧ (∀ u ∈ summands, t ≤ u.shift)) ∧
      ∀ (L₂ : List (ShiftedSummand Cusp)) (hne₂ : L₂ ≠ []), summands.Perm L₂ →
        minimalShift summands hne = minimalShift L₂ hne₂ := by
  have hiff : minimalShift summands hne = t ↔
      (∃ u ∈ summands, u.shift = t) ∧ (∀ u ∈ summands, t ≤ u.shift) := by
    constructor
    · rintro rfl
      exact ⟨exists_mem_minimal_shift summands hne, minimal_shift_le summands hne⟩
    · rintro ⟨⟨u₀, hu₀, rfl⟩, hlow⟩
      exact le_antisymm (minimal_shift_le summands hne u₀ hu₀)
        (let ⟨v, hv, hv_eq⟩ := exists_mem_minimal_shift summands hne
         hv_eq ▸ hlow v hv)
  refine ⟨hiff, fun L₂ hne₂ hperm => ?_⟩
  rcases exists_mem_minimal_shift L₂ hne₂ with ⟨u, hu, hu_eq⟩
  exact le_antisymm (minimal_shift_le summands hne u (hperm.mem_iff.mpr hu) |>.trans_eq hu_eq)
    (let ⟨w, hw, hw_eq⟩ := exists_mem_minimal_shift summands hne
     hw_eq ▸ minimal_shift_le L₂ hne₂ w (hperm.mem_iff.mp hw))
/-- Minimal-shift stratum $\{u \in \mathrm{summands} \mid u.\mathrm{shift} = t_{\min}\}$. -/
def minimalStratum {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : List (ShiftedSummand Cusp) :=
  summands.filter (fun u =>
    @ite Bool (u.shift = minimalShift summands hne) (Classical.propDecidable _) true false)
/-- Higher-shift stratum $\{u \in \mathrm{summands} \mid t_{\min} < u.\mathrm{shift}\}$. -/
def higherStratum {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : List (ShiftedSummand Cusp) :=
  summands.filter (fun u =>
    @ite Bool (minimalShift summands hne < u.shift) (Classical.propDecidable _) true false)
/-- Membership characterizations of `minimalStratum` and `higherStratum`. -/
theorem mem_strata_iff_and_nonempty {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (u : ShiftedSummand Cusp) :
    (u ∈ minimalStratum summands hne ↔ u ∈ summands ∧ u.shift = minimalShift summands hne) ∧
      (u ∈ higherStratum summands hne ↔ u ∈ summands ∧ minimalShift summands hne < u.shift) :=
  ⟨by simp [minimalStratum], by simp [higherStratum]⟩
/-- Nonemptiness of `minimalStratum` for any nonempty summand list. -/
theorem minimal_stratum_ne_nil {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : minimalStratum summands hne ≠ [] := by
  intro hempty
  rcases exists_mem_minimal_shift summands hne with ⟨v, hv, hshift⟩
  have hv_mem : v ∈ minimalStratum summands hne := by simp [minimalStratum, hv, hshift]
  rw [hempty] at hv_mem
  cases hv_mem
/-- Exhaustive dichotomy and disjointness of `minimalStratum` and `higherStratum`. -/
theorem shift_strata_dichotomy {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (u : ShiftedSummand Cusp) (hu : u ∈ summands) :
    (u ∈ minimalStratum summands hne ∨ u ∈ higherStratum summands hne) ∧
      ¬ (u ∈ minimalStratum summands hne ∧ u ∈ higherStratum summands hne) := by
  have hm := (mem_strata_iff_and_nonempty summands hne u).1
  have hh := (mem_strata_iff_and_nonempty summands hne u).2
  rw [hm, hh]
  rcases eq_or_lt_of_le (minimal_shift_le summands hne u hu) with heq | hlt
  · exact ⟨Or.inl ⟨hu, heq.symm⟩, fun h => by linarith [h.1.2, h.2.2]⟩
  · exact ⟨Or.inr ⟨hu, hlt⟩, fun h => by linarith [h.1.2, h.2.2]⟩
private theorem list_perm_filter_neg {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons x rest ih =>
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.not_false, ↓reduceIte]
        exact (ih.cons x).trans List.perm_middle.symm
      · simp only [List.filter_cons, hpx, Bool.not_true, ↓reduceIte, List.cons_append]
        exact ih.cons x
/-- Multiset partition of `summands` into `minimalStratum` followed by `higherStratum`. -/
theorem summands_perm_strata {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) :
    summands.Perm (minimalStratum summands hne ++ higherStratum summands hne) := by
  have hfilter_eq : higherStratum summands hne = summands.filter (fun u =>
      !(@ite Bool (u.shift = minimalShift summands hne)
        (Classical.propDecidable _) true false)) := by
    refine List.filter_congr (fun u hu => ?_)
    have hle := minimal_shift_le summands hne u hu
    cases hEq : @ite Bool (u.shift = minimalShift summands hne)
        (Classical.propDecidable _) true false
    · have hlt := lt_of_le_of_ne hle (Ne.symm ((cite_false _).mp hEq))
      rw [(cite_true _).mpr hlt]
      rfl
    · have heq := (cite_true _).mp hEq
      have hnot_lt : ¬ minimalShift summands hne < u.shift := by linarith
      rw [(cite_false _).mpr hnot_lt]
      rfl
  unfold minimalStratum
  rw [hfilter_eq]
  exact list_perm_filter_neg _ summands
/-- Rightmost candidate pole abscissa $s_0 = (1 - t_{\min} : \mathbb{C})$. -/
def rightmostPole {Cusp : Type*} (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) :
    ℂ := ((1 - minimalShift summands hne : ℝ) : ℂ)
/-- Real part $\mathrm{Re}(s_0) = 1 - t_{\min}$ of `rightmostPole`. -/
@[scoped simp] theorem rightmost_pole_re {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : (rightmostPole summands hne).re = 1 - minimalShift summands hne := by
  simp [rightmostPole]
/-- Imaginary part $\mathrm{Im}(s_0) = 0$ of `rightmostPole`. -/
@[scoped simp] theorem rightmost_pole_im {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) : (rightmostPole summands hne).im = 0 := by simp [rightmostPole]
/-- Evaluation of `rightmostPole` from an explicit value of `minimalShift`. -/
theorem rightmost_pole_eq_of_minimal_shift {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) {t : ℝ} (ht : minimalShift summands hne = t) :
    rightmostPole summands hne = ((1 - t : ℝ) : ℂ) := by
  simp [rightmostPole, ht]
/-- Critical Abscissa Shift Inequality: for $u \in \mathrm{higherStratum}$,
$\mathrm{Re}(s_0 + u.\mathrm{shift}) = 1 + (u.\mathrm{shift} - t_{\min}) > 1$, whereas
$s_0 + v.\mathrm{shift} = 1$ for $v \in \mathrm{minimalStratum}$. -/
theorem critical_abscissa_shift_ineq {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) :
    (∀ v ∈ minimalStratum summands hne, rightmostPole summands hne + (v.shift : ℂ) = 1) ∧
      (∀ u ∈ higherStratum summands hne,
        (rightmostPole summands hne + (u.shift : ℂ)).re =
            1 + (u.shift - minimalShift summands hne) ∧
          1 < (rightmostPole summands hne + (u.shift : ℂ)).re) := by
  refine ⟨fun v hv => ?_, fun u hu => ?_⟩
  · have heq := ((mem_strata_iff_and_nonempty summands hne v).1.mp hv).2
    unfold rightmostPole
    rw [heq]
    push_cast
    ring
  · have hlt := ((mem_strata_iff_and_nonempty summands hne u).2.mp hu).2
    have hre : (rightmostPole summands hne + (u.shift : ℂ)).re =
        1 + (u.shift - minimalShift summands hne) := by
      simp [rightmostPole]
      ring
    exact ⟨hre, by linarith⟩

/-! ### 4. Jacquet--Shalika Partial Rankin--Selberg Peeling and Multiplicity Detection -/

/-- Count of summands in `summands` matching cuspidal probe $\tau$ and real shift $t_0$. -/
def shiftMatchCount {Cusp : Type*} (summands : List (ShiftedSummand Cusp)) (τ : Cusp) (t₀ : ℝ) :
    ℕ :=
  (summands.filter
    (fun u => @ite Bool (u.cusp = τ ∧ u.shift = t₀) (Classical.propDecidable _) true false)).length
/-- Additivity of `shiftMatchCount` across list concatenation. -/
@[scoped simp] theorem shift_match_count_append {Cusp : Type*}
    (L₁ L₂ : List (ShiftedSummand Cusp)) (τ : Cusp) (t₀ : ℝ) :
    shiftMatchCount (L₁ ++ L₂) τ t₀ = shiftMatchCount L₁ τ t₀ + shiftMatchCount L₂ τ t₀ := by
  simp [shiftMatchCount, List.filter_append]
/-- Multiplicity $m(\tau, t_{\min})$ of $(\tau, t_{\min})$ inside a nonempty summand list. -/
def minimalCount {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (τ : Cusp) : ℕ :=
  shiftMatchCount summands τ (minimalShift summands hne)
/-- Positivity characterization: $1 \le m(\tau, t_{\min})$ iff $(\tau, t_{\min})$ occurs in
`summands`. -/
theorem one_le_minimal_count_iff {Cusp : Type*} (summands : List (ShiftedSummand Cusp))
    (hne : summands ≠ []) (τ : Cusp) :
    1 ≤ minimalCount summands hne τ ↔
      ∃ u ∈ summands, u.cusp = τ ∧ u.shift = minimalShift summands hne := by
  unfold minimalCount shiftMatchCount
  have hpos : 1 ≤ (summands.filter (fun u =>
      @ite Bool (u.cusp = τ ∧ u.shift = minimalShift summands hne)
        (Classical.propDecidable _) true false)).length ↔
      0 < (summands.filter (fun u =>
        @ite Bool (u.cusp = τ ∧ u.shift = minimalShift summands hne)
          (Classical.propDecidable _) true false)).length := Iff.rfl
  rw [hpos, List.length_pos_iff_exists_mem]
  refine ⟨?_, fun ⟨u, hm, hc⟩ => ⟨u, List.mem_filter.mpr ⟨hm, (cite_true _).mpr hc⟩⟩⟩
  rintro ⟨u, hu⟩
  rw [List.mem_filter, cite_true] at hu
  exact ⟨u, hu.1, hu.2⟩
/-- Shifted partial Rankin--Selberg factor $s \mapsto L^S(s + u.\mathrm{shift}, u.\mathrm{cusp}
\times \widetilde{\tau})$ of a single summand $u$ against probe $\tau$. -/
def summandFactor {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) (τ : Cusp)
    (u : ShiftedSummand Cusp) (s : ℂ) : ℂ := rsKernel u.cusp τ (s + (u.shift : ℂ))
/-- Full isobaric partial Rankin--Selberg product $\prod_{u \in \mathrm{summands}} L^S(s + u.t,
u.\pi \times \widetilde{\tau})$. -/
def isobaricProduct {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (summands : List (ShiftedSummand Cusp)) (τ : Cusp) (s : ℂ) : ℂ :=
  (summands.map (fun u => summandFactor rsKernel τ u s)).prod
/-- Multiplicativity of `isobaricProduct` across list concatenation. -/
@[scoped simp] theorem isobaric_product_append {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (L₁ L₂ : List (ShiftedSummand Cusp)) (τ : Cusp) (s : ℂ) :
    isobaricProduct rsKernel (L₁ ++ L₂) τ s =
      isobaricProduct rsKernel L₁ τ s * isobaricProduct rsKernel L₂ τ s := by
  simp [isobaricProduct, List.map_append, List.prod_append]
/-- Factorization of `isobaricProduct` into minimal-shift times higher-shift strata products. -/
theorem isobaric_product_strata_factor {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) (τ : Cusp) (s : ℂ) :
    isobaricProduct rsKernel summands τ s =
      isobaricProduct rsKernel (minimalStratum summands hne) τ s *
        isobaricProduct rsKernel (higherStratum summands hne) τ s := by
  rw [← isobaric_product_append]
  exact ((summands_perm_strata summands hne).map (fun u => summandFactor rsKernel τ u s)).prod_eq
/-- Half-plane $\mathrm{Re}(w) > 1$ continuity and nonvanishing of cuspidal $L^S(w, \pi \times
\widetilde{\tau})$. -/
def HalfPlaneRegular {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) : Prop :=
  ∀ (π τ : Cusp) (w : ℂ), 1 < w.re → ContinuousAt (rsKernel π τ) w ∧ rsKernel π τ w ≠ 0
/-- Off-diagonal ($\pi \neq \tau$) punctured continuity and nonvanishing on $\mathrm{Re}(w) = 1$. -/
def OffDiagNonvanish {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) : Prop :=
  ∀ (π τ : Cusp) (w : ℂ), π ≠ τ → w.re = 1 → PuncturedPoleOrder (rsKernel π τ) w 0 (rsKernel π τ w)
/-- Diagonal ($\pi = \tau$) simple pole at $w = 1$ with nonzero residue `diagRes τ ≠ 0`. -/
def DiagSimplePole {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) (diagRes : Cusp → ℂ) : Prop :=
  ∀ τ : Cusp, PuncturedPoleOrder (rsKernel τ τ) (1 : ℂ) 1 (diagRes τ)
/-- Jacquet--Shalika cuspidal partial Rankin--Selberg analytic specification outside $S$. -/
def RankinSelbergPartial {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) : Prop :=
  HalfPlaneRegular rsKernel ∧ OffDiagNonvanish rsKernel ∧ DiagSimplePole rsKernel diagRes
/-- Per-summand nonzero punctured leading factor at $s_0 = 1 - t_0$. -/
def summandLead {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) (diagRes : Cusp → ℂ)
    (τ : Cusp) (t₀ : ℝ) (u : ShiftedSummand Cusp) : ℂ :=
  @ite ℂ (u.cusp = τ ∧ u.shift = t₀) (Classical.propDecidable _) (diagRes τ)
    (rsKernel u.cusp τ (((1 - t₀ : ℝ) : ℂ) + (u.shift : ℂ)))
/-- Case evaluation of `summandLead` on matching and non-matching summands. -/
theorem summand_lead_cases {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (τ : Cusp) (t₀ : ℝ) (u : ShiftedSummand Cusp) :
    (u.cusp = τ ∧ u.shift = t₀ → summandLead rsKernel diagRes τ t₀ u = diagRes τ) ∧
      (¬ (u.cusp = τ ∧ u.shift = t₀) →
        summandLead rsKernel diagRes τ t₀ u =
          rsKernel u.cusp τ (((1 - t₀ : ℝ) : ℂ) + (u.shift : ℂ))) :=
  ⟨fun h => by simp [summandLead, h], fun h => by simp [summandLead, h]⟩
/-- Explicit punctured leading coefficient of $(s - s_0)^{m(\tau, t_{\min})} L^S(s, \Pi \times
\widetilde{\tau})$. -/
def peelingLimit {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ) (diagRes : Cusp → ℂ)
    (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) (τ : Cusp) : ℂ :=
  (summands.map (summandLead rsKernel diagRes τ (minimalShift summands hne))).prod
private theorem tendsto_add_shift_punctured (t₀ : ℝ) :
    Filter.Tendsto (fun s : ℂ => s + (t₀ : ℂ))
      (nhdsWithin ((1 - t₀ : ℝ) : ℂ) {((1 - t₀ : ℝ) : ℂ)}ᶜ) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt (fun s : ℂ => s + (t₀ : ℂ)) ((1 - t₀ : ℝ) : ℂ) :=
      continuousAt_id.add continuousAt_const
    have htend := tendsto_punctured_of_continuousAt hcont
    have heval : (((1 - t₀ : ℝ) : ℂ) + (t₀ : ℂ)) = (1 : ℂ) := by
      push_cast
      ring
    rwa [heval] at htend
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ ((1 - t₀ : ℝ) : ℂ) := Set.mem_compl_singleton_iff.mp hs
    refine Set.mem_compl_singleton_iff.mpr (fun heq => hs_ne ?_)
    have hback : ((1 - t₀ : ℝ) : ℂ) = (1 : ℂ) - (t₀ : ℂ) := by
      push_cast
      ring
    calc s = (s + (t₀ : ℂ)) - (t₀ : ℂ) := by ring
      _ = (1 : ℂ) - (t₀ : ℂ) := by rw [heq]
      _ = ((1 - t₀ : ℝ) : ℂ) := hback.symm
/-- Higher-shift summand punctured regularity ($t_0 < u.\mathrm{shift}$): pole order $0$ and
nonzero limit at $s_0 = 1 - t_0$ even when $u.\mathrm{cusp} = \tau$. -/
theorem higher_shift_summand_regular {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (hreg : HalfPlaneRegular rsKernel) (τ : Cusp) (t₀ : ℝ) (u : ShiftedSummand Cusp)
    (ht : t₀ < u.shift) :
    PuncturedPoleOrder (summandFactor rsKernel τ u) ((1 - t₀ : ℝ) : ℂ) 0
      (summandFactor rsKernel τ u ((1 - t₀ : ℝ) : ℂ)) := by
  have hw : 1 < (((1 - t₀ : ℝ) : ℂ) + (u.shift : ℂ)).re := by
    simp
    linarith
  have hkern := hreg u.cusp τ (((1 - t₀ : ℝ) : ℂ) + (u.shift : ℂ)) hw
  exact punctured_pole_order_of_continuousAt (summandFactor rsKernel τ u) ((1 - t₀ : ℝ) : ℂ)
    (ContinuousAt.comp (g := rsKernel u.cusp τ) (f := fun s : ℂ => s + (u.shift : ℂ))
      hkern.1 (continuousAt_id.add continuousAt_const)) hkern.2
/-- Non-matching minimal-shift summand punctured regularity ($u.\mathrm{shift} = t_0$,
$u.\mathrm{cusp} \neq \tau$). -/
theorem off_diag_minimal_summand_regular {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (hoff : OffDiagNonvanish rsKernel) (τ : Cusp) (t₀ : ℝ) (u : ShiftedSummand Cusp)
    (hshift : u.shift = t₀) (hcusp : u.cusp ≠ τ) :
    PuncturedPoleOrder (summandFactor rsKernel τ u) ((1 - t₀ : ℝ) : ℂ) 0
      (summandFactor rsKernel τ u ((1 - t₀ : ℝ) : ℂ)) := by
  have h1 := hoff u.cusp τ (1 : ℂ) hcusp (by simp)
  have hval : summandFactor rsKernel τ u ((1 - t₀ : ℝ) : ℂ) = rsKernel u.cusp τ 1 := by
    unfold summandFactor
    rw [hshift]
    congr 1
    push_cast
    ring
  rw [hval]
  refine ⟨h1.1, ((show Filter.Tendsto (rsKernel u.cusp τ) (nhdsWithin 1 {1}ᶜ)
      (nhds (rsKernel u.cusp τ 1)) by simpa using h1.2).comp
      (tendsto_add_shift_punctured t₀)).congr (fun s => ?_)⟩
  simp [Function.comp, summandFactor, hshift]
/-- Matching minimal-shift summand simple pole ($u.\mathrm{shift} = t_0$, $u.\mathrm{cusp} = \tau$)
with nonzero residue `diagRes τ ≠ 0`. -/
theorem diag_minimal_summand_simple_pole {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (hdiag : DiagSimplePole rsKernel diagRes) (τ : Cusp) (t₀ : ℝ)
    (u : ShiftedSummand Cusp) (hshift : u.shift = t₀) (hcusp : u.cusp = τ) :
    PuncturedPoleOrder (summandFactor rsKernel τ u) ((1 - t₀ : ℝ) : ℂ) 1 (diagRes τ) := by
  refine ⟨(hdiag τ).1, ((hdiag τ).2.comp (tendsto_add_shift_punctured t₀)).congr (fun s => ?_)⟩
  simp only [Function.comp, pow_one, summandFactor, hcusp, hshift]
  congr 1
  push_cast
  ring
private theorem list_peeling_at_abscissa {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (hrs : RankinSelbergPartial rsKernel diagRes)
    (L : List (ShiftedSummand Cusp)) (τ : Cusp) (t₀ : ℝ) (hlow : ∀ u ∈ L, t₀ ≤ u.shift) :
    PuncturedPoleOrder (isobaricProduct rsKernel L τ) ((1 - t₀ : ℝ) : ℂ)
      (shiftMatchCount L τ t₀) ((L.map (summandLead rsKernel diagRes τ t₀)).prod) := by
  induction L with
  | nil =>
      refine ⟨one_ne_zero, ?_⟩
      simp only [shiftMatchCount, List.filter_nil, List.length_nil, pow_zero,
        isobaricProduct, List.map_nil, List.prod_nil, mul_one]
      exact tendsto_const_nhds
  | cons u rest ih =>
      have hrest := ih (fun v hv => hlow v (List.mem_cons_of_mem u hv))
      have heq_prod : isobaricProduct rsKernel (u :: rest) τ =
          fun s => summandFactor rsKernel τ u s * isobaricProduct rsKernel rest τ s := by
        funext s
        simp [isobaricProduct]
      rw [heq_prod, List.map_cons, List.prod_cons]
      rcases eq_or_lt_of_le (hlow u List.mem_cons_self) with hshift_eq | hshift_lt
      · by_cases hcusp : u.cusp = τ
        · have hmatch := (cite_true (u.cusp = τ ∧ u.shift = t₀)).mpr ⟨hcusp, hshift_eq.symm⟩
          have hcnt : shiftMatchCount (u :: rest) τ t₀ = 1 + shiftMatchCount rest τ t₀ := by
            unfold shiftMatchCount
            rw [List.filter_cons, hmatch]
            simp [Nat.add_comm]
          have hlead := (summand_lead_cases rsKernel diagRes τ t₀ u).1 ⟨hcusp, hshift_eq.symm⟩
          rw [hcnt, hlead]
          exact punctured_pole_order_mul _ _ _ 1 _ _ _
            (diag_minimal_summand_simple_pole rsKernel diagRes hrs.2.2 τ t₀ u hshift_eq.symm hcusp)
            hrest
        · have hnomatch := (cite_false (u.cusp = τ ∧ u.shift = t₀)).mpr (fun h => hcusp h.1)
          have hcnt : shiftMatchCount (u :: rest) τ t₀ = 0 + shiftMatchCount rest τ t₀ := by
            unfold shiftMatchCount
            rw [List.filter_cons, hnomatch]
            simp
          have hlead : summandLead rsKernel diagRes τ t₀ u =
              summandFactor rsKernel τ u ((1 - t₀ : ℝ) : ℂ) := by
            rw [(summand_lead_cases rsKernel diagRes τ t₀ u).2 (fun h => hcusp h.1)]
            rfl
          rw [hcnt, hlead]
          exact punctured_pole_order_mul _ _ _ 0 _ _ _
            (off_diag_minimal_summand_regular rsKernel hrs.2.1 τ t₀ u hshift_eq.symm hcusp) hrest
      · have hnomatch := (cite_false (u.cusp = τ ∧ u.shift = t₀)).mpr (fun h => by linarith [h.2])
        have hcnt : shiftMatchCount (u :: rest) τ t₀ = 0 + shiftMatchCount rest τ t₀ := by
          unfold shiftMatchCount
          rw [List.filter_cons, hnomatch]
          simp
        have hlead : summandLead rsKernel diagRes τ t₀ u =
            summandFactor rsKernel τ u ((1 - t₀ : ℝ) : ℂ) := by
          rw [(summand_lead_cases rsKernel diagRes τ t₀ u).2 (fun h => by linarith [h.2])]
          rfl
        rw [hcnt, hlead]
        exact punctured_pole_order_mul _ _ _ 0 _ _ _
          (higher_shift_summand_regular rsKernel hrs.1 τ t₀ u hshift_lt) hrest
/-- **Jacquet--Shalika Minimal-Shift Peeling Theorem** (Jacquet--Shalika 1981, Theorem 4.4):
for any nonempty real-shifted isobaric summand list `summands` and probe $\tau$,
$L^S(s, \Pi \times \widetilde{\tau})$ has exact punctured pole order $m = \mathrm{minimalCount}$
at $s_0 = 1 - t_{\min}$ with nonzero leading coefficient `peelingLimit ≠ 0`. -/
theorem minimal_shift_peeling {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (hrs : RankinSelbergPartial rsKernel diagRes)
    (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) (τ : Cusp) :
    PuncturedPoleOrder (isobaricProduct rsKernel summands τ)
      (rightmostPole summands hne) (minimalCount summands hne τ)
      (peelingLimit rsKernel diagRes summands hne τ) :=
  list_peeling_at_abscissa rsKernel diagRes hrs summands τ
    (minimalShift summands hne) (minimal_shift_le summands hne)
/-- Analytic uniqueness of `minimalCount` and `peelingLimit` from any `PuncturedPoleOrder` relation
at $s_0 = 1 - t_{\min}$. -/
theorem minimal_multiplicity_unique {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (hrs : RankinSelbergPartial rsKernel diagRes)
    (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) (τ : Cusp) (m : ℕ) (c : ℂ)
    (hpole : PuncturedPoleOrder (isobaricProduct rsKernel summands τ)
      (rightmostPole summands hne) m c) :
    m = minimalCount summands hne τ ∧ c = peelingLimit rsKernel diagRes summands hne τ :=
  pole_order_unique (isobaricProduct rsKernel summands τ) (rightmostPole summands hne) m
    (minimalCount summands hne τ) c (peelingLimit rsKernel diagRes summands hne τ) hpole
    (minimal_shift_peeling rsKernel diagRes hrs summands hne τ)
/-- Analytic detection of minimal-shift membership: $(\tau, t_{\min})$ occurs in `summands` iff
$L^S(s, \Pi \times \widetilde{\tau})$ has a punctured pole of order $m \ge 1$ at $s_0$. -/
theorem mem_minimal_shift_iff_pole {Cusp : Type*} (rsKernel : Cusp → Cusp → ℂ → ℂ)
    (diagRes : Cusp → ℂ) (hrs : RankinSelbergPartial rsKernel diagRes)
    (summands : List (ShiftedSummand Cusp)) (hne : summands ≠ []) (τ : Cusp) :
    (∃ u ∈ summands, u.cusp = τ ∧ u.shift = minimalShift summands hne) ↔
      ∃ (m : ℕ) (c : ℂ), 1 ≤ m ∧ PuncturedPoleOrder (isobaricProduct rsKernel summands τ)
        (rightmostPole summands hne) m c := by
  rw [← one_le_minimal_count_iff]
  refine ⟨fun hm => ⟨_, _, hm, minimal_shift_peeling rsKernel diagRes hrs summands hne τ⟩, ?_⟩
  rintro ⟨m, c, hm, hpole⟩
  have heq := (minimal_multiplicity_unique rsKernel diagRes hrs summands hne τ m c hpole).1
  omega
/-- Simultaneous Analytic Invariance of $t_{\min}$ and Minimal-Shift Multiplicities for two
nonempty real-shifted isobaric families sharing punctured partial Rankin--Selberg products. -/
theorem equal_products_same_minimal_stratum {Cusp : Type*}
    (rsKernel : Cusp → Cusp → ℂ → ℂ) (diagRes : Cusp → ℂ)
    (hrs : RankinSelbergPartial rsKernel diagRes)
    (L₁ L₂ : List (ShiftedSummand Cusp)) (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hag : ∀ (τ : Cusp) (s₀ s : ℂ), s ≠ s₀ →
      isobaricProduct rsKernel L₁ τ s = isobaricProduct rsKernel L₂ τ s) :
    minimalShift L₁ hne₁ = minimalShift L₂ hne₂ ∧
      ∀ τ : Cusp, minimalCount L₁ hne₁ τ = minimalCount L₂ hne₂ τ := by
  have hnot_lt : ∀ (A B : List (ShiftedSummand Cusp)) (hA : A ≠ []) (hB : B ≠ []),
      (∀ (τ : Cusp) (s₀ s : ℂ), s ≠ s₀ →
        isobaricProduct rsKernel A τ s = isobaricProduct rsKernel B τ s) →
      ¬ (minimalShift A hA < minimalShift B hB) := by
    intro A B hA hB heqAB hlt
    rcases exists_mem_minimal_shift A hA with ⟨u, hu_mem, hu_shift⟩
    have hm_pos := (one_le_minimal_count_iff A hA u.cusp).mpr ⟨u, hu_mem, rfl, hu_shift⟩
    have hpoleA_on_B := (punctured_pole_order_congr _ _ (rightmostPole A hA) _ _
      (heqAB u.cusp (rightmostPole A hA))).mp (minimal_shift_peeling rsKernel diagRes hrs A hA _)
    have hB_gt : ∀ v ∈ B, minimalShift A hA < v.shift :=
      fun v hv => lt_of_lt_of_le hlt (minimal_shift_le B hB v hv)
    have hB_cnt_zero : shiftMatchCount B u.cusp (minimalShift A hA) = 0 := by
      unfold shiftMatchCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v hv
      rw [cite_true]
      rintro ⟨_hc, hv_eq⟩
      linarith [hB_gt v hv]
    have hpoleB := list_peeling_at_abscissa rsKernel diagRes hrs B u.cusp
      (minimalShift A hA) (fun v hv => le_of_lt (hB_gt v hv))
    rw [hB_cnt_zero] at hpoleB
    have hm_zero := (pole_order_unique _ _ _ 0 _ _ hpoleA_on_B hpoleB).1
    omega
  have ht_eq : minimalShift L₁ hne₁ = minimalShift L₂ hne₂ :=
    le_antisymm (not_lt.mp (hnot_lt L₂ L₁ hne₂ hne₁ (fun τ s₀ s hs => (hag τ s₀ s hs).symm)))
      (not_lt.mp (hnot_lt L₁ L₂ hne₁ hne₂ hag))
  refine ⟨ht_eq, fun τ => ?_⟩
  have hpole₁_as_₂ := (punctured_pole_order_congr _ _ (rightmostPole L₁ hne₁) _ _
    (hag τ (rightmostPole L₁ hne₁))).mp (minimal_shift_peeling rsKernel diagRes hrs L₁ hne₁ τ)
  have hpole₂ := minimal_shift_peeling rsKernel diagRes hrs L₂ hne₂ τ
  have hrp_eq : rightmostPole L₁ hne₁ = rightmostPole L₂ hne₂ := by simp [rightmostPole, ht_eq]
  rw [← hrp_eq] at hpole₂
  exact (pole_order_unique _ _ _ _ _ _ hpole₁_as_₂ hpole₂).1

/-! ### 5. Closed Ground Producers, Analytic Prototypes, and Sharpness Verifications -/

/-- Ground producer 1 for `LocalSatakePair`: dyadic place $q_v = 2$ with rank $2 \times 2$ roots. -/
def satakePairDyadic : LocalSatakePair := ⟨2, [1 / 2, -1 / 2], [Complex.I / 2, -Complex.I / 2]⟩
/-- Ground producer 2 for `LocalSatakePair`: ternary $q_v = 3$ with rank $3 \times 2$ roots. -/
def satakePairTernary : LocalSatakePair := ⟨3, [1 / 2, Complex.I / 2, -1 / 2], [1 / 3, -1 / 3]⟩
/-- Ground producer 3 for `LocalSatakePair`: quinary $q_v = 5$ with rank $2 \times 3$ roots. -/
def satakePairQuinary : LocalSatakePair := ⟨5, [1, -1], [1 / 2, -1 / 2, Complex.I / 2]⟩
/-- Sharpness producer 4 for `LocalSatakePair`: boundary root $\|2\| = 4^{1/2}$ at $q_v = 4$. -/
def satakePairBoundary : LocalSatakePair := ⟨4, [2, -1 / 2], [1 / 2, -1 / 3]⟩
/-- Place-indexed Satake assignment on `Fin 3` dispatching $0, 1, 2$ to $q_v = 2, 3, 5$. -/
def groundPlaceSatake (v : Fin 3) : LocalSatakePair :=
  if v.val = 0 then satakePairDyadic
  else if v.val = 1 then satakePairTernary else satakePairQuinary
/-- Ground producer 1 for `ShiftedSummand ℕ`: lower Speh constituent $(\pi_1, r = 2, t = -1/2)$. -/
def summandSpehLow : ShiftedSummand ℕ := ⟨1, 2, -1 / 2⟩
/-- Ground producer 2 for `ShiftedSummand ℕ`: upper Speh constituent $(\pi_2, r = 3, t = 1/2)$. -/
def summandSpehHigh : ShiftedSummand ℕ := ⟨2, 3, 1 / 2⟩
/-- Ground producer 3 for `ShiftedSummand ℕ`: tempered constituent $(\pi_3, r = 4, t = 0)$. -/
def summandTempZero : ShiftedSummand ℕ := ⟨3, 4, 0⟩
/-- Ground producer 4 for `ShiftedSummand ℕ`: high-shift constituent $(\pi_4, r = 5, t = 2)$. -/
def summandTopTwo : ShiftedSummand ℕ := ⟨4, 5, 2⟩
/-- Sharpness producer 5 for `ShiftedSummand ℕ`: rank-$0$ constituent $(\pi_5, r = 0, t = -1)$. -/
def summandRankZero : ShiftedSummand ℕ := ⟨5, 0, -1⟩
/-- Closed $2$-summand Speh-type list with shifts $-1/2 < 1/2$. -/
def spehLadderTwo : List (ShiftedSummand ℕ) := [summandSpehLow, summandSpehHigh]
/-- Closed $3$-summand isobaric list with multiplicity $2$ at $(\pi_1, -1/2)$. -/
def spehMultThree : List (ShiftedSummand ℕ) := [summandSpehLow, summandSpehHigh, summandSpehLow]
/-- Closed $3$-summand mixed isobaric list with pairwise distinct shifts $-1/2 < 0 < 2$. -/
def mixedIsobaricThree : List (ShiftedSummand ℕ) :=
  [summandSpehLow, summandTempZero, summandTopTwo]
/-- Concrete Satake scalar $(a + 2)^{-1} \in \mathbb{C}$ satisfying $\|(a + 2)^{-1}\| < 2^{1/2}$. -/
def satakeScalar (a : ℕ) : ℂ := ((a + 2 : ℝ)⁻¹ : ℂ)
/-- Nonvanishing dyadic local Euler factor $(1 - (a+2)^{-1}(b+2)^{-1} 2^{-w})^{-1}$. -/
def eulerBaseFactor (π τ : ℕ) (w : ℂ) : ℂ :=
  (localInvFactor 2 0 (satakeScalar π) (satakeScalar τ) w)⁻¹
/-- Canonical meromorphic partial Rankin--Selberg kernel on $\mathbb{N} \times \mathbb{N} \times
\mathbb{C}$. -/
def canonicalKernel (π τ : ℕ) (w : ℂ) : ℂ :=
  if π = τ then (w - 1)⁻¹ * eulerBaseFactor π τ w else eulerBaseFactor π τ w
/-- Canonical nonzero diagonal residue `eulerBaseFactor τ τ 1` at $w = 1$. -/
def canonicalResidue (τ : ℕ) : ℂ := eulerBaseFactor τ τ 1
private theorem one_lt_sqrt_two : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
  calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    _ < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
private theorem half_lt_sqrt_of_two_le {q : ℝ} (hq : 2 ≤ q) : (1 / 2 : ℝ) < q ^ (1 / 2 : ℝ) :=
  lt_of_lt_of_le (by linarith [one_lt_sqrt_two]) (Real.rpow_le_rpow (by norm_num) hq (by norm_num))
/-- Closed ground verification that `satakePairDyadic` satisfies `UnitarySatakePair`. -/
theorem dyadic_satake_pair_unitary : UnitarySatakePair satakePairDyadic := by
  have hhalf : (1 / 2 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := half_lt_sqrt_of_two_le le_rfl
  refine ⟨by norm_num [satakePairDyadic], ⟨by simp [satakePairDyadic], ?_⟩,
    ⟨by simp [satakePairDyadic], ?_⟩⟩
  · intro z hz
    simp only [satakePairDyadic, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa [satakePairDyadic] using hhalf
    · simpa [satakePairDyadic] using hhalf
  · intro z hz
    simp only [satakePairDyadic, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa [satakePairDyadic] using hhalf
    · simpa [satakePairDyadic] using hhalf
/-- Ground verification of `satakePairTernary`, `satakePairQuinary`, and boundary zero and
sharpness of `satakePairBoundary` at $\|2\| = 4^{1/2}$. -/
theorem ternary_quinary_boundary_satake :
    UnitarySatakePair satakePairTernary ∧ UnitarySatakePair satakePairQuinary ∧
      pairInvFactor satakePairBoundary 0 0 = 0 ∧ ¬ UnitarySatakePair satakePairBoundary := by
  have h3 : (1 / 2 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := half_lt_sqrt_of_two_le (by norm_num)
  have h3_third : (1 / 3 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have h5_one : (1 : ℝ) < (5 : ℝ) ^ (1 / 2 : ℝ) :=
    lt_of_lt_of_le one_lt_sqrt_two (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
  have h5_half : (1 / 2 : ℝ) < (5 : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hbd_zero : pairInvFactor satakePairBoundary 0 0 = 0 := by
    simp [pairInvFactor, satakePairBoundary, satakeInvPoly, rowInvFactor, localInvFactor,
      localShiftTerm, localDirichletExp]
  refine ⟨⟨by norm_num [satakePairTernary], ⟨by simp [satakePairTernary], ?_⟩,
    ⟨by simp [satakePairTernary], ?_⟩⟩,
    ⟨by norm_num [satakePairQuinary], ⟨by simp [satakePairQuinary], ?_⟩,
      ⟨by simp [satakePairQuinary], ?_⟩⟩, hbd_zero, ?_⟩
  · intro z hz
    simp only [satakePairTernary, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · simpa [satakePairTernary] using h3
    · simpa [satakePairTernary] using h3
    · simpa [satakePairTernary] using h3
  · intro z hz
    simp only [satakePairTernary, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · norm_num [satakePairTernary]
      exact h3_third
    · norm_num [satakePairTernary]
      exact h3_third
  · intro z hz
    simp only [satakePairQuinary, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · norm_num [satakePairQuinary]
      exact h5_one
    · norm_num [satakePairQuinary]
      exact h5_one
  · intro z hz
    simp only [satakePairQuinary, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · simpa [satakePairQuinary] using h5_half
    · simpa [satakePairQuinary] using h5_half
    · simpa [satakePairQuinary] using h5_half
  · intro hbad
    have h2 : ‖(2 : ℂ)‖ < (4 : ℝ) ^ (1 / 2 : ℝ) :=
      hbad.2.1.2 2 (by simp [satakePairBoundary])
    have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hsqrt4] at h2
    norm_num at h2
/-- Distinctness of `satakePairBoundary` from `satakePairDyadic` and right-factor unitarity at
$q_v = 4$ (isolating the left root $2$ as the sole boundary violation). -/
theorem boundary_satake_ne_and_right_unitary :
    satakePairBoundary ≠ satakePairDyadic ∧
      SatakeUnitaryBound 4 satakePairBoundary.rightSatake := by
  refine ⟨fun h => by norm_num [satakePairBoundary, satakePairDyadic] at h,
    ⟨by simp [satakePairBoundary], fun z hz => ?_⟩⟩
  simp only [satakePairBoundary, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · norm_num
  · norm_num
/-- Every place $v \in \mathrm{Fin}\ 3$ in `groundPlaceSatake` satisfies `UnitarySatakePair`. -/
theorem ground_place_satake_unitary (v : Fin 3) : UnitarySatakePair (groundPlaceSatake v) := by
  unfold groundPlaceSatake
  by_cases h0 : v.val = 0
  · simp [h0, dyadic_satake_pair_unitary]
  · by_cases h1 : v.val = 1
    · simp [h1, ternary_quinary_boundary_satake.1]
    · simp [h0, h1, ternary_quinary_boundary_satake.2.1]
/-- Existential non-vacuity of `SatakeUnitaryBound` and `UnitarySatakePair`. -/
theorem exists_unitary_satake_pair :
    (∃ L : List ℂ, SatakeUnitaryBound 2 L) ∧ (∃ P : LocalSatakePair, UnitarySatakePair P) :=
  ⟨⟨satakePairDyadic.leftSatake, dyadic_satake_pair_unitary.2.1⟩,
   ⟨satakePairDyadic, dyadic_satake_pair_unitary⟩⟩
/-- Ground verification of `IsobaricSummands` and sharpness of `summandRankZero`. -/
theorem ground_summands_and_shifts :
    IsobaricSummands spehLadderTwo ∧ IsobaricSummands spehMultThree ∧
      IsobaricSummands mixedIsobaricThree ∧ ¬ PositiveRankSummand summandRankZero := by
  refine ⟨⟨by simp [spehLadderTwo], ?_⟩, ⟨by simp [spehMultThree], ?_⟩,
    ⟨by simp [mixedIsobaricThree], ?_⟩, by simp [PositiveRankSummand, summandRankZero]⟩
  · intro u hu
    simp only [spehLadderTwo, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · norm_num [PositiveRankSummand, summandSpehLow]
    · norm_num [PositiveRankSummand, summandSpehHigh]
  · intro u hu
    simp only [spehMultThree, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · norm_num [PositiveRankSummand, summandSpehLow]
    · norm_num [PositiveRankSummand, summandSpehHigh]
    · norm_num [PositiveRankSummand, summandSpehLow]
  · intro u hu
    simp only [mixedIsobaricThree, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · norm_num [PositiveRankSummand, summandSpehLow]
    · norm_num [PositiveRankSummand, summandTempZero]
    · norm_num [PositiveRankSummand, summandTopTwo]
/-- Ground verification of positive rank across `summandSpehLow`, `summandSpehHigh`,
`summandTempZero`, and `summandTopTwo`. -/
theorem ground_individual_summands :
    PositiveRankSummand summandSpehLow ∧ PositiveRankSummand summandSpehHigh ∧
      PositiveRankSummand summandTempZero ∧ PositiveRankSummand summandTopTwo :=
  ⟨by norm_num [PositiveRankSummand, summandSpehLow],
   by norm_num [PositiveRankSummand, summandSpehHigh],
   by norm_num [PositiveRankSummand, summandTempZero],
   by norm_num [PositiveRankSummand, summandTopTwo]⟩
/-- Existential non-vacuity of `PositiveRankSummand` and `IsobaricSummands`. -/
theorem exists_isobaric_summands :
    (∃ u : ShiftedSummand ℕ, PositiveRankSummand u) ∧
      (∃ L : List (ShiftedSummand ℕ), IsobaricSummands L) :=
  ⟨⟨summandSpehLow, ground_individual_summands.1⟩,
   ⟨spehLadderTwo, ground_summands_and_shifts.1⟩⟩
/-- Ground evaluation of ambient ranks ($5$, $11$), minimal shifts ($-1/2$), and pole ($3/2$). -/
theorem ground_ranks_and_abscissae :
    isobaricRank spehLadderTwo = 5 ∧ isobaricRank mixedIsobaricThree = 11 ∧
      minimalShift spehMultThree (by simp [spehMultThree]) = -1 / 2 ∧
      rightmostPole spehLadderTwo (by simp [spehLadderTwo]) = (3 / 2 : ℂ) := by
  refine ⟨by norm_num [isobaricRank, spehLadderTwo, summandSpehLow, summandSpehHigh],
    by norm_num [isobaricRank, mixedIsobaricThree, summandSpehLow, summandTempZero, summandTopTwo],
    ?_, ?_⟩
  · simp [minimalShift, spehMultThree, summandSpehLow, summandSpehHigh]
    norm_num
  · unfold rightmostPole
    have hmin : minimalShift spehLadderTwo (by simp [spehLadderTwo]) = -1 / 2 := by
      simp [minimalShift, spehLadderTwo, summandSpehLow, summandSpehHigh]
      norm_num
    rw [hmin]
    push_cast
    ring
/-- Unitary bound $\|((a + 2)^{-1})\| < 2^{1/2}$ and regularity of `eulerBaseFactor` on
$\mathrm{Re}(w) \ge 1$. -/
theorem euler_base_factor_regular (π τ : ℕ) (w : ℂ) (hw : 1 ≤ w.re) :
    ‖satakeScalar π‖ < (2 : ℝ) ^ (1 / 2 : ℝ) ∧ ContinuousAt (eulerBaseFactor π τ) w ∧
      eulerBaseFactor π τ w ≠ 0 := by
  have hscalar : ∀ a : ℕ, ‖satakeScalar a‖ < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    intro a
    have hcast : satakeScalar a = (((((a : ℝ) + 2)⁻¹ : ℝ)) : ℂ) := by
      unfold satakeScalar
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    have h2 : (2 : ℝ) ≤ (a : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hle : ((a : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
      calc ((a : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_le_inv_of_pos_le (by norm_num) h2
        _ = 1 / 2 := by norm_num
    exact lt_of_le_of_lt hle (half_lt_sqrt_of_two_le le_rfl)
  have hinv_ne : localInvFactor 2 0 (satakeScalar π) (satakeScalar τ) w ≠ 0 :=
    (local_inv_factor_ne_zero 2 0 (satakeScalar π) (satakeScalar τ) w (by norm_num)
      (hscalar π) (hscalar τ) (by linarith)).1
  exact ⟨hscalar π,
    ((continuous_local_inv_factor_raw 2 0 (satakeScalar π) (satakeScalar τ)).continuousAt).inv₀
      hinv_ne, inv_ne_zero hinv_ne⟩
/-- Nonvanishing of `summandFactor` on `summandRankZero` at $s = 5/2$ alongside zero ambient
rank. -/
theorem ground_rank_zero_summand :
    summandFactor canonicalKernel 1 summandRankZero (5 / 2 : ℂ) ≠ 0 ∧
      isobaricRank [summandRankZero] = 0 := by
  refine ⟨?_, by simp [summandRankZero]⟩
  unfold summandFactor canonicalKernel
  simp only [summandRankZero, show (5 : ℕ) ≠ 1 by omega, ↓reduceIte]
  exact (euler_base_factor_regular 5 1 ((5 / 2 : ℂ) + ((-1 : ℝ) : ℂ)) (by norm_num)).2.2
/-- Unconditional verification that `canonicalKernel` and `canonicalResidue` satisfy
`RankinSelbergPartial`. -/
theorem canonical_kernel_rankin_selberg :
    RankinSelbergPartial canonicalKernel canonicalResidue := by
  have hhalf : HalfPlaneRegular canonicalKernel := by
    intro π τ w hw
    have hbase := euler_base_factor_regular π τ w (by linarith)
    by_cases hπτ : π = τ
    · subst hπτ
      have heq : canonicalKernel π π = fun z => (z - 1)⁻¹ * eulerBaseFactor π π z := by
        funext z
        simp [canonicalKernel]
      rw [heq]
      have hw_ne : w - 1 ≠ 0 := fun hsub => by
        have hre : (w - 1).re = 0 := by rw [hsub, Complex.zero_re]
        simp at hre
        linarith
      exact ⟨(((continuousAt_id.sub continuousAt_const).inv₀ hw_ne)).mul hbase.2.1,
        mul_ne_zero (inv_ne_zero hw_ne) hbase.2.2⟩
    · have heq : canonicalKernel π τ = eulerBaseFactor π τ := by
        funext z
        simp [canonicalKernel, hπτ]
      rw [heq]
      exact hbase.2
  have hoff : OffDiagNonvanish canonicalKernel := by
    intro π τ w hπτ hw
    have heq : canonicalKernel π τ = eulerBaseFactor π τ := by
      funext z
      simp [canonicalKernel, hπτ]
    rw [heq]
    have hbase := euler_base_factor_regular π τ w (by linarith)
    exact punctured_pole_order_of_continuousAt (eulerBaseFactor π τ) w hbase.2.1 hbase.2.2
  have hdiag : DiagSimplePole canonicalKernel canonicalResidue := by
    intro τ
    have hbase1 := euler_base_factor_regular τ τ 1 (by simp)
    refine ⟨hbase1.2.2, ?_⟩
    have hev : (fun s : ℂ => (s - 1) ^ 1 * canonicalKernel τ τ s) =ᶠ[nhdsWithin 1 {1}ᶜ]
        eulerBaseFactor τ τ := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
      simp only [pow_one, canonicalKernel, ↓reduceIte]
      exact mul_inv_cancel_left₀ hsub_ne (eulerBaseFactor τ τ s)
    exact (tendsto_punctured_of_continuousAt hbase1.2.1).congr' hev.symm
  exact ⟨hhalf, hoff, hdiag⟩
/-- Existential non-vacuity of `HalfPlaneRegular`, `OffDiagNonvanish`, `DiagSimplePole`,
`RankinSelbergPartial`, and `PuncturedPoleOrder`. -/
theorem exists_rankin_selberg_specs :
    (∃ K : ℕ → ℕ → ℂ → ℂ, HalfPlaneRegular K ∧ OffDiagNonvanish K) ∧
      (∃ (K : ℕ → ℕ → ℂ → ℂ) (R : ℕ → ℂ), DiagSimplePole K R ∧ RankinSelbergPartial K R) := by
  have hrs := canonical_kernel_rankin_selberg
  exact ⟨⟨canonicalKernel, hrs.1, hrs.2.1⟩, ⟨canonicalKernel, canonicalResidue, hrs.2.2, hrs⟩⟩
/-- Existential non-vacuity of `PuncturedPoleOrder` at pole order $2$. -/
theorem exists_punctured_pole_order :
    ∃ (L : ℂ → ℂ) (c : ℂ), PuncturedPoleOrder L (3 / 2 : ℂ) 2 c := by
  have hpole := minimal_shift_peeling canonicalKernel canonicalResidue
    canonical_kernel_rankin_selberg spehMultThree (by simp [spehMultThree]) 1
  have hrp : rightmostPole spehMultThree (by simp [spehMultThree]) = (3 / 2 : ℂ) := by
    unfold rightmostPole
    rw [ground_ranks_and_abscissae.2.2.1]
    push_cast
    ring
  have hmc : minimalCount spehMultThree (by simp [spehMultThree]) 1 = 2 := by
    unfold minimalCount shiftMatchCount
    rw [ground_ranks_and_abscissae.2.2.1]
    have h1 := (cite_true (summandSpehLow.cusp = 1 ∧ summandSpehLow.shift = -1 / 2)).mpr ⟨rfl, rfl⟩
    have h2 := (cite_false (summandSpehHigh.cusp = 1 ∧ summandSpehHigh.shift = -1 / 2)).mpr
      (by simp [summandSpehHigh])
    simp only [spehMultThree, List.filter_cons, List.filter_nil]
    rw [h1, h2]
    simp
  rw [hrp, hmc] at hpole
  exact ⟨isobaricProduct canonicalKernel spehMultThree 1,
    peelingLimit canonicalKernel canonicalResidue spehMultThree (by simp [spehMultThree]) 1,
    hpole⟩
/-- Ground verification of exact pole multiplicities $m = 1$, $m = 2$, and $m = 0$ at $s_0 = 3/2$
plus finite-set Euler-factor stripping over `{0, 1} : Set (Fin 3)` via `groundPlaceSatake`. -/
theorem ground_peeling_multiplicities :
    PuncturedPoleOrder (isobaricProduct canonicalKernel spehLadderTwo 1) (3 / 2 : ℂ) 1
        (peelingLimit canonicalKernel canonicalResidue spehLadderTwo
          (by simp [spehLadderTwo]) 1) ∧
      PuncturedPoleOrder (isobaricProduct canonicalKernel spehMultThree 1) (3 / 2 : ℂ) 2
        (peelingLimit canonicalKernel canonicalResidue spehMultThree
          (by simp [spehMultThree]) 1) ∧
      PuncturedPoleOrder
        (modifyOutsideSet ({0, 1} : Set (Fin 3))
          (isobaricProduct canonicalKernel spehLadderTwo 2)
          (fun v => pairInvFactor (groundPlaceSatake v) (-1 / 2)))
        (3 / 2 : ℂ) 0
        (peelingLimit canonicalKernel canonicalResidue spehLadderTwo
          (by simp [spehLadderTwo]) 2 *
          ∏ v ∈ (Set.toFinite ({0, 1} : Set (Fin 3))).toFinset,
            pairInvFactor (groundPlaceSatake v) (-1 / 2) (3 / 2 : ℂ)) := by
  have hrs := canonical_kernel_rankin_selberg
  have hmin2 : minimalShift spehLadderTwo (by simp [spehLadderTwo]) = -1 / 2 := by
    simp [minimalShift, spehLadderTwo, summandSpehLow, summandSpehHigh]
    norm_num
  have hrp2 := ground_ranks_and_abscissae.2.2.2
  have h1_low :=
    (cite_true (summandSpehLow.cusp = 1 ∧ summandSpehLow.shift = -1 / 2)).mpr ⟨rfl, rfl⟩
  have h1_high := (cite_false (summandSpehHigh.cusp = 1 ∧ summandSpehHigh.shift = -1 / 2)).mpr
    (by simp [summandSpehHigh])
  have h2_low := (cite_false (summandSpehLow.cusp = 2 ∧ summandSpehLow.shift = -1 / 2)).mpr
    (by simp [summandSpehLow])
  have h2_high := (cite_false (summandSpehHigh.cusp = 2 ∧ summandSpehHigh.shift = -1 / 2)).mpr
    (by norm_num [summandSpehHigh])
  have hmc_lad_1 : minimalCount spehLadderTwo (by simp [spehLadderTwo]) 1 = 1 := by
    unfold minimalCount shiftMatchCount
    rw [hmin2]
    simp only [spehLadderTwo, List.filter_cons, List.filter_nil]
    rw [h1_low, h1_high]
    simp
  have hmc_lad_2 : minimalCount spehLadderTwo (by simp [spehLadderTwo]) 2 = 0 := by
    unfold minimalCount shiftMatchCount
    rw [hmin2]
    simp only [spehLadderTwo, List.filter_cons, List.filter_nil]
    rw [h2_low, h2_high]
    simp
  have hmc_mult_1 : minimalCount spehMultThree (by simp [spehMultThree]) 1 = 2 := by
    unfold minimalCount shiftMatchCount
    rw [ground_ranks_and_abscissae.2.2.1]
    simp only [spehMultThree, List.filter_cons, List.filter_nil]
    rw [h1_low, h1_high]
    simp
  have hrp3 : rightmostPole spehMultThree (by simp [spehMultThree]) = (3 / 2 : ℂ) := by
    unfold rightmostPole
    rw [ground_ranks_and_abscissae.2.2.1]
    push_cast
    ring
  have hp1 := minimal_shift_peeling canonicalKernel canonicalResidue hrs
    spehLadderTwo (by simp [spehLadderTwo]) 1
  rw [hrp2, hmc_lad_1] at hp1
  have hp2 := minimal_shift_peeling canonicalKernel canonicalResidue hrs
    spehMultThree (by simp [spehMultThree]) 1
  rw [hrp3, hmc_mult_1] at hp2
  have hp0 := minimal_shift_peeling canonicalKernel canonicalResidue hrs
    spehLadderTwo (by simp [spehLadderTwo]) 2
  rw [hrp2, hmc_lad_2] at hp0
  have hstrip := strip_euler_factors_preserves_pole ({0, 1} : Set (Fin 3))
    (isobaricProduct canonicalKernel spehLadderTwo 2) groundPlaceSatake (-1 / 2) (3 / 2 : ℂ) 0
    (peelingLimit canonicalKernel canonicalResidue spehLadderTwo (by simp [spehLadderTwo]) 2)
    hp0 (fun v _hv => ground_place_satake_unitary v) (by norm_num)
  exact ⟨hp1, hp2, hstrip⟩

end NumberTheory.Automorphic.MinimalShiftDetector
