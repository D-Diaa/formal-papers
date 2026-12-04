module

public import PaperLib.Analysis.ValleePoussin.Mean
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.NormedSpace.NearlyUniformConvexity
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Generalized de la Vallée-Poussin and Cesàro Sequence Spaces `V_λ(p)` and `ces_p`

This module develops variable- and constant-exponent generalized de la Vallée-Poussin
`p`-summable sequence spaces on any seminormed/normed abelian group `E`, specializing to the
classical Cesàro sequence spaces `ces_p` (`cesaroWeight`).

## Main declarations
* `MemVpVarLp`, `memVpVarLp_iff`, `memVpVarLp_const_iff`: variable-exponent membership predicate
  `∑' k, (vpAbsMean lam x k) ^ (q k) < ∞` (`Summable`).
* `MemVpLp`, `memVpLp_def`, `memVpLp_iff`, `memVpLp_iff_memVpVarLp`, `memVpLp_cesaroWeight_iff`:
  constant-exponent membership predicate, closure laws (`MemVpLp.zero`, `MemVpLp.neg`,
  `MemVpLp.smul`, `MemVpLp.add`, `MemVpLp.sub`, `MemVpLp.of_norm_le`), `memVpLp_single`, and
  `vpLpSubmodule`.
* `vpModular`, `vpModular_def`, `vpModular_nonneg`, `vpModular_zero`, `vpModular_neg`,
  `vpModular_smul`, `vpModular_mono`, `vpModular_add_rpow_le`: convex modular and Minkowski
  inequality via `lp`.
* `ValleePoussinLp`, `CesaroLp`, `ValleePoussinLp.ext`, `NormedAddCommGroup`, `NormedSpace`,
  `CompleteSpace`: canonical Banach sequence space `V_λ(p)` and `ces_p`.
* `ValleePoussinLp.norm_def`, `ValleePoussinLp.norm_rpow_eq_vpModular`,
  `ValleePoussinLp.vpModular_le_one_iff_norm_le_one`,
  `ValleePoussinLp.vpModular_eq_one_iff_norm_eq_one`, `ValleePoussinLp.vpAbsMean_le_norm`,
  `ValleePoussinLp.norm_apply_le_lam_mul_norm`: norm, modular, and coordinate estimates.
* `ValleePoussinLp.evalCLM`, `ValleePoussinLp.evalCLM_apply`, `ValleePoussinLp.norm_evalCLM_le`,
  `ValleePoussinLp.tendsto_weak_eval`, `ValleePoussinLp.tendsto_apply_of_tendsto_weak`:
  continuous coordinate evaluations and weak-to-coordinate convergence.
* `ValleePoussinLp.single`, `ValleePoussinLp.single_apply`, `ValleePoussinLp.norm_single_pos`,
  `ValleePoussinLp.norm_single_zero`, `ValleePoussinLp.norm_single_zero_one_pos_and_zero`,
  `ValleePoussinLp.cesaroLp_norm_witnesses`: coordinate unit vectors and non-vacuity witnesses.
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Variable- and constant-exponent membership predicates -/

section Membership

variable {E : Type*} [SeminormedAddCommGroup E] {lam q : ℕ → ℝ} {p : ℝ} {x y : ℕ → E}

/-- Variable-exponent generalized de la Vallée-Poussin membership:
`Summable (fun k ↦ (vpAbsMean lam x k) ^ (q k))`. -/
def MemVpVarLp (lam q : ℕ → ℝ) (x : ℕ → E) : Prop :=
  Summable fun k ↦ (vpAbsMean lam x k) ^ (q k)

/-- Characterization of variable-exponent membership `MemVpVarLp`. -/
@[simp, grind =]
theorem memVpVarLp_iff (lam q : ℕ → ℝ) (x : ℕ → E) :
    MemVpVarLp lam q x ↔ Summable fun k ↦ (vpAbsMean lam x k) ^ (q k) :=
  Iff.rfl

/-- Constant-exponent specialization of `MemVpVarLp`. -/
theorem memVpVarLp_const_iff (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    MemVpVarLp lam (fun _ ↦ p) x ↔ Summable fun k ↦ (vpAbsMean lam x k) ^ p :=
  Iff.rfl

/-- Constant-exponent generalized de la Vallée-Poussin `p`-summability:
`Summable (fun k ↦ (vpAbsMean lam x k) ^ p)`. -/
def MemVpLp (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) : Prop :=
  Summable fun k ↦ (vpAbsMean lam x k) ^ p

/-- Definitional characterization of `MemVpLp`. -/
theorem memVpLp_def (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    MemVpLp lam p x ↔ Summable fun k ↦ (vpAbsMean lam x k) ^ p :=
  Iff.rfl

/-- Equivalence characterizing `MemVpLp`. -/
@[simp, grind =]
theorem memVpLp_iff (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    MemVpLp lam p x ↔ Summable fun k ↦ (vpAbsMean lam x k) ^ p :=
  Iff.rfl

/-- Constant-exponent membership `MemVpLp` coincides with `MemVpVarLp` for constant exponent. -/
theorem memVpLp_iff_memVpVarLp (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    MemVpLp lam p x ↔ MemVpVarLp lam (fun _ ↦ p) x :=
  Iff.rfl

/-- Characterization of Cesàro `p`-summability (`cesaroWeight`). -/
theorem memVpLp_cesaroWeight_iff (p : ℝ) (x : ℕ → E) :
    MemVpLp cesaroWeight p x ↔
      Summable fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), ‖x j‖) ^ p := by
  simp only [memVpLp_iff, vpAbsMean_def, vpBlock_cesaroWeight, cesaroWeight_apply]

/-- The zero sequence belongs to `MemVpLp lam p` whenever `p ≠ 0`. -/
theorem MemVpLp.zero (lam : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) : MemVpLp lam p (0 : ℕ → E) := by
  rw [memVpLp_iff]
  simp only [vpAbsMean_zero, Real.zero_rpow hp]
  exact summable_zero

/-- `MemVpLp` is closed under negation. -/
theorem MemVpLp.neg (hx : MemVpLp lam p x) : MemVpLp lam p (-x) := by
  rw [memVpLp_iff] at hx ⊢
  simpa only [vpAbsMean_neg] using hx

/-- `MemVpLp` is closed under scalar multiplication over any normed field `𝕜`. -/
theorem MemVpLp.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hlam : ∀ k, 0 ≤ lam k) (c : 𝕜) (hx : MemVpLp lam p x) : MemVpLp lam p (c • x) := by
  rw [memVpLp_iff] at hx ⊢
  have heq : (fun k ↦ (vpAbsMean lam (c • x) k) ^ p) =
      fun k ↦ ‖c‖ ^ p * (vpAbsMean lam x k) ^ p := by
    ext k
    rw [vpAbsMean_smul, Real.mul_rpow (norm_nonneg c) (vpAbsMean_nonneg (hlam k) x)]
  rw [heq]
  exact hx.mul_left _

/-- `MemVpLp` is closed under addition for `1 ≤ p` and nonnegative weights. -/
theorem MemVpLp.add (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p)
    (hx : MemVpLp lam p x) (hy : MemVpLp lam p y) : MemVpLp lam p (x + y) := by
  rw [memVpLp_iff] at hx hy ⊢
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam k) _) p)
    (fun k ↦ ?_) ((hx.add hy).mul_left (2 ^ (p - 1)))
  have h1 : (vpAbsMean lam (x + y) k) ^ p ≤ (vpAbsMean lam x k + vpAbsMean lam y k) ^ p :=
    Real.rpow_le_rpow (vpAbsMean_nonneg (hlam k) _) (vpAbsMean_add_le (hlam k) x y) hp0
  have h2 := Real.abs_add_rpow_le_two_rpow_sub_one_mul_add hp
    (vpAbsMean lam x k) (vpAbsMean lam y k)
  rw [abs_of_nonneg (add_nonneg (vpAbsMean_nonneg (hlam k) x) (vpAbsMean_nonneg (hlam k) y)),
    abs_of_nonneg (vpAbsMean_nonneg (hlam k) x),
    abs_of_nonneg (vpAbsMean_nonneg (hlam k) y)] at h2
  exact h1.trans h2

/-- `MemVpLp` is closed under subtraction for `1 ≤ p` and nonnegative weights. -/
theorem MemVpLp.sub (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p)
    (hx : MemVpLp lam p x) (hy : MemVpLp lam p y) : MemVpLp lam p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hlam hp hy.neg

/-- Domination by a sequence in `MemVpLp` preserves membership for `0 ≤ p` and `0 ≤ lam`. -/
theorem MemVpLp.of_norm_le {F : Type*} [SeminormedAddCommGroup F] {y : ℕ → F}
    (hlam : ∀ k, 0 ≤ lam k) (hp : 0 ≤ p) (hxy : ∀ j, ‖x j‖ ≤ ‖y j‖) (hy : MemVpLp lam p y) :
    MemVpLp lam p x := by
  rw [memVpLp_iff] at hy ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam k) _) p)
    (fun k ↦ Real.rpow_le_rpow (vpAbsMean_nonneg (hlam k) _)
      (vpAbsMean_mono (hlam k) fun j _ ↦ hxy j) hp) hy

/-- Every coordinate unit vector `Pi.single i v` belongs to `MemVpLp lam p` when `1 < p` and
`lam` is a generalized de la Vallée-Poussin weight. -/
theorem memVpLp_single (hlam : IsValleePoussinWeight lam) (hp : 1 < p) (i : ℕ) (v : E) :
    MemVpLp lam p (Pi.single i v : ℕ → E) := by
  rw [memVpLp_iff]
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  let g : ℕ → ℝ := fun k ↦ if i ≤ k then ‖v‖ ^ p * ((((k - i + 1 : ℕ) : ℝ) ^ p)⁻¹) else 0
  have hg_sum : Summable g := by
    have hbase : Summable (fun m : ℕ ↦ ((m : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.2 hp
    have hshift : Summable (fun m : ℕ ↦ ‖v‖ ^ p * (((m + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      ((summable_nat_add_iff 1).2 hbase).mul_left (‖v‖ ^ p)
    rw [← summable_nat_add_iff i]
    refine hshift.congr fun m ↦ ?_
    simp [g]
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam.nonneg k) _) p) (fun k ↦ ?_) hg_sum
  classical
  have hsum : ∑ j ∈ vpBlock lam k, ‖(Pi.single i v : ℕ → E) j‖ =
      if i ∈ vpBlock lam k then ‖v‖ else 0 := by
    have heq : ∀ j ∈ vpBlock lam k,
        ‖(Pi.single i v : ℕ → E) j‖ = if j = i then ‖v‖ else 0 := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
  by_cases hi : i ∈ vpBlock lam k
  · have hik : i ≤ k := le_of_mem_vpBlock hi
    have hlow : (k : ℝ) - lam k + 1 ≤ (i : ℝ) := sub_add_one_le_of_mem_vpBlock hi
    have hlam_ge : ((k - i + 1 : ℕ) : ℝ) ≤ lam k := by
      have : ((k - i + 1 : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hik, Nat.cast_one]
      linarith
    have hpos : (0 : ℝ) < ((k - i + 1 : ℕ) : ℝ) := by positivity
    have hmean : vpAbsMean lam (Pi.single i v : ℕ → E) k ≤
        ‖v‖ * (((k - i + 1 : ℕ) : ℝ)⁻¹) := by
      rw [vpAbsMean_def, hsum, ite_eq_left hi, mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hlam_ge) (norm_nonneg v)
    calc (vpAbsMean lam (Pi.single i v : ℕ → E) k) ^ p
        ≤ (‖v‖ * (((k - i + 1 : ℕ) : ℝ)⁻¹)) ^ p :=
          Real.rpow_le_rpow (vpAbsMean_nonneg (hlam.nonneg k) _) hmean hp0
      _ = ‖v‖ ^ p * ((((k - i + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
          rw [Real.mul_rpow (norm_nonneg v) (inv_nonneg.2 hpos.le), Real.inv_rpow hpos.le]
      _ = g k := by simp [g, hik]
  · have hzero : vpAbsMean lam (Pi.single i v : ℕ → E) k = 0 := by
      rw [vpAbsMean_def, hsum, ite_eq_right hi, mul_zero]
    rw [hzero, Real.zero_rpow (zero_lt_one.trans hp).ne']
    dsimp only [g]
    split_ifs <;> positivity

end Membership

section VpLpSubmodule

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `𝕜`-submodule of generalized de la Vallée-Poussin `p`-summable sequences in `ℕ → E`. -/
def vpLpSubmodule (lam : ℕ → ℝ) (p : ℝ) (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p) :
    Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpLp lam p x}, fun hx hy ↦ hx.add hlam hp hy⟩,
      MemVpLp.zero lam (zero_lt_one.trans_le hp).ne'⟩,
    fun c _ hx ↦ hx.smul hlam c⟩

variable {𝕜 E}

@[simp, grind =]
theorem mem_vpLpSubmodule_iff {lam : ℕ → ℝ} {p : ℝ} {hlam : ∀ k, 0 ≤ lam k} {hp : 1 ≤ p}
    {x : ℕ → E} : x ∈ vpLpSubmodule 𝕜 E lam p hlam hp ↔ MemVpLp lam p x :=
  Iff.rfl

end VpLpSubmodule

/-! ### Convex modular and Minkowski inequality via `lp` -/

section Modular

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ} {x y : ℕ → E}

/-- The generalized de la Vallée-Poussin `p`-modular `∑' k, (vpAbsMean lam x k) ^ p`. -/
noncomputable def vpModular (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) : ℝ :=
  ∑' k, (vpAbsMean lam x k) ^ p

/-- Definitional formula for `vpModular`. -/
theorem vpModular_def (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    vpModular lam p x = ∑' k, (vpAbsMean lam x k) ^ p := by
  rfl

/-- Nonnegativity of `vpModular` when `0 ≤ lam k` for all `k`. -/
theorem vpModular_nonneg (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (x : ℕ → E) :
    0 ≤ vpModular lam p x :=
  tsum_nonneg fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam k) x) p

/-- The modular of the zero sequence vanishes whenever `p ≠ 0`. -/
@[simp, grind =]
theorem vpModular_zero (lam : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    vpModular lam p (0 : ℕ → E) = 0 := by
  simp [vpModular, Real.zero_rpow hp]

/-- Negation invariance of `vpModular`. -/
@[simp, grind =]
theorem vpModular_neg (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    vpModular lam p (-x) = vpModular lam p x := by
  simp [vpModular]

/-- Positive `p`-homogeneity of `vpModular` under scalar multiplication over any normed field. -/
theorem vpModular_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (c : 𝕜) (x : ℕ → E) :
    vpModular lam p (c • x) = ‖c‖ ^ p * vpModular lam p x := by
  rw [vpModular_def, vpModular_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [vpAbsMean_smul, Real.mul_rpow (norm_nonneg c) (vpAbsMean_nonneg (hlam k) x)]

/-- Monotonicity of `vpModular` under coordinatewise norm domination. -/
theorem vpModular_mono {F : Type*} [SeminormedAddCommGroup F] {y : ℕ → F}
    (hlam : ∀ k, 0 ≤ lam k) (hp : 0 ≤ p) (hxy : ∀ j, ‖x j‖ ≤ ‖y j‖)
    (hy : MemVpLp lam p y) : vpModular lam p x ≤ vpModular lam p y := by
  have hx : MemVpLp lam p x := hy.of_norm_le hlam hp hxy
  exact hx.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow (vpAbsMean_nonneg (hlam k) x)
    (vpAbsMean_mono (hlam k) fun j _ ↦ hxy j) hp) hy

private lemma toLp_vpAbsMean_memℓp (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p)
    (hx : MemVpLp lam p x) : Memℓp (vpAbsMean lam x) (ENNReal.ofReal p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
    exact zero_lt_one.trans_le hp
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  refine (memVpLp_iff lam p x).1 hx |>.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam k) x)]

private lemma norm_toLp_vpAbsMean (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p)
    (hx : MemVpLp lam p x) :
    ‖(⟨vpAbsMean lam x, toLp_vpAbsMean_memℓp hlam hp hx⟩ :
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))‖ = (vpModular lam p x) ^ (1 / p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0]; exact zero_lt_one.trans_le hp
  rw [lp.norm_eq_tsum_rpow hp_pos, ENNReal.toReal_ofReal hp0, vpModular_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam k) x)]

/-- **Minkowski inequality for `vpModular`** proved via `lp.norm_mono` and `lp.norm_add_le`:
for `1 ≤ p` and nonnegative weights `lam`,
`(vpModular lam p (x + y)) ^ (1 / p) ≤ (vpModular lam p x) ^ (1 / p) +
(vpModular lam p y) ^ (1 / p)`. -/
theorem vpModular_add_rpow_le (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p)
    (hx : MemVpLp lam p x) (hy : MemVpLp lam p y) :
    (vpModular lam p (x + y)) ^ (1 / p) ≤
      (vpModular lam p x) ^ (1 / p) + (vpModular lam p y) ^ (1 / p) := by
  let q : ENNReal := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let lx : lp (fun _ : ℕ ↦ ℝ) q := ⟨vpAbsMean lam x, toLp_vpAbsMean_memℓp hlam hp hx⟩
  let ly : lp (fun _ : ℕ ↦ ℝ) q := ⟨vpAbsMean lam y, toLp_vpAbsMean_memℓp hlam hp hy⟩
  let lxy : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨vpAbsMean lam (x + y), toLp_vpAbsMean_memℓp hlam hp (hx.add hlam hp hy)⟩
  have hmono : ‖lxy‖ ≤ ‖lx + ly‖ := by
    refine lp.norm_mono hq0 fun k ↦ ?_
    change ‖vpAbsMean lam (x + y) k‖ ≤ ‖vpAbsMean lam x k + vpAbsMean lam y k‖
    rw [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam k) _),
      Real.norm_of_nonneg (add_nonneg (vpAbsMean_nonneg (hlam k) x)
        (vpAbsMean_nonneg (hlam k) y))]
    exact vpAbsMean_add_le (hlam k) x y
  have htri : ‖lxy‖ ≤ ‖lx‖ + ‖ly‖ := hmono.trans (norm_add_le lx ly)
  simpa only [lxy, lx, ly, q, norm_toLp_vpAbsMean hlam hp hx, norm_toLp_vpAbsMean hlam hp hy,
    norm_toLp_vpAbsMean hlam hp (hx.add hlam hp hy)] using htri

end Modular

/-! ### Canonical Banach space `ValleePoussinLp` and `CesaroLp` -/

/-- The generalized de la Vallée-Poussin `p`-summable sequence space `V_λ(p)` with values in `E`.
-/
def ValleePoussinLp (E : Type*) [SeminormedAddCommGroup E] (lam : ℕ → ℝ) (p : ℝ) : Type _ :=
  { x : ℕ → E // MemVpLp lam p x }

/-- The classical Cesàro sequence space `ces_p(E) = V_{cesaroWeight}(p)`. -/
abbrev CesaroLp (E : Type*) [SeminormedAddCommGroup E] (p : ℝ) :=
  ValleePoussinLp E cesaroWeight p

namespace ValleePoussinLp

section Basic

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}

/-- Construct an element of `ValleePoussinLp E lam p` from a sequence and its membership proof. -/
def mk (x : ℕ → E) (hx : MemVpLp lam p x) : ValleePoussinLp E lam p :=
  ⟨x, hx⟩

/-- Coercion from `ValleePoussinLp E lam p` to sequences `ℕ → E`. -/
instance instCoeFun : CoeFun (ValleePoussinLp E lam p) (fun _ ↦ ℕ → E) where
  coe x := Subtype.val x

/-- Every element of `ValleePoussinLp E lam p` satisfies `MemVpLp lam p`. -/
theorem memVpLp (x : ValleePoussinLp E lam p) : MemVpLp lam p x :=
  Subtype.property x

/-- Extensionality for `ValleePoussinLp`: two elements with the same coordinates are equal. -/
@[ext]
theorem ext {x y : ValleePoussinLp E lam p} (h : ∀ j, x j = y j) : x = y :=
  Subtype.ext (funext h)

@[simp]
theorem mk_apply (x : ℕ → E) (hx : MemVpLp lam p x) (j : ℕ) :
    (mk x hx : ValleePoussinLp E lam p) j = x j := by
  rfl

/-- Negation on `ValleePoussinLp E lam p`. -/
instance instNeg : Neg (ValleePoussinLp E lam p) where
  neg x := mk (-x) x.memVpLp.neg

theorem coe_neg (x : ValleePoussinLp E lam p) : ((-x : ValleePoussinLp E lam p) : ℕ → E) = -x := by
  rfl

@[simp]
theorem neg_apply (x : ValleePoussinLp E lam p) (j : ℕ) : (-x) j = -x j := by
  rfl

/-- Norm on `ValleePoussinLp E lam p`, given by `(vpModular lam p x) ^ (1 / p)`. -/
noncomputable instance instNorm : Norm (ValleePoussinLp E lam p) where
  norm x := (vpModular lam p x) ^ (1 / p)

/-- Definitional formula for the norm on `ValleePoussinLp`. -/
theorem norm_def (x : ValleePoussinLp E lam p) : ‖x‖ = (vpModular lam p x) ^ (1 / p) := by
  rfl

end Basic

section ZeroInst

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ} [hp : Fact (1 ≤ p)]

/-- Zero element of `ValleePoussinLp E lam p`. -/
instance instZero : Zero (ValleePoussinLp E lam p) where
  zero := mk 0 (MemVpLp.zero lam (zero_lt_one.trans_le hp.out).ne')

theorem coe_zero : ((0 : ValleePoussinLp E lam p) : ℕ → E) = 0 := by
  rfl

@[simp]
theorem zero_apply (j : ℕ) : (0 : ValleePoussinLp E lam p) j = 0 := by
  rfl

end ZeroInst

section SMulInst

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}
variable [hlam : Fact (IsValleePoussinWeight lam)]

/-- Scalar multiplication on `ValleePoussinLp E lam p` over any normed field `𝕜`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    SMul 𝕜 (ValleePoussinLp E lam p) where
  smul c x := mk (c • x) (x.memVpLp.smul hlam.out.nonneg c)

theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (x : ValleePoussinLp E lam p) :
    ((c • x : ValleePoussinLp E lam p) : ℕ → E) = c • (x : ℕ → E) := by
  rfl

@[simp]
theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (x : ValleePoussinLp E lam p) (j : ℕ) : (c • x) j = c • x j := by
  rfl

end SMulInst

section Algebra

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}
variable [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

/-- Addition on `ValleePoussinLp E lam p`. -/
instance instAdd : Add (ValleePoussinLp E lam p) where
  add x y := mk (x + y) (x.memVpLp.add hlam.out.nonneg hp.out y.memVpLp)

/-- Subtraction on `ValleePoussinLp E lam p`. -/
instance instSub : Sub (ValleePoussinLp E lam p) where
  sub x y := mk (x - y) (x.memVpLp.sub hlam.out.nonneg hp.out y.memVpLp)

theorem coe_add (x y : ValleePoussinLp E lam p) :
    ((x + y : ValleePoussinLp E lam p) : ℕ → E) = (x : ℕ → E) + (y : ℕ → E) := by
  rfl

theorem coe_sub (x y : ValleePoussinLp E lam p) :
    ((x - y : ValleePoussinLp E lam p) : ℕ → E) = (x : ℕ → E) - (y : ℕ → E) := by
  rfl

@[simp]
theorem add_apply (x y : ValleePoussinLp E lam p) (j : ℕ) : (x + y) j = x j + y j := by
  rfl

@[simp]
theorem sub_apply (x y : ValleePoussinLp E lam p) (j : ℕ) : (x - y) j = x j - y j := by
  rfl

/-- Additive commutative group structure on `ValleePoussinLp E lam p`. -/
instance instAddCommGroup : AddCommGroup (ValleePoussinLp E lam p) where
  add_assoc a b c := by ext j; exact add_assoc (a j) (b j) (c j)
  zero_add a := by ext j; exact zero_add (a j)
  add_zero a := by ext j; exact add_zero (a j)
  neg_add_cancel a := by ext j; exact neg_add_cancel (a j)
  add_comm a b := by ext j; exact add_comm (a j) (b j)
  sub_eq_add_neg a b := by ext j; exact sub_eq_add_neg (a j) (b j)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Module structure on `ValleePoussinLp E lam p` over any normed field `𝕜`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Module 𝕜 (ValleePoussinLp E lam p) where
  one_smul x := by ext j; exact one_smul 𝕜 (x j)
  mul_smul a b x := by ext j; exact mul_smul a b (x j)
  smul_zero a := by ext j; exact smul_zero a
  smul_add a x y := by ext j; exact smul_add a (x j) (y j)
  add_smul a b x := by ext j; exact add_smul a b (x j)
  zero_smul x := by ext j; exact zero_smul 𝕜 (x j)

end Algebra

section Normed

variable {E : Type*} [NormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}
variable [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

/-- The canonical `NormedAddCommGroup` structure on `ValleePoussinLp E lam p`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ValleePoussinLp E lam p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        have hp0 : 0 < p := zero_lt_one.trans_le hp.out
        rw [norm_def, coe_zero, vpModular_zero lam hp0.ne']
        exact Real.zero_rpow (one_div_ne_zero hp0.ne')
      neg' := fun x ↦ by rw [norm_def, norm_def, coe_neg, vpModular_neg]
      add_le' := fun x y ↦ by
        rw [norm_def, norm_def, norm_def, coe_add]
        exact vpModular_add_rpow_le hlam.out.nonneg hp.out x.memVpLp y.memVpLp
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hp0 : 0 < p := zero_lt_one.trans_le hp.out
        have hmod0 : vpModular lam p x = 0 := by
          have h1 : (vpModular lam p x) ^ (1 / p) = 0 := hx
          have h2 := congrArg (fun t : ℝ ↦ t ^ p) h1
          rw [← Real.rpow_mul (vpModular_nonneg hlam.out.nonneg p x),
            one_div_mul_cancel hp0.ne', Real.rpow_one, Real.zero_rpow hp0.ne'] at h2
          exact h2
        have hterm : ∀ k, (vpAbsMean lam x k) ^ p = 0 := by
          have hsum : HasSum (fun k ↦ (vpAbsMean lam x k) ^ p) 0 := by
            rw [← hmod0, vpModular_def]
            exact x.memVpLp.hasSum
          intro k
          have hall := (hasSum_zero_iff_of_nonneg
            (fun j ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam.out.nonneg j) x) p)).1 hsum
          exact congrFun hall k
        ext j
        have hmean0 : vpAbsMean lam x j = 0 :=
          (Real.rpow_eq_zero (vpAbsMean_nonneg (hlam.out.nonneg j) x) hp0.ne').1 (hterm j)
        exact eq_zero_of_vpAbsMean_eq_zero (hlam.out.pos j)
          (hlam.out.self_mem_vpBlock j) hmean0 }

/-- The `p`-th power of the norm equals the modular `vpModular lam p x`. -/
theorem norm_rpow_eq_vpModular (x : ValleePoussinLp E lam p) :
    ‖x‖ ^ p = vpModular lam p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [norm_def, ← Real.rpow_mul (vpModular_nonneg hlam.out.nonneg p x),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Unit-ball equivalence between the modular and the norm. -/
theorem vpModular_le_one_iff_norm_le_one (x : ValleePoussinLp E lam p) :
    vpModular lam p x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [← norm_rpow_eq_vpModular]
  calc ‖x‖ ^ p ≤ 1 ↔ ‖x‖ ^ p ≤ (1 : ℝ) ^ p := by rw [Real.one_rpow]
    _ ↔ ‖x‖ ≤ 1 := Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one hp0

/-- Unit-sphere equivalence between the modular and the norm. -/
theorem vpModular_eq_one_iff_norm_eq_one (x : ValleePoussinLp E lam p) :
    vpModular lam p x = 1 ↔ ‖x‖ = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [← norm_rpow_eq_vpModular]
  constructor
  · intro h
    exact Real.rpow_left_injOn hp0.ne' (norm_nonneg x) zero_le_one
      (by simpa only [Real.one_rpow] using h)
  · intro h
    rw [h, Real.one_rpow]

/-- Every `k`-th absolute mean `vpAbsMean lam x k` is bounded by `‖x‖`. -/
theorem vpAbsMean_le_norm (x : ValleePoussinLp E lam p) (k : ℕ) :
    vpAbsMean lam x k ≤ ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [← Real.rpow_le_rpow_iff (vpAbsMean_nonneg (hlam.out.nonneg k) x) (norm_nonneg x) hp0,
    norm_rpow_eq_vpModular, vpModular_def]
  exact x.memVpLp.le_tsum k fun j _ ↦
    Real.rpow_nonneg (vpAbsMean_nonneg (hlam.out.nonneg j) x) p

/-- Each coordinate `x i` satisfies `‖x i‖ ≤ lam i * ‖x‖`. -/
theorem norm_apply_le_lam_mul_norm (x : ValleePoussinLp E lam p) (i : ℕ) :
    ‖x i‖ ≤ lam i * ‖x‖ :=
  (norm_apply_le_mul_vpAbsMean (hlam.out.pos i) (hlam.out.self_mem_vpBlock i) x).trans
    (mul_le_mul_of_nonneg_left (vpAbsMean_le_norm x i) (hlam.out.nonneg i))

/-- Norm homogeneity on `ValleePoussinLp E lam p` over any normed field `𝕜`. -/
noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (ValleePoussinLp E lam p) where
  norm_smul_le c x := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp.out
    have heq : ‖c • x‖ = ‖c‖ * ‖x‖ := by
      rw [norm_def, norm_def, coe_smul, vpModular_smul hlam.out.nonneg,
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
          (vpModular_nonneg hlam.out.nonneg p x),
        ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact heq.le

/-- Any bounded sequence converging coordinatewise has limit in `ValleePoussinLp` with norm bound.
-/
theorem memVpLp_and_norm_le_of_tendsto {ι : Type*} {F : Filter ι} [NeBot F]
    {u : ι → ValleePoussinLp E lam p} {y : ℕ → E} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᶠ n in F, ‖u n‖ ≤ C)
    (htend : ∀ j, Tendsto (fun n ↦ u n j) F (𝓝 (y j))) :
    ∃ hy : MemVpLp lam p y, ‖mk y hy‖ ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hfin (s : Finset ℕ) : ∑ k ∈ s, (vpAbsMean lam y k) ^ p ≤ C ^ p := by
    have ht_sum : Tendsto (fun n ↦ ∑ k ∈ s, (vpAbsMean lam (u n) k) ^ p) F
        (𝓝 (∑ k ∈ s, (vpAbsMean lam y k) ^ p)) :=
      tendsto_finsetSum s fun k _ ↦
        ((Real.continuous_rpow_const hp0.le).tendsto _).comp
          (tendsto_vpAbsMean_of_pointwise lam k fun j _ ↦ htend j)
    refine le_of_tendsto ht_sum (hu.mono fun n hn ↦ ?_)
    calc ∑ k ∈ s, (vpAbsMean lam (u n) k) ^ p
        ≤ vpModular lam p (u n) := (u n).memVpLp.sum_le_tsum s fun k _ ↦
          Real.rpow_nonneg (vpAbsMean_nonneg (hlam.out.nonneg k) _) p
      _ = ‖u n‖ ^ p := (norm_rpow_eq_vpModular (u n)).symm
      _ ≤ C ^ p := Real.rpow_le_rpow (norm_nonneg _) hn hp0.le
  have hy : MemVpLp lam p y :=
    summable_of_sum_le (fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam.out.nonneg k) y) p) hfin
  refine ⟨hy, ?_⟩
  rw [← Real.rpow_le_rpow_iff (norm_nonneg (mk y hy)) hC hp0,
    norm_rpow_eq_vpModular, vpModular_def]
  exact hy.tsum_le_of_sum_le hfin

/-- `ValleePoussinLp E lam p` is complete whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ValleePoussinLp E lam p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy (j : ℕ) : CauchySeq (fun n ↦ u n j) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hlam_pos : 0 < lam j := hlam.out.pos j
    obtain ⟨N, hN⟩ := hu (ε / lam j) (div_pos hε hlam_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← sub_apply]
    calc ‖(u m - u n) j‖ ≤ lam j * ‖u m - u n‖ := norm_apply_le_lam_mul_norm (u m - u n) j
      _ < lam j * (ε / lam j) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hlam_pos
      _ = ε := mul_div_cancel₀ ε hlam_pos.ne'
  choose y hy_tend using fun j ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy j)
  obtain ⟨C, hC⟩ := hu.isBounded_range.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hC _ ⟨0, rfl⟩)
  obtain ⟨hy_mem, _⟩ := memVpLp_and_norm_le_of_tendsto (u := u) (y := y) hC0
    (Eventually.of_forall fun n ↦ hC _ ⟨n, rfl⟩) hy_tend
  let yVp : ValleePoussinLp E lam p := mk y hy_mem
  refine ⟨yVp, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ∀ᶠ m in atTop, ‖u n - u m‖ ≤ ε / 2 :=
    eventually_atTop.2 ⟨N, fun m hm ↦ by simpa [dist_eq_norm] using (hN n hn m hm).le⟩
  have hdiff_tend : ∀ j, Tendsto (fun m ↦ (u n - u m) j) atTop (𝓝 ((u n - yVp) j)) :=
    fun j ↦ tendsto_const_nhds.sub (hy_tend j)
  obtain ⟨_, hle⟩ := memVpLp_and_norm_le_of_tendsto (u := fun m ↦ u n - u m)
    (y := (u n - yVp : ValleePoussinLp E lam p)) (half_pos hε).le hbound hdiff_tend
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end Normed

/-! ### Continuous coordinate evaluations and weak-to-coordinate convergence -/

section CoordinateEval

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {lam : ℕ → ℝ} {p : ℝ} [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

/-- Continuous `𝕜`-linear coordinate evaluation `x ↦ x i` on `ValleePoussinLp E lam p`. -/
noncomputable def evalCLM (i : ℕ) : ValleePoussinLp E lam p →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun x y ↦ add_apply x y i
      map_smul' := fun c x ↦ smul_apply c x i }
    (lam i) (fun x ↦ norm_apply_le_lam_mul_norm x i)

@[simp]
theorem evalCLM_apply (i : ℕ) (x : ValleePoussinLp E lam p) :
    evalCLM (𝕜 := 𝕜) (lam := lam) (p := p) i x = x i := by
  rfl

/-- Weak convergence in `ValleePoussinLp E lam p` implies weak convergence in `E` at every
coordinate `i` (tested against any `f : StrongDual 𝕜 E`). -/
theorem tendsto_weak_eval {ι : Type*} {F : Filter ι}
    {u : ι → ValleePoussinLp E lam p} {l : ValleePoussinLp E lam p}
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (ValleePoussinLp E lam p) (u n)) F
      (𝓝 (toWeakSpace 𝕜 (ValleePoussinLp E lam p) l)))
    (i : ℕ) (f : StrongDual 𝕜 E) :
    Tendsto (fun n ↦ f (u n i)) F (𝓝 (f (l i))) := by
  have h := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
    (f.comp (evalCLM (𝕜 := 𝕜) i))
  simpa only [ContinuousLinearMap.comp_apply, evalCLM_apply] using h

/-- Weak convergence in the scalar sequence space `ValleePoussinLp 𝕜 lam p` implies pointwise
coordinatewise convergence. -/
theorem tendsto_apply_of_tendsto_weak {ι : Type*} {F : Filter ι}
    {u : ι → ValleePoussinLp 𝕜 lam p} {l : ValleePoussinLp 𝕜 lam p}
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (ValleePoussinLp 𝕜 lam p) (u n)) F
      (𝓝 (toWeakSpace 𝕜 (ValleePoussinLp 𝕜 lam p) l)))
    (i : ℕ) : Tendsto (fun n ↦ u n i) F (𝓝 (l i)) := by
  simpa only [ContinuousLinearMap.id_apply] using
    tendsto_weak_eval hweak i (ContinuousLinearMap.id 𝕜 𝕜)

end CoordinateEval

section CoordinateEvalNorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {lam : ℕ → ℝ} {p : ℝ} [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

/-- Operator norm bound `‖evalCLM (𝕜 := 𝕜) i‖ ≤ lam i` over a nontrivially normed field `𝕜`. -/
theorem norm_evalCLM_le (i : ℕ) :
    ‖evalCLM (𝕜 := 𝕜) (E := E) (lam := lam) (p := p) i‖ ≤ lam i :=
  LinearMap.mkContinuous_norm_le _ (hlam.out.nonneg i) _

end CoordinateEvalNorm

/-! ### Coordinate unit vectors and non-vacuity witnesses -/

section Single

variable {E : Type*} [NormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}
variable [hlam : Fact (IsValleePoussinWeight lam)]

/-- The coordinate unit vector `Pi.single i v` viewed as an element of `ValleePoussinLp E lam p`
for `1 < p`. -/
noncomputable def single (hp : 1 < p) (i : ℕ) (v : E) : ValleePoussinLp E lam p :=
  mk (Pi.single i v) (memVpLp_single hlam.out hp i v)

@[simp]
theorem single_apply (hp : 1 < p) (i j : ℕ) (v : E) :
    (single (lam := lam) (p := p) hp i v) j = (Pi.single i v : ℕ → E) j := by
  rfl

variable [Fact (1 ≤ p)]

/-- Positive non-vacuity witness: for `1 < p` and `v ≠ 0`, `‖single hp i v‖ > 0`. -/
theorem norm_single_pos (hp : 1 < p) (i : ℕ) {v : E} (hv : v ≠ 0) :
    0 < ‖single (lam := lam) (p := p) hp i v‖ := by
  have hne : single (lam := lam) (p := p) hp i v ≠ 0 := by
    intro h
    have hi : (single (lam := lam) (p := p) hp i v) i = (0 : ValleePoussinLp E lam p) i :=
      congrArg (fun x : ValleePoussinLp E lam p ↦ x i) h
    rw [single_apply, Pi.single_eq_same, zero_apply] at hi
    exact hv hi
  exact norm_pos_iff.2 hne

/-- Zero-norm witness: `‖single hp i 0‖ = 0`. -/
theorem norm_single_zero (hp : 1 < p) (i : ℕ) :
    ‖single (E := E) (lam := lam) (p := p) hp i 0‖ = 0 := by
  have hz : single (E := E) (lam := lam) (p := p) hp i 0 = 0 := by
    ext j
    simp [single_apply]
  rw [hz, norm_zero]

/-- Concrete real non-vacuity witnesses on `ValleePoussinLp ℝ lam p` for `1 < p`:
`single hp 0 1` has strictly positive norm and `0` has norm `0`. -/
theorem norm_single_zero_one_pos_and_zero (hp : 1 < p) :
    0 < ‖single (E := ℝ) (lam := lam) (p := p) hp 0 (1 : ℝ)‖ ∧
      ‖(0 : ValleePoussinLp ℝ lam p)‖ = 0 :=
  ⟨norm_single_pos hp 0 one_ne_zero, norm_zero⟩

/-- Concrete non-vacuity witnesses on the classical Cesàro sequence space `CesaroLp ℝ p`
for `1 < p`. -/
theorem cesaroLp_norm_witnesses (hp : 1 < p) :
    0 < ‖(single (E := ℝ) (lam := cesaroWeight) (p := p) hp 0 (1 : ℝ) : CesaroLp ℝ p)‖ ∧
      ‖(0 : CesaroLp ℝ p)‖ = 0 :=
  ⟨norm_single_pos hp 0 one_ne_zero, norm_zero⟩

end Single

end ValleePoussinLp
