module

public import PaperLib.NumberTheory.DiophantineApproximation.CantorRealBase.Greedy
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Basic

/-!
# Quasi-Greedy Expansion of 1 and Parry's Criterion for Cantor Real Bases

This module develops the quasi-greedy expansion `d_β^*(1) = lim_{x → 1^-} d_β(x)`, the set
`D_β = {d_β(x) | x ∈ [0, 1)}`, its closure `S_β = closure D_β` in the product topology on `ℕ → ℕ`
(with discrete `ℕ`), and the Charlier–Cisternino (2021) generalization of Parry's criterion:
- existence of the left limit `lim_{x → 1^-} d_β(x)` in the product topology;
- `d_β^*(1)` is an infinite `β`-representation of `1` in the canonical digit box;
- `σ^n(d_β^*(1)) ≤_{lex} d_{β^{(n)}}^*(1)` for all `n`;
- `d_β^*(1)` is strictly greater than all `β`-representations of `x ∈ [0, 1)` and is the
  lexicographically greatest infinite `β`-representation of `1`;
- **Parry's criterion for `D_β`**: `a ∈ D_β ↔ ∀ n, σ^n(a) <_{lex} d_{β^{(n)}}^*(1)`;
- **Parry's criterion for `S_β`**: `a ∈ S_β ↔ ∀ n, σ^n(a) ≤_{lex} d_{β^{(n)}}^*(1)`;
- weak monotonicity of `val_β` on `S_β`;
- factor decomposition `D_β = ⋃_{n ≥ 1} X_{β, n} D_{β^{(n)}}`.

## Main definitions

* `PaperLib.CantorRealBase.quasiGreedy`: the quasi-greedy `β`-expansion `d_β^*(1) : ℕ → ℕ`.
* `PaperLib.CantorRealBase.greedySet`, `PaperLib.CantorRealBase.greedyClosure`: `D_β` and
  `S_β = closure D_β`.
* `PaperLib.CantorRealBase.greedyBlockSet`: prefix blocks `X_{β, n}` of `D_β`.

## Main results

* `PaperLib.CantorRealBase.tendsto_greedyExp_quasiGreedy`: `d_β(x) → d_β^*(1)` as `x → 1^-`.
* `PaperLib.CantorRealBase.val_quasiGreedy`, `PaperLib.CantorRealBase.isInfiniteWord_quasiGreedy`,
  `PaperLib.CantorRealBase.shift_quasiGreedy_lexLe`,
  `PaperLib.CantorRealBase.lexLt_quasiGreedy_of_val_lt_one`,
  `PaperLib.CantorRealBase.lexLe_quasiGreedy_of_val_eq_one`.
* `PaperLib.CantorRealBase.mem_greedySet_iff`, `PaperLib.CantorRealBase.mem_greedyClosure_iff`:
  Parry's criteria.
* `PaperLib.CantorRealBase.val_le_val_of_mem_greedyClosure_of_lexLt`,
  `PaperLib.CantorRealBase.lexLt_of_mem_greedyClosure_of_val_lt`: order-valuation link on `S_β`.
* `PaperLib.CantorRealBase.mem_greedySet_iff_exists_greedyBlockSet`: prefix-block decomposition of
  `D_β`.

## References

* W. Parry, *On the β-expansions of real numbers*, Acta Math. Acad. Sci. Hungar. **11** (1960),
  401–416, `doi:10.1007/bf02020954`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* É. Charlier and C. Cisternino, *Expansions in Cantor real bases*, Monatsh. Math. **195** (2021),
  585–610, `doi:10.1007/s00605-021-01598-6`.
-/

public section

open Filter Finset Topology Set

namespace PaperLib.CantorRealBase

/-! ### Left-limit construction of `d_β^*(1)` -/

section QuasiGreedy

variable (β : CantorRealBase)

/-- Every prefix of length `N` of `d_β(x)` stabilizes on an interval `[x₀, 1)`:
if `x ≤ y < 1`, then `d_β(x) ≤_{lex} d_β(y)`. -/
theorem greedyExp_lexLe_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    toLex (β.greedyExp x) ≤ toLex (β.greedyExp y) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt ((β.greedyExp_lexLt_iff hx0 (hlt.trans hy1) (hx0.trans hxy) hy1).mp hlt)

/-- Existence of a stabilizing prefix of length `N` for `d_β(x)` as `x → 1^-`. -/
theorem exists_greedyExp_stabilizes (N : ℕ) :
    ∃ a : ℕ → ℕ, ∃ x₀ : ℝ, 0 ≤ x₀ ∧ x₀ < 1 ∧
      ∀ x : ℝ, x₀ ≤ x → x < 1 → ∀ k < N, β.greedyExp x k = a k := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ 0, 0, le_rfl, zero_lt_one, fun _ _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ N ih =>
    rcases ih with ⟨a, x₀, hx₀0, hx₀1, hstab⟩
    let S : Set ℕ := {d : ℕ | ∃ x : ℝ, x₀ ≤ x ∧ x < 1 ∧ β.greedyExp x N = d}
    have hSne : S.Nonempty := ⟨β.greedyExp x₀ N, x₀, le_rfl, hx₀1, rfl⟩
    have hSbdd : BddAbove S := ⟨β.digitBound N, by
      rintro d ⟨x, hx0', hx1', rfl⟩
      rw [greedyExp_apply]
      exact β.greedyDigit_le_digitBound (hx₀0.trans hx0') hx1' N⟩
    let dmax : ℕ := sSup S
    have hdmax_mem : dmax ∈ S := Nat.sSup_mem hSne hSbdd
    rcases hdmax_mem with ⟨x₁, hx₁_ge, hx₁_lt, hx₁_eq⟩
    refine ⟨fun k ↦ if k < N then a k else if k = N then dmax else 0,
      x₁, hx₀0.trans hx₁_ge, hx₁_lt, fun x hx_ge hx_lt k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heqk
    · simp only [hlt, ↓reduceIte]
      exact hstab x (hx₁_ge.trans hx_ge) hx_lt k hlt
    · rw [heqk]
      simp only [lt_irrefl, ↓reduceIte]
      have hle_max : β.greedyExp x N ≤ dmax :=
        le_csSup hSbdd ⟨x, hx₁_ge.trans hx_ge, hx_lt, rfl⟩
      have hge_max : dmax ≤ β.greedyExp x N := by
        rw [← hx₁_eq]
        have hlex := β.greedyExp_lexLe_of_le (hx₀0.trans hx₁_ge) hx_ge hx_lt
        rcases (le_iff_lt_or_eq.mp hlex).symm with heq | ⟨m, hpref, hmlt⟩
        · exact le_of_eq (congrFun (toLex_inj.mp heq) N)
        · simp only [Pi.toLex_apply] at hpref hmlt
          rcases lt_trichotomy m N with hmN | rfl | hNm
          · have h1 := hstab x₁ hx₁_ge hx₁_lt m hmN
            have h2 := hstab x (hx₁_ge.trans hx_ge) hx_lt m hmN
            have : β.greedyExp x₁ m = β.greedyExp x m := h1.trans h2.symm
            omega
          · exact hmlt.le
          · exact le_of_eq (hpref N hNm)
      exact le_antisymm hle_max hge_max

/-- The **quasi-greedy `β`-expansion of `1`**, `d_β^*(1) = lim_{x → 1^-} d_β(x)`, defined
coordinatewise as the eventual value of `ε_{β, n}(x)` as `x → 1^-`. -/
noncomputable def quasiGreedy (n : ℕ) : ℕ :=
  (β.exists_greedyExp_stabilizes (n + 1)).choose n

/-- Definitional unfolding of `quasiGreedy`. -/
theorem quasiGreedy_def (n : ℕ) :
    β.quasiGreedy n = (β.exists_greedyExp_stabilizes (n + 1)).choose n := by rfl

/-- For every `N : ℕ`, there exists `x₀ ∈ [0, 1)` such that `d_β(x)` agrees with `d_β^*(1)` on
the first `N` digits for all `x ∈ [x₀, 1)`. -/
theorem exists_Ico_eq_quasiGreedy (N : ℕ) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ x₀ < 1 ∧
      ∀ x : ℝ, x₀ ≤ x → x < 1 → ∀ k < N, β.greedyExp x k = β.quasiGreedy k := by
  have hspecN := (β.exists_greedyExp_stabilizes N).choose_spec
  rcases hspecN with ⟨x₀, hx₀0, hx₀1, hstab⟩
  have hagree : ∀ k < N, (β.exists_greedyExp_stabilizes N).choose k = β.quasiGreedy k := by
    intro k hk
    have hspeck := (β.exists_greedyExp_stabilizes (k + 1)).choose_spec
    rcases hspeck with ⟨y₀, _, hy₀1, hstabk⟩
    let z := max x₀ y₀
    have hz1 : z < 1 := max_lt hx₀1 hy₀1
    have h1 := hstab z (le_max_left x₀ y₀) hz1 k hk
    have h2 := hstabk z (le_max_right x₀ y₀) hz1 k (Nat.lt_succ_self k)
    exact h1.symm.trans h2
  refine ⟨x₀, hx₀0, hx₀1, fun x hx0 hx1 k hk ↦ ?_⟩
  rw [← hagree k hk]
  exact hstab x hx0 hx1 k hk

/-- Product-topology limit characterization: `d_β(x) → d_β^*(1)` as `x → 1^-`. -/
theorem tendsto_greedyExp_quasiGreedy :
    Tendsto β.greedyExp (nhdsWithin 1 (Iio 1)) (nhds β.quasiGreedy) := by
  rw [tendsto_pi_nhds]
  intro k
  rw [nhds_discrete, tendsto_pure]
  obtain ⟨x₀, _, hx₀1, hstab⟩ := β.exists_Ico_eq_quasiGreedy (k + 1)
  have hmem : Set.Ioo x₀ 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
    Ioo_mem_nhdsLT hx₀1
  filter_upwards [hmem] with x hx
  exact hstab x hx.1.le hx.2 k (Nat.lt_succ_self k)

/-- `d_β^*(1)` lies in the canonical digit box `∏_{n} [0, ⌈β_n⌉ - 1]`. -/
theorem quasiGreedy_inDigitBox : β.inDigitBox β.quasiGreedy := by
  rw [inDigitBox_iff]
  intro k
  obtain ⟨x₀, hx₀0, hx₀1, hstab⟩ := β.exists_Ico_eq_quasiGreedy (k + 1)
  rw [← hstab x₀ le_rfl hx₀1 k (Nat.lt_succ_self k), greedyExp_apply]
  exact β.greedyDigit_le_digitBound hx₀0 hx₀1 k

/-- For every `x ∈ [0, 1)`, `d_β(x) <_{lex} d_β^*(1)`. -/
theorem greedyExp_lexLt_quasiGreedy {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    toLex (β.greedyExp x) < toLex β.quasiGreedy := by
  have hle : ∀ u : ℝ, 0 ≤ u → u < 1 → toLex (β.greedyExp u) ≤ toLex β.quasiGreedy := by
    intro u hu0 hu1
    rw [← not_lt]
    rintro ⟨N, hpref, hlt⟩
    simp only [Pi.toLex_apply] at hpref hlt
    obtain ⟨x₀, _, hx₀1, hstab⟩ := β.exists_Ico_eq_quasiGreedy (N + 1)
    let z := max u x₀
    have hz1 : z < 1 := max_lt hu1 hx₀1
    have hlex := β.greedyExp_lexLe_of_le hu0 (le_max_left u x₀) hz1
    have hzg : ∀ k ≤ N, β.greedyExp z k = β.quasiGreedy k :=
      fun k hk ↦ hstab z (le_max_right u x₀) hz1 k (Nat.lt_succ_of_le hk)
    have hgt : toLex (β.greedyExp z) < toLex (β.greedyExp u) :=
      ⟨N, fun k hk ↦ (hzg k hk.le).trans (hpref k hk), by
        rw [Pi.toLex_apply, Pi.toLex_apply, hzg N le_rfl]; exact hlt⟩
    exact (not_lt_of_ge hlex) hgt
  set y : ℝ := (x + 1) / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  exact lt_of_lt_of_le ((β.greedyExp_lexLt_iff hx0 hx1 hy0 hy1).mp hxy) (hle y hy0 hy1)

/-- Partial sums of `d_β^*(1)` satisfy `1 - 1 / P_β(N) ≤ ∑_{k < N} t_k / P_β(k+1) < 1`. -/
theorem quasiGreedy_partialSum_bounds (N : ℕ) :
    1 - (β.partialProd N)⁻¹ ≤ (∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k) ∧
      (∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k) < 1 := by
  obtain ⟨x₀, hx₀0, hx₀1, hstab⟩ := β.exists_Ico_eq_quasiGreedy N
  have hsum_eq : ∀ x : ℝ, x₀ ≤ x → x < 1 →
      (∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k) =
        x - β.greedyStep x N / β.partialProd N := by
    intro x hx_ge hx_lt
    have hcong : ∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k =
        ∑ k ∈ Finset.range N, β.valTerm (β.greedyExp x) k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [valTerm_def, valTerm_def, hstab x hx_ge hx_lt k (Finset.mem_range.mp hk)]
    rw [hcong]
    linarith [β.greedy_partialSum_add_step x N]
  have hlt1 : (∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k) < 1 := by
    rw [hsum_eq x₀ le_rfl hx₀1]
    have hnn : 0 ≤ β.greedyStep x₀ N / β.partialProd N :=
      div_nonneg (β.greedyStep_mem_Ico hx₀0 hx₀1 N).1 (β.partialProd_pos N).le
    linarith
  have hge : 1 - (β.partialProd N)⁻¹ ≤ ∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k := by
    by_contra hlt
    push Not at hlt
    let ε := (1 - (β.partialProd N)⁻¹) - ∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k
    have hε : 0 < ε := by linarith
    let x := max x₀ (1 - ε / 2)
    have hx_ge : x₀ ≤ x := le_max_left _ _
    have hx_lt : x < 1 := max_lt hx₀1 (by linarith [hε])
    have hx_lb : 1 - ε / 2 ≤ x := le_max_right _ _
    have hrem_lt : β.greedyStep x N / β.partialProd N < (β.partialProd N)⁻¹ := by
      rw [div_eq_mul_inv]
      simpa using mul_lt_mul_of_pos_right
        (β.greedyStep_mem_Ico (hx₀0.trans hx_ge) hx_lt N).2
        (inv_pos.mpr (β.partialProd_pos N))
    have hEq := hsum_eq x hx_ge hx_lt
    linarith
  exact ⟨hge, hlt1⟩

/-- The valuation series of `d_β^*(1)` converges to `1`. -/
theorem hasSum_quasiGreedy : HasSum (β.valTerm β.quasiGreedy) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (β.valTerm_nonneg _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun N ↦ 1 - (β.partialProd N)⁻¹) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
    (fun N ↦ (β.quasiGreedy_partialSum_bounds N).1)
    (fun N ↦ (β.quasiGreedy_partialSum_bounds N).2.le)
  simpa using tendsto_const_nhds.sub β.tendsto_inv_partialProd

/-- `d_β^*(1)` is `β`-summable. -/
theorem isValSummable_quasiGreedy : β.IsValSummable β.quasiGreedy :=
  isValSummable_iff.mpr β.hasSum_quasiGreedy.summable

/-- `val_β(d_β^*(1)) = 1`. -/
theorem val_quasiGreedy : β.val β.quasiGreedy = 1 := by
  rw [val_def]
  exact β.hasSum_quasiGreedy.tsum_eq

/-- `d_β^*(1)` is always an infinite word (does not end in `0^ω`). -/
theorem isInfiniteWord_quasiGreedy : IsInfiniteWord β.quasiGreedy := by
  rw [isInfiniteWord_iff_not_isFiniteWord, isFiniteWord_iff]
  rintro ⟨N, hzero⟩
  have hsum_eq : β.val β.quasiGreedy = ∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k := by
    rw [val_def, tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [valTerm_def, hzero k hk, Nat.cast_zero, zero_div]
  have hlt := (β.quasiGreedy_partialSum_bounds N).2
  linarith [β.val_quasiGreedy]

/-- Every shift of `d_β^*(1)` satisfies `σ^n(d_β^*(1)) ≤_{lex} d_{β^{(n)}}^*(1)`. -/
theorem shift_quasiGreedy_lexLe (n : ℕ) :
    toLex (SymbolicDynamics.FullShift.shift n β.quasiGreedy) ≤ toLex (β.shift n).quasiGreedy := by
  rw [← not_lt]
  rintro ⟨k, hpref, hlt⟩
  simp only [Pi.toLex_apply] at hpref hlt
  obtain ⟨x₀, hx₀0, hx₀1, hstab⟩ := β.exists_Ico_eq_quasiGreedy (n + k + 1)
  have hshift := β.shift_greedyExp x₀ n
  have hstep := β.greedyStep_mem_Ico hx₀0 hx₀1 n
  have hlt_shift : toLex ((β.shift n).greedyExp (β.greedyStep x₀ n)) <
      toLex (β.shift n).quasiGreedy :=
    (β.shift n).greedyExp_lexLt_quasiGreedy hstep.1 hstep.2
  rw [← hshift] at hlt_shift
  have hagree : ∀ m ≤ k, SymbolicDynamics.FullShift.shift n (β.greedyExp x₀) m =
      SymbolicDynamics.FullShift.shift n β.quasiGreedy m := by
    intro m hm
    exact hstab x₀ le_rfl hx₀1 (n + m) (by omega)
  have hgt : toLex (β.shift n).quasiGreedy <
      toLex (SymbolicDynamics.FullShift.shift n (β.greedyExp x₀)) := by
    refine ⟨k, fun m hm ↦ (hpref m hm).trans (hagree m hm.le).symm, ?_⟩
    rw [Pi.toLex_apply, Pi.toLex_apply, hagree k le_rfl]
    exact hlt
  exact lt_asymm hlt_shift hgt

/-- Every `β`-representation of `x ∈ [0, 1)` is strictly lexicographically smaller than
`d_β^*(1)`. -/
theorem lexLt_quasiGreedy_of_val_lt_one {a : ℕ → ℕ}
    (ha_sum : β.IsValSummable a) (ha_lt : β.val a < 1) :
    toLex a < toLex β.quasiGreedy :=
  lt_of_le_of_lt
    (β.lexLe_greedyExp_of_val_eq (β.val_nonneg a) ha_lt ha_sum rfl)
    (β.greedyExp_lexLt_quasiGreedy (β.val_nonneg a) ha_lt)

/-- `d_β^*(1)` is lexicographically maximal among all infinite `β`-representations of `1`:
if `val_β(a) = 1` and `d_β^*(1) <_{lex} a`, then `a` is finite. -/
theorem isFiniteWord_of_val_eq_one_of_quasiGreedy_lexLt {a : ℕ → ℕ}
    (ha_sum : β.IsValSummable a) (ha_val : β.val a = 1)
    (hgt : toLex β.quasiGreedy < toLex a) : IsFiniteWord a := by
  rcases hgt with ⟨N, hpref, hlt⟩
  simp only [Pi.toLex_apply] at hpref hlt
  have hsum_t : ∑ k ∈ Finset.range N, β.valTerm β.quasiGreedy k =
      ∑ k ∈ Finset.range N, β.valTerm a k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [valTerm_def, valTerm_def, hpref k (Finset.mem_range.mp hk)]
  have hlb := (β.quasiGreedy_partialSum_bounds (N + 1)).1
  rw [Finset.sum_range_succ, hsum_t] at hlb
  have ha_ge : (β.quasiGreedy N : ℝ) + 1 ≤ (a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hp := β.partialProd_pos (N + 1)
  have hterm_ge : β.valTerm β.quasiGreedy N + (β.partialProd (N + 1))⁻¹ ≤ β.valTerm a N := by
    rw [valTerm_def, valTerm_def, ← one_div, ← add_div]
    exact div_le_div_of_nonneg_right ha_ge hp.le
  have hsum_ge1 : 1 ≤ ∑ k ∈ Finset.range (N + 1), β.valTerm a k := by
    rw [Finset.sum_range_succ]
    linarith
  have hsplit := (isValSummable_iff.mp ha_sum).sum_add_tsum_nat_add (N + 1)
  rw [← val_def, ha_val] at hsplit
  have htail_nn : 0 ≤ ∑' k, β.valTerm a (k + (N + 1)) :=
    tsum_nonneg fun k ↦ β.valTerm_nonneg a _
  have htail_zero : (∑' k, β.valTerm a (k + (N + 1))) = 0 := by linarith
  rw [isFiniteWord_iff]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hsum_tail : Summable (fun k ↦ β.valTerm a (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (isValSummable_iff.mp ha_sum)
  have hterm0 : β.valTerm a ((n - (N + 1)) + (N + 1)) = 0 := by
    have hle := hsum_tail.le_tsum (n - (N + 1)) (fun k _ ↦ β.valTerm_nonneg a _)
    have hnn := β.valTerm_nonneg a ((n - (N + 1)) + (N + 1))
    linarith [htail_zero]
  rw [Nat.sub_add_cancel hn, valTerm_def, div_eq_zero_iff] at hterm0
  rcases hterm0 with h0 | h0
  · exact Nat.cast_eq_zero.mp h0
  · exact absurd h0 (β.partialProd_pos (n + 1)).ne'

/-- Equivalent contrapositive form: every infinite `β`-representation of `1` satisfies
`a ≤_{lex} d_β^*(1)`. -/
theorem lexLe_quasiGreedy_of_val_eq_one {a : ℕ → ℕ}
    (ha_sum : β.IsValSummable a) (ha_val : β.val a = 1) (hinf : IsInfiniteWord a) :
    toLex a ≤ toLex β.quasiGreedy := by
  rw [← not_lt]
  intro hgt
  exact (isInfiniteWord_iff_not_isFiniteWord.mp hinf)
    (β.isFiniteWord_of_val_eq_one_of_quasiGreedy_lexLt ha_sum ha_val hgt)

end QuasiGreedy

/-! ### Parry's criterion for `D_β` and `S_β` -/

section Parry

variable (β : CantorRealBase)

/-- The set `D_β = {d_β(x) | x ∈ [0, 1)}` of all greedy `β`-expansions. -/
noncomputable def greedySet : Set (ℕ → ℕ) := β.greedyExp '' Set.Ico 0 1

/-- Definitional unfolding of `greedySet`. -/
theorem greedySet_def : β.greedySet = β.greedyExp '' Set.Ico 0 1 := by rfl

@[simp, grind =]
theorem mem_greedySet_iff_exists {β : CantorRealBase} {a : ℕ → ℕ} :
    a ∈ β.greedySet ↔ ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ β.greedyExp x = a := by
  simp [greedySet, and_assoc]

/-- The closure `S_β = closure D_β` in the product topology on `ℕ → ℕ`. -/
noncomputable def greedyClosure : Set (ℕ → ℕ) := closure β.greedySet

/-- Definitional unfolding of `greedyClosure`. -/
theorem greedyClosure_def : β.greedyClosure = closure β.greedySet := by rfl

/-- Auxiliary lemma: if `∀ n, σ^n(a) ≤_{lex} d_{β^{(n)}}^*(1)`, then `a` is `β`-summable and
`val_β(a) ≤ 1`. -/
private theorem isValSummable_and_val_le_one_of_forall_lexLe {a : ℕ → ℕ}
    (h : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (β.shift n).quasiGreedy) :
    β.IsValSummable a ∧ β.val a ≤ 1 := by
  have hpart_le : ∀ M : ℕ, (∑ k ∈ Finset.range M, β.valTerm a k) ≤ 1 := by
    intro M
    induction M using Nat.strong_induction_on generalizing β a with
    | ind M ih =>
      rcases (le_iff_lt_or_eq.mp (h 0)).symm with heq | ⟨m, hpref, hlt⟩
      · have heq' : a = β.quasiGreedy := by
          simpa [SymbolicDynamics.FullShift.shift_zero, shift_zero] using toLex_inj.mp heq
        rw [heq']
        exact (β.quasiGreedy_partialSum_bounds M).2.le
      · simp only [Pi.toLex_apply, SymbolicDynamics.FullShift.shift_zero, shift_zero] at hpref hlt
        by_cases hM : M ≤ m
        · have hcong : ∑ k ∈ Finset.range M, β.valTerm a k =
              ∑ k ∈ Finset.range M, β.valTerm β.quasiGreedy k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [valTerm_def, valTerm_def, hpref k ((Finset.mem_range.mp hk).trans_le hM)]
          rw [hcong]
          exact (β.quasiGreedy_partialSum_bounds M).2.le
        · push Not at hM
          have hsplit : ∑ k ∈ Finset.range M, β.valTerm a k =
              (∑ k ∈ Finset.range (m + 1), β.valTerm a k) +
              (β.partialProd (m + 1))⁻¹ *
                (∑ k ∈ Finset.range (M - (m + 1)),
                  (β.shift (m + 1)).valTerm
                    (SymbolicDynamics.FullShift.shift (m + 1) a) k) := by
            have hM_eq : M = (m + 1) + (M - (m + 1)) := by omega
            conv_lhs => rw [hM_eq, Finset.sum_range_add]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ β.valTerm_shift a (m + 1) k
          have hih : ∑ k ∈ Finset.range (M - (m + 1)),
              (β.shift (m + 1)).valTerm (SymbolicDynamics.FullShift.shift (m + 1) a) k ≤ 1 := by
            refine ih (M - (m + 1)) (by omega) (β.shift (m + 1))
              (a := SymbolicDynamics.FullShift.shift (m + 1) a) fun n ↦ ?_
            simpa [Nat.add_assoc, ← SymbolicDynamics.FullShift.shift_add] using h (m + 1 + n)
          have hcong : ∑ k ∈ Finset.range m, β.valTerm a k =
              ∑ k ∈ Finset.range m, β.valTerm β.quasiGreedy k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [valTerm_def, valTerm_def, hpref k (Finset.mem_range.mp hk)]
          have hstep : (a m : ℝ) + 1 ≤ (β.quasiGreedy m : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          have hp := β.partialProd_pos (m + 1)
          have hsum_le : (∑ k ∈ Finset.range (m + 1), β.valTerm a k) +
              (β.partialProd (m + 1))⁻¹ ≤
              ∑ k ∈ Finset.range (m + 1), β.valTerm β.quasiGreedy k := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, hcong, valTerm_def, valTerm_def]
            have hdiv : ((a m : ℝ) + 1) / β.partialProd (m + 1) ≤
                (β.quasiGreedy m : ℝ) / β.partialProd (m + 1) :=
              div_le_div_of_nonneg_right hstep hp.le
            rw [add_div, one_div] at hdiv
            linarith
          have htail_le : (β.partialProd (m + 1))⁻¹ *
              (∑ k ∈ Finset.range (M - (m + 1)),
                (β.shift (m + 1)).valTerm (SymbolicDynamics.FullShift.shift (m + 1) a) k) ≤
              (β.partialProd (m + 1))⁻¹ := by
            simpa using mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hp.le)
          have hq_le := (β.quasiGreedy_partialSum_bounds (m + 1)).2.le
          linarith
  have hsumm : Summable (β.valTerm a) :=
    summable_of_sum_range_le (β.valTerm_nonneg a) hpart_le
  refine ⟨isValSummable_iff.mpr hsumm, ?_⟩
  rw [val_def]
  exact hsumm.tsum_le_of_sum_range_le hpart_le

/-- Auxiliary lemma: if `∀ n, σ^n(a) <_{lex} d_{β^{(n)}}^*(1)`, then `val_β(a) < 1`. -/
private theorem val_lt_one_of_forall_lexLt {a : ℕ → ℕ}
    (h : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) < toLex (β.shift n).quasiGreedy) :
    β.IsValSummable a ∧ β.val a < 1 := by
  have hle : ∀ n : ℕ,
      toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (β.shift n).quasiGreedy :=
    fun n ↦ le_of_lt (h n)
  obtain ⟨hsumm, _⟩ := β.isValSummable_and_val_le_one_of_forall_lexLe hle
  refine ⟨hsumm, ?_⟩
  rcases h 0 with ⟨m, hpref, hlt⟩
  simp only [Pi.toLex_apply, SymbolicDynamics.FullShift.shift_zero, shift_zero] at hpref hlt
  have hsplit := val_eq_sum_add_shift hsumm (m + 1)
  have htail_le : (β.shift (m + 1)).val (SymbolicDynamics.FullShift.shift (m + 1) a) ≤ 1 := by
    refine ((β.shift (m + 1)).isValSummable_and_val_le_one_of_forall_lexLe fun n ↦ ?_).2
    simpa [Nat.add_assoc, ← SymbolicDynamics.FullShift.shift_add] using hle (m + 1 + n)
  have hcong : ∑ k ∈ Finset.range m, β.valTerm a k =
      ∑ k ∈ Finset.range m, β.valTerm β.quasiGreedy k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [valTerm_def, valTerm_def, hpref k (Finset.mem_range.mp hk)]
  have hstep : (a m : ℝ) + 1 ≤ (β.quasiGreedy m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hp := β.partialProd_pos (m + 1)
  have hsum_le : (∑ k ∈ Finset.range (m + 1), β.valTerm a k) +
      (β.partialProd (m + 1))⁻¹ ≤
      ∑ k ∈ Finset.range (m + 1), β.valTerm β.quasiGreedy k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hcong, valTerm_def, valTerm_def]
    have hdiv : ((a m : ℝ) + 1) / β.partialProd (m + 1) ≤
        (β.quasiGreedy m : ℝ) / β.partialProd (m + 1) :=
      div_le_div_of_nonneg_right hstep hp.le
    rw [add_div, one_div] at hdiv
    linarith
  have hq_lt := (β.quasiGreedy_partialSum_bounds (m + 1)).2
  have hmul_le : (β.partialProd (m + 1))⁻¹ *
      (β.shift (m + 1)).val (SymbolicDynamics.FullShift.shift (m + 1) a) ≤
      (β.partialProd (m + 1))⁻¹ := by
    simpa using mul_le_mul_of_nonneg_left htail_le (inv_nonneg.mpr hp.le)
  linarith

/-- **Parry's criterion for `D_β`**:
an infinite word `a : ℕ → ℕ` is the greedy `β`-expansion of some `x ∈ [0, 1)` if and only if
`σ^n(a) <_{lex} d_{β^{(n)}}^*(1)` for all `n : ℕ`. -/
theorem mem_greedySet_iff {a : ℕ → ℕ} :
    a ∈ β.greedySet ↔
      ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) < toLex (β.shift n).quasiGreedy := by
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩ n
    rw [β.shift_greedyExp x n]
    have hstep := β.greedyStep_mem_Ico hx0 hx1 n
    exact (β.shift n).greedyExp_lexLt_quasiGreedy hstep.1 hstep.2
  · intro h
    obtain ⟨hsumm, hval_lt⟩ := β.val_lt_one_of_forall_lexLt h
    refine ⟨β.val a, ⟨β.val_nonneg a, hval_lt⟩, ?_⟩
    symm
    rw [β.eq_greedyExp_iff (β.val_nonneg a) hval_lt]
    refine ⟨hsumm, rfl, fun N ↦ ?_⟩
    have htail_eq : (∑' k : ℕ, β.valTerm a (N + 1 + k)) =
        (β.partialProd (N + 1))⁻¹ *
          (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) a) := by
      have hfun : (fun k ↦ β.valTerm a (N + 1 + k)) =
          fun k ↦ (β.partialProd (N + 1))⁻¹ *
            (β.shift (N + 1)).valTerm (SymbolicDynamics.FullShift.shift (N + 1) a) k :=
        funext fun k ↦ β.valTerm_shift a (N + 1) k
      rw [hfun, tsum_mul_left, val_def]
    rw [htail_eq]
    have hshift_lt :
        (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) a) < 1 := by
      refine ((β.shift (N + 1)).val_lt_one_of_forall_lexLt fun k ↦ ?_).2
      simpa [Nat.add_assoc, ← SymbolicDynamics.FullShift.shift_add] using h (N + 1 + k)
    simpa using mul_lt_mul_of_pos_left hshift_lt (inv_pos.mpr (β.partialProd_pos (N + 1)))

/-- Every element of `D_β` lies in the canonical digit box. -/
theorem inDigitBox_of_mem_greedySet {a : ℕ → ℕ} (ha : a ∈ β.greedySet) : β.inDigitBox a := by
  rcases ha with ⟨x, ⟨hx0, hx1⟩, rfl⟩
  exact β.greedyExp_inDigitBox hx0 hx1

/-- Prepending `n` zeros to any `b ∈ D_{β^{(n)}}` produces a word in `D_β`. -/
theorem prepend_zeros_mem_greedySet {n : ℕ} {b : ℕ → ℕ} (hb : b ∈ (β.shift n).greedySet) :
    (fun k ↦ if k < n then 0 else b (k - n)) ∈ β.greedySet := by
  rcases hb with ⟨y, ⟨hy0, hy1⟩, rfl⟩
  let a : ℕ → ℕ := fun k ↦ if k < n then 0 else (β.shift n).greedyExp y (k - n)
  let x : ℝ := y / β.partialProd n
  have hp_pos : 0 < β.partialProd n := β.partialProd_pos n
  have hp_ge1 : 1 ≤ β.partialProd n := β.one_le_partialProd n
  have hx0 : 0 ≤ x := div_nonneg hy0 hp_pos.le
  have hx1 : x < 1 := (div_lt_one hp_pos).mpr (hy1.trans_le hp_ge1)
  have hsumm_b : (β.shift n).IsValSummable ((β.shift n).greedyExp y) :=
    (β.shift n).isValSummable_greedyExp hy0 hy1
  have hshift_a : SymbolicDynamics.FullShift.shift n a = (β.shift n).greedyExp y := by
    ext k
    simp only [SymbolicDynamics.FullShift.shift_apply, a]
    have hge : ¬ (n + k < n) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
  have hsumm_a : β.IsValSummable a := by
    rw [← isValSummable_shift_iff n, hshift_a]
    exact hsumm_b
  have hval_a : β.val a = x := by
    rw [val_eq_sum_add_shift hsumm_a n, hshift_a, (β.shift n).val_greedyExp hy0 hy1]
    have hsum0 : ∑ k ∈ Finset.range n, β.valTerm a k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [valTerm_def]
      simp [a, Finset.mem_range.mp hk]
    rw [hsum0, zero_add]
    change (β.partialProd n)⁻¹ * y = y / β.partialProd n
    rw [div_eq_inv_mul]
  refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
  symm
  rw [β.eq_greedyExp_iff hx0 hx1]
  refine ⟨hsumm_a, hval_a, fun N ↦ ?_⟩
  by_cases hN : N + 1 < n
  · have htail_eq : (∑' k : ℕ, β.valTerm a (N + 1 + k)) = x := by
      have hsplit := (isValSummable_iff.mp hsumm_a).sum_add_tsum_nat_add (N + 1)
      have hsum0 : ∑ k ∈ Finset.range (N + 1), β.valTerm a k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [valTerm_def]
        simp [a, lt_trans (Finset.mem_range.mp hk) hN]
      have hcomm : (fun k ↦ β.valTerm a (N + 1 + k)) =
          fun k ↦ β.valTerm a (k + (N + 1)) := funext fun k ↦ by rw [Nat.add_comm]
      rw [hcomm]
      rw [← val_def, hval_a, hsum0, zero_add] at hsplit
      exact hsplit
    rw [htail_eq]
    have hple : β.partialProd (N + 1) ≤ β.partialProd n :=
      (β.partialProd_strictMono.monotone) hN.le
    calc x = y / β.partialProd n := rfl
      _ < 1 / β.partialProd n := div_lt_div_of_pos_right hy1 hp_pos
      _ ≤ 1 / β.partialProd (N + 1) :=
          one_div_le_one_div_of_le (β.partialProd_pos (N + 1)) hple
      _ = (β.partialProd (N + 1))⁻¹ := one_div _
  · push Not at hN
    have htail_eq : (∑' k : ℕ, β.valTerm a (N + 1 + k)) =
        (β.partialProd n)⁻¹ * (∑' k : ℕ, (β.shift n).valTerm ((β.shift n).greedyExp y)
          ((N + 1 - n) + k)) := by
      have hfun : (fun k ↦ β.valTerm a (N + 1 + k)) =
          fun k ↦ (β.partialProd n)⁻¹ *
            (β.shift n).valTerm ((β.shift n).greedyExp y) ((N + 1 - n) + k) := by
        ext k
        have heq : N + 1 + k = n + ((N + 1 - n) + k) := by omega
        rw [heq, β.valTerm_shift a n ((N + 1 - n) + k), hshift_a]
      rw [hfun, tsum_mul_left]
    rw [htail_eq]
    have hsub_lt : (∑' k : ℕ, (β.shift n).valTerm ((β.shift n).greedyExp y)
        ((N + 1 - n) + k)) < ((β.shift n).partialProd (N + 1 - n))⁻¹ := by
      rcases Nat.eq_zero_or_pos (N + 1 - n) with h0 | hpos
      · rw [h0]
        simp only [zero_add, partialProd_zero, inv_one]
        rw [← val_def, (β.shift n).val_greedyExp hy0 hy1]
        exact hy1
      · have h1 := ((β.shift n).eq_greedyExp_iff hy0 hy1).mp rfl
        have hm := h1.2.2 (N + 1 - n - 1)
        have heq : N + 1 - n - 1 + 1 = N + 1 - n := by omega
        simpa [heq] using hm
    have hmul := mul_lt_mul_of_pos_left hsub_lt (inv_pos.mpr hp_pos)
    have hprod_eq : β.partialProd n * (β.shift n).partialProd (N + 1 - n) =
        β.partialProd (N + 1) := by
      rw [← partialProd_add]
      congr 1; omega
    have hinv_eq : (β.partialProd n)⁻¹ * ((β.shift n).partialProd (N + 1 - n))⁻¹ =
        (β.partialProd (N + 1))⁻¹ := by
      rw [← mul_inv_rev, mul_comm, hprod_eq]
    rwa [hinv_eq] at hmul

/-- Truncating `d_β^*(1)` at index `M` and padding with zeros yields an element of `D_β`. -/
theorem truncate_quasiGreedy_mem_greedySet (M : ℕ) :
    (fun k ↦ if k < M then β.quasiGreedy k else 0) ∈ β.greedySet := by
  let a : ℕ → ℕ := fun k ↦ if k < M then β.quasiGreedy k else 0
  rw [β.mem_greedySet_iff]
  intro n
  by_cases hn : n < M
  · have hle : toLex (SymbolicDynamics.FullShift.shift n β.quasiGreedy) ≤
        toLex (β.shift n).quasiGreedy :=
      β.shift_quasiGreedy_lexLe n
    have hlt : toLex (SymbolicDynamics.FullShift.shift n a) <
        toLex (SymbolicDynamics.FullShift.shift n β.quasiGreedy) := by
      obtain ⟨r, hr_ge, hr_ne⟩ := isInfiniteWord_iff.mp β.isInfiniteWord_quasiGreedy M
      have hex : ∃ j, SymbolicDynamics.FullShift.shift n a j ≠
          SymbolicDynamics.FullShift.shift n β.quasiGreedy j := by
        refine ⟨r - n, ?_⟩
        simp only [SymbolicDynamics.FullShift.shift_apply, a]
        have h1 : ¬ (n + (r - n) < M) := by omega
        have h2 : n + (r - n) = r := by omega
        rw [ite_eq_right h1, h2]
        exact hr_ne.symm
      classical
      let j := Nat.find hex
      have hj_ne : SymbolicDynamics.FullShift.shift n a j ≠
          SymbolicDynamics.FullShift.shift n β.quasiGreedy j := Nat.find_spec hex
      have hj_min : ∀ k < j, SymbolicDynamics.FullShift.shift n a k =
          SymbolicDynamics.FullShift.shift n β.quasiGreedy k := fun k hk ↦ by
        by_contra hkne
        exact Nat.find_min hex hk hkne
      have hj_ge : ¬ (n + j < M) := by
        intro hltM
        apply hj_ne
        simp [SymbolicDynamics.FullShift.shift_apply, a, hltM]
      refine ⟨j, hj_min, ?_⟩
      simp only [Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply, a, hj_ge,
        ↓reduceIte] at hj_ne ⊢
      exact Nat.pos_of_ne_zero (Ne.symm hj_ne)
    exact lt_of_lt_of_le hlt hle
  · have hzero : SymbolicDynamics.FullShift.shift n a = fun _ ↦ 0 := by
      ext k
      simp only [SymbolicDynamics.FullShift.shift_apply, a]
      have hge : ¬ (n + k < M) := by omega
      simp [hge]
    rw [hzero]
    obtain ⟨r, _, hr_ne⟩ := isInfiniteWord_iff.mp (β.shift n).isInfiniteWord_quasiGreedy 0
    have hex : ∃ j, (β.shift n).quasiGreedy j ≠ 0 := ⟨r, hr_ne⟩
    classical
    let j := Nat.find hex
    refine ⟨j, fun k hk ↦ ?_, Nat.pos_of_ne_zero (Nat.find_spec hex)⟩
    by_contra hne
    exact Nat.find_min hex hk (Ne.symm hne)

/-- Any word `a` satisfying `∀ n, σ^n(a) ≤_{lex} d_{β^{(n)}}^*(1)` has every finite truncation
`(a_0, ..., a_{M-1}, 0, 0, ...)` belonging to `D_β`. -/
theorem truncate_mem_greedySet_of_forall_lexLe {a : ℕ → ℕ}
    (ha : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (β.shift n).quasiGreedy)
    (M : ℕ) :
    (fun k ↦ if k < M then a k else 0) ∈ β.greedySet := by
  let b : ℕ → ℕ := fun k ↦ if k < M then a k else 0
  rw [β.mem_greedySet_iff]
  intro n
  by_cases hn : n < M
  · rcases (le_iff_lt_or_eq.mp (ha n)).symm with heq | ⟨j, hjpref, hjlt⟩
    · have heq' : SymbolicDynamics.FullShift.shift n a = (β.shift n).quasiGreedy := toLex_inj.mp heq
      have htrunc : SymbolicDynamics.FullShift.shift n b =
          fun k ↦ if k < M - n then (β.shift n).quasiGreedy k else 0 := by
        ext k
        simp only [SymbolicDynamics.FullShift.shift_apply, b, ← heq']
        by_cases hk : n + k < M
        · have hk' : k < M - n := by omega
          simp [hk, hk']
        · have hk' : ¬ (k < M - n) := by omega
          simp [hk, hk']
      rw [htrunc]
      have hmem := (β.shift n).truncate_quasiGreedy_mem_greedySet (M - n)
      simpa using ((β.shift n).mem_greedySet_iff.mp hmem) 0
    · simp only [Pi.toLex_apply] at hjpref hjlt
      by_cases hnj : n + j < M
      · refine ⟨j, fun k hk ↦ ?_, ?_⟩
        · simp only [Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply]
          rw [ite_eq_left (by omega)]
          exact hjpref k hk
        · simp only [Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply]
          rw [ite_eq_left hnj]
          exact hjlt
      · have htrunc : SymbolicDynamics.FullShift.shift n b =
            fun k ↦ if k < M - n then (β.shift n).quasiGreedy k else 0 := by
          ext k
          simp only [SymbolicDynamics.FullShift.shift_apply, b]
          by_cases hk : n + k < M
          · have hk' : k < M - n := by omega
            have hkj : k < j := by omega
            simp only [hk, hk', ↓reduceIte]
            exact hjpref k hkj
          · have hk' : ¬ (k < M - n) := by omega
            simp [hk, hk']
        rw [htrunc]
        have hmem := (β.shift n).truncate_quasiGreedy_mem_greedySet (M - n)
        simpa using ((β.shift n).mem_greedySet_iff.mp hmem) 0
  · have hzero : SymbolicDynamics.FullShift.shift n b = fun _ ↦ 0 := by
      ext k
      simp only [SymbolicDynamics.FullShift.shift_apply, b, show ¬ (n + k < M) by omega, ↓reduceIte]
    rw [hzero]
    have hmem := (β.shift n).truncate_quasiGreedy_mem_greedySet 0
    have h0 : (fun k ↦ if k < 0 then (β.shift n).quasiGreedy k else 0) = fun _ ↦ 0 := by
      ext k; simp
    rw [h0] at hmem
    simpa using ((β.shift n).mem_greedySet_iff.mp hmem) 0

/-- **Parry's criterion for `S_β = closure D_β`**:
`a ∈ S_β` if and only if `σ^n(a) ≤_{lex} d_{β^{(n)}}^*(1)` for all `n : ℕ`. -/
theorem mem_greedyClosure_iff {a : ℕ → ℕ} :
    a ∈ β.greedyClosure ↔
      ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (β.shift n).quasiGreedy := by
  constructor
  · intro ha n
    rw [← not_lt]
    rintro ⟨k, hpref, hlt⟩
    simp only [Pi.toLex_apply] at hpref hlt
    let U : Set (ℕ → ℕ) := {b : ℕ → ℕ | ∀ m < n + k + 1, b m = a m}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ m ∈ Finset.range (n + k + 1), (fun b : ℕ → ℕ ↦ b m) ⁻¹' {a m} := by
        ext b; simp [U]
      rw [heq]
      refine isOpen_biInter_finset fun m _ ↦ ?_
      exact (isOpen_discrete {a m}).preimage (continuous_apply m)
    have haU : a ∈ U := fun _ _ ↦ rfl
    obtain ⟨b, hbU, hbD⟩ := mem_closure_iff.mp ha U hU_open haU
    have hb_lt := (β.mem_greedySet_iff.mp hbD) n
    have hgt : toLex (β.shift n).quasiGreedy <
        toLex (SymbolicDynamics.FullShift.shift n b) := by
      refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · rw [Pi.toLex_apply, Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply,
          hbU (n + j) (by omega)]
        exact hpref j hj
      · rw [Pi.toLex_apply, Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply,
          hbU (n + k) (by omega)]
        exact hlt
    exact lt_asymm hb_lt hgt
  · intro ha
    rw [greedyClosure_def, mem_closure_iff]
    intro U hU haU
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hiu, hsub⟩ := hU a haU
    let M : ℕ := I.sup id + 1
    let b : ℕ → ℕ := fun k ↦ if k < M then a k else 0
    refine ⟨b, hsub fun i hi ↦ ?_, β.truncate_mem_greedySet_of_forall_lexLe ha M⟩
    have hiM : i < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hbi : b i = a i := by simp [b, hiM]
    simpa [hbi] using (hiu i hi).2

/-- Every element of `S_β` lies in the canonical digit box. -/
theorem inDigitBox_of_mem_greedyClosure {a : ℕ → ℕ} (ha : a ∈ β.greedyClosure) :
    β.inDigitBox a := by
  have hle := β.mem_greedyClosure_iff.mp ha
  rw [inDigitBox_iff]
  intro n
  have hn := hle n
  have h0 : a n ≤ (β.shift n).quasiGreedy 0 := by
    rcases (le_iff_lt_or_eq.mp hn).symm with heq | ⟨m, hpref, hlt⟩
    · have := congrFun (toLex_inj.mp heq) 0; simpa using this.le
    · simp only [Pi.toLex_apply] at hpref hlt
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simpa using hlt.le
      · have := hpref 0 hpos; simpa using this.le
  have hdb : (β.shift n).digitBound 0 = β.digitBound n := by simp
  exact h0.trans (hdb ▸ inDigitBox_iff.mp (β.shift n).quasiGreedy_inDigitBox 0)

/-- Every element of `S_β` is `β`-summable with `val_β(a) ≤ 1`. -/
theorem isValSummable_and_val_le_one_of_mem_greedyClosure {a : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) : β.IsValSummable a ∧ β.val a ≤ 1 :=
  β.isValSummable_and_val_le_one_of_forall_lexLe (β.mem_greedyClosure_iff.mp ha)

/-- Weak monotonicity of `val_β` on `S_β`:
if `a, b ∈ S_β` and `a <_{lex} b`, then `val_β(a) ≤ val_β(b)`. -/
theorem val_le_val_of_mem_greedyClosure_of_lexLt {a b : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (hb : b ∈ β.greedyClosure) (hab : toLex a < toLex b) :
    β.val a ≤ β.val b := by
  rcases hab with ⟨N, hpref, hlt⟩
  simp only [Pi.toLex_apply] at hpref hlt
  obtain ⟨ha_sum, _⟩ := β.isValSummable_and_val_le_one_of_mem_greedyClosure ha
  obtain ⟨hb_sum, _⟩ := β.isValSummable_and_val_le_one_of_mem_greedyClosure hb
  have ha_split := val_eq_sum_add_shift ha_sum (N + 1)
  have hb_split := val_eq_sum_add_shift hb_sum (N + 1)
  have hpref_sum : ∑ k ∈ Finset.range N, β.valTerm a k =
      ∑ k ∈ Finset.range N, β.valTerm b k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [valTerm_def, valTerm_def, hpref k (Finset.mem_range.mp hk)]
  have hshift_a_le : (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) a) ≤ 1 := by
    have hmem : SymbolicDynamics.FullShift.shift (N + 1) a ∈ (β.shift (N + 1)).greedyClosure := by
      rw [(β.shift (N + 1)).mem_greedyClosure_iff]
      intro n
      simpa [Nat.add_assoc, ← SymbolicDynamics.FullShift.shift_add] using
        (β.mem_greedyClosure_iff.mp ha) (N + 1 + n)
    exact ((β.shift (N + 1)).isValSummable_and_val_le_one_of_mem_greedyClosure hmem).2
  have hshift_b_nn : 0 ≤ (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) b) :=
    (β.shift (N + 1)).val_nonneg _
  have hp := β.partialProd_pos (N + 1)
  have hstep : (a N : ℝ) + 1 ≤ (b N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hdiv : ((a N : ℝ) + 1) / β.partialProd (N + 1) ≤ (b N : ℝ) / β.partialProd (N + 1) :=
    div_le_div_of_nonneg_right hstep hp.le
  rw [add_div, one_div] at hdiv
  have hmul_a : (β.partialProd (N + 1))⁻¹ *
      (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) a) ≤
      (β.partialProd (N + 1))⁻¹ := by
    simpa using mul_le_mul_of_nonneg_left hshift_a_le (inv_nonneg.mpr hp.le)
  have hmul_b : 0 ≤ (β.partialProd (N + 1))⁻¹ *
      (β.shift (N + 1)).val (SymbolicDynamics.FullShift.shift (N + 1) b) :=
    mul_nonneg (inv_nonneg.mpr hp.le) hshift_b_nn
  rw [ha_split, hb_split, Finset.sum_range_succ, Finset.sum_range_succ, hpref_sum,
    valTerm_def, valTerm_def]
  linarith

/-- Contrapositive monotonicity on `S_β`: if `a, b ∈ S_β` and `val_β(a) < val_β(b)`, then
`a <_{lex} b`. -/
theorem lexLt_of_mem_greedyClosure_of_val_lt {a b : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (hb : b ∈ β.greedyClosure) (hval : β.val a < β.val b) :
    toLex a < toLex b := by
  rcases lt_trichotomy (toLex a) (toLex b) with hlt | heq | hgt
  · exact hlt
  · have : a = b := toLex_inj.mp heq
    subst this
    exact absurd rfl hval.ne
  · exact absurd (β.val_le_val_of_mem_greedyClosure_of_lexLt hb ha hgt) (not_le.mpr hval)

/-! ### Prefix-block decomposition `X_{β, n}` of `D_β` -/

/-- The set `X_{β, n} = {t_0 ⋯ t_{n-2} s | 0 ≤ s < t_{n-1}}` of finite words of length `n ≥ 1`.
For `n = 0`, it is empty. -/
noncomputable def greedyBlockSet (n : ℕ) : Set (List ℕ) :=
  {w : List ℕ | ∃ (hn : 0 < n) (hlen : w.length = n),
    (∀ (k : ℕ) (hk : k < n - 1), w[k]'(by omega) = β.quasiGreedy k) ∧
    w[n - 1]'(by omega) < β.quasiGreedy (n - 1)}

/-- Definitional unfolding of `greedyBlockSet`. -/
theorem greedyBlockSet_def (n : ℕ) :
    β.greedyBlockSet n =
      {w : List ℕ | ∃ (hn : 0 < n) (hlen : w.length = n),
        (∀ (k : ℕ) (hk : k < n - 1), w[k]'(by omega) = β.quasiGreedy k) ∧
        w[n - 1]'(by omega) < β.quasiGreedy (n - 1)} := by rfl

@[grind =]
theorem mem_greedyBlockSet_iff {β : CantorRealBase} {n : ℕ} {w : List ℕ} :
    w ∈ β.greedyBlockSet n ↔
      ∃ (hn : 0 < n) (hlen : w.length = n),
        (∀ (k : ℕ) (hk : k < n - 1), w[k]'(by omega) = β.quasiGreedy k) ∧
        w[n - 1]'(by omega) < β.quasiGreedy (n - 1) := Iff.rfl

/-- Prefix-block decomposition of `D_β`:
`a ∈ D_β` if and only if there exist `n ≥ 1`, `w ∈ X_{β, n}`, and `b ∈ D_{β^{(n)}}` such that
`a = w ++ₛ b`. -/
theorem mem_greedySet_iff_exists_greedyBlockSet {a : ℕ → ℕ} :
    a ∈ β.greedySet ↔
      ∃ (n : ℕ) (w : List ℕ) (b : ℕ → ℕ),
        w ∈ β.greedyBlockSet n ∧ b ∈ (β.shift n).greedySet ∧ a = PiNat.prependWord w b := by
  constructor
  · intro ha
    have h0 := (β.mem_greedySet_iff.mp ha) 0
    simp only [SymbolicDynamics.FullShift.shift_zero, shift_zero] at h0
    rcases h0 with ⟨m, hpref, hlt⟩
    simp only [Pi.toLex_apply] at hpref hlt
    let w : List ℕ := List.ofFn fun i : Fin (m + 1) ↦ a i.1
    refine ⟨m + 1, w, SymbolicDynamics.FullShift.shift (m + 1) a, ?_, ?_, ?_⟩
    · refine ⟨Nat.succ_pos m, by simp [w], fun k hk ↦ ?_, ?_⟩
      · simp only [w, List.getElem_ofFn]
        exact hpref k (by omega)
      · simp only [w, List.getElem_ofFn, Nat.add_sub_cancel]
        exact hlt
    · rw [(β.shift (m + 1)).mem_greedySet_iff]
      intro k
      simpa [Nat.add_assoc, ← SymbolicDynamics.FullShift.shift_add] using
        (β.mem_greedySet_iff.mp ha) (m + 1 + k)
    · ext k
      by_cases hk : k < m + 1
      · rw [PiNat.prependWord_apply_of_lt (by simpa [w] using hk)]
        simp only [w, List.getElem_ofFn]
      · rw [PiNat.prependWord_apply_of_le (by simp [w]; omega)]
        simp only [w, List.length_ofFn, SymbolicDynamics.FullShift.shift_apply]
        congr 1; omega
  · rintro ⟨n, w, b, ⟨hn, hlen, hpref, hlt⟩, hb, rfl⟩
    rw [β.mem_greedySet_iff]
    intro m
    by_cases hm : m < n
    · have hle_shift : toLex (SymbolicDynamics.FullShift.shift m β.quasiGreedy) ≤
          toLex (β.shift m).quasiGreedy :=
        β.shift_quasiGreedy_lexLe m
      have hlt_shift : toLex (SymbolicDynamics.FullShift.shift m (PiNat.prependWord w b)) <
          toLex (SymbolicDynamics.FullShift.shift m β.quasiGreedy) := by
        refine ⟨n - 1 - m, fun k hk ↦ ?_, ?_⟩
        · rw [Pi.toLex_apply, Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply,
            SymbolicDynamics.FullShift.shift_apply, PiNat.prependWord_apply_of_lt (by omega)]
          exact hpref (m + k) (by omega)
        · rw [Pi.toLex_apply, Pi.toLex_apply, SymbolicDynamics.FullShift.shift_apply,
            SymbolicDynamics.FullShift.shift_apply, PiNat.prependWord_apply_of_lt (by omega)]
          have heq : m + (n - 1 - m) = n - 1 := by omega
          simpa [heq] using hlt
      exact lt_of_lt_of_le hlt_shift hle_shift
    · have hshift : SymbolicDynamics.FullShift.shift m (PiNat.prependWord w b) =
          SymbolicDynamics.FullShift.shift (m - n) b := by
        ext k
        rw [SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
          PiNat.prependWord_apply_of_le (by omega)]
        congr 1; omega
      rw [hshift]
      have hbase : β.shift m = (β.shift n).shift (m - n) := by
        rw [shift_shift]; congr 1; omega
      rw [hbase]
      exact ((β.shift n).mem_greedySet_iff.mp hb) (m - n)

/-- Every finite prefix of `d_β^*(1)` is a prefix of some element of `D_β`. -/
theorem exists_mem_greedySet_prefix_quasiGreedy (M : ℕ) :
    ∃ a ∈ β.greedySet, ∀ k < M, a k = β.quasiGreedy k :=
  ⟨fun k ↦ if k < M then β.quasiGreedy k else 0,
    β.truncate_quasiGreedy_mem_greedySet M,
    fun k hk ↦ by simp [hk]⟩

end Parry

end PaperLib.CantorRealBase

