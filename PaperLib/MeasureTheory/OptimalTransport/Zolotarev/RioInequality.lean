module

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.RioBetaBump
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Quantile

/-!
# Sharp Rio / Belili–Heinich Wasserstein-vs-Zolotarev Inequality and Converse

Proves Rio's sharp Wasserstein-vs-Zolotarev inequality
$W_k(\mu, \nu)^k \le \frac{(2k - 1)!}{(k - 1)!} Z_k(\mu, \nu)$ (together with the exponential
simplification $2^{2k - 2} k!\, Z_k(\mu, \nu)$ and the real-valued $1/k$-power bounds) for all
Borel probability measures $\mu, \nu$ on $\mathbb{R}$ and $k \ge 1$ by decomposing the truncated
region $\{z \in (-R, R) : F_\mu(z) < F_\nu(z)\}$ into countable open intervals supporting
rescaled Beta-bump potentials and mollifying. Also establishes the Hölder–Taylor converse
inequality for $k \ge 2$ under matching moments of orders $1 \le j < k$, as well as unmarked
$k = 1$ equality and $k = 2$ symmetric two-Dirac strictness witnesses under standard Lean axioms.

## Main declarations

* `MeasureTheory.wassersteinEDist_pow_le_rio_mul_zolotarevEDist`,
  `MeasureTheory.wassersteinEDist_pow_le_two_pow_mul_factorial_mul_zolotarevEDist`: Rio's
  inequality and its $2^{2k - 2} k!$ corollary in `ℝ≥0∞`.
* `MeasureTheory.wassersteinEDist_ne_top_of_zolotarevEDist_ne_top`,
  `MeasureTheory.wassersteinDist_le_rio_mul_zolotarevDist_rpow`,
  `MeasureTheory.wassersteinDist_le_two_pow_mul_factorial_zolotarevDist_rpow`: finiteness transfer
  and real-valued $1/k$-power bounds.
* `MeasureTheory.zolotarevEDist_le_converse_wasserstein`,
  `MeasureTheory.zolotarevDist_le_converse_wasserstein`: Hölder–Taylor converse inequality for
  $k \ge 2$ under matching lower moments.
* `MeasureTheory.wassersteinEDist_one_dirac_eq_zolotarevEDist`,
  `MeasureTheory.zolotarevDist_two_dirac_symmetric_witness`: $k = 1$ Dirac equality and $k = 2$
  symmetric two-Dirac witness.
-/

public section

open Filter Set ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### Open-component Beta-bump decomposition and quantile truncation -/

section OpenComponentDecomposition

private lemma connectedComponentIn_eq_Ioo {U : Set ℝ} {R : ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (-R) R) {x : ℝ} (hx : x ∈ U) :
    connectedComponentIn U x =
      Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
  set C := connectedComponentIn U x
  have hC_sub : C ⊆ Ioo (-R) R := (connectedComponentIn_subset U x).trans hU_sub
  have hC_ne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hC_bddB : BddBelow C := ⟨-R, fun y hy ↦ (hC_sub hy).1.le⟩
  have hC_bddA : BddAbove C := ⟨R, fun y hy ↦ (hC_sub hy).2.le⟩
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  ext y
  constructor
  · intro hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
    have h1 : y - ε / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |y - ε / 2 - y| = ε / 2 := by
        rw [show y - ε / 2 - y = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have h2 : y + ε / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |y + ε / 2 - y| = ε / 2 := by
        rw [show y + ε / 2 - y = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hC_bddB h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hC_bddA h2)⟩
  · intro hy
    obtain ⟨c₁, hc₁, hc₁y⟩ := (csInf_lt_iff hC_bddB hC_ne).mp hy.1
    obtain ⟨c₂, hc₂, hyc₂⟩ := (lt_csSup_iff hC_bddA hC_ne).mp hy.2
    exact isPreconnected_connectedComponentIn.ordConnected.out hc₁ hc₂ ⟨hc₁y.le, hyc₂.le⟩

private noncomputable def openCompInterval (U : Set ℝ) (q : ℕ → ℚ) (n : ℕ) : ℝ × ℝ := by
  classical
  exact if (q n : ℝ) ∈ U ∧ ∀ m < n, (q m : ℝ) ∉ connectedComponentIn U (q n : ℝ) then
    (sInf (connectedComponentIn U (q n : ℝ)), sSup (connectedComponentIn U (q n : ℝ)))
  else (0, 0)

private lemma openCompInterval_subset {U : Set ℝ} {R : ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (-R) R) (q : ℕ → ℚ) (n : ℕ) :
    Ioo (openCompInterval U q n).1 (openCompInterval U q n).2 ⊆ U := by
  classical
  dsimp only [openCompInterval]
  split_ifs with h
  · rw [← connectedComponentIn_eq_Ioo hU_open hU_sub h.1]
    exact connectedComponentIn_subset U (q n : ℝ)
  · simp

private lemma openCompInterval_disjoint {U : Set ℝ} {R : ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (-R) R) (q : ℕ → ℚ) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (Ioo (openCompInterval U q n₁).1 (openCompInterval U q n₁).2)
      (Ioo (openCompInterval U q n₂).1 (openCompInterval U q n₂).2) := by
  classical
  dsimp only [openCompInterval]
  split_ifs with h₁ h₂
  · rw [← connectedComponentIn_eq_Ioo hU_open hU_sub h₁.1,
      ← connectedComponentIn_eq_Ioo hU_open hU_sub h₂.1, Set.disjoint_left]
    intro z hz₁ hz₂
    have heq : connectedComponentIn U (q n₁ : ℝ) = connectedComponentIn U (q n₂ : ℝ) :=
      (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h₂.2 n₁ hlt (heq ▸ mem_connectedComponentIn h₁.1)
    · exact h₁.2 n₂ hlt (heq.symm ▸ mem_connectedComponentIn h₂.1)
  · simp
  · simp
  · simp

private lemma exists_openCompInterval_eq_connectedComponentIn {U : Set ℝ} {R : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo (-R) R) {q : ℕ → ℚ} (hq : Function.Surjective q)
    {x : ℝ} (hx : x ∈ U) :
    ∃ n : ℕ, connectedComponentIn U x =
      Ioo (openCompInterval U q n).1 (openCompInterval U q n).2 := by
  classical
  set C := connectedComponentIn U x
  have hex_r : ∃ r : ℚ, (r : ℝ) ∈ C := Rat.denseRange_cast.exists_mem_open
    hU_open.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨r, hr⟩ := hex_r
  obtain ⟨m, rfl⟩ := hq r
  have hex_n : ∃ m : ℕ, (q m : ℝ) ∈ C := ⟨m, hr⟩
  let n := Nat.find hex_n
  have hn_mem : (q n : ℝ) ∈ C := Nat.find_spec hex_n
  have hnU : (q n : ℝ) ∈ U := connectedComponentIn_subset U x hn_mem
  have hC_eq : C = connectedComponentIn U (q n : ℝ) := connectedComponentIn_eq hn_mem
  have hcond : (q n : ℝ) ∈ U ∧ ∀ j < n, (q j : ℝ) ∉ connectedComponentIn U (q n : ℝ) :=
    ⟨hnU, fun j hj ↦ hC_eq ▸ Nat.find_min hex_n hj⟩
  refine ⟨n, ?_⟩
  dsimp only [openCompInterval]
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hcond h'),
    ← connectedComponentIn_eq_Ioo hU_open hU_sub hnU, hC_eq]

private noncomputable def bumpTerm (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (k : ℕ)
    (p : Bool × ℕ) : ℝ → ℝ :=
  if p.1 then
    bumpOn k (openCompInterval Upos q p.2).1 (openCompInterval Upos q p.2).2
  else
    -bumpOn k (openCompInterval Uneg q p.2).1 (openCompInterval Uneg q p.2).2

private noncomputable def compInterval (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (p : Bool × ℕ) :
    ℝ × ℝ :=
  if p.1 then openCompInterval Upos q p.2 else openCompInterval Uneg q p.2

private lemma compInterval_subset {Upos Uneg : Set ℝ} {R : ℝ}
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (q : ℕ → ℚ) (p : Bool × ℕ) :
    Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2 ⊆ Ioo (-R) R := by
  cases pb : p.1
  · simp only [compInterval, pb, Bool.false_eq_true, ↓reduceIte]
    exact (openCompInterval_subset hneg_open hneg_sub q p.2).trans hneg_sub
  · simp only [compInterval, pb, ↓reduceIte]
    exact (openCompInterval_subset hpos_open hpos_sub q p.2).trans hpos_sub

private lemma pairwiseDisjoint_compInterval {Upos Uneg : Set ℝ} {R : ℝ}
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) :
    (Set.univ : Set (Bool × ℕ)).PairwiseDisjoint
      (fun p ↦ Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2) := by
  intro p₁ _ p₂ _ hne
  rcases p₁ with ⟨b₁, n₁⟩; rcases p₂ with ⟨b₂, n₂⟩
  cases b₁ <;> cases b₂
  · have hn : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
    simpa [compInterval] using openCompInterval_disjoint hneg_open hneg_sub q hn
  · simp only [compInterval]
    exact hdisj.symm.mono (openCompInterval_subset hneg_open hneg_sub q n₁)
      (openCompInterval_subset hpos_open hpos_sub q n₂)
  · simp only [compInterval]
    exact hdisj.mono (openCompInterval_subset hpos_open hpos_sub q n₁)
      (openCompInterval_subset hneg_open hneg_sub q n₂)
  · have hn : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
    simpa [compInterval] using openCompInterval_disjoint hpos_open hpos_sub q hn

private lemma Ioo_quantile_subset_interior_cdf_lt {μ ν : Measure ℝ}
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (_h_lt : ν.quantile t < μ.quantile t) :
    Ioo (ν.quantile t) (μ.quantile t) ⊆ interior {z : ℝ | cdf μ z < cdf ν z} := by
  intro u hu
  let v := (ν.quantile t + u) / 2
  let w := (u + μ.quantile t) / 2
  have hv_cdf : t ≤ cdf ν v :=
    (Measure.quantile_le_iff ν ht.1 ht.2).mp (by dsimp [v]; linarith [hu.1])
  have hw_cdf : cdf μ w < t :=
    (Measure.lt_quantile_iff μ ht.1 ht.2).mp (by dsimp [w]; linarith [hu.2])
  have hsub : Ioo v w ⊆ {z : ℝ | cdf μ z < cdf ν z} := fun z hz ↦
    lt_of_le_of_lt (monotone_cdf μ hz.2.le)
      (lt_of_lt_of_le hw_cdf (hv_cdf.trans (monotone_cdf ν hz.1.le)))
  exact interior_maximal hsub isOpen_Ioo
    ⟨by dsimp [v]; linarith [hu.1], by dsimp [w]; linarith [hu.2]⟩

private lemma bumpTerm_eq_zero_of_notMem (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (k : ℕ)
    (p : Bool × ℕ) {x : ℝ}
    (hx : x ∉ Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2) :
    bumpTerm Upos Uneg q k p x = 0 := by
  cases pb : p.1
  · simp only [compInterval, pb, Bool.false_eq_true, ↓reduceIte] at hx
    simp only [bumpTerm, pb, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply,
      bumpOn_eq_zero_of_notMem k hx, neg_zero]
  · simp only [compInterval, pb, ↓reduceIte] at hx
    simp only [bumpTerm, pb, ↓reduceIte, bumpOn_eq_zero_of_notMem k hx]

private lemma bumpTerm_abs_le {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (q : ℕ → ℚ) (k : ℕ) (p : Bool × ℕ) (x : ℝ) :
    |bumpTerm Upos Uneg q k p x| ≤ (2 * R) ^ (k - 1) := by
  set a := (compInterval Upos Uneg q p).1
  set b := (compInterval Upos Uneg q p).2
  rcases le_or_gt b a with hba | hab
  · have hnot : x ∉ Ioo a b := fun hx ↦ absurd (hx.1.trans hx.2) (not_lt_of_ge hba)
    rw [bumpTerm_eq_zero_of_notMem Upos Uneg q k p hnot, abs_zero]
    positivity
  · have hcc : Icc a b ⊆ Icc (-R) R := by
      rw [← closure_Ioo (a := a) (b := b) hab.ne,
        ← closure_Ioo (a := -R) (b := R) (by linarith : (-R : ℝ) ≠ R)]
      exact closure_mono (compInterval_subset hpos_open hneg_open hpos_sub hneg_sub q p)
    have ha : -R ≤ a := (hcc ⟨le_rfl, hab.le⟩).1
    have hb : b ≤ R := (hcc ⟨hab.le, le_rfl⟩).2
    have hpow_le : (b - a) ^ (k - 1) ≤ (2 * R) ^ (k - 1) :=
      pow_le_pow_left₀ (sub_pos.mpr hab).le (by linarith) (k - 1)
    cases pb : p.1
    · have hab' : (openCompInterval Uneg q p.2).1 < (openCompInterval Uneg q p.2).2 := by
        simpa [a, b, compInterval, pb] using hab
      have hba_eq : (openCompInterval Uneg q p.2).2 - (openCompInterval Uneg q p.2).1 = b - a :=
        by simp [a, b, compInterval, pb]
      have hle := bumpOn_le k hab' x; rw [hba_eq] at hle
      have hnn :=
        bumpOn_nonneg k (openCompInterval Uneg q p.2).1 (openCompInterval Uneg q p.2).2 x
      simp only [bumpTerm, pb, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, abs_neg,
        abs_of_nonneg hnn]
      exact hle.trans hpow_le
    · have hab' : (openCompInterval Upos q p.2).1 < (openCompInterval Upos q p.2).2 := by
        simpa [a, b, compInterval, pb] using hab
      have hba_eq : (openCompInterval Upos q p.2).2 - (openCompInterval Upos q p.2).1 = b - a :=
        by simp [a, b, compInterval, pb]
      have hle := bumpOn_le k hab' x; rw [hba_eq] at hle
      have hnn :=
        bumpOn_nonneg k (openCompInterval Upos q p.2).1 (openCompInterval Upos q p.2).2 x
      simp only [bumpTerm, pb, ↓reduceIte, abs_of_nonneg hnn]
      exact hle.trans hpow_le

private noncomputable def bumpSum (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (k N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range N, bumpTerm Upos Uneg q k p x

private lemma measurable_bumpSum (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (k N : ℕ) :
    Measurable (bumpSum Upos Uneg q k N) := by
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  cases pb : p.1
  · simp only [bumpTerm, pb, Bool.false_eq_true, ↓reduceIte]
    exact (measurable_bumpOn k _ _).neg
  · simp only [bumpTerm, pb, ↓reduceIte]
    exact measurable_bumpOn k _ _

private lemma bumpSum_eq_zero_of_notMem {Upos Uneg : Set ℝ} {R : ℝ}
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (q : ℕ → ℚ) (k N : ℕ) {x : ℝ} (hx : x ∉ Ioo (-R) R) :
    bumpSum Upos Uneg q k N x = 0 :=
  Finset.sum_eq_zero fun p _ ↦ bumpTerm_eq_zero_of_notMem Upos Uneg q k p
    fun hp ↦ hx (compInterval_subset hpos_open hneg_open hpos_sub hneg_sub q p hp)

private lemma bumpSum_abs_le {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) (k N : ℕ) (x : ℝ) :
    |bumpSum Upos Uneg q k N x| ≤ (2 * R) ^ (k - 1) := by
  let F := (Finset.univ : Finset Bool) ×ˢ Finset.range N
  have hpd := pairwiseDisjoint_compInterval hpos_open hneg_open hpos_sub hneg_sub hdisj q
  by_cases hx : ∃ p ∈ F, x ∈ Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2
  · rcases hx with ⟨p, hp, hxp⟩
    have hsum : bumpSum Upos Uneg q k N x = bumpTerm Upos Uneg q k p x := by
      refine Finset.sum_eq_single_of_mem p hp fun p' _ hne ↦ ?_
      exact bumpTerm_eq_zero_of_notMem Upos Uneg q k p' fun hxp' ↦
        (hpd (Set.mem_univ p) (Set.mem_univ p') hne.symm).notMem_of_mem_left hxp hxp'
    rw [hsum]
    exact bumpTerm_abs_le hR hpos_open hneg_open hpos_sub hneg_sub q k p x
  · push Not at hx
    have hzero : bumpSum Upos Uneg q k N x = 0 :=
      Finset.sum_eq_zero fun p hp ↦ bumpTerm_eq_zero_of_notMem Upos Uneg q k p (hx p hp)
    rw [hzero, abs_zero]
    positivity

private lemma bumpSum_contDiff_and_lip {Upos Uneg : Set ℝ} {R : ℝ}
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ContDiff ℝ ((k - 2 : ℕ) : ℕ∞ω) (bumpSum Upos Uneg q k N) ∧
      LipschitzWith ((k - 1).factorial : ℝ≥0)
        (iteratedDeriv (k - 2) (bumpSum Upos Uneg q k N)) := by
  let F := (Finset.univ : Finset Bool) ×ˢ Finset.range N
  have hterm : ∀ p : Bool × ℕ,
      ContDiff ℝ ((k - 2 : ℕ) : ℕ∞ω) (bumpTerm Upos Uneg q k p) ∧
        (∀ x ∉ Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2,
          iteratedDeriv (k - 2) (bumpTerm Upos Uneg q k p) x = 0) ∧
        LipschitzWith ((k - 1).factorial : ℝ≥0)
          (iteratedDeriv (k - 2) (bumpTerm Upos Uneg q k p)) := fun p ↦ by
    cases pb : p.1
    · have hterm_eq : bumpTerm Upos Uneg q k p =
          -bumpOn k (openCompInterval Uneg q p.2).1 (openCompInterval Uneg q p.2).2 := by
        simp [bumpTerm, pb]
      have hint_eq : compInterval Upos Uneg q p = openCompInterval Uneg q p.2 := by
        simp [compInterval, pb]
      rw [hterm_eq, hint_eq]
      refine ⟨(contDiff_bumpOn k hk _ _).neg, fun x hx ↦ ?_, ?_⟩
      · rw [iteratedDeriv_neg, iteratedDeriv_bumpOn_eq_zero_of_notMem k hk hx, neg_zero]
      · have hneg : iteratedDeriv (k - 2)
            (-bumpOn k (openCompInterval Uneg q p.2).1 (openCompInterval Uneg q p.2).2) =
            -iteratedDeriv (k - 2)
              (bumpOn k (openCompInterval Uneg q p.2).1 (openCompInterval Uneg q p.2).2) := by
          ext x; simp [iteratedDeriv_neg]
        rw [hneg]
        exact (lipschitzWith_iteratedDeriv_bumpOn k hk _ _).neg
    · have hterm_eq : bumpTerm Upos Uneg q k p =
          bumpOn k (openCompInterval Upos q p.2).1 (openCompInterval Upos q p.2).2 := by
        simp [bumpTerm, pb]
      have hint_eq : compInterval Upos Uneg q p = openCompInterval Upos q p.2 := by
        simp [compInterval, pb]
      rw [hterm_eq, hint_eq]
      exact ⟨contDiff_bumpOn k hk _ _, fun x hx ↦ iteratedDeriv_bumpOn_eq_zero_of_notMem k hk hx,
        lipschitzWith_iteratedDeriv_bumpOn k hk _ _⟩
  have hcd_sum : ContDiff ℝ ((k - 2 : ℕ) : ℕ∞ω) (bumpSum Upos Uneg q k N) :=
    ContDiff.sum fun p _ ↦ (hterm p).1
  have hid_sum : iteratedDeriv (k - 2) (bumpSum Upos Uneg q k N) =
      fun x ↦ ∑ p ∈ F, iteratedDeriv (k - 2) (bumpTerm Upos Uneg q k p) x := by
    ext x
    have hsum_fn : bumpSum Upos Uneg q k N = ∑ p ∈ F, bumpTerm Upos Uneg q k p := by
      ext y; simp [bumpSum, F]
    rw [hsum_fn, iteratedDeriv_sum (fun p _ ↦ (hterm p).1.contDiffAt)]
  have hpd : (F : Set (Bool × ℕ)).PairwiseDisjoint
      (fun p ↦ Ioo (compInterval Upos Uneg q p).1 (compInterval Upos Uneg q p).2) :=
    (pairwiseDisjoint_compInterval hpos_open hneg_open hpos_sub hneg_sub hdisj q).subset
      (Set.subset_univ (F : Set (Bool × ℕ)))
  have hlip_sum : LipschitzWith ((k - 1).factorial : ℝ≥0)
      (iteratedDeriv (k - 2) (bumpSum Upos Uneg q k N)) := by
    rw [hid_sum]
    exact lipschitzWith_sum_of_disjoint_Ioo F
      (fun p ↦ (compInterval Upos Uneg q p).1) (fun p ↦ (compInterval Upos Uneg q p).2)
      (fun p ↦ iteratedDeriv (k - 2) (bumpTerm Upos Uneg q k p))
      ((k - 1).factorial : ℝ≥0) hpd (fun p _ x hx ↦ (hterm p).2.1 x hx)
      (fun p _ ↦ (hterm p).2.2)
  exact ⟨hcd_sum, hlip_sum⟩

private noncomputable def antiderivBumpSum (Upos Uneg : Set ℝ) (q : ℕ → ℚ) (k N : ℕ)
    (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, bumpSum Upos Uneg q k N t

private lemma intervalIntegrable_bumpSum {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) (k N : ℕ) (a b : ℝ) :
    IntervalIntegrable (bumpSum Upos Uneg q k N) volume a b := by
  refine (intervalIntegrable_const (c := (2 * R) ^ (k - 1))).mono_fun
    (measurable_bumpSum Upos Uneg q k N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (bumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N t).trans
    (le_abs_self _)

private lemma antiderivBumpSum_abs_le {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (x : ℝ) :
    |antiderivBumpSum Upos Uneg q k N x| ≤ (2 * R) ^ k := by
  let g := bumpSum Upos Uneg q k N
  have hnorm : |∫ t in (0 : ℝ)..x, g t| ≤ ∫ t in uIoc (0 : ℝ) x, |g t| := by
    rcases le_total 0 x with hx | hx
    · rw [uIoc_of_le hx, ← intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm hx
    · rw [intervalIntegral.integral_symm x 0, abs_neg, uIoc_comm, uIoc_of_le hx,
        ← intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm hx
  have hint_g : IntegrableOn (fun t : ℝ ↦ |g t|) (Ioo (-R) R) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 * R) ^ (k - 1))).mono'
      (continuous_abs.measurable.comp (measurable_bumpSum Upos Uneg q k N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact bumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N t
  have hzero : ∫ t in uIoc (0 : ℝ) x, |g t| =
      ∫ t in uIoc (0 : ℝ) x ∩ Ioo (-R) R, |g t| := by
    rw [← integral_indicator measurableSet_uIoc,
      ← integral_indicator (measurableSet_uIoc.inter measurableSet_Ioo)]
    congr 1; ext t
    by_cases ht : t ∈ uIoc (0 : ℝ) x <;> by_cases hmem : t ∈ Ioo (-R) R <;>
      simp [ht, hmem, g, bumpSum_eq_zero_of_notMem hpos_open hneg_open hpos_sub hneg_sub q k N]
  have hmono1 : ∫ t in uIoc (0 : ℝ) x ∩ Ioo (-R) R, |g t| ≤ ∫ t in Ioo (-R) R, |g t| :=
    setIntegral_mono_set hint_g (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ h.2)
  have hmono2 : ∫ t in Ioo (-R) R, |g t| ≤ ∫ _ in Ioo (-R) R, (2 * R) ^ (k - 1) :=
    setIntegral_mono_on hint_g (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun t _ ↦
        bumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N t
  have hconst : ∫ _ in Ioo (-R) R, (2 * R) ^ (k - 1) = (2 * R) ^ k := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul,
      show R - -R = 2 * R by ring, ← pow_succ']
    congr 1; omega
  exact hnorm.trans (hzero ▸ hmono1.trans (hmono2.trans hconst.le))

private lemma antiderivBumpSum_lip {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) (k N : ℕ) :
    LipschitzWith (Real.toNNReal ((2 * R) ^ (k - 1))) (antiderivBumpSum Upos Uneg q k N) := by
  rw [lipschitzWith_iff_norm_sub_le, Real.coe_toNNReal _ (by positivity)]
  intro x y
  have hi := intervalIntegrable_bumpSum hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N 0
  rw [antiderivBumpSum, antiderivBumpSum,
    intervalIntegral.integral_interval_sub_left (hi x) (hi y), Real.norm_eq_abs, Real.norm_eq_abs]
  have hle : ∀ u v : ℝ, u ≤ v →
      |∫ t in u..v, bumpSum Upos Uneg q k N t| ≤ (2 * R) ^ (k - 1) * (v - u) := fun u v huv ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in u..v, bumpSum Upos Uneg q k N t‖
        ≤ ∫ t in u..v, ‖bumpSum Upos Uneg q k N t‖ :=
          intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ _ in u..v, (2 * R) ^ (k - 1) := by
          have hint_n :=
            (intervalIntegrable_bumpSum hR hpos_open hneg_open hpos_sub hneg_sub hdisj
              q k N u v).norm
          refine intervalIntegral.integral_mono_on huv hint_n intervalIntegrable_const
            fun t _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact bumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N t
      _ = (2 * R) ^ (k - 1) * (v - u) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx
  · rw [intervalIntegral.integral_symm x y, abs_neg, ← abs_neg (x - y), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy

private lemma antiderivBumpSum_contDiff_and_lip {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) (antiderivBumpSum Upos Uneg q k N) ∧
      LipschitzWith ((k - 1).factorial : ℝ≥0)
        (iteratedDeriv (k - 1) (antiderivBumpSum Upos Uneg q k N)) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hlip := antiderivBumpSum_lip hR hpos_open hneg_open hpos_sub hneg_sub hdisj q 1 N
    have h1 : Real.toNNReal ((2 * R) ^ (1 - 1)) = 1 := by simp
    rw [h1] at hlip
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    refine ⟨contDiff_zero.mpr hlip.continuous, ?_⟩
    rw [iteratedDeriv_zero]
    exact hlip
  · obtain ⟨hcd_sum, hlip_sum⟩ :=
      bumpSum_contDiff_and_lip hpos_open hneg_open hpos_sub hneg_sub hdisj q hk2 N
    have hderiv_at : ∀ x : ℝ, HasDerivAt (antiderivBumpSum Upos Uneg q k N)
        (bumpSum Upos Uneg q k N x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_bumpSum hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N 0 x)
        (hcd_sum.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
        hcd_sum.continuous.continuousAt
    have hdiff : Differentiable ℝ (antiderivBumpSum Upos Uneg q k N) :=
      fun x ↦ (hderiv_at x).differentiableAt
    have hderiv_eq : deriv (antiderivBumpSum Upos Uneg q k N) = bumpSum Upos Uneg q k N := by
      ext x; exact (hderiv_at x).deriv
    have hsucc_nat : k - 1 = (k - 2) + 1 := by omega
    have hsucc : ((k - 1 : ℕ) : ℕ∞ω) = ((k - 2 : ℕ) : ℕ∞ω) + 1 := by
      rw [hsucc_nat, Nat.cast_add, Nat.cast_one]
    have hcd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) (antiderivBumpSum Upos Uneg q k N) := by
      rw [hsucc, contDiff_succ_iff_deriv]
      exact ⟨hdiff, fun hω ↦ absurd hω WithTop.coe_ne_top, hderiv_eq ▸ hcd_sum⟩
    have hiter : iteratedDeriv (k - 1) (antiderivBumpSum Upos Uneg q k N) =
        iteratedDeriv (k - 2) (bumpSum Upos Uneg q k N) := by
      rw [hsucc_nat, iteratedDeriv_succ', hderiv_eq]
    exact ⟨hcd, hiter ▸ hlip_sum⟩

private lemma antiderivBumpSum_zolotarev_bound {Upos Uneg : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hpos_open : IsOpen Upos) (hneg_open : IsOpen Uneg)
    (hpos_sub : Upos ⊆ Ioo (-R) R) (hneg_sub : Uneg ⊆ Ioo (-R) R)
    (hdisj : Disjoint Upos Uneg) (q : ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (((k - 1).factorial : ℝ)⁻¹ *
      |(∫ x, antiderivBumpSum Upos Uneg q k N x ∂μ) -
        (∫ x, antiderivBumpSum Upos Uneg q k N x ∂ν)|) ≤ zolotarevEDist k μ ν := by
  let H := antiderivBumpSum Upos Uneg q k N
  obtain ⟨hH_cd, hH_lip⟩ :=
    antiderivBumpSum_contDiff_and_lip hR hpos_open hneg_open hpos_sub hneg_sub hdisj q hk N
  have hH_lip_glob := antiderivBumpSum_lip hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N
  let c : ℝ := ((k - 1).factorial : ℝ)⁻¹
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  let h : ℕ → ℝ → ℝ := fun m x ↦ c * radialMollification normalizedRadialBump (δ m) H x
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have htest : ∀ m : ℕ, IsZolotarevTest k (h m) := fun m ↦
    isZolotarevTest_mollified_antideriv hk (hδ_pos m) hH_cd hH_lip
  have hbound_pt : ∀ m : ℕ, ∀ x : ℝ, ‖h m x‖ ≤ c * (2 * R) ^ k := fun m x ↦ by
    have hmol_le : |radialMollification normalizedRadialBump (δ m) H x| ≤ (2 * R) ^ k := by
      rw [radialMollification_apply, ← Real.norm_eq_abs]
      calc ‖∫ w : ℝ, H (x - w) * rescaledMollifier normalizedRadialBump (δ m) w‖
          ≤ ∫ w : ℝ, ‖H (x - w) * rescaledMollifier normalizedRadialBump (δ m) w‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w : ℝ, (2 * R) ^ k * rescaledMollifier normalizedRadialBump (δ m) w := by
            have hint := (integrable_rescaledMollifier (hδ_pos m)
              (integrable_normalizedRadialBump (E := ℝ))).const_mul ((2 * R) ^ k)
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              hint (Filter.Eventually.of_forall fun w ↦ ?_)
            have hnn := rescaledMollifier_nonneg (hδ_pos m).le normalizedRadialBump_nonneg w
            dsimp only
            rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (antiderivBumpSum_abs_le hR hpos_open hneg_open
              hpos_sub hneg_sub hdisj q hk N (x - w)) hnn
        _ = (2 * R) ^ k := by
            rw [integral_const_mul, integral_rescaledMollifier (hδ_pos m),
              integral_normalizedRadialBump, mul_one]
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    rw [Real.norm_eq_abs]
    simp only [h, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hmol_le hc0
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall hδ_pos⟩
  have hm_tend : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Tendsto (fun m ↦ ∫ x, h m x ∂η) atTop (𝓝 (∫ x, c * H x ∂η)) := fun η _ ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ c * (2 * R) ^ k)
      (fun m ↦ ((isZolotarevTest_iff.mp (htest m)).1.continuous).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun x ↦ hbound_pt m x)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have ht_mol : Tendsto (fun m ↦ radialMollification normalizedRadialBump (δ m) H x)
        atTop (𝓝 (H x)) :=
      (tendsto_radialMollification_of_lipschitzWith normalizedRadialBump_nonneg
        (fun _ hw ↦ normalizedRadialBump_eq_zero_of_one_le_norm hw)
        integral_normalizedRadialBump hH_lip_glob x).comp hδ_tend
    exact tendsto_const_nhds.mul ht_mol
  have hdiff_tend : Tendsto (fun m ↦ ENNReal.ofReal |(∫ x, h m x ∂μ) - (∫ x, h m x ∂ν)|)
      atTop (𝓝 (ENNReal.ofReal (c * |(∫ x, H x ∂μ) - (∫ x, H x ∂ν)|))) := by
    have heq : c * |(∫ x, H x ∂μ) - (∫ x, H x ∂ν)| =
        |(∫ x, c * H x ∂μ) - (∫ x, c * H x ∂ν)| := by
      have hc0 : 0 ≤ c := by dsimp [c]; positivity
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    rw [heq]
    exact ENNReal.tendsto_ofReal (((hm_tend μ).sub (hm_tend ν)).abs)
  exact le_of_tendsto hdiff_tend
    (Filter.Eventually.of_forall fun m ↦ le_zolotarevEDist_of_isZolotarevTest (htest m))

private lemma clamp_sub_eq_of_lt {R x y : ℝ} (hmax : max (-R) x < min R y) :
    |max (-R) (min R y) - max (-R) (min R x)| = min R y - max (-R) x := by
  have hxR : x ≤ R := (le_max_right (-R) x).trans (hmax.le.trans (min_le_left R y))
  have hyR : -R ≤ min R y := (le_max_left (-R) x).trans hmax.le
  rw [max_eq_right hyR, min_eq_right hxR, abs_of_pos (sub_pos.mpr hmax)]

private lemma clamp_eq_of_min_le_max {R x y : ℝ} (hxy : x ≤ y) (hmin : min R y ≤ max (-R) x) :
    max (-R) (min R y) = max (-R) (min R x) := by
  refine le_antisymm (max_le (le_max_left _ _) ?_)
    (max_le_max_left _ (min_le_min_left _ hxy))
  rcases le_total R x with hRx | hxR
  · rw [min_eq_left hRx]
    exact (min_le_left R y).trans (le_max_right _ _)
  · rw [min_eq_right hxR]
    rcases le_total x (-R) with hxR' | hRx'
    · exact (hmin.trans (max_eq_left hxR').le).trans (le_max_left _ _)
    · exact (hmin.trans (max_eq_right hRx').le).trans (le_max_right _ _)

private lemma clamp_abs_sub_monotone {R₁ R₂ x y : ℝ} (h12 : R₁ ≤ R₂) :
    |max (-R₁) (min R₁ y) - max (-R₁) (min R₁ x)| ≤
      |max (-R₂) (min R₂ y) - max (-R₂) (min R₂ x)| := by
  have hsym : ∀ a b : ℝ, a ≤ b →
      |max (-R₁) (min R₁ b) - max (-R₁) (min R₁ a)| ≤
        |max (-R₂) (min R₂ b) - max (-R₂) (min R₂ a)| := fun a b hab ↦ by
    rcases le_or_gt (min R₁ b) (max (-R₁) a) with hmin | hmax
    · rw [clamp_eq_of_min_le_max hab hmin, sub_self, abs_zero]
      exact abs_nonneg _
    · have hmax2 : max (-R₂) a < min R₂ b := lt_of_le_of_lt
        (max_le_max_right a (by linarith)) (lt_of_lt_of_le hmax (min_le_min_right b h12))
      rw [clamp_sub_eq_of_lt hmax, clamp_sub_eq_of_lt hmax2]
      have ha' : max (-R₂) a ≤ max (-R₁) a := max_le_max_right a (by linarith)
      have hb' : min R₁ b ≤ min R₂ b := min_le_min_right b h12
      linarith
  rcases le_total x y with hxy | hyx
  · exact hsym x y hxy
  · rw [abs_sub_comm (max (-R₁) (min R₁ y)), abs_sub_comm (max (-R₂) (min R₂ y))]
    exact hsym y x hyx

private lemma antiderivBumpSum_quantile_props {μ ν : Measure ℝ}
    {R : ℝ} (hR : 0 < R) (q : ℕ → ℚ) (hq : Function.Surjective q) {k : ℕ} (hk : 1 ≤ k) :
    let Upos := interior {z : ℝ | cdf μ z < cdf ν z} ∩ Ioo (-R) R
    let Uneg := interior {z : ℝ | cdf ν z < cdf μ z} ∩ Ioo (-R) R
    let H := antiderivBumpSum Upos Uneg q k
    (∀ N t, t ∈ Ioo (0 : ℝ) 1 → 0 ≤ H N (μ.quantile t) - H N (ν.quantile t)) ∧
    (∀ N t, t ∈ Ioo (0 : ℝ) 1 →
      H N (μ.quantile t) - H N (ν.quantile t) ≤
        H (N + 1) (μ.quantile t) - H (N + 1) (ν.quantile t)) ∧
    (∀ t, t ∈ Ioo (0 : ℝ) 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) *
        |max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))| ^ k ≤
          H N (μ.quantile t) - H N (ν.quantile t)) := by
  intro Upos Uneg H
  have hpos_open : IsOpen Upos := isOpen_interior.inter isOpen_Ioo
  have hneg_open : IsOpen Uneg := isOpen_interior.inter isOpen_Ioo
  have hpos_sub : Upos ⊆ Ioo (-R) R := Set.inter_subset_right
  have hneg_sub : Uneg ⊆ Ioo (-R) R := Set.inter_subset_right
  have hdisj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : cdf μ z < cdf ν z := interior_subset hz1.1
    have h2 : cdf ν z < cdf μ z := interior_subset hz2.1
    exact absurd h1 (not_lt_of_gt h2)
  have hint_Ioo : ∀ (N : ℕ) (a b : ℝ),
      IntegrableOn (bumpSum Upos Uneg q k N) (Ioo a b) volume :=
    fun N a b ↦
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 * R) ^ (k - 1))).mono'
        (measurable_bumpSum Upos Uneg q k N).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs]
          exact bumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N u)
  have hH_Ioo : ∀ (N : ℕ) (x y : ℝ), x ≤ y →
      H N y - H N x = ∫ u in Ioo x y, bumpSum Upos Uneg q k N u := fun N x y hxy ↦ by
    dsimp [H, antiderivBumpSum]
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_bumpSum hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N 0 y)
      (intervalIntegrable_bumpSum hR hpos_open hneg_open hpos_sub hneg_sub hdisj q k N 0 x),
      intervalIntegral.integral_of_le hxy, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hpos_term_nn : ∀ n u, 0 ≤ bumpTerm Upos Uneg q k (true, n) u := fun n u ↦ by
    simp only [bumpTerm, ↓reduceIte]
    exact bumpOn_nonneg k _ _ u
  have hneg_term_np : ∀ n u, bumpTerm Upos Uneg q k (false, n) u ≤ 0 := fun n u ↦ by
    simp only [bumpTerm, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, Left.neg_nonpos_iff]
    exact bumpOn_nonneg k _ _ u
  have hsum_split : ∀ N u, bumpSum Upos Uneg q k N u =
      (∑ n ∈ Finset.range N, bumpTerm Upos Uneg q k (true, n) u) +
        (∑ n ∈ Finset.range N, bumpTerm Upos Uneg q k (false, n) u) := fun N u ↦ by
    dsimp [bumpSum]
    rw [Finset.sum_product]
    simp
  have hsum_succ : ∀ N u, bumpSum Upos Uneg q k (N + 1) u - bumpSum Upos Uneg q k N u =
      bumpTerm Upos Uneg q k (true, N) u + bumpTerm Upos Uneg q k (false, N) u := fun N u ↦ by
    rw [hsum_split (N + 1) u, hsum_split N u, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  have hpos_vanish : ∀ t ∈ Ioo (0 : ℝ) 1, ν.quantile t < μ.quantile t →
      ∀ u ∈ Ioo (ν.quantile t) (μ.quantile t), ∀ n,
        bumpTerm Upos Uneg q k (false, n) u = 0 := fun t ht hlt u hu n ↦
    bumpTerm_eq_zero_of_notMem Upos Uneg q k (false, n) fun hmem ↦
      absurd (show cdf μ u < cdf ν u from
          interior_subset (Ioo_quantile_subset_interior_cdf_lt ht hlt hu))
        (not_lt_of_gt (show cdf ν u < cdf μ u from
          interior_subset (openCompInterval_subset hneg_open hneg_sub q n hmem).1))
  have hneg_vanish : ∀ t ∈ Ioo (0 : ℝ) 1, μ.quantile t < ν.quantile t →
      ∀ u ∈ Ioo (μ.quantile t) (ν.quantile t), ∀ n,
        bumpTerm Upos Uneg q k (true, n) u = 0 := fun t ht hlt u hu n ↦
    bumpTerm_eq_zero_of_notMem Upos Uneg q k (true, n) fun hmem ↦
      absurd (show cdf μ u < cdf ν u from
          interior_subset (openCompInterval_subset hpos_open hpos_sub q n hmem).1)
        (not_lt_of_gt (show cdf ν u < cdf μ u from
          interior_subset (Ioo_quantile_subset_interior_cdf_lt ht hlt hu)))
  have hpos_nn : ∀ N t, t ∈ Ioo (0 : ℝ) 1 → ν.quantile t < μ.quantile t →
      ∀ u ∈ Ioo (ν.quantile t) (μ.quantile t), 0 ≤ bumpSum Upos Uneg q k N u := by
    intro N t ht hlt u hu
    rw [hsum_split, Finset.sum_eq_zero fun n _ ↦ hpos_vanish t ht hlt u hu n, add_zero]
    exact Finset.sum_nonneg fun n _ ↦ hpos_term_nn n u
  have hneg_np : ∀ N t, t ∈ Ioo (0 : ℝ) 1 → μ.quantile t < ν.quantile t →
      ∀ u ∈ Ioo (μ.quantile t) (ν.quantile t), bumpSum Upos Uneg q k N u ≤ 0 := by
    intro N t ht hgt u hu
    rw [hsum_split, Finset.sum_eq_zero fun n _ ↦ hneg_vanish t ht hgt u hu n, zero_add]
    exact Finset.sum_nonpos fun n _ ↦ hneg_term_np n u
  have hnonneg : ∀ N t, t ∈ Ioo (0 : ℝ) 1 → 0 ≤ H N (μ.quantile t) - H N (ν.quantile t) := by
    intro N t ht
    rcases lt_trichotomy (ν.quantile t) (μ.quantile t) with hlt | heq | hgt
    · rw [hH_Ioo N _ _ hlt.le]
      exact setIntegral_nonneg measurableSet_Ioo (hpos_nn N t ht hlt)
    · rw [heq, sub_self]
    · rw [← neg_sub (H N (ν.quantile t)), hH_Ioo N _ _ hgt.le, neg_nonneg]
      exact setIntegral_nonpos measurableSet_Ioo (hneg_np N t ht hgt)
  have hmono : ∀ N t, t ∈ Ioo (0 : ℝ) 1 →
      H N (μ.quantile t) - H N (ν.quantile t) ≤
        H (N + 1) (μ.quantile t) - H (N + 1) (ν.quantile t) := by
    intro N t ht
    rcases lt_trichotomy (ν.quantile t) (μ.quantile t) with hlt | heq | hgt
    · rw [hH_Ioo N _ _ hlt.le, hH_Ioo (N + 1) _ _ hlt.le]
      refine setIntegral_mono_on (hint_Ioo N _ _) (hint_Ioo (N + 1) _ _) measurableSet_Ioo
        fun u hu ↦ ?_
      have hdiff := hsum_succ N u
      rw [hpos_vanish t ht hlt u hu N, add_zero] at hdiff
      linarith [hpos_term_nn N u]
    · rw [heq, sub_self, sub_self]
    · rw [← neg_sub (H N (ν.quantile t)), ← neg_sub (H (N + 1) (ν.quantile t)),
        hH_Ioo N _ _ hgt.le, hH_Ioo (N + 1) _ _ hgt.le, neg_le_neg_iff]
      refine setIntegral_mono_on (hint_Ioo (N + 1) _ _) (hint_Ioo N _ _) measurableSet_Ioo
        fun u hu ↦ ?_
      have hdiff := hsum_succ N u
      rw [hneg_vanish t ht hgt u hu N, zero_add] at hdiff
      linarith [hneg_term_np N u]
  refine ⟨hnonneg, hmono, fun t ht ↦ ?_⟩
  set x := ν.quantile t
  set y := μ.quantile t
  rcases lt_trichotomy x y with hlt | heq | hgt
  · rcases le_or_gt (min R y) (max (-R) x) with hmin | hmax
    · refine ⟨0, fun N _ ↦ ?_⟩
      rw [clamp_eq_of_min_le_max hlt.le hmin, sub_self, abs_zero, zero_pow (by omega), mul_zero]
      exact hnonneg N t ht
    · set x₀ := max (-R) x
      set y₀ := min R y
      have hsub_pos : Ioo x₀ y₀ ⊆ Upos := fun z hz ↦
        ⟨Ioo_quantile_subset_interior_cdf_lt ht hlt ⟨(le_max_right _ _).trans_lt hz.1,
            hz.2.trans_le (min_le_right _ _)⟩,
          ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩⟩
      have hw_Ioo : (x₀ + y₀) / 2 ∈ Ioo x₀ y₀ := ⟨by linarith, by linarith⟩
      obtain ⟨n₀, hn₀⟩ :=
        exists_openCompInterval_eq_connectedComponentIn hpos_open hpos_sub hq (hsub_pos hw_Ioo)
      set a := (openCompInterval Upos q n₀).1
      set b := (openCompInterval Upos q n₀).2
      have hsub_ab : Ioo x₀ y₀ ⊆ Ioo a b :=
        (isPreconnected_Ioo.subset_connectedComponentIn hw_Ioo hsub_pos).trans hn₀.le
      obtain ⟨hax₀, hy₀b⟩ := (Ioo_subset_Ioo_iff hmax).mp hsub_ab
      have hab : a < b := hax₀.trans_lt (hmax.trans_le hy₀b)
      refine ⟨n₀ + 1, fun N hN ↦ ?_⟩
      have hsub_xy : Ioo x₀ y₀ ⊆ Ioo x y := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
      have hge_bump := integral_bumpOn_ge k hk hab hax₀ hmax.le hy₀b
      rw [intervalIntegral.integral_of_le hmax.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        at hge_bump
      have hint_b : IntegrableOn (bumpOn k a b) (Ioo x₀ y₀) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (b - a) ^ (k - 1))).mono'
          (measurable_bumpOn k a b).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (bumpOn_nonneg k a b u)]
            exact bumpOn_le k hab u)
      have hmono_b : ∫ u in Ioo x₀ y₀, bumpOn k a b u ≤
          ∫ u in Ioo x₀ y₀, bumpSum Upos Uneg q k N u := by
        refine setIntegral_mono_on hint_b (hint_Ioo N x₀ y₀) measurableSet_Ioo fun u hu ↦ ?_
        rw [hsum_split, Finset.sum_eq_zero fun n _ ↦ hpos_vanish t ht hlt u (hsub_xy hu) n,
          add_zero]
        have hmem_n₀ : n₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        simpa [bumpTerm] using Finset.single_le_sum (fun n _ ↦ hpos_term_nn n u) hmem_n₀
      have hmono_set : ∫ u in Ioo x₀ y₀, bumpSum Upos Uneg q k N u ≤
          ∫ u in Ioo x y, bumpSum Upos Uneg q k N u :=
        setIntegral_mono_set (hint_Ioo N x y)
          (ae_restrict_of_forall_mem measurableSet_Ioo (hpos_nn N t ht hlt))
          (Filter.Eventually.of_forall fun _ hz ↦ hsub_xy hz)
      rw [← hH_Ioo N x y hlt.le] at hmono_set
      rw [clamp_sub_eq_of_lt hmax]
      exact hge_bump.trans (hmono_b.trans hmono_set)
  · refine ⟨0, fun N _ ↦ ?_⟩
    rw [heq, sub_self, abs_zero, zero_pow (by omega), mul_zero, sub_self]
  · rcases le_or_gt (min R x) (max (-R) y) with hmin | hmax
    · refine ⟨0, fun N _ ↦ ?_⟩
      rw [abs_sub_comm (max (-R) (min R y)), clamp_eq_of_min_le_max hgt.le hmin, sub_self,
        abs_zero, zero_pow (by omega), mul_zero]
      exact hnonneg N t ht
    · set y₀ := max (-R) y
      set x₀ := min R x
      have hsub_neg : Ioo y₀ x₀ ⊆ Uneg := fun z hz ↦
        ⟨Ioo_quantile_subset_interior_cdf_lt ht hgt ⟨(le_max_right _ _).trans_lt hz.1,
            hz.2.trans_le (min_le_right _ _)⟩,
          ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩⟩
      have hw_Ioo : (y₀ + x₀) / 2 ∈ Ioo y₀ x₀ := ⟨by linarith, by linarith⟩
      obtain ⟨n₀, hn₀⟩ :=
        exists_openCompInterval_eq_connectedComponentIn hneg_open hneg_sub hq (hsub_neg hw_Ioo)
      set a := (openCompInterval Uneg q n₀).1
      set b := (openCompInterval Uneg q n₀).2
      have hsub_ab : Ioo y₀ x₀ ⊆ Ioo a b :=
        (isPreconnected_Ioo.subset_connectedComponentIn hw_Ioo hsub_neg).trans hn₀.le
      obtain ⟨hay₀, hx₀b⟩ := (Ioo_subset_Ioo_iff hmax).mp hsub_ab
      have hab : a < b := hay₀.trans_lt (hmax.trans_le hx₀b)
      refine ⟨n₀ + 1, fun N hN ↦ ?_⟩
      have hsub_yx : Ioo y₀ x₀ ⊆ Ioo y x := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
      have hge_bump := integral_bumpOn_ge k hk hab hay₀ hmax.le hx₀b
      rw [intervalIntegral.integral_of_le hmax.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        at hge_bump
      have hint_b : IntegrableOn (bumpOn k a b) (Ioo y₀ x₀) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (b - a) ^ (k - 1))).mono'
          (measurable_bumpOn k a b).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (bumpOn_nonneg k a b u)]
            exact bumpOn_le k hab u)
      have hmono_b : ∫ u in Ioo y₀ x₀, bumpOn k a b u ≤
          ∫ u in Ioo y₀ x₀, (-bumpSum Upos Uneg q k N u) := by
        refine setIntegral_mono_on hint_b (hint_Ioo N y₀ x₀).neg measurableSet_Ioo fun u hu ↦ ?_
        rw [hsum_split, Finset.sum_eq_zero fun n _ ↦ hneg_vanish t ht hgt u (hsub_yx hu) n,
          zero_add, ← Finset.sum_neg_distrib]
        have hmem_n₀ : n₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (fun n _ ↦ neg_nonneg.mpr (hneg_term_np n u)) hmem_n₀
        simpa [bumpTerm] using hle
      have hmono_set : ∫ u in Ioo y₀ x₀, (-bumpSum Upos Uneg q k N u) ≤
          ∫ u in Ioo y x, (-bumpSum Upos Uneg q k N u) :=
        setIntegral_mono_set (hint_Ioo N y x).neg
          (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
            neg_nonneg.mpr (hneg_np N t ht hgt u hu))
          (Filter.Eventually.of_forall fun _ hz ↦ hsub_yx hz)
      have heq_neg : ∫ u in Ioo y x, (-bumpSum Upos Uneg q k N u) = H N y - H N x := by
        rw [integral_neg, ← hH_Ioo N y x hgt.le, neg_sub]
      rw [abs_sub_comm (max (-R) (min R y)), clamp_sub_eq_of_lt hmax]
      exact hge_bump.trans (hmono_b.trans (hmono_set.trans_eq heq_neg))

end OpenComponentDecomposition

/-! ### Rio's sharp Wasserstein-vs-Zolotarev inequality -/

section RioMainInequalities

/-- Rio's sharp Wasserstein-vs-Zolotarev inequality on $\mathbb{R}$: for every integer $k \ge 1$
and all Borel probability measures $\mu, \nu$ on $\mathbb{R}$,
$W_k(\mu, \nu)^k \le \frac{(2k - 1)!}{(k - 1)!} Z_k(\mu, \nu)$. -/
theorem wassersteinEDist_pow_le_rio_mul_zolotarevEDist {k : ℕ} (hk : 1 ≤ k)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist (k : ℝ≥0∞) μ ν ^ k ≤
      ENNReal.ofReal (((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        zolotarevEDist k μ ν := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let C_rio : ℝ := ((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)
  let c_beta : ℝ := ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ)
  have hc_fac_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hC_rio_pos : 0 < C_rio := by dsimp [C_rio]; positivity
  have hc_beta_pos : 0 < c_beta := by dsimp [c_beta]; positivity
  have hbound_R : ∀ {R : ℝ}, 0 < R →
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k ≤
          ENNReal.ofReal C_rio * zolotarevEDist k μ ν := fun {R} hR ↦ by
    let Upos := interior {z : ℝ | cdf μ z < cdf ν z} ∩ Ioo (-R) R
    let Uneg := interior {z : ℝ | cdf ν z < cdf μ z} ∩ Ioo (-R) R
    let H := antiderivBumpSum Upos Uneg q k
    have hpos_open : IsOpen Upos := isOpen_interior.inter isOpen_Ioo
    have hneg_open : IsOpen Uneg := isOpen_interior.inter isOpen_Ioo
    have hpos_sub : Upos ⊆ Ioo (-R) R := Set.inter_subset_right
    have hneg_sub : Uneg ⊆ Ioo (-R) R := Set.inter_subset_right
    have hdisj : Disjoint Upos Uneg := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact absurd (show cdf μ z < cdf ν z from interior_subset hz1.1)
        (not_lt_of_gt (show cdf ν z < cdf μ z from interior_subset hz2.1))
    obtain ⟨hnonneg, hmono, hlow⟩ :=
      antiderivBumpSum_quantile_props (μ := μ) (ν := ν) hR q hq hk
    let f : ℕ → ℝ → ℝ≥0∞ := fun N t ↦ ENNReal.ofReal (H N (μ.quantile t) - H N (ν.quantile t))
    have hf_meas : ∀ N, AEMeasurable (f N) (volume.restrict (Ioo (0 : ℝ) 1)) := fun N ↦ by
      have hH_cont := (antiderivBumpSum_lip hR hpos_open hneg_open hpos_sub hneg_sub hdisj
        q k N).continuous
      exact (ENNReal.measurable_ofReal.comp ((hH_cont.measurable.comp
        (Measure.measurable_quantile μ)).sub (hH_cont.measurable.comp
          (Measure.measurable_quantile ν)))).aemeasurable
    have hf_mono : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), Monotone (fun N ↦ f N t) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht N₁ N₂ hN ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      induction hN with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hmono _ t ht)
    have hN_bound : ∀ N, ENNReal.ofReal ((k - 1).factorial : ℝ)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 1, f N t ≤ zolotarevEDist k μ ν := fun N ↦ by
      have hH_cont := (antiderivBumpSum_lip hR hpos_open hneg_open hpos_sub hneg_sub hdisj
        q k N).continuous
      have hint_q : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
          Integrable (fun t ↦ H N (η.quantile t)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        fun η _ ↦ (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 * R) ^ k)).mono'
          (hH_cont.measurable.comp (Measure.measurable_quantile η)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs]
            exact antiderivBumpSum_abs_le hR hpos_open hneg_open hpos_sub hneg_sub hdisj
              q hk N (η.quantile t))
      have hint_map : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
          ∫ x, H N x ∂η = ∫ t in Ioo (0 : ℝ) 1, H N (η.quantile t) := fun η _ ↦ by
        conv_lhs => rw [← Measure.map_quantile_volume_Ioo η]
        exact integral_map (Measure.measurable_quantile η).aemeasurable
          hH_cont.aestronglyMeasurable
      have hsub_eq : (∫ x, H N x ∂μ) - (∫ x, H N x ∂ν) =
          ∫ t in Ioo (0 : ℝ) 1, (H N (μ.quantile t) - H N (ν.quantile t)) := by
        rw [hint_map μ, hint_map ν, ← integral_sub (hint_q μ) (hint_q ν)]
      have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun t ↦ H N (μ.quantile t) - H N (ν.quantile t) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hnonneg N t ht
      have hsub_nn : 0 ≤ (∫ x, H N x ∂μ) - (∫ x, H N x ∂ν) := by
        rw [hsub_eq]; exact integral_nonneg_of_ae hnn_ae
      have hlint : ∫⁻ t in Ioo (0 : ℝ) 1, f N t =
          ENNReal.ofReal |(∫ x, H N x ∂μ) - (∫ x, H N x ∂ν)| := by
        rw [abs_of_nonneg hsub_nn, hsub_eq]
        exact (ofReal_integral_eq_lintegral_ofReal ((hint_q μ).sub (hint_q ν)) hnn_ae).symm
      rw [hlint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_fac_pos.le)]
      exact antiderivBumpSum_zolotarev_bound hR hpos_open hneg_open hpos_sub hneg_sub hdisj
        q hk N μ ν
    have hsup_bound : ENNReal.ofReal ((k - 1).factorial : ℝ)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 1, ⨆ N, f N t ≤ zolotarevEDist k μ ν := by
      rw [lintegral_iSup' hf_meas hf_mono, ENNReal.mul_iSup]
      exact iSup_le hN_bound
    have hpt_low : ∀ t ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal c_beta *
          ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k ≤
            ⨆ N, f N t := fun t ht ↦ by
      obtain ⟨N₀, hN₀⟩ := hlow t ht
      have hle := ENNReal.ofReal_le_ofReal (hN₀ N₀ le_rfl)
      rw [ENNReal.ofReal_mul hc_beta_pos.le,
        ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs] at hle
      exact hle.trans (le_iSup (fun N ↦ f N t) N₀)
    have hint_low : ENNReal.ofReal c_beta * ∫⁻ t in Ioo (0 : ℝ) 1,
        ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k ≤
          ∫⁻ t in Ioo (0 : ℝ) 1, ⨆ N, f N t := by
      rw [← lintegral_const_mul _ (by
        have hclamp : ∀ η : Measure ℝ, Measurable fun t ↦ max (-R) (min R (η.quantile t)) :=
          fun η ↦ measurable_const.max (measurable_const.min (Measure.measurable_quantile η))
        exact ((hclamp μ).sub (hclamp ν)).eNorm.pow_const k)]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpt_low)
    have hprod_one : ENNReal.ofReal C_rio *
        (ENNReal.ofReal ((k - 1).factorial : ℝ)⁻¹ * ENNReal.ofReal c_beta) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_fac_pos.le),
        ← ENNReal.ofReal_mul hC_rio_pos.le]
      have h1 : C_rio * (((k - 1).factorial : ℝ)⁻¹ * c_beta) = 1 := by
        dsimp [C_rio, c_beta]
        field_simp [hc_fac_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k - 1))).ne']
      rw [h1, ENNReal.ofReal_one]
    calc ∫⁻ t in Ioo (0 : ℝ) 1,
          ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k
        = (ENNReal.ofReal C_rio *
            (ENNReal.ofReal ((k - 1).factorial : ℝ)⁻¹ * ENNReal.ofReal c_beta)) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k := by
          rw [hprod_one, one_mul]
      _ = ENNReal.ofReal C_rio * (ENNReal.ofReal ((k - 1).factorial : ℝ)⁻¹ *
            (ENNReal.ofReal c_beta * ∫⁻ t in Ioo (0 : ℝ) 1,
              ‖max (-R) (min R (μ.quantile t)) - max (-R) (min R (ν.quantile t))‖ₑ ^ k)) := by
          ring
      _ ≤ ENNReal.ofReal C_rio * zolotarevEDist k μ ν := by
          gcongr
          exact (mul_le_mul_right hint_low _).trans hsup_bound
  let g : ℕ → ℝ → ℝ≥0∞ := fun M t ↦
    ‖max (-((M : ℝ) + 1)) (min ((M : ℝ) + 1) (μ.quantile t)) -
      max (-((M : ℝ) + 1)) (min ((M : ℝ) + 1) (ν.quantile t))‖ₑ ^ k
  have hg_meas : ∀ M, Measurable (g M) := fun M ↦ by
    have hclamp : ∀ η : Measure ℝ,
        Measurable fun t ↦ max (-((M : ℝ) + 1)) (min ((M : ℝ) + 1) (η.quantile t)) :=
      fun η ↦ measurable_const.max (measurable_const.min (Measure.measurable_quantile η))
    exact ((hclamp μ).sub (hclamp ν)).eNorm.pow_const k
  have hg_mono : Monotone g := fun M₁ M₂ hM t ↦ by
    dsimp [g]
    refine pow_le_pow_left' ?_ k
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal
      (clamp_abs_sub_monotone (by exact_mod_cast Nat.add_le_add_right hM 1))
  have hg_lim : ∀ t : ℝ, ‖μ.quantile t - ν.quantile t‖ₑ ^ k ≤ ⨆ M, g M t := fun t ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (max |μ.quantile t| |ν.quantile t|)
    have hcl : ∀ x : ℝ, |x| < (M : ℝ) + 1 → max (-((M : ℝ) + 1)) (min ((M : ℝ) + 1) x) = x :=
      fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
        rw [min_eq_right hx2.le, max_eq_right hx1.le]
    have hμM := hcl (μ.quantile t) (lt_of_le_of_lt (le_max_left _ _) (hM.trans (by linarith)))
    have hνM := hcl (ν.quantile t) (lt_of_le_of_lt (le_max_right _ _) (hM.trans (by linarith)))
    have hpt : ‖μ.quantile t - ν.quantile t‖ₑ ^ k = g M t := by dsimp [g]; rw [hμM, hνM]
    rw [hpt]
    exact le_iSup (fun m ↦ g m t) M
  have hW_eq : wassersteinEDist (k : ℝ≥0∞) μ ν ^ k =
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ k := by
    have hrpow := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      (by exact_mod_cast hk : (1 : ℝ≥0∞) ≤ k) μ ν
    simpa only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] using hrpow
  calc wassersteinEDist (k : ℝ≥0∞) μ ν ^ k
      = ∫⁻ t in Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ k := hW_eq
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ⨆ M, g M t := lintegral_mono hg_lim
    _ = ⨆ M, ∫⁻ t in Ioo (0 : ℝ) 1, g M t := lintegral_iSup hg_meas hg_mono
    _ ≤ ENNReal.ofReal C_rio * zolotarevEDist k μ ν :=
        iSup_le fun M ↦ hbound_R (by positivity : (0 : ℝ) < (M : ℝ) + 1)

private lemma two_mul_sub_one_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1).factorial ≤ 2 ^ (2 * k - 2) * k.factorial * (k - 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 2 = (2 * k - 2) + 2 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ, show (2 * k - 1) + 1 = 2 * k by omega]
    have hcoeff : (2 * k + 1) * (2 * k) ≤ 2 ^ 2 * (k + 1) * k := by nlinarith
    calc (2 * k + 1) * (2 * k * (2 * k - 1).factorial)
        = (2 * k + 1) * (2 * k) * (2 * k - 1).factorial := by ring
      _ ≤ (2 ^ 2 * (k + 1) * k) * (2 ^ (2 * k - 2) * k.factorial * (k - 1).factorial) :=
          Nat.mul_le_mul hcoeff ih
      _ = 2 ^ ((2 * k - 2) + 2) * (k + 1).factorial * ((k + 1) - 1).factorial := by
          have hfac : k * (k - 1).factorial = k.factorial :=
            Nat.mul_factorial_pred (by omega : k ≠ 0)
          rw [Nat.factorial_succ, Nat.add_sub_cancel, pow_add]
          conv_rhs => rhs; rw [← hfac]
          ring

/-- Simplified exponential-factorial form of Rio's inequality on $\mathbb{R}$: for all $k \ge 1$
and Borel probability measures $\mu, \nu$ on $\mathbb{R}$,
$W_k(\mu, \nu)^k \le 2^{2k - 2} k!\, Z_k(\mu, \nu)$. -/
theorem wassersteinEDist_pow_le_two_pow_mul_factorial_mul_zolotarevEDist {k : ℕ} (hk : 1 ≤ k)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist (k : ℝ≥0∞) μ ν ^ k ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * k - 2) * (k.factorial : ℝ)) * zolotarevEDist k μ ν := by
  have hfac_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle_nat : ((2 * k - 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (2 * k - 2) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast two_mul_sub_one_factorial_le hk
  have hle_div : ((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (2 * k - 2) * (k.factorial : ℝ) := (div_le_iff₀ hfac_pos).mpr hle_nat
  exact (wassersteinEDist_pow_le_rio_mul_zolotarevEDist hk μ ν).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle_div) (by simp))

/-- Finiteness of `zolotarevEDist k μ ν` implies finiteness of `wassersteinEDist k μ ν` for
$k \ge 1$ and Borel probability measures $\mu, \nu$ on $\mathbb{R}$. -/
theorem wassersteinEDist_ne_top_of_zolotarevEDist_ne_top {k : ℕ} (hk : 1 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : zolotarevEDist k μ ν ≠ ⊤) :
    wassersteinEDist (k : ℝ≥0∞) μ ν ≠ ⊤ := by
  intro htop
  have hle := wassersteinEDist_pow_le_rio_mul_zolotarevEDist hk μ ν
  rw [htop, ENNReal.top_pow (by omega : k ≠ 0), top_le_iff] at hle
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top).ne hle

/-- Real-valued $1/k$-power form of Rio's inequality when `zolotarevEDist k μ ν ≠ ⊤`:
$W_k(\mu, \nu) \le \left(\frac{(2k - 1)!}{(k - 1)!}\right)^{1/k} Z_k(\mu, \nu)^{1/k}$. -/
theorem wassersteinDist_le_rio_mul_zolotarevDist_rpow {k : ℕ} (hk : 1 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : zolotarevEDist k μ ν ≠ ⊤) :
    (wassersteinEDist (k : ℝ≥0∞) μ ν).toReal ≤
      (((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) ^ ((k : ℝ)⁻¹) *
        zolotarevDist k μ ν ^ ((k : ℝ)⁻¹) := by
  have hw_fin := wassersteinEDist_ne_top_of_zolotarevEDist_ne_top hk hfin
  have hpow := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (wassersteinEDist_pow_le_rio_mul_zolotarevEDist hk μ ν)
  have hC_nn : 0 ≤ ((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) := by positivity
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, ← zolotarevDist_def]
    at hpow
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hrpow := Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg k) hpow
    (inv_nonneg.mpr hk_pos.le)
  rw [← Real.rpow_natCast ((wassersteinEDist (k : ℝ≥0∞) μ ν).toReal) k,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hk_pos.ne',
    Real.mul_rpow hC_nn (zolotarevDist_nonneg k μ ν)] at hrpow
  exact hrpow

/-- Real-valued $1/k$-power exponential-factorial form of Rio's inequality:
$W_k(\mu, \nu) \le (2^{2k - 2} k!)^{1/k} Z_k(\mu, \nu)^{1/k}$. -/
theorem wassersteinDist_le_two_pow_mul_factorial_zolotarevDist_rpow {k : ℕ} (hk : 1 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : zolotarevEDist k μ ν ≠ ⊤) :
    (wassersteinEDist (k : ℝ≥0∞) μ ν).toReal ≤
      ((2 : ℝ) ^ (2 * k - 2) * (k.factorial : ℝ)) ^ ((k : ℝ)⁻¹) *
        zolotarevDist k μ ν ^ ((k : ℝ)⁻¹) := by
  have hfac_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle_div : ((2 * k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (2 * k - 2) * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mpr (by exact_mod_cast two_mul_sub_one_factorial_le hk)
  have hle_rpow := Real.rpow_le_rpow (by positivity) hle_div
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  exact (wassersteinDist_le_rio_mul_zolotarevDist_rpow hk hfin).trans
    (mul_le_mul_of_nonneg_right hle_rpow
      (Real.rpow_nonneg (zolotarevDist_nonneg k μ ν) _))

end RioMainInequalities

/-! ### Hölder–Taylor converse inequality -/

section ConverseInequality

private lemma IsOriginZolotarevTest.abs_sub_le_of_two_le {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℝ}
    (hg : IsOriginZolotarevTest k g) (x y : ℝ) :
    |g x - g y| ≤
      ((|x| ^ (k - 1) + |y| ^ (k - 1)) / (2 * ((k - 1).factorial : ℝ))) * |x - y| := by
  have hg' : IsOriginZolotarevTest (k - 1) (_root_.deriv g) :=
    IsOriginZolotarevTest.deriv (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
  have hdiff : Differentiable ℝ g :=
    ((isZolotarevTest_iff.mp (isOriginZolotarevTest_iff.mp hg).1).1.of_le
      (by exact_mod_cast (by omega : 1 ≤ k) : ((1 : ℕ) : ℕ∞ω) ≤ k)).differentiable
      (by norm_num : ((1 : ℕ) : ℕ∞ω) ≠ 0)
  let γ : ℝ → ℝ := fun s ↦ (1 - s) * y + s * x
  have hint : IntervalIntegrable (fun s : ℝ ↦ _root_.deriv g (γ s) * (x - y)) volume 0 1 :=
    (((isZolotarevTest_iff.mp (isOriginZolotarevTest_iff.mp hg').1).1.continuous.comp
      (by fun_prop)).mul continuous_const).intervalIntegrable 0 1
  have hftc : ∫ s in (0 : ℝ)..1, _root_.deriv g (γ s) * (x - y) = g x - g y := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (g ∘ γ) (_root_.deriv g (γ s) * (x - y)) s := fun s _ ↦ by
      have hγ : HasDerivAt γ (x - y) s := by
        have hd1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const y
        have hd2 := (hasDerivAt_id s).mul_const x
        exact (hd1.add hd2).congr_deriv (by ring)
      exact ((hdiff (γ s)).hasDerivAt.scomp s hγ).congr_deriv (by rw [smul_eq_mul]; ring)
    simpa [Function.comp_apply, γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← hftc, ← Real.norm_eq_abs]
  have hmono : ∫ s in (0 : ℝ)..1, ‖_root_.deriv g (γ s) * (x - y)‖ ≤
      ∫ s in (0 : ℝ)..1, (((1 - s) * |y| ^ (k - 1) + s * |x| ^ (k - 1)) /
        ((k - 1).factorial : ℝ)) * |x - y| := by
    refine intervalIntegral.integral_mono_on zero_le_one hint.norm
      ((by fun_prop : Continuous fun s : ℝ ↦
        (((1 - s) * |y| ^ (k - 1) + s * |x| ^ (k - 1)) /
          ((k - 1).factorial : ℝ)) * |x - y|).intervalIntegrable 0 1) fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (hg'.abs_le (γ s)).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have htri : |γ s| ≤ (1 - s) * |y| + s * |x| := by
      dsimp [γ]
      calc |(1 - s) * y + s * x| ≤ |(1 - s) * y| + |s * x| := abs_add_le _ _
        _ = (1 - s) * |y| + s * |x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    have hconv := (convexOn_pow (k - 1)).2 (Set.mem_Ici.mpr (abs_nonneg y))
      (Set.mem_Ici.mpr (abs_nonneg x)) (sub_nonneg.mpr hs.2) hs.1 (by ring)
    simpa [smul_eq_mul] using (pow_le_pow_left₀ (abs_nonneg _) htri (k - 1)).trans hconv
  have heval : ∫ s in (0 : ℝ)..1, (((1 - s) * |y| ^ (k - 1) + s * |x| ^ (k - 1)) /
        ((k - 1).factorial : ℝ)) * |x - y| =
      ((|x| ^ (k - 1) + |y| ^ (k - 1)) / (2 * ((k - 1).factorial : ℝ))) * |x - y| := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    have h1 : ∫ s in (0 : ℝ)..1, (1 - s) * |y| ^ (k - 1) = (1 / 2 : ℝ) * |y| ^ (k - 1) := by
      have hid_int : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        intervalIntegrable_const hid_int, intervalIntegral.integral_const, integral_id]
      norm_num
    have h2 : ∫ s in (0 : ℝ)..1, s * |x| ^ (k - 1) = (1 / 2 : ℝ) * |x| ^ (k - 1) := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * |y| ^ (k - 1)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦ s * |x| ^ (k - 1)).intervalIntegrable 0 1),
      h1, h2]
    ring
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (hmono.trans_eq heval)

private lemma lintegral_enorm_quantile_pow {k : ℕ} {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη : Integrable (fun x : ℝ ↦ |x| ^ k) η) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ‖η.quantile t‖ₑ ^ (k : ℝ) = ENNReal.ofReal (∫ x, |x| ^ k ∂η) := by
  have h1 : (fun t : ℝ ↦ ‖η.quantile t‖ₑ ^ (k : ℝ)) =
      fun t ↦ ENNReal.ofReal (|η.quantile t| ^ k) := by
    ext t
    rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [h1]
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ k)) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.pow k).measurable
  conv_lhs =>
    rw [show ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (|η.quantile t| ^ k) =
        ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂((volume.restrict (Ioo (0 : ℝ) 1)).map η.quantile) from
      (lintegral_map hm (Measure.measurable_quantile η)).symm,
      Measure.map_quantile_volume_Ioo η]
  exact (ofReal_integral_eq_lintegral_ofReal hη
    (Filter.Eventually.of_forall fun x ↦ pow_nonneg (abs_nonneg x) k)).symm

private lemma wassersteinEDist_ne_top_of_integrable_abs_pow {k : ℕ} (hk : 1 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν) :
    wassersteinEDist (k : ℝ≥0∞) μ ν ≠ ⊤ := by
  have hpt : ∀ t : ℝ, ‖μ.quantile t - ν.quantile t‖ₑ ^ (k : ℝ) ≤
      (2 : ℝ≥0∞) ^ k * (‖μ.quantile t‖ₑ ^ (k : ℝ) + ‖ν.quantile t‖ₑ ^ (k : ℝ)) := fun t ↦ by
    have hr : |μ.quantile t - ν.quantile t| ^ k ≤
        2 ^ k * (|μ.quantile t| ^ k + |ν.quantile t| ^ k) := by
      have htri : |μ.quantile t - ν.quantile t| ≤ 2 * max |μ.quantile t| |ν.quantile t| := by
        calc |μ.quantile t - ν.quantile t| ≤ |μ.quantile t| + |ν.quantile t| := abs_sub _ _
          _ ≤ max |μ.quantile t| |ν.quantile t| + max |μ.quantile t| |ν.quantile t| :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max |μ.quantile t| |ν.quantile t| := by ring
      calc |μ.quantile t - ν.quantile t| ^ k
          ≤ (2 * max |μ.quantile t| |ν.quantile t|) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) htri k
        _ = 2 ^ k * (max |μ.quantile t| |ν.quantile t|) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|μ.quantile t| ^ k + |ν.quantile t| ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |μ.quantile t| |ν.quantile t| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (μ.quantile t)) k]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (ν.quantile t)) k]
    have hle := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _)] at hle
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast] using hle
  have hint_top : ∫⁻ t in Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ (k : ℝ) < ⊤ := by
    have hle := lintegral_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hpt
    have hm_add : Measurable fun t ↦
        ‖μ.quantile t‖ₑ ^ (k : ℝ) + ‖ν.quantile t‖ₑ ^ (k : ℝ) :=
      ((Measure.measurable_quantile μ).eNorm.pow_const _).add
        ((Measure.measurable_quantile ν).eNorm.pow_const _)
    rw [lintegral_const_mul _ hm_add,
      lintegral_add_left ((Measure.measurable_quantile μ).eNorm.pow_const _),
      lintegral_enorm_quantile_pow hμ, lintegral_enorm_quantile_pow hν] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
  have hW_lt : wassersteinEDist (k : ℝ≥0∞) μ ν ^ k < ⊤ := by
    have hrpow := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      (by exact_mod_cast hk : (1 : ℝ≥0∞) ≤ k) μ ν
    rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at hrpow
    exact hrpow.symm ▸ hint_top
  intro htop
  rw [htop, ENNReal.top_pow (by omega : k ≠ 0)] at hW_lt
  exact lt_irrefl ⊤ hW_lt

/-- Converse Zolotarev-vs-Wasserstein inequality on $\mathbb{R}$: for $k \ge 2$ and Borel
probability measures $\mu, \nu$ with finite $k$-th absolute moments and matching moments of
orders $1 \le j < k$,
$Z_k(\mu, \nu) \le \frac{1}{2(k - 1)!}\left(\left(\int |x|^k\,\mathrm{d}\mu\right)^{(k-1)/k} +
\left(\int |x|^k\,\mathrm{d}\nu\right)^{(k-1)/k}\right) W_k(\mu, \nu)$. -/
theorem zolotarevEDist_le_converse_wasserstein {k : ℕ} (hk : 2 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevEDist k μ ν ≤
      ENNReal.ofReal (((∫ x, |x| ^ k ∂μ) ^ (((k : ℝ) - 1) / (k : ℝ)) +
          (∫ x, |x| ^ k ∂ν) ^ (((k : ℝ) - 1) / (k : ℝ))) /
        (2 * ((k - 1).factorial : ℝ))) * wassersteinEDist (k : ℝ≥0∞) μ ν := by
  rw [zolotarevEDist_eq_zolotarevOriginEDist hμ hν hmom, zolotarevOriginEDist_def]
  refine iSup₂_le fun g hg ↦ iSup_le fun h0 ↦ ?_
  have hg_orig : IsOriginZolotarevTest k g := isOriginZolotarevTest_iff.mpr ⟨hg, h0⟩
  have hint_q : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Integrable (fun x : ℝ ↦ |x| ^ k) η →
      Integrable (fun t ↦ g (η.quantile t)) (volume.restrict (Ioo (0 : ℝ) 1)) := fun η _ hη ↦ by
    have hη' : Integrable (fun x : ℝ ↦ |x| ^ k)
        ((volume.restrict (Ioo (0 : ℝ) 1)).map η.quantile) := by
      rwa [Measure.map_quantile_volume_Ioo η]
    exact (integrable_map_measure (isZolotarevTest_iff.mp hg).1.continuous.aestronglyMeasurable
      (Measure.measurable_quantile η).aemeasurable).mp (hg.integrable_of_abs_pow hη')
  have hint_map : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      ∫ x, g x ∂η = ∫ t in Ioo (0 : ℝ) 1, g (η.quantile t) := fun η _ ↦ by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo η]
    exact integral_map (Measure.measurable_quantile η).aemeasurable
      (isZolotarevTest_iff.mp hg).1.continuous.aestronglyMeasurable
  have hsub_le : |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤
      ∫ t in Ioo (0 : ℝ) 1, |g (μ.quantile t) - g (ν.quantile t)| := by
    rw [hint_map μ, hint_map ν, ← integral_sub (hint_q μ hμ) (hint_q ν hν), ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hofReal : ENNReal.ofReal |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖g (μ.quantile t) - g (ν.quantile t)‖ₑ := by
    calc ENNReal.ofReal |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)|
        ≤ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, |g (μ.quantile t) - g (ν.quantile t)|) :=
          ENNReal.ofReal_le_ofReal hsub_le
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖g (μ.quantile t) - g (ν.quantile t)‖ₑ := by
          have hint_abs : Integrable (fun t ↦ |g (μ.quantile t) - g (ν.quantile t)|)
              (volume.restrict (Ioo (0 : ℝ) 1)) := ((hint_q μ hμ).sub (hint_q ν hν)).abs
          rw [ofReal_integral_eq_lintegral_ofReal hint_abs
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
          simp only [Real.eNorm_eq_ofReal_abs]
  let c : ℝ := (2 * ((k - 1).factorial : ℝ))⁻¹
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hpt : ∀ t : ℝ, ‖g (μ.quantile t) - g (ν.quantile t)‖ₑ ≤
      ENNReal.ofReal c * (‖μ.quantile t‖ₑ ^ ((k : ℝ) - 1) * ‖μ.quantile t - ν.quantile t‖ₑ +
        ‖ν.quantile t‖ₑ ^ ((k : ℝ) - 1) * ‖μ.quantile t - ν.quantile t‖ₑ) := fun t ↦ by
    have hle := ENNReal.ofReal_le_ofReal
      (hg_orig.abs_sub_le_of_two_le hk (μ.quantile t) (ν.quantile t))
    rw [div_eq_inv_mul, mul_assoc, ENNReal.ofReal_mul hc_nn,
      ENNReal.ofReal_mul (add_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _), add_mul] at hle
    have hpow : ∀ x : ℝ, ENNReal.ofReal |x| ^ (k - 1) = ‖x‖ₑ ^ ((k : ℝ) - 1) := fun x ↦ by
      rw [← Real.eNorm_eq_ofReal_abs, ← ENNReal.rpow_natCast,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    simpa only [Real.eNorm_eq_ofReal_abs, hpow, c] using hle
  let q : ℝ := (k : ℝ)
  let p : ℝ := q.conjExponent
  have hpq : p.HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by dsimp [q]; exact_mod_cast (by omega : 1 < k))).symm
  have hp_eq : p = (k : ℝ) / ((k : ℝ) - 1) := rfl
  have hq_sub_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast (by omega : 1 < k)
    dsimp [q] at this
    linarith
  have hholder : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Integrable (fun x : ℝ ↦ |x| ^ k) η →
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖η.quantile t‖ₑ ^ ((k : ℝ) - 1) * ‖μ.quantile t - ν.quantile t‖ₑ ≤
        ENNReal.ofReal ((∫ x, |x| ^ k ∂η) ^ (((k : ℝ) - 1) / (k : ℝ))) *
          wassersteinEDist (k : ℝ≥0∞) μ ν := fun η _ hη ↦ by
    have h1 : Measurable fun t ↦ ‖η.quantile t‖ₑ ^ ((k : ℝ) - 1) :=
      (Measure.measurable_quantile η).eNorm.pow_const _
    have h2 : Measurable fun t ↦ ‖μ.quantile t - ν.quantile t‖ₑ :=
      ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).eNorm
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1)) hpq
      h1.aemeasurable h2.aemeasurable
    have hpow_p : (fun t : ℝ ↦ (‖η.quantile t‖ₑ ^ ((k : ℝ) - 1)) ^ p) =
        fun t ↦ ‖η.quantile t‖ₑ ^ (k : ℝ) := by
      ext t; rw [← ENNReal.rpow_mul, hp_eq, mul_div_cancel₀ _ hq_sub_ne]
    have hexp_p : 1 / p = ((k : ℝ) - 1) / (k : ℝ) := by rw [hp_eq, one_div_div]
    have hW : (∫⁻ t in Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ (k : ℝ)) ^ (1 / q) =
        wassersteinEDist (k : ℝ≥0∞) μ ν := by
      have hr := TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub
        (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ≥0∞) ≤ k) (ENNReal.natCast_ne_top k) μ ν
      simpa only [ENNReal.toReal_natCast, q] using hr.symm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [hpow_p, lintegral_enorm_quantile_pow hη, hexp_p,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k)
        (div_nonneg (sub_nonneg.mpr hk1) (Nat.cast_nonneg k)),
      hW] at hmul
    exact hmul
  have hm_sum : Measurable fun t ↦
      ‖μ.quantile t‖ₑ ^ ((k : ℝ) - 1) * ‖μ.quantile t - ν.quantile t‖ₑ :=
    ((Measure.measurable_quantile μ).eNorm.pow_const _).mul
      ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).eNorm
  have h_all := (hofReal.trans (lintegral_mono hpt)).trans_eq
    (lintegral_const_mul (ENNReal.ofReal c) (hm_sum.add
      (((Measure.measurable_quantile ν).eNorm.pow_const _).mul
        ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).eNorm)))
  rw [lintegral_add_left hm_sum] at h_all
  calc ENNReal.ofReal |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)|
      ≤ ENNReal.ofReal c *
          (ENNReal.ofReal ((∫ x, |x| ^ k ∂μ) ^ (((k : ℝ) - 1) / (k : ℝ))) *
              wassersteinEDist (k : ℝ≥0∞) μ ν +
            ENNReal.ofReal ((∫ x, |x| ^ k ∂ν) ^ (((k : ℝ) - 1) / (k : ℝ))) *
              wassersteinEDist (k : ℝ≥0∞) μ ν) :=
        h_all.trans (mul_le_mul_right (add_le_add (hholder μ hμ) (hholder ν hν)) _)
    _ = ENNReal.ofReal (((∫ x, |x| ^ k ∂μ) ^ (((k : ℝ) - 1) / (k : ℝ)) +
          (∫ x, |x| ^ k ∂ν) ^ (((k : ℝ) - 1) / (k : ℝ))) /
        (2 * ((k - 1).factorial : ℝ))) * wassersteinEDist (k : ℝ≥0∞) μ ν := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k) _)
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k) _),
          ← ENNReal.ofReal_mul hc_nn]
        congr 2; dsimp [c]; ring

/-- Real-valued converse Zolotarev-vs-Wasserstein inequality on $\mathbb{R}$ for $k \ge 2$ under
finite $k$-th absolute moments and matching moments of orders $1 \le j < k$. -/
theorem zolotarevDist_le_converse_wasserstein {k : ℕ} (hk : 2 ≤ k)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevDist k μ ν ≤
      (((∫ x, |x| ^ k ∂μ) ^ (((k : ℝ) - 1) / (k : ℝ)) +
          (∫ x, |x| ^ k ∂ν) ^ (((k : ℝ) - 1) / (k : ℝ))) /
        (2 * ((k - 1).factorial : ℝ))) * (wassersteinEDist (k : ℝ≥0∞) μ ν).toReal := by
  have hw_fin := wassersteinEDist_ne_top_of_integrable_abs_pow (by omega : 1 ≤ k) hμ hν
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin)
    (zolotarevEDist_le_converse_wasserstein hk hμ hν hmom)
  have hnn : 0 ≤ ((∫ x, |x| ^ k ∂μ) ^ (((k : ℝ) - 1) / (k : ℝ)) +
      (∫ x, |x| ^ k ∂ν) ^ (((k : ℝ) - 1) / (k : ℝ))) / (2 * ((k - 1).factorial : ℝ)) := by
    refine div_nonneg (add_nonneg ?_ ?_) (by positivity)
    · exact Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k) _
    · exact Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k) _
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← zolotarevDist_def] at hle

end ConverseInequality

/-! ### Sharpness and strictness witnesses -/

section RioWitnesses

/-- Sharpness witness for $k = 1$: on Dirac masses $\delta_a, \delta_b$, Rio's inequality holds
with equality $W_1(\delta_a, \delta_b) = Z_1(\delta_a, \delta_b) = |a - b|$. -/
theorem wassersteinEDist_one_dirac_eq_zolotarevEDist (a b : ℝ) :
    wassersteinEDist (1 : ℝ≥0∞) (Measure.dirac a) (Measure.dirac b) =
      zolotarevEDist 1 (Measure.dirac a) (Measure.dirac b) := by
  have hw : wassersteinEDist (1 : ℝ≥0∞) (Measure.dirac a) (Measure.dirac b) = edist a b :=
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero a b
  have hz_le : zolotarevEDist 1 (Measure.dirac a) (Measure.dirac b) ≤ edist a b := by
    rw [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
    refine zolotarevEDist_le_of_forall fun h hh ↦ ?_
    rw [integral_dirac, integral_dirac]
    have hderiv_le : ∀ x ∈ (Set.univ : Set ℝ), ‖_root_.deriv h x‖ ≤ (1 : ℝ) := fun x _ ↦ by
      have h1 := (isZolotarevTest_iff.mp hh).2 x
      rwa [iteratedDeriv_one, ← Real.norm_eq_abs] at h1
    have hmvt := (convex_univ : Convex ℝ Set.univ).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ ((isZolotarevTest_iff.mp hh).1.of_le le_rfl).differentiable one_ne_zero x)
      hderiv_le (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using hmvt
  have hrio := wassersteinEDist_pow_le_rio_mul_zolotarevEDist (by omega : 1 ≤ 1)
    (Measure.dirac a) (Measure.dirac b)
  have h1 : (((2 * 1 - 1).factorial : ℝ) / ((1 - 1).factorial : ℝ)) = 1 := by norm_num
  rw [pow_one, h1, ENNReal.ofReal_one, one_mul, Nat.cast_one] at hrio
  exact le_antisymm hrio (hz_le.trans hw.symm.le)

/-- Strictness and converse-sharpness witness for $k = 2$: the symmetric two-Dirac measure
$\mu = \frac{1}{2}\delta_{-a} + \frac{1}{2}\delta_a$ ($a \ne 0$) and $\nu = \delta_0$ match in
first moment, satisfy $Z_2(\mu, \nu) = a^2 / 2$ and $W_2(\mu, \nu) = |a|$, achieve equality in
the converse bound, and witness strict inequality $W_2(\mu, \nu)^2 < 6 Z_2(\mu, \nu)$ in Rio's
upper bound. -/
theorem zolotarevDist_two_dirac_symmetric_witness {a : ℝ} (ha : a ≠ 0) :
    let μ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac (-a) +
      ENNReal.ofReal (1 / 2) • Measure.dirac a
    let ν : Measure ℝ := Measure.dirac 0
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∫ x, x ∂μ) = (∫ x, x ∂ν) ∧
      wassersteinEDist 2 μ ν ≠ ⊤ ∧ zolotarevEDist 2 μ ν ≠ ⊤ ∧
      0 < zolotarevDist 2 μ ν ∧ zolotarevDist 2 μ ν = a ^ 2 / 2 ∧
      (wassersteinEDist 2 μ ν).toReal = |a| ∧
      ((wassersteinEDist 2 μ ν).toReal) ^ 2 <
        (((2 * 2 - 1).factorial : ℝ) / ((2 - 1).factorial : ℝ)) * zolotarevDist 2 μ ν := by
  intro μ ν
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; dsimp [μ]
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hint_μ : ∀ f : ℝ → ℝ, Integrable f μ := fun f ↦
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hint_eq_μ : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 / 2 : ℝ) * f (-a) + (1 / 2 : ℝ) * f a :=
    fun f ↦ by
      dsimp [μ]
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by norm_num)]
      simp_rw [smul_eq_mul]
  have hmom : (∫ x, x ∂μ) = (∫ x, x ∂ν) := by rw [hint_eq_μ, integral_dirac]; ring
  have hmom_j : ∀ j : ℕ, 1 ≤ j → j < 2 → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν) := fun j hj1 hj2 ↦ by
    have hj : j = 1 := by omega
    subst hj; simpa using hmom
  have hW_edist : wassersteinEDist (2 : ℝ≥0∞) μ ν = ENNReal.ofReal |a| := by
    have hdir := TauCeti.wassersteinEDist_dirac_right (X := ℝ)
      (continuous_edist.measurable) 2 μ 0
    have hl : (eLpNorm (fun x : ℝ ↦ edist x 0) 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
      have he := TauCeti.eLpNorm_rpow_eq_lintegral (f := fun x : ℝ ↦ edist x 0)
        (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        ((measurable_id'.edist (measurable_const (a := (0 : ℝ)))).aemeasurable) (μ := μ)
      rw [ENNReal.toReal_ofNat] at he
      have hf_meas : Measurable (fun x : ℝ ↦ edist x 0 ^ (2 : ℝ)) :=
        (measurable_id'.edist (measurable_const (a := (0 : ℝ)))).pow_const 2
      have hed : ∀ x : ℝ, edist x 0 ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := fun x ↦ by
        rw [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs, sub_zero,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num), Real.rpow_two, sq_abs]
      rw [he]; dsimp [μ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hf_meas, lintegral_dirac' _ hf_meas, hed (-a), hed a, neg_sq,
        smul_eq_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hsq : wassersteinEDist (2 : ℝ≥0∞) μ ν ^ (2 : ℝ) = (ENNReal.ofReal |a|) ^ (2 : ℝ) := by
      rw [hdir, hl, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) (by norm_num),
        Real.rpow_two, sq_abs]
    have hinj := congr_arg (fun z : ℝ≥0∞ ↦ z ^ ((1 / 2 : ℝ))) hsq
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hinj
    exact hinj
  have hW_fin : wassersteinEDist (2 : ℝ≥0∞) μ ν ≠ ⊤ := hW_edist ▸ ENNReal.ofReal_ne_top
  have hW_real : (wassersteinEDist (2 : ℝ≥0∞) μ ν).toReal = |a| := by
    rw [hW_edist, ENNReal.toReal_ofReal (abs_nonneg a)]
  have hZ_fin : zolotarevEDist 2 μ ν ≠ ⊤ :=
    zolotarevEDist_ne_top_of_moments_eq (hint_μ _) (integrable_dirac (by simp)) hmom_j
  have hZ_ge : a ^ 2 / 2 ≤ zolotarevDist 2 μ ν := by
    have hle := abs_integral_sub_le_zolotarevDist (isZolotarevTest_pow_div_factorial 2) hZ_fin
    have hval : (∫ x, x ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ∂μ) -
        (∫ x, x ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ∂ν) = a ^ 2 / 2 := by
      rw [hint_eq_μ, integral_dirac]; norm_num; ring
    rw [hval, abs_of_nonneg (by positivity)] at hle; exact hle
  have hZ_le : zolotarevDist 2 μ ν ≤ a ^ 2 / 2 := by
    have hconv := zolotarevDist_le_converse_wasserstein (k := 2) (μ := μ) (ν := ν) le_rfl
      (hint_μ _) (integrable_dirac (by simp)) hmom_j
    have hmu2 : ∫ x, |x| ^ 2 ∂μ = a ^ 2 := by rw [hint_eq_μ]; simp only [sq_abs]; ring
    have hnu2 : ∫ x, |x| ^ 2 ∂ν = 0 := by rw [integral_dirac]; simp
    simp only [Nat.cast_ofNat] at hconv
    rw [hmu2, hnu2, hW_real] at hconv
    have ha_pow : (a ^ 2) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = |a| := by
      rw [show ((2 : ℝ) - 1) / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq_eq_abs]
    have h0_pow : (0 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = 0 := by
      rw [Real.zero_rpow (by norm_num)]
    rw [ha_pow, h0_pow, add_zero] at hconv
    calc zolotarevDist 2 μ ν ≤ |a| / (2 * ((2 - 1).factorial : ℝ)) * |a| := hconv
      _ = a ^ 2 / 2 := by norm_num; rw [div_mul_eq_mul_div, ← sq, sq_abs]
  have hZ_eq : zolotarevDist 2 μ ν = a ^ 2 / 2 := le_antisymm hZ_le hZ_ge
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hZ_pos : 0 < zolotarevDist 2 μ ν := by linarith
  have hstrict : ((wassersteinEDist (2 : ℝ≥0∞) μ ν).toReal) ^ 2 <
      (((2 * 2 - 1).factorial : ℝ) / ((2 - 1).factorial : ℝ)) * zolotarevDist 2 μ ν := by
    rw [hW_real, hZ_eq, sq_abs]; norm_num [Nat.factorial]; linarith
  exact ⟨hμ_prob, hν_prob, hmom, hW_fin, hZ_fin, hZ_pos, hZ_eq, hW_real, hstrict⟩

end RioWitnesses

end MeasureTheory
