module

public import PaperLib.Analysis.FunctionSpace.GrandLebesgueSeq.Scaling
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.MeanInequalities

/-!
# Grand Lebesgue Sequence Spaces

This module defines Rafeiro–Samko–Umarkhadzhiev's grand Lebesgue sequence spaces $\ell^{q), \theta}$
over arbitrary index types $\iota$ and Banach spaces $E$:
\[
  \lVert x \rVert_{\ell^{q), \theta}}
  \coloneqq \sup_{\varepsilon > 0}
    \varepsilon^{\frac{\theta}{q(1 + \varepsilon)}}
    \left( \sum_{i \in \iota} \lVert x_i \rVert^{q(1 + \varepsilon)}
      \right)^{\frac{1}{q(1 + \varepsilon)}}.
\]

## Main definitions

* `PaperLib.MeasureTheory.eGrandSeqNorm`, `PaperLib.MeasureTheory.MemGrandSeq`: extended
  $\ell^{q), \theta}$ seminorm in $[0, \infty]$ and membership predicate.
* `PaperLib.MeasureTheory.eGrandSeqTruncNorm`: truncated grand sequence norm over
  $0 < \varepsilon \le \varepsilon_0$.
* `PaperLib.MeasureTheory.GrandSeqSpace`: the Banach space $\ell^{q), \theta}(\iota, E)$ for
  $1 \le q < \infty$ and $\theta > 0$ (`NormedAddCommGroup`, `NormedSpace`, `CompleteSpace`).

## Main results

* `PaperLib.MeasureTheory.enorm_apply_le_eGrandSeqNorm`,
  `PaperLib.MeasureTheory.eGrandSeqNorm_add_le`, `PaperLib.MeasureTheory.eGrandSeqNorm_tsum_le`:
  coordinate domination, Minkowski triangle inequality, and countable Riesz–Fischer subadditivity.
* `PaperLib.MeasureTheory.eGrandSeqTruncNorm_le`,
  `PaperLib.MeasureTheory.le_eGrandSeqTruncNorm`: equivalence with the truncated supremum over
  $0 < \varepsilon \le \varepsilon_0$ via `PaperLib.Real.grandTruncConst`.
* `PaperLib.MeasureTheory.eGrandSeqNorm_le_of_le_q`,
  `PaperLib.MeasureTheory.eGrandSeqNorm_le_of_le_theta`,
  `PaperLib.MeasureTheory.eGrandSeqNorm_le_tsum_rpow`,
  `PaperLib.MeasureTheory.eGrandSeqNorm_le_tsum_rpow_sub`,
  `PaperLib.MeasureTheory.tsum_rpow_add_le_eGrandSeqNorm`: parameter rescaling and the chain of
  continuous embeddings $\ell^{q(1 - \sigma)} \hookrightarrow \ell^q \hookrightarrow
  \ell^{q), \theta_1} \hookrightarrow \ell^{q), \theta_2} \hookrightarrow \ell^{q(1 + \delta)}$.

## References

* A. Fiorenza, G. E. Karadzhov, *Grand and small Lebesgue spaces and their analogs*,
  Z. Anal. Anwend. 23 (2004), 657–681, DOI: `10.4171/zaa/1215`.
* C. Capone, A. Fiorenza, *On small Lebesgue spaces*,
  J. Funct. Spaces Appl. 3 (2005), 73–89, DOI: `10.1155/2005/192538`.
* G. Di Fratta, A. Fiorenza, *A direct approach to the duality of grand and small Lebesgue spaces*,
  Nonlinear Anal. 70 (2008), 2582–2592, DOI: `10.1016/j.na.2008.03.044`.
* H. Triebel, *Theory of Function Spaces*, Springer, 1983, ISBN: `9783034604154`.
* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  DOI: `10.1007/978-3-662-07731-3`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section Definitions

/-- The extended grand Lebesgue sequence norm $\lVert x \rVert_{\ell^{q), \theta}}$ in $[0, \infty]$
for exponents $q, \theta \in \mathbb{R}$ and a family $x : \iota \to E$. -/
@[expose] noncomputable def eGrandSeqNorm (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E]
    (x : ι → E) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε},
    ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
      (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1)))

/-- Membership predicate for the grand Lebesgue sequence space $\ell^{q), \theta}(\iota, E)$. -/
@[expose] def MemGrandSeq (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (x : ι → E) : Prop :=
  eGrandSeqNorm q θ x < ⊤

/-- The truncated extended grand Lebesgue sequence norm over $0 < \varepsilon \le \varepsilon_0$. -/
@[expose] noncomputable def eGrandSeqTruncNorm (q θ ε₀ : ℝ) {ι E : Type*} [NormedAddCommGroup E]
    (x : ι → E) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε ∧ ε ≤ ε₀},
    ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
      (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1)))

theorem eGrandSeqNorm_def (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (x : ι → E) :
    eGrandSeqNorm q θ x =
      ⨆ ε : {ε : ℝ // 0 < ε},
        ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1))) := rfl

theorem memGrandSeq_def (q θ : ℝ) {ι E : Type*} [NormedAddCommGroup E] (x : ι → E) :
    MemGrandSeq q θ x = (eGrandSeqNorm q θ x < ⊤) := rfl

@[simp, grind =]
theorem memGrandSeq_iff {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E] {x : ι → E} :
    MemGrandSeq q θ x ↔ eGrandSeqNorm q θ x < ⊤ := Iff.rfl

theorem eGrandSeqTruncNorm_def (q θ ε₀ : ℝ) {ι E : Type*} [NormedAddCommGroup E]
    (x : ι → E) :
    eGrandSeqTruncNorm q θ ε₀ x =
      ⨆ ε : {ε : ℝ // 0 < ε ∧ ε ≤ ε₀},
        ENNReal.ofReal (ε.1 ^ (θ / (q * (1 + ε.1)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1))) := rfl

end Definitions

section BasicProperties

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

/-- Lower bound on `eGrandSeqNorm` from any single parameter $\varepsilon > 0$. -/
theorem le_eGrandSeqNorm (q θ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ι → E) :
    ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
      eGrandSeqNorm q θ x :=
  le_iSup (fun e : {e : ℝ // 0 < e} ↦
    ENNReal.ofReal (e.1 ^ (θ / (q * (1 + e.1)))) *
      (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + e.1))) ^ (1 / (q * (1 + e.1)))) ⟨ε, hε⟩

/-- Upper bound characterization for `eGrandSeqNorm`. -/
theorem eGrandSeqNorm_le_iff {x : ι → E} {C : ℝ≥0∞} :
    eGrandSeqNorm q θ x ≤ C ↔
      ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤ C := by
  rw [eGrandSeqNorm_def, iSup_le_iff]
  exact ⟨fun h ε hε ↦ h ⟨ε, hε⟩, fun h ⟨ε, hε⟩ ↦ h ε hε⟩

/-- Pointwise enorm monotonicity for `eGrandSeqNorm`. -/
theorem eGrandSeqNorm_mono (hq : 0 ≤ q) {x y : ι → E} (h : ∀ i, ‖x i‖ₑ ≤ ‖y i‖ₑ) :
    eGrandSeqNorm q θ x ≤ eGrandSeqNorm q θ y := by
  refine iSup_mono fun ε ↦ ?_
  have hexp : 0 ≤ q * (1 + ε.1) := mul_nonneg hq (by linarith [ε.2])
  gcongr
  exact h _

@[simp, grind =]
theorem eGrandSeqNorm_zero (hq : 0 < q) (θ : ℝ) :
    eGrandSeqNorm q θ (0 : ι → E) = 0 := by
  rw [eGrandSeqNorm_def]
  refine le_antisymm (iSup_le fun ε ↦ ?_) zero_le
  have hexp : 0 < q * (1 + ε.1) := mul_pos hq (by linarith [ε.2])
  simp only [Pi.zero_apply, eNorm_zero]
  rw [ENNReal.zero_rpow_of_pos hexp, tsum_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hexp), mul_zero]

@[simp, grind =]
theorem eGrandSeqNorm_neg (q θ : ℝ) (x : ι → E) :
    eGrandSeqNorm q θ (-x) = eGrandSeqNorm q θ x := by
  simp only [eGrandSeqNorm_def, Pi.neg_apply, eNorm_neg]

@[simp, grind =]
theorem eGrandSeqNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (hq : 0 < q) (θ : ℝ) (c : 𝕜) (x : ι → E) :
    eGrandSeqNorm q θ (c • x) = ‖c‖ₑ * eGrandSeqNorm q θ x := by
  simp only [eGrandSeqNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  have hexp : 0 < q * (1 + ε.1) := mul_pos hq (by linarith [ε.2])
  have hterm : (∑' i : ι, ‖(c • x) i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1))) =
      ‖c‖ₑ * (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε.1))) ^ (1 / (q * (1 + ε.1))) := by
    simp_rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hexp.le,
      ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hexp.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hexp.ne', ENNReal.rpow_one]
  rw [hterm, mul_left_comm]

/-- Minkowski triangle inequality for `eGrandSeqNorm` when `1 ≤ q`. -/
theorem eGrandSeqNorm_add_le (hq : 1 ≤ q) (θ : ℝ) (x y : ι → E) :
    eGrandSeqNorm q θ (x + y) ≤ eGrandSeqNorm q θ x + eGrandSeqNorm q θ y := by
  refine eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_
  have hr : 1 ≤ q * (1 + ε) := by nlinarith
  have hmink : (∑' i : ι, (‖x i‖ₑ + ‖y i‖ₑ) ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
      (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) +
        (∑' i : ι, ‖y i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) :=
    ENNReal.Lp_add_le_tsum (fun i ↦ ‖x i‖ₑ) (fun i ↦ ‖y i‖ₑ) hr
  have hmono : (∑' i : ι, ‖(x + y) i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
      (∑' i : ι, (‖x i‖ₑ + ‖y i‖ₑ) ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) := by
    gcongr with i
    exact eNorm_add_le (x i) (y i)
  calc ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
        (∑' i : ι, ‖(x + y) i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε)))
      ≤ ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          ((∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) +
            (∑' i : ι, ‖y i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε)))) :=
        mul_le_mul_right (hmono.trans hmink) _
    _ = ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) +
        ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          (∑' i : ι, ‖y i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) := mul_add _ _ _
    _ ≤ eGrandSeqNorm q θ x + eGrandSeqNorm q θ y :=
        add_le_add (le_eGrandSeqNorm q θ hε x) (le_eGrandSeqNorm q θ hε y)

/-- Coordinate domination: every coordinate enorm of `x` is bounded by `eGrandSeqNorm q θ x`
for `0 < q` (evaluated at $\varepsilon = 1$). -/
theorem enorm_apply_le_eGrandSeqNorm (hq : 0 < q) (θ : ℝ) (x : ι → E) (k : ι) :
    ‖x k‖ₑ ≤ eGrandSeqNorm q θ x := by
  have hle := le_eGrandSeqNorm q θ zero_lt_one x
  have hq2 : 0 < q * (1 + (1 : ℝ)) := by positivity
  have hpow : (1 : ℝ) ^ (θ / (q * (1 + 1))) = 1 := Real.one_rpow _
  rw [hpow, ENNReal.ofReal_one, one_mul] at hle
  have hterm : ‖x k‖ₑ ≤ (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + 1))) ^ (1 / (q * (1 + 1))) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hq2]
    exact _root_.le_tsum (f := fun i ↦ ‖x i‖ₑ ^ (q * (1 + 1))) k
  exact hterm.trans hle

/-- Definiteness of `eGrandSeqNorm` for `0 < q`. -/
@[simp]
theorem eGrandSeqNorm_eq_zero_iff (hq : 0 < q) (θ : ℝ) {x : ι → E} :
    eGrandSeqNorm q θ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ eGrandSeqNorm_zero hq θ⟩
  have hk : ‖x k‖ₑ ≤ 0 := h ▸ enorm_apply_le_eGrandSeqNorm hq θ x k
  exact eNorm_eq_zero.mp (le_antisymm hk zero_le)

private lemma tendsto_finset_sum_ennreal {α ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {l : Filter α} {b : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rpow_tsum_le_tsum_rpow {α ι : Type*} (u : α → ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' i : ι, (∑' a : α, u a i) ^ r) ^ (1 / r) ≤
      ∑' a : α, (∑' i : ι, u a i ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsum_fin : ∀ s : Finset α,
      (∑' i : ι, (∑ a ∈ s, u a i) ^ r) ^ (1 / r) ≤
        ∑ a ∈ s, (∑' i : ι, u a i ^ r) ^ (1 / r) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [ENNReal.zero_rpow_of_pos hr0, tsum_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (ENNReal.Lp_add_le_tsum (u a) (fun i ↦ ∑ b ∈ s, u b i) hr).trans
        (add_le_add le_rfl ih)
  rw [one_div, ENNReal.rpow_inv_le_iff hr0, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s_ι ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hr0, ← one_div]
  have htend : Tendsto
      (fun s_α : Finset α ↦ (∑ i ∈ s_ι, (∑ a ∈ s_α, u a i) ^ r) ^ (1 / r))
      atTop (𝓝 ((∑ i ∈ s_ι, (∑' a : α, u a i) ^ r) ^ (1 / r))) := by
    refine (ENNReal.continuous_rpow_const (y := 1 / r)).continuousAt.tendsto.comp ?_
    refine tendsto_finset_sum_ennreal s_ι fun i _ ↦ ?_
    exact (ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto.comp
      (CompleteLattice.summable (f := fun a : α ↦ u a i)).hasSum
  refine le_of_tendsto htend (Eventually.of_forall fun s_α ↦ ?_)
  have hle1 : (∑ i ∈ s_ι, (∑ a ∈ s_α, u a i) ^ r) ^ (1 / r) ≤
      (∑' i : ι, (∑ a ∈ s_α, u a i) ^ r) ^ (1 / r) := by
    gcongr
    exact _root_.sum_le_tsum s_ι
  exact hle1.trans ((hsum_fin s_α).trans (_root_.sum_le_tsum s_α))

/-- Countable Riesz–Fischer subadditivity for `eGrandSeqNorm` when `1 ≤ q`. -/
theorem eGrandSeqNorm_tsum_le (hq : 1 ≤ q) (θ : ℝ) {α : Type*} (f : α → ι → E)
    {g : ι → E} (hg : ∀ i, ‖g i‖ₑ ≤ ∑' a : α, ‖f a i‖ₑ) :
    eGrandSeqNorm q θ g ≤ ∑' a : α, eGrandSeqNorm q θ (f a) := by
  refine eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_
  set r : ℝ := q * (1 + ε)
  have hr : 1 ≤ r := by nlinarith
  have hg_mono : (∑' i : ι, ‖g i‖ₑ ^ r) ^ (1 / r) ≤
      (∑' i : ι, (∑' a : α, ‖f a i‖ₑ) ^ r) ^ (1 / r) := by
    gcongr with i
    exact hg i
  calc ENNReal.ofReal (ε ^ (θ / r)) * (∑' i : ι, ‖g i‖ₑ ^ r) ^ (1 / r)
      ≤ ENNReal.ofReal (ε ^ (θ / r)) *
          ∑' a : α, (∑' i : ι, ‖f a i‖ₑ ^ r) ^ (1 / r) :=
        mul_le_mul_right (hg_mono.trans (rpow_tsum_le_tsum_rpow (fun a i ↦ ‖f a i‖ₑ) hr)) _
    _ = ∑' a : α, ENNReal.ofReal (ε ^ (θ / r)) * (∑' i : ι, ‖f a i‖ₑ ^ r) ^ (1 / r) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' a : α, eGrandSeqNorm q θ (f a) :=
        _root_.tsum_le_tsum fun a ↦ le_eGrandSeqNorm q θ hε (f a)

end BasicProperties

section TruncationAndEmbeddings

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The truncated grand sequence norm is bounded above by `eGrandSeqNorm`. -/
theorem eGrandSeqTruncNorm_le (q θ ε₀ : ℝ) (x : ι → E) :
    eGrandSeqTruncNorm q θ ε₀ x ≤ eGrandSeqNorm q θ x :=
  iSup_le fun e ↦ le_eGrandSeqNorm q θ e.2.1 x

/-- Upper bound on `eGrandSeqNorm` in terms of `eGrandSeqTruncNorm` for `0 < q`, `0 < θ`,
and `0 < ε₀`. -/
theorem le_eGrandSeqTruncNorm {q θ ε₀ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hε₀ : 0 < ε₀)
    (x : ι → E) :
    eGrandSeqNorm q θ x ≤
      ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q)) * eGrandSeqTruncNorm q θ ε₀ x := by
  have hc1 : 1 ≤ Real.grandTruncConst ε₀ := Real.one_le_grandTruncConst hε₀
  have hc_pow : 1 ≤ ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hc1 (div_nonneg hθ.le hq.le))
  refine eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_
  rcases le_or_gt ε ε₀ with hle | _
  · have htr : ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
        eGrandSeqTruncNorm q θ ε₀ x :=
      le_iSup (fun e : {e : ℝ // 0 < e ∧ e ≤ ε₀} ↦
        ENNReal.ofReal (e.1 ^ (θ / (q * (1 + e.1)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + e.1))) ^ (1 / (q * (1 + e.1)))) ⟨ε, hε, hle⟩
    calc ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε)))
        = 1 * (ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
            (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε)))) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q)) * eGrandSeqTruncNorm q θ ε₀ x :=
          mul_le_mul hc_pow htr zero_le zero_le
  · have hq0 : 0 < q * (1 + ε₀) := mul_pos hq (by linarith)
    have hqle : q * (1 + ε₀) ≤ q * (1 + ε) := by nlinarith
    have hlp : (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε₀))) ^ (1 / (q * (1 + ε₀))) :=
      ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖x i‖ₑ) hq0 hqle
    have hsc : ε ^ (θ / (q * (1 + ε))) ≤
        Real.grandTruncConst ε₀ ^ (θ / q) * ε₀ ^ (θ / (q * (1 + ε₀))) := by
      have h1 : ε ^ (1 / (1 + ε)) ≤ Real.grandTruncConst ε₀ * ε₀ ^ (1 / (1 + ε₀)) :=
        Real.rpow_one_div_one_add_le_trunc hε₀ hε
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hε.le _) h1 (div_nonneg hθ.le hq.le)
      rw [Real.mul_rpow (Real.grandTruncConst_pos hε₀).le (Real.rpow_nonneg hε₀.le _),
        ← Real.rpow_mul hε.le, ← Real.rpow_mul hε₀.le] at h2
      have ha1 : 1 / (1 + ε) * (θ / q) = θ / (q * (1 + ε)) := by field_simp
      have ha2 : 1 / (1 + ε₀) * (θ / q) = θ / (q * (1 + ε₀)) := by field_simp
      rwa [ha1, ha2] at h2
    have htr₀ : ENNReal.ofReal (ε₀ ^ (θ / (q * (1 + ε₀)))) *
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε₀))) ^ (1 / (q * (1 + ε₀))) ≤
        eGrandSeqTruncNorm q θ ε₀ x :=
      le_iSup (fun e : {e : ℝ // 0 < e ∧ e ≤ ε₀} ↦
        ENNReal.ofReal (e.1 ^ (θ / (q * (1 + e.1)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + e.1))) ^ (1 / (q * (1 + e.1)))) ⟨ε₀, hε₀, le_rfl⟩
    calc ENNReal.ofReal (ε ^ (θ / (q * (1 + ε)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε)))
        ≤ ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q) * ε₀ ^ (θ / (q * (1 + ε₀)))) *
            (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε₀))) ^ (1 / (q * (1 + ε₀))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hsc) hlp zero_le zero_le
      _ = ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q)) *
            (ENNReal.ofReal (ε₀ ^ (θ / (q * (1 + ε₀)))) *
              (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε₀))) ^ (1 / (q * (1 + ε₀)))) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Real.grandTruncConst_pos hε₀).le _),
            mul_assoc]
      _ ≤ ENNReal.ofReal (Real.grandTruncConst ε₀ ^ (θ / q)) * eGrandSeqTruncNorm q θ ε₀ x :=
          mul_le_mul_right htr₀ _

/-- Parameter rescaling in $q$: for $0 < q_1 \le q_2$ and $\theta \in \mathbb{R}$,
$\lVert x \rVert_{\ell^{q_2), \theta}} \le \lVert x \rVert_{\ell^{q_1), (q_1 / q_2) \theta}}$. -/
theorem eGrandSeqNorm_le_of_le_q {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (θ : ℝ)
    (x : ι → E) :
    eGrandSeqNorm q₂ θ x ≤ eGrandSeqNorm q₁ ((q₁ / q₂) * θ) x := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  refine eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_
  have hr1 : 0 < q₁ * (1 + ε) := mul_pos hq₁ (by linarith)
  have hrle : q₁ * (1 + ε) ≤ q₂ * (1 + ε) := mul_le_mul_of_nonneg_right hq (by linarith)
  have hlp : (∑' i : ι, ‖x i‖ₑ ^ (q₂ * (1 + ε))) ^ (1 / (q₂ * (1 + ε))) ≤
      (∑' i : ι, ‖x i‖ₑ ^ (q₁ * (1 + ε))) ^ (1 / (q₁ * (1 + ε))) :=
    ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖x i‖ₑ) hr1 hrle
  have hexp : θ / (q₂ * (1 + ε)) = ((q₁ / q₂) * θ) / (q₁ * (1 + ε)) := by
    field_simp [hq₁.ne', hq₂.ne']
  rw [hexp]
  exact (mul_le_mul_right hlp _).trans (le_eGrandSeqNorm q₁ ((q₁ / q₂) * θ) hε x)

/-- Monotonicity in $\theta$: for $0 < q$ and $0 < \theta_1 \le \theta_2$,
$\lVert x \rVert_{\ell^{q), \theta_2}} \le
(\mathrm{e} \, W(1 / \mathrm{e}))^{-\theta_2 / q} \lVert x \rVert_{\ell^{q), \theta_1}}$. -/
theorem eGrandSeqNorm_le_of_le_theta {q θ₁ θ₂ : ℝ} (hq : 0 < q) (hθ₁ : 0 < θ₁)
    (hθ : θ₁ ≤ θ₂) (x : ι → E) :
    eGrandSeqNorm q θ₂ x ≤
      ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE)⁻¹ ^ (θ₂ / q)) *
        eGrandSeqNorm q θ₁ x := by
  have htr : eGrandSeqTruncNorm q θ₂ 1 x ≤ eGrandSeqTruncNorm q θ₁ 1 x := by
    refine iSup_le fun ⟨ε, hε0, hε1⟩ ↦ ?_
    have hpow : ε ^ (θ₂ / (q * (1 + ε))) ≤ ε ^ (θ₁ / (q * (1 + ε))) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1
        (div_le_div_of_nonneg_right hθ (mul_nonneg hq.le (by linarith)))
    have hle1 : ENNReal.ofReal (ε ^ (θ₁ / (q * (1 + ε)))) *
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
        eGrandSeqTruncNorm q θ₁ 1 x :=
      le_iSup (fun e : {e : ℝ // 0 < e ∧ e ≤ 1} ↦
        ENNReal.ofReal (e.1 ^ (θ₁ / (q * (1 + e.1)))) *
          (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + e.1))) ^ (1 / (q * (1 + e.1)))) ⟨ε, hε0, hε1⟩
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _).trans hle1
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le hθ
  have hc1 : Real.grandTruncConst 1 = (Real.exp 1 * Real.lambertWInvE)⁻¹ := by
    simp [Real.grandTruncConst_def]
  have hfull := le_eGrandSeqTruncNorm hq hθ₂ zero_lt_one x
  rw [hc1] at hfull
  exact hfull.trans (mul_le_mul_right (htr.trans (eGrandSeqTruncNorm_le q θ₁ 1 x)) _)

/-- Continuous embedding $\ell^q \hookrightarrow \ell^{q), \theta}$ for $0 < q$ and $0 < \theta$:
$\lVert x \rVert_{\ell^{q), \theta}} \le
(\mathrm{e} \, W(1 / \mathrm{e}))^{-\theta / q} \lVert x \rVert_{\ell^q}$. -/
theorem eGrandSeqNorm_le_tsum_rpow {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (x : ι → E) :
    eGrandSeqNorm q θ x ≤
      ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE)⁻¹ ^ (θ / q)) *
        (∑' i : ι, ‖x i‖ₑ ^ q) ^ (1 / q) := by
  refine eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_
  have hqle : q ≤ q * (1 + ε) := le_mul_of_one_le_right hq.le (by linarith)
  have hlp : (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + ε))) ^ (1 / (q * (1 + ε))) ≤
      (∑' i : ι, ‖x i‖ₑ ^ q) ^ (1 / q) :=
    ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖x i‖ₑ) hq hqle
  have hsc : ε ^ (θ / (q * (1 + ε))) ≤
      (Real.exp 1 * Real.lambertWInvE)⁻¹ ^ (θ / q) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hε.le _)
      (Real.rpow_one_div_one_add_le hε) (div_nonneg hθ.le hq.le)
    rw [← Real.rpow_mul hε.le] at h1
    have ha : 1 / (1 + ε) * (θ / q) = θ / (q * (1 + ε)) := by field_simp
    rwa [ha] at h1
  exact mul_le_mul (ENNReal.ofReal_le_ofReal hsc) hlp zero_le zero_le

/-- Continuous embedding $\ell^{q(1 - \sigma)} \hookrightarrow \ell^{q), \theta}$ for $0 < q$,
$0 < \theta$, and $0 \le \sigma < 1$. -/
theorem eGrandSeqNorm_le_tsum_rpow_sub {q θ σ : ℝ} (hq : 0 < q) (hθ : 0 < θ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (x : ι → E) :
    eGrandSeqNorm q θ x ≤
      ENNReal.ofReal ((Real.exp 1 * Real.lambertWInvE)⁻¹ ^ (θ / q)) *
        (∑' i : ι, ‖x i‖ₑ ^ (q * (1 - σ))) ^ (1 / (q * (1 - σ))) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hqσ : 0 < q * (1 - σ) := mul_pos hq h1σ
  have hle : q * (1 - σ) ≤ q := mul_le_of_le_one_right hq.le (sub_le_self 1 hσ0)
  exact (eGrandSeqNorm_le_tsum_rpow hq hθ x).trans
    (mul_le_mul_right (ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖x i‖ₑ) hqσ hle) _)

/-- Continuous embedding $\ell^{q), \theta} \hookrightarrow \ell^{q(1 + \delta)}$ for
$\delta > 0$:
$\lVert x \rVert_{\ell^{q(1 + \delta)}} \le
\delta^{-\frac{\theta}{q(1 + \delta)}} \lVert x \rVert_{\ell^{q), \theta}}$. -/
theorem tsum_rpow_add_le_eGrandSeqNorm {q θ δ : ℝ} (hδ : 0 < δ) (x : ι → E) :
    (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + δ))) ^ (1 / (q * (1 + δ))) ≤
      ENNReal.ofReal (δ ^ (-θ / (q * (1 + δ)))) * eGrandSeqNorm q θ x := by
  have hle := le_eGrandSeqNorm q θ hδ x
  have hinv : ENNReal.ofReal (δ ^ (-θ / (q * (1 + δ)))) *
      ENNReal.ofReal (δ ^ (θ / (q * (1 + δ)))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.rpow_add hδ,
      neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + δ))) ^ (1 / (q * (1 + δ)))
      = 1 * (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + δ))) ^ (1 / (q * (1 + δ))) := (one_mul _).symm
    _ = ENNReal.ofReal (δ ^ (-θ / (q * (1 + δ)))) *
          (ENNReal.ofReal (δ ^ (θ / (q * (1 + δ)))) *
            (∑' i : ι, ‖x i‖ₑ ^ (q * (1 + δ))) ^ (1 / (q * (1 + δ)))) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (δ ^ (-θ / (q * (1 + δ)))) * eGrandSeqNorm q θ x :=
          mul_le_mul_right hle _

end TruncationAndEmbeddings

section BanachSpace

/-- The grand Lebesgue sequence space $\ell^{q), \theta}(\iota, E)$ consisting of families
$x : \iota \to E$ with `eGrandSeqNorm q θ x < ⊤`. -/
structure GrandSeqSpace (q θ : ℝ) (ι : Type*) (E : Type*)
    [NormedAddCommGroup E] where
  /-- The underlying coordinate family. -/
  toFun : ι → E
  /-- Membership condition `eGrandSeqNorm q θ toFun < ⊤`. -/
  mem_grandSeq' : MemGrandSeq q θ toFun

namespace GrandSeqSpace

section Operations

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

instance : CoeFun (GrandSeqSpace q θ ι E) (fun _ ↦ ι → E) :=
  ⟨GrandSeqSpace.toFun⟩

@[ext]
theorem ext {x y : GrandSeqSpace q θ ι E} (h : ∀ i, x i = y i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

@[simp]
theorem toFun_mk (x : ι → E) (hx : MemGrandSeq q θ x) :
    (⟨x, hx⟩ : GrandSeqSpace q θ ι E).toFun = x := rfl

theorem mem_grandSeq (x : GrandSeqSpace q θ ι E) : MemGrandSeq q θ x :=
  x.mem_grandSeq'

noncomputable instance [Fact (1 ≤ q)] : Zero (GrandSeqSpace q θ ι E) where
  zero := ⟨0, by simp [MemGrandSeq, eGrandSeqNorm_zero (zero_lt_one.trans_le Fact.out) θ]⟩

@[simp]
theorem coeFn_zero [Fact (1 ≤ q)] : ⇑(0 : GrandSeqSpace q θ ι E) = (0 : ι → E) := rfl

instance : Neg (GrandSeqSpace q θ ι E) where
  neg x := ⟨-x, by simpa [MemGrandSeq, eGrandSeqNorm_neg] using x.mem_grandSeq⟩

@[simp]
theorem coeFn_neg (x : GrandSeqSpace q θ ι E) :
    ⇑(-x : GrandSeqSpace q θ ι E) = -⇑x := rfl

noncomputable instance [Fact (1 ≤ q)] : Add (GrandSeqSpace q θ ι E) where
  add x y := ⟨x + y,
    (eGrandSeqNorm_add_le Fact.out θ x y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨x.mem_grandSeq, y.mem_grandSeq⟩)⟩

@[simp]
theorem coeFn_add [Fact (1 ≤ q)] (x y : GrandSeqSpace q θ ι E) :
    ⇑(x + y : GrandSeqSpace q θ ι E) = ⇑x + ⇑y := rfl

noncomputable instance [Fact (1 ≤ q)] : Sub (GrandSeqSpace q θ ι E) where
  sub x y := ⟨x - y, by
    rw [sub_eq_add_neg]
    exact (eGrandSeqNorm_add_le Fact.out θ x (-y)).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨x.mem_grandSeq, by simpa [MemGrandSeq, eGrandSeqNorm_neg] using y.mem_grandSeq⟩)⟩

@[simp]
theorem coeFn_sub [Fact (1 ≤ q)] (x y : GrandSeqSpace q θ ι E) :
    ⇑(x - y : GrandSeqSpace q θ ι E) = ⇑x - ⇑y := rfl

noncomputable instance [Fact (1 ≤ q)] : AddCommGroup (GrandSeqSpace q θ ι E) where
  add_assoc x y z := by ext i; exact add_assoc (x i) (y i) (z i)
  zero_add x := by ext i; exact zero_add (x i)
  add_zero x := by ext i; exact add_zero (x i)
  nsmul := nsmulRec
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x i) (y i)
  zsmul := zsmulRec
  neg_add_cancel x := by ext i; exact neg_add_cancel (x i)
  add_comm x y := by ext i; exact add_comm (x i) (y i)

noncomputable instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] : SMul 𝕜 (GrandSeqSpace q θ ι E) where
  smul c x := ⟨c • x, by
    rw [MemGrandSeq, eGrandSeqNorm_const_smul (zero_lt_one.trans_le Fact.out) θ c x]
    exact ENNReal.mul_lt_top eNorm_lt_top x.mem_grandSeq⟩

@[simp]
theorem coeFn_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] (c : 𝕜) (x : GrandSeqSpace q θ ι E) :
    ⇑(c • x : GrandSeqSpace q θ ι E) = c • ⇑x := rfl

noncomputable instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] : Module 𝕜 (GrandSeqSpace q θ ι E) where
  one_smul x := by ext i; exact one_smul 𝕜 (x i)
  mul_smul a b x := by ext i; exact mul_smul a b (x i)
  smul_zero a := by ext i; exact smul_zero a
  smul_add a x y := by ext i; exact smul_add a (x i) (y i)
  add_smul a b x := by ext i; exact add_smul a b (x i)
  zero_smul x := by ext i; exact zero_smul 𝕜 (x i)

end Operations

section NormedAndComplete

variable {q θ : ℝ} {ι E : Type*} [NormedAddCommGroup E]

/-- Normed additive commutative group structure on `GrandSeqSpace q θ ι E`. -/
noncomputable instance instNormedAddCommGroup [Fact (1 ≤ q)] :
    NormedAddCommGroup (GrandSeqSpace q θ ι E) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ (eGrandSeqNorm q θ x).toReal
      map_zero' := by
        simp only [coeFn_zero, eGrandSeqNorm_zero (zero_lt_one.trans_le Fact.out),
          ENNReal.toReal_zero]
      neg' := fun x ↦ by simp only [coeFn_neg, eGrandSeqNorm_neg]
      add_le' := fun x y ↦ by
        simp only [coeFn_add]
        rw [← ENNReal.toReal_add x.mem_grandSeq.ne y.mem_grandSeq.ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨x.mem_grandSeq, y.mem_grandSeq⟩).ne
          (eGrandSeqNorm_add_le Fact.out θ x y)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : eGrandSeqNorm q θ x = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hx |>.resolve_right x.mem_grandSeq.ne
        rw [eGrandSeqNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out)] at h0
        ext i
        exact congrFun h0 i }

theorem norm_def [Fact (1 ≤ q)] (x : GrandSeqSpace q θ ι E) :
    ‖x‖ = (eGrandSeqNorm q θ x).toReal := rfl

theorem enorm_eq_eGrandSeqNorm [Fact (1 ≤ q)] (x : GrandSeqSpace q θ ι E) :
    ‖x‖ₑ = eGrandSeqNorm q θ x := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal x.mem_grandSeq.ne]

instance {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [Fact (1 ≤ q)] : IsBoundedSMul 𝕜 (GrandSeqSpace q θ ι E) :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    simp only [norm_def, coeFn_smul,
      eGrandSeqNorm_const_smul (zero_lt_one.trans_le Fact.out) θ a x, ENNReal.toReal_mul,
      toReal_eNorm, le_rfl]

noncomputable instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [Fact (1 ≤ q)] : NormedSpace 𝕜 (GrandSeqSpace q θ ι E) where
  norm_smul_le := norm_smul_le

private lemma eGrandSeqNorm_sub_le_of_tendsto [Fact (1 ≤ q)]
    {u : ℕ → GrandSeqSpace q θ ι E} (hu : CauchySeq u) {x : ι → E}
    (hx : ∀ i : ι, Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, eGrandSeqNorm q θ (fun i ↦ u n i - x i) ≤ ENNReal.ofReal δ := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
  refine ⟨N, fun n hn ↦ eGrandSeqNorm_le_iff.mpr fun ε hε ↦ ?_⟩
  set r : ℝ := q * (1 + ε)
  have hr0 : 0 < r := mul_pos hq0 (by linarith)
  set w : ℝ≥0∞ := ENNReal.ofReal (ε ^ (θ / r))
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'
  have hw_top : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : ∀ s : Finset ι,
      w * (∑ i ∈ s, ‖u n i - x i‖ₑ ^ r) ^ (1 / r) ≤ ENNReal.ofReal δ := by
    intro s
    have htend : Tendsto (fun m : ℕ ↦ w * (∑ i ∈ s, ‖u n i - u m i‖ₑ ^ r) ^ (1 / r))
        atTop (𝓝 (w * (∑ i ∈ s, ‖u n i - x i‖ₑ ^ r) ^ (1 / r))) := by
      refine ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := 1 / r)).continuousAt.tendsto.comp
          (tendsto_finset_sum_ennreal s fun i _ ↦
            (ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto.comp
              (continuous_eNorm.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hx i)))))
        (.inr hw_top)
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hsub : w * (∑ i ∈ s, ‖u n i - u m i‖ₑ ^ r) ^ (1 / r) ≤
        eGrandSeqNorm q θ (u n - u m) := by
      refine le_trans (mul_le_mul_right (ENNReal.rpow_le_rpow
        (_root_.sum_le_tsum s (f := fun i ↦ ‖(u n - u m) i‖ₑ ^ r))
        (one_div_nonneg.mpr hr0.le)) _) (le_eGrandSeqNorm q θ hε (u n - u m))
    have hdist : eGrandSeqNorm q θ (u n - u m) ≤ ENNReal.ofReal δ := by
      have hlt : ‖u n - u m‖ < δ := by
        rw [← dist_eq_norm]
        exact hN n hn m hm
      rw [← enorm_eq_eGrandSeqNorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hlt.le
    exact hsub.trans hdist
  rw [one_div, ENNReal.mul_le_iff_le_inv hw0 hw_top,
    ENNReal.rpow_inv_le_iff hr0, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hr0, ← ENNReal.mul_le_iff_le_inv hw0 hw_top, ← one_div]
  exact hfin s

/-- Completeness of `GrandSeqSpace q θ ι E` for `1 ≤ q` and `θ ∈ ℝ`. -/
instance instCompleteSpace [Fact (1 ≤ q)] [CompleteSpace E] :
    CompleteSpace (GrandSeqSpace q θ ι E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hq : 1 ≤ q := Fact.out
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hcoord : ∀ i : ι, CauchySeq (fun n ↦ u n i) := by
    intro i
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : ‖u m i - u n i‖ₑ ≤ ‖u m - u n‖ₑ := by
      rw [enorm_eq_eGrandSeqNorm]
      exact enorm_apply_le_eGrandSeqNorm hq0 θ (u m - u n) i
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hle
    rw [dist_eq_norm]
    exact hle.trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)
  choose x hx using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  obtain ⟨N₀, hN₀⟩ := eGrandSeqNorm_sub_le_of_tendsto hu hx zero_lt_one
  have hx_mem : MemGrandSeq q θ x := by
    have hneg : eGrandSeqNorm q θ (fun i ↦ x i - u N₀ i) ≤ ENNReal.ofReal 1 := by
      have hrew : (fun i ↦ x i - u N₀ i) = -(fun i ↦ u N₀ i - x i) := by ext i; simp [neg_sub]
      rw [hrew, eGrandSeqNorm_neg]
      exact hN₀ N₀ le_rfl
    have hadd : eGrandSeqNorm q θ x ≤
        eGrandSeqNorm q θ (u N₀) + eGrandSeqNorm q θ (fun i ↦ x i - u N₀ i) := by
      have hrew : x = u N₀ + (fun i ↦ x i - u N₀ i) := by ext i; simp
      conv_lhs => rw [hrew]
      exact eGrandSeqNorm_add_le hq θ _ _
    exact (hadd.trans (add_le_add_right hneg _)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(u N₀).mem_grandSeq, ENNReal.ofReal_lt_top⟩)
  let xLim : GrandSeqSpace q θ ι E := ⟨x, hx_mem⟩
  refine ⟨xLim, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eGrandSeqNorm_sub_le_of_tendsto hu hx (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hcoe : (⇑(u n - xLim) : ι → E) = fun i ↦ u n i - x i := rfl
  rw [hcoe]
  have hle : eGrandSeqNorm q θ (fun i ↦ u n i - x i) ≤ ENNReal.ofReal (δ / 2) := hN n hn
  have hlt : eGrandSeqNorm q θ (fun i ↦ u n i - x i) < ENNReal.ofReal δ :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

end NormedAndComplete

end GrandSeqSpace

end BanachSpace

end PaperLib.MeasureTheory
