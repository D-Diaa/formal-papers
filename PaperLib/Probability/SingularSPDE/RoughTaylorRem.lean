module

public import PaperLib.Probability.SingularSPDE.RoughTaylorCalc

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Multivariate Scalar Taylor Polynomials and Two-Path Remainder Estimates

Multivariate scalar Taylor polynomial product formulas and single-path / two-path remainder
bounds for the truncated Taylor-form approximation in Lyons's Universal Limit Theorem:

- `boundedMultiIndices m q`, `taylorPoly g q y h`, `taylorRem g q y h`.
- Product formulas `taylorPoly_mul` and `taylorPoly_fin_prod`.
- Single-path remainder bounds `abs_taylorRem_le_of_bound` and `abs_taylorRem_le_of_holder`.
- Two-path linear interpolation remainder difference bound `abs_taylorRem_sub_le`.

## Main declarations

- `ProbabilityTheory.boundedMultiIndices`, `ProbabilityTheory.taylorPoly`,
  `ProbabilityTheory.taylorRem`.
- `ProbabilityTheory.taylorPoly_mul`, `ProbabilityTheory.taylorPoly_fin_prod`.
- `ProbabilityTheory.abs_taylorRem_le_of_bound`, `ProbabilityTheory.abs_taylorRem_le_of_holder`,
  `ProbabilityTheory.abs_taylorRem_sub_le`.
-/

open Filter Finset Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Multivariate Taylor polynomials, product formula, and remainder bounds -/

section TaylorRemainders

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-indices $b : \mathrm{Fin}\,m \to \mathbb{N}$ with $\sum_i b_i \le q$. -/
@[expose] public def boundedMultiIndices (m q : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (q + 1)).filter fun b ↦ ∑ i, b i ≤ q

@[simp]
public theorem mem_boundedMultiIndices {m q : ℕ} {b : Fin m → ℕ} :
    b ∈ boundedMultiIndices m q ↔ ∑ i : Fin m, b i ≤ q := by
  simp only [boundedMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : b i ≤ ∑ j : Fin m, b j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Degree-$q$ multivariate scalar Taylor polynomial of $g$ at $y$ with increment $h$. -/
@[expose] public noncomputable def taylorPoly (g : E → ℝ) (q : ℕ) (y h : E) : ℝ :=
  ∑ r ∈ Finset.range (q + 1), (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r g y (fun _ ↦ h)

public lemma taylorPoly_def (g : E → ℝ) (q : ℕ) (y h : E) :
    taylorPoly g q y h =
      ∑ r ∈ Finset.range (q + 1), (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r g y (fun _ ↦ h) := rfl

/-- Degree-$q$ multivariate scalar Taylor remainder $g(y + h) - P_q(g; y, h)$. -/
@[expose] public noncomputable def taylorRem (g : E → ℝ) (q : ℕ) (y h : E) : ℝ :=
  g (y + h) - taylorPoly g q y h

public lemma taylorRem_def (g : E → ℝ) (q : ℕ) (y h : E) :
    taylorRem g q y h = g (y + h) - taylorPoly g q y h := rfl

@[simp]
public lemma taylorPoly_zero_increment (g : E → ℝ) (q : ℕ) (y : E) :
    taylorPoly g q y 0 = g y := by
  rw [taylorPoly_def, Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_zero_apply]
  · intro r _ hr
    rcases Nat.exists_eq_succ_of_ne_zero hr with ⟨k, rfl⟩
    rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) rfl, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hm

@[simp]
public lemma taylorRem_zero_increment (g : E → ℝ) (q : ℕ) (y : E) :
    taylorRem g q y 0 = 0 := by
  rw [taylorRem_def, add_zero, taylorPoly_zero_increment, sub_self]

private theorem iteratedDeriv_comp_add_smul {g : E → ℝ} :
    ∀ (r : ℕ), ContDiff ℝ r g → ∀ (y h : E) (t : ℝ),
      iteratedDeriv r (fun s : ℝ ↦ g (y + s • h)) t =
        iteratedFDeriv ℝ r g (y + t • h) (fun _ ↦ h)
  | 0, _, y, h, t => by simp [iteratedDeriv_zero]
  | r + 1, hg, y, h, t => by
      rw [iteratedDeriv_succ]
      have hfr : ContDiff ℝ r g :=
        hg.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ r)))
      have heq : iteratedDeriv r (fun s : ℝ ↦ g (y + s • h)) =
          fun s : ℝ ↦ iteratedFDeriv ℝ r g (y + s • h) (fun _ ↦ h) :=
        funext fun s ↦ iteratedDeriv_comp_add_smul r hfr y h s
      rw [heq]
      exact hg.contDiffAt.deriv_fderiv_add_smul

/-- Product rule for `taylorPoly` of two scalar $C^q$ functions. -/
public theorem taylorPoly_mul {q : ℕ} {f g : E → ℝ} (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g)
    (y h : E) :
    taylorPoly (fun z ↦ f z * g z) q y h =
      ∑ j ∈ Finset.range (q + 1),
        ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ h)) * taylorPoly g (q - j) y h := by
  have hterm : ∀ r ≤ q,
      (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r (fun z ↦ f z * g z) y (fun _ ↦ h) =
        ∑ j ∈ Finset.range (r + 1),
          ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ h)) *
          (((r - j) ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r - j) g y (fun _ ↦ h)) := fun r hr ↦ by
    have hfr : ContDiff ℝ r f :=
      hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr))
    have hgr : ContDiff ℝ r g :=
      hg.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr))
    have hline : ContDiff ℝ r (fun s : ℝ ↦ y + s • h) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_add_smul r (hfr.mul hgr) y h 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1, show (fun s : ℝ ↦ f (y + s • h) * g (y + s • h)) =
        (f ∘ fun s ↦ y + s • h) * (g ∘ fun s ↦ y + s • h) from rfl,
      iteratedDeriv_mul (hfr.comp hline).contDiffAt (hgr.comp hline).contDiffAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hf_j := iteratedDeriv_comp_add_smul j
      (hfr.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hjr))) y h 0
    have hg_rj := iteratedDeriv_comp_add_smul (r - j)
      (hgr.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.sub_le r j)))) y h 0
    simp only [zero_smul, add_zero] at hf_j hg_rj
    dsimp only [Function.comp_def]
    rw [hf_j, hg_rj]
    have hchoose : (r.choose j : ℝ) * (j ! : ℝ) * ((r - j) ! : ℝ) = (r ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
    have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hrj_ne : ((r - j) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : (r ! : ℝ)⁻¹ * (r.choose j : ℝ) = (j ! : ℝ)⁻¹ * ((r - j) ! : ℝ)⁻¹ := by
      field_simp [hr_ne, hj_ne, hrj_ne]
      linarith
    calc (r ! : ℝ)⁻¹ * ((r.choose j : ℝ) *
            iteratedFDeriv ℝ j f y (fun _ ↦ h) *
            iteratedFDeriv ℝ (r - j) g y (fun _ ↦ h))
        = ((r ! : ℝ)⁻¹ * (r.choose j : ℝ)) *
            iteratedFDeriv ℝ j f y (fun _ ↦ h) *
            iteratedFDeriv ℝ (r - j) g y (fun _ ↦ h) := by ring
      _ = ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ h)) *
            (((r - j) ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r - j) g y (fun _ ↦ h)) := by rw [hc]; ring
  rw [taylorPoly_def]
  rw [Finset.sum_congr rfl fun r hr ↦ hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  let A : ℕ → ℝ := fun j ↦ (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ h)
  let B : ℕ → ℝ := fun k ↦ (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k g y (fun _ ↦ h)
  change ∑ r ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (r + 1), A j * B (r - j) =
    ∑ j ∈ Finset.range (q + 1), A j * ∑ k ∈ Finset.range (q - j + 1), B k
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
      have := congrArg Sigma.snd h; simpa using this
    exact Sigma.ext (by omega) (by rw [h2])
  · simp only [Finset.mem_sigma, Finset.mem_range] at hs
    refine ⟨⟨s.1 + s.2, s.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext rfl (by simp)

/-- Product formula for the degree-$q$ Taylor polynomial of a finite product
$\prod_{i : \mathrm{Fin}\,m} g_i$. -/
public theorem taylorPoly_fin_prod :
    ∀ {m q : ℕ} {g : Fin m → E → ℝ}, (∀ i, ContDiff ℝ q (g i)) → ∀ (y h : E),
      taylorPoly (fun z ↦ ∏ i : Fin m, g i z) q y h =
        ∑ b ∈ boundedMultiIndices m q,
          ∏ i : Fin m, (((b i) ! : ℝ)⁻¹ * iteratedFDeriv ℝ (b i) (g i) y (fun _ ↦ h))
  | 0, q, _, _, y, h => by
      have h1 : boundedMultiIndices 0 q = {Fin.elim0} := by
        ext b; simp [Subsingleton.elim b Fin.elim0]
      rw [h1, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, taylorPoly_def,
        Finset.sum_eq_single 0]
      · simp [iteratedFDeriv_zero_apply]
      · intro r _ hr
        simp [iteratedFDeriv_const_of_ne hr]
      · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hm
  | m + 1, q, g, hg, y, h => by
      have hprod : (fun z ↦ ∏ i : Fin (m + 1), g i z) =
          fun z ↦ g 0 z * ∏ i : Fin m, g i.succ z := funext fun z ↦ Fin.prod_univ_succ _
      have htail_cd : ContDiff ℝ q (fun z ↦ ∏ i : Fin m, g i.succ z) := by
        have hstep : ∀ s : Finset (Fin m), ContDiff ℝ q (fun z ↦ ∏ i ∈ s, g i.succ z) := by
          intro s
          refine Finset.cons_induction ?_ (fun a s' ha ih ↦ ?_) s
          · simpa using (contDiff_const : ContDiff ℝ q (fun _ : E ↦ (1 : ℝ)))
          · have hpeq : (fun z ↦ ∏ i ∈ Finset.cons a s' ha, g i.succ z) =
                fun z ↦ g a.succ z * ∏ i ∈ s', g i.succ z :=
              funext fun z ↦ Finset.prod_cons ha
            rw [hpeq]; exact (hg a.succ).mul ih
        exact hstep Finset.univ
      rw [hprod, taylorPoly_mul (hg 0) htail_cd y h]
      have hih : ∀ j ∈ Finset.range (q + 1),
          taylorPoly (fun z ↦ ∏ i : Fin m, g i.succ z) (q - j) y h =
            ∑ b' ∈ boundedMultiIndices m (q - j),
              ∏ i : Fin m,
                (((b' i) ! : ℝ)⁻¹ * iteratedFDeriv ℝ (b' i) (g i.succ) y (fun _ ↦ h)) :=
        fun j _ ↦ taylorPoly_fin_prod (fun i ↦
          (hg i.succ).of_le
            (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.sub_le q j)))) y h
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hih j hj, Finset.mul_sum], Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun b hb ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range, mem_boundedMultiIndices] at hp ⊢
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
        have ht : p₁.2 = p₂.2 := funext fun i ↦ by simpa using congrFun h i.succ
        exact Sigma.ext h0 (by rw [ht])
      · rw [mem_boundedMultiIndices, Fin.sum_univ_succ] at hb
        refine ⟨⟨b 0, b ∘ Fin.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, mem_boundedMultiIndices,
            Function.comp_apply]; omega
        · funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      · rw [Fin.prod_univ_succ]; rfl

/-- Single-path Taylor remainder bound for $C^{q+1}$ functions with bounded $(q+1)$-th
derivative. -/
public theorem abs_taylorRem_le_of_bound {q : ℕ} {C : ℝ} {g : E → ℝ}
    (_hC : 0 ≤ C) (hg : ContDiff ℝ (q + 1) g)
    (hbound : ∀ z : E, ‖iteratedFDeriv ℝ (q + 1) g z‖ ≤ C) (y h : E) :
    |taylorRem g q y h| ≤ C * ‖h‖ ^ (q + 1) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := y) (y := h) (n := q)
    (fun _ _ ↦ hg.contDiffAt)
  have hrem : taylorRem g q y h =
      (q ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ q * iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h) := by
    rw [taylorRem_def, taylorPoly_def]
    simp only [smul_eq_mul] at hT
    linarith
  rw [hrem, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ q * iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h)| ≤
      C * ‖h‖ ^ (q + 1) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ‖h‖ ^ (q + 1))
      (f := fun t ↦ (1 - t) ^ q * iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h))
      (a := (0 : ℝ)) (b := 1) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) q)]
        have h1 : (1 - t) ^ q ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        have h2 : |iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h)| ≤ C * ‖h‖ ^ (q + 1) := by
          rw [← Real.norm_eq_abs]
          calc ‖iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h)‖
              ≤ ‖iteratedFDeriv ℝ (q + 1) g (y + t • h)‖ * ∏ _i : Fin (q + 1), ‖h‖ :=
                ContinuousMultilinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ (q + 1) g (y + t • h)‖ * ‖h‖ ^ (q + 1) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ C * ‖h‖ ^ (q + 1) :=
                mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (norm_nonneg h) _)
        calc (1 - t) ^ q * |iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h)|
            ≤ 1 * (C * ‖h‖ ^ (q + 1)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = C * ‖h‖ ^ (q + 1) := one_mul _
    simpa [Real.norm_eq_abs] using hnorm
  have hinv : ((q ! : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos q)
  calc (q ! : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
          (1 - t) ^ q * iteratedFDeriv ℝ (q + 1) g (y + t • h) (fun _ ↦ h)|
      ≤ 1 * (C * ‖h‖ ^ (q + 1)) := mul_le_mul hinv hint (abs_nonneg _) zero_le_one
    _ = C * ‖h‖ ^ (q + 1) := one_mul _

/-- Single-path Taylor remainder bound for $C^q$ functions with $\alpha$-Hölder $D^q g$. -/
public theorem abs_taylorRem_le_of_holder {q : ℕ} {α C : ℝ} {g : E → ℝ}
    (hα0 : 0 < α) (hC : 0 ≤ C) (hg : ContDiff ℝ q g)
    (hholder : ∀ z₁ z₂ : E, ‖iteratedFDeriv ℝ q g z₁ - iteratedFDeriv ℝ q g z₂‖ ≤
      C * ‖z₁ - z₂‖ ^ α) (y h : E) :
    |taylorRem g q y h| ≤ C * ‖h‖ ^ ((q : ℝ) + α) := by
  cases q with
  | zero =>
      simp only [taylorRem_def, taylorPoly_def, Finset.range_one,
        Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        iteratedFDeriv_zero_apply, Nat.cast_zero, zero_add]
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 g (y + h) - iteratedFDeriv ℝ 0 g y) Fin.elim0
      simp only [sub_apply, iteratedFDeriv_zero_apply,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs] at h1
      simpa only [add_sub_cancel_left] using h1.trans (hholder (y + h) y)
  | succ m =>
      have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := y) (y := h) (n := m)
        (fun _ _ ↦ hg.contDiffAt)
      have hint_pow : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ m) (d := 1)
          (a := (0 : ℝ)) (b := 1)
        simp only [sub_self, sub_zero] at hcomp
        rw [hcomp]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ u ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (f' := fun u : ℝ ↦ u ^ m)
          (a := (0 : ℝ)) (b := 1)
          (fun u _ ↦ by
            have hd := (hasDerivAt_pow (m + 1) u).div_const ((m + 1 : ℕ) : ℝ)
            convert hd using 1
            simp only [Nat.add_sub_cancel]
            field_simp [hm1_ne])
          ((continuous_pow m).intervalIntegrable 0 1)
        rw [hftc, one_pow, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero, one_div]
      have hconst_int : (((m + 1) ! : ℝ)⁻¹) * iteratedFDeriv ℝ (m + 1) g y (fun _ ↦ h) =
          (m ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g y (fun _ ↦ h) := by
        rw [intervalIntegral.integral_mul_const, hint_pow, Nat.factorial_succ, Nat.cast_mul,
          mul_inv]
        ring
      have hcont_d : Continuous (fun t : ℝ ↦
          (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g (y + t • h) (fun _ ↦ h)) := by
        have h1 : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ (m + 1) g (y + t • h)) :=
          (hg.continuous_iteratedFDeriv le_rfl).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) ℝ (fun _ ↦ h)
        exact ((continuous_const.sub continuous_id).pow m).mul (ev.continuous.comp h1)
      have hcont_c : Continuous (fun t : ℝ ↦
          (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g y (fun _ ↦ h)) :=
        ((continuous_const.sub continuous_id).pow m).mul continuous_const
      have hrem : taylorRem g (m + 1) y h =
          (m ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m *
              (iteratedFDeriv ℝ (m + 1) g (y + t • h) - iteratedFDeriv ℝ (m + 1) g y)
                (fun _ ↦ h) := by
        rw [taylorRem_def, taylorPoly_def, Finset.sum_range_succ]
        simp only [smul_eq_mul] at hT
        have hsub_eq : g (y + h) -
            ((∑ r ∈ Finset.range (m + 1), (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r g y (fun _ ↦ h)) +
             (((m + 1) ! : ℝ)⁻¹) * iteratedFDeriv ℝ (m + 1) g y (fun _ ↦ h)) =
            (m ! : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1,
              (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g (y + t • h) (fun _ ↦ h)) -
            (m ! : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1,
              (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g y (fun _ ↦ h)) := by
          linarith [hT, hconst_int]
        rw [hsub_eq, ← mul_sub,
          ← intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1)
            (hcont_c.intervalIntegrable 0 1)]
        congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp [mul_sub]
      rw [hrem, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hpow_eq : ‖h‖ ^ ((m + 1 : ℕ) : ℝ) * ‖h‖ ^ α = ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := by
        rcases (norm_nonneg h).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
            Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
        · exact (Real.rpow_add hpos _ _).symm
      have hint : |∫ t in (0 : ℝ)..1,
          (1 - t) ^ m *
            (iteratedFDeriv ℝ (m + 1) g (y + t • h) - iteratedFDeriv ℝ (m + 1) g y)
              (fun _ ↦ h)| ≤ C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α))
          (f := fun t ↦ (1 - t) ^ m *
            (iteratedFDeriv ℝ (m + 1) g (y + t • h) - iteratedFDeriv ℝ (m + 1) g y) (fun _ ↦ h))
          (a := (0 : ℝ)) (b := 1) fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) m)]
            have h1 : (1 - t) ^ m ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
            have hth : ‖(y + t • h) - y‖ ≤ ‖h‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
              exact mul_le_of_le_one_left (norm_nonneg h) ht.2
            have h2 : |(iteratedFDeriv ℝ (m + 1) g (y + t • h) -
                iteratedFDeriv ℝ (m + 1) g y) (fun _ ↦ h)| ≤
                C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := by
              rw [← Real.norm_eq_abs]
              calc ‖(iteratedFDeriv ℝ (m + 1) g (y + t • h) -
                      iteratedFDeriv ℝ (m + 1) g y) (fun _ ↦ h)‖
                  ≤ ‖iteratedFDeriv ℝ (m + 1) g (y + t • h) -
                      iteratedFDeriv ℝ (m + 1) g y‖ * ∏ _i : Fin (m + 1), ‖h‖ :=
                    ContinuousMultilinearMap.le_opNorm _ _
                _ ≤ (C * ‖(y + t • h) - y‖ ^ α) * ‖h‖ ^ (m + 1) := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                    exact mul_le_mul_of_nonneg_right (hholder _ _) (pow_nonneg (norm_nonneg h) _)
                _ ≤ (C * ‖h‖ ^ α) * ‖h‖ ^ (m + 1) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow (norm_nonneg _) hth hα0.le) hC)
                      (pow_nonneg (norm_nonneg h) _)
                _ = C * (‖h‖ ^ ((m + 1 : ℕ) : ℝ) * ‖h‖ ^ α) := by rw [Real.rpow_natCast]; ring
                _ = C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := by rw [hpow_eq]
            calc (1 - t) ^ m * |(iteratedFDeriv ℝ (m + 1) g (y + t • h) -
                    iteratedFDeriv ℝ (m + 1) g y) (fun _ ↦ h)|
                ≤ 1 * (C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := one_mul _
        simpa [Real.norm_eq_abs] using hnorm
      have hinv : ((m ! : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos m)
      calc (m ! : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
              (1 - t) ^ m *
                (iteratedFDeriv ℝ (m + 1) g (y + t • h) - iteratedFDeriv ℝ (m + 1) g y)
                  (fun _ ↦ h)|
          ≤ 1 * (C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α)) :=
            mul_le_mul hinv hint (abs_nonneg _) zero_le_one
        _ = C * ‖h‖ ^ (((m + 1 : ℕ) : ℝ) + α) := one_mul _

/-- Product rule for differentiating $\tau \mapsto T(\tau)(v(\tau), \dots, v(\tau))$ when
$T : \mathbb{R} \to \mathcal{L}^r(E, F)$ is differentiable. -/
private theorem hasDerivAt_multilinear_diag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (r : ℕ) (T : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) F)
      (T' : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) F)
      (v : ℝ → E) (v' : E) (τ : ℝ),
      HasDerivAt T T' τ → HasDerivAt v v' τ →
      HasDerivAt (fun s ↦ T s (fun _ ↦ v s))
        (T' (fun _ ↦ v τ) + ∑ j : Fin r, T τ (Function.update (fun _ ↦ v τ) j v')) τ
  | 0, T, T', v, v', τ, hT, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F →L[ℝ] F :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) F Fin.elim0
      have heq : (fun s ↦ T s (fun _ ↦ v s)) = fun s ↦ ev (T s) := funext fun s ↦ by
        dsimp only [ev, ContinuousMultilinearMap.apply_apply]; congr 1
        funext i; exact Fin.elim0 i
      rw [heq]
      convert ev.hasFDerivAt.comp_hasDerivAt τ hT using 1
      · rfl
      · change T' (fun _ ↦ v τ) = T' Fin.elim0
        congr 1; funext i; exact Fin.elim0 i
  | r + 1, T, T', v, v', τ, hT, hv => by
      let eCurr := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) ↦ E) F
      let curr := eCurr.toContinuousLinearEquiv.toContinuousLinearMap
      have hTc : HasDerivAt (fun s ↦ curr (T s)) (curr T') τ :=
        curr.hasFDerivAt.comp_hasDerivAt τ hT
      have hS : HasDerivAt (fun s ↦ curr (T s) (v s)) (curr T' (v τ) + curr (T τ) v') τ :=
        hTc.clm_apply hv
      have hih := hasDerivAt_multilinear_diag r (fun s ↦ curr (T s) (v s))
        (curr T' (v τ) + curr (T τ) v') v v' τ hS hv
      have heq : (fun s ↦ T s (fun _ ↦ v s)) = fun s ↦ curr (T s) (v s) (fun _ ↦ v s) :=
        funext fun s ↦ by
          dsimp only [curr, eCurr]
          rw [ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            continuousMultilinearCurryLeftEquiv_apply]
          congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [heq]
      convert hih using 1
      rw [Fin.sum_univ_succ, add_apply]
      have h1 : curr T' (v τ) (fun _ ↦ v τ) = T' (fun _ ↦ v τ) := by
        dsimp only [curr, eCurr]
        rw [ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          continuousMultilinearCurryLeftEquiv_apply]
        congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      have h2 : curr (T τ) v' (fun _ ↦ v τ) = T τ (Function.update (fun _ ↦ v τ) 0 v') := by
        dsimp only [curr, eCurr]
        rw [ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          continuousMultilinearCurryLeftEquiv_apply]
        congr 1; funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      have h3 : ∀ j : Fin r,
          curr (T τ) (v τ) (Function.update (fun _ ↦ v τ) j v') =
            T τ (Function.update (fun _ ↦ v τ) j.succ v') := fun j ↦ by
        dsimp only [curr, eCurr]
        rw [ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          continuousMultilinearCurryLeftEquiv_apply]
        congr 1; funext i
        refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun i' ↦ ?_) i
        by_cases hij : i' = j
        · subst hij; simp
        · simp [hij, Fin.succ_inj.ne.mpr hij]
      rw [h1, h2, Finset.sum_congr rfl fun j _ ↦ h3 j, add_assoc]

/-- **Two-path linear interpolation bound for multivariate Taylor remainders**:
if $g \in C^{q+1}$ with $\|D^{q+1} g\| \le C$ and $D^{q+1} g$ $\alpha$-Hölder with constant $C$,
then $R_q(g; a_1, b_1 - a_1) - R_q(g; a_2, b_2 - a_2)$ is linear in $\|a_1 - a_2\|$ (times
$M_h^{q + \alpha}$) and $\|(b_1 - a_1) - (b_2 - a_2)\|$ (times $M_h^q$). -/
public theorem abs_taylorRem_sub_le {q : ℕ} {α C : ℝ} {g : E → ℝ}
    (hα0 : 0 < α) (hC : 0 ≤ C) (hg : ContDiff ℝ (q + 1) g)
    (hbound : ∀ z : E, ‖iteratedFDeriv ℝ (q + 1) g z‖ ≤ C)
    (hholder : ∀ z₁ z₂ : E, ‖iteratedFDeriv ℝ (q + 1) g z₁ - iteratedFDeriv ℝ (q + 1) g z₂‖ ≤
      C * ‖z₁ - z₂‖ ^ α) (a₁ b₁ a₂ b₂ : E) :
    |taylorRem g q a₁ (b₁ - a₁) - taylorRem g q a₂ (b₂ - a₂)| ≤
      C * ‖a₁ - a₂‖ * (max ‖b₁ - a₁‖ ‖b₂ - a₂‖) ^ ((q : ℝ) + α) +
      C * ‖(b₁ - a₁) - (b₂ - a₂)‖ * (max ‖b₁ - a₁‖ ‖b₂ - a₂‖) ^ q := by
  let hs : E := a₁ - a₂
  let hd : E := (b₁ - a₁) - (b₂ - a₂)
  let Ws : ℝ → E := fun τ ↦ a₂ + τ • hs
  let Wh : ℝ → E := fun τ ↦ (b₂ - a₂) + τ • hd
  let Wu : ℝ → E := fun τ ↦ Ws τ + Wh τ
  let Φ : ℝ → ℝ := fun τ ↦ taylorRem g q (Ws τ) (Wh τ)
  let Mh : ℝ := max ‖b₁ - a₁‖ ‖b₂ - a₂‖
  have hMh : 0 ≤ Mh := le_trans (norm_nonneg _) (le_max_left _ _)
  have hΦ1 : Φ 1 = taylorRem g q a₁ (b₁ - a₁) := by
    dsimp only [Φ, Ws, Wh, hs, hd]; simp [add_sub_cancel]
  have hΦ0 : Φ 0 = taylorRem g q a₂ (b₂ - a₂) := by
    dsimp only [Φ, Ws, Wh]; simp
  have hWs_deriv : ∀ τ, HasDerivAt Ws hs τ := fun τ ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const hs).const_add a₂
  have hWh_deriv : ∀ τ, HasDerivAt Wh hd τ := fun τ ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const hd).const_add (b₂ - a₂)
  have hWu_deriv : ∀ τ, HasDerivAt Wu (hs + hd) τ := fun τ ↦ (hWs_deriv τ).add (hWh_deriv τ)
  let Φ' : ℝ → ℝ := fun τ ↦
    taylorRem (fun z ↦ fderiv ℝ g z hs) q (Ws τ) (Wh τ) +
      (if q = 0 then fderiv ℝ g (Wu τ) hd
       else taylorRem (fun z ↦ fderiv ℝ g z hd) (q - 1) (Ws τ) (Wh τ))
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (Φ' τ) τ := fun τ ↦ by
    have hgu : HasDerivAt (fun s ↦ g (Wu s)) (fderiv ℝ g (Wu τ) (hs + hd)) τ :=
      (hg.differentiable (by simp) (Wu τ)).hasFDerivAt.comp_hasDerivAt τ (hWu_deriv τ)
    let dTerm : ℕ → ℝ := fun r ↦ match r with
      | 0 => 0
      | m + 1 => (m ! : ℝ)⁻¹ * iteratedFDeriv ℝ (m + 1) g (Ws τ) (Fin.cons hd (fun _ ↦ Wh τ))
    have hterm_deriv : ∀ r ∈ Finset.range (q + 1),
        HasDerivAt (fun s ↦ (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r g (Ws s) (fun _ ↦ Wh s))
          ((r ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) g (Ws τ) (Fin.cons hs (fun _ ↦ Wh τ)) +
           dTerm r) τ := fun r hr ↦ by
      have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hgr1 : ContDiff ℝ (r + 1) g := hg.of_le (by norm_cast; omega)
      have hT : HasDerivAt (fun s ↦ iteratedFDeriv ℝ r g (Ws s))
          (fderiv ℝ (iteratedFDeriv ℝ r g) (Ws τ) hs) τ :=
        (hgr1.contDiffAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self r)).hasFDerivAt.comp_hasDerivAt τ (hWs_deriv τ)
      have hdiag := hasDerivAt_multilinear_diag r (fun s ↦ iteratedFDeriv ℝ r g (Ws s))
        (fderiv ℝ (iteratedFDeriv ℝ r g) (Ws τ) hs) Wh hd τ hT (hWh_deriv τ)
      have hmul := hdiag.const_mul (r ! : ℝ)⁻¹
      convert hmul using 1
      have h1 : fderiv ℝ (iteratedFDeriv ℝ r g) (Ws τ) hs (fun _ ↦ Wh τ) =
          iteratedFDeriv ℝ (r + 1) g (Ws τ) (Fin.cons hs (fun _ ↦ Wh τ)) := by
        rw [iteratedFDeriv_succ_apply_left]; rfl
      rw [h1, mul_add]
      congr 1
      cases r with
      | zero => simp [dTerm]
      | succ m =>
          have hgr : ContDiff ℝ (m + 1) g := hg.of_le (by norm_cast; omega)
          have hsymm : ∀ j : Fin (m + 1),
              iteratedFDeriv ℝ (m + 1) g (Ws τ) (Function.update (fun _ ↦ Wh τ) j hd) =
                iteratedFDeriv ℝ (m + 1) g (Ws τ) (Fin.cons hd (fun _ ↦ Wh τ)) := fun j ↦ by
            have hcomp : Function.update (fun _ : Fin (m + 1) ↦ Wh τ) j hd =
                (Fin.cons hd (fun _ : Fin m ↦ Wh τ)) ∘ Equiv.swap 0 j := by
              funext i
              by_cases hij : i = j
              · subst hij; simp [Equiv.swap_apply_right]
              · by_cases hi0 : i = 0
                · subst hi0
                  have h0j : (0 : Fin (m + 1)) ≠ j := hij
                  rw [Function.update_of_ne h0j, Function.comp_apply, Equiv.swap_apply_left]
                  have hj_ne0 : j ≠ 0 := h0j.symm
                  rcases Fin.exists_succ_eq.mpr hj_ne0 with ⟨j', rfl⟩
                  simp
                · rw [Function.update_of_ne hij, Function.comp_apply,
                    Equiv.swap_apply_of_ne_of_ne hi0 hij]
                  rcases Fin.exists_succ_eq.mpr hi0 with ⟨i', rfl⟩
                  simp
            rw [hcomp, iteratedFDeriv_comp_perm hgr (Ws τ) (Equiv.swap 0 j)]
          rw [Finset.sum_congr rfl fun j _ ↦ hsymm j, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp only [dTerm]
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          field_simp [hm1]
    have hpoly : HasDerivAt (fun s ↦ taylorPoly g q (Ws s) (Wh s))
        (∑ r ∈ Finset.range (q + 1),
          ((r ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) g (Ws τ) (Fin.cons hs (fun _ ↦ Wh τ)) +
           dTerm r)) τ := by
      convert HasDerivAt.sum hterm_deriv using 1
      funext s; simp [taylorPoly_def]
    have hsub : HasDerivAt Φ
        (fderiv ℝ g (Wu τ) (hs + hd) -
          ∑ r ∈ Finset.range (q + 1),
            ((r ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) g (Ws τ) (Fin.cons hs (fun _ ↦ Wh τ)) +
             dTerm r)) τ := by
      convert hgu.sub hpoly using 1
      funext s; rfl
    convert hsub using 1
    rw [map_add, Finset.sum_add_distrib]
    have hs_eq : ∑ r ∈ Finset.range (q + 1),
        (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) g (Ws τ) (Fin.cons hs (fun _ ↦ Wh τ)) =
        taylorPoly (fun z ↦ fderiv ℝ g z hs) q (Ws τ) (Wh τ) := by
      rw [taylorPoly_def]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hgr1 : ContDiff ℝ (r + 1) g :=
        hg.of_le (by norm_cast; have := Finset.mem_range.mp hr; omega)
      rw [iteratedFDeriv_fderiv_apply hgr1 hs (Ws τ)]
    rw [hs_eq]
    dsimp only [Φ']
    cases q with
    | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte, add_zero,
          taylorRem_def, dTerm]
        ring
    | succ q' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hd_eq : ∑ r ∈ Finset.range (q' + 2), dTerm r =
            taylorPoly (fun z ↦ fderiv ℝ g z hd) q' (Ws τ) (Wh τ) := by
          rw [Finset.sum_range_succ']
          simp only [dTerm, add_zero, taylorPoly_def]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hgr1 : ContDiff ℝ (r + 1) g :=
            hg.of_le (by norm_cast; have := Finset.mem_range.mp hr; omega)
          rw [iteratedFDeriv_fderiv_apply hgr1 hd (Ws τ)]
        rw [hd_eq, taylorRem_def, taylorRem_def]
        ring
  have hΦ'_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖Φ' τ‖ ≤ C * ‖hs‖ * Mh ^ ((q : ℝ) + α) + C * ‖hd‖ * Mh ^ q := fun τ hτ ↦ by
    have hWh_le : ‖Wh τ‖ ≤ Mh := by
      have hconv : Wh τ = (1 - τ) • (b₂ - a₂) + τ • (b₁ - a₁) := by
        dsimp only [Wh, hd]; module
      rw [hconv]
      calc ‖(1 - τ) • (b₂ - a₂) + τ • (b₁ - a₁)‖
          ≤ ‖(1 - τ) • (b₂ - a₂)‖ + ‖τ • (b₁ - a₁)‖ := norm_add_le _ _
        _ = (1 - τ) * ‖b₂ - a₂‖ + τ * ‖b₁ - a₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1]
        _ ≤ (1 - τ) * Mh + τ * Mh :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hτ.2]))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.1)
        _ = Mh := by ring
    have hgs_cd : ContDiff ℝ q (fun z ↦ fderiv ℝ g z hs) :=
      (ContinuousLinearMap.apply ℝ ℝ hs).contDiff.comp (hg.fderiv_right (m := q) (by norm_cast))
    have hgs_hol : ∀ z₁ z₂,
        ‖iteratedFDeriv ℝ q (fun z ↦ fderiv ℝ g z hs) z₁ -
          iteratedFDeriv ℝ q (fun z ↦ fderiv ℝ g z hs) z₂‖ ≤ (C * ‖hs‖) * ‖z₁ - z₂‖ ^ α :=
      fun z₁ z₂ ↦ by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
        rw [sub_apply, iteratedFDeriv_fderiv_apply hg hs z₁ m,
          iteratedFDeriv_fderiv_apply hg hs z₂ m, ← sub_apply]
        let vm : Fin (q + 1) → E := Fin.cons hs m
        calc ‖(iteratedFDeriv ℝ (q + 1) g z₁ - iteratedFDeriv ℝ (q + 1) g z₂) vm‖
            ≤ ‖iteratedFDeriv ℝ (q + 1) g z₁ - iteratedFDeriv ℝ (q + 1) g z₂‖ *
                ∏ i : Fin (q + 1), ‖vm i‖ :=
              ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ (q + 1) g z₁ - iteratedFDeriv ℝ (q + 1) g z₂) vm
          _ = ‖iteratedFDeriv ℝ (q + 1) g z₁ - iteratedFDeriv ℝ (q + 1) g z₂‖ *
                (‖hs‖ * ∏ i : Fin q, ‖m i‖) := by rw [Fin.prod_univ_succ]; simp [vm]
          _ ≤ (C * ‖z₁ - z₂‖ ^ α) * (‖hs‖ * ∏ i : Fin q, ‖m i‖) :=
              mul_le_mul_of_nonneg_right (hholder z₁ z₂) (by positivity)
          _ = C * ‖hs‖ * ‖z₁ - z₂‖ ^ α * ∏ i : Fin q, ‖m i‖ := by ring
    have h1 : |taylorRem (fun z ↦ fderiv ℝ g z hs) q (Ws τ) (Wh τ)| ≤
        C * ‖hs‖ * Mh ^ ((q : ℝ) + α) :=
      (abs_taylorRem_le_of_holder hα0 (mul_nonneg hC (norm_nonneg hs)) hgs_cd hgs_hol
        (Ws τ) (Wh τ)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hWh_le (by positivity)) (by positivity))
    have h2 : |if q = 0 then fderiv ℝ g (Wu τ) hd
          else taylorRem (fun z ↦ fderiv ℝ g z hd) (q - 1) (Ws τ) (Wh τ)| ≤
        C * ‖hd‖ * Mh ^ q := by
      cases q with
      | zero =>
          simp only [↓reduceIte, pow_zero, mul_one, ← Real.norm_eq_abs]
          have hbd1 : ‖fderiv ℝ g (Wu τ)‖ ≤ C := by
            have h0 := hbound (Wu τ)
            rw [show (0 : ℕ) + 1 = 1 from rfl, norm_iteratedFDeriv_one] at h0
            exact h0
          exact (ContinuousLinearMap.le_opNorm _ hd).trans
            (mul_le_mul_of_nonneg_right hbd1 (norm_nonneg hd))
      | succ q' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hgd_cd : ContDiff ℝ (q' + 1) (fun z ↦ fderiv ℝ g z hd) :=
            (ContinuousLinearMap.apply ℝ ℝ hd).contDiff.comp
              (hg.fderiv_right (m := q' + 1) (by norm_cast))
          have hgd_bd : ∀ z, ‖iteratedFDeriv ℝ (q' + 1) (fun y ↦ fderiv ℝ g y hd) z‖ ≤
              C * ‖hd‖ := fun z ↦ by
            refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
            rw [iteratedFDeriv_fderiv_apply hg hd z m]
            let vm : Fin (q' + 1 + 1) → E := Fin.cons hd m
            calc ‖iteratedFDeriv ℝ (q' + 1 + 1) g z vm‖
                ≤ ‖iteratedFDeriv ℝ (q' + 1 + 1) g z‖ *
                    ∏ i : Fin (q' + 1 + 1), ‖vm i‖ :=
                  ContinuousMultilinearMap.le_opNorm
                    (iteratedFDeriv ℝ (q' + 1 + 1) g z) vm
              _ = ‖iteratedFDeriv ℝ (q' + 1 + 1) g z‖ * (‖hd‖ * ∏ i : Fin (q' + 1), ‖m i‖) := by
                  rw [Fin.prod_univ_succ]; simp [vm]
              _ ≤ C * (‖hd‖ * ∏ i : Fin (q' + 1), ‖m i‖) :=
                  mul_le_mul_of_nonneg_right (hbound z) (by positivity)
              _ = C * ‖hd‖ * ∏ i : Fin (q' + 1), ‖m i‖ := by ring
          exact (abs_taylorRem_le_of_bound (mul_nonneg hC (norm_nonneg hd)) hgd_cd hgd_bd
            (Ws τ) (Wh τ)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWh_le _) (by positivity))
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ ↦ (hΦ_deriv τ).hasDerivWithinAt) hΦ'_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [hΦ1, hΦ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

end TaylorRemainders

end ProbabilityTheory
