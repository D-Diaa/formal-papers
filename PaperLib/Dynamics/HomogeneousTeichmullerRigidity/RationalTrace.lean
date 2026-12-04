module

public import PaperLib.Analysis.Spectral.TransferCocycle.Convexity
public import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodicJensen
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rational-Frequency Trace Periodicity, Jensen Convexity, and Uniform Upper Bounds

This module develops the rational-frequency trace machinery needed for Avila's quantization
of acceleration:

1. **Periodicity & Integer Right-Slope**: for coprime `p : ℤ`, `q : ℕ` (`0 < q`), the trace
   $T_{p,q}(z) = \mathrm{tr}(A_q(p/q, z))$ is $1/q$-periodic and holomorphic on $S_{\delta_0}$.
   Whenever $T_{p,q} \not\equiv 0$, its normalized logarithmic average
   $\Phi_{p,q}(y) = \frac{1}{q} \int_0^1 \log |T_{p,q}(x + i y)|\, dx$ is convex on
   $(-\delta_0, \delta_0)$ with integer right-slope at every $y \in (-\delta_0, \delta_0)$.
2. **Uniform Riemann-Sum Upper Bound**: on any compact vertical interval $[y_1, y_2] \subset
   (-\delta_0, \delta_0)$, for sufficiently large coprime $q$ with $p/q$ sufficiently close to
   $\alpha$, both $\frac{1}{q}\log \|A_q(p/q, x+iy)\|$ and $\frac{1}{q}\log |T_{p,q}(x+iy)|$
   are bounded above by $L(\alpha, A_y) + \eta$ uniformly in $(x, y) \in \mathbb{R} \times
   [y_1, y_2]$.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Real
open scoped Topology Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Rational Trace Periodicity, Convexity, and Integer Right-Slope -/

section RationalTrace

/-- Rational-frequency trace $T_{p,q}(z) = \mathrm{tr}(A_q(p/q, z))$. -/
noncomputable def rationalTrace (A : ℂ → SL2ℂ) (p : ℤ) (q : ℕ) (z : ℂ) : ℂ :=
  (TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q z : Mat2ℂ).trace

/-- Normalized horizontal logarithmic average
$\Phi_{p,q}(y) = \frac{1}{q} \int_0^1 \log |T_{p,q}(x + i y)|\, dx$. -/
noncomputable def rationalTraceAvg (A : ℂ → SL2ℂ) (p : ℤ) (q : ℕ) (y : ℝ) : ℝ :=
  (q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
    Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖

theorem rationalTraceAvg_def (A : ℂ → SL2ℂ) (p : ℤ) (q : ℕ) (y : ℝ) :
    rationalTraceAvg A p q y =
      (q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
        Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ := rfl

/-- Integer-translation invariance of an analytic $1$-periodic cocycle on $S_{\delta_0}$. -/
theorem periodic_add_int_cocycle {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (k : ℤ) :
    ∀ z ∈ TransferCocycle.horizontalStrip δ₀, A (z + (k : ℂ)) = A z := by
  induction k using Int.induction_on with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hmem : z + ((n : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
      simpa [TransferCocycle.mem_horizontalStrip] using hz
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 by push_cast; ring,
      hA.2.2 _ hmem, ih z hz]
  | pred n ih =>
    intro z hz
    have hmem : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
      simpa [TransferCocycle.mem_horizontalStrip] using hz
    have h1 := hA.2.2 _ hmem
    have hrew : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(n : ℤ) : ℤ) : ℂ) := by
      push_cast; ring
    rw [hrew] at h1
    exact h1.symm.trans (ih z hz)

/-- Integer-translation invariance of complexified cocycle iterates on $S_{\delta_0}$. -/
theorem periodic_add_int_complexIterate {δ₀ β : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (n : ℕ) (k : ℤ) :
    ∀ z ∈ TransferCocycle.horizontalStrip δ₀,
      TransferCocycle.complexIterate β A n (z + (k : ℂ)) =
        TransferCocycle.complexIterate β A n z := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro z hz
    rw [TransferCocycle.complexIterate_succ, TransferCocycle.complexIterate_succ, ih z hz,
      show z + (k : ℂ) + (n : ℂ) * (β : ℂ) = (z + (n : ℂ) * (β : ℂ)) + (k : ℂ) by ring,
      periodic_add_int_cocycle hA k _ (by simpa [TransferCocycle.mem_horizontalStrip] using hz)]

/-- Holomorphy of the rational-frequency trace $T_{p,q}$ on $S_{\delta_0}$. -/
theorem rationalTrace_differentiableOn {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (p : ℤ) (q : ℕ) :
    DifferentiableOn ℂ (rationalTrace A p q) (TransferCocycle.horizontalStrip δ₀) := by
  have hdiff := TransferCocycle.differentiableOn_complexIterate (α := (p : ℝ) / (q : ℝ)) hA q
  have h00 := TransferCocycle.differentiableOn_matrix_entry hdiff 0 0
  have h11 := TransferCocycle.differentiableOn_matrix_entry hdiff 1 1
  have heq : rationalTrace A p q =
      (fun z ↦ (TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q z : Mat2ℂ) 0 0) +
      (fun z ↦ (TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q z : Mat2ℂ) 1 1) := by
    ext z; simp [rationalTrace, Matrix.trace_fin_two]
  rw [heq]
  exact h00.add h11

private lemma rationalTrace_shift_rat {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ} (hq : 0 < q)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip δ₀) :
    rationalTrace A p q (z + (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) = rationalTrace A p q z := by
  set β : ℝ := (p : ℝ) / (q : ℝ)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqβ : (q : ℂ) * (β : ℂ) = (p : ℂ) := by
    dsimp [β]; push_cast; field_simp
  have h1 : TransferCocycle.complexIterate β A (q + 1) z =
      A z * TransferCocycle.complexIterate β A q z := by
    rw [TransferCocycle.complexIterate_succ, hqβ, periodic_add_int_cocycle hA p z hz]
  have h2 : TransferCocycle.complexIterate β A (q + 1) z =
      TransferCocycle.complexIterate β A q (z + (β : ℂ)) * A z := by
    simpa [TransferCocycle.complexIterate_one] using
      TransferCocycle.complexIterate_add β A q 1 z
  have hconj : (TransferCocycle.complexIterate β A q (z + (β : ℂ)) : Mat2ℂ) =
      (A z : Mat2ℂ) * (TransferCocycle.complexIterate β A q z : Mat2ℂ) *
        (((A z)⁻¹ : SL2ℂ) : Mat2ℂ) := by
    have hmul : TransferCocycle.complexIterate β A q (z + (β : ℂ)) =
        A z * TransferCocycle.complexIterate β A q z * (A z)⁻¹ := by
      have heq := h2.symm.trans h1
      calc TransferCocycle.complexIterate β A q (z + (β : ℂ))
          = (TransferCocycle.complexIterate β A q (z + (β : ℂ)) * A z) * (A z)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = A z * TransferCocycle.complexIterate β A q z * (A z)⁻¹ := by rw [heq]
    rw [hmul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  dsimp only [rationalTrace]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma rationalTrace_shift_int_mul_rat {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∀ z ∈ TransferCocycle.horizontalStrip δ₀,
      rationalTrace A p q (z + (a : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
        rationalTrace A p q z := by
  induction a using Int.induction_on with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hmem : z + ((n : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ∈
        TransferCocycle.horizontalStrip δ₀ := by
      have : ((((n : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ)) =
          ((n : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [← this]
      exact TransferCocycle.add_ofReal_mem_horizontalStrip hz _
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        (z + ((n : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) + (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
      rationalTrace_shift_rat hA hq hmem, ih z hz]
  | pred n ih =>
    intro z hz
    have hmem : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ∈
        TransferCocycle.horizontalStrip δ₀ := by
      have : (((((-(n : ℤ) - 1 : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ)) =
          ((-(n : ℤ) - 1 : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [← this]
      exact TransferCocycle.add_ofReal_mem_horizontalStrip hz _
    have h1 := rationalTrace_shift_rat (p := p) hA hq hmem
    have hrew : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) +
        (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        z + ((-(n : ℤ) : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew] at h1
    exact h1.symm.trans (ih z hz)

/-- $1/q$-periodicity of the rational-frequency trace $T_{p,q}$ on $S_{\delta_0}$ when
$\gcd(|p|, q) = 1$. -/
theorem rationalTrace_periodic_inv_q {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    ∀ z ∈ TransferCocycle.horizontalStrip δ₀,
      rationalTrace A p q (z + (1 : ℂ) / (q : ℂ)) = rationalTrace A p q z := by
  intro z hz
  have hgcd : Int.gcd p (q : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have hbez : (1 : ℤ) = p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab p (q : ℤ)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hbezC : (1 : ℂ) / (q : ℂ) =
      (Int.gcdB p (q : ℤ) : ℂ) +
        (Int.gcdA p (q : ℤ) : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
    have hC : (1 : ℂ) =
        (p : ℂ) * (Int.gcdA p (q : ℤ) : ℂ) + (q : ℂ) * (Int.gcdB p (q : ℤ) : ℂ) := by
      exact_mod_cast hbez
    push_cast
    field_simp
    linear_combination hC
  have hz_b : z + (Int.gcdB p (q : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
    simpa [TransferCocycle.mem_horizontalStrip] using hz
  rw [hbezC, ← add_assoc, rationalTrace_shift_int_mul_rat hA hq (Int.gcdA p (q : ℤ)) _ hz_b]
  dsimp only [rationalTrace]
  rw [periodic_add_int_complexIterate hA q (Int.gcdB p (q : ℤ)) z hz]

/-- Integral of a $T$-periodic function over $[0, mT]$ equals $m$ times its integral
over $[0, T]$. -/
theorem integral_periodic_nat_mul {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic φ T) (hint : IntervalIntegrable φ volume 0 T) (m : ℕ) :
    (∫ x in (0 : ℝ)..((m : ℝ) * T), φ x) = (m : ℝ) * ∫ x in (0 : ℝ)..T, φ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : IntervalIntegrable φ volume 0 ((m : ℝ) * T) :=
      hper.intervalIntegrable₀ hT.ne' hint 0 ((m : ℝ) * T)
    have h2 : IntervalIntegrable φ volume ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T) :=
      hper.intervalIntegrable₀ hT.ne' hint _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih]
    have hshift : (∫ x in ((m : ℝ) * T)..(((m + 1 : ℕ) : ℝ) * T), φ x) =
        ∫ x in (0 : ℝ)..T, φ x := by
      rw [show ((m + 1 : ℕ) : ℝ) * T = (m : ℝ) * T + T by push_cast; ring]
      simpa [zero_add] using hper.intervalIntegral_add_eq ((m : ℝ) * T) 0
    rw [hshift]; push_cast; ring

/-- Holomorphy and $1$-periodicity of the rescaled trace $w \mapsto T_{p,q}(w/q)$ on
$S_{q\delta_0}$. -/
theorem rescaled_trace_props {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    let g : ℂ → ℂ := fun w ↦ rationalTrace A p q (w / (q : ℂ))
    DifferentiableOn ℂ g (TransferCocycle.horizontalStrip ((q : ℝ) * δ₀)) ∧
      (∀ w ∈ TransferCocycle.horizontalStrip ((q : ℝ) * δ₀), g (w + 1) = g w) := by
  intro g
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmap : ∀ w ∈ TransferCocycle.horizontalStrip ((q : ℝ) * δ₀),
      w / (q : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
    intro w hw
    rw [TransferCocycle.mem_horizontalStrip] at hw ⊢
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, abs_div, abs_of_pos hq_pos]
    exact (div_lt_iff₀ hq_pos).mpr (by linarith)
  have hdiv : DifferentiableOn ℂ (fun w : ℂ ↦ w / (q : ℂ))
      (TransferCocycle.horizontalStrip ((q : ℝ) * δ₀)) := by
    have : (fun w : ℂ ↦ w / (q : ℂ)) = fun w : ℂ ↦ w * (q : ℂ)⁻¹ := by
      ext w; rw [div_eq_mul_inv]
    rw [this]
    exact differentiableOn_id.mul_const (q : ℂ)⁻¹
  refine ⟨(rationalTrace_differentiableOn hA p q).comp hdiv hmap, fun w hw ↦ ?_⟩
  dsimp only [g]
  rw [add_div, rationalTrace_periodic_inv_q hA hq hcop _ (hmap w hw)]

/-- Horizontal interval integrability of $x \mapsto \log |T_{p,q}(x + i y)|$ on any $[a, b]$. -/
theorem rationalTrace_log_norm_intervalIntegrable {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀) (a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖) volume a b := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨hg_diff, hg_per⟩ := rescaled_trace_props hA hq hcop
  have hqy : (q : ℝ) * y ∈ Ioo (-((q : ℝ) * δ₀)) ((q : ℝ) * δ₀) := by
    constructor <;> nlinarith [hy.1, hy.2, hq_pos]
  have h1 := periodic_log_norm_intervalIntegrable hg_diff hg_per hqy
    ((q : ℝ) * a) ((q : ℝ) * b)
  have h2 := IntervalIntegrable.comp_mul_left h1 (c := (q : ℝ))
  rw [mul_div_cancel_left₀ a hq_ne, mul_div_cancel_left₀ b hq_ne] at h2
  refine h2.congr fun x _ ↦ ?_
  congr 3
  push_cast
  field_simp [hqC_ne]

private lemma rationalTraceAvg_eq_rescaled {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀) :
    rationalTraceAvg A p q y =
      (q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
        Real.log ‖rationalTrace A p q (((x : ℂ) + (((q : ℝ) * y : ℝ) : ℂ) * I) / (q : ℂ))‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let g : ℂ → ℂ := fun w ↦ rationalTrace A p q (w / (q : ℂ))
  let φ : ℝ → ℝ := fun u ↦ Real.log ‖rationalTrace A p q ((u : ℂ) + (y : ℂ) * I)‖
  have hφ_eq : ∀ x : ℝ,
      Real.log ‖g ((x : ℂ) + (((q : ℝ) * y : ℝ) : ℂ) * I)‖ = φ ((q : ℝ)⁻¹ * x) := by
    intro x
    dsimp only [g, φ]
    congr 3
    push_cast
    field_simp [hqC_ne]
  have hφ_per : Function.Periodic φ (q : ℝ)⁻¹ := by
    intro u
    dsimp only [φ]
    rw [show ((u + (q : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I =
        ((u : ℂ) + (y : ℂ) * I) + (1 : ℂ) / (q : ℂ) by push_cast; ring,
      rationalTrace_periodic_inv_q hA hq hcop _ (TransferCocycle.slice_mem_horizontalStrip hy u)]
  have hφ_int : IntervalIntegrable φ volume 0 (q : ℝ)⁻¹ :=
    rationalTrace_log_norm_intervalIntegrable hA hq hcop hy 0 (q : ℝ)⁻¹
  have hsub : (∫ x in (0 : ℝ)..1,
      Real.log ‖g ((x : ℂ) + (((q : ℝ) * y : ℝ) : ℂ) * I)‖) =
      (q : ℝ) * ∫ u in (0 : ℝ)..(q : ℝ)⁻¹, φ u := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hφ_eq x]
    have h := intervalIntegral.integral_comp_mul_left φ (a := (0 : ℝ)) (b := 1)
      (inv_ne_zero hq_ne)
    rw [mul_zero, mul_one, inv_inv, smul_eq_mul] at h
    exact h
  have hmul : (∫ u in (0 : ℝ)..1, φ u) = (q : ℝ) * ∫ u in (0 : ℝ)..(q : ℝ)⁻¹, φ u := by
    have h := integral_periodic_nat_mul (inv_pos.mpr hq_pos) hφ_per hφ_int q
    rwa [mul_inv_cancel₀ hq_ne] at h
  dsimp only [rationalTraceAvg]
  rw [show (∫ x in (0 : ℝ)..1, Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖) =
      ∫ u in (0 : ℝ)..1, φ u from rfl, hmul, ← hsub]

/-- Convexity of $\Phi_{p,q}(y)$ on $(-\delta_0, \delta_0)$ whenever $T_{p,q} \not\equiv 0$. -/
theorem rationalTraceAvg_convexOn {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (hne : ∃ z ∈ TransferCocycle.horizontalStrip δ₀, rationalTrace A p q z ≠ 0) :
    ConvexOn ℝ (Ioo (-δ₀) δ₀) (rationalTraceAvg A p q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨hg_diff, hg_per⟩ := rescaled_trace_props hA hq hcop
  let g : ℂ → ℂ := fun w ↦ rationalTrace A p q (w / (q : ℂ))
  have hg_ne : ∃ w ∈ TransferCocycle.horizontalStrip ((q : ℝ) * δ₀), g w ≠ 0 := by
    obtain ⟨z, hz, hgz⟩ := hne
    refine ⟨(q : ℂ) * z, ?_, ?_⟩
    · rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
      rw [mul_im, natCast_re, natCast_im, zero_mul, add_zero, abs_mul, abs_of_pos hq_pos]
      exact mul_lt_mul_of_pos_left hz hq_pos
    · dsimp only [g]; rwa [mul_div_cancel_left₀ _ hqC_ne]
  have hconv := periodic_jensen_convexOn (mul_pos hq_pos hA.1) hg_diff hg_per hg_ne
  refine ⟨convex_Ioo (-δ₀) δ₀, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have h12 : a • y₁ + b • y₂ ∈ Ioo (-δ₀) δ₀ := (convex_Ioo (-δ₀) δ₀) hy₁ hy₂ ha hb hab
  rw [rationalTraceAvg_eq_rescaled hA hq hcop h12,
    rationalTraceAvg_eq_rescaled hA hq hcop hy₁,
    rationalTraceAvg_eq_rescaled hA hq hcop hy₂]
  have hqy₁ : (q : ℝ) * y₁ ∈ Ioo (-((q : ℝ) * δ₀)) ((q : ℝ) * δ₀) := by
    constructor <;> nlinarith [hy₁.1, hy₁.2, hq_pos]
  have hqy₂ : (q : ℝ) * y₂ ∈ Ioo (-((q : ℝ) * δ₀)) ((q : ℝ) * δ₀) := by
    constructor <;> nlinarith [hy₂.1, hy₂.2, hq_pos]
  have hstep := hconv.2 hqy₁ hqy₂ ha hb hab
  have hlin : a • ((q : ℝ) * y₁) + b • ((q : ℝ) * y₂) = (q : ℝ) * (a • y₁ + b • y₂) := by
    simp only [smul_eq_mul]; ring
  rw [hlin] at hstep
  simp only [smul_eq_mul] at hstep ⊢
  have hinv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq_pos.le
  have hmul := mul_le_mul_of_nonneg_left hstep hinv_nn
  linarith

/-- Integer right-slope of $\Phi_{p,q}$ at every $y \in (-\delta_0, \delta_0)$ when
$T_{p,q} \not\equiv 0$. -/
theorem rationalTraceAvg_rightSlope_int {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (hne : ∃ z ∈ TransferCocycle.horizontalStrip δ₀, rationalTrace A p q z ≠ 0)
    {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀) :
    ∃ (k : ℤ) (h₀ : ℝ), 0 < h₀ ∧ y + h₀ < δ₀ ∧
      ∀ h ∈ Icc (0 : ℝ) h₀,
        rationalTraceAvg A p q (y + h) - rationalTraceAvg A p q y =
          2 * π * (k : ℝ) * h := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨hg_diff, hg_per⟩ := rescaled_trace_props hA hq hcop
  let g : ℂ → ℂ := fun w ↦ rationalTrace A p q (w / (q : ℂ))
  have hg_ne : ∃ w ∈ TransferCocycle.horizontalStrip ((q : ℝ) * δ₀), g w ≠ 0 := by
    obtain ⟨z, hz, hgz⟩ := hne
    refine ⟨(q : ℂ) * z, ?_, ?_⟩
    · rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
      rw [mul_im, natCast_re, natCast_im, zero_mul, add_zero, abs_mul, abs_of_pos hq_pos]
      exact mul_lt_mul_of_pos_left hz hq_pos
    · dsimp only [g]; rwa [mul_div_cancel_left₀ _ hqC_ne]
  have hqy : (q : ℝ) * y ∈ Ioo (-((q : ℝ) * δ₀)) ((q : ℝ) * δ₀) := by
    constructor <;> nlinarith [hy.1, hy.2, hq_pos]
  obtain ⟨k, h₁, hh₁_pos, hh₁_lt, hslope⟩ :=
    periodic_jensen_rightSlope_int (mul_pos hq_pos hA.1) hg_diff hg_per hg_ne hqy
  refine ⟨k, h₁ / (q : ℝ), div_pos hh₁_pos hq_pos, ?_, fun h hh ↦ ?_⟩
  · have : (q : ℝ) * (y + h₁ / (q : ℝ)) = (q : ℝ) * y + h₁ := by field_simp
    nlinarith [this, hh₁_lt, hq_pos]
  · have hyh : y + h ∈ Ioo (-δ₀) δ₀ := by
      have : (q : ℝ) * (y + h) ≤ (q : ℝ) * y + h₁ := by
        have := mul_le_mul_of_nonneg_left hh.2 hq_pos.le
        rw [mul_div_cancel₀ _ hq_pos.ne'] at this
        linarith
      exact ⟨by linarith [hy.1, hh.1], by nlinarith [this, hh₁_lt, hq_pos]⟩
    rw [rationalTraceAvg_eq_rescaled hA hq hcop hyh,
      rationalTraceAvg_eq_rescaled hA hq hcop hy, ← mul_sub]
    have hqh_mem : (q : ℝ) * h ∈ Icc (0 : ℝ) h₁ := by
      refine ⟨mul_nonneg hq_pos.le hh.1, ?_⟩
      have := mul_le_mul_of_nonneg_left hh.2 hq_pos.le
      rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
    have hlin := hslope ((q : ℝ) * h) hqh_mem
    rw [show (q : ℝ) * (y + h) = (q : ℝ) * y + (q : ℝ) * h by ring]
    rw [hlin]
    field_simp [hq_pos.ne']

end RationalTrace

/-! ### 2. Uniform Upper Bound for Rational Iterates and Traces -/

section UniformUpperBound

private lemma norm_matrix_entry_le_l2_opNorm (M : Mat2ℂ) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcoord : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e) i = M i j := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [e, EuclideanSpace.single]
  calc ‖M i j‖ = ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e) i‖ := by rw [hcoord]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ e
    _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, he, mul_one]

/-- Trace bound $|\mathrm{tr}(M)| \le 2 \|M\|_2$ for $2 \times 2$ complex matrices. -/
theorem norm_trace_le_two_mul_l2_opNorm (M : Mat2ℂ) : ‖M.trace‖ ≤ 2 * ‖M‖ := by
  rw [Matrix.trace_fin_two]
  calc ‖M 0 0 + M 1 1‖ ≤ ‖M 0 0‖ + ‖M 1 1‖ := norm_add_le _ _
    _ ≤ ‖M‖ + ‖M‖ := add_le_add (norm_matrix_entry_le_l2_opNorm M 0 0)
        (norm_matrix_entry_le_l2_opNorm M 1 1)
    _ = 2 * ‖M‖ := by ring

private lemma continuousOn_sliceAvg {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (n : ℕ) :
    ContinuousOn (fun y : ℝ ↦
      (n : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.complexIterate α A n
          ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖)
      (Ioo (-δ₀) δ₀) := by
  refine continuousOn_const.mul ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous
      (fun p : Ioo (-δ₀) δ₀ × ℝ ↦ (p.2 : ℂ) + (p.1.1 : ℂ) * I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const)
  have hmat : Continuous (fun p : Ioo (-δ₀) δ₀ × ℝ ↦
      (TransferCocycle.complexIterate α A n ((p.2 : ℂ) + (p.1.1 : ℂ) * I) : Mat2ℂ)) :=
    (TransferCocycle.differentiableOn_complexIterate hA n).continuousOn.comp_continuous
      hmap fun p ↦ TransferCocycle.slice_mem_horizontalStrip p.1.2 p.2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (Continuous.log (continuous_norm.comp hmat) fun _ ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))) 0 1

private lemma exists_dyadic_slice_le {δ₀ α y₁ y₂ η : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hy₁ : -δ₀ < y₁) (hy₂ : y₂ < δ₀) (hη : 0 < η) :
    ∃ m : ℕ, 0 < m ∧ ∀ y ∈ Icc y₁ y₂,
      (m : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.complexIterate α A m
          ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖) ≤
      TransferCocycle.complexifiedLyapunov α A y + η := by
  let L : ℝ → ℝ := TransferCocycle.complexifiedLyapunov α A
  let f : ℕ → ℝ → ℝ := fun k y ↦
    ((2 ^ k : ℕ) : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.complexIterate α A (2 ^ k)
        ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖
  have hf_anti : ∀ y ∈ Ioo (-δ₀) δ₀, Antitone (fun k ↦ f k y) := by
    intro y hy
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hsub := TransferCocycle.subadditive_integral_log_norm_qpIterate α
      (hA.continuous_complexifiedSlice hy) (hA.periodic_complexifiedSlice hy)
    have h2 := hsub (2 ^ k) (2 ^ k)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    dsimp only [f]
    simp_rw [← TransferCocycle.qpIterate_complexifiedSlice_natCast]
    rw [hpow]
    have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
    have hcast : ((2 ^ k + 2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, mul_inv]
    nlinarith [inv_pos.mpr hpos]
  have hf_tend : ∀ y ∈ Ioo (-δ₀) δ₀, Tendsto (fun k ↦ f k y) atTop (𝓝 (L y)) := by
    intro y hy
    have ht := TransferCocycle.tendsto_qpLyapunov α
      (hA.continuous_complexifiedSlice hy) (hA.periodic_complexifiedSlice hy)
    have hsub : Tendsto (fun k : ℕ ↦ (2 ^ k : ℕ)) atTop atTop :=
      StrictMono.tendsto_atTop fun a b hab ↦ Nat.pow_lt_pow_right (by norm_num) hab
    have hc := ht.comp hsub
    dsimp only [Function.comp_def] at hc
    simpa only [f, L, div_eq_inv_mul, TransferCocycle.complexifiedLyapunov_apply,
      TransferCocycle.qpIterate_complexifiedSlice_natCast] using hc
  let U : ℕ → Set ℝ := fun k ↦ {y ∈ Ioo (-δ₀) δ₀ | f k y - L y < η}
  have hU_open : ∀ k, IsOpen (U k) := by
    intro k
    have hcont : ContinuousOn (fun y ↦ f k y - L y) (Ioo (-δ₀) δ₀) :=
      (continuousOn_sliceAvg hA (2 ^ k)).sub (hA.continuousOn_complexifiedLyapunov α)
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hcov : Icc y₁ y₂ ⊆ ⋃ k : ℕ, U k := by
    intro y hy
    have hy_Ioo : y ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_lt_of_le hy₁ hy.1, lt_of_le_of_lt hy.2 hy₂⟩
    have hev := (hf_tend y hy_Ioo).eventually (gt_mem_nhds (lt_add_of_pos_right (L y) hη))
    obtain ⟨k, hk⟩ := hev.exists
    exact Set.mem_iUnion.mpr ⟨k, hy_Ioo, by linarith⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open hcov
  let K : ℕ := F.sup id
  refine ⟨2 ^ K, by positivity, fun y hy ↦ ?_⟩
  have hy_mem := hF hy
  simp only [Set.mem_iUnion] at hy_mem
  obtain ⟨k, hkF, hyU⟩ := hy_mem
  have hkK : k ≤ K := Finset.le_sup (f := id) hkF
  have hle : f K y ≤ f k y := hf_anti y hyU.1 hkK
  have hlt : f k y - L y < η := hyU.2
  linarith

private lemma sum_coprime_periodic {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) (x : ℝ) :
    (∑ j ∈ Finset.range q, φ (x + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) =
      ∑ k ∈ Finset.range q, φ (x + (k : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqR_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hgcd : Int.gcd p (q : ℤ) = 1 := by simpa [Int.gcd] using hcop
  have hbez : (1 : ℤ) = p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab p (q : ℤ)
  let a : ℤ := Int.gcdA p (q : ℤ)
  let b : ℤ := Int.gcdB p (q : ℤ)
  let fwd : ℕ → ℕ := fun j ↦ ((j : ℤ) * p % (q : ℤ)).toNat
  let inv : ℕ → ℕ := fun k ↦ ((k : ℤ) * a % (q : ℤ)).toNat
  have hfwd_coe : ∀ j : ℕ, (fwd j : ℤ) = (j : ℤ) * p % (q : ℤ) := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hinv_coe : ∀ k : ℕ, (inv k : ℤ) = (k : ℤ) * a % (q : ℤ) := fun k ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hper_int : ∀ (t : ℝ) (n : ℤ), φ (t + (n : ℝ)) = φ t := by
    intro t n
    simpa using hper.int_mul n t
  refine Finset.sum_nbij' fwd inv ?_ ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_range, ← Int.ofNat_lt, hfwd_coe]
    exact Int.emod_lt_of_pos ((j : ℤ) * p) hqZ
  · intro k _
    rw [Finset.mem_range, ← Int.ofNat_lt, hinv_coe]
    exact Int.emod_lt_of_pos ((k : ℤ) * a) hqZ
  · intro j hj
    rw [Finset.mem_range] at hj
    have heq : (inv (fwd j) : ℤ) = (j : ℤ) := by
      rw [hinv_coe, hfwd_coe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      have hpa : p * a = 1 - (q : ℤ) * b := by dsimp [a, b]; linarith
      rw [hpa, mul_sub, mul_one,
        show (j : ℤ) * ((q : ℤ) * b) = (q : ℤ) * ((j : ℤ) * b) by ring,
        Int.sub_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg j) (Int.ofNat_lt.mpr hj)]
    exact Int.ofNat.inj heq
  · intro k hk
    rw [Finset.mem_range] at hk
    have heq : (fwd (inv k) : ℤ) = (k : ℤ) := by
      rw [hfwd_coe, hinv_coe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      have hap : a * p = 1 - (q : ℤ) * b := by dsimp [a, b]; linarith
      rw [hap, mul_sub, mul_one,
        show (k : ℤ) * ((q : ℤ) * b) = (q : ℤ) * ((k : ℤ) * b) by ring,
        Int.sub_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)]
    exact Int.ofNat.inj heq
  · intro j _
    have hdiv : (j : ℤ) * p = (fwd j : ℤ) + (q : ℤ) * ((j : ℤ) * p / (q : ℤ)) := by
      rw [hfwd_coe]
      exact (Int.emod_add_mul_ediv _ _).symm
    have hdivR : (j : ℝ) * ((p : ℝ) / (q : ℝ)) =
        (fwd j : ℝ) / (q : ℝ) + (((j : ℤ) * p / (q : ℤ) : ℤ) : ℝ) := by
      have hR : (j : ℝ) * (p : ℝ) =
          (fwd j : ℝ) + (q : ℝ) * (((j : ℤ) * p / (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hdiv
      field_simp [hqR_ne]
      linarith
    rw [hdivR, ← add_assoc, hper_int]

private lemma log_norm_complexIterate_le_mul {β B₀ : ℝ} {A : ℂ → SL2ℂ}
    {z : ℂ} (hA_bound : ∀ t : ℝ, Real.log ‖(A (z + (t : ℂ)) : Mat2ℂ)‖ ≤ B₀) :
    ∀ n : ℕ, Real.log ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ ≤
      (n : ℝ) * B₀
  | 0 => by
    have hone : ‖(1 : Mat2ℂ)‖ = 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
    simp [hone]
  | n + 1 => by
    rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have h1 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (A (z + (n : ℂ) * (β : ℂ)))
    have h2 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
      (TransferCocycle.complexIterate β A n z)
    have h12 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
      (A (z + (n : ℂ) * (β : ℂ)) * TransferCocycle.complexIterate β A n z)
    have hmul : Real.log ‖(A (z + (n : ℂ) * (β : ℂ)) : Mat2ℂ) *
        (TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ ≤
        Real.log ‖(A (z + (n : ℂ) * (β : ℂ)) : Mat2ℂ)‖ +
          Real.log ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by rw [← Matrix.SpecialLinearGroup.coe_mul]; linarith)
        (Matrix.l2_opNorm_mul _ _)
    have hstep : Real.log ‖(A (z + (n : ℂ) * (β : ℂ)) : Mat2ℂ)‖ ≤ B₀ := by
      simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hA_bound ((n : ℝ) * β)
    have ih := log_norm_complexIterate_le_mul (β := β) (B₀ := B₀) (A := A) hA_bound n
    push_cast
    linarith

private lemma log_norm_complexIterate_block_sum {β : ℝ} {A : ℂ → SL2ℂ} (m : ℕ) :
    ∀ (k : ℕ) (z : ℂ),
      Real.log ‖(TransferCocycle.complexIterate β A (k * m) z : Mat2ℂ)‖ ≤
        ∑ i ∈ Finset.range k,
          Real.log ‖(TransferCocycle.complexIterate β A m
            (z + ((i * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖
  | 0, z => by
    have hone : ‖(1 : Mat2ℂ)‖ = 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
    simp [hone]
  | k + 1, z => by
    rw [show (k + 1) * m = m + k * m by ring, TransferCocycle.complexIterate_add,
      Matrix.SpecialLinearGroup.coe_mul, Finset.sum_range_succ]
    have h1 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
      (TransferCocycle.complexIterate β A m (z + ((k * m : ℕ) : ℂ) * (β : ℂ)))
    have h2 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
      (TransferCocycle.complexIterate β A (k * m) z)
    have h12 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
      (TransferCocycle.complexIterate β A m (z + ((k * m : ℕ) : ℂ) * (β : ℂ)) *
        TransferCocycle.complexIterate β A (k * m) z)
    have hmul : Real.log ‖(TransferCocycle.complexIterate β A m
          (z + ((k * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ) *
          (TransferCocycle.complexIterate β A (k * m) z : Mat2ℂ)‖ ≤
        Real.log ‖(TransferCocycle.complexIterate β A m
          (z + ((k * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ +
        Real.log ‖(TransferCocycle.complexIterate β A (k * m) z : Mat2ℂ)‖ := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by rw [← Matrix.SpecialLinearGroup.coe_mul]; linarith)
        (Matrix.l2_opNorm_mul _ _)
    have ih := log_norm_complexIterate_block_sum (β := β) (A := A) m k z
    linarith

private lemma averaged_submultiplicativity {β B₀ : ℝ} {A : ℂ → SL2ℂ} {z : ℂ}
    {m q : ℕ} (hm : 0 < m) (hmq : m ≤ q) (hB₀ : 0 ≤ B₀)
    (hA_bound : ∀ t : ℝ, Real.log ‖(A (z + (t : ℂ)) : Mat2ℂ)‖ ≤ B₀) :
    (m : ℝ) * Real.log ‖(TransferCocycle.complexIterate β A q z : Mat2ℂ)‖ ≤
      2 * (m : ℝ) ^ 2 * B₀ +
        ∑ j ∈ Finset.range q,
          Real.log ‖(TransferCocycle.complexIterate β A m
            (z + (j : ℂ) * (β : ℂ)) : Mat2ℂ)‖ := by
  have hshift_bound : ∀ s < m,
      Real.log ‖(TransferCocycle.complexIterate β A q z : Mat2ℂ)‖ ≤
        2 * (m : ℝ) * B₀ +
          ∑ i ∈ Finset.range ((q - s) / m),
            Real.log ‖(TransferCocycle.complexIterate β A m
              (z + ((s + i * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ := by
    intro s hs
    set k : ℕ := (q - s) / m
    set r : ℕ := (q - s) % m
    have hq_eq : q = r + (k * m + s) := by
      have hdiv : m * k + r = q - s := Nat.div_add_mod (q - s) m
      have hkm : k * m = m * k := Nat.mul_comm k m
      omega
    have hr_lt : r < m := Nat.mod_lt (q - s) hm
    have hsplit1 : Real.log ‖(TransferCocycle.complexIterate β A q z : Mat2ℂ)‖ ≤
        Real.log ‖(TransferCocycle.complexIterate β A r
          (z + ((k * m + s : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ +
        Real.log ‖(TransferCocycle.complexIterate β A (k * m + s) z : Mat2ℂ)‖ := by
      rw [hq_eq, TransferCocycle.complexIterate_add, Matrix.SpecialLinearGroup.coe_mul]
      have h1 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A r (z + ((k * m + s : ℕ) : ℂ) * (β : ℂ)))
      have h2 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A (k * m + s) z)
      have h12 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A r (z + ((k * m + s : ℕ) : ℂ) * (β : ℂ)) *
          TransferCocycle.complexIterate β A (k * m + s) z)
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by rw [← Matrix.SpecialLinearGroup.coe_mul]; linarith)
        (Matrix.l2_opNorm_mul _ _)
    have hsplit2 : Real.log ‖(TransferCocycle.complexIterate β A (k * m + s) z : Mat2ℂ)‖ ≤
        Real.log ‖(TransferCocycle.complexIterate β A (k * m)
          (z + (s : ℂ) * (β : ℂ)) : Mat2ℂ)‖ +
        Real.log ‖(TransferCocycle.complexIterate β A s z : Mat2ℂ)‖ := by
      rw [TransferCocycle.complexIterate_add, Matrix.SpecialLinearGroup.coe_mul]
      have h1 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A (k * m) (z + (s : ℂ) * (β : ℂ)))
      have h2 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A s z)
      have h12 := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe
        (TransferCocycle.complexIterate β A (k * m) (z + (s : ℂ) * (β : ℂ)) *
          TransferCocycle.complexIterate β A s z)
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by rw [← Matrix.SpecialLinearGroup.coe_mul]; linarith)
        (Matrix.l2_opNorm_mul _ _)
    have hr_bd : Real.log ‖(TransferCocycle.complexIterate β A r
        (z + ((k * m + s : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ ≤ (r : ℝ) * B₀ := by
      refine log_norm_complexIterate_le_mul (β := β) (fun t ↦ ?_) r
      rw [add_assoc, show ((k * m + s : ℕ) : ℂ) * (β : ℂ) + (t : ℂ) =
          ((((k * m + s : ℕ) : ℝ) * β + t : ℝ) : ℂ) by push_cast; ring]
      exact hA_bound _
    have hs_bd : Real.log ‖(TransferCocycle.complexIterate β A s z : Mat2ℂ)‖ ≤
        (s : ℝ) * B₀ :=
      log_norm_complexIterate_le_mul (β := β) hA_bound s
    have hblock := log_norm_complexIterate_block_sum (β := β) (A := A) m k
      (z + (s : ℂ) * (β : ℂ))
    have hsum_eq :
        (∑ i ∈ Finset.range k, Real.log ‖(TransferCocycle.complexIterate β A m
          (z + (s : ℂ) * (β : ℂ) + ((i * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖) =
        ∑ i ∈ Finset.range k, Real.log ‖(TransferCocycle.complexIterate β A m
          (z + ((s + i * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 4; push_cast; ring
    rw [hsum_eq] at hblock
    have hrs : (r : ℝ) + (s : ℝ) ≤ 2 * (m : ℝ) := by
      have : r + s ≤ 2 * m := by omega
      exact_mod_cast this
    have hrsB : ((r : ℝ) + (s : ℝ)) * B₀ ≤ 2 * (m : ℝ) * B₀ :=
      mul_le_mul_of_nonneg_right hrs hB₀
    linarith
  have hsum_s : (m : ℝ) * Real.log ‖(TransferCocycle.complexIterate β A q z : Mat2ℂ)‖ ≤
      2 * (m : ℝ) ^ 2 * B₀ +
        ∑ s ∈ Finset.range m, ∑ i ∈ Finset.range ((q - s) / m),
          Real.log ‖(TransferCocycle.complexIterate β A m
            (z + ((s + i * m : ℕ) : ℂ) * (β : ℂ)) : Mat2ℂ)‖ := by
    have h1 := Finset.sum_le_sum fun s (hs : s ∈ Finset.range m) ↦
      hshift_bound s (Finset.mem_range.mp hs)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  refine hsum_s.trans ?_
  gcongr
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range m).sigma (fun s ↦ Finset.range ((q - s) / m))
  let g : ℕ → ℝ := fun j ↦
    Real.log ‖(TransferCocycle.complexIterate β A m (z + (j : ℂ) * (β : ℂ)) : Mat2ℂ)‖
  change (∑ s ∈ Finset.range m, ∑ i ∈ Finset.range ((q - s) / m), g (s + i * m)) ≤
    ∑ j ∈ Finset.range q, g j
  have hsig : (∑ s ∈ Finset.range m, ∑ i ∈ Finset.range ((q - s) / m), g (s + i * m)) =
      ∑ p ∈ S, g (p.1 + p.2 * m) := Finset.sum_sigma' _ _ _
  rw [hsig]
  have hmap : ∀ p ∈ S, p.1 + p.2 * m ∈ Finset.range q := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hmul : p.2 * m + m ≤ ((q - p.1) / m) * m := by
      have : p.2 + 1 ≤ (q - p.1) / m := hp.2
      nlinarith
    have hdiv := Nat.div_mul_le_self (q - p.1) m
    omega
  have hinj :
      Set.InjOn (fun p : Σ _ : ℕ, ℕ ↦ p.1 + p.2 * m) (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hs : p₁.1 = p₂.1 := by
      have h1 : (p₁.1 + p₁.2 * m) % m = p₁.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1]
      have h2 : (p₂.1 + p₂.2 * m) % m = p₂.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1]
      rw [← h1, heq, h2]
    have hi : p₁.2 = p₂.2 := by
      have : p₁.2 * m = p₂.2 * m := by linarith [heq, hs]
      exact Nat.eq_of_mul_eq_mul_right hm this
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hs hi ⊢
    exact ⟨hs, hi⟩
  have hgnn : ∀ j ∈ Finset.range q, 0 ≤ g j := fun j _ ↦
    Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  calc (∑ p ∈ S, g (p.1 + p.2 * m))
      = ∑ j ∈ S.image (fun p ↦ p.1 + p.2 * m), g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range q, g j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ ↦ hgnn j hj)
        intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact hmap p hp

private lemma continuousOn_param_complexIterate {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      (TransferCocycle.complexIterate p.1 A m ((p.2.1 : ℂ) + (p.2.2 : ℂ) * I) : Mat2ℂ))
      (Set.univ ×ˢ (Set.univ ×ˢ Ioo (-δ₀) δ₀)) := by
  induction m with
  | zero =>
    simpa [TransferCocycle.complexIterate_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ (1 : Mat2ℂ)) _)
  | succ m ih =>
    simp only [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have harg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
        (p.2.1 : ℂ) + (p.2.2 : ℂ) * I + (m : ℂ) * (p.1 : ℂ))
        (Set.univ ×ˢ (Set.univ ×ˢ Ioo (-δ₀) δ₀)) := by
      fun_prop
    have hmem : Set.MapsTo (fun p : ℝ × ℝ × ℝ ↦
        (p.2.1 : ℂ) + (p.2.2 : ℂ) * I + (m : ℂ) * (p.1 : ℂ))
        (Set.univ ×ˢ (Set.univ ×ˢ Ioo (-δ₀) δ₀)) (TransferCocycle.horizontalStrip δ₀) := by
      intro p hp
      have hy : p.2.2 ∈ Ioo (-δ₀) δ₀ := hp.2.2
      rw [TransferCocycle.mem_horizontalStrip]
      have him : ((p.2.1 : ℂ) + (p.2.2 : ℂ) * I + (m : ℂ) * (p.1 : ℂ)).im = p.2.2 := by
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
      rw [him]
      exact abs_lt.mpr ⟨hy.1, hy.2⟩
    exact (hA.2.1.continuousOn.comp harg hmem).mul ih

/-- Uniform Riemann-sum upper bound on $\frac{1}{q} \log \|A_q(p/q, x + iy)\|$ on compact
vertical subintervals $[y_1, y_2] \subset (-\delta_0, \delta_0)$. -/
theorem complexIterate_norm_upper_bound {δ₀ α y₁ y₂ η : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hy₁ : -δ₀ < y₁) (_hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ < δ₀) (hη : 0 < η) :
    ∃ (Q : ℕ) (Δ : ℝ), 0 < Q ∧ 0 < Δ ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → Nat.Coprime p.natAbs q →
        |α - (p : ℝ) / (q : ℝ)| < Δ →
        ∀ (x : ℝ), ∀ y ∈ Icc y₁ y₂,
          (q : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q
            ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ ≤
          TransferCocycle.complexifiedLyapunov α A y + η := by
  have hK0_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc y₁ y₂,
      (p.1 : ℂ) + (p.2 : ℂ) * I ∈ TransferCocycle.horizontalStrip δ₀ := fun p hp ↦
    TransferCocycle.slice_mem_horizontalStrip
      ⟨lt_of_lt_of_le hy₁ hp.2.1, lt_of_le_of_lt hp.2.2 hy₂⟩ p.1
  have hA_cont0 : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.log ‖(A ((p.1 : ℂ) + (p.2 : ℂ) * I) : Mat2ℂ)‖)
      (Icc (0 : ℝ) 1 ×ˢ Icc y₁ y₂) :=
    ContinuousOn.log
      (continuous_norm.comp_continuousOn (hA.2.1.continuousOn.comp (by fun_prop) hK0_mem))
      fun _ _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  obtain ⟨B₀', hB₀'⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hA_cont0
  set B₀ : ℝ := max B₀' 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hA_bound : ∀ (t : ℝ), ∀ y ∈ Icc y₁ y₂,
      Real.log ‖(A ((t : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ ≤ B₀ := by
    intro t y hy
    have hfrac : t - (⌊t⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hy_Ioo : y ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_lt_of_le hy₁ hy.1, lt_of_le_of_lt hy.2 hy₂⟩
    have hper : A ((t : ℂ) + (y : ℂ) * I) =
        A (((t - (⌊t⌋ : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
      have h1 := periodic_add_int_cocycle hA ⌊t⌋ (((t - (⌊t⌋ : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)
        (TransferCocycle.slice_mem_horizontalStrip hy_Ioo _)
      have harg : (((t - (⌊t⌋ : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) + (⌊t⌋ : ℂ) =
          (t : ℂ) + (y : ℂ) * I := by push_cast; ring
      rwa [harg] at h1
    rw [hper]
    have hle := (le_abs_self _).trans (hB₀' (t - (⌊t⌋ : ℝ), y) ⟨hfrac, hy⟩)
    exact hle.trans (le_max_left _ _)
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_dyadic_slice_le (α := α) hA hy₁ hy₂ (by linarith : 0 < η / 4)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦
    (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate p.1 A m
      ((p.2.1 : ℂ) + (p.2.2 : ℂ) * I) : Mat2ℂ)‖
  let K : Set (ℝ × ℝ × ℝ) := Icc (α - 1) (α + 1) ×ˢ (Icc (0 : ℝ) 2 ×ˢ Icc y₁ y₂)
  have hK_sub : K ⊆ Set.univ ×ˢ (Set.univ ×ˢ Ioo (-δ₀) δ₀) := by
    intro p hp
    exact ⟨Set.mem_univ _, Set.mem_univ _,
      lt_of_lt_of_le hy₁ hp.2.2.1, lt_of_le_of_lt hp.2.2.2 hy₂⟩
  have hF_cont : ContinuousOn F K :=
    continuousOn_const.mul (ContinuousOn.log
      (continuous_norm.comp_continuousOn ((continuousOn_param_complexIterate hA m).mono hK_sub))
      fun _ _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)))
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ_u, hδ_u_pos, hF_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hF_cont) (η / 4) (by linarith)
  set Δ : ℝ := min (1 / 2) δ_u
  have hΔ_pos : 0 < Δ := lt_min (by norm_num) hδ_u_pos
  have hF_per : ∀ (β t : ℝ) (k : ℤ), ∀ y ∈ Icc y₁ y₂,
      F (β, t + (k : ℝ), y) = F (β, t, y) := by
    intro β t k y hy
    have hy_Ioo : y ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_lt_of_le hy₁ hy.1, lt_of_le_of_lt hy.2 hy₂⟩
    dsimp only [F]
    have harg : ((t + (k : ℝ) : ℝ) : ℂ) + (y : ℂ) * I =
        ((t : ℂ) + (y : ℂ) * I) + (k : ℂ) := by push_cast; ring
    rw [harg, periodic_add_int_complexIterate hA m k _
      (TransferCocycle.slice_mem_horizontalStrip hy_Ioo t)]
  have hfreq_close : ∀ (β t : ℝ), ∀ y ∈ Icc y₁ y₂, |β - α| < Δ →
      F (β, t, y) ≤ F (α, t, y) + η / 4 := by
    intro β t y hy hβα
    set t' : ℝ := t - (⌊t⌋ : ℝ)
    have ht' : t' ∈ Icc (0 : ℝ) 2 :=
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le.trans (by norm_num)⟩
    have hβ_mem : (β, t', y) ∈ K :=
      ⟨⟨by linarith [(abs_lt.mp hβα).1, min_le_left (1 / 2 : ℝ) δ_u],
        by linarith [(abs_lt.mp hβα).2, min_le_left (1 / 2 : ℝ) δ_u]⟩, ht', hy⟩
    have hα_mem : (α, t', y) ∈ K := ⟨⟨by linarith, by linarith⟩, ht', hy⟩
    have hdist : dist (β, t', y) (α, t', y) < δ_u := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, Real.dist_eq,
        max_eq_left (abs_nonneg (β - α))]
      exact lt_of_lt_of_le hβα (min_le_right _ _)
    have hdiff := hF_unif (β, t', y) hβ_mem (α, t', y) hα_mem hdist
    rw [Real.dist_eq] at hdiff
    have heq1 : F (β, t, y) = F (β, t', y) := by
      simpa [t', sub_add_cancel] using hF_per β t' ⌊t⌋ y hy
    have heq2 : F (α, t, y) = F (α, t', y) := by
      simpa [t', sub_add_cancel] using hF_per α t' ⌊t⌋ y hy
    linarith [(abs_lt.mp hdiff).2]
  have hspat_close : ∀ (t₁ t₂ : ℝ), ∀ y ∈ Icc y₁ y₂, |t₁ - t₂| < Δ →
      F (α, t₁, y) ≤ F (α, t₂, y) + η / 4 := by
    intro t₁ t₂ y hy ht12
    set n₀ : ℤ := ⌊min t₁ t₂⌋
    set s₁ : ℝ := t₁ - (n₀ : ℝ)
    set s₂ : ℝ := t₂ - (n₀ : ℝ)
    have hmin_ge : (0 : ℝ) ≤ min t₁ t₂ - (n₀ : ℝ) := Int.fract_nonneg _
    have hmin_lt : min t₁ t₂ - (n₀ : ℝ) < 1 := Int.fract_lt_one _
    have hΔ_half : Δ ≤ 1 / 2 := min_le_left _ _
    have hs₁ : s₁ ∈ Icc (0 : ℝ) 2 := by
      constructor
      · linarith [min_le_left t₁ t₂]
      · have hle : t₁ ≤ min t₁ t₂ + 1 / 2 := by
          rcases le_total t₁ t₂ with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith [(abs_lt.mp ht12).2]
        linarith
    have hs₂ : s₂ ∈ Icc (0 : ℝ) 2 := by
      constructor
      · linarith [min_le_right t₁ t₂]
      · have hle : t₂ ≤ min t₁ t₂ + 1 / 2 := by
          rcases le_total t₁ t₂ with h | h
          · rw [min_eq_left h]; linarith [(abs_lt.mp ht12).1]
          · rw [min_eq_right h]; linarith
        linarith
    have hmem₁ : (α, s₁, y) ∈ K := ⟨⟨by linarith, by linarith⟩, hs₁, hy⟩
    have hmem₂ : (α, s₂, y) ∈ K := ⟨⟨by linarith, by linarith⟩, hs₂, hy⟩
    have hdist : dist (α, s₁, y) (α, s₂, y) < δ_u := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
        max_eq_left (abs_nonneg (s₁ - s₂)), max_eq_right (abs_nonneg (s₁ - s₂))]
      have : s₁ - s₂ = t₁ - t₂ := by dsimp [s₁, s₂]; ring
      rw [this]
      exact lt_of_lt_of_le ht12 (min_le_right _ _)
    have hdiff := hF_unif (α, s₁, y) hmem₁ (α, s₂, y) hmem₂ hdist
    rw [Real.dist_eq] at hdiff
    have heq1 : F (α, t₁, y) = F (α, s₁, y) := by
      simpa [s₁, sub_add_cancel] using hF_per α s₁ n₀ y hy
    have heq2 : F (α, t₂, y) = F (α, s₂, y) := by
      simpa [s₂, sub_add_cancel] using hF_per α s₂ n₀ y hy
    linarith [(abs_lt.mp hdiff).2]
  set Q : ℕ := max (max m 1) (max (⌈1 / Δ⌉₊ + 1) (⌈8 * (m : ℝ) * B₀ / η⌉₊ + 1))
  have hQ_pos : 0 < Q :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_right m 1).trans (le_max_left _ _))
  refine ⟨Q, Δ, hQ_pos, hΔ_pos, fun p q hqQ hcop hαpq x y hy ↦ ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le hQ_pos hqQ
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hmq : m ≤ q := ((le_max_left m 1).trans (le_max_left _ _)).trans hqQ
  have hinvq_lt : (q : ℝ)⁻¹ < Δ := by
    have h1 : (⌈1 / Δ⌉₊ : ℝ) < (q : ℝ) := by
      have : ⌈1 / Δ⌉₊ + 1 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hqQ
      exact_mod_cast (by omega : ⌈1 / Δ⌉₊ < q)
    have h2 : 1 / Δ < (q : ℝ) := (Nat.le_ceil _).trans_lt h1
    rw [one_div] at h2
    exact (inv_lt_comm₀ hqR_pos hΔ_pos).mpr h2
  have hbd_err : 2 * (m : ℝ) * B₀ / (q : ℝ) ≤ η / 4 := by
    have h1 : (⌈8 * (m : ℝ) * B₀ / η⌉₊ : ℝ) ≤ (q : ℝ) := by
      have : ⌈8 * (m : ℝ) * B₀ / η⌉₊ + 1 ≤ q :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hqQ
      exact_mod_cast (by omega : ⌈8 * (m : ℝ) * B₀ / η⌉₊ ≤ q)
    have h2 : 8 * (m : ℝ) * B₀ / η ≤ (q : ℝ) := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hqR_pos]
    have h3 := (div_le_iff₀ hη).mp h2
    linarith
  set β : ℝ := (p : ℝ) / (q : ℝ)
  have hβα : |β - α| < Δ := by rwa [abs_sub_comm]
  have havg := averaged_submultiplicativity (β := β) (z := (x : ℂ) + (y : ℂ) * I)
    hm_pos hmq hB₀_nn (fun t ↦ by
      rw [show (x : ℂ) + (y : ℂ) * I + (t : ℂ) = ((x + t : ℝ) : ℂ) + (y : ℂ) * I by
        push_cast; ring]
      exact hA_bound (x + t) y hy)
  have hdiv_mq : (q : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A q
      ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ ≤
      2 * (m : ℝ) * B₀ / (q : ℝ) +
        (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, F (β, x + (j : ℝ) * β, y) := by
    have hden_pos : (0 : ℝ) < (q : ℝ) * (m : ℝ) := mul_pos hqR_pos hmR_pos
    have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hden_pos.le)
    have hlhs : ((q : ℝ) * (m : ℝ))⁻¹ * ((m : ℝ) *
        Real.log ‖(TransferCocycle.complexIterate β A q
          ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖) =
        (q : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A q
          ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ := by
      field_simp [hqR_pos.ne', hmR_pos.ne']
    have hrhs1 : ((q : ℝ) * (m : ℝ))⁻¹ * (2 * (m : ℝ) ^ 2 * B₀) =
        2 * (m : ℝ) * B₀ / (q : ℝ) := by
      field_simp [hqR_pos.ne', hmR_pos.ne']
    have hrhs2 : ((q : ℝ) * (m : ℝ))⁻¹ *
        (∑ j ∈ Finset.range q, Real.log ‖(TransferCocycle.complexIterate β A m
          ((x : ℂ) + (y : ℂ) * I + (j : ℂ) * (β : ℂ)) : Mat2ℂ)‖) =
        (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, F (β, x + (j : ℝ) * β, y) := by
      rw [mul_inv, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]
      have harg : (x : ℂ) + (y : ℂ) * I + (j : ℂ) * (β : ℂ) =
          ((x + (j : ℝ) * β : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [harg]
    rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
    exact hmul
  have hsum_α : (q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, F (β, x + (j : ℝ) * β, y)) ≤
      (q : ℝ)⁻¹ * (∑ j ∈ Finset.range q, F (α, x + (j : ℝ) * β, y)) + η / 4 := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.range q) ↦
      hfreq_close β (x + (j : ℝ) * β) y hy hβα
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hqR_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hqR_pos.ne', one_mul] at hmul
    exact hmul
  have hper_α : Function.Periodic (fun t : ℝ ↦ F (α, t, y)) 1 := fun t ↦ by
    simpa using hF_per α t 1 y hy
  have hperm : (∑ j ∈ Finset.range q, F (α, x + (j : ℝ) * β, y)) =
      ∑ k ∈ Finset.range q, F (α, x + (k : ℝ) / (q : ℝ), y) :=
    sum_coprime_periodic hper_α hq_pos hcop x
  rw [hperm] at hsum_α
  have hriem : (q : ℝ)⁻¹ * (∑ k ∈ Finset.range q, F (α, x + (k : ℝ) / (q : ℝ), y)) ≤
      (∫ t in (0 : ℝ)..1, F (α, t, y)) + η / 4 := by
    have hy_Ioo : y ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_lt_of_le hy₁ hy.1, lt_of_le_of_lt hy.2 hy₂⟩
    have hcont_t : Continuous (fun t : ℝ ↦ F (α, x + t, y)) := by
      have hc := TransferCocycle.continuous_log_norm_qpIterate α
        (hA.continuous_complexifiedSlice hy_Ioo) m
      have heq : (fun t : ℝ ↦ F (α, x + t, y)) =
          fun t : ℝ ↦ (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice A y) (m : ℤ) (x + t) : Mat2ℂ)‖ := by
        ext t
        dsimp only [F]
        rw [TransferCocycle.qpIterate_complexifiedSlice_natCast]
      rw [heq]
      exact continuous_const.mul (hc.comp (continuous_const.add continuous_id))
    have hpiece : ∀ k ∈ Finset.range q,
        (q : ℝ)⁻¹ * F (α, x + (k : ℝ) / (q : ℝ), y) ≤
          (∫ t in ((k : ℝ) / (q : ℝ))..(((k + 1 : ℕ) : ℝ) / (q : ℝ)),
            F (α, x + t, y)) + (q : ℝ)⁻¹ * (η / 4) := by
      intro k _
      have hlen : ((k + 1 : ℕ) : ℝ) / (q : ℝ) - (k : ℝ) / (q : ℝ) = (q : ℝ)⁻¹ := by
        push_cast; field_simp [hqR_pos.ne']; ring
      have hle_ep : (k : ℝ) / (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (q : ℝ) := by
        linarith [inv_pos.mpr hqR_pos]
      have hint_const : (∫ _ in ((k : ℝ) / (q : ℝ))..(((k + 1 : ℕ) : ℝ) / (q : ℝ)),
          (F (α, x + (k : ℝ) / (q : ℝ), y) - η / 4)) =
          (q : ℝ)⁻¹ * F (α, x + (k : ℝ) / (q : ℝ), y) - (q : ℝ)⁻¹ * (η / 4) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; ring
      have hmono := intervalIntegral.integral_mono_on
        (f := fun _ ↦ F (α, x + (k : ℝ) / (q : ℝ), y) - η / 4)
        (g := fun t ↦ F (α, x + t, y)) hle_ep (intervalIntegrable_const (μ := volume))
        (hcont_t.intervalIntegrable _ _) fun t ht ↦ by
          have htdiff : |(x + (k : ℝ) / (q : ℝ)) - (x + t)| < Δ := by
            have habs : |(k : ℝ) / (q : ℝ) - t| ≤ (q : ℝ)⁻¹ := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hlen]
            rw [show (x + (k : ℝ) / (q : ℝ)) - (x + t) = (k : ℝ) / (q : ℝ) - t by ring]
            exact lt_of_le_of_lt habs hinvq_lt
          linarith [hspat_close (x + (k : ℝ) / (q : ℝ)) (x + t) y hy htdiff]
      linarith
    have hsum_piece := Finset.sum_le_sum hpiece
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hqR_pos.ne', one_mul] at hsum_piece
    have hadj : (∑ k ∈ Finset.range q,
        ∫ t in ((k : ℝ) / (q : ℝ))..(((k + 1 : ℕ) : ℝ) / (q : ℝ)), F (α, x + t, y)) =
        ∫ t in (0 : ℝ)..1, F (α, x + t, y) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) / (q : ℝ)) (f := fun t ↦ F (α, x + t, y)) (n := q)
        (fun k _ ↦ hcont_t.intervalIntegrable (μ := volume) _ _)
      simpa [zero_div, div_self hqR_pos.ne'] using h
    have hshift :
        (∫ t in (0 : ℝ)..1, F (α, x + t, y)) = ∫ t in (0 : ℝ)..1, F (α, t, y) := by
      have h := intervalIntegral.integral_comp_add_left (fun t ↦ F (α, t, y)) x
        (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at h
      rw [h]
      simpa [add_comm] using hper_α.intervalIntegral_add_eq x 0
    linarith
  have hint_Lm : (∫ t in (0 : ℝ)..1, F (α, t, y)) ≤
      TransferCocycle.complexifiedLyapunov α A y + η / 4 := by
    have heq : (∫ t in (0 : ℝ)..1, F (α, t, y)) =
        (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, Real.log ‖(TransferCocycle.complexIterate α A m
          ((t : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ := by
      dsimp only [F]; exact intervalIntegral.integral_const_mul _ _
    rw [heq]
    exact hm_le y hy
  linarith

/-- Uniform Riemann-sum upper bound on $\frac{1}{q} \log |T_{p,q}(x + i y)|$ on compact
vertical subintervals $[y_1, y_2] \subset (-\delta_0, \delta_0)$. -/
theorem trace_norm_upper_bound {δ₀ α y₁ y₂ η : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hy₁ : -δ₀ < y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ < δ₀) (hη : 0 < η) :
    ∃ (Q : ℕ) (Δ : ℝ), 0 < Q ∧ 0 < Δ ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → Nat.Coprime p.natAbs q →
        |α - (p : ℝ) / (q : ℝ)| < Δ →
        ∀ (x : ℝ), ∀ y ∈ Icc y₁ y₂,
          (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ ≤
            TransferCocycle.complexifiedLyapunov α A y + η := by
  obtain ⟨Q₀, Δ, hQ₀_pos, hΔ_pos, hbd⟩ :=
    complexIterate_norm_upper_bound (α := α) hA hy₁ hy₁₂ hy₂ (by linarith : 0 < η / 2)
  set Q : ℕ := max Q₀ (⌈2 * Real.log 2 / η⌉₊ + 1)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQ₀_pos (le_max_left _ _)
  refine ⟨Q, Δ, hQ_pos, hΔ_pos, fun p q hqQ hcop hαpq x y hy ↦ ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le hQ_pos hqQ
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hqQ₀ : Q₀ ≤ q := (le_max_left _ _).trans hqQ
  have hlog2 : (q : ℝ)⁻¹ * Real.log 2 ≤ η / 2 := by
    have h1 : (⌈2 * Real.log 2 / η⌉₊ : ℝ) ≤ (q : ℝ) := by
      have : ⌈2 * Real.log 2 / η⌉₊ + 1 ≤ q := (le_max_right _ _).trans hqQ
      exact_mod_cast (by omega : ⌈2 * Real.log 2 / η⌉₊ ≤ q)
    have h2 : 2 * Real.log 2 / η ≤ (q : ℝ) := (Nat.le_ceil _).trans h1
    have h3 := (div_le_iff₀ hη).mp h2
    rw [inv_mul_eq_div, div_le_iff₀ hqR_pos]
    linarith
  have htr_le : Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log 2 + Real.log ‖(TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q
        ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ := by
    set M : SL2ℂ := TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q
      ((x : ℂ) + (y : ℂ) * I)
    have hM1 : 1 ≤ ‖(M : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M
    by_cases h0 : (M : Mat2ℂ).trace = 0
    · dsimp only [rationalTrace]
      rw [h0, norm_zero, Real.log_zero]
      have hlogM : 0 ≤ Real.log ‖(M : Mat2ℂ)‖ := Real.log_nonneg hM1
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    · rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (norm_pos_iff.mpr h0) (norm_trace_le_two_mul_l2_opNorm (M : Mat2ℂ))
  have hiter := hbd p q hqQ₀ hcop hαpq x y hy
  have hmul := mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hqR_pos.le)
  rw [mul_add] at hmul
  linarith

end UniformUpperBound

end Dynamics
