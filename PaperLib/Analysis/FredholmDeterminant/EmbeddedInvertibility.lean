module

public import PaperLib.Analysis.FredholmDeterminant.EmbeddedSubalgebra
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Algebraic Laws, Conjugation Transfer, and Invertibility for Embedded Fredholm Determinants

This module establishes the algebraic and spectral theory of the extended trace `D.trace` and
Fredholm determinant `D.det` on an approximable continuously embedded subalgebra `D` of bounded
linear operators on a complex Banach space `B` (following Gohberg–Goldberg–Krupnik,
*Traces and Determinants of Linear Operators*, Birkhäuser 2000, Ch. II): linearity, cyclicity,
multiplicativity, Sylvester's identity, the open-unit-ball exponential-trace series, conjugation
transfer along `e : B₁ ≃L[ℂ] B₂`, the Fredholm invertibility criterion
`IsUnit (1 + A.op) ↔ D.det A ≠ 0 ↔ LinearMap.ker (1 + A.op) = ⊥`, and an infinite-dimensional
$\ell^1(\mathbb{N})$-diagonal example on `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

public section

open Filter Metric Topology

namespace ContinuousLinearMap.EmbeddedSubalgebra

/-! ### Algebraic laws and exponential-trace formula -/

section AlgebraicLaws
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : EmbeddedSubalgebra B}

/-- The extended trace vanishes at `0`. -/
theorem trace_zero (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) :
    D.trace 0 = 0 := by
  rw [trace_eq_finiteRankTrace hD hbdd D.zero_mem_finiteRankSet, Elem.op_zero, finiteRankTrace_zero]

/-- Additivity of the extended trace `D.trace`. -/
theorem trace_add (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A E : D.Elem) :
    D.trace (A + E) = D.trace A + D.trace E := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  obtain ⟨G, hGm, hGl⟩ := exists_seq_finiteRankSet_tendsto hD E
  refine tendsto_nhds_unique (tendsto_finiteRankTrace_of_tendsto hD hbdd
      (fun n ↦ D.add_mem_finiteRankSet (hFm n) (hGm n)) (hFl.add hGl))
    (((tendsto_finiteRankTrace_of_tendsto hD hbdd hFm hFl).add
      (tendsto_finiteRankTrace_of_tendsto hD hbdd hGm hGl)).congr fun n ↦ ?_)
  rw [Elem.op_add, finiteRankTrace_add ((D.mem_finiteRankSet_iff _).1 (hFm n))
    ((D.mem_finiteRankSet_iff _).1 (hGm n))]

/-- `ℂ`-homogeneity of the extended trace `D.trace`. -/
theorem trace_smul (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace)
    (c : ℂ) (A : D.Elem) : D.trace (c • A) = c * D.trace A := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  refine tendsto_nhds_unique (tendsto_finiteRankTrace_of_tendsto hD hbdd
      (fun n ↦ D.smul_mem_finiteRankSet c (hFm n)) (hFl.const_smul c))
    (((tendsto_finiteRankTrace_of_tendsto hD hbdd hFm hFl).const_mul c).congr fun n ↦ ?_)
  rw [Elem.op_smul, finiteRankTrace_smul c ((D.mem_finiteRankSet_iff _).1 (hFm n))]

/-- Negation law for `D.trace`. -/
theorem trace_neg (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A : D.Elem) :
    D.trace (-A) = -D.trace A := by simpa using trace_smul hD hbdd (-1 : ℂ) A

/-- Subtraction law for `D.trace`. -/
theorem trace_sub (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A E : D.Elem) :
    D.trace (A - E) = D.trace A - D.trace E := by
  rw [sub_eq_add_neg, trace_add hD hbdd, trace_neg hD hbdd, sub_eq_add_neg]

/-- Norm bound for `D.trace` from an explicit bound `M` on `D.finiteRankSet`. -/
theorem norm_trace_le (hD : D.IsApproximable) {M : ℝ} (hM : 0 ≤ M)
    (htr : ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖) (A : D.Elem) :
    ‖D.trace A‖ ≤ M * ‖A‖ := by
  have hbdd : D.HasBoundedFiniteRankTrace := D.hasBoundedFiniteRankTrace_iff.2 ⟨M, hM, htr⟩
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  exact le_of_tendsto_of_tendsto (tendsto_finiteRankTrace_of_tendsto hD hbdd hFm hFl).norm
    (hFl.norm.const_mul M) (Eventually.of_forall fun n ↦ htr (F n) (hFm n))

/-- The extended trace bundled as a continuous `ℂ`-linear functional `D.Elem →L[ℂ] ℂ`. -/
noncomputable def traceCLM (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) :
    D.Elem →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := D.trace, map_add' := trace_add hD hbdd,
      map_smul' := fun c A ↦ by simpa [smul_eq_mul] using trace_smul hD hbdd c A }
    (D.hasBoundedFiniteRankTrace_iff.1 hbdd).choose
    (norm_trace_le hD (D.hasBoundedFiniteRankTrace_iff.1 hbdd).choose_spec.1
      (D.hasBoundedFiniteRankTrace_iff.1 hbdd).choose_spec.2)

@[simp, grind =] theorem traceCLM_apply (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace)
    (A : D.Elem) : traceCLM hD hbdd A = D.trace A := by simp [traceCLM]

/-- Cyclicity of the extended trace: `D.trace (A * E) = D.trace (E * A)`. -/
theorem trace_mul_comm (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace)
    (A E : D.Elem) : D.trace (A * E) = D.trace (E * A) := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  obtain ⟨G, hGm, hGl⟩ := exists_seq_finiteRankSet_tendsto hD E
  refine tendsto_nhds_unique (tendsto_finiteRankTrace_of_tendsto hD hbdd
      (fun n ↦ D.mul_mem_finiteRankSet_left (hFm n) (G n)) (hFl.mul hGl))
    ((tendsto_finiteRankTrace_of_tendsto hD hbdd
      (fun n ↦ D.mul_mem_finiteRankSet_left (hGm n) (F n)) (hGl.mul hFl)).congr fun n ↦ ?_)
  rw [Elem.op_mul, Elem.op_mul,
    finiteRankTrace_mul_comm (Or.inl ((D.mem_finiteRankSet_iff _).1 (hGm n)))]

/-- Normalization of the extended determinant: `D.det 0 = 1`. -/
theorem det_zero [CompleteSpace B] (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) :
    D.det 0 = 1 := by
  rw [det_eq_finiteRankDet hD hbdd D.zero_mem_finiteRankSet, Elem.op_zero, finiteRankDet_zero]

/-- Multiplicativity of the extended determinant: `D.det (A + E + A * E) = D.det A * D.det E`. -/
theorem det_mul_formula [CompleteSpace B] (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) (A E : D.Elem) :
    D.det (A + E + A * E) = D.det A * D.det E := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  obtain ⟨G, hGm, hGl⟩ := exists_seq_finiteRankSet_tendsto hD E
  refine tendsto_nhds_unique (tendsto_finiteRankDet_of_tendsto hD hbdd
      (fun n ↦ D.add_mem_finiteRankSet (D.add_mem_finiteRankSet (hFm n) (hGm n))
        (D.mul_mem_finiteRankSet_left (hFm n) (G n))) ((hFl.add hGl).add (hFl.mul hGl)))
    (((tendsto_finiteRankDet_of_tendsto hD hbdd hFm hFl).mul
      (tendsto_finiteRankDet_of_tendsto hD hbdd hGm hGl)).congr fun n ↦ ?_)
  rw [Elem.op_add, Elem.op_add, Elem.op_mul,
    finiteRankDet_mul_formula ((D.mem_finiteRankSet_iff _).1 (hFm n))
      ((D.mem_finiteRankSet_iff _).1 (hGm n))]

/-- Sylvester determinant identity: `D.det (A * E) = D.det (E * A)`. -/
theorem det_mul_comm [CompleteSpace B] (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) (A E : D.Elem) : D.det (A * E) = D.det (E * A) := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  obtain ⟨G, hGm, hGl⟩ := exists_seq_finiteRankSet_tendsto hD E
  refine tendsto_nhds_unique (tendsto_finiteRankDet_of_tendsto hD hbdd
      (fun n ↦ D.mul_mem_finiteRankSet_left (hFm n) (G n)) (hFl.mul hGl))
    ((tendsto_finiteRankDet_of_tendsto hD hbdd
      (fun n ↦ D.mul_mem_finiteRankSet_left (hGm n) (F n)) (hGl.mul hFl)).congr fun n ↦ ?_)
  rw [Elem.op_mul, Elem.op_mul,
    finiteRankDet_mul_comm (Or.inl ((D.mem_finiteRankSet_iff _).1 (hGm n)))]

private lemma norm_neg_one_pow_div_add_one' (j : ℕ) :
    ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1))‖ = ((j : ℝ) + 1)⁻¹ := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
    show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast; rfl

private lemma summable_exp_trace_terms {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    {M r : ℝ} (hM : 0 ≤ M) (hr1 : r < 1)
    (htr : ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖) {X : D.Elem} (hXr : ‖X‖ ≤ r) :
    Summable (fun j : ℕ ↦ ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc X j)‖) := by
  refine ((summable_geometric_of_lt_one ((norm_nonneg X).trans hXr) hr1).mul_left
    (M * r)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, norm_neg_one_pow_div_add_one']
  have htrj : ‖D.trace (D.powSucc X j)‖ ≤ M * r ^ (j + 1) :=
    (norm_trace_le hD hM htr _).trans <| mul_le_mul_of_nonneg_left
      ((D.norm_powSucc_le X j).trans (pow_le_pow_left₀ (norm_nonneg X) hXr _)) hM
  calc ((j : ℝ) + 1)⁻¹ * ‖D.trace (D.powSucc X j)‖ ≤ 1 * (M * r ^ (j + 1)) :=
        mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])) htrj
          (norm_nonneg _) zero_le_one
    _ = (M * r) * r ^ j := by rw [pow_succ']; ring

/-- **Open unit ball exponential-trace formula.** For `‖A‖ < 1`, the power-trace series converges
absolutely and its exponential equals `D.det A`. -/
theorem det_eq_exp_tsum_trace [CompleteSpace B] (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) {A : D.Elem} (hA : ‖A‖ < 1) :
    Summable (fun j : ℕ ↦ ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc A j)‖) ∧
    D.det A = Complex.exp (∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc A j)) := by
  obtain ⟨M, hM, htr⟩ := D.hasBoundedFiniteRankTrace_iff.1 hbdd
  obtain ⟨r, hAr, hr1⟩ := exists_between hA
  have hr_nn : 0 ≤ r := (norm_nonneg A).trans hAr.le
  have hgeom := summable_geometric_of_lt_one hr_nn hr1
  have hsumA := summable_exp_trace_terms hD hM hr1 htr hAr.le
  refine ⟨hsumA, ?_⟩
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  have hF_ev : ∀ᶠ n in atTop, ‖F n‖ < r := hFl.norm.eventually (gt_mem_nhds hAr)
  let S (X : D.Elem) : ℂ := ∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc X j)
  have hS_lim : Tendsto (fun n ↦ S (F n)) atTop (𝓝 (S A)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h1r : 0 < 1 - r := sub_pos.2 hr1
    let C₀ : ℝ := M / (1 - r) + 1
    have hC₀ : 0 < C₀ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hF_ev.and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hFl).eventually (gt_mem_nhds (div_pos hε hC₀))))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hFn_lt, hFn_dist⟩ := hN n hn
    have hsub : S (F n) - S A = ∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) *
        D.trace (D.powSucc (F n) j - D.powSucc A j) := by
      dsimp [S]
      rw [← (summable_exp_trace_terms hD hM hr1 htr hFn_lt.le).of_norm.tsum_sub hsumA.of_norm]
      congr 1; ext j; rw [← mul_sub, trace_sub hD hbdd]
    have hterm (j : ℕ) :
        ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc (F n) j - D.powSucc A j)‖ ≤
          (M * ‖F n - A‖) * r ^ j := by
      rw [norm_mul, norm_neg_one_pow_div_add_one']
      have hd := (norm_trace_le hD hM htr _).trans
        (mul_le_mul_of_nonneg_left (D.norm_powSucc_sub_powSucc_le hFn_lt.le hAr.le j) hM)
      have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
      calc ((j : ℝ) + 1)⁻¹ * ‖D.trace (D.powSucc (F n) j - D.powSucc A j)‖
          ≤ ((j : ℝ) + 1)⁻¹ * (M * (((j : ℝ) + 1) * r ^ j * ‖F n - A‖)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (M * ‖F n - A‖) * r ^ j := by field_simp [hjne]
    have hmaj := hgeom.mul_left (M * ‖F n - A‖)
    have hsn := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [dist_eq_norm, hsub]
    calc ‖∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * D.trace (D.powSucc (F n) j - D.powSucc A j)‖
        ≤ ∑' j : ℕ, (M * ‖F n - A‖) * r ^ j :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hmaj)
      _ = (M / (1 - r)) * ‖F n - A‖ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr1]; ring
      _ < C₀ * (ε / C₀) := (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hFn_dist hC₀)
      _ = ε := mul_div_cancel₀ ε hC₀.ne'
  refine tendsto_nhds_unique (tendsto_finiteRankDet_of_tendsto hD hbdd hFm hFl)
    (((Complex.continuous_exp.continuousAt.tendsto).comp hS_lim).congr' ?_)
  filter_upwards [hF_ev] with n hFn_lt
  obtain ⟨C, hC, hop⟩ := D.exists_opNorm_op_le
  have hFn_fin : ((F n).op : B →ₗ[ℂ] B).HasFiniteRange := (D.mem_finiteRankSet_iff _).1 (hFm n)
  have hroots : have : FiniteDimensional ℂ (LinearMap.range ((F n).op : B →ₗ[ℂ] B)) :=
      Module.Finite.iff_fg.2 hFn_fin
    ∀ μ ∈ (((F n).op : B →ₗ[ℂ] B).restrict (p := LinearMap.range ((F n).op : B →ₗ[ℂ] B))
      fun x _ ↦ LinearMap.mem_range_self _ x).charpoly.roots, ‖μ‖ ≤ ‖F n‖ := by
    have : FiniteDimensional ℂ (LinearMap.range ((F n).op : B →ₗ[ℂ] B)) :=
      Module.Finite.iff_fg.2 hFn_fin
    exact norm_root_charpoly_le_of_pow_opNorm_le (M := LinearMap.range ((F n).op : B →ₗ[ℂ] B))
      le_rfl (r := ‖F n‖) (C := C) (norm_nonneg (F n)) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
        calc ‖(F n).op ^ (m + 1)‖ = ‖(D.powSucc (F n) m).op‖ := by rw [D.op_powSucc]
          _ ≤ C * ‖F n‖ ^ (m + 1) := (hop _).trans
              (mul_le_mul_of_nonneg_left (D.norm_powSucc_le (F n) m) hC.le)
  symm
  simpa [S, D.op_powSucc, trace_eq_finiteRankTrace hD hbdd
    (D.powSucc_mem_finiteRankSet (hFm n) _)] using (finiteRankDet_smul_eq_exp_tsum_trace
    (F := (F n).op) hFn_fin (r := ‖F n‖) hroots (z := 1) (by simpa using hFn_lt.trans hr1)).2

/-- Nonvanishing of `D.det` on the open unit ball `‖A‖ < 1`. -/
theorem det_ne_zero_of_norm_lt_one [CompleteSpace B] (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) {A : D.Elem} (hA : ‖A‖ < 1) : D.det A ≠ 0 := by
  rw [(det_eq_exp_tsum_trace hD hbdd hA).2]; exact Complex.exp_ne_zero _
end AlgebraicLaws

/-! ### Conjugation transfer along continuous linear equivalences -/

section ConjugationTransfer
variable {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]

private def conjOp (e : B₁ ≃L[ℂ] B₂) (T : B₁ →L[ℂ] B₁) : B₂ →L[ℂ] B₂ :=
  (e : B₁ →L[ℂ] B₂).comp (T.comp (e.symm : B₂ →L[ℂ] B₁))

private lemma conjOp_symm (e : B₁ ≃L[ℂ] B₂) (T : B₁ →L[ℂ] B₁) :
    conjOp e.symm (conjOp e T) = T := by ext x; simp [conjOp]

private lemma conjOp_conjOp_symm (e : B₁ ≃L[ℂ] B₂) (T : B₂ →L[ℂ] B₂) :
    conjOp e (conjOp e.symm T) = T := by ext x; simp [conjOp]

private lemma conjOp_zero (e : B₁ ≃L[ℂ] B₂) : conjOp e 0 = 0 := by ext x; simp [conjOp]

private lemma conjOp_add (e : B₁ ≃L[ℂ] B₂) (S T : B₁ →L[ℂ] B₁) :
    conjOp e (S + T) = conjOp e S + conjOp e T := by ext x; simp [conjOp]

private lemma conjOp_smul (e : B₁ ≃L[ℂ] B₂) (c : ℂ) (T : B₁ →L[ℂ] B₁) :
    conjOp e (c • T) = c • conjOp e T := by ext x; simp [conjOp]

private lemma conjOp_mul (e : B₁ ≃L[ℂ] B₂) (S T : B₁ →L[ℂ] B₁) :
    conjOp e (S * T) = conjOp e S * conjOp e T := by ext x; simp [conjOp]

/-- Pushforward of `D : EmbeddedSubalgebra B₁` along `e : B₁ ≃L[ℂ] B₂`, consisting of operators
`e ∘L A ∘L e.symm` with norm `‖e ∘L A ∘L e.symm‖ = ‖A‖`. -/
def mapConj (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂) : EmbeddedSubalgebra B₂ where
  carrier := {T : B₂ →L[ℂ] B₂ | conjOp e.symm T ∈ D.toNonUnitalSubalgebra}
  zero_mem' := by simp [conjOp_zero]
  add_mem' {S T} hS hT := by
    change conjOp e.symm (S + T) ∈ D.toNonUnitalSubalgebra
    rw [conjOp_add]; exact D.toNonUnitalSubalgebra.add_mem hS hT
  smul_mem' c {T} hT := by
    change conjOp e.symm (c • T) ∈ D.toNonUnitalSubalgebra
    rw [conjOp_smul]; exact D.toNonUnitalSubalgebra.smul_mem c hT
  mul_mem' {S T} hS hT := by
    change conjOp e.symm (S * T) ∈ D.toNonUnitalSubalgebra
    rw [conjOp_mul]; exact D.toNonUnitalSubalgebra.mul_mem hS hT
  algebraNorm T := D.algebraNorm ⟨conjOp e.symm T.1, T.2⟩
  algebraNorm_eq_zero_iff T := by
    rw [D.algebraNorm_eq_zero_iff]
    refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ Subtype.ext (by simp [h, conjOp_zero])⟩
    have h0 : conjOp e.symm T.1 = 0 := congrArg Subtype.val h
    rw [← conjOp_conjOp_symm e T.1, h0, conjOp_zero]; rfl
  algebraNorm_add_le S T := by
    have h : (⟨conjOp e.symm (S + T).1, (S + T).2⟩ : D.toNonUnitalSubalgebra) =
        ⟨conjOp e.symm S.1, S.2⟩ + ⟨conjOp e.symm T.1, T.2⟩ := Subtype.ext (conjOp_add e.symm _ _)
    rw [h]; exact D.algebraNorm_add_le _ _
  algebraNorm_smul c T := by
    have h : (⟨conjOp e.symm (c • T).1, (c • T).2⟩ : D.toNonUnitalSubalgebra) =
        c • (⟨conjOp e.symm T.1, T.2⟩ : D.toNonUnitalSubalgebra) :=
      Subtype.ext (conjOp_smul e.symm c _)
    rw [h]; exact D.algebraNorm_smul c _
  exists_opNorm_le := by
    obtain ⟨C, hC, hle⟩ := D.exists_opNorm_le
    let K : ℝ := C * ‖(e : B₁ →L[ℂ] B₂)‖ * ‖(e.symm : B₂ →L[ℂ] B₁)‖ + 1
    refine ⟨K, by positivity, fun T ↦ ?_⟩
    have hnn : 0 ≤ D.algebraNorm ⟨conjOp e.symm T.1, T.2⟩ := by
      simpa [Elem.norm_eq_algebraNorm] using norm_nonneg (⟨⟨conjOp e.symm T.1, T.2⟩⟩ : D.Elem)
    conv_lhs => rw [(conjOp_conjOp_symm e T.1).symm]
    calc ‖(e : B₁ →L[ℂ] B₂).comp ((conjOp e.symm T.1).comp (e.symm : B₂ →L[ℂ] B₁))‖
        ≤ ‖(e : B₁ →L[ℂ] B₂)‖ * ((C * D.algebraNorm ⟨conjOp e.symm T.1, T.2⟩) *
            ‖(e.symm : B₂ →L[ℂ] B₁)‖) :=
          (opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hle ⟨conjOp e.symm T.1, T.2⟩) (norm_nonneg _)))
            (norm_nonneg _)
      _ = (C * ‖(e : B₁ →L[ℂ] B₂)‖ * ‖(e.symm : B₂ →L[ℂ] B₁)‖) *
            D.algebraNorm ⟨conjOp e.symm T.1, T.2⟩ := by ring
      _ ≤ K * D.algebraNorm ⟨conjOp e.symm T.1, T.2⟩ :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hnn
  algebraNorm_mul_le S T := by
    have h : (⟨conjOp e.symm (S * T).1, (S * T).2⟩ : D.toNonUnitalSubalgebra) =
        ⟨conjOp e.symm S.1, S.2⟩ * ⟨conjOp e.symm T.1, T.2⟩ := Subtype.ext (conjOp_mul e.symm _ _)
    rw [h]; exact D.algebraNorm_mul_le _ _

private lemma mem_mapConj_iff (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂) (T : B₂ →L[ℂ] B₂) :
    T ∈ (D.mapConj e).toNonUnitalSubalgebra ↔ conjOp e.symm T ∈ D.toNonUnitalSubalgebra := Iff.rfl

private lemma mapConj_algebraNorm (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂)
    (T : (D.mapConj e).toNonUnitalSubalgebra) : (D.mapConj e).algebraNorm T =
      D.algebraNorm ⟨conjOp e.symm T.1, (mem_mapConj_iff D e T.1).1 T.2⟩ := rfl

/-- Isometric `ℂ`-linear equivalence `D.Elem ≃ₗᵢ[ℂ] (D.mapConj e).Elem` induced by conjugation. -/
def mapConjEquiv (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂) :
    D.Elem ≃ₗᵢ[ℂ] (D.mapConj e).Elem where
  toFun A := Elem.mkOfMem (conjOp e A.op)
    ((mem_mapConj_iff D e _).2 (by rw [conjOp_symm]; exact A.op_mem))
  invFun T := Elem.mkOfMem (conjOp e.symm T.op) ((mem_mapConj_iff D e T.op).1 T.op_mem)
  left_inv A := Elem.op_injective (by simp [Elem.op_mkOfMem, conjOp_symm])
  right_inv T := Elem.op_injective (by simp [Elem.op_mkOfMem, conjOp_conjOp_symm])
  map_add' A E := Elem.op_injective (by simp [Elem.op_mkOfMem, conjOp_add])
  map_smul' c A := Elem.op_injective (by simp [Elem.op_mkOfMem, conjOp_smul])
  norm_map' A := by
    let B : (D.mapConj e).Elem := Elem.mkOfMem (conjOp e A.op)
      ((mem_mapConj_iff D e _).2 (by rw [conjOp_symm]; exact A.op_mem))
    change ‖B‖ = ‖A‖; rw [Elem.norm_eq_algebraNorm, Elem.norm_eq_algebraNorm, mapConj_algebraNorm]
    congr 1; apply Subtype.ext
    rw [Subtype.coe_mk, ← Elem.op_def, Elem.op_mkOfMem, conjOp_symm, Elem.op_def]

@[simp, grind =] theorem op_mapConjEquiv (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂)
    (A : D.Elem) :
    (D.mapConjEquiv e A).op = (e : B₁ →L[ℂ] B₂).comp (A.op.comp (e.symm : B₂ →L[ℂ] B₁)) :=
  Elem.op_mkOfMem (conjOp e A.op) _

@[simp, grind =] theorem op_mapConjEquiv_symm (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂)
    (T : (D.mapConj e).Elem) : ((D.mapConjEquiv e).symm T).op =
      (e.symm : B₂ →L[ℂ] B₁).comp (T.op.comp (e : B₁ →L[ℂ] B₂)) :=
  Elem.op_mkOfMem (conjOp e.symm T.op) _

/-- Conjugation transfer `mapConjEquiv` is multiplicative. -/
theorem mapConjEquiv_mul (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂) (A E : D.Elem) :
    D.mapConjEquiv e (A * E) = D.mapConjEquiv e A * D.mapConjEquiv e E :=
  Elem.op_injective (by
    rw [op_mapConjEquiv, Elem.op_mul, Elem.op_mul, op_mapConjEquiv, op_mapConjEquiv]
    exact conjOp_mul e A.op E.op)

/-- Conjugation transfer preserves membership in the finite-rank ideal `finiteRankSet`. -/
theorem mapConjEquiv_mem_finiteRankSet_iff (D : EmbeddedSubalgebra B₁) (e : B₁ ≃L[ℂ] B₂)
    (A : D.Elem) : D.mapConjEquiv e A ∈ (D.mapConj e).finiteRankSet ↔ A ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, mem_finiteRankSet_iff, op_mapConjEquiv]
  let T : B₂ →L[ℂ] B₂ := (e : B₁ →L[ℂ] B₂).comp (A.op.comp (e.symm : B₂ →L[ℂ] B₁))
  change (T : B₂ →ₗ[ℂ] B₂).HasFiniteRange ↔ (A.op : B₁ →ₗ[ℂ] B₁).HasFiniteRange
  constructor <;> intro h
  · have : FiniteDimensional ℂ (LinearMap.range (T : B₂ →ₗ[ℂ] B₂)) := Module.Finite.iff_fg.2 h
    have : FiniteDimensional ℂ (LinearMap.range (A.op : B₁ →ₗ[ℂ] B₁)) :=
      Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range (T : B₂ →ₗ[ℂ] B₂)).map
        (e.symm : B₂ →ₗ[ℂ] B₁)) fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨e (A.op x), ⟨e x, by simp [T]⟩, by simp⟩
    exact Module.Finite.iff_fg.1 inferInstance
  · have : FiniteDimensional ℂ (LinearMap.range (A.op : B₁ →ₗ[ℂ] B₁)) := Module.Finite.iff_fg.2 h
    have : FiniteDimensional ℂ (LinearMap.range (T : B₂ →ₗ[ℂ] B₂)) :=
      Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range (A.op : B₁ →ₗ[ℂ] B₁)).map
        (e : B₁ →ₗ[ℂ] B₂)) fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨A.op (e.symm y), ⟨e.symm y, rfl⟩, rfl⟩
    exact Module.Finite.iff_fg.1 inferInstance

/-- Conjugation preserves approximability. -/
theorem isApproximable_mapConj {D : EmbeddedSubalgebra B₁} (e : B₁ ≃L[ℂ] B₂)
    (hD : D.IsApproximable) : (D.mapConj e).IsApproximable := by
  rw [isApproximable_iff] at hD ⊢; intro T ε hε
  obtain ⟨F, hFm, hFd⟩ := hD ((D.mapConjEquiv e).symm T) ε hε
  refine ⟨D.mapConjEquiv e F, (mapConjEquiv_mem_finiteRankSet_iff D e F).2 hFm, ?_⟩
  rwa [← (D.mapConjEquiv e).norm_map ((D.mapConjEquiv e).symm T - F), map_sub,
    LinearIsometryEquiv.apply_symm_apply] at hFd

/-- Conjugation preserves boundedness of the finite-rank trace. -/
theorem hasBoundedFiniteRankTrace_mapConj {D : EmbeddedSubalgebra B₁} (e : B₁ ≃L[ℂ] B₂)
    (hbdd : D.HasBoundedFiniteRankTrace) : (D.mapConj e).HasBoundedFiniteRankTrace := by
  obtain ⟨M, hM, htr⟩ := D.hasBoundedFiniteRankTrace_iff.1 hbdd
  refine (D.mapConj e).hasBoundedFiniteRankTrace_iff.2 ⟨M, hM, fun G hG ↦ ?_⟩
  let F : D.Elem := (D.mapConjEquiv e).symm G
  have hFm : F ∈ D.finiteRankSet := by
    rwa [← mapConjEquiv_mem_finiteRankSet_iff D e F, (D.mapConjEquiv e).apply_symm_apply]
  rw [← (D.mapConjEquiv e).apply_symm_apply G, op_mapConjEquiv, finiteRankTrace_conj e F.op,
    (D.mapConjEquiv e).norm_map]
  exact htr F hFm

/-- Conjugation preserves continuous extendability of the finite-rank determinant. -/
theorem hasContinuousDetExtension_mapConj {D : EmbeddedSubalgebra B₁} (e : B₁ ≃L[ℂ] B₂)
    (hext : D.HasContinuousDetExtension) : (D.mapConj e).HasContinuousDetExtension := by
  obtain ⟨Δ, hΔ_cont, hΔ_eq⟩ := D.hasContinuousDetExtension_iff.1 hext
  refine (D.mapConj e).hasContinuousDetExtension_iff.2
    ⟨Δ ∘ (D.mapConjEquiv e).symm, hΔ_cont.comp (D.mapConjEquiv e).symm.continuous, fun G hG ↦ ?_⟩
  let F : D.Elem := (D.mapConjEquiv e).symm G
  have hFm : F ∈ D.finiteRankSet := by
    rwa [← mapConjEquiv_mem_finiteRankSet_iff D e F, (D.mapConjEquiv e).apply_symm_apply]
  change Δ F = finiteRankDet G.op
  rw [hΔ_eq F hFm, ← (D.mapConjEquiv e).apply_symm_apply G, op_mapConjEquiv,
    finiteRankDet_conj e F.op]

/-- Conjugation invariance of the extended trace. -/
theorem trace_mapConjEquiv {D : EmbeddedSubalgebra B₁} (e : B₁ ≃L[ℂ] B₂)
    (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A : D.Elem) :
    (D.mapConj e).trace (D.mapConjEquiv e A) = D.trace A := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  refine tendsto_nhds_unique (tendsto_finiteRankTrace_of_tendsto (isApproximable_mapConj e hD)
      (hasBoundedFiniteRankTrace_mapConj e hbdd)
      (fun n ↦ (mapConjEquiv_mem_finiteRankSet_iff D e (F n)).2 (hFm n))
      ((D.mapConjEquiv e).continuous.continuousAt.tendsto.comp hFl))
    ((tendsto_finiteRankTrace_of_tendsto hD hbdd hFm hFl).congr fun n ↦ ?_)
  rw [op_mapConjEquiv]; exact (finiteRankTrace_conj e (F n).op).symm

/-- Conjugation invariance of the extended determinant. -/
theorem det_mapConjEquiv [CompleteSpace B₁] [CompleteSpace B₂] {D : EmbeddedSubalgebra B₁}
    (e : B₁ ≃L[ℂ] B₂) (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A : D.Elem) :
    (D.mapConj e).det (D.mapConjEquiv e A) = D.det A := by
  obtain ⟨F, hFm, hFl⟩ := exists_seq_finiteRankSet_tendsto hD A
  refine tendsto_nhds_unique (tendsto_finiteRankDet_of_tendsto (isApproximable_mapConj e hD)
      (hasBoundedFiniteRankTrace_mapConj e hbdd)
      (fun n ↦ (mapConjEquiv_mem_finiteRankSet_iff D e (F n)).2 (hFm n))
      ((D.mapConjEquiv e).continuous.continuousAt.tendsto.comp hFl))
    ((tendsto_finiteRankDet_of_tendsto hD hbdd hFm hFl).congr fun n ↦ ?_)
  rw [op_mapConjEquiv]; exact (finiteRankDet_conj e (F n).op).symm
end ConjugationTransfer

/-! ### Fredholm invertibility criterion on approximable embedded subalgebras -/

section InvertibilityCriterion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
private lemma hasFiniteRange_of_le {F : B →L[ℂ] B} {W : Submodule ℂ B} [FiniteDimensional ℂ W]
    (hle : LinearMap.range (F : B →ₗ[ℂ] B) ≤ W) : (F : B →ₗ[ℂ] B).HasFiniteRange :=
  have : FiniteDimensional ℂ (LinearMap.range (F : B →ₗ[ℂ] B)) :=
    Submodule.finiteDimensional_of_le hle
  Module.Finite.iff_fg.1 inferInstance

private lemma continuous_finiteRankDet_mul_left' {F₀ : B →L[ℂ] B}
    (hF₀ : (F₀ : B →ₗ[ℂ] B).HasFiniteRange) :
    Continuous (fun T : B →L[ℂ] B ↦ finiteRankDet (F₀ * T)) := by
  let W : Submodule ℂ B := LinearMap.range (F₀ : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.2 hF₀
  let b := Module.finBasis ℂ W
  let matMap : (B →L[ℂ] B) → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    fun T ↦ Matrix.of fun i j ↦ b.repr ⟨(1 + F₀ * T) (b j).1, W.add_mem (b j).2 ⟨T (b j).1, rfl⟩⟩ i
  have hdet_eq (T : B →L[ℂ] B) : finiteRankDet (F₀ * T) = (matMap T).det := by
    rw [finiteRankDet_eq_det_restrict (M := W) (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨T x, rfl⟩),
      ← LinearMap.det_toMatrix b]
    congr 1; ext i j; simp only [matMap, Matrix.of_apply, LinearMap.toMatrix_apply]; rfl
  rw [show (fun T : B →L[ℂ] B ↦ finiteRankDet (F₀ * T)) = Matrix.det ∘ matMap from funext hdet_eq]
  exact Continuous.matrix_det <| continuous_matrix fun i j ↦
    (b.coord i).toContinuousLinearMap.continuous.comp
      (((ContinuousLinearMap.apply ℂ B (b j).1).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).subtype_mk _)

private lemma neg_pow_clm (T : B →L[ℂ] B) (k : ℕ) : (-T) ^ k = ((-1 : ℂ) ^ k) • T ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, mul_neg, smul_mul_assoc, mul_neg, mul_one, neg_smul, pow_succ]

private lemma exists_finrank_unit_factorization [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A : D.Elem) :
    ∃ (H : B →L[ℂ] B) (R : D.Elem),
      (H : B →ₗ[ℂ] B).HasFiniteRange ∧ ‖R‖ < 1 ∧ IsUnit (1 + R.op) ∧
        1 + A.op = (1 + H) * (1 + R.op) ∧ D.det A = finiteRankDet H * D.det R := by
  obtain ⟨C, hC, hop⟩ := D.exists_opNorm_op_le
  let ρ : ℝ := min (1 / 2) (1 / (2 * C))
  obtain ⟨F₀, hF₀, hAF₀⟩ := (isApproximable_iff D).1 hD A ρ (lt_min (by norm_num) (by positivity))
  have hF₀_fin : (F₀.op : B →ₗ[ℂ] B).HasFiniteRange := (D.mem_finiteRankSet_iff _).1 hF₀
  let R : D.Elem := A - F₀
  have hR_lt : ‖R‖ < 1 := hAF₀.trans_le ((min_le_left _ _).trans (by norm_num))
  have hR_op_lt : ‖R.op‖ < 1 := by
    calc ‖R.op‖ ≤ C * (1 / (2 * C)) := (hop R).trans <| (mul_lt_mul_of_pos_left hAF₀ hC).le.trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
      _ < 1 := by field_simp [hC.ne']; norm_num
  have hunitR : IsUnit (1 + R.op) := by
    rw [show (1 + R.op : B →L[ℂ] B) = 1 - (-R.op) by simp [sub_eq_add_neg]]
    exact isUnit_one_sub_of_norm_lt_one (by simpa using hR_op_lt)
  let invR : B →L[ℂ] B := Ring.inverse (1 + R.op)
  let H : B →L[ℂ] B := F₀.op * invR
  have hH_fin : (H : B →ₗ[ℂ] B).HasFiniteRange := by
    have : FiniteDimensional ℂ (LinearMap.range (F₀.op : B →ₗ[ℂ] B)) :=
      Module.Finite.iff_fg.2 hF₀_fin
    exact hasFiniteRange_of_le (W := LinearMap.range (F₀.op : B →ₗ[ℂ] B)) fun _ ⟨x, hx⟩ ↦
      hx ▸ ⟨invR x, rfl⟩
  have hfact_op : 1 + A.op = (1 + H) * (1 + R.op) := by
    calc 1 + A.op = 1 + R.op + F₀.op * (invR * (1 + R.op)) := by
          rw [Ring.inverse_mul_cancel _ hunitR]; simp [R]; abel
      _ = (1 + H) * (1 + R.op) := by dsimp [H]; rw [add_mul, one_mul, mul_assoc]
  let Hseq (N : ℕ) : D.Elem :=
    F₀ + ∑ k ∈ Finset.range N, ((-1 : ℂ) ^ (k + 1)) • (F₀ * D.powSucc R k)
  have hHseq_mem (N : ℕ) : Hseq N ∈ D.finiteRankSet :=
    D.add_mem_finiteRankSet hF₀ <| D.sum_mem_finiteRankSet _ _ fun _ _ ↦
      D.smul_mem_finiteRankSet _ (D.mul_mem_finiteRankSet_left hF₀ _)
  have hHseq_op (N : ℕ) : (Hseq N).op = F₀.op * ∑ k ∈ Finset.range (N + 1), (-R.op) ^ k := by
    dsimp [Hseq]
    rw [Elem.op_add, Elem.op_sum, Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Elem.op_smul, Elem.op_mul, D.op_powSucc, neg_pow_clm, mul_smul_comm]
  have hHseq_mul (N : ℕ) :
      Hseq N + R + Hseq N * R = A + ((-1 : ℂ) ^ N) • (F₀ * D.powSucc R N) := by
    apply Elem.op_injective
    rw [Elem.op_add, Elem.op_add, Elem.op_mul, hHseq_op N, Elem.op_add, Elem.op_smul,
      Elem.op_mul, D.op_powSucc]
    let S := ∑ k ∈ Finset.range (N + 1), (-R.op) ^ k
    have hteles : S * (1 + R.op) = 1 - (-R.op) ^ (N + 1) := by
      simpa [S, sub_eq_add_neg] using geom_sum_mul_neg (-R.op) (N + 1)
    calc F₀.op * S + R.op + (F₀.op * S) * R.op
        = F₀.op * (S * (1 + R.op)) + R.op := by
            rw [mul_add, mul_one, mul_add, ← mul_assoc, add_right_comm]
      _ = F₀.op + R.op - F₀.op * (-R.op) ^ (N + 1) := by rw [hteles, mul_sub, mul_one]; abel
      _ = A.op + ((-1 : ℂ) ^ N) • (F₀.op * R.op ^ (N + 1)) := by
          rw [neg_pow_clm, mul_smul_comm, pow_succ, mul_neg, mul_one, neg_smul, sub_neg_eq_add]
          simp [R]
  have hrem : Tendsto (fun N ↦ ((-1 : ℂ) ^ N) • (F₀ * D.powSucc R N)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (g := fun N ↦ ‖F₀‖ * ‖R‖ ^ (N + 1)) (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (D.norm_powSucc_le R N) (norm_nonneg _))
    · simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg R) hR_lt).comp
        (tendsto_add_atTop_nat 1)).const_mul ‖F₀‖
  have hlhs_lim : Tendsto (fun N ↦ D.det (A + ((-1 : ℂ) ^ N) • (F₀ * D.powSucc R N)))
      atTop (𝓝 (D.det A)) :=
    (continuous_det hD hbdd).continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := A)).add hrem)
  have hsum_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), (-R.op) ^ k) atTop (𝓝 invR) := by
    have hhas : HasSum (fun k : ℕ ↦ (-R.op) ^ k) invR := by
      dsimp [invR]; rw [show (1 + R.op : B →L[ℂ] B) = 1 - (-R.op) by simp [sub_eq_add_neg]]
      exact hasSum_geom_series_inverse (-R.op) (by simpa using hR_op_lt)
    exact hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrhs_lim : Tendsto (fun N ↦ finiteRankDet (Hseq N).op * D.det R)
      atTop (𝓝 (finiteRankDet H * D.det R)) :=
    ((((continuous_finiteRankDet_mul_left' hF₀_fin).continuousAt.tendsto.comp hsum_lim).congr
      fun N ↦ by simp only [Function.comp_apply, hHseq_op N])).mul tendsto_const_nhds
  refine ⟨H, R, hH_fin, hR_lt, hunitR, hfact_op, tendsto_nhds_unique hlhs_lim (hrhs_lim.congr ?_)⟩
  intro N
  rw [← det_eq_finiteRankDet hD hbdd (hHseq_mem N), ← det_mul_formula hD hbdd (Hseq N) R, hHseq_mul]

/-- **Fredholm invertibility criterion on approximable embedded subalgebras** (under bounded
finite-rank trace): `1 + A.op` is invertible in `B →L[ℂ] B` if and only if `D.det A ≠ 0`. -/
theorem isUnit_one_add_iff_det_ne_zero_of_hasBoundedFiniteRankTrace [CompleteSpace B]
    {D : EmbeddedSubalgebra B} (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace)
    (A : D.Elem) : IsUnit (1 + A.op) ↔ D.det A ≠ 0 := by
  obtain ⟨H, R, hH_fin, hR_lt, hunitR, hfact, hdet⟩ := exists_finrank_unit_factorization hD hbdd A
  rw [hfact, hdet, mul_ne_zero_iff, and_iff_left (det_ne_zero_of_norm_lt_one hD hbdd hR_lt),
    ← isUnit_one_add_iff_finiteRankDet_ne_zero hH_fin]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul hunitR⟩
  obtain ⟨u, hu⟩ := hunitR; simpa [mul_assoc, ← hu] using h.mul u⁻¹.isUnit

/-- **Fredholm invertibility criterion on approximable embedded subalgebras**: under
`D.HasContinuousDetExtension`, `1 + A.op` is invertible in `B →L[ℂ] B` iff `D.det A ≠ 0`. -/
theorem isUnit_one_add_iff_det_ne_zero [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension) (A : D.Elem) :
    IsUnit (1 + A.op) ↔ D.det A ≠ 0 :=
  isUnit_one_add_iff_det_ne_zero_of_hasBoundedFiniteRankTrace hD
    ((D.hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace hD).1 hext) A

/-- **Fredholm alternative on approximable embedded subalgebras**: `1 + A.op` is invertible in
`B →L[ℂ] B` if and only if `ker (1 + A.op) = ⊥`. -/
theorem isUnit_one_add_iff_ker_eq_bot [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension) (A : D.Elem) :
    IsUnit (1 + A.op) ↔ LinearMap.ker ((1 + A.op : B →L[ℂ] B) : B →ₗ[ℂ] B) = ⊥ := by
  have hbdd := (D.hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace hD).1 hext
  obtain ⟨H, R, hH_fin, _, hunitR, hfact, _⟩ := exists_finrank_unit_factorization hD hbdd A
  refine ⟨fun h ↦ LinearMap.ker_eq_bot.2 (ContinuousLinearMap.isUnit_iff_bijective.1 h).1,
    fun hker ↦ ?_⟩
  have hinjA := LinearMap.ker_eq_bot.1 hker
  have hbijR := ContinuousLinearMap.isUnit_iff_bijective.1 hunitR
  have hinjH : Function.Injective ((1 + H : B →L[ℂ] B) : B → B) := fun y₁ y₂ hy ↦ by
    obtain ⟨x₁, rfl⟩ := hbijR.2 y₁; obtain ⟨x₂, rfl⟩ := hbijR.2 y₂
    exact congrArg ((1 + R.op : B →L[ℂ] B) : B → B)
      (hinjA (by simpa [hfact, mul_apply_eq_comp] using hy))
  let W : Submodule ℂ B := LinearMap.range (H : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.2 hH_fin
  have hdetH : finiteRankDet H ≠ 0 := by
    rw [finiteRankDet_eq_det_restrict (M := W) le_rfl]
    refine mt LinearMap.det_eq_zero_iff_ker_ne_bot.1 (not_not.2 (LinearMap.ker_eq_bot.2 ?_))
    exact fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (hinjH (congrArg Subtype.val h))
  rw [hfact]; exact ((isUnit_one_add_iff_finiteRankDet_ne_zero hH_fin).2 hdetH).mul hunitR

/-- **Vanishing determinant criterion**: `D.det A = 0` iff `∃ x ≠ 0, (1 + A.op) x = 0`. -/
theorem det_eq_zero_iff_exists_ker_ne_zero [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension) (A : D.Elem) :
    D.det A = 0 ↔ ∃ x : B, x ≠ 0 ∧ (1 + A.op) x = 0 := by
  have hiff : D.det A = 0 ↔ ¬ IsUnit (1 + A.op) := by
    simpa [not_not] using (isUnit_one_add_iff_det_ne_zero hD hext A).not.symm
  rw [hiff, isUnit_one_add_iff_ker_eq_bot hD hext A, ← Ne.eq_def, Submodule.ne_bot_iff]
  exact ⟨fun ⟨x, hker, hne⟩ ↦ ⟨x, hne, hker⟩, fun ⟨x, hne, hker⟩ ↦ ⟨x, hker, hne⟩⟩
end InvertibilityCriterion

/-! ### Concrete infinite-dimensional $\ell^1$-diagonal example on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section L1DiagonalWitness
private abbrev H₂ : Type := lp (fun _ : ℕ ↦ ℂ) 2

private abbrev L₁ : Type := lp (fun _ : ℕ ↦ ℂ) 1

private noncomputable abbrev l2Basis (n : ℕ) : H₂ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

private lemma l1_norm_eq_tsum (a : L₁) : ‖a‖ = ∑' n : ℕ, ‖a n‖ := by
  simpa using lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a

private lemma l1_summable_norm (a : L₁) : Summable (fun n : ℕ ↦ ‖a n‖) := by
  simpa using (lp.memℓp a).summable (by simp : (0 : ℝ) < (1 : ENNReal).toReal)

private lemma l1_apply_le_norm (a : L₁) (n : ℕ) : ‖a n‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by simp) a n

/-- Bounded diagonal operator `D_a` on `lp (fun _ : ℕ ↦ ℂ) 2` for `a ∈ lp (fun _ : ℕ ↦ ℂ) 1`. -/
noncomputable def l1DiagOp (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun n ↦ a n • ContinuousLinearMap.id ℂ ℂ) (norm_nonneg a) fun n ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; exact l1_apply_le_norm a n

@[simp, grind =] theorem l1DiagOp_apply (a : lp (fun _ : ℕ ↦ ℂ) 1) (x : lp (fun _ : ℕ ↦ ℂ) 2)
    (n : ℕ) : l1DiagOp a x n = a n * x n := by simp [l1DiagOp]

private lemma l1DiagOp_injective : Function.Injective l1DiagOp := fun _ _ h ↦
  lp.ext <| funext fun n ↦ by
    simpa [l1DiagOp_apply, l2Basis] using congrArg (fun T : H₂ →L[ℂ] H₂ ↦ T (l2Basis n) n) h

private lemma l1DiagOp_zero : l1DiagOp 0 = 0 :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by simp [l1DiagOp_apply]

private lemma l1DiagOp_add (a b : L₁) : l1DiagOp (a + b) = l1DiagOp a + l1DiagOp b :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by simp [l1DiagOp_apply, add_mul]

private lemma l1DiagOp_smul (c : ℂ) (a : L₁) : l1DiagOp (c • a) = c • l1DiagOp a :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by simp [l1DiagOp_apply, mul_assoc]

private noncomputable def l1Mul (a b : L₁) : L₁ :=
  ⟨fun n ↦ a n * b n, Memℓp.mono (g := fun n ↦ ‖a‖ * ‖b n‖) ((lp.memℓp b).norm.const_smul ‖a‖)
    fun n ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (l1_apply_le_norm a n) (norm_nonneg _)⟩

private lemma l1DiagOp_mul (a b : L₁) : l1DiagOp (l1Mul a b) = l1DiagOp a * l1DiagOp b :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    simp [l1DiagOp_apply, l1Mul, mul_assoc]

private lemma norm_l1Mul_le (a b : L₁) : ‖l1Mul a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [l1_norm_eq_tsum, l1_norm_eq_tsum b, ← tsum_mul_left]
  refine (l1_summable_norm (l1Mul a b)).tsum_le_tsum (fun n ↦ ?_)
    ((l1_summable_norm b).mul_left ‖a‖)
  change ‖a n * b n‖ ≤ ‖a‖ * ‖b n‖
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (l1_apply_le_norm a n) (norm_nonneg _)

private noncomputable def l1DiagNonUnitalSubalgebra : NonUnitalSubalgebra ℂ (H₂ →L[ℂ] H₂) where
  carrier := Set.range l1DiagOp
  zero_mem' := ⟨0, l1DiagOp_zero⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, l1DiagOp_add a b⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, l1DiagOp_smul c a⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨l1Mul a b, l1DiagOp_mul a b⟩

private noncomputable def l1DiagCoord (T : l1DiagNonUnitalSubalgebra) : L₁ := T.2.choose

private lemma l1DiagOp_coord (T : l1DiagNonUnitalSubalgebra) :
    l1DiagOp (l1DiagCoord T) = (T : H₂ →L[ℂ] H₂) := T.2.choose_spec

/-- The non-unital $\ell^1(\mathbb{N})$-diagonal embedded subalgebra on `lp (fun _ : ℕ ↦ ℂ) 2`,
with norm `‖D_a‖ = ‖a‖₁`. -/
noncomputable def l1DiagSubalgebra : EmbeddedSubalgebra (lp (fun _ : ℕ ↦ ℂ) 2) where
  toNonUnitalSubalgebra := l1DiagNonUnitalSubalgebra
  algebraNorm T := ‖l1DiagCoord T‖
  algebraNorm_eq_zero_iff T := by
    rw [norm_eq_zero]
    refine ⟨fun h ↦ Subtype.ext (by rw [← l1DiagOp_coord T, h, l1DiagOp_zero]; rfl), fun h ↦ ?_⟩
    exact l1DiagOp_injective (by rw [l1DiagOp_coord T, l1DiagOp_zero]; exact congrArg Subtype.val h)
  algebraNorm_add_le S T := by
    rw [show l1DiagCoord (S + T) = l1DiagCoord S + l1DiagCoord T from l1DiagOp_injective
      (by rw [l1DiagOp_coord, l1DiagOp_add, l1DiagOp_coord, l1DiagOp_coord]; rfl)]
    exact norm_add_le _ _
  algebraNorm_smul c T := by
    rw [show l1DiagCoord (c • T) = c • l1DiagCoord T from l1DiagOp_injective
      (by rw [l1DiagOp_coord, l1DiagOp_smul, l1DiagOp_coord]; rfl), norm_smul]
  exists_opNorm_le := ⟨1, zero_lt_one, fun T ↦ by
    rw [one_mul, ← l1DiagOp_coord T]; exact lp.norm_mapCLM_le _ _ _ _⟩
  algebraNorm_mul_le S T := by
    rw [show l1DiagCoord (S * T) = l1Mul (l1DiagCoord S) (l1DiagCoord T) from l1DiagOp_injective
      (by rw [l1DiagOp_coord, l1DiagOp_mul, l1DiagOp_coord, l1DiagOp_coord]; rfl)]
    exact norm_l1Mul_le _ _

private lemma mem_l1DiagSubalgebra_iff (T : H₂ →L[ℂ] H₂) :
    T ∈ l1DiagSubalgebra.toNonUnitalSubalgebra ↔ T ∈ l1DiagNonUnitalSubalgebra := Iff.rfl

private lemma l1DiagSubalgebra_algebraNorm (T : l1DiagSubalgebra.toNonUnitalSubalgebra) :
    l1DiagSubalgebra.algebraNorm T =
      ‖l1DiagCoord ⟨T.1, (mem_l1DiagSubalgebra_iff T.1).1 T.2⟩‖ := rfl

/-- Package `a : lp (fun _ : ℕ ↦ ℂ) 1` as an element of `l1DiagSubalgebra.Elem`. -/
noncomputable def l1DiagElem (a : lp (fun _ : ℕ ↦ ℂ) 1) : l1DiagSubalgebra.Elem :=
  Elem.mkOfMem (D := l1DiagSubalgebra) (l1DiagOp a) ⟨a, rfl⟩

@[simp, grind =] theorem op_l1DiagElem (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    (l1DiagElem a).op = l1DiagOp a := Elem.op_mkOfMem (D := l1DiagSubalgebra) (l1DiagOp a) ⟨a, rfl⟩

@[grind =] theorem norm_l1DiagElem (a : lp (fun _ : ℕ ↦ ℂ) 1) : ‖l1DiagElem a‖ = ‖a‖ := by
  rw [Elem.norm_eq_algebraNorm, l1DiagSubalgebra_algebraNorm]
  exact congrArg norm (l1DiagOp_injective
    (by rw [l1DiagOp_coord, Subtype.coe_mk, ← Elem.op_def, op_l1DiagElem]))

private noncomputable def l1Trunc (a : L₁) (N : ℕ) : L₁ :=
  ⟨fun n ↦ if n < N then a n else 0,
    Memℓp.mono (g := fun n ↦ ‖a n‖) (lp.memℓp a).norm fun n ↦ by split_ifs <;> simp⟩

private lemma l1DiagElem_sub (a b : L₁) : l1DiagElem a - l1DiagElem b = l1DiagElem (a - b) :=
  Elem.op_injective <| ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    simp [Elem.op_sub, op_l1DiagElem, l1DiagOp_apply, sub_mul]

private lemma tendsto_l1DiagElem_trunc (a : L₁) :
    Tendsto (fun N ↦ l1DiagElem (l1Trunc a N)) atTop (𝓝 (l1DiagElem a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 (N : ℕ) : ‖l1DiagElem (l1Trunc a N) - l1DiagElem a‖ =
      (∑' n : ℕ, ‖a n‖) - ∑ n ∈ Finset.range N, ‖a n‖ := by
    rw [norm_sub_rev, l1DiagElem_sub, norm_l1DiagElem, l1_norm_eq_tsum]
    have hsplit := (l1_summable_norm (a - l1Trunc a N)).sum_add_tsum_nat_add N
    have hzero : ∑ n ∈ Finset.range N, ‖(a - l1Trunc a N) n‖ = 0 := Finset.sum_eq_zero fun n hn ↦
      by change ‖a n - (if n < N then a n else 0)‖ = 0; simp [Finset.mem_range.1 hn]
    have htail : ∑' n : ℕ, ‖(a - l1Trunc a N) n‖ = ∑' n : ℕ, ‖a (n + N)‖ := by
      rw [← hsplit, hzero, zero_add]; congr 1; ext n
      change ‖a (n + N) - (if n + N < N then a (n + N) else 0)‖ = ‖a (n + N)‖
      simp [show ¬ n + N < N by omega]
    linarith [(l1_summable_norm a).sum_add_tsum_nat_add N]
  simp_rw [h1]
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, ‖a n‖)).sub
    (l1_summable_norm a).hasSum.tendsto_sum_nat

private lemma l1DiagOp_trunc_eq_sum (a : L₁) (N : ℕ) :
    l1DiagOp (l1Trunc a N) = ∑ k ∈ Finset.range N,
      (a k • (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k)).smulRight (l2Basis k) := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
  rw [l1DiagOp_apply, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  have heval (k : ℕ) : (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k) x = x k := rfl
  change (if n < N then a n else 0) * x n = _
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp [hn, heval, l2Basis, lp.single_apply]
    · intro k _ hkn; simp [l2Basis, lp.single_apply, Pi.single_eq_of_ne hkn.symm]
    · intro h; exact absurd (Finset.mem_range.2 hn) h
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have hne : n ≠ k := fun h ↦ hn (h ▸ Finset.mem_range.1 hk)
      simp [l2Basis, lp.single_apply, Pi.single_eq_of_ne hne]]
    simp [hn]

private lemma l1Trunc_mem_finiteRankSet (a : L₁) (N : ℕ) :
    l1DiagElem (l1Trunc a N) ∈ l1DiagSubalgebra.finiteRankSet := by
  rw [mem_finiteRankSet_iff, op_l1DiagElem]; classical
  let W : Submodule ℂ H₂ := Submodule.span ℂ ((Finset.range N).image l2Basis : Set H₂)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  exact hasFiniteRange_of_le (W := W) <| by
    rintro _ ⟨x, rfl⟩
    rw [show (l1DiagOp (l1Trunc a N) : H₂ →ₗ[ℂ] H₂) x = l1DiagOp (l1Trunc a N) x from rfl,
      l1DiagOp_trunc_eq_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem W fun k hk ↦ Submodule.smul_mem W _ <|
      Submodule.subset_span <| Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)

/-- The `ℓ¹`-diagonal embedded subalgebra is approximable. -/
theorem isApproximable_l1DiagSubalgebra : l1DiagSubalgebra.IsApproximable := by
  rw [isApproximable_iff]; rintro A ε hε; obtain ⟨a, ha⟩ := A.op_mem
  have hA : A = l1DiagElem a := Elem.op_injective (by rw [op_l1DiagElem]; exact ha.symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_l1DiagElem_trunc a) ε hε
  refine ⟨l1DiagElem (l1Trunc a N), l1Trunc_mem_finiteRankSet a N, ?_⟩
  rw [hA, norm_sub_rev, ← dist_eq_norm]; exact hN N le_rfl

private lemma finiteRankTrace_l1DiagOp_trunc (a : L₁) (N : ℕ) :
    finiteRankTrace (l1DiagOp (l1Trunc a N)) = ∑ k ∈ Finset.range N, a k := by
  rw [l1DiagOp_trunc_eq_sum, finiteRankTrace_sum_smulRight]
  exact Finset.sum_congr rfl fun k _ ↦ by change a k * (l2Basis k) k = a k; simp [l2Basis]

private lemma finiteRankDet_l1DiagOp_trunc (a : L₁) (N : ℕ) :
    finiteRankDet (l1DiagOp (l1Trunc a N)) = ∏ k ∈ Finset.range N, (1 + a k) := by
  induction N with
  | zero =>
    rw [show l1DiagOp (l1Trunc a 0) = 0 from ContinuousLinearMap.ext fun x ↦ lp.ext <| funext
      fun n ↦ by simp [l1DiagOp_apply, l1Trunc], finiteRankDet_zero, Finset.prod_range_zero]
  | succ N ih =>
    let R1 : H₂ →L[ℂ] H₂ := (a N • (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 N)).smulRight (l2Basis N)
    have hR1_fin : (R1 : H₂ →ₗ[ℂ] H₂).HasFiniteRange := by
      let W1 : Submodule ℂ H₂ := Submodule.span ℂ {l2Basis N}
      have : FiniteDimensional ℂ W1 := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
      exact hasFiniteRange_of_le (W := W1) fun _ ⟨x, hx⟩ ↦
        hx ▸ Submodule.smul_mem W1 _ (Submodule.subset_span rfl)
    have hmul0 : l1DiagOp (l1Trunc a N) * R1 = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
      change l1DiagOp (l1Trunc a N) (R1 x) n = 0
      rw [l1DiagOp_apply]
      change (if n < N then a n else 0) * ((a N * x N) * (l2Basis N) n) = 0
      by_cases hn : n = N
      · subst hn; simp
      · simp [l2Basis, lp.single_apply, Pi.single_eq_of_ne hn]
    have hstep : l1DiagOp (l1Trunc a (N + 1)) =
        l1DiagOp (l1Trunc a N) + R1 + l1DiagOp (l1Trunc a N) * R1 := by
      rw [hmul0, add_zero]
      refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
      rw [l1DiagOp_apply, add_apply, lp.coeFn_add, Pi.add_apply, l1DiagOp_apply]
      change (if n < N + 1 then a n else 0) * x n =
        (if n < N then a n else 0) * x n + (a N * x N) * (l2Basis N) n
      by_cases hn : n < N
      · simp [hn, Nat.lt_succ_of_lt hn, l2Basis, lp.single_apply, Pi.single_eq_of_ne hn.ne]
      · by_cases hEq : n = N
        · subst hEq; simp [l2Basis]
        · simp [hn, show ¬ n < N + 1 by omega, l2Basis, lp.single_apply, Pi.single_eq_of_ne hEq]
    have hTN_fin : (l1DiagOp (l1Trunc a N) : H₂ →ₗ[ℂ] H₂).HasFiniteRange := by
      simpa [op_l1DiagElem] using
        (l1DiagSubalgebra.mem_finiteRankSet_iff _).1 (l1Trunc_mem_finiteRankSet a N)
    rw [hstep, finiteRankDet_mul_formula hTN_fin hR1_fin, ih, Finset.prod_range_succ,
      finiteRankDet_smulRight]
    congr 1; change 1 + a N * (l2Basis N) N = 1 + a N; simp [l2Basis]

private lemma linearIndependent_single_in_range {a : L₁} {S : Set ℕ} (hS : ∀ n ∈ S, a n ≠ 0) :
    LinearIndependent ℂ (fun i : S ↦
      (⟨l2Basis i.1, ⟨(a i.1)⁻¹ • l2Basis i.1, lp.ext <| funext fun n ↦ by
        change l1DiagOp a ((a i.1)⁻¹ • l2Basis i.1) n = (l2Basis i.1) n
        rw [l1DiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hni : n = i.1
        · subst hni; simp [l2Basis, mul_inv_cancel₀ (hS i.1 i.2)]
        · simp [l2Basis, lp.single_apply, Pi.single_eq_of_ne hni]⟩⟩ :
        LinearMap.range (l1DiagOp a : H₂ →ₗ[ℂ] H₂))) := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have hcoord := congrArg (fun z : LinearMap.range (l1DiagOp a : H₂ →ₗ[ℂ] H₂) ↦ z.1 i.1) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply] at hcoord
  rw [Finset.sum_eq_single i] at hcoord
  · simpa [l2Basis] using hcoord
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
    simp [l2Basis, lp.single_apply, Pi.single_eq_of_ne hne]
  · intro h; exact absurd hi h

/-- The `ℓ¹`-diagonal embedded subalgebra has bounded finite-rank trace (with constant `1`). -/
theorem hasBoundedFiniteRankTrace_l1DiagSubalgebra :
    l1DiagSubalgebra.HasBoundedFiniteRankTrace := by
  refine l1DiagSubalgebra.hasBoundedFiniteRankTrace_iff.2 ⟨1, zero_le_one, fun F hF ↦ ?_⟩
  obtain ⟨a, ha⟩ := F.op_mem
  have hF_eq : F = l1DiagElem a := Elem.op_injective (by rw [op_l1DiagElem]; exact ha.symm)
  subst hF_eq; rw [one_mul, op_l1DiagElem, norm_l1DiagElem]
  have hfin : {n : ℕ | a n ≠ 0}.Finite := by
    have hFr : (l1DiagOp a : H₂ →ₗ[ℂ] H₂).HasFiniteRange := by
      simpa [op_l1DiagElem] using (l1DiagSubalgebra.mem_finiteRankSet_iff _).1 hF
    have : FiniteDimensional ℂ (LinearMap.range (l1DiagOp a : H₂ →ₗ[ℂ] H₂)) :=
      Module.Finite.iff_fg.2 hFr
    exact Set.finite_coe_iff.1
      (linearIndependent_single_in_range (a := a) (S := {n : ℕ | a n ≠ 0}) fun _ h ↦ h).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, a n ≠ 0 → n < N := by
    by_cases hne : hfin.toFinset.Nonempty
    · exact ⟨hfin.toFinset.max' hne + 1, fun n hn ↦
        Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.2 hn))⟩
    · exact ⟨0, fun n hn ↦ absurd ⟨n, hfin.mem_toFinset.2 hn⟩ hne⟩
  have heq : a = l1Trunc a N := lp.ext <| funext fun n ↦ by
    change a n = if n < N then a n else 0
    by_cases hn : n < N
    · simp [hn]
    · simp [hn, show a n = 0 from by_contra fun h ↦ hn (hN n h)]
  rw [heq, finiteRankTrace_l1DiagOp_trunc, ← heq, l1_norm_eq_tsum]
  exact (norm_sum_le _ _).trans ((l1_summable_norm a).sum_le_tsum _ fun _ _ ↦ norm_nonneg _)

/-- Exact trace formula: `l1DiagSubalgebra.trace (l1DiagElem a) = ∑' n, a n`. -/
theorem trace_l1DiagElem (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    l1DiagSubalgebra.trace (l1DiagElem a) = ∑' n : ℕ, a n :=
  tendsto_nhds_unique
    ((tendsto_finiteRankTrace_of_tendsto isApproximable_l1DiagSubalgebra
      hasBoundedFiniteRankTrace_l1DiagSubalgebra (l1Trunc_mem_finiteRankSet a)
      (tendsto_l1DiagElem_trunc a)).congr fun N ↦ by
        rw [op_l1DiagElem]; exact finiteRankTrace_l1DiagOp_trunc a N)
    ((lp.memℓp a).summable_of_one).hasSum.tendsto_sum_nat

/-- Sequential infinite-product limit for `l1DiagSubalgebra.det (l1DiagElem a)`. -/
theorem tendsto_prod_l1DiagElem_det (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, (1 + a k)) atTop
      (𝓝 (l1DiagSubalgebra.det (l1DiagElem a))) :=
  (tendsto_finiteRankDet_of_tendsto isApproximable_l1DiagSubalgebra
    hasBoundedFiniteRankTrace_l1DiagSubalgebra (l1Trunc_mem_finiteRankSet a)
    (tendsto_l1DiagElem_trunc a)).congr
    fun N ↦ by rw [op_l1DiagElem]; exact finiteRankDet_l1DiagOp_trunc a N

/-- Infinite-rank invertible example sequence `a⁺_n = 2^{-(n+1)}` in `l1DiagSubalgebra`. -/
noncomputable def l1DiagPosSeq : lp (fun _ : ℕ ↦ ℂ) 1 :=
  ⟨fun n ↦ ((1 / 2 : ℂ) ^ (n + 1)), (memℓp_gen_iff (by simp)).2 <| by
    simpa [norm_pow, pow_succ', one_div] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_left (2⁻¹ : ℝ)⟩

/-- Infinite-rank invertible example operator `D_{a⁺}` in `l1DiagSubalgebra.Elem`. -/
noncomputable def l1DiagPosElem : l1DiagSubalgebra.Elem := l1DiagElem l1DiagPosSeq

/-- Infinite-rank non-invertible example sequence `a⁻_n = -2^{-n}` in `l1DiagSubalgebra`. -/
noncomputable def l1DiagSingSeq : lp (fun _ : ℕ ↦ ℂ) 1 :=
  ⟨fun n ↦ -((1 / 2 : ℂ) ^ n), (memℓp_gen_iff (by simp)).2 <| by
    simpa [norm_pow] using
      summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)⟩

/-- Infinite-rank singular example operator `D_{a⁻}` in `l1DiagSubalgebra.Elem`. -/
noncomputable def l1DiagSingElem : l1DiagSubalgebra.Elem := l1DiagElem l1DiagSingSeq

private lemma not_mem_finiteRankSet_of_forall_ne_zero {a : L₁} (ha : ∀ n : ℕ, a n ≠ 0) :
    l1DiagElem a ∉ l1DiagSubalgebra.finiteRankSet := fun hF ↦ by
  have hFr : (l1DiagOp a : H₂ →ₗ[ℂ] H₂).HasFiniteRange := by
    simpa [op_l1DiagElem] using (l1DiagSubalgebra.mem_finiteRankSet_iff _).1 hF
  have : FiniteDimensional ℂ (LinearMap.range (l1DiagOp a : H₂ →ₗ[ℂ] H₂)) :=
    Module.Finite.iff_fg.2 hFr
  exact Set.infinite_univ (α := ℕ) <| Set.finite_coe_iff.1
    (linearIndependent_single_in_range (a := a) (S := Set.univ) fun n _ ↦ ha n).finite

/-- Concrete infinite-rank invertible example on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem l1DiagPosWitness :
    l1DiagPosElem ∉ l1DiagSubalgebra.finiteRankSet ∧
      l1DiagSubalgebra.det l1DiagPosElem ≠ 0 ∧ IsUnit (1 + l1DiagPosElem.op) := by
  have hinf : l1DiagPosElem ∉ l1DiagSubalgebra.finiteRankSet :=
    not_mem_finiteRankSet_of_forall_ne_zero fun n ↦ by change (1 / 2 : ℂ) ^ (n + 1) ≠ 0; simp
  have hdet_ne : l1DiagSubalgebra.det l1DiagPosElem ≠ 0 := by
    have hge1 (N : ℕ) : (1 : ℝ) ≤ ‖∏ k ∈ Finset.range N, (1 + l1DiagPosSeq k)‖ := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, norm_mul]
        have hfac : (1 : ℝ) ≤ ‖(1 : ℂ) + l1DiagPosSeq n‖ := by
          have hcast : (1 : ℂ) + l1DiagPosSeq n =
              (((1 : ℝ) + (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
            change (1 : ℂ) + (1 / 2 : ℂ) ^ (n + 1) = _; push_cast; rfl
          rw [hcast, Complex.norm_of_nonneg (by positivity)]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
        nlinarith
    exact norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one
      (ge_of_tendsto' (tendsto_prod_l1DiagElem_det l1DiagPosSeq).norm hge1))
  exact ⟨hinf, hdet_ne, (isUnit_one_add_iff_det_ne_zero_of_hasBoundedFiniteRankTrace
    isApproximable_l1DiagSubalgebra hasBoundedFiniteRankTrace_l1DiagSubalgebra l1DiagPosElem).2
    hdet_ne⟩

/-- Concrete infinite-rank singular example on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem l1DiagSingWitness :
    l1DiagSingElem ∉ l1DiagSubalgebra.finiteRankSet ∧
      l1DiagSubalgebra.det l1DiagSingElem = 0 ∧ ¬ IsUnit (1 + l1DiagSingElem.op) ∧
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ≠ 0 ∧
      (1 + l1DiagSingElem.op) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) = 0 := by
  have hinf : l1DiagSingElem ∉ l1DiagSubalgebra.finiteRankSet :=
    not_mem_finiteRankSet_of_forall_ne_zero fun n ↦ by change -((1 / 2 : ℂ) ^ n) ≠ 0; simp
  have hker_ne : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun x : H₂ ↦ x 0) h0
  have hker_eq : (1 + l1DiagSingElem.op) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) = 0 := by
    rw [show l1DiagSingElem.op = l1DiagOp l1DiagSingSeq from op_l1DiagElem l1DiagSingSeq]
    refine lp.ext <| funext fun n ↦ ?_
    rw [add_apply, lp.coeFn_add, Pi.add_apply, one_apply_eq_self, l1DiagOp_apply, lp.coeFn_zero,
      Pi.zero_apply]
    by_cases hn : n = 0
    · subst hn; change (l2Basis 0) 0 + (-((1 / 2 : ℂ) ^ 0)) * (l2Basis 0) 0 = 0; simp [l2Basis]
    · simp [lp.single_apply, Pi.single_eq_of_ne hn]
  have hdet0 : l1DiagSubalgebra.det l1DiagSingElem = 0 :=
    (det_eq_zero_iff_exists_ker_ne_zero isApproximable_l1DiagSubalgebra
      ((l1DiagSubalgebra.hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace
        isApproximable_l1DiagSubalgebra).2 hasBoundedFiniteRankTrace_l1DiagSubalgebra)
      l1DiagSingElem).2 ⟨_, hker_ne, hker_eq⟩
  have hnot_unit : ¬ IsUnit (1 + l1DiagSingElem.op) := by
    rw [isUnit_one_add_iff_det_ne_zero_of_hasBoundedFiniteRankTrace
      isApproximable_l1DiagSubalgebra hasBoundedFiniteRankTrace_l1DiagSubalgebra]
    exact not_not.2 hdet0
  exact ⟨hinf, hdet0, hnot_unit, hker_ne, hker_eq⟩
end L1DiagonalWitness
end ContinuousLinearMap.EmbeddedSubalgebra
