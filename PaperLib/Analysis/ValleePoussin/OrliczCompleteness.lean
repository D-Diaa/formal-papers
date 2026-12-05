module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2
public import PaperLib.Analysis.ValleePoussin.OrliczParanorm

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Metric TVS Completeness and Luxemburg Gauge Dichotomy on `[V, λ, M, p]₀`

This module packages the null generalized de la Vallée-Poussin Orlicz sequence space
`ValleePoussin.VpOrliczZeroSpace` as a metric topological vector space (`MetricSpace`,
`IsTopologicalAddGroup`, `ContinuousSMul 𝕜`) and proves its `CompleteSpace` instance when `E` is
complete and `M` satisfies `M.GlobalDelta2`, together with unconditional completeness of the small
null space `ValleePoussin.VpOrliczSmallZeroSpace` (`∀ ρ > 0`) for every `OrliczFun M`. It also
defines the `≤ 1` Luxemburg gauge `ValleePoussin.vpOrliczLuxemburgNorm` and proves the sharp
`1 ≤ p k` triangle-inequality dichotomy (`vpOrliczLuxemburgNorm_add_le` vs.
`not_triangle_vpOrliczLuxemburgGauge_half`).

## Main declarations

* `ValleePoussin.VpOrliczZeroSpace`, `ValleePoussin.MemVpOrliczSmallZero`,
  `ValleePoussin.memVpOrliczZero_iff_memVpOrliczSmallZero_of_globalDelta2`,
  `ValleePoussin.VpOrliczSmallZeroSpace`.
* `ValleePoussin.VpOrliczZeroSpace.instMetricSpace`,
  `ValleePoussin.VpOrliczZeroSpace.instIsTopologicalAddGroup`,
  `ValleePoussin.VpOrliczZeroSpace.instContinuousSMul`,
  `ValleePoussin.VpOrliczZeroSpace.instCompleteSpace`,
  `ValleePoussin.complete_of_cauchy_memVpOrliczSmallZero`.
* `ValleePoussin.vpOrliczLuxemburgNorm`, `ValleePoussin.vpOrliczLuxemburgNorm_add_le`,
  `ValleePoussin.not_triangle_vpOrliczLuxemburgGauge_half`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace ValleePoussin

/-! ### Bundled Metric Vector Space `VpOrliczZeroSpace` and Completeness -/

section BundledSpaces

/-- Bundled null generalized de la Vallée-Poussin Orlicz sequence space `[V, λ, M, p]₀(E)`. -/
@[ext] structure VpOrliczZeroSpace (E : Type*) [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ)
    (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) where
  /-- The underlying sequence `ℕ → E`. -/
  toFun : ℕ → E
  /-- Membership in `[V, λ, M, p]₀`. -/
  mem' : MemVpOrliczZero block lam M p toFun

/-- Small null Vallée-Poussin Orlicz predicate (`∀ ρ > 0`, `vpOrliczMean ... ρ x n → 0`). -/
def MemVpOrliczSmallZero {E : Type*} [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ)
    (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0)

theorem memVpOrliczSmallZero_def {E : Type*} [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ)
    (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E) :
    MemVpOrliczSmallZero block lam M p x ↔
      ∀ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem memVpOrliczSmallZero_iff {E : Type*} [SeminormedAddCommGroup E]
    (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ)
    (x : ℕ → E) : MemVpOrliczSmallZero block lam M p x ↔
    ∀ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0) := Iff.rfl

/-- Every sequence in the small null space belongs to `MemVpOrliczZero`. -/
theorem MemVpOrliczSmallZero.memVpOrliczZero {E : Type*} [SeminormedAddCommGroup E]
    {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    {x : ℕ → E} (hx : MemVpOrliczSmallZero block lam M p x) : MemVpOrliczZero block lam M p x :=
  ⟨1, zero_lt_one, hx 1 zero_lt_one⟩

private lemma globalDelta2_two_pow {M : PaperLib.MusielakOrliczSeq.OrliczFun} {η : ℝ} (hη : 0 < η)
    (hM : ∀ t ≥ (0 : ℝ), M (2 * t) ≤ η * M t) :
    ∀ m : ℕ, ∀ t ≥ (0 : ℝ), M ((2 : ℝ) ^ m * t) ≤ η ^ m * M t := by
  intro m; induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    calc M ((2 : ℝ) ^ (m + 1) * t) = M (2 * ((2 : ℝ) ^ m * t)) := by rw [pow_succ', mul_assoc]
      _ ≤ η * M ((2 : ℝ) ^ m * t) := hM _ (mul_nonneg (by positivity) ht)
      _ ≤ η * (η ^ m * M t) := mul_le_mul_of_nonneg_left (ih t ht) hη.le
      _ = η ^ (m + 1) * M t := by rw [pow_succ', mul_assoc]

/-- Under `M.GlobalDelta2` and bounded `p`, `MemVpOrliczZero` coincides with
`MemVpOrliczSmallZero`. -/
theorem memVpOrliczZero_iff_memVpOrliczSmallZero_of_globalDelta2 {E : Type*}
    [SeminormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} (hM : M.GlobalDelta2) {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p)) {x : ℕ → E} :
    MemVpOrliczZero block lam M p x ↔ MemVpOrliczSmallZero block lam M p x := by
  refine ⟨fun ⟨ρ₀, hρ₀, ht⟩ ρ hρ ↦ ?_, fun hx ↦ hx.memVpOrliczZero⟩
  rcases le_or_gt ρ₀ ρ with hle | hlt
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p hρ.le x)
      (fun n ↦ vpOrliczMean_anti_radius (hlam n) block M (fun k ↦ (hp_pos k).le) hρ₀ hle x)
  · obtain ⟨η, hη, hM2⟩ := hM
    obtain ⟨m, hm⟩ := exists_nat_gt (ρ₀ / ρ)
    have h2m : ρ₀ / ρ ≤ (2 : ℝ) ^ m := hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    set K : ℝ := max 1 (η ^ m)
    have hK1 : 1 ≤ K := le_max_left _ _
    set H : ℝ := max 1 (sSup (Set.range p))
    have hH_le : ∀ k, p k ≤ H := fun k ↦ (le_csSup hp_bdd ⟨k, rfl⟩).trans (le_max_right _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht.const_mul (K ^ H))
      (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p hρ.le x) (fun n ↦ ?_)
    rw [vpOrliczMean_def, vpOrliczMean_def, mul_left_comm (K ^ H)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam n))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiv : ‖x k‖ / ρ ≤ (2 : ℝ) ^ m * (‖x k‖ / ρ₀) := by
      have hmul := mul_le_mul_of_nonneg_right h2m (div_nonneg (norm_nonneg (x k)) hρ₀.le)
      have heq : (ρ₀ / ρ) * (‖x k‖ / ρ₀) = ‖x k‖ / ρ := by field_simp [hρ.ne', hρ₀.ne']
      linarith
    have hM_iter := (M.monotoneOn (div_nonneg (norm_nonneg (x k)) hρ.le)
      (mul_nonneg (by positivity) (div_nonneg (norm_nonneg (x k)) hρ₀.le)) hdiv).trans
      (globalDelta2_two_pow hη hM2 m _ (div_nonneg (norm_nonneg (x k)) hρ₀.le))
    have hM_K : M (‖x k‖ / ρ) ≤ K * M (‖x k‖ / ρ₀) := hM_iter.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₀.le)))
    have hrpow := Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ.le)) hM_K
      (hp_pos k).le
    rw [Real.mul_rpow (zero_le_one.trans hK1) (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₀.le))]
      at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hK1 (hH_le k))
      (Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₀.le)) _))

/-- Small null Vallée-Poussin Orlicz space (`∀ ρ > 0`), unconditionally complete for any
`OrliczFun`. -/
@[ext] structure VpOrliczSmallZeroSpace (E : Type*) [SeminormedAddCommGroup E]
    (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    (p : ℕ → ℝ) where
  /-- The underlying sequence `ℕ → E`. -/
  toFun : ℕ → E
  /-- Membership in the small null space. -/
  mem' : MemVpOrliczSmallZero block lam M p toFun

namespace VpOrliczZeroSpace

section Algebra

variable {E : Type*} [SeminormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
  {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}

/-- Coercion of `VpOrliczZeroSpace` elements to underlying sequences `ℕ → E`. -/
instance : FunLike (VpOrliczZeroSpace E block lam M p) ℕ E where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[simp] theorem coe_mk (x : ℕ → E) (hx : MemVpOrliczZero block lam M p x) (k : ℕ) :
    (⟨x, hx⟩ : VpOrliczZeroSpace E block lam M p) k = x k := rfl

/-- Every element of `VpOrliczZeroSpace` satisfies `MemVpOrliczZero`. -/
theorem memVpOrliczZero (x : VpOrliczZeroSpace E block lam M p) :
    MemVpOrliczZero block lam M p x := x.mem'

/-- Zero sequence in `VpOrliczZeroSpace E block lam M p`. -/
instance [hp : Fact (∀ k, 0 < p k)] : Zero (VpOrliczZeroSpace E block lam M p) :=
  ⟨⟨0, MemVpOrliczZero.zero block lam M fun k ↦ (hp.out k).ne'⟩⟩

/-- Negation in `VpOrliczZeroSpace E block lam M p`. -/
instance : Neg (VpOrliczZeroSpace E block lam M p) := ⟨fun x ↦ ⟨-x, x.mem'.neg⟩⟩

/-- Pointwise addition in `VpOrliczZeroSpace E block lam M p`. -/
instance [hlam : Fact (∀ n, 0 ≤ lam n)] [hp : Fact (∀ k, 0 < p k)] :
    Add (VpOrliczZeroSpace E block lam M p) :=
  ⟨fun x y ↦ ⟨x + y, x.mem'.add hlam.out hp.out y.mem'⟩⟩

/-- Pointwise subtraction in `VpOrliczZeroSpace E block lam M p`. -/
instance [hlam : Fact (∀ n, 0 ≤ lam n)] [hp : Fact (∀ k, 0 < p k)] :
    Sub (VpOrliczZeroSpace E block lam M p) :=
  ⟨fun x y ↦ ⟨x - y, x.mem'.sub hlam.out hp.out y.mem'⟩⟩

/-- Pointwise scalar multiplication in `VpOrliczZeroSpace E block lam M p`. -/
instance [hp : Fact (∀ k, 0 < p k)] {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    SMul 𝕜 (VpOrliczZeroSpace E block lam M p) :=
  ⟨fun c x ↦ ⟨c • ⇑x, x.mem'.smul hp.out c⟩⟩

@[simp] theorem coe_zero [Fact (∀ k, 0 < p k)] (k : ℕ) :
    (0 : VpOrliczZeroSpace E block lam M p) k = 0 := rfl

@[simp] theorem coe_neg (x : VpOrliczZeroSpace E block lam M p) (k : ℕ) : (-x) k = -(x k) := rfl

@[simp] theorem coe_add [Fact (∀ n, 0 ≤ lam n)] [Fact (∀ k, 0 < p k)]
    (x y : VpOrliczZeroSpace E block lam M p) (k : ℕ) : (x + y) k = x k + y k := rfl

@[simp] theorem coe_sub [Fact (∀ n, 0 ≤ lam n)] [Fact (∀ k, 0 < p k)]
    (x y : VpOrliczZeroSpace E block lam M p) (k : ℕ) : (x - y) k = x k - y k := rfl

@[simp] theorem coe_smul [Fact (∀ k, 0 < p k)] {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (x : VpOrliczZeroSpace E block lam M p) (k : ℕ) : (c • x) k = c • x k := rfl

/-- Additive commutative group structure on `VpOrliczZeroSpace E block lam M p`. -/
instance [Fact (∀ n, 0 ≤ lam n)] [Fact (∀ k, 0 < p k)] :
    AddCommGroup (VpOrliczZeroSpace E block lam M p) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _

/-- `𝕜`-module structure on `VpOrliczZeroSpace E block lam M p`. -/
instance [Fact (∀ n, 0 ≤ lam n)] [Fact (∀ k, 0 < p k)] {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] : Module 𝕜 (VpOrliczZeroSpace E block lam M p) :=
  DFunLike.coe_injective.module 𝕜
    ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

end Algebra

section MetricAndTopology

variable {E : Type*} [NormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
  {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}

/-- Derive nonnegativity `Fact` from strict positivity `Fact`. -/
instance instFactNonnegOfPos [h : Fact (∀ n, 0 < lam n)] : Fact (∀ n, 0 ≤ lam n) :=
  ⟨fun n ↦ (h.out n).le⟩

/-- Metric space structure on `VpOrliczZeroSpace E block lam M p` induced by `vpOrliczFNorm`. -/
noncomputable instance instMetricSpace [hp_pos : Fact (∀ k, 0 < p k)]
    [hlam : Fact (∀ n, 0 < lam n)] [hblock : Fact (∀ k, ∃ n, k ∈ block n)] :
    MetricSpace (VpOrliczZeroSpace E block lam M p) where
  dist x y := vpOrliczFNorm block lam M p ((x : ℕ → E) - (y : ℕ → E))
  dist_self x := by rw [sub_self, vpOrliczFNorm_zero block lam M fun k ↦ (hp_pos.out k).ne']
  dist_comm x y := by
    rw [show (y : ℕ → E) - (x : ℕ → E) = -((x : ℕ → E) - (y : ℕ → E)) by ext k; simp,
      vpOrliczFNorm_neg]
  dist_triangle x y z := by
    rw [show (x : ℕ → E) - (z : ℕ → E) =
        ((x : ℕ → E) - (y : ℕ → E)) + ((y : ℕ → E) - (z : ℕ → E)) by
      ext k; simp only [Pi.sub_apply, Pi.add_apply]; abel]
    exact vpOrliczFNorm_add_le (fun n ↦ (hlam.out n).le) hp_pos.out
      (x.mem'.sub (fun n ↦ (hlam.out n).le) hp_pos.out y.mem').memVpOrliczBounded
      (y.mem'.sub (fun n ↦ (hlam.out n).le) hp_pos.out z.mem').memVpOrliczBounded
  eq_of_dist_eq_zero {x y} hxy := by
    have h0 := (vpOrliczFNorm_eq_zero_iff_of_memVpOrliczZero hlam.out hblock.out hp_pos.out
      (x.mem'.sub (fun n ↦ (hlam.out n).le) hp_pos.out y.mem')).1 hxy
    exact DFunLike.ext x y fun k ↦ sub_eq_zero.1 (congrFun h0 k)
  edist_dist x y := by simp [ENNReal.ofReal_eq_coe_nnreal (vpOrliczFNorm_nonneg block lam M p _)]

/-- Metric distance on `VpOrliczZeroSpace` is `vpOrliczFNorm` of the coordinate difference. -/
theorem dist_eq [Fact (∀ k, 0 < p k)] [Fact (∀ n, 0 < lam n)] [Fact (∀ k, ∃ n, k ∈ block n)]
    (x y : VpOrliczZeroSpace E block lam M p) :
    dist x y = vpOrliczFNorm block lam M p ((x : ℕ → E) - (y : ℕ → E)) := rfl

/-- Topological additive group structure on `VpOrliczZeroSpace E block lam M p`. -/
instance instIsTopologicalAddGroup [hp_pos : Fact (∀ k, 0 < p k)]
    [hlam : Fact (∀ n, 0 < lam n)] [Fact (∀ k, ∃ n, k ∈ block n)] :
    IsTopologicalAddGroup (VpOrliczZeroSpace E block lam M p) where
  continuous_add := by
    rw [Metric.continuous_iff]; rintro ⟨x₀, y₀⟩ ε hε; refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro ⟨x, y⟩ hxy; rw [Prod.dist_eq, max_lt_iff] at hxy
    have hdiff : ((x + y : VpOrliczZeroSpace E block lam M p) : ℕ → E) -
        ((x₀ + y₀ : VpOrliczZeroSpace E block lam M p) : ℕ → E) =
        ((x : ℕ → E) - (x₀ : ℕ → E)) + ((y : ℕ → E) - (y₀ : ℕ → E)) := by
      ext k; simp only [coe_add, Pi.sub_apply, Pi.add_apply]; abel
    rw [dist_eq, hdiff]
    have hle := vpOrliczFNorm_add_le (fun n ↦ (hlam.out n).le) hp_pos.out
      (x.mem'.sub (fun n ↦ (hlam.out n).le) hp_pos.out x₀.mem').memVpOrliczBounded
      (y.mem'.sub (fun n ↦ (hlam.out n).le) hp_pos.out y₀.mem').memVpOrliczBounded
    exact hle.trans_lt ((add_lt_add hxy.1 hxy.2).trans_eq (add_halves ε))
  continuous_neg := by
    rw [Metric.continuous_iff]; intro x₀ ε hε; refine ⟨ε, hε, fun x hx ↦ ?_⟩
    have hdiff : ((-x : VpOrliczZeroSpace E block lam M p) : ℕ → E) -
        ((-x₀ : VpOrliczZeroSpace E block lam M p) : ℕ → E) =
        -((x : ℕ → E) - (x₀ : ℕ → E)) := by
      ext k; simp only [coe_neg, Pi.sub_apply, Pi.neg_apply]; abel
    rwa [dist_eq, hdiff, vpOrliczFNorm_neg]

/-- Joint continuity of scalar multiplication on `VpOrliczZeroSpace E block lam M p`. -/
instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [hp_pos : Fact (∀ k, 0 < p k)] [hlam : Fact (∀ n, 0 < lam n)]
    [Fact (∀ k, ∃ n, k ∈ block n)] :
    ContinuousSMul 𝕜 (VpOrliczZeroSpace E block lam M p) where
  continuous_smul := by
    rw [Metric.continuous_iff]; rintro ⟨c₀, x₀⟩ ε hε
    obtain ⟨δ, hδ, hsmul⟩ := exists_vpOrliczFNorm_smul_sub_smul_lt (𝕜 := 𝕜)
      (fun n ↦ (hlam.out n).le) hp_pos.out c₀ x₀.mem' hε
    refine ⟨δ, hδ, ?_⟩; rintro ⟨c, x⟩ hcx; rw [Prod.dist_eq, max_lt_iff] at hcx; rw [dist_eq]
    exact hsmul c x x.mem' (by simpa [dist_eq_norm] using hcx.1) hcx.2

end MetricAndTopology

end VpOrliczZeroSpace

private lemma one_le_max_one_sSup (p : ℕ → ℝ) : 1 ≤ max 1 (sSup (Set.range p)) := le_max_left _ _

private lemma vpOrliczMean_le_rpow_of_mem {E : Type*} [SeminormedAddCommGroup E]
    {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    {x : ℕ → E} (hlam : ∀ n, 0 ≤ lam n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r)
    (n : ℕ) : vpOrliczMean block lam M p r x n ≤ r ^ max 1 (sSup (Set.range p)) := by
  set H : ℝ := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (one_le_max_one_sSup p)
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg (vpOrliczMean_nonneg (hlam n) block M p hr x) _) (h n) hHpos.le
  rwa [← Real.rpow_mul (vpOrliczMean_nonneg (hlam n) block M p hr x),
    one_div_mul_cancel hHpos.ne', Real.rpow_one] at h1

private lemma exists_tendsto_of_cauchy_vpOrliczFNorm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hblock : ∀ k, ∃ n, k ∈ block n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) {u : ℕ → ℕ → E}
    (hu_mem : ∀ i, MemVpOrliczSmallZero block lam M p (u i))
    (hu_cauchy : ∀ r > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      vpOrliczFNorm block lam M p (u i - u j) < r) :
    ∃ y : ℕ → E, MemVpOrliczSmallZero block lam M p y ∧
      Tendsto (fun i ↦ vpOrliczFNorm block lam M p (u i - y)) atTop (𝓝 0) := by
  set H : ℝ := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (one_le_max_one_sSup p)
  have hcoord_cauchy : ∀ k : ℕ, CauchySeq (fun i ↦ u i k) := by
    intro k; rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨n, hn⟩ := hblock k
    have hinv_pos : 0 < M.inv 1 := M.inv_pos_of_pos zero_lt_one
    set r : ℝ := min (ε / (2 * M.inv 1)) ((lam n)⁻¹ ^ (1 / H))
    have hr_pos : 0 < r := lt_min (by positivity) (Real.rpow_pos_of_pos (inv_pos.2 (hlam n)) _)
    obtain ⟨N, hN⟩ := hu_cauchy r hr_pos
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hbound := vpOrliczMean_rpow_le_of_vpOrliczFNorm_lt (fun m ↦ (hlam m).le) hp_pos
      (((hu_mem i).memVpOrliczZero).sub (fun m ↦ (hlam m).le) hp_pos
        ((hu_mem j).memVpOrliczZero)).memVpOrliczBounded (hN i hi j hj)
    have hrH := vpOrliczMean_le_rpow_of_mem (fun m ↦ (hlam m).le) hr_pos.le hbound n
    have hrH_le : r ^ H ≤ (lam n)⁻¹ := by
      calc r ^ H ≤ (((lam n)⁻¹ ^ (1 / H))) ^ H :=
            Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hHpos.le
        _ = (lam n)⁻¹ := by
            rw [← Real.rpow_mul (inv_pos.2 (hlam n)).le, one_div_mul_cancel hHpos.ne',
              Real.rpow_one]
    have hsingle : (lam n)⁻¹ * (M (‖(u i - u j) k‖ / r)) ^ (p k) ≤ (lam n)⁻¹ := by
      have hsum : (M (‖(u i - u j) k‖ / r)) ^ (p k) ≤
          ∑ m ∈ block n, (M (‖(u i - u j) m‖ / r)) ^ (p m) :=
        Finset.single_le_sum (fun m _ ↦ Real.rpow_nonneg
          (M.nonneg (div_nonneg (norm_nonneg ((u i - u j) m)) hr_pos.le)) (p m)) hn
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (hlam n).le)
      rw [← vpOrliczMean_def] at hmul; exact hmul.trans (hrH.trans hrH_le)
    have hpow_le : (M (‖(u i - u j) k‖ / r)) ^ (p k) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hsingle (hlam n).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hlam n).ne', one_mul] at h1
    have hM_le : M (‖(u i - u j) k‖ / r) ≤ 1 := by
      by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt (hp_pos k)]
    have hnorm_le : ‖u i k - u j k‖ ≤ r * M.inv 1 :=
      ((div_le_iff₀ hr_pos).1 ((M.le_inv_iff zero_le_one
        (div_nonneg (norm_nonneg _) hr_pos.le)).2 hM_le)).trans_eq (mul_comm _ _)
    have hr_le : r * M.inv 1 ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (ε / (2 * M.inv 1)) ((lam n)⁻¹ ^ (1 / H)))
        hinv_pos.le
      have h2 : ε / (2 * M.inv 1) * M.inv 1 = ε / 2 := by field_simp [hinv_pos.ne']
      linarith
    rw [dist_eq_norm]; exact (hnorm_le.trans hr_le).trans_lt (half_lt_self hε)
  choose y hy_tend using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have htail : ∀ r > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ n,
      vpOrliczMean block lam M p r (u i - y) n ≤ r ^ H := by
    intro r hr; obtain ⟨N, hN⟩ := hu_cauchy r hr; refine ⟨N, fun i hi n ↦ ?_⟩
    have hlim_n : Tendsto (fun j ↦ vpOrliczMean block lam M p r (u i - u j) n) atTop
        (𝓝 (vpOrliczMean block lam M p r (u i - y) n)) := by
      rw [vpOrliczMean_def]; refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ ↦ ?_)
      have harg_tend : Tendsto (fun j ↦ ‖(u i - u j) k‖ / r) atTop (𝓝 (‖(u i - y) k‖ / r)) :=
        ((tendsto_const_nhds.sub (hy_tend k)).norm).div_const r
      have hM_tend : Tendsto (fun j ↦ M (‖(u i - u j) k‖ / r)) atTop
          (𝓝 (M (‖(u i - y) k‖ / r))) :=
        (M.continuousOn _ (div_nonneg (norm_nonneg _) hr.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_tend
            (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) hr.le))
      exact ((Real.continuous_rpow_const (hp_pos k).le).tendsto _).comp hM_tend
    refine le_of_tendsto hlim_n (eventually_atTop.2 ⟨N, fun j hj ↦ ?_⟩)
    have hbound := vpOrliczMean_rpow_le_of_vpOrliczFNorm_lt (fun m ↦ (hlam m).le) hp_pos
      (((hu_mem i).memVpOrliczZero).sub (fun m ↦ (hlam m).le) hp_pos
        ((hu_mem j).memVpOrliczZero)).memVpOrliczBounded (hN i hi j hj)
    exact vpOrliczMean_le_rpow_of_mem (fun m ↦ (hlam m).le) hr.le hbound n
  have hy_small : MemVpOrliczSmallZero block lam M p y := by
    intro ρ hρ; rw [Metric.tendsto_atTop]; intro ε hε
    set r : ℝ := min (ρ / 2) ((ε / 3) ^ (1 / H))
    have hr_pos : 0 < r := lt_min (half_pos hρ) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨N, hN⟩ := htail r hr_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hu_mem N) (ρ / 2) (half_pos hρ)
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hy_split : y = u N + (y - u N) := by ext k; simp only [Pi.add_apply, Pi.sub_apply]; abel
    have hrH_le : r ^ H ≤ ε / 3 := by
      calc r ^ H ≤ ((ε / 3) ^ (1 / H)) ^ H :=
            Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hHpos.le
        _ = ε / 3 := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hHpos.ne',
            Real.rpow_one]
    have htail_bd : vpOrliczMean block lam M p (ρ / 2) (y - u N) n ≤ ε / 3 := by
      have hneg : vpOrliczMean block lam M p r (y - u N) n =
          vpOrliczMean block lam M p r (u N - y) n := by
        rw [show y - u N = -(u N - y) by ext k; simp, vpOrliczMean_neg]
      exact (vpOrliczMean_anti_radius (hlam n).le block M (fun k ↦ (hp_pos k).le) hr_pos
        (min_le_left _ _) (y - u N)).trans (hneg ▸ (hN N le_rfl n).trans hrH_le)
    have h2max : 2 * max (ρ / 2) (ρ / 2) = ρ := by rw [max_self]; ring
    have hadd := vpOrliczMean_add_le_two_max (hlam n).le block M (fun k ↦ (hp_pos k).le)
      (half_pos hρ) (half_pos hρ) (u N) (y - u N)
    rw [h2max, ← hy_split] at hadd
    have hnn := vpOrliczMean_nonneg (hlam n).le block M p hρ.le y
    have hN0_lt : vpOrliczMean block lam M p (ρ / 2) (u N) n < ε / 3 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  refine ⟨y, hy_small, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpOrliczFNorm_nonneg block lam M p _)]
  have hle : vpOrliczFNorm block lam M p (u i - y) ≤ ε / 2 := by
    refine vpOrliczFNorm_le_of_forall_le (half_pos hε) fun n ↦ ?_
    have hrpow := Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n).le block M p
      (half_pos hε).le _) (hN i hi n) (one_div_nonneg.2 hHpos.le)
    rwa [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hHpos.ne', Real.rpow_one] at hrpow
  exact hle.trans_lt (half_lt_self hε)

namespace VpOrliczSmallZeroSpace
variable {E : Type*} [SeminormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
  {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
/-- Coercion of `VpOrliczSmallZeroSpace` elements to underlying sequences `ℕ → E`. -/
instance : FunLike (VpOrliczSmallZeroSpace E block lam M p) ℕ E where
  coe x := x.toFun; coe_injective x y h := by cases x; cases y; congr

@[simp] theorem coe_mk (x : ℕ → E) (hx : MemVpOrliczSmallZero block lam M p x) (k : ℕ) :
    (⟨x, hx⟩ : VpOrliczSmallZeroSpace E block lam M p) k = x k := rfl
end VpOrliczSmallZeroSpace

namespace VpOrliczZeroSpace
/-- Completeness of `VpOrliczZeroSpace E block lam M p` when `E` is complete, every coordinate
lies in some block, and `M` satisfies `M.GlobalDelta2`. -/
noncomputable instance instCompleteSpace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    [hM : Fact M.GlobalDelta2] [hp_pos : Fact (∀ k, 0 < p k)]
    [hp_bdd : Fact (BddAbove (Set.range p))] [hlam : Fact (∀ n, 0 < lam n)]
    [hblock : Fact (∀ k, ∃ n, k ∈ block n)] :
    CompleteSpace (VpOrliczZeroSpace E block lam M p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_mem : ∀ i, MemVpOrliczSmallZero block lam M p (u i) := fun i ↦
    (memVpOrliczZero_iff_memVpOrliczSmallZero_of_globalDelta2 (fun n ↦ (hlam.out n).le) hM.out
      hp_pos.out hp_bdd.out).1 (u i).mem'
  have hu_cauchy : ∀ r > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      vpOrliczFNorm block lam M p ((u i : ℕ → E) - (u j : ℕ → E)) < r := fun r hr ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu r hr
    exact ⟨N, fun i hi j hj ↦ by simpa [dist_eq] using hN i hi j hj⟩
  obtain ⟨y, hy_small, hy_tend⟩ := exists_tendsto_of_cauchy_vpOrliczFNorm hlam.out hblock.out
    hp_pos.out hu_mem hu_cauchy
  refine ⟨⟨y, hy_small.memVpOrliczZero⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_tend ε hε
  refine ⟨N, fun i hi ↦ ?_⟩
  have hdi : dist (u i) ⟨y, hy_small.memVpOrliczZero⟩ =
      vpOrliczFNorm block lam M p ((u i : ℕ → E) - y) := rfl
  rw [hdi]; simpa [Real.dist_eq, abs_of_nonneg (vpOrliczFNorm_nonneg block lam M p _)] using hN i hi
end VpOrliczZeroSpace

/-- Unconditional completeness of the small null space `VpOrliczSmallZeroSpace` for any
`OrliczFun M`. -/
theorem complete_of_cauchy_memVpOrliczSmallZero {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hblock : ∀ k, ∃ n, k ∈ block n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) {u : ℕ → VpOrliczSmallZeroSpace E block lam M p}
    (hu : ∀ r > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      vpOrliczFNorm block lam M p ((u i : ℕ → E) - (u j : ℕ → E)) < r) :
    ∃ y : VpOrliczSmallZeroSpace E block lam M p,
      Tendsto (fun i ↦ vpOrliczFNorm block lam M p ((u i : ℕ → E) - (y : ℕ → E)))
        atTop (𝓝 0) := by
  obtain ⟨y, hy_small, hy_tend⟩ := exists_tendsto_of_cauchy_vpOrliczFNorm hlam hblock hp_pos
    (fun i ↦ (u i).mem') hu
  exact ⟨⟨y, hy_small⟩, hy_tend⟩

end BundledSpaces

/-! ### The `≤ 1` Luxemburg gauge and `1 ≤ p_k` dichotomy -/

section LuxemburgGauge

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The `≤ 1` Luxemburg gauge `inf {r > 0 | ∀ n, vpOrliczMean block lam M p r x n ≤ 1}`. -/
noncomputable def vpOrliczLuxemburgNorm (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ n, vpOrliczMean block lam M p r x n ≤ 1}

theorem vpOrliczLuxemburgNorm_def (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E) :
    vpOrliczLuxemburgNorm block lam M p x =
      sInf {r : ℝ | 0 < r ∧ ∀ n, vpOrliczMean block lam M p r x n ≤ 1} := rfl

/-- Nonnegativity of `vpOrliczLuxemburgNorm`. -/
theorem vpOrliczLuxemburgNorm_nonneg (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E) :
    0 ≤ vpOrliczLuxemburgNorm block lam M p x := Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Any `r > 0` with `∀ n, vpOrliczMean block lam M p r x n ≤ 1` bounds `vpOrliczLuxemburgNorm`
above. -/
theorem vpOrliczLuxemburgNorm_le_of_forall_le {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} {x : ℕ → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ n, vpOrliczMean block lam M p r x n ≤ 1) :
    vpOrliczLuxemburgNorm block lam M p x ≤ r := csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hr, h⟩

/-- When `1 ≤ p k` for all `k`, every `x ∈ [V, λ, M, p]_∞` has a nonempty Luxemburg gauge set. -/
theorem nonempty_vpOrliczLuxemburgSet_of_memVpOrliczBounded {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp1 : ∀ k, 1 ≤ p k) {x : ℕ → E} (hx : MemVpOrliczBounded block lam M p x) :
    {r : ℝ | 0 < r ∧ ∀ n, vpOrliczMean block lam M p r x n ≤ 1}.Nonempty := by
  obtain ⟨ρ₀, hρ₀, B, hB⟩ := hx
  set c : ℝ := max 1 B; have hc1 : 1 ≤ c := le_max_left _ _; have hc0 : 0 < c := by positivity
  refine ⟨c * ρ₀, mul_pos hc0 hρ₀, fun n ↦ ?_⟩
  have hmean : vpOrliczMean block lam M p (c * ρ₀) x n ≤
      c⁻¹ * vpOrliczMean block lam M p ρ₀ x n := by
    rw [vpOrliczMean_def, vpOrliczMean_def, mul_left_comm c⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam n))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show ‖x k‖ / (c * ρ₀) = c⁻¹ * (‖x k‖ / ρ₀) by field_simp [hc0.ne', hρ₀.ne']]
    have hM := M.map_mul_le (inv_nonneg.2 hc0.le) (inv_le_one_of_one_le₀ hc1)
      (div_nonneg (norm_nonneg (x k)) hρ₀.le)
    have hrpow := Real.rpow_le_rpow (M.nonneg (mul_nonneg (inv_nonneg.2 hc0.le)
      (div_nonneg (norm_nonneg (x k)) hρ₀.le))) hM (zero_le_one.trans (hp1 k))
    rw [Real.mul_rpow (inv_nonneg.2 hc0.le) (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₀.le))]
      at hrpow
    have hc_pow := Real.rpow_le_self_of_le_one (inv_nonneg.2 hc0.le)
      (inv_le_one_of_one_le₀ hc1) (hp1 k)
    exact hrpow.trans (mul_le_mul_of_nonneg_right hc_pow
      (Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₀.le)) _))
  exact hmean.trans ((mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (inv_nonneg.2 hc0.le)).trans
    ((inv_mul_le_iff₀ hc0).2 ((le_max_right 1 B).trans_eq (mul_one c).symm)))

/-- **Triangle inequality for `vpOrliczLuxemburgNorm` when `∀ k, 1 ≤ p k`**. -/
theorem vpOrliczLuxemburgNorm_add_le {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp1 : ∀ k, 1 ≤ p k) {x y : ℕ → E} (hx : MemVpOrliczBounded block lam M p x)
    (hy : MemVpOrliczBounded block lam M p y) :
    vpOrliczLuxemburgNorm block lam M p (x + y) ≤
      vpOrliczLuxemburgNorm block lam M p x + vpOrliczLuxemburgNorm block lam M p y := by
  let Sx := {r : ℝ | 0 < r ∧ ∀ n, vpOrliczMean block lam M p r x n ≤ 1}
  let Sy := {r : ℝ | 0 < r ∧ ∀ n, vpOrliczMean block lam M p r y n ≤ 1}
  have hSx : Sx.Nonempty := nonempty_vpOrliczLuxemburgSet_of_memVpOrliczBounded hlam hp1 hx
  have hSy : Sy.Nonempty := nonempty_vpOrliczLuxemburgSet_of_memVpOrliczBounded hlam hp1 hy
  have hadd_mem : ∀ r₁ ∈ Sx, ∀ r₂ ∈ Sy,
      ∀ n, vpOrliczMean block lam M p (r₁ + r₂) (x + y) n ≤ 1 := by
    intro r₁ hr₁ r₂ hr₂ n
    have hr : 0 < r₁ + r₂ := add_pos hr₁.1 hr₂.1
    have hθ₁ : 0 ≤ r₁ / (r₁ + r₂) := div_nonneg hr₁.1.le hr.le
    have hθ₂ : 0 ≤ r₂ / (r₁ + r₂) := div_nonneg hr₂.1.le hr.le
    have hθ_sum : r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) = 1 := by rw [← add_div, div_self hr.ne']
    have hmean_le : vpOrliczMean block lam M p (r₁ + r₂) (x + y) n ≤
        (r₁ / (r₁ + r₂)) * vpOrliczMean block lam M p r₁ x n +
        (r₂ / (r₁ + r₂)) * vpOrliczMean block lam M p r₂ y n := by
      rw [vpOrliczMean_def, vpOrliczMean_def, vpOrliczMean_def, mul_left_comm (r₁ / _),
        mul_left_comm (r₂ / _), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam n))
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hnorm : ‖(x + y) k‖ / (r₁ + r₂) ≤
          (r₁ / (r₁ + r₂)) * (‖x k‖ / r₁) + (r₂ / (r₁ + r₂)) * (‖y k‖ / r₂) :=
        (div_le_div_of_nonneg_right (norm_add_le (x k) (y k)) hr.le).trans_eq (by
          field_simp [hr₁.1.ne', hr₂.1.ne', hr.ne'])
      have hM1 := M.monotoneOn (div_nonneg (norm_nonneg ((x + y) k)) hr.le)
        (add_nonneg (mul_nonneg hθ₁ (div_nonneg (norm_nonneg (x k)) hr₁.1.le))
          (mul_nonneg hθ₂ (div_nonneg (norm_nonneg (y k)) hr₂.1.le))) hnorm
      have hM2 := M.convex_comb_le hθ₁ hθ₂ hθ_sum (div_nonneg (norm_nonneg (x k)) hr₁.1.le)
        (div_nonneg (norm_nonneg (y k)) hr₂.1.le)
      have hpow1 := Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg ((x + y) k)) hr.le))
        (hM1.trans hM2) (zero_le_one.trans (hp1 k))
      have hconv := (convexOn_rpow (hp1 k)).2 (M.nonneg (div_nonneg (norm_nonneg (x k)) hr₁.1.le))
        (M.nonneg (div_nonneg (norm_nonneg (y k)) hr₂.1.le)) hθ₁ hθ₂ hθ_sum
      simpa only [smul_eq_mul] using hpow1.trans hconv
    calc vpOrliczMean block lam M p (r₁ + r₂) (x + y) n
        ≤ (r₁ / (r₁ + r₂)) * vpOrliczMean block lam M p r₁ x n +
            (r₂ / (r₁ + r₂)) * vpOrliczMean block lam M p r₂ y n := hmean_le
      _ ≤ (r₁ / (r₁ + r₂)) * 1 + (r₂ / (r₁ + r₂)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hr₁.2 n) hθ₁)
            (mul_le_mul_of_nonneg_left (hr₂.2 n) hθ₂)
      _ = 1 := by linarith
  have h1 : ∀ r₂ ∈ Sy, vpOrliczLuxemburgNorm block lam M p (x + y) - r₂ ≤
      vpOrliczLuxemburgNorm block lam M p x := fun r₂ hr₂ ↦ by
    rw [vpOrliczLuxemburgNorm_def]
    exact le_csInf hSx fun r₁ hr₁ ↦ sub_le_iff_le_add.2 <|
      vpOrliczLuxemburgNorm_le_of_forall_le (add_pos hr₁.1 hr₂.1) (hadd_mem r₁ hr₁ r₂ hr₂)
  have h2 : vpOrliczLuxemburgNorm block lam M p (x + y) -
      vpOrliczLuxemburgNorm block lam M p x ≤ vpOrliczLuxemburgNorm block lam M p y := by
    rw [vpOrliczLuxemburgNorm_def]; exact le_csInf hSy fun r₂ hr₂ ↦ sub_le_comm.1 (h1 r₂ hr₂)
  linarith

private lemma single_half_mem_luxemburg {m : ℕ} (hm : 1 ≤ m) :
    vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight
      (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun _ ↦ (1 / 2 : ℝ))
      (Pi.single m (1 : ℝ)) ≤ (((m : ℝ) + 1) ^ 2)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set r : ℝ := (((m : ℝ) + 1) ^ 2)⁻¹
  have hr_pos : 0 < r := inv_pos.2 (pow_pos hm_pos 2)
  refine vpOrliczLuxemburgNorm_le_of_forall_le hr_pos fun n ↦ ?_
  rw [vpOrliczMean_def, vpBlock_cesaroWeight, cesaroWeight_apply]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl)
        (‖(Pi.single m (1 : ℝ) : ℕ → ℝ) k‖ / r)) ^ (1 / 2 : ℝ) =
      if m ≤ n then ((1 : ℝ) / r) ^ (1 / 2 : ℝ) else 0 := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl)
          (‖(Pi.single m (1 : ℝ) : ℕ → ℝ) k‖ / r)) ^ (1 / 2 : ℝ) =
          if k = m then ((1 : ℝ) / r) ^ (1 / 2 : ℝ) else 0 := fun k _ ↦ by
      by_cases hkm : k = m
      · subst hkm; simp [PaperLib.MusielakOrliczSeq.OrliczFun.power_apply]
      · rw [Pi.single_eq_of_ne hkm, ite_eq_right hkm]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hsum]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, show (1 : ℝ) / r = ((m : ℝ) + 1) ^ 2 by simp [r],
      show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast hm_pos.le (by norm_num : (2 : ℕ) ≠ 0)]
    exact inv_mul_le_one_of_le₀ (by exact_mod_cast Nat.add_le_add_right hmn 1) (by positivity)
  · rw [ite_eq_right hmn, mul_zero]; exact zero_le_one

/-- Counterexample showing `1 ≤ p k` is sharp: for `p_k = 1 / 2`, `M(t) = t`, and
`cesaroWeight`, the `≤ 1` Luxemburg gauge violates the triangle inequality. -/
theorem not_triangle_vpOrliczLuxemburgGauge_half :
    let M := PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → ℝ := Pi.single 1 1
    let y : ℕ → ℝ := Pi.single 2 1
    vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p x +
      vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p y <
      vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p (x + y) := by
  intro M p x y
  have hx : vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p x ≤ 1 / 4 := by
    simpa [M, p, x] using (single_half_mem_luxemburg (m := 1) le_rfl).trans_eq (by norm_num)
  have hy : vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p y ≤ 1 / 9 := by
    simpa [M, p, y] using (single_half_mem_luxemburg (m := 2) (by norm_num)).trans_eq (by norm_num)
  have hxy_lb : (4 / 9 : ℝ) ≤
      vpOrliczLuxemburgNorm (vpBlock cesaroWeight) cesaroWeight M p (x + y) := by
    rw [vpOrliczLuxemburgNorm_def]
    refine le_csInf ⟨1, zero_lt_one, fun n ↦ ?_⟩ fun r ⟨hr_pos, hr_bd⟩ ↦ ?_
    · rw [vpOrliczMean_def, vpBlock_cesaroWeight, cesaroWeight_apply]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (M (‖(x + y) k‖ / 1)) ^ (p k) ≤ 1 := fun k _ ↦ by
        have hle2 : ‖(x + y) k‖ ≤ 1 := by
          dsimp [x, y]; by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h1, h2]
        have hM1 : M (‖(x + y) k‖ / 1) ≤ 1 := by
          simpa [M, PaperLib.MusielakOrliczSeq.OrliczFun.power_apply] using hle2
        exact Real.rpow_le_one (M.nonneg (div_nonneg (norm_nonneg _) zero_le_one)) hM1 (by norm_num)
      calc (((n : ℝ) + 1)⁻¹) * ∑ k ∈ Finset.range (n + 1), (M (‖(x + y) k‖ / 1)) ^ (p k)
          ≤ (((n : ℝ) + 1)⁻¹) * ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              Nat.cast_add, Nat.cast_one]
            exact inv_mul_cancel₀ (by positivity)
    · have hn2 := hr_bd 2
      rw [vpOrliczMean_def, vpBlock_cesaroWeight, cesaroWeight_apply] at hn2
      have hsum2 : ∑ k ∈ Finset.range 3, (M (‖(x + y) k‖ / r)) ^ (p k) =
          2 * ((1 / r) ^ (1 / 2 : ℝ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]
        have h0 : (x + y) 0 = 0 := by simp [x, y]
        have h1 : (x + y) 1 = 1 := by simp [x, y]
        have h2 : (x + y) 2 = 1 := by simp [x, y]
        simp only [h0, h1, h2, norm_zero, zero_div, norm_one, M, p,
          PaperLib.MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_one,
          Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_add]
        ring
      rw [show (2 : ℕ) + 1 = 3 by norm_num, hsum2] at hn2
      have hsq : ((1 / r) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (by linarith) 2
      rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.rpow_inv_natCast_pow (by positivity) (by norm_num : (2 : ℕ) ≠ 0)] at hsq
      have h94 : (1 : ℝ) ≤ (9 / 4) * r := (div_le_iff₀ hr_pos).1 (by linarith)
      linarith
  linarith

end LuxemburgGauge

end ValleePoussin
