module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Semipositive and Integrable Adelic Metrics

Weighted `ℓ¹` Banach spaces of continuous adelic potentials over an arbitrary place index `Ω`,
positive continuous local metric weights across Archimedean and non-Archimedean places, complete
metric spaces of continuous adelic metrics, model/Zhang semipositive and DSP (integrable) adelic
metrics, and non-vacuity witnesses under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
universe u v
open Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone
/-! ### Section 1: Weighted `ℓ¹` Adelic Potential Space -/

section LocalSupNorm
variable {Z : Type u} [TopologicalSpace Z]
/-- Supremum norm `⨆ x : Z, |f x|` of a real-valued continuous function `f : C(Z, ℝ)`. -/
noncomputable def localSupNorm (f : C(Z, ℝ)) : ℝ := ⨆ x : Z, |f x|

/-- Unfolding lemma for `localSupNorm`. -/
theorem localSupNorm_def (f : C(Z, ℝ)) : localSupNorm f = ⨆ x : Z, |f x| := by rfl

/-- Nonnegativity of `localSupNorm`. -/
theorem localSupNorm_nonneg (f : C(Z, ℝ)) : 0 ≤ localSupNorm f :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The local supremum norm of the zero continuous function vanishes. -/
@[simp, grind =] theorem localSupNorm_zero : localSupNorm (0 : C(Z, ℝ)) = 0 := by
  simp [localSupNorm_def]

/-- Invariance of `localSupNorm` under negation. -/
@[simp, grind =] theorem localSupNorm_neg (f : C(Z, ℝ)) : localSupNorm (-f) = localSupNorm f := by
  simp only [localSupNorm_def, ContinuousMap.neg_apply, abs_neg]

/-- On a compact space, `|f x| ≤ localSupNorm f`. -/
theorem abs_le_localSupNorm [CompactSpace Z] (f : C(Z, ℝ)) (x : Z) : |f x| ≤ localSupNorm f :=
  le_ciSup (by simpa only [Set.image_univ] using
    isCompact_univ.bddAbove_image f.continuous.abs.continuousOn) x

/-- Characterization of `localSupNorm f ≤ c` for `0 ≤ c` on a compact space. -/
theorem localSupNorm_le_iff [CompactSpace Z] {f : C(Z, ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    localSupNorm f ≤ c ↔ ∀ x : Z, |f x| ≤ c :=
  ⟨fun h x ↦ (abs_le_localSupNorm f x).trans h, fun h ↦ Real.iSup_le h hc⟩

/-- Upper bound criterion for `localSupNorm f` on a compact space. -/
theorem localSupNorm_le [CompactSpace Z] {f : C(Z, ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Z, |f x| ≤ c) : localSupNorm f ≤ c := (localSupNorm_le_iff hc).mpr h

/-- On a compact space, `localSupNorm f` equals `‖BoundedContinuousFunction.mkOfCompact f‖`. -/
theorem localSupNorm_eq_norm_mkOfCompact [CompactSpace Z] (f : C(Z, ℝ)) :
    localSupNorm f = ‖BoundedContinuousFunction.mkOfCompact f‖ :=
  le_antisymm
    (localSupNorm_le (norm_nonneg _) fun x ↦ by
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.mkOfCompact_apply] using
        BoundedContinuousFunction.norm_coe_le_norm (BoundedContinuousFunction.mkOfCompact f) x)
    ((BoundedContinuousFunction.norm_le (localSupNorm_nonneg f)).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.mkOfCompact_apply] using
        abs_le_localSupNorm f x)

/-- Triangle inequality for `localSupNorm` on a compact space. -/
theorem localSupNorm_add_le [CompactSpace Z] (f g : C(Z, ℝ)) :
    localSupNorm (f + g) ≤ localSupNorm f + localSupNorm g :=
  localSupNorm_le (add_nonneg (localSupNorm_nonneg f) (localSupNorm_nonneg g)) fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_localSupNorm f x) (abs_le_localSupNorm g x))

/-- Scalar homogeneity of `localSupNorm` on a compact space. -/
@[simp, grind =] theorem localSupNorm_smul [CompactSpace Z] (c : ℝ) (f : C(Z, ℝ)) :
    localSupNorm (c • f) = |c| * localSupNorm f := by
  rw [localSupNorm_eq_norm_mkOfCompact, localSupNorm_eq_norm_mkOfCompact]
  have h : BoundedContinuousFunction.mkOfCompact (c • f) =
      c • BoundedContinuousFunction.mkOfCompact f := by ext x; rfl
  rw [h, norm_smul, Real.norm_eq_abs]

/-- On a compact space, `localSupNorm f = 0` iff `f = 0`. -/
theorem localSupNorm_eq_zero_iff [CompactSpace Z] {f : C(Z, ℝ)} : localSupNorm f = 0 ↔ f = 0 := by
  rw [localSupNorm_eq_norm_mkOfCompact, norm_eq_zero]
  exact ⟨fun h ↦ by ext x; exact DFunLike.congr_fun h x, fun h ↦ by subst h; ext x; rfl⟩
end LocalSupNorm

/-- Strictly positive place weights `w : Ω → ℝ` indexing an adelic norm. -/
@[ext] structure PosPlaceWeights (Ω : Type v) where
  /-- Positive real weight attached to each place `v : Ω`. -/
  weight : Ω → ℝ
  /-- Strict positivity of every place weight. -/
  weight_pos : ∀ v : Ω, 0 < weight v

/-- Every weight in `PosPlaceWeights` is nonnegative. -/
theorem PosPlaceWeights.weight_nonneg {Ω : Type v} (w : PosPlaceWeights Ω) (v : Ω) :
    0 ≤ w.weight v := (w.weight_pos v).le

/-- Weighted `ℓ¹` space of continuous adelic potentials `φ = (φ_v)_{v ∈ Ω}` on compact spaces
`Y v`, supporting mixed Archimedean and non-Archimedean places uniformly. -/
@[ext] structure AdelicPotential {Ω : Type v} (w : PosPlaceWeights Ω) (Y : Ω → Type u)
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] where
  /-- Placewise continuous real-valued potential `φ_v : C(Y v, ℝ)`. -/
  toFun : ∀ v : Ω, C(Y v, ℝ)
  /-- Weighted `ℓ¹` summability `∑' v, w_v * ‖φ_v‖_∞ < ∞`. -/
  summable_weight_mul_norm : Summable fun v : Ω ↦ w.weight v * localSupNorm (toFun v)

namespace AdelicPotential
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]

instance instZero : Zero (AdelicPotential w Y) where
  zero := { toFun := fun _ ↦ 0, summable_weight_mul_norm := by simp [summable_zero] }

/-- Evaluation of `0 : AdelicPotential w Y` at a place `v`. -/
@[simp, grind =] theorem zero_toFun (v : Ω) : (0 : AdelicPotential w Y).toFun v = 0 := rfl

instance instAdd : Add (AdelicPotential w Y) where
  add φ ψ := ⟨fun v ↦ φ.toFun v + ψ.toFun v, Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
    (fun v ↦ (mul_le_mul_of_nonneg_left (localSupNorm_add_le _ _)
      (w.weight_nonneg v)).trans_eq (mul_add _ _ _))
    (φ.summable_weight_mul_norm.add ψ.summable_weight_mul_norm)⟩

/-- Evaluation of `φ + ψ` at a place `v`. -/
@[simp, grind =] theorem add_toFun (φ ψ : AdelicPotential w Y) (v : Ω) :
    (φ + ψ).toFun v = φ.toFun v + ψ.toFun v := rfl

instance instNeg : Neg (AdelicPotential w Y) where
  neg φ := ⟨fun v ↦ -φ.toFun v, by simpa only [localSupNorm_neg] using φ.summable_weight_mul_norm⟩

/-- Evaluation of `-φ` at a place `v`. -/
@[simp, grind =] theorem neg_toFun (φ : AdelicPotential w Y) (v : Ω) :
    (-φ).toFun v = -φ.toFun v := rfl

instance instSub : Sub (AdelicPotential w Y) where
  sub φ ψ := ⟨fun v ↦ φ.toFun v - ψ.toFun v, by
    simpa only [add_toFun, neg_toFun, ← sub_eq_add_neg] using (φ + -ψ).summable_weight_mul_norm⟩

/-- Evaluation of `φ - ψ` at a place `v`. -/
@[simp, grind =] theorem sub_toFun (φ ψ : AdelicPotential w Y) (v : Ω) :
    (φ - ψ).toFun v = φ.toFun v - ψ.toFun v := rfl

instance instSMul : SMul ℝ (AdelicPotential w Y) where
  smul c φ := ⟨fun v ↦ c • φ.toFun v, by
    have h : (fun v ↦ w.weight v * localSupNorm (c • φ.toFun v)) =
        fun v ↦ |c| * (w.weight v * localSupNorm (φ.toFun v)) := by
          ext v; rw [localSupNorm_smul]; ring
    rw [h]; exact φ.summable_weight_mul_norm.mul_left |c|⟩

/-- Evaluation of `c • φ` at a place `v`. -/
@[simp, grind =] theorem smul_toFun (c : ℝ) (φ : AdelicPotential w Y) (v : Ω) :
    (c • φ).toFun v = c • φ.toFun v := rfl

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AdelicPotential w Y) where
  add_assoc _ _ _ := by ext v x; exact add_assoc _ _ _
  zero_add _ := by ext v x; exact zero_add _
  add_zero _ := by ext v x; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  sub_eq_add_neg _ _ := by ext v x; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext v x; exact neg_add_cancel _
  add_comm _ _ := by ext v x; exact add_comm _ _
  norm φ := ∑' v : Ω, w.weight v * localSupNorm (φ.toFun v)
  dist φ ψ := ∑' v : Ω, w.weight v * localSupNorm (φ.toFun v - ψ.toFun v)
  dist_self _ := by simp
  dist_comm φ ψ := by congr 1; ext v; rw [← neg_sub (ψ.toFun v), localSupNorm_neg]
  dist_triangle φ ψ χ := by
    have h12 : Summable fun v ↦ w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) :=
      (φ - ψ).summable_weight_mul_norm
    have h23 : Summable fun v ↦ w.weight v * localSupNorm (ψ.toFun v - χ.toFun v) :=
      (ψ - χ).summable_weight_mul_norm
    rw [← h12.tsum_add h23]
    refine Summable.tsum_le_tsum (fun v ↦ ?_) (φ - χ).summable_weight_mul_norm (h12.add h23)
    have hsub : φ.toFun v - χ.toFun v = (φ.toFun v - ψ.toFun v) + (ψ.toFun v - χ.toFun v) := by
      ext x; simp
    exact (mul_le_mul_of_nonneg_left (hsub ▸ localSupNorm_add_le _ _)
      (w.weight_nonneg v)).trans_eq (mul_add _ _ _)
  eq_of_dist_eq_zero {φ ψ} h := by
    refine AdelicPotential.ext (funext fun v ↦ ?_)
    have hle : w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) ≤ 0 := by
      rw [← h]
      exact (φ - ψ).summable_weight_mul_norm.le_tsum v fun u _ ↦
        mul_nonneg (w.weight_nonneg u) (localSupNorm_nonneg _)
    have h0 := le_antisymm hle (mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
    exact sub_eq_zero.mp (localSupNorm_eq_zero_iff.mp
      ((mul_eq_zero.mp h0).resolve_left (w.weight_pos v).ne'))
  dist_eq φ ψ := by
    congr 1; ext v
    rw [add_toFun, neg_toFun, neg_add_eq_sub, ← neg_sub (φ.toFun v), localSupNorm_neg]

/-- Unfolding formula for the weighted `ℓ¹` norm on `AdelicPotential`. -/
theorem norm_eq (φ : AdelicPotential w Y) :
    ‖φ‖ = ∑' v : Ω, w.weight v * localSupNorm (φ.toFun v) := by rfl

/-- Unfolding formula for the weighted `ℓ¹` distance on `AdelicPotential`. -/
theorem dist_eq (φ ψ : AdelicPotential w Y) :
    dist φ ψ = ∑' v : Ω, w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) := by rfl

noncomputable instance instNormedSpace : NormedSpace ℝ (AdelicPotential w Y) where
  one_smul _ := by ext v x; exact one_smul ℝ _
  mul_smul r s _ := by ext v x; exact mul_smul r s _
  smul_zero r := by ext v _; exact smul_zero r
  smul_add r _ _ := by ext v x; exact smul_add r _ _
  add_smul r s _ := by ext v x; exact add_smul r s _
  zero_smul _ := by ext v x; exact zero_smul ℝ _
  norm_smul_le c φ := by
    rw [norm_eq, norm_eq, Real.norm_eq_abs]
    have h : (fun v ↦ w.weight v * localSupNorm ((c • φ).toFun v)) =
        fun v ↦ |c| * (w.weight v * localSupNorm (φ.toFun v)) := by
      ext v; rw [smul_toFun, localSupNorm_smul]; ring
    rw [h, tsum_mul_left]

/-- Placewise supremum norm bound `localSupNorm (φ.toFun v) ≤ (w.weight v)⁻¹ * ‖φ‖`. -/
theorem localSupNorm_le_inv_weight_mul_norm (φ : AdelicPotential w Y) (v : Ω) :
    localSupNorm (φ.toFun v) ≤ (w.weight v)⁻¹ * ‖φ‖ := by
  have hle : w.weight v * localSupNorm (φ.toFun v) ≤ ‖φ‖ := by
    rw [norm_eq]
    exact φ.summable_weight_mul_norm.le_tsum v fun u _ ↦
      mul_nonneg (w.weight_nonneg u) (localSupNorm_nonneg _)
  rw [← inv_mul_cancel_left₀ (w.weight_pos v).ne' (localSupNorm (φ.toFun v))]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (w.weight_nonneg v))

/-- Bounded linear evaluation map at place `v : Ω` into bounded continuous functions `Y v →ᵇ ℝ`. -/
noncomputable def evalPlace (v : Ω) : AdelicPotential w Y →L[ℝ] (Y v →ᵇ ℝ) :=
  LinearMap.mkContinuous ⟨⟨fun φ ↦ BoundedContinuousFunction.mkOfCompact (φ.toFun v),
    fun _ _ ↦ by ext x; rfl⟩, fun _ _ ↦ by ext x; rfl⟩ (w.weight v)⁻¹ fun φ ↦ by
      change ‖BoundedContinuousFunction.mkOfCompact (φ.toFun v)‖ ≤ (w.weight v)⁻¹ * ‖φ‖
      rw [← localSupNorm_eq_norm_mkOfCompact]; exact localSupNorm_le_inv_weight_mul_norm φ v

/-- Formula for `evalPlace v φ`. -/
@[simp, grind =] theorem evalPlace_apply (v : Ω) (φ : AdelicPotential w Y) :
    evalPlace v φ = BoundedContinuousFunction.mkOfCompact (φ.toFun v) := by rfl

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cauchySeq_finset_sum_le {u : ℕ → AdelicPotential w Y} {g : ∀ v : Ω, Y v →ᵇ ℝ}
    (hg : ∀ v : Ω, Tendsto (fun n ↦ evalPlace v (u n)) atTop (𝓝 (g v)))
    {m : ℕ} {ε : ℝ} (hε : ∀ᶠ n in atTop, dist (u m) (u n) ≤ ε) (s : Finset Ω) :
    ∑ v ∈ s, w.weight v * localSupNorm ((u m).toFun v - (g v).toContinuousMap) ≤ ε := by
  have hlim : Tendsto
      (fun n ↦ ∑ v ∈ s, w.weight v * localSupNorm ((u m).toFun v - (u n).toFun v)) atTop
      (𝓝 (∑ v ∈ s, w.weight v * localSupNorm ((u m).toFun v - (g v).toContinuousMap))) := by
    refine tendsto_finset_sum' s fun v _ ↦ Tendsto.const_mul (w.weight v) ?_
    have heq_n : ∀ n, ‖evalPlace v (u m) - evalPlace v (u n)‖ =
        localSupNorm ((u m).toFun v - (u n).toFun v) := fun n ↦ by
      rw [localSupNorm_eq_norm_mkOfCompact]; congr 1
    have heq_lim : ‖evalPlace v (u m) - g v‖ =
        localSupNorm ((u m).toFun v - (g v).toContinuousMap) := by
      rw [localSupNorm_eq_norm_mkOfCompact]; congr 1
    simpa only [heq_n, heq_lim] using ((tendsto_const_nhds (x :=
      evalPlace v (u m))).sub (hg v)).norm
  refine le_of_tendsto hlim (hε.mono fun n hn ↦ ?_)
  have hsub : Summable fun v : Ω ↦ w.weight v * localSupNorm ((u m).toFun v - (u n).toFun v) :=
    (u m - u n).summable_weight_mul_norm
  exact (hsub.sum_le_tsum s fun v _ ↦ mul_nonneg (w.weight_nonneg v)
    (localSupNorm_nonneg _)).trans ((dist_eq (u m) (u n)).symm.le.trans hn)

private lemma dist_le_of_finset_bound (φ ψ : AdelicPotential w Y) {c : ℝ}
    (hc : ∀ s : Finset Ω, ∑ v ∈ s, w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) ≤ c) :
    dist φ ψ ≤ c := by
  rw [dist_eq]
  have hsub : Summable fun v : Ω ↦ w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) :=
    (φ - ψ).summable_weight_mul_norm
  exact le_of_tendsto hsub.hasSum (Filter.Eventually.of_forall hc)

/-- **Completeness of `AdelicPotential`**: `AdelicPotential w Y` is a Banach space for every family
of compact spaces `Y v` and positive place weights `w`. -/
instance instCompleteSpaceAdelicPotential : CompleteSpace (AdelicPotential w Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose g hg using fun v : Ω ↦
    cauchySeq_tendsto_of_complete ((evalPlace v).uniformContinuous.comp_cauchySeq hu)
  let φFun : ∀ v : Ω, C(Y v, ℝ) := fun v ↦ (g v).toContinuousMap
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hsum_diff : Summable fun v : Ω ↦ w.weight v * localSupNorm ((u N₀).toFun v - φFun v) :=
    summable_of_sum_le (c := 1) (fun v ↦ mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
      fun s ↦ cauchySeq_finset_sum_le hg (ε := 1)
        (by filter_upwards [eventually_ge_atTop N₀] with n hn using (hN₀ N₀ le_rfl n hn).le) s
  have hsum_φ : Summable fun v : Ω ↦ w.weight v * localSupNorm (φFun v) :=
    Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
      (fun v ↦ by
        have hdecomp : φFun v = (u N₀).toFun v + -((u N₀).toFun v - φFun v) := by ext x; simp
        have htr : localSupNorm (φFun v) ≤
            localSupNorm ((u N₀).toFun v) + localSupNorm ((u N₀).toFun v - φFun v) := by
          simpa only [← hdecomp, localSupNorm_neg] using
            localSupNorm_add_le ((u N₀).toFun v) (-((u N₀).toFun v - φFun v))
        exact (mul_le_mul_of_nonneg_left htr (w.weight_nonneg v)).trans_eq (mul_add _ _ _))
      ((u N₀).summable_weight_mul_norm.add hsum_diff)
  let φ : AdelicPotential w Y := ⟨φFun, hsum_φ⟩
  refine ⟨φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ (dist_le_of_finset_bound (u m) φ fun s ↦
    cauchySeq_finset_sum_le hg (ε := ε / 2)
      (by filter_upwards [eventually_ge_atTop N] with n hn using (hN m hm n hn).le) s).trans_lt
    (half_lt_self hε)⟩
end AdelicPotential

section AdelicPotentialTopology
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]

/-- An adelic potential is of **model type** if it vanishes at all but finitely many places. -/
def IsModelTypeAdelicPotential (φ : AdelicPotential w Y) : Prop :=
  ∀ᶠ v in Filter.cofinite, φ.toFun v = 0

/-- Definitional unfolding of `IsModelTypeAdelicPotential`. -/
theorem isModelTypeAdelicPotential_def (φ : AdelicPotential w Y) :
    IsModelTypeAdelicPotential φ = ∀ᶠ v in Filter.cofinite, φ.toFun v = 0 := by rfl

/-- Equivalence characterization of `IsModelTypeAdelicPotential`. -/
theorem isModelTypeAdelicPotential_iff (φ : AdelicPotential w Y) :
    IsModelTypeAdelicPotential φ ↔ ∀ᶠ v in Filter.cofinite, φ.toFun v = 0 := by rfl

/-- **Density of Cofinite-Vanishing (Model-Type) Adelic Potentials** in `AdelicPotential w Y`. -/
theorem dense_isModelTypeAdelicPotential :
    Dense {φ : AdelicPotential w Y | IsModelTypeAdelicPotential φ} := by
  classical
  rw [Metric.dense_iff]; intro φ r hr
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp φ.summable_weight_mul_norm.hasSum r hr
  have hs' : dist (∑ v ∈ s, w.weight v * localSupNorm (φ.toFun v)) ‖φ‖ < r := by
    rw [AdelicPotential.norm_eq]; exact hs s le_rfl
  let ψFun : ∀ v : Ω, C(Y v, ℝ) := fun v ↦ if v ∈ s then φ.toFun v else 0
  have hsum_ψ : Summable fun v : Ω ↦ w.weight v * localSupNorm (ψFun v) :=
    Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
      (fun v ↦ by
        by_cases hv : v ∈ s
        · simp [ψFun, hv]
        · simp only [ψFun, hv, ↓reduceIte, localSupNorm_zero, mul_zero]
          exact mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _))
      φ.summable_weight_mul_norm
  let ψ : AdelicPotential w Y := ⟨ψFun, hsum_ψ⟩
  refine ⟨ψ, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, AdelicPotential.dist_eq]
    have hsub : Summable fun v : Ω ↦ w.weight v * localSupNorm (φ.toFun v - ψ.toFun v) :=
      (φ - ψ).summable_weight_mul_norm
    have hfin : ∑ v ∈ s, w.weight v * localSupNorm (φ.toFun v) =
        ∑' v : Ω, w.weight v * localSupNorm (ψ.toFun v) := by
      rw [tsum_eq_sum (s := s)]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [ψ, ψFun, hv]
      · intro v hv; simp [ψ, ψFun, hv]
    have hsplit : (∑ v ∈ s, w.weight v * localSupNorm (φ.toFun v)) +
        (∑' v : Ω, w.weight v * localSupNorm (φ.toFun v - ψ.toFun v)) = ‖φ‖ := by
      rw [hfin, ← ψ.summable_weight_mul_norm.tsum_add hsub, AdelicPotential.norm_eq]
      congr 1; ext v; by_cases hv : v ∈ s <;> simp [ψ, ψFun, hv]
    have hle : ∑ v ∈ s, w.weight v * localSupNorm (φ.toFun v) ≤ ‖φ‖ := by
      rw [AdelicPotential.norm_eq]
      exact φ.summable_weight_mul_norm.sum_le_tsum s fun v _ ↦
        mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs'; linarith
  · change IsModelTypeAdelicPotential ψ
    rw [isModelTypeAdelicPotential_iff, Filter.eventually_cofinite]
    refine s.finite_toSet.subset fun v hv ↦ ?_
    by_contra hns; exact hv (by simp [ψ, ψFun, Finset.mem_coe.not.mp hns])

/-- **Closure of Placewise-Closed Cones**: if each `P v ⊆ C(Y v, ℝ)` is uniformly closed, then
`{φ | ∀ v, φ.toFun v ∈ P v}` is closed in `AdelicPotential w Y`. -/
theorem isClosed_placewiseClosed_adelicPotential (P : ∀ v : Ω, Set C(Y v, ℝ))
    (hP : ∀ v : Ω, IsClosed {f : Y v →ᵇ ℝ | f.toContinuousMap ∈ P v}) :
    IsClosed {φ : AdelicPotential w Y | ∀ v : Ω, φ.toFun v ∈ P v} := by
  have heq : {φ : AdelicPotential w Y | ∀ v : Ω, φ.toFun v ∈ P v} =
      ⋂ v : Ω, (AdelicPotential.evalPlace v) ⁻¹' {f : Y v →ᵇ ℝ | f.toContinuousMap ∈ P v} := by
    ext φ; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      AdelicPotential.evalPlace_apply]; rfl
  rw [heq]; exact isClosed_iInter fun v ↦ (hP v).preimage (AdelicPotential.evalPlace v).continuous

/-- Concrete non-vacuous witness on `Ω = ℕ` with unit weights: `n ↦ (1/2)^n` has norm `2`, is not
of model type, and lies in the closure of model-type potentials. -/
theorem exists_nontrivial_adelicPotential_nat :
    let w : PosPlaceWeights ℕ := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    ∃ φ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}), ‖φ‖ = 2 ∧
      ¬ IsModelTypeAdelicPotential φ ∧ φ ∈ closure
        {ψ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}) | IsModelTypeAdelicPotential ψ} := by
  intro w
  let f : ℕ → C(PUnit.{u + 1}, ℝ) := fun n ↦ ContinuousMap.const _ ((1 / 2 : ℝ) ^ n)
  have hnorm_f : ∀ n : ℕ, localSupNorm (f n) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [localSupNorm_def]; have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    simp only [f, ContinuousMap.const_apply, abs_of_nonneg h0, ciSup_const]
  have hsum : Summable fun n : ℕ ↦ w.weight n * localSupNorm (f n) := by
    simpa only [w, one_mul, hnorm_f] using summable_geometric_two
  refine ⟨⟨f, hsum⟩, ?_, ?_, dense_isModelTypeAdelicPotential ⟨f, hsum⟩⟩
  · rw [AdelicPotential.norm_eq]; simpa only [w, one_mul, hnorm_f] using tsum_geometric_two
  · rw [isModelTypeAdelicPotential_iff, Filter.eventually_cofinite]; intro hfin
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hval := DFunLike.congr_fun (by by_contra hne; exact hn.2 hne : f n = 0) PUnit.unit
    simp only [f, ContinuousMap.const_apply, ContinuousMap.zero_apply] at hval
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
end AdelicPotentialTopology

/-! ### Section 2: Positive Continuous Local Weights, Log Ratios & Local Metric Distance -/

/-- Strictly positive continuous real-valued local metric weight on a topological space `Z`. -/
@[ext] structure PosContinuousWeight (Z : Type u) [TopologicalSpace Z] where
  /-- Underlying continuous real-valued weight function on `Z`. -/
  toFun : C(Z, ℝ)
  /-- Strict positivity of the weight at every point `x : Z`. -/
  pos : ∀ x : Z, 0 < toFun x

namespace PosContinuousWeight
variable {Z : Type u} [TopologicalSpace Z]
/-- Constant unit weight `x ↦ 1`. -/
def one : PosContinuousWeight Z := ⟨ContinuousMap.const Z 1, fun _ ↦ zero_lt_one⟩

instance instOne : One (PosContinuousWeight Z) := ⟨one⟩

/-- Evaluation of `1 : PosContinuousWeight Z`. -/
@[simp, grind =] theorem one_toFun (x : Z) : (1 : PosContinuousWeight Z).toFun x = 1 := by rfl

/-- Pointwise product (tensor product) of positive continuous weights. -/
def mul (g₁ g₂ : PosContinuousWeight Z) : PosContinuousWeight Z :=
  ⟨g₁.toFun * g₂.toFun, fun x ↦ mul_pos (g₁.pos x) (g₂.pos x)⟩

instance instMul : Mul (PosContinuousWeight Z) := ⟨mul⟩

/-- Evaluation of `g₁ * g₂`. -/
@[simp, grind =] theorem mul_toFun (g₁ g₂ : PosContinuousWeight Z) (x : Z) :
    (g₁ * g₂).toFun x = g₁.toFun x * g₂.toFun x := by rfl

/-- Pointwise reciprocal (dual) of a positive continuous weight. -/
noncomputable def inv (g : PosContinuousWeight Z) : PosContinuousWeight Z :=
  ⟨⟨fun x ↦ (g.toFun x)⁻¹, g.toFun.continuous.inv₀ fun x ↦ (g.pos x).ne'⟩,
    fun x ↦ inv_pos.mpr (g.pos x)⟩

noncomputable instance instInv : Inv (PosContinuousWeight Z) := ⟨inv⟩

/-- Evaluation of `g⁻¹`. -/
@[simp, grind =] theorem inv_toFun (g : PosContinuousWeight Z) (x : Z) :
    g⁻¹.toFun x = (g.toFun x)⁻¹ := by rfl

/-- Natural-number tensor power `g ^ n` of a positive continuous weight. -/
def pow (g : PosContinuousWeight Z) (n : ℕ) : PosContinuousWeight Z :=
  ⟨g.toFun ^ n, fun x ↦ pow_pos (g.pos x) n⟩

instance instPowNat : Pow (PosContinuousWeight Z) ℕ := ⟨pow⟩

/-- Evaluation of `g ^ n`. -/
@[simp, grind =] theorem pow_toFun (g : PosContinuousWeight Z) (n : ℕ) (x : Z) :
    (g ^ n).toFun x = g.toFun x ^ n := by rfl

/-- Real power `g ^ t` of a positive continuous weight (covering `ℚ`-line bundles). -/
noncomputable def rpow (g : PosContinuousWeight Z) (t : ℝ) : PosContinuousWeight Z :=
  ⟨⟨fun x ↦ (g.toFun x) ^ t, g.toFun.continuous.rpow_const fun x ↦ Or.inl (g.pos x).ne'⟩,
    fun x ↦ Real.rpow_pos_of_pos (g.pos x) t⟩

noncomputable instance instPowReal : Pow (PosContinuousWeight Z) ℝ := ⟨rpow⟩

/-- Evaluation of `g ^ t`. -/
@[simp, grind =] theorem rpow_toFun (g : PosContinuousWeight Z) (t : ℝ) (x : Z) :
    (g ^ t).toFun x = g.toFun x ^ t := by rfl

/-- Pullback `f^* g` of a positive continuous weight along `f : C(Z', Z)`. -/
def pullback {Z' : Type v} [TopologicalSpace Z'] (f : C(Z', Z)) (g : PosContinuousWeight Z) :
    PosContinuousWeight Z' := ⟨g.toFun.comp f, fun x ↦ g.pos (f x)⟩

/-- Evaluation of `g.pullback f`. -/
@[simp, grind =] theorem pullback_toFun {Z' : Type v} [TopologicalSpace Z'] (f : C(Z', Z))
    (g : PosContinuousWeight Z) (x : Z') : (g.pullback f).toFun x = g.toFun (f x) := by rfl

/-- Exponential twist `g · exp (-φ)` of a positive continuous weight by a continuous potential. -/
noncomputable def twist (g : PosContinuousWeight Z) (φ : C(Z, ℝ)) : PosContinuousWeight Z :=
  ⟨⟨fun x ↦ g.toFun x * Real.exp (-φ x),
    g.toFun.continuous.mul (Real.continuous_exp.comp φ.continuous.neg)⟩,
    fun x ↦ mul_pos (g.pos x) (Real.exp_pos _)⟩

/-- Evaluation of `g.twist φ`. -/
@[simp, grind =] theorem twist_toFun (g : PosContinuousWeight Z) (φ : C(Z, ℝ)) (x : Z) :
    (g.twist φ).toFun x = g.toFun x * Real.exp (-φ x) := by rfl

/-- Twisting by the zero potential fixes `g`. -/
@[simp, grind =] theorem twist_zero (g : PosContinuousWeight Z) : g.twist 0 = g := by ext x; simp
end PosContinuousWeight

section LocalMetricDist
variable {Z : Type u} [TopologicalSpace Z]
/-- Continuous logarithmic ratio `x ↦ log (g₁ x / g₂ x)` between two positive weights. -/
noncomputable def logRatio (g₁ g₂ : PosContinuousWeight Z) : C(Z, ℝ) :=
  ⟨fun x ↦ Real.log (g₁.toFun x / g₂.toFun x),
    (g₁.toFun.continuous.div g₂.toFun.continuous fun x ↦ (g₂.pos x).ne').log fun x ↦
      (div_pos (g₁.pos x) (g₂.pos x)).ne'⟩

/-- Function-level unfolding of `logRatio`. -/
theorem logRatio_def (g₁ g₂ : PosContinuousWeight Z) :
    (logRatio g₁ g₂ : Z → ℝ) = fun x ↦ Real.log (g₁.toFun x / g₂.toFun x) := by rfl

/-- Pointwise formula for `logRatio`. -/
@[simp, grind =] theorem logRatio_apply (g₁ g₂ : PosContinuousWeight Z) (x : Z) :
    logRatio g₁ g₂ x = Real.log (g₁.toFun x / g₂.toFun x) := by rfl

/-- The log ratio of a weight with itself vanishes. -/
@[simp, grind =] theorem logRatio_self (g : PosContinuousWeight Z) : logRatio g g = 0 := by
  ext x; simp [div_self (g.pos x).ne']

/-- Antisymmetry of `logRatio`. -/
theorem logRatio_symm (g₁ g₂ : PosContinuousWeight Z) : logRatio g₁ g₂ = -logRatio g₂ g₁ := by
  ext x; simp [Real.log_div (g₁.pos x).ne' (g₂.pos x).ne',
    Real.log_div (g₂.pos x).ne' (g₁.pos x).ne']

/-- Cocycle additivity `logRatio g₁ g₂ + logRatio g₂ g₃ = logRatio g₁ g₃`. -/
@[simp, grind =] theorem logRatio_add (g₁ g₂ g₃ : PosContinuousWeight Z) :
    logRatio g₁ g₂ + logRatio g₂ g₃ = logRatio g₁ g₃ := by
  ext x; simp only [ContinuousMap.add_apply, logRatio_apply,
    Real.log_div (g₁.pos x).ne' (g₂.pos x).ne', Real.log_div (g₂.pos x).ne' (g₃.pos x).ne',
    Real.log_div (g₁.pos x).ne' (g₃.pos x).ne']; ring

/-- Multiplicativity of `logRatio` under tensor products. -/
@[simp, grind =] theorem logRatio_mul (g₁ g₂ h₁ h₂ : PosContinuousWeight Z) :
    logRatio (g₁ * h₁) (g₂ * h₂) = logRatio g₁ g₂ + logRatio h₁ h₂ := by
  ext x; simp only [ContinuousMap.add_apply, logRatio_apply, PosContinuousWeight.mul_toFun,
    Real.log_div (mul_pos (g₁.pos x) (h₁.pos x)).ne' (mul_pos (g₂.pos x) (h₂.pos x)).ne',
    Real.log_mul (g₁.pos x).ne' (h₁.pos x).ne', Real.log_mul (g₂.pos x).ne' (h₂.pos x).ne',
    Real.log_div (g₁.pos x).ne' (g₂.pos x).ne', Real.log_div (h₁.pos x).ne' (h₂.pos x).ne']; ring

/-- Sign flip of `logRatio` under taking duals (inverses). -/
@[simp, grind =] theorem logRatio_inv (g₁ g₂ : PosContinuousWeight Z) :
    logRatio g₁⁻¹ g₂⁻¹ = -logRatio g₁ g₂ := by
  ext x; simp only [ContinuousMap.neg_apply, logRatio_apply, PosContinuousWeight.inv_toFun,
    Real.log_div (inv_pos.mpr (g₁.pos x)).ne' (inv_pos.mpr (g₂.pos x)).ne',
    Real.log_inv, Real.log_div (g₁.pos x).ne' (g₂.pos x).ne']; ring

/-- Homogeneity of `logRatio` under natural-number powers. -/
@[simp, grind =] theorem logRatio_pow (g₁ g₂ : PosContinuousWeight Z) (n : ℕ) :
    logRatio (g₁ ^ n) (g₂ ^ n) = (n : ℝ) • logRatio g₁ g₂ := by
  ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul, logRatio_apply,
    PosContinuousWeight.pow_toFun, ← div_pow, Real.log_pow]

/-- Homogeneity of `logRatio` under real powers. -/
@[simp, grind =] theorem logRatio_rpow (g₁ g₂ : PosContinuousWeight Z) (t : ℝ) :
    logRatio (g₁ ^ t) (g₂ ^ t) = t • logRatio g₁ g₂ := by
  ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul, logRatio_apply,
    PosContinuousWeight.rpow_toFun, ← Real.div_rpow (g₁.pos x).le (g₂.pos x).le,
    Real.log_rpow (div_pos (g₁.pos x) (g₂.pos x))]

/-- Functoriality of `logRatio` under continuous pullback. -/
@[simp, grind =] theorem logRatio_pullback {Z' : Type v} [TopologicalSpace Z'] (f : C(Z', Z))
    (g₁ g₂ : PosContinuousWeight Z) :
    logRatio (g₁.pullback f) (g₂.pullback f) = (logRatio g₁ g₂).comp f := by ext x; rfl

/-- Taking `logRatio` from `g` to `g.twist φ` recovers `φ`. -/
@[simp, grind =] theorem logRatio_twist (g : PosContinuousWeight Z) (φ : C(Z, ℝ)) :
    logRatio g (g.twist φ) = φ := by
  ext x; rw [logRatio_apply, PosContinuousWeight.twist_toFun, div_mul_eq_div_div,
    div_self (g.pos x).ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- Twisting `g₁` by `logRatio g₁ g₂` recovers `g₂`. -/
@[simp, grind =] theorem twist_logRatio (g₁ g₂ : PosContinuousWeight Z) :
    g₁.twist (logRatio g₁ g₂) = g₂ := by
  ext x; simp only [PosContinuousWeight.twist_toFun, logRatio_apply, Real.exp_neg,
    Real.exp_log (div_pos (g₁.pos x) (g₂.pos x)), inv_div]; field_simp [(g₁.pos x).ne']

/-- Local uniform metric distance `sup_{x : Z} |log (g₁ x / g₂ x)|`. -/
noncomputable def localMetricDist (g₁ g₂ : PosContinuousWeight Z) : ℝ :=
    localSupNorm (logRatio g₁ g₂)

/-- Unfolding lemma for `localMetricDist`. -/
theorem localMetricDist_def (g₁ g₂ : PosContinuousWeight Z) :
    localMetricDist g₁ g₂ = localSupNorm (logRatio g₁ g₂) := by rfl

/-- The local metric distance from a weight to itself is `0`. -/
@[simp, grind =] theorem localMetricDist_self (g : PosContinuousWeight Z) :
    localMetricDist g g = 0 := by simp [localMetricDist_def]

/-- Nonnegativity of `localMetricDist`. -/
theorem localMetricDist_nonneg (g₁ g₂ : PosContinuousWeight Z) : 0 ≤ localMetricDist g₁ g₂ :=
  localSupNorm_nonneg _

/-- Symmetry of `localMetricDist`. -/
theorem localMetricDist_symm (g₁ g₂ : PosContinuousWeight Z) :
    localMetricDist g₁ g₂ = localMetricDist g₂ g₁ := by
  rw [localMetricDist_def, localMetricDist_def, logRatio_symm, localSupNorm_neg]

/-- Triangle inequality for `localMetricDist` on a compact space. -/
theorem localMetricDist_triangle [CompactSpace Z] (g₁ g₂ g₃ : PosContinuousWeight Z) :
    localMetricDist g₁ g₃ ≤ localMetricDist g₁ g₂ + localMetricDist g₂ g₃ := by
  rw [localMetricDist_def, localMetricDist_def, localMetricDist_def, ← logRatio_add g₁ g₂ g₃]
  exact localSupNorm_add_le _ _

/-- On a compact space, `localMetricDist g₁ g₂ = 0` iff `g₁ = g₂`. -/
@[simp, grind =] theorem localMetricDist_eq_zero_iff [CompactSpace Z]
    {g₁ g₂ : PosContinuousWeight Z} : localMetricDist g₁ g₂ = 0 ↔ g₁ = g₂ := by
  rw [localMetricDist_def, localSupNorm_eq_zero_iff]
  exact ⟨fun h ↦ by rw [← twist_logRatio g₁ g₂, h, PosContinuousWeight.twist_zero],
    fun h ↦ by subst h; exact logRatio_self _⟩

/-- Pullback is `1`-Lipschitz for `localMetricDist` when `Z` is compact. -/
theorem localMetricDist_pullback_le [CompactSpace Z] {Z' : Type v} [TopologicalSpace Z']
    (f : C(Z', Z)) (g₁ g₂ : PosContinuousWeight Z) :
    localMetricDist (g₁.pullback f) (g₂.pullback f) ≤ localMetricDist g₁ g₂ := by
  rw [localMetricDist_def, localMetricDist_def, logRatio_pullback, localSupNorm_def]
  exact Real.iSup_le (fun x ↦ abs_le_localSupNorm (logRatio g₁ g₂) (f x)) (localSupNorm_nonneg _)

/-- Homogeneity of `localMetricDist` under real powers on a compact space. -/
@[simp, grind =] theorem localMetricDist_rpow [CompactSpace Z] (g₁ g₂ : PosContinuousWeight Z)
    (t : ℝ) : localMetricDist (g₁ ^ t) (g₂ ^ t) = |t| * localMetricDist g₁ g₂ := by
  rw [localMetricDist_def, localMetricDist_def, logRatio_rpow, localSupNorm_smul]

/-- Local metric distance from `g` to `g.twist φ` equals `localSupNorm φ`. -/
@[simp, grind =] theorem localMetricDist_twist (g : PosContinuousWeight Z) (φ : C(Z, ℝ)) :
    localMetricDist g (g.twist φ) = localSupNorm φ := by rw [localMetricDist_def, logRatio_twist]
end LocalMetricDist
/-! ### Section 3: Place-Indexed Adelic Metric Distance & Complete Metric Space -/
section AdelicMetricDist
variable {Ω : Type v} {Y : Ω → Type u} [∀ v, TopologicalSpace (Y v)]
/-- Weighted `ℓ¹` uniform adelic distance `∑' v, w v * sup_{Y v} |log (g₁ v / g₂ v)|`. -/
noncomputable def adelicMetricDist (w : Ω → ℝ) (g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)) : ℝ :=
  ∑' v : Ω, w v * localMetricDist (g₁ v) (g₂ v)

/-- Unfolding lemma for `adelicMetricDist`. -/
theorem adelicMetricDist_def (w : Ω → ℝ) (g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)) :
    adelicMetricDist w g₁ g₂ = ∑' v : Ω, w v * localMetricDist (g₁ v) (g₂ v) := by rfl

/-- The adelic distance from a metric family to itself is `0`. -/
@[simp, grind =] theorem adelicMetricDist_self (w : Ω → ℝ)
    (g : ∀ v : Ω, PosContinuousWeight (Y v)) : adelicMetricDist w g g = 0 := by
      simp [adelicMetricDist_def]

/-- Nonnegativity of `adelicMetricDist` for nonnegative place weights. -/
theorem adelicMetricDist_nonneg {w : Ω → ℝ} (hw : ∀ v, 0 ≤ w v)
    (g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)) : 0 ≤ adelicMetricDist w g₁ g₂ :=
  tsum_nonneg fun v ↦ mul_nonneg (hw v) (localMetricDist_nonneg _ _)

/-- Symmetry of `adelicMetricDist`. -/
theorem adelicMetricDist_symm (w : Ω → ℝ) (g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)) :
    adelicMetricDist w g₁ g₂ = adelicMetricDist w g₂ g₁ := by
  simp only [adelicMetricDist_def, localMetricDist_symm]

/-- Placewise lower bound `w v * localMetricDist (g₁ v) (g₂ v) ≤ adelicMetricDist w g₁ g₂`. -/
theorem weight_mul_localMetricDist_le_adelicMetricDist {w : Ω → ℝ} (hw : ∀ v, 0 ≤ w v)
    {g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)}
    (hsum : Summable fun v ↦ w v * localMetricDist (g₁ v) (g₂ v)) (v : Ω) :
    w v * localMetricDist (g₁ v) (g₂ v) ≤ adelicMetricDist w g₁ g₂ :=
  hsum.le_tsum v fun u _ ↦ mul_nonneg (hw u) (localMetricDist_nonneg _ _)

/-- Triangle inequality for `adelicMetricDist` on compact fibers. -/
theorem adelicMetricDist_triangle {w : Ω → ℝ} (hw : ∀ v, 0 ≤ w v) [∀ v, CompactSpace (Y v)]
    {g₁ g₂ g₃ : ∀ v : Ω, PosContinuousWeight (Y v)}
    (h₁₂ : Summable fun v ↦ w v * localMetricDist (g₁ v) (g₂ v))
    (h₂₃ : Summable fun v ↦ w v * localMetricDist (g₂ v) (g₃ v)) :
    adelicMetricDist w g₁ g₃ ≤ adelicMetricDist w g₁ g₂ + adelicMetricDist w g₂ g₃ := by
  have hle : ∀ v, w v * localMetricDist (g₁ v) (g₃ v) ≤
      w v * localMetricDist (g₁ v) (g₂ v) + w v * localMetricDist (g₂ v) (g₃ v) := fun v ↦
    (mul_le_mul_of_nonneg_left (localMetricDist_triangle _ _ _) (hw v)).trans_eq (mul_add _ _ _)
  rw [adelicMetricDist_def, adelicMetricDist_def, adelicMetricDist_def, ← h₁₂.tsum_add h₂₃]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (hw v) (localMetricDist_nonneg _ _)) hle (h₁₂.add h₂₃)) (h₁₂.add h₂₃)

/-- Finite-sum formula for `adelicMetricDist` when two metric families agree cofinitely. -/
theorem adelicMetricDist_eq_finset_sum_of_cofinite_eq (w : Ω → ℝ)
    {g₁ g₂ : ∀ v : Ω, PosContinuousWeight (Y v)} (hcof : ∀ᶠ v in Filter.cofinite, g₁ v = g₂ v) :
    adelicMetricDist w g₁ g₂ =
      ∑ v ∈ (Filter.eventually_cofinite.mp hcof).toFinset, w v * localMetricDist (g₁ v) (g₂ v) := by
  rw [adelicMetricDist_def, tsum_eq_sum]; intro v hv
  have heq : g₁ v = g₂ v := by by_contra hne; exact hv ((Set.Finite.mem_toFinset _).mpr hne)
  rw [heq, localMetricDist_self, mul_zero]
end AdelicMetricDist
/-- Complete metric space of continuous adelic metrics at finite `w`-weighted uniform distance
from a reference family `g₀` across all places `Ω`. -/
@[ext] structure AdelicMetricSpace {Ω : Type v} (w : PosPlaceWeights Ω) (Y : Ω → Type u)
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
    (g₀ : ∀ v : Ω, PosContinuousWeight (Y v)) where
  /-- Placewise positive continuous metric weight family. -/
  metric : ∀ v : Ω, PosContinuousWeight (Y v)
  /-- Weighted `ℓ¹` summability of local distances from `g₀`. -/
  summable_dist : Summable fun v : Ω ↦ w.weight v * localMetricDist (g₀ v) (metric v)
namespace AdelicMetricSpace
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
  {g₀ : ∀ v : Ω, PosContinuousWeight (Y v)}
private lemma summable_dist_between (x y : AdelicMetricSpace w Y g₀) :
    Summable fun v : Ω ↦ w.weight v * localMetricDist (x.metric v) (y.metric v) := by
  have hx : Summable fun v : Ω ↦ w.weight v * localMetricDist (x.metric v) (g₀ v) := by
    simpa only [localMetricDist_symm] using x.summable_dist
  exact Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (w.weight_nonneg v) (by
    exact localMetricDist_nonneg _ _)) (fun v ↦ (mul_le_mul_of_nonneg_left
      (localMetricDist_triangle _ _ _) (w.weight_nonneg v)).trans_eq (mul_add _ _ _))
    (hx.add y.summable_dist)

noncomputable instance instMetricSpace : MetricSpace (AdelicMetricSpace w Y g₀) where
  dist x y := adelicMetricDist w.weight x.metric y.metric
  dist_self x := by exact adelicMetricDist_self w.weight x.metric
  dist_comm x y := by exact adelicMetricDist_symm w.weight x.metric y.metric
  dist_triangle x y z := by
    exact adelicMetricDist_triangle w.weight_nonneg (summable_dist_between x y)
      (summable_dist_between y z)
  eq_of_dist_eq_zero {x y} hxy := by
    ext v : 2
    have hle : w.weight v * localMetricDist (x.metric v) (y.metric v) ≤ 0 := hxy ▸
      weight_mul_localMetricDist_le_adelicMetricDist w.weight_nonneg (summable_dist_between x y) v
    have h0 := le_antisymm hle (mul_nonneg (w.weight_nonneg v) (localMetricDist_nonneg _ _))
    exact localMetricDist_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (w.weight_pos v).ne')

/-- Unfolding formula for the metric distance on `AdelicMetricSpace`. -/
theorem dist_eq (x y : AdelicMetricSpace w Y g₀) :
    dist x y = adelicMetricDist w.weight x.metric y.metric := by rfl

/-- The base reference metric `g₀` in `AdelicMetricSpace w Y g₀`. -/
def refMetric : AdelicMetricSpace w Y g₀ := ⟨g₀, by simp [summable_zero]⟩

/-- Underlying family of `refMetric`. -/
@[simp, grind =] theorem refMetric_metric (v : Ω) :
    (refMetric (w := w) (g₀ := g₀)).metric v = g₀ v := by rfl

/-- Exponentially twist `g` by a weighted `ℓ¹` adelic potential `φ`. -/
noncomputable def twist (g : AdelicMetricSpace w Y g₀) (φ : AdelicPotential w Y) :
    AdelicMetricSpace w Y g₀ :=
  ⟨fun v ↦ (g.metric v).twist (φ.toFun v), Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (w.weight_nonneg v) (localMetricDist_nonneg _ _)) (fun v ↦ by
      have htri := localMetricDist_triangle (g₀ v) (g.metric v) ((g.metric v).twist (φ.toFun v))
      rw [localMetricDist_twist] at htri
      exact (mul_le_mul_of_nonneg_left htri (w.weight_nonneg v)).trans_eq (mul_add _ _ _))
    (g.summable_dist.add φ.summable_weight_mul_norm)⟩

/-- Placewise formula for `g.twist φ`. -/
@[simp, grind =] theorem twist_metric (g : AdelicMetricSpace w Y g₀) (φ : AdelicPotential w Y)
    (v : Ω) : (g.twist φ).metric v = (g.metric v).twist (φ.toFun v) := by rfl

/-- Twisting by `0` fixes `g`. -/
@[simp, grind =] theorem twist_zero (g : AdelicMetricSpace w Y g₀) : g.twist 0 = g := by
  ext v : 2; simp

/-- Relative adelic potential `v ↦ logRatio (g₁.metric v) (g₂.metric v)`. -/
noncomputable def relPotential (g₁ g₂ : AdelicMetricSpace w Y g₀) : AdelicPotential w Y :=
  ⟨fun v ↦ logRatio (g₁.metric v) (g₂.metric v), by
    simpa only [← localMetricDist_def] using summable_dist_between g₁ g₂⟩

/-- Placewise formula for `relPotential`. -/
@[simp, grind =] theorem relPotential_toFun (g₁ g₂ : AdelicMetricSpace w Y g₀) (v : Ω) :
    (g₁.relPotential g₂).toFun v = logRatio (g₁.metric v) (g₂.metric v) := by rfl

/-- Relative potential from `g` to `g.twist φ` is `φ`. -/
@[simp, grind =] theorem relPotential_twist (g : AdelicMetricSpace w Y g₀)
    (φ : AdelicPotential w Y) : g.relPotential (g.twist φ) = φ := by ext v x; simp

/-- Twisting `g₁` by `g₁.relPotential g₂` recovers `g₂`. -/
@[simp, grind =] theorem twist_relPotential (g₁ g₂ : AdelicMetricSpace w Y g₀) :
    g₁.twist (g₁.relPotential g₂) = g₂ := by ext v : 2; simp

/-- Distance between `g` and `g.twist φ` equals `‖φ‖`. -/
@[simp, grind =] theorem dist_twist (g : AdelicMetricSpace w Y g₀) (φ : AdelicPotential w Y) :
    dist g (g.twist φ) = ‖φ‖ := by
  rw [dist_eq, adelicMetricDist_def, AdelicPotential.norm_eq]; congr 1; ext v; simp
end AdelicMetricSpace
section AdelicMetricEquiv
variable {Ω : Type v} (w : PosPlaceWeights Ω) (Y : Ω → Type u)
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
  (g₀ : ∀ v : Ω, PosContinuousWeight (Y v))
/-- Canonical surjective isometry `AdelicMetricSpace w Y g₀ ≃ᵢ AdelicPotential w Y`. -/
noncomputable def adelicMetricSpaceEquiv : AdelicMetricSpace w Y g₀ ≃ᵢ AdelicPotential w Y where
  toFun x := (AdelicMetricSpace.refMetric (w := w) (g₀ := g₀)).relPotential x
  invFun φ := (AdelicMetricSpace.refMetric (w := w) (g₀ := g₀)).twist φ
  left_inv x := AdelicMetricSpace.twist_relPotential _ x
  right_inv φ := AdelicMetricSpace.relPotential_twist _ φ
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    rw [AdelicPotential.dist_eq, AdelicMetricSpace.dist_eq, adelicMetricDist_def]; congr 1; ext v
    have hsub : logRatio (g₀ v) (x.metric v) - logRatio (g₀ v) (y.metric v) =
        logRatio (y.metric v) (x.metric v) := by
      rw [sub_eq_add_neg, ← logRatio_symm (y.metric v) (g₀ v), add_comm, logRatio_add]
    rw [AdelicMetricSpace.relPotential_toFun, AdelicMetricSpace.relPotential_toFun,
      AdelicMetricSpace.refMetric_metric, hsub, ← localMetricDist_def, localMetricDist_symm]

/-- Forward evaluation formula for `adelicMetricSpaceEquiv`. -/
@[simp, grind =] theorem adelicMetricSpaceEquiv_apply (x : AdelicMetricSpace w Y g₀) :
    adelicMetricSpaceEquiv w Y g₀ x = AdelicMetricSpace.refMetric.relPotential x := by rfl

/-- Inverse evaluation formula for `adelicMetricSpaceEquiv`. -/
@[simp, grind =] theorem adelicMetricSpaceEquiv_symm_apply (φ : AdelicPotential w Y) :
    (adelicMetricSpaceEquiv w Y g₀).symm φ = AdelicMetricSpace.refMetric.twist φ := by rfl

/-- **Completeness of `AdelicMetricSpace`** transferred along `adelicMetricSpaceEquiv`. -/
instance instCompleteSpaceAdelicMetricSpace : CompleteSpace (AdelicMetricSpace w Y g₀) :=
  (adelicMetricSpaceEquiv w Y g₀).completeSpace_iff.mpr inferInstance
end AdelicMetricEquiv
/-! ### Section 4: Model, Zhang Semipositive & DSP (Integrable) Adelic Metrics -/
section ModelAndSemipositiveMetrics
variable {Ω : Type v} {Y : Ω → Type u} [∀ v, TopologicalSpace (Y v)]
variable (w : PosPlaceWeights Ω) (g₀ : ∀ v : Ω, PosContinuousWeight (Y v))
  (M : ∀ v : Ω, Set (PosContinuousWeight (Y v)))
/-- A metric family `g` is **model** if `g v ∈ M v` everywhere and `g v = g₀ v` cofinitely. -/
def IsModelAdelicMetric (g : ∀ v : Ω, PosContinuousWeight (Y v)) : Prop :=
  (∀ v : Ω, g v ∈ M v) ∧ (∀ᶠ v in Filter.cofinite, g v = g₀ v)

/-- Definitional unfolding of `IsModelAdelicMetric`. -/
theorem isModelAdelicMetric_def (g : ∀ v : Ω, PosContinuousWeight (Y v)) :
    IsModelAdelicMetric g₀ M g = ((∀ v : Ω, g v ∈ M v) ∧ (∀ᶠ v in cofinite, g v = g₀ v)) := by rfl

/-- Equivalence characterization of `IsModelAdelicMetric`. -/
theorem isModelAdelicMetric_iff (g : ∀ v : Ω, PosContinuousWeight (Y v)) :
    IsModelAdelicMetric g₀ M g ↔ ((∀ v : Ω, g v ∈ M v) ∧ (∀ᶠ v in cofinite, g v = g₀ v)) := by rfl
variable [∀ v, CompactSpace (Y v)]
/-- A metric in `AdelicMetricSpace w Y g₀` is **(Zhang) semipositive** if it lies in the closure
of model adelic metrics. -/
def IsSemipositiveAdelicMetric (g : AdelicMetricSpace w Y g₀) : Prop :=
  g ∈ closure {m : AdelicMetricSpace w Y g₀ | IsModelAdelicMetric g₀ M m.metric}

/-- Definitional unfolding of `IsSemipositiveAdelicMetric`. -/
theorem isSemipositiveAdelicMetric_def (g : AdelicMetricSpace w Y g₀) :
    IsSemipositiveAdelicMetric w g₀ M g =
      (g ∈ closure {m : AdelicMetricSpace w Y g₀ | IsModelAdelicMetric g₀ M m.metric}) := by rfl

/-- Equivalence characterization of `IsSemipositiveAdelicMetric`. -/
@[simp, grind =] theorem isSemipositiveAdelicMetric_iff (g : AdelicMetricSpace w Y g₀) :
    IsSemipositiveAdelicMetric w g₀ M g ↔
      g ∈ closure {m : AdelicMetricSpace w Y g₀ | IsModelAdelicMetric g₀ M m.metric} := by rfl

/-- **Closedness of the Zhang Semipositive Adelic Cone** in `AdelicMetricSpace w Y g₀`. -/
theorem isClosed_semipositiveAdelicMetric :
    IsClosed {g : AdelicMetricSpace w Y g₀ | IsSemipositiveAdelicMetric w g₀ M g} :=
      isClosed_closure
variable {w g₀ M}
/-- Every model adelic metric in `AdelicMetricSpace w Y g₀` is Zhang semipositive. -/
theorem isSemipositiveAdelicMetric_of_isModel {g : AdelicMetricSpace w Y g₀}
    (hm : IsModelAdelicMetric g₀ M g.metric) : IsSemipositiveAdelicMetric w g₀ M g :=
  subset_closure hm

/-- **Sequential Closure of Zhang Semipositive Adelic Metrics**. -/
theorem isSemipositiveAdelicMetric_of_tendsto {gs : ℕ → AdelicMetricSpace w Y g₀}
    {g : AdelicMetricSpace w Y g₀} (hsp : ∀ k : ℕ, IsSemipositiveAdelicMetric w g₀ M (gs k))
    (htend : Tendsto gs atTop (𝓝 g)) : IsSemipositiveAdelicMetric w g₀ M g :=
  (isClosed_semipositiveAdelicMetric w g₀ M).mem_of_tendsto htend (Eventually.of_forall hsp)

/-- **Sequential Characterization** of `IsSemipositiveAdelicMetric`. -/
theorem isSemipositiveAdelicMetric_iff_exists_tendsto (g : AdelicMetricSpace w Y g₀) :
    IsSemipositiveAdelicMetric w g₀ M g ↔ ∃ gs : ℕ → AdelicMetricSpace w Y g₀,
      (∀ k : ℕ, IsModelAdelicMetric g₀ M (gs k).metric) ∧ Tendsto gs atTop (𝓝 g) :=
  mem_closure_iff_seq_limit
end ModelAndSemipositiveMetrics
section DSPPotentialsAndMetrics
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
variable (C : PointedCone ℝ (AdelicPotential w Y))
/-- The topological closure of a pointed cone of adelic potentials is a closed pointed cone. -/
noncomputable def closurePointedCone : PointedCone ℝ (AdelicPotential w Y) :=
  PointedCone.ofConeComb (closure (C : Set (AdelicPotential w Y))) ⟨0, subset_closure C.zero_mem⟩
    (fun _ hx _ hy a ha b hb ↦ by
      obtain ⟨xs, hxs, htx⟩ := mem_closure_iff_seq_limit.mp hx
      obtain ⟨ys, hys, hty⟩ := mem_closure_iff_seq_limit.mp hy
      exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ a • xs n + b • ys n,
        fun n ↦ C.add_mem (C.smul_mem ha (hxs n)) (C.smul_mem hb (hys n)),
        (htx.const_smul a).add (hty.const_smul b)⟩)

/-- Membership characterization of `closurePointedCone`. -/
@[simp, grind =] theorem mem_closurePointedCone (φ : AdelicPotential w Y) :
    φ ∈ closurePointedCone C ↔ φ ∈ closure (C : Set (AdelicPotential w Y)) := by rfl

/-- `closurePointedCone C` is topologically closed in `AdelicPotential w Y`. -/
theorem isClosed_closurePointedCone :
    IsClosed (closurePointedCone C : Set (AdelicPotential w Y)) := isClosed_closure

/-- An adelic potential is **DSP** relative to `C` if `φ = φ₁ - φ₂` with `φ₁, φ₂ ∈ C`. -/
def IsDSPAdelicPotential (φ : AdelicPotential w Y) : Prop := ∃ φ₁ ∈ C, ∃ φ₂ ∈ C, φ = φ₁ - φ₂

/-- Definitional unfolding of `IsDSPAdelicPotential`. -/
theorem isDSPAdelicPotential_def (φ : AdelicPotential w Y) :
    IsDSPAdelicPotential C φ = (∃ φ₁ ∈ C, ∃ φ₂ ∈ C, φ = φ₁ - φ₂) := by rfl

/-- Equivalence characterization of `IsDSPAdelicPotential`. -/
theorem isDSPAdelicPotential_iff (φ : AdelicPotential w Y) :
    IsDSPAdelicPotential C φ ↔ ∃ φ₁ ∈ C, ∃ φ₂ ∈ C, φ = φ₁ - φ₂ := by rfl
variable {C}
/-- Every potential in `C` is DSP. -/
theorem isDSPAdelicPotential_of_mem {φ : AdelicPotential w Y} (hφ : φ ∈ C) :
    IsDSPAdelicPotential C φ := ⟨φ, hφ, 0, C.zero_mem, (sub_zero φ).symm⟩

/-- DSP potentials are closed under addition. -/
theorem isDSPAdelicPotential_add {φ ψ : AdelicPotential w Y} (hφ : IsDSPAdelicPotential C φ)
    (hψ : IsDSPAdelicPotential C ψ) : IsDSPAdelicPotential C (φ + ψ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hφ; obtain ⟨c, hc, d, hd, rfl⟩ := hψ
  exact ⟨a + c, C.add_mem ha hc, b + d, C.add_mem hb hd, by abel⟩

/-- DSP potentials are closed under negation. -/
theorem isDSPAdelicPotential_neg {φ : AdelicPotential w Y} (hφ : IsDSPAdelicPotential C φ) :
    IsDSPAdelicPotential C (-φ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hφ; exact ⟨b, hb, a, ha, by abel⟩

/-- DSP potentials are closed under subtraction. -/
theorem isDSPAdelicPotential_sub {φ ψ : AdelicPotential w Y} (hφ : IsDSPAdelicPotential C φ)
    (hψ : IsDSPAdelicPotential C ψ) : IsDSPAdelicPotential C (φ - ψ) := by
  rw [sub_eq_add_neg]; exact isDSPAdelicPotential_add hφ (isDSPAdelicPotential_neg hψ)

/-- DSP potentials are closed under real scalar multiplication. -/
theorem isDSPAdelicPotential_smul (c : ℝ) {φ : AdelicPotential w Y}
    (hφ : IsDSPAdelicPotential C φ) : IsDSPAdelicPotential C (c • φ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hφ
  rcases le_total 0 c with hc | hc
  · exact ⟨c • a, C.smul_mem hc ha, c • b, C.smul_mem hc hb, smul_sub c a b⟩
  · exact ⟨(-c) • b, C.smul_mem (neg_nonneg.mpr hc) hb, (-c) • a,
      C.smul_mem (neg_nonneg.mpr hc) ha, by
      rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]⟩
variable (C)
/-- Real vector subspace of DSP (integrable) adelic potentials generated by `C`. -/
def dspAdelicSubmodule : Submodule ℝ (AdelicPotential w Y) where
  carrier := {φ | IsDSPAdelicPotential C φ}
  zero_mem' := isDSPAdelicPotential_of_mem C.zero_mem
  add_mem' hφ hψ := isDSPAdelicPotential_add hφ hψ
  smul_mem' c _ hφ := isDSPAdelicPotential_smul c hφ

/-- Membership characterization of `dspAdelicSubmodule`. -/
@[simp, grind =] theorem mem_dspAdelicSubmodule (φ : AdelicPotential w Y) :
    φ ∈ dspAdelicSubmodule C ↔ IsDSPAdelicPotential C φ := by rfl

/-- The cone `C` is contained in its DSP real vector subspace. -/
theorem subset_dspAdelicSubmodule : (C : Set (AdelicPotential w Y)) ⊆ dspAdelicSubmodule C :=
  fun _ h ↦ isDSPAdelicPotential_of_mem h
variable {g₀ : ∀ v : Ω, PosContinuousWeight (Y v)}
/-- An adelic metric `g` is **DSP** relative to `S` if `logRatio g₀ g = φ₁ - φ₂` with twists in
`S`. -/
def IsDSPAdelicMetric (S : Set (AdelicMetricSpace w Y g₀)) (g : AdelicMetricSpace w Y g₀) : Prop :=
  ∃ φ₁ φ₂ : AdelicPotential w Y, AdelicMetricSpace.refMetric.twist φ₁ ∈ S ∧
    AdelicMetricSpace.refMetric.twist φ₂ ∈ S ∧ AdelicMetricSpace.refMetric.relPotential g = φ₁ - φ₂

/-- Definitional unfolding of `IsDSPAdelicMetric`. -/
theorem isDSPAdelicMetric_def (S : Set (AdelicMetricSpace w Y g₀)) (g : AdelicMetricSpace w Y g₀) :
    IsDSPAdelicMetric S g = (∃ φ₁ φ₂ : AdelicPotential w Y,
      AdelicMetricSpace.refMetric.twist φ₁ ∈ S ∧ AdelicMetricSpace.refMetric.twist φ₂ ∈ S ∧
      AdelicMetricSpace.refMetric.relPotential g = φ₁ - φ₂) := by rfl

/-- Equivalence characterization of `IsDSPAdelicMetric`. -/
theorem isDSPAdelicMetric_iff (S : Set (AdelicMetricSpace w Y g₀))
    (g : AdelicMetricSpace w Y g₀) :
    IsDSPAdelicMetric S g ↔ ∃ φ₁ φ₂ : AdelicPotential w Y,
      AdelicMetricSpace.refMetric.twist φ₁ ∈ S ∧ AdelicMetricSpace.refMetric.twist φ₂ ∈ S ∧
      AdelicMetricSpace.refMetric.relPotential g = φ₁ - φ₂ := by rfl

/-- Every Zhang semipositive adelic metric is DSP when `g₀ v ∈ M v` at every place `v`. -/
theorem isDSPAdelicMetric_of_isSemipositive {M : ∀ v : Ω, Set (PosContinuousWeight (Y v))}
    (hg₀ : ∀ v : Ω, g₀ v ∈ M v) {g : AdelicMetricSpace w Y g₀}
    (hg : IsSemipositiveAdelicMetric w g₀ M g) :
    IsDSPAdelicMetric {m : AdelicMetricSpace w Y g₀ | IsSemipositiveAdelicMetric w g₀ M m} g := by
  refine ⟨AdelicMetricSpace.refMetric.relPotential g, 0, ?_, ?_, (sub_zero _).symm⟩
  · change IsSemipositiveAdelicMetric w g₀ M _; rwa [AdelicMetricSpace.twist_relPotential]
  · change IsSemipositiveAdelicMetric w g₀ M _; rw [AdelicMetricSpace.twist_zero]
    exact isSemipositiveAdelicMetric_of_isModel ⟨hg₀, Filter.Eventually.of_forall fun _ ↦ rfl⟩
end DSPPotentialsAndMetrics
/-! ### Section 5: Positive and Negative Non-Vacuity Witnesses -/
section NonVacuityWitnesses
private lemma summable_dyadic_constOne : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k *
    localSupNorm (ContinuousMap.const PUnit.{u + 1} (1 : ℝ)) := by
  simpa only [show localSupNorm (ContinuousMap.const PUnit.{u + 1} (1 : ℝ)) = 1 by
    rw [localSupNorm_def]; simp, mul_one, ← one_div] using summable_geometric_two

private lemma semipositive_constOne_nat_aux (w : PosPlaceWeights ℕ)
    (hw : ∀ k : ℕ, w.weight k = (2⁻¹ : ℝ) ^ k) :
    let g₀ : ∀ _ : ℕ, PosContinuousWeight PUnit.{u + 1} := fun _ ↦ 1
    let M : ∀ _ : ℕ, Set (PosContinuousWeight PUnit.{u + 1}) := fun _ ↦ {h | ∀ x, h.toFun x ≤ 1}
    let φ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}) :=
      ⟨fun _ ↦ ContinuousMap.const _ 1, by simpa only [hw] using summable_dyadic_constOne.{u}⟩
    IsSemipositiveAdelicMetric w g₀ M
      ((AdelicMetricSpace.refMetric (w := w) (g₀ := g₀)).twist φ) := by
  intro g₀ M φ; rw [isSemipositiveAdelicMetric_iff, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp φ.summable_weight_mul_norm.hasSum ε hε
  let ψ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}) :=
    ⟨fun k ↦ if k ∈ s then ContinuousMap.const _ 1 else 0, Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (w.weight_nonneg k) (localSupNorm_nonneg _))
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · rw [localSupNorm_zero, mul_zero]; exact mul_nonneg (w.weight_nonneg k)
            (localSupNorm_nonneg _)) φ.summable_weight_mul_norm⟩
  refine ⟨AdelicMetricSpace.refMetric.twist ψ, ⟨fun k x ↦ ?_, ?_⟩, ?_⟩
  · simp only [AdelicMetricSpace.twist_metric, AdelicMetricSpace.refMetric_metric, g₀,
      PosContinuousWeight.twist_toFun, PosContinuousWeight.one_toFun, one_mul, ψ]
    split_ifs <;> [norm_num [Real.exp_le_one_iff]; simp]
  · exact Filter.eventually_cofinite.mpr (s.finite_toSet.subset fun k hk ↦ by
      by_contra hns; exact hk (by ext x; simp [g₀, ψ, Finset.mem_coe.not.mp hns]))
  · change dist ((adelicMetricSpaceEquiv w _ g₀).symm φ)
      ((adelicMetricSpaceEquiv w _ g₀).symm ψ) < ε
    rw [(adelicMetricSpaceEquiv w _ g₀).symm.isometry.dist_eq, AdelicPotential.dist_eq]
    have hfin : ∑ k ∈ s, w.weight k * localSupNorm (φ.toFun k) =
        ∑' k : ℕ, w.weight k * localSupNorm (ψ.toFun k) := by
      rw [tsum_eq_sum (s := s) fun k hk ↦ by simp [ψ, hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [ψ, φ, hk]
    have hsub : Summable fun k : ℕ ↦ w.weight k * localSupNorm (φ.toFun k - ψ.toFun k) :=
      (φ - ψ).summable_weight_mul_norm
    have hsplit : (∑ k ∈ s, w.weight k * localSupNorm (φ.toFun k)) +
        (∑' k : ℕ, w.weight k * localSupNorm (φ.toFun k - ψ.toFun k)) =
        ∑' k : ℕ, w.weight k * localSupNorm (φ.toFun k) := by
      rw [hfin, ← ψ.summable_weight_mul_norm.tsum_add hsub]
      congr 1; ext k; by_cases hk : k ∈ s <;> simp [ψ, φ, hk]
    have hs' := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (φ.summable_weight_mul_norm.sum_le_tsum s
      fun k _ ↦ mul_nonneg (w.weight_nonneg k) (localSupNorm_nonneg _))), neg_sub] at hs'; linarith

/-- **Positive witness**: on `Ω = ℕ` with `w k = (2⁻¹)^k` and `Y k = PUnit`, twisting `1` by `1`
gives a Zhang semipositive metric differing from `g₀` at every place (hence not model-type). -/
theorem exists_semipositive_not_model_adelicMetric_nat :
    let w : PosPlaceWeights ℕ := ⟨fun k ↦ (2⁻¹ : ℝ) ^ k, fun _ ↦ by positivity⟩
    let g₀ : ∀ _ : ℕ, PosContinuousWeight PUnit.{u + 1} := fun _ ↦ 1
    let M : ∀ _ : ℕ, Set (PosContinuousWeight PUnit.{u + 1}) := fun _ ↦ {h | ∀ x, h.toFun x ≤ 1}
    ∃ g : AdelicMetricSpace w (fun _ : ℕ ↦ PUnit.{u + 1}) g₀,
      IsSemipositiveAdelicMetric w g₀ M g ∧ ¬ IsModelAdelicMetric g₀ M g.metric ∧
      (∀ k : ℕ, g.metric k ≠ g₀ k) := by
  intro w g₀ M
  let φ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}) :=
    ⟨fun _ ↦ ContinuousMap.const _ 1, summable_dyadic_constOne.{u}⟩
  let g : AdelicMetricSpace w (fun _ : ℕ ↦ PUnit.{u + 1}) g₀ := AdelicMetricSpace.refMetric.twist φ
  have hne : ∀ k : ℕ, g.metric k ≠ g₀ k := fun k heq ↦ by
    have hv := congrArg (fun h : PosContinuousWeight PUnit.{u + 1} ↦ h.toFun PUnit.unit) heq
    simp only [g, g₀, φ, AdelicMetricSpace.twist_metric, AdelicMetricSpace.refMetric_metric,
      PosContinuousWeight.twist_toFun, PosContinuousWeight.one_toFun, one_mul,
      ContinuousMap.const_apply] at hv
    linarith [show Real.exp (-1 : ℝ) < 1 by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨g, semipositive_constOne_nat_aux.{u} w (fun _ ↦ rfl), fun hmod ↦ ?_, hne⟩
  obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff (Filter.eventually_cofinite.mp hmod.2)).nonempty
  exact hne k (by by_contra h; exact hk.2 h)

/-- **Negative & DSP sharpness witness**: on `Ω = ℕ` with `w k = (2⁻¹)^k` and `Y k = PUnit`,
twisting `g₀` by `-1` gives a DSP adelic metric strictly outside the closed semipositive cone. -/
theorem exists_dsp_not_semipositive_adelicMetric_nat :
    let w : PosPlaceWeights ℕ := ⟨fun k ↦ (2⁻¹ : ℝ) ^ k, fun _ ↦ by positivity⟩
    let g₀ : ∀ _ : ℕ, PosContinuousWeight PUnit.{u + 1} := fun _ ↦ 1
    let M : ∀ _ : ℕ, Set (PosContinuousWeight PUnit.{u + 1}) := fun _ ↦ {h | ∀ x, h.toFun x ≤ 1}
    ∃ g : AdelicMetricSpace w (fun _ : ℕ ↦ PUnit.{u + 1}) g₀,
      IsDSPAdelicMetric {m | IsSemipositiveAdelicMetric w g₀ M m} g ∧
      ¬ IsSemipositiveAdelicMetric w g₀ M g := by
  intro w g₀ M
  let φ : AdelicPotential w (fun _ : ℕ ↦ PUnit.{u + 1}) :=
    ⟨fun _ ↦ ContinuousMap.const _ 1, summable_dyadic_constOne.{u}⟩
  let g : AdelicMetricSpace w (fun _ : ℕ ↦ PUnit.{u + 1}) g₀ :=
    AdelicMetricSpace.refMetric.twist (-φ)
  refine ⟨g, ⟨0, φ, ?_, semipositive_constOne_nat_aux.{u} w (fun _ ↦ rfl), ?_⟩, fun hsp ↦ ?_⟩
  · change IsSemipositiveAdelicMetric w g₀ M _; rw [AdelicMetricSpace.twist_zero]
    exact isSemipositiveAdelicMetric_of_isModel ⟨fun _ _ ↦ le_rfl, Eventually.of_forall fun _ ↦ rfl⟩
  · rw [AdelicMetricSpace.relPotential_twist, zero_sub]
  · obtain ⟨m, hm, hdist⟩ := Metric.mem_closure_iff.mp hsp 1 zero_lt_one
    have h0 := weight_mul_localMetricDist_le_adelicMetricDist w.weight_nonneg
      (by simpa only [AdelicMetricSpace.relPotential_toFun, ← localMetricDist_def] using
        (g.relPotential m).summable_weight_mul_norm) 0
    have hm_pos := (m.metric 0).pos PUnit.unit
    have hlog_m := Real.log_nonpos hm_pos.le (hm.1 0 PUnit.unit)
    have h1 : (1 : ℝ) ≤ localMetricDist (g.metric 0) (m.metric 0) :=
      (show (1 : ℝ) ≤ |logRatio (g.metric 0) (m.metric 0) PUnit.unit| by
        rw [logRatio_apply, show (g.metric 0).toFun PUnit.unit = Real.exp 1 by simp [g, g₀, φ],
          Real.log_div (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp]
        exact (by linarith : (1 : ℝ) ≤ 1 - Real.log ((m.metric 0).toFun PUnit.unit)).trans
          (le_abs_self _)).trans (abs_le_localSupNorm _ PUnit.unit)
    rw [show w.weight 0 = 1 by simp [w], one_mul] at h0; rw [AdelicMetricSpace.dist_eq] at hdist
    linarith
end NonVacuityWitnesses
end PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone
