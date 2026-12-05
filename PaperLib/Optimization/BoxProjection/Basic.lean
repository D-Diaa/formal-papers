module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Box-Constrained Simplex Projections, Water-Filling Duality, and KKT Saddle Points

Euclidean projection onto box-constrained budget hyperplanes (bounded simplices) in
`EuclideanSpace ℝ ι`, unifying water-filling interval clipping (`Set.projIcc`), Intermediate Value
Theorem dual root resolution, `GameTheory.hilbertProjection`, Stampacchia variational
inequalities, explicit KKT multipliers, `TauCeti.IsKKTPairOn` / `TauCeti.IsLagrangianSaddleOn`,
the Cauchy–Schwarz `1`-Lipschitz non-expansiveness chain, and nonzero `Fin 3` witnesses.

## Main declarations

- `BoxProjection.IsBoxSimplexFeasible`, `BoxProjection.boxSimplexSet`,
  `BoxProjection.IsUniformBoxSimplexFeasible`, `BoxProjection.uniformBoxSimplexSet`,
  `BoxProjection.boxSimplexWitness`, `BoxProjection.exists_isBoxSimplexFeasible_iff`,
  `BoxProjection.convex_boxSimplexSet`, `BoxProjection.isCompact_boxSimplexSet`:
  box-simplex feasible sets, guarded interpolation witness, and geometric permanence.
- `BoxProjection.waterFillVec`, `BoxProjection.waterFillVec_apply_eq_projIcc`,
  `BoxProjection.waterFillSum`, `BoxProjection.exists_waterFillSum_eq`,
  `BoxProjection.waterFillDualRoot`, `BoxProjection.boxSimplexProj`:
  water-filling map, IVT dual root, and box-simplex projection.
- `BoxProjection.inner_waterFillVec_le_zero`, `BoxProjection.boxSimplexProj_eq_hilbertProjection`,
  `BoxProjection.IsBoxSimplexKKT`, `BoxProjection.budgetHyperplane`,
  `BoxProjection.boxIneqConstraint`, `BoxProjection.isKKTPairOn_of_isBoxSimplexKKT`,
  `BoxProjection.isLagrangianSaddleOn_of_isBoxSimplexKKT`: Hilbert projection, KKT, and `TauCeti`
  saddle equivalence.
- `BoxProjection.norm_boxSimplexProj_sub_sq_le_inner`,
  `BoxProjection.inner_boxSimplexProj_sub_le_norm_mul_norm`,
  `BoxProjection.norm_boxSimplexProj_sub_sq_le`, `BoxProjection.lipschitzWith_one_boxSimplexProj`,
  `BoxProjection.boxSimplexProj_add`, `BoxProjection.boxSimplexProj_smul`: Cauchy–Schwarz
  non-expansiveness chain and affine equivariance.
- `BoxProjection.exists_isBoxSimplexFeasible_fin3`, `BoxProjection.boxSimplexProj_fin3_witness`,
  `BoxProjection.exists_isBoxSimplexKKT_fin3`: strictly nonzero `Fin 3` witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BoxProjection

section FeasibleSet

variable {ι : Type*} [Fintype ι]

/-- Feasibility predicate on `EuclideanSpace ℝ ι` for bounds `l ≤ g ≤ u` and sum `∑ i, g i = B`. -/
def IsBoxSimplexFeasible (l u : ι → ℝ) (B : ℝ) (g : EuclideanSpace ℝ ι) : Prop :=
  (∀ i, l i ≤ g i ∧ g i ≤ u i) ∧ ∑ i, g i = B

@[simp, grind =] theorem isBoxSimplexFeasible_iff {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι} :
    IsBoxSimplexFeasible l u B g ↔ (∀ i, l i ≤ g i ∧ g i ≤ u i) ∧ ∑ i, g i = B := Iff.rfl

theorem IsBoxSimplexFeasible.lower_le_upper {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    (hg : IsBoxSimplexFeasible l u B g) (i : ι) : l i ≤ u i := (hg.1 i).1.trans (hg.1 i).2

theorem IsBoxSimplexFeasible.sum_lower_le {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    (hg : IsBoxSimplexFeasible l u B g) : ∑ i, l i ≤ B :=
  hg.2 ▸ Finset.sum_le_sum fun i _ ↦ (hg.1 i).1

theorem IsBoxSimplexFeasible.le_sum_upper {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    (hg : IsBoxSimplexFeasible l u B g) : B ≤ ∑ i, u i :=
  hg.2 ▸ Finset.sum_le_sum fun i _ ↦ (hg.1 i).2

/-- Box-constrained budget hyperplane `{g : EuclideanSpace ℝ ι | IsBoxSimplexFeasible l u B g}`. -/
def boxSimplexSet (l u : ι → ℝ) (B : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {g | IsBoxSimplexFeasible l u B g}

@[simp, grind =] theorem mem_boxSimplexSet_iff {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι} :
    g ∈ boxSimplexSet l u B ↔ IsBoxSimplexFeasible l u B g := Iff.rfl

/-- Uniform-bound specialization of box-simplex feasibility with scalar bounds `gMin`, `gMax`. -/
def IsUniformBoxSimplexFeasible (gMin gMax B : ℝ) (g : EuclideanSpace ℝ ι) : Prop :=
  (∀ i, gMin ≤ g i ∧ g i ≤ gMax) ∧ ∑ i, g i = B

@[simp, grind =] theorem isUniformBoxSimplexFeasible_iff {gMin gMax B : ℝ}
    {g : EuclideanSpace ℝ ι} :
    IsUniformBoxSimplexFeasible gMin gMax B g ↔
      (∀ i, gMin ≤ g i ∧ g i ≤ gMax) ∧ ∑ i, g i = B := Iff.rfl

theorem isUniformBoxSimplexFeasible_iff_isBoxSimplexFeasible {gMin gMax B : ℝ}
    {g : EuclideanSpace ℝ ι} :
    IsUniformBoxSimplexFeasible gMin gMax B g ↔
      IsBoxSimplexFeasible (fun _ ↦ gMin) (fun _ ↦ gMax) B g := Iff.rfl

/-- Uniform box-simplex feasible set `{g | IsUniformBoxSimplexFeasible gMin gMax B g}`. -/
def uniformBoxSimplexSet (gMin gMax B : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {g | IsUniformBoxSimplexFeasible gMin gMax B g}

@[simp, grind =] theorem mem_uniformBoxSimplexSet_iff {gMin gMax B : ℝ} {g : EuclideanSpace ℝ ι} :
    g ∈ uniformBoxSimplexSet gMin gMax B ↔ IsUniformBoxSimplexFeasible gMin gMax B g := Iff.rfl

theorem uniformBoxSimplexSet_eq_boxSimplexSet (gMin gMax B : ℝ) :
    uniformBoxSimplexSet (ι := ι) gMin gMax B =
      boxSimplexSet (fun _ ↦ gMin) (fun _ ↦ gMax) B := rfl

/-- Guarded convex-combination feasibility witness in `EuclideanSpace ℝ ι`, returning `l` when
`∑ j, u j = ∑ j, l j` to prevent `0 / 0` and interpolating `l` and `u` otherwise. -/
noncomputable def boxSimplexWitness (l u : ι → ℝ) (B : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if ∑ j, u j = ∑ j, l j then l i
    else l i + ((B - ∑ j, l j) / (∑ j, u j - ∑ j, l j)) * (u i - l i)

theorem boxSimplexWitness_def (l u : ι → ℝ) (B : ℝ) :
    boxSimplexWitness l u B = WithLp.toLp 2 fun i ↦ if ∑ j, u j = ∑ j, l j then l i
      else l i + ((B - ∑ j, l j) / (∑ j, u j - ∑ j, l j)) * (u i - l i) := rfl

@[simp, grind =] theorem boxSimplexWitness_apply (l u : ι → ℝ) (B : ℝ) (i : ι) :
    boxSimplexWitness l u B i = if ∑ j, u j = ∑ j, l j then l i
      else l i + ((B - ∑ j, l j) / (∑ j, u j - ∑ j, l j)) * (u i - l i) := rfl

/-- Feasibility of `boxSimplexWitness` under compatibility bounds `l ≤ u` and `∑ l ≤ B ≤ ∑ u`. -/
theorem isBoxSimplexFeasible_boxSimplexWitness {l u : ι → ℝ} {B : ℝ}
    (hlu : ∀ i, l i ≤ u i) (hlB : ∑ i, l i ≤ B) (hBu : B ≤ ∑ i, u i) :
    IsBoxSimplexFeasible l u B (boxSimplexWitness l u B) := by
  by_cases heq : ∑ j, u j = ∑ j, l j
  · exact ⟨fun i ↦ by simp [heq, hlu i], by simp [heq, le_antisymm (heq ▸ hBu) hlB]⟩
  · have hden : 0 < ∑ j, u j - ∑ j, l j := lt_of_le_of_ne
      (sub_nonneg.mpr (Finset.sum_le_sum fun i _ ↦ hlu i)) (Ne.symm (sub_ne_zero.mpr heq))
    set t : ℝ := (B - ∑ j, l j) / (∑ j, u j - ∑ j, l j)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlB) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hBu _)
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [boxSimplexWitness_apply, heq, ↓reduceIte]
      have hd : 0 ≤ u i - l i := sub_nonneg.mpr (hlu i)
      exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_right ht1 hd]⟩
    · simp only [boxSimplexWitness_apply, heq, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      linarith [div_mul_cancel₀ (B - ∑ j, l j) hden.ne']

/-- Necessary and sufficient condition for existence of a box-simplex feasible vector. -/
theorem exists_isBoxSimplexFeasible_iff {l u : ι → ℝ} {B : ℝ} :
    (∃ g : EuclideanSpace ℝ ι, IsBoxSimplexFeasible l u B g) ↔
      (∀ i, l i ≤ u i) ∧ ∑ i, l i ≤ B ∧ B ≤ ∑ i, u i :=
  ⟨fun ⟨_, hg⟩ ↦ ⟨hg.lower_le_upper, hg.sum_lower_le, hg.le_sum_upper⟩,
    fun ⟨hlu, hlB, hBu⟩ ↦ ⟨boxSimplexWitness l u B,
      isBoxSimplexFeasible_boxSimplexWitness hlu hlB hBu⟩⟩

/-- Nonemptiness characterization of `boxSimplexSet l u B`. -/
theorem boxSimplexSet_nonempty_iff {l u : ι → ℝ} {B : ℝ} :
    (boxSimplexSet l u B).Nonempty ↔ (∀ i, l i ≤ u i) ∧ ∑ i, l i ≤ B ∧ B ≤ ∑ i, u i :=
  exists_isBoxSimplexFeasible_iff

/-- Uniform box-simplex feasibility characterization over a nonempty finite index type. -/
theorem exists_isUniformBoxSimplexFeasible_iff [Nonempty ι] {gMin gMax B : ℝ} :
    (∃ g : EuclideanSpace ℝ ι, IsUniformBoxSimplexFeasible gMin gMax B g) ↔
      gMin ≤ gMax ∧ (Fintype.card ι : ℝ) * gMin ≤ B ∧ B ≤ (Fintype.card ι : ℝ) * gMax := by
  simp only [isUniformBoxSimplexFeasible_iff_isBoxSimplexFeasible, exists_isBoxSimplexFeasible_iff,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, forall_const]

/-- Uniform box-simplex nonemptiness characterization over a nonempty finite index type. -/
theorem uniformBoxSimplexSet_nonempty_iff [Nonempty ι] {gMin gMax B : ℝ} :
    (uniformBoxSimplexSet (ι := ι) gMin gMax B).Nonempty ↔
      gMin ≤ gMax ∧ (Fintype.card ι : ℝ) * gMin ≤ B ∧ B ≤ (Fintype.card ι : ℝ) * gMax :=
  exists_isUniformBoxSimplexFeasible_iff

/-- Convexity of `boxSimplexSet l u B` in `EuclideanSpace ℝ ι`. -/
theorem convex_boxSimplexSet (l u : ι → ℝ) (B : ℝ) : Convex ℝ (boxSimplexSet l u B) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_boxSimplexSet_iff, isBoxSimplexFeasible_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hl : a * l i + b * l i = l i := by rw [← add_mul, hab, one_mul]
    have hu : a * u i + b * u i = u i := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hx.1 i).1, (hy.1 i).1], by nlinarith [(hx.1 i).2, (hy.1 i).2]⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]; rw [← add_mul, hab, one_mul]

/-- Closedness of `boxSimplexSet l u B` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_boxSimplexSet (l u : ι → ℝ) (B : ℝ) : IsClosed (boxSimplexSet l u B) := by
  have heq : boxSimplexSet l u B =
      (⋂ i : ι, {g : EuclideanSpace ℝ ι | l i ≤ g i} ∩ {g : EuclideanSpace ℝ ι | g i ≤ u i}) ∩
        {g : EuclideanSpace ℝ ι | ∑ i, g i = B} := by ext g; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const)

/-- Boundedness of `boxSimplexSet l u B` in `EuclideanSpace ℝ ι`. -/
theorem isBounded_boxSimplexSet (l u : ι → ℝ) (B : ℝ) :
    Bornology.IsBounded (boxSimplexSet l u B) := by
  let R : ℝ := √(∑ i : ι, (max |l i| |u i|) ^ 2)
  have hb : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    Metric.isBounded_closedBall
  refine hb.subset fun g hg ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgi : |g i| ≤ max |l i| |u i| := abs_le.mpr
    ⟨by linarith [(hg.1 i).1, neg_abs_le (l i), le_max_left |l i| |u i|],
      (hg.1 i).2.trans ((le_abs_self (u i)).trans (le_max_right _ _))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgi 2

/-- Compactness of `boxSimplexSet l u B` in `EuclideanSpace ℝ ι`. -/
theorem isCompact_boxSimplexSet (l u : ι → ℝ) (B : ℝ) : IsCompact (boxSimplexSet l u B) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxSimplexSet l u B)
    (isBounded_boxSimplexSet l u B)

/-- Completeness of `boxSimplexSet l u B` in `EuclideanSpace ℝ ι`. -/
theorem isComplete_boxSimplexSet (l u : ι → ℝ) (B : ℝ) : IsComplete (boxSimplexSet l u B) :=
  (isCompact_boxSimplexSet l u B).isComplete

/-- Translation invariance of box-simplex feasibility under vector shift `v`. -/
theorem isBoxSimplexFeasible_add_iff (l u : ι → ℝ) (B : ℝ) (g v : EuclideanSpace ℝ ι) :
    IsBoxSimplexFeasible (fun i ↦ l i + v i) (fun i ↦ u i + v i) (B + ∑ i, v i) (g + v) ↔
      IsBoxSimplexFeasible l u B g := by
  simp only [isBoxSimplexFeasible_iff, PiLp.add_apply, Finset.sum_add_distrib]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩, by linarith⟩,
    fun ⟨h, hs⟩ ↦ ⟨fun i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩, by linarith⟩⟩

/-- Constant-shift invariance of box-simplex feasibility. -/
theorem isBoxSimplexFeasible_sub_const_iff (l u : ι → ℝ) (B c : ℝ) (g : EuclideanSpace ℝ ι) :
    IsBoxSimplexFeasible (fun i ↦ l i - c) (fun i ↦ u i - c)
        (B - (Fintype.card ι : ℝ) * c) (g - WithLp.toLp 2 (fun _ ↦ c)) ↔
      IsBoxSimplexFeasible l u B g := by
  simpa [sub_eq_add_neg, Finset.sum_const, nsmul_eq_mul, mul_neg] using
    isBoxSimplexFeasible_add_iff l u B g (WithLp.toLp 2 (fun _ ↦ -c))

/-- Nonnegative scaling invariance of box-simplex feasibility (`0 ≤ c`). -/
theorem IsBoxSimplexFeasible.smul {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    (hg : IsBoxSimplexFeasible l u B g) {c : ℝ} (hc : 0 ≤ c) :
    IsBoxSimplexFeasible (fun i ↦ c * l i) (fun i ↦ c * u i) (c * B) (c • g) :=
  ⟨fun i ↦ ⟨mul_le_mul_of_nonneg_left (hg.1 i).1 hc, mul_le_mul_of_nonneg_left (hg.1 i).2 hc⟩,
    by simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hg.2]⟩

/-- Positive scaling equivalence for box-simplex feasibility (`0 < c`). -/
theorem isBoxSimplexFeasible_smul_iff {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    {c : ℝ} (hc : 0 < c) :
    IsBoxSimplexFeasible (fun i ↦ c * l i) (fun i ↦ c * u i) (c * B) (c • g) ↔
      IsBoxSimplexFeasible l u B g :=
  ⟨fun h ↦ by simpa [hc.ne', ← mul_assoc, inv_mul_cancel₀ hc.ne', inv_smul_smul₀ hc.ne'] using
    IsBoxSimplexFeasible.smul h (inv_nonneg.mpr hc.le), fun h ↦ h.smul hc.le⟩

end FeasibleSet

section WaterFilling

variable {ι : Type*}

/-- Coordinatewise water-filling map `max (l i) (min (u i) (gHat i - lam))` on
`EuclideanSpace ℝ ι`. -/
def waterFillVec (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ max (l i) (min (u i) (gHat i - lam))

theorem waterFillVec_def (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) :
    waterFillVec l u gHat lam = WithLp.toLp 2 fun i ↦ max (l i) (min (u i) (gHat i - lam)) := rfl

@[simp, grind =] theorem waterFillVec_apply (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ)
    (i : ι) : waterFillVec l u gHat lam i = max (l i) (min (u i) (gHat i - lam)) := rfl

/-- Identification of each coordinate of `waterFillVec` with `Set.projIcc`. -/
theorem waterFillVec_apply_eq_projIcc {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ}
    {i : ι} (hlu : l i ≤ u i) :
    waterFillVec l u gHat lam i = (Set.projIcc (l i) (u i) hlu (gHat i - lam) : ℝ) := rfl

/-- Lower-clipping branch of `waterFillVec`. -/
theorem waterFillVec_of_le_left {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ} {i : ι}
    (hx : gHat i - lam ≤ l i) : waterFillVec l u gHat lam i = l i :=
  max_eq_left ((min_le_right (u i) (gHat i - lam)).trans hx)

/-- Interior branch of `waterFillVec`. -/
theorem waterFillVec_of_mem_Icc {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ} {i : ι}
    (hx : gHat i - lam ∈ Icc (l i) (u i)) : waterFillVec l u gHat lam i = gHat i - lam := by
  simp [waterFillVec_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Upper-clipping branch of `waterFillVec`. -/
theorem waterFillVec_of_ge_right {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ} {i : ι}
    (hlu : l i ≤ u i) (hx : u i ≤ gHat i - lam) : waterFillVec l u gHat lam i = u i := by
  simp [waterFillVec_apply, min_eq_left hx, max_eq_right hlu]

/-- Combined three-branch piecewise representation of `waterFillVec`. -/
theorem waterFillVec_eq_ite {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ} {i : ι}
    (hlu : l i ≤ u i) :
    waterFillVec l u gHat lam i = if gHat i - lam < l i then l i
      else if gHat i - lam ≤ u i then gHat i - lam else u i := by
  split_ifs with hlt hle
  · exact waterFillVec_of_le_left hlt.le
  · exact waterFillVec_of_mem_Icc ⟨not_lt.mp hlt, hle⟩
  · exact waterFillVec_of_ge_right hlu (not_le.mp hle).le

theorem waterFillVec_mem_Icc {l u : ι → ℝ} (gHat : EuclideanSpace ℝ ι) (lam : ℝ) {i : ι}
    (hlu : l i ≤ u i) : waterFillVec l u gHat lam i ∈ Icc (l i) (u i) :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- Open-interior inversion via `TauCeti`'s `Set.eq_of_coe_projIcc_eq`. -/
theorem eq_sub_of_waterFillVec_mem_Ioo {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ}
    {i : ι} (hmem : waterFillVec l u gHat lam i ∈ Ioo (l i) (u i)) :
    gHat i - lam = waterFillVec l u gHat lam i :=
  Set.eq_of_coe_projIcc_eq (h := hmem.1.le.trans hmem.2.le) rfl hmem

/-- Antitonicity of `lam ↦ waterFillVec l u gHat lam`. -/
theorem waterFillVec_antitone (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) :
    Antitone (waterFillVec l u gHat) := fun _ _ hlam i ↦
  max_le_max_left (l i) (min_le_min_left (u i) (sub_le_sub_left hlam (gHat i)))

/-- Coordinatewise `1`-Lipschitz continuity of `lam ↦ waterFillVec l u gHat lam i`. -/
theorem abs_waterFillVec_sub_le (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι)
    (lam₁ lam₂ : ℝ) (i : ι) :
    |waterFillVec l u gHat lam₁ i - waterFillVec l u gHat lam₂ i| ≤ |lam₁ - lam₂| := by
  have h1 := (abs_max_sub_max_le_max (l i) (min (u i) (gHat i - lam₁)) (l i)
    (min (u i) (gHat i - lam₂))).trans_eq (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h2 := (abs_min_sub_min_le_max (u i) (gHat i - lam₁) (u i) (gHat i - lam₂)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h3 : |(gHat i - lam₁) - (gHat i - lam₂)| = |lam₁ - lam₂| := by
    rw [show (gHat i - lam₁) - (gHat i - lam₂) = -(lam₁ - lam₂) by ring, abs_neg]
  exact h1.trans (h2.trans_eq h3)

/-- Continuity of `lam ↦ waterFillVec l u gHat lam` in `EuclideanSpace ℝ ι`. -/
theorem continuous_waterFillVec (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) :
    Continuous (waterFillVec l u gHat) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp <| continuous_pi fun i ↦
    (continuous_const (y := l i)).max
      ((continuous_const (y := u i)).min ((continuous_const (y := gHat i)).sub continuous_id))

section FiniteWaterFill

variable [Fintype ι]

/-- Global `√(Fintype.card ι)`-Lipschitz continuity of `lam ↦ waterFillVec l u gHat lam`. -/
theorem lipschitzWith_waterFillVec (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) :
    LipschitzWith (NNReal.mk √(Fintype.card ι) (Real.sqrt_nonneg _))
      (waterFillVec l u gHat) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro lam₁ lam₂
  simp only [dist_eq_norm, NNReal.coe_mk, Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_waterFillVec_sub_le l u gHat lam₁ lam₂ i) 2

/-- Dual budget sum `S(lam) = ∑ i, waterFillVec l u gHat lam i`. -/
def waterFillSum (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) : ℝ :=
  ∑ i, waterFillVec l u gHat lam i

theorem waterFillSum_def (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) :
    waterFillSum l u gHat lam = ∑ i, waterFillVec l u gHat lam i := rfl

/-- Antitonicity of `lam ↦ waterFillSum l u gHat lam`. -/
theorem waterFillSum_antitone (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) :
    Antitone (waterFillSum l u gHat) :=
  fun _ _ hlam ↦ Finset.sum_le_sum fun i _ ↦ waterFillVec_antitone l u gHat hlam i

/-- Global `(Fintype.card ι)`-Lipschitz bound on `waterFillSum`. -/
theorem abs_waterFillSum_sub_le (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam₁ lam₂ : ℝ) :
    |waterFillSum l u gHat lam₁ - waterFillSum l u gHat lam₂| ≤
      (Fintype.card ι : ℝ) * |lam₁ - lam₂| := by
  calc |waterFillSum l u gHat lam₁ - waterFillSum l u gHat lam₂|
      = |∑ i, (waterFillVec l u gHat lam₁ i - waterFillVec l u gHat lam₂ i)| := by
          simp only [waterFillSum, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |waterFillVec l u gHat lam₁ i - waterFillVec l u gHat lam₂ i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, |lam₁ - lam₂| :=
          Finset.sum_le_sum fun i _ ↦ abs_waterFillVec_sub_le l u gHat lam₁ lam₂ i
    _ = (Fintype.card ι : ℝ) * |lam₁ - lam₂| := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Continuity of `lam ↦ waterFillSum l u gHat lam`. -/
theorem continuous_waterFillSum (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) :
    Continuous (waterFillSum l u gHat) :=
  continuous_finsetSum _ fun i _ ↦
    (PiLp.continuous_apply 2 _ i).comp (continuous_waterFillVec l u gHat)

/-- Upper saturation threshold: `waterFillSum l u gHat lam = ∑ i, u i`. -/
theorem waterFillSum_eq_sum_upper_of_le {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ}
    (hlu : ∀ i, l i ≤ u i) (hlam : ∀ i, lam ≤ gHat i - u i) :
    waterFillSum l u gHat lam = ∑ i, u i :=
  Finset.sum_congr rfl fun i _ ↦ waterFillVec_of_ge_right (hlu i) (by linarith [hlam i])

/-- Lower saturation threshold: `waterFillSum l u gHat lam = ∑ i, l i`. -/
theorem waterFillSum_eq_sum_lower_of_ge {l u : ι → ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ}
    (hlam : ∀ i, gHat i - l i ≤ lam) : waterFillSum l u gHat lam = ∑ i, l i :=
  Finset.sum_congr rfl fun i _ ↦ waterFillVec_of_le_left (by linarith [hlam i])

/-- Intermediate Value Theorem existence of a dual root solving `waterFillSum l u gHat lam = B`. -/
theorem exists_waterFillSum_eq {l u : ι → ℝ} {B : ℝ} (hlu : ∀ i, l i ≤ u i)
    (hlB : ∑ i, l i ≤ B) (hBu : B ≤ ∑ i, u i) (gHat : EuclideanSpace ℝ ι) :
    ∃ lam : ℝ, waterFillSum l u gHat lam = B := by
  by_cases hne : Nonempty ι
  · let lamLo : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ gHat i - u i
    let lamHi : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ gHat i - l i
    obtain ⟨i₀⟩ := hne
    have hle : lamLo ≤ lamHi := calc
      lamLo ≤ gHat i₀ - u i₀ := Finset.inf'_le (f := fun i ↦ gHat i - u i) (Finset.mem_univ i₀)
      _ ≤ gHat i₀ - l i₀ := sub_le_sub_left (hlu i₀) (gHat i₀)
      _ ≤ lamHi := Finset.le_sup' (f := fun i ↦ gHat i - l i) (Finset.mem_univ i₀)
    have hU : waterFillSum l u gHat lamLo = ∑ i, u i := waterFillSum_eq_sum_upper_of_le hlu
      fun i ↦ Finset.inf'_le (f := fun j ↦ gHat j - u j) (Finset.mem_univ i)
    have hL : waterFillSum l u gHat lamHi = ∑ i, l i := waterFillSum_eq_sum_lower_of_ge
      fun i ↦ Finset.le_sup' (f := fun j ↦ gHat j - l j) (Finset.mem_univ i)
    obtain ⟨lam, -, hlam⟩ := intermediate_value_Icc' hle
      (continuous_waterFillSum l u gHat).continuousOn ⟨hL.symm ▸ hlB, hU.symm ▸ hBu⟩
    exact ⟨lam, hlam⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hB : B = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlB hBu; linarith
    exact ⟨0, by simp [waterFillSum, hB]⟩

/-- Canonical dual multiplier root solving `waterFillSum l u gHat lam = B` (`0` if none exists). -/
noncomputable def waterFillDualRoot (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (B : ℝ) : ℝ :=
  @dite ℝ (∃ lam : ℝ, waterFillSum l u gHat lam = B) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

theorem waterFillDualRoot_def (l u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (B : ℝ) :
    waterFillDualRoot l u gHat B = @dite ℝ (∃ lam : ℝ, waterFillSum l u gHat lam = B)
      (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) := rfl

/-- `waterFillDualRoot` solves `waterFillSum l u gHat lam = B` under compatibility bounds. -/
theorem waterFillSum_waterFillDualRoot {l u : ι → ℝ} {B : ℝ} (hlu : ∀ i, l i ≤ u i)
    (hlB : ∑ i, l i ≤ B) (hBu : B ≤ ∑ i, u i) (gHat : EuclideanSpace ℝ ι) :
    waterFillSum l u gHat (waterFillDualRoot l u gHat B) = B := by
  have hex := exists_waterFillSum_eq hlu hlB hBu gHat
  rw [waterFillDualRoot, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Water-filling box-simplex projection `waterFillVec l u gHat (waterFillDualRoot l u gHat B)`. -/
noncomputable def boxSimplexProj (l u : ι → ℝ) (B : ℝ) (gHat : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  waterFillVec l u gHat (waterFillDualRoot l u gHat B)

theorem boxSimplexProj_def (l u : ι → ℝ) (B : ℝ) (gHat : EuclideanSpace ℝ ι) :
    boxSimplexProj l u B gHat = waterFillVec l u gHat (waterFillDualRoot l u gHat B) := rfl

@[simp, grind =] theorem boxSimplexProj_apply (l u : ι → ℝ) (B : ℝ) (gHat : EuclideanSpace ℝ ι)
    (i : ι) : boxSimplexProj l u B gHat i =
      max (l i) (min (u i) (gHat i - waterFillDualRoot l u gHat B)) := rfl

theorem isBoxSimplexFeasible_waterFillVec {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι}
    {lam : ℝ} (hlu : ∀ i, l i ≤ u i) (hsum : waterFillSum l u gHat lam = B) :
    IsBoxSimplexFeasible l u B (waterFillVec l u gHat lam) :=
  ⟨fun i ↦ waterFillVec_mem_Icc gHat lam (hlu i), hsum⟩

/-- Membership of `boxSimplexProj l u B gHat` in `boxSimplexSet l u B`. -/
theorem boxSimplexProj_mem {l u : ι → ℝ} {B : ℝ} (hne : (boxSimplexSet l u B).Nonempty)
    (gHat : EuclideanSpace ℝ ι) : boxSimplexProj l u B gHat ∈ boxSimplexSet l u B := by
  obtain ⟨hlu, hlB, hBu⟩ := boxSimplexSet_nonempty_iff.mp hne
  exact isBoxSimplexFeasible_waterFillVec hlu (waterFillSum_waterFillDualRoot hlu hlB hBu gHat)

end FiniteWaterFill

end WaterFilling

section HilbertKKTAndSaddle

variable {ι : Type*}

/-- Lower-bound water-filling multiplier `max 0 (l i - (gHat i - lam))`. -/
def waterFillLowerMult (l : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) (i : ι) : ℝ :=
  max 0 (l i - (gHat i - lam))

@[simp, grind =] theorem waterFillLowerMult_apply (l : ι → ℝ) (gHat : EuclideanSpace ℝ ι)
    (lam : ℝ) (i : ι) : waterFillLowerMult l gHat lam i = max 0 (l i - (gHat i - lam)) := rfl

/-- Upper-bound water-filling multiplier `max 0 ((gHat i - lam) - u i)`. -/
def waterFillUpperMult (u : ι → ℝ) (gHat : EuclideanSpace ℝ ι) (lam : ℝ) (i : ι) : ℝ :=
  max 0 ((gHat i - lam) - u i)

@[simp, grind =] theorem waterFillUpperMult_apply (u : ι → ℝ) (gHat : EuclideanSpace ℝ ι)
    (lam : ℝ) (i : ι) : waterFillUpperMult u gHat lam i = max 0 ((gHat i - lam) - u i) := rfl

/-- Indexed family of `2 * |ι|` box inequality constraints `l i - y i ≤ 0` and `y i - u i ≤ 0`
on `EuclideanSpace ℝ ι`, ordered as `ι ⊕ ι` for `TauCeti.ineqFeasibleSet`. -/
def boxIneqConstraint (l u : ι → ℝ) : ι ⊕ ι → EuclideanSpace ℝ ι → ℝ
  | Sum.inl i => fun y ↦ l i - y i
  | Sum.inr i => fun y ↦ y i - u i

@[simp, grind =] theorem boxIneqConstraint_inl (l u : ι → ℝ) (i : ι) (y : EuclideanSpace ℝ ι) :
    boxIneqConstraint l u (Sum.inl i) y = l i - y i := rfl

@[simp, grind =] theorem boxIneqConstraint_inr (l u : ι → ℝ) (i : ι) (y : EuclideanSpace ℝ ι) :
    boxIneqConstraint l u (Sum.inr i) y = y i - u i := rfl

variable [Fintype ι]

/-- Karush–Kuhn–Tucker optimality conditions for `min_{p ∈ boxSimplexSet l u B} ‖p - gHat‖ ^ 2`. -/
def IsBoxSimplexKKT (l u : ι → ℝ) (B : ℝ) (gHat p : EuclideanSpace ℝ ι) (lam : ℝ)
    (muLow muUpp : ι → ℝ) : Prop :=
  IsBoxSimplexFeasible l u B p ∧ (∀ i, p i - gHat i + lam - muLow i + muUpp i = 0) ∧
    (∀ i, 0 ≤ muLow i) ∧ (∀ i, 0 ≤ muUpp i) ∧
    (∀ i, muLow i * (l i - p i) = 0) ∧ (∀ i, muUpp i * (p i - u i) = 0)

@[simp, grind =] theorem isBoxSimplexKKT_iff {l u : ι → ℝ} {B : ℝ} {gHat p : EuclideanSpace ℝ ι}
    {lam : ℝ} {muLow muUpp : ι → ℝ} :
    IsBoxSimplexKKT l u B gHat p lam muLow muUpp ↔
      IsBoxSimplexFeasible l u B p ∧ (∀ i, p i - gHat i + lam - muLow i + muUpp i = 0) ∧
      (∀ i, 0 ≤ muLow i) ∧ (∀ i, 0 ≤ muUpp i) ∧
      (∀ i, muLow i * (l i - p i) = 0) ∧ (∀ i, muUpp i * (p i - u i) = 0) := Iff.rfl

/-- The affine budget hyperplane `{y : EuclideanSpace ℝ ι | ∑ i, y i = B}`. -/
def budgetHyperplane (B : ℝ) : Set (EuclideanSpace ℝ ι) := {y | ∑ i, y i = B}

@[simp, grind =] theorem mem_budgetHyperplane_iff {B : ℝ} {y : EuclideanSpace ℝ ι} :
    y ∈ budgetHyperplane B ↔ ∑ i, y i = B := Iff.rfl

/-- Identification of `TauCeti.ineqFeasibleSet (budgetHyperplane B) (boxIneqConstraint l u)` with
`boxSimplexSet l u B`. -/
theorem ineqFeasibleSet_budgetHyperplane_eq_boxSimplexSet (l u : ι → ℝ) (B : ℝ) :
    TauCeti.ineqFeasibleSet (budgetHyperplane B) (boxIneqConstraint l u) =
      boxSimplexSet l u B := by
  ext y
  simp only [TauCeti.mem_ineqFeasibleSet_iff, mem_budgetHyperplane_iff, Sum.forall,
    boxIneqConstraint_inl, boxIneqConstraint_inr, sub_nonpos, mem_boxSimplexSet_iff,
    isBoxSimplexFeasible_iff]
  exact ⟨fun ⟨hs, hlo, hhi⟩ ↦ ⟨fun i ↦ ⟨hlo i, hhi i⟩, hs⟩,
    fun ⟨hlu, hs⟩ ↦ ⟨hs, fun i ↦ (hlu i).1, fun i ↦ (hlu i).2⟩⟩

private lemma coord_waterFill_vi {l u y : ℝ} {x : ℝ} (hlu : l ≤ u) (hyl : l ≤ y) (hyu : y ≤ u) :
    (x - max l (min u x)) * (y - max l (min u x)) ≤ 0 := by
  rcases le_total x l with hxl | hxl
  · rw [max_eq_left ((min_le_right u x).trans hxl)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl) (sub_nonneg.mpr hyl)
  · rcases le_total x u with hxu | hxu
    · rw [min_eq_right hxu, max_eq_right hxl, sub_self, zero_mul]
    · rw [min_eq_left hxu, max_eq_right hlu]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxu) (sub_nonpos.mpr hyu)

/-- Obtuse-angle variational inequality for any water-filling dual root:
`inner ℝ (gHat - waterFillVec l u gHat lam) (y - waterFillVec l u gHat lam) ≤ 0`. -/
theorem inner_waterFillVec_le_zero {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι} {lam : ℝ}
    (hlu : ∀ i, l i ≤ u i) (hsum : waterFillSum l u gHat lam = B)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxSimplexSet l u B) :
    inner ℝ (gHat - waterFillVec l u gHat lam) (y - waterFillVec l u gHat lam) ≤ 0 := by
  set p := waterFillVec l u gHat lam
  have hlam : ∑ i, lam * (y i - p i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, show ∑ i, p i = B from hsum,
      sub_self, mul_zero]
  have hinner : inner ℝ (gHat - p) (y - p) = ∑ i, ((gHat i - lam) - p i) * (y i - p i) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ i, (y i - p i) * (gHat i - p i)
        = ∑ i, ((gHat i - lam) - p i) * (y i - p i) + ∑ i, lam * (y i - p i) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ((gHat i - lam) - p i) * (y i - p i) := by rw [hlam, add_zero]
  rw [hinner]
  exact Finset.sum_nonpos fun i _ ↦ coord_waterFill_vi (hlu i) (hy.1 i).1 (hy.1 i).2

/-- Identification of `BoxProjection.boxSimplexProj` with `GameTheory.hilbertProjection`. -/
theorem boxSimplexProj_eq_hilbertProjection {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    boxSimplexProj l u B gHat = GameTheory.hilbertProjection (boxSimplexSet l u B) hne
      (isComplete_boxSimplexSet l u B) (convex_boxSimplexSet l u B) gHat := by
  obtain ⟨hlu, hlB, hBu⟩ := boxSimplexSet_nonempty_iff.mp hne
  exact (GameTheory.eq_hilbertProjection_iff hne (isComplete_boxSimplexSet l u B)
    (convex_boxSimplexSet l u B)).mpr ⟨boxSimplexProj_mem hne gHat, fun _ hy ↦
      inner_waterFillVec_le_zero hlu (waterFillSum_waterFillDualRoot hlu hlB hBu gHat) hy⟩

/-- `boxSimplexProj` solves the Stampacchia variational inequality for `x ↦ x - gHat`. -/
theorem isVariationalInequalitySol_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    GameTheory.IsVariationalInequalitySol (boxSimplexSet l u B) (fun x ↦ x - gHat)
      (boxSimplexProj l u B gHat) := by
  obtain ⟨hlu, hlB, hBu⟩ := boxSimplexSet_nonempty_iff.mp hne
  refine ⟨boxSimplexProj_mem hne gHat, fun y hy ↦ ?_⟩
  have hle := inner_waterFillVec_le_zero hlu (waterFillSum_waterFillDualRoot hlu hlB hBu gHat) hy
  dsimp only
  rwa [show boxSimplexProj l u B gHat - gHat = -(gHat - boxSimplexProj l u B gHat) by abel,
    inner_neg_left, neg_nonneg]

/-- Any dual root `lam` solving `waterFillSum = B` produces `boxSimplexProj l u B gHat`. -/
theorem waterFillVec_eq_boxSimplexProj {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι}
    {lam : ℝ} (hlu : ∀ i, l i ≤ u i) (hsum : waterFillSum l u gHat lam = B) :
    waterFillVec l u gHat lam = boxSimplexProj l u B gHat := by
  have hne : (boxSimplexSet l u B).Nonempty :=
    ⟨waterFillVec l u gHat lam, isBoxSimplexFeasible_waterFillVec hlu hsum⟩
  rw [boxSimplexProj_eq_hilbertProjection hne gHat]
  exact (GameTheory.eq_hilbertProjection_iff hne (isComplete_boxSimplexSet l u B)
    (convex_boxSimplexSet l u B)).mpr ⟨isBoxSimplexFeasible_waterFillVec hlu hsum,
      fun _ hy ↦ inner_waterFillVec_le_zero hlu hsum hy⟩

/-- Primal invariance across arbitrary dual roots `lam₁, lam₂` of `waterFillSum = B`. -/
theorem waterFillVec_eq_of_waterFillSum_eq {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι}
    {lam₁ lam₂ : ℝ} (hlu : ∀ i, l i ≤ u i) (h₁ : waterFillSum l u gHat lam₁ = B)
    (h₂ : waterFillSum l u gHat lam₂ = B) :
    waterFillVec l u gHat lam₁ = waterFillVec l u gHat lam₂ :=
  (waterFillVec_eq_boxSimplexProj hlu h₁).trans (waterFillVec_eq_boxSimplexProj hlu h₂).symm

/-- Dual-root uniqueness when at least one coordinate lies strictly inside `(l i, u i)`. -/
theorem eq_of_waterFillSum_eq_of_mem_Ioo {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι}
    {lam₁ lam₂ : ℝ} (hlu : ∀ i, l i ≤ u i) (h₁ : waterFillSum l u gHat lam₁ = B)
    (h₂ : waterFillSum l u gHat lam₂ = B) {i : ι}
    (hmem : waterFillVec l u gHat lam₁ i ∈ Ioo (l i) (u i)) : lam₁ = lam₂ := by
  have hvec := waterFillVec_eq_of_waterFillSum_eq hlu h₁ h₂
  have e₁ := eq_sub_of_waterFillVec_mem_Ioo hmem
  have e₂ := eq_sub_of_waterFillVec_mem_Ioo (hvec ▸ hmem)
  have hc : waterFillVec l u gHat lam₁ i = waterFillVec l u gHat lam₂ i :=
    congrArg (fun v ↦ v i) hvec
  linarith

@[simp] theorem boxSimplexProj_eq_self {l u : ι → ℝ} {B : ℝ} {g : EuclideanSpace ℝ ι}
    (hg : g ∈ boxSimplexSet l u B) : boxSimplexProj l u B g = g := by
  have hne : (boxSimplexSet l u B).Nonempty := ⟨g, hg⟩
  rw [boxSimplexProj_eq_hilbertProjection hne g]
  exact GameTheory.hilbertProjection_eq_self hne (isComplete_boxSimplexSet l u B)
    (convex_boxSimplexSet l u B) hg

@[simp] theorem boxSimplexProj_idem {l u : ι → ℝ} {B : ℝ} (hne : (boxSimplexSet l u B).Nonempty)
    (gHat : EuclideanSpace ℝ ι) :
    boxSimplexProj l u B (boxSimplexProj l u B gHat) = boxSimplexProj l u B gHat :=
  boxSimplexProj_eq_self (boxSimplexProj_mem hne gHat)

/-- Quadratic strong-convexity gap: `‖p - gHat‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖y - gHat‖ ^ 2`. -/
theorem norm_boxSimplexProj_sub_sq_add_le {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxSimplexSet l u B) :
    ‖boxSimplexProj l u B gHat - gHat‖ ^ 2 + ‖y - boxSimplexProj l u B gHat‖ ^ 2 ≤
      ‖y - gHat‖ ^ 2 := by
  have hvi : inner ℝ (gHat - boxSimplexProj l u B gHat) (y - boxSimplexProj l u B gHat) ≤ 0 := by
    rw [boxSimplexProj_eq_hilbertProjection hne gHat]
    exact GameTheory.inner_hilbertProjection_le_zero hne (isComplete_boxSimplexSet l u B)
      (convex_boxSimplexSet l u B) gHat hy
  set p := boxSimplexProj l u B gHat
  have hexp : ‖y - gHat‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * inner ℝ (gHat - p) (y - p) + ‖gHat - p‖ ^ 2 := by
    rw [show y - gHat = (y - p) - (gHat - p) by abel, norm_sub_sq_real, real_inner_comm]
  rw [norm_sub_rev p gHat]; linarith

/-- Global quadratic optimality: `(1 / 2) * ‖p - gHat‖ ^ 2 ≤ (1 / 2) * ‖y - gHat‖ ^ 2`. -/
theorem half_norm_boxSimplexProj_sub_sq_le {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxSimplexSet l u B) :
    (1 / 2 : ℝ) * ‖boxSimplexProj l u B gHat - gHat‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2 :=
  mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (norm_boxSimplexProj_sub_sq_add_le hne gHat hy))
    (by norm_num)

/-- Global distance optimality: `‖boxSimplexProj l u B gHat - gHat‖ ≤ ‖y - gHat‖`. -/
theorem norm_boxSimplexProj_sub_le_norm {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxSimplexSet l u B) :
    ‖boxSimplexProj l u B gHat - gHat‖ ≤ ‖y - gHat‖ :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (norm_boxSimplexProj_sub_sq_add_le hne gHat hy))
    (norm_nonneg _)

/-- `IsMinOn` formulation of quadratic optimality for `boxSimplexProj`. -/
theorem isMinOn_half_norm_sq_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    IsMinOn (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2)
      (boxSimplexSet l u B) (boxSimplexProj l u B gHat) :=
  isMinOn_iff.mpr fun _ hy ↦ half_norm_boxSimplexProj_sub_sq_le hne gHat hy

/-- Strict uniqueness: any feasible point with `‖y - gHat‖ ≤ ‖p - gHat‖` equals `p`. -/
theorem eq_boxSimplexProj_of_norm_sub_le {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) {gHat y : EuclideanSpace ℝ ι}
    (hy : y ∈ boxSimplexSet l u B) (hle : ‖y - gHat‖ ≤ ‖boxSimplexProj l u B gHat - gHat‖) :
    y = boxSimplexProj l u B gHat := by
  have hsq : ‖y - gHat‖ ^ 2 ≤ ‖boxSimplexProj l u B gHat - gHat‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hgap : ‖y - boxSimplexProj l u B gHat‖ ^ 2 ≤ 0 := by
    linarith [norm_boxSimplexProj_sub_sq_add_le hne gHat hy]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (y - boxSimplexProj l u B gHat)]) (norm_nonneg _)))

/-- Any water-filling dual root satisfies `IsBoxSimplexKKT` with explicit multipliers. -/
theorem isBoxSimplexKKT_waterFillVec {l u : ι → ℝ} {B : ℝ} {gHat : EuclideanSpace ℝ ι}
    {lam : ℝ} (hlu : ∀ i, l i ≤ u i) (hsum : waterFillSum l u gHat lam = B) :
    IsBoxSimplexKKT l u B gHat (waterFillVec l u gHat lam) lam
      (waterFillLowerMult l gHat lam) (waterFillUpperMult u gHat lam) := by
  refine ⟨isBoxSimplexFeasible_waterFillVec hlu hsum, fun i ↦ ?_, fun _ ↦ le_max_left _ _,
    fun _ ↦ le_max_left _ _, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [waterFillVec_apply, waterFillLowerMult_apply, waterFillUpperMult_apply]
    rcases le_total (gHat i - lam) (l i) with hlo | hlo
    · have hhi : gHat i - lam ≤ u i := hlo.trans (hlu i)
      simp [min_eq_right hhi, max_eq_left hlo, sub_nonneg.mpr hlo, sub_nonpos.mpr hhi]; ring
    · rcases le_total (gHat i - lam) (u i) with hhi | hhi
      · simp [min_eq_right hhi, max_eq_right hlo, sub_nonpos.mpr hlo, sub_nonpos.mpr hhi]
      · simp [min_eq_left hhi, max_eq_right (hlu i), sub_nonpos.mpr hlo, sub_nonneg.mpr hhi]; ring
  · rcases le_total (gHat i - lam) (l i) with hlo | hlo
    · rw [waterFillVec_of_le_left hlo]; simp
    · simp [sub_nonpos.mpr hlo]
  · rcases le_total (u i) (gHat i - lam) with hhi | hhi
    · rw [waterFillVec_of_ge_right (hlu i) hhi]; simp
    · simp [sub_nonpos.mpr hhi]

/-- `boxSimplexProj` satisfies `IsBoxSimplexKKT` at `waterFillDualRoot`. -/
theorem isBoxSimplexKKT_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    IsBoxSimplexKKT l u B gHat (boxSimplexProj l u B gHat) (waterFillDualRoot l u gHat B)
      (waterFillLowerMult l gHat (waterFillDualRoot l u gHat B))
      (waterFillUpperMult u gHat (waterFillDualRoot l u gHat B)) := by
  obtain ⟨hlu, hlB, hBu⟩ := boxSimplexSet_nonempty_iff.mp hne
  exact isBoxSimplexKKT_waterFillVec hlu (waterFillSum_waterFillDualRoot hlu hlB hBu gHat)

/-- Variational inequality implied by any `IsBoxSimplexKKT` tuple. -/
theorem IsBoxSimplexKKT.inner_sub_le_zero {l u : ι → ℝ} {B : ℝ} {gHat p : EuclideanSpace ℝ ι}
    {lam : ℝ} {muLow muUpp : ι → ℝ}
    (hkkt : IsBoxSimplexKKT l u B gHat p lam muLow muUpp) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ boxSimplexSet l u B) : inner ℝ (gHat - p) (y - p) ≤ 0 := by
  obtain ⟨hp, hstat, hlow_nn, hupp_nn, hlow_c, hupp_c⟩ := hkkt
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  have hlam : ∑ i, lam * (y i - p i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, hp.2, sub_self, mul_zero]
  have hlow : ∑ i, (-muLow i) * (y i - p i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rw [show (-muLow i) * (y i - p i) = -muLow i * (y i - l i) + muLow i * (p i - l i) by ring,
      show muLow i * (p i - l i) = 0 by linarith [hlow_c i], add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlow_nn i)) (sub_nonneg.mpr (hy.1 i).1)
  have hupp : ∑ i, muUpp i * (y i - p i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rw [show muUpp i * (y i - p i) = muUpp i * (y i - u i) - muUpp i * (p i - u i) by ring,
      hupp_c i, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hupp_nn i) (sub_nonpos.mpr (hy.1 i).2)
  have hid : ∑ i, (y i - p i) * (gHat i - p i) =
      ∑ i, lam * (y i - p i) + ∑ i, (-muLow i) * (y i - p i) + ∑ i, muUpp i * (y i - p i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination -(y i - p i) * hstat i
  linarith

/-- Any `IsBoxSimplexKKT` point equals `boxSimplexProj l u B gHat`. -/
theorem IsBoxSimplexKKT.eq_boxSimplexProj {l u : ι → ℝ} {B : ℝ} {gHat p : EuclideanSpace ℝ ι}
    {lam : ℝ} {muLow muUpp : ι → ℝ}
    (hkkt : IsBoxSimplexKKT l u B gHat p lam muLow muUpp) : p = boxSimplexProj l u B gHat := by
  have hne : (boxSimplexSet l u B).Nonempty := ⟨p, hkkt.1⟩
  rw [boxSimplexProj_eq_hilbertProjection hne gHat]
  exact (GameTheory.eq_hilbertProjection_iff hne (isComplete_boxSimplexSet l u B)
    (convex_boxSimplexSet l u B)).mpr ⟨hkkt.1, fun _ hy ↦ hkkt.inner_sub_le_zero hy⟩

/-- KKT characterization of `boxSimplexProj`: `p = boxSimplexProj l u B gHat` iff `p` admits KKT
multipliers `(lam, muLow, muUpp)`. -/
theorem exists_isBoxSimplexKKT_iff {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) {gHat p : EuclideanSpace ℝ ι} :
    (∃ lam muLow muUpp, IsBoxSimplexKKT l u B gHat p lam muLow muUpp) ↔
      p = boxSimplexProj l u B gHat :=
  ⟨fun ⟨_, _, _, hkkt⟩ ↦ hkkt.eq_boxSimplexProj, fun hp ↦ hp ▸
    ⟨_, _, _, isBoxSimplexKKT_boxSimplexProj hne gHat⟩⟩

/-- Bridge from `IsBoxSimplexKKT` to `TauCeti.IsKKTPairOn` on `budgetHyperplane B` subject to
the box inequality constraints `boxIneqConstraint l u`. -/
theorem isKKTPairOn_of_isBoxSimplexKKT {l u : ι → ℝ} {B : ℝ} {gHat p : EuclideanSpace ℝ ι}
    {lam : ℝ} {muLow muUpp : ι → ℝ} (hkkt : IsBoxSimplexKKT l u B gHat p lam muLow muUpp) :
    TauCeti.IsKKTPairOn (budgetHyperplane B) (fun y ↦ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2)
      (boxIneqConstraint l u) (innerSL ℝ (p - gHat))
      (Sum.elim (fun i ↦ -EuclideanSpace.proj (𝕜 := ℝ) i)
        (fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i))
      p (Sum.elim muLow muUpp) := by
  obtain ⟨hp, hstat, hlow_nn, hupp_nn, hlow_c, hupp_c⟩ := hkkt
  rw [TauCeti.isKKTPairOn_iff]
  refine ⟨?_, ?_, ?_, Sum.rec hlow_nn hupp_nn, Sum.rec hlow_c hupp_c, fun y hy ↦ ?_⟩
  · rwa [ineqFeasibleSet_budgetHyperplane_eq_boxSimplexSet]
  · have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ‖y - gHat‖ ^ 2)
        (2 • innerSL ℝ (p - gHat)) p := by
      simpa using ((hasFDerivAt_id p).sub (hasFDerivAt_const gHat p)).norm_sq
    have hhalf := hnorm.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • (2 • innerSL ℝ (p - gHat)) = innerSL ℝ (p - gHat) by
      ext y; simp [two_smul]; ring] at hhalf
    exact hhalf.hasFDerivWithinAt
  · rintro (i | i)
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p i).hasFDerivWithinAt.const_sub (l i)
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p i).hasFDerivWithinAt.sub_const (u i)
  · simp only [mem_budgetHyperplane_iff] at hy
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_apply, EuclideanSpace.coe_proj,
      PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hsum_lam : ∑ i, (-lam) * (y i - p i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy, hp.2, sub_self, mul_zero]
    have hcomb : (∑ i, (y i - p i) * (p i - gHat i)) +
        (∑ i, muLow i * -(y i - p i) + ∑ i, muUpp i * (y i - p i)) =
        ∑ i, (-lam) * (y i - p i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination (y i - p i) * hstat i
    linarith

/-- Bridge from `IsBoxSimplexKKT` to `TauCeti.IsLagrangianSaddleOn` on `budgetHyperplane B`
subject to `boxIneqConstraint l u`. -/
theorem isLagrangianSaddleOn_of_isBoxSimplexKKT {l u : ι → ℝ} {B : ℝ}
    {gHat p : EuclideanSpace ℝ ι} {lam : ℝ} {muLow muUpp : ι → ℝ}
    (hkkt : IsBoxSimplexKKT l u B gHat p lam muLow muUpp) :
    TauCeti.IsLagrangianSaddleOn (budgetHyperplane B)
      (fun y ↦ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2) (boxIneqConstraint l u)
      p (Sum.elim muLow muUpp) := by
  have hkktOn := (TauCeti.isKKTPairOn_iff).mp (isKKTPairOn_of_isBoxSimplexKKT hkkt)
  refine TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mpr
    ⟨hkktOn.1, hkktOn.2.2.2.1, hkktOn.2.2.2.2.1, fun y hy ↦ ?_⟩
  obtain ⟨hp, hstat, _, _, _, _⟩ := hkkt
  simp only [mem_budgetHyperplane_iff] at hy
  simp only [TauCeti.ineqLagrangian_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    boxIneqConstraint_inl, boxIneqConstraint_inr]
  have hlam : ∑ i, (-lam) * (y i - p i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy, hp.2, sub_self, mul_zero]
  have hquad : (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2 - (1 / 2 : ℝ) * ‖p - gHat‖ ^ 2 =
      inner ℝ (p - gHat) (y - p) + (1 / 2 : ℝ) * ‖y - p‖ ^ 2 := by
    rw [show y - gHat = (y - p) + (p - gHat) by abel, norm_add_sq_real, real_inner_comm]; ring
  have hlin : inner ℝ (p - gHat) (y - p) +
      ((∑ i, muLow i * (l i - y i) + ∑ i, muUpp i * (y i - u i)) -
        (∑ i, muLow i * (l i - p i) + ∑ i, muUpp i * (p i - u i))) =
      ∑ i, (-lam) * (y i - p i) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ i, (y i - p i) * (p i - gHat i) +
          ((∑ i, muLow i * (l i - y i) + ∑ i, muUpp i * (y i - u i)) -
            (∑ i, muLow i * (l i - p i) + ∑ i, muUpp i * (p i - u i)))
        = ∑ i, ((y i - p i) * (p i - gHat i) +
            ((muLow i * (l i - y i) + muUpp i * (y i - u i)) -
              (muLow i * (l i - p i) + muUpp i * (p i - u i)))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
      _ = ∑ i, (-lam) * (y i - p i) :=
            Finset.sum_congr rfl fun i _ ↦ by linear_combination (y i - p i) * hstat i
  linarith [sq_nonneg (‖y - p‖)]

/-- `TauCeti.IsKKTPairOn` certificate specialized to `boxSimplexProj`. -/
theorem isKKTPairOn_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    TauCeti.IsKKTPairOn (budgetHyperplane B) (fun y ↦ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2)
      (boxIneqConstraint l u) (innerSL ℝ (boxSimplexProj l u B gHat - gHat))
      (Sum.elim (fun i ↦ -EuclideanSpace.proj (𝕜 := ℝ) i)
        (fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i))
      (boxSimplexProj l u B gHat)
      (Sum.elim (waterFillLowerMult l gHat (waterFillDualRoot l u gHat B))
        (waterFillUpperMult u gHat (waterFillDualRoot l u gHat B))) :=
  isKKTPairOn_of_isBoxSimplexKKT (isBoxSimplexKKT_boxSimplexProj hne gHat)

/-- `TauCeti.IsLagrangianSaddleOn` saddle-point certificate specialized to `boxSimplexProj`. -/
theorem isLagrangianSaddleOn_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat : EuclideanSpace ℝ ι) :
    TauCeti.IsLagrangianSaddleOn (budgetHyperplane B)
      (fun y ↦ (1 / 2 : ℝ) * ‖y - gHat‖ ^ 2) (boxIneqConstraint l u)
      (boxSimplexProj l u B gHat)
      (Sum.elim (waterFillLowerMult l gHat (waterFillDualRoot l u gHat B))
        (waterFillUpperMult u gHat (waterFillDualRoot l u gHat B))) :=
  isLagrangianSaddleOn_of_isBoxSimplexKKT (isBoxSimplexKKT_boxSimplexProj hne gHat)

end HilbertKKTAndSaddle

section NonExpansivenessAndSymmetry

variable {ι : Type*} [Fintype ι]

/-- Link 1 (firm non-expansiveness): `‖p₁ - p₂‖ ^ 2 ≤ inner ℝ (gHat₁ - gHat₂) (p₁ - p₂)`. -/
theorem norm_boxSimplexProj_sub_sq_le_inner {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat₁ gHat₂ : EuclideanSpace ℝ ι) :
    ‖boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂‖ ^ 2 ≤
      inner ℝ (gHat₁ - gHat₂) (boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂) := by
  rw [boxSimplexProj_eq_hilbertProjection hne gHat₁, boxSimplexProj_eq_hilbertProjection hne gHat₂]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hne
    (isComplete_boxSimplexSet l u B) (convex_boxSimplexSet l u B) gHat₁ gHat₂

/-- Link 2 (Cauchy–Schwarz inner-product step):
`inner ℝ (p₁ - p₂) (gHat₁ - gHat₂) ≤ ‖p₁ - p₂‖ * ‖gHat₁ - gHat₂‖`. -/
theorem inner_boxSimplexProj_sub_le_norm_mul_norm (l u : ι → ℝ) (B : ℝ)
    (gHat₁ gHat₂ : EuclideanSpace ℝ ι) :
    inner ℝ (boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂) (gHat₁ - gHat₂) ≤
      ‖boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂‖ * ‖gHat₁ - gHat₂‖ :=
  real_inner_le_norm _ _

/-- Coordinate-sum / `Real.sqrt` Cauchy–Schwarz bridge for `boxSimplexProj`. -/
theorem sum_boxSimplexProj_sub_mul_le_sqrt_mul_sqrt (l u : ι → ℝ) (B : ℝ)
    (gHat₁ gHat₂ : EuclideanSpace ℝ ι) :
    ∑ i, (boxSimplexProj l u B gHat₁ i - boxSimplexProj l u B gHat₂ i) * (gHat₁ i - gHat₂ i) ≤
      √(∑ i, (boxSimplexProj l u B gHat₁ i - boxSimplexProj l u B gHat₂ i) ^ 2) *
        √(∑ i, (gHat₁ i - gHat₂ i) ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

/-- Link 3 (squared-norm non-expansiveness): `‖p₁ - p₂‖ ^ 2 ≤ ‖gHat₁ - gHat₂‖ ^ 2`. -/
theorem norm_boxSimplexProj_sub_sq_le {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat₁ gHat₂ : EuclideanSpace ℝ ι) :
    ‖boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂‖ ^ 2 ≤ ‖gHat₁ - gHat₂‖ ^ 2 := by
  have hcs := inner_boxSimplexProj_sub_le_norm_mul_norm l u B gHat₁ gHat₂
  rw [real_inner_comm] at hcs
  have hfirm := (norm_boxSimplexProj_sub_sq_le_inner hne gHat₁ gHat₂).trans hcs
  nlinarith [sq_nonneg (‖boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂‖ -
    ‖gHat₁ - gHat₂‖)]

/-- Link 4 (`1`-Lipschitz continuity of `boxSimplexProj`). -/
theorem lipschitzWith_one_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) : LipschitzWith 1 (boxSimplexProj l u B) := by
  rw [show boxSimplexProj l u B = GameTheory.hilbertProjection (boxSimplexSet l u B) hne
    (isComplete_boxSimplexSet l u B) (convex_boxSimplexSet l u B) from
    funext (boxSimplexProj_eq_hilbertProjection hne)]
  exact GameTheory.lipschitzWith_one_hilbertProjection (boxSimplexSet l u B) hne
    (isComplete_boxSimplexSet l u B) (convex_boxSimplexSet l u B)

/-- Link 4b (norm inequality form): `‖p₁ - p₂‖ ≤ ‖gHat₁ - gHat₂‖`. -/
theorem norm_boxSimplexProj_sub_le {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) (gHat₁ gHat₂ : EuclideanSpace ℝ ι) :
    ‖boxSimplexProj l u B gHat₁ - boxSimplexProj l u B gHat₂‖ ≤ ‖gHat₁ - gHat₂‖ :=
  le_of_sq_le_sq (norm_boxSimplexProj_sub_sq_le hne gHat₁ gHat₂) (norm_nonneg _)

/-- Continuity of `boxSimplexProj l u B`. -/
theorem continuous_boxSimplexProj {l u : ι → ℝ} {B : ℝ}
    (hne : (boxSimplexSet l u B).Nonempty) : Continuous (boxSimplexProj l u B) :=
  (lipschitzWith_one_boxSimplexProj hne).continuous

/-- Translation equivariance of `boxSimplexProj`. -/
theorem boxSimplexProj_add {l u : ι → ℝ} {B : ℝ} (hne : (boxSimplexSet l u B).Nonempty)
    (gHat v : EuclideanSpace ℝ ι) :
    boxSimplexProj (fun i ↦ l i + v i) (fun i ↦ u i + v i) (B + ∑ i, v i) (gHat + v) =
      boxSimplexProj l u B gHat + v := by
  let ⟨g₀, hg₀⟩ := hne
  have hne' : (boxSimplexSet (fun i ↦ l i + v i) (fun i ↦ u i + v i) (B + ∑ i, v i)).Nonempty :=
    ⟨g₀ + v, (isBoxSimplexFeasible_add_iff l u B g₀ v).mpr hg₀⟩
  rw [boxSimplexProj_eq_hilbertProjection hne' (gHat + v)]; symm
  refine (GameTheory.eq_hilbertProjection_iff hne' (isComplete_boxSimplexSet _ _ _)
    (convex_boxSimplexSet _ _ _)).mpr
      ⟨(isBoxSimplexFeasible_add_iff l u B _ v).mpr (boxSimplexProj_mem hne gHat), fun y hy ↦ ?_⟩
  have hy_sub : y - v ∈ boxSimplexSet l u B :=
    (isBoxSimplexFeasible_add_iff l u B (y - v) v).mp (by simpa [sub_add_cancel] using hy)
  have hvi : inner ℝ (gHat - boxSimplexProj l u B gHat) ((y - v) - boxSimplexProj l u B gHat) ≤
      0 := by
    rw [boxSimplexProj_eq_hilbertProjection hne gHat]
    exact GameTheory.inner_hilbertProjection_le_zero hne (isComplete_boxSimplexSet l u B)
      (convex_boxSimplexSet l u B) gHat hy_sub
  rwa [show (gHat + v) - (boxSimplexProj l u B gHat + v) = gHat - boxSimplexProj l u B gHat by abel,
    show y - (boxSimplexProj l u B gHat + v) = (y - v) - boxSimplexProj l u B gHat by abel]

/-- Positive scaling equivariance of `boxSimplexProj` (`0 < c`). -/
theorem boxSimplexProj_smul {l u : ι → ℝ} {B c : ℝ} (hne : (boxSimplexSet l u B).Nonempty)
    (hc : 0 < c) (gHat : EuclideanSpace ℝ ι) :
    boxSimplexProj (fun i ↦ c * l i) (fun i ↦ c * u i) (c * B) (c • gHat) =
      c • boxSimplexProj l u B gHat := by
  let ⟨g₀, hg₀⟩ := hne
  have hne' : (boxSimplexSet (fun i ↦ c * l i) (fun i ↦ c * u i) (c * B)).Nonempty :=
    ⟨c • g₀, hg₀.smul hc.le⟩
  rw [boxSimplexProj_eq_hilbertProjection hne' (c • gHat)]; symm
  refine (GameTheory.eq_hilbertProjection_iff hne' (isComplete_boxSimplexSet _ _ _)
    (convex_boxSimplexSet _ _ _)).mpr ⟨(boxSimplexProj_mem hne gHat).smul hc.le, fun y hy ↦ ?_⟩
  have hy_inv : c⁻¹ • y ∈ boxSimplexSet l u B :=
    (isBoxSimplexFeasible_smul_iff hc).mp (by simpa [smul_inv_smul₀ hc.ne'] using hy)
  have hvi : inner ℝ (gHat - boxSimplexProj l u B gHat)
      (c⁻¹ • y - boxSimplexProj l u B gHat) ≤ 0 := by
    rw [boxSimplexProj_eq_hilbertProjection hne gHat]
    exact GameTheory.inner_hilbertProjection_le_zero hne (isComplete_boxSimplexSet l u B)
      (convex_boxSimplexSet l u B) gHat hy_inv
  rw [show c • gHat - c • boxSimplexProj l u B gHat = c • (gHat - boxSimplexProj l u B gHat)
      from (smul_sub c gHat _).symm,
    show y - c • boxSimplexProj l u B gHat = c • (c⁻¹ • y - boxSimplexProj l u B gHat) by
      rw [smul_sub, smul_inv_smul₀ hc.ne'],
    real_inner_smul_left, real_inner_smul_right,
    show c * (c * inner ℝ (gHat - boxSimplexProj l u B gHat)
      (c⁻¹ • y - boxSimplexProj l u B gHat)) = c ^ 2 * inner ℝ (gHat - boxSimplexProj l u B gHat)
        (c⁻¹ • y - boxSimplexProj l u B gHat) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hvi

end NonExpansivenessAndSymmetry

section Witnesses

private lemma fin3_vec_ne_zero {a b c : ℝ} (ha : a ≠ 0) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦
  ha (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)

/-- Strictly nonzero positive witness for `IsBoxSimplexFeasible` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isBoxSimplexFeasible_fin3 :
    ∃ (l u : Fin 3 → ℝ) (B : ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      g ≠ 0 ∧ IsBoxSimplexFeasible l u B g :=
  ⟨![1, 2, 3], ![5, 6, 7], 12, !₂[3, 4, 5], fin3_vec_ne_zero (by norm_num),
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩⟩

/-- Strictly nonzero negative witness for `IsBoxSimplexFeasible` violating the budget sum. -/
theorem exists_not_isBoxSimplexFeasible_fin3 :
    ∃ (l u : Fin 3 → ℝ) (B : ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      g ≠ 0 ∧ (∀ i, l i ≤ g i ∧ g i ≤ u i) ∧ ¬ IsBoxSimplexFeasible l u B g :=
  ⟨![1, 2, 3], ![5, 6, 7], 12, !₂[3, 4, 6], fin3_vec_ne_zero (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num, fun h ↦ by
      have hs := h.2; simp [Fin.sum_univ_three] at hs; norm_num at hs⟩

/-- Budget-sharpness infeasibility witness on `EuclideanSpace ℝ (Fin 3)` with `∀ i, l i ≤ u i`. -/
theorem not_exists_isBoxSimplexFeasible_fin3_budget :
    ∃ (l u : Fin 3 → ℝ) (B : ℝ), (∀ i, l i ≤ u i) ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin 3), IsBoxSimplexFeasible l u B g :=
  ⟨![1, 2, 3], ![5, 6, 7], 20, fun i ↦ by fin_cases i <;> norm_num, by
    rw [exists_isBoxSimplexFeasible_iff]; rintro ⟨_, _, hBu⟩
    simp [Fin.sum_univ_three] at hBu; norm_num at hBu⟩

/-- Strictly nonzero positive witness for `IsUniformBoxSimplexFeasible`. -/
theorem exists_isUniformBoxSimplexFeasible_fin3 :
    ∃ (gMin gMax B : ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      g ≠ 0 ∧ IsUniformBoxSimplexFeasible gMin gMax B g :=
  ⟨1, 5, 9, !₂[2, 3, 4], fin3_vec_ne_zero (by norm_num),
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩⟩

/-- Strictly nonzero negative witness for `IsUniformBoxSimplexFeasible` violating upper bound. -/
theorem exists_not_isUniformBoxSimplexFeasible_fin3 :
    ∃ (gMin gMax B : ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      g ≠ 0 ∧ ∑ i, g i = B ∧ ¬ IsUniformBoxSimplexFeasible gMin gMax B g :=
  ⟨1, 5, 9, !₂[1, 2, 6], fin3_vec_ne_zero (by norm_num),
    by simp [Fin.sum_univ_three]; norm_num, fun h ↦ by have h2 := (h.1 2).2; norm_num at h2⟩

/-- Concrete three-regime `Fin 3` projection witness simultaneously exercising lower clipping
(`i = 0`), interiority (`i = 1`), and upper clipping (`i = 2`). -/
theorem boxSimplexProj_fin3_witness :
    boxSimplexProj ![1, 2, 3] ![4, 6, 5] 10 !₂[0, 5, 9] = !₂[1, 4, 5] := by
  have hlu : ∀ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i ≤ ![4, 6, 5] i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hsum : waterFillSum ![1, 2, 3] ![4, 6, 5] !₂[0, 5, 9] 1 = 10 := by
    simp only [waterFillSum, Fin.sum_univ_three, waterFillVec_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  rw [← waterFillVec_eq_boxSimplexProj hlu hsum]
  ext i; fin_cases i <;> simp <;> norm_num

/-- Strictly nonzero positive witness for `IsBoxSimplexKKT` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isBoxSimplexKKT_fin3 :
    ∃ (l u : Fin 3 → ℝ) (B : ℝ) (gHat p : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (muLow muUpp : Fin 3 → ℝ), p ≠ 0 ∧ IsBoxSimplexKKT l u B gHat p lam muLow muUpp :=
  ⟨![1, 2, 3], ![4, 6, 5], 10, !₂[0, 5, 9], !₂[1, 4, 5], 1, ![2, 0, 0], ![0, 0, 3],
    fin3_vec_ne_zero (by norm_num), ⟨⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num⟩,
      fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩⟩

/-- Strictly nonzero negative witness for `IsBoxSimplexKKT` violating stationarity. -/
theorem exists_not_isBoxSimplexKKT_fin3 :
    ∃ (l u : Fin 3 → ℝ) (B : ℝ) (gHat p : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (muLow muUpp : Fin 3 → ℝ),
      p ≠ 0 ∧ IsBoxSimplexFeasible l u B p ∧ ¬ IsBoxSimplexKKT l u B gHat p lam muLow muUpp :=
  ⟨![1, 2, 3], ![4, 6, 5], 10, !₂[0, 5, 9], !₂[1, 4, 5], 1, ![1, 0, 0], ![0, 0, 3],
    fin3_vec_ne_zero (by norm_num), ⟨fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num⟩, fun h ↦ by have h0 := h.2.1 0; norm_num at h0⟩

end Witnesses

end BoxProjection

end
