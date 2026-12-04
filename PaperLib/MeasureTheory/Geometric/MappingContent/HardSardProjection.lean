module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.MeasureTheory.Geometric.MappingContent.HardSardMeasure
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Hard Sard Fiber-Counting Bounds and Projected Decomposition Reductions

This module establishes unconditional geometric measure theory estimates (proved purely under
standard Lean axioms) that reduce both David--Schul's direct Hard Sard decomposition (Theorem A)
and arbitrary-cover mapping-content comparability (Corollary E) to a projected Hard Sard
decomposition into Euclidean projections $\pi_i \colon Y \to \mathbb{R}^n$:

1. **Monotonicity and fiber-injective lifting of Hard Sard sets**
   (`PaperLib.MeasureTheory.IsHardSardPairWith.mono`,
   `PaperLib.MeasureTheory.IsHardSardSetWith.mono`,
   `PaperLib.MeasureTheory.IsHardSardPairWith.of_comp_lipschitzWith_one_injOn`,
   `PaperLib.MeasureTheory.IsHardSardSetWith.of_comp_lipschitzWith_one_injOn`): subsets preserve
   Hard Sard pairs, and a $C$-Hard Sard set for $\pi \circ f$ lifts to a $C$-Hard Sard set for
   $f$ whenever $f$ is $1$-Lipschitz on $[0, 1]^{n+m}$, $\pi$ is globally $1$-Lipschitz, and
   $\pi$ is injective on $f(E)$.
2. **Arbitrary-cover Hard Sard measure bounds**
   (`PaperLib.MeasureTheory.hausdorffContent_le_hausdorffMeasure`,
   `PaperLib.MeasureTheory.hausdorffContent_inter_le_of_hardSardPair`,
   `PaperLib.MeasureTheory.hausdorffMeasure_le_mul_hausdorffContent_image_of_hardSard`,
   `PaperLib.MeasureTheory.hausdorffMeasure_le_mul_arbMappingContent_of_hardSard`): for $n \ge 1$
   and $C \ge 1$, every $C$-Hard Sard set $E$ of a $1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$
   satisfies $\mathcal{H}^{n+m}(E) \le C_1\,\mathcal{H}^n_\infty(f(E))$ and
   $\mathcal{H}^{n+m}(E) \le C_2\,\hat{\mathcal{H}}^{n,m}_\infty(f, E)$.
3. **Elementary $n$-dimensional Eilenberg fiber-counting inequality**
   (`PaperLib.MeasureTheory.hausdorffMeasure_fiber_encard_gt_le`): for $n \ge 1$, any
   $1$-Lipschitz map $\pi \colon Y \to \mathbb{R}^n$, any subset $S \subseteq Y$, and any
   $K \in \mathbb{N}$,
   $(K + 1)\,\mathcal{H}^n(\{z \in \mathbb{R}^n : \#(S \cap \pi^{-1}\{z\}) > K\}) \le
   2^n\,\mathcal{H}^n(S)$.
4. **Unconditional projected-to-direct and arbitrary-cover reductions**
   (`PaperLib.MeasureTheory.hardSard_decomposition_of_projected`,
   `PaperLib.MeasureTheory.arbMappingContent_pos_of_projected_decomposition`): upgrade any
   projected Hard Sard decomposition with remainder $< \gamma/2$ (resp. $< \delta/2$) to a direct
   Hard Sard decomposition (under $\mathcal{H}^n(f([0, 1]^{n+m})) \le 1$) and to a quantitative
   lower bound on $\hat{\mathcal{H}}^{n,m}_\infty(f, A)$.

## Main results

- `PaperLib.MeasureTheory.IsHardSardPairWith.mono`,
  `PaperLib.MeasureTheory.IsHardSardSetWith.mono`,
  `PaperLib.MeasureTheory.IsHardSardPairWith.of_comp_lipschitzWith_one_injOn`,
  `PaperLib.MeasureTheory.IsHardSardSetWith.of_comp_lipschitzWith_one_injOn`.
- `PaperLib.MeasureTheory.hausdorffContent_le_hausdorffMeasure`,
  `PaperLib.MeasureTheory.hausdorffContent_inter_le_of_hardSardPair`,
  `PaperLib.MeasureTheory.hausdorffMeasure_le_mul_hausdorffContent_image_of_hardSard`,
  `PaperLib.MeasureTheory.hausdorffMeasure_le_mul_arbMappingContent_of_hardSard`.
- `PaperLib.MeasureTheory.hausdorffMeasure_fiber_encard_gt_le`.
- `PaperLib.MeasureTheory.hardSard_decomposition_of_projected`,
  `PaperLib.MeasureTheory.arbMappingContent_pos_of_projected_decomposition`.

## References

- G. C. David and R. Schul, *Quantitative decompositions of Lipschitz mappings into metric
  spaces*, *Trans. Amer. Math. Soc.* **376** (2023), `doi:10.1090/tran/8930`.
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-62010-2` (§2.10.25).
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, ISBN `0-521-46576-1`,
  `doi:10.1017/CBO9780511623813` (Theorem 7.7).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Part 1: Monotonicity and Fiber-Injective Lifting of Hard Sard Sets -/

section HardSardOperations

/-- Restricting a `C`-Hard Sard pair `(E, g)` to a subset `E' ⊆ E` preserves `IsHardSardPairWith`.
-/
theorem IsHardSardPairWith.mono {n m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {C : ℝ≥0}
    {E E' : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m f C E g) (hsub : E' ⊆ E) :
    IsHardSardPairWith n m f C E' g := by
  rcases hp with ⟨hEc, hg, hgsym, hfib, hlip, hanti⟩
  have himg : g '' E' ⊆ g '' E := image_mono hsub
  refine ⟨hsub.trans hEc, hg, hgsym, fun p hp' q hq' ↦ hfib p (himg hp') q (himg hq'),
    hlip.mono himg, ?_⟩
  refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
  exact hanti.le_mul_dist ⟨p.1, himg p.2⟩ ⟨q.1, himg q.2⟩

/-- Restricting a `C`-Hard Sard set `E` to a subset `E' ⊆ E` preserves `IsHardSardSetWith`. -/
theorem IsHardSardSetWith.mono {n m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {C : ℝ≥0}
    {E E' : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hs : IsHardSardSetWith n m f C E) (hsub : E' ⊆ E) :
    IsHardSardSetWith n m f C E' :=
  let ⟨g, hp⟩ := hs
  ⟨g, hp.mono hsub⟩

/-- If `f` is `1`-Lipschitz on `[0, 1]^{n+m}`, `π` is globally `1`-Lipschitz, `(E, g)` is a
`C`-Hard Sard pair (`1 ≤ C`) for `π ∘ f`, and `π` is injective on `f '' E`, then `(E, g)` is a
`C`-Hard Sard pair for `f`. -/
theorem IsHardSardPairWith.of_comp_lipschitzWith_one_injOn {n m : ℕ} {Y Z : Type*}
    [MetricSpace Y] [MetricSpace Z] {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {π : Y → Z}
    {C : ℝ≥0} (hC : 1 ≤ C) (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    (hπ : LipschitzWith 1 π) {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m (π ∘ f) C E g)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, π (f x) = π (f y) → f x = f y) :
    IsHardSardPairWith n m f C E g := by
  rcases hp with ⟨hEc, hg, hgsym, hfib, _, hanti⟩
  refine ⟨hEc, hg, hgsym, ?_, ?_, ?_⟩
  · intro p hpE q hqE
    constructor
    · intro hfeq
      exact (hfib p hpE q hqE).mp (congrArg π hfeq)
    · intro hsl
      have hπeq : π (f (g.symm p)) = π (f (g.symm q)) := (hfib p hpE q hqE).mpr hsl
      rcases hpE with ⟨x, hxE, rfl⟩
      rcases hqE with ⟨y, hyE, rfl⟩
      simp only [Homeomorph.symm_apply_apply] at hπeq ⊢
      exact hinj x hxE y hyE hπeq
  · refine LipschitzOnWith.of_dist_le_mul fun p hpE q hqE ↦ ?_
    rw [Prod.dist_eq]
    have hp' : g.symm p ∈ closedUnitCube (n + m) := by
      rcases hpE with ⟨x, hxE, rfl⟩
      simpa using hEc hxE
    have hq' : g.symm q ∈ closedUnitCube (n + m) := by
      rcases hqE with ⟨y, hyE, rfl⟩
      simpa using hEc hyE
    have h1 : dist (f (g.symm p)) (f (g.symm q)) ≤ (C : ℝ) * dist p q := by
      have hf_d : dist (f (g.symm p)) (f (g.symm q)) ≤ dist (g.symm p) (g.symm q) := by
        simpa using hf.dist_le_mul (g.symm p) hp' (g.symm q) hq'
      exact hf_d.trans (hgsym.dist_le_mul p q)
    have h2 : dist (splitRight n m p) (splitRight n m q) ≤ (C : ℝ) * dist p q := by
      have hsr : dist (splitRight n m p) (splitRight n m q) ≤ dist p q := by
        simpa using (lipschitzWith_splitRight n m).dist_le_mul p q
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      exact hsr.trans (by nlinarith [dist_nonneg (x := p) (y := q)])
    exact max_le h1 h2
  · refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
    have hbase := hanti.le_mul_dist p q
    change dist p.1 q.1 ≤ (C : ℝ) *
      dist ((π ∘ f) (g.symm p.1), splitRight n m p.1)
        ((π ∘ f) (g.symm q.1), splitRight n m q.1) at hbase
    change dist p.1 q.1 ≤ (C : ℝ) *
      dist (f (g.symm p.1), splitRight n m p.1) (f (g.symm q.1), splitRight n m q.1)
    rw [Prod.dist_eq] at hbase ⊢
    have hπd : dist (π (f (g.symm p.1))) (π (f (g.symm q.1))) ≤
        dist (f (g.symm p.1)) (f (g.symm q.1)) := by
      simpa using hπ.dist_le_mul (f (g.symm p.1)) (f (g.symm q.1))
    exact hbase.trans (mul_le_mul_of_nonneg_left (max_le_max_right _ hπd) CLip_nonneg)
  where
    CLip_nonneg : (0 : ℝ) ≤ (C : ℝ) := C.coe_nonneg

/-- Set-level form of `IsHardSardPairWith.of_comp_lipschitzWith_one_injOn`. -/
theorem IsHardSardSetWith.of_comp_lipschitzWith_one_injOn {n m : ℕ} {Y Z : Type*}
    [MetricSpace Y] [MetricSpace Z] {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {π : Y → Z}
    {C : ℝ≥0} (hC : 1 ≤ C) (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    (hπ : LipschitzWith 1 π) {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hs : IsHardSardSetWith n m (π ∘ f) C E)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, π (f x) = π (f y) → f x = f y) :
    IsHardSardSetWith n m f C E :=
  let ⟨g, hp⟩ := hs
  ⟨g, hp.of_comp_lipschitzWith_one_injOn hC hf hπ hinj⟩

end HardSardOperations

/-! ### Part 2: Arbitrary-Cover Hard Sard Measure Bounds -/

section ArbitraryCoverHardSard

universe u

private lemma hardSard_dist_le' {n m : ℕ} {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {CLip : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m f CLip E g) {x y : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ E) (hy : y ∈ E) :
    dist x y ≤ (CLip : ℝ) ^ 2 *
      max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
  rcases hp with ⟨_, _, hgsym, _, _, hanti⟩
  let p : g '' E := ⟨g x, mem_image_of_mem g hx⟩
  let q : g '' E := ⟨g y, mem_image_of_mem g hy⟩
  have h1 : dist x y ≤ (CLip : ℝ) * dist p.1 q.1 := by
    simpa [p, q] using hgsym.dist_le_mul (g x) (g y)
  have h2 : dist p.1 q.1 ≤ (CLip : ℝ) *
      max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
    simpa [Subtype.dist_eq, Prod.dist_eq, p, q] using hanti.le_mul_dist p q
  calc dist x y
      ≤ (CLip : ℝ) * ((CLip : ℝ) *
          max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y)))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 CLip.coe_nonneg)
    _ = (CLip : ℝ) ^ 2 *
          max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
        ring

private lemma hausdorffContent_empty_eq' {X : Type*} [EMetricSpace X] (s : ℝ) :
    hausdorffContent s (∅ : Set X) = 0 :=
  le_antisymm ((iInf₂_le (fun _ : ℕ ↦ (∅ : Set X)) (by simp)).trans (by simp)) zero_le

/-- Hausdorff content is bounded above by Hausdorff measure for every subset of a metric space. -/
theorem hausdorffContent_le_hausdorffMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (d : ℝ) (T : Set Y) :
    hausdorffContent d T ≤ μH[d] T := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
  refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun _ ↦ ?_
  rw [hausdorffContent_def]
  exact iInf₂_le t ht

/-- Arbitrary-subset Hard Sard covering inequality: for `n ≥ 1`, `CLip ≥ 1`, a `1`-Lipschitz map
`f` on `[0, 1]^{n+m}`, a `CLip`-Hard Sard pair `(E, g)` for `f`, and any `S ⊆ [0, 1]^{n+m}`,
`hausdorffContent (n + m) (E ∩ S) ≤ B₀(n, m, CLip) * hausdorffContent n (f '' (E ∩ S)) *
(ediam S) ^ m`. -/
theorem hausdorffContent_inter_le_of_hardSardPair {n m : ℕ} (hn : 1 ≤ n)
    {CLip : ℝ≥0} (hC : 1 ≤ CLip) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m f CLip E g)
    {S : Set (EuclideanSpace ℝ (Fin (n + m)))} (hS : S ⊆ closedUnitCube (n + m)) :
    hausdorffContent ((n + m : ℕ) : ℝ) (E ∩ S) ≤
      ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m *
        ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m)) *
        (hausdorffContent n (f '' (E ∩ S)) * (ediam S) ^ m) := by
  classical
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd1)
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  let B₀ : ℝ := (4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m)
  have hB₀_pos : 0 < B₀ := by positivity
  rcases (E ∩ S).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀E, hx₀S⟩
  · rw [hemp, hausdorffContent_empty_eq']
    exact zero_le
  have hS_diam_le : ediam S ≤ ENNReal.ofReal (Real.sqrt d) := by
    have hcube := UnitDyadicCube.ediam_closedSet_le (UnitDyadicCube.root d)
    rw [UnitDyadicCube.closedSet_root, UnitDyadicCube.side_root, mul_one] at hcube
    exact (ediam_mono hS).trans hcube
  have hS_fin : ediam S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_diam_le
  by_cases hS_zero : ediam S = 0
  · have hES_zero : ediam (E ∩ S) = 0 :=
      le_antisymm ((ediam_mono inter_subset_right).trans hS_zero.le) zero_le
    have hcov0 : E ∩ S ⊆ ⋃ _i ∈ ({0} : Finset ℕ), E ∩ S := fun _ hx ↦ by simp [hx]
    have hle := hausdorffContent_le_sum_finset (d : ℝ) (I := ({0} : Finset ℕ))
      (U := fun _ ↦ E ∩ S) hcov0
    have hzero : hausdorffContent (d : ℝ) (E ∩ S) = 0 := by
      refine nonpos_iff_eq_zero.mp (hle.trans ?_)
      simp only [Finset.sum_singleton]
      exact iSup_le fun _ ↦ by rw [hES_zero, ENNReal.zero_rpow_of_pos hd_pos]
    rw [hzero]
    exact zero_le
  let R : ℝ := (ediam S).toReal
  have hR_pos : 0 < R := ENNReal.toReal_pos hS_zero hS_fin
  have hR_eq : ENNReal.ofReal R = ediam S := ENNReal.ofReal_toReal hS_fin
  have hB₀_ne0 : ENNReal.ofReal B₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hB₀_pos).ne'
  have hRm_top : (ENNReal.ofReal R) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hRm_ne0 : (ENNReal.ofReal R) ^ m ≠ 0 :=
    pow_ne_zero m (ENNReal.ofReal_pos.mpr hR_pos).ne'
  let factor : ℝ≥0∞ := (ENNReal.ofReal R) ^ m * ENNReal.ofReal B₀
  have hrhs_eq : ENNReal.ofReal B₀ * (hausdorffContent n (f '' (E ∩ S)) * (ediam S) ^ m) =
      factor * hausdorffContent n (f '' (E ∩ S)) := by
    rw [← hR_eq]; dsimp only [factor]; ac_rfl
  rw [hrhs_eq]
  have hf_ne0 : factor ≠ 0 := mul_ne_zero hRm_ne0 hB₀_ne0
  have hf_top : factor ≠ ⊤ := ENNReal.mul_ne_top hRm_top ENNReal.ofReal_ne_top
  rw [hausdorffContent_def (n : ℝ), ENNReal.mul_iInf_of_ne hf_ne0 hf_top]
  refine le_iInf fun U ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hf_ne0 hf_top]
  refine le_iInf fun hU_cov ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε' : ℝ≥0∞ := (ε : ℝ≥0∞) / factor
  have hε'_ne0 : ε' ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hf_top).ne'
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable hε'_ne0 ℕ
  let V : ℕ → Set Y := fun j ↦ U j ∩ f '' (E ∩ S)
  let y₀ : EuclideanSpace ℝ (Fin m) := splitRight n m (g x₀)
  have hcoord_shift : ∀ x ∈ E ∩ S, ∀ i : Fin m,
      0 ≤ splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R ∧
      splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R ≤ 2 * (CLip : ℝ) * R := by
    intro x ⟨_, hxS⟩ i
    have hdist_x : dist x x₀ ≤ R := by
      have hed : edist x x₀ ≤ ENNReal.ofReal R := hR_eq.symm ▸ edist_le_ediam_of_mem hxS hx₀S
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff hR_pos.le).mp hed
    have hdist_sr : dist (splitRight n m (g x)) y₀ ≤ (CLip : ℝ) * R := by
      have h1 : dist (splitRight n m (g x)) y₀ ≤ dist (g x) (g x₀) := by
        simpa [y₀] using (lipschitzWith_splitRight n m).dist_le_mul (g x) (g x₀)
      exact h1.trans ((hp.2.1.dist_le_mul x x₀).trans
        (mul_le_mul_of_nonneg_left hdist_x CLip.coe_nonneg))
    have hcoord : |splitRight n m (g x) i - y₀ i| ≤ (CLip : ℝ) * R := by
      have hc := PiLp.norm_apply_le (splitRight n m (g x) - y₀) i
      have hle : |splitRight n m (g x) i - y₀ i| ≤ dist (splitRight n m (g x)) y₀ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using hc
      exact hle.trans hdist_sr
    have habs := abs_le.mp hcoord
    exact ⟨by linarith, by linarith⟩
  have hpiece : ∀ j : ℕ,
      hausdorffContent (d : ℝ) {x ∈ E ∩ S | f x ∈ V j} ≤
        factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) := by
    intro j
    rcases (V j).eq_empty_or_nonempty with hVj_emp | hVj_ne
    · have hemp_j : {x ∈ E ∩ S | f x ∈ V j} = ∅ := by ext x; simp [hVj_emp]
      rw [hemp_j, hausdorffContent_empty_eq']
      exact zero_le
    have hUj_ne : (U j).Nonempty := hVj_ne.mono inter_subset_left
    have hVj_diam : ediam (V j) ≤ ENNReal.ofReal R := by
      have hfES : ediam (f '' (E ∩ S)) ≤ ediam S := by
        refine ediam_le ?_
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (hf (hS ha.2) (hS hb.2)).trans (by simpa using edist_le_ediam_of_mem ha.2 hb.2)
      exact (ediam_mono inter_subset_right).trans (hfES.trans hR_eq.symm.le)
    have hVj_fin : ediam (V j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVj_diam
    let D_j : ℝ := (ediam (V j)).toReal
    have hDj_nn : 0 ≤ D_j := ENNReal.toReal_nonneg
    have hDj_le : D_j ≤ R := by
      have h1 := hVj_diam
      rw [← ENNReal.ofReal_toReal hVj_fin] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hR_pos.le).mp h1
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ (D_j + δ) ^ n ≤ D_j ^ n + (η j : ℝ) := by
      have hcont : Continuous (fun t : ℝ ↦ (D_j + t) ^ n) :=
        (continuous_const.add continuous_id).pow n
      have hlim := hcont.tendsto 0
      rw [add_zero] at hlim
      have hlt : D_j ^ n < D_j ^ n + (η j : ℝ) :=
        lt_add_of_pos_right _ (NNReal.coe_pos.mpr (hη_pos j))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.1 hlim).2 _ hlt)
      let δ : ℝ := min (ρ / 2) R
      have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) hR_pos
      refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
      have hdist : dist δ 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
      exact (hρ hdist).le
    obtain ⟨δ_j, hδ_pos, hδ_le, hδ_pow⟩ := hδ_ex
    let r_j : ℝ := D_j + δ_j
    have hr_pos : 0 < r_j := by positivity
    let K_j : ℕ := ⌊2 * (CLip : ℝ) * R / r_j⌋₊ + 1
    have hKj_le : (K_j : ℝ) ≤ 4 * (CLip : ℝ) * R / r_j := by
      have ht_ge1 : 1 ≤ 2 * (CLip : ℝ) * R / r_j := by
        rw [one_le_div hr_pos]
        have hr_le : r_j ≤ 2 * R := by dsimp [r_j]; linarith
        nlinarith [hR_pos, hC_ge1]
      have hfl : (⌊2 * (CLip : ℝ) * R / r_j⌋₊ : ℝ) ≤ 2 * (CLip : ℝ) * R / r_j :=
        Nat.floor_le (by positivity)
      have htwo : 4 * (CLip : ℝ) * R / r_j = 2 * (2 * (CLip : ℝ) * R / r_j) := by ring
      dsimp only [K_j]
      push_cast
      linarith
    let piece : (Fin m → Fin K_j) → Set (EuclideanSpace ℝ (Fin d)) := fun α ↦
      {x ∈ E ∩ S | f x ∈ V j ∧ ∀ i : Fin m,
        ⌊(splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R) / r_j⌋₊ = (α i : ℕ)}
    have hcov_j : {x ∈ E ∩ S | f x ∈ V j} ⊆
        ⋃ α ∈ (Finset.univ : Finset (Fin m → Fin K_j)), piece α := by
      intro x ⟨hxES, hfx⟩
      let α : Fin m → Fin K_j := fun i ↦
        ⟨⌊(splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R) / r_j⌋₊, by
          have hbd := (hcoord_shift x hxES i).2
          have hdiv : (splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R) / r_j ≤
              2 * (CLip : ℝ) * R / r_j :=
            div_le_div_of_nonneg_right hbd hr_pos.le
          exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
      exact mem_iUnion₂.mpr ⟨α, Finset.mem_univ α, hxES, hfx, fun _ ↦ rfl⟩
    have hdiam_piece : ∀ α : Fin m → Fin K_j,
        ediam (piece α) ≤ ENNReal.ofReal ((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) := by
      intro α
      refine Metric.ediam_le_of_forall_dist_le fun x ⟨hxES, hfxV, hαx⟩ y ⟨hyES, hfyV, hαy⟩ ↦ ?_
      have hdf : dist (f x) (f y) ≤ r_j := by
        have hed : edist (f x) (f y) ≤ ENNReal.ofReal D_j := by
          rw [ENNReal.ofReal_toReal hVj_fin]
          exact edist_le_ediam_of_mem hfxV hfyV
        rw [edist_dist] at hed
        exact ((ENNReal.ofReal_le_ofReal_iff hDj_nn).mp hed).trans (by dsimp [r_j]; linarith)
      have hdsr : dist (splitRight n m (g x)) (splitRight n m (g y)) ≤ Real.sqrt d * r_j := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2 ≤
            (d : ℝ) * r_j ^ 2 := by
          calc ∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2
              ≤ ∑ _i : Fin m, r_j ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.dist_eq]
                set ux := (splitRight n m (g x) i - y₀ i + (CLip : ℝ) * R) / r_j
                set uy := (splitRight n m (g y) i - y₀ i + (CLip : ℝ) * R) / r_j
                have hux0 : 0 ≤ ux := div_nonneg (hcoord_shift x hxES i).1 hr_pos.le
                have huy0 : 0 ≤ uy := div_nonneg (hcoord_shift y hyES i).1 hr_pos.le
                have hflx1 := Nat.floor_le hux0
                have hflx2 := Nat.lt_floor_add_one ux
                have hfly1 := Nat.floor_le huy0
                have hfly2 := Nat.lt_floor_add_one uy
                have heq_fl : (⌊ux⌋₊ : ℝ) = (⌊uy⌋₊ : ℝ) := by
                  exact_mod_cast (hαx i).trans (hαy i).symm
                have habs_u : |ux - uy| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                have hdiff_eq : splitRight n m (g x) i - splitRight n m (g y) i =
                    (ux - uy) * r_j := by
                  dsimp only [ux, uy]; field_simp [hr_pos.ne']; ring
                have habs_sr : |splitRight n m (g x) i - splitRight n m (g y) i| ≤ r_j := by
                  rw [hdiff_eq, abs_mul, abs_of_pos hr_pos]; nlinarith
                exact sq_le_sq' (by linarith [abs_nonneg (splitRight n m (g x) i -
                  splitRight n m (g y) i)]) habs_sr
            _ = (m : ℝ) * r_j ^ 2 := by simp
            _ ≤ (d : ℝ) * r_j ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ d by omega)) (sq_nonneg _)
        calc Real.sqrt (∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2)
            ≤ Real.sqrt ((d : ℝ) * r_j ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt d * r_j := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr_pos.le]
      have hmax : max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) ≤
          Real.sqrt d * r_j :=
        max_le (hdf.trans (by nlinarith [hsqrt_ge1, hr_pos])) hdsr
      calc dist x y
          ≤ (CLip : ℝ) ^ 2 *
              max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) :=
            hardSard_dist_le' hp hxES.1 hyES.1
        _ ≤ (CLip : ℝ) ^ 2 * (Real.sqrt d * r_j) :=
            mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
        _ = (CLip : ℝ) ^ 2 * Real.sqrt d * r_j := by ring
    have hsum_fin := hausdorffContent_le_sum_finset (d : ℝ)
      (I := (Finset.univ : Finset (Fin m → Fin K_j))) (U := piece) hcov_j
    have hterm_le : ∀ α : Fin m → Fin K_j,
        (⨆ _ : (piece α).Nonempty, ediam (piece α) ^ (d : ℝ)) ≤
          ENNReal.ofReal (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) := fun α ↦
      iSup_le fun _ ↦ by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
        exact pow_le_pow_left' (hdiam_piece α) d
    have hreal_alg : ((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) ≤
        R ^ m * B₀ * r_j ^ n := by
      have hKm : (K_j : ℝ) ^ m ≤ (4 * (CLip : ℝ) * R / r_j) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg K_j) hKj_le m
      calc ((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d)
          ≤ (4 * (CLip : ℝ) * R / r_j) ^ m *
              (((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d * r_j ^ d) := by
            rw [mul_pow ((CLip : ℝ) ^ 2 * Real.sqrt d) r_j d]
            exact mul_le_mul_of_nonneg_right hKm (by positivity)
        _ = R ^ m * B₀ * (r_j ^ (n + m) / r_j ^ m) := by
            dsimp only [B₀, d]
            rw [div_pow, mul_pow (4 * (CLip : ℝ)) R m]
            ring
        _ = R ^ m * B₀ * r_j ^ n := by
            rw [pow_add r_j n m, mul_div_cancel_right₀ _ (pow_ne_zero m hr_pos.ne')]
    have hrn_le : ENNReal.ofReal (r_j ^ n) ≤
        (⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j := by
      calc ENNReal.ofReal (r_j ^ n)
          ≤ ENNReal.ofReal (D_j ^ n + (η j : ℝ)) := ENNReal.ofReal_le_ofReal hδ_pow
        _ = ENNReal.ofReal (D_j ^ n) + η j := by
            rw [ENNReal.ofReal_add (pow_nonneg hDj_nn n) (NNReal.coe_nonneg _),
              ENNReal.ofReal_coe_nnreal]
        _ = ediam (V j) ^ (n : ℝ) + η j := by
            rw [ENNReal.ofReal_pow hDj_nn, ENNReal.ofReal_toReal hVj_fin, ENNReal.rpow_natCast]
        _ ≤ (⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j := by
            rw [iSup_pos hUj_ne]
            exact add_le_add_left
              (ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) (Nat.cast_nonneg n)) _
    calc hausdorffContent (d : ℝ) {x ∈ E ∩ S | f x ∈ V j}
        ≤ ∑ α : Fin m → Fin K_j,
            ⨆ _ : (piece α).Nonempty, ediam (piece α) ^ (d : ℝ) := hsum_fin
      _ ≤ ∑ _α : Fin m → Fin K_j,
            ENNReal.ofReal (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) :=
          Finset.sum_le_sum fun α _ ↦ hterm_le α
      _ = ENNReal.ofReal (((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ ≤ ENNReal.ofReal (R ^ m * B₀ * r_j ^ n) := ENNReal.ofReal_le_ofReal hreal_alg
      _ = factor * ENNReal.ofReal (r_j ^ n) := by
          dsimp only [factor]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hR_pos.le]
      _ ≤ factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
          mul_le_mul_of_nonneg_left hrn_le zero_le
  have hcov_all : E ∩ S ⊆ ⋃ j, {x ∈ E ∩ S | f x ∈ V j} := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU_cov ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, hx, hj, ⟨x, hx, rfl⟩⟩
  calc hausdorffContent (d : ℝ) (E ∩ S)
      ≤ hausdorffContent (d : ℝ) (⋃ j, {x ∈ E ∩ S | f x ∈ V j}) :=
        hausdorffContent_mono (d : ℝ) hcov_all
    _ ≤ ∑' j, hausdorffContent (d : ℝ) {x ∈ E ∩ S | f x ∈ V j} :=
        hausdorffContent_iUnion_le (d : ℝ) _
    _ ≤ ∑' j, factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
        tsum_le_tsum hpiece
    _ = factor * ∑' j, ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
        ENNReal.tsum_mul_left
    _ = factor * ((∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ∑' j, (η j : ℝ≥0∞)) := by
        rw [tsum_add]
    _ ≤ factor * ((∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ε') :=
        mul_le_mul_of_nonneg_left (add_le_add_right hη_sum.le _) zero_le
    _ = factor * (∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ε := by
        rw [mul_add, ENNReal.mul_div_cancel hf_ne0 hf_top]

/-- On a `CLip`-Hard Sard set `E` for a `1`-Lipschitz map `f` (`n ≥ 1`, `1 ≤ CLip`), the
`(n + m)`-dimensional Hausdorff measure of `E` is controlled by the `n`-dimensional Hausdorff
content of `f '' E`. -/
theorem hausdorffMeasure_le_mul_hausdorffContent_image_of_hardSard {n m : ℕ} (hn : 1 ≤ n)
    {CLip : ℝ≥0} (hC : 1 ≤ CLip) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hs : IsHardSardSetWith n m f CLip E) :
    μH[((n + m : ℕ) : ℝ)] E ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + m) *
        ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m)) *
        (Real.sqrt (n + m : ℕ)) ^ m) * hausdorffContent n (f '' E) := by
  obtain ⟨g, hp⟩ := hs
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  have hinter : E ∩ closedUnitCube d = E := inter_eq_self_of_subset_left hp.1
  have hcube_diam : ediam (closedUnitCube d) ≤ ENNReal.ofReal (Real.sqrt d) := by
    have h := UnitDyadicCube.ediam_closedSet_le (UnitDyadicCube.root d)
    simpa [UnitDyadicCube.closedSet_root, UnitDyadicCube.side_root] using h
  have h1 := hausdorffMeasure_le_two_pow_mul_hausdorffContent hd1 E
  have h2 := hausdorffContent_inter_le_of_hardSardPair hn hC hf hp
    (Subset.rfl : closedUnitCube d ⊆ _)
  rw [hinter] at h2
  calc μH[(d : ℝ)] E
      ≤ (2 : ℝ≥0∞) ^ d * hausdorffContent (d : ℝ) E := h1
    _ ≤ (2 : ℝ≥0∞) ^ d *
          (ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
            (hausdorffContent n (f '' E) * (ediam (closedUnitCube d)) ^ m)) :=
        mul_le_mul_of_nonneg_left h2 zero_le
    _ ≤ (2 : ℝ≥0∞) ^ d *
          (ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
            (hausdorffContent n (f '' E) * (ENNReal.ofReal (Real.sqrt d)) ^ m)) := by
        gcongr
    _ = ((2 : ℝ≥0∞) ^ d *
          ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
          (ENNReal.ofReal (Real.sqrt d)) ^ m) * hausdorffContent n (f '' E) := by
        ac_rfl
    _ = ENNReal.ofReal ((2 : ℝ) ^ d *
          ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
          (Real.sqrt d) ^ m) * hausdorffContent n (f '' E) := by
        congr 1
        rw [ENNReal.ofReal_mul (by positivity :
            (0 : ℝ) ≤ (2 : ℝ) ^ d * ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

/-- On a `CLip`-Hard Sard set `E` for a `1`-Lipschitz map `f` (`n ≥ 1`, `1 ≤ CLip`), the
`(n + m)`-dimensional Hausdorff measure of `E` is bounded above by a constant multiple of the
arbitrary-cover mapping content `arbMappingContent n m f E`. -/
theorem hausdorffMeasure_le_mul_arbMappingContent_of_hardSard {n m : ℕ} (hn : 1 ≤ n)
    {CLip : ℝ≥0} (hC : 1 ≤ CLip) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hs : IsHardSardSetWith n m f CLip E) :
    μH[((n + m : ℕ) : ℝ)] E ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + m) *
        ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m))) *
        arbMappingContent n m f E := by
  obtain ⟨g, hp⟩ := hs
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  let c : ℝ := (2 : ℝ) ^ d * ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d)
  have hc_pos : 0 < c := by positivity
  have hc_zero : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [arbMappingContent_def, ENNReal.mul_iInf_of_ne hc_zero hc_top]
  refine le_iInf fun S ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc_zero hc_top]
  refine le_iInf fun hS_sub ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc_zero hc_top]
  refine le_iInf fun hcov ↦ ?_
  have hE_cov : E ⊆ ⋃ i, E ∩ S i := fun x hxE ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hxE)
    exact mem_iUnion.mpr ⟨i, hxE, hi⟩
  calc μH[(d : ℝ)] E
      ≤ μH[(d : ℝ)] (⋃ i, E ∩ S i) := measure_mono hE_cov
    _ ≤ ∑' i, μH[(d : ℝ)] (E ∩ S i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal c * (hausdorffContent n (f '' S i) * (ediam (S i)) ^ m) := by
        refine tsum_le_tsum fun i ↦ ?_
        have h1 := hausdorffMeasure_le_two_pow_mul_hausdorffContent hd1 (E ∩ S i)
        have h2 := hausdorffContent_inter_le_of_hardSardPair hn hC hf hp (hS_sub i)
        have hmono : hausdorffContent n (f '' (E ∩ S i)) ≤ hausdorffContent n (f '' S i) :=
          hausdorffContent_mono (n : ℝ) (image_mono inter_subset_right)
        calc μH[(d : ℝ)] (E ∩ S i)
            ≤ (2 : ℝ≥0∞) ^ d * hausdorffContent (d : ℝ) (E ∩ S i) := h1
          _ ≤ (2 : ℝ≥0∞) ^ d *
                (ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
                  (hausdorffContent n (f '' (E ∩ S i)) * (ediam (S i)) ^ m)) :=
              mul_le_mul_of_nonneg_left h2 zero_le
          _ ≤ (2 : ℝ≥0∞) ^ d *
                (ENNReal.ofReal ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
                  (hausdorffContent n (f '' S i) * (ediam (S i)) ^ m)) := by
              gcongr
          _ = ENNReal.ofReal c * (hausdorffContent n (f '' S i) * (ediam (S i)) ^ m) := by
              rw [← mul_assoc]
              congr 1
              dsimp only [c]
              rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal c * ∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m :=
        ENNReal.tsum_mul_left

end ArbitraryCoverHardSard

/-! ### Part 3: Elementary $n$-Dimensional Eilenberg Fiber-Counting Inequality -/

section EilenbergFiberCounting

private lemma hausdorffMeasure_le_two_pow_mul_ediam' {d : ℕ} (hd : 1 ≤ d)
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    μH[(d : ℝ)] T ≤ (2 : ℝ≥0∞) ^ d * (⨆ _ : T.Nonempty, ediam T ^ (d : ℝ)) := by
  have h1 := hausdorffMeasure_le_two_pow_mul_hausdorffContent hd T
  have hcov : T ⊆ ⋃ _i ∈ ({0} : Finset ℕ), T := fun _ hx ↦ by simp [hx]
  have h2 := hausdorffContent_le_sum_finset (d : ℝ) (I := ({0} : Finset ℕ)) (U := fun _ ↦ T) hcov
  simp only [Finset.sum_singleton] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)

/-- **Elementary $n$-Dimensional Eilenberg Fiber-Counting Inequality** (Federer §2.10.25,
Mattila Theorem 7.7): for `n ≥ 1`, any `1`-Lipschitz map `π : Y → EuclideanSpace ℝ (Fin n)`,
any subset `S ⊆ Y`, and any `K : ℕ`, the set of targets `z ∈ ℝ^n` whose fiber in `S` has
cardinality strictly exceeding `K` satisfies
`(K + 1) * μH[n] {z | K < (S ∩ π ⁻¹' {z}).encard} ≤ 2 ^ n * μH[n] S`. -/
theorem hausdorffMeasure_fiber_encard_gt_le {n : ℕ} (hn : 1 ≤ n) {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {π : Y → EuclideanSpace ℝ (Fin n)}
    (hπ : LipschitzWith 1 π) (S : Set Y) (K : ℕ) :
    ((K + 1 : ℕ) : ℝ≥0∞) *
        μH[(n : ℝ)] {z : EuclideanSpace ℝ (Fin n) | (K : ℕ∞) < (S ∩ π ⁻¹' {z}).encard} ≤
      (2 : ℝ≥0∞) ^ n * μH[(n : ℝ)] S := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | (K : ℕ∞) < (S ∩ π ⁻¹' {z}).encard}
  let Br : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦
    {z | ∃ y : Fin (K + 1) → Y, (∀ a, y a ∈ S ∧ π (y a) = z) ∧
      ∀ a b, a ≠ b → ((r + 1 : ℝ)⁻¹ : ℝ) < dist (y a) (y b)}
  have hmono : Monotone Br := by
    intro r₁ r₂ hle z ⟨y, hy, hsep⟩
    refine ⟨y, hy, fun a b hab ↦ ?_⟩
    have hinv : ((r₂ + 1 : ℝ)⁻¹ : ℝ) ≤ ((r₁ + 1 : ℝ)⁻¹ : ℝ) := by
      gcongr
    exact hinv.trans_lt (hsep a b hab)
  have hB_eq : B = ⋃ r : ℕ, Br r := by
    ext z
    simp only [B, Br, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      have hle : ((K + 1 : ℕ) : ℕ∞) ≤ (S ∩ π ⁻¹' {z}).encard := by
        simpa [ENat.add_one_le_iff] using Order.add_one_le_of_lt hlt
      obtain ⟨y, hy_mem, hy_inj⟩ :=
        (Set.le_encard_iff_exists_fin_injective (S ∩ π ⁻¹' {z}) (K + 1)).mp hle
      let offDiag : Finset (Fin (K + 1) × Fin (K + 1)) :=
        Finset.univ.filter fun p ↦ p.1 ≠ p.2
      by_cases hemp : offDiag.Nonempty
      · let mdist : ℝ := offDiag.inf' hemp fun p ↦ dist (y p.1) (y p.2)
        have hmdist_pos : 0 < mdist := by
          rw [Finset.lt_inf'_iff]
          intro p hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          exact dist_pos.mpr fun heq ↦ hne (hy_inj heq)
        obtain ⟨r, hr⟩ := exists_nat_one_div_lt hmdist_pos
        refine ⟨r, y, fun a ↦ ⟨(hy_mem a).1, (hy_mem a).2⟩, fun a b hab ↦ ?_⟩
        have hmem : (a, b) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        have hle_m : mdist ≤ dist (y a) (y b) := Finset.inf'_le _ hmem
        simpa [one_div] using hr.trans_le hle_m
      · refine ⟨0, y, fun a ↦ ⟨(hy_mem a).1, (hy_mem a).2⟩, fun a b hab ↦ ?_⟩
        exact absurd ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ hemp
    · rintro ⟨r, y, hy, hsep⟩
      have hy_inj : Function.Injective y := fun a b heq ↦ by
        by_contra hne
        have hpos : (0 : ℝ) < ((r + 1 : ℝ)⁻¹ : ℝ) := by positivity
        have hlt := hsep a b hne
        rw [heq, dist_self] at hlt
        linarith
      have hle : ((K + 1 : ℕ) : ℕ∞) ≤ (S ∩ π ⁻¹' {z}).encard :=
        (Set.le_encard_iff_exists_fin_injective (S ∩ π ⁻¹' {z}) (K + 1)).mpr
          ⟨y, fun a ↦ ⟨(hy a).1, (hy a).2⟩, hy_inj⟩
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self K) hle
  change ((K + 1 : ℕ) : ℝ≥0∞) * μH[(n : ℝ)] B ≤ (2 : ℝ≥0∞) ^ n * μH[(n : ℝ)] S
  rw [hB_eq, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun r ↦ ?_
  let ρ : ℝ≥0∞ := ENNReal.ofReal ((r + 1 : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mpr (by positivity)
  have h2_ne0 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [Measure.hausdorffMeasure_apply (n : ℝ) S]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup₂_of_le ρ hρ_pos le_rfl) zero_le)
  rw [ENNReal.mul_iInf_of_ne h2_ne0 h2_top]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h2_ne0 h2_top]
  refine le_iInf fun ht_cov ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h2_ne0 h2_top]
  refine le_iInf fun ht_diam ↦ ?_
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ∑' j : ℕ, (closure (π '' t j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
  have hg_meas : Measurable g :=
    Measurable.tsum fun j ↦ measurable_const.indicator isClosed_closure.measurableSet
  have hBr_sub : Br r ⊆ {z | ((K + 1 : ℕ) : ℝ≥0∞) ≤ g z} := by
    intro z ⟨y, hy, hsep⟩
    have hex : ∀ a : Fin (K + 1), ∃ j : ℕ, y a ∈ t j :=
      fun a ↦ mem_iUnion.mp (ht_cov (hy a).1)
    choose idx hidx using hex
    have hidx_inj : Function.Injective idx := fun a b heq ↦ by
      by_contra hne
      have hya : y a ∈ t (idx a) := hidx a
      have hyb : y b ∈ t (idx a) := heq ▸ hidx b
      have hed : edist (y a) (y b) ≤ ρ := (edist_le_ediam_of_mem hya hyb).trans (ht_diam (idx a))
      rw [edist_dist] at hed
      have hd : dist (y a) (y b) ≤ ((r + 1 : ℝ)⁻¹ : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
      linarith [hsep a b hne]
    let J : Finset ℕ := Finset.univ.image idx
    have hJ_card : J.card = K + 1 := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : ∑ j ∈ J, (closure (π '' t j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
        ((K + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : ∀ j ∈ J, (closure (π '' t j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 1 := by
        intro j hj
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have hz_cl : z ∈ closure (π '' t (idx a)) :=
          subset_closure ⟨y a, hidx a, (hy a).2⟩
        simp [Set.indicator_of_mem hz_cl]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hJ_card, nsmul_eq_mul, mul_one]
    exact hsum_eq.symm.trans_le (sum_le_tsum J)
  have hterm : ∀ j : ℕ,
      μH[(n : ℝ)] (closure (π '' t j)) ≤
        (2 : ℝ≥0∞) ^ n * (⨆ _ : (t j).Nonempty, ediam (t j) ^ (n : ℝ)) := by
    intro j
    rcases (t j).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · rw [iSup_pos hne]
      have h1 := hausdorffMeasure_le_two_pow_mul_ediam' hn (closure (π '' t j))
      have hcl_ne : (closure (π '' t j)).Nonempty := (hne.image π).closure
      rw [iSup_pos hcl_ne, Metric.ediam_closure] at h1
      have hlip_diam : ediam (π '' t j) ≤ ediam (t j) := by
        simpa using hπ.ediam_image_le (t j)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hlip_diam (Nat.cast_nonneg n)) zero_le)
  calc ((K + 1 : ℕ) : ℝ≥0∞) * μH[(n : ℝ)] (Br r)
      ≤ ((K + 1 : ℕ) : ℝ≥0∞) * μH[(n : ℝ)] {z | ((K + 1 : ℕ) : ℝ≥0∞) ≤ g z} :=
        mul_le_mul_of_nonneg_left (measure_mono hBr_sub) zero_le
    _ ≤ ∫⁻ z, g z ∂μH[(n : ℝ)] :=
        mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable _
    _ = ∑' j : ℕ, ∫⁻ z, (closure (π '' t j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μH[(n : ℝ)] :=
        lintegral_tsum fun j ↦
          (measurable_const.indicator isClosed_closure.measurableSet).aemeasurable
    _ = ∑' j : ℕ, μH[(n : ℝ)] (closure (π '' t j)) := by
        congr 1; ext j
        rw [lintegral_indicator isClosed_closure.measurableSet, lintegral_const, one_mul,
          Measure.restrict_apply_univ]
    _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞) ^ n * (⨆ _ : (t j).Nonempty, ediam (t j) ^ (n : ℝ)) :=
        tsum_le_tsum hterm
    _ = (2 : ℝ≥0∞) ^ n * ∑' j : ℕ, ⨆ _ : (t j).Nonempty, ediam (t j) ^ (n : ℝ) :=
        ENNReal.tsum_mul_left

end EilenbergFiberCounting

/-! ### Part 4: Unconditional Reductions from Projected Hard Sard Decompositions -/

section ProjectedReductions

universe u

private lemma mappingContent_iUnion_fin_le {n m M : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f (⋃ i, E i) ≤ ∑ i : Fin M, mappingContent n m f (E i) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m))) := fun k ↦
    if h : k < M then E ⟨k, h⟩ else ∅
  have hsub : (⋃ i, E i) ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.1, by simp [S, i.2, hi]⟩
  refine (mappingContent_mono f hsub).trans ((mappingContent_iUnion_le f S).trans ?_)
  have htsum : (∑' k : ℕ, mappingContent n m f (S k)) =
      ∑ k ∈ Finset.range M, mappingContent n m f (S k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hge : ¬ k < M := by simpa [Finset.mem_range] using hk
    simp [S, hge]
  rw [htsum, Finset.sum_range]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [S, i.2]

/-- Unconditional reduction from a projected Hard Sard decomposition to a direct Hard Sard
decomposition (under `μH[n] (f '' closedUnitCube (n + m)) ≤ 1`). -/
theorem hardSard_decomposition_of_projected {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (M : ℕ) {CLip : ℝ≥0} (hC : 1 ≤ CLip) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (Y : Type u) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        μH[(n : ℝ)] (f '' closedUnitCube (n + m)) ≤ 1 →
        ∀ (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))))
          (π : Fin M → Y → EuclideanSpace ℝ (Fin n))
          (G₀ : Set (EuclideanSpace ℝ (Fin (n + m)))),
          G₀ ⊆ closedUnitCube (n + m) →
          (∀ i, LipschitzWith 1 (π i)) →
          (∀ i, IsHardSardSetWith n m (π i ∘ f) CLip (E i)) →
          closedUnitCube (n + m) = (⋃ i, E i) ∪ G₀ →
          mappingContent n m f G₀ < ENNReal.ofReal (γ / 2) →
          ∃ (E' : Fin (M * K) → Set (EuclideanSpace ℝ (Fin (n + m))))
            (G : Set (EuclideanSpace ℝ (Fin (n + m)))),
            G ⊆ closedUnitCube (n + m) ∧
            (∀ j, IsHardSardSetWith n m f CLip (E' j)) ∧
            closedUnitCube (n + m) = (⋃ j, E' j) ∪ G ∧
            mappingContent n m f G < ENNReal.ofReal γ := by
  classical
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  let α : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hα0 : α ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hαtop : α ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  let cHS : ℝ := (2 : ℝ) ^ d *
    ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) * (Real.sqrt d) ^ m
  have hcHS_pos : 0 < cHS := by positivity
  let cTot : ℝ := (Real.sqrt d) ^ n * α.toReal * cHS * (2 : ℝ) ^ n
  have hcTot_pos : 0 < cTot := by positivity
  let K₀ : ℕ := ⌊2 * (M : ℝ) * cTot / γ⌋₊ + 1
  let K : ℕ := K₀ + 1
  refine ⟨K, by omega, ?_⟩
  intro Y _ _ _ f hf hH1 E π G₀ hG₀ hπ hHS hcov hG₀_mc
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨fun j ↦ Fin.elim0 (by simpa using j), G₀, hG₀,
      fun j ↦ Fin.elim0 (by simpa using j), ?_, ?_⟩
    · simpa using hcov
    · exact hG₀_mc.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
  let Fib : Fin M → EuclideanSpace ℝ (Fin n) → Set Y := fun i z ↦
    f '' E i ∩ π i ⁻¹' {z}
  let B : Fin M → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {z | (K : ℕ∞) < (Fib i z).encard}
  let Ebad : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))) := fun i ↦
    {x ∈ E i | π i (f x) ∈ B i}
  have hlabel_ex : ∀ (i : Fin M) (z : EuclideanSpace ℝ (Fin n)),
      ∃ lbl : Y → Fin K, (Fib i z).encard ≤ (K : ℕ∞) → InjOn lbl (Fib i z) := by
    intro i z
    by_cases hle : (Fib i z).encard ≤ (K : ℕ∞)
    · have hfin : (Fib i z).Finite := Set.finite_of_encard_le_coe hle
      have hcard : (Set.univ : Set (Fin K)).encard = (K : ℕ∞) := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      obtain ⟨lbl, _, hinj⟩ :=
        Set.Finite.exists_injOn_of_encard_le (β := Fin K) (t := Set.univ) hfin (hcard ▸ hle)
      exact ⟨lbl, fun _ ↦ hinj⟩
    · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ absurd h hle⟩
  choose lbl hlbl using hlabel_ex
  let Epiece : Fin M → Fin K → Set (EuclideanSpace ℝ (Fin (n + m))) := fun i k ↦
    {x ∈ E i | (Fib i (π i (f x))).encard ≤ (K : ℕ∞) ∧ lbl i (π i (f x)) (f x) = k}
  let E' : Fin (M * K) → Set (EuclideanSpace ℝ (Fin (n + m))) := fun j ↦
    Epiece (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let G : Set (EuclideanSpace ℝ (Fin (n + m))) := G₀ ∪ ⋃ i, Ebad i
  have hE_sub : ∀ i, E i ⊆ closedUnitCube (n + m) := fun i ↦
    let ⟨_, hp⟩ := hHS i
    hp.1
  have hG_sub : G ⊆ closedUnitCube (n + m) :=
    union_subset hG₀ (iUnion_subset fun i _ hx ↦ hE_sub i hx.1)
  have hE'_HS : ∀ j, IsHardSardSetWith n m f CLip (E' j) := by
    intro j
    set p := finProdFinEquiv.symm j
    have hsub : Epiece p.1 p.2 ⊆ E p.1 := fun _ hx ↦ hx.1
    have hHS_sub : IsHardSardSetWith n m (π p.1 ∘ f) CLip (Epiece p.1 p.2) :=
      (hHS p.1).mono hsub
    refine hHS_sub.of_comp_lipschitzWith_one_injOn hC hf (hπ p.1) ?_
    intro x hx y hy hπeq
    set z := π p.1 (f x)
    have hfx_mem : f x ∈ Fib p.1 z := ⟨⟨x, hx.1, rfl⟩, rfl⟩
    have hfy_mem : f y ∈ Fib p.1 z := ⟨⟨y, hy.1, rfl⟩, hπeq.symm⟩
    have hinj := hlbl p.1 z hx.2.1
    have hlbl_eq : lbl p.1 z (f x) = lbl p.1 z (f y) := by
      have h1 : lbl p.1 z (f x) = p.2 := hx.2.2
      have h2 : lbl p.1 z (f y) = p.2 := by simpa [z, hπeq] using hy.2.2
      exact h1.trans h2.symm
    exact hinj hfx_mem hfy_mem hlbl_eq
  have hcov' : closedUnitCube (n + m) = (⋃ j, E' j) ∪ G := by
    refine Subset.antisymm ?_ (union_subset (iUnion_subset fun j ↦
      let ⟨_, hp⟩ := hE'_HS j; hp.1) hG_sub)
    intro x hx
    rw [hcov] at hx
    rcases hx with hxU | hxG₀
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      by_cases hbad : (K : ℕ∞) < (Fib i (π i (f x))).encard
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, hi, hbad⟩))
      · have hle : (Fib i (π i (f x))).encard ≤ (K : ℕ∞) := le_of_not_gt hbad
        let k : Fin K := lbl i (π i (f x)) (f x)
        refine Or.inl (mem_iUnion.mpr ⟨finProdFinEquiv (i, k), ?_⟩)
        change x ∈ Epiece (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2
        rw [Equiv.symm_apply_apply]
        exact ⟨hi, hle, rfl⟩
    · exact Or.inr (Or.inl hxG₀)
  have hbad_mc : ∀ i : Fin M,
      mappingContent n m f (Ebad i) ≤ ENNReal.ofReal (cTot / (K + 1 : ℕ)) := by
    intro i
    have hEbad_sub : Ebad i ⊆ E i := fun _ hx ↦ hx.1
    have hEbad_HS : IsHardSardSetWith n m (π i ∘ f) CLip (Ebad i) := (hHS i).mono hEbad_sub
    have hπf_lip : LipschitzOnWith 1 (π i ∘ f) (closedUnitCube (n + m)) := by
      simpa using (hπ i).comp_lipschitzOnWith hf
    have h1 := mappingContent_le_sqrt_pow_mul_volume hn hf (hEbad_sub.trans (hE_sub i))
    have hvol : volume (Ebad i) = α * μH[(d : ℝ)] (Ebad i) := by
      rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul]
    have h2 := hausdorffMeasure_le_mul_hausdorffContent_image_of_hardSard hn hC hπf_lip hEbad_HS
    have himg_sub : (π i ∘ f) '' Ebad i ⊆ B i := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have h3 : hausdorffContent n ((π i ∘ f) '' Ebad i) ≤ μH[(n : ℝ)] (B i) :=
      (hausdorffContent_mono (n : ℝ) himg_sub).trans (hausdorffContent_le_hausdorffMeasure _ _)
    have h4 := hausdorffMeasure_fiber_encard_gt_le hn (hπ i) (f '' E i) K
    have h5 : μH[(n : ℝ)] (f '' E i) ≤ 1 :=
      (measure_mono (image_mono (hE_sub i))).trans hH1
    have hK1_ne0 : ((K + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hK1_top : ((K + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hBi_le : μH[(n : ℝ)] (B i) ≤ (2 : ℝ≥0∞) ^ n / ((K + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hK1_ne0) (Or.inl hK1_top), mul_comm]
      exact h4.trans (by simpa using mul_le_mul_of_nonneg_left h5 zero_le)
    have hconst_eq : (ENNReal.ofReal (Real.sqrt d)) ^ n * α * ENNReal.ofReal cHS *
        ((2 : ℝ≥0∞) ^ n / ((K + 1 : ℕ) : ℝ≥0∞)) =
        ENNReal.ofReal (cTot / (K + 1 : ℕ)) := by
      have hα_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal hαtop).symm
      rw [hα_eq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast (K + 1), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (K + 1 : ℕ)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [cTot]; ring
    calc mappingContent n m f (Ebad i)
        ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n * volume (Ebad i) := h1
      _ = (ENNReal.ofReal (Real.sqrt d)) ^ n * (α * μH[(d : ℝ)] (Ebad i)) := by rw [hvol]
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n *
            (α * (ENNReal.ofReal cHS * hausdorffContent n ((π i ∘ f) '' Ebad i))) := by
          gcongr
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n *
            (α * (ENNReal.ofReal cHS * ((2 : ℝ≥0∞) ^ n / ((K + 1 : ℕ) : ℝ≥0∞)))) := by
          gcongr
          exact h3.trans hBi_le
      _ = (ENNReal.ofReal (Real.sqrt d)) ^ n * α * ENNReal.ofReal cHS *
            ((2 : ℝ≥0∞) ^ n / ((K + 1 : ℕ) : ℝ≥0∞)) := by ac_rfl
      _ = ENNReal.ofReal (cTot / (K + 1 : ℕ)) := hconst_eq
  have hsum_bad : (∑ i : Fin M, mappingContent n m f (Ebad i)) ≤ ENNReal.ofReal (γ / 2) := by
    have hK_gt : 2 * (M : ℝ) * cTot / γ < (K + 1 : ℕ) := by
      have h1 : 2 * (M : ℝ) * cTot / γ < (K₀ : ℝ) := by
        dsimp only [K₀]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (K₀ : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        dsimp only [K]; push_cast; linarith
      exact h1.trans h2
    have hreal : (M : ℝ) * (cTot / (K + 1 : ℕ)) ≤ γ / 2 := by
      have hK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
      have hmul : 2 * (M : ℝ) * cTot < ((K + 1 : ℕ) : ℝ) * γ := (div_lt_iff₀ hγ).mp hK_gt
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      linarith
    calc ∑ i : Fin M, mappingContent n m f (Ebad i)
        ≤ ∑ _i : Fin M, ENNReal.ofReal (cTot / (K + 1 : ℕ)) := Finset.sum_le_sum fun i _ ↦ hbad_mc i
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (cTot / (K + 1 : ℕ)) := by simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((M : ℝ) * (cTot / (K + 1 : ℕ))) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      _ ≤ ENNReal.ofReal (γ / 2) := ENNReal.ofReal_le_ofReal hreal
  have hG_mc : mappingContent n m f G < ENNReal.ofReal γ := by
    have hadd : ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) = ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hle1 : mappingContent n m f G ≤
        mappingContent n m f G₀ + mappingContent n m f (⋃ i, Ebad i) :=
      mappingContent_union_le f G₀ (⋃ i, Ebad i)
    have hle2 : mappingContent n m f (⋃ i, Ebad i) ≤ ENNReal.ofReal (γ / 2) :=
      (mappingContent_iUnion_fin_le f Ebad).trans hsum_bad
    calc mappingContent n m f G
        ≤ mappingContent n m f G₀ + mappingContent n m f (⋃ i, Ebad i) := hle1
      _ ≤ mappingContent n m f G₀ + ENNReal.ofReal (γ / 2) := add_le_add_right hle2 _
      _ < ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hG₀_mc
      _ = ENNReal.ofReal γ := hadd
  exact ⟨E', G, hG_sub, hE'_HS, hcov', hG_mc⟩

/-- Unconditional reduction from a projected Hard Sard decomposition to a quantitative lower bound
on arbitrary-cover mapping content `arbMappingContent n m f A`. -/
theorem arbMappingContent_pos_of_projected_decomposition {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (M : ℕ) {CLip : ℝ≥0} (hC : 1 ≤ CLip) :
    ∃ δ' > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
      LipschitzOnWith 1 f (closedUnitCube (n + m)) →
      ∀ (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))))
        (π : Fin M → Y → EuclideanSpace ℝ (Fin n))
        (G : Set (EuclideanSpace ℝ (Fin (n + m)))),
        G ⊆ closedUnitCube (n + m) →
        (∀ i, LipschitzWith 1 (π i)) →
        (∀ i, IsHardSardSetWith n m (π i ∘ f) CLip (E i)) →
        closedUnitCube (n + m) = (⋃ i, E i) ∪ G →
        mappingContent n m f G < ENNReal.ofReal (δ / 2) →
        ∀ A ⊆ closedUnitCube (n + m),
          ENNReal.ofReal δ ≤ mappingContent n m f A →
          ENNReal.ofReal δ' ≤ arbMappingContent n m f A := by
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  let α : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hα0 : α ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hαtop : α ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  let cArb : ℝ := (2 : ℝ) ^ d *
    ((4 * (CLip : ℝ)) ^ m * ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d)
  have hcArb_pos : 0 < cArb := by positivity
  let M1 : ℕ := max M 1
  have hM1_pos : (0 : ℝ) < M1 := by exact_mod_cast Nat.pos_of_ne_zero (by omega : M1 ≠ 0)
  let denom : ℝ := 2 * (M1 : ℝ) * (Real.sqrt d) ^ n * α.toReal * cArb
  have hdenom_pos : 0 < denom := by positivity
  let δ' : ℝ := δ / denom
  refine ⟨δ', div_pos hδ hdenom_pos, ?_⟩
  intro Y _ f hf E π G _ hπ hHS hcov hG_mc A hA hA_mc
  by_cases hM0 : M = 0
  · subst hM0
    have hAG : A ⊆ G := by
      have hGeq : closedUnitCube (n + m) = G := by simpa using hcov
      exact hGeq ▸ hA
    have hlt : ENNReal.ofReal δ < ENNReal.ofReal (δ / 2) :=
      lt_of_le_of_lt (hA_mc.trans (mappingContent_mono f hAG)) hG_mc
    have hlt' : δ < δ / 2 := (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mp hlt
    linarith
  have hM1_eq : (M1 : ℝ) = (M : ℝ) := by
    have : M1 = M := max_eq_left (Nat.one_le_iff_ne_zero.mpr hM0)
    exact_mod_cast this
  have hA_sub : A ⊆ (⋃ i, A ∩ E i) ∪ G := fun x hxA ↦ by
    have hxc : x ∈ (⋃ i, E i) ∪ G := hcov ▸ hA hxA
    rcases hxc with hxU | hxG
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      exact Or.inl (mem_iUnion.mpr ⟨i, hxA, hi⟩)
    · exact Or.inr hxG
  have hsum_ge : ENNReal.ofReal (δ / 2) ≤ ∑ i : Fin M, mappingContent n m f (A ∩ E i) := by
    have hle1 : ENNReal.ofReal δ ≤
        (∑ i : Fin M, mappingContent n m f (A ∩ E i)) + mappingContent n m f G :=
      hA_mc.trans ((mappingContent_mono f hA_sub).trans
        ((mappingContent_union_le f _ _).trans
          (add_le_add_left (mappingContent_iUnion_fin_le f (fun i ↦ A ∩ E i)) _)))
    have hadd : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    by_contra hlt
    push Not at hlt
    have hstrict : (∑ i : Fin M, mappingContent n m f (A ∩ E i)) + mappingContent n m f G <
        ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
      ENNReal.add_lt_add hlt hG_mc
    rw [hadd] at hstrict
    exact not_lt_of_ge hle1 hstrict
  have hex_i : ∃ i : Fin M,
      ENNReal.ofReal (δ / (2 * (M1 : ℝ))) ≤ mappingContent n m f (A ∩ E i) := by
    by_contra hall
    push Not at hall
    let i₀ : Fin M := ⟨0, Nat.pos_of_ne_zero hM0⟩
    have hrest_ne_top :
        (∑ i ∈ Finset.univ.erase i₀, mappingContent n m f (A ∩ E i)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_
        (Finset.sum_le_sum fun i _ ↦ (hall i).le : _ ≤ ∑ _i ∈ Finset.univ.erase i₀, _)
      simp [ENNReal.mul_ne_top]
    have hsum_lt : (∑ i : Fin M, mappingContent n m f (A ∩ E i)) <
        ∑ _i : Fin M, ENNReal.ofReal (δ / (2 * (M1 : ℝ))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top (hall i₀)
        (Finset.sum_le_sum fun i _ ↦ (hall i).le)
    have hrhs : (∑ _i : Fin M, ENNReal.ofReal (δ / (2 * (M1 : ℝ)))) = ENNReal.ofReal (δ / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      congr 1
      rw [hM1_eq]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
      field_simp [hM_ne]
    rw [hrhs] at hsum_lt
    exact not_lt_of_ge hsum_ge hsum_lt
  obtain ⟨i, hi_mc⟩ := hex_i
  have h1 := mappingContent_le_sqrt_pow_mul_volume hn hf (E := A ∩ E i) (inter_subset_left.trans hA)
  have hvol : volume (A ∩ E i) = α * μH[(d : ℝ)] (A ∩ E i) := by
    rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul]
  have hAE_HS : IsHardSardSetWith n m (π i ∘ f) CLip (A ∩ E i) :=
    (hHS i).mono inter_subset_right
  have hπf_lip : LipschitzOnWith 1 (π i ∘ f) (closedUnitCube (n + m)) := by
    simpa using (hπ i).comp_lipschitzOnWith hf
  have h2 := hausdorffMeasure_le_mul_arbMappingContent_of_hardSard hn hC hπf_lip hAE_HS
  have h3 : arbMappingContent n m (π i ∘ f) (A ∩ E i) ≤ arbMappingContent n m f A :=
    (arbMappingContent_comp_lipschitzWith_one f (hπ i) (A ∩ E i)).trans
      (arbMappingContent_mono f inter_subset_left)
  have hchain : ENNReal.ofReal (δ / (2 * (M1 : ℝ))) ≤
      ENNReal.ofReal ((Real.sqrt d) ^ n * α.toReal * cArb) * arbMappingContent n m f A := by
    have hcoeff : (ENNReal.ofReal (Real.sqrt d)) ^ n * α * ENNReal.ofReal cArb =
        ENNReal.ofReal ((Real.sqrt d) ^ n * α.toReal * cArb) := by
      have hα_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal hαtop).symm
      conv_lhs => rw [hα_eq]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (δ / (2 * (M1 : ℝ)))
        ≤ mappingContent n m f (A ∩ E i) := hi_mc
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n * volume (A ∩ E i) := h1
      _ = (ENNReal.ofReal (Real.sqrt d)) ^ n * (α * μH[(d : ℝ)] (A ∩ E i)) := by rw [hvol]
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n *
            (α * (ENNReal.ofReal cArb * arbMappingContent n m (π i ∘ f) (A ∩ E i))) := by
          gcongr
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ n *
            (α * (ENNReal.ofReal cArb * arbMappingContent n m f A)) := by
          gcongr
      _ = ((ENNReal.ofReal (Real.sqrt d)) ^ n * α * ENNReal.ofReal cArb) *
            arbMappingContent n m f A := by ac_rfl
      _ = ENNReal.ofReal ((Real.sqrt d) ^ n * α.toReal * cArb) * arbMappingContent n m f A := by
          rw [hcoeff]
  let fac : ℝ := (Real.sqrt d) ^ n * α.toReal * cArb
  have hfac_pos : 0 < fac := by positivity
  have hfac_ne0 : ENNReal.ofReal fac ≠ 0 := (ENNReal.ofReal_pos.mpr hfac_pos).ne'
  have hfac_top : ENNReal.ofReal fac ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_eq : ENNReal.ofReal fac * ENNReal.ofReal δ' = ENNReal.ofReal (δ / (2 * (M1 : ℝ))) := by
    rw [← ENNReal.ofReal_mul hfac_pos.le]
    congr 1
    dsimp only [δ', denom, fac]
    field_simp [hM1_pos.ne', hα_pos.ne', hcArb_pos.ne']
  exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_top).mp (hmul_eq.trans_le hchain)

end ProjectedReductions

end PaperLib.MeasureTheory
