module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.Analysis.MetricGraph.RealTree
import PaperLib.MeasureTheory.Geometric.MappingContent.HardSardProjection
import PaperLib.MeasureTheory.Geometric.MappingContent.HardSardMeasure
import PaperLib.MeasureTheory.Geometric.MappingContent.LowerBound
import PaperLib.MeasureTheory.Geometric.MappingContent.MetricDifferentiation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Mapping Content Pillars: Esmayli–Hajłasz, David–Schul, and Azzam–Schul

This module states the published geometric measure theory pillars underlying the quantitative
characterization of mapping content and Hard Sard decompositions, together with ergonomic
`@[megatheorem_corollary]` corollaries (including David–Schul's direct Hard Sard decomposition and
arbitrary-cover mapping-content comparability) and unconditional theorems and sharpness witnesses
proved under standard Lean axioms (including Azzam–Schul's quantitative metric differentiation
packing theorem, David–Schul's good-cube lemma, and Hard Sard measure–content comparability):

1. **Qualitative tree factorization**
   (`PaperLib.MeasureTheory.esmayliHajlasz_tree_factorization`,
   `PaperLib.MeasureTheory.esmayliHajlasz_factorsThroughTree_iff`,
   `PaperLib.MeasureTheory.esmayliHajlasz_factorsThroughTreeWith_one`): B. Esmayli and P. Hajłasz,
   *Lipschitz mappings, metric differentiability, and factorization through metric trees*,
   *J. London Math. Soc.* (2022), `doi:10.1112/jlms.12644` (Theorem 1.1 equivalence `(a) ↔ (e)` and
   Remark 1.2) — a Lipschitz map $f \colon [0, 1]^{2+m} \to Y$ has vanishing $(2, m)$-mapping
   content if and only if its restriction to $[0, 1]^{2+m}$ factors through a metric tree, and when
   $f$ is $1$-Lipschitz the factorization can be chosen by $1$-Lipschitz maps.
2. **Good-cube seminorm approximation** (`PaperLib.MeasureTheory.davidSchul_exists_goodCube`,
   `PaperLib.MeasureTheory.davidSchul_exists_goodCube_alldim`): David–Schul (2023, *Trans. Amer.
   Math. Soc.* 376, Lemma 7.3), proved unconditionally under standard Lean axioms from Azzam–Schul's
   packing bound and low-rank seminorm SVD slabbing.
3. **Projected Hard Sard decomposition and its corollaries**
   (`PaperLib.MeasureTheory.davidSchul_projected_hardSard_decomposition`,
   `PaperLib.MeasureTheory.davidSchul_hardSard_decomposition`,
   `PaperLib.MeasureTheory.davidSchul_hardSard_decomposition_alldim`,
   `PaperLib.MeasureTheory.davidSchul_hardSard_hausdorffMeasure_comparable`,
   `PaperLib.MeasureTheory.davidSchul_arbMappingContent_pos_of_mappingContent_pos`,
   `PaperLib.MeasureTheory.davidSchul_arbMappingContent_pos_of_mappingContent_pos_alldim`):
   David–Schul (2023, *Trans. Amer. Math. Soc.* 376, Theorem B as the single Hard Sard pillar,
   from which Theorem A and Corollary E are proved here via the unconditional Eilenberg
   fiber-counting and arbitrary-cover Hard Sard bounds, alongside Lemma 3.5 proved unconditionally).
4. **Quantitative metric differentiation**
   (`PaperLib.MeasureTheory.azzamSchul_metricDerivDev_packing`,
   `PaperLib.MeasureTheory.azzamSchul_euclideanMetricDerivDev_packing`): Azzam–Schul (2014, *Proc.
   Amer. Math. Soc.* 142, Theorem 1.1), proved unconditionally under standard Lean axioms — uniform
   Carleson packing bound on dyadic cubes with large metric derivative deviation for all
   $d \in \mathbb{N}$, $\varepsilon > 0$, and $C_0 > 0$.
5. **Unconditional base cases and sharpness witnesses** (under standard Lean axioms):
   `davidSchul_hardSard_hausdorffMeasure_comparable`, `mappingContent_zero_left_eq_one`,
   `not_factorsThroughTree_splitLeft`, `splitLeft_one_factorsThroughTree_and_content_eq_one`,
   and `not_goodCube_of_const`.

## Main results

- `PaperLib.MeasureTheory.esmayliHajlasz_tree_factorization` (`megatheorem`),
  `PaperLib.MeasureTheory.esmayliHajlasz_factorsThroughTree_iff`,
  `PaperLib.MeasureTheory.esmayliHajlasz_factorsThroughTreeWith_one`,
  `PaperLib.MeasureTheory.esmayliHajlasz_mappingContent_eq_zero_of_factorsThroughTree`.
- `PaperLib.MeasureTheory.davidSchul_exists_goodCube`,
  `PaperLib.MeasureTheory.davidSchul_exists_goodCube_alldim`.
- `PaperLib.MeasureTheory.davidSchul_projected_hardSard_decomposition` (`megatheorem`),
  `PaperLib.MeasureTheory.davidSchul_hardSard_decomposition`,
  `PaperLib.MeasureTheory.davidSchul_hardSard_decomposition_alldim`,
  `PaperLib.MeasureTheory.davidSchul_hardSard_hausdorffMeasure_comparable`,
  `PaperLib.MeasureTheory.davidSchul_arbMappingContent_pos_of_mappingContent_pos`,
  `PaperLib.MeasureTheory.davidSchul_arbMappingContent_pos_of_mappingContent_pos_alldim`,
  `PaperLib.MeasureTheory.davidSchul_mappingContent_eq_zero_iff_arbMappingContent_eq_zero`,
  `PaperLib.MeasureTheory.davidSchul_mappingContent_eq_zero_iff_arbMappingContent_eq_zero_alldim`.
- `PaperLib.MeasureTheory.azzamSchul_metricDerivDev_packing`,
  `PaperLib.MeasureTheory.azzamSchul_euclideanMetricDerivDev_packing`.
- `PaperLib.MeasureTheory.mappingContent_zero_left_eq_one`,
  `PaperLib.MeasureTheory.not_factorsThroughTree_splitLeft`,
  `PaperLib.MeasureTheory.splitLeft_one_factorsThroughTree_and_content_eq_one`,
  `PaperLib.MeasureTheory.not_goodCube_of_const`.

## References

- B. Esmayli and P. Hajłasz, *Lipschitz mappings, metric differentiability, and factorization
  through metric trees*, *J. London Math. Soc.* (2022), `doi:10.1112/jlms.12644` (Theorem 1.1 and
  Remark 1.2).
- G. C. David and R. Schul, *Quantitative decompositions of Lipschitz mappings into metric spaces*,
  *Trans. Amer. Math. Soc.* **376** (2023), `doi:10.1090/tran/8930` (Theorem B, Theorem A,
  Lemma 3.5, Lemma 7.3, and Corollary E).
- G. C. David and R. Schul, *Lower bounds on mapping content and quantitative factorization through
  trees*, *J. London Math. Soc.* (2022), `doi:10.1112/jlms.12595`.
- J. Azzam and R. Schul, *A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.*
  **142** (2014), `doi:10.1090/s0002-9939-2014-11874-0` (Theorem 1.1).
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-62010-2`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, ISBN `0-521-46576-1`,
  `doi:10.1017/CBO9780511623813`.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology lp

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory _root_.Metric

/-! ### Part 1: Canonical Literature Pillars (`megatheorem`) and Hard Sard Comparability -/

section Pillars

universe u

/-- **Esmayli–Hajłasz Qualitative Tree Factorization Theorem** (B. Esmayli and P. Hajłasz,
*Lipschitz mappings, metric differentiability, and factorization through metric trees*,
*J. London Math. Soc.* (2022), `doi:10.1112/jlms.12644`, Theorem 1.1 equivalence `(a) ↔ (e)` and
Remark 1.2): a Lipschitz map $f \colon [0, 1]^{2+m} \to Y$ into a metric space has vanishing
$(2, m)$-mapping content if and only if its restriction to $[0, 1]^{2+m}$ factors through a metric
tree; moreover, if $f$ is $1$-Lipschitz on $[0, 1]^{2+m}$ and
$\mathcal{H}^{2,m}_\infty(f, [0, 1]^{2+m}) = 0$, then the restriction factors through a metric
tree by $1$-Lipschitz maps. -/
megatheorem esmayliHajlasz_tree_factorization (m : ℕ) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (2 + m)) → Y} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closedUnitCube (2 + m))) :
    (mappingContent 2 m f (closedUnitCube (2 + m)) = 0 ↔
      PaperLib.Metric.FactorsThroughTree ((closedUnitCube (2 + m)).domRestrict f)) ∧
    (LipschitzOnWith 1 f (closedUnitCube (2 + m)) →
      mappingContent 2 m f (closedUnitCube (2 + m)) = 0 →
      PaperLib.Metric.FactorsThroughTreeWith 1 ((closedUnitCube (2 + m)).domRestrict f))

/-- **David–Schul Hard Sard Measure–Content Comparability** (G. C. David and R. Schul,
*Quantitative decompositions of Lipschitz mappings into metric spaces*, *Trans. Amer. Math. Soc.*
**376** (2023), `doi:10.1090/tran/8930`, Lemma 3.5): for $n \ge 1$ and $C_{\mathrm{Lip}} \ge 1$,
on any $C_{\mathrm{Lip}}$-Hard Sard set $E$ of a $1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$,
the $(n+m)$-dimensional Hausdorff measure $\mathcal{H}^{n+m}(E)$ is comparable to
$\mathcal{H}^{n,m}_\infty(f, E)$ up to positive constants depending only on $n$, $m$, and
$C_{\mathrm{Lip}}$. -/
theorem davidSchul_hardSard_hausdorffMeasure_comparable {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (CLip : ℝ≥0) (hC : 1 ≤ CLip) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        ∀ E : Set (EuclideanSpace ℝ (Fin (n + m))),
          IsHardSardSetWith n m f CLip E →
          ENNReal.ofReal c₁ * mappingContent n m f E ≤ μH[((n + m : ℕ) : ℝ)] E ∧
          μH[((n + m : ℕ) : ℝ)] E ≤ ENNReal.ofReal c₂ * mappingContent n m f E :=
  hardSard_hausdorffMeasure_comparable hn m CLip hC

/-- If `μH[0] (f '' S) ≤ 1` and `x₀ ∈ S`, then `f` is constant on `S`. -/
private lemma eq_on_of_hausdorffMeasure_zero_le_one {X Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {S : Set X}
    (hH0 : μH[(0 : ℝ)] (f '' S) ≤ 1) {x₀ x : X} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    f x = f x₀ := by
  by_contra hne
  have hsub : ({f x, f x₀} : Set Y) ⊆ f '' S := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | hy0
    · exact ⟨x, hx, rfl⟩
    · rw [mem_singleton_iff.mp hy0]; exact ⟨x₀, hx₀, rfl⟩
  have hmeas2 : μH[(0 : ℝ)] ({f x, f x₀} : Set Y) = 2 := by
    have hdisj : Disjoint ({f x} : Set Y) {f x₀} := by simp [hne]
    rw [insert_eq, measure_union hdisj (measurableSet_singleton (f x₀)),
      Measure.hausdorffMeasure_zero_singleton, Measure.hausdorffMeasure_zero_singleton]
    norm_num
  have hle : (2 : ℝ≥0∞) ≤ 1 := hmeas2.symm.le.trans ((measure_mono hsub).trans hH0)
  exact absurd hle (by norm_num)

/-- **David–Schul Projected Hard Sard Decomposition Theorem** (G. C. David and R. Schul,
*Quantitative decompositions of Lipschitz mappings into metric spaces*, *Trans. Amer. Math. Soc.*
**376** (2023), `doi:10.1090/tran/8930`, Theorem B): for $n \ge 1$, $m \in \mathbb{N}$, and
$\gamma > 0$, there exist $M \in \mathbb{N}$ and $C_{\mathrm{Lip}} \ge 1$ such that every
$1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ into an arbitrary metric space $Y$ (with no
Hausdorff measure bound on $f([0, 1]^{n+m})$) decomposes
$[0, 1]^{n+m} = (\bigcup_{i=1}^M E_i) \cup G$ with globally $1$-Lipschitz projections
$\pi_i \colon Y \to \mathbb{R}^n$, $C_{\mathrm{Lip}}$-Hard Sard sets $E_i$ for $\pi_i \circ f$,
and $\mathcal{H}^{n,m}_\infty(f, G) < \gamma$. -/
megatheorem davidSchul_projected_hardSard_decomposition {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ (M : ℕ) (CLip : ℝ≥0), 1 ≤ CLip ∧
      ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        ∃ (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))))
          (π : Fin M → Y → EuclideanSpace ℝ (Fin n))
          (G : Set (EuclideanSpace ℝ (Fin (n + m)))),
          G ⊆ closedUnitCube (n + m) ∧
          (∀ i, LipschitzWith 1 (π i)) ∧
          (∀ i, IsHardSardSetWith n m (π i ∘ f) CLip (E i)) ∧
          closedUnitCube (n + m) = (⋃ i, E i) ∪ G ∧
          mappingContent n m f G < ENNReal.ofReal γ

/-- **David–Schul Hard Sard Decomposition Theorem** (G. C. David and R. Schul,
*Quantitative decompositions of Lipschitz mappings into metric spaces*, *Trans. Amer. Math. Soc.*
**376** (2023), `doi:10.1090/tran/8930`, Theorem A): for $n \ge 1$, $m \in \mathbb{N}$, and
$\gamma > 0$, there exist $M \in \mathbb{N}$ and $C_{\mathrm{Lip}} \ge 1$ such that every
$1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ with $\mathcal{H}^n(f([0, 1]^{n+m})) \le 1$
decomposes $[0, 1]^{n+m} = (\bigcup_{i=1}^M E_i) \cup G$ into $C_{\mathrm{Lip}}$-Hard Sard sets
$E_i$ and a remainder $G$ with $\mathcal{H}^{n,m}_\infty(f, G) < \gamma$. -/
@[megatheorem_corollary]
theorem davidSchul_hardSard_decomposition {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ (M : ℕ) (CLip : ℝ≥0), 1 ≤ CLip ∧
      ∀ (Y : Type u) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        μH[(n : ℝ)] (f '' closedUnitCube (n + m)) ≤ 1 →
        ∃ (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))))
          (G : Set (EuclideanSpace ℝ (Fin (n + m)))),
          G ⊆ closedUnitCube (n + m) ∧
          (∀ i, IsHardSardSetWith n m f CLip (E i)) ∧
          closedUnitCube (n + m) = (⋃ i, E i) ∪ G ∧
          mappingContent n m f G < ENNReal.ofReal γ := by
  obtain ⟨M, CLip, hC, hproj⟩ := davidSchul_projected_hardSard_decomposition hn m (half_pos hγ)
  obtain ⟨K, _, hred⟩ := hardSard_decomposition_of_projected hn m hγ M hC
  refine ⟨M * K, CLip, hC, fun Y _ _ _ f hf hH1 ↦ ?_⟩
  obtain ⟨E, π, G₀, hG₀, hπ, hHS, hcov, hG₀_mc⟩ := hproj Y f hf
  exact hred Y f hf hH1 E π G₀ hG₀ hπ hHS hcov hG₀_mc

/-- Monotonicity of `euclideanMetricDerivDev` under shrinking the dilation factor `0 < c₁ ≤ c₂`. -/
private lemma euclideanMetricDerivDev_le_of_le {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂)
    (Q : UnitDyadicCube d) :
    euclideanMetricDerivDev f c₁ Q ≤
      ENNReal.ofReal (c₂ / c₁) * euclideanMetricDerivDev f c₂ Q := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hle
  rw [euclideanMetricDerivDev_def, euclideanMetricDerivDev_def, ← mul_assoc]
  have hinv_eq : (ENNReal.ofReal (c₁ * UnitDyadicCube.side Q))⁻¹ =
      ENNReal.ofReal (c₂ / c₁) * (ENNReal.ofReal (c₂ * UnitDyadicCube.side Q))⁻¹ := by
    have hprod : ENNReal.ofReal (c₂ / c₁) * ENNReal.ofReal (c₁ * UnitDyadicCube.side Q) =
        ENNReal.ofReal (c₂ * UnitDyadicCube.side Q) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hc₂.le hc₁.le)]
      congr 1; field_simp [hc₁.ne']
    rw [← hprod, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (div_pos hc₂ hc₁)).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (div_pos hc₂ hc₁)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  rw [hinv_eq]
  refine mul_le_mul_of_nonneg_left (le_iInf fun N ↦ iInf_le_of_le N ?_) zero_le
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  have hx' : x ∈ UnitDyadicCube.closedDilate c₂ Q := fun i ↦
    (hx i).trans (mul_le_mul_of_nonneg_right (by linarith) (UnitDyadicCube.side_nonneg Q))
  have hy' : y ∈ UnitDyadicCube.closedDilate c₂ Q := fun i ↦
    (hy i).trans (mul_le_mul_of_nonneg_right (by linarith) (UnitDyadicCube.side_nonneg Q))
  exact le_iSup₂_of_le x hx' (le_iSup₂_of_le y hy' le_rfl)

/-- **David–Schul Arbitrary-Cover Content Comparability** (G. C. David and R. Schul,
*Quantitative decompositions of Lipschitz mappings into metric spaces*, *Trans. Amer. Math. Soc.*
**376** (2023), `doi:10.1090/tran/8930`, Corollary E): for any $n \ge 1$, $m \in \mathbb{N}$, and
$\delta > 0$, there exists $\delta' > 0$ such that every $1$-Lipschitz map
$f \colon [0, 1]^{n+m} \to Y$ and subset $A \subseteq [0, 1]^{n+m}$ with
$\mathcal{H}^{n,m}_\infty(f, A) \ge \delta$ satisfies
$\hat{\mathcal{H}}^{n,m}_\infty(f, A) \ge \delta'$. -/
@[megatheorem_corollary]
theorem davidSchul_arbMappingContent_pos_of_mappingContent_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
      LipschitzOnWith 1 f (closedUnitCube (n + m)) →
      ∀ A ⊆ closedUnitCube (n + m),
        ENNReal.ofReal δ ≤ mappingContent n m f A →
        ENNReal.ofReal δ' ≤ arbMappingContent n m f A := by
  obtain ⟨M, CLip, hC, hproj⟩ := davidSchul_projected_hardSard_decomposition hn m (half_pos hδ)
  obtain ⟨δ', hδ', hred⟩ := arbMappingContent_pos_of_projected_decomposition hn m hδ M hC
  refine ⟨δ', hδ', fun Y _ f hf A hA hA_mc ↦ ?_⟩
  obtain ⟨E, π, G, hG, hπ, hHS, hcov, hG_mc⟩ := hproj Y f hf
  exact hred Y f hf E π G hG hπ hHS hcov hG_mc A hA hA_mc

/-- **Azzam–Schul Quantitative Metric Differentiation Packing** (J. Azzam and R. Schul,
*A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.* **142** (2014),
`doi:10.1090/s0002-9939-2014-11874-0`, Theorem 1.1): for every $d \ge 1$, $\varepsilon > 0$, and
$C_0 \ge 1$, there exists $C > 0$ such that for every metric space $Y$ and every $1$-Lipschitz map
$f \colon \mathbb{R}^d \to Y$, the sum of volumes of dyadic cubes $Q \subseteq [0, 1]^d$ with
$\mathrm{md}_f(C_0 Q) > \varepsilon$ is bounded by $C$. -/
theorem azzamSchul_metricDerivDev_packing {d : ℕ} (hd : 1 ≤ d) {ε C₀ : ℝ} (hε : 0 < ε)
    (hC₀ : 1 ≤ C₀) :
    ∃ C > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin d) → Y),
      LipschitzWith 1 f →
      (∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < metricDerivDev f C₀ Q},
        volume (UnitDyadicCube.closedSet Q.1)) ≤ ENNReal.ofReal C :=
  metricDerivDev_packing hd hε hC₀

end Pillars

/-! ### Part 2: Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Base case $n = 0$: for every map $f \colon [0, 1]^m \to Y$ into an extended metric space,
$\mathcal{H}^{0,m}_\infty(f, [0, 1]^m) = 1$. -/
theorem mappingContent_zero_left_eq_one (m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (0 + m)) → Y) :
    mappingContent 0 m f (closedUnitCube (0 + m)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hQ :
        closedUnitCube (0 + m) ⊆ UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) :=
      (UnitDyadicCube.closedSet_root (0 + m)).symm.subset
    refine (mappingContent_le_hausdorffContent_mul_side (n := 0) (m := m) f hQ).trans ?_
    have hH :
        hausdorffContent (0 : ℝ) (f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m))) ≤
          1 := by
      have hcov : f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) ⊆
          ⋃ _i ∈ ({0} : Finset ℕ),
            f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) := by
        intro y hy
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact hy
      have hle := hausdorffContent_le_sum_finset (0 : ℝ) (I := ({0} : Finset ℕ))
        (U := fun _ ↦ f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m))) hcov
      refine hle.trans ?_
      simp only [Finset.sum_singleton]
      exact iSup_le fun _ ↦ by simp
    simpa [UnitDyadicCube.side_root] using hH
  · rw [mappingContent_def]
    refine le_iInf fun 𝒞 ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    have hH1 :
        ∀ Q : 𝒞, 1 ≤ hausdorffContent (0 : ℝ) (f '' UnitDyadicCube.closedSet Q.1) := fun Q ↦ by
      rw [hausdorffContent_def]
      refine le_iInf₂ fun t ht ↦ ?_
      obtain ⟨x, hxQ⟩ := UnitDyadicCube.closedSet_nonempty Q.1
      obtain ⟨k, hk⟩ := mem_iUnion.mp (ht ⟨x, hxQ, rfl⟩)
      have hne : (t k).Nonempty := ⟨f x, hk⟩
      calc (1 : ℝ≥0∞) = ⨆ _ : (t k).Nonempty, ediam (t k) ^ (0 : ℝ) := by
            rw [iSup_pos hne, ENNReal.rpow_zero]
        _ ≤ ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ (0 : ℝ) :=
            le_tsum (fun j ↦ ⨆ _ : (t j).Nonempty, ediam (t j) ^ (0 : ℝ)) k
    have hvol_cube : volume (closedUnitCube (0 + m)) = 1 := by
      rw [← UnitDyadicCube.closedSet_root, UnitDyadicCube.volume_closedSet,
        UnitDyadicCube.side_root]
      simp
    have hvol_le :
        volume (closedUnitCube (0 + m)) ≤ ∑' Q : 𝒞, volume (UnitDyadicCube.closedSet Q.1) := by
      calc volume (closedUnitCube (0 + m))
          ≤ volume (⋃ Q : 𝒞, UnitDyadicCube.closedSet Q.1) := by
            refine measure_mono fun x hx ↦ ?_
            obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hx)
            exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
        _ ≤ ∑' Q : 𝒞, volume (UnitDyadicCube.closedSet Q.1) := measure_iUnion_le _
    calc (1 : ℝ≥0∞) = volume (closedUnitCube (0 + m)) := hvol_cube.symm
      _ ≤ ∑' Q : 𝒞, volume (UnitDyadicCube.closedSet Q.1) := hvol_le
      _ = ∑' Q : 𝒞, (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m := by
            refine tsum_congr fun Q ↦ ?_
            rw [UnitDyadicCube.volume_closedSet Q.1,
              ENNReal.ofReal_pow (UnitDyadicCube.side_nonneg Q.1)]
            congr 1
            rw [zero_add]
      _ ≤ ∑' Q : 𝒞, hausdorffContent (0 : ℕ) (f '' UnitDyadicCube.closedSet Q.1) *
            (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m := by
            refine tsum_le_tsum fun Q ↦ ?_
            rw [Nat.cast_zero]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH1 Q) zero_le

/-- For $n \ge 2$, the coordinate projection $\pi_n \colon [0, 1]^{n+m} \to \mathbb{R}^n$ does
not factor through any metric tree. -/
theorem not_factorsThroughTree_splitLeft {n m : ℕ} (hn : 2 ≤ n) :
    ¬ PaperLib.Metric.FactorsThroughTree
        ((closedUnitCube (n + m)).domRestrict (splitLeft n m)) := by
  rintro ⟨T, instT, htree, g, h, Lg, Lh, hg, _, hcomp⟩
  let _ := instT
  let i0 : Fin (n + m) := ⟨0, by omega⟩
  let i1 : Fin (n + m) := ⟨1, by omega⟩
  let p₀ : closedUnitCube (n + m) := ⟨0, zero_mem_closedUnitCube (n + m)⟩
  let p₁_vec : EuclideanSpace ℝ (Fin (n + m)) :=
    WithLp.toLp 2 fun k ↦ if k = i0 ∨ k = i1 then 1 else 0
  have hp₁_mem : p₁_vec ∈ closedUnitCube (n + m) := fun k ↦ by
    dsimp only [p₁_vec]
    split_ifs <;> simp
  let p₁ : closedUnitCube (n + m) := ⟨p₁_vec, hp₁_mem⟩
  let α₁ : ℝ → EuclideanSpace ℝ (Fin (n + m)) := fun t ↦
    WithLp.toLp 2 fun k ↦
      if k = i0 then min 1 (2 * t)
      else if k = i1 then max 0 (2 * t - 1)
      else 0
  let α₂ : ℝ → EuclideanSpace ℝ (Fin (n + m)) := fun t ↦
    WithLp.toLp 2 fun k ↦
      if k = i0 then max 0 (2 * t - 1)
      else if k = i1 then min 1 (2 * t)
      else 0
  have hα₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, α₁ t ∈ closedUnitCube (n + m) := fun t ⟨ht0, ht1⟩ k ↦ by
    dsimp only [α₁]
    split_ifs
    · exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hα₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, α₂ t ∈ closedUnitCube (n + m) := fun t ⟨ht0, ht1⟩ k ↦ by
    dsimp only [α₂]
    split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    · exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hα₁_cont : Continuous α₁ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    split_ifs
    · exact continuous_const.min (continuous_const.mul continuous_id)
    · exact continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
    · exact continuous_const
  have hα₂_cont : Continuous α₂ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    split_ifs
    · exact continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
    · exact continuous_const.min (continuous_const.mul continuous_id)
    · exact continuous_const
  have hu_ne_v : g p₀ ≠ g p₁ := by
    intro heq
    have h0 : splitLeft n m p₀.1 = splitLeft n m p₁.1 := by
      have h1 : h (g p₀) = h (g p₁) := congrArg h heq
      have h2 := congrFun hcomp p₀
      have h3 := congrFun hcomp p₁
      exact h2.trans (h1.trans h3.symm)
    have hc := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
    have hc' : splitLeft n m p₀.1 ⟨0, by omega⟩ = splitLeft n m p₁.1 ⟨0, by omega⟩ := hc
    rw [splitLeft_apply, splitLeft_apply] at hc'
    have : (0 : ℝ) = 1 := by simp [p₀, p₁, p₁_vec, i0] at hc'
    norm_num at this
  obtain ⟨w, hwu, hwv, hgp0⟩ := Metric.IsRealTree.exists_midpoint (g p₀) (g p₁)
  have hL_pos : 0 < dist (g p₀) (g p₁) := dist_pos.mpr hu_ne_v
  let U : Set T := {x | x ≠ w ∧ 0 < Metric.gromovProduct w x (g p₁)}
  let V : Set T := {x | x ≠ w ∧ Metric.gromovProduct w x (g p₁) = 0}
  have hU_open : IsOpen U := by
    have hcont_gp : Continuous (fun x : T ↦ Metric.gromovProduct w x (g p₁)) := by
      simp_rw [Metric.gromovProduct_eq]
      exact (((continuous_dist.comp (continuous_const.prodMk continuous_id)).add
        continuous_const).sub
        (continuous_dist.comp (continuous_id.prodMk continuous_const))).div_const 2
    exact isOpen_ne.inter (isOpen_lt continuous_const hcont_gp)
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxw, hxgp⟩
    refine ⟨dist x w, dist_pos.mpr hxw, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    have hyw_pos : 0 < dist y w := by
      have := dist_triangle x y w
      rw [dist_comm x y] at this
      linarith
    refine ⟨dist_pos.mp hyw_pos, le_antisymm ?_ (Metric.gromovProduct_nonneg w y (g p₁))⟩
    have hxy_pos : 0 < Metric.gromovProduct w x y := by
      rw [Metric.gromovProduct_eq]
      have h1 : dist w x = dist x w := dist_comm w x
      have h2 : dist w y = dist y w := dist_comm w y
      have h3 : dist x y = dist y x := dist_comm x y
      linarith
    have hmin := Metric.IsRealTree.min_le_gromovProduct w x y (g p₁)
    rw [hxgp] at hmin
    rcases min_le_iff.mp hmin with hle | hle
    · linarith
    · exact hle
  have hsep : ∀ (γ : ℝ → closedUnitCube (n + m)), Continuous γ →
      γ 0 = p₀ → γ 1 = p₁ → ∃ t ∈ Ioo (0 : ℝ) 1, g (γ t) = w := by
    intro γ hγ hγ0 hγ1
    by_contra hnot
    push Not at hnot
    have hne_w : ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) ≠ w := fun t ⟨ht0, ht1⟩ ↦ by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · rw [hγ0]; exact fun heq ↦ by rw [heq, dist_self] at hwu; linarith
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · rw [hγ1]
          intro heq
          have hwv' : dist w (g p₁) = dist (g p₀) (g p₁) / 2 := hwv
          rw [heq, dist_self] at hwv'
          have hdw : g p₀ = w := dist_eq_zero.mp (by linarith)
          exact hu_ne_v (hdw.trans heq.symm)
        · exact hnot t ⟨ht0', ht1'⟩
    have hconn : IsPreconnected ((g ∘ γ) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (hg.continuous.comp hγ).continuousOn
    have hsub : (g ∘ γ) '' Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩
      have hgp_nn := Metric.gromovProduct_nonneg w (g (γ t)) (g p₁)
      rcases eq_or_lt_of_le hgp_nn with heq | hlt
      · exact Or.inr ⟨hne_w t ht, heq.symm⟩
      · exact Or.inl ⟨hne_w t ht, hlt⟩
    have hmeetU : ((g ∘ γ) '' Icc (0 : ℝ) 1 ∩ U).Nonempty := by
      refine ⟨g p₁, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ1]⟩, ?_, ?_⟩
      · intro heq
        have hwv' : dist w (g p₁) = dist (g p₀) (g p₁) / 2 := hwv
        rw [heq, dist_self] at hwv'
        have hdw : g p₀ = w := dist_eq_zero.mp (by linarith)
        exact hu_ne_v (hdw.trans heq.symm)
      · rw [Metric.gromovProduct_eq, dist_self, sub_zero, hwv]; linarith
    have hmeetV : ((g ∘ γ) '' Icc (0 : ℝ) 1 ∩ V).Nonempty := by
      refine ⟨g p₀, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hγ0]⟩, ?_, hgp0⟩
      exact fun heq ↦ by rw [heq, dist_self] at hwu; linarith
    obtain ⟨z, _, hzU, hzV⟩ := hconn U V hU_open hV_open hsub hmeetU hmeetV
    linarith [hzU.2, hzV.2]
  let γ₁ : ℝ → closedUnitCube (n + m) := fun t ↦
    ⟨α₁ (max 0 (min 1 t)), hα₁_mem _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let γ₂ : ℝ → closedUnitCube (n + m) := fun t ↦
    ⟨α₂ (max 0 (min 1 t)), hα₂_mem _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hγ₁_cont : Continuous γ₁ :=
    Continuous.subtype_mk
      (hα₁_cont.comp (continuous_const.max (continuous_const.min continuous_id))) _
  have hγ₂_cont : Continuous γ₂ :=
    Continuous.subtype_mk
      (hα₂_cont.comp (continuous_const.max (continuous_const.min continuous_id))) _
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hγ₁0 : γ₁ 0 = p₀ := by
    ext k; dsimp only [γ₁, α₁, p₀]; split_ifs <;> norm_num
  have hγ₁1 : γ₁ 1 = p₁ := by
    ext k
    dsimp only [γ₁, α₁, p₁, p₁_vec]
    by_cases hk0 : k = i0
    · subst hk0; simp
    · by_cases hk1 : k = i1
      · subst hk1; simp [hi01.symm]; norm_num
      · simp [hk0, hk1]
  have hγ₂0 : γ₂ 0 = p₀ := by
    ext k; dsimp only [γ₂, α₂, p₀]; split_ifs <;> norm_num
  have hγ₂1 : γ₂ 1 = p₁ := by
    ext k
    dsimp only [γ₂, α₂, p₁, p₁_vec]
    by_cases hk0 : k = i0
    · subst hk0; simp; norm_num
    · by_cases hk1 : k = i1
      · subst hk1; simp [hi01.symm]
      · simp [hk0, hk1]
  obtain ⟨t₁, ht₁, hgw₁⟩ := hsep γ₁ hγ₁_cont hγ₁0 hγ₁1
  obtain ⟨t₂, ht₂, hgw₂⟩ := hsep γ₂ hγ₂_cont hγ₂0 hγ₂1
  have hpi_eq : splitLeft n m (γ₁ t₁).1 = splitLeft n m (γ₂ t₂).1 := by
    have h1 : h (g (γ₁ t₁)) = h (g (γ₂ t₂)) := by rw [hgw₁, hgw₂]
    exact (congrFun hcomp (γ₁ t₁)).trans (h1.trans (congrFun hcomp (γ₂ t₂)).symm)
  have hc0 : splitLeft n m (γ₁ t₁).1 ⟨0, by omega⟩ = splitLeft n m (γ₂ t₂).1 ⟨0, by omega⟩ :=
    congrFun (congrArg WithLp.ofLp hpi_eq) ⟨0, by omega⟩
  have hc1 : splitLeft n m (γ₁ t₁).1 ⟨1, by omega⟩ = splitLeft n m (γ₂ t₂).1 ⟨1, by omega⟩ :=
    congrFun (congrArg WithLp.ofLp hpi_eq) ⟨1, by omega⟩
  rw [splitLeft_apply, splitLeft_apply] at hc0 hc1
  have hclamp₁ : max 0 (min 1 t₁) = t₁ := by
    rw [min_eq_right ht₁.2.le, max_eq_right ht₁.1.le]
  have hclamp₂ : max 0 (min 1 t₂) = t₂ := by
    rw [min_eq_right ht₂.2.le, max_eq_right ht₂.1.le]
  have heq0 : min 1 (2 * t₁) = max 0 (2 * t₂ - 1) := by
    simpa [γ₁, γ₂, α₁, α₂, hclamp₁, hclamp₂, i0] using hc0
  have heq1 : max 0 (2 * t₁ - 1) = min 1 (2 * t₂) := by
    simpa [γ₁, γ₂, α₁, α₂, hclamp₁, hclamp₂, i0, i1, hi01.symm] using hc1
  rcases le_or_gt (2 * t₁) 1 with h1 | h1
  · have hmax1 : max 0 (2 * t₁ - 1) = 0 := max_eq_left (by linarith)
    rw [hmax1] at heq1
    have : 2 * t₂ ≤ 0 := by
      rcases min_cases (1 : ℝ) (2 * t₂) with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    linarith [ht₂.1]
  · have hmin1 : min 1 (2 * t₁) = 1 := min_eq_left h1.le
    rw [hmin1] at heq0
    have : 1 ≤ 2 * t₂ - 1 := by
      rcases max_cases (0 : ℝ) (2 * t₂ - 1) with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    linarith [ht₂.2]

/-- Dimension sharpness ($n = 1$) for Esmayli–Hajłasz: the coordinate projection
$\pi_1 \colon [0, 1]^{1+m} \to \mathbb{R}^1$ factors through the metric tree $[0, 1]$ by
$1$-Lipschitz maps, yet $\mathcal{H}^{1,m}_\infty(\pi_1, [0, 1]^{1+m}) = 1 > 0$. -/
theorem splitLeft_one_factorsThroughTree_and_content_eq_one (m : ℕ) :
    PaperLib.Metric.FactorsThroughTreeWith 1
      ((closedUnitCube (1 + m)).domRestrict (splitLeft 1 m)) ∧
    mappingContent 1 m (splitLeft 1 m) (closedUnitCube (1 + m)) = 1 := by
  constructor
  · refine ⟨Icc (0 : ℝ) 1, inferInstance, inferInstance,
      fun x ↦ ⟨x.1 0, x.2 0⟩,
      fun t ↦ WithLp.toLp 2 fun _ ↦ t.1, ?_, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul]
      have hcoord := PiLp.norm_apply_le (x.1 - y.1) (0 : Fin (1 + m))
      simpa [Subtype.dist_eq, dist_eq_norm] using hcoord
    · refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq]
      simp [Real.dist_eq, Subtype.dist_eq, Real.sqrt_sq_eq_abs]
    · ext x i
      fin_cases i
      rfl
  · refine le_antisymm ?_ (one_le_mappingContent_splitLeft 1 m)
    simpa using mappingContent_splitLeft_le 1 m

/-- Sharpness of positive mapping content in `davidSchul_exists_goodCube`: for $n \ge 1$, any
real parameter $c$, and any constant map $f \equiv y_0$, no dyadic cube $Q$, seminorm $N$, and
$n$-dimensional subspace $P$ can satisfy
$|d(f(x), f(y)) - N(x - y)| < (c / 6) \cdot (3\,\mathrm{side}(Q))$ on $3Q \cap [0, 1]^{n+m}$
together with $N(v) \ge c\|v\|$ on $P$. -/
theorem not_goodCube_of_const {n m : ℕ} (hn : 1 ≤ n) {Y : Type*} [MetricSpace Y] (y₀ : Y)
    (c : ℝ) :
    ¬ ∃ (Q : UnitDyadicCube (n + m))
      (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
      (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m)))),
      Module.finrank ℝ P = n ∧
      (∀ x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
        ∀ y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
        |dist y₀ y₀ - N (x - y)| < (c / 6) * (3 * UnitDyadicCube.side Q)) ∧
      (∀ v ∈ P, c * ‖v‖ ≤ N v) := by
  rintro ⟨Q, N, P, hPdim, happrox, hcoerc⟩
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hPdim
    omega
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin (n + m)) := ‖v‖⁻¹ • v
  have huP : u ∈ P := P.smul_mem _ hvP
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let y : EuclideanSpace ℝ (Fin (n + m)) :=
    UnitDyadicCube.center Q + (UnitDyadicCube.side Q / 2) • u
  have hy_in_Q : y ∈ UnitDyadicCube.closedSet Q := by
    intro k
    have hk_le : |u k| ≤ 1 := by
      have h := PiLp.norm_apply_le u k
      simpa [hu_norm] using h
    have hside_pos : 0 < UnitDyadicCube.side Q := UnitDyadicCube.side_pos Q
    have hprod : |(UnitDyadicCube.side Q / 2) * u k| ≤ UnitDyadicCube.side Q / 2 := by
      rw [abs_mul, abs_of_pos (half_pos hside_pos)]
      nlinarith
    have habs := abs_le.mp hprod
    change (Q.coord k : ℝ) * UnitDyadicCube.side Q ≤
        UnitDyadicCube.center Q k + (UnitDyadicCube.side Q / 2) * u k ∧
      UnitDyadicCube.center Q k + (UnitDyadicCube.side Q / 2) * u k ≤
        ((Q.coord k : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q
    simp only [UnitDyadicCube.center_apply]
    exact ⟨by linarith, by linarith⟩
  have hx_mem :
      UnitDyadicCube.center Q ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
    ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q
        (UnitDyadicCube.center_mem_closedSet Q),
      UnitDyadicCube.closedSet_subset_closedUnitCube Q (UnitDyadicCube.center_mem_closedSet Q)⟩
  have hy_mem : y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
    ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q hy_in_Q,
      UnitDyadicCube.closedSet_subset_closedUnitCube Q hy_in_Q⟩
  have h1 := happrox y hy_mem (UnitDyadicCube.center Q) hx_mem
  have hsub : y - UnitDyadicCube.center Q = (UnitDyadicCube.side Q / 2) • u := by simp [y]
  rw [dist_self, zero_sub, abs_neg, abs_of_nonneg (apply_nonneg N _), hsub,
    map_smul_eq_mul, Real.norm_of_nonneg (half_pos (UnitDyadicCube.side_pos Q)).le] at h1
  have h2 : c ≤ N u := by simpa [hu_norm] using hcoerc u huP
  have h3 : (UnitDyadicCube.side Q / 2) * c ≤ (UnitDyadicCube.side Q / 2) * N u :=
    mul_le_mul_of_nonneg_left h2 (half_pos (UnitDyadicCube.side_pos Q)).le
  linarith [UnitDyadicCube.side_pos Q]

/-- Unconditional special case of `davidSchul_projected_hardSard_decomposition` beyond Theorem A:
for $f = \mathrm{id} \colon [0, 1]^2 \to [0, 1]^2$ ($n = 1, m = 1$), the single projection
$\pi_0 = \mathrm{splitLeft}\,1\,1$ yields a global $2$-Hard Sard decomposition with empty remainder.
-/
private lemma projected_hardSard_id_witness {γ : ℝ} (hγ : 0 < γ) :
    ∃ (E : Fin 1 → Set (EuclideanSpace ℝ (Fin (1 + 1))))
      (π : Fin 1 → EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1))
      (G : Set (EuclideanSpace ℝ (Fin (1 + 1)))),
      G ⊆ closedUnitCube (1 + 1) ∧
      (∀ i, LipschitzWith 1 (π i)) ∧
      (∀ i, IsHardSardSetWith 1 1 (π i ∘ id) 2 (E i)) ∧
      closedUnitCube (1 + 1) = (⋃ i, E i) ∪ G ∧
      mappingContent 1 1 id G < ENNReal.ofReal γ := by
  refine ⟨fun _ ↦ closedUnitCube (1 + 1), fun _ ↦ splitLeft 1 1, ∅, empty_subset _,
    fun _ ↦ lipschitzWith_splitLeft 1 1,
    fun _ ↦ ⟨Homeomorph.refl _, isHardSardPairWith_splitLeft 1 1⟩,
    by ext x; simp, by rw [mappingContent_empty]; exact ENNReal.ofReal_pos.mpr hγ⟩

/-- Sharpness of `0 < γ` in `davidSchul_projected_hardSard_decomposition`: for any $\gamma \le 0$,
no remainder set $G$ can satisfy $\mathcal{H}^{n,m}_\infty(f, G) < \mathrm{ofReal}(\gamma)$. -/
private lemma not_projected_hardSard_remainder_of_nonpos {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (G : Set (EuclideanSpace ℝ (Fin (n + m))))
    {γ : ℝ} (hγ : γ ≤ 0) : ¬ (mappingContent n m f G < ENNReal.ofReal γ) := by
  rw [ENNReal.ofReal_of_nonpos hγ]
  exact not_lt_zero

end Witnesses

/-! ### Part 3: Auxiliary Scaling and $n = 0$ Reductions -/

section ScalingAndZeroLeftHelpers

/-- Rescaled metric space wrapper carrying `r * dist x y` for a positive scale factor `0 < r`. -/
private structure RescaledMetric (Y : Type*) where
  val : Y

@[instance_reducible]
private noncomputable def instMetricSpaceRescaledMetric {Y : Type*} [MetricSpace Y] {r : ℝ}
    (hr : 0 < r) : MetricSpace (RescaledMetric Y) :=
  let d : RescaledMetric Y → RescaledMetric Y → ℝ := fun x y ↦ r * dist x.val y.val
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by dsimp [d]; rw [dist_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp [d]; nlinarith [dist_triangle x.val y.val z.val]
  { dist := d, dist_self := hd_self, dist_comm := hd_comm, dist_triangle := hd_tri
    toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri, uniformity_dist := rfl
    toBornology := Bornology.ofDist d hd_comm hd_tri, cobounded_sets := rfl
    eq_of_dist_eq_zero := fun {x y} h0 ↦ by
      dsimp [d] at h0
      exact congrArg RescaledMetric.mk
        (dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr.ne')) }

/-- Embedding a dyadic cube `Q : UnitDyadicCube d` into generation `Q.level + M` inside
`[1/4, 3/4]^d` (`M ≥ 2`) via `u ↦ 2^{-M} u + 1/4`. -/
private def shiftScaleCube {d : ℕ} (M : ℕ) (hM : 2 ≤ M) (Q : UnitDyadicCube d) :
    UnitDyadicCube d where
  level := Q.level + M
  coord i := ⟨(Q.coord i : ℕ) + 2 ^ (Q.level + M - 2), by
    have h1 : (Q.coord i : ℕ) < 2 ^ Q.level := (Q.coord i).isLt
    have hexp : 2 ^ (Q.level + M) = 4 * 2 ^ (Q.level + M - 2) := by
      conv_lhs => rw [show Q.level + M = (Q.level + M - 2) + 2 by omega]
      rw [pow_add]
      ring
    have hle_q : 2 ^ Q.level ≤ 2 ^ (Q.level + M - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩

private lemma shiftScaleCube_injective {d M : ℕ} (hM : 2 ≤ M) :
    Function.Injective (shiftScaleCube (d := d) M hM) := by
  intro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ hEq
  have hl : l₁ = l₂ := by
    have := congrArg UnitDyadicCube.level hEq; dsimp [shiftScaleCube] at this; omega
  subst hl
  congr 1; ext i
  have hc := congrArg (fun R : UnitDyadicCube d ↦ (R.coord i : ℕ)) hEq
  dsimp [shiftScaleCube] at hc; omega

private lemma shiftScaleCube_side {d M : ℕ} (hM : 2 ≤ M) (Q : UnitDyadicCube d) :
    UnitDyadicCube.side (shiftScaleCube M hM Q) =
      (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.side Q := by
  rw [UnitDyadicCube.side_def, UnitDyadicCube.side_def]
  dsimp [shiftScaleCube]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma shiftScaleCube_volume {d M : ℕ} (hM : 2 ≤ M) (Q : UnitDyadicCube d) :
    volume (UnitDyadicCube.closedSet Q) =
      ENNReal.ofReal (((2 : ℝ) ^ M) ^ d) *
        volume (UnitDyadicCube.closedSet (shiftScaleCube M hM Q)) := by
  rw [UnitDyadicCube.volume_closedSet Q,
    UnitDyadicCube.volume_closedSet (shiftScaleCube M hM Q), shiftScaleCube_side hM Q,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, ← mul_assoc, ← mul_pow]
  have hcancel : (2 : ℝ) ^ M * (2 : ℝ) ^ (-(M : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [hcancel, one_pow, one_mul]

private lemma shiftScaleCube_center_apply {d M : ℕ} (hM : 2 ≤ M) (Q : UnitDyadicCube d)
    (i : Fin d) :
    UnitDyadicCube.center (shiftScaleCube M hM Q) i =
      (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.center Q i + 1 / 4 := by
  rw [UnitDyadicCube.center_apply, shiftScaleCube_side hM Q]
  dsimp [shiftScaleCube]
  push_cast
  have hpow :
      (2 : ℝ) ^ (Q.level + M - 2) * ((2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.side Q) = 1 / 4 := by
    rw [UnitDyadicCube.side_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show ((Q.level + M - 2 : ℕ) : ℤ) + (-(M : ℤ) + -(Q.level : ℤ)) = -2 by omega]
    norm_num
  calc ((Q.coord i : ℝ) + (2 : ℝ) ^ (Q.level + M - 2) + 1 / 2) *
          ((2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.side Q)
      = (2 : ℝ) ^ (-(M : ℤ)) * (((Q.coord i : ℝ) + 1 / 2) * UnitDyadicCube.side Q) +
          (2 : ℝ) ^ (Q.level + M - 2) * ((2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.side Q) := by ring
    _ = (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.center Q i + 1 / 4 := by
        rw [hpow, UnitDyadicCube.center_apply]

/-- When `4 * (C₀ + 2) ≤ 2 ^ M` and `2 ≤ M`, the full `C₀`-dilate of `shiftScaleCube M hM Q` is
contained in `closedUnitCube d`. -/
private lemma shiftScaleCube_closedDilate_subset_closedUnitCube {d M : ℕ} (hM : 2 ≤ M)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hM_bound : 4 * (C₀ + 2) ≤ (2 : ℝ) ^ M) (Q : UnitDyadicCube d) :
    UnitDyadicCube.closedDilate C₀ (shiftScaleCube M hM Q) ⊆ closedUnitCube d := by
  intro u hu i
  have hui := hu i
  rw [shiftScaleCube_center_apply hM Q i, shiftScaleCube_side hM Q] at hui
  have hQ_cube :=
    UnitDyadicCube.closedSet_subset_closedUnitCube Q (UnitDyadicCube.center_mem_closedSet Q) i
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2M_inv : (2 : ℝ) ^ (-(M : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hrad :
      (C₀ / 2) * ((2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.side Q) ≤ C₀ / (2 * (2 : ℝ) ^ M) := by
    rw [h2M_inv]
    have hside1 := UnitDyadicCube.side_le_one Q
    calc (C₀ / 2) * (((2 : ℝ) ^ M)⁻¹ * UnitDyadicCube.side Q)
        ≤ (C₀ / 2) * (((2 : ℝ) ^ M)⁻¹ * 1) := by gcongr
      _ = C₀ / (2 * (2 : ℝ) ^ M) := by ring
  have hcenter_lo : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.center Q i + 1 / 4 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.center Q i :=
      mul_nonneg (by positivity) hQ_cube.1
    linarith
  have hcenter_hi :
      (2 : ℝ) ^ (-(M : ℤ)) * UnitDyadicCube.center Q i + 1 / 4 ≤ ((2 : ℝ) ^ M)⁻¹ + 1 / 4 := by
    rw [h2M_inv]
    have hle : ((2 : ℝ) ^ M)⁻¹ * UnitDyadicCube.center Q i ≤ ((2 : ℝ) ^ M)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hQ_cube.2 (by positivity)
    linarith
  have hrad_small : C₀ / (2 * (2 : ℝ) ^ M) + ((2 : ℝ) ^ M)⁻¹ ≤ 1 / 4 := by
    rw [← one_div ((2 : ℝ) ^ M), div_add_div _ _ (by positivity) h2M_pos.ne',
      div_le_iff₀ (by positivity)]
    nlinarith
  have habs := abs_le.mp (hui.trans hrad)
  exact ⟨by linarith, by linarith⟩

end ScalingAndZeroLeftHelpers

/-! ### Part 4: Ergonomic Corollaries (`@[megatheorem_corollary]`) -/

section PillarCorollaries

universe u

/-- Qualitative equivalence of Esmayli–Hajłasz: a Lipschitz map on $[0, 1]^{2+m}$ has zero
$(2, m)$-mapping content if and only if its restriction to $[0, 1]^{2+m}$ factors through a
metric tree. -/
@[megatheorem_corollary]
theorem esmayliHajlasz_factorsThroughTree_iff (m : ℕ) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (2 + m)) → Y} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closedUnitCube (2 + m))) :
    mappingContent 2 m f (closedUnitCube (2 + m)) = 0 ↔
      PaperLib.Metric.FactorsThroughTree ((closedUnitCube (2 + m)).domRestrict f) :=
  (esmayliHajlasz_tree_factorization m hf).1

/-- Quantitative $1$-Lipschitz tree factorization from vanishing $(2, m)$-mapping content. -/
@[megatheorem_corollary]
theorem esmayliHajlasz_factorsThroughTreeWith_one (m : ℕ) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (2 + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (2 + m)))
    (h0 : mappingContent 2 m f (closedUnitCube (2 + m)) = 0) :
    PaperLib.Metric.FactorsThroughTreeWith 1 ((closedUnitCube (2 + m)).domRestrict f) :=
  (esmayliHajlasz_tree_factorization m hf).2 hf h0

/-- Any map on $[0, 1]^{2+m}$ whose restriction factors through a metric tree has vanishing
$(2, m)$-mapping content. -/
@[megatheorem_corollary]
theorem esmayliHajlasz_mappingContent_eq_zero_of_factorsThroughTree (m : ℕ) {Y : Type u}
    [MetricSpace Y] {f : EuclideanSpace ℝ (Fin (2 + m)) → Y}
    (hfac : PaperLib.Metric.FactorsThroughTree ((closedUnitCube (2 + m)).domRestrict f)) :
    mappingContent 2 m f (closedUnitCube (2 + m)) = 0 := by
  obtain ⟨T, instT, _, g, h, Lg, Lh, hg, hh, hcomp⟩ := hfac
  let _ := instT
  have hf_lip : LipschitzOnWith (Lh * Lg) f (closedUnitCube (2 + m)) := by
    intro x hx y hy
    have hcomp_lip : LipschitzWith (Lh * Lg) ((closedUnitCube (2 + m)).domRestrict f) := by
      rw [hcomp]; exact hh.comp hg
    exact hcomp_lip ⟨x, hx⟩ ⟨y, hy⟩
  exact (esmayliHajlasz_factorsThroughTree_iff m hf_lip).2
    ⟨T, instT, ‹_›, g, h, Lg, Lh, hg, hh, hcomp⟩

/-- **Azzam–Schul Quantitative Metric Differentiation Packing (All Dimensions and Scales)**
(derived from J. Azzam and R. Schul, *A quantitative metric differentiation theorem*,
*Proc. Amer. Math. Soc.* **142** (2014), `doi:10.1090/s0002-9939-2014-11874-0`, Theorem 1.1):
for every $d \in \mathbb{N}$, $\varepsilon > 0$, and $C_0 > 0$, there exists $C > 0$ such that
for every metric space $Y$ and every $1$-Lipschitz map $f \colon \mathbb{R}^d \to Y$, the sum of
volumes of dyadic cubes $Q \subseteq [0, 1]^d$ whose unclipped Euclidean metric derivative
deviation satisfies $\mathrm{md}_f(C_0 Q) > \varepsilon$ is bounded by $C$. -/
theorem azzamSchul_euclideanMetricDerivDev_packing (d : ℕ) {ε C₀ : ℝ} (hε : 0 < ε)
    (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin d) → Y),
      LipschitzWith 1 f →
      (∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q},
        volume (UnitDyadicCube.closedSet Q.1)) ≤ ENNReal.ofReal C := by
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨1, one_pos, fun Y _ f _ ↦ ?_⟩
    have hempty : IsEmpty {Q : UnitDyadicCube 0 //
        ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q} := ⟨fun ⟨Q, hQ⟩ ↦ by
      have h0 : euclideanMetricDerivDev f C₀ Q = 0 := by
        rw [euclideanMetricDerivDev_def]
        have hzero_inf : (⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin 0)),
            ⨆ x ∈ UnitDyadicCube.closedDilate C₀ Q,
              ⨆ y ∈ UnitDyadicCube.closedDilate C₀ Q,
                ENNReal.ofReal |dist (f x) (f y) - N (x - y)|) ≤ 0 := by
          refine iInf_le_of_le 0 (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ?_)
          simp [Subsingleton.elim x y]
        rw [nonpos_iff_eq_zero.mp hzero_inf, mul_zero]
      rw [h0] at hQ
      exact not_lt_of_ge zero_le ((ENNReal.ofReal_pos.mpr hε).trans hQ)⟩
    simp
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  let C₁ : ℝ := max C₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hC₀_le_C₁ : C₀ ≤ C₁ := le_max_left C₀ 1
  let ε₁ : ℝ := (C₀ / C₁) * ε
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (4 * (C₁ + 2)) (by norm_num : (1 : ℝ) < 2)
  let M : ℕ := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM_bound : 4 * (C₁ + 2) ≤ (2 : ℝ) ^ M :=
    hM₀.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  obtain ⟨C_base, hC_base_pos, hpack⟩ := azzamSchul_metricDerivDev_packing hd hε₁_pos hC₁_ge1
  let scaleVol : ℝ := ((2 : ℝ) ^ M) ^ d
  have hscaleVol_pos : 0 < scaleVol := by positivity
  refine ⟨scaleVol * C_base, mul_pos hscaleVol_pos hC_base_pos, fun Y _ f hf_lip ↦ ?_⟩
  let r : ℝ := (2 : ℝ) ^ (-(M : ℤ))
  have hr_pos : 0 < r := by positivity
  have hr_mul : r * (2 : ℝ) ^ M = 1 := by
    dsimp only [r]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  let instRY : MetricSpace (RescaledMetric Y) := instMetricSpaceRescaledMetric hr_pos
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ M * (u i - 1 / 4)
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ r * x i + 1 / 4
  have hT_Tinv : ∀ x, T (Tinv x) = x := fun x ↦ by
    ext i; change (2 : ℝ) ^ M * ((r * x i + 1 / 4) - 1 / 4) = x i
    calc (2 : ℝ) ^ M * ((r * x i + 1 / 4) - 1 / 4) = (r * (2 : ℝ) ^ M) * x i := by ring
      _ = x i := by rw [hr_mul, one_mul]
  let fScaled : EuclideanSpace ℝ (Fin d) → RescaledMetric Y := fun u ↦ ⟨f (T u)⟩
  have hfScaled_lip : @LipschitzWith _ _ _ instRY.toPseudoEMetricSpace 1 fScaled := by
    let _ := instRY
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul]; change r * dist (f (T u)) (f (T v)) ≤ dist u v
    have h1 : dist (f (T u)) (f (T v)) ≤ dist (T u) (T v) := by
      simpa using hf_lip.dist_le_mul (T u) (T v)
    have h2 : dist (T u) (T v) = (2 : ℝ) ^ M * dist u v := by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      have hsum : (∑ i : Fin d, dist (T u i) (T v i) ^ 2) =
          ((2 : ℝ) ^ M) ^ 2 * ∑ i : Fin d, dist (u i) (v i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, Real.dist_eq]
        change |(2 : ℝ) ^ M * (u i - 1 / 4) - (2 : ℝ) ^ M * (v i - 1 / 4)| ^ 2 = _
        rw [show (2 : ℝ) ^ M * (u i - 1 / 4) - (2 : ℝ) ^ M * (v i - 1 / 4) =
          (2 : ℝ) ^ M * (u i - v i) by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), mul_pow]
      rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc r * dist (f (T u)) (f (T v))
        ≤ r * ((2 : ℝ) ^ M * dist u v) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hr_pos.le
      _ = (r * (2 : ℝ) ^ M) * dist u v := by ring
      _ = dist u v := by rw [hr_mul, one_mul]
  have hbad_imp : ∀ Q : UnitDyadicCube d,
      ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q →
      ENNReal.ofReal ε₁ <
        @metricDerivDev d (RescaledMetric Y) instRY.toPseudoMetricSpace
          fScaled C₁ (shiftScaleCube M hM2 Q) := by
    intro Q hQ
    have hQ₁ : ENNReal.ofReal ε₁ < euclideanMetricDerivDev f C₁ Q := by
      by_contra hle; push Not at hle
      have hprod_le : euclideanMetricDerivDev f C₀ Q ≤
          ENNReal.ofReal (C₁ / C₀) * ENNReal.ofReal ε₁ :=
        (euclideanMetricDerivDev_le_of_le f hC₀ hC₀_le_C₁ Q).trans
          (mul_le_mul_of_nonneg_left hle zero_le)
      have heq_ε : ENNReal.ofReal (C₁ / C₀) * ENNReal.ofReal ε₁ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (div_nonneg hC₁_pos.le hC₀.le)]
        congr 1; dsimp only [ε₁]; field_simp [hC₀.ne', hC₁_pos.ne']
      rw [heq_ε] at hprod_le; exact not_lt_of_ge hprod_le hQ
    by_contra hnot; push Not at hnot
    let _ := instRY
    set Q' := shiftScaleCube M hM2 Q
    have hex_η : ∃ η : ℝ, ε₁ < η ∧ ENNReal.ofReal η < euclideanMetricDerivDev f C₁ Q := by
      by_cases htop : euclideanMetricDerivDev f C₁ Q = ⊤
      · exact ⟨ε₁ + 1, by linarith, by simp [htop]⟩
      · set val := (euclideanMetricDerivDev f C₁ Q).toReal
        have hval_pos : 0 < val :=
          ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hε₁_pos).trans hQ₁).ne' htop
        have hgt : ε₁ < val := by
          have h1 := hQ₁; rw [← ENNReal.ofReal_toReal htop] at h1
          exact (ENNReal.ofReal_lt_ofReal_iff hval_pos).mp h1
        refine ⟨(ε₁ + val) / 2, by linarith, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hval_pos).mpr (by linarith)
    obtain ⟨η, hη_gt, hη_lt⟩ := hex_η
    have hdev_lt : metricDerivDev fScaled C₁ Q' < ENNReal.ofReal η :=
      hnot.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hε₁_pos.trans hη_gt)).mpr hη_gt)
    obtain ⟨N', hN'⟩ := exists_seminorm_of_metricDerivDev_lt hC₁_pos hdev_lt
    have hQ'_sub : UnitDyadicCube.closedDilate C₁ Q' ⊆ closedUnitCube d :=
      shiftScaleCube_closedDilate_subset_closedUnitCube hM2 hC₁_pos.le hM_bound Q
    have hTinv_mem : ∀ z ∈ UnitDyadicCube.closedDilate C₁ Q,
        Tinv z ∈ UnitDyadicCube.closedDilate C₁ Q' ∩ closedUnitCube d := fun z hz ↦ by
      have hmem : Tinv z ∈ UnitDyadicCube.closedDilate C₁ Q' := fun i ↦ by
        rw [shiftScaleCube_center_apply hM2 Q i, shiftScaleCube_side hM2 Q]
        change |(r * z i + 1 / 4) - (r * UnitDyadicCube.center Q i + 1 / 4)| ≤
          (C₁ / 2) * (r * UnitDyadicCube.side Q)
        rw [show (r * z i + 1 / 4) - (r * UnitDyadicCube.center Q i + 1 / 4) =
            r * (z i - UnitDyadicCube.center Q i) by ring,
          abs_mul, abs_of_pos hr_pos]
        calc r * |z i - UnitDyadicCube.center Q i|
            ≤ r * ((C₁ / 2) * UnitDyadicCube.side Q) := mul_le_mul_of_nonneg_left (hz i) hr_pos.le
          _ = (C₁ / 2) * (r * UnitDyadicCube.side Q) := by ring
      exact ⟨hmem, hQ'_sub hmem⟩
    have hN_scaled_bound : euclideanMetricDerivDev f C₁ Q ≤ ENNReal.ofReal η := by
      rw [euclideanMetricDerivDev_def]
      have hside_pos : 0 < C₁ * UnitDyadicCube.side Q :=
        mul_pos hC₁_pos (UnitDyadicCube.side_pos Q)
      have hinv_le : (⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
          ⨆ x ∈ UnitDyadicCube.closedDilate C₁ Q, ⨆ y ∈ UnitDyadicCube.closedDilate C₁ Q,
            ENNReal.ofReal |dist (f x) (f y) - N (x - y)|) ≤
          ENNReal.ofReal (η * (C₁ * UnitDyadicCube.side Q)) := by
        refine iInf_le_of_le N' (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
        have h1 := hN' (Tinv x) (hTinv_mem x hx) (Tinv y) (hTinv_mem y hy)
        rw [shiftScaleCube_side hM2 Q] at h1
        have hdist_eq : @dist (RescaledMetric Y) instRY.toDist
            (fScaled (Tinv x)) (fScaled (Tinv y)) = r * dist (f x) (f y) := by
          change r * dist (f (T (Tinv x))) (f (T (Tinv y))) = r * dist (f x) (f y)
          rw [hT_Tinv x, hT_Tinv y]
        have hdiff_vec : Tinv x - Tinv y = r • (x - y) := by
          ext i; change (r * x i + 1 / 4) - (r * y i + 1 / 4) = r * (x i - y i); ring
        have hN_eq : N' (Tinv x - Tinv y) = r * N' (x - y) := by
          rw [hdiff_vec, map_smul_eq_mul, Real.norm_of_nonneg hr_pos.le]
        rw [hdist_eq, hN_eq, ← mul_sub, abs_mul, abs_of_pos hr_pos] at h1
        refine ENNReal.ofReal_le_ofReal ?_
        calc |dist (f x) (f y) - N' (x - y)|
            = (2 : ℝ) ^ M * (r * |dist (f x) (f y) - N' (x - y)|) := by
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ M) r, hr_mul, one_mul]
          _ ≤ (2 : ℝ) ^ M * (η * (C₁ * (r * UnitDyadicCube.side Q))) :=
              mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ = (r * (2 : ℝ) ^ M) * (η * (C₁ * UnitDyadicCube.side Q)) := by ring
          _ = η * (C₁ * UnitDyadicCube.side Q) := by rw [hr_mul, one_mul]
      calc (ENNReal.ofReal (C₁ * UnitDyadicCube.side Q))⁻¹ *
              (⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
                ⨆ x ∈ UnitDyadicCube.closedDilate C₁ Q, ⨆ y ∈ UnitDyadicCube.closedDilate C₁ Q,
                  ENNReal.ofReal |dist (f x) (f y) - N (x - y)|)
          ≤ (ENNReal.ofReal (C₁ * UnitDyadicCube.side Q))⁻¹ *
              ENNReal.ofReal (η * (C₁ * UnitDyadicCube.side Q)) :=
            mul_le_mul_of_nonneg_left hinv_le zero_le
        _ = (ENNReal.ofReal (C₁ * UnitDyadicCube.side Q))⁻¹ *
              (ENNReal.ofReal η * ENNReal.ofReal (C₁ * UnitDyadicCube.side Q)) := by
            rw [ENNReal.ofReal_mul (hε₁_pos.trans hη_gt).le]
        _ = ENNReal.ofReal η := by
            rw [mul_comm (ENNReal.ofReal η), ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hside_pos).ne' ENNReal.ofReal_ne_top,
              one_mul]
    exact not_lt_of_ge hN_scaled_bound hη_lt
  let ι : {Q : UnitDyadicCube d // ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q} →
      {R : UnitDyadicCube d //
        ENNReal.ofReal ε₁ <
          @metricDerivDev d (RescaledMetric Y) instRY.toPseudoMetricSpace fScaled C₁ R} :=
    fun Q ↦ ⟨shiftScaleCube M hM2 Q.1, hbad_imp Q.1 Q.2⟩
  have hι_inj : Function.Injective ι := fun Q₁ Q₂ hEq ↦
    Subtype.ext (shiftScaleCube_injective hM2 (congrArg Subtype.val hEq))
  have hsum_scaled := @hpack (RescaledMetric Y) instRY fScaled hfScaled_lip
  calc (∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q},
          volume (UnitDyadicCube.closedSet Q.1))
      = ∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q},
          ENNReal.ofReal scaleVol * volume (UnitDyadicCube.closedSet (ι Q).1) :=
        tsum_congr fun Q ↦ shiftScaleCube_volume hM2 Q.1
    _ = ENNReal.ofReal scaleVol *
          ∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < euclideanMetricDerivDev f C₀ Q},
            volume (UnitDyadicCube.closedSet (ι Q).1) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal scaleVol *
          ∑' R : {R : UnitDyadicCube d //
            ENNReal.ofReal ε₁ <
              @metricDerivDev d (RescaledMetric Y) instRY.toPseudoMetricSpace fScaled C₁ R},
            volume (UnitDyadicCube.closedSet R.1) :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective hι_inj fun R ↦ volume (UnitDyadicCube.closedSet R.1))
          zero_le
    _ ≤ ENNReal.ofReal scaleVol * ENNReal.ofReal C_base :=
        mul_le_mul_of_nonneg_left hsum_scaled zero_le
    _ = ENNReal.ofReal (scaleVol * C_base) := (ENNReal.ofReal_mul hscaleVol_pos.le).symm

/-- **David–Schul Hard Sard Decomposition Theorem (All Non-Negative Dimensions)**:
for all $n, m \in \mathbb{N}$ and $\gamma > 0$, there exist $M \in \mathbb{N}$ and
$C_{\mathrm{Lip}} \ge 1$ such that every $1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ with
$\mathcal{H}^n(f([0, 1]^{n+m})) \le 1$ decomposes
$[0, 1]^{n+m} = (\bigcup_{i=1}^M E_i) \cup G$ into $C_{\mathrm{Lip}}$-Hard Sard sets $E_i$ and a
remainder $G$ with $\mathcal{H}^{n,m}_\infty(f, G) < \gamma$. -/
@[megatheorem_corollary]
theorem davidSchul_hardSard_decomposition_alldim (n m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (M : ℕ) (CLip : ℝ≥0), 1 ≤ CLip ∧
      ∀ (Y : Type u) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        μH[(n : ℝ)] (f '' closedUnitCube (n + m)) ≤ 1 →
        ∃ (E : Fin M → Set (EuclideanSpace ℝ (Fin (n + m))))
          (G : Set (EuclideanSpace ℝ (Fin (n + m)))),
          G ⊆ closedUnitCube (n + m) ∧
          (∀ i, IsHardSardSetWith n m f CLip (E i)) ∧
          closedUnitCube (n + m) = (⋃ i, E i) ∪ G ∧
          mappingContent n m f G < ENNReal.ofReal γ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, 2, by norm_num, fun Y _ _ _ f hf hf_H0 ↦ ?_⟩
    rw [Nat.cast_zero] at hf_H0
    have hconst : ∀ x ∈ closedUnitCube (0 + m), f x = f 0 :=
      fun x hx ↦ eq_on_of_hausdorffMeasure_zero_le_one hf_H0 (zero_mem_closedUnitCube (0 + m)) hx
    refine ⟨fun _ ↦ closedUnitCube (0 + m), ∅, empty_subset _, fun _ ↦ ?_, by ext x; simp,
      by rw [mappingContent_empty]; exact ENNReal.ofReal_pos.mpr hγ⟩
    let π : Y → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    have hcomp : π ∘ f = splitLeft 0 m := funext fun _ ↦ Subsingleton.elim _ _
    have hs0 : IsHardSardSetWith 0 m (π ∘ f) 2 (closedUnitCube (0 + m)) :=
      hcomp ▸ ⟨Homeomorph.refl _, isHardSardPairWith_splitLeft 0 m⟩
    exact hs0.of_comp_lipschitzWith_one_injOn (by norm_num) hf
      ((LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 0))).weaken zero_le_one)
      fun x hx y hy _ ↦ (hconst x hx).trans (hconst y hy).symm
  · exact davidSchul_hardSard_decomposition (Nat.one_le_iff_ne_zero.mpr hn0) m hγ

/-- **David–Schul Arbitrary-Cover Content Comparability (All Non-Negative Dimensions)**:
for all $n, m \in \mathbb{N}$ and $\delta > 0$, there exists $\delta' > 0$ such that every
$1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ and subset $A \subseteq [0, 1]^{n+m}$ with
$\mathcal{H}^{n,m}_\infty(f, A) \ge \delta$ satisfies
$\hat{\mathcal{H}}^{n,m}_\infty(f, A) \ge \delta'$. -/
@[megatheorem_corollary]
theorem davidSchul_arbMappingContent_pos_of_mappingContent_pos_alldim (n m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
      LipschitzOnWith 1 f (closedUnitCube (n + m)) →
      ∀ A ⊆ closedUnitCube (n + m),
        ENNReal.ofReal δ ≤ mappingContent n m f A →
        ENNReal.ofReal δ' ≤ arbMappingContent n m f A := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨δ / (6 : ℝ) ^ m, by positivity, fun Y _ f _ A hA hge ↦ ?_⟩
    have hle := hge.trans (mappingContent_zero_left_le_mul_arbMappingContent m f hA)
    have h6_eq : (6 : ℝ≥0∞) ^ m * ENNReal.ofReal (δ / (6 : ℝ) ^ m) = ENNReal.ofReal δ := by
      have h6_coe : (6 : ℝ≥0∞) ^ m = ENNReal.ofReal ((6 : ℝ) ^ m) := by
        rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 6 = 6 by norm_num]
      rw [h6_coe, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [pow_ne_zero m (by norm_num : (6 : ℝ) ≠ 0)]
    rw [← h6_eq] at hle
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero m (by norm_num))
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp hle
  · exact davidSchul_arbMappingContent_pos_of_mappingContent_pos
      (Nat.one_le_iff_ne_zero.mpr hn0) m hδ

/-- For all $n, m \in \mathbb{N}$, a $1$-Lipschitz map on $[0, 1]^{n+m}$, and any subset
$A \subseteq [0, 1]^{n+m}$, dyadic mapping content vanishes if and only if arbitrary-cover mapping
content vanishes. -/
@[megatheorem_corollary]
theorem davidSchul_mappingContent_eq_zero_iff_arbMappingContent_eq_zero_alldim (n m : ℕ)
    {Y : Type u} [MetricSpace Y] {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {A : Set (EuclideanSpace ℝ (Fin (n + m)))} (hA : A ⊆ closedUnitCube (n + m)) :
    mappingContent n m f A = 0 ↔ arbMappingContent n m f A = 0 := by
  refine ⟨fun h0 ↦ nonpos_iff_eq_zero.mp ?_, fun h0 ↦ ?_⟩
  · simpa [h0] using arbMappingContent_le_mappingContent n m f A
  · by_contra hne
    have hlt : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ mappingContent n m f A := by
      by_cases htop : mappingContent n m f A = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · exact ⟨(mappingContent n m f A).toReal, ENNReal.toReal_pos hne htop,
          (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨δ, hδ, hle⟩ := hlt
    obtain ⟨δ', hδ', hcor⟩ := davidSchul_arbMappingContent_pos_of_mappingContent_pos_alldim n m hδ
    exact not_lt_of_ge (h0 ▸ hcor Y f hf A hA hle) (ENNReal.ofReal_pos.mpr hδ')

/-- For $n \ge 1$, a $1$-Lipschitz map on $[0, 1]^{n+m}$, and any subset $A \subseteq [0, 1]^{n+m}$,
dyadic mapping content vanishes if and only if arbitrary-cover mapping content vanishes. -/
@[megatheorem_corollary]
theorem davidSchul_mappingContent_eq_zero_iff_arbMappingContent_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) {Y : Type u} [MetricSpace Y] {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {A : Set (EuclideanSpace ℝ (Fin (n + m)))} (hA : A ⊆ closedUnitCube (n + m)) :
    mappingContent n m f A = 0 ↔ arbMappingContent n m f A = 0 :=
  let _ := hn
  davidSchul_mappingContent_eq_zero_iff_arbMappingContent_eq_zero_alldim n m hf hA

/-- **David–Schul Good-Cube Seminorm Approximation Lemma** (G. C. David and R. Schul,
*Quantitative decompositions of Lipschitz mappings into metric spaces*, *Trans. Amer. Math. Soc.*
**376** (2023), `doi:10.1090/tran/8930`, Lemma 7.3): for any $n \ge 1$, $m \in \mathbb{N}$, and
$\delta > 0$, there exists a coercivity constant $c = c(n, m, \delta) > 0$, and for every
$\eta > 0$ there exists a scale bound $s_0 = s_0(n, m, \delta, \eta) > 0$, such that every
$1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ into a metric space with
$\mathcal{H}^{n,m}_\infty(f, [0, 1]^{n+m}) \ge \delta$ admits a dyadic cube $Q$ with
$\mathrm{side}(Q) \ge s_0$, a seminorm $N$ on $\mathbb{R}^{n+m}$, and an $n$-dimensional subspace
$P \subseteq \mathbb{R}^{n+m}$ such that
$|d_Y(f(x), f(y)) - N(x - y)| < \eta \cdot (3\,\mathrm{side}(Q))$ for all
$x, y \in 3Q \cap [0, 1]^{n+m}$ and $N(v) \ge c\|v\|$ for all $v \in P$. -/
theorem davidSchul_exists_goodCube {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ {η : ℝ}, 0 < η → ∃ s₀ > 0,
      ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        ENNReal.ofReal δ ≤ mappingContent n m f (closedUnitCube (n + m)) →
        ∃ (Q : UnitDyadicCube (n + m))
          (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m)))),
          s₀ ≤ UnitDyadicCube.side Q ∧
          Module.finrank ℝ P = n ∧
          (∀ x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            ∀ y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            |dist (f x) (f y) - N (x - y)| < η * (3 * UnitDyadicCube.side Q)) ∧
          (∀ v ∈ P, c * ‖v‖ ≤ N v) := by
  have hd : 1 ≤ n + m := by omega
  let M_low : ℝ := (3 * Real.sqrt (n + m : ℕ)) ^ (n - 1) * (8 * (n + m : ℕ) + 3) ^ n
  have hM_low_pos : 0 < M_low := by positivity
  let c : ℝ := min 1 (δ / (4 * M_low))
  have hc_pos : 0 < c := lt_min one_pos (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hMc_le : M_low * c ≤ δ / 4 := by
    calc M_low * c ≤ M_low * (δ / (4 * M_low)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM_low_pos.le
      _ = δ / 4 := by field_simp [hM_low_pos.ne']
  refine ⟨c, hc_pos, fun {η} hη ↦ ?_⟩
  let ε : ℝ := min (c / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hc_pos) (half_pos hη)
  have hε_lt_min : ε < min c η := lt_min
    ((min_le_left _ _).trans_lt (half_lt_self hc_pos))
    ((min_le_right _ _).trans_lt (half_lt_self hη))
  obtain ⟨C_pack, hC_pack_pos, hpack⟩ :=
    azzamSchul_metricDerivDev_packing.{0} hd hε_pos (by norm_num : (1 : ℝ) ≤ 3)
  let B_rad : ℝ := (Real.sqrt (n + m : ℕ)) ^ n
  have hB_rad_pos : 0 < B_rad := by positivity
  let K : ℕ := ⌊4 * B_rad * C_pack / δ⌋₊ + 1
  refine ⟨(2 : ℝ) ^ (-(K : ℤ)), by positivity, fun Y _ f hf_lip hδ_mc ↦ ?_⟩
  classical
  let S : Set Y := f '' closedUnitCube (n + m)
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_closedUnitCube (n + m)).image_of_continuousOn hf_lip.continuousOn)
  let ιS : S → ℓ^∞(ℕ, ℝ) := kuratowskiEmbedding S
  have hιS : Isometry ιS := kuratowskiEmbedding.isometry S
  let f0 : EuclideanSpace ℝ (Fin (n + m)) → ℓ^∞(ℕ, ℝ) := fun x ↦
    if hx : x ∈ closedUnitCube (n + m) then ιS ⟨f x, mem_image_of_mem f hx⟩ else 0
  have hf0_lip : LipschitzOnWith 1 f0 (closedUnitCube (n + m)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [NNReal.coe_one, one_mul]; dsimp only [f0]
    rw [dite_eq_left hx, dite_eq_left hy, hιS.dist_eq, Subtype.dist_eq]
    simpa using hf_lip.dist_le_mul x hx y hy
  obtain ⟨F, hF_lip, hF_eq⟩ := hf0_lip.extend_lp_infty
  have hF_dist : ∀ x ∈ closedUnitCube (n + m), ∀ y ∈ closedUnitCube (n + m),
      dist (F x) (F y) = dist (f x) (f y) := fun x hx y hy ↦ by
    rw [← hF_eq hx, ← hF_eq hy]; dsimp only [f0]
    rw [dite_eq_left hx, dite_eq_left hy, hιS.dist_eq, Subtype.dist_eq]
  by_contra hno_good
  have hgoodMD_bound : ∀ l : Fin (K + 1), ∀ coord : Fin (n + m) → Fin (2 ^ l.1),
      metricDerivDev F 3 ⟨l.1, coord⟩ ≤ ENNReal.ofReal ε →
      hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
        (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m ≤
        ENNReal.ofReal (δ / 4) *
          volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) := by
    intro l coord hdev
    let Q : UnitDyadicCube (n + m) := ⟨l.1, coord⟩
    have hdev_lt : metricDerivDev F 3 Q < ENNReal.ofReal (min c η) :=
      hdev.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (lt_min hc_pos hη)).mpr hε_lt_min)
    obtain ⟨N, hN⟩ := exists_seminorm_of_metricDerivDev_lt (by norm_num : (0 : ℝ) < 3) hdev_lt
    have hN_f : ∀ x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
        ∀ y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
        |dist (f x) (f y) - N (x - y)| < min c η * (3 * UnitDyadicCube.side Q) :=
      fun x hx y hy ↦ by rw [← hF_dist x hx.2 y hy.2]; exact hN x hx y hy
    have hnot_coerc : ¬ ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m))),
        Module.finrank ℝ P = n ∧ ∀ v ∈ P, c * ‖v‖ ≤ N v := by
      rintro ⟨P, hP_dim, hP_coerc⟩
      refine hno_good ⟨Q, N, P, ?_, hP_dim, ?_, hP_coerc⟩
      · rw [UnitDyadicCube.side_def]
        dsimp only [Q]
        exact zpow_le_zpow_right₀ (by norm_num) (by have := l.2; omega)
      · intro x hx y hy
        exact (hN_f x hx y hy).trans_le
          (mul_le_mul_of_nonneg_right (min_le_right c η)
            (mul_nonneg (by norm_num) (UnitDyadicCube.side_nonneg Q)))
    have happrox_Q : ∀ x ∈ UnitDyadicCube.closedSet Q, ∀ y ∈ UnitDyadicCube.closedSet Q,
        |dist (f x) (f y) - N (x - y)| ≤ 3 * c * UnitDyadicCube.side Q := fun x hx y hy ↦ by
      have hx' : x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
        ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q hx,
          UnitDyadicCube.closedSet_subset_closedUnitCube Q hx⟩
      have hy' : y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
        ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q hy,
          UnitDyadicCube.closedSet_subset_closedUnitCube Q hy⟩
      exact (hN_f x hx' y hy').le.trans (by
        have hle : min c η ≤ c := min_le_left c η
        have hs_nn : 0 ≤ UnitDyadicCube.side Q := UnitDyadicCube.side_nonneg Q
        nlinarith)
    exact (hausdorffContent_mul_side_le_of_not_coercive hn hc_pos hc_le1 hf_lip Q N
      happrox_Q hnot_coerc).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hMc_le) zero_le)
  let badMD : (l : Fin (K + 1)) → Finset (Fin (n + m) → Fin (2 ^ l.1)) := fun l ↦
    Finset.univ.filter fun coord ↦ ¬ metricDerivDev F 3 ⟨l.1, coord⟩ ≤ ENNReal.ofReal ε
  have hlevel_bound : ∀ l : Fin (K + 1),
      ENNReal.ofReal δ ≤ ENNReal.ofReal (δ / 4) +
        ENNReal.ofReal B_rad *
          ∑ coord ∈ badMD l, volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) := by
    intro l
    let goodMD : Finset (Fin (n + m) → Fin (2 ^ l.1)) :=
      Finset.univ.filter fun coord ↦ metricDerivDev F 3 ⟨l.1, coord⟩ ≤ ENNReal.ofReal ε
    have hvol_one : (∑ coord : Fin (n + m) → Fin (2 ^ l.1),
        volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord))) = 1 := by
      simp_rw [UnitDyadicCube.volume_closedSet, UnitDyadicCube.side_def]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (((2 ^ l.1) ^ (n + m) : ℕ) : ℝ) *
          (((2 : ℝ) ^ (-(l.1 : ℤ))) ^ (n + m)) = 1 := by
        push_cast; rw [← mul_pow]
        have hbase : (2 : ℝ) ^ l.1 * (2 : ℝ) ^ (-(l.1 : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        rw [hbase, one_pow]
      rw [h1, ENNReal.ofReal_one]
    have hgood_sum : (∑ coord ∈ goodMD,
        hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
          (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m) ≤
        ENNReal.ofReal (δ / 4) := by
      calc _ ≤ ∑ coord ∈ goodMD, ENNReal.ofReal (δ / 4) *
              volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) :=
            Finset.sum_le_sum fun coord hc ↦
              hgoodMD_bound l coord (Finset.mem_filter.mp hc).2
        _ = ENNReal.ofReal (δ / 4) *
              ∑ coord ∈ goodMD,
                volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (δ / 4) *
              ∑ coord : Fin (n + m) → Fin (2 ^ l.1),
                volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) zero_le
        _ = ENNReal.ofReal (δ / 4) := by rw [hvol_one, mul_one]
    have hbad_sum : (∑ coord ∈ badMD l,
        hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
          (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m) ≤
        ENNReal.ofReal B_rad *
          ∑ coord ∈ badMD l, volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) := by
      calc _ ≤ ∑ coord ∈ badMD l, ENNReal.ofReal B_rad *
              volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) := by
            refine Finset.sum_le_sum fun coord _ ↦ ?_
            simpa only [B_rad, ENNReal.ofReal_pow (Real.sqrt_nonneg _)] using
              hausdorffContent_mul_side_le_sqrt_pow_mul_volume hf_lip ⟨l.1, coord⟩
        _ = ENNReal.ofReal B_rad *
              ∑ coord ∈ badMD l, volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) :=
            (Finset.mul_sum _ _ _).symm
    calc ENNReal.ofReal δ
        ≤ mappingContent n m f (closedUnitCube (n + m)) := hδ_mc
      _ ≤ ∑ coord : Fin (n + m) → Fin (2 ^ l.1),
            hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
              (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m :=
          mappingContent_closedUnitCube_le_sum_level n m l.1 f
      _ = (∑ coord ∈ goodMD,
            hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
              (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m) +
          (∑ coord ∈ badMD l,
            hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) *
              (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l.1 coord))) ^ m) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun coord ↦ metricDerivDev F 3 ⟨l.1, coord⟩ ≤ ENNReal.ofReal ε) _).symm
      _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal B_rad *
            ∑ coord ∈ badMD l, volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord)) :=
          add_le_add hgood_sum hbad_sum
  let badSigma : Finset (Σ l : Fin (K + 1), Fin (n + m) → Fin (2 ^ l.1)) :=
    Finset.univ.sigma badMD
  let embBad : {p // p ∈ badSigma} ↪
      {Q : UnitDyadicCube (n + m) // ENNReal.ofReal ε < metricDerivDev F 3 Q} :=
    ⟨fun p ↦ ⟨⟨p.1.1.1, p.1.2⟩,
      lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).2⟩,
      fun ⟨⟨⟨l₁, _⟩, c₁⟩, _⟩ ⟨⟨⟨l₂, _⟩, c₂⟩, _⟩ h ↦ by
        have hQ := congrArg Subtype.val h
        injection hQ with hl hc; subst hl; simp only [heq_eq_eq] at hc; subst hc; rfl⟩
  have hbad_tot : (∑ l : Fin (K + 1), ∑ coord ∈ badMD l,
      volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord))) ≤ ENNReal.ofReal C_pack := by
    have h1 : (∑ l : Fin (K + 1), ∑ coord ∈ badMD l,
        volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord))) =
        ∑ p ∈ badSigma.attach, volume (UnitDyadicCube.closedSet (embBad p).1) := by
      rw [← Finset.sum_sigma Finset.univ badMD
        (fun p ↦ volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk p.1.1 p.2))),
        ← Finset.sum_attach]
      rfl
    rw [h1]
    have h2 : ∑ p ∈ badSigma.attach, volume (UnitDyadicCube.closedSet (embBad p).1) ≤
        ∑' Q : {Q : UnitDyadicCube (n + m) // ENNReal.ofReal ε < metricDerivDev F 3 Q},
          volume (UnitDyadicCube.closedSet Q.1) := by
      simpa only [Finset.sum_map] using
        (sum_le_tsum (f := fun Q ↦ volume (UnitDyadicCube.closedSet Q.1))
          (badSigma.attach.map embBad))
    exact h2.trans (hpack ↥(ℓ^∞(ℕ, ℝ)) F hF_lip)
  have hsum_all : ENNReal.ofReal (((K : ℝ) + 1) * δ) ≤
      ENNReal.ofReal (((K : ℝ) + 1) * (δ / 4) + B_rad * C_pack) := by
    calc ENNReal.ofReal (((K : ℝ) + 1) * δ)
        = ∑ _l : Fin (K + 1), ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg K)
              zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          push_cast; rfl
      _ ≤ ∑ l : Fin (K + 1), (ENNReal.ofReal (δ / 4) + ENNReal.ofReal B_rad *
            ∑ coord ∈ badMD l, volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord))) :=
          Finset.sum_le_sum fun l _ ↦ hlevel_bound l
      _ = (∑ _l : Fin (K + 1), ENNReal.ofReal (δ / 4)) +
            ENNReal.ofReal B_rad * (∑ l : Fin (K + 1), ∑ coord ∈ badMD l,
              volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 coord))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (((K : ℝ) + 1) * (δ / 4)) +
            ENNReal.ofReal B_rad * ENNReal.ofReal C_pack := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hbad_tot zero_le)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg K)
              zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          push_cast; rfl
      _ = ENNReal.ofReal (((K : ℝ) + 1) * (δ / 4) + B_rad * C_pack) := by
          rw [← ENNReal.ofReal_mul hB_rad_pos.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal_ineq : ((K : ℝ) + 1) * δ ≤ ((K : ℝ) + 1) * (δ / 4) + B_rad * C_pack :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_all
  have hK_gt : 4 * B_rad * C_pack / δ < (K : ℝ) := by
    dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_mul : 4 * B_rad * C_pack < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
  have hBC_pos : 0 < B_rad * C_pack := mul_pos hB_rad_pos hC_pack_pos
  linarith

/-- **David–Schul Good-Cube Seminorm Approximation Lemma (All Non-Negative Dimensions)**:
for all $n, m \in \mathbb{N}$ and $\delta > 0$, there exists $c = c(n, m, \delta) > 0$, and for
every $\eta > 0$ there exists $s_0 = s_0(n, m, \delta, \eta) > 0$, such that every $1$-Lipschitz
map $f \colon [0, 1]^{n+m} \to Y$ into a metric space with
$\mathcal{H}^{n,m}_\infty(f, [0, 1]^{n+m}) \ge \delta$ admits a dyadic cube $Q$ with
$\mathrm{side}(Q) \ge s_0$, a seminorm $N$ on $\mathbb{R}^{n+m}$, and an $n$-dimensional subspace
$P \subseteq \mathbb{R}^{n+m}$ with
$|d_Y(f(x), f(y)) - N(x - y)| < \eta \cdot (3\,\mathrm{side}(Q))$ on $3Q \cap [0, 1]^{n+m}$ and
$N(v) \ge c\|v\|$ on $P$. -/
theorem davidSchul_exists_goodCube_alldim (n m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ {η : ℝ}, 0 < η → ∃ s₀ > 0,
      ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        ENNReal.ofReal δ ≤ mappingContent n m f (closedUnitCube (n + m)) →
        ∃ (Q : UnitDyadicCube (n + m))
          (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m)))),
          s₀ ≤ UnitDyadicCube.side Q ∧
          Module.finrank ℝ P = n ∧
          (∀ x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            ∀ y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            |dist (f x) (f y) - N (x - y)| < η * (3 * UnitDyadicCube.side Q)) ∧
          (∀ v ∈ P, c * ‖v‖ ≤ N v) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rcases eq_or_ne m 0 with rfl | hm0
    · refine ⟨1, one_pos, fun {η} hη ↦ ⟨1, one_pos, fun Y _ f _ _ ↦ ?_⟩⟩
      refine ⟨UnitDyadicCube.root 0, 0, ⊥, by simp, finrank_bot _ _, ?_, ?_⟩
      · intro x _ y _
        have hxy : x = y := by ext i; exact Fin.elim0 i
        subst hxy; simpa using mul_pos hη (by norm_num : (0 : ℝ) < 3)
      · intro v hv; rw [(Submodule.mem_bot ℝ).mp hv]; simp
    · have hm1 : 1 ≤ 0 + m := by omega
      refine ⟨1, one_pos, fun {η} hη ↦ ?_⟩
      obtain ⟨C, _, hpack⟩ :=
        azzamSchul_metricDerivDev_packing.{0} hm1 (half_pos hη) (by norm_num : (1 : ℝ) ≤ 3)
      let K : ℕ := ⌊C⌋₊ + 1
      refine ⟨(2 : ℝ) ^ (-(K : ℤ)), by positivity, fun Y _ f hf_lip _ ↦ ?_⟩
      classical
      let S : Set Y := f '' closedUnitCube (0 + m)
      have : CompactSpace S := isCompact_iff_compactSpace.mp
        ((isCompact_closedUnitCube (0 + m)).image_of_continuousOn hf_lip.continuousOn)
      let ιS : S → ℓ^∞(ℕ, ℝ) := kuratowskiEmbedding S
      have hιS : Isometry ιS := kuratowskiEmbedding.isometry S
      let f0 : EuclideanSpace ℝ (Fin (0 + m)) → ℓ^∞(ℕ, ℝ) := fun x ↦
        if hx : x ∈ closedUnitCube (0 + m) then ιS ⟨f x, mem_image_of_mem f hx⟩ else 0
      have hf0_lip : LipschitzOnWith 1 f0 (closedUnitCube (0 + m)) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
        rw [NNReal.coe_one, one_mul]; dsimp only [f0]
        rw [dite_eq_left hx, dite_eq_left hy, hιS.dist_eq, Subtype.dist_eq]
        simpa using hf_lip.dist_le_mul x hx y hy
      obtain ⟨F, hF_lip, hF_eq⟩ := hf0_lip.extend_lp_infty
      have hF_dist : ∀ x ∈ closedUnitCube (0 + m), ∀ y ∈ closedUnitCube (0 + m),
          dist (F x) (F y) = dist (f x) (f y) := fun x hx y hy ↦ by
        rw [← hF_eq hx, ← hF_eq hy]; dsimp only [f0]
        rw [dite_eq_left hx, dite_eq_left hy, hιS.dist_eq, Subtype.dist_eq]
      have hexQ : ∃ Q : UnitDyadicCube (0 + m), Q.level ≤ K ∧
          metricDerivDev F 3 Q ≤ ENNReal.ofReal (η / 2) := by
        by_contra hall_bad; push Not at hall_bad
        let genSet : Finset (Σ l : Fin (K + 1), Fin (0 + m) → Fin (2 ^ l.1)) := Finset.univ
        let embGen : (Σ l : Fin (K + 1), Fin (0 + m) → Fin (2 ^ l.1)) ↪
            {Q : UnitDyadicCube (0 + m) // ENNReal.ofReal (η / 2) < metricDerivDev F 3 Q} :=
          ⟨fun p ↦ ⟨⟨p.1.1, p.2⟩, hall_bad ⟨p.1.1, p.2⟩ (Nat.lt_succ_iff.mp p.1.2)⟩,
            fun ⟨⟨l₁, _⟩, c₁⟩ ⟨⟨l₂, _⟩, c₂⟩ h ↦ by
              have hQ := congrArg Subtype.val h
              injection hQ with hl hc; subst hl; simp only [heq_eq_eq] at hc; subst hc; rfl⟩
        have hsum_levels :
            (∑ p ∈ genSet, volume (UnitDyadicCube.closedSet (embGen p).1)) = (K + 1 : ℝ≥0∞) := by
          change (∑ p : Σ l : Fin (K + 1), Fin (0 + m) → Fin (2 ^ l.1),
            volume (UnitDyadicCube.closedSet (embGen p).1)) = (K + 1 : ℝ≥0∞)
          rw [Fintype.sum_sigma]
          have hlevel_one : ∀ l : Fin (K + 1),
              (∑ c : Fin (0 + m) → Fin (2 ^ l.1),
                volume (UnitDyadicCube.closedSet (UnitDyadicCube.mk l.1 c))) = 1 := fun l ↦ by
            simp_rw [UnitDyadicCube.volume_closedSet, UnitDyadicCube.side_def]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            have h1 : (((2 ^ l.1) ^ (0 + m) : ℕ) : ℝ) *
                (((2 : ℝ) ^ (-(l.1 : ℤ))) ^ (0 + m)) = 1 := by
              push_cast; rw [← mul_pow]
              have hbase : (2 : ℝ) ^ l.1 * (2 : ℝ) ^ (-(l.1 : ℤ)) = 1 := by
                rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel,
                  zpow_zero]
              rw [hbase, one_pow]
            rw [h1, ENNReal.ofReal_one]
          simp_rw [show ∀ p : Σ l : Fin (K + 1), Fin (0 + m) → Fin (2 ^ l.1),
            (embGen p).1 = UnitDyadicCube.mk p.1.1 p.2 from fun _ ↦ rfl, hlevel_one]
          simp
        have hle_tsum : (K + 1 : ℝ≥0∞) ≤
            ∑' Q : {Q : UnitDyadicCube (0 + m) // ENNReal.ofReal (η / 2) < metricDerivDev F 3 Q},
              volume (UnitDyadicCube.closedSet Q.1) := by
          rw [← hsum_levels]
          simpa only [Finset.sum_map] using
            (sum_le_tsum (f := fun Q ↦ volume (UnitDyadicCube.closedSet Q.1))
              (genSet.map embGen))
        have hpack_F := hpack ↥(ℓ^∞(ℕ, ℝ)) F hF_lip
        have hK_gt_C : ENNReal.ofReal C < (K + 1 : ℝ≥0∞) := by
          have hC_lt : C < (K + 1 : ℝ) := by
            dsimp only [K]; have := Nat.lt_floor_add_one C; push_cast; linarith
          rw [show (K + 1 : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ) + 1) by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg K) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hC_lt
        exact not_lt_of_ge (hle_tsum.trans hpack_F) hK_gt_C
      obtain ⟨Q, hQ_lev, hQ_dev⟩ := hexQ
      have hQ_lt : metricDerivDev F 3 Q < ENNReal.ofReal η :=
        hQ_dev.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
      obtain ⟨N, hN⟩ := exists_seminorm_of_metricDerivDev_lt (by norm_num : (0 : ℝ) < 3) hQ_lt
      refine ⟨Q, N, ⊥, ?_, finrank_bot _ _, ?_, ?_⟩
      · rw [UnitDyadicCube.side_def]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · intro x hx y hy
        rw [← hF_dist x hx.2 y hy.2]; exact hN x hx y hy
      · intro v hv
        rw [(Submodule.mem_bot ℝ).mp hv]; simp
  · exact davidSchul_exists_goodCube (Nat.one_le_iff_ne_zero.mpr hn0) m hδ

end PillarCorollaries

end PaperLib.MeasureTheory
