module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.SelfSimilarDim
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.HomogeneousSumset

/-!
# Peres–Shmerkin Sumset Dimension Theorem, Packing–Box Corollary, and Sharpness Witnesses

This module proves the Peres–Shmerkin resonance dimension theorem for arithmetic sums $K_1 + K_2$
of one-dimensional self-similar sets unconditionally under standard Lean axioms, together with its
packing- and upper-box-dimension corollary under the irrationality hypothesis and base-case and
sharpness witnesses:

1. **Peres–Shmerkin sumset Hausdorff dimension theorem** (`Dynamics.peres_shmerkin_sum_dimH`,
   Peres–Shmerkin 2009): for any two finite nonempty families $\{S_{1,i}\}_{i \in \iota_1}$ and
   $\{S_{2,j}\}_{j \in \iota_2}$ of 1D contracting similarities with ratios $r_{1,i}, r_{2,j} \in
   (0, 1)$ and attractors $K_1, K_2 \subseteq \mathbb{R}$, if there exist $i, j$ with
   $\frac{\log r_{1,i}}{\log r_{2,j}} \notin \mathbb{Q}$, then
   $\dim_{\mathrm{H}}(K_1 + K_2) = \min(1, \dim_{\mathrm{H}}(K_1) + \dim_{\mathrm{H}}(K_2))$.
   The proof extracts homogeneous positive-orientation OSC sub-IFSs $E_1 \subseteq K_1$ and
   $E_2 \subseteq K_2$ of near-full Hausdorff dimension (`HomogeneousSubIFS`), handles the
   irrational-ratio case via a Weyl-equidistributed separated Moran Cantor tree
   (`HomogeneousSumset`, `MoranSumTree`), and handles the commensurable-ratio case via Marstrand
   projection lower semicontinuity combined with density of $\{r_{2,j}^{2n} / r_{1,i}^{2m}\}$.
2. **Packing and upper-box coincidence under irrational ratio**
   (`Dynamics.peres_shmerkin_sum_packingDim_and_upperBoxDim`): combining
   `Dynamics.peres_shmerkin_sum_dimH` with the $2$-Lipschitz $45^\circ$ sum projection
   $(x, y) \mapsto x + y$ from $K_1 \times K_2$, product upper-box subadditivity, and Falconer's
   Implicit Theorem (`Dynamics.dimH_attractor_eq_upperBoxDim`) yields
   $\dim_{\mathrm{P}}(K_1 + K_2) = \overline{\dim}_{\mathrm{B}}(K_1 + K_2) =
   \min(1, \dim_{\mathrm{H}}(K_1) + \dim_{\mathrm{H}}(K_2))$.
3. **Base-case and sharpness witnesses under standard Lean axioms**:
   - `Dynamics.peres_shmerkin_dyadic_cantor_witness`: explicit dyadic interval $[0, 1]$ and
     middle-third Cantor set resonance witness verifying $\frac{\log(1/2)}{\log(1/3)} \notin
     \mathbb{Q}$ and $\dim_{\mathrm{H}}(K_1 + K_2) = 1 = \min(1, \dim_{\mathrm{H}} K_1 +
     \dim_{\mathrm{H}} K_2)$.
   - `Dynamics.peres_shmerkin_rational_sharpness_witness`: self-similar $1/4$-Cantor set $K$
     with $\dim_{\mathrm{H}}(K) = 1/2$ and rational log-ratios $\frac{\log(1/4)}{\log(1/4)} = 1$,
     for which $\dim_{\mathrm{H}}(K + K) \le \frac{\log 3}{\log 4} < 1 = \min(1,
     \dim_{\mathrm{H}} K + \dim_{\mathrm{H}} K)$, proving sharpness of the irrationality
     hypothesis.

## Main declarations

- `Dynamics.peres_shmerkin_sum_dimH`.
- `Dynamics.peres_shmerkin_sum_packingDim_and_upperBoxDim`.
- `Dynamics.peres_shmerkin_dyadic_cantor_witness`,
  `Dynamics.peres_shmerkin_rational_sharpness_witness`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Section 1: Peres–Shmerkin Sumset Theorem and Packing–Box Corollary -/

private lemma upperBoxDim_image_le_of_lipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (A : Set X) :
    Metric.upperBoxDim (f '' A) ≤ Metric.upperBoxDim A := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  let L : ℝ≥0 := max K 1
  have hL_one : (1 : ℝ≥0) ≤ L := le_max_right K 1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_one
  have hfL : LipschitzWith L f := hf.weaken (le_max_left K 1)
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C * L ^ (s : ℝ))
    ⟨hf.isBounded_image (Metric.hasBoxScaling_iff.mp hC).1, fun ε hε0 hε1 ↦ ?_⟩
  let ε' : ℝ≥0 := ε / L
  have hε'_pos : 0 < ε' := div_pos hε0 hL_pos
  have hε'_le : ε' ≤ 1 := (div_le_self zero_le hL_one).trans hε1
  have hε_eq : ε = L * ε' := by
    dsimp [ε']
    ext
    push_cast
    field_simp [(NNReal.coe_pos.mpr hL_pos).ne']
  have hcov : Metric.coveringNumber ε (f '' A) ≤ Metric.coveringNumber ε' A := by
    rw [hε_eq]
    exact Metric.coveringNumber_image_le_of_lipschitzOnWith (hfL.lipschitzOnWith (s := A))
  have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
    dsimp [ε']
    rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
  exact (ENat.toENNReal_mono hcov).trans
    (((Metric.hasBoxScaling_iff.mp hC).2 hε'_pos hε'_le).trans_eq
      (congrArg ENNReal.ofNNReal hscale))

private lemma upperBoxDim_Icc_le_one (a b : ℝ) : Metric.upperBoxDim (Icc a b) ≤ 1 := by
  rcases le_total b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · rw [Icc_eq_empty_of_lt hlt, Metric.upperBoxDim_empty]
      exact zero_le_one
  · let L : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
    let f : ℝ → ℝ := fun t ↦ a + (b - a) * t
    have hf : LipschitzWith L f := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      change |a + (b - a) * x - (a + (b - a) * y)| ≤ (b - a) * |x - y|
      rw [show a + (b - a) * x - (a + (b - a) * y) = (b - a) * (x - y) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hab)]
    have himg : f '' Icc (0 : ℝ) 1 = Icc a b := by
      ext y
      simp only [mem_image, mem_Icc, f]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · intro ⟨hay, hyb⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
        · refine ⟨(y - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          field_simp [hlt.ne']
          ring
    rw [← himg, ← Metric.upperBoxDim_Icc_zero_one]
    exact upperBoxDim_image_le_of_lipschitzWith hf (Icc 0 1)

private lemma upperBoxDim_attractor_add_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    {r₁ : ι₁ → ℝ} {S₁ : ι₁ → ℝ → ℝ} (hsim₁ : ∀ i, IsContractingSimilarity (r₁ i) (S₁ i))
    {r₂ : ι₂ → ℝ} {S₂ : ι₂ → ℝ → ℝ} (hsim₂ : ∀ j, IsContractingSimilarity (r₂ j) (S₂ j)) :
    let K₁ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor : Set ℝ)
    let K₂ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor : Set ℝ)
    Metric.upperBoxDim (K₁ + K₂) ≤ min 1 (dimH K₁ + dimH K₂) := by
  intro K₁ K₂
  rcases le_total 1 (dimH K₁ + dimH K₂) with hle | hle
  · rw [min_eq_left hle]
    have hKc₁ : IsCompact K₁ :=
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor.isCompact
    have hKc₂ : IsCompact K₂ :=
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor.isCompact
    obtain ⟨R, hR⟩ := (hKc₁.isBounded.add hKc₂.isBounded).subset_closedBall 0
    have hsub : K₁ + K₂ ⊆ Icc (-R) R := fun z hz ↦ by
      have hmem := mem_closedBall.mp (hR hz)
      rw [Real.dist_eq, sub_zero, abs_le] at hmem
      exact hmem
    exact (Metric.upperBoxDim_mono hsub).trans (upperBoxDim_Icc_le_one (-R) R)
  · rw [min_eq_right hle]
    let addMap : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    have hadd_lip : LipschitzWith 2 addMap := by
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      change |(p.1 + p.2) - (q.1 + q.2)| ≤ 2 * max |p.1 - q.1| |p.2 - q.2|
      have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
      have h2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
      have htri : |(p.1 + p.2) - (q.1 + q.2)| ≤ |p.1 - q.1| + |p.2 - q.2| := by
        rw [show (p.1 + p.2) - (q.1 + q.2) = (p.1 - q.1) + (p.2 - q.2) by ring]
        exact abs_add_le _ _
      linarith
    have himg : addMap '' (K₁ ×ˢ K₂) = K₁ + K₂ := by
      ext z
      simp only [mem_image, mem_prod, Set.mem_add, addMap]
      exact ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
        fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, hxy⟩⟩
    calc Metric.upperBoxDim (K₁ + K₂)
        = Metric.upperBoxDim (addMap '' (K₁ ×ˢ K₂)) := by rw [himg]
      _ ≤ Metric.upperBoxDim (K₁ ×ˢ K₂) :=
          upperBoxDim_image_le_of_lipschitzWith hadd_lip (K₁ ×ˢ K₂)
      _ ≤ Metric.upperBoxDim K₁ + Metric.upperBoxDim K₂ :=
          Metric.upperBoxDim_prod_le K₁ K₂
      _ = dimH K₁ + dimH K₂ := by
          rw [dimH_attractor_eq_upperBoxDim hsim₁, dimH_attractor_eq_upperBoxDim hsim₂]

private lemma dimH_image_affine_pos {c : ℝ} (hc : 0 < c) (d : ℝ) (A : Set ℝ) :
    dimH ((fun x : ℝ ↦ c * x + d) '' A) = dimH A := by
  let f : ℝ → ℝ := fun x ↦ c * x + d
  have hlip : LipschitzWith ⟨c, hc.le⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change |c * x + d - (c * y + d)| ≤ c * |x - y|
    rw [show c * x + d - (c * y + d) = c * (x - y) by ring, abs_mul, abs_of_pos hc]
  have hanti : AntilipschitzWith ⟨c⁻¹, (inv_pos.mpr hc).le⟩ f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    change |x - y| ≤ c⁻¹ * |c * x + d - (c * y + d)|
    rw [show c * x + d - (c * y + d) = c * (x - y) by ring, abs_mul, abs_of_pos hc,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact le_antisymm (hlip.dimH_image_le A) (hanti.dimH_preimage_le (f '' A) |>.trans'
    (dimH_mono (Set.subset_preimage_image f A)))

private lemma iterate_even_isContractingSimilarity {r : ℝ} {S : ℝ → ℝ}
    (hsim : IsContractingSimilarity r S) (m : ℕ) :
    ∃ c : ℝ, ∀ x : ℝ, S^[2 * m] x = r ^ (2 * m) * x + c := by
  obtain ⟨ε, hε, hS⟩ := hsim.eq_affine_real
  have hstep : ∀ k : ℕ, ∃ c : ℝ, ∀ x : ℝ, S^[k] x = (ε * r) ^ k * x + c := by
    intro k
    induction k with
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨S 0 + ε * r * c, fun x ↦ ?_⟩
      rw [Function.iterate_succ_apply', hc x, hS, pow_succ']
      ring
  obtain ⟨c, hc⟩ := hstep (2 * m)
  refine ⟨c, fun x ↦ ?_⟩
  rw [hc x, mul_pow, pow_mul]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hε2, one_pow, one_mul]

private lemma iterate_mapsTo_attractor {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (i : ι) (k : ℕ) :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
    MapsTo (S i)^[k] K K := by
  intro K
  have hK : K = ⋃ j : ι, S j '' K := by
    dsimp only [K]
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact (iUnion_image_attractor (isHyperbolicIFS_of_isContractingSimilarity hsim)).symm
  have h1 : MapsTo (S i) K K := fun x hx ↦ by
    rw [hK]
    exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  exact h1.iterate k

private lemma homAffineIFS_iUnion_words {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} [NeZero M] (u : Fin M → ℝ) (q : ℕ) :
    let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    let E : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ)
    E = ⋃ f : Fin q → Fin M, wordMap (homAffineIFS ρ u) (List.ofFn f) '' E := by
  intro _ E
  have hstep : E = ⋃ k : Fin M, homAffineIFS ρ u k '' E := by
    dsimp only [E]
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact (iUnion_image_attractor
      (isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u))).symm
  induction q with
  | zero =>
    ext x
    simp only [mem_iUnion, mem_image, List.ofFn_zero, wordMap_nil, id_eq]
    exact ⟨fun hx ↦ ⟨Fin.elim0, x, hx, rfl⟩, fun ⟨_, y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  | succ q ih =>
    ext x
    constructor
    · intro hx
      have hx1 : x ∈ ⋃ k : Fin M, homAffineIFS ρ u k '' E := hstep ▸ hx
      rcases mem_iUnion.mp hx1 with ⟨k, y, hy, rfl⟩
      have hy1 : y ∈ ⋃ f : Fin q → Fin M, wordMap (homAffineIFS ρ u) (List.ofFn f) '' E :=
        ih ▸ hy
      rcases mem_iUnion.mp hy1 with ⟨f, z, hz, rfl⟩
      refine mem_iUnion.mpr ⟨Fin.cons (α := fun _ ↦ Fin M) k f, z, hz, ?_⟩
      rw [List.ofFn_succ, Fin.cons_zero, wordMap_cons, Function.comp_apply]
      have htail : (fun i : Fin q ↦ Fin.cons (α := fun _ ↦ Fin M) k f i.succ) = f := by
        ext i
        simp
      rw [htail]
    · intro hx
      rcases mem_iUnion.mp hx with ⟨f, z, hz, rfl⟩
      rw [List.ofFn_succ, wordMap_cons, Function.comp_apply]
      have hy : wordMap (homAffineIFS ρ u) (List.ofFn fun i : Fin q ↦ f i.succ) z ∈ E := by
        rw [ih]
        exact mem_iUnion.mpr ⟨fun i ↦ f i.succ, z, hz, rfl⟩
      rw [hstep]
      exact mem_iUnion.mpr ⟨f 0, _, hy, rfl⟩

private lemma exists_iterated_homAffineIFS {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} [NeZero M] (u : Fin M → ℝ) {q : ℕ} (hq : 0 < q) :
    let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    let E : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ)
    ∃ (M' : ℕ) (_ : NeZero M') (u' : Fin M' → ℝ),
      let : Nonempty (Fin M') := ⟨⟨0, NeZero.pos M'⟩⟩
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS (pow_pos hρ0 q) (pow_lt_one₀ hρ0.le hρ1 hq.ne')
          u')).attractor : Set ℝ) = E := by
  intro _ E
  have hM'_pos : 0 < M ^ q := pow_pos (NeZero.pos M) q
  have : NeZero (M ^ q) := ⟨hM'_pos.ne'⟩
  have : Nonempty (Fin (M ^ q)) := ⟨⟨0, hM'_pos⟩⟩
  let e' : Fin (M ^ q) ≃ (Fin q → Fin M) :=
    (Fintype.equivOfCardEq (by simp)).symm
  let u' : Fin (M ^ q) → ℝ :=
    fun k ↦ wordMap (homAffineIFS ρ u) (List.ofFn (e' k)) 0
  refine ⟨M ^ q, inferInstance, u', ?_⟩
  intro _
  let hsim' := isContractingSimilarity_homAffineIFS (pow_pos hρ0 q)
    (pow_lt_one₀ hρ0.le hρ1 hq.ne') u'
  let hhyp' := isHyperbolicIFSWith_of_isContractingSimilarity hsim'
  let K₀ : TopologicalSpace.NonemptyCompacts ℝ :=
    (isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor
  have hiUnion : (⋃ k : Fin (M ^ q), homAffineIFS (ρ ^ q) u' k '' (K₀ : Set ℝ)) =
      (K₀ : Set ℝ) := by
    have hE : E = ⋃ f : Fin q → Fin M, wordMap (homAffineIFS ρ u) (List.ofFn f) '' E :=
      homAffineIFS_iUnion_words hρ0 hρ1 u q
    change (⋃ k : Fin (M ^ q), homAffineIFS (ρ ^ q) u' k '' E) = E
    conv_rhs => rw [hE]
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, y, hy, rfl⟩
      refine ⟨e' k, y, hy, ?_⟩
      have hwm := wordMap_homAffineIFS ρ u (List.ofFn (e' k)) y
      rw [List.length_ofFn] at hwm
      simpa [homAffineIFS_apply, u'] using hwm
    · rintro ⟨f, y, hy, rfl⟩
      refine ⟨e'.symm f, y, hy, ?_⟩
      have hwm := wordMap_homAffineIFS ρ u (List.ofFn f) y
      rw [List.length_ofFn] at hwm
      simpa [homAffineIFS_apply, u'] using hwm.symm
  have heq : K₀ = hhyp'.isHyperbolicIFS.attractor :=
    eq_attractor_of_iUnion_image_eq hhyp'.isHyperbolicIFS hiUnion
  change (hhyp'.attractor : Set ℝ) = (K₀ : Set ℝ)
  rw [hhyp'.attractor_eq]
  exact congrArg SetLike.coe heq.symm

section PeresShmerkinTheorem

/-- **Peres–Shmerkin Sumset Dimension Theorem** (Y. Peres and P. Shmerkin, *Resonance between
Cantor sets*, Ergodic Theory Dynam. Systems 29(1) (2009), 201–221, Theorem 1 and Corollary 2):
let $K_1, K_2 \subseteq \mathbb{R}$ be the attractors of two finite nonempty contracting-similarity
iterated function systems with contraction ratios $(r_{1,i})_{i \in \iota_1}$ and
$(r_{2,j})_{j \in \iota_2}$ in $(0, 1)$. If there exist $i \in \iota_1$ and $j \in \iota_2$ such
that $\frac{\log r_{1,i}}{\log r_{2,j}} \notin \mathbb{Q}$, then
$\dim_{\mathrm{H}}(K_1 + K_2) = \min(1, \dim_{\mathrm{H}}(K_1) + \dim_{\mathrm{H}}(K_2))$. -/
theorem peres_shmerkin_sum_dimH
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    {r₁ : ι₁ → ℝ} {S₁ : ι₁ → ℝ → ℝ} (hsim₁ : ∀ i, IsContractingSimilarity (r₁ i) (S₁ i))
    {r₂ : ι₂ → ℝ} {S₂ : ι₂ → ℝ → ℝ} (hsim₂ : ∀ j, IsContractingSimilarity (r₂ j) (S₂ j))
    (hirr : ∃ i : ι₁, ∃ j : ι₂, Irrational (Real.log (r₁ i) / Real.log (r₂ j))) :
    let K₁ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor : Set ℝ)
    let K₂ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor : Set ℝ)
    dimH (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) := by
  intro K₁ K₂
  refine le_antisymm
    ((Metric.dimH_le_upperBoxDim (K₁ + K₂)).trans (upperBoxDim_attractor_add_le hsim₁ hsim₂)) ?_
  have hK₁_ne : K₁.Nonempty :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor.nonempty
  have hK₂_ne : K₂.Nonempty :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor.nonempty
  by_cases h10 : dimH K₁ = 0
  · obtain ⟨x₁, hx₁⟩ := hK₁_ne
    have hsub : (fun y : ℝ ↦ x₁ + y) '' K₂ ⊆ K₁ + K₂ := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨x₁, hx₁, y, hy, rfl⟩
    calc min 1 (dimH K₁ + dimH K₂)
        ≤ dimH K₂ := by rw [h10, zero_add]; exact min_le_right 1 _
      _ = dimH ((fun y : ℝ ↦ x₁ + y) '' K₂) := ((isometry_add_left x₁).dimH_image K₂).symm
      _ ≤ dimH (K₁ + K₂) := dimH_mono hsub
  by_cases h20 : dimH K₂ = 0
  · obtain ⟨x₂, hx₂⟩ := hK₂_ne
    have hsub : (fun x : ℝ ↦ x + x₂) '' K₁ ⊆ K₁ + K₂ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, x₂, hx₂, rfl⟩
    calc min 1 (dimH K₁ + dimH K₂)
        ≤ dimH K₁ := by rw [h20, add_zero]; exact min_le_right 1 _
      _ = dimH ((fun x : ℝ ↦ x + x₂) '' K₁) := ((isometry_add_right x₂).dimH_image K₁).symm
      _ ≤ dimH (K₁ + K₂) := dimH_mono hsub
  have hK₁_le_one : dimH K₁ ≤ 1 := by
    have hKc := (isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor.isCompact
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    have hsub : K₁ ⊆ Icc (-R) R := fun z hz ↦ by
      have hm := mem_closedBall.mp (hR hz)
      rwa [Real.dist_eq, sub_zero, abs_le] at hm
    exact ((Metric.dimH_le_upperBoxDim K₁).trans (Metric.upperBoxDim_mono hsub)).trans
      (upperBoxDim_Icc_le_one (-R) R)
  have hK₂_le_one : dimH K₂ ≤ 1 := by
    have hKc := (isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor.isCompact
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    have hsub : K₂ ⊆ Icc (-R) R := fun z hz ↦ by
      have hm := mem_closedBall.mp (hR hz)
      rwa [Real.dist_eq, sub_zero, abs_le] at hm
    exact ((Metric.dimH_le_upperBoxDim K₂).trans (Metric.upperBoxDim_mono hsub)).trans
      (upperBoxDim_Icc_le_one (-R) R)
  have hK₁_top : dimH K₁ ≠ ⊤ := (hK₁_le_one.trans_lt ENNReal.one_lt_top).ne
  have hK₂_top : dimH K₂ ≠ ⊤ := (hK₂_le_one.trans_lt ENNReal.one_lt_top).ne
  have hd₁_pos : 0 < (dimH K₁).toReal := ENNReal.toReal_pos h10 hK₁_top
  have hd₂_pos : 0 < (dimH K₂).toReal := ENNReal.toReal_pos h20 hK₂_top
  by_contra! hlt
  have hmin_top : min 1 (dimH K₁ + dimH K₂) ≠ ⊤ :=
    ((min_le_left 1 _).trans_lt ENNReal.one_lt_top).ne
  have hsum_top : dimH (K₁ + K₂) ≠ ⊤ :=
    (hlt.trans_le (min_le_left 1 _) |>.trans ENNReal.one_lt_top).ne
  have htoReal_lt : (dimH (K₁ + K₂)).toReal < (min 1 (dimH K₁ + dimH K₂)).toReal :=
    ENNReal.toReal_strict_mono hmin_top hlt
  set s : ℝ := ((dimH (K₁ + K₂)).toReal + (min 1 (dimH K₁ + dimH K₂)).toReal) / 2 with hs_def
  have hs0 : 0 < s := by
    have h0 : 0 ≤ (dimH (K₁ + K₂)).toReal := ENNReal.toReal_nonneg
    linarith [hs_def]
  have hs_gt : dimH (K₁ + K₂) < ENNReal.ofReal s := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hsum_top]
    linarith [hs_def]
  have hs_lt : ENNReal.ofReal s < min 1 (dimH K₁ + dimH K₂) := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal hs0.le hmin_top]
    linarith [hs_def]
  have hs_lt_one : s < 1 := by
    have h1 := hs_lt.trans_le (min_le_left 1 _)
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h1
  have hs_lt_sum : s < (dimH K₁).toReal + (dimH K₂).toReal := by
    have h1 := hs_lt.trans_le (min_le_right 1 _)
    rw [ENNReal.ofReal_lt_iff_lt_toReal hs0.le (ENNReal.add_ne_top.mpr ⟨hK₁_top, hK₂_top⟩),
      ENNReal.toReal_add hK₁_top hK₂_top] at h1
    exact h1
  set δ : ℝ := ((dimH K₁).toReal + (dimH K₂).toReal - s) / 3 with hδ_def
  have hδ_pos : 0 < δ := by linarith [hδ_def]
  let t₁ : ℝ := max ((dimH K₁).toReal / 2) ((dimH K₁).toReal - δ)
  let t₂ : ℝ := max ((dimH K₂).toReal / 2) ((dimH K₂).toReal - δ)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hd₁_pos) (le_max_left _ _)
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (half_pos hd₂_pos) (le_max_left _ _)
  have ht₁_lt : ENNReal.ofReal t₁ < dimH K₁ := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal ht₁_pos.le hK₁_top]
    exact max_lt (half_lt_self hd₁_pos) (by linarith)
  have ht₂_lt : ENNReal.ofReal t₂ < dimH K₂ := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal ht₂_pos.le hK₂_top]
    exact max_lt (half_lt_self hd₂_pos) (by linarith)
  have hs_lt_t : s < t₁ + t₂ := by
    have h1 : (dimH K₁).toReal - δ ≤ t₁ := le_max_right _ _
    have h2 : (dimH K₂).toReal - δ ≤ t₂ := le_max_right _ _
    linarith [hδ_def]
  obtain ⟨ρ₁, hρ₁0, hρ₁1, M₁, hM₁, u₁, _, _, hE₁_sub, hE₁_dim⟩ :=
    exists_homogeneous_pos_subIFS_of_lt_dimH hsim₁ ht₁_pos ht₁_lt
  obtain ⟨ρ₂, hρ₂0, hρ₂1, M₂, hM₂, u₂, _, _, hE₂_sub, hE₂_dim⟩ :=
    exists_homogeneous_pos_subIFS_of_lt_dimH hsim₂ ht₂_pos ht₂_lt
  let : Nonempty (Fin M₁) := ⟨⟨0, NeZero.pos M₁⟩⟩
  let : Nonempty (Fin M₂) := ⟨⟨0, NeZero.pos M₂⟩⟩
  let E₁ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₁0 hρ₁1 u₁)).attractor : Set ℝ)
  let E₂ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ₂0 hρ₂1 u₂)).attractor : Set ℝ)
  have hs_lt_E : ENNReal.ofReal s < min 1 (dimH E₁ + dimH E₂) := by
    refine lt_min ?_ ?_
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hs_lt_one
    · calc ENNReal.ofReal s
          < ENNReal.ofReal (t₁ + t₂) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs_lt_t
        _ = ENNReal.ofReal t₁ + ENNReal.ofReal t₂ :=
            ENNReal.ofReal_add ht₁_pos.le ht₂_pos.le
        _ ≤ dimH E₁ + dimH E₂ := add_le_add hE₁_dim hE₂_dim
  suffices hs_le : ENNReal.ofReal s ≤ dimH (K₁ + K₂) from not_lt_of_ge hs_le hs_gt
  by_cases hρ_irr : Irrational (Real.log ρ₁ / Real.log ρ₂)
  · have hE_ge := dimH_homAffineIFS_add_ge_of_irrational hρ₁0 hρ₁1 hρ₂0 hρ₂1 hρ_irr u₁ u₂
    exact (hs_lt_E.le.trans hE_ge).trans (dimH_mono (add_subset_add hE₁_sub hE₂_sub))
  · rw [Irrational, not_not] at hρ_irr
    obtain ⟨qRat, hqRat⟩ := hρ_irr
    have hlog₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁0 hρ₁1
    have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂0 hρ₂1
    have hdiv_pos : 0 < Real.log ρ₁ / Real.log ρ₂ := div_pos_of_neg_of_neg hlog₁_neg hlog₂_neg
    have hqRat_pos : 0 < qRat := by exact_mod_cast (hqRat ▸ hdiv_pos : (0 : ℝ) < (qRat : ℝ))
    let p : ℕ := qRat.num.natAbs
    let q : ℕ := qRat.den
    have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqRat_pos).ne'
    have hq_pos : 0 < q := qRat.pos
    have hpow_eq : ρ₁ ^ q = ρ₂ ^ p := by
      have hcast : (qRat : ℝ) = (p : ℝ) / (q : ℝ) := by
        rw [Rat.cast_def]
        have hnumZ : (p : ℤ) = qRat.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hqRat_pos).le
        have hnum : (qRat.num : ℝ) = (p : ℝ) := by exact_mod_cast hnumZ.symm
        rw [hnum]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hcross : (q : ℝ) * Real.log ρ₁ = (p : ℝ) * Real.log ρ₂ := by
        have h1 : (p : ℝ) / (q : ℝ) = Real.log ρ₁ / Real.log ρ₂ := hcast ▸ hqRat
        rw [div_eq_div_iff hq_ne hlog₂_neg.ne] at h1
        linarith
      exact Real.log_injOn_pos (pow_pos hρ₁0 q) (pow_pos hρ₂0 p)
        (by simpa [Real.log_pow] using hcross)
    obtain ⟨M₁', hM₁', u₁', hE₁'_eq⟩ := exists_iterated_homAffineIFS hρ₁0 hρ₁1 u₁ hq_pos
    obtain ⟨M₂', hM₂', u₂', hE₂'_eq⟩ := exists_iterated_homAffineIFS hρ₂0 hρ₂1 u₂ hp_pos
    have hρ0 : 0 < ρ₁ ^ q := pow_pos hρ₁0 q
    have hρ1 : ρ₁ ^ q < 1 := pow_lt_one₀ hρ₁0.le hρ₁1 hq_pos.ne'
    let : Nonempty (Fin M₁') := ⟨⟨0, NeZero.pos M₁'⟩⟩
    let : Nonempty (Fin M₂') := ⟨⟨0, NeZero.pos M₂'⟩⟩
    have hE₂''_eq : ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₂')).attractor : Set ℝ) = E₂ := by
      convert hE₂'_eq using 3 <;> simp only [hpow_eq]
    have hs_lt_E' : ENNReal.ofReal s < min 1
        (dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
          (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₁')).attractor : Set ℝ) +
         dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
          (isContractingSimilarity_homAffineIFS hρ0 hρ1 u₂')).attractor : Set ℝ)) := by
      rwa [hE₁'_eq, hE₂''_eq]
    obtain ⟨a, b, ha, hab, hIoo⟩ :=
      exists_nhds_dimH_homAffineIFS_add_smul_ge hρ0 hρ1 u₁' u₂' hs0 hs_lt_E'
    obtain ⟨i₀, j₀, hirr₀⟩ := hirr
    obtain ⟨m, n, hmn_mem⟩ := exists_pow_even_div_mem_Ioo
      (hsim₁ i₀).pos (hsim₁ i₀).lt_one (hsim₂ j₀).pos (hsim₂ j₀).lt_one hirr₀ ha hab
    have hdim_t : ENNReal.ofReal s ≤ dimH (E₁ + ((r₂ j₀) ^ (2 * n) / (r₁ i₀) ^ (2 * m)) • E₂) := by
      have h := hIoo _ hmn_mem
      rwa [hE₁'_eq, hE₂''_eq] at h
    obtain ⟨c₁, hc₁⟩ := iterate_even_isContractingSimilarity (hsim₁ i₀) m
    obtain ⟨c₂, hc₂⟩ := iterate_even_isContractingSimilarity (hsim₂ j₀) n
    have hmap₁ := iterate_mapsTo_attractor hsim₁ i₀ (2 * m)
    have hmap₂ := iterate_mapsTo_attractor hsim₂ j₀ (2 * n)
    set lam : ℝ := (r₁ i₀) ^ (2 * m)
    have hlam_pos : 0 < lam := pow_pos (hsim₁ i₀).pos (2 * m)
    have hsub : (fun z : ℝ ↦ lam * z + (c₁ + c₂)) ''
        (E₁ + ((r₂ j₀) ^ (2 * n) / lam) • E₂) ⊆ K₁ + K₂ := by
      rintro _ ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have hx' : lam * x + c₁ ∈ K₁ := hc₁ x ▸ hmap₁ (hE₁_sub hx)
      have hy' : (r₂ j₀) ^ (2 * n) * y + c₂ ∈ K₂ := hc₂ y ▸ hmap₂ (hE₂_sub hy)
      refine ⟨lam * x + c₁, hx', (r₂ j₀) ^ (2 * n) * y + c₂, hy', ?_⟩
      change (lam * x + c₁) + ((r₂ j₀) ^ (2 * n) * y + c₂) =
        lam * (x + ((r₂ j₀) ^ (2 * n) / lam) * y) + (c₁ + c₂)
      field_simp [hlam_pos.ne']
      ring
    calc ENNReal.ofReal s
        ≤ dimH (E₁ + ((r₂ j₀) ^ (2 * n) / lam) • E₂) := hdim_t
      _ = dimH ((fun z : ℝ ↦ lam * z + (c₁ + c₂)) ''
            (E₁ + ((r₂ j₀) ^ (2 * n) / lam) • E₂)) :=
          (dimH_image_affine_pos hlam_pos (c₁ + c₂) _).symm
      _ ≤ dimH (K₁ + K₂) := dimH_mono hsub

end PeresShmerkinTheorem

section Corollaries

/-- Under the Peres–Shmerkin irrational-ratio hypothesis on two finite nonempty 1D
contracting-similarity IFSs with attractors $K_1, K_2 \subseteq \mathbb{R}$, the packing and
upper box-counting dimensions of $K_1 + K_2$ coincide with its Hausdorff dimension:
$\dim_{\mathrm{P}}(K_1 + K_2) = \overline{\dim}_{\mathrm{B}}(K_1 + K_2) =
\min(1, \dim_{\mathrm{H}}(K_1) + \dim_{\mathrm{H}}(K_2))$. -/
theorem peres_shmerkin_sum_packingDim_and_upperBoxDim
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    {r₁ : ι₁ → ℝ} {S₁ : ι₁ → ℝ → ℝ} (hsim₁ : ∀ i, IsContractingSimilarity (r₁ i) (S₁ i))
    {r₂ : ι₂ → ℝ} {S₂ : ι₂ → ℝ → ℝ} (hsim₂ : ∀ j, IsContractingSimilarity (r₂ j) (S₂ j))
    (hirr : ∃ i : ι₁, ∃ j : ι₂, Irrational (Real.log (r₁ i) / Real.log (r₂ j))) :
    let K₁ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₁).attractor : Set ℝ)
    let K₂ : Set ℝ :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim₂).attractor : Set ℝ)
    Metric.packingDim (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) ∧
      Metric.upperBoxDim (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) := by
  intro K₁ K₂
  have hdimH : dimH (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) :=
    peres_shmerkin_sum_dimH hsim₁ hsim₂ hirr
  have hupper : Metric.upperBoxDim (K₁ + K₂) ≤ min 1 (dimH K₁ + dimH K₂) :=
    upperBoxDim_attractor_add_le hsim₁ hsim₂
  have hbox_eq : Metric.upperBoxDim (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) :=
    le_antisymm hupper (hdimH ▸ Metric.dimH_le_upperBoxDim (K₁ + K₂))
  have hpack_eq : Metric.packingDim (K₁ + K₂) = min 1 (dimH K₁ + dimH K₂) :=
    le_antisymm ((Metric.packingDim_le_upperBoxDim (K₁ + K₂)).trans_eq hbox_eq)
      (hdimH ▸ Metric.dimH_le_packingDim (K₁ + K₂))
  exact ⟨hpack_eq, hbox_eq⟩

end Corollaries

/-! ### Section 3: Unmarked Base Cases and Rational Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma irrational_log_half_div_log_third :
    Irrational (Real.log (1 / 2) / Real.log (1 / 3)) := by
  rintro ⟨q, hq⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hquot : Real.log 2 / Real.log 3 = (q : ℝ) := by
    rw [hq]
    simp
  have hq_pos : 0 < q := by exact_mod_cast (hquot ▸ div_pos hlog2 hlog3 : (0 : ℝ) < (q : ℝ))
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hden_pos : 0 < q.den := q.pos
  have hcast : (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
    rw [Rat.cast_def, ← Int.natAbs_of_nonneg hnum_pos.le]
    rfl
  have hden_real : (0 : ℝ) < ((q.den : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
  have hcross : ((q.num.natAbs : ℕ) : ℝ) * Real.log 3 = ((q.den : ℕ) : ℝ) * Real.log 2 := by
    rw [hcast, div_eq_div_iff hlog3.ne' hden_real.ne'] at hquot
    exact hquot.symm.trans (mul_comm _ _)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ q.num.natAbs := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q.den := by positivity
  have heq_real : (3 : ℝ) ^ q.num.natAbs = (2 : ℝ) ^ q.den :=
    Real.log_injOn_pos h3pos h2pos (by simpa [Real.log_pow] using hcross)
  have heq_nat : 3 ^ q.num.natAbs = 2 ^ q.den := by exact_mod_cast heq_real
  have h2dvd3 : 2 ∣ 3 :=
    Nat.prime_two.dvd_of_dvd_pow (heq_nat ▸ dvd_pow_self 2 hden_pos.ne')
  omega

/-- Two-map dyadic IFS generating $[0, 1]$:
$S_1(i)(x) = x / 2 + i / 2$ for $i \in \mathrm{Fin}\, 2$. -/
noncomputable def dyadicFinIFS : Fin 2 → ℝ → ℝ := fun i x ↦ x / 2 + (i : ℝ) / 2

/-- Evaluation of `Dynamics.dyadicFinIFS`. -/
@[simp]
lemma dyadicFinIFS_apply (i : Fin 2) (x : ℝ) :
    dyadicFinIFS i x = x / 2 + (i : ℝ) / 2 := by rfl

/-- Each branch of `Dynamics.dyadicFinIFS` is a contracting similarity with ratio $1 / 2$. -/
lemma isContractingSimilarity_dyadicFinIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 2) (dyadicFinIFS i) :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    simp only [dyadicFinIFS, Real.dist_eq]
    rw [show x / 2 + (i : ℝ) / 2 - (y / 2 + (i : ℝ) / 2) = (1 / 2) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num)]⟩

/-- Two-map middle-third Cantor IFS indexed by $\mathrm{Fin}\, 2$: $S_2(j)(x) = x / 3 + 2 j / 3$. -/
noncomputable def middleThirdFinIFS : Fin 2 → ℝ → ℝ := fun j x ↦ x / 3 + 2 * (j : ℝ) / 3

/-- Evaluation of `Dynamics.middleThirdFinIFS`. -/
@[simp]
lemma middleThirdFinIFS_apply (j : Fin 2) (x : ℝ) :
    middleThirdFinIFS j x = x / 3 + 2 * (j : ℝ) / 3 := by rfl

/-- Each branch of `Dynamics.middleThirdFinIFS` is a contracting similarity with ratio $1 / 3$. -/
lemma isContractingSimilarity_middleThirdFinIFS (j : Fin 2) :
    IsContractingSimilarity (1 / 3) (middleThirdFinIFS j) :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    simp only [middleThirdFinIFS, Real.dist_eq]
    rw [show x / 3 + 2 * (j : ℝ) / 3 - (y / 3 + 2 * (j : ℝ) / 3) = (1 / 3) * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num)]⟩

private lemma dyadicFinIFS_attractor_eq :
    ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_dyadicFinIFS).attractor : Set ℝ) = Icc (0 : ℝ) 1 := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity isContractingSimilarity_dyadicFinIFS
  let K₀ : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Icc (0 : ℝ) 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩
  have hiUnion : (⋃ i : Fin 2, dyadicFinIFS i '' (K₀ : Set ℝ)) = (K₀ : Set ℝ) := by
    ext x
    simp only [K₀, TopologicalSpace.NonemptyCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk,
      mem_iUnion, mem_image, mem_Icc, dyadicFinIFS]
    constructor
    · rintro ⟨i, y, ⟨hy0, hy1⟩, rfl⟩
      fin_cases i <;> constructor <;> norm_num <;> linarith
    · intro ⟨hx0, hx1⟩
      rcases le_total x (1 / 2) with hx | hx
      · exact ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by simp⟩
      · exact ⟨1, 2 * x - 1, ⟨by linarith, by linarith⟩, by norm_num; ring⟩
  have heq : K₀ = hhyp.isHyperbolicIFS.attractor :=
    eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS hiUnion
  rw [hhyp.attractor_eq]
  exact congrArg SetLike.coe heq.symm

private lemma dimH_Icc_zero_one_eq : dimH (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm
    ((Metric.dimH_le_upperBoxDim (Icc (0 : ℝ) 1)).trans_eq Metric.upperBoxDim_Icc_zero_one)
    one_le_dimH_Icc_of_pointwiseFrostman

/-- Unmarked base-case witness under standard Lean axioms for Peres–Shmerkin resonance: for the
dyadic interval IFS (`Dynamics.dyadicFinIFS`, ratio $1 / 2$) and the middle-third Cantor IFS
(`Dynamics.middleThirdFinIFS`, ratio $1 / 3$), $\frac{\log(1/2)}{\log(1/3)} \notin \mathbb{Q}$
holds and $\dim_{\mathrm{H}}(K_1 + K_2) = 1 = \min(1, \dim_{\mathrm{H}} K_1 +
\dim_{\mathrm{H}} K_2)$ unconditionally. -/
theorem peres_shmerkin_dyadic_cantor_witness :
    let K₁ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_dyadicFinIFS).attractor : Set ℝ)
    let K₂ : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_middleThirdFinIFS).attractor : Set ℝ)
    Irrational (Real.log (1 / 2) / Real.log (1 / 3)) ∧
      dimH (K₁ + K₂) = 1 ∧ min 1 (dimH K₁ + dimH K₂) = 1 := by
  intro K₁ K₂
  have hK₁_eq : K₁ = Icc (0 : ℝ) 1 := dyadicFinIFS_attractor_eq
  refine ⟨irrational_log_half_div_log_third, ?_, ?_⟩
  · have h0_mem : (0 : ℝ) ∈ K₂ := by
      have hfix : simCodingMap middleThirdFinIFS (fun _ ↦ 0) = 0 := by
        have hpre := simCodingMap_seqPrepend
          isContractingSimilarity_middleThirdFinIFS 0 (fun _ : ℕ ↦ (0 : Fin 2))
        have hseq : seqPrepend (0 : Fin 2) (fun _ ↦ 0) = fun _ ↦ 0 := by
          ext n; cases n <;> rfl
        rw [hseq, middleThirdFinIFS] at hpre
        norm_num at hpre
        linarith
      have hmem : simCodingMap middleThirdFinIFS (fun _ ↦ 0) ∈ K₂ := by
        dsimp only [K₂]
        rw [← range_simCodingMap_eq_attractor isContractingSimilarity_middleThirdFinIFS]
        exact ⟨_, rfl⟩
      rwa [hfix] at hmem
    have hK₂_sub : K₂ ⊆ Icc (0 : ℝ) 1 := by
      dsimp only [K₂]
      rw [IsHyperbolicIFSWith.attractor_eq]
      refine attractor_subset_of_mapsTo
        (isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_middleThirdFinIFS)
        isClosed_Icc (nonempty_Icc.mpr zero_le_one) fun j x ⟨hx0, hx1⟩ ↦ ?_
      fin_cases j <;> simp only [middleThirdFinIFS, mem_Icc] <;>
        constructor <;> norm_num <;> linarith
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆ K₁ + K₂ := fun x hx ↦
      ⟨x, hK₁_eq ▸ hx, 0, h0_mem, add_zero x⟩
    have hsum_sub : K₁ + K₂ ⊆ Icc (0 : ℝ) 2 := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hK₁_eq] at hx
      have hy' := hK₂_sub hy
      exact ⟨by linarith [hx.1, hy'.1], by linarith [hx.2, hy'.2]⟩
    have hdim_Icc02 : dimH (Icc (0 : ℝ) 2) = 1 := by
      refine le_antisymm ?_ ?_
      · exact (Metric.dimH_le_upperBoxDim (Icc (0 : ℝ) 2)).trans (upperBoxDim_Icc_le_one 0 2)
      · exact dimH_Icc_zero_one_eq ▸ dimH_mono (fun x ⟨hx0, _⟩ ↦ ⟨hx0, by linarith⟩)
    exact le_antisymm ((dimH_mono hsum_sub).trans_eq hdim_Icc02)
      (dimH_Icc_zero_one_eq ▸ dimH_mono hIcc_sub)
  · have hdim_K₁ : dimH K₁ = 1 := hK₁_eq ▸ dimH_Icc_zero_one_eq
    rw [hdim_K₁]
    exact min_eq_left (self_le_add_right 1 (dimH K₂))

/-- Two-map quarter-scaling Cantor IFS on `Fin 2`: $S(i)(x) = x / 4 + i / 4$. -/
noncomputable def quarterCantorIFS : Fin 2 → ℝ → ℝ := fun i x ↦ x / 4 + (i : ℝ) / 4

/-- Evaluation of `Dynamics.quarterCantorIFS`. -/
@[simp]
lemma quarterCantorIFS_apply (i : Fin 2) (x : ℝ) :
    quarterCantorIFS i x = x / 4 + (i : ℝ) / 4 := by rfl

/-- Each branch of `Dynamics.quarterCantorIFS` is a contracting similarity with ratio $1 / 4$. -/
lemma isContractingSimilarity_quarterCantorIFS (i : Fin 2) :
    IsContractingSimilarity (1 / 4) (quarterCantorIFS i) :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    simp only [quarterCantorIFS, Real.dist_eq]
    rw [show x / 4 + (i : ℝ) / 4 - (y / 4 + (i : ℝ) / 4) = (1 / 4) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num)]⟩

/-- Unmarked sharpness counterexample under standard Lean axioms showing that the irrationality
hypothesis in `Dynamics.peres_shmerkin_sum_dimH` is essential: for the quarter-scaling self-similar
Cantor set $K$ of $S(i)(x) = x / 4 + i / 4$ ($i \in \{0, 1\}$), every contraction ratio pair has
rational logarithmic ratio $\frac{\log(1/4)}{\log(1/4)} = 1$, $\dim_{\mathrm{H}}(K) = 1 / 2$ so
$\min(1, \dim_{\mathrm{H}}(K) + \dim_{\mathrm{H}}(K)) = 1$, whereas $K + K$ lies in the attractor
of a three-branch $1 / 4$-similarity IFS and therefore satisfies
$\dim_{\mathrm{H}}(K + K) \le \frac{\log 3}{\log 4} < 1$. -/
theorem peres_shmerkin_rational_sharpness_witness :
    let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_quarterCantorIFS).attractor : Set ℝ)
    (∀ _ _ : Fin 2, ¬ Irrational (Real.log (1 / 4) / Real.log (1 / 4))) ∧
      dimH K = ENNReal.ofReal (1 / 2) ∧
      dimH (K + K) ≤ ENNReal.ofReal (Real.log 3 / Real.log 4) ∧
      ENNReal.ofReal (Real.log 3 / Real.log 4) < 1 := by
  intro K
  have hnot_irr : ∀ i j : Fin 2, ¬ Irrational (Real.log (1 / 4) / Real.log (1 / 4)) := by
    intro _ _
    have hne : Real.log (1 / 4) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    rw [div_self hne]
    simp
  have hosc : SatisfiesOSC quarterCantorIFS := by
    refine ⟨Ioo 0 (1 / 3), isOpen_Ioo, isBounded_Ioo 0 (1 / 3), ⟨1 / 6, by norm_num⟩, ?_, ?_⟩
    · rintro i _ ⟨x, hx, rfl⟩
      fin_cases i <;> simp only [quarterCantorIFS, mem_Ioo] <;>
        constructor <;> norm_num <;> linarith [hx.1, hx.2]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine disjoint_left.mpr fun _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ ↦ ?_
        simp only [quarterCantorIFS] at h1 h2
        norm_num at h1 h2
        linarith [hx.2, hy.1]
      · refine disjoint_left.mpr fun _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ ↦ ?_
        simp only [quarterCantorIFS] at h1 h2
        norm_num at h1 h2
        linarith [hx.1, hy.2]
      · exact absurd rfl hij
  have hdim_K : dimH K = ENNReal.ofReal (1 / 2) := by
    have hK_lim : K = infiniteLimitSet quarterCantorIFS := by
      dsimp only [K]
      rw [← range_simCodingMap_eq_attractor isContractingSimilarity_quarterCantorIFS,
        infiniteLimitSet_def]
    rw [hK_lim, dimH_infiniteLimitSet_eq_sInf isContractingSimilarity_quarterCantorIFS
      (by norm_num : (1 / 4 : ℝ) < 1) (fun _ ↦ le_rfl) (Set.finite_range _).isBounded hosc]
    have hhalf_eq : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    let halfNN : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hhalf_coe : (halfNN : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      have h1 : (halfNN : ℝ) = 1 / 2 := rfl
      rw [← h1, ENNReal.ofReal_coe_nnreal]
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le halfNN ?_).trans_eq hhalf_coe
      rw [tsum_fintype, Fin.sum_univ_two]
      change ENNReal.ofReal ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ≤ 1
      rw [hhalf_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]
    · rw [← hhalf_coe]
      refine le_iInf₂ fun t ht ↦ ENNReal.coe_le_coe.mpr ?_
      rw [tsum_fintype, Fin.sum_univ_two,
        ← ENNReal.ofReal_add (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (by norm_num) _),
        ← two_mul, ENNReal.ofReal_le_one] at ht
      have hpow_le : (1 / 4 : ℝ) ^ (t : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hhalf_eq]
        linarith
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.exp_le_exp] at hpow_le
      have hlog_neg : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hle_half : (1 / 2 : ℝ) ≤ (t : ℝ) := by nlinarith
      exact_mod_cast hle_half
  let T : Fin 3 → ℝ → ℝ := fun k z ↦ z / 4 + (k : ℝ) / 4
  have hsimT : ∀ k : Fin 3, IsContractingSimilarity (1 / 4) (T k) := fun k ↦
    ⟨by norm_num, by norm_num, fun x y ↦ by
      simp only [T, Real.dist_eq]
      rw [show x / 4 + (k : ℝ) / 4 - (y / 4 + (k : ℝ) / 4) = (1 / 4) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num)]⟩
  have hK_sub : K ⊆ Icc (0 : ℝ) (1 / 3) := by
    dsimp only [K]
    rw [IsHyperbolicIFSWith.attractor_eq]
    refine attractor_subset_of_mapsTo
      (isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_quarterCantorIFS)
      isClosed_Icc (nonempty_Icc.mpr (by norm_num)) fun i x ⟨hx0, hx1⟩ ↦ ?_
    fin_cases i <;> simp only [quarterCantorIFS, mem_Icc] <;>
      constructor <;> norm_num <;> linarith
  have hKK_sub_Icc : K + K ⊆ Icc (0 : ℝ) (2 / 3) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := hK_sub hx
    have hy' := hK_sub hy
    exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩
  have hKK_step : K + K ⊆ ⋃ k : Fin 3, T k '' (K + K) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hKi : K = ⋃ i : Fin 2, quarterCantorIFS i '' K := by
      dsimp only [K]
      rw [IsHyperbolicIFSWith.attractor_eq]
      exact (iUnion_image_attractor
        (isHyperbolicIFS_of_isContractingSimilarity
          isContractingSimilarity_quarterCantorIFS)).symm
    have hx' : x ∈ ⋃ i : Fin 2, quarterCantorIFS i '' K := hKi ▸ hx
    have hy' : y ∈ ⋃ j : Fin 2, quarterCantorIFS j '' K := hKi ▸ hy
    rcases mem_iUnion.mp hx' with ⟨i, x₀, hx₀, rfl⟩
    rcases mem_iUnion.mp hy' with ⟨j, y₀, hy₀, rfl⟩
    let k : Fin 3 := ⟨i.1 + j.1, by omega⟩
    refine mem_iUnion.mpr ⟨k, x₀ + y₀, add_mem_add hx₀ hy₀, ?_⟩
    have hk_cast : (k : ℝ) = (i : ℝ) + (j : ℝ) := by simp [k]
    simp only [T, quarterCantorIFS, hk_cast]
    ring
  have hKK_sub_lim : K + K ⊆ infiniteLimitSet T := by
    have hIcc_maps : ∀ k : Fin 3, MapsTo (T k) (Icc (0 : ℝ) (2 / 3)) (Icc (0 : ℝ) (2 / 3)) := by
      intro k z ⟨hz0, hz1⟩
      fin_cases k <;> simp only [T, mem_Icc] <;>
        constructor <;> norm_num <;> linarith
    have hlim_eq := infiniteLimitSet_eq_iUnion_iInter hsimT (by norm_num : (1 / 4 : ℝ) < 1)
      (fun _ ↦ le_rfl) (Set.finite_range _).isBounded
      isCompact_Icc (nonempty_Icc.mpr (by norm_num)) hIcc_maps
    rw [hlim_eq]
    intro z hz
    have hstep_choice : ∀ u : ℝ, u ∈ K + K → ∃ k : Fin 3, ∃ v ∈ K + K, T k v = u := fun u hu ↦
      mem_iUnion.mp (hKK_step hu)
    let step : {u : ℝ // u ∈ K + K} → Fin 3 × {u : ℝ // u ∈ K + K} := fun u ↦
      let h := hstep_choice u.1 u.2
      (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
    let state : ℕ → {u : ℝ // u ∈ K + K} := fun n ↦ (Prod.snd ∘ step)^[n] ⟨z, hz⟩
    let ω : ℕ → Fin 3 := fun n ↦ (step (state n)).1
    refine mem_iUnion.mpr ⟨ω, mem_iInter.mpr fun n ↦ ?_⟩
    have hrel : ∀ n : ℕ, wordMap T (seqRestrict ω n) (state n).1 = z := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton]
        have hstep_eq : T (ω n) (state (n + 1)).1 = (state n).1 := by
          dsimp only [ω, state]
          rw [Function.iterate_succ_apply']
          exact (hstep_choice (state n).1 (state n).2).choose_spec.choose_spec.2
        rw [hstep_eq, ih]
    exact ⟨(state n).1, hKK_sub_Icc (state n).2, hrel n⟩
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog3_lt_log4 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  let s₀ : ℝ≥0 := ⟨Real.log 3 / Real.log 4, (div_pos hlog3_pos hlog4_pos).le⟩
  have hpow4 : (1 / 4 : ℝ) ^ (s₀ : ℝ) = 1 / 3 := by
    change (1 / 4 : ℝ) ^ (Real.log 3 / Real.log 4) = 1 / 3
    have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h14, ← Real.exp_mul, show (-Real.log 4) * (Real.log 3 / Real.log 4) = -Real.log 3 by
      field_simp [hlog4_pos.ne'], Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hdim_T_le : dimH (infiniteLimitSet T) ≤ (s₀ : ℝ≥0∞) := by
    refine dimH_infiniteLimitSet_le hsimT (by norm_num : (1 / 4 : ℝ) < 1)
      (fun _ ↦ le_rfl) (Set.finite_range _).isBounded ?_
    rw [tsum_fintype, Fin.sum_univ_three, add_assoc]
    change ENNReal.ofReal ((1 / 4 : ℝ) ^ (s₀ : ℝ)) +
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ (s₀ : ℝ)) + ENNReal.ofReal ((1 / 4 : ℝ) ^ (s₀ : ℝ))) ≤ 1
    rw [hpow4, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 3 : ℝ) + ((1 / 3 : ℝ) + 1 / 3) = 1 by norm_num, ENNReal.ofReal_one]
  have hcoe_s₀ : (s₀ : ℝ≥0∞) = ENNReal.ofReal (Real.log 3 / Real.log 4) := by
    have hcoe : (s₀ : ℝ) = Real.log 3 / Real.log 4 := rfl
    rw [← hcoe, ENNReal.ofReal_coe_nnreal]
  refine ⟨hnot_irr, hdim_K, (dimH_mono hKK_sub_lim).trans (hdim_T_le.trans_eq hcoe_s₀), ?_⟩
  rw [ENNReal.ofReal_lt_one]
  exact (div_lt_one hlog4_pos).mpr hlog3_lt_log4

end BaseCasesAndSharpness

end Dynamics

end
