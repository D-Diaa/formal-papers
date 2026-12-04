module

public import PaperLib.Topology.MetricSpace.DoubleGluedSpace
public import PaperLib.Topology.MetricSpace.EuclideanDistortion.OrbitDistortion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quotient–Orbit Embeddings and Double-Glued Space Distortion Bounds

Given a pseudometric space $X$ carrying an isometric action of a group $G$, a map
$\phi \colon X / G \to H'$ into a real inner product space, and a map $\psi \colon X \to H$ into a
real inner product space carrying an isometric $G$-action, the **quotient–orbit embedding**
$x \mapsto (\phi([x]), c \cdot \alpha \cdot \psi(x)) \in H' \times_2 H$ yields explicit
bi-Lipschitz distortion bounds whenever $\psi$ is Lipschitz, **orbit expanding**, and
**alignment preserving**.

## Main declarations

* `Metric.IsOrbitExpanding`, `Metric.isOrbitExpanding_def`, `Metric.isOrbitExpanding_iff`:
  the orbit-expansion condition $d_X(g \cdot x, x) \le \|\psi(x) - g \cdot \psi(x)\|$.
* `Metric.IsAlignmentPreserving`, `Metric.isAlignmentPreserving_def`,
  `Metric.isAlignmentPreserving_iff`: simultaneous minimization of $d_X(x, g \cdot y)$ and
  $\|\psi(x) - g \cdot \psi(y)\|$ over $g \in G$.
* `Metric.quotientOrbitScale`: the scaling factor $c \in \{1, \sqrt{2}, 2\}$ depending on whether
  $G = \langle \sigma \rangle$ acts by $-\mathrm{id}$ on $H$ and on $\dim H$.
* `Metric.quotientOrbitMap`: the combined map $x \mapsto (\phi([x]), s \cdot \psi(x))$ into
  `WithLp 2 (H' × H)`.
* `Metric.quotientOrbitMap_dist_bounds`,
  `Metric.semimetricDistortion_quotientOrbitMap_le_of_bounds`,
  `Metric.semimetricDistortion_quotientOrbitMap_le_of_exists_dist_pos`,
  `Metric.semimetricDistortion_quotientOrbitMap_le`,
  `Metric.hilbertDistortion_le_of_orbitExpanding_alignmentPreserving`: quantitative upper bounds
  on $\kappa(\Psi)$ and $c_2(X)$.
* `Metric.DoubleGluedSpace.isOrbitExpanding_signedInfDist`,
  `Metric.DoubleGluedSpace.isAlignmentPreserving_signedInfDist`,
  `Metric.DoubleGluedSpace.fold`,
  `Metric.DoubleGluedSpace.semimetricDistortion_quotientOrbit_le_of_bounds`,
  `Metric.DoubleGluedSpace.semimetricDistortion_quotientOrbit_le`,
  `Metric.DoubleGluedSpace.hilbertDistortion_bounds`: specialization to double glued spaces
  $Y \sqcup_Z Y$, yielding $c_2(Y) \le c_2(Y \sqcup_Z Y) \le \sqrt{2} \sqrt{c_2(Y)^2 + 1}$.
* `Metric.DoubleGluedSpace.not_semimetricDistortion_unscaled_large_scale`,
  `Metric.DoubleGluedSpace.not_semimetricDistortion_unscaled_small_scale`: explicit sharpness
  witnesses showing that omitting the $\alpha_\phi$-scaling in the vertical coordinate of the
  double-glued embedding violates $\kappa(\Psi) \le \sqrt{2} \sqrt{\kappa(\phi)^2 + 1}$ for both
  $\alpha_\phi > 1$ and $\alpha_\phi < 1$.
-/

public section

open Filter Function Set
open scoped ENNReal InnerProductSpace Metric MulAction NNReal

namespace Metric

universe u v w z

section OrbitAlignmentDefs

/-- A map $\psi \colon X \to H$ into a real inner product space is **orbit expanding** for
$G$-actions on $X$ and $H$ if $d_X(g \cdot x, x) \le \|\psi(x) - g \cdot \psi(x)\|$ for all
$x \in X$ and $g \in G$. -/
@[expose]
def IsOrbitExpanding (G : Type v) (X : Type u) (H : Type w) [Group G] [PseudoMetricSpace X]
    [NormedAddCommGroup H] [MulAction G X] [MulAction G H]
    (ψ : X → H) : Prop :=
  ∀ (x : X) (g : G), dist (g • x) x ≤ ‖ψ x - g • ψ x‖

/-- Definitional unfolding of `Metric.IsOrbitExpanding`. -/
theorem isOrbitExpanding_def (G : Type v) (X : Type u) (H : Type w) [Group G]
    [PseudoMetricSpace X] [NormedAddCommGroup H]
    [MulAction G X] [MulAction G H] (ψ : X → H) :
    IsOrbitExpanding G X H ψ = ∀ (x : X) (g : G), dist (g • x) x ≤ ‖ψ x - g • ψ x‖ :=
  rfl

/-- Characterization of `Metric.IsOrbitExpanding`. -/
@[simp]
theorem isOrbitExpanding_iff {G : Type v} {X : Type u} {H : Type w} [Group G]
    [PseudoMetricSpace X] [NormedAddCommGroup H]
    [MulAction G X] [MulAction G H] {ψ : X → H} :
    IsOrbitExpanding G X H ψ ↔ ∀ (x : X) (g : G), dist (g • x) x ≤ ‖ψ x - g • ψ x‖ :=
  Iff.rfl

/-- A map $\psi \colon X \to H$ into a real inner product space is **alignment preserving** for
$G$-actions on $X$ and $H$ if every pair $(x, y)$ admits a $g \in G$ simultaneously minimizing
$d_X(x, g \cdot y)$ and $\|\psi(x) - g \cdot \psi(y)\|$. -/
@[expose]
def IsAlignmentPreserving (G : Type v) (X : Type u) (H : Type w) [Group G]
    [PseudoMetricSpace X] [NormedAddCommGroup H] [MulAction G X] [MulAction G H]
    (ψ : X → H) : Prop :=
  ∀ x y : X, ∃ g : G,
    (∀ h : G, dist x (g • y) ≤ dist x (h • y)) ∧
      (∀ h : G, ‖ψ x - g • ψ y‖ ≤ ‖ψ x - h • ψ y‖)

/-- Definitional unfolding of `Metric.IsAlignmentPreserving`. -/
theorem isAlignmentPreserving_def (G : Type v) (X : Type u) (H : Type w) [Group G]
    [PseudoMetricSpace X] [NormedAddCommGroup H]
    [MulAction G X] [MulAction G H] (ψ : X → H) :
    IsAlignmentPreserving G X H ψ =
      ∀ x y : X, ∃ g : G,
        (∀ h : G, dist x (g • y) ≤ dist x (h • y)) ∧
          (∀ h : G, ‖ψ x - g • ψ y‖ ≤ ‖ψ x - h • ψ y‖) :=
  rfl

/-- Characterization of `Metric.IsAlignmentPreserving`. -/
@[simp]
theorem isAlignmentPreserving_iff {G : Type v} {X : Type u} {H : Type w} [Group G]
    [PseudoMetricSpace X] [NormedAddCommGroup H]
    [MulAction G X] [MulAction G H] {ψ : X → H} :
    IsAlignmentPreserving G X H ψ ↔
      ∀ x y : X, ∃ g : G,
        (∀ h : G, dist x (g • y) ≤ dist x (h • y)) ∧
          (∀ h : G, ‖ψ x - g • ψ y‖ ≤ ‖ψ x - h • ψ y‖) :=
  Iff.rfl

/-- The quotient–orbit vertical scaling constant $c \in \{1, \sqrt{2}, 2\}$: equal to $1$ if $G$
is generated by an element acting as $-\mathrm{id}$ on $H$ and $\dim H = 1$, $\sqrt{2}$ if
$\dim H > 1$, and $2$ otherwise. -/
@[expose]
noncomputable def quotientOrbitScale (G : Type v) (H : Type w) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] : ℝ :=
  @ite ℝ (∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v) (Classical.propDecidable _)
    (@ite ℝ (Module.rank ℝ H = 1) (Classical.propDecidable _) 1
      (@ite ℝ (1 < Module.rank ℝ H) (Classical.propDecidable _) (Real.sqrt 2) 2))
    2

/-- Definitional unfolding of `Metric.quotientOrbitScale`. -/
theorem quotientOrbitScale_def (G : Type v) (H : Type w) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] :
    quotientOrbitScale G H =
      @ite ℝ (∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v) (Classical.propDecidable _)
        (@ite ℝ (Module.rank ℝ H = 1) (Classical.propDecidable _) 1
          (@ite ℝ (1 < Module.rank ℝ H) (Classical.propDecidable _) (Real.sqrt 2) 2))
        2 :=
  rfl

/-- Evaluation of `Metric.quotientOrbitScale` in the cyclic sign-inversion $1$-dimensional case. -/
theorem quotientOrbitScale_eq_one_of {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H]
    (hσ : ∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v)
    (hdim : Module.rank ℝ H = 1) :
    quotientOrbitScale G H = 1 := by
  rw [quotientOrbitScale_def]
  split_ifs
  rfl

/-- Finite-dimensional `finrank` specialization of `Metric.quotientOrbitScale_eq_one_of`. -/
theorem quotientOrbitScale_eq_one_of_finrank {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H]
    (hσ : ∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v)
    (hdim : Module.finrank ℝ H = 1) :
    quotientOrbitScale G H = 1 :=
  quotientOrbitScale_eq_one_of hσ (Module.rank_eq_one_iff_finrank_eq_one.mpr hdim)

/-- Evaluation of `Metric.quotientOrbitScale` in the cyclic sign-inversion higher-dimensional
case (valid for both finite- and infinite-dimensional Hilbert spaces). -/
theorem quotientOrbitScale_eq_sqrt_two_of {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H]
    (hσ : ∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v)
    (hdim : 1 < Module.rank ℝ H) :
    quotientOrbitScale G H = Real.sqrt 2 := by
  have hne : Module.rank ℝ H ≠ 1 := ne_of_gt hdim
  rw [quotientOrbitScale_def]
  split_ifs
  rfl

/-- Finite-dimensional `finrank` specialization of `Metric.quotientOrbitScale_eq_sqrt_two_of`. -/
theorem quotientOrbitScale_eq_sqrt_two_of_finrank {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H]
    (hσ : ∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v)
    (hdim : 1 < Module.finrank ℝ H) :
    quotientOrbitScale G H = Real.sqrt 2 := by
  have _ : Module.Finite ℝ H := Module.finite_of_finrank_pos (by omega)
  have hrank : (1 : Cardinal) < Module.rank ℝ H := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  exact quotientOrbitScale_eq_sqrt_two_of hσ hrank

/-- Lower bound `1 ≤ quotientOrbitScale G H`. -/
theorem one_le_quotientOrbitScale (G : Type v) (H : Type w) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] :
    1 ≤ quotientOrbitScale G H := by
  classical
  rw [quotientOrbitScale_def]
  split_ifs
  · exact le_rfl
  · exact Real.one_le_sqrt.mpr (by norm_num)
  · norm_num
  · norm_num

/-- Positivity of `Metric.quotientOrbitScale`. -/
theorem quotientOrbitScale_pos (G : Type v) (H : Type w) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] :
    0 < quotientOrbitScale G H :=
  zero_lt_one.trans_le (one_le_quotientOrbitScale G H)

/-- Upper bound `quotientOrbitScale G H ≤ 2`. -/
theorem quotientOrbitScale_le_two (G : Type v) (H : Type w) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] :
    quotientOrbitScale G H ≤ 2 := by
  classical
  rw [quotientOrbitScale_def]
  split_ifs
  · norm_num
  · exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  · exact le_rfl
  · exact le_rfl

/-- The quotient–orbit map $x \mapsto (\phi([x]), s \cdot \psi(x)) \in H' \times_2 H$. -/
@[expose]
def quotientOrbitMap {G : Type v} {X : Type u} {H : Type w} {H' : Type z} [Group G] [MulAction G X]
    [SMul ℝ H] (φ : MulAction.orbitRel.Quotient G X → H') (s : ℝ) (ψ : X → H) (x : X) :
    WithLp 2 (H' × H) :=
  WithLp.toLp 2 (φ (Quotient.mk (MulAction.orbitRel G X) x), s • ψ x)

/-- Definitional unfolding of `Metric.quotientOrbitMap`. -/
theorem quotientOrbitMap_def {G : Type v} {X : Type u} {H : Type w} {H' : Type z}
    [Group G] [MulAction G X] [SMul ℝ H] (φ : MulAction.orbitRel.Quotient G X → H') (s : ℝ)
    (ψ : X → H) :
    quotientOrbitMap φ s ψ =
      fun x ↦ WithLp.toLp 2 (φ (Quotient.mk (MulAction.orbitRel G X) x), s • ψ x) :=
  rfl

/-- Pointwise evaluation of `Metric.quotientOrbitMap`. -/
@[simp]
theorem quotientOrbitMap_apply {G : Type v} {X : Type u} {H : Type w} {H' : Type z}
    [Group G] [MulAction G X] [SMul ℝ H] (φ : MulAction.orbitRel.Quotient G X → H') (s : ℝ)
    (ψ : X → H) (x : X) :
    quotientOrbitMap φ s ψ x =
      WithLp.toLp 2 (φ (Quotient.mk (MulAction.orbitRel G X) x), s • ψ x) :=
  rfl

/-- First coordinate of `Metric.quotientOrbitMap`. -/
@[simp]
theorem quotientOrbitMap_fst {G : Type v} {X : Type u} {H : Type w} {H' : Type z}
    [Group G] [MulAction G X] [SMul ℝ H] (φ : MulAction.orbitRel.Quotient G X → H') (s : ℝ)
    (ψ : X → H) (x : X) :
    (quotientOrbitMap φ s ψ x).ofLp.1 = φ (Quotient.mk (MulAction.orbitRel G X) x) :=
  rfl

/-- Second coordinate of `Metric.quotientOrbitMap`. -/
@[simp]
theorem quotientOrbitMap_snd {G : Type v} {X : Type u} {H : Type w} {H' : Type z}
    [Group G] [MulAction G X] [SMul ℝ H] (φ : MulAction.orbitRel.Quotient G X → H') (s : ℝ)
    (ψ : X → H) (x : X) :
    (quotientOrbitMap φ s ψ x).ofLp.2 = s • ψ x :=
  rfl

end OrbitAlignmentDefs

section CoreTheorem

private lemma zpow_even_neg_smul {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [MulAction G H]
    {σ : G} (hσ : ∀ v : H, σ • v = -v) (k : ℤ) (v : H) :
    ((σ ^ (2 * k)) : G) • v = v := by
  have hsq : (σ ^ (2 : ℤ)) • v = v := by
    rw [zpow_two, mul_smul, hσ, hσ, neg_neg]
  have hinv_sq : ((σ ^ (2 : ℤ))⁻¹) • v = v := by
    calc ((σ ^ (2 : ℤ))⁻¹) • v
        = ((σ ^ (2 : ℤ))⁻¹) • ((σ ^ (2 : ℤ)) • v) := by rw [hsq]
      _ = v := inv_smul_smul _ v
  rw [zpow_mul]
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
      rw [zpow_add, mul_smul, zpow_one, hsq, ih]
  | pred i ih =>
      rw [zpow_sub, mul_smul, zpow_one, hinv_sq, ih]

private lemma zpow_odd_neg_smul {G : Type v} {H : Type w} [Group G]
    [NormedAddCommGroup H] [MulAction G H]
    {σ : G} (hσ : ∀ v : H, σ • v = -v) (k : ℤ) (v : H) :
    (σ ^ (2 * k + 1)) • v = -v := by
  rw [zpow_add, zpow_one, mul_smul, hσ, zpow_even_neg_smul hσ k (-v)]

private lemma inner_eq_neg_norm_mul_norm_of_finrank_eq_one {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (hdim : Module.finrank ℝ H = 1)
    {u v : H} (huv : ⟪u, v⟫_ℝ ≤ 0) :
    ⟪u, v⟫_ℝ = -(‖u‖ * ‖v‖) := by
  obtain ⟨e, he0, he⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨a, rfl⟩ := he u
  obtain ⟨b, rfl⟩ := he v
  have he2 : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he0)
  have hinner : ⟪a • e, b • e⟫_ℝ = a * b * ‖e‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hab : a * b ≤ 0 := nonpos_of_mul_nonpos_left (hinner ▸ huv) he2
  have hab_abs : a * b = -(|a| * |b|) := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · have h0 : a = 0 ∨ b = 0 :=
        mul_eq_zero.mp (le_antisymm hab (mul_nonneg_of_nonpos_of_nonpos ha hb))
      rcases h0 with rfl | rfl <;> simp
    · rw [abs_of_nonpos ha, abs_of_pos hb]; ring
    · rw [abs_of_pos ha, abs_of_nonpos hb]; ring
    · linarith [mul_pos ha hb]
  rw [hinner, hab_abs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  ring

private lemma orbit_displacement_le_scale_mul_norm_sub_ordered {G : Type v} {X : Type u}
    {H : Type w} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    {ψ : X → H} (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ)
    {x y : X} (hle : ‖ψ x‖ ≤ ‖ψ y‖) :
    ∃ g : G,
      (∀ h : G, dist x (g • y) ≤ dist x (h • y)) ∧
      dist x (g • x) ≤ quotientOrbitScale G H * ‖ψ x - ψ y‖ := by
  obtain ⟨g, hminX, hminH⟩ := halign x y
  refine ⟨g, hminX, ?_⟩
  have hgen : dist x (g • x) ≤ 2 * ‖ψ x - ψ y‖ := by
    calc dist x (g • x) = dist (g • x) x := dist_comm _ _
      _ ≤ ‖ψ x - g • ψ x‖ := hexp x g
      _ ≤ ‖ψ x - g • ψ y‖ + ‖g • ψ y - g • ψ x‖ := by
          simpa only [dist_eq_norm] using dist_triangle (ψ x) (g • ψ y) (g • ψ x)
      _ = ‖ψ x - g • ψ y‖ + ‖ψ x - ψ y‖ := by
          congr 1
          simpa only [dist_eq_norm, norm_sub_rev (ψ x) (ψ y)] using dist_smul g (ψ y) (ψ x)
      _ ≤ ‖ψ x - (1 : G) • ψ y‖ + ‖ψ x - ψ y‖ := add_le_add (hminH 1) le_rfl
      _ = 2 * ‖ψ x - ψ y‖ := by rw [one_smul]; ring
  classical
  by_cases hcyc : ∃ σ : G, Subgroup.zpowers σ = ⊤ ∧ ∀ v : H, σ • v = -v
  · obtain ⟨σ, hσ_gen, hσ_neg⟩ := hcyc
    have hg_mem : g ∈ Subgroup.zpowers σ := hσ_gen ▸ Subgroup.mem_top g
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h0 : dist x ((σ ^ (2 * k)) • x) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        rw [dist_comm]
        calc dist ((σ ^ (2 * k)) • x) x
            ≤ ‖ψ x - (σ ^ (2 * k)) • ψ x‖ := hexp x (σ ^ (2 * k))
          _ = ‖ψ x - ψ x‖ := by rw [zpow_even_neg_smul hσ_neg k (ψ x)]
          _ = 0 := by simp
      rw [h0]
      exact mul_nonneg (quotientOrbitScale_pos G H).le (norm_nonneg _)
    · have hdiff : dist (σ • x) ((σ ^ (2 * k + 1)) • x) = 0 := by
        rw [add_comm (2 * k) 1, zpow_add, zpow_one, mul_smul, dist_smul]
        refine le_antisymm ?_ dist_nonneg
        rw [dist_comm]
        calc dist ((σ ^ (2 * k)) • x) x
            ≤ ‖ψ x - (σ ^ (2 * k)) • ψ x‖ := hexp x (σ ^ (2 * k))
          _ = ‖ψ x - ψ x‖ := by rw [zpow_even_neg_smul hσ_neg k (ψ x)]
          _ = 0 := by simp
      have hdx : dist x ((σ ^ (2 * k + 1)) • x) ≤ 2 * ‖ψ x‖ := by
        calc dist x ((σ ^ (2 * k + 1)) • x)
            ≤ dist x (σ • x) + dist (σ • x) ((σ ^ (2 * k + 1)) • x) := dist_triangle _ _ _
          _ = dist (σ • x) x := by rw [hdiff, add_zero, dist_comm]
          _ ≤ ‖ψ x - σ • ψ x‖ := hexp x σ
          _ = ‖ψ x - (-ψ x)‖ := by rw [hσ_neg]
          _ = ‖(2 : ℝ) • ψ x‖ := by rw [sub_neg_eq_add, two_smul]
          _ = 2 * ‖ψ x‖ := by rw [norm_smul, Real.norm_ofNat]
      have hnorm_sum : ‖ψ x + ψ y‖ ≤ ‖ψ x - ψ y‖ := by
        calc ‖ψ x + ψ y‖ = ‖ψ x - (-ψ y)‖ := by rw [sub_neg_eq_add]
          _ = ‖ψ x - (σ ^ (2 * k + 1)) • ψ y‖ := by rw [zpow_odd_neg_smul hσ_neg k (ψ y)]
          _ ≤ ‖ψ x - (1 : G) • ψ y‖ := hminH 1
          _ = ‖ψ x - ψ y‖ := by rw [one_smul]
      have hinner_nonpos : ⟪ψ x, ψ y⟫_ℝ ≤ 0 := by
        have hsq : ‖ψ x + ψ y‖ ^ 2 ≤ ‖ψ x - ψ y‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_sum
        rw [norm_add_sq_real, norm_sub_sq_real] at hsq
        linarith
      by_cases hdim1 : Module.rank ℝ H = 1
      · rw [quotientOrbitScale_eq_one_of ⟨σ, hσ_gen, hσ_neg⟩ hdim1, one_mul]
        have hfin1 : Module.finrank ℝ H = 1 := Module.rank_eq_one_iff_finrank_eq_one.mp hdim1
        have heq_neg := inner_eq_neg_norm_mul_norm_of_finrank_eq_one hfin1 hinner_nonpos
        have hsq : 4 * ‖ψ x‖ ^ 2 ≤ ‖ψ x - ψ y‖ ^ 2 := by
          rw [norm_sub_sq_real, heq_neg]
          nlinarith [norm_nonneg (ψ x), norm_nonneg (ψ y)]
        have h2le : 2 * ‖ψ x‖ ≤ ‖ψ x - ψ y‖ := by
          refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
          nlinarith
        exact hdx.trans h2le
      · by_cases hdim_gt : 1 < Module.rank ℝ H
        · rw [quotientOrbitScale_eq_sqrt_two_of ⟨σ, hσ_gen, hσ_neg⟩ hdim_gt]
          have hsq : 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x - ψ y‖ ^ 2 := by
            rw [norm_sub_sq_real]
            nlinarith [norm_nonneg (ψ x), norm_nonneg (ψ y)]
          have h2le : 2 * ‖ψ x‖ ≤ Real.sqrt 2 * ‖ψ x - ψ y‖ := by
            refine (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _)
              (norm_nonneg _))).mp ?_
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith
          exact hdx.trans h2le
        · have hq : quotientOrbitScale G H = 2 := by
            rw [quotientOrbitScale_def]
            split_ifs
            all_goals rfl
          rw [hq]
          exact hgen
  · have hq : quotientOrbitScale G H = 2 := by
      rw [quotientOrbitScale_def, ite_eq_right_iff.mpr fun h ↦ (hcyc h).elim]
    rw [hq]
    exact hgen

private lemma dist_sq_prodL2_hilbert {H₁ : Type z} {H₂ : Type w}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (u v : WithLp 2 (H₁ × H₂)) :
    dist u v ^ 2 = dist u.ofLp.1 v.ofLp.1 ^ 2 + dist u.ofLp.2 v.ofLp.2 ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- **Quotient–orbit embedding distance bounds** (`Theorem \ref{thm.align preserve}`):
if $\phi \colon X / G \to H'$ satisfies $\alpha\,d_{X/G} \le d_{H'}(\phi, \phi) \le \beta\,d_{X/G}$
with $\alpha > 0$, and $\psi \colon X \to H$ is $\gamma$-Lipschitz ($\gamma \ge 0$), orbit
expanding, and alignment preserving, then $\Psi(x) = (\phi([x]), (c \cdot \alpha) \cdot \psi(x))$
satisfies
$\frac{\alpha}{\sqrt{2}}\,d_X(x, y) \le d(\Psi(x), \Psi(y)) \le
\sqrt{\beta^2 + (\alpha c \gamma)^2}\,d_X(x, y)$ for all $x, y \in X$. -/
theorem quotientOrbitMap_dist_bounds {G : Type v} {X : Type u} {H : Type w} {H' : Type z}
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    [NormedAddCommGroup H']
    {α β γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ)
    {φ : MulAction.orbitRel.Quotient G X → H'}
    (hφ : ∀ q₁ q₂ : MulAction.orbitRel.Quotient G X,
      let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
      α * dist q₁ q₂ ≤ dist (φ q₁) (φ q₂) ∧ dist (φ q₁) (φ q₂) ≤ β * dist q₁ q₂)
    {ψ : X → H} (hψ_lip : ∀ x y : X, dist (ψ x) (ψ y) ≤ γ * dist x y)
    (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ) (x y : X) :
    let c := quotientOrbitScale G H
    let Ψ := quotientOrbitMap φ (c * α) ψ
    (α / Real.sqrt 2) * dist x y ≤ dist (Ψ x) (Ψ y) ∧
      dist (Ψ x) (Ψ y) ≤ Real.sqrt (β ^ 2 + (α * c * γ) ^ 2) * dist x y := by
  let _ : PseudoMetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
  set c : ℝ := quotientOrbitScale G H
  set Ψ : X → WithLp 2 (H' × H) := quotientOrbitMap φ (c * α) ψ
  have hc0 : 0 ≤ c := (quotientOrbitScale_pos G H).le
  refine ⟨?_, ?_⟩
  · have hlower_of : ∀ a b : X, ‖ψ a‖ ≤ ‖ψ b‖ →
        (α / Real.sqrt 2) * dist a b ≤ dist (Ψ a) (Ψ b) := by
      intro a b hle
      obtain ⟨g, hminX, hdisp⟩ := orbit_displacement_le_scale_mul_norm_sub_ordered hexp halign hle
      have horb : dist a (g • b) =
          dist (Quotient.mk (MulAction.orbitRel G X) a)
            (Quotient.mk (MulAction.orbitRel G X) b) := by
        change dist a (g • b) = PaperLib.MulAction.orbitDist G (Quotient.mk _ a) (Quotient.mk _ b)
        refine le_antisymm ?_ ?_
        · rw [PaperLib.MulAction.orbitDist_mk]
          refine le_csInf (Set.range_nonempty _) ?_
          rintro _ ⟨h, rfl⟩
          dsimp only
          calc dist a (g • b) ≤ dist a (h⁻¹ • b) := hminX h⁻¹
            _ = dist (h • a) (h • (h⁻¹ • b)) := (dist_smul h a (h⁻¹ • b)).symm
            _ = dist (h • a) b := by rw [smul_inv_smul]
        · rw [dist_comm a (g • b), PaperLib.MulAction.orbitDist_comm]
          exact PaperLib.MulAction.orbitDist_mk_le_dist_smul g b a
      have htri : dist a b ≤ dist a (g • b) + dist a (g • a) := by
        calc dist a b = dist (g • a) (g • b) := (dist_smul g a b).symm
          _ ≤ dist (g • a) a + dist a (g • b) := dist_triangle _ _ _
          _ = dist a (g • b) + dist a (g • a) := by rw [add_comm, dist_comm (g • a) a]
      have hsq_half : (α ^ 2 / 2) * dist a b ^ 2 ≤ dist (Ψ a) (Ψ b) ^ 2 := by
        have h1 : dist a b ^ 2 ≤ 2 * (dist a (g • b) ^ 2 + dist a (g • a) ^ 2) := by
          have htri_sq : dist a b ^ 2 ≤ (dist a (g • b) + dist a (g • a)) ^ 2 :=
            (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr htri
          nlinarith [sq_nonneg (dist a (g • b) - dist a (g • a))]
        have hdisp' : dist a (g • a) ≤ c * ‖ψ a - ψ b‖ := hdisp
        have h2 : (α ^ 2 / 2) * dist a b ^ 2 ≤
            α ^ 2 * dist (Quotient.mk (MulAction.orbitRel G X) a)
              (Quotient.mk (MulAction.orbitRel G X) b) ^ 2 +
            (c * α) ^ 2 * dist (ψ a) (ψ b) ^ 2 := by
          have hdisp_sq : dist a (g • a) ^ 2 ≤ c ^ 2 * ‖ψ a - ψ b‖ ^ 2 := by
            have := (sq_le_sq₀ dist_nonneg (mul_nonneg hc0 (norm_nonneg _))).mpr hdisp'
            simpa only [mul_pow] using this
          rw [dist_eq_norm (ψ a) (ψ b), horb] at *
          nlinarith [sq_nonneg α]
        have hφ_sq : α ^ 2 * dist (Quotient.mk (MulAction.orbitRel G X) a)
            (Quotient.mk (MulAction.orbitRel G X) b) ^ 2 ≤
            dist (φ (Quotient.mk (MulAction.orbitRel G X) a))
              (φ (Quotient.mk (MulAction.orbitRel G X) b)) ^ 2 := by
          have := (sq_le_sq₀ (mul_nonneg hα.le dist_nonneg) dist_nonneg).mpr
            (hφ (Quotient.mk _ a) (Quotient.mk _ b)).1
          simpa only [mul_pow] using this
        have hψ_sq : (c * α) ^ 2 * dist (ψ a) (ψ b) ^ 2 =
            dist ((c * α) • ψ a) ((c * α) • ψ b) ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hc0 hα.le), mul_pow]
          ring
        rw [dist_sq_prodL2_hilbert, quotientOrbitMap_fst, quotientOrbitMap_fst,
          quotientOrbitMap_snd, quotientOrbitMap_snd]
        linarith
      refine (sq_le_sq₀ (mul_nonneg (div_nonneg hα.le (Real.sqrt_nonneg _)) dist_nonneg)
        dist_nonneg).mp ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      exact hsq_half
    rcases le_total ‖ψ x‖ ‖ψ y‖ with hxy | hyx
    · exact hlower_of x y hxy
    · rw [dist_comm x y, dist_comm (Ψ x) (Ψ y)]
      exact hlower_of y x hyx
  · refine (sq_le_sq₀ dist_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp ?_
    rw [dist_sq_prodL2_hilbert, mul_pow, Real.sq_sqrt (by positivity),
      quotientOrbitMap_fst, quotientOrbitMap_fst, quotientOrbitMap_snd, quotientOrbitMap_snd]
    have hq_le : dist (Quotient.mk (MulAction.orbitRel G X) x)
        (Quotient.mk (MulAction.orbitRel G X) y) ≤ dist x y :=
      PaperLib.MulAction.orbitDist_mk_le_dist x y
    have h1 : dist (φ (Quotient.mk (MulAction.orbitRel G X) x))
        (φ (Quotient.mk (MulAction.orbitRel G X) y)) ^ 2 ≤ β ^ 2 * dist x y ^ 2 := by
      rcases eq_or_lt_of_le (dist_nonneg (x := Quotient.mk (MulAction.orbitRel G X) x)
          (y := Quotient.mk (MulAction.orbitRel G X) y)) with hq0 | hqpos
      · have hdist0 := (hφ (Quotient.mk _ x) (Quotient.mk _ y)).2
        rw [← hq0, mul_zero] at hdist0
        have hd_zero : dist (φ (Quotient.mk (MulAction.orbitRel G X) x))
            (φ (Quotient.mk (MulAction.orbitRel G X) y)) = 0 :=
          le_antisymm hdist0 dist_nonneg
        rw [hd_zero, zero_pow two_ne_zero]
        positivity
      · have hβ0 : 0 ≤ β := by
          have := (hφ (Quotient.mk _ x) (Quotient.mk _ y)).1.trans
            (hφ (Quotient.mk _ x) (Quotient.mk _ y)).2
          nlinarith
        have hlin : dist (φ (Quotient.mk (MulAction.orbitRel G X) x))
            (φ (Quotient.mk (MulAction.orbitRel G X) y)) ≤ β * dist x y :=
          (hφ (Quotient.mk _ x) (Quotient.mk _ y)).2.trans
            (mul_le_mul_of_nonneg_left hq_le hβ0)
        have hsq := (sq_le_sq₀ dist_nonneg (mul_nonneg hβ0 dist_nonneg)).mpr hlin
        simpa only [mul_pow] using hsq
    have h2 : dist ((c * α) • ψ x) ((c * α) • ψ y) ^ 2 ≤ (α * c * γ) ^ 2 * dist x y ^ 2 := by
      have hlin : dist ((c * α) • ψ x) ((c * α) • ψ y) ≤ (α * c * γ) * dist x y := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc0 hα.le), ← dist_eq_norm]
        calc c * α * dist (ψ x) (ψ y) ≤ c * α * (γ * dist x y) :=
              mul_le_mul_of_nonneg_left (hψ_lip x y) (mul_nonneg hc0 hα.le)
          _ = α * c * γ * dist x y := by ring
      have := (sq_le_sq₀ dist_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hc0) hγ)
        dist_nonneg)).mpr hlin
      simpa only [mul_pow] using this
    linarith

/-- Explicit-bounds distortion estimate for `Metric.quotientOrbitMap`. -/
theorem semimetricDistortion_quotientOrbitMap_le_of_bounds {G : Type v} {X : Type u}
    {H : Type w} {H' : Type z}
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    [NormedAddCommGroup H']
    {α β γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hγ : 0 ≤ γ)
    {φ : MulAction.orbitRel.Quotient G X → H'}
    (hφ : ∀ q₁ q₂ : MulAction.orbitRel.Quotient G X,
      let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
      α * dist q₁ q₂ ≤ dist (φ q₁) (φ q₂) ∧ dist (φ q₁) (φ q₂) ≤ β * dist q₁ q₂)
    {ψ : X → H} (hψ_lip : ∀ x y : X, dist (ψ x) (ψ y) ≤ γ * dist x y)
    (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ) :
    let c := quotientOrbitScale G H
    semimetricDistortion (dist : X → X → ℝ) (dist : WithLp 2 (H' × H) → _ → ℝ)
        (quotientOrbitMap φ (c * α) ψ) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((β / α) ^ 2 + (c * γ) ^ 2)) := by
  set c : ℝ := quotientOrbitScale G H
  set D : ℝ := Real.sqrt 2 * Real.sqrt ((β / α) ^ 2 + (c * γ) ^ 2)
  have hc0 : 0 ≤ c := (quotientOrbitScale_pos G H).le
  have h1le : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hD1 : 1 ≤ D := by
    have hsq1 : (1 : ℝ) ≤ (β / α) ^ 2 + (c * γ) ^ 2 := by nlinarith [sq_nonneg (c * γ)]
    have hsqrt1 : 1 ≤ Real.sqrt ((β / α) ^ 2 + (c * γ) ^ 2) := Real.one_le_sqrt.mpr hsq1
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hsqrt2 hsqrt1
  have hD_mul : D * (α / Real.sqrt 2) = Real.sqrt (β ^ 2 + (α * c * γ) ^ 2) := by
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hfactor : α ^ 2 * ((β / α) ^ 2 + (c * γ) ^ 2) = β ^ 2 + (α * c * γ) ^ 2 := by
      field_simp
    calc D * (α / Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt ((β / α) ^ 2 + (c * γ) ^ 2)) * (α / Real.sqrt 2) := rfl
      _ = α * Real.sqrt ((β / α) ^ 2 + (c * γ) ^ 2) := by field_simp
      _ = Real.sqrt (α ^ 2 * ((β / α) ^ 2 + (c * γ) ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
      _ = Real.sqrt (β ^ 2 + (α * c * γ) ^ 2) := by rw [hfactor]
  refine semimetricDistortion_le_ofReal hD1 ?_
  refine hasSemimetricDistortion_iff.mpr
    ⟨α / Real.sqrt 2, div_pos hα (Real.sqrt_pos.mpr (by norm_num)), fun x y ↦ ?_⟩
  have hb := quotientOrbitMap_dist_bounds hα hγ hφ hψ_lip hexp halign x y
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [← hD_mul]
  ring

private lemma ennreal_rpow_half_add_ofReal {D a : ℝ} (hD : 0 ≤ D) :
    (ENNReal.ofReal D ^ 2 + ENNReal.ofReal (a ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (D ^ 2 + a ^ 2)) := by
  rw [← ENNReal.ofReal_pow hD 2, ← ENNReal.ofReal_add (sq_nonneg D) (sq_nonneg a),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

private lemma le_sqrt2_mul_rpow_half_of_eq_top {x k : ℝ≥0∞} {a : ℝ} (hk : k = ⊤) :
    x ≤ ENNReal.ofReal (Real.sqrt 2) * (k ^ 2 + ENNReal.ofReal (a ^ 2)) ^ (1 / 2 : ℝ) := by
  have hpow_top : k ^ 2 = ⊤ := by simp [hk]
  have hadd_top : k ^ 2 + ENNReal.ofReal (a ^ 2) = ⊤ := by simp [hpow_top]
  have hrpow_top : (k ^ 2 + ENNReal.ofReal (a ^ 2)) ^ (1 / 2 : ℝ) = ⊤ := by
    rw [hadd_top, ENNReal.top_rpow_of_pos (by norm_num)]
  have hsqrt2_ne : ENNReal.ofReal (Real.sqrt 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne'
  rw [hrpow_top, ENNReal.mul_top hsqrt2_ne]
  exact le_top

/-- **Quotient–orbit embedding theorem** (`Theorem \ref{thm.align preserve}`,
`lowerLipschitzConst` form when the orbit quotient admits two points at positive distance):
given $\phi \colon X / G \to H'$ and a $\gamma$-Lipschitz, orbit-expanding, alignment-preserving
map $\psi \colon X \to H$, the map $x \mapsto (\phi([x]), c \cdot \alpha_\phi \cdot \psi(x))$
satisfies
$\kappa(\Psi) \le \sqrt{2} \sqrt{\kappa(\phi)^2 + (c \gamma)^2}$. -/
theorem semimetricDistortion_quotientOrbitMap_le_of_exists_dist_pos {G : Type v} {X : Type u}
    {H : Type w} {H' : Type z}
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    [NormedAddCommGroup H']
    (hpos : ∃ q₁ q₂ : MulAction.orbitRel.Quotient G X,
      let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
      0 < dist q₁ q₂)
    {γ : ℝ} (hγ : 0 ≤ γ) (φ : MulAction.orbitRel.Quotient G X → H')
    {ψ : X → H} (hψ_lip : ∀ x y : X, dist (ψ x) (ψ y) ≤ γ * dist x y)
    (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ) :
    let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
    let c := quotientOrbitScale G H
    semimetricDistortion (dist : X → X → ℝ) (dist : WithLp 2 (H' × H) → _ → ℝ)
        (quotientOrbitMap φ (c * lowerLipschitzConst φ) ψ) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        (semimetricDistortion (dist : MulAction.orbitRel.Quotient G X → _ → ℝ) dist φ ^ 2 +
          ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) := by
  let _ : PseudoMetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
  set c : ℝ := quotientOrbitScale G H
  set κφ := semimetricDistortion (dist : MulAction.orbitRel.Quotient G X → _ → ℝ) dist φ
  by_cases htop : κφ = ⊤
  · exact le_sqrt2_mul_rpow_half_of_eq_top htop
  · obtain ⟨q₁, q₂, hqpos⟩ := hpos
    set D : ℝ := κφ.toReal
    have h1D : 1 ≤ D := by
      simpa only [D, ENNReal.toReal_one] using
        ENNReal.toReal_mono htop (one_le_semimetricDistortion _ _ φ)
    have hofReal : ENNReal.ofReal D = κφ := ENNReal.ofReal_toReal htop
    have hbl : IsBiLipschitzDistortion D φ :=
      (semimetricDistortion_dist_le_ofReal_iff h1D).mp hofReal.ge
    obtain ⟨r, hr, hbounds⟩ := isBiLipschitzDistortion_iff.mp hbl
    have hr_le : r ≤ lowerLipschitzConst φ := by
      have hbdd : BddAbove {a : ℝ | 0 ≤ a ∧ ∀ u v, a * dist u v ≤ dist (φ u) (φ v)} :=
        ⟨dist (φ q₁) (φ q₂) / dist q₁ q₂, fun a ha ↦ (le_div_iff₀ hqpos).mpr (ha.2 q₁ q₂)⟩
      exact le_csSup hbdd ⟨hr.le, fun u v ↦ (hbounds u v).1⟩
    have hα_pos : 0 < lowerLipschitzConst φ := hr.trans_le hr_le
    have hφ_lip : IsLipschitz φ :=
      isLipschitz_iff_exists_real.mpr ⟨D * r, mul_nonneg (zero_le_one.trans h1D) hr.le,
        fun u v ↦ (hbounds u v).2⟩
    have hβ_le : lipschitzSeminorm φ ≤ D * lowerLipschitzConst φ :=
      (lipschitzSeminorm_le_of_forall (mul_nonneg (zero_le_one.trans h1D) hr.le)
        fun u v ↦ (hbounds u v).2).trans
        (mul_le_mul_of_nonneg_left hr_le (zero_le_one.trans h1D))
    have hdiv_le : lipschitzSeminorm φ / lowerLipschitzConst φ ≤ D :=
      (div_le_iff₀ hα_pos).mpr hβ_le
    have hαβ : lowerLipschitzConst φ ≤ lipschitzSeminorm φ :=
      lowerLipschitzConst_le_lipschitzSeminorm hφ_lip
    have hmain := semimetricDistortion_quotientOrbitMap_le_of_bounds hα_pos hαβ hγ
      (fun u v ↦ ⟨mul_dist_le_dist_of_lowerLipschitzConst φ u v,
        dist_le_lipschitzSeminorm_mul_dist hφ_lip u v⟩)
      hψ_lip hexp halign
    have hrhs_le : Real.sqrt 2 *
        Real.sqrt ((lipschitzSeminorm φ / lowerLipschitzConst φ) ^ 2 + (c * γ) ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (D ^ 2 + (c * γ) ^ 2) := by
      gcongr
      exact div_nonneg (lipschitzSeminorm_nonneg φ) hα_pos.le
    refine hmain.trans ((ENNReal.ofReal_le_ofReal hrhs_le).trans ?_)
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ennreal_rpow_half_add_ofReal
      (zero_le_one.trans h1D), hofReal]

/-- **Quotient–orbit embedding theorem** (`Theorem \ref{thm.align preserve}`,
`lowerLipschitzConst` form on a nontrivial orbit quotient with closed orbits):
since `Metric.lowerLipschitzConst` totalizes to `0` on `Subsingleton` or indiscrete quotients,
closed orbits and `[Nontrivial (MulAction.orbitRel.Quotient G X)]` guarantee `α_φ > 0` whenever
`κ(φ) < ⊤`. -/
theorem semimetricDistortion_quotientOrbitMap_le {G : Type v} {X : Type u}
    {H : Type w} {H' : Type z}
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (hclosed : ∀ x : X, IsClosed (MulAction.orbit G x))
    [Nontrivial (MulAction.orbitRel.Quotient G X)]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    [NormedAddCommGroup H']
    {γ : ℝ} (hγ : 0 ≤ γ) (φ : MulAction.orbitRel.Quotient G X → H')
    {ψ : X → H} (hψ_lip : ∀ x y : X, dist (ψ x) (ψ y) ≤ γ * dist x y)
    (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ) :
    let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
    let c := quotientOrbitScale G H
    semimetricDistortion (dist : X → X → ℝ) (dist : WithLp 2 (H' × H) → _ → ℝ)
        (quotientOrbitMap φ (c * lowerLipschitzConst φ) ψ) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        (semimetricDistortion (dist : MulAction.orbitRel.Quotient G X → _ → ℝ) dist φ ^ 2 +
          ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) := by
  let mQ : MetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed
  obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne (MulAction.orbitRel.Quotient G X)
  have hpos : 0 < @dist _ mQ.toDist q₁ q₂ := @dist_pos _ mQ _ _ |>.mpr hne
  rw [PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_dist] at hpos
  exact semimetricDistortion_quotientOrbitMap_le_of_exists_dist_pos
    ⟨q₁, q₂, hpos⟩ hγ φ hψ_lip hexp halign

/-- **Unconditional Hilbertian distortion bound via quotient–orbit embeddings**:
under no `Nontrivial` or closed-orbit assumption, if $\psi \colon X \to H$ is $\gamma$-Lipschitz,
orbit expanding, and alignment preserving, then
$c_2(X) \le \sqrt{2} \sqrt{c_2(X / G)^2 + (c \gamma)^2}$. -/
theorem hilbertDistortion_le_of_orbitExpanding_alignmentPreserving {G : Type v} {X : Type u}
    {H : Type w}
    [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MulAction G H] [IsIsometricSMul G H]
    {γ : ℝ} (hγ : 0 ≤ γ) {ψ : X → H}
    (hψ_lip : ∀ x y : X, dist (ψ x) (ψ y) ≤ γ * dist x y)
    (hexp : IsOrbitExpanding G X H ψ) (halign : IsAlignmentPreserving G X H ψ) :
    let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
    let c := quotientOrbitScale G H
    hilbertDistortion X ≤
      ENNReal.ofReal (Real.sqrt 2) *
        (hilbertDistortion (MulAction.orbitRel.Quotient G X) ^ 2 +
          ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) := by
  let _ : PseudoMetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G X
  set c : ℝ := quotientOrbitScale G H
  by_cases hpos : ∃ q₁ q₂ : MulAction.orbitRel.Quotient G X, 0 < dist q₁ q₂
  · by_cases htop : hilbertDistortion (MulAction.orbitRel.Quotient G X) = ⊤
    · exact le_sqrt2_mul_rpow_half_of_eq_top htop
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set C : ℝ := (hilbertDistortion (MulAction.orbitRel.Quotient G X)).toReal
      have hC1 : 1 ≤ C := by
        simpa only [C, ENNReal.toReal_one] using
          ENNReal.toReal_mono htop (one_le_hilbertDistortion _)
      have hofReal : ENNReal.ofReal C = hilbertDistortion (MulAction.orbitRel.Quotient G X) :=
        ENNReal.ofReal_toReal htop
      have hsqrt_cont : Continuous fun t : ℝ ↦ Real.sqrt 2 * Real.sqrt (t ^ 2 + (c * γ) ^ 2) := by
        fun_prop
      have hnhds := (hsqrt_cont.continuousAt (x := C)).tendsto
        (Metric.ball_mem_nhds _ (NNReal.coe_pos.mpr hε))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
      have hlt : hilbertDistortion (MulAction.orbitRel.Quotient G X) <
          ENNReal.ofReal (C + δ / 2) := by
        rw [← hofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rw [hilbertDistortion_def] at hlt
      obtain ⟨H', hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨φ, hφ_lt⟩ := iInf_lt_iff.mp hlt
      have hΨ := semimetricDistortion_quotientOrbitMap_le_of_exists_dist_pos
        hpos hγ φ hψ_lip hexp halign
      have hX_le := (hilbertDistortion_le_semimetricDistortion
        (quotientOrbitMap φ (c * lowerLipschitzConst φ) ψ)).trans hΨ
      have hpow_le : semimetricDistortion (dist : MulAction.orbitRel.Quotient G X → _ → ℝ)
          dist φ ^ 2 + ENNReal.ofReal ((c * γ) ^ 2) ≤
          ENNReal.ofReal (C + δ / 2) ^ 2 + ENNReal.ofReal ((c * γ) ^ 2) :=
        add_le_add_left (pow_le_pow_left' hφ_lt.le 2) _
      have hrhs_le : ENNReal.ofReal (Real.sqrt 2) *
          (semimetricDistortion (dist : MulAction.orbitRel.Quotient G X → _ → ℝ)
            dist φ ^ 2 + ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((C + δ / 2) ^ 2 + (c * γ) ^ 2)) := by
        refine (mul_le_mul_right (ENNReal.rpow_le_rpow hpow_le (by norm_num)) _).trans ?_
        rw [ennreal_rpow_half_add_ofReal (by linarith),
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      have hmem : C + δ / 2 ∈ Metric.ball C δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hreal_lt : Real.sqrt 2 * Real.sqrt ((C + δ / 2) ^ 2 + (c * γ) ^ 2) <
          Real.sqrt 2 * Real.sqrt (C ^ 2 + (c * γ) ^ 2) + (ε : ℝ) := by
        have hball : Real.sqrt 2 * Real.sqrt ((C + δ / 2) ^ 2 + (c * γ) ^ 2) ∈
            Metric.ball (Real.sqrt 2 * Real.sqrt (C ^ 2 + (c * γ) ^ 2)) (ε : ℝ) := hδ hmem
        rw [Metric.mem_ball, Real.dist_eq] at hball
        linarith [(abs_lt.mp hball).2]
      refine hX_le.trans (hrhs_le.trans ?_)
      have hrhs_eq : ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (C ^ 2 + (c * γ) ^ 2) + (ε : ℝ)) =
          ENNReal.ofReal (Real.sqrt 2) *
            (hilbertDistortion (MulAction.orbitRel.Quotient G X) ^ 2 +
              ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ennreal_rpow_half_add_ofReal (zero_le_one.trans hC1), hofReal]
      exact (ENNReal.ofReal_le_ofReal hreal_lt.le).trans hrhs_eq.le
  · push Not at hpos
    have hzero : ∀ q₁ q₂ : MulAction.orbitRel.Quotient G X, dist q₁ q₂ = 0 := fun q₁ q₂ ↦
      le_antisymm (hpos q₁ q₂) dist_nonneg
    let φ0 : MulAction.orbitRel.Quotient G X → ℝ := fun _ ↦ 0
    have hφ0 : ∀ q₁ q₂ : MulAction.orbitRel.Quotient G X,
        1 * dist q₁ q₂ ≤ dist (φ0 q₁) (φ0 q₂) ∧ dist (φ0 q₁) (φ0 q₂) ≤ 1 * dist q₁ q₂ := by
      intro q₁ q₂
      simp [φ0, hzero q₁ q₂]
    have hbound := semimetricDistortion_quotientOrbitMap_le_of_bounds (φ := φ0)
      zero_lt_one le_rfl hγ hφ0 hψ_lip hexp halign
    have hX_le := (hilbertDistortion_le_semimetricDistortion
      (quotientOrbitMap φ0 (c * 1) ψ)).trans hbound
    rw [div_one, one_pow] at hX_le
    refine hX_le.trans ?_
    have h1le : (1 : ℝ≥0∞) ≤ hilbertDistortion (MulAction.orbitRel.Quotient G X) :=
      one_le_hilbertDistortion _
    have hpow_le : (1 : ℝ≥0∞) + ENNReal.ofReal ((c * γ) ^ 2) ≤
        hilbertDistortion (MulAction.orbitRel.Quotient G X) ^ 2 +
          ENNReal.ofReal ((c * γ) ^ 2) := by
      gcongr
      simpa only [one_pow] using pow_le_pow_left' h1le 2
    have hlhs : ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (1 + (c * γ) ^ 2)) =
        ENNReal.ofReal (Real.sqrt 2) *
          ((1 : ℝ≥0∞) + ENNReal.ofReal ((c * γ) ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      have h := ennreal_rpow_half_add_ofReal (D := 1) (a := c * γ) zero_le_one
      simpa only [ENNReal.ofReal_one, one_pow] using h.symm
    rw [hlhs]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hpow_le (by norm_num)) _

end CoreTheorem

section DoubleGlued

/-- For `ℤˣ` acting by sign inversion on `ℝ`, `Metric.quotientOrbitScale ℤˣ ℝ = 1`. -/
@[simp]
theorem quotientOrbitScale_unitsInt_real : quotientOrbitScale ℤˣ ℝ = 1 := by
  refine quotientOrbitScale_eq_one_of ⟨-1, ?_, fun v ↦ ?_⟩ (Module.rank_self ℝ)
  · ext u
    simp only [Subgroup.mem_top, iff_true, Subgroup.mem_zpowers_iff]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · simp [Units.neg_smul]

/-- Infinite-dimensional witness: for `ℤˣ` acting by sign inversion on `lp (fun _ : ℕ ↦ ℝ) 2`,
`Metric.quotientOrbitScale ℤˣ (lp (fun _ : ℕ ↦ ℝ) 2) = Real.sqrt 2` (avoiding `Module.finrank`
totalization to `0`). -/
theorem quotientOrbitScale_unitsInt_lp :
    quotientOrbitScale ℤˣ (lp (fun _ : ℕ ↦ ℝ) 2) = Real.sqrt 2 := by
  refine quotientOrbitScale_eq_sqrt_two_of ⟨-1, ?_, fun v ↦ ?_⟩ ?_
  · ext u
    simp only [Subgroup.mem_top, iff_true, Subgroup.mem_zpowers_iff]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · simp [Units.neg_smul]
  · let v : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      ![lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1]
    have hv : LinearIndependent ℝ v := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have hsum : (c 0 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 +
          c 1 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1) = 0 := by
        simpa [v, Fin.sum_univ_two] using hc
      have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i.1) hsum
      fin_cases i
      · change (c 0 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 +
            c 1 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1 :
            lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 at hcoord
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
          Pi.smul_apply, Pi.smul_apply, lp.single_apply, lp.single_apply] at hcoord
        simpa using hcoord
      · change (c 0 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 +
            c 1 • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1 :
            lp (fun _ : ℕ ↦ ℝ) 2) 1 = 0 at hcoord
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
          Pi.smul_apply, Pi.smul_apply, lp.single_apply, lp.single_apply] at hcoord
        simpa using hcoord
    have hcard : (2 : Cardinal) ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
      simpa using hv.cardinal_le_rank
    exact lt_of_lt_of_le (by norm_num) hcard

/-- Higher-dimensional Euclidean witness: for `ℤˣ` acting by sign inversion on
`EuclideanSpace ℝ (Fin 2)`, `Metric.quotientOrbitScale ℤˣ (EuclideanSpace ℝ (Fin 2)) =
Real.sqrt 2`. -/
theorem quotientOrbitScale_unitsInt_euclideanTwo :
    quotientOrbitScale ℤˣ (EuclideanSpace ℝ (Fin 2)) = Real.sqrt 2 := by
  refine quotientOrbitScale_eq_sqrt_two_of_finrank ⟨-1, ?_, fun v ↦ ?_⟩ (by simp)
  · ext u
    simp only [Subgroup.mem_top, iff_true, Subgroup.mem_zpowers_iff]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · simp [Units.neg_smul]

/-- Otherwise-branch witness (`c = 2`): for the trivial action of `Multiplicative (ZMod 3)` on `ℝ`,
`Metric.quotientOrbitScale` equals `2`. -/
theorem quotientOrbitScale_trivial_zmod_three_real :
    let _ : MulAction (Multiplicative (ZMod 3)) ℝ :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    quotientOrbitScale (Multiplicative (ZMod 3)) ℝ = 2 := by
  let _ : MulAction (Multiplicative (ZMod 3)) ℝ :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hnot : ¬ ∃ σ : Multiplicative (ZMod 3),
      Subgroup.zpowers σ = ⊤ ∧ ∀ v : ℝ, σ • v = -v := by
    rintro ⟨σ, _, hσ⟩
    have h1 := hσ (1 : ℝ)
    change (1 : ℝ) = -1 at h1
    linarith
  dsimp only
  rw [quotientOrbitScale_def]
  split_ifs with h1 <;> first | exact (hnot h1).elim | rfl

namespace DoubleGluedSpace

open scoped PaperLib.MulAction

/-- The canonical folding projection $Y \sqcup_Z Y \to Y$ identifying both sheets with $Y$. -/
@[expose]
noncomputable def fold (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    DoubleGluedSpace Y Z → Y :=
  fun q ↦ (orbitQuotientIsometryEquiv Y Z)
    (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q)

/-- Definitional unfolding of `Metric.DoubleGluedSpace.fold`. -/
theorem fold_def (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    fold Y Z = fun q ↦ (orbitQuotientIsometryEquiv Y Z)
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q) :=
  rfl

section FoldProperties

variable {Y : Type u} [MetricSpace Y] {Z : Set Y} [Nonempty Z]

/-- Evaluation of `Metric.DoubleGluedSpace.fold` on the left sheet. -/
@[simp]
theorem fold_inl (y : Y) : fold Y Z (inl Y Z y) = y :=
  orbitQuotientIsometryEquiv_mk_inl y

/-- Evaluation of `Metric.DoubleGluedSpace.fold` on the right sheet. -/
@[simp]
theorem fold_inr (y : Y) : fold Y Z (inr Y Z y) = y :=
  orbitQuotientIsometryEquiv_mk_inr y

/-- `Metric.DoubleGluedSpace.fold` is invariant under the sheet-exchange $\mathbb{Z}^\times$-action.
-/
@[simp]
theorem fold_smul (u : ℤˣ) (q : DoubleGluedSpace Y Z) : fold Y Z (u • q) = fold Y Z q := by
  change orbitQuotientIsometryEquiv Y Z
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) (u • q)) =
    orbitQuotientIsometryEquiv Y Z
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q)
  exact congrArg (orbitQuotientIsometryEquiv Y Z)
    (Quotient.sound (s := MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) ⟨u, rfl⟩)

/-- `Metric.DoubleGluedSpace.fold` is $1$-Lipschitz. -/
theorem lipschitzWith_fold : LipschitzWith 1 (fold Y Z) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  change dist (orbitQuotientIsometryEquiv Y Z
      (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₁))
      (orbitQuotientIsometryEquiv Y Z
        (Quotient.mk (MulAction.orbitRel ℤˣ (DoubleGluedSpace Y Z)) q₂)) ≤ dist q₁ q₂
  rw [(orbitQuotientIsometryEquiv Y Z).dist_eq]
  exact PaperLib.MulAction.orbitDist_mk_le_dist q₁ q₂

/-- `Metric.DoubleGluedSpace.signedInfDist` is orbit expanding for the sheet-swap
$\mathbb{Z}^\times$-action. -/
theorem isOrbitExpanding_signedInfDist :
    IsOrbitExpanding ℤˣ (DoubleGluedSpace Y Z) ℝ (signedInfDist Y Z) := by
  intro q u
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [dist_self]
  · rw [neg_one_smul_eq, dist_comm, Real.norm_eq_abs, Units.neg_smul, one_smul, sub_neg_eq_add,
      ← two_mul, abs_mul, abs_two]
    exact dist_swap_le_two_abs_signedInfDist q

/-- `Metric.DoubleGluedSpace.signedInfDist` is alignment preserving for the sheet-swap
$\mathbb{Z}^\times$-action. -/
theorem isAlignmentPreserving_signedInfDist :
    IsAlignmentPreserving ℤˣ (DoubleGluedSpace Y Z) ℝ (signedInfDist Y Z) := by
  intro q₁ q₂
  obtain ⟨u, hminX, hminH⟩ := exists_smul_simultaneous_argmin_signedInfDist q₁ q₂
  refine ⟨u, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hminX]
    rw [dist_comm q₁ (v • q₂), PaperLib.MulAction.orbitDist_comm]
    exact PaperLib.MulAction.orbitDist_mk_le_dist_smul v q₂ q₁
  · have hcast : ∀ w : ℤˣ, w • signedInfDist Y Z q₂ = signedInfDist Y Z (w • q₂) := by
      intro w
      rcases Int.units_eq_one_or w with rfl | rfl <;> simp [Units.neg_smul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hcast u, hcast v]
    exact hminH v

private lemma doubleGlued_bounds_lift {H' : Type z} [NormedAddCommGroup H']
    {α β : ℝ} {φ : Y → H'}
    (hφ : ∀ y₁ y₂ : Y, α * dist y₁ y₂ ≤ dist (φ y₁) (φ y₂) ∧ dist (φ y₁) (φ y₂) ≤ β * dist y₁ y₂)
    (q₁ q₂ : MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)) :
    let _ := PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace ℤˣ (DoubleGluedSpace Y Z)
    let φQ := φ ∘ orbitQuotientIsometryEquiv Y Z
    α * dist q₁ q₂ ≤ dist (φQ q₁) (φQ q₂) ∧ dist (φQ q₁) (φQ q₂) ≤ β * dist q₁ q₂ := by
  let _ : PseudoMetricSpace (MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)) :=
    PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace ℤˣ (DoubleGluedSpace Y Z)
  simpa only [Function.comp_apply, (orbitQuotientIsometryEquiv Y Z).dist_eq] using
    hφ (orbitQuotientIsometryEquiv Y Z q₁) (orbitQuotientIsometryEquiv Y Z q₂)

/-- **Repaired double-glued embedding theorem** (`Corollary \ref{corr.glued space}`, explicit
bounds): if $\phi \colon Y \to H'$ satisfies $\alpha\,d_Y \le d_{H'}(\phi, \phi) \le \beta\,d_Y$
with $0 < \alpha \le \beta$, then the $\alpha$-scaled map
$\Psi_\alpha(q) := (\phi(\mathrm{fold}(q)), \alpha \cdot s_Z(q))$ satisfies
$\kappa(\Psi_\alpha) \le \sqrt{2} \sqrt{(\beta / \alpha)^2 + 1}$. -/
theorem semimetricDistortion_quotientOrbit_le_of_bounds {H' : Type z}
    [NormedAddCommGroup H']
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {φ : Y → H'}
    (hφ : ∀ y₁ y₂ : Y, α * dist y₁ y₂ ≤ dist (φ y₁) (φ y₂) ∧ dist (φ y₁) (φ y₂) ≤ β * dist y₁ y₂) :
    semimetricDistortion (dist : DoubleGluedSpace Y Z → _ → ℝ)
        (dist : WithLp 2 (H' × ℝ) → _ → ℝ)
        (fun q ↦ WithLp.toLp 2 (φ (fold Y Z q), α • signedInfDist Y Z q)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((β / α) ^ 2 + 1)) := by
  have hbound := semimetricDistortion_quotientOrbitMap_le_of_bounds (G := ℤˣ)
    (X := DoubleGluedSpace Y Z) (H := ℝ) hα hαβ zero_le_one
    (doubleGlued_bounds_lift hφ)
    (fun q₁ q₂ ↦ by simpa only [one_mul, NNReal.coe_one] using
      lipschitzWith_signedInfDist.dist_le_mul q₁ q₂)
    isOrbitExpanding_signedInfDist isAlignmentPreserving_signedInfDist
  simpa only [quotientOrbitMap_def, fold_def, quotientOrbitScale_unitsInt_real, one_mul,
    mul_one, one_pow, Function.comp_apply] using hbound

/-- **Repaired double-glued embedding theorem** (`Corollary \ref{corr.glued space}`,
`lowerLipschitzConst` form on nontrivial $Y$): the $\alpha_\phi$-scaled map
$\Psi_\alpha(q) := (\phi(\mathrm{fold}(q)), \alpha_\phi \cdot s_Z(q))$ satisfies
$\kappa(\Psi_\alpha) \le \sqrt{2} \sqrt{\kappa(\phi)^2 + 1}$. -/
theorem semimetricDistortion_quotientOrbit_le [Nontrivial Y] {H' : Type z}
    [NormedAddCommGroup H'] (φ : Y → H') :
    semimetricDistortion (dist : DoubleGluedSpace Y Z → _ → ℝ)
        (dist : WithLp 2 (H' × ℝ) → _ → ℝ)
        (fun q ↦ WithLp.toLp 2 (φ (fold Y Z q),
          lowerLipschitzConst φ • signedInfDist Y Z q)) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        (semimetricDistortion (dist : Y → Y → ℝ) dist φ ^ 2 + 1) ^ (1 / 2 : ℝ) := by
  let _ : PseudoMetricSpace (MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z)) :=
    PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace ℤˣ (DoubleGluedSpace Y Z)
  set φQ : MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z) → H' :=
    φ ∘ orbitQuotientIsometryEquiv Y Z
  have hlower : lowerLipschitzConst φQ = lowerLipschitzConst φ := by
    simp only [lowerLipschitzConst_def, φQ, Function.comp_apply]
    congr 1
    ext a
    refine and_congr_right fun _ ↦ ?_
    refine ⟨fun h y₁ y₂ ↦ ?_, fun h q₁ q₂ ↦ ?_⟩
    · simpa only [(orbitQuotientIsometryEquiv Y Z).apply_symm_apply,
        (orbitQuotientIsometryEquiv Y Z).symm.dist_eq] using
        h ((orbitQuotientIsometryEquiv Y Z).symm y₁) ((orbitQuotientIsometryEquiv Y Z).symm y₂)
    · simpa only [(orbitQuotientIsometryEquiv Y Z).dist_eq] using
        h (orbitQuotientIsometryEquiv Y Z q₁) (orbitQuotientIsometryEquiv Y Z q₂)
  have hdist : semimetricDistortion
      (dist : MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z) → _ → ℝ)
      dist φQ = semimetricDistortion (dist : Y → Y → ℝ) dist φ := by
    simp only [semimetricDistortion_def, hasSemimetricDistortion_def]
    congr 1
    ext D
    refine exists_congr fun C ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h y₁ y₂ ↦ ?_, fun h q₁ q₂ ↦ ?_⟩
    · simpa only [φQ, Function.comp_apply, (orbitQuotientIsometryEquiv Y Z).apply_symm_apply,
        (orbitQuotientIsometryEquiv Y Z).symm.dist_eq] using
        h ((orbitQuotientIsometryEquiv Y Z).symm y₁) ((orbitQuotientIsometryEquiv Y Z).symm y₂)
    · simpa only [φQ, Function.comp_apply, (orbitQuotientIsometryEquiv Y Z).dist_eq] using
        h (orbitQuotientIsometryEquiv Y Z q₁) (orbitQuotientIsometryEquiv Y Z q₂)
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne Y
  have hpos : ∃ q₁ q₂ : MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z), 0 < dist q₁ q₂ := by
    refine ⟨(orbitQuotientIsometryEquiv Y Z).symm y₁, (orbitQuotientIsometryEquiv Y Z).symm y₂, ?_⟩
    rw [(orbitQuotientIsometryEquiv Y Z).symm.dist_eq]
    exact dist_pos.mpr hne
  have hbound := semimetricDistortion_quotientOrbitMap_le_of_exists_dist_pos hpos zero_le_one φQ
    (fun q₁ q₂ ↦ by simpa only [one_mul, NNReal.coe_one] using
      lipschitzWith_signedInfDist.dist_le_mul q₁ q₂)
    isOrbitExpanding_signedInfDist isAlignmentPreserving_signedInfDist
  simpa only [quotientOrbitMap_def, fold_def, quotientOrbitScale_unitsInt_real, one_mul,
    mul_one, one_pow, hlower, hdist, ENNReal.ofReal_one, φQ, Function.comp_apply] using hbound

end FoldProperties

/-- **Two-sided Euclidean distortion bounds for double glued spaces**
(`Corollary \ref{corr.glued space}`): unconditionally,
$c_2(Y) \le c_2(Y \sqcup_Z Y) \le \sqrt{2} \sqrt{c_2(Y)^2 + 1}$. -/
theorem hilbertDistortion_bounds (Y : Type u) [MetricSpace Y] (Z : Set Y) [Nonempty Z] :
    hilbertDistortion Y ≤ hilbertDistortion (DoubleGluedSpace Y Z) ∧
      hilbertDistortion (DoubleGluedSpace Y Z) ≤
        ENNReal.ofReal (Real.sqrt 2) * (hilbertDistortion Y ^ 2 + 1) ^ (1 / 2 : ℝ) := by
  refine ⟨hilbertDistortion_isometry (isometry_inl (Y := Y) (Z := Z)), ?_⟩
  have hbound := hilbertDistortion_le_of_orbitExpanding_alignmentPreserving
    (G := ℤˣ) (X := DoubleGluedSpace Y Z) (H := ℝ) zero_le_one
    (fun q₁ q₂ ↦ by simpa only [one_mul, NNReal.coe_one] using
      lipschitzWith_signedInfDist.dist_le_mul q₁ q₂)
    isOrbitExpanding_signedInfDist isAlignmentPreserving_signedInfDist
  have hquot :
      @hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (DoubleGluedSpace Y Z))
        (PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace ℤˣ (DoubleGluedSpace Y Z)) =
      hilbertDistortion Y :=
    hilbertDistortion_eq_of_isometryEquiv (orbitQuotientIsometryEquiv Y Z)
  simpa only [quotientOrbitScale_unitsInt_real, one_mul, one_pow, ENNReal.ofReal_one, hquot]
    using hbound

/-! ### Sharpness witnesses for the unscaled double-glued embedding -/

private lemma infDist_real_singleton_zero (y : ℝ) : Metric.infDist y ({0} : Set ℝ) = |y| := by
  rw [Metric.infDist_eq_iInf]
  have hfun : (fun z : ({0} : Set ℝ) ↦ dist y (z : ℝ)) = fun _ ↦ |y| := by
    ext ⟨z, hz⟩
    rcases Set.mem_singleton_iff.mp hz with rfl
    simp
  rw [hfun, ciInf_const]

/-- Counterexample (`α_φ > 1`): on $Y = \mathbb{R}$, $Z = \{0\}$, and $\phi(y) = 10 y$ (so
$\kappa(\phi) = 1$), the unscaled embedding $\Psi(y, \delta) = (\phi(y), \delta d_Z(y))$ satisfies
$\kappa(\Psi) \ge \sqrt{101} > 2 = \sqrt{2}\sqrt{\kappa(\phi)^2 + 1}$. -/
theorem not_semimetricDistortion_unscaled_large_scale :
    let Z : Set ℝ := {0}
    let φ : ℝ → ℝ := fun y ↦ 10 * y
    let Ψ : DoubleGluedSpace ℝ Z → WithLp 2 (ℝ × ℝ) :=
      fun q ↦ WithLp.toLp 2 (φ (fold ℝ Z q), signedInfDist ℝ Z q)
    semimetricDistortion (dist : ℝ → ℝ → ℝ) dist φ = 1 ∧
      ENNReal.ofReal (Real.sqrt 101) ≤
        semimetricDistortion (dist : DoubleGluedSpace ℝ Z → _ → ℝ) dist Ψ ∧
      (2 : ℝ≥0∞) < semimetricDistortion (dist : DoubleGluedSpace ℝ Z → _ → ℝ) dist Ψ := by
  let Z : Set ℝ := {0}
  let φ : ℝ → ℝ := fun y ↦ 10 * y
  let Ψ : DoubleGluedSpace ℝ Z → WithLp 2 (ℝ × ℝ) :=
    fun q ↦ WithLp.toLp 2 (φ (fold ℝ Z q), signedInfDist ℝ Z q)
  have hφ_eq : semimetricDistortion (dist : ℝ → ℝ → ℝ) dist φ = 1 := by
    refine le_antisymm ?_ (one_le_semimetricDistortion _ _ φ)
    simpa only [ENNReal.ofReal_one] using semimetricDistortion_le_ofReal le_rfl
      (hasSemimetricDistortion_iff.mpr ⟨10, by norm_num, fun x y ↦ by
        simp only [φ, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        exact ⟨le_rfl, by rw [mul_one]⟩⟩)
  have hΨ_lb : ENNReal.ofReal (Real.sqrt 101) ≤
      semimetricDistortion (dist : DoubleGluedSpace ℝ Z → _ → ℝ) dist Ψ := by
    rw [semimetricDistortion_def]
    refine le_sInf ?_
    rintro _ ⟨C, hC1, rfl, hhas⟩
    obtain ⟨c, hc, hbounds⟩ := hasSemimetricDistortion_iff.mp hhas
    let q₁ : DoubleGluedSpace ℝ Z := inl ℝ Z 1
    let q₂ : DoubleGluedSpace ℝ Z := inr ℝ Z 1
    let q₃ : DoubleGluedSpace ℝ Z := inl ℝ Z 2
    have hinf1 : Metric.infDist (1 : ℝ) Z = 1 := by simp [Z]
    have hinf2 : Metric.infDist (2 : ℝ) Z = 2 := by simp [Z]
    have hd12 : dist q₁ q₂ = 2 := dist_inl_inr_real_singleton_zero
    have hd13 : dist q₁ q₃ = 1 := by
      simp [q₁, q₃, Real.dist_eq]
      norm_num
    have hΨ12_sq : dist (Ψ q₁) (Ψ q₂) ^ 2 = 4 := by
      rw [dist_sq_prodL2_hilbert]
      change dist (φ (fold ℝ Z q₁)) (φ (fold ℝ Z q₂)) ^ 2 +
          dist (signedInfDist ℝ Z q₁) (signedInfDist ℝ Z q₂) ^ 2 = 4
      simp only [q₁, q₂, fold_inl, fold_inr, dist_self, zero_pow two_ne_zero, zero_add,
        signedInfDist_inl, signedInfDist_inr, hinf1, Real.dist_eq]
      norm_num
    have hΨ12 : dist (Ψ q₁) (Ψ q₂) = 2 := by
      refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
      linarith
    have hΨ13_sq : dist (Ψ q₁) (Ψ q₃) ^ 2 = 101 := by
      rw [dist_sq_prodL2_hilbert]
      change dist (φ (fold ℝ Z q₁)) (φ (fold ℝ Z q₃)) ^ 2 +
          dist (signedInfDist ℝ Z q₁) (signedInfDist ℝ Z q₃) ^ 2 = 101
      simp only [q₁, q₃, fold_inl, signedInfDist_inl, hinf1, hinf2, φ, Real.dist_eq]
      norm_num
    have hΨ13 : dist (Ψ q₁) (Ψ q₃) = Real.sqrt 101 := by
      rw [← hΨ13_sq, Real.sqrt_sq dist_nonneg]
    have hlo12 : c * 2 ≤ 2 := by simpa only [hd12, hΨ12] using (hbounds q₁ q₂).1
    have hhi13 : Real.sqrt 101 ≤ c * C * 1 := by simpa only [hd13, hΨ13] using (hbounds q₁ q₃).2
    have hc1 : c ≤ 1 := by linarith
    have hC_ge : Real.sqrt 101 ≤ C := by nlinarith [zero_le_one.trans hC1]
    exact ENNReal.ofReal_le_ofReal hC_ge
  have h2_lt : (2 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt 101) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  exact ⟨hφ_eq, hΨ_lb, h2_lt.trans_le hΨ_lb⟩

/-- Counterexample (`α_φ < 1`): on $Y = \mathbb{R}^2$, $Z = \mathbb{R} \times \{0\}$, and
$\phi(x, y) = \frac{1}{100}(x, y)$ (so $\kappa(\phi) = 1$), the unscaled embedding
$\Psi(y, \delta) = (\phi(y), \delta d_Z(y))$ satisfies
$\kappa(\Psi) \ge 100 > 2 = \sqrt{2}\sqrt{\kappa(\phi)^2 + 1}$. -/
theorem not_semimetricDistortion_unscaled_small_scale :
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
    let _ : Nonempty Z := ⟨⟨0, rfl⟩⟩
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ (1 / 100 : ℝ) • p
    let Ψ : DoubleGluedSpace (EuclideanSpace ℝ (Fin 2)) Z →
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      fun q ↦ WithLp.toLp 2 (φ (fold _ Z q), signedInfDist _ Z q)
    semimetricDistortion (dist : EuclideanSpace ℝ (Fin 2) → _ → ℝ) dist φ = 1 ∧
      (100 : ℝ≥0∞) ≤
        semimetricDistortion (dist : DoubleGluedSpace _ Z → _ → ℝ) dist Ψ ∧
      (2 : ℝ≥0∞) < semimetricDistortion (dist : DoubleGluedSpace _ Z → _ → ℝ) dist Ψ := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let _ : Nonempty Z := ⟨⟨0, rfl⟩⟩
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ (1 / 100 : ℝ) • p
  let Ψ : DoubleGluedSpace (EuclideanSpace ℝ (Fin 2)) Z →
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    fun q ↦ WithLp.toLp 2 (φ (fold _ Z q), signedInfDist _ Z q)
  have hφ_eq : semimetricDistortion (dist : EuclideanSpace ℝ (Fin 2) → _ → ℝ) dist φ = 1 := by
    refine le_antisymm ?_ (one_le_semimetricDistortion _ _ φ)
    simpa only [ENNReal.ofReal_one] using semimetricDistortion_le_ofReal le_rfl
      (hasSemimetricDistortion_iff.mpr ⟨(1 / 100 : ℝ), by norm_num, fun x y ↦ by
        simp only [φ, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        exact ⟨le_rfl, by rw [mul_one]⟩⟩)
  have hΨ_lb : (100 : ℝ≥0∞) ≤
      semimetricDistortion (dist : DoubleGluedSpace _ Z → _ → ℝ) dist Ψ := by
    rw [semimetricDistortion_def]
    refine le_sInf ?_
    rintro _ ⟨C, hC1, rfl, hhas⟩
    obtain ⟨c, hc, hbounds⟩ := hasSemimetricDistortion_iff.mp hhas
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let q₀ : DoubleGluedSpace _ Z := inl _ Z p₀
    let q₁ : DoubleGluedSpace _ Z := inl _ Z p₁
    let q₂ : DoubleGluedSpace _ Z := inl _ Z p₂
    have hp01 : dist p₀ p₁ = 100 := by
      rw [dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [p₁]
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp02 : dist p₀ p₂ = 1 := by
      rw [dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [p₂]
    have hd01 : dist q₀ q₁ = 100 := by rw [dist_inl_inl, hp01]
    have hd02 : dist q₀ q₂ = 1 := by rw [dist_inl_inl, hp02]
    have hinf0 : Metric.infDist p₀ Z = 0 := Metric.infDist_zero_of_mem (show p₀ ∈ Z from rfl)
    have hinf1 : Metric.infDist p₁ Z = 0 := Metric.infDist_zero_of_mem (show p₁ ∈ Z by simp [Z, p₁])
    have hinf2 : Metric.infDist p₂ Z = 1 := by
      rw [Metric.infDist_eq_iInf]
      refine le_antisymm ?_ ?_
      · exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ ⟨p₀, rfl⟩).trans_eq
          (by rw [dist_comm]; exact hp02)
      · refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
        have hz1 : z.ofLp 1 = 0 := hz
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_one]
        refine Real.sqrt_le_sqrt ?_
        have h1 : ‖(p₂ - (z : EuclideanSpace ℝ (Fin 2))).ofLp 1‖ ^ 2 = 1 := by
          simp [p₂, hz1]
        rw [h1]
        linarith [sq_nonneg ‖(p₂ - (z : EuclideanSpace ℝ (Fin 2))).ofLp 0‖]
    have hΨ01 : dist (Ψ q₀) (Ψ q₁) = 1 := by
      have hsq : dist (Ψ q₀) (Ψ q₁) ^ 2 = 1 := by
        rw [dist_sq_prodL2_hilbert]
        simp only [Ψ, q₀, q₁, fold_inl, signedInfDist_inl, hinf0, hinf1, dist_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, φ]
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), ← dist_eq_norm, hp01]
        norm_num
      refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
      linarith
    have hΨ02 : dist (Ψ q₀) (Ψ q₂) = Real.sqrt (1 + 1 / 10000) := by
      have hsq : dist (Ψ q₀) (Ψ q₂) ^ 2 = 1 + 1 / 10000 := by
        rw [dist_sq_prodL2_hilbert]
        simp only [Ψ, q₀, q₂, fold_inl, signedInfDist_inl, hinf0, hinf2, Real.dist_eq, zero_sub,
          abs_neg, abs_one, one_pow, φ]
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), ← dist_eq_norm, hp02]
        norm_num
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    have hlo01 : c * 100 ≤ 1 := by simpa only [hd01, hΨ01] using (hbounds q₀ q₁).1
    have hhi02 : Real.sqrt (1 + 1 / 10000) ≤ c * C * 1 := by
      simpa only [hd02, hΨ02] using (hbounds q₀ q₂).2
    have hc_le : c ≤ 1 / 100 := by linarith
    have hsqrt_gt : (1 : ℝ) < Real.sqrt (1 + 1 / 10000) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hC_ge : 100 ≤ C := by nlinarith [zero_le_one.trans hC1]
    exact le_trans (by norm_num) (ENNReal.ofReal_le_ofReal hC_ge)
  exact ⟨hφ_eq, hΨ_lb, lt_of_lt_of_le (by norm_num) hΨ_lb⟩

end DoubleGluedSpace

end DoubleGlued

end Metric
