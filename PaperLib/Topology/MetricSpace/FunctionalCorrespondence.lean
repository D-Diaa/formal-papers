module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Functional Correspondences, Functional Gromov–Hausdorff Distance, and Graph Hausdorff Distance

This module develops product correspondences and their metric distortion bounds, functional
distortion and the functional Gromov–Hausdorff distance between pseudometric spaces equipped with
real-valued functions, and the functional graph Hausdorff distance together with its coincidence
with the ambient Hausdorff distance between compact graphs in $Z \times \mathbb{R}$, all proved
under standard Lean axioms.

## Main definitions

- `PaperLib.Metric.prodCorrespondence`: Cartesian product $R_1 \otimes R_2$ of binary relations.
- `PaperLib.Metric.funcEDistortion`, `PaperLib.Metric.funcDistortion`: extended and real
  functional distortion $\mathrm{edis}_{f, g}(R) = \sup_{(x, y) \in R} |f(x) - g(y)|$ on
  $R \subseteq X \times Y$.
- `PaperLib.Metric.funcEGHDist`, `PaperLib.Metric.funcGHDist`: extended and real functional
  Gromov–Hausdorff distances between pseudometric spaces equipped with real-valued functions.
- `PaperLib.Metric.FuncGraphAdmissible`, `PaperLib.Metric.funcGraphHausdorffDist`,
  `PaperLib.Metric.graphOn`: graph admissibility, functional graph Hausdorff distance on subsets
  of a pseudometric space $Z$, and restricted graphs in $Z \times \mathbb{R}$.

## Main results

- `PaperLib.Metric.IsCorrespondence.prod`, `PaperLib.Metric.edistortion_prod_le`,
  `PaperLib.Metric.edistortion_prod_eq_max`, `PaperLib.Metric.edistortion_prod_self`,
  `PaperLib.Metric.distortion_prod_self`: closure of metric correspondences under products and
  distortion identities on maximum product pseudometrics.
- `PaperLib.Metric.funcEDistortion_inv`, `PaperLib.Metric.funcEDistortion_comp_le`,
  `PaperLib.Metric.funcEGHDist_self`, `PaperLib.Metric.funcGHDist_self`,
  `PaperLib.Metric.funcEGHDist_comm`, `PaperLib.Metric.funcGHDist_comm`,
  `PaperLib.Metric.funcEGHDist_triangle`, `PaperLib.Metric.correspondenceEGHDist_le_funcEGHDist`:
  calculus of functional distortion, extended pseudometric axioms for `PaperLib.Metric.funcEGHDist`,
  and domination of `Metric.correspondenceEGHDist`.
- `PaperLib.Metric.isCompact_graphOn`, `PaperLib.Metric.funcGraphHausdorffDist_eq_hausdorffDist`:
  compactness of continuous graphs and coincidence of `PaperLib.Metric.funcGraphHausdorffDist` with
  ambient `Metric.hausdorffDist` on compact graphs in $Z \times \mathbb{R}$.
- `PaperLib.Metric.funcGHDist_id_Icc_zero_one`,
  `PaperLib.Metric.funcGHDist_zero_const_one_Icc_zero_one`,
  `PaperLib.Metric.funcGraphHausdorffDist_zero_const_one_Icc`,
  `PaperLib.Metric.hausdorffDist_graphOn_zero_const_one_Icc`: concrete evaluations on $[0, 1]$.

## References

- Facundo Mémoli, *Gromov–Wasserstein Distances and the Metric Approach to Object Matching*,
  Foundations of Computational Mathematics **11** (2011), 417–487, `doi:10.1007/s10208-011-9093-5`.
- Gerald Beer, *Topologies on Closed and Closed Convex Sets*, Mathematics and Its Applications,
  Kluwer Academic Publishers, 1993, `doi:10.1007/978-94-015-8149-3`.
- Dmitri Burago, Yuri Burago, and Sergei Ivanov, *A Course in Metric Geometry*, Graduate Studies
  in Mathematics **33**, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
-/

public section

open scoped ENNReal NNReal

namespace PaperLib.Metric

open _root_.Metric

section ProductCorrespondence

/-- The product relation $R_1 \otimes R_2 \subseteq (X_1 \times X_2) \times (Y_1 \times Y_2)$
relating $((x_1, x_2), (y_1, y_2))$ whenever $(x_1, y_1) \in R_1$ and $(x_2, y_2) \in R_2$. -/
@[expose] def prodCorrespondence {X₁ X₂ Y₁ Y₂ : Type*}
    (R₁ : Set (X₁ × Y₁)) (R₂ : Set (X₂ × Y₂)) :
    Set ((X₁ × X₂) × (Y₁ × Y₂)) :=
  {p | (p.1.1, p.2.1) ∈ R₁ ∧ (p.1.2, p.2.2) ∈ R₂}

/-- Equational unfolding of `PaperLib.Metric.prodCorrespondence`. -/
theorem prodCorrespondence_def {X₁ X₂ Y₁ Y₂ : Type*}
    (R₁ : Set (X₁ × Y₁)) (R₂ : Set (X₂ × Y₂)) :
    prodCorrespondence R₁ R₂ = {p | (p.1.1, p.2.1) ∈ R₁ ∧ (p.1.2, p.2.2) ∈ R₂} :=
  rfl

/-- Membership characterization for `PaperLib.Metric.prodCorrespondence`. -/
@[simp, grind =]
theorem mem_prodCorrespondence_iff {X₁ X₂ Y₁ Y₂ : Type*}
    {R₁ : Set (X₁ × Y₁)} {R₂ : Set (X₂ × Y₂)} {p : (X₁ × X₂) × (Y₁ × Y₂)} :
    p ∈ prodCorrespondence R₁ R₂ ↔ (p.1.1, p.2.1) ∈ R₁ ∧ (p.1.2, p.2.2) ∈ R₂ :=
  Iff.rfl

/-- The product of two metric correspondences is a metric correspondence. -/
theorem IsCorrespondence.prod {X₁ X₂ Y₁ Y₂ : Type*}
    {R₁ : Set (X₁ × Y₁)} {R₂ : Set (X₂ × Y₂)}
    (hR₁ : IsCorrespondence R₁) (hR₂ : IsCorrespondence R₂) :
    IsCorrespondence (prodCorrespondence R₁ R₂) := by
  rw [isCorrespondence_iff]
  refine ⟨fun ⟨x₁, x₂⟩ ↦ ?_, fun ⟨y₁, y₂⟩ ↦ ?_⟩
  · obtain ⟨y₁, hy₁⟩ := hR₁.exists_right x₁
    obtain ⟨y₂, hy₂⟩ := hR₂.exists_right x₂
    exact ⟨(y₁, y₂), hy₁, hy₂⟩
  · obtain ⟨x₁, hx₁⟩ := hR₁.exists_left y₁
    obtain ⟨x₂, hx₂⟩ := hR₂.exists_left y₂
    exact ⟨(x₁, x₂), hx₁, hx₂⟩

/-- Extended metric distortion of a product relation is bounded above by the maximum of the
extended distortions of its factors under the maximum product pseudometrics. -/
theorem edistortion_prod_le {X₁ X₂ Y₁ Y₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    (R₁ : Set (X₁ × Y₁)) (R₂ : Set (X₂ × Y₂)) :
    edistortion (prodCorrespondence R₁ R₂) ≤ max (edistortion R₁) (edistortion R₂) := by
  rw [edistortion_le_iff]
  rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hp ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩ hq
  rw [mem_prodCorrespondence_iff] at hp hq
  simp only [Prod.dist_eq]
  have h1 : edist (dist x₁ x₁') (dist y₁ y₁') ≤ edistortion R₁ :=
    edist_dist_le_edistortion hp.1 hq.1
  have h2 : edist (dist x₂ x₂') (dist y₂ y₂') ≤ edistortion R₂ :=
    edist_dist_le_edistortion hp.2 hq.2
  have habs : |max (dist x₁ x₁') (dist x₂ x₂') - max (dist y₁ y₁') (dist y₂ y₂')| ≤
      max |dist x₁ x₁' - dist y₁ y₁'| |dist x₂ x₂' - dist y₂ y₂'| :=
    abs_max_sub_max_le_max _ _ _ _
  calc
    edist (max (dist x₁ x₁') (dist x₂ x₂')) (max (dist y₁ y₁') (dist y₂ y₂'))
      = ENNReal.ofReal |max (dist x₁ x₁') (dist x₂ x₂') - max (dist y₁ y₁') (dist y₂ y₂')| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (max |dist x₁ x₁' - dist y₁ y₁'| |dist x₂ x₂' - dist y₂ y₂'|) :=
        ENNReal.ofReal_le_ofReal habs
    _ ≤ max (edistortion R₁) (edistortion R₂) := by
        rw [ENNReal.ofReal_max]
        exact max_le
          (le_max_of_le_left (by simpa only [edist_dist, Real.dist_eq] using h1))
          (le_max_of_le_right (by simpa only [edist_dist, Real.dist_eq] using h2))

/-- For nonempty relations $R_1$ and $R_2$, the extended distortion of $R_1 \otimes R_2$ equals
$\max(\mathrm{edis}(R_1), \mathrm{edis}(R_2))$. -/
theorem edistortion_prod_eq_max {X₁ X₂ Y₁ Y₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    {R₁ : Set (X₁ × Y₁)} {R₂ : Set (X₂ × Y₂)}
    (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) :
    edistortion (prodCorrespondence R₁ R₂) = max (edistortion R₁) (edistortion R₂) := by
  refine le_antisymm (edistortion_prod_le R₁ R₂) (max_le ?_ ?_)
  · obtain ⟨⟨x₂₀, y₂₀⟩, h₂₀⟩ := hR₂
    rw [edistortion_le_iff]
    rintro ⟨x₁, y₁⟩ hp ⟨x₁', y₁'⟩ hq
    have hp' : ((x₁, x₂₀), (y₁, y₂₀)) ∈ prodCorrespondence R₁ R₂ := ⟨hp, h₂₀⟩
    have hq' : ((x₁', x₂₀), (y₁', y₂₀)) ∈ prodCorrespondence R₁ R₂ := ⟨hq, h₂₀⟩
    have h := edist_dist_le_edistortion hp' hq'
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h
  · obtain ⟨⟨x₁₀, y₁₀⟩, h₁₀⟩ := hR₁
    rw [edistortion_le_iff]
    rintro ⟨x₂, y₂⟩ hp ⟨x₂', y₂'⟩ hq
    have hp' : ((x₁₀, x₂), (y₁₀, y₂)) ∈ prodCorrespondence R₁ R₂ := ⟨h₁₀, hp⟩
    have hq' : ((x₁₀, x₂'), (y₁₀, y₂')) ∈ prodCorrespondence R₁ R₂ := ⟨h₁₀, hq⟩
    have h := edist_dist_le_edistortion hp' hq'
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h

/-- Self-product of any relation preserves extended metric distortion. -/
theorem edistortion_prod_self {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    edistortion (prodCorrespondence R R) = edistortion R := by
  refine le_antisymm ((edistortion_prod_le R R).trans_eq (max_self _)) ?_
  rw [edistortion_le_iff]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  have hp' : ((x, x), (y, y)) ∈ prodCorrespondence R R := ⟨hp, hp⟩
  have hq' : ((x', x'), (y', y')) ∈ prodCorrespondence R R := ⟨hq, hq⟩
  have h := edist_dist_le_edistortion hp' hq'
  simpa only [Prod.dist_eq, max_self] using h

/-- Self-product of any relation preserves real metric distortion. -/
theorem distortion_prod_self {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    distortion (prodCorrespondence R R) = distortion R := by
  simp only [distortion_def, edistortion_prod_self]

end ProductCorrespondence

section FunctionalDistortion

/-- Extended functional distortion
$\mathrm{edis}_{f, g}(R) = \sup_{(x, y) \in R} |f(x) - g(y)| \in [0, \infty]$ of a relation
$R \subseteq X \times Y$ with respect to functions $f : X \to \mathbb{R}$ and
$g : Y \to \mathbb{R}$. -/
@[expose] noncomputable def funcEDistortion {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    (R : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ p ∈ R, edist (f p.1) (g p.2)

/-- Real functional distortion
$\mathrm{dis}_{f, g}(R) = \mathrm{edis}_{f, g}(R).\mathrm{toReal}$ of a relation
$R \subseteq X \times Y$ with respect to $f : X \to \mathbb{R}$ and $g : Y \to \mathbb{R}$. -/
@[expose] noncomputable def funcDistortion {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    (R : Set (X × Y)) : ℝ :=
  (funcEDistortion f g R).toReal

/-- Equational unfolding of `PaperLib.Metric.funcEDistortion`. -/
theorem funcEDistortion_def {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    funcEDistortion f g R = ⨆ p ∈ R, edist (f p.1) (g p.2) :=
  rfl

/-- Equational unfolding of `PaperLib.Metric.funcDistortion`. -/
theorem funcDistortion_def {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    funcDistortion f g R = (funcEDistortion f g R).toReal :=
  rfl

/-- Extended functional distortion of the empty relation is zero. -/
@[simp]
theorem funcEDistortion_empty {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) :
    funcEDistortion f g (∅ : Set (X × Y)) = 0 := by
  simp [funcEDistortion_def]

/-- Real functional distortion of the empty relation is zero. -/
@[simp]
theorem funcDistortion_empty {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) :
    funcDistortion f g (∅ : Set (X × Y)) = 0 := by
  simp [funcDistortion_def]

/-- Pointwise value discrepancy of any pair in $R$ is bounded by `funcEDistortion f g R`. -/
theorem edist_le_funcEDistortion {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    {R : Set (X × Y)} {p : X × Y} (hp : p ∈ R) :
    edist (f p.1) (g p.2) ≤ funcEDistortion f g R :=
  le_iSup₂_of_le p hp le_rfl

/-- Universal property of `funcEDistortion f g R` as a least upper bound in $[0, \infty]$. -/
theorem funcEDistortion_le_iff {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    {R : Set (X × Y)} {c : ℝ≥0∞} :
    funcEDistortion f g R ≤ c ↔ ∀ p ∈ R, edist (f p.1) (g p.2) ≤ c := by
  simp only [funcEDistortion_def, iSup_le_iff]

/-- Extended functional distortion is monotone with respect to inclusion of relations. -/
@[gcongr]
theorem funcEDistortion_mono {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    {R₁ R₂ : Set (X × Y)} (h : R₁ ⊆ R₂) :
    funcEDistortion f g R₁ ≤ funcEDistortion f g R₂ :=
  funcEDistortion_le_iff.mpr fun _ hp ↦ edist_le_funcEDistortion f g (h hp)

/-- Real functional distortion is always nonnegative. -/
theorem funcDistortion_nonneg {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    0 ≤ funcDistortion f g R :=
  ENNReal.toReal_nonneg

/-- When `funcEDistortion f g R ≠ ⊤`, `ENNReal.ofReal (funcDistortion f g R)` recovers
`funcEDistortion f g R`. -/
theorem ofReal_funcDistortion {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    {R : Set (X × Y)} (hR : funcEDistortion f g R ≠ ⊤) :
    ENNReal.ofReal (funcDistortion f g R) = funcEDistortion f g R :=
  ENNReal.ofReal_toReal hR

/-- When `funcEDistortion f g R ≠ ⊤`, every pair $(x, y) \in R$ satisfies
$|f(x) - g(y)| \le \mathrm{dis}_{f, g}(R)$. -/
theorem abs_sub_le_funcDistortion {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    {R : Set (X × Y)} (hR : funcEDistortion f g R ≠ ⊤) {p : X × Y} (hp : p ∈ R) :
    |f p.1 - g p.2| ≤ funcDistortion f g R := by
  rw [funcDistortion_def]
  have hed : ENNReal.ofReal |f p.1 - g p.2| ≤ funcEDistortion f g R := by
    simpa only [edist_dist, Real.dist_eq] using edist_le_funcEDistortion f g hp
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hR hed

private lemma funcEDistortion_inv_le {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    funcEDistortion g f (SetRel.inv R) ≤ funcEDistortion f g R := by
  rw [funcEDistortion_le_iff]
  rintro ⟨y, x⟩ hp
  rw [edist_comm]
  exact edist_le_funcEDistortion f g (p := (x, y)) hp

/-- Relational inversion swaps $(f, g) \leftrightarrow (g, f)$ and preserves extended functional
distortion. -/
@[simp]
theorem funcEDistortion_inv {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    funcEDistortion g f (SetRel.inv R) = funcEDistortion f g R :=
  le_antisymm (funcEDistortion_inv_le f g R)
    (by simpa only [SetRel.inv_inv] using funcEDistortion_inv_le g f (SetRel.inv R))

/-- Relational inversion swaps $(f, g) \leftrightarrow (g, f)$ and preserves real functional
distortion. -/
@[simp]
theorem funcDistortion_inv {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (R : Set (X × Y)) :
    funcDistortion g f (SetRel.inv R) = funcDistortion f g R := by
  simp only [funcDistortion_def, funcEDistortion_inv]

/-- Subadditivity of extended functional distortion under relational composition:
$\mathrm{edis}_{f, h}(R \circ S) \le \mathrm{edis}_{f, g}(R) + \mathrm{edis}_{g, h}(S)$. -/
theorem funcEDistortion_comp_le {X Y Z : Type*} (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ)
    (R : Set (X × Y)) (S : Set (Y × Z)) :
    funcEDistortion f h (SetRel.comp R S) ≤
      funcEDistortion f g R + funcEDistortion g h S := by
  rw [funcEDistortion_le_iff]
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  exact (edist_triangle (f x) (g y) (h z)).trans
    (add_le_add (edist_le_funcEDistortion f g hxy) (edist_le_funcEDistortion g h hyz))

/-- Extended functional distortion of the diagonal relation $\Delta_X$ with respect to $(f, f)$ is
zero. -/
@[simp]
theorem funcEDistortion_diagonal {X : Type*} (f : X → ℝ) :
    funcEDistortion f f (Set.diagonal X) = 0 := by
  rw [← nonpos_iff_eq_zero, funcEDistortion_le_iff]
  rintro ⟨x, x'⟩ hx
  obtain rfl : x = x' := hx
  simp

end FunctionalDistortion

section FunctionalGHDist

/-- Extended functional Gromov–Hausdorff distance in $[0, \infty]$ between pseudometric spaces $X$
and $Y$ equipped with functions $f : X \to \mathbb{R}$ and $g : Y \to \mathbb{R}$. -/
@[expose] noncomputable def funcEGHDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) : ℝ≥0∞ :=
  (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R),
    max (edistortion R) (2 * funcEDistortion f g R)) / 2

/-- Real functional Gromov–Hausdorff distance `(funcEGHDist f g).toReal` between pseudometric spaces
$X$ and $Y$ equipped with functions $f : X \to \mathbb{R}$ and $g : Y \to \mathbb{R}$. -/
@[expose] noncomputable def funcGHDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  (funcEGHDist f g).toReal

/-- Equational unfolding of `PaperLib.Metric.funcEGHDist`. -/
theorem funcEGHDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    funcEGHDist f g =
      (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R),
        max (edistortion R) (2 * funcEDistortion f g R)) / 2 :=
  rfl

/-- Equational unfolding of `PaperLib.Metric.funcGHDist`. -/
theorem funcGHDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    funcGHDist f g = (funcEGHDist f g).toReal :=
  rfl

/-- Real functional Gromov–Hausdorff distance is always nonnegative. -/
theorem funcGHDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    0 ≤ funcGHDist f g :=
  ENNReal.toReal_nonneg

/-- Upper bound on `funcEGHDist f g` from any correspondence $R \subseteq X \times Y$. -/
theorem funcEGHDist_le_of_isCorrespondence {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → ℝ} {g : Y → ℝ}
    {R : Set (X × Y)} (hR : IsCorrespondence R) :
    funcEGHDist f g ≤ max (edistortion R) (2 * funcEDistortion f g R) / 2 := by
  rw [funcEGHDist_def]
  gcongr
  exact iInf₂_le R hR

/-- Upper bound on `funcGHDist f g` from a correspondence $R$ whose metric distortion is at most
$2C$ and whose functional distortion is at most $C$ for $C \ge 0$. -/
theorem funcGHDist_le_of_isCorrespondence {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → ℝ} {g : Y → ℝ}
    {R : Set (X × Y)} {C : ℝ} (hR : IsCorrespondence R) (hC : 0 ≤ C)
    (hdis : edistortion R ≤ ENNReal.ofReal (2 * C))
    (hfdis : funcEDistortion f g R ≤ ENNReal.ofReal C) :
    funcGHDist f g ≤ C := by
  rw [funcGHDist_def]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  refine (funcEGHDist_le_of_isCorrespondence hR).trans ?_
  have h2f : 2 * funcEDistortion f g R ≤ ENNReal.ofReal (2 * C) := by
    calc
      2 * funcEDistortion f g R ≤ 2 * ENNReal.ofReal C := by gcongr
      _ = ENNReal.ofReal (2 * C) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc
    max (edistortion R) (2 * funcEDistortion f g R) / 2
      ≤ ENNReal.ofReal (2 * C) / 2 := by gcongr; exact max_le hdis h2f
    _ = ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- Self-distance zero for `PaperLib.Metric.funcEGHDist` on any pseudometric space equipped with a
real-valued function. -/
@[simp]
theorem funcEGHDist_self {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) :
    funcEGHDist f f = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine (funcEGHDist_le_of_isCorrespondence (R := Set.diagonal X)
    isCorrespondence_diagonal).trans ?_
  simp

/-- Self-distance zero for `PaperLib.Metric.funcGHDist`. -/
@[simp]
theorem funcGHDist_self {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) :
    funcGHDist f f = 0 := by
  simp [funcGHDist_def]

private lemma funcEGHDist_comm_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    funcEGHDist g f ≤ funcEGHDist f g := by
  rw [funcEGHDist_def, funcEGHDist_def]
  gcongr
  refine le_iInf₂ fun R hR ↦ iInf₂_le_of_le (SetRel.inv R) hR.inv ?_
  rw [edistortion_inv, funcEDistortion_inv]

/-- Symmetry of `PaperLib.Metric.funcEGHDist`. -/
theorem funcEGHDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    funcEGHDist f g = funcEGHDist g f :=
  le_antisymm (funcEGHDist_comm_le g f) (funcEGHDist_comm_le f g)

/-- Symmetry of `PaperLib.Metric.funcGHDist`. -/
theorem funcGHDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) :
    funcGHDist f g = funcGHDist g f := by
  rw [funcGHDist_def, funcGHDist_def, funcEGHDist_comm]

private lemma iInf_isCorrespondence_eq_subtype {A B : Type*}
    (F : Set (A × B) → ℝ≥0∞) :
    (⨅ (R : Set (A × B)) (_ : IsCorrespondence R), F R) =
      ⨅ R : {R : Set (A × B) // IsCorrespondence R}, F R.1 :=
  le_antisymm (le_iInf fun R ↦ iInf₂_le R.1 R.2)
    (le_iInf₂ fun R hR ↦
      iInf_le (fun R : {R : Set (A × B) // IsCorrespondence R} ↦ F R.1) ⟨R, hR⟩)

/-- Triangle inequality for `PaperLib.Metric.funcEGHDist` on arbitrary pseudometric spaces equipped
with real-valued functions. -/
theorem funcEGHDist_triangle {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) :
    funcEGHDist f h ≤ funcEGHDist f g + funcEGHDist g h := by
  rw [funcEGHDist_def, funcEGHDist_def, funcEGHDist_def, ← ENNReal.add_div]
  gcongr
  by_cases hXY : ∃ R : Set (X × Y), IsCorrespondence R
  · by_cases hYZ : ∃ S : Set (Y × Z), IsCorrespondence S
    · obtain ⟨R₀, hR₀⟩ := hXY
      obtain ⟨S₀, hS₀⟩ := hYZ
      let _ : Nonempty {R : Set (X × Y) // IsCorrespondence R} := ⟨⟨R₀, hR₀⟩⟩
      let _ : Nonempty {S : Set (Y × Z) // IsCorrespondence S} := ⟨⟨S₀, hS₀⟩⟩
      rw [iInf_isCorrespondence_eq_subtype (A := X) (B := Y),
        iInf_isCorrespondence_eq_subtype (A := Y) (B := Z), ENNReal.iInf_add]
      refine le_iInf fun R ↦ ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun S ↦ iInf₂_le_of_le (SetRel.comp R.1 S.1) (R.2.comp S.2) ?_
      refine max_le ?_ ?_
      · exact (edistortion_comp_le R.1 S.1).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _))
      · calc
          2 * funcEDistortion f h (SetRel.comp R.1 S.1)
            ≤ 2 * (funcEDistortion f g R.1 + funcEDistortion g h S.1) := by
              gcongr; exact funcEDistortion_comp_le f g h R.1 S.1
          _ = 2 * funcEDistortion f g R.1 + 2 * funcEDistortion g h S.1 := mul_add 2 _ _
          _ ≤ max (edistortion R.1) (2 * funcEDistortion f g R.1) +
              max (edistortion S.1) (2 * funcEDistortion g h S.1) :=
              add_le_add (le_max_right _ _) (le_max_right _ _)
    · push Not at hYZ
      have htop :
          (⨅ (S : Set (Y × Z)) (_ : IsCorrespondence S),
            max (edistortion S) (2 * funcEDistortion g h S)) = ⊤ :=
        iInf_eq_top.mpr fun S ↦ iInf_eq_top.mpr fun hS ↦ (hYZ S hS).elim
      rw [htop, add_top]
      exact le_top
  · push Not at hXY
    have htop :
        (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R),
          max (edistortion R) (2 * funcEDistortion f g R)) = ⊤ :=
      iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ (hXY R hR).elim
    rw [htop, top_add]
    exact le_top

/-- Functional extended Gromov–Hausdorff distance dominates the correspondence Gromov–Hausdorff
distance of the underlying pseudometric spaces. -/
theorem correspondenceEGHDist_le_funcEGHDist {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → ℝ) (g : Y → ℝ) :
    correspondenceEGHDist X Y ≤ funcEGHDist f g := by
  rw [correspondenceEGHDist_def, funcEGHDist_def]
  gcongr
  exact le_max_left _ _

end FunctionalGHDist

section FunctionalGraphHausdorff

/-- Admissibility of $\varepsilon > 0$ for the functional graph Hausdorff distance between
$(\varphi, A)$ and $(\psi, B)$ in a pseudometric space $Z$: every $a \in A$ has a witness
$b \in B$ with $\mathrm{dist}(a, b) < \varepsilon$ and $|\varphi(a) - \psi(b)| < \varepsilon$,
and symmetrically for every $b \in B$. -/
@[expose] def FuncGraphAdmissible {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) (ε : ℝ) : Prop :=
  0 < ε ∧
    (∀ a ∈ A, ∃ b ∈ B, dist a b < ε ∧ |φ a - ψ b| < ε) ∧
    (∀ b ∈ B, ∃ a ∈ A, dist a b < ε ∧ |φ a - ψ b| < ε)

/-- Equational unfolding of `PaperLib.Metric.FuncGraphAdmissible`. -/
theorem funcGraphAdmissible_def {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) (ε : ℝ) :
    FuncGraphAdmissible φ A ψ B ε =
      (0 < ε ∧
        (∀ a ∈ A, ∃ b ∈ B, dist a b < ε ∧ |φ a - ψ b| < ε) ∧
        (∀ b ∈ B, ∃ a ∈ A, dist a b < ε ∧ |φ a - ψ b| < ε)) :=
  rfl

/-- Logical characterization of `PaperLib.Metric.FuncGraphAdmissible`. -/
@[grind =]
theorem funcGraphAdmissible_iff {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → ℝ} {A : Set Z} {ψ : Z → ℝ} {B : Set Z} {ε : ℝ} :
    FuncGraphAdmissible φ A ψ B ε ↔
      0 < ε ∧
        (∀ a ∈ A, ∃ b ∈ B, dist a b < ε ∧ |φ a - ψ b| < ε) ∧
        (∀ b ∈ B, ∃ a ∈ A, dist a b < ε ∧ |φ a - ψ b| < ε) :=
  Iff.rfl

/-- Symmetry of `PaperLib.Metric.FuncGraphAdmissible` under swapping
$(\varphi, A) \leftrightarrow (\psi, B)$. -/
theorem FuncGraphAdmissible.symm {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → ℝ} {A : Set Z} {ψ : Z → ℝ} {B : Set Z} {ε : ℝ}
    (h : FuncGraphAdmissible φ A ψ B ε) :
    FuncGraphAdmissible ψ B φ A ε := by
  refine ⟨h.1, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, ha, hab, hφψ⟩ := h.2.2 b hb
    exact ⟨a, ha, by rwa [dist_comm], by rwa [abs_sub_comm]⟩
  · obtain ⟨b, hb, hab, hφψ⟩ := h.2.1 a ha
    exact ⟨b, hb, by rwa [dist_comm], by rwa [abs_sub_comm]⟩

/-- Functional graph Hausdorff distance between $(\varphi, A)$ and $(\psi, B)$ in a pseudometric
space $Z$, defined as the infimum of all graph-admissible $\varepsilon > 0$. -/
@[expose] noncomputable def funcGraphHausdorffDist {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) : ℝ :=
  sInf {ε : ℝ | FuncGraphAdmissible φ A ψ B ε}

/-- Equational unfolding of `PaperLib.Metric.funcGraphHausdorffDist`. -/
theorem funcGraphHausdorffDist_def {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) :
    funcGraphHausdorffDist φ A ψ B = sInf {ε : ℝ | FuncGraphAdmissible φ A ψ B ε} :=
  rfl

/-- Functional graph Hausdorff distance is always nonnegative. -/
theorem funcGraphHausdorffDist_nonneg {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) :
    0 ≤ funcGraphHausdorffDist φ A ψ B := by
  rw [funcGraphHausdorffDist_def]
  rcases Set.eq_empty_or_nonempty {ε : ℝ | FuncGraphAdmissible φ A ψ B ε} with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun ε hε ↦ hε.1.le

/-- Symmetry of `PaperLib.Metric.funcGraphHausdorffDist`. -/
theorem funcGraphHausdorffDist_comm {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) (ψ : Z → ℝ) (B : Set Z) :
    funcGraphHausdorffDist φ A ψ B = funcGraphHausdorffDist ψ B φ A := by
  simp only [funcGraphHausdorffDist_def]
  congr 1
  ext ε
  exact ⟨FuncGraphAdmissible.symm, FuncGraphAdmissible.symm⟩

/-- Upper-bound criterion for `PaperLib.Metric.funcGraphHausdorffDist`: if $r \ge 0$ and every point
in $A$ (respectively $B$) admits a witness in $B$ (respectively $A$) within spatial distance $r$ and
value distance $r$, then `funcGraphHausdorffDist φ A ψ B ≤ r`. -/
theorem funcGraphHausdorffDist_le_of_forall {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → ℝ} {A : Set Z} {ψ : Z → ℝ} {B : Set Z} {r : ℝ} (hr : 0 ≤ r)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ r ∧ |φ a - ψ b| ≤ r)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, dist a b ≤ r ∧ |φ a - ψ b| ≤ r) :
    funcGraphHausdorffDist φ A ψ B ≤ r := by
  rw [funcGraphHausdorffDist_def]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hbdd : BddBelow {ε : ℝ | FuncGraphAdmissible φ A ψ B ε} :=
    ⟨0, fun ε hε ↦ hε.1.le⟩
  refine csInf_le hbdd ?_
  refine ⟨by linarith, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab, hφψ⟩ := hAB a ha
    exact ⟨b, hb, by linarith, by linarith⟩
  · obtain ⟨a, ha, hab, hφψ⟩ := hBA b hb
    exact ⟨a, ha, by linarith, by linarith⟩

/-- Self-distance zero for `PaperLib.Metric.funcGraphHausdorffDist`. -/
@[simp]
theorem funcGraphHausdorffDist_self {Z : Type*} [PseudoMetricSpace Z]
    (φ : Z → ℝ) (A : Set Z) :
    funcGraphHausdorffDist φ A φ A = 0 :=
  le_antisymm
    (funcGraphHausdorffDist_le_of_forall le_rfl
      (fun a ha ↦ ⟨a, ha, by simp⟩) (fun b hb ↦ ⟨b, hb, by simp⟩))
    (funcGraphHausdorffDist_nonneg φ A φ A)

/-- The graph $\{(a, \varphi(a)) \mid a \in A\} \subseteq Z \times \mathbb{R}$ of a function
$\varphi : Z \to \mathbb{R}$ restricted to a subset $A \subseteq Z$. -/
@[expose] def graphOn {Z : Type*} (φ : Z → ℝ) (A : Set Z) : Set (Z × ℝ) :=
  (fun a ↦ (a, φ a)) '' A

/-- Equational unfolding of `PaperLib.Metric.graphOn`. -/
theorem graphOn_def {Z : Type*} (φ : Z → ℝ) (A : Set Z) :
    graphOn φ A = (fun a ↦ (a, φ a)) '' A :=
  rfl

/-- Membership characterization for `PaperLib.Metric.graphOn`. -/
@[simp, grind =]
theorem mem_graphOn_iff {Z : Type*} {φ : Z → ℝ} {A : Set Z} {p : Z × ℝ} :
    p ∈ graphOn φ A ↔ p.1 ∈ A ∧ φ p.1 = p.2 := by
  simp only [graphOn_def, Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨p.1, hp1, Prod.ext rfl hp2⟩

/-- The graph `graphOn φ A` of a continuous function on a compact subset $A \subseteq Z$ is compact
in $Z \times \mathbb{R}$. -/
theorem isCompact_graphOn {Z : Type*} [TopologicalSpace Z] {φ : Z → ℝ} {A : Set Z}
    (hA : IsCompact A) (hφ : ContinuousOn φ A) :
    IsCompact (graphOn φ A) :=
  hA.image_of_continuousOn (continuousOn_id.prodMk hφ)

/-- On nonempty compact subsets $A, B \subseteq Z$ with continuous restrictions $\varphi|_A$ and
$\psi|_B$, `funcGraphHausdorffDist φ A ψ B` equals the ambient Hausdorff distance
`Metric.hausdorffDist (graphOn φ A) (graphOn ψ B)` in $Z \times \mathbb{R}$. -/
theorem funcGraphHausdorffDist_eq_hausdorffDist {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → ℝ} {A : Set Z} {ψ : Z → ℝ} {B : Set Z}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hφ : ContinuousOn φ A) (hψ : ContinuousOn ψ B) :
    funcGraphHausdorffDist φ A ψ B = hausdorffDist (graphOn φ A) (graphOn ψ B) := by
  have hGA_ne : (graphOn φ A).Nonempty := hA_ne.image _
  have hGB_ne : (graphOn ψ B).Nonempty := hB_ne.image _
  have hGA_comp : IsCompact (graphOn φ A) := isCompact_graphOn hA_comp hφ
  have hGB_comp : IsCompact (graphOn ψ B) := isCompact_graphOn hB_comp hψ
  have hfin : hausdorffEDist (graphOn φ A) (graphOn ψ B) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hGA_ne hGB_ne
      hGA_comp.isBounded hGB_comp.isBounded
  have hadm_of_gt : ∀ ε : ℝ, hausdorffDist (graphOn φ A) (graphOn ψ B) < ε →
      FuncGraphAdmissible φ A ψ B ε := by
    intro ε hε
    have hε_pos : 0 < ε := lt_of_le_of_lt hausdorffDist_nonneg hε
    refine ⟨hε_pos, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have haG : (a, φ a) ∈ graphOn φ A := ⟨a, ha, rfl⟩
      obtain ⟨q, hq, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt haG hε hfin
      rw [graphOn_def] at hq
      rcases hq with ⟨b, hb, rfl⟩
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
      exact ⟨b, hb, hdist.1, hdist.2⟩
    · have hbG : (b, ψ b) ∈ graphOn ψ B := ⟨b, hb, rfl⟩
      obtain ⟨p, hp, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt' hbG hε hfin
      rw [graphOn_def] at hp
      rcases hp with ⟨a, ha, rfl⟩
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
      exact ⟨a, ha, hdist.1, hdist.2⟩
  refine le_antisymm ?_ ?_
  · rw [funcGraphHausdorffDist_def]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hbdd : BddBelow {ε : ℝ | FuncGraphAdmissible φ A ψ B ε} :=
      ⟨0, fun ε hε ↦ hε.1.le⟩
    exact csInf_le hbdd (hadm_of_gt _ (lt_add_of_pos_right _ hδ))
  · rw [funcGraphHausdorffDist_def]
    have hne_adm : {ε : ℝ | FuncGraphAdmissible φ A ψ B ε}.Nonempty :=
      ⟨hausdorffDist (graphOn φ A) (graphOn ψ B) + 1,
        hadm_of_gt _ (lt_add_one _)⟩
    refine le_csInf hne_adm fun ε hε ↦ ?_
    refine hausdorffDist_le_of_mem_dist hε.1.le ?_ ?_
    · intro p hp
      rw [graphOn_def] at hp
      rcases hp with ⟨a, haA, rfl⟩
      obtain ⟨b, hbB, hab, hφψ⟩ := hε.2.1 a haA
      refine ⟨(b, ψ b), ⟨b, hbB, rfl⟩, ?_⟩
      simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
      exact ⟨hab.le, hφψ.le⟩
    · intro q hq
      rw [graphOn_def] at hq
      rcases hq with ⟨b, hbB, rfl⟩
      obtain ⟨a, haA, hab, hφψ⟩ := hε.2.2 b hbB
      refine ⟨(a, φ a), ⟨a, haA, rfl⟩, ?_⟩
      simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, dist_comm b a, abs_sub_comm (ψ b) (φ a)]
      exact ⟨hab.le, hφψ.le⟩

end FunctionalGraphHausdorff

section IntervalWitnesses

/-- The coordinate inclusion $x \mapsto x$ on $[0, 1]$ has functional Gromov–Hausdorff distance zero
to itself. -/
theorem funcGHDist_id_Icc_zero_one :
    funcGHDist (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
      (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) = 0 :=
  funcGHDist_self _

/-- The constant functions $0$ and $1$ on $[0, 1]$ have functional Gromov–Hausdorff distance equal
to $1$. -/
theorem funcGHDist_zero_const_one_Icc_zero_one :
    funcGHDist (fun _ : Set.Icc (0 : ℝ) 1 ↦ (0 : ℝ))
      (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) = 1 := by
  let X := Set.Icc (0 : ℝ) 1
  let f : X → ℝ := fun _ ↦ 0
  let g : X → ℝ := fun _ ↦ 1
  change funcGHDist f g = 1
  have hle : funcGHDist f g ≤ 1 := by
    refine funcGHDist_le_of_isCorrespondence (R := Set.diagonal X)
      isCorrespondence_diagonal zero_le_one (by simp) ?_
    rw [funcEDistortion_le_iff]
    rintro ⟨x, y⟩ -
    simp [f, g]
  have hge_ext : (1 : ℝ≥0∞) ≤ funcEGHDist f g := by
    have h2 : (2 : ℝ≥0∞) ≤
        ⨅ (R : Set (X × X)) (_ : IsCorrespondence R),
          max (edistortion R) (2 * funcEDistortion f g R) := by
      refine le_iInf₂ fun R hR ↦ ?_
      obtain ⟨y, hy⟩ := hR.exists_right ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      have h1 : (1 : ℝ≥0∞) ≤ funcEDistortion f g R := by
        simpa [f, g] using edist_le_funcEDistortion f g hy
      calc
        (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * funcEDistortion f g R := by gcongr
        _ ≤ max (edistortion R) (2 * funcEDistortion f g R) := le_max_right _ _
    rw [funcEGHDist_def]
    calc
      (1 : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 :=
        (ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ (⨅ (R : Set (X × X)) (_ : IsCorrespondence R),
            max (edistortion R) (2 * funcEDistortion f g R)) / 2 := by gcongr
  have hge : 1 ≤ funcGHDist f g := by
    rw [funcGHDist_def]
    have hfin : funcEGHDist f g ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (funcEGHDist_le_of_isCorrespondence (R := Set.diagonal X)
        isCorrespondence_diagonal).trans ?_
      have hf1 : funcEDistortion f g (Set.diagonal X) ≤ 1 :=
        funcEDistortion_le_iff.mpr fun p _ ↦ by simp [f, g]
      calc
        max (edistortion (Set.diagonal X)) (2 * funcEDistortion f g (Set.diagonal X)) / 2
          ≤ max 0 (2 * (1 : ℝ≥0∞)) / 2 := by gcongr; simp
        _ = 1 := by
          simp only [mul_one, zero_le_two, max_eq_right]
          exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hfin hge_ext
  exact le_antisymm hle hge

/-- The constant functions $0$ and $1$ restricted to $[0, 1] \subseteq \mathbb{R}$ have
functional graph Hausdorff distance equal to $1$. -/
theorem funcGraphHausdorffDist_zero_const_one_Icc :
    funcGraphHausdorffDist (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1)
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) = 1 := by
  let φ : ℝ → ℝ := fun _ ↦ 0
  let ψ : ℝ → ℝ := fun _ ↦ 1
  let A : Set ℝ := Set.Icc (0 : ℝ) 1
  change funcGraphHausdorffDist φ A ψ A = 1
  have hle : funcGraphHausdorffDist φ A ψ A ≤ 1 := by
    refine funcGraphHausdorffDist_le_of_forall zero_le_one ?_ ?_
    · intro a ha
      exact ⟨a, ha, by simp [φ, ψ]⟩
    · intro b hb
      exact ⟨b, hb, by simp [φ, ψ]⟩
  have hge : 1 ≤ funcGraphHausdorffDist φ A ψ A := by
    rw [funcGraphHausdorffDist_def]
    have hne : {ε : ℝ | FuncGraphAdmissible φ A ψ A ε}.Nonempty := by
      refine ⟨2, zero_lt_two, fun a ha ↦ ⟨a, ha, ?_⟩, fun b hb ↦ ⟨b, hb, ?_⟩⟩
      · simp [φ, ψ]
      · simp [φ, ψ]
    refine le_csInf hne fun ε hε ↦ ?_
    obtain ⟨b, -, -, hφψ⟩ := hε.2.1 0 ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) < ε := by simpa [φ, ψ] using hφψ
    exact h1.le
  exact le_antisymm hle hge

/-- The graphs $[0, 1] \times \{0\}$ and $[0, 1] \times \{1\}$ in $\mathbb{R} \times \mathbb{R}$
have ambient Hausdorff distance equal to $1$. -/
theorem hausdorffDist_graphOn_zero_const_one_Icc :
    hausdorffDist (graphOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1))
      (graphOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1)) = 1 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [← funcGraphHausdorffDist_eq_hausdorffDist hne hne isCompact_Icc isCompact_Icc
    continuousOn_const continuousOn_const]
  exact funcGraphHausdorffDist_zero_const_one_Icc

end IntervalWitnesses

end PaperLib.Metric
