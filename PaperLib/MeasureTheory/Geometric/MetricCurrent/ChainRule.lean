module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Mass
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Pushforward One-Currents, Cubical Tent Partitions, and the Smooth Chain Rule

This module defines the pushforward `PaperLib.MeasureTheory.MetricCurrent1.map` of one-dimensional
Ambrosio–Kirchheim metric currents along $1$-Lipschitz maps, constructs bounded-Lipschitz cubical
tent partitions of unity `PaperLib.MeasureTheory.cubeTent` on $(\mathbb{R}^d, \|\cdot\|_\infty)$,
and proves the compactly supported $C^2$ chain rule
`PaperLib.MeasureTheory.MetricCurrent1.eval_contDiff_eq_sum_coord`.

## Main definitions

- `PaperLib.MeasureTheory.MetricForm1.comap`: pullback of a metric $1$-form along a $1$-Lipschitz
  map.
- `PaperLib.MeasureTheory.MetricCurrent1.map`: pushforward $\varphi_\# T$ of a $1$-dimensional
  metric current along a $1$-Lipschitz map.
- `PaperLib.MeasureTheory.cubeTent`: product cubical tent function at scale $1 / M$ centered at
  $k / M \in \mathbb{R}^d$.

## Main results

- `PaperLib.MeasureTheory.MetricCurrent1.isMassDominatingMeasure1_map`,
  `PaperLib.MeasureTheory.MetricCurrent1.eTotalMass_map_le`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_map_le`,
  `PaperLib.MeasureTheory.MetricCurrent1.IsBoundaryless.map`: mass domination, total mass
  monotonicity, and boundaryless invariance under $1$-Lipschitz pushforwards.
- `PaperLib.MeasureTheory.isLip_coordFun`, `PaperLib.MeasureTheory.lipConst_coordFun_le`,
  `PaperLib.MeasureTheory.isBoundedLip_of_contDiff_hasCompactSupport`,
  `PaperLib.MeasureTheory.isBoundedLip_partial_of_contDiff_hasCompactSupport`: Lipschitz and
  bounded-Lipschitz regularity of coordinate projections and compactly supported smooth functions.
- `PaperLib.MeasureTheory.isBoundedLip_cubeTent`,
  `PaperLib.MeasureTheory.hasCompactSupport_cubeTent`,
  `PaperLib.MeasureTheory.sum_cubeTent_le_one`,
  `PaperLib.MeasureTheory.sum_cubeTent_eq_one`,
  `PaperLib.MeasureTheory.cubeTent_mem_closedBall`: regularity, support, and partition-of-unity
  properties of cubical tent functions.
- `PaperLib.MeasureTheory.MetricCurrent1.eval_contDiff_eq_sum_coord`: compactly supported $C^2$
  chain rule on $(\mathbb{R}^d, \|\cdot\|_\infty)$.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  <https://doi.org/10.1007/978-3-642-62010-2>.
-/

namespace PaperLib.MeasureTheory

public section

open Filter Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

section Pushforward

section MetricPullback

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

private lemma isLip_comp_oneLip {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    {π : F → ℝ} (hπ : IsLip π) : IsLip (π ∘ φ) :=
  ⟨lipConst π, lipConst_nonneg π, fun x y ↦
    (abs_sub_le_lipConst_mul_dist hπ (φ x) (φ y)).trans
      (mul_le_mul_of_nonneg_left (hφ x y) (lipConst_nonneg π))⟩

private lemma lipConst_comp_oneLip_le {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    {π : F → ℝ} (hπ : IsLip π) : lipConst (π ∘ φ) ≤ lipConst π :=
  lipConst_le (lipConst_nonneg π) fun x y ↦
    (abs_sub_le_lipConst_mul_dist hπ (φ x) (φ y)).trans
      (mul_le_mul_of_nonneg_left (hφ x y) (lipConst_nonneg π))

private lemma isBoundedLip_comp_oneLip {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    {f : F → ℝ} (hf : IsBoundedLip f) : IsBoundedLip (f ∘ φ) :=
  ⟨isLip_comp_oneLip hφ hf.isLip, supNorm f, supNorm_nonneg f, fun x ↦ hf.abs_le_supNorm (φ x)⟩

/-- Pullback $\varphi^* \omega = (f \circ \varphi, \pi \circ \varphi) \in \mathcal{D}^1(E)$ of a
$1$-form $\omega \in \mathcal{D}^1(F)$ along a $1$-Lipschitz map $\varphi : E \to F$. -/
def MetricForm1.comap (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (ω : MetricForm1 F) : MetricForm1 E :=
  ⟨ω.f ∘ φ, isBoundedLip_comp_oneLip hφ ω.hf, ω.π ∘ φ, isLip_comp_oneLip hφ ω.hπ⟩

@[simp]
lemma MetricForm1.comap_f (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (ω : MetricForm1 F) : (ω.comap φ hφ).f = ω.f ∘ φ := by rfl

@[simp]
lemma MetricForm1.comap_π (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (ω : MetricForm1 F) : (ω.comap φ hφ).π = ω.π ∘ φ := by rfl

end MetricPullback

section BorelPushforward

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]

private lemma measurable_of_oneLip {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y) :
    Measurable φ :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [one_mul] using hφ x y).continuous.measurable

/-- If $\mu$ dominates $T \in \mathcal{M}_1(E)$ and $\varphi : E \to F$ is $1$-Lipschitz, then
$\varphi_\# \mu$ dominates the pushforward functional $\omega \mapsto T(\varphi^* \omega)$. -/
theorem MetricCurrent1.isMassDominatingMeasure1_map (T : MetricCurrent1 E)
    {φ : E → F} (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    {μ : Measure E} (hμ : IsMassDominatingMeasure1 T μ) :
    IsMassDominatingMeasure1 (fun ω : MetricForm1 F ↦ T (ω.comap φ hφ)) (Measure.map φ μ) := by
  have := hμ.1
  have hφ_meas := measurable_of_oneLip hφ
  have hfin : IsFiniteMeasure (Measure.map φ μ) :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ]; exact measure_lt_top μ _⟩
  refine ⟨hfin, fun ω ↦ ?_⟩
  rw [integral_map hφ_meas.aemeasurable ω.hf.continuous.abs.aestronglyMeasurable]
  calc |T (ω.comap φ hφ)|
      ≤ lipConst (ω.π ∘ φ) * ∫ x, |ω.f (φ x)| ∂μ := hμ.2 (ω.comap φ hφ)
    _ ≤ lipConst ω.π * ∫ x, |ω.f (φ x)| ∂μ :=
        mul_le_mul_of_nonneg_right (lipConst_comp_oneLip_le hφ ω.hπ)
          (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Pushforward $\varphi_\# T \in \mathcal{M}_1(F)$ of a $1$-current $T \in \mathcal{M}_1(E)$ along
a $1$-Lipschitz map $\varphi : E \to F$. -/
def MetricCurrent1.map (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (T : MetricCurrent1 E) : MetricCurrent1 F where
  toFun ω := T (ω.comap φ hφ)
  map_add_left f₁ f₂ hf₁ hf₂ π hπ :=
    T.map_add_left (f₁ ∘ φ) (f₂ ∘ φ) (isBoundedLip_comp_oneLip hφ hf₁)
      (isBoundedLip_comp_oneLip hφ hf₂) (π ∘ φ) (isLip_comp_oneLip hφ hπ)
  map_smul_left c ω := T.map_smul_left c (ω.comap φ hφ)
  map_add_right f hf π₁ π₂ hπ₁ hπ₂ :=
    T.map_add_right (f ∘ φ) (isBoundedLip_comp_oneLip hφ hf) (π₁ ∘ φ) (π₂ ∘ φ)
      (isLip_comp_oneLip hφ hπ₁) (isLip_comp_oneLip hφ hπ₂)
  map_smul_right c ω := T.map_smul_right c (ω.comap φ hφ)
  continuous_of_tendsto f hf πs hπs π hπ C hC htend :=
    T.continuous_of_tendsto (f ∘ φ) (isBoundedLip_comp_oneLip hφ hf) (fun n ↦ πs n ∘ φ)
      (fun n ↦ isLip_comp_oneLip hφ (hπs n)) (π ∘ φ) (isLip_comp_oneLip hφ hπ) C
      (fun n ↦ (lipConst_comp_oneLip_le hφ (hπs n)).trans (hC n))
      (fun x ↦ htend (φ x))
  locality ω c hloc := T.locality (ω.comap φ hφ) c fun x hx ↦ hloc (φ x) hx
  exists_massDominatingMeasure :=
    let ⟨μ, hμ⟩ := T.exists_massDominatingMeasure
    ⟨Measure.map φ μ, T.isMassDominatingMeasure1_map hφ hμ⟩

@[simp]
lemma MetricCurrent1.map_apply (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (T : MetricCurrent1 E) (ω : MetricForm1 F) :
    T.map φ hφ ω = T (ω.comap φ hφ) := by rfl

/-- Extended total mass does not increase under $1$-Lipschitz pushforward. -/
theorem MetricCurrent1.eTotalMass_map_le (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (T : MetricCurrent1 E) : (T.map φ hφ).eTotalMass ≤ T.eTotalMass := by
  refine iSup₂_le fun ω hω ↦ ?_
  have hadm : IsAdmissibleMassSeq (fun p ↦ (ω p).comap φ hφ) :=
    ⟨fun p ↦ (lipConst_comp_oneLip_le hφ (ω p).hπ).trans (hω.1 p), fun x ↦ hω.2 (φ x)⟩
  exact T.tsum_ofReal_abs_eval_le_eTotalMass hadm

/-- Real total mass does not increase under $1$-Lipschitz pushforward. -/
theorem MetricCurrent1.totalMass_map_le (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (T : MetricCurrent1 E) : (T.map φ hφ).totalMass ≤ T.totalMass :=
  ENNReal.toReal_mono T.eTotalMass_ne_top (T.eTotalMass_map_le φ hφ)

/-- Pushforward of a boundaryless $1$-current along a $1$-Lipschitz map is boundaryless. -/
theorem MetricCurrent1.IsBoundaryless.map {T : MetricCurrent1 E} (hT : T.IsBoundaryless)
    (φ : E → F) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y) :
    (T.map φ hφ).IsBoundaryless := fun f hf ↦ by
  rw [MetricCurrent1.boundary_apply, MetricCurrent1.map_apply]
  have heq : (extDeriv1 f hf).comap φ hφ = extDeriv1 (f ∘ φ) (isBoundedLip_comp_oneLip hφ hf) :=
    MetricForm1.ext rfl rfl
  rw [heq, ← MetricCurrent1.boundary_apply]
  exact hT (f ∘ φ) (isBoundedLip_comp_oneLip hφ hf)

end BorelPushforward

end Pushforward

section ChainRuleFin

private noncomputable def tent1D (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma tent1D_nonneg (u : ℝ) : 0 ≤ tent1D u := le_max_left 0 _

private lemma tent1D_le_one (u : ℝ) : tent1D u ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg u))

private lemma tent1D_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : tent1D u = 0 :=
  max_eq_left (sub_nonpos.mpr hu)

private lemma abs_le_one_of_tent1D_ne_zero {u : ℝ} (hu : tent1D u ≠ 0) : |u| ≤ 1 := by
  by_contra hlt
  exact hu (tent1D_eq_zero_of_one_le (le_of_lt (not_le.mp hlt)))

private lemma isLip_comp_real {E : Type*} [PseudoMetricSpace E]
    {g : ℝ → ℝ} (hg : IsLip g) {f : E → ℝ} (hf : IsLip f) : IsLip (fun x ↦ g (f x)) :=
  ⟨lipConst g * lipConst f, mul_nonneg (lipConst_nonneg g) (lipConst_nonneg f), fun x y ↦ by
    calc |g (f x) - g (f y)|
        ≤ lipConst g * |f x - f y| := by
          simpa [Real.dist_eq] using abs_sub_le_lipConst_mul_dist hg (f x) (f y)
      _ ≤ lipConst g * (lipConst f * dist x y) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist hf x y) (lipConst_nonneg g)
      _ = lipConst g * lipConst f * dist x y := by ring⟩

private lemma isBoundedLip_tent1D : IsBoundedLip tent1D :=
  ⟨(isLip_const 0).max ((isLip_const 1).sub isLip_id_real.abs), 1, zero_le_one, fun u ↦ by
    rw [abs_of_nonneg (tent1D_nonneg u)]; exact tent1D_le_one u⟩

private lemma sum_tent1D_le_one (s : Finset ℤ) (t : ℝ) :
    ∑ k ∈ s, tent1D (t - (k : ℝ)) ≤ 1 := by
  let m : ℤ := ⌊t⌋
  have hm_le : (m : ℝ) ≤ t := Int.floor_le t
  have ht_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
  have hsub : ∑ k ∈ s, tent1D (t - (k : ℝ)) ≤
      ∑ k ∈ ({m, m + 1} : Finset ℤ), tent1D (t - (k : ℝ)) := by
    have hsplit := Finset.sum_sdiff (s₁ := s ∩ {m, m + 1}) (s₂ := s)
      (f := fun k : ℤ ↦ tent1D (t - (k : ℝ))) Finset.inter_subset_left
    have hdiff : ∑ k ∈ s \ (s ∩ {m, m + 1}), tent1D (t - (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ tent1D_eq_zero_of_one_le ?_
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk
      have hnot : ¬ (k = m ∨ k = m + 1) := fun h ↦ hk.2 ⟨hk.1, h⟩
      rw [not_or] at hnot
      rcases lt_or_gt_of_ne hnot.1 with hkm | hkm
      · have hk1 : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hkm
        exact le_trans (by linarith) (le_abs_self _)
      · have hk2 : m + 2 ≤ k := by omega
        have hk2' : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk2
        exact le_trans (by linarith) (neg_le_abs _)
    have hle : ∑ k ∈ s ∩ {m, m + 1}, tent1D (t - (k : ℝ)) ≤
        ∑ k ∈ ({m, m + 1} : Finset ℤ), tent1D (t - (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ ↦ tent1D_nonneg _)
    linarith
  have hm_ne : m ≠ m + 1 := by omega
  rw [Finset.sum_pair hm_ne] at hsub
  have h1 : tent1D (t - (m : ℝ)) = 1 - (t - (m : ℝ)) := by
    simp only [tent1D, abs_of_nonneg (sub_nonneg.mpr hm_le)]
    exact max_eq_right (by linarith)
  have h2 : tent1D (t - ((m + 1 : ℤ) : ℝ)) = t - (m : ℝ) := by
    push_cast
    have hneg : t - ((m : ℝ) + 1) ≤ 0 := by linarith
    simp only [tent1D, abs_of_nonpos hneg]
    rw [show 1 - -(t - ((m : ℝ) + 1)) = t - (m : ℝ) by ring]
    exact max_eq_right (sub_nonneg.mpr hm_le)
  linarith

private lemma sum_tent1D_Icc_eq_one {A B : ℤ} {t : ℝ} (hAt : (A : ℝ) ≤ t) (htB : t ≤ (B : ℝ)) :
    ∑ k ∈ Finset.Icc A B, tent1D (t - (k : ℝ)) = 1 := by
  let m : ℤ := ⌊t⌋
  have hm_le : (m : ℝ) ≤ t := Int.floor_le t
  have ht_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
  have hAm : A ≤ m := Int.le_floor.mpr hAt
  rcases eq_or_lt_of_le htB with rfl | hltB
  · rw [Finset.sum_eq_single B]
    · simp [tent1D]
    · intro k _ hkB
      refine tent1D_eq_zero_of_one_le ?_
      rcases lt_or_gt_of_ne hkB with hklt | hkgt
      · have : (k : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
        exact le_trans (by linarith) (le_abs_self _)
      · have : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkgt
        exact le_trans (by linarith) (neg_le_abs _)
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by exact_mod_cast hAt, le_rfl⟩) hnot
  · have hm1B : m + 1 ≤ B := by
      have hmB : m < B := by
        by_contra hge; push Not at hge
        have : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        linarith
      omega
    have hsub : ({m, m + 1} : Finset ℤ) ⊆ Finset.Icc A B := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · have hm_ne : m ≠ m + 1 := by omega
      rw [Finset.sum_pair hm_ne]
      have h1 : tent1D (t - (m : ℝ)) = 1 - (t - (m : ℝ)) := by
        simp only [tent1D, abs_of_nonneg (sub_nonneg.mpr hm_le)]
        exact max_eq_right (by linarith)
      have h2 : tent1D (t - ((m + 1 : ℤ) : ℝ)) = t - (m : ℝ) := by
        push_cast
        have hneg : t - ((m : ℝ) + 1) ≤ 0 := by linarith
        simp only [tent1D, abs_of_nonpos hneg]
        rw [show 1 - -(t - ((m : ℝ) + 1)) = t - (m : ℝ) by ring]
        exact max_eq_right (sub_nonneg.mpr hm_le)
      linarith
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine tent1D_eq_zero_of_one_le ?_
      rcases lt_or_gt_of_ne hk.1 with hkm | hkm
      · have hk1 : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hkm
        exact le_trans (by linarith) (le_abs_self _)
      · have hk2 : m + 2 ≤ k := by omega
        have hk2' : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk2
        exact le_trans (by linarith) (neg_le_abs _)

/-- Coordinate projection $x \mapsto x_i$ on `Fin d → ℝ` is $1$-Lipschitz. -/
lemma isLip_coordFun {d : ℕ} (i : Fin d) : IsLip (fun x : Fin d → ℝ ↦ x i) :=
  ⟨1, zero_le_one, fun x y ↦ by rw [one_mul, ← Real.dist_eq]; exact dist_le_pi_dist x y i⟩

/-- Coordinate projection $x \mapsto x_i$ on `Fin d → ℝ` has Lipschitz constant at most $1$. -/
lemma lipConst_coordFun_le {d : ℕ} (i : Fin d) : lipConst (fun x : Fin d → ℝ ↦ x i) ≤ 1 :=
  lipConst_le zero_le_one fun x y ↦ by rw [one_mul, ← Real.dist_eq]; exact dist_le_pi_dist x y i

/-- Compactly supported $C^1$ functions on `Fin d → ℝ` are bounded and Lipschitz. -/
lemma isBoundedLip_of_contDiff_hasCompactSupport {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) : IsBoundedLip g := by
  obtain ⟨C, hLip, hBdd⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport hg hgc
    (α := 1) le_rfl
  have hLip' : LipschitzWith C g := by simpa using hLip
  refine ⟨⟨C, C.coe_nonneg, fun x y ↦ ?_⟩, C, C.coe_nonneg, fun x ↦ ?_⟩
  · simpa [Real.dist_eq] using hLip'.dist_le_mul x y
  · simpa [Real.norm_eq_abs] using hBdd x

/-- Each coordinate partial derivative of a compactly supported $C^2$ function on `Fin d → ℝ` is
bounded and Lipschitz. -/
lemma isBoundedLip_partial_of_contDiff_hasCompactSupport {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (i : Fin d) :
    IsBoundedLip (fun x : Fin d → ℝ ↦ fderiv ℝ g x (Pi.single i 1)) :=
  isBoundedLip_of_contDiff_hasCompactSupport
    ((hg.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
    (hgc.fderiv_apply ℝ (Pi.single i 1))

private lemma isBoundedLip_finset_prod {α E : Type*} [PseudoMetricSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, IsBoundedLip (f a)) :
    IsBoundedLip (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedLip_const 1
  | @insert a s ha ih =>
    have ha_lip := hf a (Finset.mem_insert_self a s)
    have hs_lip := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.prod_insert ha] using ha_lip.mul hs_lip

private lemma isBoundedLip_finset_sum {α E : Type*} [PseudoMetricSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, IsBoundedLip (f a)) :
    IsBoundedLip (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedLip_const 0
  | @insert a s ha ih =>
    have ha_lip := hf a (Finset.mem_insert_self a s)
    have hs_lip := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert ha] using ha_lip.add hs_lip

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    exact ha'.add hs'

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha'
      (integrable_finset_sum_fun s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma isLip_finset_sum {α E : Type*} [PseudoMetricSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, IsLip (f a)) :
    IsLip (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLip_const 0
  | @insert a s ha ih =>
    have ha_lip := hf a (Finset.mem_insert_self a s)
    have hs_lip := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert ha] using ha_lip.add hs_lip

private noncomputable def clampBox {d : ℕ} (c : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (c i - r) (min (c i + r) (x i))

private lemma clampBox_eq_self {d : ℕ} {c x : Fin d → ℝ} {r : ℝ}
    (hx : x ∈ Metric.closedBall c r) : clampBox c r x = x := by
  ext i
  have hi : |x i - c i| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x c i).trans (Metric.mem_closedBall.mp hx)
  rw [abs_le] at hi
  simp only [clampBox]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma clampBox_mem_closedBall {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : Fin d → ℝ) : clampBox c r x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq]
  simp only [clampBox]
  rcases le_total (c i + r) (x i) with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_le]; constructor <;> linarith
  · rw [min_eq_right h1]
    rcases le_total (c i - r) (x i) with h2 | h2
    · rw [max_eq_right h2, abs_le]; constructor <;> linarith
    · rw [max_eq_left h2, abs_le]; constructor <;> linarith

private lemma dist_clampBox_le {d : ℕ} (c : Fin d → ℝ) (r : ℝ)
    (x y : Fin d → ℝ) : dist (clampBox c r x) (clampBox c r y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq]
  simp only [clampBox]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y i

private lemma map_finset_sum_right {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ι : Type*} (S : MetricCurrent1 E) {f : E → ℝ} (hf : IsBoundedLip f)
    (s : Finset ι) (π : ι → E → ℝ) (hπ : ∀ i, IsLip (π i))
    (hsum : IsLip (fun x ↦ ∑ i ∈ s, π i x)) :
    S ⟨f, hf, fun x ↦ ∑ i ∈ s, π i x, hsum⟩ = ∑ i ∈ s, S ⟨f, hf, π i, hπ i⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⟨f, hf, fun x ↦ ∑ i ∈ (∅ : Finset ι), π i x, hsum⟩ : MetricForm1 E) =
        ⟨f, hf, 0, isLip_zero⟩ from MetricForm1.ext rfl (funext fun _ ↦ by simp),
      S.map_zero_right hf, Finset.sum_empty]
  | @insert a s ha ih =>
    have hsum_s : IsLip (fun x ↦ ∑ i ∈ s, π i x) := by
      rw [show (fun x ↦ ∑ i ∈ s, π i x) = fun x ↦ (∑ i ∈ insert a s, π i x) - π a x from
        funext fun x ↦ by rw [Finset.sum_insert ha]; ring]
      exact hsum.sub (hπ a)
    rw [show (⟨f, hf, fun x ↦ ∑ i ∈ insert a s, π i x, hsum⟩ : MetricForm1 E) =
        ⟨f, hf, fun x ↦ π a x + ∑ i ∈ s, π i x, (hπ a).add hsum_s⟩ from
        MetricForm1.ext rfl (funext fun x ↦ Finset.sum_insert ha),
      S.map_add_right f hf _ _ (hπ a) hsum_s, ih hsum_s, Finset.sum_insert ha]

private lemma clm_apply_eq_sum_pi {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    L v = ∑ i : Fin d, L (Pi.single i 1) * v i := by
  conv_lhs => rw [show v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma finset_prod_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
      (h1 a (Finset.mem_insert_self a s))).trans
      (ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h1 b (Finset.mem_insert_of_mem hb)))

/-- Product tent function $\theta_{M, k}(x) = \prod_{i=1}^d \max(0, 1 - |M x_i - k_i|)$ at scale
$1 / M$ centered at $k / M \in \mathbb{R}^d$. -/
noncomputable def cubeTent {d : ℕ} (M : ℕ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, tent1D ((M : ℝ) * x i - (k i : ℝ))

lemma cubeTent_nonneg {d : ℕ} (M : ℕ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    0 ≤ cubeTent M k x :=
  Finset.prod_nonneg fun _ _ ↦ tent1D_nonneg _

lemma cubeTent_le_one {d : ℕ} (M : ℕ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    cubeTent M k x ≤ 1 :=
  finset_prod_le_one Finset.univ _ (fun _ _ ↦ tent1D_nonneg _) fun _ _ ↦ tent1D_le_one _

/-- Every cubical tent function `cubeTent M k` is bounded and Lipschitz. -/
theorem isBoundedLip_cubeTent {d : ℕ} (M : ℕ) (k : Fin d → ℤ) :
    IsBoundedLip (cubeTent M k) :=
  isBoundedLip_finset_prod Finset.univ _ fun i _ ↦
    ⟨isLip_comp_real isBoundedLip_tent1D.isLip
      (((isLip_coordFun i).smul (M : ℝ)).sub (isLip_const _)),
     1, zero_le_one, fun _ ↦ by
       rw [abs_of_nonneg (tent1D_nonneg _)]; exact tent1D_le_one _⟩

/-- Whenever `cubeTent M k x ≠ 0` ($M > 0$), $x$ lies within $\|\cdot\|_\infty$-distance $1 / M$ of
$k / M$. -/
theorem cubeTent_mem_closedBall {d : ℕ} {M : ℕ} (hM : 0 < M) (k : Fin d → ℤ)
    {x : Fin d → ℝ} (hne : cubeTent M k x ≠ 0) :
    x ∈ Metric.closedBall (fun i : Fin d ↦ (k i : ℝ) / (M : ℝ)) (1 / (M : ℝ)) := by
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Metric.mem_closedBall, dist_pi_le_iff (one_div_pos.mpr hM_r).le]
  intro i
  have hti : tent1D ((M : ℝ) * x i - (k i : ℝ)) ≠ 0 :=
    fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have habs := abs_le_one_of_tent1D_ne_zero hti
  rw [Real.dist_eq,
    show x i - (k i : ℝ) / (M : ℝ) = ((M : ℝ) * x i - (k i : ℝ)) / (M : ℝ) by
      field_simp [hM_r.ne'],
    abs_div, abs_of_pos hM_r, div_le_div_iff_of_pos_right hM_r]
  exact habs

/-- For $M > 0$, `cubeTent M k` has compact support in `Fin d → ℝ`. -/
theorem hasCompactSupport_cubeTent {d : ℕ} {M : ℕ} (hM : 0 < M) (k : Fin d → ℤ) :
    HasCompactSupport (cubeTent M k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (fun i : Fin d ↦ (k i : ℝ) / (M : ℝ)) (1 / (M : ℝ))) ?_
  intro x hx
  exact cubeTent_mem_closedBall hM k hx

/-- Sub-unity bound for cubical tent sums over any product index box. -/
theorem sum_cubeTent_le_one {d : ℕ} (M : ℕ) (I_box : Finset ℤ) (x : Fin d → ℝ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ I_box), cubeTent M k x ≤ 1 := by
  rw [show ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ I_box), cubeTent M k x =
      ∏ i : Fin d, ∑ m ∈ I_box, tent1D ((M : ℝ) * x i - (m : ℝ))
    from (Finset.prod_univ_sum (fun _ : Fin d ↦ I_box)
      (fun i m ↦ tent1D ((M : ℝ) * x i - (m : ℝ)))).symm]
  exact finset_prod_le_one Finset.univ _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tent1D_nonneg _)
    fun i _ ↦ sum_tent1D_le_one I_box ((M : ℝ) * x i)

/-- Exact partition of unity on `closedBall 0 R` for `cubeTent M` over `[-MR - 1, MR + 1]^d`. -/
theorem sum_cubeTent_eq_one {d : ℕ} (M R : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (R : ℝ)) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1)),
      cubeTent M k x = 1 := by
  rw [show ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦
        Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1)), cubeTent M k x =
      ∏ i : Fin d, ∑ m ∈ Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1),
        tent1D ((M : ℝ) * x i - (m : ℝ))
    from (Finset.prod_univ_sum
      (fun _ : Fin d ↦ Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1))
      (fun i m ↦ tent1D ((M : ℝ) * x i - (m : ℝ)))).symm]
  refine Finset.prod_eq_one fun i _ ↦ sum_tent1D_Icc_eq_one ?_ ?_
  · have hi : |x i| ≤ R := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x 0 i).trans (Metric.mem_closedBall.mp hx)
    push_cast; nlinarith [abs_le.mp hi]
  · have hi : |x i| ≤ R := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x 0 i).trans (Metric.mem_closedBall.mp hx)
    push_cast; nlinarith [abs_le.mp hi]

private lemma eval_affine_eq_sum_coord {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {fk : (Fin d → ℝ) → ℝ} (hfk : IsBoundedLip fk) (c : Fin d → ℝ)
    (L : (Fin d → ℝ) →L[ℝ] ℝ) (c₀ : ℝ)
    (haff : IsLip (fun y : Fin d → ℝ ↦ c₀ + L (y - c))) :
    S ⟨fk, hfk, fun y ↦ c₀ + L (y - c), haff⟩ =
      ∑ i : Fin d, S ⟨fun x ↦ fk x * L (Pi.single i 1),
        hfk.mul (isBoundedLip_const _), fun x ↦ x i, isLip_coordFun i⟩ := by
  let term : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦ L (Pi.single i 1) * (y i - c i)
  have hterm_lip : ∀ i : Fin d, IsLip (term i) :=
    fun i ↦ ((isLip_coordFun i).sub (isLip_const _)).smul _
  have hsum_lip : IsLip (fun y ↦ ∑ i : Fin d, term i y) :=
    isLip_finset_sum Finset.univ term fun i _ ↦ hterm_lip i
  have h1 : S ⟨fk, hfk, fun y ↦ c₀ + L (y - c), haff⟩ =
      S ⟨fk, hfk, fun y ↦ ∑ i : Fin d, term i y, hsum_lip⟩ := by
    have heq : (⟨fk, hfk, fun y ↦ c₀ + L (y - c), haff⟩ : MetricForm1 (Fin d → ℝ)) =
        ⟨fk, hfk, fun y ↦ c₀ + ∑ i : Fin d, term i y, (isLip_const _).add hsum_lip⟩ :=
      MetricForm1.ext rfl (funext fun y ↦ by dsimp only [term]; rw [clm_apply_eq_sum_pi]; rfl)
    rw [heq, S.map_add_right fk hfk _ _ (isLip_const _) hsum_lip, S.map_const_right hfk, zero_add]
  rw [h1, map_finset_sum_right S hfk Finset.univ term hterm_lip hsum_lip]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : S ⟨fk, hfk, term i, hterm_lip i⟩ =
      L (Pi.single i 1) *
        S ⟨fk, hfk, fun y ↦ y i - c i, (isLip_coordFun i).sub (isLip_const _)⟩ :=
    S.map_smul_right _ ⟨fk, hfk, fun y ↦ y i - c i, (isLip_coordFun i).sub (isLip_const _)⟩
  have h3 : S ⟨fk, hfk, fun y ↦ y i - c i, (isLip_coordFun i).sub (isLip_const _)⟩ =
      S ⟨fk, hfk, fun y ↦ y i, isLip_coordFun i⟩ := by
    have heq : (⟨fk, hfk, fun y ↦ y i - c i,
        (isLip_coordFun i).sub (isLip_const _)⟩ : MetricForm1 (Fin d → ℝ)) =
        ⟨fk, hfk, fun y ↦ y i + (-c i), (isLip_coordFun i).add (isLip_const _)⟩ :=
      MetricForm1.ext rfl (funext fun y ↦ sub_eq_add_neg _ _)
    rw [heq, S.map_add_right fk hfk _ _ (isLip_coordFun i) (isLip_const _),
      S.map_const_right hfk, add_zero]
  rw [h2, h3, ← S.map_smul_left]
  exact congrArg S (MetricForm1.ext (funext fun _ ↦ mul_comm _ _) rfl)

private lemma abs_eval_sub_affine_le {d : ℕ} (S : MetricCurrent1 (Fin d → ℝ))
    {μ : Measure (Fin d → ℝ)} (hμ : IsMassDominatingMeasure1 S μ)
    {fk : (Fin d → ℝ) → ℝ} (hfk : IsBoundedLip fk)
    {g : (Fin d → ℝ) → ℝ} (hg_diff : Differentiable ℝ g) (hg_lip : IsLip g)
    {C₂ : ℝ≥0} (hdg_lip : LipschitzWith C₂ (fderiv ℝ g))
    (c : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ x, fk x ≠ 0 → x ∈ Metric.closedBall c δ)
    (haff : IsLip (fun y : Fin d → ℝ ↦ g c + fderiv ℝ g c (y - c))) :
    |S ⟨fk, hfk, g, hg_lip⟩ - S ⟨fk, hfk, fun y ↦ g c + fderiv ℝ g c (y - c), haff⟩| ≤
      ((C₂ : ℝ) * δ) * ∫ x, |fk x| ∂μ := by
  let lin : (Fin d → ℝ) → ℝ := fun y ↦ g c + fderiv ℝ g c (y - c)
  let rem : (Fin d → ℝ) → ℝ := fun y ↦ g y - lin y
  let remClamp : (Fin d → ℝ) → ℝ := rem ∘ clampBox c δ
  have hrem_ball : ∀ x ∈ Metric.closedBall c δ, ∀ y ∈ Metric.closedBall c δ,
      |rem y - rem x| ≤ ((C₂ : ℝ) * δ) * dist y x := fun x hx y hy ↦ by
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (s := Metric.closedBall c δ) (C := (C₂ : ℝ) * δ) (φ := fderiv ℝ g c)
      (fun z _ ↦ hg_diff z)
      (fun z hz ↦ by
        simpa [dist_eq_norm] using (hdg_lip.dist_le_mul z c).trans
          (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) C₂.coe_nonneg))
      (convex_closedBall c δ) hx hy
    have heq : g y - g x - (fderiv ℝ g c) (y - x) = rem y - rem x := by
      dsimp only [rem, lin]
      rw [show y - x = (y - c) - (x - c) by abel, map_sub]
      ring
    rwa [heq, Real.norm_eq_abs, ← dist_eq_norm] at hconv
  have hbound : ∀ x y : Fin d → ℝ, |remClamp x - remClamp y| ≤ ((C₂ : ℝ) * δ) * dist x y :=
    fun x y ↦ (hrem_ball _ (clampBox_mem_closedBall c hδ.le y)
        _ (clampBox_mem_closedBall c hδ.le x)).trans
        (mul_le_mul_of_nonneg_left (dist_clampBox_le c δ x y) (by positivity))
  have hrc_lip : IsLip remClamp := ⟨(C₂ : ℝ) * δ, by positivity, hbound⟩
  have hrc_le : lipConst remClamp ≤ (C₂ : ℝ) * δ := lipConst_le (by positivity) hbound
  have hloc : S ⟨fk, hfk, fun y ↦ rem y - remClamp y, (hg_lip.sub haff).sub hrc_lip⟩ = 0 :=
    S.locality _ 0 fun x hx ↦ by
      simp [remClamp, clampBox_eq_self (hsupp x hx)]
  have h1 : S ⟨fk, hfk, g, hg_lip⟩ =
      S ⟨fk, hfk, rem, hg_lip.sub haff⟩ + S ⟨fk, hfk, lin, haff⟩ := by
    rw [← S.map_add_right fk hfk rem lin (hg_lip.sub haff) haff]
    exact congrArg S (MetricForm1.ext rfl (funext fun y ↦ by dsimp only [rem]; ring))
  have h2 : S ⟨fk, hfk, rem, hg_lip.sub haff⟩ = S ⟨fk, hfk, remClamp, hrc_lip⟩ := by
    have heq := S.map_add_right fk hfk (fun y ↦ rem y - remClamp y) remClamp
      ((hg_lip.sub haff).sub hrc_lip) hrc_lip
    rw [hloc, zero_add] at heq
    have hform : (⟨fk, hfk, rem, hg_lip.sub haff⟩ : MetricForm1 (Fin d → ℝ)) =
        ⟨fk, hfk, fun y ↦ rem y - remClamp y + remClamp y,
          ((hg_lip.sub haff).sub hrc_lip).add hrc_lip⟩ :=
      MetricForm1.ext rfl (funext fun y ↦ by dsimp only; ring)
    exact (congrArg S hform).trans heq
  rw [show S ⟨fk, hfk, g, hg_lip⟩ - S ⟨fk, hfk, lin, haff⟩ = S ⟨fk, hfk, remClamp, hrc_lip⟩
    by linarith]
  exact (hμ.2 _).trans (mul_le_mul_of_nonneg_right hrc_le (integral_nonneg fun _ ↦ abs_nonneg _))

/-- **Chain rule on $(\mathbb{R}^d, \|\cdot\|_\infty)$ for compactly supported $C^2$ functions**:
for every $1$-current $S \in \mathcal{M}_1(\mathrm{Fin}\,d \to \mathbb{R})$, $F \in
\mathrm{Lip}_b(\mathrm{Fin}\,d \to \mathbb{R})$, and compactly supported $g \in
C_c^2(\mathrm{Fin}\,d \to \mathbb{R})$,
$$S(F, g) = \sum_{i \in \mathrm{Fin}\,d} S(F \cdot \partial_i g, x_i).$$ -/
theorem MetricCurrent1.eval_contDiff_eq_sum_coord {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {F : (Fin d → ℝ) → ℝ} (hF : IsBoundedLip F)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    S ⟨F, hF, g, (isBoundedLip_of_contDiff_hasCompactSupport (hg.of_le one_le_two) hgc).isLip⟩ =
      ∑ i : Fin d, S ⟨fun x ↦ F x * fderiv ℝ g x (Pi.single i 1),
        hF.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i),
        fun x ↦ x i, isLip_coordFun i⟩ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact S.locality _ (g 0) fun x _ ↦ congrArg g (Subsingleton.elim x 0)
  obtain ⟨μ, hμ⟩ := S.exists_massDominatingMeasure
  have := hμ.1
  have hg_bl := isBoundedLip_of_contDiff_hasCompactSupport (hg.of_le one_le_two) hgc
  have hg_diff : Differentiable ℝ g := (hg.of_le one_le_two).differentiable one_ne_zero
  obtain ⟨C₂, hC₂_hol, _⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hg.fderiv_right (m := 1) (by norm_num)) (hgc.fderiv ℝ) (α := 1) le_rfl
  have hdg_lip : LipschitzWith C₂ (fderiv ℝ g) := by simpa using hC₂_hol
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (max R₀ 1)
  have hsupp_ball : tsupport g ⊆ Metric.closedBall 0 (R : ℝ) :=
    hR₀.trans (Metric.closedBall_subset_closedBall ((le_max_left R₀ 1).trans hR_gt.le))
  have hg_zero_out : ∀ x : Fin d → ℝ, x ∉ Metric.closedBall 0 (R : ℝ) → g x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsupp_ball hmem))
  have hdg_zero_out : ∀ x : Fin d → ℝ, x ∉ Metric.closedBall 0 (R : ℝ) → fderiv ℝ g x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport
      (fun hmem ↦ hx (hsupp_ball ((tsupport_fderiv_subset ℝ) hmem)))
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  have hμ_nn : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hF_nn : 0 ≤ supNorm F := supNorm_nonneg F
  let B_err : ℝ := ((C₂ : ℝ) + 1) * ((d : ℝ) + 1) * (supNorm F + 1) * (μ.real univ + 1)
  have hB_pos : 0 < B_err := by have := C₂.coe_nonneg; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (B_err / ε)
  have hM_pos : 0 < M := Nat.cast_pos.mp ((div_nonneg hB_pos.le hε.le).trans_lt hM_gt)
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hδ_pos : 0 < 1 / (M : ℝ) := one_div_pos.mpr hM_r
  let G_idx : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(M * R : ℤ) - 1) ((M * R : ℤ) + 1)
  let sumTheta : (Fin d → ℝ) → ℝ := fun x ↦ ∑ k ∈ G_idx, cubeTent M k x
  have hsumTheta_bl : IsBoundedLip sumTheta :=
    isBoundedLip_finset_sum G_idx _ fun k _ ↦ isBoundedLip_cubeTent M k
  have hLHS : S ⟨F, hF, g, hg_bl.isLip⟩ =
      ∑ k ∈ G_idx, S ⟨fun x ↦ F x * cubeTent M k x,
        hF.mul (isBoundedLip_cubeTent M k), g, hg_bl.isLip⟩ := by
    have hrem : S ⟨fun x ↦ F x * (1 - sumTheta x),
        hF.mul ((isBoundedLip_const 1).sub hsumTheta_bl), g, hg_bl.isLip⟩ = 0 :=
      S.locality _ 0 fun x hx ↦ hg_zero_out x fun hx_ball ↦ by
        have h1 : sumTheta x = 1 := sum_cubeTent_eq_one M R hx_ball
        exact hx (by dsimp only; rw [h1, sub_self, mul_zero])
    have heq := S.map_add_left (fun x ↦ F x * sumTheta x) (fun x ↦ F x * (1 - sumTheta x))
      (hF.mul hsumTheta_bl) (hF.mul ((isBoundedLip_const 1).sub hsumTheta_bl)) g hg_bl.isLip
    rw [hrem, add_zero] at heq
    have hform1 : (⟨F, hF, g, hg_bl.isLip⟩ : MetricForm1 (Fin d → ℝ)) =
        ⟨fun x ↦ F x * sumTheta x + F x * (1 - sumTheta x),
          (hF.mul hsumTheta_bl).add (hF.mul ((isBoundedLip_const 1).sub hsumTheta_bl)),
          g, hg_bl.isLip⟩ :=
      MetricForm1.ext (funext fun x ↦ by dsimp only; ring) rfl
    have hsplit : S ⟨F, hF, g, hg_bl.isLip⟩ =
        S ⟨fun x ↦ F x * sumTheta x, hF.mul hsumTheta_bl, g, hg_bl.isLip⟩ :=
      (congrArg S hform1).trans heq
    have hsum_Fθ : IsBoundedLip (fun x ↦ ∑ k ∈ G_idx, F x * cubeTent M k x) :=
      isBoundedLip_finset_sum G_idx _ fun k _ ↦ hF.mul (isBoundedLip_cubeTent M k)
    have hform2 : (⟨fun x ↦ F x * sumTheta x, hF.mul hsumTheta_bl, g, hg_bl.isLip⟩ :
          MetricForm1 (Fin d → ℝ)) =
        ⟨fun x ↦ ∑ k ∈ G_idx, F x * cubeTent M k x, hsum_Fθ, g, hg_bl.isLip⟩ :=
      MetricForm1.ext (funext fun x ↦ by dsimp only [sumTheta]; exact Finset.mul_sum _ _ _) rfl
    rw [hsplit, hform2]
    exact S.map_finset_sum_left G_idx (fun k x ↦ F x * cubeTent M k x)
      (fun k ↦ hF.mul (isBoundedLip_cubeTent M k)) hg_bl.isLip hsum_Fθ
  let center : (Fin d → ℤ) → (Fin d → ℝ) := fun k i ↦ (k i : ℝ) / (M : ℝ)
  have haff_lip : ∀ k,
      IsLip (fun y : Fin d → ℝ ↦ g (center k) + fderiv ℝ g (center k) (y - center k)) := fun k ↦ by
    have heq : (fun y : Fin d → ℝ ↦ g (center k) + fderiv ℝ g (center k) (y - center k)) =
        fun y ↦ g (center k) +
          ∑ i : Fin d, fderiv ℝ g (center k) (Pi.single i 1) * (y i - center k i) :=
      funext fun y ↦ by rw [clm_apply_eq_sum_pi]; rfl
    rw [heq]
    exact (isLip_const _).add <| isLip_finset_sum Finset.univ _ fun i _ ↦
      ((isLip_coordFun i).sub (isLip_const _)).smul _
  have hsum_rem :
      |S ⟨F, hF, g, hg_bl.isLip⟩ -
        ∑ i : Fin d, ∑ k ∈ G_idx,
          S ⟨fun x ↦ F x * cubeTent M k x * fderiv ℝ g (center k) (Pi.single i 1),
            (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _),
            fun x ↦ x i, isLip_coordFun i⟩| ≤
      (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ := by
    rw [hLHS, Finset.sum_comm]
    simp_rw [← fun k ↦ eval_affine_eq_sum_coord S (hF.mul (isBoundedLip_cubeTent M k))
      (center k) (fderiv ℝ g (center k)) (g (center k)) (haff_lip k), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hint_k : ∀ k, Integrable (fun x ↦ |F x * cubeTent M k x|) μ :=
      fun k ↦ integrable_abs_of_isBoundedLip μ (hF.mul (isBoundedLip_cubeTent M k))
    calc ∑ k ∈ G_idx, _
        ≤ ∑ k ∈ G_idx, ((C₂ : ℝ) * (1 / (M : ℝ))) * ∫ x, |F x * cubeTent M k x| ∂μ :=
          Finset.sum_le_sum fun k _ ↦ abs_eval_sub_affine_le S hμ
            (hF.mul (isBoundedLip_cubeTent M k)) hg_diff hg_bl.isLip hdg_lip (center k) hδ_pos
            (fun x hx ↦ cubeTent_mem_closedBall hM_pos k fun h0 ↦ hx (by simp [h0])) (haff_lip k)
      _ = ((C₂ : ℝ) * (1 / (M : ℝ))) * ∫ x, ∑ k ∈ G_idx, |F x * cubeTent M k x| ∂μ := by
          rw [← Finset.mul_sum, ← integral_finset_sum_fun G_idx fun k _ ↦ hint_k k]
      _ ≤ ((C₂ : ℝ) * (1 / (M : ℝ))) * ∫ _ : Fin d → ℝ, supNorm F ∂μ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finset_sum_fun G_idx fun k _ ↦ hint_k k)
              (integrable_const _) fun x ↦ ?_) (by positivity)
          dsimp only
          have heq : ∑ k ∈ G_idx, |F x * cubeTent M k x| = |F x| * sumTheta x := by
            simp_rw [abs_mul, abs_of_nonneg (cubeTent_nonneg M _ x), ← Finset.mul_sum]; rfl
          rw [heq]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (sum_cubeTent_le_one M _ x)).trans (hF.abs_le_supNorm x)
      _ = (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ := by
          rw [integral_const, smul_eq_mul]; ring
  have hRHS_diff : ∀ i : Fin d,
      |∑ k ∈ G_idx, S ⟨fun x ↦ F x * cubeTent M k x * fderiv ℝ g (center k) (Pi.single i 1),
          (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _),
          fun x ↦ x i, isLip_coordFun i⟩ -
        S ⟨fun x ↦ F x * fderiv ℝ g x (Pi.single i 1),
          hF.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i),
          fun x ↦ x i, isLip_coordFun i⟩| ≤
      (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ := fun i ↦ by
    let hgi_bl := isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i
    let sumFun : (Fin d → ℝ) → ℝ :=
      fun x ↦ ∑ k ∈ G_idx, F x * cubeTent M k x * fderiv ℝ g (center k) (Pi.single i 1)
    have hsumFun_bl : IsBoundedLip sumFun := isBoundedLip_finset_sum G_idx _ fun k _ ↦
      (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _)
    rw [← S.map_finset_sum_left G_idx _
      (fun k ↦ (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _))
      (isLip_coordFun i) hsumFun_bl,
      ← S.map_sub_left hsumFun_bl (hF.mul hgi_bl) (isLip_coordFun i)]
    have hpt : ∀ x : Fin d → ℝ,
        |sumFun x - F x * fderiv ℝ g x (Pi.single i 1)| ≤
          (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F := fun x ↦ by
      have hsplit_pt : F x * fderiv ℝ g x (Pi.single i 1) =
          F x * sumTheta x * fderiv ℝ g x (Pi.single i 1) := by
        by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (R : ℝ)
        · have h1 : sumTheta x = 1 := sum_cubeTent_eq_one M R hx; rw [h1, mul_one]
        · rw [hdg_zero_out x hx]; simp
      rw [hsplit_pt, show sumFun x - F x * sumTheta x * fderiv ℝ g x (Pi.single i 1) =
          ∑ k ∈ G_idx, F x * cubeTent M k x *
            (fderiv ℝ g (center k) (Pi.single i 1) - fderiv ℝ g x (Pi.single i 1)) by
        dsimp only [sumFun, sumTheta]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ G_idx, _
          ≤ ∑ k ∈ G_idx, supNorm F * cubeTent M k x * ((C₂ : ℝ) * (1 / (M : ℝ))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hθ0 : cubeTent M k x = 0
            · simp [hθ0]
            · have hx_ball := cubeTent_mem_closedBall hM_pos k hθ0
              have hd_op : |fderiv ℝ g (center k) (Pi.single i 1) -
                  fderiv ℝ g x (Pi.single i 1)| ≤ (C₂ : ℝ) * (1 / (M : ℝ)) := by
                let ei : Fin d → ℝ := Pi.single i (1 : ℝ)
                rw [show fderiv ℝ g (center k) ei - fderiv ℝ g x ei =
                  (fderiv ℝ g (center k) - fderiv ℝ g x) ei from rfl, ← Real.norm_eq_abs]
                refine (ContinuousLinearMap.le_opNorm _ ei).trans ?_
                have hnorm1 : ‖ei‖ ≤ 1 := by
                  rw [pi_norm_le_iff_of_nonneg zero_le_one]
                  intro j; by_cases hj : j = i <;> simp [ei, hj]
                calc ‖fderiv ℝ g (center k) - fderiv ℝ g x‖ * ‖ei‖
                    ≤ ‖fderiv ℝ g (center k) - fderiv ℝ g x‖ * 1 :=
                      mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
                  _ = dist (fderiv ℝ g (center k)) (fderiv ℝ g x) := by rw [mul_one, dist_eq_norm]
                  _ ≤ (C₂ : ℝ) * dist (center k) x := hdg_lip.dist_le_mul _ _
                  _ ≤ (C₂ : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left
                      (by rw [dist_comm]; exact Metric.mem_closedBall.mp hx_ball) C₂.coe_nonneg
              rw [abs_mul, abs_mul, abs_of_nonneg (cubeTent_nonneg M k x)]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (hF.abs_le_supNorm x) (cubeTent_nonneg M k x))
                hd_op (abs_nonneg _) (mul_nonneg hF_nn (cubeTent_nonneg M k x))
        _ = supNorm F * ((C₂ : ℝ) * (1 / (M : ℝ))) * sumTheta x := by
            dsimp only [sumTheta]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F := by
            have hle1 : sumTheta x ≤ 1 := sum_cubeTent_le_one M _ x
            have hnn : 0 ≤ supNorm F * ((C₂ : ℝ) * (1 / (M : ℝ))) :=
              mul_nonneg hF_nn (by positivity)
            exact (mul_le_of_le_one_right hnn hle1).trans_eq (by ring)
    calc |S ⟨fun x ↦ sumFun x - F x * fderiv ℝ g x (Pi.single i 1),
            hsumFun_bl.sub (hF.mul hgi_bl), fun x ↦ x i, isLip_coordFun i⟩|
        ≤ lipConst (fun x : Fin d → ℝ ↦ x i) *
            ∫ x, |sumFun x - F x * fderiv ℝ g x (Pi.single i 1)| ∂μ := hμ.2 _
      _ ≤ 1 * ∫ _ : Fin d → ℝ, (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F ∂μ :=
          mul_le_mul (lipConst_coordFun_le i)
            (integral_mono (integrable_abs_of_isBoundedLip μ (hsumFun_bl.sub (hF.mul hgi_bl)))
              (integrable_const _) hpt)
            (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
      _ = (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ := by
          rw [one_mul, integral_const, smul_eq_mul]; ring
  have hRHS_sum :
      |∑ i : Fin d, ∑ k ∈ G_idx,
          S ⟨fun x ↦ F x * cubeTent M k x * fderiv ℝ g (center k) (Pi.single i 1),
            (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _),
            fun x ↦ x i, isLip_coordFun i⟩ -
        ∑ i : Fin d, S ⟨fun x ↦ F x * fderiv ℝ g x (Pi.single i 1),
          hF.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i),
          fun x ↦ x i, isLip_coordFun i⟩| ≤
      (d : ℝ) * ((C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hRHS_diff i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  set A := S ⟨F, hF, g, hg_bl.isLip⟩
  set B := ∑ i : Fin d, ∑ k ∈ G_idx,
    S ⟨fun x ↦ F x * cubeTent M k x * fderiv ℝ g (center k) (Pi.single i 1),
      (hF.mul (isBoundedLip_cubeTent M k)).mul (isBoundedLip_const _),
      fun x ↦ x i, isLip_coordFun i⟩
  set C := ∑ i : Fin d, S ⟨fun x ↦ F x * fderiv ℝ g x (Pi.single i 1),
    hF.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i),
    fun x ↦ x i, isLip_coordFun i⟩
  have htri : |A - C| ≤ |A - B| + |B - C| := by
    rw [show A - C = (A - B) + (B - C) by ring]; exact abs_add_le _ _
  have hle_B : |A - B| + |B - C| ≤ B_err * (1 / (M : ℝ)) := by
    have h1 : (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ +
        (d : ℝ) * ((C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ) ≤
        B_err * (1 / (M : ℝ)) := by
      rw [show (C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ +
          (d : ℝ) * ((C₂ : ℝ) * (1 / (M : ℝ)) * supNorm F * μ.real univ) =
          ((C₂ : ℝ) * ((d : ℝ) + 1) * supNorm F * μ.real univ) * (1 / (M : ℝ)) by ring]
      refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
      dsimp only [B_err]
      have hC0 : (0 : ℝ) ≤ C₂ := C₂.coe_nonneg
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      refine mul_le_mul ?_ (by linarith) hμ_nn (by positivity)
      refine mul_le_mul ?_ (by linarith) hF_nn (by positivity)
      exact mul_le_mul (by linarith) le_rfl (by positivity) (by positivity)
    linarith
  have hlt_ε : B_err * (1 / (M : ℝ)) < ε := by
    rw [mul_one_div, div_lt_iff₀ hM_r]
    linarith [(div_lt_iff₀ hε).mp hM_gt]
  exact htri.trans (hle_B.trans hlt_ε.le)

end ChainRuleFin

end

end PaperLib.MeasureTheory
