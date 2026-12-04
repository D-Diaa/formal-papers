module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Holder.Iterated

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.Criteria

/-!
# Weighted Asymptotically Conical Hölder Banach Spaces and Elliptic Perturbation Theory

On an asymptotically conical (AC) Riemannian manifold $(M, g)$ of real dimension $m$ with radial
distance $r(p) = d(o, p)$ from a fixed basepoint $o \in M$, the Bando–Kobayashi weighted Hölder
spaces $C^{k,\alpha}_\delta(M)$ are defined by
$$\|u\|_{C^{k,\alpha}_\delta} := \sup_{p \in M} (r(p)^2 + 1)^{\delta/2} \|u\|_{C^{k,\alpha}(B_p)}$$
across uniformly bounded harmonic unit-ball charts $B_p \subset \mathbb{R}^m$ centered at each
$p \in M$.

This module provides canonical, domain-agnostic theory for weighted AC Hölder
spaces, weighted fourth-order Fredholm perturbations, and Banach fixed-point existence on
weighted balls:

1. **Asymptotically conical weight factor and chart-indexed weighted Hölder Banach space**:
   - `TauCeti.PDE.acWeight r δ = (r ^ 2 + 1) ^ (δ / 2)`: strict positivity, monotonicity in
     $\delta$, multiplicativity `acWeight r (δ₁ + δ₂) = acWeight r δ₁ * acWeight r δ₂`,
     non-degeneracy `1 ≤ acWeight r δ` for $\delta \ge 0$, and evaluation at $\delta = 0, \pm 2$.
   - `TauCeti.PDE.ACWeightedHolderSpace m k α δ r F`: canonical Banach space of families of local
     `TauCeti.CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F` chart jets satisfying
     `∃ C, ∀ p, acWeight (r p) δ * ‖u p‖ ≤ C`, equipped with `NormedAddCommGroup`,
     `NormedSpace ℝ`, and `CompleteSpace` instances, exact norm characterization
     `norm_le_iff` / `norm_eq_iSup`, and continuous weight-inclusion maps
     `TauCeti.PDE.ACWeightedHolderSpace.weightInclusion` for $\delta_1 \le \delta_2$ with
     operator norm $\le 1$.
2. **Weighted Fredholm & Lichnerowicz-type perturbation framework (building on
   `TauCeti.Analysis.Fredholm.CompactPerturbation`)**:
   - `TauCeti.PDE.isFredholm_and_index_zero_of_equiv_add_compact`: if $P : X \simeqL[\mathbb{R}] Y$
     is a continuous linear isomorphism and $K$ is compact, then $P + K$ is Fredholm of index $0$.
   - `TauCeti.PDE.continuousLinearEquiv_of_injective_of_equiv_add_compact`: if in addition
     $P + K$ is injective, then $P + K$ is a Banach-space isomorphism (`ContinuousLinearEquiv`)
     with bounded inverse.
   - `TauCeti.PDE.continuousLinearEquiv_of_small_perturbation`: Neumann-series openness of
     invertibility — if $T_0 : X \simeqL[\mathbb{R}] Y$ and $\|T_0^{-1}\| \|R\| < 1$, then
     $T_0 + R$ is a `ContinuousLinearEquiv` with explicit inverse-norm bound
     $\|(T_0 + R)^{-1}\| \le \|T_0^{-1}\| / (1 - \|T_0^{-1}\| \|R\|)$.
3. **Nonlinear Banach-space contraction / Newton-Picard fixed-point theorem**:
   - `TauCeti.PDE.existsUnique_zero_of_linearization_contraction` and
     `TauCeti.PDE.existsUnique_zero_of_fderiv_bound`: given $\mathcal{S}(\phi) = s_0 + L(\phi) +
     Q(\phi)$ with $Q(0) = 0$, $L : X \simeqL[\mathbb{R}] Y$ satisfying $\|L^{-1}\| \le
     \hat{K}^{-1}$, $Q$ $(\hat{K}/2)$-Lipschitz on $\overline{B}(0, c_0)$ (e.g. from
     $\|DQ_\chi\| \le \hat{K}/2$), and $\|s_0\| \le c_0 \hat{K} / 2$, the Picard operator
     $\mathcal{N}(\phi) = -L^{-1}(s_0 + Q(\phi))$ is a $(1/2)$-contraction mapping
     $\overline{B}(0, c_0)$ into itself and yields a unique zero $\phi_\infty \in
     \overline{B}(0, c_0)$ of $\mathcal{S}$ with $\mathcal{N}^i(\phi) \to \phi_\infty$ for every
     $\phi \in \overline{B}(0, c_0)$.

## Main declarations

- `TauCeti.PDE.acWeight`, `TauCeti.PDE.acWeight_pos`, `TauCeti.PDE.acWeight_mono_weight`,
  `TauCeti.PDE.acWeight_add`, `TauCeti.PDE.one_le_acWeight`.
- `TauCeti.PDE.ACWeightedHolderSpace`, `TauCeti.PDE.ACWeightedHolderSpace.norm_le_iff`,
  `TauCeti.PDE.ACWeightedHolderSpace.weightInclusion`,
  `TauCeti.PDE.ACWeightedHolderSpace.norm_weightInclusion_le`,
  `TauCeti.PDE.ACWeightedHolderSpace.nontrivial_of_nonempty`.
- `TauCeti.PDE.isFredholm_and_index_zero_of_equiv_add_compact`,
  `TauCeti.PDE.continuousLinearEquiv_of_injective_of_equiv_add_compact`,
  `TauCeti.PDE.continuousLinearEquiv_of_small_perturbation`.
- `TauCeti.PDE.existsUnique_zero_of_linearization_contraction`,
  `TauCeti.PDE.existsUnique_zero_of_fderiv_bound`.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace TauCeti.PDE

section ACWeight

/-- **Asymptotically conical weight function** $(r^2 + 1)^{\delta / 2}$ for radial distance
$r \in \mathbb{R}$ and decay weight $\delta \in \mathbb{R}$. -/
def acWeight (r δ : ℝ) : ℝ := (r ^ 2 + 1) ^ (δ / 2)

/-- Definitional unfolding of `TauCeti.PDE.acWeight`. -/
theorem acWeight_def : acWeight = fun r δ ↦ (r ^ 2 + 1) ^ (δ / 2) := rfl

/-- Pointwise evaluation of `TauCeti.PDE.acWeight`. -/
theorem acWeight_apply (r δ : ℝ) : acWeight r δ = (r ^ 2 + 1) ^ (δ / 2) := rfl

/-- Strict positivity of `TauCeti.PDE.acWeight` for all $r, \delta \in \mathbb{R}$. -/
theorem acWeight_pos (r δ : ℝ) : 0 < acWeight r δ :=
  Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < r ^ 2 + 1) _

/-- Zero-weight normalization: `acWeight r 0 = 1`. -/
@[simp, grind =]
theorem acWeight_zero_weight (r : ℝ) : acWeight r 0 = 1 := by
  simp [acWeight_apply]

/-- Origin normalization: `acWeight 0 δ = 1`. -/
@[simp, grind =]
theorem acWeight_zero_radius (δ : ℝ) : acWeight 0 δ = 1 := by
  simp [acWeight_apply]

/-- Additivity of exponents: `acWeight r (δ₁ + δ₂) = acWeight r δ₁ * acWeight r δ₂`. -/
theorem acWeight_add (r δ₁ δ₂ : ℝ) :
    acWeight r (δ₁ + δ₂) = acWeight r δ₁ * acWeight r δ₂ := by
  rw [acWeight_apply, acWeight_apply, acWeight_apply, add_div,
    Real.rpow_add (by positivity : (0 : ℝ) < r ^ 2 + 1)]

/-- Negation of weight: `acWeight r (-δ) = (acWeight r δ)⁻¹`. -/
theorem acWeight_neg (r δ : ℝ) : acWeight r (-δ) = (acWeight r δ)⁻¹ := by
  rw [acWeight_apply, acWeight_apply, neg_div,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ r ^ 2 + 1)]

/-- Monotonicity of `TauCeti.PDE.acWeight` in the weight parameter: if $\delta_1 \le \delta_2$,
then $(r^2 + 1)^{\delta_1 / 2} \le (r^2 + 1)^{\delta_2 / 2}$. -/
theorem acWeight_mono_weight (r : ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    acWeight r δ₁ ≤ acWeight r δ₂ := by
  rw [acWeight_apply, acWeight_apply]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) (by linarith)

/-- Lower bound `1 ≤ acWeight r δ` for nonnegative weight $\delta \ge 0$. -/
theorem one_le_acWeight (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : 1 ≤ acWeight r δ := by
  simpa [acWeight_zero_weight] using acWeight_mono_weight r hδ

/-- Upper bound `acWeight r δ ≤ 1` for nonpositive weight $\delta \le 0$. -/
theorem acWeight_le_one (r : ℝ) {δ : ℝ} (hδ : δ ≤ 0) : acWeight r δ ≤ 1 := by
  simpa [acWeight_zero_weight] using acWeight_mono_weight r hδ

/-- Evenness in radius: `acWeight (-r) δ = acWeight r δ`. -/
@[simp, grind =]
theorem acWeight_neg_radius (r δ : ℝ) : acWeight (-r) δ = acWeight r δ := by
  simp [acWeight_apply]

/-- Evaluation at $\delta = 2$: `acWeight r 2 = r ^ 2 + 1`. -/
@[simp, grind =]
theorem acWeight_two (r : ℝ) : acWeight r 2 = r ^ 2 + 1 := by
  simp [acWeight_apply]

/-- Evaluation at $\delta = -2$: `acWeight r (-2) = (r ^ 2 + 1)⁻¹`. -/
@[simp, grind =]
theorem acWeight_neg_two (r : ℝ) : acWeight r (-2) = (r ^ 2 + 1)⁻¹ := by
  rw [acWeight_neg, acWeight_two]

end ACWeight

section WeightedHolderBanachSpace

/-- **Chart-indexed weighted asymptotically conical Hölder Banach space**
$C^{k,\alpha}_\delta(M; F)$ over an index type `ι` (the points $p \in M$ of an asymptotically
conical manifold with radial distance `r : ι → ℝ`), modeled directly on local
`TauCeti.CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F` chart norms via
$$\|u\|_{C^{k,\alpha}_\delta} = \sup_{p \in \iota} (r(p)^2 + 1)^{\delta/2} \|u_p\|_{C^{k,\alpha}}.$$
-/
structure ACWeightedHolderSpace (m k : ℕ) (α : ℝ≥0) (δ : ℝ) {ι : Type*} (r : ι → ℝ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The local $C^{k,\alpha}$ chart jet at each basepoint $p \in \iota$. -/
  chartJet : ι → CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F
  /-- Uniform finiteness of the weighted supremum norm $\sup_p (r(p)^2 + 1)^{\delta/2}
  \|u_p\|_{C^{k,\alpha}} < \infty$. -/
  bounded_weighted : ∃ C : ℝ, ∀ p : ι, acWeight (r p) δ * ‖chartJet p‖ ≤ C

namespace ACWeightedHolderSpace

variable {m k : ℕ} {α : ℝ≥0} {δ : ℝ} {ι : Type*} {r : ι → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : FunLike (ACWeightedHolderSpace m k α δ r F) ι
    (CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F) where
  coe u := u.chartJet
  coe_injective u v h := by cases u; cases v; congr

/-- Definitional evaluation of `ACWeightedHolderSpace` as a function of the basepoint. -/
@[simp, grind =]
theorem coe_mk (f : ι → CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F)
    (hf : ∃ C : ℝ, ∀ p : ι, acWeight (r p) δ * ‖f p‖ ≤ C) (p : ι) :
    (mk f hf : ACWeightedHolderSpace m k α δ r F) p = f p := rfl

/-- Extensionality for `ACWeightedHolderSpace`. -/
@[ext]
theorem ext {u v : ACWeightedHolderSpace m k α δ r F} (h : ∀ p, u p = v p) : u = v :=
  DFunLike.ext u v h

/-- Nonnegativity of each pointwise weighted chart norm. -/
theorem weighted_nonneg (u : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    0 ≤ acWeight (r p) δ * ‖u p‖ :=
  mul_nonneg (acWeight_pos (r p) δ).le (norm_nonneg _)

/-- Boundedness above of the weighted chart norms. -/
theorem bddAbove_weighted (u : ACWeightedHolderSpace m k α δ r F) :
    BddAbove (range fun p : ι ↦ acWeight (r p) δ * ‖u p‖) := by
  obtain ⟨C, hC⟩ := u.bounded_weighted
  exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p⟩

instance : Zero (ACWeightedHolderSpace m k α δ r F) where
  zero := ⟨0, ⟨0, fun p ↦ by simp⟩⟩

@[simp, grind =]
theorem zero_apply (p : ι) : (0 : ACWeightedHolderSpace m k α δ r F) p = 0 := rfl

instance : Add (ACWeightedHolderSpace m k α δ r F) where
  add u v := ⟨fun p ↦ u p + v p, by
    obtain ⟨Cu, hCu⟩ := u.bounded_weighted
    obtain ⟨Cv, hCv⟩ := v.bounded_weighted
    refine ⟨Cu + Cv, fun p ↦ ?_⟩
    calc
      acWeight (r p) δ * ‖u p + v p‖
        ≤ acWeight (r p) δ * (‖u p‖ + ‖v p‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (acWeight_pos _ _).le
      _ = acWeight (r p) δ * ‖u p‖ + acWeight (r p) δ * ‖v p‖ := mul_add _ _ _
      _ ≤ Cu + Cv := add_le_add (hCu p) (hCv p)⟩

@[simp, grind =]
theorem add_apply (u v : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    (u + v) p = u p + v p := rfl

instance : Neg (ACWeightedHolderSpace m k α δ r F) where
  neg u := ⟨fun p ↦ -u p, by
    obtain ⟨Cu, hCu⟩ := u.bounded_weighted
    refine ⟨Cu, fun p ↦ ?_⟩
    rw [norm_neg]; exact hCu p⟩

@[simp, grind =]
theorem neg_apply (u : ACWeightedHolderSpace m k α δ r F) (p : ι) : (-u) p = -(u p) := rfl

instance : Sub (ACWeightedHolderSpace m k α δ r F) where
  sub u v := ⟨fun p ↦ u p - v p, by
    obtain ⟨Cu, hCu⟩ := u.bounded_weighted
    obtain ⟨Cv, hCv⟩ := v.bounded_weighted
    refine ⟨Cu + Cv, fun p ↦ ?_⟩
    calc
      acWeight (r p) δ * ‖u p - v p‖
        ≤ acWeight (r p) δ * (‖u p‖ + ‖v p‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (acWeight_pos _ _).le
      _ = acWeight (r p) δ * ‖u p‖ + acWeight (r p) δ * ‖v p‖ := mul_add _ _ _
      _ ≤ Cu + Cv := add_le_add (hCu p) (hCv p)⟩

@[simp, grind =]
theorem sub_apply (u v : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    (u - v) p = u p - v p := rfl

instance : SMul ℝ (ACWeightedHolderSpace m k α δ r F) where
  smul c u := ⟨fun p ↦ c • u p, by
    obtain ⟨Cu, hCu⟩ := u.bounded_weighted
    refine ⟨|c| * max Cu 0, fun p ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    calc
      acWeight (r p) δ * (|c| * ‖u p‖) = |c| * (acWeight (r p) δ * ‖u p‖) := by ring
      _ ≤ |c| * max Cu 0 :=
        mul_le_mul_of_nonneg_left ((hCu p).trans (le_max_left _ _)) (abs_nonneg c)⟩

@[simp, grind =]
theorem smul_apply (c : ℝ) (u : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    (c • u) p = c • (u p) := rfl

instance : SMul ℕ (ACWeightedHolderSpace m k α δ r F) where
  smul n u := (n : ℝ) • u

instance : SMul ℤ (ACWeightedHolderSpace m k α δ r F) where
  smul n u := (n : ℝ) • u

/-- Injectivity of the underlying `chartJet` projection. -/
theorem chartJet_injective :
    Function.Injective
      (chartJet : ACWeightedHolderSpace m k α δ r F →
        ι → CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F) :=
  fun _ _ h ↦ ext (congrFun h)

instance : AddCommGroup (ACWeightedHolderSpace m k α δ r F) :=
  Function.Injective.addCommGroup chartJet chartJet_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by funext p; exact (Nat.cast_smul_eq_nsmul ℝ n (u p)))
    (fun u n ↦ by funext p; exact (Int.cast_smul_eq_zsmul ℝ n (u p)))

instance : Module ℝ (ACWeightedHolderSpace m k α δ r F) :=
  Function.Injective.module ℝ
    ({ toFun := chartJet
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      ACWeightedHolderSpace m k α δ r F →+ (ι → CkHolderSpace k α (EuclideanSpace ℝ (Fin m)) F))
    chartJet_injective (fun _ _ ↦ rfl)

/-- Weighted supremum norm functional used to build `NormedAddCommGroup`. -/
def weightedSupNorm (u : ACWeightedHolderSpace m k α δ r F) : ℝ :=
  ⨆ p : ι, acWeight (r p) δ * ‖u p‖

/-- Nonnegativity of `weightedSupNorm`. -/
theorem weightedSupNorm_nonneg (u : ACWeightedHolderSpace m k α δ r F) :
    0 ≤ weightedSupNorm u :=
  Real.iSup_nonneg (weighted_nonneg u)

/-- Pointwise weighted chart bound from `weightedSupNorm`. -/
theorem acWeight_mul_le_weightedSupNorm
    (u : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    acWeight (r p) δ * ‖u p‖ ≤ weightedSupNorm u :=
  le_ciSup (bddAbove_weighted u) p

/-- Upper-bound characterization of `weightedSupNorm` for $C \ge 0$. -/
theorem weightedSupNorm_le_iff {u : ACWeightedHolderSpace m k α δ r F} {C : ℝ}
    (hC : 0 ≤ C) :
    weightedSupNorm u ≤ C ↔ ∀ p : ι, acWeight (r p) δ * ‖u p‖ ≤ C :=
  ⟨fun h p ↦ le_trans (acWeight_mul_le_weightedSupNorm u p) h, fun h ↦ Real.iSup_le h hC⟩

/-- Weighted supremum norm on `ACWeightedHolderSpace`:
$\|u\|_{C^{k,\alpha}_\delta} = \sup_{p} (r(p)^2 + 1)^{\delta/2} \|u_p\|_{C^{k,\alpha}}$
(taking value $0$ when $\iota$ is empty). -/
instance : Norm (ACWeightedHolderSpace m k α δ r F) where
  norm := weightedSupNorm

/-- Scalar homogeneity of `weightedSupNorm`. -/
theorem weightedSupNorm_smul (c : ℝ) (u : ACWeightedHolderSpace m k α δ r F) :
    weightedSupNorm (c • u) = ‖c‖ * weightedSupNorm u := by
  rw [Real.norm_eq_abs]
  apply le_antisymm
  · rw [weightedSupNorm_le_iff (mul_nonneg (abs_nonneg c) (weightedSupNorm_nonneg u))]
    intro p
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    calc
      acWeight (r p) δ * (|c| * ‖u p‖) = |c| * (acWeight (r p) δ * ‖u p‖) := by ring
      _ ≤ |c| * weightedSupNorm u :=
        mul_le_mul_of_nonneg_left (acWeight_mul_le_weightedSupNorm u p) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [weightedSupNorm_nonneg]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos,
        weightedSupNorm_le_iff (div_nonneg (weightedSupNorm_nonneg _) hpos.le)]
      intro p
      rw [le_div_iff₀' hpos]
      have h := acWeight_mul_le_weightedSupNorm (c • u) p
      rw [smul_apply, norm_smul, Real.norm_eq_abs] at h
      linarith

instance : NormedAddCommGroup (ACWeightedHolderSpace m k α δ r F) :=
  let core : NormedSpace.Core ℝ (ACWeightedHolderSpace m k α δ r F) :=
    { norm_nonneg := weightedSupNorm_nonneg
      norm_smul := weightedSupNorm_smul
      norm_triangle := fun u v ↦ by
        change weightedSupNorm (u + v) ≤ weightedSupNorm u + weightedSupNorm v
        rw [weightedSupNorm_le_iff
          (add_nonneg (weightedSupNorm_nonneg u) (weightedSupNorm_nonneg v))]
        intro p
        calc
          acWeight (r p) δ * ‖(u + v) p‖
            ≤ acWeight (r p) δ * (‖u p‖ + ‖v p‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (acWeight_pos _ _).le
          _ = acWeight (r p) δ * ‖u p‖ + acWeight (r p) δ * ‖v p‖ := mul_add _ _ _
          _ ≤ weightedSupNorm u + weightedSupNorm v :=
            add_le_add (acWeight_mul_le_weightedSupNorm u p) (acWeight_mul_le_weightedSupNorm v p)
      norm_eq_zero_iff := fun u ↦ by
        change weightedSupNorm u = 0 ↔ u = 0
        constructor
        · intro h
          apply ext; intro p
          have hle := acWeight_mul_le_weightedSupNorm u p
          rw [h] at hle
          have hn0 : ‖u p‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (acWeight_pos (r p) δ)
          exact norm_eq_zero.mp (le_antisymm hn0 (norm_nonneg (u p)))
        · rintro rfl
          apply le_antisymm
          · exact (weightedSupNorm_le_iff le_rfl).mpr fun p ↦ by simp [zero_apply]
          · exact weightedSupNorm_nonneg 0 }
  NormedAddCommGroup.ofCore core

instance : NormedSpace ℝ (ACWeightedHolderSpace m k α δ r F) :=
  { toModule := inferInstance
    norm_smul_le := fun c u ↦ (weightedSupNorm_smul c u).le }

/-- Definitional formula for the norm on `ACWeightedHolderSpace`. -/
theorem norm_def (u : ACWeightedHolderSpace m k α δ r F) :
    ‖u‖ = ⨆ p : ι, acWeight (r p) δ * ‖u p‖ := rfl

/-- Supremum formula for the norm on `ACWeightedHolderSpace`. -/
theorem norm_eq_iSup (u : ACWeightedHolderSpace m k α δ r F) :
    ‖u‖ = ⨆ p : ι, acWeight (r p) δ * ‖u p‖ := rfl

/-- Empty-index norm vanishes identically on `ACWeightedHolderSpace`. -/
theorem norm_eq_zero_of_isEmpty [IsEmpty ι] (u : ACWeightedHolderSpace m k α δ r F) :
    ‖u‖ = 0 := by
  rw [norm_def, Real.iSup_of_isEmpty]

/-- Pointwise weighted chart bound from the global weighted norm. -/
theorem acWeight_mul_norm_le (u : ACWeightedHolderSpace m k α δ r F) (p : ι) :
    acWeight (r p) δ * ‖u p‖ ≤ ‖u‖ :=
  acWeight_mul_le_weightedSupNorm u p

/-- Upper bound characterization of the weighted norm for $C \ge 0$. -/
theorem norm_le_iff {u : ACWeightedHolderSpace m k α δ r F} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ p : ι, acWeight (r p) δ * ‖u p‖ ≤ C :=
  weightedSupNorm_le_iff hC

/-- Completeness of the weighted asymptotically conical Hölder space $C^{k,\alpha}_\delta$
when the codomain `F` is a Banach space (`CompleteSpace F`). -/
instance [CompleteSpace F] : CompleteSpace (ACWeightedHolderSpace m k α δ r F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ p : ι, CauchySeq fun n ↦ u n p := by
    intro p
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hw_pos : 0 < acWeight (r p) δ := acWeight_pos (r p) δ
    obtain ⟨N, hN⟩ := hu (ε * acWeight (r p) δ) (mul_pos hε hw_pos)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hdist := hN i hi j hj
    rw [dist_eq_norm] at hdist ⊢
    have hbound : acWeight (r p) δ * ‖u i p - u j p‖ ≤ ‖u i - u j‖ := by
      simpa [sub_apply] using acWeight_mul_norm_le (u i - u j) p
    have hlt : acWeight (r p) δ * ‖u i p - u j p‖ < ε * acWeight (r p) δ :=
      lt_of_le_of_lt hbound hdist
    nlinarith
  choose lim hlim using fun p ↦ cauchySeq_tendsto_of_complete (hpt_cauchy p)
  have h_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p : ι, acWeight (r p) δ * ‖u n p - lim p‖ ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn p ↦ ?_⟩
    have htend : Tendsto (fun m ↦ acWeight (r p) δ * ‖u n p - u m p‖) atTop
        (𝓝 (acWeight (r p) δ * ‖u n p - lim p‖)) :=
      ((tendsto_const_nhds.sub (hlim p)).norm).const_mul (acWeight (r p) δ)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hdist := (hN n hn m hm).le
    rw [dist_eq_norm] at hdist
    exact le_trans (by simpa [sub_apply] using acWeight_mul_norm_le (u n - u m) p) hdist
  obtain ⟨N₀, hN₀⟩ := h_unif 1 zero_lt_one
  let U : ACWeightedHolderSpace m k α δ r F := ⟨lim, ⟨‖u N₀‖ + 1, fun p ↦ by
    have h1 := hN₀ N₀ (le_refl N₀) p
    have h2 := acWeight_mul_norm_le (u N₀) p
    have htri : ‖lim p‖ ≤ ‖u N₀ p‖ + ‖u N₀ p - lim p‖ := by
      have halg : lim p = u N₀ p - (u N₀ p - lim p) := by abel
      exact (congrArg norm halg).trans_le (norm_sub_le _ _)
    have hw := (acWeight_pos (r p) δ).le
    calc
      acWeight (r p) δ * ‖lim p‖
        ≤ acWeight (r p) δ * (‖u N₀ p‖ + ‖u N₀ p - lim p‖) := mul_le_mul_of_nonneg_left htri hw
      _ = acWeight (r p) δ * ‖u N₀ p‖ + acWeight (r p) δ * ‖u N₀ p - lim p‖ := mul_add _ _ _
      _ ≤ ‖u N₀‖ + 1 := add_le_add h2 h1⟩⟩
  refine ⟨U, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h_unif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - U‖ ≤ ε / 2 := (norm_le_iff (half_pos hε).le).mpr (hN n hn)
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- **Continuous weight-monotonicity embedding** $C^{k,\alpha}_{\delta_2} \hookrightarrow
C^{k,\alpha}_{\delta_1}$ for $\delta_1 \le \delta_2$ (e.g., $C^{4,\alpha}_{\delta - 4}
\hookrightarrow C^{4,\alpha}_{-2}$ whenever $\delta \ge 2$). -/
def weightInclusion {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    ACWeightedHolderSpace m k α δ₂ r F →L[ℝ] ACWeightedHolderSpace m k α δ₁ r F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun p ↦ u p, ⟨‖u‖, fun p ↦ by
        calc
          acWeight (r p) δ₁ * ‖u p‖ ≤ acWeight (r p) δ₂ * ‖u p‖ :=
            mul_le_mul_of_nonneg_right (acWeight_mono_weight (r p) hδ) (norm_nonneg _)
          _ ≤ ‖u‖ := acWeight_mul_norm_le u p⟩⟩
      map_add' := fun _ _ ↦ by apply ext; intro p; rfl
      map_smul' := fun _ _ ↦ by apply ext; intro p; rfl }
    1
    fun u ↦ by
      rw [one_mul, norm_le_iff (norm_nonneg u)]
      intro p
      calc
        acWeight (r p) δ₁ * ‖u p‖ ≤ acWeight (r p) δ₂ * ‖u p‖ :=
          mul_le_mul_of_nonneg_right (acWeight_mono_weight (r p) hδ) (norm_nonneg _)
        _ ≤ ‖u‖ := acWeight_mul_norm_le u p

/-- Pointwise evaluation of `ACWeightedHolderSpace.weightInclusion`. -/
@[simp, grind =]
theorem weightInclusion_apply {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (u : ACWeightedHolderSpace m k α δ₂ r F) (p : ι) :
    weightInclusion hδ u p = u p := rfl

/-- Contractive norm bound for weight inclusion: `‖weightInclusion hδ u‖ ≤ ‖u‖`. -/
theorem norm_weightInclusion_le {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (u : ACWeightedHolderSpace m k α δ₂ r F) :
    ‖weightInclusion hδ u‖ ≤ ‖u‖ := by
  rw [norm_le_iff (norm_nonneg u)]
  intro p
  calc
    acWeight (r p) δ₁ * ‖u p‖ ≤ acWeight (r p) δ₂ * ‖u p‖ :=
      mul_le_mul_of_nonneg_right (acWeight_mono_weight (r p) hδ) (norm_nonneg _)
    _ ≤ ‖u‖ := acWeight_mul_norm_le u p

/-- Operator-norm bound `‖weightInclusion hδ‖ ≤ 1`. -/
theorem opNorm_weightInclusion_le {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    ‖(weightInclusion hδ :
      ACWeightedHolderSpace m k α δ₂ r F →L[ℝ] ACWeightedHolderSpace m k α δ₁ r F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_weightInclusion_le hδ u

/-- Non-vacuity witness: on any nonempty index set $\iota$ with nontrivial target $F$, the
weighted space `ACWeightedHolderSpace` is nontrivial. -/
theorem nontrivial_of_nonempty [Nonempty ι] [Nontrivial F] :
    Nontrivial (ACWeightedHolderSpace m k α δ r F) := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let E := EuclideanSpace ℝ (Fin m)
  have hbdd : ∀ i ≤ k, ∃ C, ∀ x : E, ‖_root_.iteratedFDeriv ℝ i (fun _ : E ↦ v) x‖ ≤ C := by
    intro i _
    refine ⟨‖v‖, fun x ↦ ?_⟩
    rcases i with _ | j
    · simp
    · rw [_root_.iteratedFDeriv_succ_const j v]; simp
  have hhold : MemHolder α (_root_.iteratedFDeriv ℝ k (fun _ : E ↦ v)) := by
    rcases k with _ | j
    · have hfn : _root_.iteratedFDeriv ℝ 0 (fun _ : E ↦ v) =
          Function.const E ((continuousMultilinearCurryFin0 ℝ E F).symm v) := by
        ext x u; simp
      rw [hfn]
      exact memHolder_const
    · have hfn : _root_.iteratedFDeriv ℝ (j + 1) (fun _ : E ↦ v) =
          Function.const E 0 := by
        ext x u; rw [_root_.iteratedFDeriv_succ_const j v]; rfl
      rw [hfn]
      exact memHolder_const
  let cjet : CkHolderSpace k α E F :=
    CkHolderSpace.ofContDiff (fun _ : E ↦ v) _root_.contDiff_const hbdd hhold
  have hcjet_ne : cjet ≠ 0 := by
    intro h
    have hval : cjet 0 = (0 : CkHolderSpace k α E F) 0 := congrArg (fun g ↦ g 0) h
    exact hv (by simpa [cjet] using hval)
  let u : ACWeightedHolderSpace m k α δ r F :=
    ⟨fun p ↦ if p = p₀ then cjet else 0,
      ⟨acWeight (r p₀) δ * ‖cjet‖, fun p ↦ by
        by_cases hp : p = p₀
        · subst hp; simp
        · simp only [hp, ↓reduceIte, norm_zero, mul_zero]
          exact mul_nonneg (acWeight_pos _ _).le (norm_nonneg _)⟩⟩
  refine ⟨⟨u, 0, fun h ↦ hcjet_ne ?_⟩⟩
  have := congrArg (fun f : ACWeightedHolderSpace m k α δ r F ↦ f p₀) h
  simpa [u] using this

end ACWeightedHolderSpace

end WeightedHolderBanachSpace

section FredholmPerturbation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Compact perturbation of a Banach isomorphism is Fredholm of index zero**:
if $P : X \simeqL[\mathbb{R}] Y$ is a continuous linear equivalence (for instance
$\Delta_{\omega_0}^2 : C^{k,\alpha}_{\delta-4} \simeq C^{k-4,\alpha}_\delta$) and
$K : X \toL[\mathbb{R}] Y$ is a compact linear operator, then $T = P + K$ is Fredholm of index
$0$, with two-sided Fredholm regularizer $H = P^{-1}$. -/
theorem isFredholm_and_index_zero_of_equiv_add_compact [CompleteSpace Y]
    (P : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator (K : X → Y)) :
    (P.toContinuousLinearMap + K).IsFredholm ∧
      (P.toContinuousLinearMap + K).index = 0 := by
  have hP_fred : P.toContinuousLinearMap.IsFredholm :=
    ContinuousLinearMap.IsFredholm.of_bijective P.bijective
  refine ⟨hP_fred.add_of_isCompactOperator hK, ?_⟩
  rw [ContinuousLinearMap.index_add_of_isCompactOperator hP_fred hK, P.index_eq_zero]

/-- **Injective compact perturbation of a Banach isomorphism is an isomorphism**:
if $P : X \simeqL[\mathbb{R}] Y$, $K : X \toL[\mathbb{R}] Y$ is compact, and $P + K$ is
injective, then $P + K$ is bijective and defines a `ContinuousLinearEquiv` (with bounded inverse
by the Open Mapping / Bounded Inverse Theorem). -/
theorem continuousLinearEquiv_of_injective_of_equiv_add_compact [CompleteSpace Y]
    (P : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator (K : X → Y))
    (hinj : Function.Injective (P.toContinuousLinearMap + K)) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = P.toContinuousLinearMap + K := by
  have ⟨hfred, hind⟩ := isFredholm_and_index_zero_of_equiv_add_compact P K hK
  have hinv := hfred.isInvertible_of_injective_of_index_eq_zero hinj hind
  have hbij : Function.Bijective (P.toContinuousLinearMap + K) :=
    (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp hinv).2
  exact ⟨ContinuousLinearEquiv.ofBijective (P.toContinuousLinearMap + K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩

/-- **Small operator-norm perturbation of a Banach isomorphism**:
if $T_0 : X \simeqL[\mathbb{R}] Y$ and $R : X \toL[\mathbb{R}] Y$ satisfies
$\|T_0^{-1}\| \cdot \|R\| < 1$, then $T_0 + R$ is a `ContinuousLinearEquiv` with inverse-norm
bound $\|(T_0 + R)^{-1}\| \le \frac{\|T_0^{-1}\|}{1 - \|T_0^{-1}\| \|R\|}$. -/
theorem continuousLinearEquiv_of_small_perturbation (T₀ : X ≃L[ℝ] Y) (R : X →L[ℝ] Y)
    (hsmall : ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖ < 1) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = T₀.toContinuousLinearMap + R ∧
      ‖E.symm.toContinuousLinearMap‖ ≤
        ‖T₀.symm.toContinuousLinearMap‖ / (1 - ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖) := by
  let A : X →L[ℝ] X := -(T₀.symm.toContinuousLinearMap.comp R)
  have hA_norm : ‖A‖ < 1 := by
    have h1 : ‖A‖ ≤ ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖ := by
      simpa [A, norm_neg] using ContinuousLinearMap.opNorm_comp_le T₀.symm.toContinuousLinearMap R
    exact lt_of_le_of_lt h1 hsmall
  let U : (X →L[ℝ] X)ˣ := Units.oneSub A hA_norm
  let E_endo : X ≃L[ℝ] X :=
    { toLinearMap := (U : X →L[ℝ] X).toLinearMap
      invFun := (↑U⁻¹ : X →L[ℝ] X)
      left_inv := fun x ↦ by
        have h : (↑U⁻¹ : X →L[ℝ] X).comp (U : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := U.inv_mul
        simpa using congrArg (fun f : X →L[ℝ] X ↦ f x) h
      right_inv := fun x ↦ by
        have h : (U : X →L[ℝ] X).comp (↑U⁻¹ : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := U.mul_inv
        simpa using congrArg (fun f : X →L[ℝ] X ↦ f x) h
      continuous_toFun := (U : X →L[ℝ] X).continuous
      continuous_invFun := (↑U⁻¹ : X →L[ℝ] X).continuous }
  let E : X ≃L[ℝ] Y := E_endo.trans T₀
  have hE_eq : E.toContinuousLinearMap = T₀.toContinuousLinearMap + R := by
    ext x
    change T₀ ((1 - A) x) = T₀ x + R x
    simp [A, map_add, T₀.apply_symm_apply]
  refine ⟨E, hE_eq, ?_⟩
  have hden_pos : 0 < 1 - ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖ := sub_pos.mpr hsmall
  have hsymm_bound : ∀ y : Y, ‖E.symm y‖ ≤
      (‖T₀.symm.toContinuousLinearMap‖ / (1 - ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖)) * ‖y‖ := by
    intro y
    let x := E.symm y
    have hEx : T₀ x + R x = y := by
      have := E.apply_symm_apply y
      have h1 : E x = T₀ x + R x := by
        simpa using congrArg (fun f : X →L[ℝ] Y ↦ f x) hE_eq
      rwa [h1] at this
    have hx_eq : x = T₀.symm y - T₀.symm (R x) := by
      have := congrArg T₀.symm hEx
      simp only [map_add, T₀.symm_apply_apply] at this
      exact eq_sub_of_add_eq this
    have h1 : ‖x‖ ≤ ‖T₀.symm y‖ + ‖T₀.symm (R x)‖ := by
      have hnorm : ‖x‖ = ‖T₀.symm y - T₀.symm (R x)‖ := congrArg norm hx_eq
      exact hnorm.trans_le (norm_sub_le _ _)
    have h2 : ‖T₀.symm y‖ ≤ ‖T₀.symm.toContinuousLinearMap‖ * ‖y‖ :=
      T₀.symm.toContinuousLinearMap.le_opNorm y
    have h3 : ‖T₀.symm (R x)‖ ≤ (‖T₀.symm.toContinuousLinearMap‖ * ‖R‖) * ‖x‖ := by
      calc
        ‖T₀.symm (R x)‖ ≤ ‖T₀.symm.toContinuousLinearMap‖ * ‖R x‖ :=
          T₀.symm.toContinuousLinearMap.le_opNorm (R x)
        _ ≤ ‖T₀.symm.toContinuousLinearMap‖ * (‖R‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg _)
        _ = (‖T₀.symm.toContinuousLinearMap‖ * ‖R‖) * ‖x‖ := by ring
    have hrearr : (1 - ‖T₀.symm.toContinuousLinearMap‖ * ‖R‖) * ‖x‖ ≤
        ‖T₀.symm.toContinuousLinearMap‖ * ‖y‖ := by linarith
    have hdiv := (le_div_iff₀' hden_pos).mpr hrearr
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using hdiv
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hsymm_bound

end FredholmPerturbation

section WeightedBanachFixedPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Nonlinear Banach-space contraction / Picard-Newton zero existence**:
Let $\mathcal{S}(\phi) = s_0 + L(\phi) + Q(\phi)$ with $Q(0) = 0$, where
- $L : X \simeqL[\mathbb{R}] Y$ is an invertible bounded linear operator with
  $\|L^{-1}\| \le \hat{K}^{-1}$ ($\hat{K} > 0$),
- $Q$ is Lipschitz with constant $\hat{K} / 2$ on the closed ball $\mathcal{U} =
  \overline{B}(0, c_0)$ ($c_0 > 0$),
- $\|s_0\| \le c_0 \hat{K} / 2$.

Then the Picard map $\mathcal{N}(\phi) = -L^{-1}(s_0 + Q(\phi))$ is a $(1/2)$-contraction mapping
$\mathcal{U}$ into $\mathcal{U}$, and there exists a unique $\phi_\infty \in \mathcal{U}$ with
$\mathcal{S}(\phi_\infty) = 0$, with $\mathcal{N}^k(\phi) \to \phi_\infty$ for every
$\phi \in \mathcal{U}$. -/
theorem existsUnique_zero_of_linearization_contraction
    (s₀ : Y) (L : X ≃L[ℝ] Y) (Q : X → Y) {Khat c₀ : ℝ}
    (hKhat : 0 < Khat) (hc₀ : 0 < c₀)
    (hLinv : ‖L.symm.toContinuousLinearMap‖ ≤ Khat⁻¹)
    (hQ0 : Q 0 = 0)
    (hQlip : ∀ φ ∈ closedBall (0 : X) c₀, ∀ ψ ∈ closedBall (0 : X) c₀,
      ‖Q φ - Q ψ‖ ≤ (Khat / 2) * ‖φ - ψ‖)
    (hs₀ : ‖s₀‖ ≤ c₀ * Khat / 2) :
    let N : X → X := fun φ ↦ -L.symm (s₀ + Q φ)
    (∀ φ ∈ closedBall (0 : X) c₀, ∀ ψ ∈ closedBall (0 : X) c₀,
      ‖N φ - N ψ‖ ≤ (1 / 2 : ℝ) * ‖φ - ψ‖) ∧
    (∀ φ ∈ closedBall (0 : X) c₀, N φ ∈ closedBall (0 : X) c₀) ∧
    (∃! φ : X, φ ∈ closedBall (0 : X) c₀ ∧ s₀ + L φ + Q φ = 0) ∧
    (∃ φ_inf ∈ closedBall (0 : X) c₀, s₀ + L φ_inf + Q φ_inf = 0 ∧
      ∀ φ ∈ closedBall (0 : X) c₀, Tendsto (fun i ↦ N^[i] φ) atTop (𝓝 φ_inf)) := by
  intro N
  have hN_lip : ∀ φ ∈ closedBall (0 : X) c₀, ∀ ψ ∈ closedBall (0 : X) c₀,
      ‖N φ - N ψ‖ ≤ (1 / 2 : ℝ) * ‖φ - ψ‖ := by
    intro φ hφ ψ hψ
    have hsub : N φ - N ψ = -L.symm (Q φ - Q ψ) := by
      have halg : (s₀ + Q ψ) - (s₀ + Q φ) = -(Q φ - Q ψ) := by abel
      calc
        N φ - N ψ = L.symm (s₀ + Q ψ) - L.symm (s₀ + Q φ) := by simp only [N]; abel
        _ = L.symm ((s₀ + Q ψ) - (s₀ + Q φ)) := (map_sub L.symm _ _).symm
        _ = -L.symm (Q φ - Q ψ) := by rw [halg, map_neg]
    rw [hsub, norm_neg]
    calc
      ‖L.symm (Q φ - Q ψ)‖
        ≤ ‖L.symm.toContinuousLinearMap‖ * ‖Q φ - Q ψ‖ :=
          L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ Khat⁻¹ * ((Khat / 2) * ‖φ - ψ‖) :=
          mul_le_mul hLinv (hQlip φ hφ ψ hψ) (norm_nonneg _) (inv_nonneg.mpr hKhat.le)
      _ = (1 / 2 : ℝ) * ‖φ - ψ‖ := by field_simp [hKhat.ne']
  have hN0 : ‖N 0‖ ≤ c₀ / 2 := by
    have h0eq : N 0 = -L.symm s₀ := by simp [N, hQ0]
    rw [h0eq, norm_neg]
    calc
      ‖L.symm s₀‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖s₀‖ :=
        L.symm.toContinuousLinearMap.le_opNorm s₀
      _ ≤ Khat⁻¹ * (c₀ * Khat / 2) :=
          mul_le_mul hLinv hs₀ (norm_nonneg s₀) (inv_nonneg.mpr hKhat.le)
      _ = c₀ / 2 := by field_simp [hKhat.ne']
  have hN_maps : ∀ φ ∈ closedBall (0 : X) c₀, N φ ∈ closedBall (0 : X) c₀ := by
    intro φ hφ
    rw [mem_closedBall_zero_iff] at hφ ⊢
    have h0mem : (0 : X) ∈ closedBall (0 : X) c₀ := mem_closedBall_self hc₀.le
    have h1 := hN_lip φ (mem_closedBall_zero_iff.mpr hφ) 0 h0mem
    rw [sub_zero] at h1
    calc
      ‖N φ‖ = ‖(N φ - N 0) + N 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖N φ - N 0‖ + ‖N 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖φ‖ + c₀ / 2 := add_le_add h1 hN0
      _ ≤ (1 / 2 : ℝ) * c₀ + c₀ / 2 := by linarith
      _ = c₀ := by ring
  let U : Set X := closedBall (0 : X) c₀
  have hU_complete : IsComplete U := isClosed_closedBall.isComplete
  have hmaps : MapsTo N U U := hN_maps
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict N U U) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (N x.1) (N y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hN_lip x.1 x.2 y.1 y.2
  have h0U : (0 : X) ∈ U := mem_closedBall_self hc₀.le
  obtain ⟨φ_inf, hφU, hfix, htend0, _⟩ :=
    hcontr.exists_fixedPoint' hU_complete hmaps h0U (edist_ne_top _ _)
  have hzero_iff : ∀ φ : X, N φ = φ ↔ s₀ + L φ + Q φ = 0 := by
    intro φ
    constructor
    · intro h
      have h2 := congrArg L h
      simp only [N, map_neg, L.apply_symm_apply] at h2
      calc s₀ + L φ + Q φ = s₀ + -(s₀ + Q φ) + Q φ := by rw [← h2]
        _ = 0 := by abel
    · intro h
      have h1 : s₀ + Q φ = -L φ := by
        have : s₀ + Q φ + L φ = 0 := by
          calc s₀ + Q φ + L φ = s₀ + L φ + Q φ := by abel
            _ = 0 := h
        exact eq_neg_of_add_eq_zero_left this
      change -L.symm (s₀ + Q φ) = φ
      rw [h1, map_neg, neg_neg, L.symm_apply_apply]
  have huniq : ∀ ψ ∈ U, N ψ = ψ → ψ = φ_inf := by
    intro ψ hψU hNψ
    have hlt := hN_lip ψ hψU φ_inf hφU
    rw [hNψ, hfix] at hlt
    have hn0 : ‖ψ - φ_inf‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn0 (norm_nonneg _)))
  have hφ_zero : s₀ + L φ_inf + Q φ_inf = 0 := (hzero_iff φ_inf).mp hfix
  refine ⟨hN_lip, hN_maps, ⟨φ_inf, ⟨hφU, hφ_zero⟩, fun ψ ⟨hψU, hψ0⟩ ↦
    huniq ψ hψU ((hzero_iff ψ).mpr hψ0)⟩, ⟨φ_inf, hφU, hφ_zero, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨ψ, hψU, hψfix, htendφ, _⟩ :=
    hcontr.exists_fixedPoint' hU_complete hmaps hφ (edist_ne_top _ _)
  rwa [huniq ψ hψU hψfix] at htendφ

/-- **Mean-value variant of `existsUnique_zero_of_linearization_contraction`**:
derives the $(K / 2)$-Lipschitz hypothesis on $Q$ directly from a Fréchet-derivative bound
$\|DQ_\chi\| \le \hat{K} / 2$ on the convex closed ball $\overline{B}(0, c_0)$. -/
theorem existsUnique_zero_of_fderiv_bound
    (s₀ : Y) (L : X ≃L[ℝ] Y) (Q : X → Y) (DQ : X → X →L[ℝ] Y) {Khat c₀ : ℝ}
    (hKhat : 0 < Khat) (hc₀ : 0 < c₀)
    (hLinv : ‖L.symm.toContinuousLinearMap‖ ≤ Khat⁻¹)
    (hQ0 : Q 0 = 0)
    (hDQ : ∀ χ ∈ closedBall (0 : X) c₀, HasFDerivWithinAt Q (DQ χ) (closedBall (0 : X) c₀) χ)
    (hDQ_bound : ∀ χ ∈ closedBall (0 : X) c₀, ‖DQ χ‖ ≤ Khat / 2)
    (hs₀ : ‖s₀‖ ≤ c₀ * Khat / 2) :
    ∃! φ : X, φ ∈ closedBall (0 : X) c₀ ∧ s₀ + L φ + Q φ = 0 := by
  have hQlip : ∀ φ ∈ closedBall (0 : X) c₀, ∀ ψ ∈ closedBall (0 : X) c₀,
      ‖Q φ - Q ψ‖ ≤ (Khat / 2) * ‖φ - ψ‖ := fun φ hφ ψ hψ ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hDQ hDQ_bound
      (convex_closedBall (0 : X) c₀) hψ hφ
  exact (existsUnique_zero_of_linearization_contraction s₀ L Q hKhat hc₀ hLinv hQ0 hQlip hs₀).2.2.1

end WeightedBanachFixedPoint

end TauCeti.PDE
