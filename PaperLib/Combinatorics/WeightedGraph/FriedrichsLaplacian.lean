/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Combinatorics.WeightedGraph.Laplacian

import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Friedrichs Weighted Graph Laplacian, Spectral Bottom, and Real Borel Calculus

This module constructs the Friedrichs self-adjoint extension of the minimal weighted graph
Laplacian $\Delta_{\omega, c}$ on locally finite simple graphs $G = (V, E)$, defines its
spectral bottom $\Lambda(G, \omega, c) = \inf \sigma(\Delta_{\omega, c})$, builds its
complexification $\Delta_{\omega, c, \mathbb{C}}$ on $\ell^2(V; \mathbb{C})$, proves conjugation
invariance of its spectral projection-valued measure, and develops the real bounded Borel
functional calculus $f(\Delta_{\omega, c})$ on $\ell^2_\omega(V; \mathbb{R})$ together with
normalized vertex Dirac vectors $\delta_y$.

## Main declarations

- **Normalized vertex Dirac vectors**: `SimpleGraph.diracWeightedL2`,
  `SimpleGraph.diracWeightedL2_def`, `SimpleGraph.diracWeightedL2_apply`,
  `SimpleGraph.diracWeightedL2_apply_self`, `SimpleGraph.diracWeightedL2_apply_of_ne`,
  `SimpleGraph.inner_diracWeightedL2_left`, `SimpleGraph.inner_diracWeightedL2_right`,
  `SimpleGraph.norm_sq_diracWeightedL2`, `SimpleGraph.diracWeightedL2_nonneg`,
  `SimpleGraph.diracWeightedL2_ne_zero`.
- **Friedrichs Laplacian**: `SimpleGraph.isNonnegative_weightedLaplacianPMap`,
  `SimpleGraph.friedrichsLaplacian`, `SimpleGraph.friedrichsLaplacian_def`,
  `SimpleGraph.le_friedrichsLaplacian`, `SimpleGraph.friedrichsLaplacian_le_adjoint`,
  `SimpleGraph.dense_friedrichsLaplacian_domain`, `SimpleGraph.isSelfAdjoint_friedrichsLaplacian`,
  `SimpleGraph.isNonnegative_friedrichsLaplacian`,
  `SimpleGraph.finsuppToWeightedL2_mem_friedrichsLaplacian_domain`,
  `SimpleGraph.friedrichsLaplacian_apply_finsupp`,
  `SimpleGraph.friedrichsLaplacian_apply_eq_formal`, `SimpleGraph.exists_finsupp_tendsto_energy`.
- **Spectral bottom**: `SimpleGraph.spectralBottom`, `SimpleGraph.spectralBottom_def`,
  `SimpleGraph.spectralBottom_nonneg`,
  `SimpleGraph.hasLowerBound_friedrichsLaplacian_spectralBottom`,
  `SimpleGraph.spectralBottom_le_rayleigh`, `SimpleGraph.spectralBottom_le_dirichlet_div_norm_sq`.
- **Complexification and real Borel functional calculus**:
  `SimpleGraph.friedrichsLaplacianComplex`,
  `SimpleGraph.mem_friedrichsLaplacianComplex_domain_iff`,
  `SimpleGraph.friedrichsLaplacianComplex_apply_eq`,
  `SimpleGraph.isSelfAdjoint_friedrichsLaplacianComplex`,
  `SimpleGraph.hasLowerBound_friedrichsLaplacianComplex_iff`,
  `SimpleGraph.isNonnegative_friedrichsLaplacianComplex`,
  `SimpleGraph.spectralBottom_eq_inf_spectrum`, `SimpleGraph.friedrichsSpectralPVM`,
  `SimpleGraph.friedrichsSpectralPVM_def`, `SimpleGraph.friedrichsSpectralPVM_ae_ge_spectralBottom`,
  `SimpleGraph.friedrichsSpectralPVM_ae_nonneg`, `SimpleGraph.friedrichsBorelOp`,
  `SimpleGraph.friedrichsBorelOp_congr_ae`, `SimpleGraph.friedrichsBorelOp_one`,
  `SimpleGraph.friedrichsBorelOp_neg`, `SimpleGraph.friedrichsBorelOp_sub`,
  `SimpleGraph.friedrichsBorelOp_real_smul`, `SimpleGraph.friedrichsBorelOp_mul`,
  `SimpleGraph.friedrichsBorelOp_symm`, `SimpleGraph.norm_friedrichsBorelOp_le_of_ae`,
  `SimpleGraph.friedrichsBorelOp_mem_domain_and_apply`,
  `SimpleGraph.tendsto_friedrichsBorelOp_of_dominated_convergence`,
  `SimpleGraph.friedrichsBorelOp_apply_of_eigenvec`.
- **Concrete witness on $K_2$**: `SimpleGraph.spectralBottom_completeGraph_fin2`.

## References

- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer (2021), Chapters 1 and 2.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Chapter X.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace SimpleGraph

/-! ### 1. Normalized Vertex Dirac Vectors -/

section DiracWeightedL2

variable {V : Type*}

/-- The normalized vertex Dirac vector $\delta_y \in \ell^2_\omega(V)$ with
$\delta_y(y) = \omega(y)^{-2}$ and $\delta_y(x) = 0$ for $x \ne y$, satisfying
$\langle \delta_y, f \rangle_\omega = f(y)$. -/
def diracWeightedL2 (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V) : WeightedL2 ω hω :=
  finsuppToWeightedL2 ω hω (Finsupp.single y ((ω y) ^ 2)⁻¹)

/-- Definitional unfolding of `SimpleGraph.diracWeightedL2`. -/
theorem diracWeightedL2_def (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V) :
    diracWeightedL2 ω hω y = finsuppToWeightedL2 ω hω (Finsupp.single y ((ω y) ^ 2)⁻¹) := by rfl

@[simp, grind =]
lemma diracWeightedL2_apply [DecidableEq V] (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y x : V) :
    diracWeightedL2 ω hω y x = if y = x then ((ω y) ^ 2)⁻¹ else 0 := by
  rw [diracWeightedL2_def, finsuppToWeightedL2_apply, Finsupp.single_apply]

@[simp, grind =]
lemma diracWeightedL2_apply_self (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V) :
    diracWeightedL2 ω hω y y = ((ω y) ^ 2)⁻¹ := by
  classical simp

lemma diracWeightedL2_apply_of_ne (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) {y x : V} (h : y ≠ x) :
    diracWeightedL2 ω hω y x = 0 := by
  classical simp [h]

/-- Reproducing inner-product identity: $\langle \delta_y, f \rangle_\omega = f(y)$. -/
@[simp, grind =]
theorem inner_diracWeightedL2_left (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V)
    (f : WeightedL2 ω hω) : ⟪diracWeightedL2 ω hω y, f⟫_ℝ = f y := by
  classical
  rw [diracWeightedL2_def, inner_finsuppToWeightedL2_eq_sum,
    Finsupp.support_single y (inv_ne_zero (pow_ne_zero 2 (hω y).ne')), Finset.sum_singleton,
    Finsupp.single_eq_same, mul_inv_cancel₀ (pow_ne_zero 2 (hω y).ne'), one_mul]

/-- Reproducing inner-product identity: $\langle f, \delta_y \rangle_\omega = f(y)$. -/
@[simp, grind =]
theorem inner_diracWeightedL2_right (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x)
    (f : WeightedL2 ω hω) (y : V) : ⟪f, diracWeightedL2 ω hω y⟫_ℝ = f y := by
  rw [real_inner_comm, inner_diracWeightedL2_left]

/-- Squared norm of the normalized vertex Dirac vector: $\|\delta_y\|_\omega^2 = \omega(y)^{-2}$. -/
@[simp, grind =]
theorem norm_sq_diracWeightedL2 (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V) :
    ‖diracWeightedL2 ω hω y‖ ^ 2 = ((ω y) ^ 2)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, inner_diracWeightedL2_left, diracWeightedL2_apply_self]

/-- Every normalized vertex Dirac vector is pointwise nonnegative. -/
theorem diracWeightedL2_nonneg (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y x : V) :
    0 ≤ diracWeightedL2 ω hω y x := by
  classical
  rw [diracWeightedL2_apply]; split_ifs
  · exact inv_nonneg.mpr (sq_nonneg _)
  · exact le_rfl

/-- Every normalized vertex Dirac vector is nonzero. -/
theorem diracWeightedL2_ne_zero (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (y : V) :
    diracWeightedL2 ω hω y ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f : WeightedL2 ω hω ↦ f y) h
  rw [diracWeightedL2_apply_self, weightedL2_apply_zero] at h1
  exact inv_ne_zero (pow_ne_zero 2 (hω y).ne') h1

end DiracWeightedL2

/-! ### 2. Friedrichs Laplacian and Spectral Bottom -/

section FriedrichsLaplacian

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- For symmetric nonnegative edge conductances, the minimal weighted Laplacian is nonnegative. -/
theorem isNonnegative_weightedLaplacianPMap {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    (G.weightedLaplacianPMap ω hω c).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  intro f
  rw [real_inner_comm]
  exact G.inner_weightedLaplacianPMap_self_nonneg hω hc hc_nonneg f

/-- The Friedrichs self-adjoint extension of the minimal weighted graph Laplacian
$\Delta_{\omega, c}$ on `WeightedL2 ω hω`. -/
def friedrichsLaplacian {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    WeightedL2 ω hω →ₗ.[ℝ] WeightedL2 ω hω :=
  LinearPMap.friedrichsExtension (G.weightedLaplacianPMap ω hω c)
    (G.isFormalAdjoint_weightedLaplacianPMap hω hc)
    (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg)

/-- Definitional unfolding of `SimpleGraph.friedrichsLaplacian`. -/
theorem friedrichsLaplacian_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.friedrichsLaplacian hω hc hc_nonneg =
      LinearPMap.friedrichsExtension (G.weightedLaplacianPMap ω hω c)
        (G.isFormalAdjoint_weightedLaplacianPMap hω hc)
        (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg) := by rfl

/-- The Friedrichs Laplacian extends the minimal weighted Laplacian on $C_0(V)$. -/
theorem le_friedrichsLaplacian {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.weightedLaplacianPMap ω hω c ≤ G.friedrichsLaplacian hω hc hc_nonneg :=
  LinearPMap.le_friedrichsExtension _ (G.dense_weightedLaplacianPMap_domain ω hω c) _ _

/-- The Friedrichs Laplacian is a restriction of the maximal adjoint operator. -/
theorem friedrichsLaplacian_le_adjoint {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.friedrichsLaplacian hω hc hc_nonneg ≤ (G.weightedLaplacianPMap ω hω c)† :=
  LinearPMap.friedrichsExtension_le_adjoint _ _ _

/-- The domain of the Friedrichs Laplacian is dense in `WeightedL2 ω hω`. -/
theorem dense_friedrichsLaplacian_domain {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    Dense ((G.friedrichsLaplacian hω hc hc_nonneg).domain : Set (WeightedL2 ω hω)) :=
  LinearPMap.dense_friedrichsExtension_domain _ (G.dense_weightedLaplacianPMap_domain ω hω c) _ _

/-- The Friedrichs Laplacian is self-adjoint on `WeightedL2 ω hω`. -/
theorem isSelfAdjoint_friedrichsLaplacian {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    IsSelfAdjoint (G.friedrichsLaplacian hω hc hc_nonneg) :=
  LinearPMap.isSelfAdjoint_friedrichsExtension _ (G.dense_weightedLaplacianPMap_domain ω hω c) _ _

/-- The Friedrichs Laplacian is nonnegative (`HasLowerBound 0`). -/
theorem isNonnegative_friedrichsLaplacian {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    (G.friedrichsLaplacian hω hc hc_nonneg).IsNonnegative :=
  LinearPMap.hasLowerBound_friedrichsExtension _ (G.dense_weightedLaplacianPMap_domain ω hω c) _ _

/-- Every finitely supported function lies in the domain of `friedrichsLaplacian`. -/
theorem finsuppToWeightedL2_mem_friedrichsLaplacian_domain {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (φ : V →₀ ℝ) :
    finsuppToWeightedL2 ω hω φ ∈ (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
  (G.le_friedrichsLaplacian hω hc hc_nonneg).1 ⟨φ, rfl⟩

/-- On finitely supported functions, `friedrichsLaplacian` agrees with `formalWeightedLaplacian`. -/
theorem friedrichsLaplacian_apply_finsupp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (φ : V →₀ ℝ) :
    G.friedrichsLaplacian hω hc hc_nonneg
        ⟨finsuppToWeightedL2 ω hω φ,
          G.finsuppToWeightedL2_mem_friedrichsLaplacian_domain hω hc hc_nonneg φ⟩ =
      finsuppToWeightedL2 ω hω (G.formalWeightedLaplacianFinsupp ω c φ) := by
  rw [← (G.le_friedrichsLaplacian hω hc hc_nonneg).2
    (x := ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩) rfl]
  exact G.weightedLaplacianPMap_apply_finsupp ω hω c φ

/-- On its entire domain, `friedrichsLaplacian` acts pointwise as the formal weighted Laplacian. -/
theorem friedrichsLaplacian_apply_eq_formal {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (u : (G.friedrichsLaplacian hω hc hc_nonneg).domain) (x : V) :
    (G.friedrichsLaplacian hω hc hc_nonneg u) x =
      G.formalWeightedLaplacian ω c (u : WeightedL2 ω hω) x := by
  have heq : G.friedrichsLaplacian hω hc hc_nonneg u =
      (G.weightedLaplacianPMap ω hω c)†
        ⟨(u : WeightedL2 ω hω), (G.friedrichsLaplacian_le_adjoint hω hc hc_nonneg).1 u.2⟩ :=
    (G.friedrichsLaplacian_le_adjoint hω hc hc_nonneg).2 rfl
  rw [heq]
  exact G.adjoint_weightedLaplacianPMap_apply hω hc _ x

private lemma inner_weightedLaplacianPMap_finsupp_eq_dirichlet {ω : V → ℝ}
    (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x) (φ : V →₀ ℝ) :
    ⟪finsuppToWeightedL2 ω hω φ,
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2 := by
  rw [real_inner_comm, G.weightedLaplacianPMap_apply_finsupp, weightedL2_inner_eq_tsum]
  simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
  rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ φ]
  congr 1; exact tsum_congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Energy approximation in the Friedrichs domain**: every vector $u$ in the domain of
`friedrichsLaplacian` is simultaneously the $\ell^2_\omega$ limit and Dirichlet-energy limit of a
sequence of finitely supported functions $\varphi_n : V \to_0 \mathbb{R}$ that is Cauchy in the
shifted energy norm. -/
theorem exists_finsupp_tendsto_energy {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (u : (G.friedrichsLaplacian hω hc hc_nonneg).domain) :
    ∃ φ : ℕ → (V →₀ ℝ),
      Tendsto (fun n ↦ finsuppToWeightedL2 ω hω (φ n)) atTop (𝓝 (u : WeightedL2 ω hω)) ∧
      Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x,
          c x y * (φ n x - φ n y) ^ 2) atTop
        (𝓝 ⟪(u : WeightedL2 ω hω), G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ ↦
          (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x,
            c x y * ((φ p.1 - φ p.2) x - (φ p.1 - φ p.2) y) ^ 2 +
            ‖finsuppToWeightedL2 ω hω (φ p.1 - φ p.2)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨v, hv_lim, hv_E, hv_cauchy⟩ :=
    LinearPMap.exists_seq_tendsto_energy_friedrichsExtension (G.weightedLaplacianPMap ω hω c)
      (G.dense_weightedLaplacianPMap_domain ω hω c)
      (G.isFormalAdjoint_weightedLaplacianPMap hω hc)
      (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg) u
  choose φ hφ using fun n ↦ (v n).2
  have hv_eq (n : ℕ) : v n = ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩ :=
    Subtype.ext (hφ n).symm
  have hsub_eq (p : ℕ × ℕ) :
      v p.1 - v p.2 = ⟨finsuppToWeightedL2 ω hω (φ p.1 - φ p.2), ⟨φ p.1 - φ p.2, rfl⟩⟩ := by
    apply Subtype.ext
    change (v p.1 : WeightedL2 ω hω) - (v p.2 : WeightedL2 ω hω) =
      finsuppToWeightedL2 ω hω (φ p.1 - φ p.2)
    rw [← hφ p.1, ← hφ p.2, map_sub]
  refine ⟨φ, hv_lim.congr fun n ↦ (hφ n).symm, ?_, ?_⟩
  · refine hv_E.congr fun n ↦ ?_
    simp only [RCLike.re_to_real, hv_eq n]
    exact G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc (φ n)
  · refine hv_cauchy.congr fun p ↦ ?_
    simp only [RCLike.re_to_real, sub_zero, one_mul, hsub_eq p]
    rw [G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc (φ p.1 - φ p.2)]

/-- The spectral bottom $\Lambda(G, \omega, c) := \sup \{ \lambda \in \mathbb{R} \mid
\Delta_{\omega, c} \ge \lambda I \}$ of the Friedrichs weighted graph Laplacian. -/
def spectralBottom {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) : ℝ :=
  sSup {r : ℝ | (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound r}

/-- Definitional unfolding of `SimpleGraph.spectralBottom`. -/
theorem spectralBottom_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.spectralBottom hω hc hc_nonneg =
      sSup {r : ℝ | (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound r} := by rfl

private lemma bddAbove_lowerBounds_friedrichsLaplacian [Nonempty V] {ω : V → ℝ}
    (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    BddAbove {r : ℝ | (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound r} := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let φ : V →₀ ℝ := Finsupp.single x₀ 1
  let u : (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
    ⟨finsuppToWeightedL2 ω hω φ,
      G.finsuppToWeightedL2_mem_friedrichsLaplacian_domain hω hc hc_nonneg φ⟩
  have hu_pos : 0 < ‖(u : WeightedL2 ω hω)‖ ^ 2 := by
    rw [weightedL2_norm_sq_eq_tsum, tsum_eq_sum (s := {x₀})]
    · simp only [Finset.sum_singleton, u, finsuppToWeightedL2_apply, φ, Finsupp.single_eq_same,
        one_pow, mul_one]
      exact pow_pos (hω x₀) 2
    · intro y hy
      simp only [u, finsuppToWeightedL2_apply, φ,
        Finsupp.single_eq_of_ne (Finset.notMem_singleton.mp hy), zero_pow two_ne_zero, mul_zero]
  refine ⟨⟪(u : WeightedL2 ω hω), G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ /
    ‖(u : WeightedL2 ω hω)‖ ^ 2, fun r hr ↦ ?_⟩
  exact (le_div_iff₀ hu_pos).mpr (hr.le_inner_real u)

/-- The spectral bottom of the Friedrichs weighted Laplacian is nonnegative. -/
theorem spectralBottom_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    0 ≤ G.spectralBottom hω hc hc_nonneg := by
  rw [spectralBottom_def]
  by_cases hV : Nonempty V
  · exact le_csSup (G.bddAbove_lowerBounds_friedrichsLaplacian hω hc hc_nonneg)
      (G.isNonnegative_friedrichsLaplacian hω hc hc_nonneg)
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    have huniv : {r : ℝ | (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound r} = Set.univ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, LinearPMap.hasLowerBound_real_iff]
      intro u
      have hu0 : (u : WeightedL2 ω hω) = 0 := weightedL2_ext fun x ↦ hE.elim x
      simp [hu0]
    rw [huniv, Real.sSup_univ]

/-- The Friedrichs Laplacian is bounded below by its spectral bottom `spectralBottom`. -/
theorem hasLowerBound_friedrichsLaplacian_spectralBottom {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound (G.spectralBottom hω hc hc_nonneg) := by
  rw [LinearPMap.hasLowerBound_real_iff]
  intro u
  by_cases hu : (u : WeightedL2 ω hω) = 0
  · simp [hu]
  · have hpos : 0 < ‖(u : WeightedL2 ω hω)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
    rw [← le_div_iff₀ hpos, spectralBottom_def]
    refine csSup_le ⟨0, G.isNonnegative_friedrichsLaplacian hω hc hc_nonneg⟩ fun r hr ↦ ?_
    exact (le_div_iff₀ hpos).mpr (hr.le_inner_real u)

/-- Rayleigh-quotient upper bound for `spectralBottom` on nonzero finitely supported functions. -/
theorem spectralBottom_le_rayleigh {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (φ : V →₀ ℝ) (hφ : finsuppToWeightedL2 ω hω φ ≠ 0) :
    G.spectralBottom hω hc hc_nonneg ≤
      ⟪finsuppToWeightedL2 ω hω φ,
        G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ /
        ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := by
  have hpos : 0 < ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ) 2
  rw [le_div_iff₀ hpos]
  have hlb := (G.hasLowerBound_friedrichsLaplacian_spectralBottom hω hc hc_nonneg).le_inner_real
    ⟨finsuppToWeightedL2 ω hω φ,
      G.finsuppToWeightedL2_mem_friedrichsLaplacian_domain hω hc hc_nonneg φ⟩
  simpa only [G.friedrichsLaplacian_apply_finsupp hω hc hc_nonneg φ,
    G.weightedLaplacianPMap_apply_finsupp ω hω c φ] using hlb

/-- Dirichlet-form Rayleigh upper bound for `spectralBottom` on nonzero finitely supported
functions. -/
theorem spectralBottom_le_dirichlet_div_norm_sq {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (φ : V →₀ ℝ)
    (hφ : finsuppToWeightedL2 ω hω φ ≠ 0) :
    G.spectralBottom hω hc hc_nonneg ≤
      ((1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2) /
        ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := by
  rw [← G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc φ]
  exact G.spectralBottom_le_rayleigh hω hc hc_nonneg φ hφ

end FriedrichsLaplacian

/-! ### 3. Real/Complex $\ell^2$ Bridge -/

section RealComplexLp

variable {V : Type*}

private lemma lp_norm_sq_eq_tsum_real (u : lp (fun _ : V ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun x ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private lemma lp_norm_sq_eq_tsum_complex (z : lp (fun _ : V ↦ ℂ) 2) :
    ‖z‖ ^ 2 = ∑' x : V, ‖z x‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) z z

private lemma lp_summable_sq_real (u : lp (fun _ : V ↦ ℝ) 2) :
    Summable (fun x : V ↦ (u x) ^ 2) :=
  (lp.summable_inner (𝕜 := ℝ) u u).congr fun x ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private lemma lp_summable_norm_sq_complex (z : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ ‖z x‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp z)
  simpa [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num] using h

private def ofRealLp : lp (fun _ : V ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : V ↦ ℂ) 2 where
  toFun u := ⟨fun x ↦ (u x : ℂ), by
    change Memℓp (fun x ↦ (u x : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (lp_summable_sq_real u).congr fun x ↦ ?_
    simp⟩
  map_add' _ _ := lp.ext <| funext fun _ ↦ Complex.ofReal_add _ _
  map_smul' _ _ := lp.ext <| funext fun _ ↦ Complex.ofReal_mul _ _
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [lp_norm_sq_eq_tsum_complex, lp_norm_sq_eq_tsum_real]
    exact tsum_congr fun x ↦ by change ‖(u x : ℂ)‖ ^ 2 = (u x) ^ 2; simp

private lemma ofRealLp_apply (u : lp (fun _ : V ↦ ℝ) 2) (x : V) : ofRealLp u x = (u x : ℂ) := rfl

private def reLpLM : lp (fun _ : V ↦ ℂ) 2 →ₗ[ℝ] lp (fun _ : V ↦ ℝ) 2 where
  toFun z := ⟨fun x ↦ (z x).re, by
    change Memℓp (fun x ↦ (z x).re) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      (lp_summable_norm_sq_complex z)
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z x)) 2⟩
  map_add' _ _ := lp.ext <| funext fun _ ↦ Complex.add_re _ _
  map_smul' _ _ := lp.ext <| funext fun _ ↦ by change ((_ : ℂ) * _).re = _ * _; simp

private def reLp : lp (fun _ : V ↦ ℂ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  reLpLM.mkContinuous 1 fun z ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      lp_norm_sq_eq_tsum_real, lp_norm_sq_eq_tsum_complex]
    exact Summable.tsum_le_tsum (fun x ↦ by
      change ((z x).re) ^ 2 ≤ ‖z x‖ ^ 2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z x)) 2)
      (lp_summable_sq_real _) (lp_summable_norm_sq_complex z)

private lemma reLp_apply (z : lp (fun _ : V ↦ ℂ) 2) (x : V) : reLp z x = (z x).re := rfl

private def imLpLM : lp (fun _ : V ↦ ℂ) 2 →ₗ[ℝ] lp (fun _ : V ↦ ℝ) 2 where
  toFun z := ⟨fun x ↦ (z x).im, by
    change Memℓp (fun x ↦ (z x).im) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      (lp_summable_norm_sq_complex z)
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (z x)) 2⟩
  map_add' _ _ := lp.ext <| funext fun _ ↦ Complex.add_im _ _
  map_smul' _ _ := lp.ext <| funext fun _ ↦ by change ((_ : ℂ) * _).im = _ * _; simp

private def imLp : lp (fun _ : V ↦ ℂ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  imLpLM.mkContinuous 1 fun z ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      lp_norm_sq_eq_tsum_real, lp_norm_sq_eq_tsum_complex]
    exact Summable.tsum_le_tsum (fun x ↦ by
      change ((z x).im) ^ 2 ≤ ‖z x‖ ^ 2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (z x)) 2)
      (lp_summable_sq_real _) (lp_summable_norm_sq_complex z)

private lemma imLp_apply (z : lp (fun _ : V ↦ ℂ) 2) (x : V) : imLp z x = (z x).im := rfl

private lemma reLp_ofRealLp (u : lp (fun _ : V ↦ ℝ) 2) : reLp (ofRealLp u) = u :=
  lp.ext <| funext fun _ ↦ rfl

private lemma imLp_ofRealLp (u : lp (fun _ : V ↦ ℝ) 2) : imLp (ofRealLp u) = 0 :=
  lp.ext <| funext fun _ ↦ rfl

private lemma reLp_I_smul_ofRealLp (u : lp (fun _ : V ↦ ℝ) 2) :
    reLp (Complex.I • ofRealLp u) = 0 :=
  lp.ext <| funext fun x ↦ by simp [reLp_apply, ofRealLp_apply]

private lemma imLp_I_smul_ofRealLp (u : lp (fun _ : V ↦ ℝ) 2) :
    imLp (Complex.I • ofRealLp u) = u :=
  lp.ext <| funext fun x ↦ by simp [imLp_apply, ofRealLp_apply]

private lemma reLp_smul_complex (c : ℂ) (z : lp (fun _ : V ↦ ℂ) 2) :
    reLp (c • z) = c.re • reLp z - c.im • imLp z :=
  lp.ext <| funext fun x ↦ by
    simp only [reLp_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Complex.mul_re, imLp_apply]

private lemma imLp_smul_complex (c : ℂ) (z : lp (fun _ : V ↦ ℂ) 2) :
    imLp (c • z) = c.re • imLp z + c.im • reLp z :=
  lp.ext <| funext fun x ↦ by
    simp only [imLp_apply, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Complex.mul_im, reLp_apply]

private lemma ofRealLp_reLp_add_I_smul_imLp (z : lp (fun _ : V ↦ ℂ) 2) :
    ofRealLp (reLp z) + Complex.I • ofRealLp (imLp z) = z :=
  lp.ext <| funext fun x ↦ by
    change ((z x).re : ℂ) + Complex.I * ((z x).im : ℂ) = z x
    rw [mul_comm, Complex.re_add_im]

private lemma lp_complex_ext_re_im {w z : lp (fun _ : V ↦ ℂ) 2}
    (hre : reLp w = reLp z) (him : imLp w = imLp z) : w = z :=
  lp.ext <| funext fun x ↦ Complex.ext
    (congrArg (fun f : lp (fun _ : V ↦ ℝ) 2 ↦ f x) hre)
    (congrArg (fun f : lp (fun _ : V ↦ ℝ) 2 ↦ f x) him)

private lemma norm_sq_eq_norm_reLp_sq_add_norm_imLp_sq (z : lp (fun _ : V ↦ ℂ) 2) :
    ‖z‖ ^ 2 = ‖reLp z‖ ^ 2 + ‖imLp z‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum_complex, lp_norm_sq_eq_tsum_real, lp_norm_sq_eq_tsum_real,
    ← (lp_summable_sq_real (reLp z)).tsum_add (lp_summable_sq_real (imLp z))]
  exact tsum_congr fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, reLp_apply, imLp_apply]; ring

private lemma inner_ofRealLp (u v : lp (fun _ : V ↦ ℝ) 2) :
    ⟪ofRealLp u, ofRealLp v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun x ↦ by simp [RCLike.inner_apply, ofRealLp_apply, mul_comm]

private lemma inner_eq_reLp_imLp (w z : lp (fun _ : V ↦ ℂ) 2) :
    ⟪w, z⟫_ℂ =
      ((⟪reLp w, reLp z⟫_ℝ + ⟪imLp w, imLp z⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪reLp w, imLp z⟫_ℝ - ⟪imLp w, reLp z⟫_ℝ : ℝ) : ℂ) := by
  conv_lhs => rw [← ofRealLp_reLp_add_I_smul_imLp w, ← ofRealLp_reLp_add_I_smul_imLp z]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ofRealLp, Complex.conj_I]
  push_cast
  linear_combination (⟪imLp w, imLp z⟫_ℝ : ℂ) * (-Complex.I_sq)

private def conjLp (z : lp (fun _ : V ↦ ℂ) 2) : lp (fun _ : V ↦ ℂ) 2 :=
  ⟨fun x ↦ star (z x), by
    change Memℓp (fun x ↦ star (z x)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (lp_summable_norm_sq_complex z).congr fun x ↦ by simp⟩

private lemma conjLp_apply (z : lp (fun _ : V ↦ ℂ) 2) (x : V) : conjLp z x = star (z x) := rfl

private lemma conjLp_conjLp (z : lp (fun _ : V ↦ ℂ) 2) : conjLp (conjLp z) = z :=
  lp.ext <| funext fun _ ↦ star_star _

private lemma conjLp_add (w z : lp (fun _ : V ↦ ℂ) 2) : conjLp (w + z) = conjLp w + conjLp z :=
  lp.ext <| funext fun _ ↦ star_add _ _

private lemma conjLp_smul (c : ℂ) (z : lp (fun _ : V ↦ ℂ) 2) :
    conjLp (c • z) = star c • conjLp z :=
  lp.ext <| funext fun x ↦ by change star (c * z x) = star c * star (z x); rw [star_mul']

private lemma norm_conjLp (z : lp (fun _ : V ↦ ℂ) 2) : ‖conjLp z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum_complex, lp_norm_sq_eq_tsum_complex]
  exact tsum_congr fun x ↦ by simp [conjLp_apply]

private lemma reLp_conjLp (z : lp (fun _ : V ↦ ℂ) 2) : reLp (conjLp z) = reLp z :=
  lp.ext <| funext fun _ ↦ Complex.conj_re _

private lemma imLp_conjLp (z : lp (fun _ : V ↦ ℂ) 2) : imLp (conjLp z) = -imLp z :=
  lp.ext <| funext fun _ ↦ Complex.conj_im _

private lemma conjLp_ofRealLp (u : lp (fun _ : V ↦ ℝ) 2) : conjLp (ofRealLp u) = ofRealLp u :=
  lp.ext <| funext fun _ ↦ Complex.conj_ofReal _

private lemma inner_conjLp (w z : lp (fun _ : V ↦ ℂ) 2) :
    ⟪conjLp w, conjLp z⟫_ℂ = star ⟪w, z⟫_ℂ := by
  rw [inner_eq_reLp_imLp, inner_eq_reLp_imLp, reLp_conjLp, reLp_conjLp, imLp_conjLp, imLp_conjLp]
  simp only [inner_neg_left, inner_neg_right, neg_neg, sub_neg_eq_add, map_add, map_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma ofRealLp_reLp_of_conjLp_eq_self {z : lp (fun _ : V ↦ ℂ) 2} (hz : conjLp z = z) :
    ofRealLp (reLp z) = z := by
  have him : imLp z = 0 := by
    refine lp.ext <| funext fun x ↦ ?_
    have h := congrArg (fun f : lp (fun _ : V ↦ ℝ) 2 ↦ f x) (congrArg imLp hz)
    rw [imLp_conjLp] at h
    simp only [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_zero, Pi.zero_apply] at h ⊢
    linarith
  simpa [him] using ofRealLp_reLp_add_I_smul_imLp z

private def conjConjCLM (T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ conjLp (T (conjLp z))
      map_add' := fun w z ↦ by rw [conjLp_add, map_add, conjLp_add]
      map_smul' := fun c z ↦ by
        rw [conjLp_smul, map_smul, conjLp_smul, star_star]; rfl }
    ‖T‖ fun z ↦ by
      change ‖conjLp (T (conjLp z))‖ ≤ ‖T‖ * ‖z‖
      rw [norm_conjLp, ← norm_conjLp z]
      exact ContinuousLinearMap.le_opNorm T (conjLp z)

private lemma conjConjCLM_apply (T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2)
    (z : lp (fun _ : V ↦ ℂ) 2) : conjConjCLM T z = conjLp (T (conjLp z)) := rfl

private lemma conjConjCLM_one :
    conjConjCLM (1 : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) = 1 :=
  ContinuousLinearMap.ext fun z ↦ by simp [conjConjCLM_apply, conjLp_conjLp]

private lemma conjConjCLM_mul (S T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    conjConjCLM (S * T) = conjConjCLM S * conjConjCLM T :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [conjConjCLM_apply, mul_apply_eq_comp, conjLp_conjLp]

private lemma conjConjCLM_add (S T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    conjConjCLM (S + T) = conjConjCLM S + conjConjCLM T :=
  ContinuousLinearMap.ext fun z ↦ by simp [conjConjCLM_apply, conjLp_add]

private lemma conjConjCLM_smul (c : ℂ) (T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    conjConjCLM (c • T) = star c • conjConjCLM T :=
  ContinuousLinearMap.ext fun z ↦ by simp [conjConjCLM_apply, conjLp_smul]

private lemma conjConjCLM_sub (S T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    conjConjCLM (S - T) = conjConjCLM S - conjConjCLM T := by
  have h := conjConjCLM_add S (-T)
  have hn : conjConjCLM (-T) = -conjConjCLM T := by
    simpa using conjConjCLM_smul (-1 : ℂ) T
  simpa [sub_eq_add_neg, hn] using h

private lemma continuous_conjConjCLM : Continuous (conjConjCLM (V := V)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun S T ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← conjConjCLM_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [conjConjCLM_apply, norm_conjLp, ← norm_conjLp z]
  exact ContinuousLinearMap.le_opNorm _ _

end RealComplexLp

/-! ### 4. Complexification and Real Bounded Borel Functional Calculus -/

section Complexification

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private def friedrichsLaplacianRealLp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    lp (fun _ : V ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  LinearPMap.unitaryConj (weightedL2Equiv ω hω) (G.friedrichsLaplacian hω hc hc_nonneg)

private lemma isSelfAdjoint_friedrichsLaplacianRealLp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    IsSelfAdjoint (G.friedrichsLaplacianRealLp hω hc hc_nonneg) :=
  (LinearPMap.isSelfAdjoint_unitaryConj_iff (weightedL2Equiv ω hω) _).mpr
    (G.isSelfAdjoint_friedrichsLaplacian hω hc hc_nonneg)

private lemma hasLowerBound_friedrichsLaplacianRealLp_iff {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (γ : ℝ) :
    (G.friedrichsLaplacianRealLp hω hc hc_nonneg).HasLowerBound γ ↔
      (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound γ :=
  LinearPMap.hasLowerBound_unitaryConj_iff (weightedL2Equiv ω hω) _ γ

private def complexifyDomain (A : lp (fun _ : V ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : V ↦ ℝ) 2) :
    Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) where
  carrier := {z | reLp z ∈ A.domain ∧ imLp z ∈ A.domain}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {w z} hw hz ↦
    ⟨by rw [map_add]; exact Submodule.add_mem _ hw.1 hz.1,
     by rw [map_add]; exact Submodule.add_mem _ hw.2 hz.2⟩
  smul_mem' := fun a {z} hz ↦
    ⟨by rw [reLp_smul_complex]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hz.1) (Submodule.smul_mem _ _ hz.2),
     by rw [imLp_smul_complex]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz.2)
          (Submodule.smul_mem _ _ hz.1)⟩

private def complexify (A : lp (fun _ : V ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : V ↦ ℝ) 2) :
    lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2 where
  domain := complexifyDomain A
  toFun :=
    { toFun := fun z ↦
        ofRealLp (A ⟨reLp (z : lp (fun _ : V ↦ ℂ) 2), z.2.1⟩) +
          Complex.I • ofRealLp (A ⟨imLp (z : lp (fun _ : V ↦ ℂ) 2), z.2.2⟩)
      map_add' := fun w z ↦ by
        let wr : A.domain := ⟨reLp w.1, w.2.1⟩
        let zr : A.domain := ⟨reLp z.1, z.2.1⟩
        let wi : A.domain := ⟨imLp w.1, w.2.2⟩
        let zi : A.domain := ⟨imLp z.1, z.2.2⟩
        have hr : (⟨reLp (w + z).1, (w + z).2.1⟩ : A.domain) = wr + zr :=
          Subtype.ext (map_add reLp w.1 z.1)
        have hi : (⟨imLp (w + z).1, (w + z).2.2⟩ : A.domain) = wi + zi :=
          Subtype.ext (map_add imLp w.1 z.1)
        refine lp_complex_ext_re_im ?_ ?_
        · rw [map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero, hr, A.map_add,
            map_add, map_add, map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero,
            reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero]
        · rw [map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add, hi, A.map_add,
            map_add, map_add, map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add,
            imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add]
      map_smul' := fun a z ↦ by
        let zr : A.domain := ⟨reLp z.1, z.2.1⟩
        let zi : A.domain := ⟨imLp z.1, z.2.2⟩
        have hr : (⟨reLp (a • z).1, (a • z).2.1⟩ : A.domain) =
            a.re • zr - a.im • zi := Subtype.ext (reLp_smul_complex a z.1)
        have hi : (⟨imLp (a • z).1, (a • z).2.2⟩ : A.domain) =
            a.re • zi + a.im • zr := Subtype.ext (imLp_smul_complex a z.1)
        refine lp_complex_ext_re_im ?_ ?_
        · rw [map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero, hr, A.map_sub, A.map_smul,
            A.map_smul, RingHom.id_apply, reLp_smul_complex, map_add, reLp_ofRealLp,
            reLp_I_smul_ofRealLp, add_zero, map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp,
            zero_add]
        · rw [map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add, hi, A.map_add, A.map_smul,
            A.map_smul, RingHom.id_apply, imLp_smul_complex, map_add, imLp_ofRealLp,
            imLp_I_smul_ofRealLp, zero_add, map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp,
            add_zero] }

/-- The complexification of `friedrichsLaplacian` acting on $\ell^2(V; \mathbb{C})$ via the
unitary weight conjugation $u(x) = \omega(x) f(x)$ and componentwise action on real and
imaginary parts. -/
def friedrichsLaplacianComplex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  complexify (G.friedrichsLaplacianRealLp hω hc hc_nonneg)

/-- Domain characterization of `friedrichsLaplacianComplex` in terms of real and imaginary parts
in `(G.friedrichsLaplacian hω hc hc_nonneg).domain`. -/
theorem mem_friedrichsLaplacianComplex_domain_iff {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (z : lp (fun _ : V ↦ ℂ) 2) :
    z ∈ (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain ↔
      ∃ (u v : (G.friedrichsLaplacian hω hc hc_nonneg).domain), ∀ x : V,
        z x = ((ω x * (u : WeightedL2 ω hω) x : ℝ) : ℂ) +
          Complex.I * ((ω x * (v : WeightedL2 ω hω) x : ℝ) : ℂ) := by
  constructor
  · intro hz
    have hu : (weightedL2Equiv ω hω).symm (reLp z) ∈
        (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
      (LinearPMap.mem_unitaryConj_domain_iff (U := weightedL2Equiv ω hω)).mp hz.1
    have hv : (weightedL2Equiv ω hω).symm (imLp z) ∈
        (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
      (LinearPMap.mem_unitaryConj_domain_iff (U := weightedL2Equiv ω hω)).mp hz.2
    refine ⟨⟨_, hu⟩, ⟨_, hv⟩, fun x ↦ ?_⟩
    simp only [weightedL2Equiv_symm_apply, reLp_apply, imLp_apply, mul_div_cancel₀ _ (hω x).ne']
    rw [mul_comm Complex.I, Complex.re_add_im]
  · rintro ⟨u, v, huv⟩
    have hre : reLp z = weightedL2Equiv ω hω (u : WeightedL2 ω hω) := lp.ext <| funext fun x ↦ by
      rw [reLp_apply, huv x, weightedL2Equiv_apply]; simp
    have him : imLp z = weightedL2Equiv ω hω (v : WeightedL2 ω hω) := lp.ext <| funext fun x ↦ by
      rw [imLp_apply, huv x, weightedL2Equiv_apply]; simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact (LinearPMap.mem_unitaryConj_domain_iff (U := weightedL2Equiv ω hω)).mpr (by simp)
    · rw [him]
      exact (LinearPMap.mem_unitaryConj_domain_iff (U := weightedL2Equiv ω hω)).mpr (by simp)

/-- Action of `friedrichsLaplacianComplex` on a domain vector expressed via its real and imaginary
parts in `(G.friedrichsLaplacian hω hc hc_nonneg).domain`. -/
theorem friedrichsLaplacianComplex_apply_eq {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (z : (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain)
    (u v : (G.friedrichsLaplacian hω hc hc_nonneg).domain)
    (huv : ∀ x : V, (z : lp (fun _ : V ↦ ℂ) 2) x =
      ((ω x * (u : WeightedL2 ω hω) x : ℝ) : ℂ) +
        Complex.I * ((ω x * (v : WeightedL2 ω hω) x : ℝ) : ℂ)) (x : V) :
    (G.friedrichsLaplacianComplex hω hc hc_nonneg z) x =
      ((ω x * (G.friedrichsLaplacian hω hc hc_nonneg u) x : ℝ) : ℂ) +
        Complex.I * ((ω x * (G.friedrichsLaplacian hω hc hc_nonneg v) x : ℝ) : ℂ) := by
  have hre : reLp (z : lp (fun _ : V ↦ ℂ) 2) = weightedL2Equiv ω hω (u : WeightedL2 ω hω) :=
    lp.ext <| funext fun y ↦ by rw [reLp_apply, huv y, weightedL2Equiv_apply]; simp
  have him : imLp (z : lp (fun _ : V ↦ ℂ) 2) = weightedL2Equiv ω hω (v : WeightedL2 ω hω) :=
    lp.ext <| funext fun y ↦ by rw [imLp_apply, huv y, weightedL2Equiv_apply]; simp
  change (ofRealLp (G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨reLp z.1, z.2.1⟩) +
      Complex.I • ofRealLp (G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨imLp z.1, z.2.2⟩)) x = _
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofRealLp_apply]
  have hAr : G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨reLp z.1, z.2.1⟩ =
      weightedL2Equiv ω hω (G.friedrichsLaplacian hω hc hc_nonneg u) := by
    change LinearPMap.unitaryConj (weightedL2Equiv ω hω) (G.friedrichsLaplacian hω hc hc_nonneg)
      ⟨reLp z.1, z.2.1⟩ = _
    rw [LinearPMap.unitaryConj_apply]
    congr 1; apply congrArg (G.friedrichsLaplacian hω hc hc_nonneg)
    exact Subtype.ext (by dsimp only; rw [hre, LinearIsometryEquiv.symm_apply_apply])
  have hAi : G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨imLp z.1, z.2.2⟩ =
      weightedL2Equiv ω hω (G.friedrichsLaplacian hω hc hc_nonneg v) := by
    change LinearPMap.unitaryConj (weightedL2Equiv ω hω) (G.friedrichsLaplacian hω hc hc_nonneg)
      ⟨imLp z.1, z.2.2⟩ = _
    rw [LinearPMap.unitaryConj_apply]
    congr 1; apply congrArg (G.friedrichsLaplacian hω hc hc_nonneg)
    exact Subtype.ext (by dsimp only; rw [him, LinearIsometryEquiv.symm_apply_apply])
  rw [hAr, hAi, weightedL2Equiv_apply, weightedL2Equiv_apply]

private lemma reLp_friedrichsLaplacianComplex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (z : (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain) :
    reLp (G.friedrichsLaplacianComplex hω hc hc_nonneg z) =
      G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨reLp z.1, z.2.1⟩ := by
  change reLp (ofRealLp _ + Complex.I • ofRealLp _) = _
  rw [map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero]

private lemma imLp_friedrichsLaplacianComplex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (z : (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain) :
    imLp (G.friedrichsLaplacianComplex hω hc hc_nonneg z) =
      G.friedrichsLaplacianRealLp hω hc hc_nonneg ⟨imLp z.1, z.2.2⟩ := by
  change imLp (ofRealLp _ + Complex.I • ofRealLp _) = _
  rw [map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add]

/-- The complexified Friedrichs Laplacian is self-adjoint on $\ell^2(V; \mathbb{C})$. -/
theorem isSelfAdjoint_friedrichsLaplacianComplex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    IsSelfAdjoint (G.friedrichsLaplacianComplex hω hc hc_nonneg) := by
  let A := G.friedrichsLaplacianRealLp hω hc hc_nonneg
  have hAsa : IsSelfAdjoint A := G.isSelfAdjoint_friedrichsLaplacianRealLp hω hc hc_nonneg
  have hAsym : A.IsFormalAdjoint A := hAsa.isFormalAdjoint
  have hsym : (G.friedrichsLaplacianComplex hω hc hc_nonneg).IsFormalAdjoint
      (G.friedrichsLaplacianComplex hω hc hc_nonneg) := fun w z ↦ by
    rw [inner_eq_reLp_imLp, inner_eq_reLp_imLp,
      G.reLp_friedrichsLaplacianComplex, G.imLp_friedrichsLaplacianComplex,
      G.reLp_friedrichsLaplacianComplex, G.imLp_friedrichsLaplacianComplex,
      hAsym ⟨reLp w.1, w.2.1⟩ ⟨reLp z.1, z.2.1⟩,
      hAsym ⟨imLp w.1, w.2.2⟩ ⟨imLp z.1, z.2.2⟩,
      hAsym ⟨reLp w.1, w.2.1⟩ ⟨imLp z.1, z.2.2⟩,
      hAsym ⟨imLp w.1, w.2.2⟩ ⟨reLp z.1, z.2.1⟩]
  have hsurjA : Function.Surjective
      (fun x : A.domain ↦ A x - (-1 : ℝ) • (x : lp (fun _ : V ↦ ℝ) 2)) := by
    intro y
    obtain ⟨u, hu⟩ := LinearPMap.surjective_friedrichsExtension_sub_smul
      (G.weightedLaplacianPMap ω hω c) (G.dense_weightedLaplacianPMap_domain ω hω c)
      (G.isFormalAdjoint_weightedLaplacianPMap hω hc)
      (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg)
      ((weightedL2Equiv ω hω).symm y)
    have hmem : weightedL2Equiv ω hω (u : WeightedL2 ω hω) ∈ A.domain := by
      change weightedL2Equiv ω hω (u : WeightedL2 ω hω) ∈
        (LinearPMap.unitaryConj (weightedL2Equiv ω hω)
          (G.friedrichsLaplacian hω hc hc_nonneg)).domain
      rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_apply_apply]
      exact u.2
    refine ⟨⟨weightedL2Equiv ω hω (u : WeightedL2 ω hω), hmem⟩, ?_⟩
    dsimp only
    have hAu : A ⟨weightedL2Equiv ω hω (u : WeightedL2 ω hω), hmem⟩ =
        weightedL2Equiv ω hω (G.friedrichsLaplacian hω hc hc_nonneg u) := by
      change LinearPMap.unitaryConj (weightedL2Equiv ω hω) (G.friedrichsLaplacian hω hc hc_nonneg)
        ⟨weightedL2Equiv ω hω (u : WeightedL2 ω hω), hmem⟩ = _
      rw [LinearPMap.unitaryConj_apply]
      congr 1
    rw [hAu, ← map_smul, ← map_sub]
    dsimp only at hu
    rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num, RCLike.ofReal_real_eq_id, id_eq] at hu
    exact (congrArg (weightedL2Equiv ω hω) hu).trans (LinearIsometryEquiv.apply_symm_apply _ _)
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym (μ := -1) fun w ↦ ?_
  obtain ⟨x, hx⟩ := hsurjA (reLp w)
  obtain ⟨y, hy⟩ := hsurjA (imLp w)
  dsimp only at hx hy
  have hz : ofRealLp (x : lp (fun _ : V ↦ ℝ) 2) +
      Complex.I • ofRealLp (y : lp (fun _ : V ↦ ℝ) 2) ∈
      (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain := by
    refine ⟨?_, ?_⟩
    · rw [map_add, reLp_ofRealLp, reLp_I_smul_ofRealLp, add_zero]; exact x.2
    · rw [map_add, imLp_ofRealLp, imLp_I_smul_ofRealLp, zero_add]; exact y.2
  refine ⟨⟨_, hz⟩, lp_complex_ext_re_im ?_ ?_⟩
  · rw [map_sub, G.reLp_friedrichsLaplacianComplex, reLp_smul_complex]
    simpa [reLp_ofRealLp, reLp_I_smul_ofRealLp, imLp_ofRealLp, imLp_I_smul_ofRealLp] using hx
  · rw [map_sub, G.imLp_friedrichsLaplacianComplex, imLp_smul_complex]
    simpa [reLp_ofRealLp, reLp_I_smul_ofRealLp, imLp_ofRealLp, imLp_I_smul_ofRealLp] using hy

/-- The complexified Friedrichs Laplacian has the exact same real lower bounds as the real
Friedrichs Laplacian. -/
theorem hasLowerBound_friedrichsLaplacianComplex_iff {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (γ : ℝ) :
    (G.friedrichsLaplacianComplex hω hc hc_nonneg).HasLowerBound γ ↔
      (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound γ := by
  rw [← G.hasLowerBound_friedrichsLaplacianRealLp_iff hω hc hc_nonneg γ]
  constructor
  · intro hC
    rw [LinearPMap.hasLowerBound_real_iff]
    intro x
    have hmem : ofRealLp (x : lp (fun _ : V ↦ ℝ) 2) ∈
        (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain :=
      ⟨by rw [reLp_ofRealLp]; exact x.2, by rw [imLp_ofRealLp]; exact Submodule.zero_mem _⟩
    have h := hC ⟨ofRealLp (x : lp (fun _ : V ↦ ℝ) 2), hmem⟩
    rw [ofRealLp.norm_map, RCLike.re_to_complex, inner_eq_reLp_imLp,
      G.reLp_friedrichsLaplacianComplex, G.imLp_friedrichsLaplacianComplex] at h
    have hre : (⟨reLp (ofRealLp (x : lp (fun _ : V ↦ ℝ) 2)), hmem.1⟩ :
        (G.friedrichsLaplacianRealLp hω hc hc_nonneg).domain) = x := Subtype.ext (reLp_ofRealLp _)
    have him : (⟨imLp (ofRealLp (x : lp (fun _ : V ↦ ℝ) 2)), hmem.2⟩ :
        (G.friedrichsLaplacianRealLp hω hc hc_nonneg).domain) = 0 := Subtype.ext (imLp_ofRealLp _)
    rw [hre, him, reLp_ofRealLp, imLp_ofRealLp] at h
    simpa using h
  · intro hR z
    rw [norm_sq_eq_norm_reLp_sq_add_norm_imLp_sq, RCLike.re_to_complex, inner_eq_reLp_imLp,
      G.reLp_friedrichsLaplacianComplex, G.imLp_friedrichsLaplacianComplex]
    have h1 := hR.le_inner_real ⟨reLp z.1, z.2.1⟩
    have h2 := hR.le_inner_real ⟨imLp z.1, z.2.2⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    linarith

/-- The complexified Friedrichs Laplacian is nonnegative. -/
theorem isNonnegative_friedrichsLaplacianComplex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    (G.friedrichsLaplacianComplex hω hc hc_nonneg).IsNonnegative :=
  (G.hasLowerBound_friedrichsLaplacianComplex_iff hω hc hc_nonneg 0).mpr
    (G.isNonnegative_friedrichsLaplacian hω hc hc_nonneg)

/-- On any nonempty locally finite weighted graph, `spectralBottom` equals the infimum of the
spectrum of the complexified Friedrichs Laplacian $\Delta_{\omega, c, \mathbb{C}}$. -/
theorem spectralBottom_eq_inf_spectrum [Nonempty V] {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.spectralBottom hω hc hc_nonneg =
      sInf {r : ℝ | (r : ℂ) ∈ (G.friedrichsLaplacianComplex hω hc hc_nonneg).spectrum} := by
  classical
  let A := G.friedrichsLaplacianComplex hω hc hc_nonneg
  have hAsa : IsSelfAdjoint A := G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg
  have hnt : Nontrivial (lp (fun _ : V ↦ ℂ) 2) := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    refine ⟨⟨lp.single 2 x₀ (1 : ℂ), 0, fun h ↦ ?_⟩⟩
    have := congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f x₀) h
    simp at this
  have hspec_eq : A.realSpectrum = {r : ℝ | (r : ℂ) ∈ A.spectrum} :=
    Set.ext fun _ ↦ LinearPMap.mem_realSpectrum_iff
  have hne : ({r : ℝ | (r : ℂ) ∈ A.spectrum}).Nonempty := by
    rw [← hspec_eq]; exact LinearPMap.nonempty_realSpectrum hAsa
  have hbdd : BddBelow {r : ℝ | (r : ℂ) ∈ A.spectrum} := by
    refine ⟨0, fun r hr ↦ ?_⟩
    exact (LinearPMap.hasLowerBound_iff_forall_realSpectrum hAsa 0).mp
      (G.isNonnegative_friedrichsLaplacianComplex hω hc hc_nonneg) r (hspec_eq.symm ▸ hr)
  have hset : {r : ℝ | (G.friedrichsLaplacian hω hc hc_nonneg).HasLowerBound r} =
      lowerBounds {r : ℝ | (r : ℂ) ∈ A.spectrum} := by
    ext r
    rw [Set.mem_ofPred_eq, ← G.hasLowerBound_friedrichsLaplacianComplex_iff hω hc hc_nonneg r,
      LinearPMap.hasLowerBound_iff_forall_realSpectrum hAsa r, hspec_eq]
    rfl
  rw [spectralBottom_def, hset]
  exact IsGreatest.csSup_eq ⟨fun r hr ↦ csInf_le hbdd hr, fun r hr ↦ le_csInf hne hr⟩

private lemma conjLp_mem_friedrichsLaplacianComplex_domain {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {z : lp (fun _ : V ↦ ℂ) 2} (hz : z ∈ (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain) :
    conjLp z ∈ (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain :=
  ⟨by rw [reLp_conjLp]; exact hz.1, by rw [imLp_conjLp]; exact Submodule.neg_mem _ hz.2⟩

private lemma friedrichsLaplacianComplex_conjLp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (z : (G.friedrichsLaplacianComplex hω hc hc_nonneg).domain) :
    G.friedrichsLaplacianComplex hω hc hc_nonneg
        ⟨conjLp (z : lp (fun _ : V ↦ ℂ) 2),
          G.conjLp_mem_friedrichsLaplacianComplex_domain hω hc hc_nonneg z.2⟩ =
      conjLp (G.friedrichsLaplacianComplex hω hc hc_nonneg z) := by
  refine lp_complex_ext_re_im ?_ ?_
  · rw [G.reLp_friedrichsLaplacianComplex]
    conv_rhs => rw [reLp_conjLp, G.reLp_friedrichsLaplacianComplex]
    exact congrArg _ (Subtype.ext (reLp_conjLp z.1))
  · rw [G.imLp_friedrichsLaplacianComplex]
    let zi : (G.friedrichsLaplacianRealLp hω hc hc_nonneg).domain := ⟨imLp z.1, z.2.2⟩
    have hneg : -(G.friedrichsLaplacianRealLp hω hc hc_nonneg zi) =
        G.friedrichsLaplacianRealLp hω hc hc_nonneg (-zi) :=
      ((G.friedrichsLaplacianRealLp hω hc hc_nonneg).map_neg zi).symm
    conv_rhs => rw [imLp_conjLp, G.imLp_friedrichsLaplacianComplex]
    exact (congrArg _ (Subtype.ext (imLp_conjLp z.1))).trans hneg.symm

/-- The Borel spectral projection-valued measure of `friedrichsLaplacianComplex` on $\mathbb{R}$. -/
def friedrichsSpectralPVM {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    ProjValMeasure ℝ (lp (fun _ : V ↦ ℂ) 2) :=
  (G.friedrichsLaplacianComplex hω hc hc_nonneg).realSpectralPVM
    (G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg)

/-- Definitional unfolding of `SimpleGraph.friedrichsSpectralPVM`. -/
theorem friedrichsSpectralPVM_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.friedrichsSpectralPVM hω hc hc_nonneg =
      (G.friedrichsLaplacianComplex hω hc hc_nonneg).realSpectralPVM
        (G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg) := by rfl

/-- The spectral measure of `friedrichsLaplacianComplex` is supported on $[\Lambda, \infty)$. -/
theorem friedrichsSpectralPVM_ae_ge_spectralBottom {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    ∀ᶠ r in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae, G.spectralBottom hω hc hc_nonneg ≤ r := by
  let A := G.friedrichsLaplacianComplex hω hc hc_nonneg
  have hAsa := G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg
  have hlb : A.HasLowerBound (G.spectralBottom hω hc hc_nonneg) :=
    (G.hasLowerBound_friedrichsLaplacianComplex_iff hω hc hc_nonneg _).mpr
      (G.hasLowerBound_friedrichsLaplacian_spectralBottom hω hc hc_nonneg)
  have hproj : (G.friedrichsSpectralPVM hω hc hc_nonneg).proj
      (Set.Iio (G.spectralBottom hω hc hc_nonneg)) measurableSet_Iio = 0 := by
    rw [friedrichsSpectralPVM_def, ← LinearPMap.spectralPVM_eq_realSpectralPVM hAsa]
    exact (LinearPMap.hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero hAsa _).mp hlb
  have hmem := ((G.friedrichsSpectralPVM hω hc hc_nonneg).proj_eq_zero_iff_compl_mem_ae
    (Set.Iio (G.spectralBottom hω hc hc_nonneg)) measurableSet_Iio).mp hproj
  rwa [Set.compl_Iio] at hmem

/-- The spectral measure of `friedrichsLaplacianComplex` is supported on $[0, \infty)$. -/
theorem friedrichsSpectralPVM_ae_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    ∀ᶠ r in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae, (0 : ℝ) ≤ r := by
  filter_upwards [G.friedrichsSpectralPVM_ae_ge_spectralBottom hω hc hc_nonneg] with r hr
  exact (G.spectralBottom_nonneg hω hc hc_nonneg).trans hr

private lemma conjConjCLM_integral_star_friedrichsSpectralPVM {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) (f : BoundedBorelFunction ℝ) :
    conjConjCLM ((G.friedrichsSpectralPVM hω hc hc_nonneg).integral (star f)) =
      (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f := by
  let A := G.friedrichsLaplacianComplex hω hc hc_nonneg
  have hAsa := G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg
  let P := G.friedrichsSpectralPVM hω hc hc_nonneg
  let Q : ProjValMeasure ℝ (lp (fun _ : V ↦ ℂ) 2) :=
    { proj := fun B hB ↦ conjConjCLM (P.proj B hB)
      diag := fun ξ ↦ P.diag (conjLp ξ)
      diag_finite := fun ξ ↦ P.diag_finite (conjLp ξ)
      inner_proj := fun B hB ξ ↦ by
        rw [conjConjCLM_apply]
        calc ⟪ξ, conjLp (P.proj B hB (conjLp ξ))⟫_ℂ
            = star ⟪conjLp ξ, P.proj B hB (conjLp ξ)⟫_ℂ := by
                rw [← inner_conjLp, conjLp_conjLp]
          _ = star ((((P.diag (conjLp ξ)) B).toReal : ℝ) : ℂ) := by rw [P.inner_proj B hB]
          _ = (((P.diag (conjLp ξ)) B).toReal : ℂ) := Complex.conj_ofReal _
      proj_univ := by rw [P.proj_univ]; exact conjConjCLM_one
      proj_inter := fun B₁ B₂ hB₁ hB₂ ↦ by rw [← conjConjCLM_mul, P.proj_inter] }
  have hQint : ∀ g : BoundedBorelFunction ℝ, conjConjCLM (P.integral (star g)) = Q.integral g := by
    intro g
    have hcont : Continuous (fun h : BoundedBorelFunction ℝ ↦ conjConjCLM (P.integral (star h))) :=
      continuous_conjConjCLM.comp (P.continuous_integral.comp continuous_star)
    refine congrFun (Q.eq_integral_of_continuous hcont fun s ↦ ?_) g
    rw [map_star, P.integral_ofSimpleFunc, Q.integral_ofSimpleFunc, star_sum]
    have hsum : ∀ (S : Finset ℂ) (F : ℂ → (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2)),
        conjConjCLM (∑ a ∈ S, F a) = ∑ a ∈ S, conjConjCLM (F a) := by
      intro S F; classical
      induction S using Finset.induction_on with
      | empty =>
          ext z x; simp [conjConjCLM_apply, conjLp_apply]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, conjConjCLM_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [star_smul, (P.isSelfAdjoint_proj _ _).star_eq, conjConjCLM_smul, star_star]
  have hQP : Q = P := by
    have hnegI : (-Complex.I).im ≠ 0 := by simp
    have hposI : (Complex.I).im ≠ 0 := by simp
    rw [show P = A.realSpectralPVM hAsa from G.friedrichsSpectralPVM_def hω hc hc_nonneg]
    refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hAsa (hz := hnegI) ?_
    rw [← hQint]
    have hstar : star (ProjValMeasure.resolventSymbol (-Complex.I) hnegI) =
        ProjValMeasure.resolventSymbol Complex.I hposI := by
      ext r
      simp only [BoundedBorelFunction.star_apply, ProjValMeasure.resolventSymbol_apply,
        Complex.star_def, map_inv₀, map_sub, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [hstar, show P = A.realSpectralPVM hAsa from G.friedrichsSpectralPVM_def hω hc hc_nonneg,
      ← LinearPMap.resolvent_eq_integral_realSpectralPVM hAsa hposI]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [conjConjCLM_apply]
    let u : A.domain := ⟨A.resolvent Complex.I (conjLp y),
      LinearPMap.resolvent_mem_domain (hAsa.mem_resolventSet_of_im_ne_zero hposI) (conjLp y)⟩
    have hu_eq : Complex.I • (u : lp (fun _ : V ↦ ℂ) 2) - A u = conjLp y :=
      LinearPMap.smul_sub_apply_resolvent (hAsa.mem_resolventSet_of_im_ne_zero hposI) (conjLp y)
    have hcu_mem : conjLp (u : lp (fun _ : V ↦ ℂ) 2) ∈ A.domain :=
      G.conjLp_mem_friedrichsLaplacianComplex_domain hω hc hc_nonneg u.2
    have hcu_eq :
        (-Complex.I) • conjLp (u : lp (fun _ : V ↦ ℂ) 2) - A ⟨conjLp u.1, hcu_mem⟩ = y := by
      rw [G.friedrichsLaplacianComplex_conjLp hω hc hc_nonneg u,
        show (-Complex.I) • conjLp u.1 = conjLp (Complex.I • u.1) by
          rw [conjLp_smul, Complex.star_def, Complex.conj_I],
        show conjLp (Complex.I • u.1) - conjLp (A u) = conjLp (Complex.I • u.1 - A u) by
          exact lp.ext <| funext fun v ↦ by
            simp only [lp.coeFn_sub, Pi.sub_apply, conjLp_apply, star_sub],
        hu_eq, conjLp_conjLp]
    have hsol := LinearPMap.resolvent_smul_sub_apply hAsa.neg_I_mem_resolventSet
      ⟨conjLp u.1, hcu_mem⟩
    rw [hcu_eq] at hsol
    exact hsol.symm
  rw [hQint f, hQP]

private lemma conjLp_integral_friedrichsSpectralPVM {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) (z : lp (fun _ : V ↦ ℂ) 2) :
    conjLp ((G.friedrichsSpectralPVM hω hc hc_nonneg).integral f z) =
      (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f (conjLp z) := by
  have h := congrArg (fun T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 ↦ T (conjLp z))
    (G.conjConjCLM_integral_star_friedrichsSpectralPVM hω hc hc_nonneg f)
  simpa only [hf, conjConjCLM_apply, conjLp_conjLp] using h

/-- The real bounded Borel functional calculus operator $f(\Delta_{\omega, c})$ on
`WeightedL2 ω hω`, obtained by restricting `(G.friedrichsSpectralPVM hω hc hc_nonneg).integral f`
to real vectors via `weightedL2Equiv`. -/
def friedrichsBorelOp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (f : BoundedBorelFunction ℝ) : WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω :=
  (weightedL2Equiv ω hω).symm.toLinearIsometry.toContinuousLinearMap.comp
    (reLp.comp ((((G.friedrichsSpectralPVM hω hc hc_nonneg).integral f).restrictScalars ℝ).comp
      (ofRealLp.toContinuousLinearMap.comp
        (weightedL2Equiv ω hω).toLinearIsometry.toContinuousLinearMap)))

private lemma friedrichsBorelOp_apply_eq {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (f : BoundedBorelFunction ℝ) (u : WeightedL2 ω hω) :
    G.friedrichsBorelOp hω hc hc_nonneg f u =
      (weightedL2Equiv ω hω).symm
        (reLp ((G.friedrichsSpectralPVM hω hc hc_nonneg).integral f
          (ofRealLp (weightedL2Equiv ω hω u)))) := rfl

private lemma ofRealLp_weightedL2Equiv_friedrichsBorelOp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) (u : WeightedL2 ω hω) :
    ofRealLp (weightedL2Equiv ω hω (G.friedrichsBorelOp hω hc hc_nonneg f u)) =
      (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f (ofRealLp (weightedL2Equiv ω hω u)) := by
  rw [friedrichsBorelOp_apply_eq, LinearIsometryEquiv.apply_symm_apply]
  refine ofRealLp_reLp_of_conjLp_eq_self ?_
  rw [G.conjLp_integral_friedrichsSpectralPVM hω hc hc_nonneg hf, conjLp_ofRealLp]

/-- Spectral almost-everywhere congruence for `friedrichsBorelOp`. -/
theorem friedrichsBorelOp_congr_ae {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f g : BoundedBorelFunction ℝ}
    (h : ⇑f =ᶠ[(G.friedrichsSpectralPVM hω hc hc_nonneg).ae] ⇑g) :
    G.friedrichsBorelOp hω hc hc_nonneg f = G.friedrichsBorelOp hω hc hc_nonneg g := by
  ext u x
  rw [friedrichsBorelOp_apply_eq, friedrichsBorelOp_apply_eq,
    (G.friedrichsSpectralPVM hω hc hc_nonneg).integral_congr_ae h]

/-- The constant symbol $1$ maps to the identity operator under `friedrichsBorelOp`. -/
@[simp]
theorem friedrichsBorelOp_one {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    G.friedrichsBorelOp hω hc hc_nonneg 1 = ContinuousLinearMap.id ℝ (WeightedL2 ω hω) := by
  ext u x
  rw [friedrichsBorelOp_apply_eq, map_one, one_apply_eq_self, reLp_ofRealLp,
    LinearIsometryEquiv.symm_apply_apply]; rfl

/-- Negation commutes with `friedrichsBorelOp`. -/
theorem friedrichsBorelOp_neg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (f : BoundedBorelFunction ℝ) :
    G.friedrichsBorelOp hω hc hc_nonneg (-f) = -G.friedrichsBorelOp hω hc hc_nonneg f := by
  ext u x
  rw [friedrichsBorelOp_apply_eq, map_neg, neg_apply, map_neg, map_neg]
  rfl

/-- Subtraction commutes with `friedrichsBorelOp`. -/
theorem friedrichsBorelOp_sub {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (f g : BoundedBorelFunction ℝ) :
    G.friedrichsBorelOp hω hc hc_nonneg (f - g) =
      G.friedrichsBorelOp hω hc hc_nonneg f - G.friedrichsBorelOp hω hc hc_nonneg g := by
  ext u x
  rw [friedrichsBorelOp_apply_eq, map_sub, sub_apply, map_sub, map_sub]
  rfl

/-- Real scalar multiplication commutes with `friedrichsBorelOp`. -/
theorem friedrichsBorelOp_real_smul {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (r : ℝ) (f : BoundedBorelFunction ℝ) :
    G.friedrichsBorelOp hω hc hc_nonneg ((r : ℂ) • f) =
      r • G.friedrichsBorelOp hω hc hc_nonneg f := by
  ext u x
  rw [friedrichsBorelOp_apply_eq, map_smul, smul_apply,
    show ((r : ℂ) • (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f
      (ofRealLp (weightedL2Equiv ω hω u))) =
      r • (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f
        (ofRealLp (weightedL2Equiv ω hω u)) from (algebraMap_smul ℂ r _).symm,
    map_smul, map_smul]
  rfl

/-- Multiplicativity of `friedrichsBorelOp` on real-valued bounded Borel symbols. -/
theorem friedrichsBorelOp_mul {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f g : BoundedBorelFunction ℝ} (hg : star g = g) :
    G.friedrichsBorelOp hω hc hc_nonneg (f * g) =
      (G.friedrichsBorelOp hω hc hc_nonneg f).comp (G.friedrichsBorelOp hω hc hc_nonneg g) := by
  ext u x
  rw [ContinuousLinearMap.comp_apply, friedrichsBorelOp_apply_eq, friedrichsBorelOp_apply_eq,
    G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hg u, map_mul, mul_apply_eq_comp]

/-- Symmetry of `friedrichsBorelOp` for real-valued bounded Borel symbols. -/
theorem friedrichsBorelOp_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) (u v : WeightedL2 ω hω) :
    ⟪G.friedrichsBorelOp hω hc hc_nonneg f u, v⟫_ℝ =
      ⟪u, G.friedrichsBorelOp hω hc hc_nonneg f v⟫_ℝ := by
  rw [← Complex.ofReal_inj]
  have h1 : (⟪G.friedrichsBorelOp hω hc hc_nonneg f u, v⟫_ℝ : ℂ) =
      ⟪(G.friedrichsSpectralPVM hω hc hc_nonneg).integral f (ofRealLp (weightedL2Equiv ω hω u)),
        ofRealLp (weightedL2Equiv ω hω v)⟫_ℂ := by
    rw [← G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hf u, inner_ofRealLp,
      (weightedL2Equiv ω hω).inner_map_map]
  have h2 : (⟪u, G.friedrichsBorelOp hω hc hc_nonneg f v⟫_ℝ : ℂ) =
      ⟪ofRealLp (weightedL2Equiv ω hω u),
        (G.friedrichsSpectralPVM hω hc hc_nonneg).integral f
          (ofRealLp (weightedL2Equiv ω hω v))⟫_ℂ := by
    rw [← G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hf v, inner_ofRealLp,
      (weightedL2Equiv ω hω).inner_map_map]
  rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, hf]

/-- Spectral almost-everywhere operator norm bound for `friedrichsBorelOp`. -/
theorem norm_friedrichsBorelOp_le_of_ae {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ r in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae, ‖f r‖ ≤ M) :
    ‖G.friedrichsBorelOp hω hc hc_nonneg f‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
  let P := G.friedrichsSpectralPVM hω hc hc_nonneg
  let z := ofRealLp (weightedL2Equiv ω hω u)
  have hnorm : ‖G.friedrichsBorelOp hω hc hc_nonneg f u‖ = ‖P.integral f z‖ := by
    rw [← (weightedL2Equiv ω hω).norm_map, ← ofRealLp.norm_map,
      G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hf u]
  have hz : ‖z‖ = ‖u‖ := by rw [ofRealLp.norm_map, (weightedL2Equiv ω hω).norm_map]
  rw [hnorm, ← hz]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [P.norm_sq_integral_apply, mul_pow]
  calc ∫ r, ‖f r‖ ^ 2 ∂(P.diag z)
      ≤ ∫ _, M ^ 2 ∂(P.diag z) := by
        refine integral_mono_ae
          (Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
            (Eventually.of_forall fun r ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm r) 2))
          (integrable_const _) ?_
        filter_upwards [P.ae_diag_of_ae z hbound] with r hr
        exact pow_le_pow_left₀ (norm_nonneg _) hr 2
    _ = M ^ 2 * ‖z‖ ^ 2 := by rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]

/-- Domain inclusion and operator application for `friedrichsBorelOp`: if $r f(r) = g(r)$
spectrally almost everywhere for real-valued bounded Borel symbols $f, g$, then
$f(\Delta_{\omega, c}) u \in D(\Delta_{\omega, c})$ and
$\Delta_{\omega, c} (f(\Delta_{\omega, c}) u) = g(\Delta_{\omega, c}) u$. -/
theorem friedrichsBorelOp_mem_domain_and_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f g : BoundedBorelFunction ℝ} (hf : star f = f) (hg : star g = g)
    (hfg : ∀ᶠ r : ℝ in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae, (r : ℂ) * f r = g r)
    (u : WeightedL2 ω hω) :
    ∃ hmem : G.friedrichsBorelOp hω hc hc_nonneg f u ∈
        (G.friedrichsLaplacian hω hc hc_nonneg).domain,
      G.friedrichsLaplacian hω hc hc_nonneg ⟨G.friedrichsBorelOp hω hc hc_nonneg f u, hmem⟩ =
        G.friedrichsBorelOp hω hc hc_nonneg g u := by
  let A := G.friedrichsLaplacianComplex hω hc hc_nonneg
  have hAsa := G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg
  let P := G.friedrichsSpectralPVM hω hc hc_nonneg
  have hnegI : (-Complex.I).im ≠ 0 := by simp
  let rI := ProjValMeasure.resolventSymbol (-Complex.I) hnegI
  have hfactor : P.integral f = A.resolvent (-Complex.I) *
      ((-Complex.I) • P.integral f - P.integral g) := by
    rw [LinearPMap.resolvent_eq_integral_realSpectralPVM hAsa hnegI]
    change P.integral f = P.integral rI * ((-Complex.I) • P.integral f - P.integral g)
    rw [show P.integral rI * ((-Complex.I) • P.integral f - P.integral g) =
        P.integral (rI * ((-Complex.I) • f - g)) by rw [map_mul, map_sub, map_smul]]
    refine P.integral_congr_ae ?_
    filter_upwards [hfg] with r hr
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.smul_apply, rI, ProjValMeasure.resolventSymbol_apply, ← hr]
    field_simp [hne]
  let z := ofRealLp (weightedL2Equiv ω hω u)
  let w := (-Complex.I) • P.integral f z - P.integral g z
  have hPz : P.integral f z = A.resolvent (-Complex.I) w := by
    simpa [w] using
      congrArg (fun T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 ↦ T z) hfactor
  have hdomC : P.integral f z ∈ A.domain :=
    hPz ▸ LinearPMap.resolvent_mem_domain hAsa.neg_I_mem_resolventSet w
  have hAz : A ⟨P.integral f z, hdomC⟩ = P.integral g z := by
    rw [show (⟨P.integral f z, hdomC⟩ : A.domain) =
        ⟨A.resolvent (-Complex.I) w,
          LinearPMap.resolvent_mem_domain hAsa.neg_I_mem_resolventSet w⟩ from Subtype.ext hPz,
      LinearPMap.apply_resolvent hAsa.neg_I_mem_resolventSet w, ← hPz]
    simp only [w]; abel
  have hEqf : ofRealLp (weightedL2Equiv ω hω (G.friedrichsBorelOp hω hc hc_nonneg f u)) =
      P.integral f z := G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hf u
  have hEqg : ofRealLp (weightedL2Equiv ω hω (G.friedrichsBorelOp hω hc hc_nonneg g u)) =
      P.integral g z := G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hg u
  have hdomR : weightedL2Equiv ω hω (G.friedrichsBorelOp hω hc hc_nonneg f u) ∈
      (G.friedrichsLaplacianRealLp hω hc hc_nonneg).domain := by
    have h1 := hdomC.1
    rwa [← hEqf, reLp_ofRealLp] at h1
  have hmem : G.friedrichsBorelOp hω hc hc_nonneg f u ∈
      (G.friedrichsLaplacian hω hc hc_nonneg).domain := by
    have h := (LinearPMap.mem_unitaryConj_domain_iff (U := weightedL2Equiv ω hω)).mp hdomR
    rwa [LinearIsometryEquiv.symm_apply_apply] at h
  refine ⟨hmem, (weightedL2Equiv ω hω).injective ?_⟩
  have hre_eq := congrArg reLp hAz
  rw [G.reLp_friedrichsLaplacianComplex, ← hEqg, reLp_ofRealLp] at hre_eq
  rw [← hre_eq]
  symm
  exact LinearPMap.unitaryConj_apply (weightedL2Equiv ω hω)
    (G.friedrichsLaplacian hω hc hc_nonneg) ⟨reLp (P.integral f z), hdomC.1⟩

/-- Strong dominated convergence for `friedrichsBorelOp`. -/
theorem tendsto_friedrichsBorelOp_of_dominated_convergence {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → BoundedBorelFunction ℝ} {f : BoundedBorelFunction ℝ} {M : ℝ}
    (h_bound : ∀ᶠ n in l, ∀ᶠ r in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae, ‖F n r‖ ≤ M)
    (h_lim : ∀ᶠ r in (G.friedrichsSpectralPVM hω hc hc_nonneg).ae,
      Tendsto (fun n ↦ F n r) l (𝓝 (f r)))
    (u : WeightedL2 ω hω) :
    Tendsto (fun n ↦ G.friedrichsBorelOp hω hc hc_nonneg (F n) u) l
      (𝓝 (G.friedrichsBorelOp hω hc hc_nonneg f u)) := by
  have hlimC :=
    (G.friedrichsSpectralPVM hω hc hc_nonneg).tendsto_integral_apply_filter_of_dominated_convergence
      h_bound h_lim (ofRealLp (weightedL2Equiv ω hω u))
  exact ((weightedL2Equiv ω hω).symm.continuous.comp reLp.continuous).continuousAt.tendsto.comp
    hlimC

/-- Action of `friedrichsBorelOp` on an eigenvector of `friedrichsLaplacian`. -/
theorem friedrichsBorelOp_apply_of_eigenvec {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : BoundedBorelFunction ℝ} (hf : star f = f)
    (u : (G.friedrichsLaplacian hω hc hc_nonneg).domain) {lam : ℝ}
    (hu : G.friedrichsLaplacian hω hc hc_nonneg u = lam • (u : WeightedL2 ω hω)) :
    G.friedrichsBorelOp hω hc hc_nonneg f (u : WeightedL2 ω hω) =
      (f lam).re • (u : WeightedL2 ω hω) := by
  let A := G.friedrichsLaplacianComplex hω hc hc_nonneg
  have hAsa := G.isSelfAdjoint_friedrichsLaplacianComplex hω hc hc_nonneg
  let P := G.friedrichsSpectralPVM hω hc hc_nonneg
  let z : lp (fun _ : V ↦ ℂ) 2 := ofRealLp (weightedL2Equiv ω hω (u : WeightedL2 ω hω))
  have hz_mem : z ∈ A.domain := by
    rw [G.mem_friedrichsLaplacianComplex_domain_iff hω hc hc_nonneg]
    exact ⟨u, 0, fun x ↦ by simp [z, ofRealLp_apply]⟩
  have hAz : A ⟨z, hz_mem⟩ = (lam : ℂ) • z := by
    ext x
    have h0 : (G.friedrichsLaplacian hω hc hc_nonneg) 0 = 0 :=
      (G.friedrichsLaplacian hω hc hc_nonneg).map_zero
    rw [G.friedrichsLaplacianComplex_apply_eq hω hc hc_nonneg ⟨z, hz_mem⟩ u 0
      (fun y ↦ by simp [z, ofRealLp_apply]) x, hu, h0]
    simp only [z, weightedL2_apply_zero, mul_zero, Complex.ofReal_zero, add_zero,
      weightedL2_apply_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ofRealLp_apply,
      weightedL2Equiv_apply, Complex.ofReal_mul]
    ring
  have hproj : P.proj {lam} (measurableSet_singleton lam) z = z := by
    rw [show P = A.realSpectralPVM hAsa from G.friedrichsSpectralPVM_def hω hc hc_nonneg,
      ← LinearPMap.spectralPVM_eq_realSpectralPVM hAsa]
    exact (LinearPMap.spectralPVM_proj_singleton_eq_self_iff hAsa lam z).mpr ⟨hz_mem, hAz⟩
  have hPz : P.integral f z = f lam • z := by
    have hmul : f * BoundedBorelFunction.indicator {lam} (measurableSet_singleton lam) 1 =
        f lam • BoundedBorelFunction.indicator {lam} (measurableSet_singleton lam) 1 := by
      ext r; by_cases hr : r = lam
      · subst hr; simp
      · simp [hr]
    calc P.integral f z
        = P.integral f (P.proj {lam} (measurableSet_singleton lam) z) := by rw [hproj]
      _ = P.integral (f * BoundedBorelFunction.indicator {lam} (measurableSet_singleton lam) 1) z :=
          by rw [map_mul, mul_apply_eq_comp, P.integral_indicator]
      _ = f lam • P.proj {lam} (measurableSet_singleton lam) z := by
          rw [hmul, map_smul, P.integral_indicator, smul_apply]
      _ = f lam • z := by rw [hproj]
  have hf_real : ((f lam).re : ℂ) = f lam := by
    have hst : star (f lam) = f lam := by
      simpa [BoundedBorelFunction.star_apply] using
        congrArg (fun g : BoundedBorelFunction ℝ ↦ g lam) hf
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hst
      simp at him
      rw [Complex.ofReal_im]
      linarith)
  apply (weightedL2Equiv ω hω).injective
  apply ofRealLp.injective
  rw [G.ofRealLp_weightedL2Equiv_friedrichsBorelOp hω hc hc_nonneg hf, hPz, map_smul, map_smul,
    ← hf_real]
  exact lp.ext <| funext fun x ↦ by
    simp only [z, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      ofRealLp_apply, weightedL2Equiv_apply, Complex.ofReal_mul, Complex.ofReal_re]

end Complexification

/-! ### 5. Concrete Witness on the Complete Graph $K_2$ -/

section ConcreteWitness

/-- On $K_2 = \mathrm{completeGraph}(\mathrm{Fin}\ 2)$ with $\omega \equiv 1$ and $c \equiv 1$,
the spectral bottom equals $0$. -/
theorem spectralBottom_completeGraph_fin2 :
    (completeGraph (Fin 2)).spectralBottom (ω := fun _ ↦ 1) (fun _ ↦ one_pos)
      (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) = 0 := by
  refine le_antisymm ?_ ((completeGraph (Fin 2)).spectralBottom_nonneg _ _ _)
  let φ : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm ![1, 1]
  have hφ : finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) φ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : WeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) ↦ f 0) h
    simp [φ] at h0
  have hray := (completeGraph (Fin 2)).spectralBottom_le_rayleigh (fun _ ↦ one_pos)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one) φ hφ
  have hzero : (completeGraph (Fin 2)).weightedLaplacianPMap (fun _ ↦ 1) (fun _ ↦ one_pos)
      (fun _ _ ↦ 1) ⟨finsuppToWeightedL2 (fun _ ↦ 1) (fun _ ↦ one_pos) φ, ⟨φ, rfl⟩⟩ = 0 := by
    rw [(completeGraph (Fin 2)).weightedLaplacianPMap_apply_finsupp]
    refine weightedL2_ext fun i ↦ ?_
    rw [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply, weightedL2_apply_zero]
    have hcoe : (φ : Fin 2 → ℝ) = ![1, 1] := rfl
    rw [hcoe]
    have hc := congrFun formalWeightedLaplacian_completeGraph_fin2_const i
    fin_cases i <;> simpa using hc
  rw [hzero, inner_zero_right, zero_div] at hray
  exact hray

end ConcreteWitness

end SimpleGraph
