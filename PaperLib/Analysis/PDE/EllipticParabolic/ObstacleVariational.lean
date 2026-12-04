module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Variational.BoundedSublevels
import TauCeti.Analysis.Variational.DirectMethod
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Obstacle Variational Inequalities in `W^{1,p}(Ω, m)`

This module develops Sobolev infimum associativity and boundary-excess `W^{1,p}_0`-closure,
the Kinderlehrer–Stampacchia admissible obstacle class `K_{ψ, g}(Ω, m)`, and the Stampacchia
variational inequality for weak `p`-obstacle solutions on top of the `p`-Laplacian variational
infrastructure in `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational`, culminating
in Euler–Lagrange energy-minimization equivalence and unique solvability for `1 < p < ∞`.

## Main definitions

* `PaperLib.PDE.obstacleAdmissibleSet`, `PaperLib.PDE.IsWeakPObstacleSol`,
  `PaperLib.PDE.IsHomogeneousPObstacleSol`: admissible obstacle class `K_{ψ, g}(Ω, m)` and weak
  inhomogeneous/homogeneous Stampacchia `p`-obstacle variational inequalities.

## Main results

* `PaperLib.PDE.W1p.inf_assoc`, `PaperLib.PDE.W1p.mem_w1p0Submodule_of_nonneg_of_le_mem`,
  `PaperLib.PDE.W1p.posPart_sub_mem_w1p0Submodule_of_sub_mem`,
  `PaperLib.PDE.W1p.posPart_sub_mem_w1p0Submodule_trans`:
  associativity of `W1p.inf` and boundary-excess `W^{1,p}_0`-closure.
* `PaperLib.PDE.pLaplacePairing_nonneg_of_isHomogeneousPObstacleSol`: homogeneous `p`-obstacle
  solutions pair nonnegatively against nonnegative `W^{1,p}_0(Ω, m)` test functions.
* `PaperLib.PDE.obstacleAdmissibleSet_add_coe`, `PaperLib.PDE.obstacleAdmissibleSet_mono`,
  `PaperLib.PDE.isClosed_obstacleAdmissibleSet`, `PaperLib.PDE.convex_obstacleAdmissibleSet`,
  `PaperLib.PDE.isWeakSeqClosed_obstacleAdmissibleSet`,
  `PaperLib.PDE.isWeakPObstacleSol_iff_isMinOn`: `W^{1,p}_0`-shift invariance, obstacle
  monotonicity, norm-closedness, convexity, and sequential weak closedness of the admissible
  obstacle class, and Euler–Lagrange variational equivalence.
* `PaperLib.PDE.existsUnique_isWeakPObstacleSol`,
  `PaperLib.PDE.existsUnique_isHomogeneousPObstacleSol`,
  `PaperLib.PDE.existsUnique_isWeakPObstacleSol_of_subset_ball`,
  `PaperLib.PDE.existsUnique_isWeakPObstacleSol_of_subset_slab`: existence and uniqueness of weak
  `p`-obstacle solutions for `1 < p < ∞`.

## References

* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Pure and Applied Mathematics 88, Academic Press, New York, 1980.
* J. Heinonen, T. Kilpeläinen, and O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
  Equations*, Oxford Mathematical Monographs, Oxford University Press, 1993.
-/

namespace PaperLib.PDE

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

public section

noncomputable section

section SobolevInf

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Associativity `(u ∧ v) ∧ w = u ∧ (v ∧ w)` of `W1p.inf`. -/
theorem W1p.inf_assoc (hp_top : p ≠ ∞) (u v w : W1p m Ω p) :
    W1p.inf hp_top (W1p.inf hp_top u v) w = W1p.inf hp_top u (W1p.inf hp_top v w) :=
  W1p.ext_value <| Lp.ext <| by
    filter_upwards [W1p.value_inf_ae hp_top (W1p.inf hp_top u v) w, W1p.value_inf_ae hp_top u v,
      W1p.value_inf_ae hp_top u (W1p.inf hp_top v w), W1p.value_inf_ae hp_top v w]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, min_assoc]

/-- **Boundary-excess `W^{1,p}_0` membership.** If `0 ≤ η ≤ M` `m`-almost everywhere on `Ω` with
`η ∈ W^{1,p}(Ω, m)` and `M ∈ W^{1,p}_0(Ω, m)` (`1 ≤ p < ∞`), then `η ∈ W^{1,p}_0(Ω, m)`. -/
theorem W1p.mem_w1p0Submodule_of_nonneg_of_le_mem (hp_top : p ≠ ∞) {η M : W1p m Ω p}
    (hη_nn : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value η x)
    (hηM : ∀ᵐ x ∂m.restrict Ω, W1p.value η x ≤ W1p.value M x)
    (hM : M ∈ w1p0Submodule m Ω p) :
    η ∈ w1p0Submodule m Ω p := by
  let F : W1p m Ω p → W1p m Ω p := fun z ↦ W1p.inf hp_top η (W1p.posPart hp_top z)
  have hclosed : IsClosed (F ⁻¹' (w1p0Submodule m Ω p : Set (W1p m Ω p))) :=
    (w1p0Submodule m Ω p).isClosed.preimage
      ((W1p.continuous_inf hp_top).comp (continuous_const.prodMk (W1p.continuous_posPart hp_top)))
  have htest : ∀ χ : 𝓓(Ω, ℝ),
      W1p.ofTestFunctionₗ m Ω p χ ∈ F ⁻¹' (w1p0Submodule m Ω p : Set (W1p m Ω p)) := fun χ ↦ by
    refine W1p.mem_w1p0Submodule_of_isCompact hp_top χ.hasCompactSupport χ.tsupport_subset ?_
    filter_upwards [W1p.value_inf_ae hp_top η (W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p χ)),
      hη_nn, W1p.value_posPart hp_top (W1p.ofTestFunctionₗ m Ω p χ) ▸
        Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ m Ω p χ)),
      W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) χ]
      with x hinf h0 hχp hχv hxK
    have hχ0 : W1p.value (W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p χ)) x = 0 := by
      rw [hχp, hχv, image_eq_zero_of_notMem_tsupport hxK, max_self]
    rw [hinf, hχ0]; exact le_antisymm (min_le_right _ _) (le_min h0 le_rfl)
  have hFM_mem : F M ∈ w1p0Submodule m Ω p := w1p0Submodule_subset_of_isClosed hclosed htest hM
  have hFM_eq : F M = η := W1p.ext_value <| Lp.ext <| by
    have hM_nn : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value M x := by
      filter_upwards [hη_nn, hηM] with x h0 hle; exact h0.trans hle
    dsimp only [F]; rw [W1p.posPart_eq_self_of_ae_nonneg hp_top hM_nn]
    filter_upwards [W1p.value_inf_ae hp_top η M, hηM] with x hinf hle; rw [hinf, min_eq_left hle]
  rwa [hFM_eq] at hFM_mem

private lemma value_posPart_sub_le_add_ae (hp_top : p ≠ ∞) (u g w : W1p m Ω p) :
    ∀ᵐ x ∂m.restrict Ω, W1p.value (W1p.posPart hp_top (u - w)) x ≤
      W1p.value (W1p.posPart hp_top (u - g) + W1p.posPart hp_top (g - w)) x := by
  filter_upwards [W1p.value_posPart hp_top (u - w) ▸ Lp.coeFn_posPart (W1p.value (u - w)),
    W1p.value_add_ae (W1p.posPart hp_top (u - g)) (W1p.posPart hp_top (g - w)),
    W1p.value_posPart hp_top (u - g) ▸ Lp.coeFn_posPart (W1p.value (u - g)),
    W1p.value_posPart hp_top (g - w) ▸ Lp.coeFn_posPart (W1p.value (g - w)),
    W1p.value_sub_ae u w, W1p.value_sub_ae u g, W1p.value_sub_ae g w]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, h7, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have ha : W1p.value u x - W1p.value g x ≤ max (W1p.value u x - W1p.value g x) 0 := le_max_left _ _
  have hb : W1p.value g x - W1p.value w x ≤ max (W1p.value g x - W1p.value w x) 0 := le_max_left _ _
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

/-- **Boundary-excess truncation in `W^{1,p}_0(Ω, m)`.** If `u - g ∈ W^{1,p}_0(Ω, m)` and
`(g - w)⁺ ∈ W^{1,p}_0(Ω, m)` (`1 ≤ p < ∞`), then `(u - w)⁺ ∈ W^{1,p}_0(Ω, m)`. -/
theorem W1p.posPart_sub_mem_w1p0Submodule_of_sub_mem (hp_top : p ≠ ∞) {u g w : W1p m Ω p}
    (hu : u - g ∈ w1p0Submodule m Ω p)
    (hgw : W1p.posPart hp_top (g - w) ∈ w1p0Submodule m Ω p) :
    W1p.posPart hp_top (u - w) ∈ w1p0Submodule m Ω p :=
  W1p.mem_w1p0Submodule_of_nonneg_of_le_mem hp_top (value_posPart_nonneg_ae hp_top (u - w))
    (value_posPart_sub_le_add_ae hp_top u g w)
    (Submodule.add_mem _ (W1p.posPart_mem_w1p0Submodule hp_top hu) hgw)

/-- Triangle closure for boundary-excess truncations: if `(g₁ - g₂)⁺ ∈ W^{1,p}_0(Ω, m)` and
`(g₂ - w)⁺ ∈ W^{1,p}_0(Ω, m)`, then `(g₁ - w)⁺ ∈ W^{1,p}_0(Ω, m)`. -/
theorem W1p.posPart_sub_mem_w1p0Submodule_trans (hp_top : p ≠ ∞) {g₁ g₂ w : W1p m Ω p}
    (h12 : W1p.posPart hp_top (g₁ - g₂) ∈ w1p0Submodule m Ω p)
    (h2w : W1p.posPart hp_top (g₂ - w) ∈ w1p0Submodule m Ω p) :
    W1p.posPart hp_top (g₁ - w) ∈ w1p0Submodule m Ω p :=
  W1p.mem_w1p0Submodule_of_nonneg_of_le_mem hp_top (value_posPart_nonneg_ae hp_top (g₁ - w))
    (value_posPart_sub_le_add_ae hp_top g₁ g₂ w) (Submodule.add_mem _ h12 h2w)

end SobolevInf

section ObstacleDefs

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Kinderlehrer–Stampacchia admissible obstacle class
`K_{ψ, g}(Ω, m) = {v ∈ W^{1,p}(Ω, m) | v - g ∈ W^{1,p}_0(Ω, m) ∧ ψ ≤ v m-a.e. on Ω}`. -/
def obstacleAdmissibleSet (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (ψ : E → ℝ) (g : W1p m Ω p) : Set (W1p m Ω p) :=
  {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p ∧ ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value v x}

section ObstaclePredicates

variable {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem mem_obstacleAdmissibleSet_iff {ψ : E → ℝ} {g v : W1p m Ω p} :
    v ∈ obstacleAdmissibleSet m Ω p ψ g ↔
      v - g ∈ w1p0Submodule m Ω p ∧ ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value v x :=
  Iff.rfl

@[simp]
theorem obstacleAdmissibleSet_add_coe (ψ : E → ℝ) (g : W1p m Ω p) (w : W1p0 m Ω p) :
    obstacleAdmissibleSet m Ω p ψ (g + (w : W1p m Ω p)) = obstacleAdmissibleSet m Ω p ψ g := by
  ext v
  refine and_congr ?_ Iff.rfl
  constructor <;> intro hv
  · rw [show v - g = (v - (g + (w : W1p m Ω p))) + (w : W1p m Ω p) by abel]
    exact Submodule.add_mem _ hv w.2
  · rw [show v - (g + (w : W1p m Ω p)) = (v - g) - (w : W1p m Ω p) by abel]
    exact Submodule.sub_mem _ hv w.2

@[gcongr]
theorem obstacleAdmissibleSet_mono {ψ₁ ψ₂ : E → ℝ} {g : W1p m Ω p} (hψ : ψ₂ ≤ ψ₁) :
    obstacleAdmissibleSet m Ω p ψ₁ g ⊆ obstacleAdmissibleSet m Ω p ψ₂ g :=
  fun _ hv ↦ ⟨hv.1, hv.2.mono fun x hx ↦ (hψ x).trans hx⟩

/-- An element `u ∈ K_{ψ, g}(Ω, m)` is a weak solution of the inhomogeneous Stampacchia `p`-obstacle
variational inequality with forcing `ℓ ∈ (W^{1,p}_0(Ω, m))*` if
`ℓ(v - u) ≤ A_p(u, v - u)` for every `v ∈ K_{ψ, g}(Ω, m)`. -/
def IsWeakPObstacleSol (ψ : E → ℝ) (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p))
    (u : W1p m Ω p) : Prop :=
  u ∈ obstacleAdmissibleSet m Ω p ψ g ∧
    ∀ v ∈ obstacleAdmissibleSet m Ω p ψ g, ℓ (subToW1p0OrZero u v) ≤ pLaplacePairing u (v - u)

theorem isWeakPObstacleSol_iff {ψ : E → ℝ} {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} : IsWeakPObstacleSol ψ g ℓ u ↔
      u ∈ obstacleAdmissibleSet m Ω p ψ g ∧ ∀ v ∈ obstacleAdmissibleSet m Ω p ψ g,
        ℓ (subToW1p0OrZero u v) ≤ pLaplacePairing u (v - u) :=
  Iff.rfl

theorem IsWeakPObstacleSol.mem {ψ : E → ℝ} {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)}
    {u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g ℓ u) :
    u ∈ obstacleAdmissibleSet m Ω p ψ g :=
  hu.1

theorem IsWeakPObstacleSol.sub_mem {ψ : E → ℝ} {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)}
    {u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g ℓ u) :
    u - g ∈ w1p0Submodule m Ω p :=
  hu.1.1

theorem IsWeakPObstacleSol.obstacle_le_ae {ψ : E → ℝ} {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g ℓ u) :
    ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value u x :=
  hu.1.2

theorem IsWeakPObstacleSol.pairing_le {ψ : E → ℝ} {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g ℓ u)
    {v : W1p m Ω p} (hv : v ∈ obstacleAdmissibleSet m Ω p ψ g) :
    ℓ (subToW1p0OrZero u v) ≤ pLaplacePairing u (v - u) :=
  hu.2 v hv

theorem isWeakPObstacleSol_iff_exists_mem {ψ : E → ℝ} {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} :
    IsWeakPObstacleSol ψ g ℓ u ↔ u ∈ obstacleAdmissibleSet m Ω p ψ g ∧
      ∀ v ∈ obstacleAdmissibleSet m Ω p ψ g,
        ∃ hv : v - u ∈ w1p0Submodule m Ω p, ℓ ⟨v - u, hv⟩ ≤ pLaplacePairing u (v - u) := by
  refine ⟨fun ⟨hu, hvar⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩, fun ⟨hu, hvar⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · have hvu : v - u ∈ w1p0Submodule m Ω p :=
      (show v - u = (v - g) - (u - g) by abel) ▸ Submodule.sub_mem _ hv.1 hu.1
    exact ⟨hvu, by simpa only [subToW1p0OrZero_of_mem hvu] using hvar v hv⟩
  · obtain ⟨hvu, hineq⟩ := hvar v hv
    rwa [subToW1p0OrZero_of_mem hvu]

/-- Homogeneous (`ℓ = 0`) Stampacchia `p`-obstacle solution for `(ψ, g)`. -/
def IsHomogeneousPObstacleSol (ψ : E → ℝ) (g u : W1p m Ω p) : Prop :=
  IsWeakPObstacleSol ψ g 0 u

theorem isWeakPObstacleSol_zero_iff {ψ : E → ℝ} {g u : W1p m Ω p} :
    IsWeakPObstacleSol ψ g 0 u ↔ u ∈ obstacleAdmissibleSet m Ω p ψ g ∧
      ∀ v ∈ obstacleAdmissibleSet m Ω p ψ g, 0 ≤ pLaplacePairing u (v - u) := by
  simp [IsWeakPObstacleSol]

theorem isHomogeneousPObstacleSol_iff {ψ : E → ℝ} {g u : W1p m Ω p} :
    IsHomogeneousPObstacleSol ψ g u ↔ u ∈ obstacleAdmissibleSet m Ω p ψ g ∧
      ∀ v ∈ obstacleAdmissibleSet m Ω p ψ g, 0 ≤ pLaplacePairing u (v - u) := by
  rw [IsHomogeneousPObstacleSol, isWeakPObstacleSol_zero_iff]

theorem IsHomogeneousPObstacleSol.mem {ψ : E → ℝ} {g u : W1p m Ω p}
    (hu : IsHomogeneousPObstacleSol ψ g u) : u ∈ obstacleAdmissibleSet m Ω p ψ g :=
  hu.1

theorem IsHomogeneousPObstacleSol.sub_mem {ψ : E → ℝ} {g u : W1p m Ω p}
    (hu : IsHomogeneousPObstacleSol ψ g u) : u - g ∈ w1p0Submodule m Ω p :=
  hu.1.1

theorem IsHomogeneousPObstacleSol.obstacle_le_ae {ψ : E → ℝ} {g u : W1p m Ω p}
    (hu : IsHomogeneousPObstacleSol ψ g u) :
    ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value u x :=
  hu.1.2

theorem pLaplacePairing_nonneg_of_isHomogeneousPObstacleSol {ψ : E → ℝ} {g u : W1p m Ω p}
    (hu : IsHomogeneousPObstacleSol ψ g u) (φ : W1p0 m Ω p)
    (hφ : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) :
    0 ≤ pLaplacePairing u (φ : W1p m Ω p) := by
  have hmem : u + (φ : W1p m Ω p) ∈ obstacleAdmissibleSet m Ω p ψ g := by
    refine ⟨?_, ?_⟩
    · rw [show u + (φ : W1p m Ω p) - g = (u - g) + (φ : W1p m Ω p) by abel]
      exact Submodule.add_mem _ hu.sub_mem φ.2
    · filter_upwards [W1p.value_add_ae u (φ : W1p m Ω p), hu.obstacle_le_ae, hφ] with
          x hadd hψu h0
      rw [hadd, Pi.add_apply]
      linarith
  have hle := (isHomogeneousPObstacleSol_iff.mp hu).2 (u + (φ : W1p m Ω p)) hmem
  simpa only [add_sub_cancel_left] using hle

end ObstaclePredicates

end ObstacleDefs

section ExistenceAndUniqueness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem isClosed_obstacleAdmissibleSet (ψ : E → ℝ) (g : W1p m Ω p) :
    IsClosed (obstacleAdmissibleSet m Ω p ψ g) := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hcone : IsClosed {v : W1p m Ω p | ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value v x} := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq v hseq hlim
    have hval_lim : Tendsto (fun k ↦ W1p.value (seq k)) atTop (𝓝 (W1p.value v)) := by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        ((W1p.valueL (mu := m) (Omega := Ω) (p := p)).continuous.tendsto v).comp hlim
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm h0
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hval_lim)).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.mpr fun k ↦ hseq (ns k)] with x hx hle
    exact ge_of_tendsto' hx hle
  change IsClosed ({v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} ∩
    {v : W1p m Ω p | ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value v x})
  exact (isClosed_affineDirichletSet g).inter hcone

theorem convex_obstacleAdmissibleSet (ψ : E → ℝ) (g : W1p m Ω p) :
    Convex ℝ (obstacleAdmissibleSet m Ω p ψ g) := by
  change Convex ℝ ({v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} ∩
    {v : W1p m Ω p | ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value v x})
  refine (convex_affineDirichletSet g).inter fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_
  rw [mem_ofPred_eq] at hv₁ hv₂ ⊢
  filter_upwards [W1p.value_add_ae (a • v₁) (b • v₂), W1p.value_smul_ae a v₁,
    W1p.value_smul_ae b v₂, hv₁, hv₂] with x hadd hsa hsb h1 h2
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc ψ x = a * ψ x + b * ψ x := by rw [← add_mul, hab, one_mul]
    _ ≤ a * W1p.value v₁ x + b * W1p.value v₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Sequential weak closedness of the admissible obstacle class**, by Mazur's theorem. -/
theorem isWeakSeqClosed_obstacleAdmissibleSet (ψ : E → ℝ) (g : W1p m Ω p) :
    TauCeti.IsWeakSeqClosed (obstacleAdmissibleSet m Ω p ψ g) :=
  (isClosed_obstacleAdmissibleSet ψ g).isWeakSeqClosed_of_convex
    (convex_obstacleAdmissibleSet ψ g)

/-- Variational characterization of the Stampacchia `p`-obstacle problem (`1 < p < ∞`):
`u` solves the `p`-obstacle variational inequality on `K_{ψ, g}(Ω, m)` if and only if
`u ∈ K_{ψ, g}(Ω, m)` and `u` minimizes `pDirichletAction g ℓ` over `K_{ψ, g}(Ω, m)`. -/
theorem isWeakPObstacleSol_iff_isMinOn (hp1 : 1 < p) (hp_top : p ≠ ∞) {ψ : E → ℝ}
    {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} :
    IsWeakPObstacleSol ψ g ℓ u ↔ u ∈ obstacleAdmissibleSet m Ω p ψ g ∧
      IsMinOn (pDirichletAction g ℓ) (obstacleAdmissibleSet m Ω p ψ g) u := by
  refine ⟨fun ⟨hu, hvar⟩ ↦ ⟨hu, isMinOn_iff.mpr fun v hv ↦ ?_⟩,
    fun ⟨hu, hmin⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · have hvu_eq : v - u = (v - g) - (u - g) := by abel
    have hvu : v - u ∈ w1p0Submodule m Ω p := hvu_eq ▸ Submodule.sub_mem _ hv.1 hu.1
    have hlin : (⟨v - u, hvu⟩ : W1p0 m Ω p) = ⟨v - g, hv.1⟩ - ⟨u - g, hu.1⟩ := Subtype.ext hvu_eq
    have hineq := hvar v hv
    rw [subToW1p0OrZero_of_mem hvu, hlin, map_sub] at hineq
    rw [pDirichletAction_of_mem hu.1, pDirichletAction_of_mem hv.1]
    linarith [pDirichletEnergy_add_pLaplacePairing_sub_le hp1 hp_top u v]
  · have hvu_eq : v - u = (v - g) - (u - g) := by abel
    have hvu : v - u ∈ w1p0Submodule m Ω p := hvu_eq ▸ Submodule.sub_mem _ hv.1 hu.1
    rw [subToW1p0OrZero_of_mem hvu]
    let h : ℝ → ℝ := fun t ↦ pDirichletEnergy (u + t • (v - u)) - t * ℓ ⟨v - u, hvu⟩
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * ℓ ⟨v - u, hvu⟩) (ℓ ⟨v - u, hvu⟩) 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (ℓ ⟨v - u, hvu⟩)
    have hd : HasDerivAt h (pLaplacePairing u (v - u) - ℓ ⟨v - u, hvu⟩) 0 :=
      (hasDerivAt_pDirichletEnergy_line hp1 hp_top u (v - u)).sub hd2
    have hmin_t : ∀ t ∈ Ioo (0 : ℝ) 1, h 0 ≤ h t := fun t ht ↦ by
      have hcomb_eq : (1 - t) • u + t • v = u + t • (v - u) := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, sub_smul,
          one_smul, smul_sub]
        abel
      have hmem_t : u + t • (v - u) ∈ obstacleAdmissibleSet m Ω p ψ g :=
        hcomb_eq ▸ convex_obstacleAdmissibleSet ψ g hu hv (by linarith [ht.2]) ht.1.le (by ring)
      have hstep := isMinOn_iff.mp hmin (u + t • (v - u)) hmem_t
      have ht_sub : (⟨u + t • (v - u) - g, hmem_t.1⟩ : W1p0 m Ω p) =
          ⟨u - g, hu.1⟩ + t • ⟨v - u, hvu⟩ := Subtype.ext (by
        dsimp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
        abel)
      rw [pDirichletAction_of_mem hu.1, pDirichletAction_of_mem hmem_t.1, ht_sub, map_add,
        map_smul, smul_eq_mul] at hstep
      dsimp only [h]
      simp only [zero_smul, add_zero, zero_mul, sub_zero]
      linarith
    have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (t - 0)⁻¹ • (h t - h 0) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      simp only [sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin_t t ht))
    linarith [ge_of_tendsto hd.tendsto_slope_zero_right
      (by simpa [slope_def_module] using hslope_nonneg)]

private lemma w1p0_surjective_inclusionInDoubleDual (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0 m Ω p)) := by
  have : UniformConvexSpace (Sobolev1JetLp m Ω p) :=
    MeasureTheory.Lp.uniformConvexSpace hp1 hp_top
  have : UniformConvexSpace (W1p m Ω p) := Submodule.uniformConvexSpace _
  have : UniformConvexSpace (W1p0 m Ω p) := Submodule.uniformConvexSpace _
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    (𝕜 := ℝ) (E := W1p0 m Ω p)

private lemma hasBoundedSublevelsOn_pDirichletAction_w1p0 (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) (g : W1p m Ω p)
    (ℓ : StrongDual ℝ (W1p0 m Ω p)) (S₀ : Set (W1p0 m Ω p)) :
    TauCeti.HasBoundedSublevelsOn
      (fun w : W1p0 m Ω p ↦ pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ w) S₀ := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hC1_pos : 0 < 1 + C_P := by linarith [(supportsPPoincare_iff.mp hP).1]
  set c₀ : ℝ := 1 / (2 ^ (p.toReal - 1) * p.toReal * (1 + C_P) ^ p.toReal)
  set β₀ : ℝ := ‖W1p.gradient g‖ ^ p.toReal / p.toReal
  have hc₀ : 0 < c₀ := by positivity
  have hgrowth_w : ∀ w : W1p0 m Ω p,
      c₀ * ‖w‖ ^ p.toReal - β₀ ≤ pDirichletEnergy (g + (w : W1p m Ω p)) := fun w ↦ by
    have hw_tri : ‖W1p.gradient (w : W1p m Ω p)‖ ≤
        ‖W1p.gradient (g + (w : W1p m Ω p))‖ + ‖W1p.gradient g‖ := by
      have heq : W1p.gradient (w : W1p m Ω p) =
          W1p.gradient (g + (w : W1p m Ω p)) - W1p.gradient g := by
        rw [W1p.gradient_add, add_sub_cancel_left]
      rw [heq]
      exact norm_sub_le _ _
    have hrpow_sum : ‖W1p.gradient (w : W1p m Ω p)‖ ^ p.toReal ≤
        2 ^ (p.toReal - 1) *
          (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal + ‖W1p.gradient g‖ ^ p.toReal) := by
      have hconv := (convexOn_rpow hp_gt.le).2 (norm_nonneg (W1p.gradient (g + (w : W1p m Ω p))))
        (norm_nonneg (W1p.gradient g)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hmid : ((‖W1p.gradient (g + (w : W1p m Ω p))‖ + ‖W1p.gradient g‖) / 2) ^ p.toReal ≤
          (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal +
            ‖W1p.gradient g‖ ^ p.toReal) / 2 := by
        simpa [div_eq_inv_mul, mul_add] using hconv
      rw [Real.div_rpow (by positivity) zero_le_two,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p.toReal)] at hmid
      have h2split : (2 : ℝ) ^ p.toReal / 2 = 2 ^ (p.toReal - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one 2, ← Real.rpow_add zero_lt_two]
        rfl
      refine (Real.rpow_le_rpow (norm_nonneg _) hw_tri hp_pos.le).trans (hmid.trans_eq ?_)
      linear_combination (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal +
        ‖W1p.gradient g‖ ^ p.toReal) * h2split
    have hpoin_pow : ‖w‖ ^ p.toReal ≤
        (1 + C_P) ^ p.toReal * ‖W1p.gradient (w : W1p m Ω p)‖ ^ p.toReal :=
      (Real.rpow_le_rpow (norm_nonneg w) (hP.norm_le_one_add_mul_norm_gradient w.2)
        hp_pos.le).trans_eq (Real.mul_rpow hC1_pos.le (norm_nonneg _))
    have hD_pos : 0 < 2 ^ (p.toReal - 1) * p.toReal * (1 + C_P) ^ p.toReal := by positivity
    have hmain : c₀ * ‖w‖ ^ p.toReal ≤ pDirichletEnergy (g + (w : W1p m Ω p)) + β₀ := by
      dsimp only [c₀, β₀]
      rw [pDirichletEnergy_def, one_div_mul_eq_div, div_le_iff₀ hD_pos]
      refine hpoin_pow.trans ((mul_le_mul_of_nonneg_left hrpow_sum (by positivity)).trans_eq ?_)
      field_simp [hp_pos.ne']
    linarith
  refine TauCeti.hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm.mpr fun b ↦ ?_
  have hlim : Tendsto (fun r : ℝ ↦ (c₀ / 2) * r ^ (p.toReal - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp_gt)).const_mul_atTop (half_pos hc₀)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ‖ℓ‖)
  have hlim2 : Tendsto (fun r : ℝ ↦ (c₀ / 2) * r ^ p.toReal) atTop atTop :=
    (tendsto_rpow_atTop hp_pos).const_mul_atTop (half_pos hc₀)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hlim2.eventually_ge_atTop (b + β₀))
  refine ⟨max 1 (max R₁ R₂), fun w _ hwR ↦ ?_⟩
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hwR
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hR1_le : ‖ℓ‖ ≤ (c₀ / 2) * ‖w‖ ^ (p.toReal - 1) :=
    hR₁ ‖w‖ ((le_max_left _ _).trans ((le_max_right _ _).trans hwR))
  have hR2_le : b + β₀ ≤ (c₀ / 2) * ‖w‖ ^ p.toReal :=
    hR₂ ‖w‖ ((le_max_right _ _).trans ((le_max_right _ _).trans hwR))
  have hl_norm : ℓ w ≤ (c₀ / 2) * ‖w‖ ^ p.toReal := by
    have h1 : ℓ w ≤ |ℓ w| := le_abs_self _
    have h2 : |ℓ w| ≤ ‖ℓ‖ * ‖w‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm w
    calc ℓ w ≤ ‖ℓ‖ * ‖w‖ := h1.trans h2
      _ ≤ ((c₀ / 2) * ‖w‖ ^ (p.toReal - 1)) * ‖w‖ := mul_le_mul_of_nonneg_right hR1_le hw_pos.le
      _ = (c₀ / 2) * (‖w‖ ^ (p.toReal - 1) * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ = (c₀ / 2) * ‖w‖ ^ p.toReal := by rw [← Real.rpow_add hw_pos, sub_add_cancel]
  linarith [hgrowth_w w]

private lemma g_add_smul_comb_w1p0 (g : W1p m Ω p) (w₁ w₂ : W1p0 m Ω p) {a b : ℝ}
    (hab : a + b = 1) :
    g + ((a • w₁ + b • w₂ : W1p0 m Ω p) : W1p m Ω p) =
      a • (g + (w₁ : W1p m Ω p)) + b • (g + (w₂ : W1p m Ω p)) := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]

private lemma isClosed_toWeakSpace_obstacle_w1p0 (ψ : E → ℝ) (g : W1p m Ω p) :
    IsClosed (toWeakSpace ℝ (W1p0 m Ω p) ''
      {w : W1p0 m Ω p | g + (w : W1p m Ω p) ∈ obstacleAdmissibleSet m Ω p ψ g}) := by
  set K₀ : Set (W1p0 m Ω p) :=
    {w : W1p0 m Ω p | g + (w : W1p m Ω p) ∈ obstacleAdmissibleSet m Ω p ψ g}
  have hK₀_closed : IsClosed K₀ :=
    (isClosed_obstacleAdmissibleSet ψ g).preimage (continuous_const.add continuous_subtype_val)
  have hK₀_conv : Convex ℝ K₀ := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    rw [mem_ofPred_eq, g_add_smul_comb_w1p0 g w₁ w₂ hab]
    exact convex_obstacleAdmissibleSet ψ g hw₁ hw₂ ha hb hab
  rw [← hK₀_closed.closure_eq, hK₀_conv.toWeakSpace_closure ℝ]
  exact isClosed_closure

private lemma convexOn_pDirichletAction_w1p0 (hp_top : p ≠ ∞) (g : W1p m Ω p)
    (ℓ : StrongDual ℝ (W1p0 m Ω p)) :
    ConvexOn ℝ univ (fun w : W1p0 m Ω p ↦ pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ w) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  have hE := (convexOn_univ_pDirichletEnergy hp_top).2
    (mem_univ (g + (w₁ : W1p m Ω p))) (mem_univ (g + (w₂ : W1p m Ω p))) ha hb hab
  simp only [smul_eq_mul] at hE ⊢
  calc pDirichletEnergy (g + ((a • w₁ + b • w₂ : W1p0 m Ω p) : W1p m Ω p)) -
        ℓ (a • w₁ + b • w₂)
      = pDirichletEnergy (a • (g + (w₁ : W1p m Ω p)) + b • (g + (w₂ : W1p m Ω p))) -
          (a * ℓ w₁ + b * ℓ w₂) := by
          rw [g_add_smul_comb_w1p0 g w₁ w₂ hab, ℓ.map_add, ℓ.map_smul, ℓ.map_smul,
            smul_eq_mul, smul_eq_mul]
    _ ≤ (a * pDirichletEnergy (g + (w₁ : W1p m Ω p)) +
          b * pDirichletEnergy (g + (w₂ : W1p m Ω p))) - (a * ℓ w₁ + b * ℓ w₂) :=
          sub_le_sub_right hE _
    _ = a * (pDirichletEnergy (g + (w₁ : W1p m Ω p)) - ℓ w₁) +
          b * (pDirichletEnergy (g + (w₂ : W1p m Ω p)) - ℓ w₂) := by ring

private lemma eq_of_isWeakPObstacleSol (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {ψ : E → ℝ} {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u₀ u₁ : W1p m Ω p}
    (hu₀ : IsWeakPObstacleSol ψ g ℓ u₀) (hu₁ : IsWeakPObstacleSol ψ g ℓ u₁) :
    u₁ = u₀ := by
  have hdiff_mem : u₁ - u₀ ∈ w1p0Submodule m Ω p :=
    (show u₁ - u₀ = (u₁ - g) - (u₀ - g) by abel) ▸ Submodule.sub_mem _ hu₁.1.1 hu₀.1.1
  have hdiff_neg : u₀ - u₁ ∈ w1p0Submodule m Ω p :=
    (show u₀ - u₁ = -(u₁ - u₀) by abel) ▸ Submodule.neg_mem _ hdiff_mem
  have h1 := hu₀.2 u₁ hu₁.1
  have h2 := hu₁.2 u₀ hu₀.1
  rw [subToW1p0OrZero_of_mem hdiff_mem] at h1
  have hneg_sub : (⟨u₀ - u₁, hdiff_neg⟩ : W1p0 m Ω p) = -⟨u₁ - u₀, hdiff_mem⟩ :=
    Subtype.ext (show u₀ - u₁ = -(u₁ - u₀) by abel)
  rw [subToW1p0OrZero_of_mem hdiff_neg, hneg_sub, map_neg,
    show u₀ - u₁ = -(u₁ - u₀) by abel, pLaplacePairing_neg_right] at h2
  have hpair0 : pLaplacePairing u₁ (u₁ - u₀) - pLaplacePairing u₀ (u₁ - u₀) = 0 :=
    le_antisymm (by linarith) (pLaplacePairing_sub_nonneg hp1 hp_top u₁ u₀)
  have hgrad_sub : W1p.gradient (u₁ - u₀) = 0 := by
    rw [W1p.gradient_sub, (pLaplacePairing_sub_eq_zero_iff hp1 hp_top).mp hpair0, sub_self]
  exact sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hdiff_mem hgrad_sub)

/-- **Existence and uniqueness for the Stampacchia `p`-obstacle variational inequality**
(`1 < p < ∞`) under `p`-Poincaré coercivity whenever `K_{ψ, g}(Ω, m)` is nonempty. -/
theorem existsUnique_isWeakPObstacleSol (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {ψ : E → ℝ} {g : W1p m Ω p}
    (hK_ne : (obstacleAdmissibleSet m Ω p ψ g).Nonempty) (ℓ : StrongDual ℝ (W1p0 m Ω p)) :
    ∃! u : W1p m Ω p, IsWeakPObstacleSol ψ g ℓ u := by
  set K := obstacleAdmissibleSet m Ω p ψ g
  set K₀ : Set (W1p0 m Ω p) := {w : W1p0 m Ω p | g + (w : W1p m Ω p) ∈ K}
  have hK₀_ne : K₀.Nonempty := by
    obtain ⟨v, hv⟩ := hK_ne
    refine ⟨⟨v - g, hv.1⟩, ?_⟩
    simpa only [K₀, mem_ofPred_eq, add_sub_cancel] using hv
  let J₀ : W1p0 m Ω p → ℝ := fun w ↦ pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ w
  have hJ₀_cont : Continuous J₀ :=
    ((continuous_pDirichletEnergy hp_top).comp (continuous_const.add continuous_subtype_val)).sub
      ℓ.continuous
  have hJ₀_wlsc : LowerSemicontinuous
      (fun z : WeakSpace ℝ (W1p0 m Ω p) ↦ J₀ ((toWeakSpace ℝ (W1p0 m Ω p)).symm z)) := by
    have hq := (convexOn_pDirichletAction_w1p0 hp_top g ℓ).quasiconvexOn
    exact hq.lowerSemicontinuous_comp_toWeakSpace_symm hJ₀_cont.lowerSemicontinuous
  obtain ⟨w₀, hw₀K, hw₀_min⟩ := TauCeti.exists_isMinOn_of_weak_closed
    (w1p0_surjective_inclusionInDoubleDual hp1 hp_top) hK₀_ne
    (isClosed_toWeakSpace_obstacle_w1p0 ψ g) (hJ₀_wlsc.lowerSemicontinuousOn _)
    (hasBoundedSublevelsOn_pDirichletAction_w1p0 hp1 hp_top hP g ℓ K₀)
  set u₀ : W1p m Ω p := g + (w₀ : W1p m Ω p)
  have hu₀K : u₀ ∈ K := hw₀K
  have hu₀_min : IsMinOn (pDirichletAction g ℓ) K u₀ := by
    refine isMinOn_iff.mpr fun v hv ↦ ?_
    let w : W1p0 m Ω p := ⟨v - g, hv.1⟩
    have hwK : w ∈ K₀ := by simpa only [K₀, mem_ofPred_eq, w, add_sub_cancel] using hv
    have hmin_w := isMinOn_iff.mp hw₀_min w hwK
    have hv_eq : g + (w : W1p m Ω p) = v := add_sub_cancel g v
    dsimp only [J₀] at hmin_w
    rw [← pDirichletAction_add_coe g ℓ w₀, ← pDirichletAction_add_coe g ℓ w, hv_eq] at hmin_w
    exact hmin_w
  have hu₀_sol : IsWeakPObstacleSol ψ g ℓ u₀ :=
    (isWeakPObstacleSol_iff_isMinOn hp1 hp_top).mpr ⟨hu₀K, hu₀_min⟩
  exact ⟨u₀, hu₀_sol, fun _ hu₁ ↦ eq_of_isWeakPObstacleSol hp1 hp_top hP hu₀_sol hu₁⟩

theorem existsUnique_isHomogeneousPObstacleSol (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {ψ : E → ℝ} {g : W1p m Ω p}
    (hK_ne : (obstacleAdmissibleSet m Ω p ψ g).Nonempty) :
    ∃! u : W1p m Ω p, IsHomogeneousPObstacleSol ψ g u :=
  existsUnique_isWeakPObstacleSol hp1 hp_top hP hK_ne 0

end ExistenceAndUniqueness

section EuclideanExistence

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem existsUnique_isWeakPObstacleSol_of_subset_slab (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g : W1p volume Ω p}
    (hK_ne : (obstacleAdmissibleSet volume Ω p ψ g).Nonempty)
    (ℓ : StrongDual ℝ (W1p0 volume Ω p)) :
    ∃! u : W1p volume Ω p, IsWeakPObstacleSol ψ g ℓ u :=
  existsUnique_isWeakPObstacleSol hp1 hp_top (supportsPPoincare_of_subset_slab hab hΩ) hK_ne ℓ

theorem existsUnique_isWeakPObstacleSol_of_subset_ball (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball c R)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g : W1p volume Ω p}
    (hK_ne : (obstacleAdmissibleSet volume Ω p ψ g).Nonempty)
    (ℓ : StrongDual ℝ (W1p0 volume Ω p)) :
    ∃! u : W1p volume Ω p, IsWeakPObstacleSol ψ g ℓ u :=
  existsUnique_isWeakPObstacleSol hp1 hp_top (supportsPPoincare_of_subset_ball hR hΩ) hK_ne ℓ

end EuclideanExistence

end

end

private example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    SupportsPPoincare volume Ω 2 2 ∧
      (0 : W1p volume Ω 2) ∈ obstacleAdmissibleSet volume Ω 2 (fun _ ↦ 0) 0 ∧
      IsHomogeneousPObstacleSol (fun _ ↦ (0 : ℝ)) (0 : W1p volume Ω 2) 0 := by
  intro Ω
  have hP : SupportsPPoincare volume Ω 2 2 := by
    have h := supportsPPoincare_of_subset_ball (Ω := Ω) (p := 2)
      (c := (0 : EuclideanSpace ℝ (Fin 2))) (R := 1) zero_le_one subset_rfl
    rwa [mul_one] at h
  have h0_mem : (0 : W1p volume Ω 2) ∈ obstacleAdmissibleSet volume Ω 2 (fun _ ↦ 0) 0 := by
    refine mem_obstacleAdmissibleSet_iff.mpr ⟨by simp, ?_⟩
    have h0_val : W1p.value (0 : W1p volume Ω 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    rw [h0_val]
    have hcoe := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    exact hcoe.mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [hx]
  have hsol : IsHomogeneousPObstacleSol (fun _ ↦ (0 : ℝ)) (0 : W1p volume Ω 2) 0 :=
    isHomogeneousPObstacleSol_iff.mpr ⟨h0_mem, fun _ _ ↦ by simp⟩
  exact ⟨hP, h0_mem, hsol⟩

end PaperLib.PDE
