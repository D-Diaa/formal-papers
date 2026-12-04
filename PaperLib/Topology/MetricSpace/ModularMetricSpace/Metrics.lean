module

public import PaperLib.Topology.MetricSpace.ModularMetricSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Induced Metrics on Modular Sets and Strong Equivalence

This module constructs and compares the three canonical metrics induced by a metric modular $w$ on
each modular set $X_w^*(x_0)$:

1. **Chistyakov metric $d_w$**: `PaperLib.MetricModular.modularDist`
   $d_w(x, y) = \inf\{\lambda > 0 : w_\lambda(x, y) \le \lambda\}$ and its `MetricSpace`
   structure `PaperLib.MetricModular.modularMetricSpace` on $X_w^*(x_0)$.
2. **Amemiya-type metric $\tilde{d}_w$ and strong equivalence**:
   `PaperLib.MetricModular.amemiyaEDist`, `PaperLib.MetricModular.amemiyaDist`, its `MetricSpace`
   structure `PaperLib.MetricModular.amemiyaMetricSpace` on $X_w^*(x_0)$, and the strong
   equivalence $d_w(x, y) \le \tilde{d}_w(x, y) \le 2\, d_w(x, y)$.
3. **Luxemburg-type metric $d_w^*$ for convex modulars**:
   `PaperLib.MetricModular.convexModularDist`, its `MetricSpace` structure
   `PaperLib.MetricModular.convexModularMetricSpace` on $X_w^*(x_0)$, the sharp nonlinear
   comparisons $d_w^* \le \max(d_w, d_w^2)$ and $d_w \le \max(d_w^*, \sqrt{d_w^*})$, and
   sequential convergence equivalence
   $\lim_{n \to \infty} d_w^*(u_n, x) = 0 \iff \lim_{n \to \infty} d_w(u_n, x) = 0 \iff
   \forall \lambda > 0,\, \lim_{n \to \infty} w_\lambda(u_n, x) = 0$.
4. **Closed-form computations**: explicit formulas $d_{w_{\mathrm{div}}}(x, y) = \sqrt{|x - y|}$ and
   $d_{w_{\mathrm{div}}}^*(x, y) = |x - y|$ for `PaperLib.MetricModular.realDivModular`.

## Main declarations

- `PaperLib.MetricModular.modularDist`, `PaperLib.MetricModular.modularMetricSpace`.
- `PaperLib.MetricModular.amemiyaEDist`, `PaperLib.MetricModular.amemiyaDist`,
  `PaperLib.MetricModular.amemiyaMetricSpace`,
  `PaperLib.MetricModular.IsMetricModular.modularDist_le_amemiyaDist`,
  `PaperLib.MetricModular.IsMetricModular.amemiyaDist_le_two_mul_modularDist`.
- `PaperLib.MetricModular.convexModularDist`, `PaperLib.MetricModular.convexModularMetricSpace`,
  `PaperLib.MetricModular.IsConvexModular.convexModularDist_le_max_sq_modularDist`,
  `PaperLib.MetricModular.IsConvexModular.modularDist_le_max_sqrt_convexModularDist`,
  `PaperLib.MetricModular.IsConvexModular.tendsto_convexModularDist_iff_forall_tendsto`,
  `PaperLib.MetricModular.IsConvexModular.tendsto_modularDist_iff_forall_tendsto`.
- `PaperLib.MetricModular.modularDist_realDiv`,
  `PaperLib.MetricModular.convexModularDist_realDiv`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MetricModular

/-! ### Definitions of Induced Modular Distances -/

section Definitions

variable {X : Type*}

/-- Chistyakov's induced distance $d_w(x, y) = \inf\{\lambda > 0 : w_\lambda(x, y) \le \lambda\}$.
Well-behaved on any modular set $X_w^*(x_0)$. -/
@[expose] noncomputable def modularDist (w : ℝ → X → X → ℝ≥0∞) (x y : X) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam}

/-- Definitional unfolding of `PaperLib.MetricModular.modularDist`. -/
lemma modularDist_def (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    modularDist w x y = sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam} :=
  rfl

/-- Extended Amemiya-type distance $\tilde{d}_w(x, y) = \inf_{\lambda > 0} (\lambda +
w_\lambda(x, y))$ in $[0, \infty]$. -/
@[expose] noncomputable def amemiyaEDist (w : ℝ → X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨅ lam : Ioi (0 : ℝ), ENNReal.ofReal lam.1 + w lam.1 x y

/-- Definitional unfolding of `PaperLib.MetricModular.amemiyaEDist`. -/
lemma amemiyaEDist_def (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    amemiyaEDist w x y = ⨅ lam : Ioi (0 : ℝ), ENNReal.ofReal lam.1 + w lam.1 x y :=
  rfl

/-- Real-valued Amemiya-type distance $\tilde{d}_w(x, y)$ on modular sets $X_w^*(x_0)$. -/
@[expose] noncomputable def amemiyaDist (w : ℝ → X → X → ℝ≥0∞) (x y : X) : ℝ :=
  (amemiyaEDist w x y).toReal

/-- Definitional unfolding of `PaperLib.MetricModular.amemiyaDist`. -/
lemma amemiyaDist_def (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    amemiyaDist w x y = (amemiyaEDist w x y).toReal :=
  rfl

/-- Luxemburg-type distance $d_w^*(x, y) = \inf\{\lambda > 0 : w_\lambda(x, y) \le 1\}$ for convex
modulars. -/
@[expose] noncomputable def convexModularDist (w : ℝ → X → X → ℝ≥0∞) (x y : X) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1}

/-- Definitional unfolding of `PaperLib.MetricModular.convexModularDist`. -/
lemma convexModularDist_def (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    convexModularDist w x y = sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1} :=
  rfl

end Definitions

/-! ### Metric Axioms for `modularDist` -/

section ModularDist

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

private lemma bddBelow_modularDistSet (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    BddBelow {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam} :=
  ⟨0, fun _ h ↦ h.1.le⟩

lemma IsMetricModular.nonempty_modularDistSet (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam}.Nonempty := by
  rcases hw.exists_ne_top_of_mem_modularSetStar hx hy with ⟨lam₀, hlam₀, hne_top⟩
  refine ⟨max lam₀ (w lam₀ x y).toReal + 1, by positivity, ?_⟩
  have hle : lam₀ ≤ max lam₀ (w lam₀ x y).toReal + 1 := by
    linarith [le_max_left lam₀ (w lam₀ x y).toReal]
  have hval : (w lam₀ x y).toReal ≤ max lam₀ (w lam₀ x y).toReal + 1 := by
    linarith [le_max_right lam₀ (w lam₀ x y).toReal]
  calc
    w (max lam₀ (w lam₀ x y).toReal + 1) x y ≤ w lam₀ x y := hw.antitone_le hlam₀ hle x y
    _ = ENNReal.ofReal (w lam₀ x y).toReal := (ENNReal.ofReal_toReal hne_top).symm
    _ ≤ ENNReal.ofReal (max lam₀ (w lam₀ x y).toReal + 1) := ENNReal.ofReal_le_ofReal hval

lemma modularDist_nonneg (w : ℝ → X → X → ℝ≥0∞) (x y : X) : 0 ≤ modularDist w x y := by
  rw [modularDist_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.le

lemma IsMetricModular.modularDist_self (hw : IsMetricModular w) (x : X) :
    modularDist w x x = 0 := by
  refine le_antisymm ?_ (modularDist_nonneg w x x)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, modularDist_def]
  refine csInf_le (bddBelow_modularDistSet w x x) ⟨hε, ?_⟩
  simp [hw.self hε x]

lemma IsMetricModular.modularDist_comm (hw : IsMetricModular w) (x y : X) :
    modularDist w x y = modularDist w y x := by
  simp only [modularDist_def]
  congr 1
  ext lam
  exact and_congr_right fun hlam ↦ by rw [hw.symm hlam x y]

theorem IsMetricModular.eq_of_modularDist_eq_zero (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (h : modularDist w x y = 0) : x = y := by
  refine hw.eq_of_forall_eq_zero fun mu hmu ↦ ?_
  by_contra hne
  have hne_set := hw.nonempty_modularDistSet hx hy
  have hε : ∃ ε : ℝ, 0 < ε ∧ ε ≤ mu ∧ ENNReal.ofReal ε < w mu x y := by
    rcases eq_or_ne (w mu x y) ⊤ with htop | hne_top
    · exact ⟨mu, hmu, le_rfl, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hreal : 0 < (w mu x y).toReal := ENNReal.toReal_pos hne hne_top
      have hlt : min mu ((w mu x y).toReal / 2) < (w mu x y).toReal :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hreal)
      have hlt' : ENNReal.ofReal (min mu ((w mu x y).toReal / 2)) <
          ENNReal.ofReal (w mu x y).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hreal).mpr hlt
      rw [ENNReal.ofReal_toReal hne_top] at hlt'
      exact ⟨min mu ((w mu x y).toReal / 2), lt_min hmu (half_pos hreal), min_le_left _ _, hlt'⟩
  rcases hε with ⟨ε, hε_pos, hε_mu, hε_lt⟩
  have hinf_lt : sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam} < ε := by
    rw [← modularDist_def, h]
    exact hε_pos
  rcases exists_lt_of_csInf_lt hne_set hinf_lt with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  have hle_mu : lam ≤ mu := hlam_lt.le.trans hε_mu
  have hcontra : w mu x y < w mu x y :=
    calc
      w mu x y ≤ w lam x y := hw.antitone_le hlam_pos hle_mu x y
      _ ≤ ENNReal.ofReal lam := hlam_le
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hlam_lt.le
      _ < w mu x y := hε_lt
  exact lt_irrefl _ hcontra

theorem IsMetricModular.modularDist_eq_zero_iff (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    modularDist w x y = 0 ↔ x = y :=
  ⟨hw.eq_of_modularDist_eq_zero hx hy, fun h ↦ h ▸ hw.modularDist_self x⟩

theorem IsMetricModular.modularDist_triangle (hw : IsMetricModular w) {x₀ x y z : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (hz : z ∈ modularSetStar w x₀) :
    modularDist w x z ≤ modularDist w x y + modularDist w y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne1 := hw.nonempty_modularDistSet hx hy
  have hne2 := hw.nonempty_modularDistSet hy hz
  have hlt1 : sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam} <
      modularDist w x y + ε / 2 := by
    rw [← modularDist_def]
    linarith
  have hlt2 : sInf {lam : ℝ | 0 < lam ∧ w lam y z ≤ ENNReal.ofReal lam} <
      modularDist w y z + ε / 2 := by
    rw [← modularDist_def]
    linarith
  rcases exists_lt_of_csInf_lt hne1 hlt1 with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  rcases exists_lt_of_csInf_lt hne2 hlt2 with ⟨mu, ⟨hmu_pos, hmu_le⟩, hmu_lt⟩
  have hmem : lam + mu ∈ {r : ℝ | 0 < r ∧ w r x z ≤ ENNReal.ofReal r} := by
    refine ⟨add_pos hlam_pos hmu_pos, ?_⟩
    calc
      w (lam + mu) x z ≤ w lam x y + w mu y z := hw.triangle' hlam_pos hmu_pos x z y
      _ ≤ ENNReal.ofReal lam + ENNReal.ofReal mu := add_le_add hlam_le hmu_le
      _ = ENNReal.ofReal (lam + mu) := (ENNReal.ofReal_add hlam_pos.le hmu_pos.le).symm
  have hinf := csInf_le (bddBelow_modularDistSet w x z) hmem
  rw [← modularDist_def] at hinf
  linarith

/-- Chistyakov's canonical `MetricSpace` structure on $X_w^*(x_0)$ given by `modularDist w`. -/
@[expose, instance_reducible]
noncomputable def modularMetricSpace (hw : IsMetricModular w) (x₀ : X) :
    MetricSpace (modularSetStar w x₀) where
  dist x y := modularDist w x.1 y.1
  dist_self x := hw.modularDist_self x.1
  dist_comm x y := hw.modularDist_comm x.1 y.1
  dist_triangle x y z := hw.modularDist_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext (hw.eq_of_modularDist_eq_zero x.2 y.2 h)

/-- Distance formula for `PaperLib.MetricModular.modularMetricSpace`. -/
@[simp]
theorem dist_modularMetricSpace (hw : IsMetricModular w) (x₀ : X)
    (x y : modularSetStar w x₀) :
    @dist (modularSetStar w x₀) (modularMetricSpace hw x₀).toDist x y = modularDist w x.1 y.1 :=
  rfl

end ModularDist

/-! ### Amemiya-Type Metric and Strong Equivalence with `modularDist` -/

section AmemiyaDist

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

lemma IsMetricModular.amemiyaEDist_ne_top (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    amemiyaEDist w x y ≠ ⊤ := by
  rcases hw.exists_ne_top_of_mem_modularSetStar hx hy with ⟨lam, hlam, hne_top⟩
  have hle : amemiyaEDist w x y ≤ ENNReal.ofReal lam + w lam x y := by
    rw [amemiyaEDist_def]
    exact iInf_le (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal r.1 + w r.1 x y) ⟨lam, hlam⟩
  have hsum : ENNReal.ofReal lam + w lam x y ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne_top⟩
  exact ne_top_of_le_ne_top hsum hle

lemma IsMetricModular.amemiyaEDist_self (hw : IsMetricModular w) (x : X) :
    amemiyaEDist w x x = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add, amemiyaEDist_def]
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  refine (iInf_le (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal r.1 + w r.1 x x) ⟨ε, hε_pos⟩).trans ?_
  simp [hw.self hε_pos x]

lemma IsMetricModular.amemiyaEDist_comm (hw : IsMetricModular w) (x y : X) :
    amemiyaEDist w x y = amemiyaEDist w y x := by
  simp only [amemiyaEDist_def]
  refine iInf_congr fun lam ↦ ?_
  rw [hw.symm lam.2 x y]

theorem IsMetricModular.amemiyaEDist_triangle (hw : IsMetricModular w) (x y z : X) :
    amemiyaEDist w x z ≤ amemiyaEDist w x y + amemiyaEDist w y z := by
  by_cases hxy : amemiyaEDist w x y = ⊤
  · simp [hxy]
  by_cases hyz : amemiyaEDist w y z = ⊤
  · simp [hyz]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_half : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by simp)
  have hlt1 : amemiyaEDist w x y < amemiyaEDist w x y + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hxy hε_half.ne'
  have hlt2 : amemiyaEDist w y z < amemiyaEDist w y z + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hyz hε_half.ne'
  rw [amemiyaEDist_def] at hlt1 hlt2
  rcases iInf_lt_iff.mp hlt1 with ⟨lam, hlam_lt⟩
  rcases iInf_lt_iff.mp hlt2 with ⟨mu, hmu_lt⟩
  have hle_sum : amemiyaEDist w x z ≤
      (ENNReal.ofReal lam.1 + w lam.1 x y) + (ENNReal.ofReal mu.1 + w mu.1 y z) := by
    rw [amemiyaEDist_def]
    refine (iInf_le (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal r.1 + w r.1 x z)
      ⟨lam.1 + mu.1, add_pos lam.2 mu.2⟩).trans ?_
    calc
      ENNReal.ofReal (lam.1 + mu.1) + w (lam.1 + mu.1) x z
          ≤ (ENNReal.ofReal lam.1 + ENNReal.ofReal mu.1) + (w lam.1 x y + w mu.1 y z) := by
        rw [ENNReal.ofReal_add lam.2.le mu.2.le]
        exact add_le_add_right (hw.triangle' lam.2 mu.2 x z y) _
      _ = (ENNReal.ofReal lam.1 + w lam.1 x y) + (ENNReal.ofReal mu.1 + w mu.1 y z) := by abel
  calc
    amemiyaEDist w x z
        ≤ (ENNReal.ofReal lam.1 + w lam.1 x y) + (ENNReal.ofReal mu.1 + w mu.1 y z) := hle_sum
    _ ≤ (amemiyaEDist w x y + (ε : ℝ≥0∞) / 2) + (amemiyaEDist w y z + (ε : ℝ≥0∞) / 2) :=
      add_le_add hlam_lt.le hmu_lt.le
    _ = amemiyaEDist w x y + amemiyaEDist w y z + ε := by
      rw [add_add_add_comm, ENNReal.add_halves]

lemma amemiyaDist_nonneg (w : ℝ → X → X → ℝ≥0∞) (x y : X) : 0 ≤ amemiyaDist w x y :=
  ENNReal.toReal_nonneg

lemma IsMetricModular.amemiyaDist_self (hw : IsMetricModular w) (x : X) :
    amemiyaDist w x x = 0 := by
  rw [amemiyaDist_def, hw.amemiyaEDist_self x, ENNReal.toReal_zero]

lemma IsMetricModular.amemiyaDist_comm (hw : IsMetricModular w) (x y : X) :
    amemiyaDist w x y = amemiyaDist w y x := by
  rw [amemiyaDist_def, amemiyaDist_def, hw.amemiyaEDist_comm x y]

theorem IsMetricModular.amemiyaDist_triangle (hw : IsMetricModular w) {x₀ x y z : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (hz : z ∈ modularSetStar w x₀) :
    amemiyaDist w x z ≤ amemiyaDist w x y + amemiyaDist w y z := by
  have h1 := hw.amemiyaEDist_ne_top hx hy
  have h2 := hw.amemiyaEDist_ne_top hy hz
  simp only [amemiyaDist_def]
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (hw.amemiyaEDist_triangle x y z)

/-- Strong equivalence lower bound: $d_w(x, y) \le \tilde{d}_w(x, y)$ on $X_w^*(x_0)$. -/
theorem IsMetricModular.modularDist_le_amemiyaDist (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    modularDist w x y ≤ amemiyaDist w x y := by
  have hed : ENNReal.ofReal (modularDist w x y) ≤ amemiyaEDist w x y := by
    rw [amemiyaEDist_def]
    refine le_iInf fun lam ↦ ?_
    have hlam : 0 < lam.1 := lam.2
    by_cases htop : w lam.1 x y = ⊤
    · simp [htop]
    · have hmem : lam.1 + (w lam.1 x y).toReal ∈
          {r : ℝ | 0 < r ∧ w r x y ≤ ENNReal.ofReal r} := by
        have hpos : 0 < lam.1 + (w lam.1 x y).toReal :=
          add_pos_of_pos_of_nonneg hlam ENNReal.toReal_nonneg
        have hle : lam.1 ≤ lam.1 + (w lam.1 x y).toReal :=
          le_add_of_nonneg_right ENNReal.toReal_nonneg
        refine ⟨hpos, ?_⟩
        calc
          w (lam.1 + (w lam.1 x y).toReal) x y ≤ w lam.1 x y := hw.antitone_le hlam hle x y
          _ = ENNReal.ofReal (w lam.1 x y).toReal := (ENNReal.ofReal_toReal htop).symm
          _ ≤ ENNReal.ofReal (lam.1 + (w lam.1 x y).toReal) :=
            ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hlam.le)
      have hdist_le : modularDist w x y ≤ lam.1 + (w lam.1 x y).toReal := by
        rw [modularDist_def]
        exact csInf_le (bddBelow_modularDistSet w x y) hmem
      calc
        ENNReal.ofReal (modularDist w x y)
            ≤ ENNReal.ofReal (lam.1 + (w lam.1 x y).toReal) := ENNReal.ofReal_le_ofReal hdist_le
        _ = ENNReal.ofReal lam.1 + ENNReal.ofReal (w lam.1 x y).toReal :=
          ENNReal.ofReal_add hlam.le ENNReal.toReal_nonneg
        _ = ENNReal.ofReal lam.1 + w lam.1 x y := by rw [ENNReal.ofReal_toReal htop]
  have hne := hw.amemiyaEDist_ne_top hx hy
  have hmono := ENNReal.toReal_mono hne hed
  rwa [ENNReal.toReal_ofReal (modularDist_nonneg w x y), ← amemiyaDist_def] at hmono

/-- Strong equivalence upper bound: $\tilde{d}_w(x, y) \le 2\, d_w(x, y)$ on $X_w^*(x_0)$. -/
theorem IsMetricModular.amemiyaDist_le_two_mul_modularDist (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    amemiyaDist w x y ≤ 2 * modularDist w x y := by
  have hed : amemiyaEDist w x y ≤ ENNReal.ofReal (2 * modularDist w x y) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    have hne := hw.nonempty_modularDistSet hx hy
    have hlt : sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ ENNReal.ofReal lam} <
        modularDist w x y + (ε : ℝ) / 2 := by
      rw [← modularDist_def]
      linarith
    rcases exists_lt_of_csInf_lt hne hlt with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
    calc
      amemiyaEDist w x y ≤ ENNReal.ofReal lam + w lam x y := by
        rw [amemiyaEDist_def]
        exact iInf_le (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal r.1 + w r.1 x y) ⟨lam, hlam_pos⟩
      _ ≤ ENNReal.ofReal lam + ENNReal.ofReal lam := add_le_add le_rfl hlam_le
      _ = 2 * ENNReal.ofReal lam := by rw [two_mul]
      _ ≤ 2 * ENNReal.ofReal (modularDist w x y + (ε : ℝ) / 2) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hlam_lt.le) 2
      _ = 2 * ENNReal.ofReal (modularDist w x y) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (modularDist_nonneg w x y) hε_pos.le, mul_add,
          ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hne_top : ENNReal.ofReal (2 * modularDist w x y) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnonneg : 0 ≤ 2 * modularDist w x y := mul_nonneg (by norm_num) (modularDist_nonneg w x y)
  have hmono := ENNReal.toReal_mono hne_top hed
  rwa [ENNReal.toReal_ofReal hnonneg, ← amemiyaDist_def] at hmono

theorem IsMetricModular.eq_of_amemiyaDist_eq_zero (hw : IsMetricModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (h : amemiyaDist w x y = 0) : x = y := by
  have h0 : modularDist w x y = 0 :=
    le_antisymm ((hw.modularDist_le_amemiyaDist hx hy).trans_eq h) (modularDist_nonneg w x y)
  exact hw.eq_of_modularDist_eq_zero hx hy h0

/-- Amemiya-type `MetricSpace` structure on $X_w^*(x_0)$ given by `amemiyaDist w`. -/
@[expose, instance_reducible]
noncomputable def amemiyaMetricSpace (hw : IsMetricModular w) (x₀ : X) :
    MetricSpace (modularSetStar w x₀) where
  dist x y := amemiyaDist w x.1 y.1
  dist_self x := hw.amemiyaDist_self x.1
  dist_comm x y := hw.amemiyaDist_comm x.1 y.1
  dist_triangle x y z := hw.amemiyaDist_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext (hw.eq_of_amemiyaDist_eq_zero x.2 y.2 h)

/-- Distance formula for `PaperLib.MetricModular.amemiyaMetricSpace`. -/
@[simp]
theorem dist_amemiyaMetricSpace (hw : IsMetricModular w) (x₀ : X)
    (x y : modularSetStar w x₀) :
    @dist (modularSetStar w x₀) (amemiyaMetricSpace hw x₀).toDist x y = amemiyaDist w x.1 y.1 :=
  rfl

end AmemiyaDist

/-! ### Luxemburg-Type Metric for Convex Modulars, Sharp Comparison, and Convergence -/

section ConvexDist

variable {X : Type*} {w : ℝ → X → X → ℝ≥0∞}

private lemma bddBelow_convexModularDistSet (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    BddBelow {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1} :=
  ⟨0, fun _ h ↦ h.1.le⟩

lemma IsConvexModular.nonempty_convexModularDistSet (hw : IsConvexModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1}.Nonempty := by
  have hfin := hw.isMetricModular.exists_ne_top_of_mem_modularSetStar hx hy
  have ht := hw.tendsto_atTop_of_ne_top hfin
  rcases eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one)) with ⟨M, hM⟩
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  exact (hM (max M 1) (le_max_left M 1)).le

lemma convexModularDist_nonneg (w : ℝ → X → X → ℝ≥0∞) (x y : X) :
    0 ≤ convexModularDist w x y := by
  rw [convexModularDist_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.le

lemma IsMetricModular.convexModularDist_self (hw : IsMetricModular w) (x : X) :
    convexModularDist w x x = 0 := by
  refine le_antisymm ?_ (convexModularDist_nonneg w x x)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, convexModularDist_def]
  refine csInf_le (bddBelow_convexModularDistSet w x x) ⟨hε, ?_⟩
  simp [hw.self hε x]

lemma IsMetricModular.convexModularDist_comm (hw : IsMetricModular w) (x y : X) :
    convexModularDist w x y = convexModularDist w y x := by
  simp only [convexModularDist_def]
  congr 1
  ext lam
  exact and_congr_right fun hlam ↦ by rw [hw.symm hlam x y]

theorem IsConvexModular.eq_of_convexModularDist_eq_zero (hw : IsConvexModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (h : convexModularDist w x y = 0) : x = y := by
  refine hw.isMetricModular.eq_of_forall_eq_zero fun mu hmu ↦ ?_
  by_contra hne
  have hne_set := hw.nonempty_convexModularDistSet hx hy
  have hε : ∃ ε : ℝ, 0 < ε ∧ ε ≤ mu ∧ ENNReal.ofReal (ε / mu) < w mu x y := by
    rcases eq_or_ne (w mu x y) ⊤ with htop | hne_top
    · exact ⟨mu, hmu, le_rfl, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hreal : 0 < (w mu x y).toReal := ENNReal.toReal_pos hne hne_top
      have h1 : min mu (mu * (w mu x y).toReal / 2) ≤ mu * (w mu x y).toReal / 2 :=
        min_le_right _ _
      have hlt : min mu (mu * (w mu x y).toReal / 2) / mu < (w mu x y).toReal :=
        calc
          min mu (mu * (w mu x y).toReal / 2) / mu
              ≤ (mu * (w mu x y).toReal / 2) / mu := div_le_div_of_nonneg_right h1 hmu.le
          _ = (w mu x y).toReal / 2 := by field_simp [hmu.ne']
          _ < (w mu x y).toReal := half_lt_self hreal
      have hlt' : ENNReal.ofReal (min mu (mu * (w mu x y).toReal / 2) / mu) <
          ENNReal.ofReal (w mu x y).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hreal).mpr hlt
      rw [ENNReal.ofReal_toReal hne_top] at hlt'
      exact ⟨min mu (mu * (w mu x y).toReal / 2),
        lt_min hmu (div_pos (mul_pos hmu hreal) zero_lt_two), min_le_left _ _, hlt'⟩
  rcases hε with ⟨ε, hε_pos, hε_mu, hε_lt⟩
  have hinf_lt : sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1} < ε := by
    rw [← convexModularDist_def, h]
    exact hε_pos
  rcases exists_lt_of_csInf_lt hne_set hinf_lt with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  have hle_mu : lam ≤ mu := hlam_lt.le.trans hε_mu
  have hcontra : w mu x y < w mu x y :=
    calc
      w mu x y ≤ ENNReal.ofReal (lam / mu) * w lam x y := hw.le_div_mul_of_le hlam_pos hle_mu x y
      _ ≤ ENNReal.ofReal (lam / mu) * 1 := mul_le_mul_right hlam_le _
      _ = ENNReal.ofReal (lam / mu) := mul_one _
      _ ≤ ENNReal.ofReal (ε / mu) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hlam_lt.le hmu.le)
      _ < w mu x y := hε_lt
  exact lt_irrefl _ hcontra

theorem IsConvexModular.convexModularDist_eq_zero_iff (hw : IsConvexModular w) {x₀ x y : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    convexModularDist w x y = 0 ↔ x = y :=
  ⟨hw.eq_of_convexModularDist_eq_zero hx hy,
    fun h ↦ h ▸ hw.isMetricModular.convexModularDist_self x⟩

theorem IsConvexModular.convexModularDist_triangle (hw : IsConvexModular w) {x₀ x y z : X}
    (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (hz : z ∈ modularSetStar w x₀) :
    convexModularDist w x z ≤ convexModularDist w x y + convexModularDist w y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne1 := hw.nonempty_convexModularDistSet hx hy
  have hne2 := hw.nonempty_convexModularDistSet hy hz
  have hlt1 : sInf {lam : ℝ | 0 < lam ∧ w lam x y ≤ 1} < convexModularDist w x y + ε / 2 := by
    rw [← convexModularDist_def]
    linarith
  have hlt2 : sInf {lam : ℝ | 0 < lam ∧ w lam y z ≤ 1} < convexModularDist w y z + ε / 2 := by
    rw [← convexModularDist_def]
    linarith
  rcases exists_lt_of_csInf_lt hne1 hlt1 with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  rcases exists_lt_of_csInf_lt hne2 hlt2 with ⟨mu, ⟨hmu_pos, hmu_le⟩, hmu_lt⟩
  have hsum_pos : 0 < lam + mu := add_pos hlam_pos hmu_pos
  have hmem : lam + mu ∈ {r : ℝ | 0 < r ∧ w r x z ≤ 1} := by
    refine ⟨hsum_pos, ?_⟩
    calc
      w (lam + mu) x z
          ≤ ENNReal.ofReal (lam / (lam + mu)) * w lam x y +
              ENNReal.ofReal (mu / (lam + mu)) * w mu y z :=
        hw.convex_triangle hlam_pos hmu_pos x z y
      _ ≤ ENNReal.ofReal (lam / (lam + mu)) * 1 + ENNReal.ofReal (mu / (lam + mu)) * 1 :=
        add_le_add (mul_le_mul_right hlam_le _) (mul_le_mul_right hmu_le _)
      _ = ENNReal.ofReal (lam / (lam + mu) + mu / (lam + mu)) := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg hlam_pos.le hsum_pos.le)
          (div_nonneg hmu_pos.le hsum_pos.le)]
      _ = 1 := by
        have hfrac : lam / (lam + mu) + mu / (lam + mu) = 1 := by
          field_simp [hsum_pos.ne']
        rw [hfrac, ENNReal.ofReal_one]
  have hinf := csInf_le (bddBelow_convexModularDistSet w x z) hmem
  rw [← convexModularDist_def] at hinf
  linarith

/-- Luxemburg-type `MetricSpace` structure on $X_w^*(x_0)$ given by `convexModularDist w` for a
convex modular $w$. -/
@[expose, instance_reducible]
noncomputable def convexModularMetricSpace (hw : IsConvexModular w) (x₀ : X) :
    MetricSpace (modularSetStar w x₀) where
  dist x y := convexModularDist w x.1 y.1
  dist_self x := hw.isMetricModular.convexModularDist_self x.1
  dist_comm x y := hw.isMetricModular.convexModularDist_comm x.1 y.1
  dist_triangle x y z := hw.convexModularDist_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext (hw.eq_of_convexModularDist_eq_zero x.2 y.2 h)

/-- Distance formula for `PaperLib.MetricModular.convexModularMetricSpace`. -/
@[simp]
theorem dist_convexModularMetricSpace (hw : IsConvexModular w) (x₀ : X)
    (x y : modularSetStar w x₀) :
    @dist (modularSetStar w x₀) (convexModularMetricSpace hw x₀).toDist x y =
      convexModularDist w x.1 y.1 :=
  rfl

/-- Sharp upper bound $d_w^*(x, y) \le \max(d_w(x, y), d_w(x, y)^2)$ for convex modulars. -/
theorem IsConvexModular.convexModularDist_le_max_sq_modularDist (hw : IsConvexModular w)
    {x₀ x y : X} (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    convexModularDist w x y ≤ max (modularDist w x y) (modularDist w x y ^ 2) := by
  have hpoint : ∀ lam : ℝ, 0 < lam → w lam x y ≤ ENNReal.ofReal lam →
      convexModularDist w x y ≤ max lam (lam ^ 2) := by
    intro lam hlam hle
    by_cases h1 : lam ≤ 1
    · have hmem : lam ∈ {r : ℝ | 0 < r ∧ w r x y ≤ 1} :=
        ⟨hlam, hle.trans (ENNReal.ofReal_le_one.mpr h1)⟩
      rw [convexModularDist_def]
      exact (csInf_le (bddBelow_convexModularDistSet w x y) hmem).trans (le_max_left _ _)
    · have hgt : 1 < lam := lt_of_not_ge h1
      have hsq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have hle_sq : lam ≤ lam ^ 2 := le_self_pow₀ hgt.le (by norm_num)
      have hmem : lam ^ 2 ∈ {r : ℝ | 0 < r ∧ w r x y ≤ 1} := by
        refine ⟨hsq_pos, ?_⟩
        calc
          w (lam ^ 2) x y ≤ ENNReal.ofReal (lam / lam ^ 2) * w lam x y :=
            hw.le_div_mul_of_le hlam hle_sq x y
          _ ≤ ENNReal.ofReal (lam / lam ^ 2) * ENNReal.ofReal lam :=
            mul_le_mul_right hle _
          _ = ENNReal.ofReal ((lam / lam ^ 2) * lam) :=
            (ENNReal.ofReal_mul (div_nonneg hlam.le hsq_pos.le)).symm
          _ = 1 := by
            have hfrac : (lam / lam ^ 2) * lam = 1 := by field_simp [hlam.ne']
            rw [hfrac, ENNReal.ofReal_one]
      rw [convexModularDist_def]
      exact (csInf_le (bddBelow_convexModularDistSet w x y) hmem).trans (le_max_right _ _)
  have hne := hw.isMetricModular.nonempty_modularDistSet hx hy
  have hcont : Continuous (fun r : ℝ ↦ max r (r ^ 2)) :=
    continuous_id.max (continuous_id.pow 2)
  have ht : Tendsto (fun r : ℝ ↦ max r (r ^ 2)) (𝓝[>] modularDist w x y)
      (𝓝 (max (modularDist w x y) (modularDist w x y ^ 2))) :=
    (hcont.tendsto (modularDist w x y)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun r _ hr_gt ↦ ?_⟩
  change modularDist w x y < r at hr_gt
  rw [modularDist_def] at hr_gt
  rcases exists_lt_of_csInf_lt hne hr_gt with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  refine (hpoint lam hlam_pos hlam_le).trans (max_le_max hlam_lt.le ?_)
  exact sq_le_sq' (by linarith [modularDist_nonneg w x y, hlam_pos]) hlam_lt.le

/-- When $d_w(x, y) \le 1$, a convex modular satisfies $d_w^*(x, y) \le d_w(x, y)$. -/
theorem IsConvexModular.convexModularDist_le_modularDist_of_le_one (hw : IsConvexModular w)
    {x₀ x y : X} (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀)
    (hle : modularDist w x y ≤ 1) :
    convexModularDist w x y ≤ modularDist w x y := by
  have hsq : modularDist w x y ^ 2 ≤ modularDist w x y := by
    nlinarith [modularDist_nonneg w x y]
  exact (hw.convexModularDist_le_max_sq_modularDist hx hy).trans (max_le le_rfl hsq)

/-- Sharp upper bound $d_w(x, y) \le \max(d_w^*(x, y), \sqrt{d_w^*(x, y)})$ for convex
modulars. -/
theorem IsConvexModular.modularDist_le_max_sqrt_convexModularDist (hw : IsConvexModular w)
    {x₀ x y : X} (hx : x ∈ modularSetStar w x₀) (hy : y ∈ modularSetStar w x₀) :
    modularDist w x y ≤ max (convexModularDist w x y) (Real.sqrt (convexModularDist w x y)) := by
  have hpoint : ∀ lam : ℝ, 0 < lam → w lam x y ≤ 1 →
      modularDist w x y ≤ max lam (Real.sqrt lam) := by
    intro lam hlam hle
    by_cases h1 : 1 ≤ lam
    · have hmem : lam ∈ {r : ℝ | 0 < r ∧ w r x y ≤ ENNReal.ofReal r} :=
        ⟨hlam, hle.trans (ENNReal.one_le_ofReal.mpr h1)⟩
      rw [modularDist_def]
      exact (csInf_le (bddBelow_modularDistSet w x y) hmem).trans (le_max_left _ _)
    · have hlt : lam < 1 := lt_of_not_ge h1
      have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hle_sqrt : lam ≤ Real.sqrt lam := by
        calc
          lam = Real.sqrt lam * Real.sqrt lam := (Real.mul_self_sqrt hlam.le).symm
          _ ≤ Real.sqrt lam * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
            exact Real.sqrt_le_one.mpr hlt.le
          _ = Real.sqrt lam := mul_one _
      have hmem : Real.sqrt lam ∈ {r : ℝ | 0 < r ∧ w r x y ≤ ENNReal.ofReal r} := by
        refine ⟨hsqrt_pos, ?_⟩
        calc
          w (Real.sqrt lam) x y ≤ ENNReal.ofReal (lam / Real.sqrt lam) * w lam x y :=
            hw.le_div_mul_of_le hlam hle_sqrt x y
          _ ≤ ENNReal.ofReal (lam / Real.sqrt lam) * 1 := mul_le_mul_right hle _
          _ = ENNReal.ofReal (Real.sqrt lam) := by
            have hfrac : lam / Real.sqrt lam = Real.sqrt lam := by
              rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlam.le]
            rw [mul_one, hfrac]
      rw [modularDist_def]
      exact (csInf_le (bddBelow_modularDistSet w x y) hmem).trans (le_max_right _ _)
  have hne := hw.nonempty_convexModularDistSet hx hy
  have hcont : Continuous (fun r : ℝ ↦ max r (Real.sqrt r)) :=
    continuous_id.max Real.continuous_sqrt
  have ht : Tendsto (fun r : ℝ ↦ max r (Real.sqrt r)) (𝓝[>] convexModularDist w x y)
      (𝓝 (max (convexModularDist w x y) (Real.sqrt (convexModularDist w x y)))) :=
    (hcont.tendsto (convexModularDist w x y)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun r _ hr_gt ↦ ?_⟩
  change convexModularDist w x y < r at hr_gt
  rw [convexModularDist_def] at hr_gt
  rcases exists_lt_of_csInf_lt hne hr_gt with ⟨lam, ⟨hlam_pos, hlam_le⟩, hlam_lt⟩
  exact (hpoint lam hlam_pos hlam_le).trans
    (max_le_max hlam_lt.le (Real.sqrt_le_sqrt hlam_lt.le))

/-- Characterization of $d_w^*$-convergence for convex modulars:
$\lim_{n \to \infty} d_w^*(u_n, x) = 0 \iff \forall \lambda > 0,\,
\lim_{n \to \infty} w_\lambda(u_n, x) = 0$. -/
theorem IsConvexModular.tendsto_convexModularDist_iff_forall_tendsto (hw : IsConvexModular w)
    {x₀ x : X} (hx : x ∈ modularSetStar w x₀) {u : ℕ → X}
    (hu : ∀ n, u n ∈ modularSetStar w x₀) :
    Tendsto (fun n ↦ convexModularDist w (u n) x) atTop (𝓝 0) ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0) := by
  constructor
  · intro hd lam hlam
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let δ : ℝ := min lam (lam * ε.toReal)
      have hδ_pos : 0 < δ := lt_min hlam (mul_pos hlam hε_pos)
      have hev : ∀ᶠ n in atTop, convexModularDist w (u n) x < δ :=
        hd.eventually (gt_mem_nhds hδ_pos)
      refine hev.mono fun n hn ↦ ?_
      have hne := hw.nonempty_convexModularDistSet (hu n) hx
      rw [convexModularDist_def] at hn
      rcases exists_lt_of_csInf_lt hne hn with ⟨mu, ⟨hmu_pos, hmu_le⟩, hmu_lt⟩
      have hmu_lam : mu ≤ lam := hmu_lt.le.trans (min_le_left _ _)
      have hmu_eps : mu / lam ≤ ε.toReal := by
        have h1 : mu ≤ lam * ε.toReal := hmu_lt.le.trans (min_le_right _ _)
        exact (div_le_iff₀ hlam).mpr (by linarith)
      calc
        w lam (u n) x ≤ ENNReal.ofReal (mu / lam) * w mu (u n) x :=
          hw.le_div_mul_of_le hmu_pos hmu_lam (u n) x
        _ ≤ ENNReal.ofReal (mu / lam) * 1 := mul_le_mul_right hmu_le _
        _ = ENNReal.ofReal (mu / lam) := mul_one _
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hmu_eps
        _ = ε := ENNReal.ofReal_toReal hε_top
  · intro hall
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hev : ∀ᶠ n in atTop, w (ε / 2) (u n) x < 1 :=
      (hall hhalf).eventually (gt_mem_nhds zero_lt_one)
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem : ε / 2 ∈ {r : ℝ | 0 < r ∧ w r (u n) x ≤ 1} := ⟨hhalf, (hN n hn).le⟩
    have hle : convexModularDist w (u n) x ≤ ε / 2 := by
      rw [convexModularDist_def]
      exact csInf_le (bddBelow_convexModularDistSet w (u n) x) hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (convexModularDist_nonneg w (u n) x)]
    linarith

/-- Characterization of $d_w$-convergence for convex modulars:
$\lim_{n \to \infty} d_w(u_n, x) = 0 \iff \forall \lambda > 0,\,
\lim_{n \to \infty} w_\lambda(u_n, x) = 0$. -/
theorem IsConvexModular.tendsto_modularDist_iff_forall_tendsto (hw : IsConvexModular w)
    {x₀ x : X} (hx : x ∈ modularSetStar w x₀) {u : ℕ → X}
    (hu : ∀ n, u n ∈ modularSetStar w x₀) :
    Tendsto (fun n ↦ modularDist w (u n) x) atTop (𝓝 0) ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → Tendsto (fun n ↦ w lam (u n) x) atTop (𝓝 0) := by
  rw [← hw.tendsto_convexModularDist_iff_forall_tendsto hx hu]
  constructor
  · intro hd
    have hmax : Tendsto (fun n ↦ max (modularDist w (u n) x) (modularDist w (u n) x ^ 2))
        atTop (𝓝 0) := by
      simpa using hd.max (hd.pow 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun n ↦ convexModularDist_nonneg w (u n) x)
      (fun n ↦ hw.convexModularDist_le_max_sq_modularDist (hu n) hx)
  · intro hd
    have hmax : Tendsto
        (fun n ↦ max (convexModularDist w (u n) x) (Real.sqrt (convexModularDist w (u n) x)))
        atTop (𝓝 0) := by
      simpa using hd.max (Real.continuous_sqrt.tendsto 0 |>.comp hd)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun n ↦ modularDist_nonneg w (u n) x)
      (fun n ↦ hw.modularDist_le_max_sqrt_convexModularDist (hu n) hx)

end ConvexDist

/-! ### Explicit Closed-Form Evaluations on `realDivModular` -/

section RealDivFormulas

/-- Closed-form Chistyakov distance for `realDivModular`:
$d_{w_{\mathrm{div}}}(x, y) = \sqrt{|x - y|}$. -/
theorem modularDist_realDiv (x y : ℝ) :
    modularDist realDivModular x y = Real.sqrt |x - y| := by
  rw [modularDist_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < Real.sqrt |x - y| + ε := by positivity
    refine csInf_le (bddBelow_modularDistSet realDivModular x y) ⟨hpos, ?_⟩
    simp only [realDivModular_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hpos]
    nlinarith [Real.mul_self_sqrt (abs_nonneg (x - y)), Real.sqrt_nonneg |x - y|]
  · refine le_csInf ?_ ?_
    · refine ⟨Real.sqrt |x - y| + 1, by positivity, ?_⟩
      simp only [realDivModular_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.mul_self_sqrt (abs_nonneg (x - y)), Real.sqrt_nonneg |x - y|]
    · rintro lam ⟨hlam_pos, hlam_le⟩
      simp only [realDivModular_apply] at hlam_le
      have hreal : |x - y| / lam ≤ lam :=
        (ENNReal.ofReal_le_ofReal_iff hlam_pos.le).mp hlam_le
      have hsq : |x - y| ≤ lam ^ 2 := by
        calc
          |x - y| ≤ lam * lam := (div_le_iff₀ hlam_pos).mp hreal
          _ = lam ^ 2 := (sq lam).symm
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hlam_pos.le)

/-- Closed-form Luxemburg distance for `realDivModular`:
$d_{w_{\mathrm{div}}}^*(x, y) = |x - y|$. -/
theorem convexModularDist_realDiv (x y : ℝ) :
    convexModularDist realDivModular x y = |x - y| := by
  rw [convexModularDist_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < |x - y| + ε := by positivity
    refine csInf_le (bddBelow_convexModularDistSet realDivModular x y) ⟨hpos, ?_⟩
    simp only [realDivModular_apply, ENNReal.ofReal_le_one]
    exact (div_le_one hpos).mpr (by linarith)
  · refine le_csInf ?_ ?_
    · refine ⟨|x - y| + 1, by positivity, ?_⟩
      simp only [realDivModular_apply, ENNReal.ofReal_le_one]
      exact (div_le_one (by positivity)).mpr (by linarith)
    · rintro lam ⟨hlam_pos, hlam_le⟩
      simp only [realDivModular_apply, ENNReal.ofReal_le_one] at hlam_le
      exact (div_le_one hlam_pos).mp hlam_le

end RealDivFormulas

end PaperLib.MetricModular
