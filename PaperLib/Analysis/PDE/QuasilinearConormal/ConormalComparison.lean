module

public import PaperLib.Analysis.PDE.QuasilinearConormal.HolderSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classical Conormal Solutions and Global $L^\infty$ Barrier Estimate

Formulation of classical and forward-complete solutions to one-dimensional quasilinear parabolic
initial-boundary value problems in divergence form with nonlinear conormal boundary fluxes,
up-to-the-boundary PDE extension on compact cylinders, and an unconditional global $L^\infty$
conormal barrier estimate via hyperbolic-cosine supersolutions.

## Main definitions

* `PaperLib.QuasilinearConormal.IsClassicalConormalSolOn`: classical conormal solutions on compact
  space-time cylinders $[a, b] \times [0, T]$.
* `PaperLib.QuasilinearConormal.IsClassicalConormalSol`: local-in-time classical conormal
  solutions on $[a, b] \times [0, T)$.
* `PaperLib.QuasilinearConormal.IsForwardCompleteConormalSol`: forward-complete classical conormal
  solutions on $[a, b] \times [0, \infty)$.

## Main results

* `PaperLib.QuasilinearConormal.IsClassicalConormalSolOn.pde_on_Icc`: up-to-the-boundary PDE
  extension on $[a, b] \times [0, T]$.
* `PaperLib.QuasilinearConormal.abs_le_of_isClassicalConormalSolOn`,
  `PaperLib.QuasilinearConormal.abs_le_of_isClassicalConormalSol`: global $L^\infty$ conormal
  barrier estimate under exterior boundary coercivity.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  `doi:10.1142/3302`.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, American Mathematical
  Society, 1968, `doi:10.1090/mmono/023`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics, vol. 12, American Mathematical Society, 1996, `doi:10.1090/gsm/012`.
-/

public section

noncomputable section

namespace PaperLib.QuasilinearConormal

open Set Filter
open scoped Topology

/-! ### Classical conormal solution predicates and up-to-the-boundary PDE extension -/

section ClassicalConormalSolutions

private lemma horizon_mem_nhds_of_pos {T : ENNReal} {t : ℝ} (ht₀ : 0 < t)
    (htT : ENNReal.ofReal t < T) : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < T} ∈ 𝓝 t := by
  rcases eq_or_ne T ⊤ with rfl | hT_top
  · exact Filter.eventually_of_mem (Ioi_mem_nhds ht₀) fun s (hs : 0 < s) ↦
      ⟨hs.le, ENNReal.ofReal_lt_top⟩
  · have ht_lt : t < T.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht₀.le hT_top).mp htT
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht₀ ht_lt) fun s hs ↦ ⟨hs.1.le, ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hT_top).mpr hs.2

private lemma exists_subhorizon_ge {T : ENNReal} {t : ℝ} (ht₀ : 0 ≤ t)
    (htT : ENNReal.ofReal t < T) : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < T ∧ t ≤ τ := by
  rcases eq_or_ne T ⊤ with rfl | hT_top
  · exact ⟨t + 1, by linarith, ENNReal.ofReal_lt_top, by linarith⟩
  · have ht_lt : t < T.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht₀ hT_top).mp htT
    refine ⟨(t + T.toReal) / 2, by linarith, ?_, by linarith⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hT_top).mpr (by linarith)

/-- Classical solution `z : ℝ → ℝ → ℝ` to the quasilinear conormal initial-boundary value problem
$z_t = \partial_{xx}(\Psi \circ z)$ on the compact cylinder $[a, b] \times [0, T]$ (`a < b`,
`0 < T`) with boundary fluxes $-\partial_x(\Psi \circ z)(a, t) + \psi_a(t, z(a, t)) = 0$ and
$\partial_x(\Psi \circ z)(b, t) + \psi_b(t, z(b, t)) = 0$ and initial profile `z₀`. -/
def IsClassicalConormalSolOn (β a b T : ℝ) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  a < b ∧ 0 < T ∧
    MemIntervalParabolicHolder21 β a b 0 T z ∧
    (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
    (∀ t ∈ Set.Icc 0 T,
      -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
        spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
    (∀ x ∈ Set.Icc a b, z x 0 = z₀ x)

/-- Definitional unfolding of `IsClassicalConormalSolOn`. -/
theorem isClassicalConormalSolOn_def (β a b T : ℝ) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) :
    IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z =
      (a < b ∧ 0 < T ∧
        MemIntervalParabolicHolder21 β a b 0 T z ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
          deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
        (∀ t ∈ Set.Icc 0 T,
          -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
            spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
        (∀ x ∈ Set.Icc a b, z x 0 = z₀ x)) := by rfl

@[grind =]
theorem isClassicalConormalSolOn_iff {β a b T : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ} :
    IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z ↔
      a < b ∧ 0 < T ∧
        MemIntervalParabolicHolder21 β a b 0 T z ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
          deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
        (∀ t ∈ Set.Icc 0 T,
          -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
            spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
        (∀ x ∈ Set.Icc a b, z x 0 = z₀ x) := by rfl

/-- Congruence of `IsClassicalConormalSolOn` under equality on `Set.Icc a b ×ˢ Set.Ici 0`. -/
theorem IsClassicalConormalSolOn.congr {β a b T : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z)
    (hzw : Set.EqOn (Function.uncurry z) (Function.uncurry w) (Set.Icc a b ×ˢ Set.Ici 0)) :
    IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ w := by
  obtain ⟨hab, hT, hholder, hpde, hbc, hic⟩ := isClassicalConormalSolOn_iff.mp hz
  have hzw_icc : Set.EqOn (Function.uncurry z) (Function.uncurry w) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    hzw.mono (Set.prod_mono_right Set.Icc_subset_Ici_self)
  rw [isClassicalConormalSolOn_iff]
  refine ⟨hab, hT, hholder.congr hzw_icc, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have ht_ev : z x =ᶠ[𝓝 t] w x :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s (hs : 0 < s) ↦
        hzw (x := (x, s)) ⟨mem_Icc_of_Ioo hx, hs.le⟩
    have hx_ev : (fun y ↦ Ψ (z y t)) =ᶠ[𝓝 x] fun y ↦ Ψ (w y t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        congrArg Ψ (hzw_icc (x := (y, t)) ⟨mem_Icc_of_Ioo hy, Set.Ioc_subset_Icc_self ht⟩)
    rw [← ht_ev.deriv_eq, ← hx_ev.deriv.deriv_eq]
    exact hpde x hx t ht
  · have hslice : Set.EqOn (fun x ↦ Ψ (z x t)) (fun x ↦ Ψ (w x t)) (Set.Icc a b) :=
      fun x hx ↦ congrArg Ψ (hzw_icc (x := (x, t)) ⟨hx, ht⟩)
    have hza : z a t = w a t := hzw_icc (x := (a, t)) ⟨⟨le_rfl, hab.le⟩, ht⟩
    have hzb : z b t = w b t := hzw_icc (x := (b, t)) ⟨⟨hab.le, le_rfl⟩, ht⟩
    rw [← spatialDerivOn_congr hslice ⟨le_rfl, hab.le⟩,
      ← spatialDerivOn_congr hslice ⟨hab.le, le_rfl⟩, ← hza, ← hzb]
    exact hbc t ht
  · have hw0 : z x 0 = w x 0 := hzw_icc (x := (x, 0)) ⟨hx, le_rfl, hT.le⟩
    exact hw0.symm.trans (hic x hx)

/-- Restricting a classical conormal solution from `[0, T₂]` to `[0, T₁]` (`0 < T₁ ≤ T₂`). -/
theorem IsClassicalConormalSolOn.mono_time {β a b T₁ T₂ : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hz : IsClassicalConormalSolOn β a b T₂ Ψ ψa ψb z₀ z)
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsClassicalConormalSolOn β a b T₁ Ψ ψa ψb z₀ z := by
  obtain ⟨hab, _, hholder, hpde, hbc, hic⟩ := isClassicalConormalSolOn_iff.mp hz
  rw [isClassicalConormalSolOn_iff]
  exact ⟨hab, hT₁, hholder.mono_time le_rfl hT₁₂ hT₁,
    fun x hx t ht ↦ hpde x hx t ⟨ht.1, ht.2.trans hT₁₂⟩,
    fun t ht ↦ hbc t ⟨ht.1, ht.2.trans hT₁₂⟩, hic⟩

/-- Extension of the interior PDE $z_t = \partial_{xx}(\Psi \circ z)$ up to the closed space-time
cylinder $[a, b] \times [0, T]$ for a classical conormal solution on $[a, b] \times [0, T]$ when
`Ψ ∈ C^2(ℝ)`. -/
theorem IsClassicalConormalSolOn.pde_on_Icc {β a b T : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hz : IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      timeDerivOn 0 T z x t = spatialSecondDerivOn a b (fun y ↦ Ψ (z y t)) x := by
  obtain ⟨hab, hT, hholder, hpde, _, _⟩ := isClassicalConormalSolOn_iff.mp hz
  have hΨ'_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
  have hΨ''_cont : Continuous (deriv (deriv Ψ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hΨ).2.2.continuous_deriv le_rfl
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDerivOn a b (fun y ↦ Ψ (z y p.2)) p.1)
      (Set.Icc a b ×ˢ Set.Icc 0 T) := by
    have hc₁ := (hΨ''_cont.comp_continuousOn hholder.continuousOn_uncurry).mul
      (hholder.continuousOn_spatialDerivOn.pow 2)
    have hc₂ := (hΨ'_cont.comp_continuousOn hholder.continuousOn_uncurry).mul
      hholder.continuousOn_spatialSecondDerivOn
    refine (hc₁.add hc₂).congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ ?_
    exact spatialSecondDerivOn_comp_eq hab hΨ
      ((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 s hs) hx
  have heq_open : Set.EqOn
      (fun p : ℝ × ℝ ↦ timeDerivOn 0 T z p.1 p.2)
      (fun p : ℝ × ℝ ↦ spatialSecondDerivOn a b (fun y ↦ Ψ (z y p.2)) p.1)
      (Set.Ioo a b ×ˢ Set.Ioo 0 T) := fun ⟨y, s⟩ ⟨hy, hs⟩ ↦ by
    dsimp only
    rw [timeDerivOn_eq_deriv z hs, spatialSecondDerivOn_eq_deriv (fun y' ↦ Ψ (z y' s)) hy]
    exact hpde y hy s ⟨hs.1, hs.2.le⟩
  have hclos : Set.Icc a b ×ˢ Set.Icc 0 T ⊆ closure (Set.Ioo a b ×ˢ Set.Ioo 0 T) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hT.ne]
  intro x hx t ht
  exact heq_open.of_subset_closure hholder.continuousOn_timeDerivOn hw_cont
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self) hclos (x := (x, t)) ⟨hx, ht⟩

/-- Local-in-time classical solution `z : ℝ → ℝ → ℝ` to the quasilinear conormal initial-boundary
value problem on $[a, b] \times [0, T)$ (`a < b`, `0 < T ≤ ∞`). -/
def IsClassicalConormalSol (β a b : ℝ) (T : ENNReal) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  a < b ∧ 0 < T ∧
    MemLocIntervalParabolicHolder21 β a b T z ∧
    (∀ x ∈ Set.Ioo a b, ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T →
      deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
      -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
        spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
    (∀ x ∈ Set.Icc a b, z x 0 = z₀ x)

/-- Definitional unfolding of `IsClassicalConormalSol`. -/
theorem isClassicalConormalSol_def (β a b : ℝ) (T : ENNReal) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) :
    IsClassicalConormalSol β a b T Ψ ψa ψb z₀ z =
      (a < b ∧ 0 < T ∧
        MemLocIntervalParabolicHolder21 β a b T z ∧
        (∀ x ∈ Set.Ioo a b, ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T →
          deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
          -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
            spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
        (∀ x ∈ Set.Icc a b, z x 0 = z₀ x)) := by rfl

@[grind =]
theorem isClassicalConormalSol_iff {β a b : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ} :
    IsClassicalConormalSol β a b T Ψ ψa ψb z₀ z ↔
      a < b ∧ 0 < T ∧
        MemLocIntervalParabolicHolder21 β a b T z ∧
        (∀ x ∈ Set.Ioo a b, ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T →
          deriv (z x) t = deriv (deriv (fun y ↦ Ψ (z y t))) x) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
          -spatialDerivOn a b (fun x ↦ Ψ (z x t)) a + ψa t (z a t) = 0 ∧
            spatialDerivOn a b (fun x ↦ Ψ (z x t)) b + ψb t (z b t) = 0) ∧
        (∀ x ∈ Set.Icc a b, z x 0 = z₀ x) := by rfl

/-- Congruence of `IsClassicalConormalSol` under equality on
`Set.Icc a b ×ˢ {t | 0 ≤ t ∧ ENNReal.ofReal t < T}`. -/
theorem IsClassicalConormalSol.congr {β a b : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : IsClassicalConormalSol β a b T Ψ ψa ψb z₀ z)
    (hzw : Set.EqOn (Function.uncurry z) (Function.uncurry w)
      (Set.Icc a b ×ˢ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})) :
    IsClassicalConormalSol β a b T Ψ ψa ψb z₀ w := by
  obtain ⟨hab, hT, hholder, hpde, hbc, hic⟩ := isClassicalConormalSol_iff.mp hz
  rw [isClassicalConormalSol_iff]
  refine ⟨hab, hT, hholder.congr hzw, fun x hx t ht₀ htT ↦ ?_, fun t ht₀ htT ↦ ?_, fun x hx ↦ ?_⟩
  · have ht_ev : z x =ᶠ[𝓝 t] w x :=
      Filter.eventually_of_mem (horizon_mem_nhds_of_pos ht₀ htT) fun s hs ↦
        hzw (x := (x, s)) ⟨mem_Icc_of_Ioo hx, hs⟩
    have hx_ev : (fun y ↦ Ψ (z y t)) =ᶠ[𝓝 x] fun y ↦ Ψ (w y t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        congrArg Ψ (hzw (x := (y, t)) ⟨mem_Icc_of_Ioo hy, ht₀.le, htT⟩)
    rw [← ht_ev.deriv_eq, ← hx_ev.deriv.deriv_eq]
    exact hpde x hx t ht₀ htT
  · have hslice : Set.EqOn (fun x ↦ Ψ (z x t)) (fun x ↦ Ψ (w x t)) (Set.Icc a b) :=
      fun x hx ↦ congrArg Ψ (hzw (x := (x, t)) ⟨hx, ht₀, htT⟩)
    have hza : z a t = w a t := hzw (x := (a, t)) ⟨⟨le_rfl, hab.le⟩, ht₀, htT⟩
    have hzb : z b t = w b t := hzw (x := (b, t)) ⟨⟨hab.le, le_rfl⟩, ht₀, htT⟩
    rw [← spatialDerivOn_congr hslice ⟨le_rfl, hab.le⟩,
      ← spatialDerivOn_congr hslice ⟨hab.le, le_rfl⟩, ← hza, ← hzb]
    exact hbc t ht₀ htT
  · have hw0 : z x 0 = w x 0 := hzw (x := (x, 0)) ⟨hx, le_rfl, by simpa using hT⟩
    exact hw0.symm.trans (hic x hx)

/-- Restricting a local-in-time classical conormal solution on `[0, T)` to a compact subhorizon
`[0, τ]` with `0 < τ` and `ENNReal.ofReal τ < T`. -/
theorem IsClassicalConormalSol.toOn {β a b τ : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hz : IsClassicalConormalSol β a b T Ψ ψa ψb z₀ z)
    (hτ₀ : 0 < τ) (hτT : ENNReal.ofReal τ < T) :
    IsClassicalConormalSolOn β a b τ Ψ ψa ψb z₀ z := by
  obtain ⟨hab, _, hholder, hpde, hbc, hic⟩ := isClassicalConormalSol_iff.mp hz
  rw [isClassicalConormalSolOn_iff]
  exact ⟨hab, hτ₀, (memLocIntervalParabolicHolder21_iff.mp hholder).2.2.2.2 τ hτ₀ hτT,
    fun x hx t ht ↦ hpde x hx t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hτT),
    fun t ht ↦ hbc t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hτT), hic⟩

/-- Forward-complete classical conormal solution on `[a, b] × [0, ∞)` (`T = ⊤`). -/
def IsForwardCompleteConormalSol (β a b : ℝ) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalConormalSol β a b ⊤ Ψ ψa ψb z₀ z

/-- Definitional unfolding of `IsForwardCompleteConormalSol`. -/
theorem isForwardCompleteConormalSol_def (β a b : ℝ) (Ψ : ℝ → ℝ) (ψa ψb : ℝ → ℝ → ℝ)
    (z₀ : ℝ → ℝ) (z : ℝ → ℝ → ℝ) :
    IsForwardCompleteConormalSol β a b Ψ ψa ψb z₀ z =
      IsClassicalConormalSol β a b ⊤ Ψ ψa ψb z₀ z := by rfl

@[simp, grind =]
theorem isForwardCompleteConormalSol_iff {β a b : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ} :
    IsForwardCompleteConormalSol β a b Ψ ψa ψb z₀ z ↔
      IsClassicalConormalSol β a b ⊤ Ψ ψa ψb z₀ z := by rfl

/-- Congruence of `IsForwardCompleteConormalSol` under equality on `Set.Icc a b ×ˢ Set.Ici 0`. -/
theorem IsForwardCompleteConormalSol.congr {β a b : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z w : ℝ → ℝ → ℝ}
    (hz : IsForwardCompleteConormalSol β a b Ψ ψa ψb z₀ z)
    (hzw : Set.EqOn (Function.uncurry z) (Function.uncurry w) (Set.Icc a b ×ˢ Set.Ici 0)) :
    IsForwardCompleteConormalSol β a b Ψ ψa ψb z₀ w :=
  isForwardCompleteConormalSol_iff.mpr <|
    (isForwardCompleteConormalSol_iff.mp hz).congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
      hzw (x := (x, t)) ⟨hx, ht.1⟩

/-- Restricting a forward-complete classical conormal solution to `[0, τ]` for `0 < τ`. -/
theorem IsForwardCompleteConormalSol.toOn {β a b τ : ℝ} {Ψ : ℝ → ℝ} {ψa ψb : ℝ → ℝ → ℝ}
    {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hz : IsForwardCompleteConormalSol β a b Ψ ψa ψb z₀ z) (hτ₀ : 0 < τ) :
    IsClassicalConormalSolOn β a b τ Ψ ψa ψb z₀ z :=
  (isForwardCompleteConormalSol_iff.mp hz).toOn hτ₀ ENNReal.ofReal_lt_top

end ClassicalConormalSolutions

/-! ### Global $L^\infty$ conormal barrier estimate -/

section BarrierEstimate

private lemma exists_min_time_of_compact_nonempty {Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hQ : IsCompact Q) (hf : ContinuousOn f Q)
    (hne : ∃ p ∈ Q, 0 ≤ f p) :
    ∃ p₀ ∈ Q, 0 ≤ f p₀ ∧ ∀ p ∈ Q, 0 ≤ f p → p₀.2 ≤ p.2 := by
  let S : Set (ℝ × ℝ) := {p ∈ Q | 0 ≤ f p}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed hQ.isClosed isClosed_Ici
  have hS_compact : IsCompact S := hQ.of_isClosed_subset hS_closed fun _ hp ↦ hp.1
  have hS_ne : S.Nonempty := let ⟨p, hpQ, hfp⟩ := hne; ⟨p, hpQ, hfp⟩
  obtain ⟨t₀, ⟨p₀, hp₀S, rfl⟩, ht₀_min⟩ := (hS_compact.image continuous_snd).exists_isLeast
    (hS_ne.image Prod.snd)
  exact ⟨p₀, hp₀S.1, hp₀S.2, fun p hpQ hfp ↦ ht₀_min ⟨p, ⟨hpQ, hfp⟩, rfl⟩⟩

private lemma deriv_within_Icc_left_nonpos_of_max {a b d : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hd : HasDerivWithinAt g d (Set.Icc a b) a)
    (hmax : ∀ x ∈ Set.Icc a b, g x ≤ g a) : d ≤ 0 := by
  have hsub : Set.Ioc a b ⊆ Set.Icc a b \ {a} := fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, ne_of_gt hx.1⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono a hsub)
  have hslope : Tendsto (fun x ↦ (g x - g a) / (x - a)) (𝓝[>] a) (𝓝 d) := by
    have hnhds : 𝓝[>] a ≤ 𝓝[Set.Ioc a b] a := by
      rw [nhdsWithin_le_iff, ← Set.Ioi_inter_Iic]
      exact inter_mem_nhdsWithin (Set.Ioi a) (Iic_mem_nhds hab)
    have ht' : Tendsto (fun x ↦ slope g a x) (𝓝[>] a) (𝓝 d) := ht.mono_left hnhds
    simp only [slope_def_field] at ht'
    exact ht'
  by_contra! hd
  have hev : ∀ᶠ x in 𝓝[>] a, (g x - g a) / (x - a) ≤ 0 ∧ 0 < (g x - g a) / (x - a) := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hd),
      eventually_nhdsWithin_of_forall fun _ hx ↦ hx,
      nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hpos (hax : a < x) (hxb : x < b)
    exact ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x ⟨hax.le, hxb.le⟩))
      (sub_nonneg.mpr hax.le), hpos⟩
  obtain ⟨_, hx1, hx2⟩ := (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem hev
  linarith

private lemma deriv_within_Icc_right_nonneg_of_max {a b d : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hd : HasDerivWithinAt g d (Set.Icc a b) b)
    (hmax : ∀ x ∈ Set.Icc a b, g x ≤ g b) : 0 ≤ d := by
  have hsub : Set.Ico a b ⊆ Set.Icc a b \ {b} := fun x hx ↦ ⟨⟨hx.1, hx.2.le⟩, ne_of_lt hx.2⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono b hsub)
  have hslope : Tendsto (fun x ↦ (g x - g b) / (x - b)) (𝓝[<] b) (𝓝 d) := by
    have hnhds : 𝓝[<] b ≤ 𝓝[Set.Ico a b] b := by
      rw [nhdsWithin_le_iff, ← Set.Iio_inter_Ici]
      exact inter_mem_nhdsWithin (Set.Iio b) (Ici_mem_nhds hab)
    have ht' : Tendsto (fun x ↦ slope g b x) (𝓝[<] b) (𝓝 d) := ht.mono_left hnhds
    simp only [slope_def_field] at ht'
    exact ht'
  by_contra! hd
  have hev : ∀ᶠ x in 𝓝[<] b, 0 ≤ (g x - g b) / (x - b) ∧ (g x - g b) / (x - b) < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hd),
      eventually_nhdsWithin_of_forall fun _ hx ↦ hx,
      nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with x hneg (hxb : x < b) (hax : a < x)
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr (hmax x ⟨hax.le, hxb.le⟩))
      (sub_nonpos.mpr hxb.le), hneg⟩
  obtain ⟨_, hx1, hx2⟩ := (nhdsWithin_Iio_neBot le_rfl).nonempty_of_mem hev
  linarith

private lemma second_deriv_nonpos_of_localMax {g : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax g x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra! hpos
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn le_rfl (by simp)
  have hx_int : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU_nhds
  have hd1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (deriv g) (interior U) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior).mp (hU_cd.mono interior_subset)).2.2
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg1.differentiableOn one_ne_zero x hx_int).differentiableAt
      (isOpen_interior.mem_nhds hx_int)).hasDerivAt
  have hd1_zero : deriv g x = 0 := hmax.hasDerivAt_eq_zero hd1.hasDerivAt
  have hslope : Tendsto (fun y ↦ (deriv g y - deriv g x) / (y - x)) (𝓝[>] x)
      (𝓝 (deriv (deriv g) x)) := by
    have hnhds : 𝓝[>] x ≤ 𝓝[Set.univ \ {x}] x :=
      nhdsWithin_mono x fun y (hy : x < y) ↦ ⟨trivial, ne_of_gt hy⟩
    have ht' : Tendsto (fun y ↦ slope (deriv g) x y) (𝓝[>] x) (𝓝 (deriv (deriv g) x)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd2.hasDerivWithinAt).mono_left hnhds
    simp only [slope_def_field] at ht'
    exact ht'
  have hev_pos : ∀ᶠ y in 𝓝[>] x, 0 < (deriv g y - deriv g x) / (y - x) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_pos)
  obtain ⟨η, hη, hη_max⟩ := Metric.eventually_nhds_iff.mp hmax
  let r : ℝ := min (δ / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hη)
  have hdg_pos : ∀ y ∈ Set.Ioc x (x + r), 0 < deriv g y := fun y hy ↦ by
    have hyx : 0 < y - x := sub_pos.mpr hy.1
    have hy_dist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos hyx]
      linarith [hy.2, min_le_left (δ / 2) (η / 2)]
    have hquot := hδ_prop hy_dist hy.1
    rw [hd1_zero, sub_zero] at hquot
    exact (div_pos_iff_of_pos_right hyx).mp hquot
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let s : ℝ := min r (ρ / 2)
  have hs : 0 < s := lt_min hr (half_pos hρ)
  have hsubU : Set.Icc x (x + s) ⊆ U := fun y hy ↦ hρU (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2, min_le_right r (ρ / 2)])
  have hdiff_s : DifferentiableOn ℝ g (Set.Icc x (x + s)) :=
    (hU_cd.differentiableOn (by norm_num)).mono hsubU
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x < x + s)
    hdiff_s.continuousOn fun y hy ↦ (hdiff_s.differentiableAt (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
  have hcs : c ∈ Set.Ioc x (x + r) := ⟨hc.1, hc.2.le.trans (by linarith [min_le_left r (ρ / 2)])⟩
  have hgt : g x < g (x + s) := by
    have hpos_mul : 0 < deriv g c * s := mul_pos (hdg_pos c hcs) hs
    have heq : deriv g c = (g (x + s) - g x) / s := by simpa [add_sub_cancel_left] using hmv
    rw [heq, div_mul_cancel₀ _ hs.ne'] at hpos_mul
    linarith
  have hs_lt_eta : s < η :=
    lt_of_le_of_lt ((min_le_left r (ρ / 2)).trans (min_le_right (δ / 2) (η / 2)))
      (half_lt_self hη)
  have hle : g (x + s) ≤ g x := hη_max (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs]
    exact hs_lt_eta)
  linarith

private lemma cosh_le_cosh_of_abs_le {u v : ℝ} (h : |u| ≤ v) : Real.cosh u ≤ Real.cosh v := by
  rw [← Real.cosh_abs, Real.cosh_eq, Real.cosh_eq]
  have hu : 0 ≤ |u| := abs_nonneg u
  have he1 : Real.exp |u| ≤ Real.exp v := Real.exp_le_exp.mpr h
  have hprod : 0 ≤ (Real.exp v - Real.exp |u|) * (1 - Real.exp (-(|u| + v))) :=
    mul_nonneg (sub_nonneg.mpr he1)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hrel : Real.exp v - Real.exp |u| - (Real.exp (-|u|) - Real.exp (-v)) =
      (Real.exp v - Real.exp |u|) * (1 - Real.exp (-(|u| + v))) := by
    have h1 : Real.exp v * Real.exp (-(|u| + v)) = Real.exp (-|u|) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp |u| * Real.exp (-(|u| + v)) = Real.exp (-v) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  linarith

private lemma sinh_sq_le_cosh_mul_sinh {u L : ℝ} (hu : |u| ≤ L) :
    (Real.sinh u) ^ 2 ≤ Real.cosh u * Real.sinh L := by
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have habs_lt : |Real.sinh u| ≤ Real.cosh u := by
    have hdiff : Real.cosh u - |Real.sinh u| = Real.exp (-|u|) := by
      rcases le_total 0 u with hu₀ | hu₀
      · rw [abs_of_nonneg hu₀, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu₀),
          Real.cosh_eq, Real.sinh_eq]
        ring
      · rw [abs_of_nonpos hu₀, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu₀),
          Real.cosh_eq, Real.sinh_eq, neg_neg]
        ring
    linarith [Real.exp_pos (-|u|)]
  have hmono : Monotone Real.sinh :=
    monotone_of_deriv_nonneg Real.differentiable_sinh fun x ↦ by
      rw [Real.deriv_sinh]; exact (Real.cosh_pos x).le
  have habs_sinh : |Real.sinh u| ≤ Real.sinh L := by
    have habs_eq : |Real.sinh u| = Real.sinh |u| := by
      rcases le_total 0 u with hu₀ | hu₀
      · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu₀), abs_of_nonneg hu₀]
      · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu₀), abs_of_nonpos hu₀, Real.sinh_neg]
    rw [habs_eq]
    exact hmono hu
  calc
    (Real.sinh u) ^ 2 = |Real.sinh u| * |Real.sinh u| := by rw [← sq_abs, sq]
    _ ≤ Real.cosh u * Real.sinh L :=
      mul_le_mul habs_lt habs_sinh (abs_nonneg _) hcosh_pos.le

private lemma cosh_barrier_upper_bound_on {β a b T M_bd : ℝ} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r) (hM_bd : 0 ≤ M_bd)
    (hcoerc : ∀ t ∈ Set.Icc 0 T, ∀ r : ℝ, M_bd < |r| → 0 ≤ r * ψa t r ∧ 0 ≤ r * ψb t r)
    (hz : IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z)
    {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc 0 T) :
    z x t ≤ max M_bd (sSup ((fun y ↦ |z₀ y|) '' Set.Icc a b)) := by
  obtain ⟨hab, hT, hholder, _, hbc, hic⟩ := isClassicalConormalSolOn_iff.mp hz
  have hpde_icc := hz.pde_on_Icc hΨ
  let M₀ : ℝ := sSup ((fun y ↦ |z₀ y|) '' Set.Icc a b)
  let M : ℝ := max M_bd M₀
  have hM_nonneg : 0 ≤ M := hM_bd.trans (le_max_left _ _)
  have hz₀_cont : ContinuousOn (fun y ↦ |z₀ y|) (Set.Icc a b) :=
    ((hholder.slice_memIntervalC2Holder ⟨le_rfl, hT.le⟩).continuousOn.congr
      fun y hy ↦ (hic y hy).symm).abs
  have hbdd : BddAbove ((fun y ↦ |z₀ y|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hz₀_cont).bddAbove
  have hz_init_le : ∀ y ∈ Set.Icc a b, z y 0 ≤ M := fun y hy ↦ by
    rw [hic y hy]
    exact ((le_abs_self _).trans (le_csSup hbdd ⟨y, hy, rfl⟩)).trans (le_max_right _ _)
  let xc : ℝ := (a + b) / 2
  let R : ℝ := M + Real.cosh (b - a)
  have hΨ'_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
  have hΨ''_cont : Continuous (deriv (deriv Ψ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hΨ).2.2.continuous_deriv le_rfl
  obtain ⟨A₁_raw, hA₁_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨ'_cont.continuousOn : ContinuousOn (deriv Ψ) (Set.Icc (-R) R))
  obtain ⟨A₂_raw, hA₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨ''_cont.continuousOn : ContinuousOn (deriv (deriv Ψ)) (Set.Icc (-R) R))
  let A₁ : ℝ := max A₁_raw 1
  let A₂ : ℝ := max A₂_raw 0
  have : 0 < A₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hA₂_nonneg : 0 ≤ A₂ := le_max_right _ _
  have : 0 < Real.sinh (b - a) := Real.sinh_pos_iff.mpr (sub_pos.mpr hab)
  let Λ : ℝ := A₁ + A₂ * Real.sinh (b - a) + 1
  have hΛ_pos : 0 < Λ := by positivity
  have hstrict : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 →
      ∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc 0 T,
        z y s < M + ε₀ * Real.exp (Λ * (s - T)) * Real.cosh (y - xc) := by
    intro ε₀ hε₀_pos hε₀_le
    let ε : ℝ := ε₀ * Real.exp (-Λ * T)
    have hε_pos : 0 < ε := mul_pos hε₀_pos (Real.exp_pos _)
    let B : ℝ → ℝ → ℝ := fun y s ↦ M + ε * Real.exp (Λ * s) * Real.cosh (y - xc)
    have hB_eq : ∀ y s, B y s = M + ε₀ * Real.exp (Λ * (s - T)) * Real.cosh (y - xc) :=
      fun y s ↦ by
        dsimp [B, ε]
        rw [mul_assoc ε₀, ← Real.exp_add, show -Λ * T + Λ * s = Λ * (s - T) by ring]
    have hcoeff_bounds : ∀ s ∈ Set.Icc 0 T, 0 < ε * Real.exp (Λ * s) ∧ ε * Real.exp (Λ * s) ≤ 1 :=
      fun s hs ↦ ⟨mul_pos hε_pos (Real.exp_pos _), by
        have hexp_le : Real.exp (Λ * (s - T)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΛ_pos.le (sub_nonpos.mpr hs.2))
        calc
          ε * Real.exp (Λ * s) = ε₀ * Real.exp (Λ * (s - T)) := by
            dsimp [ε]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 1 * 1 := mul_le_mul hε₀_le hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1⟩
    have hxc_dist : ∀ y ∈ Set.Icc a b, |y - xc| ≤ b - a := fun y hy ↦
      abs_sub_le_iff.mpr ⟨by dsimp [xc]; linarith [hy.2, hab], by dsimp [xc]; linarith [hy.1, hab]⟩
    have hB_range : ∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc 0 T, B y s ∈ Set.Icc (-R) R ∧ M < B y s :=
      fun y hy s hs ↦ by
        obtain ⟨hc_pos, hc_le⟩ := hcoeff_bounds s hs
        have hcosh_ge : 1 ≤ Real.cosh (y - xc) := Real.one_le_cosh _
        have hcosh_le : Real.cosh (y - xc) ≤ Real.cosh (b - a) :=
          cosh_le_cosh_of_abs_le (hxc_dist y hy)
        have hgt : M < B y s := by
          dsimp [B]
          linarith [mul_pos hc_pos (Real.cosh_pos (y - xc))]
        have hleR : B y s ≤ R := by
          dsimp [B, R]
          nlinarith [Real.cosh_pos (y - xc)]
        exact ⟨⟨by linarith, hleR⟩, hgt⟩
    by_contra! hnot
    obtain ⟨y₀, hy₀, s₀, hs₀, hle₀⟩ := hnot
    rw [← hB_eq] at hle₀
    let Q : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
    have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    have hB_cont : Continuous (Function.uncurry B) := by
      unfold Function.uncurry B; fun_prop
    have hdiff_cont : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1 p.2 - B p.1 p.2) Q :=
      hholder.continuousOn_uncurry.sub hB_cont.continuousOn
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, hge_zero, ht'_min⟩ :=
      exists_min_time_of_compact_nonempty hQ hdiff_cont
        ⟨(y₀, s₀), ⟨hy₀, hs₀⟩, sub_nonneg.mpr hle₀⟩
    dsimp only at hx' ht' hge_zero ht'_min
    have ht'_pos : 0 < t' := by
      rcases eq_or_lt_of_le ht'.1 with ht0 | htpos
      · exfalso
        have h1 := hz_init_le x' hx'
        have h2 := (hB_range x' hx' t' ht').2
        rw [← ht0] at hge_zero h2
        linarith
      · exact htpos
    have hmax_slice : ∀ y ∈ Set.Icc a b, z y t' ≤ B y t' := fun y hy ↦ by
      have htend : Tendsto (fun s ↦ z y s - B y s) (𝓝[<] t') (𝓝 (z y t' - B y t')) := by
        have hc := (hdiff_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hy, hs⟩).continuousWithinAt ht'
        have hnhds : 𝓝[<] t' ≤ 𝓝[Set.Icc 0 T] t' := by
          rw [nhdsWithin_le_iff]
          filter_upwards [eventually_nhdsWithin_of_forall fun _ (hs : _ < t') ↦ hs.le,
            nhdsWithin_le_nhds (Ioi_mem_nhds ht'_pos)] with s hs1 hs2
          exact ⟨hs2.le, hs1.trans ht'.2⟩
        exact hc.mono_left hnhds
      have hle_zero : z y t' - B y t' ≤ 0 := by
        refine le_of_tendsto htend ?_
        filter_upwards [eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
          nhdsWithin_le_nhds (Ioi_mem_nhds ht'_pos)] with s (hst : s < t') (hs0 : 0 < s)
        by_contra! hpos
        have hmin := ht'_min (y, s) ⟨hy, hs0.le, hst.le.trans ht'.2⟩ hpos.le
        linarith
      linarith
    have heq_star : z x' t' = B x' t' := le_antisymm (hmax_slice x' hx') (by linarith)
    have ht_deriv_ge : Λ * (ε * Real.exp (Λ * t')) * Real.cosh (x' - xc) ≤
        timeDerivOn 0 T z x' t' := by
      let gt : ℝ → ℝ := fun s ↦ z x' s - B x' s
      have hgt_d : HasDerivWithinAt gt
          (timeDerivOn 0 T z x' t' - Λ * (ε * Real.exp (Λ * t')) * Real.cosh (x' - xc))
          (Set.Icc 0 T) t' := by
        have hzd : HasDerivWithinAt (z x') (timeDerivOn 0 T z x' t') (Set.Icc 0 T) t' := by
          rw [timeDerivOn_apply]
          exact (((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.2.1 x' hx').differentiableOn
            one_ne_zero t' ht').hasDerivWithinAt
        have hBd : HasDerivAt (B x') (Λ * (ε * Real.exp (Λ * t')) * Real.cosh (x' - xc)) t' := by
          have hexp : HasDerivAt (fun s ↦ Real.exp (Λ * s)) (Real.exp (Λ * t') * Λ) t' := by
            simpa using ((hasDerivAt_id' t').const_mul Λ).exp
          simpa [B] using ((hexp.const_mul ε).mul_const (Real.cosh (x' - xc))).const_add M
            |>.congr_deriv (by ring)
        exact hzd.sub hBd.hasDerivWithinAt
      have hgt_d' : HasDerivWithinAt gt
          (timeDerivOn 0 T z x' t' - Λ * (ε * Real.exp (Λ * t')) * Real.cosh (x' - xc))
          (Set.Icc 0 t') t' := hgt_d.mono (Set.Icc_subset_Icc_right ht'.2)
      have hgt_max' : ∀ s ∈ Set.Icc 0 t', gt s ≤ gt t' := fun s hs ↦ by
        dsimp [gt]
        rw [heq_star, sub_self]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [heq_star, sub_self]
        · by_contra! hpos
          linarith [ht'_min (x', s) ⟨hx', hs.1, hs.2.trans ht'.2⟩ hpos.le]
      linarith [deriv_within_Icc_right_nonneg_of_max ht'_pos hgt_d' hgt_max']
    have hz_star_range : z x' t' ∈ Set.Icc (-R) R ∧ M < z x' t' := by
      rw [heq_star]; exact hB_range x' hx' t' ht'
    have hcoerc_star := hcoerc t' ht' (z x' t')
      (lt_of_le_of_lt (le_max_left _ _) (hz_star_range.2.trans_le (le_abs_self _)))
    have hz_star_pos : 0 < z x' t' := lt_of_le_of_lt hM_nonneg hz_star_range.2
    let gx : ℝ → ℝ := fun y ↦ z y t' - B y t'
    have hgx_cd : ContDiffOn ℝ 2 gx (Set.Icc a b) := by
      have hB_cd : ContDiff ℝ 2 (fun y ↦ B y t') := by unfold B; fun_prop
      exact ((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht').sub hB_cd.contDiffOn
    have hgx_d : ∀ y ∈ Set.Icc a b,
        HasDerivWithinAt gx
          (spatialDerivOn a b (fun w ↦ z w t') y - ε * Real.exp (Λ * t') * Real.sinh (y - xc))
          (Set.Icc a b) y := fun y hy ↦ by
      have hzd : HasDerivWithinAt (fun w ↦ z w t') (spatialDerivOn a b (fun w ↦ z w t') y)
          (Set.Icc a b) y := by
        rw [spatialDerivOn_apply]
        exact (((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht').differentiableOn
          (by norm_num) y hy).hasDerivWithinAt
      have hBd : HasDerivAt (fun w ↦ B w t') (ε * Real.exp (Λ * t') * Real.sinh (y - xc)) y := by
        have hcosh : HasDerivAt (fun w ↦ Real.cosh (w - xc)) (Real.sinh (y - xc) * 1) y :=
          ((hasDerivAt_id' y).sub_const xc).cosh
        simpa [B] using (hcosh.const_mul (ε * Real.exp (Λ * t'))).const_add M
      exact hzd.sub hBd.hasDerivWithinAt
    have hgx_max : ∀ y ∈ Set.Icc a b, gx y ≤ gx x' := fun y hy ↦ by
      dsimp [gx]; rw [heq_star, sub_self]; exact sub_nonpos.mpr (hmax_slice y hy)
    rcases eq_or_lt_of_le hx'.1 with hxa | hax'
    · -- Case 1: x' = a
      have ha_icc : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
      have hdx_le : spatialDerivOn a b (fun w ↦ z w t') a -
          ε * Real.exp (Λ * t') * Real.sinh (a - xc) ≤ 0 :=
        deriv_within_Icc_left_nonpos_of_max hab (hgx_d a ha_icc) (fun y hy ↦ hxa ▸ hgx_max y hy)
      have hsinh_neg : Real.sinh (a - xc) < 0 :=
        Real.sinh_neg_iff.mpr (by dsimp [xc]; linarith)
      have hc_pos := (hcoeff_bounds t' ht').1
      have hzx_neg : spatialDerivOn a b (fun w ↦ z w t') a < 0 := by nlinarith
      have hflux_neg : spatialDerivOn a b (fun w ↦ Ψ (z w t')) a < 0 := by
        change spatialDerivOn a b (Ψ ∘ fun w ↦ z w t') a < 0
        rw [spatialDerivOn_comp_eq (hΨ.differentiable (by norm_num))
          (((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht').differentiableOn
            (by norm_num)) ha_icc]
        exact mul_neg_of_pos_of_neg (hΨ' (z a t')) hzx_neg
      have hx'_eq_a : x' = a := hxa.symm
      have hψa_nonneg : 0 ≤ ψa t' (z a t') :=
        nonneg_of_mul_nonneg_right (hx'_eq_a ▸ hcoerc_star.1) (hx'_eq_a ▸ hz_star_pos)
      linarith [(hbc t' ht').1]
    · rcases eq_or_lt_of_le hx'.2 with hxb | hx'b
      · -- Case 2: x' = b
        have hb_icc : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
        have hdx_ge : 0 ≤ spatialDerivOn a b (fun w ↦ z w t') b -
            ε * Real.exp (Λ * t') * Real.sinh (b - xc) :=
          deriv_within_Icc_right_nonneg_of_max hab (hgx_d b hb_icc) (fun y hy ↦ hxb ▸ hgx_max y hy)
        have hsinh_pos' : 0 < Real.sinh (b - xc) :=
          Real.sinh_pos_iff.mpr (by dsimp [xc]; linarith)
        have hc_pos := (hcoeff_bounds t' ht').1
        have hzx_pos : 0 < spatialDerivOn a b (fun w ↦ z w t') b := by nlinarith
        have hflux_pos : 0 < spatialDerivOn a b (fun w ↦ Ψ (z w t')) b := by
          change 0 < spatialDerivOn a b (Ψ ∘ fun w ↦ z w t') b
          rw [spatialDerivOn_comp_eq (hΨ.differentiable (by norm_num))
            (((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht').differentiableOn
              (by norm_num)) hb_icc]
          exact mul_pos (hΨ' (z b t')) hzx_pos
        have hx'_eq_b : x' = b := hxb
        have hψb_nonneg : 0 ≤ ψb t' (z b t') :=
          nonneg_of_mul_nonneg_right (hx'_eq_b ▸ hcoerc_star.2) (hx'_eq_b ▸ hz_star_pos)
        linarith [(hbc t' ht').2]
      · -- Case 3: x' ∈ Set.Ioo a b
        have hx'_ioo : x' ∈ Set.Ioo a b := ⟨hax', hx'b⟩
        have hgx_locMax : IsLocalMax gx x' :=
          Filter.eventually_of_mem (Icc_mem_nhds hax' hx'b) fun y hy ↦ hgx_max y hy
        have hgx_cd_at : ContDiffAt ℝ 2 gx x' := hgx_cd.contDiffAt (Icc_mem_nhds hax' hx'b)
        have hd1_zero : deriv gx x' = 0 :=
          hgx_locMax.hasDerivAt_eq_zero ((hgx_cd_at.differentiableAt (by norm_num)).hasDerivAt)
        have hd2_nonpos : deriv (deriv gx) x' ≤ 0 :=
          second_deriv_nonpos_of_localMax hgx_locMax hgx_cd_at
        have hd1_eq : spatialDerivOn a b (fun w ↦ z w t') x' =
            ε * Real.exp (Λ * t') * Real.sinh (x' - xc) := by
          have h1 := (hgx_d x' hx').derivWithin (uniqueDiffOn_Icc hab x' hx')
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hax' hx'b), hd1_zero] at h1
          linarith
        have hd2_eq : spatialSecondDerivOn a b (fun w ↦ z w t') x' -
            ε * Real.exp (Λ * t') * Real.cosh (x' - xc) = deriv (deriv gx) x' := by
          rw [← spatialSecondDerivOn_eq_deriv gx hx'_ioo]
          conv_rhs => rw [spatialSecondDerivOn_apply]
          have heq_dw : Set.EqOn (derivWithin gx (Set.Icc a b))
              (fun y ↦ spatialDerivOn a b (fun w ↦ z w t') y -
                ε * Real.exp (Λ * t') * Real.sinh (y - xc)) (Set.Icc a b) :=
            fun y hy ↦ (hgx_d y hy).derivWithin (uniqueDiffOn_Icc hab y hy)
          rw [derivWithin_congr heq_dw (heq_dw hx')]
          have hzd2 : HasDerivWithinAt (spatialDerivOn a b (fun w ↦ z w t'))
              (spatialSecondDerivOn a b (fun w ↦ z w t') x') (Set.Icc a b) x' := by
            rw [spatialSecondDerivOn_apply, spatialDerivOn_def]
            exact ((((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht').derivWithin
              (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).differentiableOn one_ne_zero x'
              hx').hasDerivWithinAt
          have hBd2 : HasDerivAt (fun y ↦ ε * Real.exp (Λ * t') * Real.sinh (y - xc))
              (ε * Real.exp (Λ * t') * Real.cosh (x' - xc)) x' := by
            simpa using (((hasDerivAt_id' x').sub_const xc).sinh.const_mul
              (ε * Real.exp (Λ * t')))
          have hsub_d : HasDerivWithinAt
              (fun y ↦ spatialDerivOn a b (fun w ↦ z w t') y -
                ε * Real.exp (Λ * t') * Real.sinh (y - xc))
              (spatialSecondDerivOn a b (fun w ↦ z w t') x' -
                ε * Real.exp (Λ * t') * Real.cosh (x' - xc)) (Set.Icc a b) x' :=
            hzd2.sub hBd2.hasDerivWithinAt
          exact (hsub_d.derivWithin (uniqueDiffOn_Icc hab x' hx')).symm
        have hzxx_le : spatialSecondDerivOn a b (fun w ↦ z w t') x' ≤
            ε * Real.exp (Λ * t') * Real.cosh (x' - xc) := by linarith
        have hpde_at : timeDerivOn 0 T z x' t' =
            spatialSecondDerivOn a b (Ψ ∘ fun y ↦ z y t') x' :=
          hpde_icc x' hx' t' ht'
        rw [spatialSecondDerivOn_comp_eq hab hΨ
          ((memIntervalParabolicHolder21_iff.mp hholder).2.2.2.2.1 t' ht') hx'] at hpde_at
        have hA₁_b : deriv Ψ (z x' t') ≤ A₁ := by
          have hb := hA₁_raw (z x' t') hz_star_range.1
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
        have hA₂_b : deriv (deriv Ψ) (z x' t') ≤ A₂ := by
          have hb := hA₂_raw (z x' t') hz_star_range.1
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
        obtain ⟨hc_pos, hc_le⟩ := hcoeff_bounds t' ht'
        let c_star : ℝ := ε * Real.exp (Λ * t')
        let sh : ℝ := Real.sinh (x' - xc)
        let ch : ℝ := Real.cosh (x' - xc)
        have hch_pos : 0 < ch := Real.cosh_pos (x' - xc)
        have hsinh_sq : sh ^ 2 ≤ ch * Real.sinh (b - a) :=
          sinh_sq_le_cosh_mul_sinh (hxc_dist x' hx')
        have hterm1 : deriv (deriv Ψ) (z x' t') * (spatialDerivOn a b (fun w ↦ z w t') x') ^ 2 ≤
            A₂ * Real.sinh (b - a) * c_star * ch := by
          rw [hd1_eq]
          have h1 : deriv (deriv Ψ) (z x' t') * (c_star * sh) ^ 2 ≤ A₂ * (c_star ^ 2 * sh ^ 2) :=
            (mul_le_mul_of_nonneg_right hA₂_b (sq_nonneg (c_star * sh))).trans_eq (by ring)
          have hc_sq : c_star ^ 2 ≤ c_star := by
            calc c_star ^ 2 = c_star * c_star := sq c_star
              _ ≤ c_star * 1 := mul_le_mul_of_nonneg_left hc_le hc_pos.le
              _ = c_star := mul_one c_star
          have h2 : c_star ^ 2 * sh ^ 2 ≤ c_star * (ch * Real.sinh (b - a)) :=
            mul_le_mul hc_sq hsinh_sq (sq_nonneg sh) hc_pos.le
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 hA₂_nonneg).trans_eq (by ring))
        have hterm2 : deriv Ψ (z x' t') * spatialSecondDerivOn a b (fun w ↦ z w t') x' ≤
            A₁ * c_star * ch := by
          calc
            deriv Ψ (z x' t') * spatialSecondDerivOn a b (fun w ↦ z w t') x' ≤
                deriv Ψ (z x' t') * (c_star * ch) :=
              mul_le_mul_of_nonneg_left hzxx_le (hΨ' (z x' t')).le
            _ ≤ A₁ * (c_star * ch) :=
              mul_le_mul_of_nonneg_right hA₁_b (mul_nonneg hc_pos.le hch_pos.le)
            _ = A₁ * c_star * ch := by ring
        have hstrict_lt : (A₁ + A₂ * Real.sinh (b - a)) * c_star * ch < Λ * c_star * ch := by
          have hlt1 : A₁ + A₂ * Real.sinh (b - a) < Λ := by dsimp [Λ]; linarith
          exact mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right hlt1 hc_pos) hch_pos
        have hsum_eq : (A₁ + A₂ * Real.sinh (b - a)) * c_star * ch =
            A₂ * Real.sinh (b - a) * c_star * ch + A₁ * c_star * ch := by ring
        linarith [hstrict_lt, hsum_eq, ht_deriv_ge]
  by_contra! hgt
  let C : ℝ := Real.cosh (b - a)
  have hC_pos : 0 < C := Real.cosh_pos (b - a)
  let ε₀ : ℝ := min 1 ((z x t - M) / (2 * C))
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (div_pos (sub_pos.mpr hgt) (by positivity))
  have hstep := hstrict ε₀ hε₀_pos (min_le_left _ _) x hx t ht
  have hexp_le : Real.exp (Λ * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΛ_pos.le (sub_nonpos.mpr ht.2))
  have hcosh_le : Real.cosh (x - xc) ≤ C :=
    cosh_le_cosh_of_abs_le (abs_sub_le_iff.mpr
      ⟨by dsimp [xc]; linarith [hx.2, hab], by dsimp [xc]; linarith [hx.1, hab]⟩)
  have hε₀_le : ε₀ * C ≤ (z x t - M) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans_eq
      (by field_simp [hC_pos.ne'])
  have hprod : ε₀ * Real.exp (Λ * (t - T)) * Real.cosh (x - xc) ≤ ε₀ * C := by
    calc
      ε₀ * Real.exp (Λ * (t - T)) * Real.cosh (x - xc) ≤ ε₀ * 1 * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hε₀_pos.le) hcosh_le
          (Real.cosh_pos _).le (mul_nonneg hε₀_pos.le zero_le_one)
      _ = ε₀ * C := by ring
  linarith

private lemma deriv_neg_apply (f : ℝ → ℝ) (x : ℝ) : deriv (fun y ↦ -f y) x = -deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact hd.hasDerivAt.neg.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ -f y) x := fun h ↦ by
      have heq : f = fun y ↦ -(-f y) := by ext y; simp
      rw [heq] at hd
      exact hd h.neg
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]

private lemma IsClassicalConormalSolOn.neg {β a b T : ℝ} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hz : IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z) :
    IsClassicalConormalSolOn β a b T (fun r ↦ -Ψ (-r))
      (fun t r ↦ -ψa t (-r)) (fun t r ↦ -ψb t (-r)) (fun x ↦ -z₀ x) (fun x t ↦ -z x t) := by
  obtain ⟨hab, hT, hholder, hpde, hbc, hic⟩ := isClassicalConormalSolOn_iff.mp hz
  rw [isClassicalConormalSolOn_iff]
  refine ⟨hab, hT, hholder.neg, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : (fun y ↦ -Ψ (-(-z y t))) = fun y ↦ -Ψ (z y t) := by ext y; simp
    have hd1 : deriv (fun y ↦ -Ψ (z y t)) = fun y ↦ -deriv (fun w ↦ Ψ (z w t)) y := by
      ext y; exact deriv_neg_apply _ y
    rw [heq, deriv_neg_apply, hd1, deriv_neg_apply, hpde x hx t ht]
  · have hslice : (fun x ↦ -Ψ (-(-z x t))) = fun x ↦ -Ψ (z x t) := by ext x; simp
    rw [hslice, spatialDerivOn_neg, spatialDerivOn_neg]
    simp only [neg_neg]
    obtain ⟨hbca, hbcb⟩ := hbc t ht
    exact ⟨by linarith, by linarith⟩
  · simp [hic x hx]

/-- **Global $L^\infty$ conormal barrier estimate** on a compact cylinder `[a, b] × [0, T]`: if
`Ψ ∈ C^2(ℝ)` satisfies `Ψ'(r) > 0` everywhere and both boundary fluxes oppose excursions outside
`[-M_bd, M_bd]` (`M_bd ≥ 0`), then every classical conormal solution satisfies
`|z(x, t)| ≤ max M_bd (sup_{y ∈ [a, b]} |z₀(y)|)`. -/
theorem abs_le_of_isClassicalConormalSolOn {β a b T M_bd : ℝ} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r) (hM_bd : 0 ≤ M_bd)
    (hcoerc : ∀ t ∈ Set.Icc 0 T, ∀ r : ℝ, M_bd < |r| → 0 ≤ r * ψa t r ∧ 0 ≤ r * ψb t r)
    (hz : IsClassicalConormalSolOn β a b T Ψ ψa ψb z₀ z)
    {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc 0 T) :
    |z x t| ≤ max M_bd (sSup ((fun y ↦ |z₀ y|) '' Set.Icc a b)) := by
  have hub := cosh_barrier_upper_bound_on hΨ hΨ' hM_bd hcoerc hz hx ht
  have hΨ_neg : ContDiff ℝ 2 (fun r ↦ -Ψ (-r)) := (hΨ.comp contDiff_neg).neg
  have hΨ'_neg : ∀ r : ℝ, 0 < deriv (fun s ↦ -Ψ (-s)) r := fun r ↦ by
    have hd : HasDerivAt (fun s ↦ -Ψ (-s)) (deriv Ψ (-r)) r := by
      have h1 : HasDerivAt (fun s ↦ Ψ (-s)) (deriv Ψ (-r) * (-1)) r :=
        ((hΨ.differentiable (by norm_num) (-r)).hasDerivAt).comp r (hasDerivAt_neg r)
      exact (h1.neg).congr_deriv (by ring)
    rw [hd.deriv]
    exact hΨ' (-r)
  have hcoerc_neg : ∀ s ∈ Set.Icc 0 T, ∀ r : ℝ, M_bd < |r| →
      0 ≤ r * (-ψa s (-r)) ∧ 0 ≤ r * (-ψb s (-r)) := fun s hs r hr ↦ by
    rw [← abs_neg] at hr
    obtain ⟨ha, hb⟩ := hcoerc s hs (-r) hr
    exact ⟨by linarith, by linarith⟩
  have hlb := cosh_barrier_upper_bound_on hΨ_neg hΨ'_neg hM_bd hcoerc_neg hz.neg hx ht
  simp only [abs_neg] at hlb
  exact abs_le.mpr ⟨by linarith, hub⟩

/-- **Global $L^\infty$ conormal barrier estimate** on `[a, b] × [0, T)` (`T ∈ (0, ∞]`). -/
theorem abs_le_of_isClassicalConormalSol {β a b M_bd : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₀ : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r) (hM_bd : 0 ≤ M_bd)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
      ∀ r : ℝ, M_bd < |r| → 0 ≤ r * ψa t r ∧ 0 ≤ r * ψb t r)
    (hz : IsClassicalConormalSol β a b T Ψ ψa ψb z₀ z)
    {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht₀ : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    |z x t| ≤ max M_bd (sSup ((fun y ↦ |z₀ y|) '' Set.Icc a b)) := by
  obtain ⟨τ, hτ₀, hτT, htτ⟩ := exists_subhorizon_ge ht₀ htT
  exact abs_le_of_isClassicalConormalSolOn hΨ hΨ' hM_bd
    (fun s hs ↦ hcoerc s hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hτT))
    (hz.toOn hτ₀ hτT) hx ⟨ht₀, htτ⟩

end BarrierEstimate


end PaperLib.QuasilinearConormal
