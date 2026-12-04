module

public import PaperLib.Analysis.PDE.Quasilinear.KellerOsserman
public import PaperLib.Geometry.Riemannian.QuasilinearWeakInequalities
public import TauCeti.Geometry.Manifold.IsManifold.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Pre-Legendre Keller–Osserman Criterion and Geodesic-Graph CMC Solutions

Standalone analytical and geometric theory for pre-Legendre Keller–Osserman integrability,
geodesic-graph constant mean curvature (CMC) equations in warped products, and compact-support
principle sharpness witnesses on Riemannian manifolds, proved strictly under standard Lean axioms.

## Main definitions

* `PaperLib.Riemannian.preLegendreHInv`: generalized right-inverse $H_\varphi^{-1}$ of the
  pre-Legendre transform $H_\varphi(t) = t\varphi(t) - \int_0^t \varphi(s)\,\mathrm{d}s$.
* `PaperLib.Riemannian.IsPreLegendreKOZero`: pre-Legendre Keller–Osserman integrability condition
  $(H_\varphi^{-1} \circ F_{f,0})^{-1} \in L^1(0^+)$ near zero without $C^1$ regularity on
  $\varphi$.
* `PaperLib.Riemannian.IsGeodesicGraphCMCSolutionOn`: pointwise $C^2$ geodesic-graph CMC equation
  in a warped product $\mathbb{R} \times_h M$.

## Main results

* `PaperLib.Riemannian.isPreLegendreKOZero_iff_satisfiesKOZero_one`: equivalence between the
  pre-Legendre Keller–Osserman condition and the gradient-dependent condition $(\mathrm{KO}_0)$ for
  $l \equiv 1$ when $\varphi$ is $C^1$.
* `PaperLib.Riemannian.isGeodesicGraphCMCSolutionOn_const_horosphere_iff` and
  `PaperLib.Riemannian.isGeodesicGraphCMCSolutionOn_const_hypersphere_iff`: exact
  characterizations of constant geodesic-graph CMC slices over horospheres and hyperspheres.
* `PaperLib.Riemannian.exists_nonconst_local_horosphere_cmc_on_unitBall`: explicit non-constant
  smooth minimal ($H = 0$) horosphere geodesic graph $v(x) = -\frac{1}{2}\log(1 - \|x\|^2)$ on
  the open unit ball $B_1(0) \subset \mathbb{R}^m$.
* `PaperLib.Riemannian.hasCompactSupportPrinciple_of_compactSpace`: vacuous validity of the
  compact support principle on compact Riemannian manifolds.
* `PaperLib.Riemannian.shrinking_end_radial_subsolution_counterexample`: explicit radial
  subsolution counterexample on a shrinking warped end $g(r) = \exp(-r^\alpha)$.

## References

* M. P. Do Carmo and H. B. Lawson Jr., *On Alexandrov–Bernstein theorems in hyperbolic space*,
  Duke Math. J. **50** (1983), no. 4, 995–1003. https://doi.org/10.1215/S0012-7094-83-05041-X
* P. Pucci, M. Rigoli, and J. Serrin, *Qualitative properties for solutions of singular elliptic
  inequalities on complete manifolds*, J. Differential Equations **234** (2007), no. 2, 507–543.
  https://doi.org/10.1016/j.jde.2006.11.013
* L. J. Alías, P. Mastrolia, and M. Rigoli, *Maximum Principles and Geometric Applications*,
  Springer Monographs in Mathematics, Springer, Cham, 2016.
  https://doi.org/10.1007/978-3-319-24337-5
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.Riemannian

/-! ### 1. Pre-Legendre KO Condition and Geodesic-Graph Constant Mean Curvature Carrier -/

/-- Right-inverse $H_\varphi^{-1}(y) = \inf\{t \ge 0 \mid H_\varphi(t) \ge y\}$ of the pre-Legendre
transform $H_\varphi(t) = t\varphi(t) - \int_0^t \varphi(s)\,\mathrm{d}s$. -/
def preLegendreHInv (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ y ≤ EllipticPDE.preLegendreH φ t}

theorem preLegendreHInv_apply (φ : ℝ → ℝ) (y : ℝ) :
    preLegendreHInv φ y = sInf {t : ℝ | 0 ≤ t ∧ y ≤ EllipticPDE.preLegendreH φ t} := by
  rfl

theorem preLegendreHInv_nonneg (φ : ℝ → ℝ) (y : ℝ) : 0 ≤ preLegendreHInv φ y :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

theorem preLegendreHInv_of_nonpos (φ : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    preLegendreHInv φ y = 0 := by
  rw [preLegendreHInv_apply]
  exact le_antisymm
    (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨le_rfl, by simpa [EllipticPDE.preLegendreH_zero] using hy⟩)
    (Real.sInf_nonneg fun _ ht ↦ ht.1)

@[simp]
theorem preLegendreHInv_zero (φ : ℝ → ℝ) : preLegendreHInv φ 0 = 0 :=
  preLegendreHInv_of_nonpos φ le_rfl

/-- Pre-Legendre Keller–Osserman condition $(H_\varphi^{-1} \circ F_{f,0})^{-1} \in L^1(0^+)$ for
general continuous strictly increasing $\varphi$-Laplacian flux profiles (without assuming
$\varphi \in C^1$). -/
def IsPreLegendreKOZero (φ f : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ t ∈ Ioo 0 δ, 0 < EllipticPDE.potentialF f 0 t ∧
      ∃ s : ℝ, 0 ≤ s ∧ EllipticPDE.potentialF f 0 t < EllipticPDE.preLegendreH φ s) ∧
    IntegrableOn (fun t : ℝ ↦ (preLegendreHInv φ (EllipticPDE.potentialF f 0 t))⁻¹) (Ioc 0 δ)

theorem isPreLegendreKOZero_iff {φ f : ℝ → ℝ} :
    IsPreLegendreKOZero φ f ↔
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Ioo 0 δ, 0 < EllipticPDE.potentialF f 0 t ∧
          ∃ s : ℝ, 0 ≤ s ∧ EllipticPDE.potentialF f 0 t < EllipticPDE.preLegendreH φ s) ∧
        IntegrableOn
          (fun t : ℝ ↦ (preLegendreHInv φ (EllipticPDE.potentialF f 0 t))⁻¹) (Ioc 0 δ) := by
  rfl

/-- Pointwise $C^2$ geodesic-graph constant mean curvature equation on an open subset
$\Omega \subseteq M$ of a boundaryless Riemannian manifold $(M, g)$ in the warped product
$\mathbb{R} \times_h M$ ($\mathrm{d}s^2 + h(s)^2 g$): $v \in C^2(\Omega)$, $\varepsilon \in
\{1, -1\}$, and
$\mathrm{div}\!\left(\frac{\nabla v}{\sqrt{h(v)^2 + \|\nabla v\|^2}}\right) =
m \varepsilon h(v) H + \frac{m h(v) h'(v)}{\sqrt{h(v)^2 + \|\nabla v\|^2}}$ on $\Omega$. -/
def IsGeodesicGraphCMCSolutionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (h h' : ℝ → ℝ) (H ε : ℝ) (Ω : Set M) (v : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 2 v Ω ∧ (ε = 1 ∨ ε = -1) ∧
    ∀ x ∈ Ω,
      TauCeti.Manifold.divergence I
        (fun z : M ↦
          (Real.sqrt (h (v z) ^ 2 + ‖TauCeti.Manifold.mgradient I v z‖ ^ 2))⁻¹ •
            TauCeti.Manifold.mgradient I v z) x =
        (Module.finrank ℝ E : ℝ) * ε * h (v x) * H +
          (Module.finrank ℝ E : ℝ) * h (v x) * h' (v x) /
            Real.sqrt (h (v x) ^ 2 + ‖TauCeti.Manifold.mgradient I v x‖ ^ 2)

theorem isGeodesicGraphCMCSolutionOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {h h' : ℝ → ℝ} {H ε : ℝ} {Ω : Set M} {v : M → ℝ} :
    IsGeodesicGraphCMCSolutionOn I h h' H ε Ω v ↔
      ContMDiffOn I 𝓘(ℝ) 2 v Ω ∧ (ε = 1 ∨ ε = -1) ∧
        ∀ x ∈ Ω,
          TauCeti.Manifold.divergence I
            (fun z : M ↦
              (Real.sqrt (h (v z) ^ 2 + ‖TauCeti.Manifold.mgradient I v z‖ ^ 2))⁻¹ •
                TauCeti.Manifold.mgradient I v z) x =
            (Module.finrank ℝ E : ℝ) * ε * h (v x) * H +
              (Module.finrank ℝ E : ℝ) * h (v x) * h' (v x) /
                Real.sqrt (h (v x) ^ 2 + ‖TauCeti.Manifold.mgradient I v x‖ ^ 2) := by
  rfl

theorem IsGeodesicGraphCMCSolutionOn.contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {h h' : ℝ → ℝ} {H ε : ℝ} {Ω : Set M} {v : M → ℝ}
    (hv : IsGeodesicGraphCMCSolutionOn I h h' H ε Ω v) :
    ContMDiffOn I 𝓘(ℝ) 2 v Ω :=
  hv.1

theorem IsGeodesicGraphCMCSolutionOn.eps_eq_one_or_neg_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {h h' : ℝ → ℝ} {H ε : ℝ} {Ω : Set M} {v : M → ℝ}
    (hv : IsGeodesicGraphCMCSolutionOn I h h' H ε Ω v) :
    ε = 1 ∨ ε = -1 :=
  hv.2.1

theorem IsGeodesicGraphCMCSolutionOn.mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {h h' : ℝ → ℝ} {H ε : ℝ} {Ω Ω' : Set M} {v : M → ℝ}
    (hv : IsGeodesicGraphCMCSolutionOn I h h' H ε Ω v) (hsub : Ω' ⊆ Ω) :
    IsGeodesicGraphCMCSolutionOn I h h' H ε Ω' v :=
  ⟨hv.1.mono hsub, hv.2.1, fun x hx ↦ hv.2.2 x (hsub hx)⟩

@[simp]
theorem isGeodesicGraphCMCSolutionOn_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (h h' : ℝ → ℝ) (H ε : ℝ) (v : M → ℝ) :
    IsGeodesicGraphCMCSolutionOn I h h' H ε ∅ v ↔ ε = 1 ∨ ε = -1 := by
  simp [IsGeodesicGraphCMCSolutionOn, contMDiffOn_empty]

/-! ### 2. Pre-Legendre Equivalence, CMC Graph Slices, and Compact-Support Witnesses -/

section MainResults

/-- **Equivalence of pre-Legendre and gradient KO conditions when $l \equiv 1$ (standard Lean
axioms)**: for every $C^1$ $\varphi$-Laplacian flux profile $\varphi$, `IsPreLegendreKOZero φ f`
is equivalent to `EllipticPDE.SatisfiesKOZero φ f (fun _ ↦ 1)`. -/
theorem isPreLegendreKOZero_iff_satisfiesKOZero_one {φ f : ℝ → ℝ}
    (hφ : EllipticPDE.IsC1PhiLaplacianFlux φ) :
    IsPreLegendreKOZero φ f ↔ EllipticPDE.SatisfiesKOZero φ f (fun _ : ℝ ↦ 1) := by
  rw [isPreLegendreKOZero_iff, EllipticPDE.satisfiesKOZero_iff]
  have hderiv_pos : ∀ u : ℝ, 0 < u → 0 < deriv φ u :=
    (EllipticPDE.isC1PhiLaplacianFlux_iff.mp hφ).2.2
  have hK_eq_H : ∀ t ≥ 0,
      EllipticPDE.kellerOssermanK φ (fun _ : ℝ ↦ 1) t = EllipticPDE.preLegendreH φ t :=
    fun t ht ↦ (EllipticPDE.kellerOssermanK_const_one_eq_preLegendreH hφ ht).2
  have hinv_eq : ∀ y : ℝ,
      preLegendreHInv φ y = EllipticPDE.kellerOssermanKInv φ (fun _ : ℝ ↦ 1) y := by
    intro y
    rw [preLegendreHInv_apply, EllipticPDE.kellerOssermanKInv_def]
    congr 1
    ext t
    exact and_congr_right fun ht ↦ by rw [hK_eq_H t ht]
  have hceil_iff : ∀ y > 0,
      (∃ s : ℝ, 0 ≤ s ∧ y < EllipticPDE.preLegendreH φ s) ↔
        ENNReal.ofReal y < EllipticPDE.kellerOssermanKInfty φ (fun _ : ℝ ↦ 1) := by
    intro y _
    rw [EllipticPDE.kellerOssermanKInfty_def]
    simp only [div_one]
    constructor
    · rintro ⟨s, hs, hlt⟩
      rw [← hK_eq_H s hs] at hlt
      have hint_s := (EllipticPDE.kellerOssermanK_const_one_eq_preLegendreH hφ hs).1
      have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun u : ℝ ↦ u * deriv φ u :=
        (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          mul_nonneg (le_of_lt hu.1) (le_of_lt (hderiv_pos u hu.1))
      have hofReal_K : ENNReal.ofReal (EllipticPDE.kellerOssermanK φ (fun _ : ℝ ↦ 1) s) =
          ∫⁻ u in Ioc 0 s, ENNReal.ofReal (u * deriv φ u) := by
        rw [EllipticPDE.kellerOssermanK_of_nonneg _ _ hs]
        simp only [div_one]
        rw [intervalIntegral.integral_of_le hs, ← ofReal_integral_eq_lintegral_ofReal hint_s hnn_ae]
      have hlt_enn : ENNReal.ofReal y <
          ENNReal.ofReal (EllipticPDE.kellerOssermanK φ (fun _ : ℝ ↦ 1) s) :=
        ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hlt
      refine hlt_enn.trans_le ?_
      rw [hofReal_K]
      exact lintegral_mono_set Ioc_subset_Ioi_self
    · intro hlt_top
      have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ) := by
        ext u
        simp only [mem_Ioi, mem_iUnion, mem_Ioc]
        exact ⟨fun hu ↦ ⟨⌈u⌉₊, hu, Nat.le_ceil u⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
      have hmono_set : Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) (n : ℝ)) :=
        fun a b hab ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr hab)
      have hsup : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * deriv φ u) =
          ⨆ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (u * deriv φ u) := by
        rw [hunion, MeasureTheory.setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
      rw [hsup, lt_iSup_iff] at hlt_top
      obtain ⟨n, hn⟩ := hlt_top
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hint_n := (EllipticPDE.kellerOssermanK_const_one_eq_preLegendreH hφ hn_nn).1
      have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 (n : ℝ))] fun u : ℝ ↦ u * deriv φ u :=
        (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          mul_nonneg (le_of_lt hu.1) (le_of_lt (hderiv_pos u hu.1))
      have hofReal_K : ∫⁻ u in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (u * deriv φ u) =
          ENNReal.ofReal (EllipticPDE.preLegendreH φ n) := by
        rw [← hK_eq_H n hn_nn, EllipticPDE.kellerOssermanK_of_nonneg _ _ hn_nn]
        simp only [div_one]
        rw [intervalIntegral.integral_of_le hn_nn,
          ofReal_integral_eq_lintegral_ofReal hint_n hnn_ae]
      rw [hofReal_K] at hn
      have hH_pos : 0 < EllipticPDE.preLegendreH φ n := by
        by_contra hle0
        rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle0)] at hn
        exact not_lt_zero hn
      exact ⟨n, hn_nn, (ENNReal.ofReal_lt_ofReal_iff hH_pos).mp hn⟩
  simp_rw [hinv_eq]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun t _ ↦ and_congr_right fun hpos ↦ hceil_iff _ hpos

/-- **Constant horosphere slice characterization (standard Lean axioms)**: on any nonempty open
subset $\Omega \subseteq M$ ($\dim M \ge 1$) with $\varepsilon \in \{1, -1\}$, the constant height
$v \equiv s_0$ solves the horosphere geodesic-graph CMC equation on $\Omega$ if and only if
$\varepsilon H = -1$. -/
theorem isGeodesicGraphCMCSolutionOn_const_horosphere_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hm : 1 ≤ Module.finrank ℝ E)
    {Ω : Set M} (hΩ : Ω.Nonempty) {H ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s₀ : ℝ) :
    IsGeodesicGraphCMCSolutionOn I Real.exp Real.exp H ε Ω (fun _ : M ↦ s₀) ↔ ε * H = -1 := by
  rw [isGeodesicGraphCMCSolutionOn_iff]
  have hm_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm
  have hexp_pos : 0 < Real.exp s₀ := Real.exp_pos s₀
  have hvec_zero : (fun z : M ↦
      (Real.sqrt (Real.exp s₀ ^ 2 +
        ‖TauCeti.Manifold.mgradient I (fun _ : M ↦ s₀) z‖ ^ 2))⁻¹ •
        TauCeti.Manifold.mgradient I (fun _ : M ↦ s₀) z) = 0 := by
    ext z
    simp [TauCeti.Manifold.mgradient_const]
  constructor
  · rintro ⟨_, _, hdiv⟩
    obtain ⟨x₀, hx₀⟩ := hΩ
    have hx := hdiv x₀ hx₀
    rw [hvec_zero, TauCeti.Manifold.divergence_zero] at hx
    simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (le_of_lt hexp_pos)] at hx
    have hsimp : (Module.finrank ℝ E : ℝ) * Real.exp s₀ * Real.exp s₀ / Real.exp s₀ =
        (Module.finrank ℝ E : ℝ) * Real.exp s₀ := by
      field_simp [ne_of_gt hexp_pos]
    rw [hsimp] at hx
    have hfac : (Module.finrank ℝ E : ℝ) * Real.exp s₀ * (ε * H + 1) = 0 := by
      linarith
    have hprod_ne : (Module.finrank ℝ E : ℝ) * Real.exp s₀ ≠ 0 :=
      ne_of_gt (mul_pos hm_pos hexp_pos)
    have hsum := (mul_eq_zero.mp hfac).resolve_left hprod_ne
    linarith
  · intro hεH
    refine ⟨contMDiffOn_const, hε, fun x _ ↦ ?_⟩
    rw [hvec_zero, TauCeti.Manifold.divergence_zero]
    simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (le_of_lt hexp_pos)]
    have hsimp : (Module.finrank ℝ E : ℝ) * Real.exp s₀ * Real.exp s₀ / Real.exp s₀ =
        (Module.finrank ℝ E : ℝ) * Real.exp s₀ := by
      field_simp [ne_of_gt hexp_pos]
    rw [hsimp]
    calc (0 : ℝ) = (Module.finrank ℝ E : ℝ) * Real.exp s₀ * (ε * H + 1) := by
          rw [hεH]; ring
      _ = (Module.finrank ℝ E : ℝ) * ε * Real.exp s₀ * H +
            (Module.finrank ℝ E : ℝ) * Real.exp s₀ := by ring

/-- **Constant hypersphere slice characterization (standard Lean axioms)**: on any nonempty open
subset $\Omega \subseteq M$ ($\dim M \ge 1$) with $\varepsilon \in \{1, -1\}$, the constant height
$v \equiv s_0$ solves the hypersphere geodesic-graph CMC equation on $\Omega$ if and only if
$\varepsilon H = -\tanh(s_0)$ (which forces $|H| < 1$). -/
theorem isGeodesicGraphCMCSolutionOn_const_hypersphere_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hm : 1 ≤ Module.finrank ℝ E)
    {Ω : Set M} (hΩ : Ω.Nonempty) {H ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s₀ : ℝ) :
    IsGeodesicGraphCMCSolutionOn I Real.cosh Real.sinh H ε Ω (fun _ : M ↦ s₀) ↔
      ε * H = -Real.tanh s₀ := by
  rw [isGeodesicGraphCMCSolutionOn_iff]
  have hm_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm
  have hcosh_pos : 0 < Real.cosh s₀ := Real.cosh_pos s₀
  have hvec_zero : (fun z : M ↦
      (Real.sqrt (Real.cosh s₀ ^ 2 +
        ‖TauCeti.Manifold.mgradient I (fun _ : M ↦ s₀) z‖ ^ 2))⁻¹ •
        TauCeti.Manifold.mgradient I (fun _ : M ↦ s₀) z) = 0 := by
    ext z
    simp [TauCeti.Manifold.mgradient_const]
  constructor
  · rintro ⟨_, _, hdiv⟩
    obtain ⟨x₀, hx₀⟩ := hΩ
    have hx := hdiv x₀ hx₀
    rw [hvec_zero, TauCeti.Manifold.divergence_zero] at hx
    simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (le_of_lt hcosh_pos)] at hx
    have hsimp : (Module.finrank ℝ E : ℝ) * Real.cosh s₀ * Real.sinh s₀ / Real.cosh s₀ =
        (Module.finrank ℝ E : ℝ) * Real.sinh s₀ := by
      field_simp [ne_of_gt hcosh_pos]
    rw [hsimp] at hx
    rw [Real.tanh_eq_sinh_div_cosh]
    have hfac : (Module.finrank ℝ E : ℝ) * (ε * H * Real.cosh s₀ + Real.sinh s₀) = 0 := by
      linarith
    have hsum := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hm_pos)
    field_simp [ne_of_gt hcosh_pos]
    linarith
  · intro hεH
    refine ⟨contMDiffOn_const, hε, fun x _ ↦ ?_⟩
    rw [hvec_zero, TauCeti.Manifold.divergence_zero]
    simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (le_of_lt hcosh_pos)]
    have hsimp : (Module.finrank ℝ E : ℝ) * Real.cosh s₀ * Real.sinh s₀ / Real.cosh s₀ =
        (Module.finrank ℝ E : ℝ) * Real.sinh s₀ := by
      field_simp [ne_of_gt hcosh_pos]
    rw [hsimp]
    have hmul : ε * H * Real.cosh s₀ = -Real.sinh s₀ := by
      rw [hεH, Real.tanh_eq_sinh_div_cosh]
      field_simp [ne_of_gt hcosh_pos]
    calc (0 : ℝ) = (Module.finrank ℝ E : ℝ) * (ε * H * Real.cosh s₀ + Real.sinh s₀) := by
          rw [hmul]; ring
      _ = (Module.finrank ℝ E : ℝ) * ε * Real.cosh s₀ * H +
            (Module.finrank ℝ E : ℝ) * Real.sinh s₀ := by ring

/-- **Sharpness of entireness in Do Carmo–Lawson (standard Lean axioms)**: on the open unit ball
$B_1(0) \subset \mathbb{R}^m$ ($m \ge 1$), the hemisphere height
$v(x) = -\frac{1}{2}\log(1 - \|x\|^2)$ is a non-constant smooth geodesic graph of constant mean
curvature $H = 0 \in [-1, 1]$ over the horosphere $\mathbb{R}^m$. -/
theorem exists_nonconst_local_horosphere_cmc_on_unitBall {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : EuclideanSpace ℝ (Fin m) → ℝ,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) ∞ v
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
      IsGeodesicGraphCMCSolutionOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        Real.exp Real.exp 0 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) v ∧
      ∃ x y : EuclideanSpace ℝ (Fin m),
        x ∈ Metric.ball 0 1 ∧ y ∈ Metric.ball 0 1 ∧ v x ≠ v y := by
  let g : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * Real.log (1 - s)
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ‖x‖ ^ 2
  let v : EuclideanSpace ℝ (Fin m) → ℝ := g ∘ f
  have hv_cd : ContDiffOn ℝ ∞ v (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    intro x hx
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hpos : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
    have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 - ‖z‖ ^ 2) x :=
      contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ v x :=
      contDiffAt_const.mul (h1.log hpos)
    exact h2.contDiffWithinAt
  have hv_cmd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) ∞ v
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    contMDiffOn_iff_contDiffOn.mpr hv_cd
  have hgrad_formula : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v y =
        (NormedSpace.fromTangentSpace y).symm ((1 - ‖y‖ ^ 2)⁻¹ • y) := by
    intro y hy
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1my_pos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hg_deriv : HasDerivAt g ((1 / 2 : ℝ) * (1 - f y)⁻¹) (f y) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) (f y) :=
        ((hasDerivAt_const (f y) (1 : ℝ)).sub (hasDerivAt_id' (f y))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - f y)⁻¹) (f y) := by
        simpa [neg_div, one_div] using hd1.log (ne_of_gt h1my_pos)
      simpa [g, mul_neg, neg_mul] using hd2.const_mul (-(1 / 2 : ℝ))
    have hf_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) f y :=
      ((contDiff_norm_sq ℝ (n := (1 : ℕ∞ω))).contDiffAt.differentiableAt
        one_ne_zero).mdifferentiableAt
    apply (NormedSpace.fromTangentSpace y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.mgradient_comp_hasDerivAt hg_deriv hf_mdiff, map_smul]
    dsimp [f]
    rw [TauCeti.Manifold.mgradient_norm_sq_model_space]
    change ((1 / 2 : ℝ) * (1 - ‖y‖ ^ 2)⁻¹) • ((2 : ℕ) • y) = (1 - ‖y‖ ^ 2)⁻¹ • y
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 y, smul_smul]
    congr 1
    push_cast
    ring
  have hrad_formula : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      Real.sqrt (Real.exp (v y) ^ 2 +
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v y‖ ^ 2) =
        (1 - ‖y‖ ^ 2)⁻¹ := by
    intro y hy
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1my_pos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hexp_sq : Real.exp (v y) ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * v y = -Real.log (1 - ‖y‖ ^ 2) := by
        dsimp [v, g, f]
        ring
      rw [harg, Real.exp_neg, Real.exp_log h1my_pos]
    have hnorm_smul :
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v y‖ =
          (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ := by
      rw [hgrad_formula y hy, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1my_pos)]
    rw [hexp_sq, hnorm_smul]
    have hsum : (1 - ‖y‖ ^ 2)⁻¹ + ((1 - ‖y‖ ^ 2)⁻¹ * ‖y‖) ^ 2 =
        ((1 - ‖y‖ ^ 2)⁻¹) ^ 2 := by
      field_simp [ne_of_gt h1my_pos]
      ring
    rw [hsum, Real.sqrt_sq (le_of_lt (inv_pos.mpr h1my_pos))]
  have hflux_eq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      (Real.sqrt (Real.exp (v y) ^ 2 +
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v y‖ ^ 2))⁻¹ •
        TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v y =
        (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y) := by
    intro y hy
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h1my_pos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    apply (NormedSpace.fromTangentSpace y).injective
    rw [map_smul, hrad_formula y hy, hgrad_formula y hy, ContinuousLinearEquiv.apply_symm_apply,
      inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt h1my_pos), one_smul]
    rfl
  refine ⟨v, hv_cmd, ?_, ?_⟩
  · rw [isGeodesicGraphCMCSolutionOn_iff]
    refine ⟨hv_cmd.of_le (by simp), Or.inl rfl, fun x hx ↦ ?_⟩
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1mx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    set V : ∀ z : EuclideanSpace ℝ (Fin m),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) z :=
      fun z ↦ (Real.sqrt (Real.exp (v z) ^ 2 +
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v z‖ ^ 2))⁻¹ •
        TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) v z
    have hV_ev : V =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin m) ↦ y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hflux_eq y hy
    have hV_diff : DifferentiableAt ℝ V x :=
      differentiableAt_fun_id.congr_of_eventuallyEq hV_ev
    have hdiv := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space (V := V) hV_diff
    have hfderiv : fderiv ℝ V x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
      rw [hV_ev.fderiv_eq, fderiv_fun_id]
    dsimp only at hdiv
    rw [hdiv, hfderiv, ContinuousLinearMap.coe_id, LinearMap.trace_id, hrad_formula x hx]
    have hexp_sq : Real.exp (v x) ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * v x = -Real.log (1 - ‖x‖ ^ 2) := by
        dsimp [v, g, f]
        ring
      rw [harg, Real.exp_neg, Real.exp_log h1mx_pos]
    have hnum : (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) *
        Real.exp (v x) * Real.exp (v x) =
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) * (1 - ‖x‖ ^ 2)⁻¹ := by
      rw [mul_assoc, ← sq, hexp_sq]
    rw [hnum]
    field_simp [ne_of_gt h1mx_pos]
    ring
  · let e₀ : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • EuclideanSpace.single ⟨0, hm⟩ 1
    have he₀_norm : ‖e₀‖ = 1 / 2 := by
      simp [e₀, norm_smul]
    refine ⟨0, e₀, by simp, by rw [mem_ball_zero_iff, he₀_norm]; norm_num, ?_⟩
    have hv0 : v 0 = 0 := by simp [v, g, f]
    have hve₀ : v e₀ = -(1 / 2 : ℝ) * Real.log (3 / 4 : ℝ) := by
      dsimp [v, g, f]
      rw [he₀_norm]
      norm_num
    rw [hv0, hve₀]
    have hlog_neg : Real.log (3 / 4 : ℝ) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith

/-- **Vacuity of `(CSP)` on compact manifolds (standard Lean axioms)**: on any compact Riemannian
manifold, no manifold end exists, so `Riemannian.HasCompactSupportPrinciple` holds vacuously for
every $(\varphi, b, f, l)$, showing `[NoncompactSpace M]` is indispensable in compact-support
principle theorems. -/
theorem hasCompactSupportPrinciple_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) :
    Riemannian.HasCompactSupportPrinciple I φ b f l := by
  rw [Riemannian.hasCompactSupportPrinciple_def]
  intro Ω _ hend
  rw [Riemannian.isManifoldEnd_iff] at hend
  exact False.elim (hend.2.2.1 isClosed_closure.isCompact)

/-- **Shrinking-end radial counterexample (standard Lean axioms)**: for any $m \ge 2$, $\alpha > 2$,
$q \in (0, 1)$, and $\beta \in (0, (\alpha - 2) / (1 - q)]$, the warping profile
$g(r) = \exp(-r^\alpha)$ and positive vanishing profile $u(r) = r^{-\beta}$ satisfy:
1. $u(r) > 0$ for all $r > 0$ and $u(r) \to 0$ as $r \to \infty$,
2. the model radial Laplacian $(m - 1) g'(r) / g(r) = -(m - 1) \alpha r^{\alpha - 1} \to -\infty$
   as $r \to \infty$, and
3. there exists $C > 0$ such that $u''(r) + (m - 1) (g'(r) / g(r)) u'(r) \ge C u(r)^q$ for all
   $r \ge 2$. -/
theorem shrinking_end_radial_subsolution_counterexample
    {m : ℕ} (hm : 2 ≤ m) {α q β : ℝ} (hα : 2 < α) (hq1 : q < 1)
    (hβ_pos : 0 < β) (hβ_le : β ≤ (α - 2) / (1 - q)) :
    let g : ℝ → ℝ := fun r ↦ Real.exp (-(r ^ α))
    let u : ℝ → ℝ := fun r ↦ r ^ (-β)
    (∀ r > 0, 0 < u r) ∧
      Tendsto u atTop (𝓝 0) ∧
      (∀ r > 0, (m - 1 : ℝ) * (deriv g r / g r) = -(m - 1 : ℝ) * α * r ^ (α - 1)) ∧
      Tendsto (fun r : ℝ ↦ (m - 1 : ℝ) * (deriv g r / g r)) atTop atBot ∧
      ∃ C > 0, ∀ r ≥ 2,
        deriv (deriv u) r + (m - 1 : ℝ) * (deriv g r / g r) * deriv u r ≥ C * (u r) ^ q := by
  intro g u
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hg_deriv : ∀ r > 0, HasDerivAt g (-α * r ^ (α - 1) * g r) r := by
    intro r hr
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * r ^ (α - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
    have h2 : HasDerivAt (fun s : ℝ ↦ -(s ^ α)) (-(α * r ^ (α - 1))) r := h1.neg
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using h2.exp
  have hlap_eq : ∀ r > 0, (m - 1 : ℝ) * (deriv g r / g r) = -(m - 1 : ℝ) * α * r ^ (α - 1) := by
    intro r hr
    rw [(hg_deriv r hr).deriv]
    have hg_ne : g r ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hg_ne]
  have hu_deriv1 : ∀ r > 0, HasDerivAt u (-β * r ^ (-β - 1)) r := by
    intro r hr
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
  have hderiv_u_eq_on : ∀ r > 0, deriv u r = -β * r ^ (-β - 1) :=
    fun r hr ↦ (hu_deriv1 r hr).deriv
  have hu_deriv2 : ∀ r > 0, deriv (deriv u) r = β * (β + 1) * r ^ (-β - 2) := by
    intro r hr
    have hev : deriv u =ᶠ[𝓝 r] fun s : ℝ ↦ -β * s ^ (-β - 1) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hderiv_u_eq_on s hs
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ -β * s ^ (-β - 1))
        (-β * ((-β - 1) * r ^ (-β - 1 - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))).const_mul (-β)
    rw [hd.deriv]
    have hexp_eq : -β - 1 - 1 = -β - 2 := by ring
    rw [hexp_eq]
    ring
  refine ⟨fun r hr ↦ Real.rpow_pos_of_pos hr (-β), ?_, hlap_eq, ?_, ?_⟩
  · exact tendsto_rpow_neg_atTop hβ_pos
  · have htend_pow : Tendsto (fun r : ℝ ↦ r ^ (α - 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hconst_neg : -(m - 1 : ℝ) * α < 0 := by nlinarith
    have htend_mul : Tendsto (fun r : ℝ ↦ (-(m - 1 : ℝ) * α) * r ^ (α - 1)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hconst_neg htend_pow
    refine htend_mul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hlap_eq r hr).symm
  · set c_pos := (m - 1 : ℝ) * α * β
    have hc_pos : 0 < c_pos := mul_pos (mul_pos hm1_pos (by linarith)) hβ_pos
    refine ⟨c_pos, hc_pos, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := by linarith
    have hr_ge1 : 1 ≤ r := by linarith
    rw [hu_deriv2 r hr_pos, hlap_eq r hr_pos, hderiv_u_eq_on r hr_pos]
    have hterm1_pos : 0 < β * (β + 1) * r ^ (-β - 2) :=
      mul_pos (mul_pos hβ_pos (by linarith)) (Real.rpow_pos_of_pos hr_pos _)
    have hterm2 : (-(m - 1 : ℝ) * α * r ^ (α - 1)) * (-β * r ^ (-β - 1)) =
        c_pos * r ^ (α - 2 - β) := by
      have hmul_pow : r ^ (α - 1) * r ^ (-β - 1) = r ^ (α - 2 - β) := by
        rw [← Real.rpow_add hr_pos]
        congr 1
        ring
      calc (-(m - 1 : ℝ) * α * r ^ (α - 1)) * (-β * r ^ (-β - 1))
          = c_pos * (r ^ (α - 1) * r ^ (-β - 1)) := by dsimp [c_pos]; ring
        _ = c_pos * r ^ (α - 2 - β) := by rw [hmul_pow]
    rw [hterm2]
    have hu_omega : (u r) ^ q = r ^ (-β * q) := by
      dsimp [u]
      rw [← Real.rpow_mul (le_of_lt hr_pos)]
    rw [hu_omega]
    have hexp_ge : -β * q ≤ α - 2 - β := by
      have h1my : 0 < 1 - q := sub_pos.mpr hq1
      have hmul := (le_div_iff₀ h1my).mp hβ_le
      linarith
    have hpow_ge : r ^ (-β * q) ≤ r ^ (α - 2 - β) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge1 hexp_ge
    have hmul_ge : c_pos * r ^ (-β * q) ≤ c_pos * r ^ (α - 2 - β) :=
      mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hc_pos)
    linarith

end MainResults

end PaperLib.Riemannian

end
