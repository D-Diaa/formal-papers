/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.SingularPerturbation.StraighteningCoordinates
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Dynamics.SingularPerturbation.SlowlyVaryingDichotomy
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Bump-Function Boundary Modification for Fast--Slow Systems

Following Fenichel (1979, Section 6) and Jones (1995), compact normally hyperbolic critical
manifolds with boundary are localized and globally modified to eliminate boundary escape while
preserving exact dynamics in an interior neighborhood:

1. **Smooth compactly-supported cutoff extensions (`cutoffExtend`, `contDiff_cutoffExtend`,
   `hasCompactSupport_cutoffExtend`, `tsupport_cutoffExtend_subset`)**: extending locally $C^m$
   functions on an open set $U$ to globally $C^m$ functions via a cutoff supported inside $U$.
2. **Global bump-function fast--slow modification (`bumpCutRemainder`, `bumpModifiedFastField`,
   `bumpModifiedSlowField`, `exists_bumpModified_fastSlow_system`)**: constructing global $C^r$
   compactly-supported modifications with uniform exponential dichotomy on $\overline{W_s}$,
   exact coincidence on $B(0, \delta) \times V_s \times B(0, \varepsilon_0)$, arbitrarily small
   global $z$-derivative and $z$-Lipschitz constant $\le \eta$, and slow-trajectory confinement
   and lifting.
3. **Overflowing and inflowing radial boundary modifications (`overflowingModify`,
   `inflowingModify`, `exists_overflowing_inflowing_modify`, `mem_closedBall_of_inflowing`,
   `mem_closedBall_of_overflowing`)**: smooth radial boundary perturbations on Euclidean balls
   with strict boundary inner-product signs yielding forward and backward ball invariance.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations (in `PaperLib.Dynamics.Hyperbolic.SingularPerturbation`)

* `cutoffExtend`, `contDiff_cutoffExtend`, `hasCompactSupport_cutoffExtend`,
  `tsupport_cutoffExtend_subset`, `cutoffExtend_eq_self`, `cutoffExtend_eq_zero`.
* `bumpCutRemainder`, `bumpCutRemainder_eq_self`, `bumpCutRemainder_eq_zero`,
  `bumpModifiedFastField`, `bumpModifiedFastField_eq_straightened`,
  `bumpModifiedFastField_eq_linear`, `bumpModifiedSlowField`, `bumpModifiedSlowField_eq_self`,
  `bumpModifiedSlowField_eq_zero`, `exists_bumpModified_fastSlow_system`.
* `overflowingModify`, `inflowingModify`, `exists_overflowing_inflowing_modify`,
  `mem_closedBall_of_inflowing`, `mem_closedBall_of_overflowing`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53--98, Section 6.
  DOI: `10.1016/0022-0396(79)90152-9`.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, Berlin, 1995, 44--118.
  DOI: `10.1007/bfb0095239`.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**, Springer,
  Cham, 2015. DOI: `10.1007/978-3-319-12316-5`, ISBN: `978-3-319-12315-8`.
-/

public section

namespace PaperLib.Dynamics.Hyperbolic.SingularPerturbation

open Set Filter Topology Metric

/-! ### Part 1: Smooth compactly-supported cutoff extensions -/

section CutoffExtension

variable {E W : Type*}

/-- The scalar cutoff extension $F_\chi(x) = \chi(x) \cdot F(x)$ of a function $F \colon E \to W$
by a scalar cutoff $\chi \colon E \to \mathbb{R}$. -/
@[expose] def cutoffExtend [SMul ℝ W] (χ : E → ℝ) (F : E → W) : E → W :=
  fun x ↦ χ x • F x

/-- Definitional equality for `cutoffExtend`. -/
lemma cutoffExtend_def [SMul ℝ W] (χ : E → ℝ) (F : E → W) :
    cutoffExtend χ F = fun x ↦ χ x • F x :=
  rfl

/-- Pointwise evaluation of `cutoffExtend`. -/
@[simp, grind =]
lemma cutoffExtend_apply [SMul ℝ W] (χ : E → ℝ) (F : E → W) (x : E) :
    cutoffExtend χ F x = χ x • F x :=
  rfl

/-- `cutoffExtend χ F x` agrees with `F x` wherever `χ x = 1`. -/
lemma cutoffExtend_eq_self [AddCommMonoid W] [Module ℝ W] {χ : E → ℝ} {F : E → W} {x : E}
    (hχ : χ x = 1) :
    cutoffExtend χ F x = F x := by
  simp [cutoffExtend, hχ]

/-- `cutoffExtend χ F x` vanishes wherever `χ x = 0`. -/
lemma cutoffExtend_eq_zero [AddCommMonoid W] [Module ℝ W] {χ : E → ℝ} {F : E → W} {x : E}
    (hχ : χ x = 0) :
    cutoffExtend χ F x = 0 := by
  simp [cutoffExtend, hχ]

/-- The topological support of `cutoffExtend χ F` is contained in `tsupport χ`. -/
theorem tsupport_cutoffExtend_subset [TopologicalSpace E] [AddCommMonoid W] [Module ℝ W]
    (χ : E → ℝ) (F : E → W) :
    tsupport (cutoffExtend χ F) ⊆ tsupport χ := by
  refine closure_minimal (subset_trans ?_ subset_closure) isClosed_closure
  intro x hx
  simp only [Function.mem_support, cutoffExtend_apply] at hx ⊢
  intro h0
  exact hx (by simp [h0])

/-- `cutoffExtend χ F` has compact support whenever `χ` has compact support. -/
theorem hasCompactSupport_cutoffExtend [TopologicalSpace E] [AddCommMonoid W] [Module ℝ W]
    {χ : E → ℝ} (hχ : HasCompactSupport χ) (F : E → W) :
    HasCompactSupport (cutoffExtend χ F) :=
  hχ.of_isClosed_subset isClosed_closure (tsupport_cutoffExtend_subset χ F)

/-- If $F$ is $C^m$ on an open set $U$ and $\chi$ is globally $C^m$ with
$\mathrm{tsupport}(\chi) \subseteq U$, then `cutoffExtend χ F` is globally $C^m$. -/
theorem contDiff_cutoffExtend [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : WithTop ℕ∞} {U : Set E}
    {χ : E → ℝ} {F : E → W} (hU : IsOpen U) (hF : ContDiffOn ℝ m F U)
    (hχ : ContDiff ℝ m χ) (htsupp : tsupport χ ⊆ U) :
    ContDiff ℝ m (cutoffExtend χ F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffOn.smul hF).contDiffAt (hU.mem_nhds hx)
  · have hx_not : x ∈ (tsupport χ)ᶜ := fun h ↦ hx (htsupp h)
    have hzero : cutoffExtend χ F =ᶠ[𝓝 x] (0 : E → W) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_not] with y hy
      have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [cutoffExtend, hχ0]
    exact (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq hzero

end CutoffExtension

/-! ### Part 2: Global bump-function modification with small remainder Lipschitz constant -/

section GlobalBumpModification

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- The triple bump-cut straightened remainder
$\widehat{R}(z, y, \varepsilon) = \chi_f(\delta^{-1} z) \chi_s(y) \chi_\varepsilon(\varepsilon)
R(z, y, \varepsilon)$. -/
@[expose] noncomputable def bumpCutRemainder (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ)
    (z : Ef) (y : Es) (ε : ℝ) : Ef :=
  (χf (δ⁻¹ • z) * χs y * χε ε) • straightenedFastRemainder f g h0 z y ε

/-- Definitional equality for `bumpCutRemainder`. -/
lemma bumpCutRemainder_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ)
    (z : Ef) (y : Es) (ε : ℝ) :
    bumpCutRemainder f g h0 χf χs χε δ z y ε =
      (χf (δ⁻¹ • z) * χs y * χε ε) • straightenedFastRemainder f g h0 z y ε :=
  rfl

/-- The globally modified fast vector field
$\widehat{f}(z, y, \varepsilon) = A_{\mathrm{ext}}(y) z + \widehat{R}(z, y, \varepsilon)$. -/
@[expose] noncomputable def bumpModifiedFastField (A_ext : Es → (Ef →L[ℝ] Ef))
    (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ) (z : Ef) (y : Es) (ε : ℝ) : Ef :=
  A_ext y z + bumpCutRemainder f g h0 χf χs χε δ z y ε

/-- Definitional equality for `bumpModifiedFastField`. -/
lemma bumpModifiedFastField_def (A_ext : Es → (Ef →L[ℝ] Ef))
    (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ) (z : Ef) (y : Es) (ε : ℝ) :
    bumpModifiedFastField A_ext f g h0 χf χs χε δ z y ε =
      A_ext y z + bumpCutRemainder f g h0 χf χs χε δ z y ε :=
  rfl

/-- The globally modified slow vector field
$\widehat{g}(z, y, \varepsilon) = \chi_f(\delta^{-1} z) \chi_s(y) \chi_\varepsilon(\varepsilon)
\widetilde{g}(z, y, \varepsilon)$. -/
@[expose] noncomputable def bumpModifiedSlowField (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ) (z : Ef) (y : Es) (ε : ℝ) : Es :=
  (χf (δ⁻¹ • z) * χs y * χε ε) • straightenedSlowField g h0 z y ε

/-- Definitional equality for `bumpModifiedSlowField`. -/
lemma bumpModifiedSlowField_def (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (χf : Ef → ℝ) (χs : Es → ℝ) (χε : ℝ → ℝ) (δ : ℝ) (z : Ef) (y : Es) (ε : ℝ) :
    bumpModifiedSlowField g h0 χf χs χε δ z y ε =
      (χf (δ⁻¹ • z) * χs y * χε ε) • straightenedSlowField g h0 z y ε :=
  rfl

/-- Helper: a continuous function with compact support is globally norm-bounded. -/
private lemma exists_global_bound_of_hasCompactSupport {E W : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup W]
    {F : E → W} (hF_cont : Continuous F) (hF_supp : HasCompactSupport F) :
    ∃ M ≥ 0, ∀ x : E, ‖F x‖ ≤ M := by
  rcases hF_supp.exists_bound_of_continuousOn hF_cont.continuousOn with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport F
  · exact le_trans (hC x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- Helper: `fderiv` of a compactly-supported $C^1$ function has support inside `tsupport F`. -/
private lemma tsupport_fderiv_subset {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E → W) :
    tsupport (fderiv ℝ F) ⊆ tsupport F := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hx_not
  have hzero : F =ᶠ[𝓝 x] (0 : E → W) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_not] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf0 : fderiv ℝ F x = 0 := by
    rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : W)
  exact hx hf0

/-- Helper: the transverse linearization $y \mapsto D_x f(h_0(y), y, 0)$ is $C^r$ on open $U_s$
whenever $f \in C^{r+1}((U_f \times U_s) \times I)$ and $h_0 \in C^r(U_s)$. -/
private lemma contDiffOn_transverseLinearization {r : ℕ} {Uf : Set Ef} {Us : Set Es} {I : Set ℝ}
    {f : Ef → Es → ℝ → Ef} {h0 : Es → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hh0 : ContDiffOn ℝ (r : WithTop ℕ∞) h0 Us) (hmap : ∀ y ∈ Us, h0 y ∈ Uf) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)) Us := by
  let ιz : Ef →L[ℝ] ((Ef × Es) × ℝ) :=
    ((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es)).prod (0 : Ef →L[ℝ] ℝ)
  let F : (Ef × Es) × ℝ → Ef := fun p ↦ f p.1.1 p.1.2 p.2
  have hF_deriv : ContDiffOn ℝ (r : WithTop ℕ∞) (fderiv ℝ F) ((Uf ×ˢ Us) ×ˢ I) := by
    have hf' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) F ((Uf ×ˢ Us) ×ˢ I) := by
      simpa [F, Nat.cast_add, Nat.cast_one] using hf
    exact hf'.fderiv_of_isOpen ((hUf.prod hUs).prod hI) le_rfl
  have hbase : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun y : Es ↦ ((h0 y, y), (0 : ℝ))) Us :=
    (hh0.prodMk contDiffOn_id).prodMk contDiffOn_const
  have hcomp_deriv : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun y : Es ↦ (fderiv ℝ F ((h0 y, y), 0)).comp ιz) Us := by
    let ΦL : (((Ef × Es) × ℝ) →L[ℝ] Ef) →L[ℝ] (Ef →L[ℝ] Ef) :=
      (ContinuousLinearMap.compL ℝ Ef ((Ef × Es) × ℝ) Ef).flip ιz
    exact ΦL.contDiff.comp_contDiffOn (hF_deriv.comp hbase (fun y hy ↦ ⟨⟨hmap y hy, hy⟩, h0I⟩))
  refine hcomp_deriv.congr (fun y hy ↦ ?_)
  have hpt : ((h0 y, y), (0 : ℝ)) ∈ (Uf ×ˢ Us) ×ˢ I := ⟨⟨hmap y hy, hy⟩, h0I⟩
  have h1le : (1 : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  have hF_at : HasFDerivAt F (fderiv ℝ F ((h0 y, y), 0)) ((h0 y, y), 0) :=
    (((hf.of_le h1le).differentiableOn one_ne_zero _ hpt).differentiableAt
      (((hUf.prod hUs).prod hI).mem_nhds hpt)).hasFDerivAt
  have hinj : HasFDerivAt (fun x : Ef ↦ ((x, y), (0 : ℝ))) ιz (h0 y) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (h0 y)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) y (h0 y))).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (h0 y))
  exact (hF_at.comp (h0 y) hinj).fderiv

/-- **Global bump-function modification of a normally hyperbolic fast--slow system**:
given a $C^{r+1}$ fast--slow system $(f, g)$ with $C^{r+2}$ normally hyperbolic critical manifold
$h_0$ on $U_s$, a compact subset $K_s \subseteq U_s$, and any prescribed tolerance $\eta > 0$,
there exist nested precompact open sets $K_s \subseteq V_s \subseteq \overline{V_s} \subseteq W_s
\subseteq \overline{W_s} \subseteq U_s$, scales $\delta, \varepsilon_0 > 0$, and globally $C^r$
modifications $A_{\mathrm{ext}}, \widehat{R}, \widehat{g}$ satisfying:
1. uniform exponential dichotomy of $(A_{\mathrm{ext}}, P)$ on $\overline{W_s}$;
2. global $C^r$ regularity, compact support, and uniform bounds on $\widehat{R}, \widehat{g}$;
3. exact coincidence with $(\widetilde{f}, \widetilde{g})$ on $B(0, \delta) \times V_s \times
   B(0, \varepsilon_0)$;
4. global $z$-derivative and $z$-Lipschitz constant $\le \eta$ for $\widehat{R}$ with
   $\widehat{R}(0, y, 0) = 0$;
5. global slow-trajectory confinement inside $W_s$ and exact trajectory lifting to $(f, g)$. -/
theorem exists_bumpModified_fastSlow_system
    [FiniteDimensional ℝ Ef] [FiniteDimensional ℝ Es]
    {r : ℕ} (hr : 1 ≤ r)
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ}
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {h0 : Es → Ef}
    (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : Dynamics.IsNormallyHyperbolicFast f Uf Us h0)
    (hKs : IsCompact Ks) (hKs_sub : Ks ⊆ Us) {η : ℝ} (hη : 0 < η) :
    ∃ (Vs Ws : Set Es) (δ ε₀ : ℝ) (A_ext : Es → (Ef →L[ℝ] Ef))
      (R_hat : Ef → Es → ℝ → Ef) (g_hat : Ef → Es → ℝ → Es)
      (Ch α Mg Lg : ℝ) (P : Es → (Ef →L[ℝ] Ef)),
      IsOpen Vs ∧ IsOpen Ws ∧ Ks ⊆ Vs ∧ closure Vs ⊆ Ws ∧ closure Ws ⊆ Us ∧
      IsCompact (closure Vs) ∧ IsCompact (closure Ws) ∧
      0 < δ ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧
      (∀ y ∈ closure Ws, A_ext y = fderiv ℝ (fun x ↦ f x y 0) (h0 y)) ∧
      ContDiff ℝ (r : WithTop ℕ∞) A_ext ∧
      HasUniformExpDichotomy A_ext (closure Ws) P Ch α ∧
      ContDiff ℝ (r : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ R_hat p.1.1 p.1.2 p.2) ∧
      HasCompactSupport (fun p : (Ef × Es) × ℝ ↦ R_hat p.1.1 p.1.2 p.2) ∧
      ContDiff ℝ (r : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2) ∧
      HasCompactSupport (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2) ∧
      0 ≤ Mg ∧ 0 ≤ Lg ∧
      (∀ z y ε, ‖g_hat z y ε‖ ≤ Mg) ∧
      (∀ p : (Ef × Es) × ℝ,
        ‖fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ g_hat q.1.1 q.1.2 q.2) p‖ ≤ Lg) ∧
      (∀ z ∈ Metric.ball (0 : Ef) δ, ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        z + h0 y ∈ Uf ∧
        A_ext y z + R_hat z y ε = straightenedFastField f g h0 z y ε ∧
        g_hat z y ε = straightenedSlowField g h0 z y ε) ∧
      (∀ y : Es, R_hat 0 y 0 = 0) ∧
      (∀ z : Ef, ∀ y : Es, ∀ ε : ℝ, ‖fderiv ℝ (fun w ↦ R_hat w y ε) z‖ ≤ η) ∧
      (∀ z₁ z₂ : Ef, ∀ y : Es, ∀ ε : ℝ, ‖R_hat z₁ y ε - R_hat z₂ y ε‖ ≤ η * ‖z₁ - z₂‖) ∧
      (∀ (z : ℝ → Ef) (y : ℝ → Es) (ε : ℝ),
        (∀ τ : ℝ, HasDerivAt y (ε • g_hat (z τ) (y τ) ε) τ) → y 0 ∈ Ws → ∀ τ : ℝ, y τ ∈ Ws) ∧
      (∀ (z : ℝ → Ef) (y : ℝ → Es) (ε τ : ℝ),
        z τ ∈ Metric.ball (0 : Ef) δ → y τ ∈ Vs → ε ∈ Metric.ball (0 : ℝ) ε₀ →
        HasDerivAt z (A_ext (y τ) (z τ) + R_hat (z τ) (y τ) ε) τ →
        HasDerivAt y (ε • g_hat (z τ) (y τ) ε) τ →
        HasDerivAt (fun t ↦ z t + h0 (y t)) (f (z τ + h0 (y τ)) (y τ) ε) τ ∧
        HasDerivAt y (ε • g (z τ + h0 (y τ)) (y τ) ε) τ) := by
  rcases hnh with ⟨⟨hUf, hUs, hmap, hzero⟩, hnh_spec⟩
  have hh0_r : ContDiffOn ℝ (r : WithTop ℕ∞) h0 Us :=
    hh0.of_le (by exact_mod_cast Nat.le_add_right r 2)
  have hh0_r1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) h0 Us :=
    hh0.of_le (by exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 2) r)
  have hh0_2 : ContDiffOn ℝ 2 h0 Us :=
    hh0.of_le (by exact_mod_cast (show 2 ≤ r + 2 by omega))
  have hf_r : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I) :=
    hf.of_le (by exact_mod_cast Nat.le_succ r)
  have hg_r : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I) :=
    hg.of_le (by exact_mod_cast Nat.le_succ r)
  have hf_2 : ContDiffOn ℝ 2 (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I) :=
    hf.of_le (by exact_mod_cast (show 2 ≤ r + 1 by omega))
  have hg_1 : ContDiffOn ℝ 1 (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I) :=
    hg.of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega))
  -- Step 1: Nested precompact neighborhoods and smooth cutoffs `χs`, `χf`.
  rcases Dynamics.exists_precompact_cutoff_and_smooth_approx hUs hKs hKs_sub hUf
      hh0_r.continuousOn hmap with
    ⟨Vs, Ws, _, χs, χf, hVs_open, hWs_open, hKs_Vs, hVs_Ws, hWs_Us, hVs_comp, hWs_comp,
      _, _, hχs_cinf, hχs_01, hχs_1, hχs_supp, hχs_tsupp, hχs_conf,
      hχf_cinf, hχf_01, hχf_1, hχf_0, hχf_supp, _⟩
  -- Step 2: Second smooth cutoff `χ_lin` equal to 1 on `closure Ws` and supported inside `Us`.
  rcases Dynamics.exists_precompact_cutoff_and_smooth_approx hUs hWs_comp hWs_Us hUf
      hh0_r.continuousOn hmap with
    ⟨Vlin, Wlin, _, χlin, _, _, _, hWs_Vlin, hVlin_Wlin, hWlin_Us, _, _,
      _, _, hχlin_cinf, _, hχlin_1, _, hχlin_tsupp, _, _, _, _, _, _, _⟩
  let A_orig : Es → (Ef →L[ℝ] Ef) := fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)
  have hA_orig_cr : ContDiffOn ℝ (r : WithTop ℕ∞) A_orig Us :=
    contDiffOn_transverseLinearization hUf hUs hI h0I hf hh0_r hmap
  let A_ext : Es → (Ef →L[ℝ] Ef) := cutoffExtend χlin A_orig
  have hχlin_tsupp_Us : tsupport χlin ⊆ Us :=
    subset_trans hχlin_tsupp (subset_trans subset_closure hWlin_Us)
  have hA_ext_cr : ContDiff ℝ (r : WithTop ℕ∞) A_ext :=
    contDiff_cutoffExtend hUs hA_orig_cr
      (hχlin_cinf.of_le (WithTop.coe_le_coe.mpr le_top)) hχlin_tsupp_Us
  have hA_ext_eq : ∀ y ∈ closure Ws, A_ext y = A_orig y := fun y hy ↦
    cutoffExtend_eq_self (hχlin_1 y (subset_closure (hWs_Vlin hy)))
  -- Step 3: Uniform exponential dichotomy on compact `closure Ws`.
  have hA_ext_nh : ∀ y ∈ closure Ws,
      ∀ z ∈ Dynamics.complexifiedSpectrum (A_ext y).toLinearMap, z.re ≠ 0 := by
    intro y hy
    rw [hA_ext_eq y hy]
    exact (hnh_spec y (hWs_Us hy)).2
  rcases exists_uniformExpDichotomy_of_compact hWs_comp hA_ext_cr.continuous.continuousOn
      hA_ext_nh with ⟨P, Ch, α, hdich⟩
  -- Step 4: Global derivative bound `Mχ` for `χf` and small-neighborhood remainder bounds.
  have hχf_fderiv_cont : Continuous (fderiv ℝ χf) :=
    (hχf_cinf.fderiv_right (m := 0) (by simp)).continuous
  have hχf_fderiv_supp : HasCompactSupport (fderiv ℝ χf) :=
    hχf_supp.of_isClosed_subset isClosed_closure (tsupport_fderiv_subset χf)
  rcases exists_global_bound_of_hasCompactSupport hχf_fderiv_cont hχf_fderiv_supp with
    ⟨Mχ, hMχ_nonneg, hMχ_bound⟩
  let η₀ : ℝ := η / (2 * (1 + 2 * Mχ))
  have hden_pos : 0 < 2 * (1 + 2 * Mχ) := by linarith
  have hη₀_pos : 0 < η₀ := div_pos hη hden_pos
  rcases exists_straightenedFastRemainder_small_bounds hUf hUs hI h0I hf_2 hg_1 hh0_2
      hmap hzero hWs_comp hWs_Us hη₀_pos with
    ⟨r₀, hr₀_pos, ε₁, hε₁_pos, Cε, hCε_nonneg, hε₁_sub, hrem_bounds⟩
  -- Step 5: Choose scales `δ`, `ε₀` and smooth scalar cutoff `χε`.
  let δ : ℝ := r₀ / 3
  have hδ_pos : 0 < δ := by positivity
  let ε₀ : ℝ := min (ε₁ / 3) (η * δ / (4 * (Mχ * Cε + 1)))
  have hε₀_pos : 0 < ε₀ := by
    refine lt_min (by positivity) (div_pos (mul_pos hη hδ_pos) ?_)
    have : 0 ≤ Mχ * Cε := mul_nonneg hMχ_nonneg hCε_nonneg
    linarith
  have h2δ_lt : 2 * δ < r₀ := by dsimp only [δ]; linarith
  have h2ε₀_lt : 2 * ε₀ < ε₁ := by
    have hle : ε₀ ≤ ε₁ / 3 := min_le_left _ _
    linarith
  have hε₀_ball : Metric.ball (0 : ℝ) ε₀ ⊆ I := fun ε hε ↦ by
    apply hε₁_sub
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hε
    linarith
  rcases Dynamics.exists_contDiff_top_ball_cutoff ℝ with
    ⟨χε_unit, hχε_u_cinf, hχε_u_01, hχε_u_1, hχε_u_0, _⟩
  let χε : ℝ → ℝ := fun ε ↦ χε_unit (ε₀⁻¹ * ε)
  have hχε_cinf : ContDiff ℝ (⊤ : ℕ∞) χε :=
    hχε_u_cinf.comp (contDiff_const.mul contDiff_id)
  have hχε_01 : ∀ ε, 0 ≤ χε ε ∧ χε ε ≤ 1 := fun ε ↦ hχε_u_01 _
  have hχε_1 : ∀ ε, |ε| ≤ ε₀ → χε ε = 1 := by
    intro ε hε
    apply hχε_u_1
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hε₀_pos]
    exact (inv_mul_le_iff₀ hε₀_pos).mpr (by simpa using hε)
  have hχε_0 : ∀ ε, 2 * ε₀ ≤ |ε| → χε ε = 0 := by
    intro ε hε
    apply hχε_u_0
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hε₀_pos]
    exact (le_inv_mul_iff₀ hε₀_pos).mpr (by linarith)
  -- Step 6: Define `R_hat`, `g_hat`, and prove global `C^r` regularity and compact support.
  let χ_all : (Ef × Es) × ℝ → ℝ := fun p ↦ χf (δ⁻¹ • p.1.1) * χs p.1.2 * χε p.2
  have hχ_all_cinf : ContDiff ℝ (⊤ : ℕ∞) χ_all := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Ef × Es) × ℝ ↦ χf (δ⁻¹ • p.1.1)) :=
      hχf_cinf.comp (contDiff_const.smul (contDiff_fst.comp contDiff_fst))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Ef × Es) × ℝ ↦ χs p.1.2) :=
      hχs_cinf.comp (contDiff_snd.comp contDiff_fst)
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Ef × Es) × ℝ ↦ χε p.2) :=
      hχε_cinf.comp contDiff_snd
    exact (h1.mul h2).mul h3
  let K_box : Set ((Ef × Es) × ℝ) :=
    (Metric.closedBall (0 : Ef) (2 * δ) ×ˢ closure Ws) ×ˢ Metric.closedBall (0 : ℝ) (2 * ε₀)
  have hK_box_comp : IsCompact K_box :=
    ((isCompact_closedBall (0 : Ef) (2 * δ)).prod hWs_comp).prod
      (isCompact_closedBall (0 : ℝ) (2 * ε₀))
  have hχ_all_tsupp_box : tsupport χ_all ⊆ K_box := by
    refine closure_minimal (fun p hp ↦ ?_) hK_box_comp.isClosed
    simp only [Function.mem_support, χ_all, ne_eq, mul_eq_zero, not_or] at hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hge : 2 ≤ ‖δ⁻¹ • p.1.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
        exact (le_inv_mul_iff₀ hδ_pos).mpr (by linarith)
      exact hp.1.1 (hχf_0 _ hge)
    · exact subset_closure (hχs_tsupp (subset_closure hp.1.2))
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      by_contra hlt
      push Not at hlt
      exact hp.2 (hχε_0 _ hlt.le)
  have hχ_all_supp : HasCompactSupport χ_all :=
    hK_box_comp.of_isClosed_subset isClosed_closure hχ_all_tsupp_box
  let D := straightenedDomain Uf Us h0
  have hD_open : IsOpen D := isOpen_straightenedDomain hUf hUs hh0_r.continuousOn
  have hDI_open : IsOpen (D ×ˢ I) := hD_open.prod hI
  have hK_box_DI : K_box ⊆ D ×ˢ I := by
    rintro ⟨⟨z, y⟩, ε⟩ ⟨⟨hz, hy⟩, hε⟩
    have hz' : z ∈ Metric.closedBall (0 : Ef) r₀ :=
      Metric.closedBall_subset_closedBall h2δ_lt.le hz
    have hε' : ε ∈ Metric.closedBall (0 : ℝ) ε₁ :=
      Metric.closedBall_subset_closedBall h2ε₀_lt.le hε
    exact ⟨⟨(hrem_bounds y hy z hz' ε hε').1, hWs_Us hy⟩, hε₁_sub hε'⟩
  have hχ_all_tsupp_DI : tsupport χ_all ⊆ D ×ˢ I := subset_trans hχ_all_tsupp_box hK_box_DI
  let R_hat : Ef → Es → ℝ → Ef := bumpCutRemainder f g h0 χf χs χε δ
  let g_hat : Ef → Es → ℝ → Es := bumpModifiedSlowField g h0 χf χs χε δ
  have hR_orig_cr : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ straightenedFastRemainder f g h0 p.1.1 p.1.2 p.2) (D ×ˢ I) := by
    have hF_cr : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun p : (Ef × Es) × ℝ ↦ straightenedFastField f g h0 p.1.1 p.1.2 p.2) (D ×ˢ I) :=
      contDiffOn_straightenedFastField hUs hf_r hg_r hh0_r1
    have h1 : ContDiffOn ℝ (r : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ p.1.1) (D ×ˢ I) :=
      contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
    have h2 : ContDiffOn ℝ (r : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ p.1.2) (D ×ˢ I) :=
      contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)
    have hA_p : ContDiffOn ℝ (r : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ A_orig p.1.2) (D ×ˢ I) :=
      hA_orig_cr.comp h2 (fun (_ : (Ef × Es) × ℝ) (hp : _ ∈ D ×ˢ I) ↦ hp.1.2)
    exact hF_cr.sub (hA_p.clm_apply h1)
  have hg_orig_cr : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ straightenedSlowField g h0 p.1.1 p.1.2 p.2) (D ×ˢ I) :=
    contDiffOn_straightenedSlowField hg_r hh0_r
  have hR_hat_cr : ContDiff ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ R_hat p.1.1 p.1.2 p.2) :=
    contDiff_cutoffExtend hDI_open hR_orig_cr
      (hχ_all_cinf.of_le (WithTop.coe_le_coe.mpr le_top)) hχ_all_tsupp_DI
  have hR_hat_supp : HasCompactSupport (fun p : (Ef × Es) × ℝ ↦ R_hat p.1.1 p.1.2 p.2) :=
    hasCompactSupport_cutoffExtend hχ_all_supp _
  have hg_hat_cr : ContDiff ℝ (r : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2) :=
    contDiff_cutoffExtend hDI_open hg_orig_cr
      (hχ_all_cinf.of_le (WithTop.coe_le_coe.mpr le_top)) hχ_all_tsupp_DI
  have hg_hat_supp : HasCompactSupport (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2) :=
    hasCompactSupport_cutoffExtend hχ_all_supp _
  -- Step 7: Global bounds `Mg`, `Lg` for `g_hat` and its derivative.
  rcases exists_global_bound_of_hasCompactSupport hg_hat_cr.continuous hg_hat_supp with
    ⟨Mg, hMg_nonneg, hMg_bound⟩
  have hg_hat_c1 : ContDiff ℝ 1 (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2) :=
    hg_hat_cr.of_le (by exact_mod_cast hr)
  have hg_hat_fderiv_cont :
      Continuous (fderiv ℝ (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2)) :=
    (hg_hat_c1.fderiv_right (m := 0) (by simp)).continuous
  have hg_hat_fderiv_supp :
      HasCompactSupport (fderiv ℝ (fun p : (Ef × Es) × ℝ ↦ g_hat p.1.1 p.1.2 p.2)) :=
    hg_hat_supp.of_isClosed_subset isClosed_closure (tsupport_fderiv_subset _)
  rcases exists_global_bound_of_hasCompactSupport hg_hat_fderiv_cont hg_hat_fderiv_supp with
    ⟨Lg, hLg_nonneg, hLg_bound⟩
  -- Step 8: Global `z`-derivative bound `‖D_z R_hat(z, y, ε)‖ ≤ η` and `η`-Lipschitz in `z`.
  have hR_hat_dz : ∀ z : Ef, ∀ y : Es, ∀ ε : ℝ,
      ‖fderiv ℝ (fun w ↦ R_hat w y ε) z‖ ≤ η := by
    intro z y ε
    let c : ℝ := χs y * χε ε
    have hc_nonneg : 0 ≤ c := mul_nonneg (hχs_01 y).1 (hχε_01 ε).1
    have hc_le1 : c ≤ 1 := by nlinarith [hχs_01 y, hχε_01 ε]
    by_cases hc0 : c = 0
    · have hfn : (fun w ↦ R_hat w y ε) = fun _ ↦ (0 : Ef) := by
        ext w
        simp only [R_hat, bumpCutRemainder]
        have : χf (δ⁻¹ • w) * χs y * χε ε = χf (δ⁻¹ • w) * c := by ring
        rw [this, hc0, mul_zero, zero_smul]
      rw [hfn, fderiv_const_apply, norm_zero]
      exact hη.le
    · have hχs_ne : χs y ≠ 0 := fun h ↦ hc0 (by simp [c, h])
      have hχε_ne : χε ε ≠ 0 := fun h ↦ hc0 (by simp [c, h])
      have hy_cl : y ∈ closure Ws := subset_closure (hχs_tsupp (subset_closure hχs_ne))
      have hε_le2 : |ε| ≤ 2 * ε₀ := by
        by_contra hlt; push Not at hlt; exact hχε_ne (hχε_0 ε hlt.le)
      have hε_mem : ε ∈ Metric.closedBall (0 : ℝ) ε₁ := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
      by_cases hz_gt : 2 * δ < ‖z‖
      · have hzero : (fun w ↦ R_hat w y ε) =ᶠ[𝓝 z] (fun _ ↦ (0 : Ef)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (sub_pos.mpr hz_gt))] with w hw
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
          have hw_norm : 2 * δ < ‖w‖ := by
            have := norm_sub_norm_le z w
            linarith
          have hge : 2 ≤ ‖δ⁻¹ • w‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
            exact (le_inv_mul_iff₀ hδ_pos).mpr (by linarith)
          simp [R_hat, bumpCutRemainder, hχf_0 _ hge]
        rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
        exact hη.le
      · push Not at hz_gt
        have hz_mem : z ∈ Metric.closedBall (0 : Ef) r₀ := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hrb := hrem_bounds y hy_cl z hz_mem ε hε_mem
        have hpt_DI : ((z, y), ε) ∈ D ×ˢ I := ⟨⟨hrb.1, hWs_Us hy_cl⟩, hε₁_sub hε_mem⟩
        -- Differentiability of `w ↦ R(w, y, ε)` at `z`.
        have hR_c1 : ContDiffOn ℝ 1
            (fun p : (Ef × Es) × ℝ ↦ straightenedFastRemainder f g h0 p.1.1 p.1.2 p.2)
            (D ×ˢ I) := hR_orig_cr.of_le (by exact_mod_cast hr)
        have hR_diff_full : DifferentiableAt ℝ
            (fun p : (Ef × Es) × ℝ ↦ straightenedFastRemainder f g h0 p.1.1 p.1.2 p.2)
            ((z, y), ε) :=
          (hR_c1.differentiableOn one_ne_zero _ hpt_DI).differentiableAt (hDI_open.mem_nhds hpt_DI)
        have hR_diff_z : DifferentiableAt ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z := by
          have hinj : DifferentiableAt ℝ (fun w : Ef ↦ ((w, y), ε)) z :=
            ((differentiableAt_id).prodMk (differentiableAt_const y)).prodMk
              (differentiableAt_const ε)
          exact hR_diff_full.comp z hinj
        -- Product rule for `w ↦ (c * χf (δ⁻¹ • w)) • R(w, y, ε)`.
        have hsc : HasFDerivAt (fun w : Ef ↦ c * χf (δ⁻¹ • w))
            ((c * δ⁻¹) • fderiv ℝ χf (δ⁻¹ • z)) z := by
          have hlin : HasFDerivAt (fun w : Ef ↦ δ⁻¹ • w)
              (δ⁻¹ • ContinuousLinearMap.id ℝ Ef) z :=
            (hasFDerivAt_id (𝕜 := ℝ) z).const_smul δ⁻¹
          have hcomp : HasFDerivAt (fun w : Ef ↦ χf (δ⁻¹ • w))
              ((fderiv ℝ χf (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ Ef)) z :=
            (hχf_cinf.differentiable (by decide) _).hasFDerivAt.comp z hlin
          have hmul := hcomp.const_mul c
          convert hmul using 1
          ext v
          simp [mul_assoc]
        have hprod := hsc.fun_smul hR_diff_z.hasFDerivAt
        have hfn_eq : (fun w ↦ R_hat w y ε) =
            (fun w ↦ (c * χf (δ⁻¹ • w)) • straightenedFastRemainder f g h0 w y ε) := by
          ext w
          simp only [R_hat, bumpCutRemainder, c]
          congr 1; ring
        rw [hfn_eq, hprod.fderiv]
        have h1_bound : ‖(c * χf (δ⁻¹ • z)) •
            fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z‖ ≤ η₀ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hc_nonneg (hχf_01 _).1)]
          have hcχ_le1 : c * χf (δ⁻¹ • z) ≤ 1 := by nlinarith [hχf_01 (δ⁻¹ • z)]
          calc (c * χf (δ⁻¹ • z)) *
                ‖fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z‖
              ≤ 1 * η₀ := mul_le_mul hcχ_le1 hrb.2.1 (norm_nonneg _) zero_le_one
            _ = η₀ := one_mul _
        have h2_bound : ‖((c * δ⁻¹) • fderiv ℝ χf (δ⁻¹ • z)).smulRight
            (straightenedFastRemainder f g h0 z y ε)‖ ≤
            δ⁻¹ * Mχ * (η₀ * (2 * δ) + Cε * (2 * ε₀)) := by
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hc_nonneg (inv_nonneg.mpr hδ_pos.le))]
          have hL : c * δ⁻¹ * ‖fderiv ℝ χf (δ⁻¹ • z)‖ ≤ δ⁻¹ * Mχ := by
            calc c * δ⁻¹ * ‖fderiv ℝ χf (δ⁻¹ • z)‖
                ≤ 1 * δ⁻¹ * Mχ := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right hc_le1 (inv_nonneg.mpr hδ_pos.le))
                    (hMχ_bound _) (norm_nonneg _)
                    (mul_nonneg zero_le_one (inv_nonneg.mpr hδ_pos.le))
              _ = δ⁻¹ * Mχ := by ring
          have hR_le : ‖straightenedFastRemainder f g h0 z y ε‖ ≤
              η₀ * (2 * δ) + Cε * (2 * ε₀) := by
            calc ‖straightenedFastRemainder f g h0 z y ε‖
                ≤ η₀ * ‖z‖ + Cε * |ε| := hrb.2.2.2
              _ ≤ η₀ * (2 * δ) + Cε * (2 * ε₀) :=
                  add_le_add (mul_le_mul_of_nonneg_left hz_gt hη₀_pos.le)
                    (mul_le_mul_of_nonneg_left hε_le2 hCε_nonneg)
          exact mul_le_mul hL hR_le (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hδ_pos.le) hMχ_nonneg)
        have hterm1 : (1 + 2 * Mχ) * η₀ = η / 2 := by
          dsimp only [η₀]; field_simp [ne_of_gt hden_pos]
        have hterm2 : δ⁻¹ * Mχ * (Cε * (2 * ε₀)) ≤ η / 2 := by
          have hε₀_le : ε₀ ≤ η * δ / (4 * (Mχ * Cε + 1)) := min_le_right _ _
          have hMC_pos : 0 < Mχ * Cε + 1 := by
            have := mul_nonneg hMχ_nonneg hCε_nonneg; linarith
          have hε₀_mul : 4 * (Mχ * Cε + 1) * ε₀ ≤ η * δ :=
            (le_div_iff₀ (by positivity)).mp hε₀_le |> fun h ↦ by linarith
          have hstep : 2 * Mχ * Cε * ε₀ ≤ (η / 2) * δ := by
            have hMC_le : Mχ * Cε ≤ Mχ * Cε + 1 := by linarith
            have : 4 * (Mχ * Cε) * ε₀ ≤ 4 * (Mχ * Cε + 1) * ε₀ := by
              nlinarith [hε₀_pos]
            linarith
          have : δ⁻¹ * (2 * Mχ * Cε * ε₀) ≤ δ⁻¹ * ((η / 2) * δ) :=
            mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hδ_pos.le)
          have hsimp : δ⁻¹ * ((η / 2) * δ) = η / 2 := by
            field_simp [ne_of_gt hδ_pos]
          calc δ⁻¹ * Mχ * (Cε * (2 * ε₀))
              = δ⁻¹ * (2 * Mχ * Cε * ε₀) := by ring
            _ ≤ η / 2 := by linarith
        calc ‖(c * χf (δ⁻¹ • z)) •
                fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z +
              ((c * δ⁻¹) • fderiv ℝ χf (δ⁻¹ • z)).smulRight
                (straightenedFastRemainder f g h0 z y ε)‖
            ≤ ‖(c * χf (δ⁻¹ • z)) •
                fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z‖ +
              ‖((c * δ⁻¹) • fderiv ℝ χf (δ⁻¹ • z)).smulRight
                (straightenedFastRemainder f g h0 z y ε)‖ := norm_add_le _ _
          _ ≤ η₀ + δ⁻¹ * Mχ * (η₀ * (2 * δ) + Cε * (2 * ε₀)) := add_le_add h1_bound h2_bound
          _ = (1 + 2 * Mχ) * η₀ + δ⁻¹ * Mχ * (Cε * (2 * ε₀)) := by
              field_simp [ne_of_gt hδ_pos]; ring
          _ ≤ η / 2 + η / 2 := add_le_add hterm1.le hterm2
          _ = η := by ring
  have hR_hat_lip : ∀ z₁ z₂ : Ef, ∀ y : Es, ∀ ε : ℝ,
      ‖R_hat z₁ y ε - R_hat z₂ y ε‖ ≤ η * ‖z₁ - z₂‖ := by
    intro z₁ z₂ y ε
    have hR_c1 : ContDiff ℝ 1 (fun p : (Ef × Es) × ℝ ↦ R_hat p.1.1 p.1.2 p.2) :=
      hR_hat_cr.of_le (by exact_mod_cast hr)
    have hdiff : ∀ w : Ef, DifferentiableAt ℝ (fun u ↦ R_hat u y ε) w := fun w ↦ by
      have hinj : DifferentiableAt ℝ (fun u : Ef ↦ ((u, y), ε)) w :=
        ((differentiableAt_id).prodMk (differentiableAt_const y)).prodMk
          (differentiableAt_const ε)
      exact (hR_c1.differentiable one_ne_zero _).comp w hinj
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u ↦ R_hat u y ε)
      (f' := fun w ↦ fderiv ℝ (fun u ↦ R_hat u y ε) w)
      (s := Set.univ)
      (fun w _ ↦ (hdiff w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ ↦ hR_hat_dz w y ε) convex_univ (mem_univ z₂) (mem_univ z₁)
    simpa [norm_sub_rev] using hmvt
  -- Step 9: Assemble all conclusions.
  refine ⟨Vs, Ws, δ, ε₀, A_ext, R_hat, g_hat, Ch, α, Mg, Lg, P,
    hVs_open, hWs_open, hKs_Vs, hVs_Ws, hWs_Us, hVs_comp, hWs_comp,
    hδ_pos, hε₀_pos, hε₀_ball, hA_ext_eq, hA_ext_cr, hdich,
    hR_hat_cr, hR_hat_supp, hg_hat_cr, hg_hat_supp,
    hMg_nonneg, hLg_nonneg, fun z y ε ↦ hMg_bound ((z, y), ε), hLg_bound, ?_, ?_,
    hR_hat_dz, hR_hat_lip, ?_, ?_⟩
  · -- Exact local coincidence on `ball 0 δ × Vs × ball 0 ε₀`.
    intro z hz y hy ε hε
    have hy_cl : y ∈ closure Ws := subset_closure (hVs_Ws (subset_closure hy))
    have hz_cl : z ∈ Metric.closedBall (0 : Ef) r₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hε_cl : ε ∈ Metric.closedBall (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
    have hχf_eq1 : χf (δ⁻¹ • z) = 1 := by
      apply hχf_1
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (by linarith)
    have hχs_eq1 : χs y = 1 := hχs_1 y (subset_closure hy)
    have hχε_eq1 : χε ε = 1 := by
      apply hχε_1
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      exact hε.le
    refine ⟨(hrem_bounds y hy_cl z hz_cl ε hε_cl).1, ?_, ?_⟩
    · simp only [R_hat, bumpCutRemainder, hχf_eq1, hχs_eq1, hχε_eq1, mul_one, one_smul,
        hA_ext_eq y hy_cl, A_orig, straightenedFastRemainder_def, add_sub_cancel]
    · simp only [g_hat, bumpModifiedSlowField, hχf_eq1, hχs_eq1, hχε_eq1, mul_one, one_smul]
  · -- `R_hat 0 y 0 = 0` for all `y`.
    intro y
    by_cases hy : χs y = 0
    · simp [R_hat, bumpCutRemainder, hy]
    · have hy_Us : y ∈ Us := hWs_Us (subset_closure (hχs_tsupp (subset_closure hy)))
      simp [R_hat, bumpCutRemainder, straightenedFastRemainder_zero_zero (hzero y hy_Us)]
  · -- Slow-trajectory confinement in `Ws`.
    intro z y ε hy_deriv hy0 τ
    refine hχs_conf (v := fun t ↦ (ε * (χf (δ⁻¹ • z t) * χε ε)) •
      straightenedSlowField g h0 (z t) (y t) ε) ?_ hy0 τ
    intro t
    have ht := hy_deriv t
    convert ht using 1
    simp only [g_hat, bumpModifiedSlowField, smul_smul]
    congr 1; ring
  · -- Exact trajectory lifting on `ball 0 δ × Vs × ball 0 ε₀`.
    intro z y ε τ hz hy hε hzd hyd
    have hy_cl : y τ ∈ closure Ws := subset_closure (hVs_Ws (subset_closure hy))
    have hy_Us : y τ ∈ Us := hWs_Us hy_cl
    have hχf_eq1 : χf (δ⁻¹ • z τ) = 1 := by
      apply hχf_1
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (by linarith)
    have hχs_eq1 : χs (y τ) = 1 := hχs_1 (y τ) (subset_closure hy)
    have hχε_eq1 : χε ε = 1 := by
      apply hχε_1
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      exact hε.le
    have hf_eq : A_ext (y τ) (z τ) + R_hat (z τ) (y τ) ε =
        straightenedFastField f g h0 (z τ) (y τ) ε := by
      simp only [R_hat, bumpCutRemainder, hχf_eq1, hχs_eq1, hχε_eq1, mul_one, one_smul,
        hA_ext_eq (y τ) hy_cl, A_orig, straightenedFastRemainder_def, add_sub_cancel]
    have hg_eq : g_hat (z τ) (y τ) ε = straightenedSlowField g h0 (z τ) (y τ) ε := by
      simp only [g_hat, bumpModifiedSlowField, hχf_eq1, hχs_eq1, hχε_eq1, mul_one, one_smul]
    rw [hf_eq] at hzd
    rw [hg_eq] at hyd
    have hh0_diff : DifferentiableAt ℝ h0 (y τ) :=
      ((hh0_r.of_le (by exact_mod_cast hr)).differentiableOn one_ne_zero _ hy_Us).differentiableAt
        (hUs.mem_nhds hy_Us)
    have hiff := hasDerivAt_straightenedFastSlow_iff (f := f) (g := g)
      (x := fun t ↦ z t + h0 (y t)) (y := y) (ε := ε) (τ := τ) hh0_diff
    refine hiff.mpr ?_
    have hsub : (fun t ↦ z t + h0 (y t) - h0 (y t)) = z := by ext t; simp
    simpa [hsub] using ⟨hzd, hyd⟩

end GlobalBumpModification

/-! ### Part 3: Overflowing and inflowing radial boundary modification on balls -/

section RadialBoundaryModification

variable {Es : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es]

/-- Overflowing radial boundary modification
$g_{\mathrm{out}}(y) = g(y) + \mu (1 - \chi(y)) (y - y_0)$. -/
@[expose] def overflowingModify (g : Es → Es) (y0 : Es) (χ : Es → ℝ) (μ : ℝ) (y : Es) : Es :=
  g y + (μ * (1 - χ y)) • (y - y0)

/-- Definitional equality for `overflowingModify`. -/
lemma overflowingModify_def (g : Es → Es) (y0 : Es) (χ : Es → ℝ) (μ : ℝ) (y : Es) :
    overflowingModify g y0 χ μ y = g y + (μ * (1 - χ y)) • (y - y0) :=
  rfl

/-- Inflowing radial boundary modification
$g_{\mathrm{in}}(y) = g(y) - \mu (1 - \chi(y)) (y - y_0)$. -/
@[expose] def inflowingModify (g : Es → Es) (y0 : Es) (χ : Es → ℝ) (μ : ℝ) (y : Es) : Es :=
  g y - (μ * (1 - χ y)) • (y - y0)

/-- Definitional equality for `inflowingModify`. -/
lemma inflowingModify_def (g : Es → Es) (y0 : Es) (χ : Es → ℝ) (μ : ℝ) (y : Es) :
    inflowingModify g y0 χ μ y = g y - (μ * (1 - χ y)) • (y - y0) :=
  rfl

/-- **Existence of smooth overflowing and inflowing radial boundary modifications on balls**:
on any finite-dimensional real inner product space $E_s$, given $0 < r_1 < R$ and a continuous
vector field $g \colon E_s \to E_s$, there exist a $C^\infty$ bump $\chi$ and $\mu > 0$ such
that $g_{\mathrm{out}}$ and $g_{\mathrm{in}}$ agree with $g$ on $B(y_0, r_1)$, preserve $C^r$
regularity of $g$, and satisfy $\langle g_{\mathrm{out}}(y), y - y_0 \rangle > 0$ and
$\langle g_{\mathrm{in}}(y), y - y_0 \rangle < 0$ on the boundary sphere $S(y_0, R)$. -/
theorem exists_overflowing_inflowing_modify [FiniteDimensional ℝ Es]
    {g : Es → Es} (hg : Continuous g) (y0 : Es) {r1 R : ℝ} (hr1 : 0 < r1) (hr1R : r1 < R) :
    ∃ (χ : Es → ℝ) (μ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ 0 < μ ∧
      (∀ y ∈ Metric.ball y0 r1, overflowingModify g y0 χ μ y = g y ∧
        inflowingModify g y0 χ μ y = g y) ∧
      (∀ y ∈ Metric.sphere y0 R,
        0 < inner ℝ (overflowingModify g y0 χ μ y) (y - y0) ∧
        inner ℝ (inflowingModify g y0 χ μ y) (y - y0) < 0) ∧
      (∀ m : ℕ∞, ContDiff ℝ (m : WithTop ℕ∞) g →
        ContDiff ℝ (m : WithTop ℕ∞) (overflowingModify g y0 χ μ) ∧
        ContDiff ℝ (m : WithTop ℕ∞) (inflowingModify g y0 χ μ)) := by
  let b : ContDiffBump y0 := ⟨r1, R, hr1, hr1R⟩
  have hR_pos : 0 < R := lt_trans hr1 hr1R
  rcases (isCompact_sphere y0 R).exists_bound_of_continuousOn hg.continuousOn with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  let μ : ℝ := (M + 1) / R
  have hμ_pos : 0 < μ := div_pos (by linarith) hR_pos
  refine ⟨b, μ, b.contDiff, hμ_pos, ?_, ?_, ?_⟩
  · intro y hy
    have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [overflowingModify, inflowingModify, hb1]
  · intro y hy
    have hdist : dist y y0 = R := Metric.mem_sphere.mp hy
    have hnorm : ‖y - y0‖ = R := by rwa [dist_eq_norm] at hdist
    have hb0 : b y = 0 := b.zero_of_le_dist (le_of_eq hdist.symm)
    have hgy : ‖g y‖ ≤ M := le_trans (hM₀ y hy) (le_max_left _ _)
    have hcs : |inner ℝ (g y) (y - y0)| ≤ M * R := by
      calc |inner ℝ (g y) (y - y0)|
          ≤ ‖g y‖ * ‖y - y0‖ := abs_real_inner_le_norm (g y) (y - y0)
        _ ≤ M * R := by rw [hnorm]; exact mul_le_mul_of_nonneg_right hgy hR_pos.le
    have hcs_neg : -(M * R) ≤ inner ℝ (g y) (y - y0) := (abs_le.mp hcs).1
    have hcs_pos : inner ℝ (g y) (y - y0) ≤ M * R := (abs_le.mp hcs).2
    have hinner_self : inner ℝ (y - y0) (y - y0) = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hnorm]
    have hμR : μ * R ^ 2 = (M + 1) * R := by
      dsimp only [μ]; field_simp [ne_of_gt hR_pos]
    constructor
    · simp only [overflowingModify, hb0, sub_zero, mul_one, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hinner_self, hμR]
      linarith
    · simp only [inflowingModify, hb0, sub_zero, mul_one, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, hinner_self, hμR]
      linarith
  · intro m hgm
    have hscal : ContDiff ℝ (m : WithTop ℕ∞) (fun y : Es ↦ μ * (1 - b y)) :=
      contDiff_const.mul (contDiff_const.sub (b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hrad : ContDiff ℝ (m : WithTop ℕ∞) (fun y : Es ↦ y - y0) := contDiff_id.sub contDiff_const
    exact ⟨hgm.add (hscal.smul hrad), hgm.sub (hscal.smul hrad)⟩

/-- **Forward invariance of $\overline{B}(y_0, R)$ under an inflowing boundary vector field**:
if $\varepsilon > 0$, $\langle g_{\mathrm{in}}(y), y - y_0 \rangle < 0$ for all $y \in S(y_0, R)$,
and $y'(t) = \varepsilon g_{\mathrm{in}}(y(t))$ on $[0, T]$ with $y(0) \in \overline{B}(y_0, R)$,
then $y(t) \in \overline{B}(y_0, R)$ for all $t \in [0, T]$. -/
theorem mem_closedBall_of_inflowing {g_in : Es → Es} {y0 : Es} {R ε T : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hin : ∀ u ∈ Metric.sphere y0 R, inner ℝ (g_in u) (u - y0) < 0)
    {y : ℝ → Es} (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y (ε • g_in (y t)) t)
    (hy0 : y 0 ∈ Metric.closedBall y0 R) :
    ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall y0 R := by
  intro t₁ ht₁
  by_contra hnot
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (y t - y0) (y t - y0)
  have hφ_eq : ∀ t, φ t = ‖y t - y0‖ ^ 2 := fun t ↦ real_inner_self_eq_norm_sq (y t - y0)
  have hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt φ (2 * ε * inner ℝ (g_in (y t)) (y t - y0)) t := by
    intro t ht
    have hd : HasDerivAt (fun s ↦ y s - y0) (ε • g_in (y t)) t := (hy_deriv t ht).sub_const y0
    have hinner := hd.inner ℝ hd
    convert hinner using 1
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (y t - y0) (g_in (y t))]
    ring
  have hφ_cont : ContinuousOn φ (Icc 0 t₁) := fun t ht ↦
    (hφ_deriv t ⟨ht.1, le_trans ht.2 ht₁.2⟩).continuousAt.continuousWithinAt
  let S : Set ℝ := Icc 0 t₁ ∩ φ ⁻¹' Iic (R ^ 2)
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht₁.1⟩, ?_⟩
    rw [mem_preimage, mem_Iic, hφ_eq]
    have h0_le : ‖y 0 - y0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy0
    nlinarith [norm_nonneg (y 0 - y0)]
  rcases hS_comp.exists_isMaxOn ⟨0, h0_S⟩ continuousOn_id with ⟨tStar, htStar_S, htStar_max⟩
  have hφ_t1 : R ^ 2 < φ t₁ := by
    rw [hφ_eq]; nlinarith [hR, norm_nonneg (y t₁ - y0)]
  have htStar_lt : tStar < t₁ := by
    rcases lt_or_eq_of_le htStar_S.1.2 with hlt | heq
    · exact hlt
    · exfalso
      have : φ t₁ ≤ R ^ 2 := heq ▸ htStar_S.2
      linarith
  have hgt_right : ∀ t ∈ Ioc tStar t₁, R ^ 2 < φ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have ht_S : t ∈ S := ⟨⟨le_trans htStar_S.1.1 ht.1.le, ht.2⟩, hle⟩
    have hle_max : t ≤ tStar := htStar_max ht_S
    linarith [ht.1]
  have hφ_tStar_eq : φ tStar = R ^ 2 := by
    refine le_antisymm htStar_S.2 ?_
    have hcont_at : ContinuousAt φ tStar :=
      (hφ_deriv tStar ⟨htStar_S.1.1, le_trans htStar_S.1.2 ht₁.2⟩).continuousAt
    have hge : ∀ᶠ t in 𝓝[>] tStar, R ^ 2 ≤ φ t := by
      filter_upwards [Ioc_mem_nhdsGT htStar_lt] with t ht
      exact (hgt_right t ht).le
    exact ge_of_tendsto (hcont_at.tendsto.mono_left nhdsWithin_le_nhds) hge
  have hy_sphere : y tStar ∈ Metric.sphere y0 R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖y tStar - y0‖ ^ 2 = R ^ 2 := by rw [← hφ_eq, hφ_tStar_eq]
    nlinarith [norm_nonneg (y tStar - y0), hR]
  have hd_neg : 2 * ε * inner ℝ (g_in (y tStar)) (y tStar - y0) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (hin _ hy_sphere)
  have hd_at := hφ_deriv tStar ⟨htStar_S.1.1, le_trans htStar_S.1.2 ht₁.2⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left (nhdsGT_le_nhdsNE tStar)
  have hev_neg : ∀ᶠ t in 𝓝[>] tStar, slope φ tStar t < 0 :=
    hslope.eventually (gt_mem_nhds hd_neg)
  have hev_both : ∀ᶠ t in 𝓝[>] tStar, slope φ tStar t < 0 ∧ t ∈ Ioc tStar t₁ :=
    hev_neg.and (Ioc_mem_nhdsGT htStar_lt)
  rcases hev_both.exists with ⟨t, hst, ht_Ioc⟩
  rw [slope_def_field] at hst
  have hsub_neg : φ t - φ tStar < 0 :=
    (div_neg_iff.mp hst).elim (fun h ↦ by linarith [ht_Ioc.1]) (fun h ↦ h.1)
  have hgt := hgt_right t ht_Ioc
  linarith [hφ_tStar_eq]

/-- **Backward invariance of $\overline{B}(y_0, R)$ under an overflowing boundary vector field**:
if $\varepsilon > 0$, $\langle g_{\mathrm{out}}(y), y - y_0 \rangle > 0$ on $S(y_0, R)$, and
$y'(t) = \varepsilon g_{\mathrm{out}}(y(t))$ on $[-T, 0]$ with $y(0) \in \overline{B}(y_0, R)$,
then $y(t) \in \overline{B}(y_0, R)$ for all $t \in [-T, 0]$. -/
theorem mem_closedBall_of_overflowing {g_out : Es → Es} {y0 : Es} {R ε T : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hout : ∀ u ∈ Metric.sphere y0 R, 0 < inner ℝ (g_out u) (u - y0))
    {y : ℝ → Es} (hy_deriv : ∀ t ∈ Icc (-T) 0, HasDerivAt y (ε • g_out (y t)) t)
    (hy0 : y 0 ∈ Metric.closedBall y0 R) :
    ∀ t ∈ Icc (-T) 0, y t ∈ Metric.closedBall y0 R := by
  let w : ℝ → Es := fun s ↦ y (-s)
  have hw_deriv : ∀ s ∈ Icc 0 T, HasDerivAt w (ε • (-g_out (w s))) s := by
    intro s hs
    have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) s := (hasDerivAt_id s).neg
    have hms : -s ∈ Icc (-T) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcomp := (hy_deriv (-s) hms).scomp s hneg
    simpa [w, Function.comp_def, smul_neg] using hcomp
  have hin : ∀ u ∈ Metric.sphere y0 R, inner ℝ (-g_out u) (u - y0) < 0 := fun u hu ↦ by
    rw [inner_neg_left]; exact neg_lt_zero.mpr (hout u hu)
  have hback := mem_closedBall_of_inflowing hR hε hin hw_deriv (by simpa [w] using hy0)
  intro t ht
  have hmt : -t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [w] using hback (-t) hmt

end RadialBoundaryModification

/-! ### Part 4: Non-degenerate concrete witness -/

/-- Concrete non-degenerate witness on $\mathbb{R}$: the constant drift field $g(y) = 1$ on the
interval $[-2, 2]$ admits smooth overflowing and inflowing modifications agreeing with $g$ on
$(-1, 1)$ with strictly positive/negative boundary inner products on $\{-2, 2\}$. -/
example :
    ∃ (χ : ℝ → ℝ) (μ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ 0 < μ ∧
      (∀ y ∈ Metric.ball (0 : ℝ) 1,
        overflowingModify (fun _ ↦ (1 : ℝ)) 0 χ μ y = 1 ∧
        inflowingModify (fun _ ↦ (1 : ℝ)) 0 χ μ y = 1) ∧
      (∀ y ∈ Metric.sphere (0 : ℝ) 2,
        0 < inner ℝ (overflowingModify (fun _ ↦ (1 : ℝ)) 0 χ μ y) (y - 0) ∧
        inner ℝ (inflowingModify (fun _ ↦ (1 : ℝ)) 0 χ μ y) (y - 0) < 0) := by
  rcases exists_overflowing_inflowing_modify (g := fun _ : ℝ ↦ (1 : ℝ)) continuous_const 0
      (r1 := 1) (R := 2) zero_lt_one one_lt_two with ⟨χ, μ, hχ, hμ, hagree, hbdry, _⟩
  exact ⟨χ, μ, hχ, hμ, hagree, hbdry⟩

end PaperLib.Dynamics.Hyperbolic.SingularPerturbation
