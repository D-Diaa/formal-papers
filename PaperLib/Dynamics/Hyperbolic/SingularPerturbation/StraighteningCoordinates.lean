/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.SingularPerturbation.NormallyHyperbolicSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Straightening Coordinates and Block-Diagonal Fast--Slow Normal Form

Following Fenichel (1979, Section 5) and Jones (1995), a critical manifold given locally as a
graph $M_0 = \{(h_0(y), y) \mid y \in U_s\} \subseteq \{f(x, y, 0) = 0\}$ is rectified to the
zero section $\{0\} \times U_s$ by the fiberwise shift $\Phi_{h_0}(x, y) = (x - h_0(y), y)$.

1. **Straightening diffeomorphism and trajectory conjugacy (`straighteningMap`,
   `straighteningMapInv`, `straighteningHomeomorph`, `straightenedDomain`,
   `straightenedFastField`, `straightenedSlowField`, `hasDerivAt_straightenedFastSlow_iff`)**:
   exact equivalence between trajectories of the rescaled fast--slow system and its straightened
   form, preservation of $D_z \widetilde{f}(0, y, 0) = D_x f(h_0(y), y, 0)$, and $C^r$ regularity.
2. **Linear--nonlinear splitting and uniform remainder estimates (`straightenedFastRemainder`,
   `fderiv_straightenedFastRemainder_zero`, `exists_straightenedFastRemainder_small_bounds`)**:
   uniform arbitrarily small $z$-derivative, $z$-Lipschitz, and $\eta \|z\| + C_\varepsilon
   |\varepsilon|$ bounds on compact base subsets $K_s \subseteq U_s$.
3. **Local block-diagonal hyperbolic splitting (`splittingEquiv`, `stableRestriction`,
   `unstableRestriction`, `hasDerivAt_splitStraightened_iff`)**: continuous linear equivalence
   $E_f \simeq_L E^s \times E^u$ induced by a dichotomy projection $P_0$, exponential decay bounds
   for the restricted operators $A_s$ and $A_u$, and exact block-diagonal trajectory conjugacy.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations (in `PaperLib.Dynamics.Hyperbolic.SingularPerturbation`)

* `straighteningMap`, `straighteningMapInv`, `straighteningHomeomorph`, `straightenedDomain`,
  `isOpen_straightenedDomain`, `straightenedFastField`, `straightenedSlowField`,
  `image_straighteningMap_partialGraphSet`, `hasDerivAt_straightenedFastSlow_iff`,
  `fderiv_straightenedFastField_zero`, `contDiffOn_straightenedFastField`,
  `contDiffOn_straightenedSlowField`.
* `straightenedFastRemainder`, `fderiv_straightenedFastRemainder_zero`,
  `exists_straightenedFastRemainder_small_bounds`.
* `splittingEquiv`, `stableRestriction`, `unstableRestriction`,
  `norm_exp_stableRestriction_le`, `norm_exp_unstableRestriction_le`,
  `hasDerivAt_splitStraightened_iff`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53--98, Section 5.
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

/-! ### Part 1: Straightening diffeomorphism and trajectory conjugacy -/

section StraighteningMap

variable {Ef Es : Type*}

/-- The fiberwise critical-manifold straightening map $\Phi_{h_0}(x, y) = (x - h_0(y), y)$,
sending the graph $\{(h_0(y), y)\}$ to the zero section $\{(0, y)\}$. -/
@[expose] def straighteningMap [Sub Ef] (h0 : Es → Ef) : Ef × Es → Ef × Es :=
  fun p ↦ (p.1 - h0 p.2, p.2)

/-- Definitional equality for `straighteningMap`. -/
lemma straighteningMap_def [Sub Ef] (h0 : Es → Ef) :
    straighteningMap h0 = fun p ↦ (p.1 - h0 p.2, p.2) :=
  rfl

/-- Pointwise evaluation of `straighteningMap`. -/
@[simp, grind =]
lemma straighteningMap_apply [Sub Ef] (h0 : Es → Ef) (x : Ef) (y : Es) :
    straighteningMap h0 (x, y) = (x - h0 y, y) :=
  rfl

/-- The inverse straightening map $\Phi_{h_0}^{-1}(z, y) = (z + h_0(y), y)$. -/
@[expose] def straighteningMapInv [Add Ef] (h0 : Es → Ef) : Ef × Es → Ef × Es :=
  fun p ↦ (p.1 + h0 p.2, p.2)

/-- Definitional equality for `straighteningMapInv`. -/
lemma straighteningMapInv_def [Add Ef] (h0 : Es → Ef) :
    straighteningMapInv h0 = fun p ↦ (p.1 + h0 p.2, p.2) :=
  rfl

/-- Pointwise evaluation of `straighteningMapInv`. -/
@[simp, grind =]
lemma straighteningMapInv_apply [Add Ef] (h0 : Es → Ef) (z : Ef) (y : Es) :
    straighteningMapInv h0 (z, y) = (z + h0 y, y) :=
  rfl

/-- `straighteningMapInv h0` is a left inverse to `straighteningMap h0`. -/
@[simp, grind =]
lemma straighteningMapInv_straighteningMap [AddGroup Ef] (h0 : Es → Ef) (p : Ef × Es) :
    straighteningMapInv h0 (straighteningMap h0 p) = p := by
  rcases p with ⟨x, y⟩
  simp [straighteningMap, straighteningMapInv]

/-- `straighteningMap h0` is a left inverse to `straighteningMapInv h0`. -/
@[simp, grind =]
lemma straighteningMap_straighteningMapInv [AddGroup Ef] (h0 : Es → Ef) (p : Ef × Es) :
    straighteningMap h0 (straighteningMapInv h0 p) = p := by
  rcases p with ⟨z, y⟩
  simp [straighteningMap, straighteningMapInv]

/-- The straightening map as a global homeomorphism of $E_f \times E_s$ when $h_0$ is
continuous. -/
@[expose] def straighteningHomeomorph [TopologicalSpace Ef] [TopologicalSpace Es]
    [AddGroup Ef] [IsTopologicalAddGroup Ef] (h0 : Es → Ef) (hh0 : Continuous h0) :
    (Ef × Es) ≃ₜ (Ef × Es) where
  toFun := straighteningMap h0
  invFun := straighteningMapInv h0
  left_inv := straighteningMapInv_straighteningMap h0
  right_inv := straighteningMap_straighteningMapInv h0
  continuous_toFun :=
    (continuous_fst.sub (hh0.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.add (hh0.comp continuous_snd)).prodMk continuous_snd

/-- The straightened open domain
$\widetilde{D} = \{(z, y) \mid z + h_0(y) \in U_f,\; y \in U_s\}$. -/
@[expose] def straightenedDomain [Add Ef] (Uf : Set Ef) (Us : Set Es) (h0 : Es → Ef) :
    Set (Ef × Es) :=
  {p : Ef × Es | p.1 + h0 p.2 ∈ Uf ∧ p.2 ∈ Us}

/-- Definitional equality for `straightenedDomain`. -/
lemma straightenedDomain_def [Add Ef] (Uf : Set Ef) (Us : Set Es) (h0 : Es → Ef) :
    straightenedDomain Uf Us h0 = {p : Ef × Es | p.1 + h0 p.2 ∈ Uf ∧ p.2 ∈ Us} :=
  rfl

/-- Membership characterization for `straightenedDomain`. -/
@[simp, grind =]
lemma mem_straightenedDomain_iff [Add Ef] {Uf : Set Ef} {Us : Set Es} {h0 : Es → Ef}
    {p : Ef × Es} :
    p ∈ straightenedDomain Uf Us h0 ↔ p.1 + h0 p.2 ∈ Uf ∧ p.2 ∈ Us :=
  Iff.rfl

/-- The straightened slow vector field $\widetilde{g}(z, y, \varepsilon) = g(z + h_0(y), y,
\varepsilon)$. -/
@[expose] def straightenedSlowField [Add Ef] (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (z : Ef) (y : Es) (ε : ℝ) : Es :=
  g (z + h0 y) y ε

/-- Definitional equality for `straightenedSlowField`. -/
lemma straightenedSlowField_def [Add Ef] (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
    (z : Ef) (y : Es) (ε : ℝ) :
    straightenedSlowField g h0 z y ε = g (z + h0 y) y ε :=
  rfl

/-- The straightening map sends the partial graph $\Gamma_{U_s}(h_0)$ onto the zero section
$\{0\} \times U_s$. -/
theorem image_straighteningMap_partialGraphSet [AddGroup Ef] (Us : Set Es) (h0 : Es → Ef) :
    straighteningMap h0 '' Dynamics.partialGraphSet Us h0 = ({0} : Set Ef) ×ˢ Us := by
  ext ⟨z, y⟩
  simp only [mem_image, Dynamics.mem_partialGraphSet_iff, mem_prod, mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨x, y', ⟨hy', rfl⟩, h⟩
    simp only [straighteningMap_apply, Prod.mk.injEq] at h
    exact ⟨by rw [← h.1, sub_self], h.2 ▸ hy'⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨h0 y, y, ⟨hy, rfl⟩, by simp⟩

/-- The straightened domain $\widetilde{D}$ is open whenever $U_f$ and $U_s$ are open and $h_0$ is
continuous on $U_s$. -/
theorem isOpen_straightenedDomain [TopologicalSpace Ef] [TopologicalSpace Es]
    [Add Ef] [ContinuousAdd Ef] {Uf : Set Ef} {Us : Set Es} {h0 : Es → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hh0 : ContinuousOn h0 Us) :
    IsOpen (straightenedDomain Uf Us h0) := by
  have hcont : ContinuousOn (fun p : Ef × Es ↦ p.1 + h0 p.2) (Set.univ ×ˢ Us) :=
    continuous_fst.continuousOn.add (hh0.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2))
  have hpre := hcont.isOpen_inter_preimage (isOpen_univ.prod hUs) hUf
  convert hpre using 1
  ext ⟨z, y⟩
  simp [straightenedDomain, and_comm]

end StraighteningMap

section StraightenedFields

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- The straightened fast vector field
$\widetilde{f}(z, y, \varepsilon) = f(z + h_0(y), y, \varepsilon) - \varepsilon D h_0(y)
[g(z + h_0(y), y, \varepsilon)]$. -/
@[expose] noncomputable def straightenedFastField (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (z : Ef) (y : Es) (ε : ℝ) : Ef :=
  f (z + h0 y) y ε - ε • fderiv ℝ h0 y (g (z + h0 y) y ε)

/-- Definitional equality for `straightenedFastField`. -/
lemma straightenedFastField_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (z : Ef) (y : Es) (ε : ℝ) :
    straightenedFastField f g h0 z y ε =
      f (z + h0 y) y ε - ε • fderiv ℝ h0 y (g (z + h0 y) y ε) :=
  rfl

/-- At $\varepsilon = 0$, the straightened fast field is simply the translated fast field
$f(z + h_0(y), y, 0)$. -/
@[simp, grind =]
lemma straightenedFastField_zero_eps (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (z : Ef) (y : Es) :
    straightenedFastField f g h0 z y 0 = f (z + h0 y) y 0 := by
  simp [straightenedFastField]

/-- On the critical manifold $f(h_0(y), y, 0) = 0$, the straightened fast field vanishes along
$\{z = 0, \varepsilon = 0\}$. -/
lemma straightenedFastField_zero_zero {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {y : Es} (hcrit : f (h0 y) y 0 = 0) :
    straightenedFastField f g h0 0 y 0 = 0 := by
  simpa [straightenedFastField] using hcrit

/-- Smoothness of `straighteningMap` on $E_f \times U_s$ when $h_0$ is $C^n$ on $U_s$. -/
theorem contDiffOn_straighteningMap {n : WithTop ℕ∞} {Us : Set Es} {h0 : Es → Ef}
    (hh0 : ContDiffOn ℝ n h0 Us) :
    ContDiffOn ℝ n (straighteningMap h0) (Set.univ ×ˢ Us) :=
  (contDiffOn_fst.sub (hh0.comp contDiffOn_snd
    (fun (_ : Ef × Es) (hp : _ ∈ Set.univ ×ˢ Us) ↦ hp.2))).prodMk contDiffOn_snd

/-- Smoothness of `straighteningMapInv` on $E_f \times U_s$ when $h_0$ is $C^n$ on $U_s$. -/
theorem contDiffOn_straighteningMapInv {n : WithTop ℕ∞} {Us : Set Es} {h0 : Es → Ef}
    (hh0 : ContDiffOn ℝ n h0 Us) :
    ContDiffOn ℝ n (straighteningMapInv h0) (Set.univ ×ˢ Us) :=
  (contDiffOn_fst.add (hh0.comp contDiffOn_snd
    (fun (_ : Ef × Es) (hp : _ ∈ Set.univ ×ˢ Us) ↦ hp.2))).prodMk contDiffOn_snd

/-- **Exact trajectory conjugacy under straightening**: if $h_0$ is differentiable at $y(\tau)$,
then $(x, y)$ satisfies the rescaled fast--slow ODE at $\tau$ if and only if
$(z, y)$ with $z(t) = x(t) - h_0(y(t))$ satisfies the straightened fast--slow ODE at $\tau$. -/
theorem hasDerivAt_straightenedFastSlow_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {x : ℝ → Ef} {y : ℝ → Es} {ε τ : ℝ}
    (hh0 : DifferentiableAt ℝ h0 (y τ)) :
    (HasDerivAt x (f (x τ) (y τ) ε) τ ∧ HasDerivAt y (ε • g (x τ) (y τ) ε) τ) ↔
      (HasDerivAt (fun t ↦ x t - h0 (y t))
          (straightenedFastField f g h0 (x τ - h0 (y τ)) (y τ) ε) τ ∧
        HasDerivAt y (ε • straightenedSlowField g h0 (x τ - h0 (y τ)) (y τ) ε) τ) := by
  have hadd : x τ - h0 (y τ) + h0 (y τ) = x τ := sub_add_cancel _ _
  constructor
  · rintro ⟨hx, hy⟩
    have hcomp : HasDerivAt (fun t ↦ h0 (y t))
        (fderiv ℝ h0 (y τ) (ε • g (x τ) (y τ) ε)) τ :=
      hh0.hasFDerivAt.comp_hasDerivAt τ hy
    have hz : HasDerivAt (fun t ↦ x t - h0 (y t))
        (f (x τ) (y τ) ε - ε • fderiv ℝ h0 (y τ) (g (x τ) (y τ) ε)) τ := by
      have hsub := hx.fun_sub hcomp
      simpa [map_smul] using hsub
    refine ⟨?_, ?_⟩
    · simpa [straightenedFastField, hadd] using hz
    · simpa [straightenedSlowField, hadd] using hy
  · rintro ⟨hz, hy⟩
    have hy' : HasDerivAt y (ε • g (x τ) (y τ) ε) τ := by
      simpa [straightenedSlowField, hadd] using hy
    have hcomp : HasDerivAt (fun t ↦ h0 (y t))
        (fderiv ℝ h0 (y τ) (ε • g (x τ) (y τ) ε)) τ :=
      hh0.hasFDerivAt.comp_hasDerivAt τ hy'
    have hx : HasDerivAt (fun t ↦ (x t - h0 (y t)) + h0 (y t))
        (straightenedFastField f g h0 (x τ - h0 (y τ)) (y τ) ε +
          fderiv ℝ h0 (y τ) (ε • g (x τ) (y τ) ε)) τ := hz.fun_add hcomp
    have hx_eq : (fun t ↦ (x t - h0 (y t)) + h0 (y t)) = x := by
      ext t; exact sub_add_cancel _ _
    rw [hx_eq, straightenedFastField, hadd, map_smul, sub_add_cancel] at hx
    exact ⟨hx, hy'⟩

/-- The transverse Fr\'echet derivative of `straightenedFastField` at $(0, y, 0)$ equals the
transverse Fr\'echet derivative of $f$ at $(h_0(y), y, 0)$. -/
lemma hasFDerivAt_straightenedFastField_zero {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {y : Es} {L : Ef →L[ℝ] Ef}
    (hf : HasFDerivAt (fun x ↦ f x y 0) L (h0 y)) :
    HasFDerivAt (fun z ↦ straightenedFastField f g h0 z y 0) L 0 := by
  have htr : HasFDerivAt (fun z : Ef ↦ z + h0 y) (ContinuousLinearMap.id ℝ Ef) 0 :=
    (hasFDerivAt_id (0 : Ef)).add_const (h0 y)
  have hf' : HasFDerivAt (fun x ↦ f x y 0) L ((0 : Ef) + h0 y) := by simpa using hf
  have hcomp := hf'.comp (0 : Ef) htr
  simpa [straightenedFastField, Function.comp_def] using hcomp

/-- Unconditional identity $D_z \widetilde{f}(0, y, 0) = D_x f(h_0(y), y, 0)$ for the transverse
linearization of the straightened fast vector field. -/
theorem fderiv_straightenedFastField_zero (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (y : Es) :
    fderiv ℝ (fun z ↦ straightenedFastField f g h0 z y 0) 0 =
      fderiv ℝ (fun x ↦ f x y 0) (h0 y) := by
  have heq : (fun z ↦ straightenedFastField f g h0 z y 0) =
      (fun z ↦ f (z + h0 y) y 0) := by
    ext z; simp [straightenedFastField]
  rw [heq]
  simpa using (fderiv_comp_add_right (𝕜 := ℝ) (f := fun x ↦ f x y 0) (h0 y) (x := (0 : Ef)))

/-- The straightened slow field $\widetilde{g}$ is $C^n$ on $\widetilde{D} \times I$ whenever $g$
is $C^n$ on $(U_f \times U_s) \times I$ and $h_0$ is $C^n$ on $U_s$. -/
theorem contDiffOn_straightenedSlowField {n : WithTop ℕ∞} {Uf : Set Ef} {Us : Set Es}
    {I : Set ℝ} {g : Ef → Es → ℝ → Es} {h0 : Es → Ef}
    (hg : ContDiffOn ℝ n (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hh0 : ContDiffOn ℝ n h0 Us) :
    ContDiffOn ℝ n
      (fun p : (Ef × Es) × ℝ ↦ straightenedSlowField g h0 p.1.1 p.1.2 p.2)
      (straightenedDomain Uf Us h0 ×ˢ I) := by
  have harg : ContDiffOn ℝ n (fun p : (Ef × Es) × ℝ ↦ ((p.1.1 + h0 p.1.2, p.1.2), p.2))
      (straightenedDomain Uf Us h0 ×ˢ I) := by
    have h1 : ContDiffOn ℝ n (fun p : (Ef × Es) × ℝ ↦ p.1.1)
        (straightenedDomain Uf Us h0 ×ˢ I) :=
      contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
    have h2 : ContDiffOn ℝ n (fun p : (Ef × Es) × ℝ ↦ p.1.2)
        (straightenedDomain Uf Us h0 ×ˢ I) :=
      contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)
    have hh0' : ContDiffOn ℝ n (fun p : (Ef × Es) × ℝ ↦ h0 p.1.2)
        (straightenedDomain Uf Us h0 ×ˢ I) :=
      hh0.comp h2 (fun _ hp ↦ hp.1.2)
    exact ((h1.add hh0').prodMk h2).prodMk contDiffOn_snd
  exact hg.comp harg (fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2⟩, hp.2⟩)

/-- The straightened fast field $\widetilde{f}$ is $C^n$ on $\widetilde{D} \times I$ whenever $f$
and $g$ are $C^n$ on $(U_f \times U_s) \times I$ and $h_0$ is $C^{n+1}$ on open $U_s$. -/
theorem contDiffOn_straightenedFastField {n : ℕ} {Uf : Set Ef} {Us : Set Es}
    {I : Set ℝ} {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {h0 : Es → Ef}
    (hUs : IsOpen Us)
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hg : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hh0 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h0 Us) :
    ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ straightenedFastField f g h0 p.1.1 p.1.2 p.2)
      (straightenedDomain Uf Us h0 ×ˢ I) := by
  have hh0_n : ContDiffOn ℝ (n : WithTop ℕ∞) h0 Us :=
    hh0.of_le (by exact_mod_cast Nat.le_succ n)
  have h1 : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ p.1.1)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
  have h2 : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ p.1.2)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)
  have hh0' : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ h0 p.1.2)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    hh0_n.comp h2 (fun _ hp ↦ hp.1.2)
  have harg : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ ((p.1.1 + h0 p.1.2, p.1.2), p.2))
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    ((h1.add hh0').prodMk h2).prodMk contDiffOn_snd
  have hf_comp : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ f (p.1.1 + h0 p.1.2) p.1.2 p.2)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    hf.comp harg (fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2⟩, hp.2⟩)
  have hg_comp : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ g (p.1.1 + h0 p.1.2) p.1.2 p.2)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    contDiffOn_straightenedSlowField hg hh0_n
  have hdh0 : ContDiffOn ℝ (n : WithTop ℕ∞) (fun y ↦ fderiv ℝ h0 y) Us := by
    have hh0_succ : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) h0 Us := by
      simpa [Nat.cast_add, Nat.cast_one] using hh0
    exact hh0_succ.fderiv_of_isOpen hUs le_rfl
  have hdh0' : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : (Ef × Es) × ℝ ↦ fderiv ℝ h0 p.1.2)
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    hdh0.comp h2 (fun _ hp ↦ hp.1.2)
  have heval : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : (Ef × Es) × ℝ ↦ (fderiv ℝ h0 p.1.2) (g (p.1.1 + h0 p.1.2) p.1.2 p.2))
      (straightenedDomain Uf Us h0 ×ˢ I) :=
    hdh0'.clm_apply hg_comp
  exact hf_comp.sub (contDiffOn_snd.smul heval)

end StraightenedFields

/-! ### Part 2: Linear--nonlinear remainder and uniform small-neighborhood bounds -/

section RemainderBounds

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- The straightened nonlinear remainder
$R(z, y, \varepsilon) = \widetilde{f}(z, y, \varepsilon) - D_x f(h_0(y), y, 0) z$. -/
@[expose] noncomputable def straightenedFastRemainder (f : Ef → Es → ℝ → Ef)
    (g : Ef → Es → ℝ → Es) (h0 : Es → Ef) (z : Ef) (y : Es) (ε : ℝ) : Ef :=
  straightenedFastField f g h0 z y ε - fderiv ℝ (fun x ↦ f x y 0) (h0 y) z

/-- Definitional equality for `straightenedFastRemainder`. -/
lemma straightenedFastRemainder_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h0 : Es → Ef) (z : Ef) (y : Es) (ε : ℝ) :
    straightenedFastRemainder f g h0 z y ε =
      straightenedFastField f g h0 z y ε - fderiv ℝ (fun x ↦ f x y 0) (h0 y) z :=
  rfl

/-- Along the critical manifold, `straightenedFastRemainder` vanishes at $(0, y, 0)$. -/
lemma straightenedFastRemainder_zero_zero {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {y : Es} (hcrit : f (h0 y) y 0 = 0) :
    straightenedFastRemainder f g h0 0 y 0 = 0 := by
  simp [straightenedFastRemainder, straightenedFastField_zero_zero hcrit]

/-- Along the critical manifold, the transverse Fr\'echet derivative of `straightenedFastRemainder`
at $(0, y, 0)$ vanishes identically. -/
theorem fderiv_straightenedFastRemainder_zero {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {y : Es} (hf : DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y)) :
    fderiv ℝ (fun z ↦ straightenedFastRemainder f g h0 z y 0) 0 = 0 := by
  have h1 : HasFDerivAt (fun z ↦ straightenedFastField f g h0 z y 0)
      (fderiv ℝ (fun x ↦ f x y 0) (h0 y)) 0 :=
    hasFDerivAt_straightenedFastField_zero hf.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y) z)
      (fderiv ℝ (fun x ↦ f x y 0) (h0 y)) 0 :=
    (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).hasFDerivAt
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  exact hsub.fderiv

/-- Partial derivative in the first slot expressed via the full Fr\'echet derivative on
$(E_f \times E_s) \times \mathbb{R}$. -/
private lemma hasFDerivAt_slice_z {F : (Ef × Es) × ℝ → Ef} {p : (Ef × Es) × ℝ}
    {L : ((Ef × Es) × ℝ) →L[ℝ] Ef} (hF : HasFDerivAt F L p) :
    HasFDerivAt (fun z ↦ F ((z, p.1.2), p.2))
      (L.comp (((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es)).prod
        (0 : Ef →L[ℝ] ℝ))) p.1.1 := by
  have h1 : HasFDerivAt (fun z : Ef ↦ (z, p.1.2))
      ((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es)) p.1.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) p.1.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.1.2 p.1.1)
  have hinj : HasFDerivAt (fun z : Ef ↦ ((z, p.1.2), p.2))
      (((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es)).prod
        (0 : Ef →L[ℝ] ℝ)) p.1.1 :=
    h1.prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1.1)
  exact hF.comp p.1.1 hinj

/-- Partial derivative in the parameter slot $\varepsilon$ expressed via the full Fr\'echet
derivative on $(E_f \times E_s) \times \mathbb{R}$. -/
private lemma hasFDerivAt_slice_eps {F : (Ef × Es) × ℝ → Ef} {p : (Ef × Es) × ℝ}
    {L : ((Ef × Es) × ℝ) →L[ℝ] Ef} (hF : HasFDerivAt F L p) :
    HasFDerivAt (fun ε ↦ F (p.1, ε))
      (L.comp ((0 : ℝ →L[ℝ] (Ef × Es)).prod (ContinuousLinearMap.id ℝ ℝ))) p.2 := by
  have hinj : HasFDerivAt (fun ε : ℝ ↦ (p.1, ε))
      ((0 : ℝ →L[ℝ] (Ef × Es)).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  exact hF.comp p.2 hinj

/-- **Uniform small-neighborhood remainder estimates on compact subsets**: for any tolerance
$\eta > 0$ and compact $K_s \subseteq U_s$, there exist $r > 0$, $\varepsilon_0 > 0$, and
$C_\varepsilon \ge 0$ such that on $\overline{B}(0, r) \times K_s \times \overline{B}(0,
\varepsilon_0)$ the straightened remainder satisfies $\|D_z R(z, y, \varepsilon)\| \le \eta$,
is $\eta$-Lipschitz in $z$, and satisfies $\|R(z, y, \varepsilon)\| \le \eta \|z\| + C_\varepsilon
|\varepsilon|$. -/
theorem exists_straightenedFastRemainder_small_bounds
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ}
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {h0 : Es → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ 2 (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hg : ContDiffOn ℝ 1 (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2) ((Uf ×ˢ Us) ×ˢ I))
    (hh0 : ContDiffOn ℝ 2 h0 Us)
    (hmap : ∀ y ∈ Us, h0 y ∈ Uf) (hcrit : ∀ y ∈ Us, f (h0 y) y 0 = 0)
    (hKs : IsCompact Ks) (hKs_sub : Ks ⊆ Us) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∃ ε₀ > 0, ∃ Cε ≥ 0, Metric.closedBall (0 : ℝ) ε₀ ⊆ I ∧
      ∀ y ∈ Ks, ∀ z ∈ Metric.closedBall (0 : Ef) r, ∀ ε ∈ Metric.closedBall (0 : ℝ) ε₀,
        z + h0 y ∈ Uf ∧
        ‖fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z‖ ≤ η ∧
        (∀ z' ∈ Metric.closedBall (0 : Ef) r,
          ‖straightenedFastRemainder f g h0 z y ε -
              straightenedFastRemainder f g h0 z' y ε‖ ≤ η * ‖z - z'‖) ∧
        ‖straightenedFastRemainder f g h0 z y ε‖ ≤ η * ‖z‖ + Cε * |ε| := by
  let D := straightenedDomain Uf Us h0
  have hD_open : IsOpen D := isOpen_straightenedDomain hUf hUs hh0.continuousOn
  have hDI_open : IsOpen (D ×ˢ I) := hD_open.prod hI
  let F : (Ef × Es) × ℝ → Ef := fun p ↦ straightenedFastField f g h0 p.1.1 p.1.2 p.2
  have hF_c1 : ContDiffOn ℝ 1 F (D ×ˢ I) := by
    have hf1 : ContDiffOn ℝ (1 : ℕ) (fun p : (Ef × Es) × ℝ ↦ f p.1.1 p.1.2 p.2)
        ((Uf ×ˢ Us) ×ˢ I) := hf.of_le (by decide)
    have hg1 : ContDiffOn ℝ (1 : ℕ) (fun p : (Ef × Es) × ℝ ↦ g p.1.1 p.1.2 p.2)
        ((Uf ×ˢ Us) ×ˢ I) := by simpa using hg
    have hh0_2 : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) h0 Us := by simpa using hh0
    simpa [F, D] using contDiffOn_straightenedFastField hUs hf1 hg1 hh0_2
  let ιz : Ef →L[ℝ] ((Ef × Es) × ℝ) :=
    ((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es)).prod (0 : Ef →L[ℝ] ℝ)
  let Φ : (Ef × Es) × ℝ → (Ef →L[ℝ] Ef) :=
    fun p ↦ (fderiv ℝ F p).comp ιz - (fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2)
      ((h0 p.1.2, p.1.2), 0)).comp ιz
  have hF_fderiv_cont : ContinuousOn (fderiv ℝ F) (D ×ˢ I) :=
    (hF_c1.fderiv_of_isOpen hDI_open (m := 0) (by simp)).continuousOn
  have hf_fderiv_cont :
      ContinuousOn (fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2)) ((Uf ×ˢ Us) ×ˢ I) :=
    ((hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).fderiv_of_isOpen
      ((hUf.prod hUs).prod hI) (m := 0) (by simp)).continuousOn
  have hΦ_cont : ContinuousOn Φ (D ×ˢ I) := by
    have hcompL : Continuous (fun L : ((Ef × Es) × ℝ) →L[ℝ] Ef ↦ L.comp ιz) :=
      (ContinuousLinearMap.compL ℝ Ef ((Ef × Es) × ℝ) Ef).flip ιz |>.continuous
    have h1 : ContinuousOn (fun p ↦ (fderiv ℝ F p).comp ιz) (D ×ˢ I) :=
      hcompL.comp_continuousOn hF_fderiv_cont
    have hbase : ContinuousOn (fun p : (Ef × Es) × ℝ ↦ ((h0 p.1.2, p.1.2), (0 : ℝ))) (D ×ˢ I) :=
      ((hh0.continuousOn.comp (continuous_snd.comp continuous_fst).continuousOn
        (fun (_ : (Ef × Es) × ℝ) (hp : _ ∈ D ×ˢ I) ↦ hp.1.2)).prodMk
        (continuous_snd.comp continuous_fst).continuousOn).prodMk continuousOn_const
    have h2 : ContinuousOn
        (fun p ↦ (fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2)
          ((h0 p.1.2, p.1.2), 0)).comp ιz) (D ×ˢ I) :=
      hcompL.comp_continuousOn
        (hf_fderiv_cont.comp hbase
          (fun (_ : (Ef × Es) × ℝ) (hp : _ ∈ D ×ˢ I) ↦ ⟨⟨hmap _ hp.1.2, hp.1.2⟩, h0I⟩))
    exact h1.sub h2
  have hΦ_eq : ∀ p ∈ D ×ˢ I,
      fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w p.1.2 p.2) p.1.1 = Φ p := by
    intro p hp
    have hF_diff : HasFDerivAt F (fderiv ℝ F p) p :=
      ((hF_c1.differentiableOn one_ne_zero p hp).differentiableAt
        (hDI_open.mem_nhds hp)).hasFDerivAt
    have hF_z : HasFDerivAt (fun w ↦ straightenedFastField f g h0 w p.1.2 p.2)
        ((fderiv ℝ F p).comp ιz) p.1.1 := hasFDerivAt_slice_z hF_diff
    have hf_pt : ((h0 p.1.2, p.1.2), (0 : ℝ)) ∈ (Uf ×ˢ Us) ×ˢ I :=
      ⟨⟨hmap _ hp.1.2, hp.1.2⟩, h0I⟩
    have hf_diff : HasFDerivAt (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2)
        (fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2) ((h0 p.1.2, p.1.2), 0))
        ((h0 p.1.2, p.1.2), 0) :=
      ((hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero _
        hf_pt).differentiableAt (((hUf.prod hUs).prod hI).mem_nhds hf_pt) |>.hasFDerivAt
    have hf_x : HasFDerivAt (fun x ↦ f x p.1.2 0)
        ((fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2) ((h0 p.1.2, p.1.2), 0)).comp ιz)
        (h0 p.1.2) := hasFDerivAt_slice_z hf_diff
    have hlin : HasFDerivAt (fun w ↦ fderiv ℝ (fun x ↦ f x p.1.2 0) (h0 p.1.2) w)
        ((fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2) ((h0 p.1.2, p.1.2), 0)).comp ιz)
        p.1.1 := by
      rw [hf_x.fderiv]; exact ContinuousLinearMap.hasFDerivAt _
    exact (hF_z.sub hlin).fderiv
  have hΦ_zero : ∀ y ∈ Us, Φ ((0, y), 0) = 0 := by
    intro y hy
    have hp : ((0, y), (0 : ℝ)) ∈ D ×ˢ I := ⟨⟨by simpa using hmap y hy, hy⟩, h0I⟩
    rw [← hΦ_eq _ hp]
    have hf_pt : ((h0 y, y), (0 : ℝ)) ∈ (Uf ×ˢ Us) ×ˢ I := ⟨⟨hmap y hy, hy⟩, h0I⟩
    have hf_diff : DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) :=
      (hasFDerivAt_slice_z (((hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
        one_ne_zero _ hf_pt).differentiableAt
        (((hUf.prod hUs).prod hI).mem_nhds hf_pt)).hasFDerivAt).differentiableAt
    exact fderiv_straightenedFastRemainder_zero hf_diff
  let W : Set ((Ef × Es) × ℝ) := (D ×ˢ I) ∩ {p | ‖Φ p‖ < η}
  have hW_open : IsOpen W :=
    (hΦ_cont.norm).isOpen_inter_preimage hDI_open isOpen_Iio
  have hKs_W : ∀ y ∈ Ks, ((0, y), (0 : ℝ)) ∈ W := by
    intro y hy
    refine ⟨⟨⟨by simpa using hmap y (hKs_sub hy), hKs_sub hy⟩, h0I⟩, ?_⟩
    simp [hΦ_zero y (hKs_sub hy), hη]
  have h_loc : ∀ y ∈ Ks, ∃ ρ > 0,
      ((Metric.closedBall (0 : Ef) ρ ×ˢ Metric.ball y ρ) ×ˢ Metric.closedBall (0 : ℝ) ρ) ⊆ W := by
    intro y hy
    rcases Metric.isOpen_iff.mp hW_open _ (hKs_W y hy) with ⟨ρ₀, hρ₀, hball⟩
    refine ⟨ρ₀ / 2, half_pos hρ₀, ?_⟩
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt (max_lt ?_ ?_) ?_
    · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1.1) (half_lt_self hρ₀)
    · exact lt_trans (Metric.mem_ball.mp hp.1.2) (half_lt_self hρ₀)
    · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hp.2) (half_lt_self hρ₀)
  choose ρ hρ_pos hρ_sub using h_loc
  rcases Metric.isOpen_iff.mp hI 0 h0I with ⟨ρI, hρI_pos, hρI_sub⟩
  have hcover : Ks ⊆ ⋃ y : Ks, Metric.ball y.1 (ρ y.1 y.2) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hρ_pos y hy)⟩
  rcases hKs.elim_finite_subcover (fun y : Ks ↦ Metric.ball y.1 (ρ y.1 y.2))
      (fun _ ↦ Metric.isOpen_ball) hcover with ⟨t, ht⟩
  have hδ_ex : ∃ δ > 0, δ ≤ ρI / 2 ∧ ∀ y ∈ t, δ ≤ ρ y.1 y.2 := by
    by_cases ht_empty : t.Nonempty
    · refine ⟨min (ρI / 2) (t.inf' ht_empty (fun y ↦ ρ y.1 y.2)), ?_, min_le_left _ _, ?_⟩
      · exact lt_min (half_pos hρI_pos)
          ((Finset.lt_inf'_iff ht_empty).mpr fun y _ ↦ hρ_pos y.1 y.2)
      · intro y hy
        exact le_trans (min_le_right _ _) (Finset.inf'_le (fun y : Ks ↦ ρ y.1 y.2) hy)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
      exact ⟨ρI / 2, half_pos hρI_pos, le_rfl, by simp [ht_empty]⟩
  rcases hδ_ex with ⟨δ, hδ_pos, hδ_I, hδ_t⟩
  have hεI_sub : Metric.closedBall (0 : ℝ) δ ⊆ I := fun ε hε ↦
    hρI_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (le_trans (Metric.mem_closedBall.mp hε) hδ_I)
      (half_lt_self hρI_pos)))
  have hbox_W : ((Metric.closedBall (0 : Ef) δ ×ˢ Ks) ×ˢ Metric.closedBall (0 : ℝ) δ) ⊆ W := by
    rintro ⟨⟨z, y⟩, ε⟩ ⟨⟨hz, hy⟩, hε⟩
    have hy' : y ∈ ⋃ i ∈ t, Metric.ball i.1 (ρ i.1 i.2) := ht hy
    rcases mem_iUnion₂.mp hy' with ⟨i, hi, hy_ball⟩
    apply hρ_sub i.1 i.2
    refine ⟨⟨Metric.closedBall_subset_closedBall (hδ_t i hi) hz, hy_ball⟩,
      Metric.closedBall_subset_closedBall (hδ_t i hi) hε⟩
  let ιe : ℝ →L[ℝ] ((Ef × Es) × ℝ) :=
    (0 : ℝ →L[ℝ] (Ef × Es)).prod (ContinuousLinearMap.id ℝ ℝ)
  let Ψ : Es × ℝ → (ℝ →L[ℝ] Ef) :=
    fun q ↦ (fderiv ℝ F ((0, q.1), q.2)).comp ιe
  have hΨ_cont : ContinuousOn Ψ (Ks ×ˢ Metric.closedBall (0 : ℝ) δ) := by
    have hcompR : Continuous (fun L : ((Ef × Es) × ℝ) →L[ℝ] Ef ↦ L.comp ιe) :=
      (ContinuousLinearMap.compL ℝ ℝ ((Ef × Es) × ℝ) Ef).flip ιe |>.continuous
    have himg : ContinuousOn (fun q : Es × ℝ ↦ (((0 : Ef), q.1), q.2))
        (Ks ×ˢ Metric.closedBall (0 : ℝ) δ) :=
      ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
    refine hcompR.comp_continuousOn (hF_fderiv_cont.comp himg ?_)
    intro q hq
    exact (hbox_W (show (((0 : Ef), q.1), q.2) ∈ _ from
      ⟨⟨Metric.mem_closedBall_self hδ_pos.le, hq.1⟩, hq.2⟩)).1
  have hcomp_prod : IsCompact (Ks ×ˢ Metric.closedBall (0 : ℝ) δ) :=
    hKs.prod (isCompact_closedBall (0 : ℝ) δ)
  rcases hcomp_prod.exists_bound_of_continuousOn hΨ_cont with ⟨C₀, hC₀⟩
  let Cε := max C₀ 0
  refine ⟨δ, hδ_pos, δ, hδ_pos, Cε, le_max_right _ _, hεI_sub, ?_⟩
  intro y hy z hz ε hε
  have hpW : ((z, y), ε) ∈ W := hbox_W ⟨⟨hz, hy⟩, hε⟩
  have huf : z + h0 y ∈ Uf := hpW.1.1.1
  have hdz : ‖fderiv ℝ (fun w ↦ straightenedFastRemainder f g h0 w y ε) z‖ ≤ η := by
    rw [hΦ_eq _ hpW.1]; exact hpW.2.le
  have hlip : ∀ z' ∈ Metric.closedBall (0 : Ef) δ,
      ‖straightenedFastRemainder f g h0 z y ε - straightenedFastRemainder f g h0 z' y ε‖ ≤
        η * ‖z - z'‖ := by
    intro z' hz'
    have hdiff : ∀ w ∈ Metric.closedBall (0 : Ef) δ,
        HasFDerivAt (fun u ↦ straightenedFastRemainder f g h0 u y ε)
          (Φ ((w, y), ε)) w := by
      intro w hw
      have hwW : ((w, y), ε) ∈ W := hbox_W ⟨⟨hw, hy⟩, hε⟩
      have hF_diff := ((hF_c1.differentiableOn one_ne_zero _ hwW.1).differentiableAt
        (hDI_open.mem_nhds hwW.1)).hasFDerivAt
      have hF_z := hasFDerivAt_slice_z hF_diff
      have hf_pt : ((h0 y, y), (0 : ℝ)) ∈ (Uf ×ˢ Us) ×ˢ I :=
        ⟨⟨hmap y (hKs_sub hy), hKs_sub hy⟩, h0I⟩
      have hf_diff := (((hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
        one_ne_zero _ hf_pt).differentiableAt
        (((hUf.prod hUs).prod hI).mem_nhds hf_pt)).hasFDerivAt
      have hf_x := hasFDerivAt_slice_z hf_diff
      have hlin : HasFDerivAt (fun u ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y) u)
          ((fderiv ℝ (fun q : (Ef × Es) × ℝ ↦ f q.1.1 q.1.2 q.2) ((h0 y, y), 0)).comp ιz) w := by
        rw [hf_x.fderiv]; exact ContinuousLinearMap.hasFDerivAt _
      exact hF_z.sub hlin
    have hbound : ∀ w ∈ Metric.closedBall (0 : Ef) δ, ‖Φ ((w, y), ε)‖ ≤ η := fun w hw ↦
      (hbox_W (show ((w, y), ε) ∈ _ from ⟨⟨hw, hy⟩, hε⟩)).2.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u ↦ straightenedFastRemainder f g h0 u y ε)
      (f' := fun w ↦ Φ ((w, y), ε))
      (s := Metric.closedBall (0 : Ef) δ)
      (fun w hw ↦ (hdiff w hw).hasFDerivWithinAt)
      hbound (convex_closedBall (0 : Ef) δ) hz' hz
    simpa [norm_sub_rev] using hmvt
  have hnorm_bound : ‖straightenedFastRemainder f g h0 z y ε‖ ≤ η * ‖z‖ + Cε * |ε| := by
    have h0z : ‖straightenedFastRemainder f g h0 z y ε -
        straightenedFastRemainder f g h0 0 y ε‖ ≤ η * ‖z‖ := by
      simpa using hlip 0 (Metric.mem_closedBall_self hδ_pos.le)
    have h0ε : ‖straightenedFastRemainder f g h0 0 y ε -
        straightenedFastRemainder f g h0 0 y 0‖ ≤ Cε * |ε| := by
      have hdiff_ε : ∀ t ∈ Metric.closedBall (0 : ℝ) δ,
          HasFDerivAt (fun s ↦ straightenedFastRemainder f g h0 0 y s) (Ψ (y, t)) t := by
        intro t ht
        have htW : (((0 : Ef), y), t) ∈ W :=
          hbox_W ⟨⟨Metric.mem_closedBall_self hδ_pos.le, hy⟩, ht⟩
        have hF_diff := ((hF_c1.differentiableOn one_ne_zero _ htW.1).differentiableAt
          (hDI_open.mem_nhds htW.1)).hasFDerivAt
        have hF_ε := hasFDerivAt_slice_eps hF_diff
        have heq : (fun s ↦ straightenedFastRemainder f g h0 0 y s) =
            (fun s ↦ F ((0, y), s)) := by
          ext s; simp [straightenedFastRemainder, F]
        rw [heq]; exact hF_ε
      have hbound_ε : ∀ t ∈ Metric.closedBall (0 : ℝ) δ, ‖Ψ (y, t)‖ ≤ Cε := fun t ht ↦
        le_trans (hC₀ (y, t) ⟨hy, ht⟩) (le_max_left _ _)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun s ↦ straightenedFastRemainder f g h0 0 y s)
        (f' := fun t ↦ Ψ (y, t))
        (s := Metric.closedBall (0 : ℝ) δ)
        (fun t ht ↦ (hdiff_ε t ht).hasFDerivWithinAt)
        hbound_ε (convex_closedBall (0 : ℝ) δ) (Metric.mem_closedBall_self hδ_pos.le) hε
      simpa [Real.norm_eq_abs] using hmvt
    have hR0 : straightenedFastRemainder f g h0 0 y 0 = 0 :=
      straightenedFastRemainder_zero_zero (hcrit y (hKs_sub hy))
    rw [hR0, sub_zero] at h0ε
    calc ‖straightenedFastRemainder f g h0 z y ε‖
        = ‖(straightenedFastRemainder f g h0 z y ε - straightenedFastRemainder f g h0 0 y ε) +
            straightenedFastRemainder f g h0 0 y ε‖ := by rw [sub_add_cancel]
      _ ≤ ‖straightenedFastRemainder f g h0 z y ε - straightenedFastRemainder f g h0 0 y ε‖ +
            ‖straightenedFastRemainder f g h0 0 y ε‖ := norm_add_le _ _
      _ ≤ η * ‖z‖ + Cε * |ε| := add_le_add h0z h0ε
  exact ⟨huf, hdz, hlip, hnorm_bound⟩

end RemainderBounds

/-! ### Part 3: Local block-diagonal hyperbolic splitting coordinates -/

section BlockDiagonalSplitting

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- Helper: range of a continuous idempotent linear projection $P$ consists of its fixed points
$v \in \mathrm{range}(P) \iff P v = v$. -/
private lemma mem_range_iff_apply_eq {P : Ef →L[ℝ] Ef} (hP : IsIdempotentElem P) {v : Ef} :
    v ∈ LinearMap.range (P : Ef →ₗ[ℝ] Ef) ↔ P v = v := by
  constructor
  · rintro ⟨u, rfl⟩
    change P (P u) = P u
    have := ContinuousLinearMap.ext_iff.mp hP.eq u
    simpa [mul_apply_eq_comp] using this
  · intro hv
    exact ⟨v, hv⟩

/-- Range of a continuous idempotent projection is closed. -/
theorem isClosed_range_of_isIdempotentElem {P : Ef →L[ℝ] Ef} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range (P : Ef →ₗ[ℝ] Ef) : Set Ef) := by
  have heq : (LinearMap.range (P : Ef →ₗ[ℝ] Ef) : Set Ef) = {v : Ef | P v = v} := by
    ext v; exact mem_range_iff_apply_eq hP
  rw [heq]
  exact isClosed_eq P.continuous continuous_id

/-- Continuous linear equivalence $E_f \simeq_L \mathrm{range}(P) \times \mathrm{range}(I - P)$
induced by any continuous idempotent projection $P \in \mathcal{L}(E_f)$. -/
@[expose] def splittingEquiv (P : Ef →L[ℝ] Ef) (hP : IsIdempotentElem P) :
    Ef ≃L[ℝ]
      (LinearMap.range (P : Ef →ₗ[ℝ] Ef) ×
        LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))) where
  toFun z := (⟨P z, ⟨z, rfl⟩⟩, ⟨z - P z, ⟨z, rfl⟩⟩)
  map_add' z₁ z₂ := by
    apply Prod.ext <;> apply Subtype.ext
    · change P (z₁ + z₂) = P z₁ + P z₂; exact map_add P z₁ z₂
    · change z₁ + z₂ - P (z₁ + z₂) = (z₁ - P z₁) + (z₂ - P z₂)
      rw [map_add]; abel
  map_smul' c z := by
    apply Prod.ext <;> apply Subtype.ext
    · change P (c • z) = c • P z; exact map_smul P c z
    · change c • z - P (c • z) = c • (z - P z)
      rw [map_smul, smul_sub]
  invFun ab := (ab.1 : Ef) + (ab.2 : Ef)
  left_inv z := by
    change P z + (z - P z) = z
    abel
  right_inv ab := by
    rcases ab with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hPa : P a = a := (mem_range_iff_apply_eq hP).mp ha
    have hb' : b ∈ LinearMap.range (((1 : Ef →L[ℝ] Ef) - P : Ef →L[ℝ] Ef) : Ef →ₗ[ℝ] Ef) := by
      simpa using hb
    have hQb : ((1 : Ef →L[ℝ] Ef) - P) b = b :=
      (mem_range_iff_apply_eq hP.one_sub).mp hb'
    have hPb : P b = 0 := by
      have : b - P b = b := by simpa using hQb
      exact sub_eq_self.mp this
    apply Prod.ext <;> apply Subtype.ext
    · change P (a + b) = a
      rw [map_add, hPa, hPb, add_zero]
    · change a + b - P (a + b) = b
      rw [map_add, hPa, hPb, add_zero, add_sub_cancel_left]
  continuous_toFun :=
    (P.continuous.subtype_mk _).prodMk ((continuous_id.sub P.continuous).subtype_mk _)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

/-- Pointwise evaluation of `splittingEquiv`. -/
@[simp, grind =]
lemma splittingEquiv_apply (P : Ef →L[ℝ] Ef) (hP : IsIdempotentElem P) (z : Ef) :
    splittingEquiv P hP z = (⟨P z, ⟨z, rfl⟩⟩, ⟨z - P z, ⟨z, rfl⟩⟩) :=
  rfl

/-- Pointwise evaluation of `(splittingEquiv P hP).symm`. -/
@[simp, grind =]
lemma splittingEquiv_symm_apply (P : Ef →L[ℝ] Ef) (hP : IsIdempotentElem P)
    (a : LinearMap.range (P : Ef →ₗ[ℝ] Ef))
    (b : LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))) :
    (splittingEquiv P hP).symm (a, b) = (a : Ef) + (b : Ef) :=
  rfl

/-- Restriction $A_s \in \mathcal{L}(\mathrm{range}(P))$ of a bounded linear operator $A$
commuting with $P$. -/
@[expose] def stableRestriction (A P : Ef →L[ℝ] Ef) (hAP : Commute A P) :
    LinearMap.range (P : Ef →ₗ[ℝ] Ef) →L[ℝ] LinearMap.range (P : Ef →ₗ[ℝ] Ef) :=
  (A.comp (LinearMap.range (P : Ef →ₗ[ℝ] Ef)).subtypeL).codRestrict
    (LinearMap.range (P : Ef →ₗ[ℝ] Ef)) (by
      rintro ⟨_, u, rfl⟩
      refine ⟨A u, ?_⟩
      change P (A u) = A (P u)
      simpa [mul_apply_eq_comp] using (ContinuousLinearMap.ext_iff.mp hAP.eq u).symm)

/-- Pointwise coercion of `stableRestriction`. -/
@[simp, grind =]
lemma stableRestriction_coe (A P : Ef →L[ℝ] Ef) (hAP : Commute A P)
    (a : LinearMap.range (P : Ef →ₗ[ℝ] Ef)) :
    (stableRestriction A P hAP a : Ef) = A (a : Ef) :=
  rfl

/-- Restriction $A_u \in \mathcal{L}(\mathrm{range}(I - P))$ of a bounded linear operator $A$
commuting with $P$. -/
@[expose] def unstableRestriction (A P : Ef →L[ℝ] Ef) (hAP : Commute A P) :
    LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef)) →L[ℝ]
      LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef)) :=
  let Q : Submodule ℝ Ef := LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))
  (A.comp Q.subtypeL).codRestrict Q (by
    rintro ⟨_, u, rfl⟩
    refine ⟨A u, ?_⟩
    change A u - P (A u) = A (u - P u)
    have hPu : A (P u) = P (A u) := by
      simpa [mul_apply_eq_comp] using ContinuousLinearMap.ext_iff.mp hAP.eq u
    rw [map_sub, hPu])

/-- Pointwise coercion of `unstableRestriction`. -/
@[simp, grind =]
lemma unstableRestriction_coe (A P : Ef →L[ℝ] Ef) (hAP : Commute A P)
    (b : LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))) :
    (unstableRestriction A P hAP b : Ef) = A (b : Ef) :=
  rfl

/-- Helper: powers of a restricted continuous linear operator commute with the subtype inclusion. -/
private lemma subtype_pow_restrict {S : Submodule ℝ Ef} {A : Ef →L[ℝ] Ef} {B : S →L[ℝ] S}
    (hB : ∀ v : S, (B v : Ef) = A (v : Ef)) (n : ℕ) (v : S) :
    ((B ^ n) v : Ef) = (A ^ n) (v : Ef) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hB, ih]

/-- Helper: exponential of a restricted continuous linear operator commutes with subtype
inclusion. -/
private lemma subtype_exp_restrict [CompleteSpace Ef] {S : Submodule ℝ Ef}
    (hS : IsClosed (S : Set Ef)) {A : Ef →L[ℝ] Ef} {B : S →L[ℝ] S}
    (hB : ∀ v : S, (B v : Ef) = A (v : Ef)) (t : ℝ) (v : S) :
    (NormedSpace.exp (t • B) v : Ef) = NormedSpace.exp (t • A) (v : Ef) := by
  have : CompleteSpace S := hS.completeSpace_coe
  let +nondep : NormedAlgebra ℚ (Ef →L[ℝ] Ef) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (S →L[ℝ] S) := .restrictScalars ℚ ℝ _
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsumB : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • B) ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • B))
  have hsumA : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • A) ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A))
  have hB_tsum : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ • (t • B) ^ n) v : Ef))
      (((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • B) ^ n) v : S) : Ef) := by
    let φ : (S →L[ℝ] S) →L[ℝ] Ef := S.subtypeL.comp (ContinuousLinearMap.apply ℝ S v)
    simpa [φ] using φ.hasSum hsumB.hasSum
  have hA_tsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) (v : Ef))
      ((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) (v : Ef)) := by
    let ψ : (Ef →L[ℝ] Ef) →L[ℝ] Ef := ContinuousLinearMap.apply ℝ Ef (v : Ef)
    simpa [ψ] using ψ.hasSum hsumA.hasSum
  have hterm : ∀ n : ℕ,
      (((n.factorial : ℝ)⁻¹ • (t • B) ^ n) v : Ef) =
        ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) (v : Ef) := by
    intro n
    simp only [smul_apply, Submodule.coe_smul_of_tower]
    congr 1
    exact subtype_pow_restrict (A := t • A) (B := t • B)
      (fun w ↦ by simp [hB w]) n v
  simp_rw [hterm] at hB_tsum
  exact hB_tsum.unique hA_tsum

/-- Forward exponential decay bound $\|\exp(t A_s)\| \le K e^{-\alpha t}$ ($t \ge 0$) for the
stable restriction $A_s$ of a linear exponential dichotomy. -/
theorem norm_exp_stableRestriction_le [CompleteSpace Ef] {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • stableRestriction A P h.commute)‖ ≤ K * Real.exp (-α * t) := by
  have : CompleteSpace (LinearMap.range (P : Ef →ₗ[ℝ] Ef)) :=
    (isClosed_range_of_isIdempotentElem h.isIdempotentElem).completeSpace_coe
  have hK0 : 0 ≤ K := le_trans zero_le_one h.one_le_const
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (Real.exp_nonneg _)) ?_
  intro a
  have hPa : P (a : Ef) = (a : Ef) := (mem_range_iff_apply_eq h.isIdempotentElem).mp a.2
  calc ‖NormedSpace.exp (t • stableRestriction A P h.commute) a‖
      = ‖(NormedSpace.exp (t • stableRestriction A P h.commute) a : Ef)‖ := rfl
    _ = ‖NormedSpace.exp (t • A) (a : Ef)‖ := by
        rw [subtype_exp_restrict (isClosed_range_of_isIdempotentElem h.isIdempotentElem)
          (stableRestriction_coe A P h.commute)]
    _ = ‖NormedSpace.exp (t • A) (P (a : Ef))‖ := by rw [hPa]
    _ ≤ K * Real.exp (-α * t) * ‖(a : Ef)‖ := h.stable_bound ht (a : Ef)
    _ = K * Real.exp (-α * t) * ‖a‖ := rfl

/-- Backward exponential decay bound $\|\exp(t A_u)\| \le K e^{\alpha t}$ ($t \le 0$) for the
unstable restriction $A_u$ of a linear exponential dichotomy. -/
theorem norm_exp_unstableRestriction_le [CompleteSpace Ef] {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : t ≤ 0) :
    ‖NormedSpace.exp (t • unstableRestriction A P h.commute)‖ ≤ K * Real.exp (α * t) := by
  have hQ : IsIdempotentElem ((1 : Ef →L[ℝ] Ef) - P) := h.isIdempotentElem.one_sub
  have hQ_closed : IsClosed (LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef)) : Set Ef) := by
    simpa using isClosed_range_of_isIdempotentElem hQ
  have : CompleteSpace (LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))) :=
    hQ_closed.completeSpace_coe
  have hK0 : 0 ≤ K := le_trans zero_le_one h.one_le_const
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (Real.exp_nonneg _)) ?_
  intro b
  have hb' : (b : Ef) ∈ LinearMap.range (((1 : Ef →L[ℝ] Ef) - P : Ef →L[ℝ] Ef) : Ef →ₗ[ℝ] Ef) := by
    simp
  have hQb : (b : Ef) - P (b : Ef) = (b : Ef) := by
    simpa [sub_apply, one_apply_eq_self] using (mem_range_iff_apply_eq hQ).mp hb'
  calc ‖NormedSpace.exp (t • unstableRestriction A P h.commute) b‖
      = ‖(NormedSpace.exp (t • unstableRestriction A P h.commute) b : Ef)‖ := rfl
    _ = ‖NormedSpace.exp (t • A) (b : Ef)‖ := by
        rw [subtype_exp_restrict hQ_closed (unstableRestriction_coe A P h.commute)]
    _ = ‖NormedSpace.exp (t • A) ((b : Ef) - P (b : Ef))‖ := by rw [hQb]
    _ ≤ K * Real.exp (α * t) * ‖(b : Ef)‖ := h.unstable_bound ht (b : Ef)
    _ = K * Real.exp (α * t) * ‖b‖ := rfl

/-- **Block-diagonal split trajectory conjugacy**: under $x(t) = h_0(y(t)) + a(t) + b(t)$ with
$(a(t), b(t)) \in E^s \times E^u$, trajectories of the rescaled fast--slow ODE correspond
bijectively to trajectories of the block-diagonal split system
$a' = A_s a + P R_0(a + b, y, \varepsilon)$, $b' = A_u b + (I - P) R_0(a + b, y, \varepsilon)$,
$y' = \varepsilon \widetilde{g}(a + b, y, \varepsilon)$, where
$R_0(z, y, \varepsilon) = \widetilde{f}(z, y, \varepsilon) - A_0 z$. -/
theorem hasDerivAt_splitStraightened_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h0 : Es → Ef} {A0 P : Ef →L[ℝ] Ef} (hP : IsIdempotentElem P) (hAP : Commute A0 P)
    {a : ℝ → LinearMap.range (P : Ef →ₗ[ℝ] Ef)}
    {b : ℝ → LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))}
    {y : ℝ → Es} {ε τ : ℝ} (hh0 : DifferentiableAt ℝ h0 (y τ)) :
    let z : ℝ → Ef := fun t ↦ (a t : Ef) + (b t : Ef)
    let x : ℝ → Ef := fun t ↦ h0 (y t) + z t
    let R0 : Ef → Es → ℝ → Ef := fun w u e ↦ straightenedFastField f g h0 w u e - A0 w
    (HasDerivAt x (f (x τ) (y τ) ε) τ ∧ HasDerivAt y (ε • g (x τ) (y τ) ε) τ) ↔
      (HasDerivAt a
          (stableRestriction A0 P hAP (a τ) +
            ⟨P (R0 (z τ) (y τ) ε), ⟨R0 (z τ) (y τ) ε, rfl⟩⟩) τ ∧
        HasDerivAt b
          (unstableRestriction A0 P hAP (b τ) +
            ⟨R0 (z τ) (y τ) ε - P (R0 (z τ) (y τ) ε),
              ⟨R0 (z τ) (y τ) ε, rfl⟩⟩) τ ∧
        HasDerivAt y (ε • straightenedSlowField g h0 (z τ) (y τ) ε) τ) := by
  intro z x R0
  have hxz : (fun t ↦ x t - h0 (y t)) = z := by
    ext t; simp [x, z]
  have hxz_τ : x τ - h0 (y τ) = z τ := by simp [x, z]
  rw [hasDerivAt_straightenedFastSlow_iff (f := f) (g := g) hh0, hxz, hxz_τ]
  let E := splittingEquiv P hP
  have hE_ab : ∀ t, E (z t) = (a t, b t) := fun t ↦ E.apply_symm_apply (a t, b t)
  have hP_a : P (a τ : Ef) = (a τ : Ef) := (mem_range_iff_apply_eq hP).mp (a τ).2
  have hb_mem : (b τ : Ef) ∈
      LinearMap.range (((1 : Ef →L[ℝ] Ef) - P : Ef →L[ℝ] Ef) : Ef →ₗ[ℝ] Ef) := by
    simp
  have hQ_b : ((1 : Ef →L[ℝ] Ef) - P) (b τ : Ef) = (b τ : Ef) :=
    (mem_range_iff_apply_eq hP.one_sub).mp hb_mem
  have hP_b : P (b τ : Ef) = 0 := by
    have : (b τ : Ef) - P (b τ : Ef) = (b τ : Ef) := by simpa using hQ_b
    exact sub_eq_self.mp this
  have hPA0 : ∀ v, P (A0 v) = A0 (P v) := fun v ↦ by
    simpa [mul_apply_eq_comp] using (ContinuousLinearMap.ext_iff.mp hAP.eq v).symm
  have hE_rhs : E (straightenedFastField f g h0 (z τ) (y τ) ε) =
      (stableRestriction A0 P hAP (a τ) + ⟨P (R0 (z τ) (y τ) ε), ⟨R0 (z τ) (y τ) ε, rfl⟩⟩,
       unstableRestriction A0 P hAP (b τ) +
        ⟨R0 (z τ) (y τ) ε - P (R0 (z τ) (y τ) ε), ⟨R0 (z τ) (y τ) ε, rfl⟩⟩) := by
    apply Prod.ext <;> apply Subtype.ext
    · change P (straightenedFastField f g h0 (z τ) (y τ) ε) =
        A0 (a τ : Ef) + P (straightenedFastField f g h0 (z τ) (y τ) ε - A0 (z τ))
      rw [map_sub, hPA0, show P (z τ) = (a τ : Ef) by simp [z, map_add, hP_a, hP_b]]
      abel
    · change straightenedFastField f g h0 (z τ) (y τ) ε -
          P (straightenedFastField f g h0 (z τ) (y τ) ε) =
        A0 (b τ : Ef) +
          ((straightenedFastField f g h0 (z τ) (y τ) ε - A0 (z τ)) -
            P (straightenedFastField f g h0 (z τ) (y τ) ε - A0 (z τ)))
      have hQA0 : A0 (z τ) - P (A0 (z τ)) = A0 (b τ : Ef) := by
        simp [hPA0, z, hP_a, hP_b]
      rw [map_sub]
      calc straightenedFastField f g h0 (z τ) (y τ) ε -
              P (straightenedFastField f g h0 (z τ) (y τ) ε)
          = (A0 (z τ) - P (A0 (z τ))) +
              ((straightenedFastField f g h0 (z τ) (y τ) ε - A0 (z τ)) -
                (P (straightenedFastField f g h0 (z τ) (y τ) ε) - P (A0 (z τ)))) := by abel
        _ = A0 (b τ : Ef) +
              ((straightenedFastField f g h0 (z τ) (y τ) ε - A0 (z τ)) -
                (P (straightenedFastField f g h0 (z τ) (y τ) ε) - P (A0 (z τ)))) := by rw [hQA0]
  constructor
  · rintro ⟨hz, hy⟩
    have hEz : HasDerivAt (fun t ↦ (a t, b t))
        (E (straightenedFastField f g h0 (z τ) (y τ) ε)) τ := by
      have hcomp := E.hasFDerivAt.comp_hasDerivAt τ hz
      change HasDerivAt (fun x ↦ E (z x))
        (E (straightenedFastField f g h0 (z τ) (y τ) ε)) τ at hcomp
      rwa [show (fun x ↦ E (z x)) = (fun t ↦ (a t, b t)) from funext hE_ab] at hcomp
    rw [hE_rhs] at hEz
    let Es_sub := LinearMap.range (P : Ef →ₗ[ℝ] Ef)
    let Eu_sub := LinearMap.range ((1 : Ef →ₗ[ℝ] Ef) - (P : Ef →ₗ[ℝ] Ef))
    have ha := (ContinuousLinearMap.fst ℝ Es_sub Eu_sub).hasFDerivAt.comp_hasDerivAt τ hEz
    have hb := (ContinuousLinearMap.snd ℝ Es_sub Eu_sub).hasFDerivAt.comp_hasDerivAt τ hEz
    exact ⟨ha, hb, hy⟩
  · rintro ⟨ha, hb, hy⟩
    have hab : HasDerivAt (fun t ↦ (a t, b t))
        (E (straightenedFastField f g h0 (z τ) (y τ) ε)) τ := by
      rw [hE_rhs]; exact ha.prodMk hb
    have hz : HasDerivAt z (straightenedFastField f g h0 (z τ) (y τ) ε) τ := by
      have hcomp := E.symm.hasFDerivAt.comp_hasDerivAt τ hab
      change HasDerivAt z (E.symm (E (straightenedFastField f g h0 (z τ) (y τ) ε))) τ at hcomp
      rwa [E.symm_apply_apply] at hcomp
    exact ⟨hz, hy⟩

end BlockDiagonalSplitting

/-! ### Part 4: Non-degenerate concrete witness -/

/-- Concrete non-degenerate witness on $\mathbb{R} \times \mathbb{R}$: the nonlinear parabolic
critical manifold $x = h_0(y) = y^2$ for $f(x, y, \varepsilon) = -(x - y^2)$, $g(x, y, \varepsilon)
= 1$ rectifies to $\widetilde{f}(z, y, \varepsilon) = -z - 2 \varepsilon y$ with transverse
linearization $-\mathrm{id}$ and zero remainder at $\varepsilon = 0$. -/
example :
    let f : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ -(x - y ^ 2)
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let h0 : ℝ → ℝ := fun y ↦ y ^ 2
    (∀ y : ℝ, straightenedFastField f g h0 0 y 0 = 0) ∧
    (∀ y : ℝ, fderiv ℝ (fun z ↦ straightenedFastField f g h0 z y 0) 0 =
      -(ContinuousLinearMap.id ℝ ℝ)) ∧
    (∀ y : ℝ, fderiv ℝ (fun z ↦ straightenedFastRemainder f g h0 z y 0) 0 = 0) := by
  refine ⟨fun y ↦ by simp [straightenedFastField], fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [fderiv_straightenedFastField_zero]
    have h : HasFDerivAt (fun x : ℝ ↦ -(x - y ^ 2)) (-(ContinuousLinearMap.id ℝ ℝ)) (y ^ 2) :=
      ((hasFDerivAt_id (y ^ 2)).sub_const (y ^ 2)).neg
    exact h.fderiv
  · exact fderiv_straightenedFastRemainder_zero
      (((hasFDerivAt_id (y ^ 2)).sub_const (y ^ 2)).neg).differentiableAt

end PaperLib.Dynamics.Hyperbolic.SingularPerturbation
