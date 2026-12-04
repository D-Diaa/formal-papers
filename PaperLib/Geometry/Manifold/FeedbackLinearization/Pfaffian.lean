/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Pfaffian Control Systems, Annihilator Duality, and Infinitesimal Symmetries

Differential-geometric foundations of smooth time-dependent control systems
$\dot{x} = f(t, x, u)$ on the first-order control jet space
`PaperLib.Manifold.ControlJet n m` $= \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m$:

1. **Control distribution and canonical frame**: the drift vector field
   `PaperLib.Manifold.controlDrift`, input coordinate fields `PaperLib.Manifold.controlInputField`,
   combined $(m + 1)$-frame `PaperLib.Manifold.controlFrame`, and rank-$(m + 1)$ tangent
   distribution `PaperLib.Manifold.controlDist`, with linear independence, fibre dimension $m + 1$,
   and smooth distribution frame structure `PaperLib.Manifold.isDistributionFrameOn_controlFrame`
   (`TauCeti.IsDistributionFrameOn`).
2. **Pfaffian codistribution and annihilator duality**: the Pfaffian covectors
   `PaperLib.Manifold.pfaffCovector` and $1$-forms `PaperLib.Manifold.pfaffForm` representing
   $\omega^i = dx^i - f^i(t, x, u)\,dt$, pointwise linear independence
   `PaperLib.Manifold.linearIndependent_pfaffCovector`, and exact annihilator duality
   `PaperLib.Manifold.mem_controlDist_iff_forall_pfaffCovector_eq_zero` and
   `PaperLib.Manifold.mem_controlDist_iff_forall_pfaffForm_eq_zero`.
3. **Section-trajectory duality**: jet sections `PaperLib.Manifold.controlSection`, control
   trajectories `PaperLib.Manifold.IsControlTrajectoryOn`, and the equivalence between satisfying
   the state ODE $\dot{x}(t) = f(t, x(t), u(t))$, pulling back all Pfaffian $1$-forms to zero
   (`PaperLib.Manifold.forall_pullback_pfaffForm_eq_zero_iff`), and tangency to
   `PaperLib.Manifold.controlDist` (`PaperLib.Manifold.mem_controlDist_iff_eq_drift`).
4. **Infinitesimal Pfaffian symmetries**: Lie-derivative preservation of the Pfaffian system
   (`PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn`), explicit coordinate formula for
   $\mathcal{L}_X \omega^i$ via Cartan's magic formula
   (`PaperLib.Manifold.lieDerivForm_pfaffForm_apply`), time-preserving coordinate criterion
   (`PaperLib.Manifold.isInfinitesimalPfaffSymmetryOn_of_coord`), $\mathbb{R}$-linear closure
   (`PaperLib.Manifold.isInfinitesimalPfaffSymmetryOn_zero`,
   `PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn.add`,
   `PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn.const_smul`), and separating positive/negative
   benchmarks on $\dot{x} = u$.

## Main definitions

- `PaperLib.Manifold.ControlJet`, `PaperLib.Manifold.controlDrift`,
  `PaperLib.Manifold.controlInputField`, `PaperLib.Manifold.controlFrame`,
  `PaperLib.Manifold.controlDist`.
- `PaperLib.Manifold.pfaffCovector`, `PaperLib.Manifold.pfaffForm`.
- `PaperLib.Manifold.controlSection`, `PaperLib.Manifold.IsControlTrajectoryOn`.
- `PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn`.

## Main results

- `PaperLib.Manifold.linearIndependent_controlFrame`, `PaperLib.Manifold.finrank_controlDist`,
  `PaperLib.Manifold.isDistributionFrameOn_controlFrame`.
- `PaperLib.Manifold.linearIndependent_pfaffCovector`,
  `PaperLib.Manifold.mem_controlDist_iff_forall_pfaffCovector_eq_zero`,
  `PaperLib.Manifold.mem_controlDist_iff_forall_pfaffForm_eq_zero`.
- `PaperLib.Manifold.forall_pullback_pfaffForm_eq_zero_iff`,
  `PaperLib.Manifold.mem_controlDist_iff_eq_drift`,
  `PaperLib.Manifold.isControlTrajectoryOn_iff_forall_pullback_pfaffForm_eq_zero`,
  `PaperLib.Manifold.isControlTrajectoryOn_iff_forall_deriv_mem_controlDist`.
- `PaperLib.Manifold.lieDerivForm_pfaffForm_apply`,
  `PaperLib.Manifold.isInfinitesimalPfaffSymmetryOn_of_coord`,
  `PaperLib.Manifold.isInfinitesimalPfaffSymmetryOn_zero`,
  `PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn.add`,
  `PaperLib.Manifold.IsInfinitesimalPfaffSymmetryOn.const_smul`,
  `PaperLib.Manifold.isInfinitesimalPfaffSymmetryOn_stateTranslation`,
  `PaperLib.Manifold.not_isInfinitesimalPfaffSymmetryOn_unscaledStateDilation`.

## References

- R. L. Bryant et al., *Exterior Differential Systems* (1991), Springer,
  doi:10.1007/978-1-4613-9714-4.
- P. J. Olver, *Applications of Lie Groups to Differential Equations* (1993), Springer,
  doi:10.1007/978-1-4612-4350-2.
- B. Charlet, J. Lévine, and R. Marino, *On dynamic feedback linearization*, Systems & Control
  Letters (1989), doi:10.1016/0167-6911(89)90031-5.
-/

public section

noncomputable section

open Set ContinuousAlternatingMap
open scoped ContDiff Manifold Topology

namespace PaperLib.Manifold

/-- The ambient first-order control jet space $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m$
of time-state-input triples $(t, x, u)$. -/
abbrev ControlJet (n m : ℕ) : Type :=
  ℝ × (Fin n → ℝ) × (Fin m → ℝ)

section ControlDistribution

variable {n m : ℕ}

/-- The drift vector field $\partial_t + \sum_i f^i(t, x, u)\,\partial_{x^i}$ on
`ControlJet n m`. -/
def controlDrift (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) : ControlJet n m :=
  (1, f p.1 p.2.1 p.2.2, 0)

theorem controlDrift_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    controlDrift f p = (1, f p.1 p.2.1 p.2.2, 0) := by
  rfl

@[simp, grind =]
theorem controlDrift_fst (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    (controlDrift f p).1 = 1 := by
  rfl

@[simp, grind =]
theorem controlDrift_snd_fst (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    (controlDrift f p).2.1 = f p.1 p.2.1 p.2.2 := by
  rfl

@[simp, grind =]
theorem controlDrift_snd_snd (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    (controlDrift f p).2.2 = 0 := by
  rfl

/-- The $a$-th input coordinate vector field $\partial_{u^a}$ on `ControlJet n m`. -/
def controlInputField (n : ℕ) {m : ℕ} (a : Fin m) (_p : ControlJet n m) : ControlJet n m :=
  (0, 0, Pi.single a 1)

theorem controlInputField_def (n : ℕ) {m : ℕ} (a : Fin m) (p : ControlJet n m) :
    controlInputField n a p = (0, 0, Pi.single a 1) := by
  rfl

@[simp, grind =]
theorem controlInputField_fst (n : ℕ) {m : ℕ} (a : Fin m) (p : ControlJet n m) :
    (controlInputField n a p).1 = 0 := by
  rfl

@[simp, grind =]
theorem controlInputField_snd_fst (n : ℕ) {m : ℕ} (a : Fin m) (p : ControlJet n m) :
    (controlInputField n a p).2.1 = 0 := by
  rfl

@[simp, grind =]
theorem controlInputField_snd_snd (n : ℕ) {m : ℕ} (a : Fin m) (p : ControlJet n m) :
    (controlInputField n a p).2.2 = Pi.single a 1 := by
  rfl

/-- The canonical $(m + 1)$-tuple of control vector fields indexed by `Option (Fin m)`, sending
`none` to `controlDrift f` and `some a` to `controlInputField n a`. -/
def controlFrame (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) :
    Option (Fin m) → ControlJet n m → ControlJet n m
  | none => controlDrift f
  | some a => controlInputField n a

theorem controlFrame_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (idx : Option (Fin m)) :
    controlFrame f idx = Option.casesOn idx (controlDrift f) (fun a ↦ controlInputField n a) := by
  cases idx <;> rfl

@[simp, grind =]
theorem controlFrame_none (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) :
    controlFrame f none = controlDrift f := by
  rfl

@[simp, grind =]
theorem controlFrame_some (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (a : Fin m) :
    controlFrame f (some a) = controlInputField n a := by
  rfl

/-- The rank-$(m + 1)$ control tangent distribution on `ControlJet n m` spanned pointwise by the
drift field and the $m$ input coordinate fields. -/
def controlDist (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (p : ControlJet n m) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, ControlJet n m) p) :=
  Submodule.span ℝ
    (Set.range (fun idx : Option (Fin m) ↦
      (controlFrame f idx p : TangentSpace 𝓘(ℝ, ControlJet n m) p)))

theorem controlDist_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (p : ControlJet n m) :
    controlDist f p =
      Submodule.span ℝ
        (Set.range (fun idx : Option (Fin m) ↦
          (controlFrame f idx p : TangentSpace 𝓘(ℝ, ControlJet n m) p))) := by
  rfl

/-- At every jet point `p`, the drift vector and the $m$ input coordinate vectors are
$\mathbb{R}$-linearly independent. -/
theorem linearIndependent_controlFrame (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    LinearIndependent ℝ (fun idx : Option (Fin m) ↦ controlFrame f idx p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  rw [Fintype.sum_option] at hg
  cases idx with
  | none =>
    have h1 := congrArg Prod.fst hg
    simpa [Prod.fst_sum] using h1
  | some b =>
    have h2 := congrArg (fun q : ControlJet n m ↦ q.2.2 b) hg
    have hsum :
        (∑ a : Fin m, g (some a) • controlInputField n a p).2.2 b = g (some b) := by
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    simpa [hsum] using h2

/-- Every fibre of `controlDist f` has dimension $m + 1$. -/
theorem finrank_controlDist (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    Module.finrank ℝ (controlDist f p) = m + 1 := by
  have h :
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun idx : Option (Fin m) ↦ controlFrame f idx p))) =
        m + 1 := by
    rw [finrank_span_eq_card (linearIndependent_controlFrame f p), Fintype.card_option,
      Fintype.card_fin]
  exact h

/-- Whenever the drift map $(t, x, u) \mapsto f(t, x, u)$ is smooth on `U`, `controlFrame f`
forms a smooth local distribution frame for `controlDist f` on `U`. -/
theorem isDistributionFrameOn_controlFrame
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {U : Set (ControlJet n m)}
    (hf : ContDiffOn ℝ ∞ (fun p : ControlJet n m ↦ f p.1 p.2.1 p.2.2) U) :
    TauCeti.IsDistributionFrameOn 𝓘(ℝ, ControlJet n m) ∞ (controlDist f)
      (fun idx p ↦ controlFrame f idx p) U := by
  refine ⟨fun idx ↦ ?_, fun _ ↦ linearIndependent_controlFrame f _, fun _ ↦ rfl⟩
  refine contMDiffOn_vectorSpace_iff_contDiffOn.mpr ?_
  cases idx with
  | none => exact contDiffOn_const.prodMk (hf.prodMk contDiffOn_const)
  | some a => exact contDiffOn_const

end ControlDistribution

section PfaffianForms

variable {n m : ℕ}

/-- The $i$-th Pfaffian covector $dx^i - f^i(t, x, u)\,dt$ at `p : ControlJet n m` as a continuous
linear functional on `ControlJet n m`. -/
def pfaffCovector (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p : ControlJet n m) : ControlJet n m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ)))) -
    f p.1 p.2.1 p.2.2 i • ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))

theorem pfaffCovector_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p : ControlJet n m) :
    pfaffCovector f i p =
      (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ)))) -
        f p.1 p.2.1 p.2.2 i • ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := by
  rfl

@[simp, grind =]
theorem pfaffCovector_apply (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p w : ControlJet n m) :
    pfaffCovector f i p w = w.2.1 i - f p.1 p.2.1 p.2.2 i * w.1 := by
  simp [pfaffCovector_def]

/-- The $i$-th Pfaffian differential $1$-form $\omega^i = dx^i - f^i(t, x, u)\,dt$ on
`ControlJet n m`. -/
def pfaffForm (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p : ControlJet n m) : ControlJet n m [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ControlJet n m) ℝ (0 : Fin 1) (pfaffCovector f i p)

theorem pfaffForm_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p : ControlJet n m) :
    pfaffForm f i p =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ControlJet n m) ℝ (0 : Fin 1)
        (pfaffCovector f i p) := by
  rfl

@[simp, grind =]
theorem pfaffForm_apply (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (i : Fin n) (p : ControlJet n m) (v : Fin 1 → ControlJet n m) :
    pfaffForm f i p v = (v 0).2.1 i - f p.1 p.2.1 p.2.2 i * (v 0).1 := by
  simp [pfaffForm_def]

/-- At every jet point `p`, the $n$ Pfaffian covectors $\omega^1_p, \dots, \omega^n_p$ are
$\mathbb{R}$-linearly independent. -/
theorem linearIndependent_pfaffCovector (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (p : ControlJet n m) :
    LinearIndependent ℝ (fun i : Fin n ↦ pfaffCovector f i p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := DFunLike.congr_fun hc ((0, Pi.single j 1, 0) : ControlJet n m)
  simpa [_root_.sum_apply, Pi.single_apply] using hj

/-- Exact annihilator duality in covector form: a tangent vector `w` lies in `controlDist f p` if
and only if it is annihilated by all $n$ Pfaffian covectors `pfaffCovector f i p`. -/
theorem mem_controlDist_iff_forall_pfaffCovector_eq_zero
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {p w : ControlJet n m} :
    w ∈ controlDist f p ↔ ∀ i : Fin n, pfaffCovector f i p w = 0 := by
  let S : Submodule ℝ (ControlJet n m) :=
    Submodule.span ℝ (Set.range (fun idx : Option (Fin m) ↦ controlFrame f idx p))
  suffices h : w ∈ S ↔ ∀ i : Fin n, pfaffCovector f i p w = 0 from h
  constructor
  · intro hw i
    induction hw using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨idx, rfl⟩
      cases idx <;> simp
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [map_smul, hu, smul_zero]
  · intro hw
    have hw_decomp :
        w = w.1 • controlFrame f none p +
          ∑ a : Fin m, w.2.2 a • controlFrame f (some a) p := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum]
      · ext i
        have hi : w.2.1 i = f p.1 p.2.1 p.2.2 i * w.1 :=
          sub_eq_zero.mp ((pfaffCovector_apply f i p w).symm.trans (hw i))
        simp [Prod.snd_sum, Prod.fst_sum, hi, mul_comm]
      · ext b
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hw_decomp]
    refine S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
    exact S.sum_mem fun a _ ↦ S.smul_mem _ (Submodule.subset_span ⟨some a, rfl⟩)

/-- Exact annihilator duality in $1$-form form: a tangent vector `w` lies in `controlDist f p` if
and only if all $n$ Pfaffian $1$-forms `pfaffForm f i p` vanish on `w`. -/
theorem mem_controlDist_iff_forall_pfaffForm_eq_zero
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {p w : ControlJet n m} :
    w ∈ controlDist f p ↔ ∀ i : Fin n, pfaffForm f i p (fun _ ↦ w) = 0 :=
  mem_controlDist_iff_forall_pfaffCovector_eq_zero.trans (forall_congr' fun i ↦ by simp)

end PfaffianForms

section Trajectories

variable {n m : ℕ}

/-- The jet-space section $t \mapsto (t, x(t), u(t))$ associated to a state curve `x` and input
curve `u`. -/
def controlSection (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : ControlJet n m :=
  (t, x t, u t)

theorem controlSection_def (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    controlSection x u t = (t, x t, u t) := by
  rfl

@[simp, grind =]
theorem controlSection_fst (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    (controlSection x u t).1 = t := by
  rfl

@[simp, grind =]
theorem controlSection_snd_fst (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    (controlSection x u t).2.1 = x t := by
  rfl

@[simp, grind =]
theorem controlSection_snd_snd (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    (controlSection x u t).2.2 = u t := by
  rfl

/-- Derivative of `controlSection x u` at `t` when `x` and `u` have derivatives `x'` and `u'`. -/
theorem hasDerivAt_controlSection {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {x' : Fin n → ℝ} {u' : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (controlSection x u) (1, x', u') t :=
  (hasDerivAt_id t).prodMk (hx.prodMk hu)

/-- A pair `(x, u)` is a trajectory of $\dot{x} = f(t, x, u)$ on `S : Set ℝ` when `x` has
derivative `f t (x t) (u t)` at every `t ∈ S`. -/
def IsControlTrajectoryOn (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (S : Set ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (f t (x t) (u t)) t

theorem isControlTrajectoryOn_def (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (S : Set ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    IsControlTrajectoryOn f S x u = ∀ t ∈ S, HasDerivAt x (f t (x t) (u t)) t := by
  rfl

theorem isControlTrajectoryOn_iff {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {S : Set ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    IsControlTrajectoryOn f S x u ↔ ∀ t ∈ S, HasDerivAt x (f t (x t) (u t)) t := by
  rfl

/-- A jet velocity `(1, x', u')` at `controlSection x u t` lies in `controlDist f` if and only if
`x' = f t (x t) (u t)`. -/
theorem mem_controlDist_iff_eq_drift {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {x' : Fin n → ℝ} {u' : Fin m → ℝ} {t : ℝ} :
    ((1, x', u') : TangentSpace 𝓘(ℝ, ControlJet n m) (controlSection x u t)) ∈
        controlDist f (controlSection x u t) ↔
      x' = f t (x t) (u t) := by
  refine (mem_controlDist_iff_forall_pfaffCovector_eq_zero
    (f := f) (p := controlSection x u t) (w := (1, x', u'))).trans ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp [sub_eq_zero]

/-- For differentiable `x` and `u` at `t`, the pullbacks of all $n$ Pfaffian $1$-forms along
`controlSection x u` vanish at `t` if and only if `x' = f t (x t) (u t)`. -/
theorem forall_pullback_pfaffForm_eq_zero_iff
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {x' : Fin n → ℝ} {u' : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hu : HasDerivAt u u' t) :
    (∀ i : Fin n,
        (pfaffForm f i (controlSection x u t)).compContinuousLinearMap
          (fderiv ℝ (controlSection x u) t) = 0) ↔
      x' = f t (x t) (u t) := by
  have hsec : fderiv ℝ (controlSection x u) t 1 = (1, x', u') := by
    simpa [HasDerivAt.hasFDerivAt] using
      congrArg (fun L : ℝ →L[ℝ] ControlJet n m ↦ L 1)
        (hasDerivAt_controlSection hx hu).hasFDerivAt.fderiv
  refine (Iff.trans ?_
    ((mem_controlDist_iff_forall_pfaffForm_eq_zero
      (f := f) (p := controlSection x u t) (w := (1, x', u'))).symm.trans
      (mem_controlDist_iff_eq_drift (u' := u'))))
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro hi
    have h1 := DFunLike.congr_fun hi (fun _ : Fin 1 ↦ (1 : ℝ))
    simpa [Function.comp_def, hsec] using h1
  · intro hi
    ext1
    simpa [Function.comp_def, hsec] using hi

/-- When `x` and `u` are differentiable at each point of `S`, `(x, u)` is a control trajectory on
`S` if and only if `controlSection x u` pulls back every Pfaffian $1$-form `pfaffForm f i` to zero
at each `t ∈ S`. -/
theorem isControlTrajectoryOn_iff_forall_pullback_pfaffForm_eq_zero
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {S : Set ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ∀ t ∈ S, DifferentiableAt ℝ x t) (hu : ∀ t ∈ S, DifferentiableAt ℝ u t) :
    IsControlTrajectoryOn f S x u ↔
      ∀ t ∈ S, ∀ i : Fin n,
        (pfaffForm f i (controlSection x u t)).compContinuousLinearMap
          (fderiv ℝ (controlSection x u) t) = 0 := by
  rw [isControlTrajectoryOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [forall_pullback_pfaffForm_eq_zero_iff (hx t ht).hasDerivAt (hu t ht).hasDerivAt]
  exact ⟨fun h ↦ h.deriv, fun h ↦ h ▸ (hx t ht).hasDerivAt⟩

/-- When `x` and `u` are differentiable at each point of `S`, `(x, u)` is a control trajectory on
`S` if and only if the velocity `deriv (controlSection x u) t` lies in `controlDist f` at each
`t ∈ S`. -/
theorem isControlTrajectoryOn_iff_forall_deriv_mem_controlDist
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {S : Set ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ∀ t ∈ S, DifferentiableAt ℝ x t) (hu : ∀ t ∈ S, DifferentiableAt ℝ u t) :
    IsControlTrajectoryOn f S x u ↔
      ∀ t ∈ S, deriv (controlSection x u) t ∈ controlDist f (controlSection x u t) := by
  rw [isControlTrajectoryOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hderiv : deriv (controlSection x u) t = (1, deriv x t, deriv u t) :=
    (hasDerivAt_controlSection (hx t ht).hasDerivAt (hu t ht).hasDerivAt).deriv
  rw [hderiv, mem_controlDist_iff_eq_drift]
  exact ⟨fun h ↦ h.deriv, fun h ↦ h ▸ (hx t ht).hasDerivAt⟩

end Trajectories

section InfinitesimalSymmetries

variable {n m : ℕ}

/-- A vector field `X` on `ControlJet n m` is an infinitesimal symmetry of the Pfaffian control
system on `U` if `X` is smooth on `U` and each Lie derivative $\mathcal{L}_X \omega^i$ is a smooth
`U`-linear combination of $\omega^1, \dots, \omega^n$. -/
def IsInfinitesimalPfaffSymmetryOn
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (U : Set (ControlJet n m)) (X : ControlJet n m → ControlJet n m) : Prop :=
  ContDiffOn ℝ ∞ X U ∧
    ∀ i : Fin n, ∃ c : Fin n → ControlJet n m → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (c j) U) ∧
        ∀ p ∈ U, TauCeti.lieDerivForm X (pfaffForm f i) p = ∑ j, c j p • pfaffForm f j p

theorem isInfinitesimalPfaffSymmetryOn_def
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (U : Set (ControlJet n m)) (X : ControlJet n m → ControlJet n m) :
    IsInfinitesimalPfaffSymmetryOn f U X =
      (ContDiffOn ℝ ∞ X U ∧
        ∀ i : Fin n, ∃ c : Fin n → ControlJet n m → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (c j) U) ∧
            ∀ p ∈ U, TauCeti.lieDerivForm X (pfaffForm f i) p = ∑ j, c j p • pfaffForm f j p) := by
  rfl

theorem isInfinitesimalPfaffSymmetryOn_iff
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (ControlJet n m)} {X : ControlJet n m → ControlJet n m} :
    IsInfinitesimalPfaffSymmetryOn f U X ↔
      ContDiffOn ℝ ∞ X U ∧
        ∀ i : Fin n, ∃ c : Fin n → ControlJet n m → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (c j) U) ∧
            ∀ p ∈ U, TauCeti.lieDerivForm X (pfaffForm f i) p = ∑ j, c j p • pfaffForm f j p := by
  rfl

private lemma differentiableAt_pfaffForm
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {i : Fin n} {p : ControlJet n m}
    (hf : DifferentiableAt ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p) :
    DifferentiableAt ℝ (pfaffForm f i) p := by
  let L₀ : ControlJet n m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))))
  let Lt : ControlJet n m →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))
  have hcov : DifferentiableAt ℝ (pfaffCovector f i) p := by
    change DifferentiableAt ℝ (fun q : ControlJet n m ↦ L₀ - f q.1 q.2.1 q.2.2 i • Lt) p
    exact (differentiableAt_const L₀).sub (hf.smul_const Lt)
  have heq : pfaffForm f i =
      (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearMap ∘
        pfaffCovector f i := by
    ext q v
    simp [pfaffForm_def]
  rw [heq]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearMap
    |>.differentiableAt.comp p hcov

/-- Explicit coordinate formula for the Lie derivative $\mathcal{L}_X \omega^i$ of the $i$-th
Pfaffian $1$-form along a differentiable vector field `X` at `p`. -/
theorem lieDerivForm_pfaffForm_apply
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {i : Fin n}
    {X : ControlJet n m → ControlJet n m} {p w : ControlJet n m}
    (hX : DifferentiableAt ℝ X p)
    (hf : DifferentiableAt ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p) :
    TauCeti.lieDerivForm X (pfaffForm f i) p (fun _ ↦ w) =
      -fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p (X p) * w.1 +
        (fderiv ℝ X p w).2.1 i - f p.1 p.2.1 p.2.2 i * (fderiv ℝ X p w).1 := by
  have hω : DifferentiableAt ℝ (pfaffForm f i) p := differentiableAt_pfaffForm hf
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hω hX, ContinuousAlternatingMap.add_apply]
  have h1 :
      ((extDeriv (pfaffForm f i) p).curryLeft (X p)) (fun _ ↦ w) =
        -fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p (X p) * w.1 +
          fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p w * (X p).1 := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_apply hω, Fin.sum_univ_two]
    have h0 :
        (fun q : ControlJet n m ↦
            pfaffForm f i q (Fin.removeNth 0 (Matrix.vecCons (X p) (fun _ ↦ w)))) =
          fun q ↦ w.2.1 i - f q.1 q.2.1 q.2.2 i * w.1 := by
      ext q
      simp
    have h1' :
        (fun q : ControlJet n m ↦
            pfaffForm f i q (Fin.removeNth 1 (Matrix.vecCons (X p) (fun _ ↦ w)))) =
          fun q ↦ (X p).2.1 i - f q.1 q.2.1 q.2.2 i * (X p).1 := by
      ext q
      simp [Fin.removeNth]
    have hd0 :
        fderiv ℝ (fun q : ControlJet n m ↦ w.2.1 i - f q.1 q.2.1 q.2.2 i * w.1) p =
          0 - w.1 • fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p :=
      ((hasFDerivAt_const (𝕜 := ℝ) (w.2.1 i) p).sub (hf.hasFDerivAt.mul_const w.1)).fderiv
    have hd1 :
        fderiv ℝ (fun q : ControlJet n m ↦ (X p).2.1 i - f q.1 q.2.1 q.2.2 i * (X p).1) p =
          0 - (X p).1 • fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p :=
      ((hasFDerivAt_const (𝕜 := ℝ) ((X p).2.1 i) p).sub (hf.hasFDerivAt.mul_const (X p).1)).fderiv
    rw [h0, h1', hd0, hd1]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.val_one, pow_one,
      neg_one_smul, Matrix.cons_val_one, _root_.sub_apply, _root_.zero_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  have h2 :
      extDeriv (fun q ↦ (pfaffForm f i q).curryLeft (X q)) p (fun _ ↦ w) =
        (fderiv ℝ X p w).2.1 i -
          (fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p w * (X p).1 +
            f p.1 p.2.1 p.2.2 i * (fderiv ℝ X p w).1) := by
    have hcur :
        (fun q : ControlJet n m ↦ (pfaffForm f i q).curryLeft (X q)) =
          fun q ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (ControlJet n m) (Fin 0)
              ((X q).2.1 i - f q.1 q.2.1 q.2.2 i * (X q).1) := by
      ext q v
      simp
    let Lx : ControlJet n m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))))
    let Lt : ControlJet n m →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))
    have hdX_x : HasFDerivAt (fun q : ControlJet n m ↦ (X q).2.1 i) (Lx.comp (fderiv ℝ X p)) p :=
      Lx.hasFDerivAt.comp p hX.hasFDerivAt
    have hdX_t : HasFDerivAt (fun q : ControlJet n m ↦ (X q).1) (Lt.comp (fderiv ℝ X p)) p :=
      Lt.hasFDerivAt.comp p hX.hasFDerivAt
    have hd_int :
        HasFDerivAt (fun q : ControlJet n m ↦ (X q).2.1 i - f q.1 q.2.1 q.2.2 i * (X q).1)
          (Lx.comp (fderiv ℝ X p) -
            (f p.1 p.2.1 p.2.2 i • Lt.comp (fderiv ℝ X p) +
              (X p).1 • fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p)) p :=
      hdX_x.sub (hf.hasFDerivAt.mul hdX_t)
    rw [hcur, extDeriv_constOfIsEmpty, hd_int.fderiv]
    simp only [ofSubsingleton_apply_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Lx, Lt]
    ring
  rw [h1, h2]
  ring

/-- Sufficient coordinate criterion for time-preserving (`(X p).1 = 0`) infinitesimal Pfaffian
symmetries on an open set `U`. -/
theorem isInfinitesimalPfaffSymmetryOn_of_coord
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (ControlJet n m)} {X : ControlJet n m → ControlJet n m}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hf : ContDiffOn ℝ ∞ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2) U)
    (hX_fst : ∀ p ∈ U, (X p).1 = 0)
    (hcoord : ∀ i : Fin n, ∃ c : Fin n → ControlJet n m → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (c j) U) ∧
        ∀ p ∈ U, ∀ w : ControlJet n m,
          (fderiv ℝ X p w).2.1 i -
              fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p (X p) * w.1 =
            ∑ j, c j p * (w.2.1 j - f p.1 p.2.1 p.2.2 j * w.1)) :
    IsInfinitesimalPfaffSymmetryOn f U X := by
  refine ⟨hX, fun i ↦ ?_⟩
  obtain ⟨c, hc_smooth, hc_eq⟩ := hcoord i
  refine ⟨c, hc_smooth, fun p hp ↦ ?_⟩
  have hXp : DifferentiableAt ℝ X p :=
    (hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hfi : DifferentiableAt ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p := by
    have hfp : DifferentiableAt ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2) p :=
      (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (ContinuousLinearMap.proj i).differentiableAt.comp p hfp
  have hfderiv_fst : ∀ w : ControlJet n m, (fderiv ℝ X p w).1 = 0 := by
    intro w
    let Lt : ControlJet n m →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin m → ℝ))
    have hev : (fun q : ControlJet n m ↦ (X q).1) =ᶠ[𝓝 p] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, fun q hq ↦ hX_fst q hq⟩
    have hd1 : HasFDerivAt (fun q : ControlJet n m ↦ (X q).1) (Lt.comp (fderiv ℝ X p)) p :=
      Lt.hasFDerivAt.comp p hXp.hasFDerivAt
    have hd0 : HasFDerivAt (fun q : ControlJet n m ↦ (X q).1) 0 p :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq hev
    exact DFunLike.congr_fun (hd1.unique hd0) w
  ext v
  have hv : v = fun _ ↦ v 0 := funext fun k ↦ congrArg v (Subsingleton.elim k 0)
  rw [hv, lieDerivForm_pfaffForm_apply hXp hfi, hfderiv_fst (v 0), mul_zero, sub_zero]
  have hlin :
      -fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p (X p) * (v 0).1 +
          (fderiv ℝ X p (v 0)).2.1 i =
        (fderiv ℝ X p (v 0)).2.1 i -
          fderiv ℝ (fun q : ControlJet n m ↦ f q.1 q.2.1 q.2.2 i) p (X p) * (v 0).1 := by
    ring
  rw [hlin, hc_eq p hp (v 0)]
  simp [ContinuousAlternatingMap.sum_apply]

/-- Restriction of an infinitesimal Pfaffian symmetry to a subset. -/
theorem IsInfinitesimalPfaffSymmetryOn.mono
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {U U' : Set (ControlJet n m)} {X : ControlJet n m → ControlJet n m}
    (hX : IsInfinitesimalPfaffSymmetryOn f U X) (hU : U' ⊆ U) :
    IsInfinitesimalPfaffSymmetryOn f U' X := by
  refine ⟨hX.1.mono hU, fun i ↦ ?_⟩
  obtain ⟨c, hc_smooth, hc_eq⟩ := hX.2 i
  exact ⟨c, fun j ↦ (hc_smooth j).mono hU, fun p hp ↦ hc_eq p (hU hp)⟩

/-- The zero vector field is an infinitesimal Pfaffian symmetry on every set `U`. -/
@[simp]
theorem isInfinitesimalPfaffSymmetryOn_zero
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (U : Set (ControlJet n m)) :
    IsInfinitesimalPfaffSymmetryOn f U 0 := by
  refine ⟨contDiffOn_const, fun i ↦ ⟨0, fun _ ↦ contDiffOn_const, fun p _ ↦ ?_⟩⟩
  rw [TauCeti.lieDerivForm_def]
  simp

/-- Sum of two infinitesimal Pfaffian symmetries on an open set `U`. -/
theorem IsInfinitesimalPfaffSymmetryOn.add
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (ControlJet n m)} {X Y : ControlJet n m → ControlJet n m}
    (hX : IsInfinitesimalPfaffSymmetryOn f U X)
    (hY : IsInfinitesimalPfaffSymmetryOn f U Y) (hU : IsOpen U) :
    IsInfinitesimalPfaffSymmetryOn f U (X + Y) := by
  refine ⟨hX.1.add hY.1, fun i ↦ ?_⟩
  obtain ⟨cX, hcX_smooth, hcX_eq⟩ := hX.2 i
  obtain ⟨cY, hcY_smooth, hcY_eq⟩ := hY.2 i
  refine ⟨fun j ↦ cX j + cY j, fun j ↦ (hcX_smooth j).add (hcY_smooth j), fun p hp ↦ ?_⟩
  have hXp : DifferentiableAt ℝ X p :=
    (hX.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hYp : DifferentiableAt ℝ Y p :=
    (hY.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  rw [TauCeti.lieDerivForm_add_left _ hXp hYp, hcX_eq p hp, hcY_eq p hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [add_smul]

/-- Constant scalar multiple of an infinitesimal Pfaffian symmetry on `U`. -/
theorem IsInfinitesimalPfaffSymmetryOn.const_smul
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (ControlJet n m)} {X : ControlJet n m → ControlJet n m}
    (hX : IsInfinitesimalPfaffSymmetryOn f U X) (r : ℝ) :
    IsInfinitesimalPfaffSymmetryOn f U (r • X) := by
  refine ⟨hX.1.const_smul r, fun i ↦ ?_⟩
  obtain ⟨c, hc_smooth, hc_eq⟩ := hX.2 i
  refine ⟨fun j ↦ r • c j, fun j ↦ (hc_smooth j).const_smul r, fun p hp ↦ ?_⟩
  have hsmul :
      TauCeti.lieDerivForm (r • X) (pfaffForm f i) p =
        r • TauCeti.lieDerivForm X (pfaffForm f i) p := by
    rw [TauCeti.lieDerivForm_def, TauCeti.lieDerivForm_def, fderiv_const_smul_field]
    simp [smul_add]
  rw [hsmul, hc_eq p hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_smul]

/-- Positive benchmark on $\dot{x} = u$ ($n = 1, m = 1$): the constant state translation field
$\partial_x$ (`fun _ ↦ (0, fun _ ↦ 1, 0)`) is an infinitesimal Pfaffian symmetry on `Set.univ`. -/
theorem isInfinitesimalPfaffSymmetryOn_stateTranslation :
    IsInfinitesimalPfaffSymmetryOn (fun _ _ u ↦ u) Set.univ
      (fun _ : ControlJet 1 1 ↦ (0, fun _ ↦ 1, 0)) := by
  refine isInfinitesimalPfaffSymmetryOn_of_coord isOpen_univ contDiffOn_const
    (contDiff_snd.comp contDiff_snd).contDiffOn (fun _ _ ↦ rfl) fun i ↦ ?_
  refine ⟨0, fun _ ↦ contDiffOn_const, fun p _ w ↦ ?_⟩
  let Lu : ControlJet 1 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
  have hfu : fderiv ℝ (fun q : ControlJet 1 1 ↦ q.2.2 i) p = Lu := Lu.hasFDerivAt.fderiv
  rw [hfu]
  simp [Lu]

/-- Negative benchmark on $\dot{x} = u$ ($n = 1, m = 1$): the unscaled state dilation field
$x\,\partial_x$ (`fun p ↦ (0, p.2.1, 0)`), without matching input scaling $u\,\partial_u$, is not
an infinitesimal Pfaffian symmetry on `Set.univ`. -/
theorem not_isInfinitesimalPfaffSymmetryOn_unscaledStateDilation :
    ¬ IsInfinitesimalPfaffSymmetryOn (fun _ _ u ↦ u) Set.univ
      (fun p : ControlJet 1 1 ↦ (0, p.2.1, 0)) := by
  intro h
  obtain ⟨c, -, hc_eq⟩ := h.2 0
  let p₀ : ControlJet 1 1 := (0, 0, fun _ ↦ 1)
  let w₀ : ControlJet 1 1 := (1, fun _ ↦ 1, 0)
  let LX : ControlJet 1 1 →L[ℝ] ControlJet 1 1 :=
    (0 : ControlJet 1 1 →L[ℝ] ℝ).prod
      (((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)))).prod
        (0 : ControlJet 1 1 →L[ℝ] Fin 1 → ℝ))
  let Lu : ControlJet 1 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
  have hX_eq : (fun p : ControlJet 1 1 ↦ (0, p.2.1, 0)) = LX := by
    ext p <;> rfl
  have hf_eq : (fun q : ControlJet 1 1 ↦ q.2.2 0) = Lu := by
    ext q
    rfl
  have heval := DFunLike.congr_fun (hc_eq p₀ (mem_univ p₀)) (fun _ ↦ w₀)
  rw [lieDerivForm_pfaffForm_apply (hX_eq ▸ LX.differentiableAt) (hf_eq ▸ Lu.differentiableAt),
    hX_eq, hf_eq, LX.fderiv, Lu.fderiv] at heval
  simp [p₀, w₀, LX, Lu] at heval

end InfinitesimalSymmetries

end PaperLib.Manifold
