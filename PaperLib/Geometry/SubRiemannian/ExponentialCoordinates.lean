/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.IteratedBracket
public import TauCeti.Geometry.Manifold.Flow.Basic

import PaperLib.Geometry.Manifold.AnalyticFlow
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Second-Type Ordered Flow Maps and Exponential Coordinates

This module constructs second-type ordered flow maps (exponential coordinates of the second type)
associated to finite tuples of real-analytic (`C^ω`) vector fields on Hausdorff boundaryless
finite-dimensional real-analytic manifolds (`namespace Manifold`), proves their local `C^ω`
diffeomorphism and coordinate-subspace frame-straightening properties, and provides a 3D Heisenberg
model witnessing adapted commutator bases and sharpness of the coordinate-subspace condition.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Manifold.openCube`: the open coordinate cube `(-δ, δ)^n` in `Fin n → ℝ`.
* `Manifold.secondTypeExpTail`: backward partial composition of maximal flows
  `Φ_{x m}^{X m} (⋯ (Φ_{x (n-1)}^{X (n-1)} p) ⋯)`.
* `Manifold.secondTypeExpMap`: the second-type ordered flow map centered at `p`.
* `Manifold.heisenbergHorizontal`, `Manifold.heisenbergWords`: the horizontal vector fields
  `X₀ = ∂₀`, `X₁ = ∂₁ + x₀ ∂₂` and adapted commutator words of weights `(1, 1, 2)` on `Fin 3 → ℝ`.

## Main results

* `Manifold.secondTypeExpMap_add_single`: coordinate-subspace flow-addition law on
  `{x | ∀ j < m, x j = 0}`.
* `Manifold.exists_contMDiffOn_omega_secondTypeExpMap`: joint `C^ω` regularity of
  `Manifold.secondTypeExpMap` on a small open coordinate cube and its differential at the origin.
* `Manifold.exists_secondTypeExpCoords`: local `C^ω` partial diffeomorphism straightening each frame
  field `X m` to `∂_m` along `{x | ∀ j < m, x j = 0}`.
* `Manifold.iteratedBracket_heisenbergHorizontal_zero_one`,
  `Manifold.contMDiff_omega_heisenbergHorizontal`: commutator identity `[X₀, X₁] = ∂₂` and `C^ω`
  regularity of the 3D Heisenberg horizontal fields.

## References

* A. Nagel, E. M. Stein, and S. Wainger, *Balls and metrics defined by vector fields I: Basic
  properties*, Acta Math. **155** (1985), 103–147. `doi:10.1007/BF02392539`
* A. Bellaïche, *The tangent space in sub-Riemannian geometry*, in *Sub-Riemannian Geometry*,
  Progr. Math. **144**, Birkhäuser, Basel, 1996, 1–78. `doi:10.1007/978-3-0348-9210-0_1`
* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Math. Notes **28**,
  Princeton Univ. Press, Princeton, NJ, 1982. `doi:10.1515/9780691222455`
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Grad. Texts in Math.
  **102**, Springer, New York, 1984. `doi:10.1007/978-1-4612-1126-6`

## Tags

sub-Riemannian geometry, exponential coordinates of the second type, ordered flow map,
real-analytic manifold, Heisenberg group
-/

public section

open Filter Function Set
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Manifold

/-! ### 1. Second-Type Ordered Flow Map and Real-Analytic Exponential Coordinates -/

section SecondTypeExp

/-- The open coordinate cube `(-δ, δ)^n` in `Fin n → ℝ`. -/
def openCube {n : ℕ} (δ : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, |x i| < δ}

/-- Definitional expansion of `Manifold.openCube`. -/
theorem openCube_def {n : ℕ} (δ : ℝ) :
    openCube (n := n) δ = {x : Fin n → ℝ | ∀ i : Fin n, |x i| < δ} := by rfl

/-- Coordinatewise characterization of membership in `Manifold.openCube`. -/
@[simp, grind =]
theorem mem_openCube {n : ℕ} {δ : ℝ} {x : Fin n → ℝ} :
    x ∈ openCube δ ↔ ∀ i : Fin n, |x i| < δ := by rfl

/-- For `δ > 0`, `openCube δ` coincides with the `L∞` open ball `Metric.ball 0 δ` in `Fin n → ℝ`. -/
theorem openCube_eq_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    openCube (n := n) δ = Metric.ball (0 : Fin n → ℝ) δ := by
  ext x
  simp only [mem_openCube, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ, Real.norm_eq_abs]

/-- Every coordinate cube `openCube δ` is open in `Fin n → ℝ`. -/
theorem isOpen_openCube {n : ℕ} (δ : ℝ) : IsOpen (openCube (n := n) δ) := by
  have hsub : openCube (n := n) δ = ⋂ i : Fin n, {x : Fin n → ℝ | |x i| < δ} := by
    ext x
    simp only [mem_openCube, mem_iInter, mem_ofPred_eq]
  rw [hsub]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

/-- The origin belongs to `openCube δ` whenever `δ > 0`. -/
theorem zero_mem_openCube {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (0 : Fin n → ℝ) ∈ openCube δ := fun _ ↦ by simpa using hδ

/-- `openCube` is monotone in its radius. -/
theorem openCube_mono {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    openCube (n := n) δ₁ ⊆ openCube δ₂ :=
  fun _ hx i ↦ lt_of_lt_of_le (hx i) h

/-- For `δ > 0`, `openCube δ` is a neighborhood of `0` in `Fin n → ℝ`. -/
theorem openCube_mem_nhds {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    openCube (n := n) δ ∈ 𝓝 (0 : Fin n → ℝ) :=
  (isOpen_openCube δ).mem_nhds (zero_mem_openCube hδ)

/-- Every neighborhood of `0` in `Fin n → ℝ` contains an open cube `openCube δ` with `δ > 0`. -/
theorem exists_openCube_subset_of_mem_nhds {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : U ∈ 𝓝 (0 : Fin n → ℝ)) :
    ∃ δ > 0, openCube δ ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨δ, hδ, (openCube_eq_ball hδ).symm ▸ hball⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ExpMapAlgebra

variable (I : ModelWithCorners ℝ E H) {n : ℕ}
  (X : Fin n → (x : M) → TangentSpace I x) (p : M)

/-- Backward partial composition of maximal flows:
`secondTypeExpTail I X p m x = Φ_{x m}^{X m} (⋯ (Φ_{x (n-1)}^{X (n-1)} p) ⋯)` for `m < n`,
and `p` for `m ≥ n`. -/
def secondTypeExpTail (m : ℕ) (x : Fin n → ℝ) : M :=
  if hm : m < n then
    TauCeti.flowOf (X ⟨m, hm⟩) (x ⟨m, hm⟩) (secondTypeExpTail (m + 1) x)
  else
    p
termination_by n - m

/-- Beyond index `n`, `secondTypeExpTail` returns the base point `p`. -/
@[simp]
theorem secondTypeExpTail_of_ge {m : ℕ} (hm : n ≤ m) (x : Fin n → ℝ) :
    secondTypeExpTail I X p m x = p := by
  rw [secondTypeExpTail]
  split_ifs
  · omega
  · rfl

/-- At `m = n`, `secondTypeExpTail` returns the base point `p`. -/
theorem secondTypeExpTail_self (x : Fin n → ℝ) : secondTypeExpTail I X p n x = p :=
  secondTypeExpTail_of_ge I X p le_rfl x

/-- Unfolding one flow step of `secondTypeExpTail` when `m < n`. -/
theorem secondTypeExpTail_of_lt {m : ℕ} (hm : m < n) (x : Fin n → ℝ) :
    secondTypeExpTail I X p m x =
      TauCeti.flowOf (X ⟨m, hm⟩) (x ⟨m, hm⟩) (secondTypeExpTail I X p (m + 1) x) := by
  rw [secondTypeExpTail]; split_ifs; rfl

/-- Unfolding one flow step of `secondTypeExpTail` at a `Fin n` index. -/
theorem secondTypeExpTail_fin (i : Fin n) (x : Fin n → ℝ) :
    secondTypeExpTail I X p i.val x =
      TauCeti.flowOf (X i) (x i) (secondTypeExpTail I X p (i.val + 1) x) :=
  secondTypeExpTail_of_lt I X p i.isLt x

/-- `secondTypeExpTail I X p m x` depends only on coordinates `j` with `m ≤ j.val`. -/
theorem secondTypeExpTail_congr {m : ℕ} {x y : Fin n → ℝ}
    (hxy : ∀ j : Fin n, m ≤ j.val → x j = y j) :
    secondTypeExpTail I X p m x = secondTypeExpTail I X p m y := by
  suffices ∀ d m, n - m = d → (∀ j : Fin n, m ≤ j.val → x j = y j) →
      secondTypeExpTail I X p m x = secondTypeExpTail I X p m y from this (n - m) m rfl hxy
  intro d; induction d with
  | zero => intro m hm _; rw [secondTypeExpTail_of_ge I X p (by omega),
      secondTypeExpTail_of_ge I X p (by omega)]
  | succ d ih =>
    intro m hm hxy'; have hlt : m < n := by omega
    rw [secondTypeExpTail_of_lt I X p hlt, secondTypeExpTail_of_lt I X p hlt, hxy' ⟨m, hlt⟩ le_rfl,
      ih (m + 1) (by omega) fun j hj ↦ hxy' j (Nat.le_of_succ_le hj)]

private theorem secondTypeExpTail_eq_of_eq_zero_between {m k : ℕ} {x : Fin n → ℝ} (hmk : m ≤ k)
    (hx : ∀ j : Fin n, m ≤ j.val → j.val < k → x j = 0) :
    secondTypeExpTail I X p m x = secondTypeExpTail I X p k x := by
  suffices ∀ d m, k - m = d → m ≤ k → (∀ j : Fin n, m ≤ j.val → j.val < k → x j = 0) →
      secondTypeExpTail I X p m x = secondTypeExpTail I X p k x from this (k - m) m rfl hmk hx
  intro d; induction d with
  | zero =>
    intro m hkm hle _
    have hmk' : m = k := by omega
    subst hmk'
    rfl
  | succ d ih =>
    intro m hkm hle hx'
    by_cases hlt : m < n
    · have hmk' : (⟨m, hlt⟩ : Fin n).val < k := by dsimp only; omega
      rw [secondTypeExpTail_of_lt I X p hlt, hx' ⟨m, hlt⟩ le_rfl hmk', TauCeti.flowOf_zero]
      exact ih (m + 1) (by omega) (by omega) fun j hj1 hj2 ↦ hx' j (Nat.le_of_succ_le hj1) hj2
    · rw [secondTypeExpTail_of_ge I X p (not_lt.mp hlt),
        secondTypeExpTail_of_ge I X p ((not_lt.mp hlt).trans hle)]

/-- At `x = 0`, every tail of `secondTypeExpTail` equals the base point `p`. -/
@[simp]
theorem secondTypeExpTail_zero (m : ℕ) : secondTypeExpTail I X p m 0 = p := by
  by_cases hm : m ≤ n
  · rw [secondTypeExpTail_eq_of_eq_zero_between I X p (x := 0) hm (fun _ _ _ ↦ Pi.zero_apply _),
      secondTypeExpTail_self]
  · exact secondTypeExpTail_of_ge I X p (le_of_not_ge hm) 0

/-- The second-type ordered flow map centered at `p`:
`secondTypeExpMap I X p x = Φ_{x 0}^{X 0} (Φ_{x 1}^{X 1} (⋯ (Φ_{x (n-1)}^{X (n-1)} p) ⋯))`. -/
def secondTypeExpMap (x : Fin n → ℝ) : M :=
  secondTypeExpTail I X p 0 x

/-- Definitional expansion of `Manifold.secondTypeExpMap`. -/
theorem secondTypeExpMap_def (x : Fin n → ℝ) :
    secondTypeExpMap I X p x = secondTypeExpTail I X p 0 x := by rfl

/-- If the first `m` coordinates of `x` vanish, `secondTypeExpMap` equals the `m`-th tail. -/
theorem secondTypeExpMap_eq_tail_of_eq_zero_lt {m : Fin n} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, j < m → x j = 0) :
    secondTypeExpMap I X p x = secondTypeExpTail I X p m.val x :=
  secondTypeExpTail_eq_of_eq_zero_between I X p (Nat.zero_le _) fun j _ hj ↦ hx j hj

/-- At `0`, the second-type ordered flow map evaluates to the base point `p`. -/
@[simp]
theorem secondTypeExpMap_zero : secondTypeExpMap I X p 0 = p :=
  secondTypeExpTail_zero I X p 0

/-- Along the `i`-th coordinate axis, `secondTypeExpMap` reduces to `TauCeti.flowOf (X i) t p`. -/
@[simp]
theorem secondTypeExpMap_single (i : Fin n) (t : ℝ) :
    secondTypeExpMap I X p (Pi.single i t) = TauCeti.flowOf (X i) t p := by
  have hlt : ∀ j : Fin n, j < i → (Pi.single i t : Fin n → ℝ) j = 0 :=
    fun j hj ↦ by simp [Pi.single_eq_of_ne (ne_of_lt hj)]
  rw [secondTypeExpMap_eq_tail_of_eq_zero_lt I X p hlt, secondTypeExpTail_fin, Pi.single_eq_same,
    secondTypeExpTail_eq_of_eq_zero_between I X p i.isLt
      (fun j hj _ ↦ by simp [Pi.single_eq_of_ne (show j ≠ i by intro h; subst h; omega)]),
    secondTypeExpTail_self]

end ExpMapAlgebra

/-- **Coordinate-subspace flow law.** On the coordinate subspace `{x | ∀ j < m, x j = 0}`, adding
`Pi.single m t` advances `secondTypeExpMap I X p x` along the flow of `X m` for time `t`, provided
both flow steps lie in `TauCeti.flowDomain (X m)`. -/
theorem secondTypeExpMap_add_single {I : ModelWithCorners ℝ E H}
    [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
    {n : ℕ} {X : Fin n → (x : M) → TangentSpace I x} {m : Fin n}
    (hXm : CMDiff 1 (fun y ↦ (⟨y, X m y⟩ : TangentBundle I M)))
    (p : M) {x : Fin n → ℝ} {t : ℝ}
    (hx0 : ∀ j : Fin n, j < m → x j = 0)
    (hxm : (x m, secondTypeExpTail I X p (m.val + 1) x) ∈ TauCeti.flowDomain (X m))
    (ht : (t, secondTypeExpMap I X p x) ∈ TauCeti.flowDomain (X m)) :
    secondTypeExpMap I X p (x + Pi.single m t) =
      TauCeti.flowOf (X m) t (secondTypeExpMap I X p x) := by
  have hx0' : ∀ j : Fin n, j < m → (x + Pi.single m t : Fin n → ℝ) j = 0 := fun j hj ↦ by
    simp [hx0 j hj, Pi.single_eq_of_ne (ne_of_lt hj)]
  have hEx : secondTypeExpMap I X p x =
      TauCeti.flowOf (X m) (x m) (secondTypeExpTail I X p (m.val + 1) x) := by
    rw [secondTypeExpMap_eq_tail_of_eq_zero_lt I X p hx0, secondTypeExpTail_fin]
  have htail : secondTypeExpTail I X p (m.val + 1) (x + Pi.single m t) =
      secondTypeExpTail I X p (m.val + 1) x :=
    secondTypeExpTail_congr I X p fun j hj ↦ by
      simp [Pi.single_eq_of_ne (show j ≠ m by intro h; subst h; omega)]
  rw [secondTypeExpMap_eq_tail_of_eq_zero_lt I X p hx0', secondTypeExpTail_fin, htail,
    Pi.add_apply, Pi.single_eq_same, hEx]
  exact (TauCeti.flowOf_add hXm hxm (hEx ▸ ht)).2.symm

private theorem exists_contMDiffOn_omega_secondTypeExpTail
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [T2Space M] [BoundarylessManifold I M] [IsManifold I ω M] {n : ℕ}
    {X : Fin n → (x : M) → TangentSpace I x}
    (hX : ∀ i : Fin n, CMDiff ω (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M)))
    (p : M) (m : ℕ) (hm : m ≤ n) :
    ∃ δ > 0,
      (∀ x ∈ openCube δ, ∀ i : Fin n, m ≤ i.val →
        (x i, secondTypeExpTail I X p (i.val + 1) x) ∈ TauCeti.flowDomain (X i)) ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ω (secondTypeExpTail I X p m) (openCube δ) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  suffices ∀ d m, n - m = d → m ≤ n →
      ∃ δ > 0,
        (∀ x ∈ openCube δ, ∀ i : Fin n, m ≤ i.val →
          (x i, secondTypeExpTail I X p (i.val + 1) x) ∈ TauCeti.flowDomain (X i)) ∧
        ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ω (secondTypeExpTail I X p m) (openCube δ) from
    this (n - m) m rfl hm
  intro d; induction d with
  | zero =>
    intro m hnm _
    refine ⟨1, zero_lt_one, fun _ _ i hi ↦ absurd (show n ≤ i.val by omega) (not_le.mpr i.isLt),
      ?_⟩
    rw [show secondTypeExpTail I X p m = fun _ ↦ p from
      funext (secondTypeExpTail_of_ge I X p (by omega))]
    exact contMDiffOn_const
  | succ d ih =>
    intro m hnm _; have hlt : m < n := by omega
    let j : Fin n := ⟨m, hlt⟩
    obtain ⟨δ₁, hδ₁, hdom₁, hreg₁⟩ := ih (m + 1) (by omega) hlt
    have hX1 : CMDiff 1 (fun y ↦ (⟨y, X j y⟩ : TangentBundle I M)) := (hX j).of_le (by simp)
    have hcont : ContinuousAt (fun x : Fin n → ℝ ↦ (x j, secondTypeExpTail I X p (m + 1) x)) 0 :=
      (continuous_apply j).continuousAt.prodMk
        (hreg₁.continuousOn.continuousAt (openCube_mem_nhds hδ₁))
    have hmem0 : ((0 : Fin n → ℝ) j, secondTypeExpTail I X p (m + 1) 0) ∈
        TauCeti.flowDomain (X j) := by
      simpa only [Pi.zero_apply, secondTypeExpTail_zero] using TauCeti.mem_flowDomain_zero hX1 p
    obtain ⟨δ, hδ, hsub⟩ := exists_openCube_subset_of_mem_nhds <| Filter.inter_mem
      (openCube_mem_nhds hδ₁) (hcont.preimage_mem_nhds ((TauCeti.isOpen_flowDomain hX1).mem_nhds
        hmem0))
    refine ⟨δ, hδ, fun x hx i hi ↦ ?_, fun x hx ↦ ?_⟩
    · rcases eq_or_lt_of_le hi with heq | hgt
      · have hij : i = j := Fin.ext heq.symm; subst hij; exact (hsub hx).2
      · exact hdom₁ x (hsub hx).1 i hgt
    · rw [show secondTypeExpTail I X p m =
          fun y ↦ TauCeti.flowOf (X j) (y j) (secondTypeExpTail I X p (m + 1) y) from
        funext (secondTypeExpTail_of_lt I X p hlt)]
      exact (TauCeti.contMDiffAt_omega_flowOf_comp (hX j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          j).contDiff.contMDiff.contMDiffAt
        (hreg₁.contMDiffAt ((isOpen_openCube δ₁).mem_nhds (hsub hx).1))
        (hsub hx).2).contMDiffWithinAt

private theorem add_single_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (m : Fin n) :
    (fun t : ℝ ↦ x + Pi.single m t) = fun t : ℝ ↦ x + t • Pi.single m (1 : ℝ) := by
  ext t j
  by_cases hjm : j = m
  · subst hjm; simp
  · simp [Pi.single_eq_of_ne hjm]

private theorem mfderiv_add_single_of_eventuallyEq_flowOf
    [CompleteSpace E] {I : ModelWithCorners ℝ E H}
    [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
    {n : ℕ} {f : (Fin n → ℝ) → M} {v : (y : M) → TangentSpace I y}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {x : Fin n → ℝ} {m : Fin n}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I f x)
    (hev : (fun t : ℝ ↦ f (x + Pi.single m t)) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ TauCeti.flowOf v t (f x))) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) I f x (Pi.single m 1) = v (f x) := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ x + Pi.single m t
  have hd : HasDerivAt γ (Pi.single m (1 : ℝ)) 0 := by
    rw [show γ = fun t : ℝ ↦ x + t • Pi.single m (1 : ℝ) from add_single_eq_add_smul x m]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single m (1 : ℝ))).const_add x
  have hγderiv :
      mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin n → ℝ) γ 0 (1 : ℝ) = (Pi.single m (1 : ℝ) : Fin n → ℝ) := by
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    change (1 : ℝ) • (Pi.single m (1 : ℝ) : Fin n → ℝ) = Pi.single m 1
    exact one_smul ℝ _
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := I)
    (0 : ℝ) hf hd.differentiableAt.mdifferentiableAt (by simp [γ]) (1 : ℝ)
  rw [hγderiv] at hcomp
  have hhev : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ TauCeti.flowOf v t (f x)) := hev
  rw [hhev.mfderiv_eq] at hcomp
  have hvel : @Eq E (mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ TauCeti.flowOf v t (f x)) 0 (1 : ℝ)) (v (f x)) :=
    (TauCeti.mfderiv_flowOf_trajectory_zero_apply hv (f x) 1).trans (one_smul ℝ (v (f x)))
  exact hcomp.symm.trans hvel

/-- **Real-analyticity and differential at `0` of the second-type ordered flow map.**
For `C^ω` vector fields `X : Fin n → ...` on a Hausdorff boundaryless finite-dimensional `C^ω`
manifold `M`, there exists `δ > 0` such that on `openCube δ` every intermediate flow step lies in
its maximal flow domain, `secondTypeExpMap I X p` is `C^ω`, and its differential at `0` maps
`Pi.single i 1` to `X i p`. -/
theorem exists_contMDiffOn_omega_secondTypeExpMap
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [T2Space M] [BoundarylessManifold I M] [IsManifold I ω M] {n : ℕ}
    {X : Fin n → (x : M) → TangentSpace I x}
    (hX : ∀ i : Fin n, CMDiff ω (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M))) (p : M) :
    ∃ δ > 0,
      (∀ x ∈ openCube δ, ∀ i : Fin n,
        (x i, secondTypeExpTail I X p (i.val + 1) x) ∈ TauCeti.flowDomain (X i)) ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ω (secondTypeExpMap I X p) (openCube δ) ∧
      ∀ i : Fin n,
        mfderiv 𝓘(ℝ, Fin n → ℝ) I (secondTypeExpMap I X p) 0 (Pi.single i 1) = X i p := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  obtain ⟨δ, hδ, hdom, hreg⟩ :=
    exists_contMDiffOn_omega_secondTypeExpTail hX p 0 (Nat.zero_le n)
  refine ⟨δ, hδ, fun x hx i ↦ hdom x hx i (Nat.zero_le _), hreg, fun i ↦ ?_⟩
  have h := mfderiv_add_single_of_eventuallyEq_flowOf
    (f := secondTypeExpMap I X p) (x := 0) (m := i) ((hX i).of_le (by simp))
    ((hreg.contMDiffAt (openCube_mem_nhds hδ)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun t ↦ by
      simp only [zero_add, secondTypeExpMap_single, secondTypeExpMap_zero])
  exact h.trans (congrArg (fun q : M ↦ (X i q : E)) (secondTypeExpMap_zero I X p))

/-- **Second-type real-analytic exponential coordinates and coordinate-subspace straightening.**
If `X : Fin n → ...` are `C^ω` vector fields on a Hausdorff boundaryless `n`-dimensional `C^ω`
manifold `M` forming a linearly independent family at `p`, then on a sufficiently small open cube
`openCube δ` (`δ > 0`), `secondTypeExpMap I X p` restricts to a `C^ω` partial diffeomorphism `Φ`
with `Φ.source = openCube δ`, `Φ 0 = p`, and for every `m : Fin n` and every `x ∈ Φ.source` with
`∀ j < m, x j = 0`, the pullback of `X m` under `Φ` equals the coordinate vector `Pi.single m 1`. -/
theorem exists_secondTypeExpCoords
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [T2Space M] [BoundarylessManifold I M] [IsManifold I ω M] {n : ℕ}
    {X : Fin n → (x : M) → TangentSpace I x}
    (hX : ∀ i : Fin n, CMDiff ω (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M))) {p : M}
    (hlin : LinearIndependent ℝ (fun i : Fin n ↦ X i p))
    (hdim : Module.finrank ℝ E = n) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) I (Fin n → ℝ) M ω),
      Φ.source = openCube δ ∧
      (∀ x ∈ Φ.source, Φ x = secondTypeExpMap I X p x) ∧
      ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ Φ.source → (∀ j : Fin n, j < m → x j = 0) →
        VectorField.mpullbackWithin 𝓘(ℝ, Fin n → ℝ) I Φ (X m) Φ.source x = Pi.single m 1 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  -- Step 1: obtain joint `C^ω` regularity and verify injectivity of the differential at `0`.
  obtain ⟨δ₀, hδ₀, hdom₀, hE₀, hdE₀⟩ := exists_contMDiffOn_omega_secondTypeExpMap hX p
  have hinj : Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) I (secondTypeExpMap I X p) 0) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let v' : Fin n → ℝ := v
    let ei : Fin n → TangentSpace 𝓘(ℝ, Fin n → ℝ) (0 : Fin n → ℝ) :=
      fun i ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ)
    have hv_sum : v = ∑ i : Fin n, v' i • ei i := by
      change v' = ∑ i : Fin n, v' i • (Pi.single i (1 : ℝ) : Fin n → ℝ)
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum_zero : ∑ i : Fin n, v' i • X i p = 0 := by
      rw [hv_sum, map_sum] at hv
      simp only [map_smul] at hv
      simp only [ei, hdE₀] at hv
      rw [secondTypeExpMap_zero] at hv
      exact hv
    change v' = 0; ext i; exact Fintype.linearIndependent_iff.mp hlin v' hsum_zero i
  -- Step 2: apply the `C^ω` inverse function theorem and restrict to a smaller `openCube δ`.
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) I ω (secondTypeExpMap I X p) 0 :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hE₀ (isOpen_openCube δ₀)
      (zero_mem_openCube hδ₀) BoundarylessManifold.isInteriorPoint (by simp) hinj
      (by rw [Module.finrank_fin_fun, hdim])
  let Φ₀ := hloc.localInverse.symm
  have hEqΦ₀ : EqOn (secondTypeExpMap I X p) Φ₀ Φ₀.source := fun x hx ↦ by
    have hright := hloc.localInverse_right_inv (Φ₀.map_source hx)
    have hinv_eq : hloc.localInverse (Φ₀ x) = x := hloc.localInverse.right_inv hx
    rwa [hinv_eq] at hright
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_openCube_subset_of_mem_nhds <|
    Filter.inter_mem (Φ₀.open_source.mem_nhds hloc.localInverse_mem_target) (openCube_mem_nhds hδ₀)
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) I (Fin n → ℝ) M ω :=
    Φ₀.restrOpen (openCube δ) (isOpen_openCube δ)
  have hsrc : Φ.source = openCube δ := by
    simp only [Φ, PartialDiffeomorph.restrOpen_source]
    exact inter_eq_right.mpr (hδ_sub.trans inter_subset_left)
  have hΦeq : ∀ x ∈ Φ.source, Φ x = secondTypeExpMap I X p x := fun x hx ↦
    (congrFun (Φ₀.coe_restrOpen (isOpen_openCube δ)) x).trans
      (hEqΦ₀ (hδ_sub (hsrc ▸ hx)).1).symm
  -- Step 3: straighten `X m` along `{x ∈ openCube δ | ∀ j < m, x j = 0}` via flow addition.
  refine ⟨δ, hδ, Φ, hsrc, hΦeq, fun m x hx hx0 ↦ ?_⟩
  have hx_cube : x ∈ openCube δ := hsrc ▸ hx
  have hXm1 : CMDiff 1 (fun y ↦ (⟨y, X m y⟩ : TangentBundle I M)) := (hX m).of_le (by simp)
  have hinv : (mfderiv 𝓘(ℝ, Fin n → ℝ) I Φ x).IsInvertible :=
    (TauCeti.isLocalDiffeomorphAt_of_eqOn hx (eqOn_refl _ _)).isInvertible_mfderiv (by simp)
  rw [VectorField.mpullbackWithin_apply, Φ.mfderivWithin_source hx]
  let em : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := (Pi.single m (1 : ℝ) : Fin n → ℝ)
  change (mfderiv 𝓘(ℝ, Fin n → ℝ) I Φ x).inverse (X m (Φ x)) = em
  rw [hinv.inverse_apply_eq]
  have hγ_cont : ContinuousAt (fun t : ℝ ↦ x + Pi.single m t) 0 := by
    rw [add_single_eq_add_smul]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), x + Pi.single m t ∈ openCube δ :=
    hγ_cont.preimage_mem_nhds
      (by simpa only [Pi.single_zero, add_zero] using (isOpen_openCube δ).mem_nhds hx_cube)
  have ht_dom : ∀ᶠ t in 𝓝 (0 : ℝ), (t, secondTypeExpMap I X p x) ∈ TauCeti.flowDomain (X m) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((TauCeti.isOpen_flowDomain hXm1).mem_nhds (TauCeti.mem_flowDomain_zero hXm1 _))
  have hev : (fun t : ℝ ↦ Φ (x + Pi.single m t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ TauCeti.flowOf (X m) t (Φ x)) := by
    filter_upwards [hγ_mem, ht_dom] with t ht_cube ht_flow
    exact (hΦeq _ (hsrc.symm ▸ ht_cube)).trans <|
      (secondTypeExpMap_add_single hXm1 p hx0 (hdom₀ x (hδ_sub hx_cube).2 m) ht_flow).trans
        (congrArg (TauCeti.flowOf (X m) t) (hΦeq x hx).symm)
  exact (mfderiv_add_single_of_eventuallyEq_flowOf (f := Φ) (x := x) (m := m) hXm1
    (Φ.mdifferentiableAt (by simp) hx) hev).symm

end SecondTypeExp

/-! ### 2. Concrete Heisenberg Witness on `Fin 3 → ℝ` -/

section HeisenbergWitness

/-- The two horizontal vector fields on the 3D Heisenberg model `Fin 3 → ℝ`:
`X₀(x) = ∂₀` and `X₁(x) = ∂₁ + x₀ ∂₂`. -/
def heisenbergHorizontal :
    Fin 2 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x
  | ⟨0, _⟩ => fun _ ↦ Pi.single 0 1
  | ⟨1, _⟩ => fun y ↦ Pi.single 1 1 + y 0 • Pi.single 2 1

/-- Adapted commutator words `[(0, []), (1, []), (0, [1])]` of weights `(1, 1, 2)` for the
3D Heisenberg horizontal fields. -/
def heisenbergWords : Fin 3 → Fin 2 × List (Fin 2)
  | ⟨0, _⟩ => (0, [])
  | ⟨1, _⟩ => (1, [])
  | ⟨2, _⟩ => (0, [1])

/-- The full adapted Heisenberg frame `(X₀, X₁, [X₀, X₁])` on `Fin 3 → ℝ`. -/
private def heisenbergFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  fun i ↦ iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal
    (heisenbergWords i).1 (heisenbergWords i).2

/-- Explicit commutator identity `[X₀, X₁] = ∂₂` for the Heisenberg horizontal fields. -/
theorem iteratedBracket_heisenbergHorizontal_zero_one :
    iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 [1] =
      fun _ : Fin 3 → ℝ ↦ (Pi.single 2 1 : Fin 3 → ℝ) := by
  ext y
  rw [iteratedBracket_cons, iteratedBracket_nil, VectorField.mlieBracket_eq_lieBracket]
  let f0 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ heisenbergHorizontal 0 z
  let f1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ heisenbergHorizontal 1 z
  change VectorField.lieBracket ℝ f0 f1 y = Pi.single 2 1
  rw [VectorField.lieBracket_eq]
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).smulRight
      (Pi.single 2 (1 : ℝ))
  have hd1 : HasFDerivAt f1 L y := by
    rw [show f1 = fun z ↦ (Pi.single 1 1 : Fin 3 → ℝ) + L z by
      funext z
      simp only [f1, heisenbergHorizontal, L, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      rfl]
    exact L.hasFDerivAt.const_add _
  have hd0 : fderiv ℝ f0 y = 0 := fderiv_const_apply _
  dsimp only; rw [hd1.fderiv, hd0]; simp [f0, heisenbergHorizontal, L]

/-- Evaluation of `heisenbergFrame` at index `0`. -/
private theorem heisenbergFrame_zero :
    heisenbergFrame 0 = fun _ : Fin 3 → ℝ ↦ (Pi.single 0 1 : Fin 3 → ℝ) := by
  ext y
  simp only [heisenbergFrame, heisenbergWords, iteratedBracket_nil, heisenbergHorizontal]
  rfl

/-- Evaluation of `heisenbergFrame` at index `1`. -/
private theorem heisenbergFrame_one :
    heisenbergFrame 1 =
      fun y : Fin 3 → ℝ ↦ (Pi.single 1 1 : Fin 3 → ℝ) + y 0 • (Pi.single 2 1 : Fin 3 → ℝ) := by
  ext y
  simp only [heisenbergFrame, heisenbergWords, iteratedBracket_nil, heisenbergHorizontal]
  rfl

/-- Evaluation of `heisenbergFrame` at index `2`. -/
private theorem heisenbergFrame_two :
    heisenbergFrame 2 = fun _ : Fin 3 → ℝ ↦ (Pi.single 2 1 : Fin 3 → ℝ) := by
  change iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 [1] = _
  exact iteratedBracket_heisenbergHorizontal_zero_one

/-- Real-analyticity of the two Heisenberg horizontal vector fields. -/
theorem contMDiff_omega_heisenbergHorizontal (i : Fin 2) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ω (fun y : Fin 3 → ℝ ↦
      (⟨y, heisenbergHorizontal i y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).contDiff.smul
        contDiff_const)

private theorem flowOf_heisenberg_one (t : ℝ) (y : Fin 3 → ℝ) :
    TauCeti.flowOf (I := 𝓘(ℝ, Fin 3 → ℝ)) (heisenbergFrame 1) t y =
      y + t • (Pi.single 1 1 + y 0 • Pi.single 2 1) := by
  have hX1 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent 1 (fun z : Fin 3 → ℝ ↦
      (⟨z, heisenbergFrame 1 z⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) := by
    have heq : heisenbergFrame 1 = heisenbergHorizontal 1 := by
      rw [heisenbergFrame_one]; rfl
    rw [heq]; exact (contMDiff_omega_heisenbergHorizontal 1).of_le (by simp)
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ y + s • (Pi.single 1 1 + y 0 • Pi.single 2 1)
  have hγ : IsMIntegralCurve (I := 𝓘(ℝ, Fin 3 → ℝ)) γ (heisenbergFrame 1) := fun s ↦ by
    have hd : HasDerivAt γ (Pi.single 1 1 + y 0 • Pi.single 2 1) s := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const (Pi.single 1 1 + y 0 • Pi.single 2 1 : Fin 3 → ℝ)).const_add y
    have h0 : γ s 0 = y 0 := by simp [γ]
    have hval : (heisenbergFrame 1 (γ s) : Fin 3 → ℝ) = Pi.single 1 1 + y 0 • Pi.single 2 1 := by
      rw [heisenbergFrame_one]; dsimp only; rw [h0]; rfl
    rw [show heisenbergFrame 1 (γ s) = Pi.single 1 1 + y 0 • Pi.single 2 1 from hval]
    exact hd.hasFDerivAt.hasMFDerivAt
  simpa only [γ, zero_smul, add_zero] using TauCeti.flowOf_eq_of_isMIntegralCurve hX1 hγ t

/-- For the 3D Heisenberg adapted frame at the origin, the second-type ordered flow map equals the
identity on all of `Fin 3 → ℝ`. -/
private theorem secondTypeExpMap_heisenbergFrame_zero :
    secondTypeExpMap 𝓘(ℝ, Fin 3 → ℝ) heisenbergFrame 0 = id := by
  ext x j
  rw [secondTypeExpMap_def, secondTypeExpTail_of_lt _ _ _ (by omega : 0 < 3),
    secondTypeExpTail_of_lt _ _ _ (by omega : 1 < 3),
    secondTypeExpTail_of_lt _ _ _ (by omega : 2 < 3), secondTypeExpTail_self]
  change (TauCeti.flowOf (I := 𝓘(ℝ, Fin 3 → ℝ)) (heisenbergFrame 0) (x 0)
    (TauCeti.flowOf (I := 𝓘(ℝ, Fin 3 → ℝ)) (heisenbergFrame 1) (x 1)
      (TauCeti.flowOf (I := 𝓘(ℝ, Fin 3 → ℝ)) (heisenbergFrame 2) (x 2) 0))) j = x j
  rw [heisenbergFrame_two, TauCeti.flowOf_const, zero_add, flowOf_heisenberg_one,
    heisenbergFrame_zero, TauCeti.flowOf_const]
  have h0 : (x 2 • (Pi.single 2 1 : Fin 3 → ℝ)) 0 = 0 := by simp
  rw [h0, zero_smul, add_zero]; fin_cases j <;> simp

/-- **Joint intended-domain non-vacuity and sharpness witness (3D Heisenberg group).**
On `Fin 3 → ℝ`, the horizontal pair `heisenbergHorizontal` is `C^ω`, linearly independent and
step-2 bracket-generating at `0`, admits `heisenbergWords` as a filtration-adapted commutator basis
of weights `(1, 1, 2)`, has `secondTypeExpMap 𝓘(ℝ, Fin 3 → ℝ) heisenbergFrame 0 = id`, and
demonstrates sharpness of the coordinate-subspace hypothesis `∀ j < m, x j = 0`: at
`x = Pi.single 0 1`, `heisenbergFrame 1 x ≠ Pi.single 1 1`. -/
private theorem heisenberg_expCoords_witness :
    (∀ i : Fin 2, ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ω (fun y : Fin 3 → ℝ ↦
      (⟨y, heisenbergHorizontal i y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)))) ∧
    LinearIndependent ℝ (fun i : Fin 2 ↦ heisenbergHorizontal i 0) ∧
    IsBracketGeneratingAt 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 ∧
    IsAdaptedCommutatorBasisAt 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 heisenbergWords ∧
    secondTypeExpMap 𝓘(ℝ, Fin 3 → ℝ) heisenbergFrame 0 = id ∧
    heisenbergFrame 1 (Pi.single 0 1) ≠ (Pi.single 1 1 : Fin 3 → ℝ) := by
  -- Step 1: identify the adapted frame at `0` with the standard basis of `Fin 3 → ℝ`.
  have hstd : (fun i : Fin 3 ↦ iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal
      (heisenbergWords i).1 (heisenbergWords i).2 0) = ⇑(Pi.basisFun ℝ (Fin 3)) := by
    ext i; rw [Pi.basisFun_apply]
    fin_cases i
    · change heisenbergFrame 0 0 = _; rw [heisenbergFrame_zero]; rfl
    · change heisenbergFrame 1 0 = _
      rw [heisenbergFrame_one]
      simp only [Pi.zero_apply, zero_smul, add_zero]
      rfl
    · change heisenbergFrame 2 0 = _; rw [heisenbergFrame_two]; rfl
  have hlin3 : LinearIndependent ℝ (fun i : Fin 3 ↦ iteratedBracket 𝓘(ℝ, Fin 3 → ℝ)
      heisenbergHorizontal (heisenbergWords i).1 (heisenbergWords i).2 0) :=
    hstd ▸ (Pi.basisFun ℝ (Fin 3)).linearIndependent
  have hspan3 : Submodule.span ℝ (range (fun i : Fin 3 ↦ iteratedBracket 𝓘(ℝ, Fin 3 → ℝ)
      heisenbergHorizontal (heisenbergWords i).1 (heisenbergWords i).2 0)) = ⊤ :=
    hstd ▸ (Pi.basisFun ℝ (Fin 3)).span_eq
  have hlin2 : LinearIndependent ℝ (fun i : Fin 2 ↦ heisenbergHorizontal i 0) := by
    have hcomp : (fun i : Fin 2 ↦ heisenbergHorizontal i 0) =
        (fun j : Fin 3 ↦ iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal
          (heisenbergWords j).1 (heisenbergWords j).2 0) ∘ Fin.castSucc := by
      ext i; fin_cases i <;> simp [heisenbergWords]
    rw [hcomp]; exact hlin3.comp Fin.castSucc (Fin.castSucc_injective 2)
  -- Step 2: verify step-2 bracket generation and the adapted commutator basis property at `0`.
  have hflag2 : bracketFlag 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 2 = ⊤ := by
    refine top_unique (hspan3 ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_bracketFlag_of_le 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 (by fin_cases i <;> decide)
  have hbg : IsBracketGeneratingAt 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 :=
    (isBracketGeneratingAt_iff 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0).mpr
      (top_unique (hflag2 ▸ le_iSup (bracketFlag 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0) 2))
  have hadap :
      IsAdaptedCommutatorBasisAt 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal 0 heisenbergWords := by
    rw [isAdaptedCommutatorBasisAt_iff]
    refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_, hlin3, hspan3, fun a l ↦ ?_⟩
    · fin_cases i
      · rfl
      · rfl
      · simp at hi
    · fin_cases i <;> fin_cases j <;> simp_all [heisenbergWords]
    · rcases l with _ | ⟨b, rest⟩
      · refine Submodule.subset_span ⟨⟨a.val, by omega⟩, ?_, ?_⟩
        · fin_cases a <;> simp [heisenbergWords]
        · fin_cases a <;> simp [heisenbergWords]
      · have hall : Submodule.span ℝ
            {v | ∃ i : Fin 3, (heisenbergWords i).2.length + 1 ≤ (b :: rest).length + 1 ∧
              v = iteratedBracket 𝓘(ℝ, Fin 3 → ℝ) heisenbergHorizontal
                (heisenbergWords i).1 (heisenbergWords i).2 0} = ⊤ := by
          rw [← hspan3]; congr 1; ext v
          refine ⟨fun ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩, fun ⟨i, hv⟩ ↦ ⟨i, ?_, hv.symm⟩⟩
          exact (show (heisenbergWords i).2.length + 1 ≤ 2 by fin_cases i <;> decide).trans
            (by simp)
        rw [hall]; trivial
  -- Step 3: exhibit sharpness off `{x 0 = 0}` at `Pi.single 0 1`.
  have hsharp : heisenbergFrame 1 (Pi.single 0 1) ≠ (Pi.single 1 1 : Fin 3 → ℝ) := fun h ↦ by
    have h2 := congrFun h 2; simp [heisenbergFrame_one] at h2
  exact ⟨contMDiff_omega_heisenbergHorizontal, hlin2, hbg, hadap,
    secondTypeExpMap_heisenbergFrame_zero, hsharp⟩

end HeisenbergWitness

end Manifold
