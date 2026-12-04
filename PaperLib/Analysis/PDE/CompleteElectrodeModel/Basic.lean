/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Basic

/-!
# Complete Electrode Model: Kirchhoff Subspace, Electrode Arrays, and Variational Decoupling

Standard Lean axioms variational foundations of the Somersalo--Cheney--Isaacson complete electrode
model (CEM)
on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$ ($0 < d$) instrumented with $L$
boundary electrodes:

1. **Kirchhoff Zero-Sum Subspace and Complete Current Frames**: defines `kirchhoffOnesVec`,
   `kirchhoffSumL`, the closed real Hilbert subspace `zeroSumSubmodule L`, the orthogonal grounding
   projection `kirchhoffGroundProjL`, the bipolar Kirchhoff current patterns `kirchhoffBasisVec`,
   the bundled basis `kirchhoffBasis`, and `finrank_zeroSumSubmodule` ($\dim \mathbb{R}^L_0 = L - 1$
   for $1 \le L$).
2. **Boundary Electrode Arrays and Admissible Conductivities**: introduces the geometric structure
   `ElectrodeArray` of $L$ pairwise disjoint measurable boundary patches $e_\ell \subseteq
   \partial\Omega$ with $\sigma_\partial(e_\ell) > 0$ and contact impedances $z_\ell > 0$, together
   with `IsAdmissibleConductivity` and stability under constant fields, indicator inclusions,
   exponential log-conductivity parameterizations, and Lipschitz homeomorphism pushforwards
   (`pushforwardConductivity` and `ElectrodeArray.map`).
3. **Hilbert CEM State Space, Potential-Gap Operator, and Variational Form**: defines
   `CemState Ω L := WithLp 2 (W1p volume Ω 2 × zeroSumSubmodule L)`, continuous projections and
   isometric inclusions, the electrode potential-gap operator `cemElectrodeGapL`, the interior and
   contact bilinear forms `cemInteriorFormL` and `cemContactFormL`, the full symmetric bilinear form
   `cemBilinearFormL`, the current forcing functional `cemCurrentForcingL`, and the electrode shunt
   current vector `cemElectrodeCurrent`.
4. **Variational Decoupling of All Three Boundary Conditions**: proves the two-way equivalence
   `cem_variational_iff_decoupled` recovering the interior weak divergence equation on
   $W^{1,2}_0(\Omega)$, the weak Robin shunt and inter-electrode insulation relations on
   $\partial\Omega$, automatic Kirchhoff charge conservation $\sum_\ell \mathcal{J}_\ell = 0$ via
   constant test functions, and the componentwise total-current law $\mathcal{J}_\ell = I_\ell$ on
   every electrode $\ell \in \mathrm{Fin}\;L$.

## Main definitions

* `PaperLib.PDE.kirchhoffOnesVec`, `PaperLib.PDE.kirchhoffSumL`, `PaperLib.PDE.zeroSumSubmodule`,
  `PaperLib.PDE.kirchhoffGroundProjL`, `PaperLib.PDE.kirchhoffBasisVec`,
  `PaperLib.PDE.kirchhoffBasis`.
* `PaperLib.PDE.ElectrodeArray`, `PaperLib.PDE.ElectrodeArray.unionPatch`,
  `PaperLib.PDE.ElectrodeArray.map`, `PaperLib.PDE.IsAdmissibleConductivity`,
  `PaperLib.PDE.pushforwardConductivity`.
* `PaperLib.PDE.CemState`, `PaperLib.PDE.cemPotentialProjL`, `PaperLib.PDE.cemVoltageProjL`,
  `PaperLib.PDE.cemInlLI`, `PaperLib.PDE.cemInrLI`, `PaperLib.PDE.cemElectrodeGapL`,
  `PaperLib.PDE.cemInteriorFormL`, `PaperLib.PDE.cemContactFormL`, `PaperLib.PDE.cemBilinearFormL`,
  `PaperLib.PDE.cemCurrentForcingL`, `PaperLib.PDE.cemElectrodeCurrent`.

## Main results

* `PaperLib.PDE.mem_zeroSumSubmodule_iff`, `PaperLib.PDE.linearIndependent_kirchhoffBasisVec`,
  `PaperLib.PDE.span_kirchhoffBasisVec_eq_top`,
  `PaperLib.PDE.span_coe_kirchhoffBasisVec_eq_zeroSumSubmodule`,
  `PaperLib.PDE.finrank_zeroSumSubmodule`.
* `PaperLib.PDE.IsAdmissibleConductivity.memLp_top`, `PaperLib.PDE.isAdmissibleConductivity_const`,
  `PaperLib.PDE.isAdmissibleConductivity_indicator`,
  `PaperLib.PDE.isAdmissibleConductivity_mul_exp_of_ae_bdd`,
  `PaperLib.PDE.isAdmissibleConductivity_mul_exp_of_continuousOn`,
  `PaperLib.PDE.IsAdmissibleConductivity.pushforward_of_lipschitzOnWith`,
  `PaperLib.PDE.not_isAdmissibleConductivity_const_of_nonpos`.
* `PaperLib.PDE.cemBilinearFormL_symm`, `PaperLib.PDE.cemBilinearFormL_self_nonneg`,
  `PaperLib.PDE.cem_interior_weak_divergence`, `PaperLib.PDE.cem_boundary_shunt_insulation`,
  `PaperLib.PDE.cem_insulation_of_trace_zero_on_electrodes`,
  `PaperLib.PDE.cem_single_electrode_shunt`,
  `PaperLib.PDE.cemElectrodeCurrent_mem_zeroSumSubmodule`,
  `PaperLib.PDE.cemElectrodeCurrent_eq_of_variational`,
  `PaperLib.PDE.cem_variational_iff_decoupled`.

## References

* E. Somersalo, M. Cheney, and D. Isaacson, *Existence and Uniqueness for Electrode Models for
  Electric Current Computed Tomography*, SIAM J. Appl. Math. 52 (1992), no. 4, 1023–1040,
  DOI: `10.1137/0152060`.
* N. Hyvönen, *Complete Electrode Model of Electrical Impedance Tomography: Approximation
  Properties and Characterization of Inclusions*, SIAM J. Appl. Math. 64 (2004), no. 3, 902–931,
  DOI: `10.1137/s0036139903423303`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  (2010), DOI: `10.1007/978-0-387-70914-7`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics 19, AMS (2010),
  DOI: `10.1090/gsm/019`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.PDE

open TauCeti TauCeti.PDE

/-! ### Section 1: Kirchhoff Zero-Sum Subspace and Complete Current Frames -/

section KirchhoffSubspace

/-- The all-ones vector `(1, …, 1)` in `EuclideanSpace ℝ (Fin L)`. -/
def kirchhoffOnesVec (L : ℕ) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun _ : Fin L ↦ (1 : ℝ))

/-- Definitional unfolding of `kirchhoffOnesVec`. -/
theorem kirchhoffOnesVec_def (L : ℕ) :
    kirchhoffOnesVec L = WithLp.toLp 2 (fun _ : Fin L ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem kirchhoffOnesVec_apply (L : ℕ) (ℓ : Fin L) : kirchhoffOnesVec L ℓ = 1 := by rfl

/-- Squared Euclidean norm `‖kirchhoffOnesVec L‖ ^ 2 = L`. -/
@[simp, grind =]
theorem norm_kirchhoffOnesVec_sq (L : ℕ) : ‖kirchhoffOnesVec L‖ ^ 2 = (L : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- For `0 < L`, `kirchhoffOnesVec L` is nonzero. -/
theorem kirchhoffOnesVec_ne_zero {L : ℕ} (hL : 0 < L) : kirchhoffOnesVec L ≠ 0 := fun h0 ↦ by
  have h1 : kirchhoffOnesVec L ⟨0, hL⟩ = (0 : EuclideanSpace ℝ (Fin L)) ⟨0, hL⟩ :=
    congrArg (fun v ↦ v ⟨0, hL⟩) h0
  simp at h1

/-- Continuous linear total-sum functional `V ↦ ∑ ℓ, V ℓ` on `EuclideanSpace ℝ (Fin L)`. -/
def kirchhoffSumL (L : ℕ) : EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ := innerSL ℝ (kirchhoffOnesVec L)

/-- Definitional unfolding of `kirchhoffSumL`. -/
theorem kirchhoffSumL_def (L : ℕ) : kirchhoffSumL L = innerSL ℝ (kirchhoffOnesVec L) := by rfl

@[simp, grind =]
theorem kirchhoffSumL_apply (L : ℕ) (V : EuclideanSpace ℝ (Fin L)) :
    kirchhoffSumL L V = ∑ ℓ : Fin L, V ℓ := by
  rw [kirchhoffSumL_def, innerSL_apply_apply, PiLp.inner_apply]; simp

/-- Evaluating `kirchhoffSumL L` on `kirchhoffOnesVec L` returns `(L : ℝ)`. -/
theorem kirchhoffSumL_kirchhoffOnesVec (L : ℕ) :
    kirchhoffSumL L (kirchhoffOnesVec L) = (L : ℝ) := by simp

/-- The Kirchhoff zero-sum subspace `{V ∈ ℝ^L | ∑ ℓ, V ℓ = 0}` of grounded electrode voltages and
charge-conserving current patterns. -/
def zeroSumSubmodule (L : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := (kirchhoffSumL L).ker

/-- Definitional unfolding of `zeroSumSubmodule`. -/
theorem zeroSumSubmodule_def (L : ℕ) : zeroSumSubmodule L = (kirchhoffSumL L).ker := by rfl

@[simp, grind =]
theorem mem_zeroSumSubmodule_iff {L : ℕ} (V : EuclideanSpace ℝ (Fin L)) :
    V ∈ zeroSumSubmodule L ↔ ∑ ℓ : Fin L, V ℓ = 0 := by
  rw [zeroSumSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kirchhoffSumL_apply]

/-- Orthogonality characterization: `V ∈ zeroSumSubmodule L ↔ ⟪kirchhoffOnesVec L, V⟫_ℝ = 0`. -/
theorem mem_zeroSumSubmodule_iff_inner_eq_zero {L : ℕ} (V : EuclideanSpace ℝ (Fin L)) :
    V ∈ zeroSumSubmodule L ↔ ⟪kirchhoffOnesVec L, V⟫_ℝ = 0 := by
  rw [zeroSumSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kirchhoffSumL_def,
    innerSL_apply_apply]

/-- `zeroSumSubmodule L` is norm-closed in `EuclideanSpace ℝ (Fin L)`. -/
instance isClosed_zeroSumSubmodule (L : ℕ) :
    IsClosed (zeroSumSubmodule L : Set (EuclideanSpace ℝ (Fin L))) :=
  (kirchhoffSumL L).isClosed_ker

/-- For `0 < L`, the all-ones vector does not belong to `zeroSumSubmodule L`. -/
theorem kirchhoffOnesVec_notMem_zeroSumSubmodule {L : ℕ} (hL : 0 < L) :
    kirchhoffOnesVec L ∉ zeroSumSubmodule L := by
  rw [mem_zeroSumSubmodule_iff]; simp [Nat.cast_ne_zero.mpr hL.ne']

/-- Explicit continuous linear orthogonal grounding projection `ℝ^L →L[ℝ] zeroSumSubmodule L`
sending `V` to `V - (L⁻¹ * ∑ ℓ, V ℓ) • 1_L` (and `0` when `L = 0`). -/
def kirchhoffGroundProjL (L : ℕ) : EuclideanSpace ℝ (Fin L) →L[ℝ] zeroSumSubmodule L :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin L)) -
    ((L : ℝ)⁻¹ • kirchhoffSumL L).smulRight (kirchhoffOnesVec L)).codRestrict
      (zeroSumSubmodule L) fun V ↦ by
        rw [mem_zeroSumSubmodule_iff]
        rcases Nat.eq_zero_or_pos L with rfl | hL
        · simp
        · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
          have hexp : ∑ ℓ : Fin L,
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin L)) -
                ((L : ℝ)⁻¹ • kirchhoffSumL L).smulRight (kirchhoffOnesVec L)) V) ℓ =
              (∑ ℓ : Fin L, V ℓ) - (L : ℝ) * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, V ℓ) := by
            simp [Finset.sum_sub_distrib, mul_comm]
          rw [hexp, mul_inv_cancel_left₀ hL0, sub_self]

@[simp, grind =]
theorem coe_kirchhoffGroundProjL_apply (L : ℕ) (V : EuclideanSpace ℝ (Fin L)) :
    (kirchhoffGroundProjL L V : EuclideanSpace ℝ (Fin L)) =
      V - ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, V ℓ) • kirchhoffOnesVec L := by
  ext ℓ
  simp [kirchhoffGroundProjL]

/-- `kirchhoffGroundProjL` acts as the identity on `zeroSumSubmodule L`. -/
@[simp, grind =]
theorem kirchhoffGroundProjL_coe {L : ℕ} (V : zeroSumSubmodule L) :
    kirchhoffGroundProjL L (V : EuclideanSpace ℝ (Fin L)) = V := by
  ext ℓ
  have hV : ∑ i : Fin L, (V : EuclideanSpace ℝ (Fin L)) i = 0 :=
    (mem_zeroSumSubmodule_iff _).mp V.2
  simp [hV]

/-- `kirchhoffGroundProjL` annihilates `kirchhoffOnesVec L`. -/
@[simp, grind =]
theorem kirchhoffGroundProjL_kirchhoffOnesVec (L : ℕ) :
    kirchhoffGroundProjL L (kirchhoffOnesVec L) = 0 := by
  ext ℓ
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact Fin.elim0 ℓ
  · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    simp [inv_mul_cancel₀ hL0]

/-- The grounding residual `V - kirchhoffGroundProjL L V` is orthogonal to `zeroSumSubmodule L`. -/
theorem inner_sub_kirchhoffGroundProjL_eq_zero {L : ℕ} (V : EuclideanSpace ℝ (Fin L))
    (W : zeroSumSubmodule L) :
    ⟪V - (kirchhoffGroundProjL L V : EuclideanSpace ℝ (Fin L)),
      (W : EuclideanSpace ℝ (Fin L))⟫_ℝ = 0 := by
  rw [coe_kirchhoffGroundProjL_apply, sub_sub_cancel, real_inner_smul_left,
    (mem_zeroSumSubmodule_iff_inner_eq_zero _).mp W.2, mul_zero]

/-- The `k`-th bipolar Kirchhoff current pattern `e_{k+1} - e_0` in `zeroSumSubmodule L` for
`k : Fin (L - 1)`. -/
def kirchhoffBasisVec {L : ℕ} (k : Fin (L - 1)) : zeroSumSubmodule L :=
  ⟨EuclideanSpace.single ⟨k.1 + 1, by have := k.isLt; omega⟩ 1 -
    EuclideanSpace.single ⟨0, by have := k.isLt; omega⟩ 1, by
    rw [mem_zeroSumSubmodule_iff]; simp⟩

/-- Definitional ambient vector of `kirchhoffBasisVec`. -/
theorem coe_kirchhoffBasisVec {L : ℕ} (k : Fin (L - 1)) :
    (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)) =
      EuclideanSpace.single ⟨k.1 + 1, by have := k.isLt; omega⟩ 1 -
        EuclideanSpace.single ⟨0, by have := k.isLt; omega⟩ 1 := by rfl

@[simp, grind =]
theorem kirchhoffBasisVec_apply_succ {L : ℕ} (k j : Fin (L - 1)) :
    (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)) ⟨j.1 + 1, by have := j.isLt; omega⟩ =
      if j = k then 1 else 0 := by
  rw [coe_kirchhoffBasisVec, PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply]
  have hne : (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin L) ≠
      ⟨0, by have := k.isLt; omega⟩ := fun h ↦
    Nat.succ_ne_zero j.1 (congrArg Fin.val h)
  by_cases hjk : j = k
  · subst hjk; simp [hne]
  · have hval : (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin L) ≠
        ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦
      hjk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    simp [hne, hjk, hval]

@[simp, grind =]
theorem kirchhoffBasisVec_apply_zero {L : ℕ} (k : Fin (L - 1)) :
    (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)) ⟨0, by have := k.isLt; omega⟩ = -1 := by
  rw [coe_kirchhoffBasisVec, PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply]
  have hne : (⟨0, by have := k.isLt; omega⟩ : Fin L) ≠
      ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦
    Nat.zero_ne_add_one k.1 (congrArg Fin.val h)
  simp [hne]

/-- For `k : Fin (L - 1)`, `kirchhoffBasisVec k` has squared norm `2`. -/
theorem norm_kirchhoffBasisVec_sq {L : ℕ} (k : Fin (L - 1)) :
    ‖kirchhoffBasisVec k‖ ^ 2 = 2 := by
  change ‖(kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L))‖ ^ 2 = 2
  let i1 : Fin L := ⟨k.1 + 1, by have := k.isLt; omega⟩
  let i0 : Fin L := ⟨0, by have := k.isLt; omega⟩
  have hne : i0 ≠ i1 := fun h ↦ Nat.zero_ne_add_one k.1 (congrArg Fin.val h)
  have horth : ⟪(EuclideanSpace.single i1 (1 : ℝ) : EuclideanSpace ℝ (Fin L)),
      EuclideanSpace.single i0 (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp [hne.symm]
  rw [coe_kirchhoffBasisVec, @norm_sub_sq ℝ, horth,
    (EuclideanSpace.orthonormal_single (ι := Fin L) (𝕜 := ℝ)).1 i1,
    (EuclideanSpace.orthonormal_single (ι := Fin L) (𝕜 := ℝ)).1 i0, map_zero]
  norm_num

/-- Every bipolar Kirchhoff basis pattern `kirchhoffBasisVec k` is nonzero. -/
theorem kirchhoffBasisVec_ne_zero {L : ℕ} (k : Fin (L - 1)) : kirchhoffBasisVec k ≠ 0 :=
  fun h0 ↦ by
    have hsq := norm_kirchhoffBasisVec_sq k
    rw [h0, norm_zero, sq, mul_zero] at hsq
    norm_num at hsq

/-- Linear independence of the `L - 1` bipolar Kirchhoff current patterns `{I^1, …, I^{L-1}}`. -/
theorem linearIndependent_kirchhoffBasisVec (L : ℕ) :
    LinearIndependent ℝ (kirchhoffBasisVec (L := L)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoe : ∑ k : Fin (L - 1), c k • (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)) = 0 :=
    by exact_mod_cast hc
  have heval : (∑ k : Fin (L - 1), c k • (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)))
      ⟨j.1 + 1, by have := j.isLt; omega⟩ = 0 := by rw [hcoe, PiLp.zero_apply]
  have hsum : (∑ k : Fin (L - 1), c k • (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L)))
      ⟨j.1 + 1, by have := j.isLt; omega⟩ = c j := by
    trans ∑ k : Fin (L - 1), c k * (if j = k then (1 : ℝ) else 0)
    · simp [Finset.sum_apply, kirchhoffBasisVec_apply_succ]
    · simp
  linarith

/-- Explicit expansion of any `V ∈ zeroSumSubmodule L` in the Kirchhoff basis `{I^1, …, I^{L-1}}`.
-/
theorem eq_sum_kirchhoffBasisVec {L : ℕ} (V : zeroSumSubmodule L) :
    V = ∑ k : Fin (L - 1),
      (V : EuclideanSpace ℝ (Fin L)) ⟨k.1 + 1, by have := k.isLt; omega⟩ • kirchhoffBasisVec k := by
  rcases L with _ | L'
  · ext ℓ; exact Fin.elim0 ℓ
  · rcases L' with _ | n
    · ext ℓ; fin_cases ℓ
      simpa using (mem_zeroSumSubmodule_iff _).mp V.2
    · set W : zeroSumSubmodule (n + 2) := ∑ k : Fin (n + 1),
        (V : EuclideanSpace ℝ (Fin (n + 2))) ⟨k.1 + 1, by have := k.isLt; omega⟩ •
          kirchhoffBasisVec (L := n + 2) k
      have hsucc : ∀ j : Fin (n + 1),
          (W : EuclideanSpace ℝ (Fin (n + 2))) ⟨j.1 + 1, by have := j.isLt; omega⟩ =
            (V : EuclideanSpace ℝ (Fin (n + 2))) ⟨j.1 + 1, by have := j.isLt; omega⟩ := fun j ↦ by
        have hcoe : (W : EuclideanSpace ℝ (Fin (n + 2))) = ∑ k : Fin (n + 1),
            (V : EuclideanSpace ℝ (Fin (n + 2))) ⟨k.1 + 1, by have := k.isLt; omega⟩ •
              (kirchhoffBasisVec (L := n + 2) k : EuclideanSpace ℝ (Fin (n + 2))) :=
          map_sum (zeroSumSubmodule (n + 2)).subtype _ _
        rw [hcoe]
        trans ∑ k : Fin (n + 1),
          (V : EuclideanSpace ℝ (Fin (n + 2))) ⟨k.1 + 1, by have := k.isLt; omega⟩ *
            (if j = k then (1 : ℝ) else 0)
        · simp [Finset.sum_apply, kirchhoffBasisVec_apply_succ (L := n + 2)]
        · simp
      have hzero : (W : EuclideanSpace ℝ (Fin (n + 2))) 0 =
          (V : EuclideanSpace ℝ (Fin (n + 2))) 0 := by
        have hW0 := (mem_zeroSumSubmodule_iff _).mp W.2
        have hV0 := (mem_zeroSumSubmodule_iff _).mp V.2
        rw [Fin.sum_univ_succ] at hW0 hV0
        have htail : ∑ j : Fin (n + 1), (W : EuclideanSpace ℝ (Fin (n + 2))) j.succ =
            ∑ j : Fin (n + 1), (V : EuclideanSpace ℝ (Fin (n + 2))) j.succ :=
          Finset.sum_congr rfl fun j _ ↦ hsucc j
        linarith
      ext ℓ
      cases ℓ using Fin.cases with
      | zero => exact hzero.symm
      | succ j => exact (hsucc j).symm

/-- The Kirchhoff current patterns `kirchhoffBasisVec` span `zeroSumSubmodule L`. -/
theorem span_kirchhoffBasisVec_eq_top (L : ℕ) :
    Submodule.span ℝ (Set.range (kirchhoffBasisVec (L := L))) = ⊤ := by
  rw [eq_top_iff]; intro V _; rw [eq_sum_kirchhoffBasisVec V]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- In the ambient space `EuclideanSpace ℝ (Fin L)`, the span of `{I^1, …, I^{L-1}}` equals
`zeroSumSubmodule L`. -/
theorem span_coe_kirchhoffBasisVec_eq_zeroSumSubmodule (L : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin (L - 1) ↦
      (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L))) = zeroSumSubmodule L := by
  have hmap : Submodule.map (zeroSumSubmodule L).subtype
      (Submodule.span ℝ (Set.range (kirchhoffBasisVec (L := L)))) =
      Submodule.span ℝ (Set.range fun k : Fin (L - 1) ↦
        (kirchhoffBasisVec k : EuclideanSpace ℝ (Fin L))) := by
    rw [LinearMap.map_span, ← Set.range_comp]; rfl
  rw [← hmap, span_kirchhoffBasisVec_eq_top, Submodule.map_top, Submodule.range_subtype]

/-- Canonical `ℝ`-basis of `zeroSumSubmodule L` formed by the `L - 1` bipolar Kirchhoff current
patterns. -/
def kirchhoffBasis (L : ℕ) : Module.Basis (Fin (L - 1)) ℝ (zeroSumSubmodule L) :=
  Module.Basis.mk (linearIndependent_kirchhoffBasisVec L) (span_kirchhoffBasisVec_eq_top L).ge

@[simp, grind =]
theorem kirchhoffBasis_apply {L : ℕ} (k : Fin (L - 1)) :
    kirchhoffBasis L k = kirchhoffBasisVec k :=
  Module.Basis.mk_apply _ _ k

/-- The Kirchhoff zero-sum subspace `zeroSumSubmodule L` has dimension `L - 1`. -/
theorem finrank_zeroSumSubmodule (L : ℕ) :
    Module.finrank ℝ (zeroSumSubmodule L) = L - 1 := by
  rw [Module.finrank_eq_card_basis (kirchhoffBasis L), Fintype.card_fin]

/-- For `1 ≤ L`, `Module.finrank ℝ (zeroSumSubmodule L) + 1 = L`. -/
theorem finrank_zeroSumSubmodule_add_one {L : ℕ} (hL : 1 ≤ L) :
    Module.finrank ℝ (zeroSumSubmodule L) + 1 = L := by
  rw [finrank_zeroSumSubmodule]; omega

end KirchhoffSubspace

/-! ### Section 2: Boundary Electrode Arrays and Admissible Conductivities -/

section ElectrodesAndConductivity

/-- Genuine geometric `L`-electrode configuration on the frontier of `Ω ⊆ ℝ^d`: pairwise disjoint
measurable boundary patches `patch ℓ ⊆ frontier Ω` of strictly positive `(d - 1)`-dimensional
surface measure paired with strictly positive contact impedances `impedance ℓ > 0`. -/
@[ext]
structure ElectrodeArray {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (L : ℕ) where
  /-- The `L` boundary electrode patches `e_1, …, e_L ⊆ ∂Ω`. -/
  patch : Fin L → Set (EuclideanSpace ℝ (Fin d))
  /-- The `L` electrode contact impedances `z_1, …, z_L`. -/
  impedance : Fin L → ℝ
  /-- Each electrode patch is Borel measurable. -/
  measurableSet_patch : ∀ ℓ : Fin L, MeasurableSet (patch ℓ)
  /-- Each electrode patch lies in `frontier Ω`. -/
  patch_subset_frontier : ∀ ℓ : Fin L, patch ℓ ⊆ frontier Ω
  /-- Distinct electrode patches are disjoint. -/
  pairwiseDisjoint_patch : Pairwise fun i j : Fin L ↦ Disjoint (patch i) (patch j)
  /-- Each electrode patch has strictly positive Euclidean surface measure on `∂Ω`. -/
  surfaceMeasure_patch_pos : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure Ω (patch ℓ)
  /-- Each contact impedance is strictly positive. -/
  impedance_pos : ∀ ℓ : Fin L, 0 < impedance ℓ

namespace ElectrodeArray

variable {d L : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (E : ElectrodeArray Ω L)

/-- The union `⋃ ℓ, e_ℓ` of all electrode patches in `E`. -/
def unionPatch : Set (EuclideanSpace ℝ (Fin d)) := ⋃ ℓ : Fin L, E.patch ℓ

/-- Definitional unfolding of `ElectrodeArray.unionPatch`. -/
theorem unionPatch_def : E.unionPatch = ⋃ ℓ : Fin L, E.patch ℓ := by rfl

/-- `E.unionPatch` is Borel measurable. -/
theorem measurableSet_unionPatch : MeasurableSet E.unionPatch :=
  MeasurableSet.iUnion E.measurableSet_patch

/-- `E.unionPatch` is contained in `frontier Ω`. -/
theorem unionPatch_subset_frontier : E.unionPatch ⊆ frontier Ω :=
  iUnion_subset E.patch_subset_frontier

/-- When `0 < L`, `E.unionPatch` has strictly positive surface measure on `∂Ω`. -/
theorem surfaceMeasure_unionPatch_pos (hL : 0 < L) :
    0 < euclideanSurfaceMeasure Ω E.unionPatch :=
  (E.surfaceMeasure_patch_pos ⟨0, hL⟩).trans_le (measure_mono (subset_iUnion E.patch ⟨0, hL⟩))

/-- Pushforward of an `L`-electrode array along a homeomorphism `T : ℝ^d ≃ₜ ℝ^d` whose inverse is
Lipschitz on `frontier (T '' Ω)`, preserving impedances `E.impedance`. -/
def map (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hTinv : LipschitzOnWith K T.symm (frontier (T '' Ω))) :
    ElectrodeArray (T '' Ω) L where
  patch ℓ := T '' E.patch ℓ
  impedance := E.impedance
  measurableSet_patch ℓ := T.measurableEmbedding.measurableSet_image.mpr (E.measurableSet_patch ℓ)
  patch_subset_frontier ℓ := by
    rw [← T.image_frontier Ω]; exact image_mono (E.patch_subset_frontier ℓ)
  pairwiseDisjoint_patch i j hij := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.mp (E.pairwiseDisjoint_patch hij) hx (T.injective hxy ▸ hy)
  surfaceMeasure_patch_pos ℓ := by
    have hsub : T '' E.patch ℓ ⊆ frontier (T '' Ω) := by
      rw [← T.image_frontier Ω]; exact image_mono (E.patch_subset_frontier ℓ)
    rw [pos_iff_ne_zero]; intro hzero
    have hm1 : MeasurableSet (T '' E.patch ℓ) :=
      T.measurableEmbedding.measurableSet_image.mpr (E.measurableSet_patch ℓ)
    rw [euclideanSurfaceMeasure_apply _ hm1, inter_eq_self_of_subset_left hsub,
      Measure.euclideanHausdorffMeasure_eq_zero_iff] at hzero
    have hle := ((hTinv.mono hsub).hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1))).trans_eq
      (by rw [hzero, mul_zero])
    have himg : T.symm '' (T '' E.patch ℓ) = E.patch ℓ := by ext x; simp
    rw [himg] at hle
    have h0e : μHE[d - 1] (E.patch ℓ) = 0 :=
      Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr (le_antisymm hle zero_le)
    have horig : euclideanSurfaceMeasure Ω (E.patch ℓ) = 0 := by
      rw [euclideanSurfaceMeasure_apply _ (E.measurableSet_patch ℓ),
        inter_eq_self_of_subset_left (E.patch_subset_frontier ℓ), h0e]
    exact (E.surfaceMeasure_patch_pos ℓ).ne' horig
  impedance_pos := E.impedance_pos

@[simp, grind =]
theorem map_patch (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hTinv : LipschitzOnWith K T.symm (frontier (T '' Ω))) (ℓ : Fin L) :
    (E.map T hTinv).patch ℓ = T '' E.patch ℓ := by rfl

@[simp, grind =]
theorem map_impedance (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hTinv : LipschitzOnWith K T.symm (frontier (T '' Ω))) :
    (E.map T hTinv).impedance = E.impedance := by rfl

end ElectrodeArray

/-- Uniformly positive bounded measurable conductivity `σ : ℝ^d → ℝ` on `Ω`: `σ` is Lebesgue
a.e.-strongly measurable on `Ω` and uniformly bounded between constants `0 < σ₀ ≤ σ₁` a.e. on `Ω`.
-/
def IsAdmissibleConductivity {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  AEStronglyMeasurable σ (volume.restrict Ω) ∧
    ∃ σ₀ σ₁ : ℝ, 0 < σ₀ ∧ σ₀ ≤ σ₁ ∧ ∀ᵐ x ∂volume.restrict Ω, σ₀ ≤ σ x ∧ σ x ≤ σ₁

/-- Definitional unfolding of `IsAdmissibleConductivity`. -/
theorem isAdmissibleConductivity_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleConductivity Ω σ =
      (AEStronglyMeasurable σ (volume.restrict Ω) ∧
        ∃ σ₀ σ₁ : ℝ, 0 < σ₀ ∧ σ₀ ≤ σ₁ ∧ ∀ᵐ x ∂volume.restrict Ω, σ₀ ≤ σ x ∧ σ x ≤ σ₁) := by rfl

@[grind =]
theorem isAdmissibleConductivity_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdmissibleConductivity Ω σ ↔
      AEStronglyMeasurable σ (volume.restrict Ω) ∧
        ∃ σ₀ σ₁ : ℝ, 0 < σ₀ ∧ σ₀ ≤ σ₁ ∧ ∀ᵐ x ∂volume.restrict Ω, σ₀ ≤ σ x ∧ σ x ≤ σ₁ := by
  exact Iff.rfl

/-- Essential boundedness `σ ∈ L^∞(Ω)` of any admissible conductivity. -/
theorem IsAdmissibleConductivity.memLp_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ) :
    MemLp σ ⊤ (volume.restrict Ω) := by
  rcases hσ with ⟨hmeas, σ₀, σ₁, hσ₀, _, hbd⟩
  refine memLp_top_of_bound hmeas σ₁ (hbd.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (hσ₀.trans_le hx.1)]; exact hx.2

/-- Every admissible conductivity is a.e. nonnegative on `Ω`. -/
theorem IsAdmissibleConductivity.ae_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ) :
    ∀ᵐ x ∂volume.restrict Ω, 0 ≤ σ x := by
  rcases hσ with ⟨_, σ₀, _, hσ₀, _, hbd⟩
  exact hbd.mono fun _ hx ↦ hσ₀.le.trans hx.1

/-- Positive witness: every positive constant `c > 0` defines an admissible conductivity on `Ω`. -/
theorem isAdmissibleConductivity_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {c : ℝ}
    (hc : 0 < c) : IsAdmissibleConductivity Ω (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, c, c, hc, le_rfl, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Positive witness: two-phase inclusion conductivity `x ↦ c₀ + D.indicator (fun _ ↦ c₁ - c₀) x`
equal to `c₁ > 0` on a measurable inclusion `D` and `c₀ > 0` outside `D`. -/
theorem isAdmissibleConductivity_indicator {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    IsAdmissibleConductivity Ω (fun x ↦ c₀ + D.indicator (fun _ ↦ c₁ - c₀) x) := by
  refine ⟨(measurable_const.add (measurable_const.indicator hD)).aestronglyMeasurable,
    min c₀ c₁, max c₀ c₁, lt_min hc₀ hc₁, (min_le_left c₀ c₁).trans (le_max_left c₀ c₁),
    Eventually.of_forall fun x ↦ ?_⟩
  dsimp only
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx, add_sub_cancel]; exact ⟨min_le_right c₀ c₁, le_max_right c₀ c₁⟩
  · rw [Set.indicator_of_notMem hx, add_zero]; exact ⟨min_le_left c₀ c₁, le_max_left c₀ c₁⟩

/-- Positive witness: exponential log-conductivity parameterization `x ↦ σ₀ * Real.exp (g x)` for
`σ₀ > 0` and any a.e.-measurable bounded log-field `a ≤ g x ≤ b` on `Ω`. -/
theorem isAdmissibleConductivity_mul_exp_of_ae_bdd {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ₀ a b : ℝ} (hσ₀ : 0 < σ₀) (hab : a ≤ b) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict Ω))
    (hg_bdd : ∀ᵐ x ∂volume.restrict Ω, a ≤ g x ∧ g x ≤ b) :
    IsAdmissibleConductivity Ω (fun x ↦ σ₀ * Real.exp (g x)) :=
  ⟨(Real.continuous_exp.comp_aestronglyMeasurable hg_meas).const_mul σ₀,
    σ₀ * Real.exp a, σ₀ * Real.exp b, mul_pos hσ₀ (Real.exp_pos a),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hσ₀.le,
    hg_bdd.mono fun _ hx ↦ ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.1) hσ₀.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) hσ₀.le⟩⟩

/-- Positive witness: for bounded `Ω` with `MeasurableSet Ω`, `σ₀ > 0`, and `g` continuous on
`closure Ω`, `x ↦ σ₀ * Real.exp (g x)` is an admissible conductivity on `Ω`. -/
theorem isAdmissibleConductivity_mul_exp_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hb : IsBounded Ω)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IsAdmissibleConductivity Ω (fun x ↦ σ₀ * Real.exp (g x)) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict Ω) :=
    (hg.mono subset_closure).aestronglyMeasurable hΩ_meas
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨x₀, _, hmin⟩ := hb.isCompact_closure.exists_isMinOn hne hg
    obtain ⟨x₁, hx₁, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne hg
    refine isAdmissibleConductivity_mul_exp_of_ae_bdd hσ₀ (hmin hx₁) hg_meas ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    exact ⟨hmin (subset_closure hx), hmax (subset_closure hx)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hΩ_emp : Ω = ∅ := eq_empty_of_subset subset_closure hne
    subst hΩ_emp
    exact isAdmissibleConductivity_mul_exp_of_ae_bdd (a := 0) (b := 0) hσ₀ le_rfl hg_meas (by simp)

/-- Pushforward `T_# σ = σ ∘ T⁻¹` of a scalar conductivity field along a homeomorphism
`T : ℝ^d ≃ₜ ℝ^d`. -/
def pushforwardConductivity {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y ↦ σ (T.symm y)

/-- Definitional unfolding of `pushforwardConductivity`. -/
theorem pushforwardConductivity_def {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    pushforwardConductivity T σ = fun y ↦ σ (T.symm y) := by rfl

@[simp, grind =]
theorem pushforwardConductivity_apply {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pushforwardConductivity T σ y = σ (T.symm y) := by rfl

@[simp, grind =]
theorem pushforwardConductivity_refl {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    pushforwardConductivity (Homeomorph.refl (EuclideanSpace ℝ (Fin d))) σ = σ := by rfl

/-- Functoriality `(T₁.trans T₂)_# σ = T₂_# (T₁_# σ)` of conductivity pushforwards. -/
@[simp, grind =]
theorem pushforwardConductivity_trans {d : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    pushforwardConductivity (T₁.trans T₂) σ =
      pushforwardConductivity T₂ (pushforwardConductivity T₁ σ) := by rfl

/-- Pushforward stability under any `QuasiMeasurePreserving` inverse map. -/
theorem IsAdmissibleConductivity.pushforward_of_quasiMeasurePreserving {d : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity Ω σ)
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (hqmp : MeasureTheory.QuasiMeasurePreserving T.symm (volume.restrict Ω') (volume.restrict Ω)) :
    IsAdmissibleConductivity Ω' (pushforwardConductivity T σ) := by
  rcases hσ with ⟨hmeas, σ₀, σ₁, hσ₀, h₀₁, hbd⟩
  exact ⟨hmeas.comp_quasiMeasurePreserving hqmp, σ₀, σ₁, hσ₀, h₀₁, hqmp.ae hbd⟩

/-- Every homeomorphism `T : ℝ^d ≃ₜ ℝ^d` that is Lipschitz on `Ω` has a `QuasiMeasurePreserving`
inverse from `volume.restrict (T '' Ω)` to `volume.restrict Ω`. -/
theorem quasiMeasurePreserving_symm_of_lipschitzOnWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hT : LipschitzOnWith K T Ω) :
    MeasureTheory.QuasiMeasurePreserving T.symm
      (volume.restrict (T '' Ω)) (volume.restrict Ω) := by
  refine ⟨T.symm.continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply T.symm.continuous.measurable hs,
    Measure.restrict_apply (hs.preimage T.symm.continuous.measurable)]
  have hpre : T.symm ⁻¹' s ∩ T '' Ω = T '' (s ∩ Ω) := by
    ext y; constructor
    · rintro ⟨hys, x, hx, rfl⟩; exact ⟨x, ⟨by simpa using hys, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxs, hx⟩, rfl⟩; exact ⟨by simpa using hxs, x, hx, rfl⟩
  rw [hpre]
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    Measure.euclideanHausdorffMeasure_eq_zero_iff] at h0 ⊢
  exact le_antisymm
    (((hT.mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg d)).trans_eq
      (by rw [h0, mul_zero]))
    zero_le

/-- Positive witness: pushing forward an admissible conductivity on `Ω` along any homeomorphism
`T` that is Lipschitz on `Ω` produces an admissible conductivity on `T '' Ω`. -/
theorem IsAdmissibleConductivity.pushforward_of_lipschitzOnWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ)
    (T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hT : LipschitzOnWith K T Ω) :
    IsAdmissibleConductivity (T '' Ω) (pushforwardConductivity T σ) :=
  hσ.pushforward_of_quasiMeasurePreserving T
    (quasiMeasurePreserving_symm_of_lipschitzOnWith T hT)

/-- Negative witness: on any set `Ω` of positive Lebesgue measure, a nonpositive constant `c ≤ 0`
is not an admissible conductivity. -/
theorem not_isAdmissibleConductivity_const_of_nonpos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hvol : 0 < volume Ω) {c : ℝ} (hc : c ≤ 0) :
    ¬ IsAdmissibleConductivity Ω (fun _ ↦ c) := by
  rintro ⟨_, σ₀, _, hσ₀, _, hbd⟩
  have hne : (ae (volume.restrict Ω)).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hvol.ne')
  obtain ⟨_, hx⟩ := hbd.exists
  linarith [hx.1]

end ElectrodesAndConductivity

/-! ### Section 3: Hilbert CEM State Space, Electrode Gap Operator, and Variational Form -/

section VariationalForm

/-- Grounded complete-electrode Hilbert state space
`H¹(Ω) ⊕₂ ℝ^L_0 := WithLp 2 (W1p volume Ω 2 × zeroSumSubmodule L)`. -/
abbrev CemState {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :=
  WithLp 2 (W1p volume Ω 2 × zeroSumSubmodule L)

/-- Continuous linear first projection `CemState Ω L →L[ℝ] W1p volume Ω 2` extracting the interior
potential. -/
def cemPotentialProjL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    CemState Ω L →L[ℝ] W1p volume Ω 2 :=
  WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroSumSubmodule L)

/-- Definitional unfolding of `cemPotentialProjL`. -/
theorem cemPotentialProjL_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    cemPotentialProjL Ω L = WithLp.fstL 2 ℝ (W1p volume Ω 2) (zeroSumSubmodule L) := by rfl

@[simp, grind =]
theorem cemPotentialProjL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (X : CemState Ω L) : cemPotentialProjL Ω L X = X.fst := by rfl

/-- Continuous linear second projection `CemState Ω L →L[ℝ] zeroSumSubmodule L` extracting the
grounded electrode voltage vector. -/
def cemVoltageProjL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    CemState Ω L →L[ℝ] zeroSumSubmodule L :=
  WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroSumSubmodule L)

/-- Definitional unfolding of `cemVoltageProjL`. -/
theorem cemVoltageProjL_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    cemVoltageProjL Ω L = WithLp.sndL 2 ℝ (W1p volume Ω 2) (zeroSumSubmodule L) := by rfl

@[simp, grind =]
theorem cemVoltageProjL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (X : CemState Ω L) : cemVoltageProjL Ω L X = X.snd := by rfl

/-- Linear isometric inclusion `u ↦ (u, 0)` of `W^{1,2}(Ω)` into `CemState Ω L`. -/
def cemInlLI {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    W1p volume Ω 2 →ₗᵢ[ℝ] CemState Ω L where
  toFun u := WithLp.toLp 2 (u, 0)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' u := WithLp.norm_toLp_fst 2 (W1p volume Ω 2) (zeroSumSubmodule L) u

@[simp, grind =]
theorem cemInlLI_fst {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (u : W1p volume Ω 2) : (cemInlLI Ω L u).fst = u := by rfl

@[simp, grind =]
theorem cemInlLI_snd {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (u : W1p volume Ω 2) : (cemInlLI Ω L u).snd = 0 := by rfl

/-- Linear isometric inclusion `U ↦ (0, U)` of `zeroSumSubmodule L` into `CemState Ω L`. -/
def cemInrLI {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :
    zeroSumSubmodule L →ₗᵢ[ℝ] CemState Ω L where
  toFun U := WithLp.toLp 2 (0, U)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' U := WithLp.norm_toLp_snd 2 (W1p volume Ω 2) (zeroSumSubmodule L) U

@[simp, grind =]
theorem cemInrLI_fst {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (U : zeroSumSubmodule L) : (cemInrLI Ω L U).fst = 0 := by rfl

@[simp, grind =]
theorem cemInrLI_snd {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ)
    (U : zeroSumSubmodule L) : (cemInrLI Ω L U).snd = U := by rfl

/-- Every state `X ∈ CemState Ω L` decomposes as `cemInlLI Ω L X.fst + cemInrLI Ω L X.snd`. -/
theorem cemState_eq_inl_add_inr {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {L : ℕ}
    (X : CemState Ω L) :
    X = cemInlLI Ω L X.fst + cemInrLI Ω L X.snd := by
  apply WithLp.ofLp_injective 2; ext <;> simp

/-- Continuous linear evaluation `X ↦ (X.snd : ℝ^L) ℓ` of the `ℓ`-th electrode voltage. -/
def cemElectrodeCoordL {d L : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) :
    CemState Ω L →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) ℓ).comp
    ((zeroSumSubmodule L).subtypeL.comp (cemVoltageProjL Ω L))

@[simp, grind =]
theorem cemElectrodeCoordL_apply {d L : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L)
    (X : CemState Ω L) :
    cemElectrodeCoordL Ω ℓ X = (X.snd : EuclideanSpace ℝ (Fin L)) ℓ := by rfl

variable {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Continuous linear potential-gap operator `(u, U) ↦ γ_{e_ℓ} u - const(U_ℓ)` into
`L²(e_ℓ, σ_∂ ⌞ e_ℓ)` on the `ℓ`-th electrode. -/
def cemElectrodeGapL (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) :
    CemState Ω L →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) :=
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  (partialBoundaryTraceL hd hΩ (e ℓ)).comp (cemPotentialProjL Ω L) -
    (Lp.constL 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
      ℝ).comp (cemElectrodeCoordL Ω ℓ)

/-- Definitional unfolding of `cemElectrodeGapL`. -/
theorem cemElectrodeGapL_def (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) :
    cemElectrodeGapL hd hΩ e ℓ =
      (have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
      (partialBoundaryTraceL hd hΩ (e ℓ)).comp (cemPotentialProjL Ω L) -
        (Lp.constL 2
          ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
          ℝ).comp (cemElectrodeCoordL Ω ℓ)) := by rfl

/-- Pointwise evaluation of `cemElectrodeGapL`. -/
@[simp, grind =]
theorem cemElectrodeGapL_apply (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L)
    (X : CemState Ω L) :
    cemElectrodeGapL hd hΩ e ℓ X =
      (have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ;
      partialBoundaryTraceL hd hΩ (e ℓ) X.fst -
        Lp.const 2
          ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
          ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)) := by rfl

/-- Almost-everywhere representative of `cemElectrodeGapL` on `e ℓ`. -/
theorem cemElectrodeGapL_ae_eq (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L)
    (X : CemState Ω L) :
    (cemElectrodeGapL hd hΩ e ℓ X : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)]
      fun x ↦ partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
        (X.snd : EuclideanSpace ℝ (Fin L)) ℓ := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  rw [cemElectrodeGapL_apply]
  filter_upwards [Lp.coeFn_sub (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)
      (Lp.const 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
        ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)),
    Lp.coeFn_const 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
      ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, Function.const_apply]

/-- Evaluating `cemElectrodeGapL` on a pure potential state `(u, 0)` yields the electrode trace. -/
theorem cemElectrodeGapL_cemInlLI (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L)
    (u : W1p volume Ω 2) :
    cemElectrodeGapL hd hΩ e ℓ (cemInlLI Ω L u) = partialBoundaryTraceL hd hΩ (e ℓ) u := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ; simp

/-- Evaluating `cemElectrodeGapL` on a pure grounded voltage state `(0, U)` yields `-U_ℓ`. -/
theorem cemElectrodeGapL_cemInrLI (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L)
    (U : zeroSumSubmodule L) :
    cemElectrodeGapL hd hΩ e ℓ (cemInrLI Ω L U) =
      (have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ;
      -Lp.const 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
        ((U : EuclideanSpace ℝ (Fin L)) ℓ)) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ; simp

omit hd hΩ in
/-- Interior weighted gradient bilinear form `(u, v) ↦ ∫_Ω σ(x) ⟪∇u(x), ∇v(x)⟫ dx` for any
`σ ∈ L^∞(Ω)`. -/
def cemInteriorFormL {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin d)) hσ).bilinearComp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

omit hd hΩ in
/-- Definitional unfolding of `cemInteriorFormL`. -/
theorem cemInteriorFormL_def {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    cemInteriorFormL hσ =
      (weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin d)) hσ).bilinearComp
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

omit hd hΩ in
@[simp, grind =]
theorem cemInteriorFormL_apply {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    cemInteriorFormL hσ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [cemInteriorFormL_def, ContinuousLinearMap.bilinearComp_apply,
    W1p.gradientL_apply, W1p.gradientL_apply, weightedLpInnerFormL_apply]

omit hd hΩ in
/-- Symmetry of `cemInteriorFormL`. -/
theorem cemInteriorFormL_symm {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    cemInteriorFormL hσ u v = cemInteriorFormL hσ v u := by
  rw [cemInteriorFormL_apply, cemInteriorFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm]

/-- Electrode contact-impedance bilinear form
`∑ ℓ, (z ℓ)⁻¹ ⟪cemElectrodeGapL ℓ X, cemElectrodeGapL ℓ Y⟫_{L²(e_ℓ)}` on `CemState Ω L`. -/
def cemContactFormL (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) :
    CemState Ω L →L[ℝ] CemState Ω L →L[ℝ] ℝ :=
  ∑ ℓ : Fin L, (z ℓ)⁻¹ •
    (innerSL ℝ).bilinearComp (cemElectrodeGapL hd hΩ e ℓ) (cemElectrodeGapL hd hΩ e ℓ)

/-- Definitional unfolding of `cemContactFormL`. -/
theorem cemContactFormL_def (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) :
    cemContactFormL hd hΩ e z =
      ∑ ℓ : Fin L, (z ℓ)⁻¹ •
        (innerSL ℝ).bilinearComp (cemElectrodeGapL hd hΩ e ℓ) (cemElectrodeGapL hd hΩ e ℓ) := by rfl

/-- Inner-product evaluation of `cemContactFormL`. -/
theorem cemContactFormL_eq_sum_inner (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X Y : CemState Ω L) :
    cemContactFormL hd hΩ e z X Y =
      ∑ ℓ : Fin L, (z ℓ)⁻¹ * ⟪cemElectrodeGapL hd hΩ e ℓ X, cemElectrodeGapL hd hΩ e ℓ Y⟫_ℝ := by
  rw [cemContactFormL_def, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ rfl

@[simp, grind =]
theorem cemContactFormL_apply (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X Y : CemState Ω L) :
    cemContactFormL hd hΩ e z X Y =
      ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
            (X.snd : EuclideanSpace ℝ (Fin L)) ℓ) *
          (partialBoundaryTraceL hd hΩ (e ℓ) Y.fst x -
            (Y.snd : EuclideanSpace ℝ (Fin L)) ℓ)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
  rw [cemContactFormL_eq_sum_inner]
  refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((z ℓ)⁻¹ * ·) ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cemElectrodeGapL_ae_eq hd hΩ e ℓ X, cemElectrodeGapL_ae_eq hd hΩ e ℓ Y]
    with x hx hy
  rw [RCLike.inner_apply, RCLike.conj_to_real, hx, hy, mul_comm]

/-- Symmetry of `cemContactFormL`. -/
theorem cemContactFormL_symm (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X Y : CemState Ω L) :
    cemContactFormL hd hΩ e z X Y = cemContactFormL hd hΩ e z Y X := by
  rw [cemContactFormL_eq_sum_inner, cemContactFormL_eq_sum_inner]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm]

/-- The Somersalo--Cheney--Isaacson complete-electrode symmetric continuous bilinear form `B_σ` on
`CemState Ω L`. -/
def cemBilinearFormL (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    CemState Ω L →L[ℝ] CemState Ω L →L[ℝ] ℝ :=
  (cemInteriorFormL hσ).bilinearComp (cemPotentialProjL Ω L) (cemPotentialProjL Ω L) +
    cemContactFormL hd hΩ e z

/-- Definitional unfolding of `cemBilinearFormL`. -/
theorem cemBilinearFormL_def (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    cemBilinearFormL hd hΩ e z hσ =
      (cemInteriorFormL hσ).bilinearComp (cemPotentialProjL Ω L) (cemPotentialProjL Ω L) +
        cemContactFormL hd hΩ e z := by rfl

/-- Decomposition of `cemBilinearFormL` into `cemInteriorFormL` plus gap inner products. -/
theorem cemBilinearFormL_eq_interior_add_sum_inner (e : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : CemState Ω L) :
    cemBilinearFormL hd hΩ e z hσ X Y =
      cemInteriorFormL hσ X.fst Y.fst +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ⟪cemElectrodeGapL hd hΩ e ℓ X, cemElectrodeGapL hd hΩ e ℓ Y⟫_ℝ := by
  change cemInteriorFormL hσ X.fst Y.fst + cemContactFormL hd hΩ e z X Y = _
  rw [cemContactFormL_eq_sum_inner]

/-- Pointwise integral evaluation of `cemBilinearFormL`. -/
@[simp, grind =]
theorem cemBilinearFormL_apply (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : CemState Ω L) :
    cemBilinearFormL hd hΩ e z hσ X Y =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        σ x * ⟪W1p.gradient X.fst x, W1p.gradient Y.fst x⟫_ℝ) +
      ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
            (X.snd : EuclideanSpace ℝ (Fin L)) ℓ) *
          (partialBoundaryTraceL hd hΩ (e ℓ) Y.fst x -
            (Y.snd : EuclideanSpace ℝ (Fin L)) ℓ)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
  change cemInteriorFormL hσ X.fst Y.fst + cemContactFormL hd hΩ e z X Y = _
  rw [cemInteriorFormL_apply, cemContactFormL_apply]

/-- Symmetry of `cemBilinearFormL`. -/
theorem cemBilinearFormL_symm (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : CemState Ω L) :
    cemBilinearFormL hd hΩ e z hσ X Y = cemBilinearFormL hd hΩ e z hσ Y X := by
  rw [cemBilinearFormL_eq_interior_add_sum_inner, cemBilinearFormL_eq_interior_add_sum_inner,
    cemInteriorFormL_symm]
  refine congrArg (cemInteriorFormL hσ Y.fst X.fst + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [real_inner_comm]

/-- Operator-norm continuity bound `|B_σ(X, Y)| ≤ ‖B_σ‖ * ‖X‖ * ‖Y‖`. -/
theorem abs_cemBilinearFormL_le (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : CemState Ω L) :
    |cemBilinearFormL hd hΩ e z hσ X Y| ≤
      ‖cemBilinearFormL hd hΩ e z hσ‖ * ‖X‖ * ‖Y‖ := by
  simpa only [Real.norm_eq_abs] using (cemBilinearFormL hd hΩ e z hσ).le_opNorm₂ X Y

/-- Diagonal nonnegativity of `cemBilinearFormL` whenever `σ ≥ 0` a.e. on `Ω` and `z ℓ ≥ 0` for
every `ℓ : Fin L`. -/
theorem cemBilinearFormL_self_nonneg (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) {z : Fin L → ℝ}
    (hz : ∀ ℓ : Fin L, 0 ≤ z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hσ_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ σ x)
    (X : CemState Ω L) :
    0 ≤ cemBilinearFormL hd hΩ e z hσ X X := by
  rw [cemBilinearFormL_eq_interior_add_sum_inner, cemInteriorFormL_apply]
  refine add_nonneg (integral_nonneg_of_ae (hσ_nn.mono fun _ hx ↦
    mul_nonneg hx real_inner_self_nonneg)) (Finset.sum_nonneg fun ℓ _ ↦
    mul_nonneg (inv_nonneg.mpr (hz ℓ)) real_inner_self_nonneg)

omit hd hΩ in
/-- Continuous linear current forcing functional `ℓ_I(v, W) = ⟪I, W⟫_ℝ = ∑ ℓ, I_ℓ W_ℓ` on
`CemState Ω L`. -/
def cemCurrentForcingL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (I : zeroSumSubmodule L) :
    StrongDual ℝ (CemState Ω L) :=
  (innerSL ℝ I).comp (cemVoltageProjL Ω L)

omit hd hΩ in
/-- Definitional unfolding of `cemCurrentForcingL`. -/
theorem cemCurrentForcingL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (I : zeroSumSubmodule L) :
    cemCurrentForcingL Ω I = (innerSL ℝ I).comp (cemVoltageProjL Ω L) := by rfl

omit hd hΩ in
/-- Inner-product evaluation `cemCurrentForcingL Ω I Y = ⟪I, Y.snd⟫_ℝ`. -/
theorem cemCurrentForcingL_eq_inner (Ω : Opens (EuclideanSpace ℝ (Fin d))) (I : zeroSumSubmodule L)
    (Y : CemState Ω L) : cemCurrentForcingL Ω I Y = ⟪I, Y.snd⟫_ℝ := by rfl

omit hd hΩ in
/-- Riesz representation of `cemCurrentForcingL Ω I` by `cemInrLI Ω L I` in `CemState Ω L`. -/
theorem cemCurrentForcingL_eq_state_inner (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (I : zeroSumSubmodule L) (Y : CemState Ω L) :
    cemCurrentForcingL Ω I Y = ⟪cemInrLI Ω L I, Y⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, cemInrLI_fst, cemInrLI_snd,
    inner_zero_left, zero_add]; rfl

omit hd hΩ in
@[simp, grind =]
theorem cemCurrentForcingL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (I : zeroSumSubmodule L)
    (Y : CemState Ω L) :
    cemCurrentForcingL Ω I Y =
      ∑ ℓ : Fin L, (I : EuclideanSpace ℝ (Fin L)) ℓ * (Y.snd : EuclideanSpace ℝ (Fin L)) ℓ := by
  rw [cemCurrentForcingL_eq_inner, Submodule.coe_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

omit hd hΩ in
/-- Exact dual operator norm `‖cemCurrentForcingL Ω I‖ = ‖I‖`. -/
@[simp, grind =]
theorem opNorm_cemCurrentForcingL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (I : zeroSumSubmodule L) :
    ‖cemCurrentForcingL Ω I‖ = ‖I‖ := by
  have heq : cemCurrentForcingL Ω I = innerSL ℝ (cemInrLI Ω L I) := by
    ext Y; exact cemCurrentForcingL_eq_state_inner Ω I Y
  rw [heq, innerSL_apply_norm, (cemInrLI Ω L).norm_map]

/-- Electrode shunt current vector `J(u, U) ∈ ℝ^L` with components
`J_ℓ = (z ℓ)⁻¹ * ∫_{e_ℓ} (U_ℓ - γ_{e_ℓ} u) dσ_∂`. -/
def cemElectrodeCurrent (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X : CemState Ω L) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun ℓ : Fin L ↦
    (z ℓ)⁻¹ * ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
      partialBoundaryTraceL hd hΩ (e ℓ) X.fst x)
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))

/-- Definitional unfolding of `cemElectrodeCurrent`. -/
theorem cemElectrodeCurrent_def (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X : CemState Ω L) :
    cemElectrodeCurrent hd hΩ e z X =
      WithLp.toLp 2 fun ℓ : Fin L ↦
        (z ℓ)⁻¹ * ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
          partialBoundaryTraceL hd hΩ (e ℓ) X.fst x)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by rfl

@[simp, grind =]
theorem cemElectrodeCurrent_apply (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X : CemState Ω L) (ℓ : Fin L) :
    cemElectrodeCurrent hd hΩ e z X ℓ =
      (z ℓ)⁻¹ * ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
        partialBoundaryTraceL hd hΩ (e ℓ) X.fst x)
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by rfl

/-- Expression of `cemElectrodeCurrent` in terms of `boundaryIntegralL` and electrode surface
measure. -/
theorem cemElectrodeCurrent_eq_sub_boundaryIntegralL (e : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin L → ℝ) (X : CemState Ω L) (ℓ : Fin L) :
    cemElectrodeCurrent hd hΩ e z X ℓ =
      (z ℓ)⁻¹ * ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ)).toReal *
        (X.snd : EuclideanSpace ℝ (Fin L)) ℓ - boundaryIntegralL hd hΩ (e ℓ) X.fst) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  rw [cemElectrodeCurrent_apply, boundaryIntegralL_apply]
  have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦
      (X.snd : EuclideanSpace ℝ (Fin L)) ℓ)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) :=
    integrable_const _
  have hint2 : Integrable (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) :=
    (Lp.memLp (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)).integrable one_le_two
  rw [integral_sub hint1 hint2, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    smul_eq_mul]

end VariationalForm

/-! ### Section 4: Variational Decoupling and Recovery of All Three Boundary Conditions -/

section VariationalDecoupling

private lemma integral_diff_mul_diff_lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f g : Lp ℝ 2 μ) (a b : ℝ) :
    ∫ x, (f x - a) * (g x - b) ∂μ =
      -(∫ x, (a - f x) * g x ∂μ) + b * ∫ x, (a - f x) ∂μ := by
  have h1 : Integrable (fun x ↦ -((a - f x) * g x)) μ :=
    (((memLp_const a).sub (Lp.memLp f)).integrable_mul (Lp.memLp g)).neg
  have h2 : Integrable (fun x ↦ b * (a - f x)) μ :=
    (((memLp_const a).sub (Lp.memLp f)).integrable one_le_two).const_mul b
  have hcongr : ∫ x, (f x - a) * (g x - b) ∂μ =
      ∫ x, (-((a - f x) * g x) + b * (a - f x)) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hcongr, integral_add h1 h2, integral_neg, integral_const_mul]

private lemma integral_lp2_mul_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : α → ℝ) {g : Lp ℝ 2 μ} (hg : g = 0) :
    ∫ x, h x * g x ∂μ = 0 := by
  have hae : (fun x ↦ h x * g x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg ▸ Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

private lemma cemInteriorFormL_zero_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) (hv : W1p.gradient v = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ = 0 := by
  rw [← cemInteriorFormL_apply hσ u v, cemInteriorFormL_def, ContinuousLinearMap.bilinearComp_apply,
    W1p.gradientL_apply, W1p.gradientL_apply, hv, map_zero]

variable {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
  {σ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- **Combined weak Robin shunt & insulation identity**: every weak CEM solution `X = (u, U)`
satisfies `∫_Ω σ ⟪∇u, ∇v⟫ = ∑ ℓ, (z ℓ)⁻¹ ∫_{e_ℓ} (U_ℓ - γ_{e_ℓ} u) γ_{e_ℓ} v dσ_∂` for all
`v ∈ W^{1,2}(Ω)`. -/
theorem cem_boundary_shunt_insulation {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y)
    (v : W1p volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient X.fst x, W1p.gradient v x⟫_ℝ) =
    ∑ ℓ : Fin L, (z ℓ)⁻¹ *
      ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
          partialBoundaryTraceL hd hΩ (e ℓ) X.fst x) *
        partialBoundaryTraceL hd hΩ (e ℓ) v x
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have htest := hX (cemInlLI Ω L v)
  have hrhs : cemCurrentForcingL Ω I (cemInlLI Ω L v) = 0 := by
    rw [cemCurrentForcingL_eq_inner, cemInlLI_snd, inner_zero_right]
  rw [cemBilinearFormL_apply, cemInlLI_fst, cemInlLI_snd, hrhs] at htest
  have hsum : (∑ ℓ : Fin L, (z ℓ)⁻¹ *
      ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
          (X.snd : EuclideanSpace ℝ (Fin L)) ℓ) *
        (partialBoundaryTraceL hd hΩ (e ℓ) v x - ((0 : zeroSumSubmodule L) :
          EuclideanSpace ℝ (Fin L)) ℓ)
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))) =
      -∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
            partialBoundaryTraceL hd hΩ (e ℓ) X.fst x) *
          partialBoundaryTraceL hd hΩ (e ℓ) v x
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_diff_mul_diff_lp2 (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)
      (partialBoundaryTraceL hd hΩ (e ℓ) v) ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)
      (((0 : zeroSumSubmodule L) : EuclideanSpace ℝ (Fin L)) ℓ)]
    simp [mul_neg]
  linarith

/-- **Interior weak divergence equation**: every weak CEM solution `X = (u, U)` satisfies
`∫_Ω σ ⟪∇u, ∇v⟫ = 0` for all `v ∈ W^{1,2}_0(Ω)`. -/
theorem cem_interior_weak_divergence {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y)
    {v : W1p volume Ω 2} (hv : v ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient X.fst x, W1p.gradient v x⟫_ℝ = 0 := by
  rw [cem_boundary_shunt_insulation hd hΩ e z hσ hX v]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have htr : partialBoundaryTraceL hd hΩ (e ℓ) v = 0 :=
    (mem_scalarMixedDirichletSubmodule_iff hd hΩ (e ℓ) v).mp
      (w1p0Submodule_le_scalarMixedDirichletSubmodule hd hΩ (e ℓ) hv)
  rw [integral_lp2_mul_zero _ htr, mul_zero]

/-- **Weak inter-electrode insulation**: for any `v ∈ W^{1,2}(Ω)` whose boundary trace vanishes on
every electrode patch `e ℓ`, `∫_Ω σ ⟪∇u, ∇v⟫ = 0`. -/
theorem cem_insulation_of_trace_zero_on_electrodes {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y)
    {v : W1p volume Ω 2} (hv : ∀ ℓ : Fin L, partialBoundaryTraceL hd hΩ (e ℓ) v = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient X.fst x, W1p.gradient v x⟫_ℝ = 0 := by
  rw [cem_boundary_shunt_insulation hd hΩ e z hσ hX v]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [integral_lp2_mul_zero _ (hv ℓ), mul_zero]

/-- **Single-electrode weak shunt relation**: for any `v ∈ W^{1,2}(Ω)` vanishing on all electrodes
`e j` with `j ≠ ℓ`, `∫_Ω σ ⟪∇u, ∇v⟫ = (z ℓ)⁻¹ ∫_{e_ℓ} (U_ℓ - γ_{e_ℓ} u) γ_{e_ℓ} v dσ_∂`. -/
theorem cem_single_electrode_shunt {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y)
    (ℓ : Fin L) {v : W1p volume Ω 2}
    (hv : ∀ j : Fin L, j ≠ ℓ → partialBoundaryTraceL hd hΩ (e j) v = 0) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ x * ⟪W1p.gradient X.fst x, W1p.gradient v x⟫_ℝ) =
    (z ℓ)⁻¹ * ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
        partialBoundaryTraceL hd hΩ (e ℓ) X.fst x) *
      partialBoundaryTraceL hd hΩ (e ℓ) v x
      ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
  rw [cem_boundary_shunt_insulation hd hΩ e z hσ hX v]
  refine Finset.sum_eq_single ℓ (fun j _ hj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ ℓ) hnot)
  rw [integral_lp2_mul_zero _ (hv j hj), mul_zero]

/-- **Automatic Kirchhoff conservation of electrode shunt currents**: testing the CEM variational
equation against `(constW1p 1, 0)` forces `∑ ℓ, cemElectrodeCurrent ℓ = 0`. -/
theorem cemElectrodeCurrent_mem_zeroSumSubmodule {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y) :
    cemElectrodeCurrent hd hΩ e z X ∈ zeroSumSubmodule L := by
  rw [mem_zeroSumSubmodule_iff]
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hshunt := cem_boundary_shunt_insulation hd hΩ e z hσ hX (constW1p hfin 1)
  rw [cemInteriorFormL_zero_right hσ X.fst (constW1p hfin 1) (gradient_constW1p hfin 1)] at hshunt
  refine Eq.trans ?_ hshunt.symm
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [cemElectrodeCurrent_apply]
  refine congrArg ((z ℓ)⁻¹ * ·) (integral_congr_ae ?_)
  have htr : (partialBoundaryTraceL hd hΩ (e ℓ) (constW1p hfin 1) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)] fun _ ↦ 1 :=
    (partialBoundaryTraceL_ae_eq hd hΩ (e ℓ) (constW1p hfin 1)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin 1))
  filter_upwards [htr] with x hx
  rw [hx, mul_one]

/-- **Componentwise electrode total-current law**: for any weak CEM solution `X = (u, U)` driven by
`I ∈ zeroSumSubmodule L`, `(z ℓ)⁻¹ ∫_{e_ℓ} (U_ℓ - γ_{e_ℓ} u) dσ_∂ = I_ℓ` holds on **every**
electrode `ℓ : Fin L`. -/
theorem cemElectrodeCurrent_eq_of_variational {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y) :
    cemElectrodeCurrent hd hΩ e z X = (I : EuclideanSpace ℝ (Fin L)) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let Jsub : zeroSumSubmodule L :=
    ⟨cemElectrodeCurrent hd hΩ e z X, cemElectrodeCurrent_mem_zeroSumSubmodule hd hΩ e z hσ hX⟩
  have hgrad0 : W1p.gradient (0 : W1p volume Ω 2) = 0 :=
    (W1p.gradientL_apply (0 : W1p volume Ω 2)).symm.trans (map_zero W1p.gradientL)
  have hpair : ∀ W : zeroSumSubmodule L, ⟪Jsub - I, W⟫_ℝ = 0 := fun W ↦ by
    have htest := hX (cemInrLI Ω L W)
    rw [cemBilinearFormL_apply, cemInrLI_fst, cemInrLI_snd,
      cemInteriorFormL_zero_right hσ X.fst 0 hgrad0, zero_add,
      cemCurrentForcingL_eq_inner, cemInrLI_snd] at htest
    have hsum : (∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
            (X.snd : EuclideanSpace ℝ (Fin L)) ℓ) *
          (partialBoundaryTraceL hd hΩ (e ℓ) 0 x - (W : EuclideanSpace ℝ (Fin L)) ℓ)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))) =
        ⟪Jsub, W⟫_ℝ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [integral_diff_mul_diff_lp2 (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)
        (partialBoundaryTraceL hd hΩ (e ℓ) 0) ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)
        ((W : EuclideanSpace ℝ (Fin L)) ℓ),
        integral_lp2_mul_zero _ (map_zero (partialBoundaryTraceL hd hΩ (e ℓ))),
        neg_zero, zero_add, RCLike.inner_apply, RCLike.conj_to_real]
      change (z ℓ)⁻¹ * ((W : EuclideanSpace ℝ (Fin L)) ℓ * _) =
        (W : EuclideanSpace ℝ (Fin L)) ℓ * cemElectrodeCurrent hd hΩ e z X ℓ
      rw [cemElectrodeCurrent_apply]; ring
    rw [hsum] at htest
    rw [inner_sub_left, htest, sub_self]
  have hzero : Jsub - I = 0 := inner_self_eq_zero.mp (hpair (Jsub - I))
  exact congrArg Subtype.val (sub_eq_zero.mp hzero)

/-- **Two-way decoupling equivalence**: `(u, U) ∈ CemState Ω L` solves `B_σ((u, U), Y) = ℓ_I(Y)` for
all `Y` if and only if it satisfies the weak shunt/insulation relation for all `v ∈ W^{1,2}(Ω)` and
the componentwise electrode current identity `cemElectrodeCurrent (u, U) = I`. -/
theorem cem_variational_iff_decoupled {I : zeroSumSubmodule L} (X : CemState Ω L) :
    (∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ X Y = cemCurrentForcingL Ω I Y) ↔
      (∀ v : W1p volume Ω 2,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          σ x * ⟪W1p.gradient X.fst x, W1p.gradient v x⟫_ℝ) =
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
              partialBoundaryTraceL hd hΩ (e ℓ) X.fst x) *
            partialBoundaryTraceL hd hΩ (e ℓ) v x
            ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))) ∧
      cemElectrodeCurrent hd hΩ e z X = (I : EuclideanSpace ℝ (Fin L)) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  refine ⟨fun hX ↦ ⟨cem_boundary_shunt_insulation hd hΩ e z hσ hX,
      cemElectrodeCurrent_eq_of_variational hd hΩ e z hσ hX⟩, ?_⟩
  rintro ⟨hshunt, hcurr⟩ Y
  rw [cemBilinearFormL_apply, cemCurrentForcingL_apply, hshunt Y.fst]
  have hsplit : (∑ ℓ : Fin L, (z ℓ)⁻¹ *
      ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x -
          (X.snd : EuclideanSpace ℝ (Fin L)) ℓ) *
        (partialBoundaryTraceL hd hΩ (e ℓ) Y.fst x -
          (Y.snd : EuclideanSpace ℝ (Fin L)) ℓ)
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))) =
      -(∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ -
            partialBoundaryTraceL hd hΩ (e ℓ) X.fst x) *
          partialBoundaryTraceL hd hΩ (e ℓ) Y.fst x
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))) +
      ∑ ℓ : Fin L, cemElectrodeCurrent hd hΩ e z X ℓ *
        (Y.snd : EuclideanSpace ℝ (Fin L)) ℓ := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_diff_mul_diff_lp2 (partialBoundaryTraceL hd hΩ (e ℓ) X.fst)
      (partialBoundaryTraceL hd hΩ (e ℓ) Y.fst) ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ)
      ((Y.snd : EuclideanSpace ℝ (Fin L)) ℓ), cemElectrodeCurrent_apply]
    ring
  rw [hcurr] at hsplit
  linarith

end VariationalDecoupling

end PaperLib.PDE

end
