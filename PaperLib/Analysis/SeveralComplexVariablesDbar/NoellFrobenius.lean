/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellStratify
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.VectorField

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellChart
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellFlow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Frobenius Integration of Levi-Kernel Distributions and Generic CR Graphs

This module develops real-analytic Frobenius integration of commuting Levi-kernel vector fields into
local holomorphic immersions and real-analytic generic CR graphs along which the pulled-back Levi
form vanishes identically:

1. **Generic CR graphs and adapted bases**: `packCRGraph`, the CR linear-algebra decomposition
   `exists_adapted_cr_basis`, and the tangent-span genericity lemma `crGraph_tangent_span_top`.
2. **General commuting-frame CR-graph integration**:
   `exists_generic_cr_graph_of_commuting_frame` integrates any real-analytic commuting frame of
   Levi-kernel vector fields whose real span contains a nontrivial complex subspace of locally
   non-decreasing dimension via complexified flows, constant-rank holomorphic factorization, and
   real-analytic inversion.
3. **Levi-stratum specialization**: `exists_generic_cr_graph_of_leviStratum_at` and
   `exists_generic_cr_graph_of_leviStratum` apply the general integration theorem to a
   constant-rank stratum `M = st.Y \ st.YNext` of a homogeneous plurisubharmonic polynomial on `ℂ^n`
   with `st.rH < 2 * n`.

## Main declarations

* `PaperLib.Analysis.SeveralComplexVariablesDbar.packCRGraph`, `packCRGraph_def`,
  `packCRGraph_castAdd`, `packCRGraph_natAdd`, `packCRGraph_zero`: graph map
  `(x', y', u) ↦ (x' + i y', u + i h(x', y', u))` and coordinate API.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_adapted_cr_basis`: adapted CR basis of a
  real subspace of a finite-dimensional complex vector space.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.crGraph_tangent_span_top`: complex tangent-span
  genericity for small-slope CR graphs.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_generic_cr_graph_of_commuting_frame`:
  Frobenius integration of a commuting real-analytic frame of Levi-kernel vector fields into a local
  holomorphic immersion `ι` and generic CR graph `h`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_generic_cr_graph_of_leviStratum_at`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_generic_cr_graph_of_leviStratum`:
  specialization to constant-rank strata of homogeneous plurisubharmonic polynomials.

## References

* A. Newlander and L. Nirenberg, *Complex analytic coordinates in almost complex manifolds*, Ann. of
  Math. (2) **65** (1957), 391–404.
* E. Bishop, *Differentiable manifolds in complex Euclidean space*, Duke Math. J. **32** (1965),
  1–21.
* M. S. Baouendi and L. P. Rothschild, *Normal forms for generic manifolds and holomorphic extension
  of CR functions*, J. Differential Geom. **25** (1987), 431–467.
* A. Boggess, *CR Manifolds and the Tangential Cauchy–Riemann Complex*, CRC Press, 2017.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff

namespace PaperLib.Analysis.SeveralComplexVariablesDbar

open Complex PaperLib.Analysis.Analytic

/-- Graph embedding `(x', y', u) ↦ (x' + i y', u + i h(x', y', u))` from
`ℝ^p × ℝ^p × ℝ^q` into `ℂ^{p + q}`. -/
public noncomputable def packCRGraph {p q : ℕ}
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ))
    (t : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) : Fin (p + q) → ℂ :=
  Fin.append
    (fun a : Fin p ↦ (t.1 a : ℂ) + I * (t.2.1 a : ℂ))
    (fun b : Fin q ↦ (t.2.2 b : ℂ) + I * (h t b : ℂ))

/-- Definitional unfolding of `packCRGraph`. -/
public theorem packCRGraph_def {p q : ℕ}
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ))
    (t : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) :
    packCRGraph h t =
      Fin.append
        (fun a : Fin p ↦ (t.1 a : ℂ) + I * (t.2.1 a : ℂ))
        (fun b : Fin q ↦ (t.2.2 b : ℂ) + I * (h t b : ℂ)) := by
  unfold packCRGraph; rfl

/-- Head coordinates of `packCRGraph`. -/
@[simp] public theorem packCRGraph_castAdd {p q : ℕ}
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ))
    (t : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) (a : Fin p) :
    packCRGraph h t (Fin.castAdd q a) = (t.1 a : ℂ) + I * (t.2.1 a : ℂ) := by
  simp [packCRGraph, Fin.append_left]

/-- Tail coordinates of `packCRGraph`. -/
@[simp] public theorem packCRGraph_natAdd {p q : ℕ}
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ))
    (t : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) (b : Fin q) :
    packCRGraph h t (Fin.natAdd p b) = (t.2.2 b : ℂ) + I * (h t b : ℂ) := by
  simp [packCRGraph, Fin.append_right]

/-- `packCRGraph h 0 = 0` whenever `h 0 = 0`. -/
@[simp] public theorem packCRGraph_zero {p q : ℕ}
    {h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)} (h0 : h 0 = 0) :
    packCRGraph h 0 = 0 := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [packCRGraph_castAdd]
  · simp [packCRGraph_natAdd, h0]


/-! ### Complexified flow, constant-rank factorization, and generic CR graphs -/

/-- The `ℂ`-linear map `(Fin (2 * n) → ℂ) →L[ℂ] (Fin n → ℂ)` sending
`w ↦ (w_{2j} + i w_{2j+1})_j`. -/
private noncomputable def toComplexLin (n : ℕ) :
    (Fin (2 * n) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin n ↦
    ContinuousLinearMap.proj (R := ℂ) ⟨2 * j.1, by omega⟩ +
      I • ContinuousLinearMap.proj (R := ℂ) ⟨2 * j.1 + 1, by omega⟩

/-- On real vectors `ofRealPi x`, `toComplexLin` recovers `(realCoordsCLE n).symm x`. -/
private lemma toComplexLin_ofRealPi {n : ℕ} (x : Fin (2 * n) → ℝ) :
    (EuclideanSpace.equiv (Fin n) ℂ).symm (toComplexLin n (ofRealPi x)) =
      (realCoordsCLE n).symm x := by
  apply (realCoordsCLE n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext k
  let j : Fin n := ⟨k.1 / 2, by omega⟩
  by_cases hk : k.1 % 2 = 0
  · have hkeq : k = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkeq, realCoordsCLE_even]
    simp [toComplexLin]
  · have hkeq : k = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkeq, realCoordsCLE_odd]
    simp [toComplexLin]

/-- Adapted CR basis decomposition for a real subspace `V` of a finite-dimensional complex vector
space `E` with maximal complex subspace `H = V ∩ i V`: `finrank ℝ H = 2 * p`,
`finrank ℝ V = 2 * p + q`, and there exists an `ℝ`-basis `{w_a, e_b, i w_a}` of `V` such that
`{w_a, e_b}` is `ℂ`-linearly independent. -/
public theorem exists_adapted_cr_basis {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {s hdim : ℕ}
    (V : Submodule ℝ E) (hV_dim : Module.finrank ℝ V = s)
    (hH_dim : Module.finrank ℝ
      ↥(V ⊓ V.map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ)) = hdim) :
    ∃ (p q : ℕ) (w : Fin p → E) (e : Fin q → E),
      hdim = 2 * p ∧ s = 2 * p + q ∧
      (∀ a, w a ∈ V ∧ I • w a ∈ V) ∧
      (∀ b, e b ∈ V) ∧
      LinearIndependent ℂ (Fin.append w e) ∧
      LinearIndependent ℝ (Fin.append (Fin.append w e) (fun a ↦ I • w a)) := by
  classical
  let mulI : E →ₗ[ℝ] E := (LinearMap.lsmul ℂ E I).restrictScalars ℝ
  let H_real : Submodule ℝ E := V ⊓ V.map mulI
  have hH_I : ∀ z ∈ H_real, I • z ∈ H_real := by
    rintro z ⟨hzV, ⟨u, huV, hu_eq⟩⟩
    refine ⟨?_, ⟨z, hzV, rfl⟩⟩
    have h1 : I • z = -u := by
      rw [← hu_eq]; change I • (I • u) = -u; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    exact h1 ▸ V.neg_mem huV
  let H_C : Submodule ℂ E :=
    { carrier := (H_real : Set E)
      add_mem' := H_real.add_mem'
      zero_mem' := H_real.zero_mem'
      smul_mem' := fun c z hz ↦ by
        have hdecomp : c • z = c.re • z + c.im • (I • z) := by
          have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := by
            simpa [mul_comm] using (Complex.re_add_im c).symm
          conv_lhs => rw [hc]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        exact hdecomp ▸
          H_real.add_mem (H_real.smul_mem c.re hz) (H_real.smul_mem c.im (hH_I z hz)) }
  let p : ℕ := Module.finrank ℂ H_C
  have hp_eq : hdim = 2 * p := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ H_C
    rw [Complex.finrank_real_complex] at h1
    have h2 : Module.finrank ℝ H_C = Module.finrank ℝ H_real := rfl
    have h3 : Module.finrank ℝ H_real = hdim := hH_dim
    omega
  have hle_s : 2 * p ≤ s :=
    (hp_eq ▸ hH_dim ▸ hV_dim ▸ Submodule.finrank_mono (inf_le_left : H_real ≤ V))
  let q : ℕ := s - 2 * p
  have hs_eq : s = 2 * p + q := by omega
  let bH := Module.finBasis ℂ H_C
  let w : Fin p → E := fun a ↦ (bH a).1
  have hw_mem : ∀ a, w a ∈ V ∧ I • w a ∈ V := fun a ↦ ⟨(bH a).2.1, (hH_I _ (bH a).2).1⟩
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl (H_real.comap V.subtype)
  let W_amb : Submodule ℝ E := W.map V.subtype
  have hW_le : W_amb ≤ V := Submodule.map_subtype_le V W
  have hW_disj : Disjoint H_real W_amb := by
    rw [Submodule.disjoint_def]
    rintro z hzH ⟨⟨z', hz'V⟩, hz'W, rfl⟩
    have hmem : (⟨z', hz'V⟩ : V) ∈ H_real.comap V.subtype ⊓ W := ⟨hzH, hz'W⟩
    rw [hW_compl.inf_eq_bot] at hmem; exact congrArg Subtype.val hmem
  have hW_dim : Module.finrank ℝ W_amb = q := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (H_real.comap V.subtype) W
    rw [hW_compl.sup_eq_top, hW_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    have hmap : (H_real.comap V.subtype).map V.subtype = H_real :=
      (Submodule.map_comap_subtype V H_real).trans (inf_eq_right.mpr inf_le_left)
    have hdim_eq := (Submodule.equivMapOfInjective V.subtype Subtype.val_injective
      (H_real.comap V.subtype)).finrank_eq
    rw [hmap] at hdim_eq
    have h2 : Module.finrank ℝ W_amb = Module.finrank ℝ W :=
      (Submodule.equivMapOfInjective V.subtype Subtype.val_injective W).finrank_eq.symm
    have h3 : Module.finrank ℝ H_real = hdim := hH_dim
    omega
  let bW := Module.finBasisOfFinrankEq ℝ W_amb hW_dim
  let e : Fin q → E := fun b ↦ (bW b).1
  have he_mem : ∀ b, e b ∈ V := fun b ↦ hW_le (bW b).2
  have hwe_C : LinearIndependent ℂ (Fin.append w e) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ a : Fin p, c (Fin.castAdd q a) • w a) +
        (∑ b : Fin q, c (Fin.natAdd p b) • e b) = 0 := by
      simpa [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hc
    have hsplit_re_im :
        ((∑ a : Fin p, c (Fin.castAdd q a) • w a) +
          ∑ b : Fin q, (c (Fin.natAdd p b)).re • e b) =
        -(I • ∑ b : Fin q, (c (Fin.natAdd p b)).im • e b) := by
      have h2 : ∑ b : Fin q, c (Fin.natAdd p b) • e b =
          (∑ b : Fin q, (c (Fin.natAdd p b)).re • e b) +
            I • ∑ b : Fin q, (c (Fin.natAdd p b)).im • e b := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hc_b : c (Fin.natAdd p b) =
            (c (Fin.natAdd p b)).re + I * (c (Fin.natAdd p b)).im := by
          rw [mul_comm]; exact (Complex.re_add_im _).symm
        conv_lhs => rw [hc_b]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      rw [h2, ← add_assoc] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit
    let v_im : E := ∑ b : Fin q, (c (Fin.natAdd p b)).im • e b
    have hv_im_W : v_im ∈ W_amb := W_amb.sum_mem fun b _ ↦ W_amb.smul_mem _ (bW b).2
    have hIv_im_V : I • v_im ∈ V := by
      have hL_V : (∑ a : Fin p, c (Fin.castAdd q a) • w a) +
          ∑ b : Fin q, (c (Fin.natAdd p b)).re • e b ∈ V :=
        V.add_mem (H_C.sum_mem fun a _ ↦ H_C.smul_mem _ (bH a).2).1
          (V.sum_mem fun b _ ↦ V.smul_mem _ (he_mem b))
      rw [hsplit_re_im] at hL_V; simpa using V.neg_mem hL_V
    have hv_im_H : v_im ∈ H_real := by
      refine ⟨hW_le hv_im_W, ⟨-(I • v_im), V.neg_mem hIv_im_V, ?_⟩⟩
      change I • (-(I • v_im)) = v_im
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hv_im_0 := Submodule.disjoint_def.mp hW_disj v_im hv_im_H hv_im_W
    have him0 : ∀ b : Fin q, (c (Fin.natAdd p b)).im = 0 := fun b ↦
      Fintype.linearIndependent_iff.mp bW.linearIndependent _
        (Subtype.ext (by simpa [v_im, e] using hv_im_0)) b
    let v_re : E := ∑ b : Fin q, (c (Fin.natAdd p b)).re • e b
    have hv_re_W : v_re ∈ W_amb := W_amb.sum_mem fun b _ ↦ W_amb.smul_mem _ (bW b).2
    have hv_re_H : v_re ∈ H_real := by
      change (∑ a : Fin p, c (Fin.castAdd q a) • w a) + v_re = -(I • v_im) at hsplit_re_im
      rw [hv_im_0, smul_zero, neg_zero] at hsplit_re_im
      rw [eq_neg_of_add_eq_zero_right hsplit_re_im]
      exact H_C.neg_mem (H_C.sum_mem fun a _ ↦ H_C.smul_mem _ (bH a).2)
    have hv_re_0 := Submodule.disjoint_def.mp hW_disj v_re hv_re_H hv_re_W
    have hre0 : ∀ b : Fin q, (c (Fin.natAdd p b)).re = 0 := fun b ↦
      Fintype.linearIndependent_iff.mp bW.linearIndependent _
        (Subtype.ext (by simpa [v_re, e] using hv_re_0)) b
    have hw_sum0 : ∑ a : Fin p, c (Fin.castAdd q a) • bH a = 0 := by
      apply Subtype.ext
      have h0 : ∑ b : Fin q, c (Fin.natAdd p b) • e b = 0 := Finset.sum_eq_zero fun b _ ↦ by
        have hcb : c (Fin.natAdd p b) = 0 := Complex.ext (hre0 b) (him0 b)
        rw [hcb, zero_smul]
      simpa [w, h0] using hsplit
    have hc_head := Fintype.linearIndependent_iff.mp bH.linearIndependent _ hw_sum0
    exact Fin.addCases (fun a ↦ hc_head a) (fun b ↦ Complex.ext (hre0 b) (him0 b))
  have hreal_ind : LinearIndependent ℝ (Fin.append (Fin.append w e) (fun a ↦ I • w a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d : Fin (p + q) → ℂ := Fin.append
      (fun a : Fin p ↦ ((c (Fin.castAdd p (Fin.castAdd q a)) : ℂ) +
        I * (c (Fin.natAdd (p + q) a) : ℂ)))
      (fun b : Fin q ↦ (c (Fin.castAdd p (Fin.natAdd p b)) : ℂ))
    have hd_sum : ∑ i : Fin (p + q), d i • Fin.append w e i = 0 := by
      have hc' : (∑ a : Fin p, c (Fin.castAdd p (Fin.castAdd q a)) • w a) +
          (∑ b : Fin q, c (Fin.castAdd p (Fin.natAdd p b)) • e b) +
          (∑ a : Fin p, c (Fin.natAdd (p + q) a) • (I • w a)) = 0 := by
        simpa [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hc
      rw [← hc']
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, d]
      have h1 : ∑ a : Fin p, ((c (Fin.castAdd p (Fin.castAdd q a)) : ℂ) +
            I * (c (Fin.natAdd (p + q) a) : ℂ)) • w a =
          (∑ a : Fin p, c (Fin.castAdd p (Fin.castAdd q a)) • w a) +
            ∑ a : Fin p, c (Fin.natAdd (p + q) a) • (I • w a) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_comm I]
      have h2 : ∑ b : Fin q, (c (Fin.castAdd p (Fin.natAdd p b)) : ℂ) • e b =
          ∑ b : Fin q, c (Fin.castAdd p (Fin.natAdd p b)) • e b :=
        Finset.sum_congr rfl fun b _ ↦ Complex.coe_smul _ _
      rw [h1, h2]; abel
    have hd0 := Fintype.linearIndependent_iff.mp hwe_C d hd_sum
    exact Fin.addCases (Fin.addCases
      (fun a ↦ by simpa [d, Fin.append_left] using congrArg Complex.re (hd0 (Fin.castAdd q a)))
      (fun b ↦ by simpa [d, Fin.append_right] using congrArg Complex.re (hd0 (Fin.natAdd p b))))
      (fun a ↦ by simpa [d, Fin.append_left] using congrArg Complex.im (hd0 (Fin.castAdd q a)))
  exact ⟨p, q, w, e, hp_eq, hs_eq, hw_mem, he_mem, hwe_C, hreal_ind⟩

/-- Complexification of an `ℝ`-linear map `(Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)` to a
`ℂ`-CLM `(Fin a → ℂ) →L[ℂ] (Fin b → ℂ)`. -/
private noncomputable def complexifyLinearMap {a b : ℕ}
    (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) : (Fin a → ℂ) →L[ℂ] (Fin b → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin b ↦
    ∑ i : Fin a, (L (Pi.single i 1) j : ℂ) • ContinuousLinearMap.proj (R := ℂ) i

/-- `complexifyLinearMap L` agrees with `ofRealPi ∘ L` on real vectors `ofRealPi x`. -/
private lemma complexifyLinearMap_ofRealPi {a b : ℕ}
    (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (x : Fin a → ℝ) :
    complexifyLinearMap L (ofRealPi x) = ofRealPi (L x) := by
  ext j
  have hx : x = ∑ i : Fin a, x i • Pi.single i 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [complexifyLinearMap, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, ofRealPi_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Derivative of a real-analytic map agrees on the real slice with the derivative of its
complexification. -/
private lemma fderiv_complexification_ofRealPi {a b : ℕ}
    {f : (Fin a → ℝ) → (Fin b → ℝ)} {fC : (Fin a → ℂ) → (Fin b → ℂ)}
    {x₀ : Fin a → ℝ} {R : ℝ} (_hR : 0 < R)
    (hfC : AnalyticOnNhd ℂ fC (ball (ofRealPi x₀) R))
    (hagree : ∀ x ∈ ball x₀ R, fC (ofRealPi x) = ofRealPi (f x))
    {x : Fin a → ℝ} (hx : x ∈ ball x₀ R) (v : Fin a → ℝ) :
    fderiv ℂ fC (ofRealPi x) (ofRealPi v) = ofRealPi (fderiv ℝ f x v) := by
  have hxC : ofRealPi x ∈ ball (ofRealPi x₀) R := by simpa [mem_ball, dist_ofRealPi] using hx
  let incR : (Fin a → ℝ) →L[ℝ] (Fin a → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)
  let incB : (Fin b → ℝ) →L[ℝ] (Fin b → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)
  have hincR : ∀ y, incR y = ofRealPi y := fun y ↦ by ext i; simp [incR]
  have hincB : ∀ y, incB y = ofRealPi y := fun y ↦ by ext j; simp [incB]
  have hev : (fun y ↦ fC (incR y)) =ᶠ[𝓝 x] (fun y ↦ incB (f y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hincR, hincB, hagree y hy]
  have hd1 : HasFDerivAt (fun y ↦ fC (incR y))
      (((fderiv ℂ fC (ofRealPi x)).restrictScalars ℝ).comp incR) x := by
    have h0 : HasFDerivAt fC ((fderiv ℂ fC (ofRealPi x)).restrictScalars ℝ) (incR x) := by
      rw [hincR]
      exact (hfC (ofRealPi x) hxC).differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact h0.comp x incR.hasFDerivAt
  have hf_diff : DifferentiableAt ℝ f x := by
    let reB : (Fin b → ℂ) →L[ℝ] (Fin b → ℝ) :=
      ContinuousLinearMap.pi fun j ↦ Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)
    have hevf : f =ᶠ[𝓝 x] fun y ↦ reB (fC (incR y)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      ext j; simp [reB, hincR, hagree y hy]
    exact (reB.differentiableAt.comp x hd1.differentiableAt).congr_of_eventuallyEq hevf
  have hd2 : HasFDerivAt (fun y ↦ incB (f y)) (incB.comp (fderiv ℝ f x)) x :=
    incB.hasFDerivAt.comp x hf_diff.hasFDerivAt
  have huniq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hv := congrArg (fun L ↦ L v) huniq
  simpa [hincR, hincB] using hv

/-- If `h` is differentiable at `t` with `‖fderiv ℝ h t‖ < 1 / 2`, then the `p + q` tangent
vectors `fderiv ℝ (packCRGraph h) t (x, 0, u)` (with `(x, u) = e_i`) form a `ℂ`-basis of
`ℂ^{p + q}` and span `ℂ^{p + q}` over `ℂ`. -/
public theorem crGraph_tangent_span_top {p q : ℕ}
    {h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)}
    {t : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)}
    (hh : DifferentiableAt ℝ h t) (hDh : ‖fderiv ℝ h t‖ < (1 : ℝ) / 2) :
    let inc0 : (Fin (p + q) → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) :=
      fun v ↦ (fun a ↦ v (Fin.castAdd q a), 0, fun b ↦ v (Fin.natAdd p b))
    Submodule.span ℂ
      (Set.range fun i ↦ fderiv ℝ (packCRGraph h) t (inc0 (Pi.single i 1))) = ⊤ := by
  intro inc0
  let Dom := (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)
  let tanVec : Fin (p + q) → (Fin (p + q) → ℂ) :=
    fun i ↦ fderiv ℝ (packCRGraph h) t (inc0 (Pi.single i 1))
  have htanVec_formula : ∀ i : Fin (p + q), tanVec i =
      Pi.single i (1 : ℂ) + Fin.append (0 : Fin p → ℂ)
        (fun b ↦ I * ((fderiv ℝ h t (inc0 (Pi.single i 1)) b : ℝ) : ℂ)) := fun i ↦ by
    let p1 (a : Fin p) : Dom →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) a).comp (ContinuousLinearMap.fst ℝ _ _)
    let p2 (a : Fin p) : Dom →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) a).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    let p3 (b : Fin q) : Dom →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) b).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have hd_pack : HasFDerivAt (packCRGraph h)
        (ContinuousLinearMap.pi fun j : Fin (p + q) ↦
          Fin.addCases
            (fun a ↦ Complex.ofRealCLM.comp (p1 a) + (I • Complex.ofRealCLM).comp (p2 a))
            (fun b ↦ Complex.ofRealCLM.comp (p3 b) +
              (I • Complex.ofRealCLM).comp
                ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ h t))) j) t := by
      rw [hasFDerivAt_pi]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)
      · rw [Fin.addCases_left]
        convert (Complex.ofRealCLM.hasFDerivAt.comp t (p1 a).hasFDerivAt).add
          ((I • Complex.ofRealCLM).hasFDerivAt.comp t (p2 a).hasFDerivAt) using 1
        ext t'; exact packCRGraph_castAdd h t' a
      · rw [Fin.addCases_right]
        have hb : HasFDerivAt (fun t' : Dom ↦ h t' b)
            ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ h t)) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) b).hasFDerivAt.comp t
            hh.hasFDerivAt
        convert (Complex.ofRealCLM.hasFDerivAt.comp t (p3 b).hasFDerivAt).add
          ((I • Complex.ofRealCLM).hasFDerivAt.comp t hb) using 1
        ext t'; exact packCRGraph_natAdd h t' b
    dsimp only [tanVec]
    rw [hd_pack.fderiv]
    ext j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simp only [ContinuousLinearMap.pi_apply, Fin.addCases_left, add_apply,
        ContinuousLinearMap.comp_apply, p1, p2, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inc0,
        Pi.zero_apply, Pi.add_apply, Fin.append_left, Complex.ofRealCLM_apply]
      by_cases hia : Fin.castAdd q a = i <;> simp [hia]
    · simp only [ContinuousLinearMap.pi_apply, Fin.addCases_right, add_apply,
        ContinuousLinearMap.comp_apply, p3, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', inc0, Pi.add_apply, Fin.append_right, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      by_cases hib : Fin.natAdd p b = i <;> simp [Pi.single_apply, hib]
  have htan_ind : LinearIndependent ℂ tanVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr fun h0 ↦ hne fun i ↦ congrFun h0 i
    have hpert : ∀ j : Fin (p + q), ‖c j‖ < ‖c‖ := by
      intro j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · have hcj := congrFun hc (Fin.castAdd q a)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, htanVec_formula,
          Pi.add_apply, Fin.append_left, add_zero] at hcj
        have h0 : c (Fin.castAdd q a) = 0 := by simpa [Pi.single_apply] using hcj
        simpa [h0] using hc_pos
      · have hcj := congrFun hc (Fin.natAdd p b)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, htanVec_formula,
          Pi.add_apply, Fin.append_right] at hcj
        have heq_b : c (Fin.natAdd p b) =
            -(I * (∑ i : Fin (p + q),
              c i * ((fderiv ℝ h t (inc0 (Pi.single i 1)) b : ℝ) : ℂ))) := by
          have h1 : ∑ i : Fin (p + q), c i *
                ((Pi.single i (1 : ℂ) : Fin (p + q) → ℂ) (Fin.natAdd p b) +
                I * ((fderiv ℝ h t (inc0 (Pi.single i 1)) b : ℝ) : ℂ)) =
              c (Fin.natAdd p b) +
                I * ∑ i : Fin (p + q),
                  c i * ((fderiv ℝ h t (inc0 (Pi.single i 1)) b : ℝ) : ℂ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · simp [Pi.single_apply]
            · refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1] at hcj
          exact eq_neg_of_add_eq_zero_left hcj
        let v_re : Fin (p + q) → ℝ := fun i ↦ (c i).re
        let v_im : Fin (p + q) → ℝ := fun i ↦ (c i).im
        have hinc_exp : ∀ w : Fin (p + q) → ℝ,
            inc0 w = ∑ i : Fin (p + q), w i • inc0 (Pi.single i 1) := fun w ↦ by
          ext1
          · funext a; simp [inc0, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · ext1
            · funext _; simp [inc0, Prod.fst_sum, Prod.snd_sum]
            · funext _; simp [inc0, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        have hsum_split :
            ∑ i : Fin (p + q), c i * ((fderiv ℝ h t (inc0 (Pi.single i 1)) b : ℝ) : ℂ) =
              ((fderiv ℝ h t (inc0 v_re) b : ℝ) : ℂ) +
                I * ((fderiv ℝ h t (inc0 v_im) b : ℝ) : ℂ) := by
          conv_rhs => rw [hinc_exp v_re, hinc_exp v_im, map_sum, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
            Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          apply Complex.ext <;> simp [v_re, v_im]
        have hinc0_le : ∀ v : Fin (p + q) → ℝ, ‖inc0 v‖ ≤ ‖v‖ := fun v ↦ by
          rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
          refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
            fun a ↦ norm_le_pi_norm v (Fin.castAdd q a),
            by simp [inc0, norm_nonneg],
            (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
              fun b' ↦ norm_le_pi_norm v (Fin.natAdd p b')⟩
        have hbd : ∀ w : Fin (p + q) → ℝ, ‖w‖ ≤ ‖c‖ →
            |fderiv ℝ h t (inc0 w) b| ≤ ‖fderiv ℝ h t‖ * ‖c‖ := fun w hw ↦
          calc |fderiv ℝ h t (inc0 w) b|
              = ‖fderiv ℝ h t (inc0 w) b‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ h t (inc0 w)‖ := norm_le_pi_norm _ b
            _ ≤ ‖fderiv ℝ h t‖ * ‖inc0 w‖ := (fderiv ℝ h t).le_opNorm _
            _ ≤ ‖fderiv ℝ h t‖ * ‖c‖ :=
              mul_le_mul_of_nonneg_left ((hinc0_le w).trans hw) (norm_nonneg _)
        have hre_bd := hbd v_re <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
          (Complex.abs_re_le_norm (c i)).trans (norm_le_pi_norm c i)
        have him_bd := hbd v_im <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
          (Complex.abs_im_le_norm (c i)).trans (norm_le_pi_norm c i)
        rw [heq_b, norm_neg, norm_mul, Complex.norm_I, one_mul, hsum_split]
        have hsq : ‖((fderiv ℝ h t (inc0 v_re) b : ℝ) : ℂ) +
            I * ((fderiv ℝ h t (inc0 v_im) b : ℝ) : ℂ)‖ ^ 2 =
            (fderiv ℝ h t (inc0 v_re) b) ^ 2 + (fderiv ℝ h t (inc0 v_im) b) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have hsq_lt : ‖((fderiv ℝ h t (inc0 v_re) b : ℝ) : ℂ) +
            I * ((fderiv ℝ h t (inc0 v_im) b : ℝ) : ℂ)‖ ^ 2 < ‖c‖ ^ 2 := by
          rw [hsq]
          have h1 : (fderiv ℝ h t (inc0 v_re) b) ^ 2 ≤ (‖fderiv ℝ h t‖ * ‖c‖) ^ 2 :=
            sq_abs (fderiv ℝ h t (inc0 v_re) b) ▸
              sq_le_sq' (by linarith [abs_nonneg (fderiv ℝ h t (inc0 v_re) b)]) hre_bd
          have h2 : (fderiv ℝ h t (inc0 v_im) b) ^ 2 ≤ (‖fderiv ℝ h t‖ * ‖c‖) ^ 2 :=
            sq_abs (fderiv ℝ h t (inc0 v_im) b) ▸
              sq_le_sq' (by linarith [abs_nonneg (fderiv ℝ h t (inc0 v_im) b)]) him_bd
          have hdh2 : ‖fderiv ℝ h t‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (fderiv ℝ h t)]
          nlinarith [sq_pos_of_pos hc_pos]
        nlinarith [norm_nonneg (((fderiv ℝ h t (inc0 v_re) b : ℝ) : ℂ) +
          I * ((fderiv ℝ h t (inc0 v_im) b : ℝ) : ℂ))]
    exact lt_irrefl ‖c‖ ((pi_norm_lt_iff hc_pos).mpr hpert)
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card htan_ind, Module.finrank_pi, Fintype.card_fin]

/-- General real-analytic Frobenius integration of a commuting frame of Levi-kernel vector
fields: given a function `P : ℂ^n → ℝ` of class `C²` near the image of a real-analytic map
`χ : ball u₀ r → ℂ^n` and `s` pairwise commuting real-analytic vector fields `Y_a` on `ball u₀ r`
whose pushforwards `Dχ(u)(Y_a(u))` are `ℝ`-linearly independent at `u₀`, lie in the complex Levi
kernel of `P` at `χ u` throughout `ball u₀ r`, and span real subspaces `V(u)` whose maximal
complex subspaces `V(u) ∩ i V(u)` have real dimension bounded below by `dim_ℝ(V(u₀) ∩ i V(u₀)) ≥ 1`,
there exist `p ≥ 1`, `q : ℕ`, a local holomorphic immersion `ι : ball 0 r_ι ⊂ ℂ^{p+q} → ℂ^n`
with `ι 0 = χ u₀`, and a real-analytic generic CR graph `h` (`h 0 = 0`, `Dh 0 = 0`) along which
`TauCeti.leviForm (fun z ↦ P (ι z))` vanishes identically. -/
public theorem exists_generic_cr_graph_of_commuting_frame
    {n d s : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {u₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {χ : (Fin d → ℝ) → EuclideanSpace ℂ (Fin n)}
    (hχ_an : AnalyticOnNhd ℝ χ (ball u₀ r))
    (hP_c2 : ∀ u ∈ ball u₀ r, ContDiffAt ℝ 2 P (χ u))
    {Y : Fin s → (Fin d → ℝ) → (Fin d → ℝ)}
    (hY_an : ∀ a, AnalyticOnNhd ℝ (Y a) (ball u₀ r))
    (hY_comm : ∀ a b, ∀ u ∈ ball u₀ r, VectorField.lieBracket ℝ (Y a) (Y b) u = 0)
    (hY_indep : LinearIndependent ℝ (fun a ↦ fderiv ℝ χ u₀ (Y a u₀)))
    (hH_pos : 0 < Module.finrank ℝ
      ↥(Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u₀ (Y a u₀)) ⊓
        (Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u₀ (Y a u₀))).map
          ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) I).restrictScalars ℝ)))
    (hH_mono : ∀ u ∈ ball u₀ r,
      Module.finrank ℝ
        ↥(Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u₀ (Y a u₀)) ⊓
          (Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u₀ (Y a u₀))).map
            ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) I).restrictScalars ℝ)) ≤
      Module.finrank ℝ
        ↥(Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u)) ⊓
          (Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u))).map
            ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) I).restrictScalars ℝ)))
    (hker : ∀ u ∈ ball u₀ r, ∀ a : Fin s, ∀ w : EuclideanSpace ℂ (Fin n),
      TauCeti.leviForm P (χ u) (fderiv ℝ χ u (Y a u)) w = 0) :
    ∃ (p q : ℕ) (r_ι r_h : ℝ)
      (ι : (Fin (p + q) → ℂ) → EuclideanSpace ℂ (Fin n))
      (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)),
      1 ≤ p ∧ 0 < r_ι ∧ 0 < r_h ∧
      AnalyticOnNhd ℂ ι (ball (0 : Fin (p + q) → ℂ) r_ι) ∧
      Function.Injective (fderiv ℂ ι 0) ∧
      ι 0 = χ u₀ ∧
      AnalyticOnNhd ℝ h (ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h) ∧
      h 0 = 0 ∧
      fderiv ℝ h 0 = 0 ∧
      (∀ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h,
        packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_ι ∧
        ∀ v w : Fin (p + q) → ℂ,
          TauCeti.leviForm (fun z ↦ P (ι z)) (packCRGraph h t) v w = 0) := by
  classical
  let mulIE : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    (LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) I).restrictScalars ℝ
  let mulIFin : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    (LinearMap.lsmul ℂ (Fin n → ℂ) I).restrictScalars ℝ
  let V_amb (u : Fin d → ℝ) : Submodule ℝ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u))
  change 0 < Module.finrank ℝ ↥(V_amb u₀ ⊓ (V_amb u₀).map mulIE) at hH_pos
  change ∀ u ∈ ball u₀ r,
    Module.finrank ℝ ↥(V_amb u₀ ⊓ (V_amb u₀).map mulIE) ≤
      Module.finrank ℝ ↥(V_amb u ⊓ (V_amb u).map mulIE) at hH_mono
  have hs_pos : 0 < s := by
    have hle : Module.finrank ℝ ↥(V_amb u₀ ⊓ (V_amb u₀).map mulIE) ≤
        Module.finrank ℝ (V_amb u₀) := Submodule.finrank_mono inf_le_left
    have hV0_dim : Module.finrank ℝ (V_amb u₀) = s := by
      rw [finrank_span_eq_card hY_indep, Fintype.card_fin]
    omega
  let χR : (Fin d → ℝ) → (Fin (2 * n) → ℝ) := fun u ↦ realCoordsCLE n (χ u)
  have hχR_an : AnalyticOnNhd ℝ χR (ball u₀ r) := fun u hu ↦
    ((realCoordsCLE n).toContinuousLinearMap.analyticAt _).comp (hχ_an u hu)
  have hDχR : ∀ u ∈ ball u₀ r, ∀ a : Fin s,
      fderiv ℝ χR u (Y a u) = realCoordsCLE n (fderiv ℝ χ u (Y a u)) := fun u hu a ↦
    congrArg (fun L ↦ L (Y a u)) ((realCoordsCLE n).toContinuousLinearMap.hasFDerivAt.comp u
      (hχ_an u hu).differentiableAt.hasFDerivAt).fderiv
  obtain ⟨R_χ, χC, hR_χ, hχC_an, hχC_real⟩ :=
    exists_real_complexification_of_analyticAt (hχR_an u₀ (mem_ball_self hr))
  choose RY YC hRY_pos hYC_an hYC_real using fun a : Fin s ↦
    exists_real_complexification_of_analyticAt (hY_an a u₀ (mem_ball_self hr))
  let R : ℝ := min (min r R_χ)
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs_pos⟩⟩) RY)
  have hR_pos : 0 < R := by
    refine lt_min (lt_min hr hR_χ) ?_
    rw [Finset.lt_inf'_iff]; exact fun a _ ↦ hRY_pos a
  have hR_r_le : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hR_χC_le : R ≤ R_χ := (min_le_left _ _).trans (min_le_right _ _)
  have hR_Y_le : ∀ a : Fin s, R ≤ RY a := fun a ↦
    (min_le_right _ _).trans (Finset.inf'_le RY (Finset.mem_univ a))
  have hχC_anR : AnalyticOnNhd ℂ χC (ball (ofRealPi u₀) R) :=
    hχC_an.mono (ball_subset_ball hR_χC_le)
  have hYC_anR : ∀ a, AnalyticOnNhd ℂ (YC a) (ball (ofRealPi u₀) R) := fun a ↦
    (hYC_an a).mono (ball_subset_ball (hR_Y_le a))
  have hYC_comm : ∀ a b, ∀ z ∈ ball (ofRealPi u₀) R,
      VectorField.lieBracket ℂ (YC a) (YC b) z = 0 := by
    intro a b
    have hlie_an : AnalyticOnNhd ℂ (VectorField.lieBracket ℂ (YC a) (YC b))
        (ball (ofRealPi u₀) R) := fun z hz ↦ by
      rw [show VectorField.lieBracket ℂ (YC a) (YC b) =
          fun w ↦ fderiv ℂ (YC b) w (YC a w) - fderiv ℂ (YC a) w (YC b w) from
        VectorField.lieBracket_eq]
      let ev := (ContinuousLinearMap.id ℂ
        ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).analyticAt_bilinear
      exact ((ev _).comp ((hYC_anR b z hz).fderiv.prod (hYC_anR a z hz))).sub
        ((ev _).comp ((hYC_anR a z hz).fderiv.prod (hYC_anR b z hz)))
    refine analyticOnNhd_eqOn_zero_of_realSlice hR_pos hlie_an fun u hu ↦ ?_
    rw [VectorField.lieBracket_eq]
    dsimp only
    rw [hYC_real a u (ball_subset_ball (hR_Y_le a) hu),
      hYC_real b u (ball_subset_ball (hR_Y_le b) hu),
      fderiv_complexification_ofRealPi hR_pos (hYC_anR b)
        (fun y hy ↦ hYC_real b y (ball_subset_ball (hR_Y_le b) hy)) hu (Y a u),
      fderiv_complexification_ofRealPi hR_pos (hYC_anR a)
        (fun y hy ↦ hYC_real a y (ball_subset_ball (hR_Y_le a) hy)) hu (Y b u)]
    have hcomm_u := hY_comm a b u (ball_subset_ball hR_r_le hu)
    rw [VectorField.lieBracket_eq] at hcomm_u
    ext i
    have hsub0 : fderiv ℝ (Y b) u (Y a u) i - fderiv ℝ (Y a) u (Y b u) i = 0 :=
      congrFun hcomm_u i
    simp [← Complex.ofReal_sub, hsub0]
  obtain ⟨ρ, Γ, hρ_pos, hΓ_an, hΓ_zero, hΓ_mem, hΓ_der, hΓ_real⟩ :=
    exists_commuting_flow_map hR_pos hYC_anR hYC_comm
  have hΓ_real_u : ∀ t ∈ ball (0 : Fin s → ℝ) ρ,
      ∃ u ∈ ball u₀ R, Γ (ofRealPi t) = ofRealPi u := fun t ht ↦ by
    have him := hΓ_real u₀ rfl
      (fun a x hx i ↦ by rw [hYC_real a x (ball_subset_ball (hR_Y_le a) hx)]; simp) t ht
    let u : Fin d → ℝ := fun i ↦ (Γ (ofRealPi t) i).re
    have hu_eq : Γ (ofRealPi t) = ofRealPi u := by
      ext i; exact Complex.ext (by simp [u]) (by simp [him i])
    have hu_mem : u ∈ ball u₀ R := by
      have h := hΓ_mem (ofRealPi t) (by simpa [mem_ball, dist_eq_norm] using ht)
      rw [hu_eq] at h; simpa [mem_ball, dist_ofRealPi] using h
    exact ⟨u, hu_mem, hu_eq⟩
  let F₀ : (Fin s → ℂ) → (Fin n → ℂ) := fun t ↦ toComplexLin n (χC (Γ t))
  have hF₀_an : AnalyticOnNhd ℂ F₀ (ball (0 : Fin s → ℂ) ρ) := fun t ht ↦
    ((toComplexLin n).analyticAt _).comp ((hχC_anR _ (hΓ_mem t ht)).comp (hΓ_an t ht))
  let toFinC : (Fin (2 * n) → ℝ) ≃ₗ[ℝ] (Fin n → ℂ) :=
    (realCoordsCLE n).symm.toLinearEquiv.trans
      ((EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv.restrictScalars ℝ)
  have htoFinC_eq : ∀ v : Fin (2 * n) → ℝ,
      toFinC v = toComplexLin n (ofRealPi v) := fun v ↦ by
    have h := congrArg (EuclideanSpace.equiv (Fin n) ℂ) (toComplexLin_ofRealPi v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h.symm
  have hDF₀_real : ∀ (t : Fin s → ℝ) (u : Fin d → ℝ),
      t ∈ ball (0 : Fin s → ℝ) ρ → u ∈ ball u₀ R → Γ (ofRealPi t) = ofRealPi u →
      ∀ a : Fin s,
        fderiv ℂ F₀ (ofRealPi t) (Pi.single a 1) = toFinC (fderiv ℝ χR u (Y a u)) := by
    intro t u ht hu hΓu a
    have htC : ofRealPi t ∈ ball (0 : Fin s → ℂ) ρ := by simpa [mem_ball, dist_eq_norm] using ht
    have hv := congrArg (fun L ↦ L (Pi.single a 1)) ((toComplexLin n).hasFDerivAt.comp _
      ((hχC_anR _ (hΓ_mem _ htC)).differentiableAt.hasFDerivAt.comp _
        (hΓ_an _ htC).differentiableAt.hasFDerivAt)).fderiv
    simp only [ContinuousLinearMap.comp_apply] at hv
    rw [show fderiv ℂ F₀ (ofRealPi t) (Pi.single a 1) = _ from hv,
      hΓ_der _ htC a, hΓu, hYC_real a u (ball_subset_ball (hR_Y_le a) hu),
      fderiv_complexification_ofRealPi hR_pos hχC_anR
        (fun y hy ↦ hχC_real y (ball_subset_ball hR_χC_le hy)) hu (Y a u),
      ← htoFinC_eq]
  let eE : EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] (Fin n → ℂ) :=
    (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv.restrictScalars ℝ
  have heE_I : ∀ z : EuclideanSpace ℂ (Fin n), eE (I • z) = I • eE z := fun _ ↦ rfl
  let V_of (u : Fin d → ℝ) : Submodule ℝ (Fin n → ℂ) := (V_amb u).map eE.toLinearMap
  have hV_of_dim_u₀ : Module.finrank ℝ (V_of u₀) = s := by
    rw [(Submodule.equivMapOfInjective eE.toLinearMap eE.injective _).finrank_eq.symm]
    exact finrank_span_eq_card hY_indep |>.trans (Fintype.card_fin s)
  have hH_of_eq : ∀ u, V_of u ⊓ (V_of u).map mulIFin =
      (V_amb u ⊓ (V_amb u).map mulIE).map eE.toLinearMap := fun u ↦ by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe, V_of]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, ⟨y, hy, rfl⟩, hIw⟩⟩
      exact ⟨v, ⟨hv, ⟨y, hy, eE.injective (by simpa [mulIE, mulIFin, heE_I] using hIw)⟩⟩, rfl⟩
    · rintro ⟨v, ⟨hv, ⟨y, hy, hy_eq⟩⟩, rfl⟩
      refine ⟨⟨v, hv, rfl⟩, ⟨eE y, ⟨y, hy, rfl⟩, ?_⟩⟩
      change I • eE y = eE v
      rw [← heE_I, show I • y = v by simpa [mulIE] using hy_eq]
  have hH_of_dim : ∀ u,
      Module.finrank ℝ ↥(V_of u ⊓ (V_of u).map mulIFin) =
        Module.finrank ℝ ↥(V_amb u ⊓ (V_amb u).map mulIE) := fun u ↦ by
    rw [hH_of_eq u,
      (Submodule.equivMapOfInjective eE.toLinearMap eE.injective _).finrank_eq.symm]
  obtain ⟨p, q, w_bas, e_bas, hp_eq, hs_eq, hw_mem, he_mem, hwe_C, hreal_ind⟩ :=
    exists_adapted_cr_basis (V_of u₀) hV_of_dim_u₀ (hH_of_dim u₀)
  have hp_pos : 1 ≤ p := by
    have hpos : 0 < Module.finrank ℝ ↥(V_of u₀ ⊓ (V_of u₀).map mulIFin) := by
      rw [hH_of_dim u₀]; exact hH_pos
    omega
  let m₀ : ℕ := p + q
  have hsm_eq : m₀ + p = s := by omega
  have hY0_fun : (fun a ↦ toFinC (fderiv ℝ χR u₀ (Y a u₀))) =
      eE.toLinearMap ∘ (fun a ↦ fderiv ℝ χ u₀ (Y a u₀)) := funext fun a ↦ by
    rw [hDχR u₀ (mem_ball_self hr) a]; simp [toFinC, eE]
  have hY0_span : Submodule.span ℝ
      (Set.range fun a ↦ toFinC (fderiv ℝ χR u₀ (Y a u₀))) = V_of u₀ := by
    rw [hY0_fun, Set.range_comp, ← Submodule.map_span]
  have hY0_ind : LinearIndependent ℝ (fun a ↦ toFinC (fderiv ℝ χR u₀ (Y a u₀))) :=
    hY0_fun ▸ hY_indep.map' eE.toLinearMap (LinearEquiv.ker eE)
  let bY₀ : Module.Basis (Fin s) ℝ (V_of u₀) :=
    Module.Basis.mk (v := fun a ↦ ⟨toFinC (fderiv ℝ χR u₀ (Y a u₀)),
      hY0_span ▸ Submodule.subset_span ⟨a, rfl⟩⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        exact Fintype.linearIndependent_iff.mp hY0_ind c (by simpa using congrArg Subtype.val hc))
      (fun ⟨v, hv⟩ _ ↦ by
        rw [← hY0_span, Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, hc⟩ := hv
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨c, Subtype.ext (by simpa using hc)⟩)
  let adaptedVec : Fin (m₀ + p) → V_of u₀ := fun idx ↦
    ⟨Fin.append (Fin.append w_bas e_bas) (fun a ↦ I • w_bas a) idx,
      Fin.addCases (Fin.addCases
        (fun a ↦ by
          change Fin.append (Fin.append w_bas e_bas) (fun a ↦ I • w_bas a)
            (Fin.castAdd p (Fin.castAdd q a)) ∈ V_of u₀
          rw [Fin.append_left, Fin.append_left]; exact (hw_mem a).1)
        (fun b ↦ by
          change Fin.append (Fin.append w_bas e_bas) (fun a ↦ I • w_bas a)
            (Fin.castAdd p (Fin.natAdd p b)) ∈ V_of u₀
          rw [Fin.append_left, Fin.append_right]; exact he_mem b))
        (fun a ↦ by rw [Fin.append_right]; exact (hw_mem a).2) idx⟩
  let A_R : (Fin (m₀ + p) → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
    LinearMap.pi fun a : Fin s ↦
      ∑ idx : Fin (m₀ + p), (bY₀.repr (adaptedVec idx) a) • LinearMap.proj idx
  have hA_R_apply : ∀ idx : Fin (m₀ + p),
      ∑ a : Fin s, A_R (Pi.single idx 1) a • toFinC (fderiv ℝ χR u₀ (Y a u₀)) =
        (adaptedVec idx).1 := fun idx ↦ by
    simpa [A_R, bY₀, Pi.single_apply] using congrArg Subtype.val (bY₀.sum_repr (adaptedVec idx))
  have hA_R_inj : Function.Injective A_R := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ idx : Fin (m₀ + p), c idx • (adaptedVec idx).1 = 0 := by
      have h1 : ∑ idx : Fin (m₀ + p), c idx • (adaptedVec idx).1 =
          ∑ a : Fin s, (A_R c a) • toFinC (fderiv ℝ χR u₀ (Y a u₀)) := by
        simp_rw [← hA_R_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [A_R, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [h1, hc]; simp
    exact funext (Fintype.linearIndependent_iff.mp hreal_ind c hsum)
  let A_C : (Fin (m₀ + p) → ℂ) →L[ℂ] (Fin s → ℂ) := complexifyLinearMap A_R
  let packProdC : ((Fin m₀ → ℂ) × (Fin p → ℂ)) →L[ℂ] (Fin (m₀ + p) → ℂ) :=
    ContinuousLinearMap.pi fun idx ↦
      Fin.addCases
        (fun i ↦ (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ _ _))
        (fun j ↦ (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ _ _)) idx
  let L_C : ((Fin m₀ → ℂ) × (Fin p → ℂ)) →L[ℂ] (Fin s → ℂ) := A_C.comp packProdC
  let F : ((Fin m₀ → ℂ) × (Fin p → ℂ)) → (Fin n → ℂ) := fun z ↦ F₀ (L_C z)
  let r_F : ℝ := ρ / (‖L_C‖ + 1)
  have hr_F : 0 < r_F := div_pos hρ_pos (by positivity)
  have hLC_maps : ∀ z ∈ ball (0 : (Fin m₀ → ℂ) × (Fin p → ℂ)) r_F,
      L_C z ∈ ball (0 : Fin s → ℂ) ρ := fun z hz ↦ by
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖L_C z‖ ≤ ‖L_C‖ * ‖z‖ := L_C.le_opNorm z
      _ ≤ (‖L_C‖ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖L_C‖ + 1) * r_F := mul_lt_mul_of_pos_left hz (by positivity)
      _ = ρ := mul_div_cancel₀ ρ (by positivity)
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : (Fin m₀ → ℂ) × (Fin p → ℂ)) r_F) := fun z hz ↦
    (hF₀_an _ (hLC_maps z hz)).comp (L_C.analyticAt z)
  have hF_rank_real : ∀ x ∈ ball (0 : Fin (m₀ + p) → ℝ) r_F,
      Module.finrank ℂ
        (LinearMap.range (fderiv ℂ (F₀ ∘ A_C) (ofRealPi x)).toLinearMap) ≤ m₀ := by
    intro x hx
    have hxC : ofRealPi x ∈ ball (0 : Fin (m₀ + p) → ℂ) r_F := by
      simpa [mem_ball, dist_eq_norm] using hx
    have ht_ball : A_R x ∈ ball (0 : Fin s → ℝ) ρ := by
      have h1 : A_C (ofRealPi x) ∈ ball (0 : Fin s → ℂ) ρ := by
        let qC : (Fin m₀ → ℂ) × (Fin p → ℂ) :=
          (fun i ↦ ofRealPi x (Fin.castAdd p i), fun j ↦ ofRealPi x (Fin.natAdd m₀ j))
        have hqC_norm : ‖qC‖ ≤ ‖ofRealPi x‖ := by
          rw [Prod.norm_def, max_le_iff]
          constructor <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i <;>
            exact norm_le_pi_norm (ofRealPi x) _
        have hqC_ball : qC ∈ ball (0 : (Fin m₀ → ℂ) × (Fin p → ℂ)) r_F := by
          rw [mem_ball, dist_zero_right] at hxC ⊢; exact hqC_norm.trans_lt hxC
        have hpack : packProdC qC = ofRealPi x := by
          ext idx; refine Fin.addCases (fun i ↦ by simp [packProdC, qC])
            (fun j ↦ by simp [packProdC, qC]) idx
        simpa [L_C, hpack] using hLC_maps qC hqC_ball
      rw [complexifyLinearMap_ofRealPi] at h1
      simpa [mem_ball, dist_eq_norm] using h1
    obtain ⟨u, huR, hΓu⟩ := hΓ_real_u (A_R x) ht_ball
    have hu_r : u ∈ ball u₀ r := ball_subset_ball hR_r_le huR
    have hV_le_s : Module.finrank ℝ (V_of u) ≤ s := by
      have hsp : V_of u = Submodule.span ℝ (Set.range fun a ↦ eE (fderiv ℝ χ u (Y a u))) := by
        simp only [V_of, V_amb, Submodule.map_span, ← Set.range_comp]; rfl
      rw [hsp]
      exact (finrank_range_le_card (R := ℝ) (fun a ↦ eE (fderiv ℝ χ u (Y a u)))).trans_eq
        (Fintype.card_fin s)
    obtain ⟨p', q', w', e', hp', hs', hw', he', hwe'_C, hreal'_ind⟩ :=
      exists_adapted_cr_basis (V_of u) rfl rfl
    change Module.finrank ℝ ↥(V_of u ⊓ (V_of u).map mulIFin) = 2 * p' at hp'
    have hdim0 : Module.finrank ℝ ↥(V_of u₀ ⊓ (V_of u₀).map mulIFin) = 2 * p :=
      (hH_of_dim u₀).trans hp_eq
    have hdim_le : Module.finrank ℝ ↥(V_of u₀ ⊓ (V_of u₀).map mulIFin) ≤
        Module.finrank ℝ ↥(V_of u ⊓ (V_of u).map mulIFin) := by
      rw [hH_of_dim u₀, hH_of_dim u]; exact hH_mono u hu_r
    have hm'_le : p' + q' ≤ m₀ := by omega
    let S_C : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range (Fin.append w' e'))
    have hV_sub_S : ∀ v ∈ V_of u, v ∈ S_C := by
      have hspanR : Submodule.span ℝ (Set.range
          (Fin.append (Fin.append w' e') (fun a ↦ I • w' a))) = V_of u := by
        have hle : Submodule.span ℝ (Set.range
            (Fin.append (Fin.append w' e') (fun a ↦ I • w' a))) ≤ V_of u := by
          rw [Submodule.span_le]
          rintro _ ⟨idx, rfl⟩
          exact Fin.addCases (Fin.addCases (fun a ↦ by simp [Fin.append_left, (hw' a).1])
            (fun b ↦ by simp [Fin.append_left, Fin.append_right, he' b]))
            (fun a ↦ by simp [Fin.append_right, (hw' a).2]) idx
        have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range
            (Fin.append (Fin.append w' e') (fun a ↦ I • w' a)))) =
            Module.finrank ℝ (V_of u) := by
          rw [finrank_span_eq_card hreal'_ind, Fintype.card_fin]; omega
        exact Submodule.eq_of_le_of_finrank_le hle hfr.symm.le
      intro v hv
      rw [← hspanR, Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      refine S_C.sum_mem fun idx _ ↦ ?_
      rw [← Complex.coe_smul]
      refine S_C.smul_mem _ ?_
      refine Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact Submodule.subset_span ⟨i, rfl⟩)
        (fun a ↦ by
          rw [Fin.append_right]
          exact S_C.smul_mem I
            (Submodule.subset_span ⟨Fin.castAdd q' a, by simp [Fin.append_left]⟩)) idx
    have hrange_le_S :
        LinearMap.range (fderiv ℂ (F₀ ∘ A_C) (ofRealPi x)).toLinearMap ≤ S_C := by
      rintro _ ⟨z, rfl⟩
      have htC : A_C (ofRealPi x) ∈ ball (0 : Fin s → ℂ) ρ := by
        rw [complexifyLinearMap_ofRealPi]; simpa [mem_ball, dist_eq_norm] using ht_ball
      have hfd := ((hF₀_an _ htC).differentiableAt.hasFDerivAt.comp _ A_C.hasFDerivAt).fderiv
      change fderiv ℂ (F₀ ∘ A_C) (ofRealPi x) z ∈ S_C
      rw [hfd, ContinuousLinearMap.comp_apply]
      let ζ := A_C z
      have hζ_eq : ζ = ∑ a : Fin s, ζ a • Pi.single a 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [show A_C z = ζ from rfl, hζ_eq, map_sum]
      refine S_C.sum_mem fun a _ ↦ ?_
      rw [map_smul]; refine S_C.smul_mem _ ?_
      rw [complexifyLinearMap_ofRealPi, hDF₀_real (A_R x) u ht_ball huR hΓu a, hDχR u hu_r a]
      exact hV_sub_S _ ⟨fderiv ℝ χ u (Y a u), Submodule.subset_span ⟨a, rfl⟩, by simp [toFinC, eE]⟩
    calc Module.finrank ℂ (LinearMap.range (fderiv ℂ (F₀ ∘ A_C) (ofRealPi x)).toLinearMap)
        ≤ Module.finrank ℂ S_C := Submodule.finrank_mono hrange_le_S
      _ = p' + q' := by rw [finrank_span_eq_card hwe'_C, Fintype.card_fin]
      _ ≤ m₀ := hm'_le
  have hF_rank_all : ∀ z ∈ ball (0 : (Fin m₀ → ℂ) × (Fin p → ℂ)) r_F,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ F z).toLinearMap) ≤ m₀ := by
    have hAC_rank := finrank_range_le_of_realSlice_finrank_le m₀ hr_F
      (fun w hw ↦ by
        let qC : (Fin m₀ → ℂ) × (Fin p → ℂ) :=
          (fun i ↦ w (Fin.castAdd p i), fun j ↦ w (Fin.natAdd m₀ j))
        have hqC_ball : qC ∈ ball (0 : (Fin m₀ → ℂ) × (Fin p → ℂ)) r_F := by
          rw [mem_ball, dist_zero_right] at hw ⊢; rw [Prod.norm_def, max_lt_iff]
          constructor <;> rw [pi_norm_lt_iff hr_F] <;>
            exact fun i ↦ (norm_le_pi_norm w _).trans_lt hw
        have hpack : packProdC qC = w := by
          ext idx; refine Fin.addCases (fun i ↦ by simp [packProdC, qC])
            (fun j ↦ by simp [packProdC, qC]) idx
        exact (hF₀_an _ (by simpa [L_C, hpack] using hLC_maps qC hqC_ball)).comp (A_C.analyticAt w))
      hF_rank_real
    intro z hz
    have hpack_ball : packProdC z ∈ ball (0 : Fin (m₀ + p) → ℂ) r_F := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      rw [pi_norm_lt_iff hr_F]
      refine Fin.addCases
        (fun i ↦ by simpa [packProdC] using ((norm_le_pi_norm z.1 i).trans
          (norm_fst_le z)).trans_lt hz)
        (fun j ↦ by simpa [packProdC] using ((norm_le_pi_norm z.2 j).trans
          (norm_snd_le z)).trans_lt hz)
    have hfd : fderiv ℂ F z = (fderiv ℂ (F₀ ∘ A_C) (packProdC z)).comp packProdC :=
      (((hF₀_an _ (hLC_maps z hz)).comp_of_eq (A_C.analyticAt (packProdC z))
        rfl).differentiableAt.hasFDerivAt.comp z packProdC.hasFDerivAt).fderiv
    have hle : LinearMap.range (fderiv ℂ F z).toLinearMap ≤
        LinearMap.range (fderiv ℂ (F₀ ∘ A_C) (packProdC z)).toLinearMap := by
      rintro _ ⟨v, rfl⟩; rw [hfd]; exact ⟨packProdC v, rfl⟩
    exact (Submodule.finrank_mono hle).trans (hAC_rank _ hpack_ball)
  -- `DF(0, 0)` on `Fin m₀ → ℂ` maps `e_i ↦ Fin.append w_bas e_bas i`, hence is injective!
  have hDF0_val : ∀ idx : Fin (m₀ + p),
      fderiv ℂ (F₀ ∘ A_C) 0 (Pi.single idx 1) = (adaptedVec idx).1 := by
    intro idx
    have h0 : HasFDerivAt F₀ (fderiv ℂ F₀ 0) (A_C 0) := by
      rw [map_zero]; exact (hF₀_an 0 (mem_ball_self hρ_pos)).differentiableAt.hasFDerivAt
    have hfd : fderiv ℂ (F₀ ∘ A_C) 0 = (fderiv ℂ F₀ 0).comp A_C :=
      (h0.comp 0 A_C.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply]
    have hsingle :
        (Pi.single idx (1 : ℂ) : Fin (m₀ + p) → ℂ) = ofRealPi (Pi.single idx 1) := by
      ext k; by_cases hk : k = idx <;> simp [hk]
    rw [hsingle, complexifyLinearMap_ofRealPi]
    have hexp : ofRealPi (A_R (Pi.single idx 1)) =
        ∑ a : Fin s, (A_R (Pi.single idx 1) a : ℂ) • Pi.single a 1 := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [hexp, map_sum]
    have h0_eq : (0 : Fin s → ℂ) = ofRealPi 0 := by ext; simp
    rw [h0_eq]
    simp_rw [map_smul]
    have hsum_eq : ∑ a : Fin s,
        (A_R (Pi.single idx 1) a : ℂ) • fderiv ℂ F₀ (ofRealPi 0) (Pi.single a 1) =
        ∑ a : Fin s, A_R (Pi.single idx 1) a • toFinC (fderiv ℝ χR u₀ (Y a u₀)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hDF₀_real 0 u₀ (mem_ball_self hρ_pos) (mem_ball_self hR_pos)
        (by simpa [← h0_eq] using hΓ_zero) a]
      ext k; simp [Complex.real_smul]
    rw [hsum_eq, hA_R_apply idx]
  have hF_inl_inj : Function.Injective (fderiv ℂ (fun w : Fin m₀ → ℂ ↦ F (w, 0)) 0) := by
    have hfd : ∀ i : Fin m₀,
        fderiv ℂ (fun w : Fin m₀ → ℂ ↦ F (w, 0)) 0 (Pi.single i 1) =
          Fin.append w_bas e_bas i := fun i ↦ by
      have han : AnalyticAt ℂ (F₀ ∘ A_C) 0 :=
        (hF₀_an 0 (mem_ball_self hρ_pos)).comp_of_eq (A_C.analyticAt 0) (map_zero A_C)
      have h0 : HasFDerivAt (F₀ ∘ A_C) (fderiv ℂ (F₀ ∘ A_C) 0)
          ((packProdC.comp (ContinuousLinearMap.inl ℂ _ _)) 0) := by
        rw [map_zero]; exact han.differentiableAt.hasFDerivAt
      have h1 : fderiv ℂ (fun w : Fin m₀ → ℂ ↦ F (w, 0)) 0 =
          (fderiv ℂ (F₀ ∘ A_C) 0).comp (packProdC.comp (ContinuousLinearMap.inl ℂ _ _)) :=
        (h0.comp 0 (packProdC.comp (ContinuousLinearMap.inl ℂ _ _)).hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hp : packProdC (ContinuousLinearMap.inl ℂ _ _ (Pi.single i 1)) =
            Pi.single (Fin.castAdd p i) 1 := by
        ext idx
        refine Fin.addCases (fun a ↦ by simp [packProdC, Pi.single_apply])
          (fun b ↦ by
            have hne : Fin.natAdd m₀ b ≠ Fin.castAdd p i := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [packProdC, hne]) idx
      rw [hp, hDF0_val (Fin.castAdd p i)]; simp [adaptedVec, Fin.append_left]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_exp : v = ∑ i : Fin m₀, v i • Pi.single i 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_exp, map_sum] at hv
    simp_rw [map_smul, hfd] at hv
    exact funext (Fintype.linearIndependent_iff.mp hwe_C v hv)
  -- Choose `m₀` coordinates `β : Fin m₀ → Fin n` making the `m₀ × m₀` block invertible.
  let L_inl : (Fin m₀ → ℂ) →L[ℂ] (Fin n → ℂ) := fderiv ℂ (fun w : Fin m₀ → ℂ ↦ F (w, 0)) 0
  let rowVec : Fin n → (Fin m₀ → ℂ) := fun k j ↦ L_inl (Pi.single j 1) k
  have hrow_span : Submodule.span ℂ (Set.range rowVec) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (by_contra fun hne ↦ ?_)
    have hlt : Module.finrank ℂ (Submodule.span ℂ (Set.range rowVec)) < m₀ :=
      lt_of_le_of_ne ((Submodule.finrank_le _).trans (by simp))
        (by simpa [Module.finrank_fin_fun] using hne)
    have hne_top : Submodule.span ℂ (Set.range rowVec) ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hlt; omega
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top
      (Submodule.span ℂ (Set.range rowVec)) (lt_top_iff_ne_top.mpr hne_top)
    let c : Fin m₀ → ℂ := fun j ↦ φ (Pi.single j 1)
    have hc_ne : c ≠ 0 := fun hc ↦ hφ_ne <| LinearMap.ext fun v ↦ by
      have hv : v = ∑ j : Fin m₀, v j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, show φ (Pi.single j 1) = c j from rfl, hc]; simp
    have hLc : L_inl c = 0 := by
      ext k
      have hrk : φ (rowVec k) = 0 :=
        LinearMap.mem_ker.mp (hφ_zero (Submodule.subset_span ⟨k, rfl⟩))
      have hdec : rowVec k = ∑ j : Fin m₀, rowVec k j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hc_dec : c = ∑ j : Fin m₀, c j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdec, map_sum] at hrk; conv_lhs => rw [hc_dec, map_sum]
      simpa [rowVec, c, Finset.sum_apply, mul_comm] using hrk
    exact hc_ne (hF_inl_inj (hLc.trans (map_zero L_inl).symm))
  obtain ⟨s_rows, hsr_sub, hsr_span, hsr_indep⟩ :=
    exists_linearIndependent ℂ (Set.range rowVec)
  rw [hrow_span] at hsr_span
  have hfin_r : Finite s_rows := (Set.finite_range _).subset hsr_sub
  have : Fintype s_rows := Fintype.ofFinite s_rows
  have hcard_r : Nat.card s_rows = m₀ := by
    have hfr := finrank_span_eq_card hsr_indep
    rw [Subtype.range_coe, hsr_span, finrank_top, Module.finrank_fin_fun,
      ← Nat.card_eq_fintype_card] at hfr
    exact hfr.symm
  let e_r := Finite.equivFin s_rows
  choose β hβ_row using fun i : Fin m₀ ↦ hsr_sub (e_r.symm (Fin.cast hcard_r.symm i)).2
  have hβ_indep : LinearIndependent ℂ (fun i : Fin m₀ ↦ rowVec (β i)) := by
    have hcomp := hsr_indep.comp (fun i : Fin m₀ ↦ e_r.symm (Fin.cast hcard_r.symm i))
      (e_r.symm.injective.comp (Fin.cast_injective hcard_r.symm))
    rwa [show (Subtype.val ∘ fun i : Fin m₀ ↦ e_r.symm (Fin.cast hcard_r.symm i)) =
        (fun i : Fin m₀ ↦ rowVec (β i)) from funext fun i ↦ (hβ_row i).symm] at hcomp
  let πβ : (Fin n → ℂ) →L[ℂ] (Fin m₀ → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℂ) (β i)
  have hβ_inv :
      (fderiv ℂ (fun w : Fin m₀ → ℂ ↦ fun i ↦ F (w, 0) (β i)) 0).IsInvertible := by
    have hfd_β : fderiv ℂ (fun w : Fin m₀ → ℂ ↦ fun i : Fin m₀ ↦ F (w, 0) (β i)) 0 =
        πβ.comp L_inl := by
      have han_inl : AnalyticAt ℂ (fun w : Fin m₀ → ℂ ↦ F (w, 0)) 0 :=
        (hF_an (0, 0) (mem_ball_self hr_F)).comp_of_eq
          ((ContinuousLinearMap.inl ℂ (Fin m₀ → ℂ) (Fin p → ℂ)).analyticAt 0) rfl
      exact (πβ.hasFDerivAt.comp 0 han_inl.differentiableAt.hasFDerivAt).fderiv
    rw [hfd_β]
    let M_β : Matrix (Fin m₀) (Fin m₀) ℂ := Matrix.of fun i j ↦ rowVec (β i) j
    have hM_det : M_β.det ≠ 0 :=
      (M_β.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hβ_indep)).ne_zero
    have hπL_eq : ∀ v, (πβ.comp L_inl) v = M_β.mulVec v := fun v ↦ by
      have hv_dec : v = ∑ j : Fin m₀, v j • Pi.single j (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      ext i; conv_lhs => rw [hv_dec, map_sum]
      simp [πβ, M_β, rowVec, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    let invCLM : (Fin m₀ → ℂ) →L[ℂ] (Fin m₀ → ℂ) :=
      LinearMap.toContinuousLinearMap M_β⁻¹.mulVecLin
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := invCLM)
      (ContinuousLinearMap.ext fun v ↦ ?_) (ContinuousLinearMap.ext fun v ↦ ?_)
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hπL_eq, invCLM,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M_β (isUnit_iff_ne_zero.mpr hM_det), Matrix.one_mulVec]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hπL_eq, invCLM,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M_β (isUnit_iff_ne_zero.mpr hM_det), Matrix.one_mulVec]
  obtain ⟨δ_in, δ_out, ι₀, Rmap, hδ_in, hδ_out, hδ_in_le, hδ_out_le, hι₀_an, hR_an,
    hι₀_eq, hR_zero, hι₀_inj, hfact, hRw0⟩ :=
    holomorphic_constant_rank_factor hr_F hF_an β hβ_inv hF_rank_all
  have hDR0_head : ∀ i : Fin m₀,
      fderiv ℂ Rmap (0, 0) (Pi.single i 1, 0) = Pi.single i 1 := fun i ↦ by
    have hev : (fun w ↦ Rmap (w, 0)) =ᶠ[𝓝 (0 : Fin m₀ → ℂ)] id := by
      filter_upwards [ball_mem_nhds 0 hδ_in] with w hw; exact hRw0 w hw
    have hR0 : HasFDerivAt Rmap (fderiv ℂ Rmap (0, 0))
        ((fun w : Fin m₀ → ℂ ↦ (w, (0 : Fin p → ℂ))) 0) :=
      (hR_an (0, 0) (mem_ball_self hδ_in)).differentiableAt.hasFDerivAt
    have hd := (hR0.comp (0 : Fin m₀ → ℂ)
      (hasFDerivAt_prodMk_left (0 : Fin m₀ → ℂ) (0 : Fin p → ℂ))).congr_of_eventuallyEq hev.symm
    simpa using congrArg (fun L ↦ L (Pi.single i 1)) (hd.unique (hasFDerivAt_id 0))
  have hDR0_tail : ∀ a : Fin p,
      fderiv ℂ Rmap (0, 0) (0, Pi.single a 1) =
        I • Pi.single (Fin.castAdd q a) 1 := fun a ↦ by
    apply hι₀_inj
    have hev : F =ᶠ[𝓝 (0 : (Fin m₀ → ℂ) × (Fin p → ℂ))] (ι₀ ∘ Rmap) := by
      filter_upwards [ball_mem_nhds 0 hδ_in] with z hz; exact (hfact z hz).2
    have hd_ιR : HasFDerivAt (ι₀ ∘ Rmap)
        ((fderiv ℂ ι₀ 0).comp (fderiv ℂ Rmap (0, 0))) (0, 0) := by
      have h1 : HasFDerivAt ι₀ (fderiv ℂ ι₀ 0) (Rmap (0, 0)) := by
        rw [hR_zero]; exact (hι₀_an 0 (mem_ball_self hδ_out)).differentiableAt.hasFDerivAt
      exact h1.comp (0, 0) (hR_an (0, 0) (mem_ball_self hδ_in)).differentiableAt.hasFDerivAt
    have hd_F : HasFDerivAt F ((fderiv ℂ (F₀ ∘ A_C) 0).comp packProdC) (0, 0) := by
      have han : AnalyticAt ℂ (F₀ ∘ A_C) 0 :=
        (hF₀_an 0 (mem_ball_self hρ_pos)).comp_of_eq (A_C.analyticAt 0) (map_zero A_C)
      have h0 : HasFDerivAt (F₀ ∘ A_C) (fderiv ℂ (F₀ ∘ A_C) 0) (packProdC (0, 0)) := by
        rw [show packProdC (0, 0) = 0 from map_zero packProdC]
        exact han.differentiableAt.hasFDerivAt
      exact h0.comp (0, 0) packProdC.hasFDerivAt
    have huniq := (hd_F.congr_of_eventuallyEq hev.symm).unique hd_ιR
    have hv := congrArg (fun L ↦ L (0, Pi.single a 1)) huniq
    simp only [ContinuousLinearMap.comp_apply] at hv
    have hp : packProdC (0, Pi.single a 1) = Pi.single (Fin.natAdd m₀ a) 1 := by
      ext idx
      refine Fin.addCases (fun i ↦ by
        have hne : Fin.castAdd p i ≠ Fin.natAdd m₀ a := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [packProdC, hne]) (fun b ↦ by simp [packProdC, Pi.single_apply]) idx
    have hι0_a : fderiv ℂ ι₀ 0 (Pi.single (Fin.castAdd q a) 1) = w_bas a := by
      have hv2 := congrArg (fun L ↦ L (Pi.single (Fin.castAdd q a) 1, 0)) huniq
      simp only [ContinuousLinearMap.comp_apply, hDR0_head] at hv2
      have hp2 : packProdC (Pi.single (Fin.castAdd q a) 1, 0) =
          Pi.single (Fin.castAdd p (Fin.castAdd q a)) 1 := by
        ext idx
        refine Fin.addCases (fun i ↦ by simp [packProdC, Pi.single_apply])
          (fun b ↦ by
            have hne : Fin.natAdd m₀ b ≠ Fin.castAdd p (Fin.castAdd q a) := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [packProdC, hne]) idx
      rw [hp2, hDF0_val] at hv2
      simpa [adaptedVec, Fin.append_left] using hv2.symm
    rw [← hv, hp, hDF0_val (Fin.natAdd m₀ a), map_smul, hι0_a]
    dsimp only [adaptedVec, m₀]; exact Fin.append_right _ _ a
  -- Invert `G₁(x', y', u) = (Re R_head, Im R_head, Re R_tail)` via real-analytic IFT!
  let Dom := (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)
  let toParam : Dom →L[ℝ] ((Fin m₀ → ℂ) × (Fin p → ℂ)) :=
    (ContinuousLinearMap.pi fun i : Fin m₀ ↦
      Fin.addCases
        (fun a ↦ Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
          (ContinuousLinearMap.fst ℝ _ _)))
        (fun b ↦ Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) b).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) i).prod
    (ContinuousLinearMap.pi fun a : Fin p ↦
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let Φ_R : Dom → (Fin m₀ → ℂ) := fun t ↦ Rmap (toParam t)
  let proj1 : (Fin m₀ → ℂ) →L[ℝ] Dom :=
    (ContinuousLinearMap.pi fun a : Fin p ↦
      Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd q a))).prod
    ((ContinuousLinearMap.pi fun a : Fin p ↦
      Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd q a))).prod
     (ContinuousLinearMap.pi fun b : Fin q ↦
      Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd p b))))
  let proj2 : (Fin m₀ → ℂ) →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.pi fun b : Fin q ↦
      Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd p b))
  let G₁ : Dom → Dom := fun t ↦ proj1 (Φ_R t)
  let G₂ : Dom → (Fin q → ℝ) := fun t ↦ proj2 (Φ_R t)
  have hΦ_R_an0 : AnalyticAt ℝ Φ_R 0 :=
    ((hR_an (0, 0) (mem_ball_self hδ_in)).restrictScalars.comp_of_eq (toParam.analyticAt 0)
      (map_zero toParam))
  have hG₁_an0 : AnalyticAt ℝ G₁ 0 := (proj1.analyticAt _).comp hΦ_R_an0
  have hG₂_an0 : AnalyticAt ℝ G₂ 0 := (proj2.analyticAt _).comp hΦ_R_an0
  have hΦ0 : Φ_R 0 = 0 := by change Rmap (toParam 0) = 0; rw [map_zero]; exact hR_zero
  have hG₁_0 : G₁ 0 = 0 := by change proj1 (Φ_R 0) = 0; rw [hΦ0, map_zero]
  have hG₂_0 : G₂ 0 = 0 := by change proj2 (Φ_R 0) = 0; rw [hΦ0, map_zero]
  have hDΦ_R0 : ∀ t : Dom,
      fderiv ℝ Φ_R 0 t = Fin.append
        (fun a : Fin p ↦ (t.1 a : ℂ) + I * (t.2.1 a : ℂ))
        (fun b : Fin q ↦ (t.2.2 b : ℂ)) := fun t ↦ by
    have h0 : HasFDerivAt Rmap ((fderiv ℂ Rmap (0, 0)).restrictScalars ℝ) (toParam 0) := by
      rw [map_zero]
      exact (hR_an (0, 0) (mem_ball_self hδ_in)).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hd := (h0.comp (0 : Dom) (toParam.hasFDerivAt (x := (0 : Dom)))).fderiv
    change fderiv ℝ (Rmap ∘ toParam) 0 t = _
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    have hne1 : ∀ (a : Fin p) (b : Fin q), Fin.castAdd q a ≠ Fin.natAdd p b :=
      fun _ _ h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne2 : ∀ (b : Fin q) (a : Fin p), Fin.natAdd p b ≠ Fin.castAdd q a :=
      fun b a h ↦ hne1 a b h.symm
    have hca : ∀ a₁ a₂ : Fin p, Fin.castAdd q a₁ = Fin.castAdd q a₂ ↔ a₁ = a₂ :=
      fun _ _ ↦ ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
    have hna : ∀ b₁ b₂ : Fin q, Fin.natAdd p b₁ = Fin.natAdd p b₂ ↔ b₁ = b₂ :=
      fun _ _ ↦ ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
    have hsplit : toParam t =
        (∑ a : Fin p, (t.1 a : ℂ) • (Pi.single (Fin.castAdd q a) 1, 0)) +
        (∑ b : Fin q, (t.2.2 b : ℂ) • (Pi.single (Fin.natAdd p b) 1, 0)) +
        (∑ a : Fin p, (t.2.1 a : ℂ) • (0, Pi.single a 1)) := by
      apply Prod.ext
      · ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
          simp [toParam, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
            hca, hna, hne1, hne2] <;> rfl
      · ext a; simp [toParam, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]; rfl
    rw [hsplit, map_add, map_add, map_sum, map_sum, map_sum]
    simp_rw [map_smul, hDR0_head, hDR0_tail]
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [Fin.append_left, Finset.sum_apply, Pi.single_apply, hca, hne1, mul_comm]
    · simp [Fin.append_right, Finset.sum_apply, Pi.single_apply, hna, hne2]
  have hDG₁_0 :
      HasStrictFDerivAt G₁ (ContinuousLinearEquiv.refl ℝ Dom : Dom →L[ℝ] Dom) 0 := by
    have hs := hG₁_an0.hasStrictFDerivAt
    have hfd : fderiv ℝ G₁ 0 = ContinuousLinearMap.id ℝ Dom := by
      have hd := (proj1.hasFDerivAt.comp 0 hΦ_R_an0.differentiableAt.hasFDerivAt).fderiv
      have hproj1 : ∀ z : Fin (p + q) → ℂ, proj1 z =
          (fun a ↦ (z (Fin.castAdd q a)).re, fun a ↦ (z (Fin.castAdd q a)).im,
            fun b ↦ (z (Fin.natAdd p b)).re) := fun _ ↦ rfl
      refine ContinuousLinearMap.ext fun t ↦ ?_
      change fderiv ℝ (proj1 ∘ Φ_R) 0 t = t
      rw [hd, ContinuousLinearMap.comp_apply, hDΦ_R0 t, hproj1]
      exact Prod.ext (funext fun a ↦ by simp [Fin.append_left])
        (Prod.ext (funext fun a ↦ by simp [Fin.append_left])
          (funext fun b ↦ by simp [Fin.append_right]))
    rwa [hfd] at hs
  have hDG₂_0 : fderiv ℝ G₂ 0 = 0 := by
    have hd := (proj2.hasFDerivAt.comp 0 hΦ_R_an0.differentiableAt.hasFDerivAt).fderiv
    refine ContinuousLinearMap.ext fun t ↦ funext fun b ↦ ?_
    change (fderiv ℝ (proj2 ∘ Φ_R) 0 t) b = 0
    rw [hd, ContinuousLinearMap.comp_apply, hDΦ_R0 t]; simp [proj2, Fin.append_right]
  let G₁_inv : Dom → Dom := hDG₁_0.localInverse G₁ (ContinuousLinearEquiv.refl ℝ Dom) 0
  have hG₁_inv_an0 : AnalyticAt ℝ G₁_inv 0 := by
    simpa [hG₁_0] using hDG₁_0.analyticAt_localInverse hG₁_an0
  have hG₁_inv_0 : G₁_inv 0 = 0 := by simpa [hG₁_0] using hDG₁_0.localInverse_apply_image
  have hG₁_right_inv : ∀ᶠ t in 𝓝 (0 : Dom), G₁ (G₁_inv t) = t := by
    simpa [hG₁_0] using hDG₁_0.eventually_right_inverse
  let h : Dom → (Fin q → ℝ) := fun t ↦ G₂ (G₁_inv t)
  have hh_an0 : AnalyticAt ℝ h 0 := hG₂_an0.comp_of_eq hG₁_inv_an0 hG₁_inv_0
  have hh_0 : h 0 = 0 := by simp [h, hG₁_inv_0, hG₂_0]
  have hDh_0 : fderiv ℝ h 0 = 0 := by
    have hG₂_hd : HasFDerivAt G₂ (fderiv ℝ G₂ 0) (G₁_inv 0) := by
      rw [hG₁_inv_0]; exact hG₂_an0.differentiableAt.hasFDerivAt
    have hd := (hG₂_hd.comp 0 hG₁_inv_an0.differentiableAt.hasFDerivAt).fderiv
    rw [show fderiv ℝ h 0 = (fderiv ℝ G₂ 0).comp (fderiv ℝ G₁_inv 0) from hd, hDG₂_0,
      ContinuousLinearMap.zero_comp]
  let ι : (Fin (p + q) → ℂ) → EuclideanSpace ℂ (Fin n) :=
    fun z ↦ (EuclideanSpace.equiv (Fin n) ℂ).symm (ι₀ z)
  have hι_an : AnalyticOnNhd ℂ ι (ball (0 : Fin (p + q) → ℂ) δ_out) := fun z hz ↦
    ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.analyticAt _).comp (hι₀_an z hz)
  have hι_inj : Function.Injective (fderiv ℂ ι 0) := by
    have hfd := ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (hι₀_an 0 (mem_ball_self hδ_out)).differentiableAt.hasFDerivAt).fderiv
    change Function.Injective
      (fderiv ℂ ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap ∘ ι₀) 0)
    rw [hfd]; exact (EuclideanSpace.equiv (Fin n) ℂ).symm.injective.comp hι₀_inj
  have hpack_eq_nhd : ∀ᶠ t in 𝓝 (0 : Dom), packCRGraph h t = Φ_R (G₁_inv t) := by
    filter_upwards [hG₁_right_inv] with t ht
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [packCRGraph_castAdd]
      have hre : (Φ_R (G₁_inv t) (Fin.castAdd q a)).re = t.1 a := congrFun (congrArg Prod.fst ht) a
      have him : (Φ_R (G₁_inv t) (Fin.castAdd q a)).im = t.2.1 a :=
        congrFun (congrArg (fun p : Dom ↦ p.2.1) ht) a
      exact Complex.ext (by simp [hre]) (by simp [him])
    · rw [packCRGraph_natAdd]
      have hre : (Φ_R (G₁_inv t) (Fin.natAdd p b)).re = t.2.2 b :=
        congrFun (congrArg (fun p : Dom ↦ p.2.2) ht) b
      have him : (Φ_R (G₁_inv t) (Fin.natAdd p b)).im = h t b := rfl
      exact Complex.ext (by simp [hre]) (by simp [him])
  have hparam_nhd : ∀ᶠ t in 𝓝 (0 : Dom), toParam (G₁_inv t) ∈ ball 0 δ_in :=
    (toParam.continuous.continuousAt.comp hG₁_inv_an0.continuousAt).preimage_mem_nhds
      (by simp [hG₁_inv_0, ball_mem_nhds _ hδ_in])
  have hDh_small : ∀ᶠ t in 𝓝 (0 : Dom), ‖fderiv ℝ h t‖ < (1 : ℝ) / 2 :=
    hh_an0.fderiv.continuousAt.norm.eventually_lt continuousAt_const
      (by rw [hDh_0, norm_zero]; norm_num)
  have hpack_mem_nhd :
      ∀ᶠ t in 𝓝 (0 : Dom), packCRGraph h t ∈ ball (0 : Fin m₀ → ℂ) δ_out := by
    filter_upwards [hpack_eq_nhd, hparam_nhd] with t hteq htpar
    rw [hteq]; exact (hfact _ htpar).1
  obtain ⟨r_h, hr_h, hr_h_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem
      (Filter.inter_mem ((isOpen_analyticAt ℝ h).mem_nhds hh_an0)
        ((isOpen_analyticAt ℝ G₁_inv).mem_nhds hG₁_inv_an0))
      ((hpack_eq_nhd.and hparam_nhd).and (hDh_small.and hpack_mem_nhd)))
  have hι0_eq : ι 0 = χ u₀ := by
    have h1 : ι₀ 0 = F (0, 0) := by
      have h0 := (hfact (0, 0) (mem_ball_self hδ_in)).2; rw [hR_zero] at h0; exact h0.symm
    have h2 : F (0, 0) = toComplexLin n (ofRealPi (χR u₀)) := by
      change toComplexLin n (χC (Γ (A_C (packProdC (0, 0))))) = _
      have hp0 : A_C (packProdC (0, 0)) = 0 := by
        change A_C (packProdC 0) = 0; rw [map_zero, map_zero]
      rw [hp0, hΓ_zero, hχC_real u₀ (mem_ball_self hR_χ)]
    dsimp only [ι]; rw [h1, h2, toComplexLin_ofRealPi]
    exact (realCoordsCLE n).symm_apply_apply (χ u₀)
  refine ⟨p, q, δ_out, r_h, ι, h, hp_pos, hδ_out, hr_h, hι_an, hι_inj, hι0_eq,
    fun t ht ↦ (hr_h_prop t ht).1.1, hh_0, hDh_0, fun t ht ↦ ?_⟩
  have hprops := hr_h_prop t ht
  have hpack_mem : packCRGraph h t ∈ ball (0 : Fin m₀ → ℂ) δ_out := hprops.2.2.2
  refine ⟨hpack_mem, ?_⟩
  let z_t : Fin m₀ → ℂ := packCRGraph h t
  let q_t : (Fin m₀ → ℂ) × (Fin p → ℂ) := toParam (G₁_inv t)
  have hqt_ball : q_t ∈ ball 0 δ_in := hprops.2.1.2
  have hzt_eq : z_t = Rmap q_t := hprops.2.1.1
  let packR : Dom →L[ℝ] (Fin (m₀ + p) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦
      Fin.addCases
        (Fin.addCases
          (fun a ↦ (ContinuousLinearMap.proj (R := ℝ) a).comp (ContinuousLinearMap.fst ℝ _ _))
          (fun b ↦ (ContinuousLinearMap.proj (R := ℝ) b).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
        (fun a ↦ (ContinuousLinearMap.proj (R := ℝ) a).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) idx
  have hpack_param : ∀ d' : Dom, packProdC (toParam d') = ofRealPi (packR d') := fun d' ↦ by
    ext idx; refine Fin.addCases (fun i ↦ ?_) (fun a ↦ ?_) idx
    · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [packProdC, toParam, packR]
    · simp [packProdC, toParam, packR]
  have hAR_ball : A_R (packR (G₁_inv t)) ∈ ball (0 : Fin s → ℝ) ρ := by
    have h1 := hLC_maps q_t (ball_subset_ball (hδ_in_le.trans hδ_out_le) hqt_ball)
    dsimp only [L_C, q_t] at h1
    rw [ContinuousLinearMap.comp_apply, hpack_param, complexifyLinearMap_ofRealPi] at h1
    simpa [mem_ball, dist_eq_norm] using h1
  obtain ⟨u_t, hu_tR, hΓ_ut⟩ := hΓ_real_u (A_R (packR (G₁_inv t))) hAR_ball
  have hu_t_r : u_t ∈ ball u₀ r := ball_subset_ball hR_r_le hu_tR
  have hι_zt : ι z_t = χ u_t := by
    have h1 : ι₀ z_t = F q_t := hzt_eq ▸ (hfact q_t hqt_ball).2.symm
    have h2 : F q_t = toComplexLin n (ofRealPi (χR u_t)) := by
      change toComplexLin n (χC (Γ (A_C (packProdC (toParam (G₁_inv t)))))) = _
      rw [hpack_param, complexifyLinearMap_ofRealPi, hΓ_ut,
        hχC_real u_t (ball_subset_ball hR_χC_le hu_tR)]
    dsimp only [ι]; rw [h1, h2, toComplexLin_ofRealPi]
    exact (realCoordsCLE n).symm_apply_apply (χ u_t)
  have hker_tan : ∀ τ : Dom, ∀ w : Fin m₀ → ℂ,
      TauCeti.leviForm (fun z ↦ P (ι z)) z_t (fderiv ℝ (packCRGraph h) t τ) w = 0 := by
    intro τ w
    have hpack_an_t : AnalyticAt ℝ (packCRGraph h) t := by
      have h1 : AnalyticAt ℝ Rmap (toParam (G₁_inv t)) := (hR_an q_t hqt_ball).restrictScalars
      exact ((h1.comp (toParam.analyticAt (G₁_inv t))).comp hprops.1.2).congr <| by
        filter_upwards [isOpen_ball.mem_nhds ht] with t' ht'; exact (hr_h_prop t' ht').2.1.1.symm
    have hcomp_t : (fun t' ↦ ι (packCRGraph h t')) =ᶠ[𝓝 t]
        (fun t' ↦ (EuclideanSpace.equiv (Fin n) ℂ).symm
          (F₀ (A_C (packProdC (toParam (G₁_inv t')))))) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with t' ht'
      have hp' := hr_h_prop t' ht'
      dsimp only [ι]; rw [hp'.2.1.1, ← (hfact _ hp'.2.1.2).2]; rfl
    have hD_eq : fderiv ℂ ι z_t (fderiv ℝ (packCRGraph h) t τ) =
        (EuclideanSpace.equiv (Fin n) ℂ).symm
          (fderiv ℂ F₀ (ofRealPi (A_R (packR (G₁_inv t))))
            (ofRealPi (A_R (packR (fderiv ℝ G₁_inv t τ))))) := by
      have hd1 : HasFDerivAt (fun t' ↦ ι (packCRGraph h t'))
          (((fderiv ℂ ι z_t).restrictScalars ℝ).comp (fderiv ℝ (packCRGraph h) t)) t := by
        have hι_hd : HasFDerivAt ι ((fderiv ℂ ι z_t).restrictScalars ℝ) (packCRGraph h t) :=
          (hι_an z_t hpack_mem).differentiableAt.hasFDerivAt.restrictScalars ℝ
        exact hι_hd.comp t hpack_an_t.differentiableAt.hasFDerivAt
      have hF0_diff : DifferentiableAt ℂ F₀ (A_C (packProdC (toParam (G₁_inv t)))) :=
        (hF₀_an _ (hLC_maps q_t
          (ball_subset_ball (hδ_in_le.trans hδ_out_le) hqt_ball))).differentiableAt
      let M_R : Dom →L[ℝ] (Fin s → ℂ) :=
        ((A_C.comp (packProdC.comp (ContinuousLinearMap.id ℂ _))).restrictScalars ℝ).comp toParam
      have hinner : HasFDerivAt (fun t' ↦ A_C (packProdC (toParam (G₁_inv t'))))
          (M_R.comp (fderiv ℝ G₁_inv t)) t :=
        M_R.hasFDerivAt.comp t hprops.1.2.differentiableAt.hasFDerivAt
      have hF0_comp : HasFDerivAt (F₀ ∘ fun t' ↦ A_C (packProdC (toParam (G₁_inv t'))))
          (((fderiv ℂ F₀ (A_C (packProdC (toParam (G₁_inv t))))).restrictScalars ℝ).comp
            (M_R.comp (fderiv ℝ G₁_inv t))) t :=
        (hF0_diff.hasFDerivAt.restrictScalars ℝ).comp t hinner
      have hd2 : HasFDerivAt (fun t' ↦ (EuclideanSpace.equiv (Fin n) ℂ).symm
            (F₀ (A_C (packProdC (toParam (G₁_inv t'))))))
          (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp
            (((fderiv ℂ F₀ (A_C (packProdC (toParam (G₁_inv t))))).restrictScalars ℝ).comp
              (M_R.comp (fderiv ℝ G₁_inv t)))) t :=
        (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.restrictScalars
          ℝ).hasFDerivAt (x := F₀ (A_C (packProdC (toParam (G₁_inv t)))))).comp t hF0_comp
      have hv := congrArg (fun L ↦ L τ) ((hd1.congr_of_eventuallyEq hcomp_t.symm).unique hd2)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.id_apply, M_R, hpack_param, A_C, complexifyLinearMap_ofRealPi] at hv
      exact hv
    let ξ_R : Fin s → ℝ := A_R (packR (fderiv ℝ G₁_inv t τ))
    have hD_tan : fderiv ℂ ι z_t (fderiv ℝ (packCRGraph h) t τ) =
        ∑ a : Fin s, ξ_R a • fderiv ℝ χ u_t (Y a u_t) := by
      apply (realCoordsCLE n).injective
      rw [hD_eq]
      have hexp : ofRealPi ξ_R = ∑ a : Fin s, (ξ_R a : ℂ) • Pi.single a 1 := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum]
      simp_rw [map_smul, hDF₀_real _ u_t hAR_ball hu_tR hΓ_ut]
      have hsum_eq : ∑ a : Fin s, (ξ_R a : ℂ) • toFinC (fderiv ℝ χR u_t (Y a u_t)) =
          toFinC (∑ a : Fin s, ξ_R a • fderiv ℝ χR u_t (Y a u_t)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul]; ext k; simp [Complex.real_smul]
      rw [hsum_eq, htoFinC_eq, toComplexLin_ofRealPi, ContinuousLinearEquiv.apply_symm_apply,
        map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, hDχR u_t hu_t_r a]
    have hP_c2_zt : ContDiffAt ℝ 2 P (ι z_t) := hι_zt ▸ hP_c2 u_t hu_t_r
    have hι_c2 : ContDiffAt ℂ 2 ι z_t := (hι_an z_t hpack_mem).contDiffAt
    change TauCeti.leviForm (P ∘ ι) z_t (fderiv ℝ (packCRGraph h) t τ) w = 0
    rw [TauCeti.leviForm_comp_apply hP_c2_zt hι_c2, hι_zt, hD_tan]
    simp_rw [← Complex.coe_smul, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hker u_t hu_t_r a (fderiv ℂ ι z_t w), mul_zero]
  let inc0 : (Fin (p + q) → ℝ) → Dom :=
    fun v ↦ (fun a ↦ v (Fin.castAdd q a), 0, fun b ↦ v (Fin.natAdd p b))
  have htan_span : Submodule.span ℂ
      (Set.range fun i ↦ fderiv ℝ (packCRGraph h) t (inc0 (Pi.single i 1))) = ⊤ :=
    crGraph_tangent_span_top (hprops.1.1).differentiableAt hprops.2.2.1
  intro v w
  have hv_mem : v ∈ Submodule.span ℂ
      (Set.range fun i : Fin (p + q) ↦ fderiv ℝ (packCRGraph h) t (inc0 (Pi.single i 1))) :=
    htan_span ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, rfl⟩ := hv_mem
  rw [map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hker_tan (inc0 (Pi.single i 1)) w, mul_zero]

/-- Specialization of `exists_generic_cr_graph_of_commuting_frame` to a constant-rank stratum
`M = st.Y \ st.YNext` (`st.rH < 2 * n`) of a homogeneous plurisubharmonic polynomial `P` on `ℂ^n`
recording `realCoordsCLE n (ι 0) = x₀`. -/
public theorem exists_generic_cr_graph_of_leviStratum_at
    {n k : ℕ} (hk : 1 ≤ k) {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) (hrH : st.rH < 2 * n) :
    ∃ (p q : ℕ) (r_ι r_h : ℝ)
      (ι : (Fin (p + q) → ℂ) → EuclideanSpace ℂ (Fin n))
      (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)),
      1 ≤ p ∧ 0 < r_ι ∧ 0 < r_h ∧
      AnalyticOnNhd ℂ ι (ball (0 : Fin (p + q) → ℂ) r_ι) ∧
      Function.Injective (fderiv ℂ ι 0) ∧
      realCoordsCLE n (ι 0) = x₀ ∧
      AnalyticOnNhd ℝ h (ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h) ∧
      h 0 = 0 ∧
      fderiv ℝ h 0 = 0 ∧
      (∀ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h,
        packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_ι ∧
        ∀ v w : Fin (p + q) → ℂ,
          TauCeti.leviForm (fun z ↦ P (ι z)) (packCRGraph h t) v w = 0) := by
  classical
  have hP_sm : ContDiff ℝ ∞ P :=
    (show P = (fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y Q) ∘ realCoordsCLE n from
      funext hPQ) ▸ (contDiff_eval_mvPoly Q).comp (realCoordsCLE n).contDiff
  obtain ⟨d_S, r_χ, r_π, u₀, ψ, χ, π, hr_χ, _, _, _, hχ0, hχ_def,
    hψ_an, hχ_an, hπ_an, hχ_prop, htang⟩ := exists_local_cone_chart st hx₀
  obtain ⟨Y, hY_an, hY_basis, hY_comm⟩ :=
    exists_commuting_levi_kernel_frame hk hP_psh hP_sm hP_hom hPQ st hr_χ hχ_def hψ_an hχ_an
      hπ_an hχ_prop htang
  let χ_E : (Fin (d_S + 1) → ℝ) → EuclideanSpace ℂ (Fin n) := fun u ↦ (realCoordsCLE n).symm (χ u)
  have hχ_E_an : AnalyticOnNhd ℝ χ_E (ball u₀ r_χ) := fun u hu ↦
    ((realCoordsCLE n).symm.toContinuousLinearMap.analyticAt _).comp (hχ_an u hu)
  have hP_c2 : ∀ u ∈ ball u₀ r_χ, ContDiffAt ℝ 2 P (χ_E u) := fun _ _ ↦
    (hP_sm.of_le (by norm_cast : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hDχ_E : ∀ u ∈ ball u₀ r_χ, ∀ a,
      fderiv ℝ χ_E u (Y a u) = (realCoordsCLE n).symm (fderiv ℝ χ u (Y a u)) := fun u hu a ↦
    congrArg (fun L ↦ L (Y a u)) ((realCoordsCLE n).symm.toContinuousLinearMap.hasFDerivAt.comp u
      (hχ_an u hu).differentiableAt.hasFDerivAt).fderiv
  have hY_indep : LinearIndependent ℝ (fun a ↦ fderiv ℝ χ_E u₀ (Y a u₀)) := by
    rw [show (fun a ↦ fderiv ℝ χ_E u₀ (Y a u₀)) =
        (realCoordsCLE n).symm.toLinearEquiv.toLinearMap ∘ (fun a ↦ fderiv ℝ χ u₀ (Y a u₀)) from
      funext (hDχ_E u₀ (mem_ball_self hr_χ))]
    exact (hY_basis u₀ (mem_ball_self hr_χ)).1.map' _
      (LinearEquiv.ker (realCoordsCLE n).symm.toLinearEquiv)
  let mulIE : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    (LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) I).restrictScalars ℝ
  let V_u (u : Fin (d_S + 1) → ℝ) : Submodule ℝ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ_E u (Y a u))
  have hH_dim : ∀ u ∈ ball u₀ r_χ,
      Module.finrank ℝ ↥(V_u u ⊓ (V_u u).map mulIE) = 2 * n - st.rH := by
    intro u hu
    let x := ψ (fun i ↦ u i.succ)
    have hx_mem : x ∈ st.Y \ st.YNext := (hχ_prop u hu).2.1
    have hV_eq : V_u u =
        (LinearMap.ker (((matrixBV Q st.f).map (MvPolynomial.eval x)).mulVecLin)).map
          (realCoordsCLE n).symm.toLinearMap := by
      rw [show V_u u = Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ_E u (Y a u)) from rfl,
        show (fun a ↦ fderiv ℝ χ_E u (Y a u)) =
          (realCoordsCLE n).symm.toLinearMap ∘ (fun a ↦ fderiv ℝ χ u (Y a u)) from
          funext (hDχ_E u hu), Set.range_comp, ← Submodule.map_span, (hY_basis u hu).2]
    have hJ_symm : ∀ v : Fin (2 * n) → ℝ,
        (realCoordsCLE n).symm (realJ n *ᵥ v) = I • (realCoordsCLE n).symm v := fun v ↦ by
      let z := (realCoordsCLE n).symm v
      have hv : realCoordsCLE n z = v := (realCoordsCLE n).apply_symm_apply v
      conv_lhs => rw [← hv, realJ_mulVec, ContinuousLinearEquiv.symm_apply_apply]
    have hH_eq : V_u u ⊓ (V_u u).map mulIE =
        (LinearMap.ker (((matrixBH Q st.f).map (MvPolynomial.eval x)).mulVecLin)).map
          (realCoordsCLE n).symm.toLinearMap := by
      rw [hV_eq]; ext z
      simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, ⟨w, ⟨y, hy, rfl⟩, hIw⟩⟩
        refine ⟨v, (matrixBH_mulVec_eq_zero_iff Q st.f x v).mpr ?_, rfl⟩
        have hv' := (matrixBV_mulVec_eq_zero_iff Q st.f x v).mp hv
        have hy' := (matrixBV_mulVec_eq_zero_iff Q st.f x y).mp hy
        have hJv : realJ n *ᵥ v = -y := by
          apply (realCoordsCLE n).symm.injective
          rw [hJ_symm, map_neg]
          have hIw' : I • (realCoordsCLE n).symm y = (realCoordsCLE n).symm v := hIw
          rw [← hIw', smul_smul, Complex.I_mul_I, neg_one_smul]
        exact ⟨hv'.1, by rw [hJv, Matrix.mulVec_neg, hy'.1, neg_zero], hv'.2⟩
      · rintro ⟨v, hv, rfl⟩
        have hv' := (matrixBH_mulVec_eq_zero_iff Q st.f x v).mp hv
        refine ⟨⟨v, (matrixBV_mulVec_eq_zero_iff Q st.f x v).mpr ⟨hv'.1, hv'.2.2⟩, rfl⟩,
          ⟨(realCoordsCLE n).symm (-(realJ n *ᵥ v)), ⟨-(realJ n *ᵥ v), ?_, rfl⟩, ?_⟩⟩
        · rw [matrixBV_mulVec_eq_zero_iff, Matrix.mulVec_neg, Matrix.mulVec_neg, hv'.2.1,
            neg_zero, leviRealMatrixPoly_mulVec_realJ, hv'.2.2, Matrix.mulVec_zero, neg_zero]
          exact ⟨rfl, rfl⟩
        · change I • (realCoordsCLE n).symm (-(realJ n *ᵥ v)) = (realCoordsCLE n).symm v
          rw [map_neg, hJ_symm, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [hH_eq, (Submodule.equivMapOfInjective (realCoordsCLE n).symm.toLinearMap
      (realCoordsCLE n).symm.injective _).finrank_eq.symm]
    exact finrank_ker_mulVecLin_eq_sub (st.hH_det_ne x hx_mem) (st.hH_succ_zero x hx_mem)
  have hH_pos : 0 < Module.finrank ℝ ↥(V_u u₀ ⊓ (V_u u₀).map mulIE) := by
    rw [hH_dim u₀ (mem_ball_self hr_χ)]; omega
  have hH_mono : ∀ u ∈ ball u₀ r_χ,
      Module.finrank ℝ ↥(V_u u₀ ⊓ (V_u u₀).map mulIE) ≤
        Module.finrank ℝ ↥(V_u u ⊓ (V_u u).map mulIE) := fun u hu ↦ by
    rw [hH_dim u₀ (mem_ball_self hr_χ), hH_dim u hu]
  have hker : ∀ u ∈ ball u₀ r_χ, ∀ a : Fin (2 * n - st.rV),
      ∀ w : EuclideanSpace ℂ (Fin n),
        TauCeti.leviForm P (χ_E u) (fderiv ℝ χ_E u (Y a u)) w = 0 := by
    intro u hu a w
    refine leviForm_eq_zero_of_mulVec_eq_zero hPQ ?_ w
    rw [ContinuousLinearEquiv.apply_symm_apply, hDχ_E u hu a,
      ContinuousLinearEquiv.apply_symm_apply, hχ_def u,
      leviRealMatrixPoly_hom hk hP_hom hPQ (hχ_prop u hu).1, Matrix.smul_mulVec]
    have ha_ker : fderiv ℝ χ u (Y a u) ∈
        LinearMap.ker (((matrixBV Q st.f).map
          (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))).mulVecLin) :=
      (hY_basis u hu).2 ▸ Submodule.subset_span ⟨a, rfl⟩
    rw [((matrixBV_mulVec_eq_zero_iff Q st.f _ _).mp (LinearMap.mem_ker.mp ha_ker)).2, smul_zero]
  obtain ⟨p, q, r_ι, r_h, ι, h, hp, hr_ι, hr_h, hι_an, hinj, hι0, hh_an, hh0, hDh0, hlevi⟩ :=
    exists_generic_cr_graph_of_commuting_frame hr_χ hχ_E_an hP_c2 hY_an hY_comm hY_indep
      hH_pos hH_mono hker
  have hι0_x₀ : realCoordsCLE n (ι 0) = x₀ := by
    rw [hι0]; dsimp only [χ_E]; rw [ContinuousLinearEquiv.apply_symm_apply, hχ0]
  exact ⟨p, q, r_ι, r_h, ι, h, hp, hr_ι, hr_h, hι_an, hinj, hι0_x₀, hh_an, hh0, hDh0, hlevi⟩

/-- Existence of a local holomorphic immersion `ι` and real-analytic generic CR graph `h`
on a constant-rank stratum `M = st.Y \ st.YNext` (`st.rH < 2 * n`) of a homogeneous
plurisubharmonic polynomial `P` on `ℂ^n` along which `TauCeti.leviForm (P ∘ ι)` vanishes
identically. -/
public theorem exists_generic_cr_graph_of_leviStratum
    {n k : ℕ} (hk : 1 ≤ k) {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) (hrH : st.rH < 2 * n) :
    ∃ (p q : ℕ) (r_ι r_h : ℝ) (ι : (Fin (p + q) → ℂ) → EuclideanSpace ℂ (Fin n))
      (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)),
      1 ≤ p ∧ 0 < r_ι ∧ 0 < r_h ∧ AnalyticOnNhd ℂ ι (ball (0 : Fin (p + q) → ℂ) r_ι) ∧
      Function.Injective (fderiv ℂ ι 0) ∧
      AnalyticOnNhd ℝ h (ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h) ∧
      h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      (∀ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h,
        packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_ι ∧
        ∀ v w : Fin (p + q) → ℂ,
          TauCeti.leviForm (fun z ↦ P (ι z)) (packCRGraph h t) v w = 0) := by
  obtain ⟨p, q, r_ι, r_h, ι, h, h1, h2, h3, h4, h5, _, h6, h7, h8, h9⟩ :=
    exists_generic_cr_graph_of_leviStratum_at hk hP_psh hP_hom hPQ st hx₀ hrH
  exact ⟨p, q, r_ι, r_h, ι, h, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end PaperLib.Analysis.SeveralComplexVariablesDbar
