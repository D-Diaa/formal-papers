/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet

import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Dirichlet Capacity Continuity and Equilibrium Potential Bridges

Develops the Fukushima–Oshima–Takeda (Chapter 2) capacity and equilibrium-potential theory for
symmetric Dirichlet forms `ProbabilityTheory.SymmetricDirichletForm` unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Variational inequality & monotonicity of equilibrium potentials**:
   * `PaperLib.ProbabilityTheory.SymmetricDirichletForm.equilibriumPotential_innerOne_le`:
     $\mathcal{E}_1(e_U, e_U) \le \mathcal{E}_1(e_U, w)$ for every $w \in \mathcal{F}$ with
     $w \ge 1$ $m$-a.e. on $U$.
   * `PaperLib.ProbabilityTheory.SymmetricDirichletForm.innerOne_equilibriumPotential_sub_nonneg`,
     `PaperLib.ProbabilityTheory.SymmetricDirichletForm.innerOne_equilibriumPotential_eq_openCap`.
   * `PaperLib.ProbabilityTheory.SymmetricDirichletForm.equilibriumPotential_mono`:
     $U \subseteq V \implies e_U \le e_V$ $m$-a.e.
2. **Upward Choquet continuity of capacity**:
   * `PaperLib.ProbabilityTheory.SymmetricDirichletForm.openCap_iUnion_eq_iSup`: for any
     monotone sequence $U_n$, $\mathrm{Cap}_0(\bigcup_n U_n) = \sup_n \mathrm{Cap}_0(U_n)$.
   * `PaperLib.ProbabilityTheory.SymmetricDirichletForm.cap_iUnion_eq_iSup_of_isOpen` and
     `PaperLib.ProbabilityTheory.SymmetricDirichletForm.cap_le_innerOne_of_isOpen_ae`.

An internal non-degenerate two-point example verifies these properties on `(Fin 2, Measure.count)`.

## Main results

* `PaperLib.ProbabilityTheory.SymmetricDirichletForm.equilibriumPotential_innerOne_le`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.innerOne_equilibriumPotential_sub_nonneg`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.innerOne_equilibriumPotential_eq_openCap`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.equilibriumPotential_mono`:
  variational characterization and monotonicity of $1$-equilibrium potentials.
* `PaperLib.ProbabilityTheory.SymmetricDirichletForm.openCap_iUnion_eq_iSup`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.cap_iUnion_eq_iSup_of_isOpen`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.cap_le_innerOne_of_isOpen_ae`:
  upward Choquet continuity and open-set upper bounds for Dirichlet capacities.

## References

* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., De Gruyter Studies in Mathematics 19, Walter de Gruyter, Berlin,
  2011, Chapter 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

section EquilibriumAndCapacity

variable {E : Type*} [MeasurableSpace E] {m : Measure E}

namespace SymmetricDirichletForm

private lemma innerOne_sub_eq (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne u (v - u) = ℰ.innerOne u v - ℰ.innerOne u u := by
  simp only [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_sub,
    Submodule.coe_sub, inner_sub_right]
  ring

private lemma innerOne_add_smul_self (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) (t : ℝ) :
    ℰ.innerOne (u + t • v) (u + t • v) =
      ℰ.innerOne u u + 2 * t * ℰ.innerOne u v + t ^ 2 * ℰ.innerOne v v := by
  simp only [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    ℰ.isBeurlingDeny.symm v u, real_inner_comm (v : Lp ℝ 2 m) (u : Lp ℝ 2 m)]
  ring

private lemma innerOne_sub_self_eq (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne (u - v) (u - v) =
      ℰ.innerOne u u + ℰ.innerOne v v - 2 * ℰ.innerOne v u := by
  simp only [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_sub,
    LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left, inner_sub_right,
    ℰ.isBeurlingDeny.symm u v, real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]
  ring

/-- **Variational inequality for the 1-equilibrium potential**: if `ℰ.openCap U < ⊤` and
`w ∈ ℰ.domain` satisfies `w ≥ 1` `m`-a.e. on `U`, then
`ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU) ≤
  ℰ.innerOne (ℰ.equilibriumPotential hU) w`. -/
theorem equilibriumPotential_innerOne_le (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {w : ℰ.domain}
    (hw : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (w : E → ℝ) x) :
    ℰ.innerOne (ℰ.equilibriumPotential hU) (ℰ.equilibriumPotential hU) ≤
      ℰ.innerOne (ℰ.equilibriumPotential hU) w := by
  let e := ℰ.equilibriumPotential hU
  let d : ℰ.domain := w - e
  have he_adm : ∀ᵐ x ∂m, x ∈ U → (e : E → ℝ) x = 1 :=
    (ℰ.equilibriumPotential_ae_properties hU).2.2
  have hpoly : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ 2 * t * ℰ.innerOne e d + t ^ 2 * ℰ.innerOne d d := by
    intro t ht0 ht1
    let z : ℰ.domain := e + t • d
    have hz_adm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (z : E → ℝ) x := by
      filter_upwards [he_adm, hw,
        Lp.coeFn_add (e : Lp ℝ 2 m) ((t • d : ℰ.domain) : Lp ℝ 2 m),
        Lp.coeFn_smul t (d : Lp ℝ 2 m),
        Lp.coeFn_sub (w : Lp ℝ 2 m) (e : Lp ℝ 2 m)] with x hxe hxw hadd hsm hsub hxU
      change 1 ≤ (((e + t • d : ℰ.domain) : Lp ℝ 2 m) : E → ℝ) x
      rw [Submodule.coe_add, hadd, Pi.add_apply, Submodule.coe_smul, hsm, Pi.smul_apply,
        smul_eq_mul, hxe hxU]
      have hd_eq : (d : Lp ℝ 2 m) x = (w : Lp ℝ 2 m) x - (e : Lp ℝ 2 m) x := by
        change ((w - e : ℰ.domain) : Lp ℝ 2 m) x = _
        rw [Submodule.coe_sub, hsub, Pi.sub_apply]
      rw [hd_eq, hxe hxU]
      nlinarith [hxw hxU]
    have hcap_le : (ℰ.openCap U).toReal ≤ ℰ.innerOne z z := by
      have hle := ℰ.openCap_le_of_ae hz_adm
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (ℰ.innerOne_nonneg z))
    rw [show z = e + t • d from rfl, innerOne_add_smul_self ℰ e d t,
      ℰ.equilibriumPotential_innerOne hU] at hcap_le
    linarith
  have hlin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ 2 * ℰ.innerOne e d + t * ℰ.innerOne d d := by
    intro t ⟨ht0, ht1⟩
    have h1 := hpoly t ht0 ht1.le
    have hfac : 2 * t * ℰ.innerOne e d + t ^ 2 * ℰ.innerOne d d =
        t * (2 * ℰ.innerOne e d + t * ℰ.innerOne d d) := by ring
    rw [hfac] at h1
    exact nonneg_of_mul_nonneg_right h1 ht0
  have hev : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      0 ≤ 2 * ℰ.innerOne e d + t * ℰ.innerOne d d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hlin t ht
  have htend : Tendsto (fun t : ℝ ↦ 2 * ℰ.innerOne e d + t * ℰ.innerOne d d)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (2 * ℰ.innerOne e d)) := by
    have h0 : Tendsto (fun t : ℝ ↦ 2 * ℰ.innerOne e d + t * ℰ.innerOne d d)
        (𝓝 (0 : ℝ)) (𝓝 (2 * ℰ.innerOne e d + 0 * ℰ.innerOne d d)) :=
      tendsto_const_nhds.add (continuous_id.continuousAt.tendsto.mul tendsto_const_nhds)
    simpa only [zero_mul, add_zero] using h0.mono_left nhdsWithin_le_nhds
  have hnonneg : 0 ≤ 2 * ℰ.innerOne e d := ge_of_tendsto htend hev
  rw [innerOne_sub_eq ℰ e w] at hnonneg
  linarith

/-- Nonnegativity of `ℰ.innerOne (ℰ.equilibriumPotential hU) (w - ℰ.equilibriumPotential hU)` for
any `w ≥ 1` `m`-a.e. on `U`. -/
theorem innerOne_equilibriumPotential_sub_nonneg (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {w : ℰ.domain}
    (hw : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (w : E → ℝ) x) :
    0 ≤ ℰ.innerOne (ℰ.equilibriumPotential hU) (w - ℰ.equilibriumPotential hU) := by
  rw [innerOne_sub_eq ℰ]
  linarith [equilibriumPotential_innerOne_le ℰ hU hw]

/-- Exact orthogonality pairing for the equilibrium potential: if `w ∈ ℰ.domain` equals `1`
`m`-a.e. on `U`, then `ℰ.innerOne (ℰ.equilibriumPotential hU) w = (ℰ.openCap U).toReal`. -/
theorem innerOne_equilibriumPotential_eq_openCap (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {w : ℰ.domain}
    (hw : ∀ᵐ x ∂m, x ∈ U → (w : E → ℝ) x = 1) :
    ℰ.innerOne (ℰ.equilibriumPotential hU) w = (ℰ.openCap U).toReal := by
  let e := ℰ.equilibriumPotential hU
  let v : ℰ.domain := (2 : ℝ) • e - w
  have hv_adm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (v : E → ℝ) x := by
    filter_upwards [(ℰ.equilibriumPotential_ae_properties hU).2.2, hw,
      Lp.coeFn_sub (((2 : ℝ) • e : ℰ.domain) : Lp ℝ 2 m) (w : Lp ℝ 2 m),
      Lp.coeFn_smul (2 : ℝ) (e : Lp ℝ 2 m)] with x hxe hxw hsub hsm hxU
    change 1 ≤ (((2 : ℝ) • e - w : ℰ.domain) : Lp ℝ 2 m) x
    rw [Submodule.coe_sub, hsub, Pi.sub_apply, Submodule.coe_smul, hsm, Pi.smul_apply,
      smul_eq_mul, hxe hxU, hxw hxU]
    norm_num
  have hge1 := equilibriumPotential_innerOne_le ℰ hU (hw.mono fun x h hxU ↦ (h hxU).symm.le)
  have hge2 := equilibriumPotential_innerOne_le ℰ hU hv_adm
  have hv_eq : ℰ.innerOne e v = 2 * ℰ.innerOne e e - ℰ.innerOne e w := by
    dsimp only [v]
    simp only [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply, map_sub, map_smul,
      smul_eq_mul, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
    ring
  rw [hv_eq] at hge2
  rw [← ℰ.equilibriumPotential_innerOne hU]
  linarith

/-- **Monotonicity of equilibrium potentials**: if `U ⊆ V` and `ℰ.openCap V < ⊤`, then
`(ℰ.equilibriumPotential hU : E → ℝ) ≤ᵐ[m] (ℰ.equilibriumPotential hV : E → ℝ)`. -/
theorem equilibriumPotential_mono (ℰ : SymmetricDirichletForm m)
    {U V : Set E} (hUV : U ⊆ V) (hV : ℰ.openCap V < ⊤)
    (hU : ℰ.openCap U < ⊤ := (ℰ.openCap_mono hUV).trans_lt hV) :
    ((ℰ.equilibriumPotential hU : ℰ.domain) : E → ℝ) ≤ᵐ[m]
      ((ℰ.equilibriumPotential hV : ℰ.domain) : E → ℝ) := by
  let eU := ℰ.equilibriumPotential hU
  let eV := ℰ.equilibriumPotential hV
  let infUV : ℰ.domain := ⟨(eU : Lp ℝ 2 m) ⊓ (eV : Lp ℝ 2 m), ℰ.isBeurlingDeny.inf_mem eU eV⟩
  let supUV : ℰ.domain := ⟨(eU : Lp ℝ 2 m) ⊔ (eV : Lp ℝ 2 m), ℰ.isBeurlingDeny.sup_mem eU eV⟩
  have hinf_adm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (infUV : E → ℝ) x := by
    filter_upwards [(ℰ.equilibriumPotential_ae_properties hU).2.2,
      (ℰ.equilibriumPotential_ae_properties hV).2.2,
      Lp.coeFn_inf (eU : Lp ℝ 2 m) (eV : Lp ℝ 2 m)] with x hxU hxV hinf hx
    change 1 ≤ ((eU : Lp ℝ 2 m) ⊓ (eV : Lp ℝ 2 m)) x
    rw [hinf, Pi.inf_apply]
    exact le_min (hxU hx).symm.le (hxV (hUV hx)).symm.le
  have hsup_adm : ∀ᵐ x ∂m, x ∈ V → 1 ≤ (supUV : E → ℝ) x := by
    filter_upwards [(ℰ.equilibriumPotential_ae_properties hV).2.2,
      Lp.coeFn_sup (eU : Lp ℝ 2 m) (eV : Lp ℝ 2 m)] with x hxV hsup hx
    change 1 ≤ ((eU : Lp ℝ 2 m) ⊔ (eV : Lp ℝ 2 m)) x
    rw [hsup, Pi.sup_apply]
    exact (hxV hx).symm.le.trans (le_max_right _ _)
  have hcap_inf : (ℰ.openCap U).toReal ≤ ℰ.innerOne infUV infUV :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ℰ.openCap_le_of_ae hinf_adm)).trans_eq
      (ENNReal.toReal_ofReal (ℰ.innerOne_nonneg infUV))
  have hcap_sup : (ℰ.openCap V).toReal ≤ ℰ.innerOne supUV supUV :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ℰ.openCap_le_of_ae hsup_adm)).trans_eq
      (ENNReal.toReal_ofReal (ℰ.innerOne_nonneg supUV))
  have hsubmod := ℰ.innerOne_sup_add_inf_le eU eV
  have hinf_le : ℰ.innerOne infUV infUV ≤ (ℰ.openCap U).toReal := by
    linarith [ℰ.equilibriumPotential_innerOne hU, ℰ.equilibriumPotential_innerOne hV]
  have heq : infUV = eU := ℰ.equilibriumPotential_unique hU hinf_adm hinf_le
  filter_upwards [Lp.coeFn_inf (eU : Lp ℝ 2 m) (eV : Lp ℝ 2 m)] with x hinf
  have hcoe : (eU : E → ℝ) x = (infUV : E → ℝ) x := by rw [heq]
  change (eU : E → ℝ) x ≤ (eV : E → ℝ) x
  rw [hcoe]
  change ((eU : Lp ℝ 2 m) ⊓ (eV : Lp ℝ 2 m)) x ≤ (eV : E → ℝ) x
  rw [hinf, Pi.inf_apply]
  exact min_le_right _ _

/-- **Choquet upward continuity of `openCap`**: for every monotone sequence `U : ℕ → Set E`,
`ℰ.openCap (⋃ n, U n) = ⨆ n, ℰ.openCap (U n)`. -/
theorem openCap_iUnion_eq_iSup (ℰ : SymmetricDirichletForm m)
    {U : ℕ → Set E} (hU : Monotone U) :
    ℰ.openCap (⋃ n, U n) = ⨆ n, ℰ.openCap (U n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ℰ.openCap_mono (subset_iUnion U n))
  by_cases htop : (⨆ n, ℰ.openCap (U n)) = ⊤
  · rw [htop]; exact le_top
  have hfin : ∀ n, ℰ.openCap (U n) < ⊤ := fun n ↦
    (le_iSup (fun k ↦ ℰ.openCap (U k)) n).trans_lt (lt_top_iff_ne_top.mpr htop)
  let e : ℕ → ℰ.domain := fun n ↦ ℰ.equilibriumPotential (hfin n)
  let v : ℕ → Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one := fun n ↦ ⟨e n⟩
  let a : ℕ → ℝ := fun n ↦ (ℰ.openCap (U n)).toReal
  have ha_mono : Monotone a := fun k n hkn ↦
    ENNReal.toReal_mono (hfin n).ne (ℰ.openCap_mono (hU hkn))
  have ha_bdd : BddAbove (Set.range a) := ⟨(⨆ k, ℰ.openCap (U k)).toReal, by
    rintro _ ⟨n, rfl⟩
    exact ENNReal.toReal_mono htop (le_iSup (fun k ↦ ℰ.openCap (U k)) n)⟩
  have ha_tend : Tendsto a atTop (𝓝 (⨆ n, a n)) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hdiff_le : ∀ {k n : ℕ}, k ≤ n → ℰ.innerOne (e n - e k) (e n - e k) ≤ a n - a k := by
    intro k n hkn
    have he_adm : ∀ᵐ x ∂m, x ∈ U k → 1 ≤ (e n : E → ℝ) x := by
      filter_upwards [(ℰ.equilibriumPotential_ae_properties (hfin n)).2.2] with x hx hxk
      exact (hx (hU hkn hxk)).symm.le
    have hge := equilibriumPotential_innerOne_le ℰ (hfin k) he_adm
    rw [innerOne_sub_self_eq ℰ (e n) (e k), ℰ.equilibriumPotential_innerOne (hfin n),
      ℰ.equilibriumPotential_innerOne (hfin k)]
    linarith [ℰ.equilibriumPotential_innerOne (hfin k)]
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_tend.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk n hn ↦ ?_⟩
    have hdist_le : dist (v k) (v n) ^ 2 ≤ |a k - a n| := by
      rw [dist_eq_norm, show v k - v n = ⟨e k - e n⟩ from rfl,
        ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
      rcases le_total k n with hkn | hnk
      · have hsymm : ℰ.innerOne (e k - e n) (e k - e n) = ℰ.innerOne (e n - e k) (e n - e k) := by
          rw [show e k - e n = (-1 : ℝ) • (e n - e k) by simp [sub_eq_add_neg, add_comm],
            ℰ.innerOne_smul_left, ℰ.innerOne_smul_right]
          ring
        rw [hsymm]
        exact (hdiff_le hkn).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact (hdiff_le hnk).trans (le_abs_self _)
    have hsq : dist (v k) (v n) ^ 2 < ε ^ 2 := by
      have h1 := hN k hk n hn
      rw [Real.dist_eq] at h1
      exact hdist_le.trans_lt h1
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
  obtain ⟨v_lim, hv_tend⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hnorm_tend : Tendsto (fun n ↦ ℰ.innerOne (e n - v_lim.toSub) (e n - v_lim.toSub))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖v n - v_lim‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend).pow 2
    refine h1.congr fun n ↦ ?_
    rw [show v n - v_lim = ⟨e n - v_lim.toSub⟩ from rfl,
      ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
  have hLp_tend : Tendsto (fun n ↦ (e n : Lp ℝ 2 m)) atTop (𝓝 (v_lim.toSub : Lp ℝ 2 m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [Real.sqrt_zero] using hnorm_tend.sqrt)
    rw [← Submodule.coe_sub]
    exact Real.le_sqrt_of_sq_le (ℰ.lp_norm_sq_le_innerOne (e n - v_lim.toSub))
  obtain ⟨ns, hns_tend, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae'
  have hlim_adm_k (k : ℕ) : ∀ᵐ x ∂m, x ∈ U k → 1 ≤ (v_lim.toSub : E → ℝ) x := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hns_tend.eventually_ge_atTop k)
    have hns_ge : ∀ n : ℕ, ∀ᵐ x ∂m, x ∈ U k → 1 ≤ (e (ns (n + N)) : E → ℝ) x := fun n ↦ by
      filter_upwards [(ℰ.equilibriumPotential_ae_properties (hfin (ns (n + N)))).2.2]
        with x hx hxk
      exact (hx (hU (hN (n + N) (Nat.le_add_left N n)) hxk)).symm.le
    filter_upwards [hns_ae, ae_all_iff.mpr hns_ge] with x hx_tend hx_ge hxk
    have hshift : Tendsto (fun n ↦ ((e (ns (n + N)) : Lp ℝ 2 m) : E → ℝ) x)
        atTop (𝓝 ((v_lim.toSub : E → ℝ) x)) :=
      hx_tend.comp (tendsto_add_atTop_nat N)
    exact ge_of_tendsto hshift (Eventually.of_forall fun n ↦ hx_ge n hxk)
  have hlim_adm : ∀ᵐ x ∂m, x ∈ (⋃ k, U k) → 1 ≤ (v_lim.toSub : E → ℝ) x := by
    filter_upwards [ae_all_iff.mpr hlim_adm_k] with x hx hmem
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hmem
    exact hx k hxk
  have hen_lim : Tendsto (fun n ↦ ℰ.innerOne (e n) (e n)) atTop
      (𝓝 (ℰ.innerOne v_lim.toSub v_lim.toSub)) := by
    have hnorm : Tendsto (fun n ↦ ‖v n‖ ^ 2) atTop (𝓝 (‖v_lim‖ ^ 2)) :=
      (hv_tend.norm).pow 2
    rw [show (fun n ↦ ℰ.innerOne (e n) (e n)) = fun n ↦ ‖v n‖ ^ 2 from
      funext fun n ↦ ℰ.innerOne_self_eq_energyOneVec_norm_sq (e n),
      ℰ.innerOne_self_eq_energyOneVec_norm_sq v_lim.toSub]
    exact hnorm
  have heq_inner : ℰ.innerOne v_lim.toSub v_lim.toSub = ⨆ n, a n := by
    refine tendsto_nhds_unique hen_lim ?_
    exact ha_tend.congr fun n ↦ (ℰ.equilibriumPotential_innerOne (hfin n)).symm
  refine (ℰ.openCap_le_of_ae hlim_adm).trans ?_
  rw [heq_inner]
  have hofReal_tend : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop
      (𝓝 (ENNReal.ofReal (⨆ n, a n))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha_tend
  have hofReal_le : ENNReal.ofReal (⨆ n, a n) ≤ ⨆ n, ℰ.openCap (U n) := by
    refine le_of_tendsto hofReal_tend (Eventually.of_forall fun n ↦ ?_)
    rw [show ENNReal.ofReal (a n) = ℰ.openCap (U n) from ENNReal.ofReal_toReal (hfin n).ne]
    exact le_iSup (fun k ↦ ℰ.openCap (U k)) n
  exact hofReal_le

/-- Upward Choquet continuity of `cap` on monotone sequences of open sets. -/
theorem cap_iUnion_eq_iSup_of_isOpen [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {U : ℕ → Set E} (hU_mono : Monotone U) (hU_open : ∀ n, IsOpen (U n)) :
    ℰ.cap (⋃ n, U n) = ⨆ n, ℰ.cap (U n) := by
  rw [ℰ.cap_eq_openCap (isOpen_iUnion hU_open), openCap_iUnion_eq_iSup ℰ hU_mono]
  simp_rw [ℰ.cap_eq_openCap (hU_open _)]

/-- Upper bound for `ℰ.cap A` from an `ℰ.domain` element dominating `1` `m`-a.e. on an open
neighborhood `U ⊇ A`. -/
theorem cap_le_innerOne_of_isOpen_ae [TopologicalSpace E] (ℰ : SymmetricDirichletForm m)
    {A U : Set E} (hU : IsOpen U) (hAU : A ⊆ U) {u : ℰ.domain}
    (hu : ∀ᵐ x ∂m, x ∈ U → 1 ≤ (u : E → ℝ) x) :
    ℰ.cap A ≤ ENNReal.ofReal (ℰ.innerOne u u) :=
  (ℰ.cap_mono hAU).trans ((ℰ.cap_eq_openCap hU).symm ▸ ℰ.openCap_le_of_ae hu)

end SymmetricDirichletForm

end EquilibriumAndCapacity

section Witness

private noncomputable def fin2CountBilin :
    (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) →ₗ[ℝ]
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' _ _ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, inner_add_left,
      LinearMap.add_apply]
  map_smul' _ _ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, inner_smul_left,
      conj_trivial, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]

private lemma memLp_fin2_count (f : Fin 2 → ℝ) :
    MemLp f 2 (Measure.count : Measure (Fin 2)) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private lemma isBeurlingDeny_fin2Count :
    Analysis.IsBeurlingDenyDirichletForm (Measure.count : Measure (Fin 2))
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) fin2CountBilin := by
  rw [Analysis.isBeurlingDenyDirichletForm_iff]
  refine ⟨dense_univ, fun u v ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · change ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪(v.1 : Lp ℝ 2 Measure.count), (u.1 : Lp ℝ 2 Measure.count)⟫_ℝ
    exact real_inner_comm _ _
  · change 0 ≤ ⟪(u.1 : Lp ℝ 2 Measure.count), (u.1 : Lp ℝ 2 Measure.count)⟫_ℝ
    exact real_inner_self_nonneg
  · intro s hs
    have hcauchy : CauchySeq (fun n ↦ (s n).1) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      dsimp only [fin2CountBilin, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [Submodule.coe_sub, real_inner_self_eq_norm_sq, ← two_mul] at h1
      have hsq : dist (s m).1 (s n).1 ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm]; linarith [sq_nonneg ‖(s m).1 - (s n).1‖]
      exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨⟨u, Submodule.mem_top⟩, ?_⟩
    have hnorm : Tendsto (fun n ↦ ‖(s n).1 - u‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2
    have hsum : Tendsto (fun n ↦ 2 * ‖(s n).1 - u‖ ^ 2) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul hnorm
    rw [mul_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [fin2CountBilin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_sub, real_inner_self_eq_norm_sq]
    ring
  · intro u
    let f_star (x : Fin 2) : ℝ := Analysis.unitCutoff ((u.1 : Fin 2 → ℝ) x)
    have hf_le (x : Fin 2) : |f_star x| ≤ |(u.1 : Fin 2 → ℝ) x| := by
      simpa [f_star, Analysis.unitCutoff_zero] using
        Analysis.abs_unitCutoff_sub_le ((u.1 : Fin 2 → ℝ) x) 0
    have hf_mem := memLp_fin2_count f_star
    let u_star : Lp ℝ 2 (Measure.count : Measure (Fin 2)) := hf_mem.toLp f_star
    refine ⟨⟨u_star, Submodule.mem_top⟩, hf_mem.coeFn_toLp, ?_⟩
    dsimp only [fin2CountBilin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ real_inner_self_nonneg)
      ((Lp.memLp u.1).integrable_mul (Lp.memLp u.1)) ?_
    filter_upwards [hf_mem.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    change (u_star : Fin 2 → ℝ) x * (u_star : Fin 2 → ℝ) x ≤
      (u.1 : Fin 2 → ℝ) x * (u.1 : Fin 2 → ℝ) x
    rw [hx, ← sq, ← sq, ← sq_abs (f_star x), ← sq_abs ((u.1 : Fin 2 → ℝ) x)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hf_le x)

private noncomputable def fin2CountForm :
    SymmetricDirichletForm (Measure.count : Measure (Fin 2)) where
  domain := ⊤
  form := fin2CountBilin
  isBeurlingDeny := isBeurlingDeny_fin2Count

private lemma fin2CountForm_innerOne_self (u : fin2CountForm.domain) :
    fin2CountForm.innerOne u u = 2 * ∫ x : Fin 2, ((u : Fin 2 → ℝ) x) ^ 2 ∂Measure.count := by
  rw [ProbabilityTheory.SymmetricDirichletForm.innerOne_apply]
  have hform : fin2CountForm.form u u =
      ⟪(u.1 : Lp ℝ 2 Measure.count), (u.1 : Lp ℝ 2 Measure.count)⟫_ℝ := rfl
  rw [hform, ← two_mul, L2.inner_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Non-degenerate capacity and equilibrium witness on `(Fin 2, Measure.count)`**:
for the pure-killing Dirichlet form `ℰ(u, v) = ⟨u, v⟩_{L²}` on `Fin 2`,
the nested open sets `{0} ⊆ {0, 1}` have strictly increasing capacities `2 < 4`, strictly
ordered equilibrium potentials `e_{0} ≤ᵐ e_{0,1}`, monotone union convergence, and
quasi-continuous closure of lattice combinations. -/
private theorem witness_dirichletCapacityBridge :
    let _ : TopologicalSpace (Fin 2) := ⊥
    let _ : MeasurableSpace (Fin 2) := ⊤
    ∃ (ℰ : SymmetricDirichletForm (Measure.count : Measure (Fin 2)))
      (h0 : ℰ.openCap ({0} : Set (Fin 2)) < ⊤)
      (h01 : ℰ.openCap ({0, 1} : Set (Fin 2)) < ⊤),
      ℰ.openCap ({0} : Set (Fin 2)) = 2 ∧
      ℰ.openCap ({0, 1} : Set (Fin 2)) = 4 ∧
      ℰ.cap ({0} : Set (Fin 2)) < ℰ.cap ({0, 1} : Set (Fin 2)) ∧
      ((ℰ.equilibriumPotential h0 : ℰ.domain) : Fin 2 → ℝ) ≤ᵐ[Measure.count]
        ((ℰ.equilibriumPotential h01 : ℰ.domain) : Fin 2 → ℝ) ∧
      ℰ.IsQuasiContinuous (fun x : Fin 2 ↦ |(if x = 0 then (1 : ℝ) else 0) + (1 : ℝ)|) := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  let _ : MeasurableSpace (Fin 2) := ⊤
  let e₀Fun : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
  let e₀₁Fun : Fin 2 → ℝ := fun _ ↦ 1
  have hmem₀ := memLp_fin2_count e₀Fun
  have hmem₀₁ := memLp_fin2_count e₀₁Fun
  let u₀ : fin2CountForm.domain := ⟨hmem₀.toLp e₀Fun, Submodule.mem_top⟩
  let u₀₁ : fin2CountForm.domain := ⟨hmem₀₁.toLp e₀₁Fun, Submodule.mem_top⟩
  have hin₀ : fin2CountForm.innerOne u₀ u₀ = 2 := by
    rw [fin2CountForm_innerOne_self u₀]
    have hint : ∫ x : Fin 2, ((u₀ : Fin 2 → ℝ) x) ^ 2 ∂Measure.count = 1 := by
      have heq : ∫ x : Fin 2, ((u₀ : Fin 2 → ℝ) x) ^ 2 ∂Measure.count =
          ∫ x : Fin 2, (e₀Fun x) ^ 2 ∂Measure.count := by
        refine integral_congr_ae ?_
        filter_upwards [hmem₀.coeFn_toLp] with x hx
        change ((hmem₀.toLp e₀Fun : Fin 2 → ℝ) x) ^ 2 = (e₀Fun x) ^ 2
        rw [hx]
      rw [heq, integral_fintype Integrable.of_finite]
      simp [e₀Fun]
    rw [hint, mul_one]
  have hin₀₁ : fin2CountForm.innerOne u₀₁ u₀₁ = 4 := by
    rw [fin2CountForm_innerOne_self u₀₁]
    have hint : ∫ x : Fin 2, ((u₀₁ : Fin 2 → ℝ) x) ^ 2 ∂Measure.count = 2 := by
      have heq : ∫ x : Fin 2, ((u₀₁ : Fin 2 → ℝ) x) ^ 2 ∂Measure.count =
          ∫ x : Fin 2, (e₀₁Fun x) ^ 2 ∂Measure.count := by
        refine integral_congr_ae ?_
        filter_upwards [hmem₀₁.coeFn_toLp] with x hx
        change ((hmem₀₁.toLp e₀₁Fun : Fin 2 → ℝ) x) ^ 2 = (e₀₁Fun x) ^ 2
        rw [hx]
      rw [heq, integral_fintype Integrable.of_finite]
      simp [e₀₁Fun]
    rw [hint]; norm_num
  have hadm₀ : ∀ᵐ x : Fin 2 ∂Measure.count, x ∈ ({0} : Set (Fin 2)) → 1 ≤ (u₀ : Fin 2 → ℝ) x := by
    filter_upwards [hmem₀.coeFn_toLp] with x hx hmem
    change 1 ≤ ((hmem₀.toLp e₀Fun) : Fin 2 → ℝ) x
    rw [hx, Set.mem_singleton_iff.mp hmem]
    simp [e₀Fun]
  have hadm₀₁ : ∀ᵐ x : Fin 2 ∂Measure.count,
      x ∈ ({0, 1} : Set (Fin 2)) → 1 ≤ (u₀₁ : Fin 2 → ℝ) x := by
    filter_upwards [hmem₀₁.coeFn_toLp] with x hx _
    change 1 ≤ ((hmem₀₁.toLp e₀₁Fun) : Fin 2 → ℝ) x
    rw [hx]
  have hup₀ : fin2CountForm.openCap ({0} : Set (Fin 2)) ≤ 2 := by
    have h := fin2CountForm.openCap_le_of_ae hadm₀
    rwa [hin₀, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h
  have hup₀₁ : fin2CountForm.openCap ({0, 1} : Set (Fin 2)) ≤ 4 := by
    have h := fin2CountForm.openCap_le_of_ae hadm₀₁
    rwa [hin₀₁, show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] at h
  have hlow₀ : 2 ≤ fin2CountForm.openCap ({0} : Set (Fin 2)) := by
    rw [ProbabilityTheory.SymmetricDirichletForm.openCap_apply]
    refine le_iInf₂ fun w hw ↦ ?_
    have hw_ae : ∀ᵐ x : Fin 2 ∂Measure.count, x ∈ ({0} : Set (Fin 2)) → 1 ≤ (w : Fin 2 → ℝ) x := hw
    have h0_le : 1 ≤ (w : Fin 2 → ℝ) 0 := by
      by_contra hnot
      have hsub : ({0} : Set (Fin 2)) ⊆
          {y : Fin 2 | ¬ (y ∈ ({0} : Set (Fin 2)) → 1 ≤ (w : Fin 2 → ℝ) y)} := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact fun h ↦ hnot (h rfl)
      have h0 : Measure.count ({0} : Set (Fin 2)) = 0 :=
        measure_mono_null hsub (ae_iff.mp hw_ae)
      simp at h0
    have hnorm_sq : 1 ≤ ∫ x : Fin 2, ((w : Fin 2 → ℝ) x) ^ 2 ∂Measure.count := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Fin.sum_univ_two, Measure.count_singleton, Measure.real_def, ENNReal.toReal_one,
        one_smul]
      nlinarith [sq_nonneg ((w : Fin 2 → ℝ) 1)]
    have h2 : 2 ≤ fin2CountForm.innerOne w w := by
      rw [fin2CountForm_innerOne_self w]
      linarith
    exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal h2
  have hlow₀₁ : 4 ≤ fin2CountForm.openCap ({0, 1} : Set (Fin 2)) := by
    rw [ProbabilityTheory.SymmetricDirichletForm.openCap_apply]
    refine le_iInf₂ fun w hw ↦ ?_
    have hw_ae : ∀ᵐ x : Fin 2 ∂Measure.count,
        x ∈ ({0, 1} : Set (Fin 2)) → 1 ≤ (w : Fin 2 → ℝ) x := hw
    have hall : ∀ x : Fin 2, 1 ≤ (w : Fin 2 → ℝ) x := fun x ↦ by
      by_contra hnot
      have hsub : ({x} : Set (Fin 2)) ⊆
          {y : Fin 2 | ¬ (y ∈ ({0, 1} : Set (Fin 2)) → 1 ≤ (w : Fin 2 → ℝ) y)} := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        refine fun h ↦ hnot (h ?_)
        fin_cases x <;> simp
      have h0 : Measure.count ({x} : Set (Fin 2)) = 0 :=
        measure_mono_null hsub (ae_iff.mp hw_ae)
      simp at h0
    have hnorm_sq : 2 ≤ ∫ x : Fin 2, ((w : Fin 2 → ℝ) x) ^ 2 ∂Measure.count := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Fin.sum_univ_two, Measure.count_singleton, Measure.real_def, ENNReal.toReal_one,
        one_smul]
      nlinarith [hall 0, hall 1]
    have h4 : 4 ≤ fin2CountForm.innerOne w w := by
      rw [fin2CountForm_innerOne_self w]
      linarith
    exact (by norm_num : (4 : ℝ≥0∞) = ENNReal.ofReal 4) ▸ ENNReal.ofReal_le_ofReal h4
  have heq₀ : fin2CountForm.openCap ({0} : Set (Fin 2)) = 2 := le_antisymm hup₀ hlow₀
  have heq₀₁ : fin2CountForm.openCap ({0, 1} : Set (Fin 2)) = 4 := le_antisymm hup₀₁ hlow₀₁
  have hfin₀ : fin2CountForm.openCap ({0} : Set (Fin 2)) < ⊤ := heq₀ ▸ by norm_num
  have hfin₀₁ : fin2CountForm.openCap ({0, 1} : Set (Fin 2)) < ⊤ := heq₀₁ ▸ by norm_num
  have hqc : fin2CountForm.IsQuasiContinuous
      (fun x : Fin 2 ↦ |(if x = 0 then (1 : ℝ) else 0) + (1 : ℝ)|) :=
    ProbabilityTheory.SymmetricDirichletForm.IsQuasiContinuous.abs
      (ProbabilityTheory.SymmetricDirichletForm.IsQuasiContinuous.add
        (ProbabilityTheory.SymmetricDirichletForm.IsQuasiContinuous.of_continuous
          continuous_of_discreteTopology)
        (ProbabilityTheory.SymmetricDirichletForm.IsQuasiContinuous.of_continuous continuous_const))
  refine ⟨fin2CountForm, hfin₀, hfin₀₁, heq₀, heq₀₁, ?_,
    SymmetricDirichletForm.equilibriumPotential_mono fin2CountForm
      (by simp : ({0} : Set (Fin 2)) ⊆ {0, 1}) hfin₀₁ hfin₀,
    hqc⟩
  rw [fin2CountForm.cap_eq_openCap (isOpen_discrete _),
    fin2CountForm.cap_eq_openCap (isOpen_discrete _), heq₀, heq₀₁]
  norm_num

end Witness

end PaperLib.ProbabilityTheory
