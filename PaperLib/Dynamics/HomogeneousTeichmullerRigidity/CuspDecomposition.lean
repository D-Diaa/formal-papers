/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CuspVolume

/-!
# Maximal Cusp Rank, Pure Translations, and Preservation of Parabolics

This file establishes the structure of parabolic cusps for discrete torsion-free subgroups
`Γ ≤ O⁺(WithLp 2 (E × ℝ))` of finite covolume:

* `TauCeti.bieberbachAbelianSubgroup_isPureTranslation` & `TauCeti.cusp_rank_eq_finrank`: every
  cusp has maximal rank `k = Module.finrank ℝ E`, and the Bieberbach abelian subgroup `P₀`
  consists purely of horocycle translations forming a full-rank `ℤ`-lattice in `E`.
* `TauCeti.cusp_cocompact_and_bounded_height`: cocompactness of `P_∞` on `E`, existence of a
  standard horoball `horoballAtInfinity T₀` precisely invariant under `P_∞`, and a uniform
  positive lower bound `δ > 0` on horizontal displacement.
* `TauCeti.iso_preserves_isParabolic` & `TauCeti.existsUnique_parabolicFixedPoint_of_iso`: in
  dimension `2 ≤ Module.finrank ℝ E`, any group isomorphism between finite-covolume discrete
  torsion-free subgroups preserves parabolic elements and induces a canonical bijection on
  parabolic fixed points.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter
open scoped ContDiff Manifold ENNReal RealInnerProductSpace Pointwise

noncomputable section

namespace TauCeti

section CuspRankAndHoroballs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Standard horoball at `sphereInfinity` of height `> T` in `UpperHalfSpace E`. -/
def horoballAtInfinity (T : ℝ) : Set (UpperHalfSpace E) :=
  {p : UpperHalfSpace E | T < UpperHalfSpace.height p}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem mem_horoballAtInfinity_iff {T : ℝ} {p : UpperHalfSpace E} :
    p ∈ horoballAtInfinity T ↔ T < UpperHalfSpace.height p := Iff.rfl

omit [FiniteDimensional ℝ E] in
private theorem continuous_upperHalfSpace_height :
    Continuous (UpperHalfSpace.height (E := E)) := by
  have heq : (UpperHalfSpace.height (E := E)) = (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe :=
    funext fun p ↦ (UpperHalfSpace.snd_coe p).symm
  rw [heq]; exact (WithLp.sndL 2 ℝ E ℝ).continuous.comp UpperHalfSpace.contMDiff_coe.continuous

omit [FiniteDimensional ℝ E] in
theorem isOpen_horoballAtInfinity (T : ℝ) : IsOpen (horoballAtInfinity (E := E) T) :=
  isOpen_lt continuous_const continuous_upperHalfSpace_height

omit [FiniteDimensional ℝ E] in
private theorem lower_rank_rot_trans_formula
    {P₀' : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    {V₀ W : Submodule ℝ E} {k : ℕ}
    {g : Fin k → OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (bW : Module.Basis (Fin k) ℝ W)
    (hP₀'_le : P₀' ≤ lorentzEuclideanSubgroup) (hW_le : W ≤ V₀)
    (hV₀_fix : ∀ γ (hγ : γ ∈ P₀'), ∀ v ∈ V₀, eucRot ⟨γ, hP₀'_le hγ⟩ v = v)
    (hW_trans : ∀ γ (hγ : γ ∈ P₀'), eucTrans ⟨γ, hP₀'_le hγ⟩ ∈ W)
    (hg_spec : ∀ i : Fin k, ∃ hi : g i ∈ P₀', eucTrans ⟨g i, hP₀'_le hi⟩ = (bW i : E))
    (hg_comm : ∀ i j : Fin k, g i * g j = g j * g i) :
    ∃ (A_orth : Fin k → (Wᗮ ≃ₗᵢ[ℝ] Wᗮ)),
      (∀ i j : Fin k, A_orth i * A_orth j = A_orth j * A_orth i) ∧
      (∀ (c : Fin k → ℤ),
        have hc_mem : (List.ofFn fun i : Fin k ↦ g i ^ c i).prod ∈ P₀' :=
          P₀'.list_prod_mem fun _ hx ↦ by
            rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
            exact P₀'.zpow_mem (hg_spec i).1 (c i)
        (∀ u : Wᗮ, eucRot ⟨(List.ofFn fun i : Fin k ↦ g i ^ c i).prod, hP₀'_le hc_mem⟩ u.1 =
          ((List.ofFn fun i : Fin k ↦ A_orth i ^ c i).prod u : E)) ∧
        eucTrans ⟨(List.ofFn fun i : Fin k ↦ g i ^ c i).prod, hP₀'_le hc_mem⟩ =
          ∑ i : Fin k, (c i : ℝ) • (bW i : E)) := by
  have hg_mem : ∀ i : Fin k, g i ∈ P₀' := fun i ↦ (hg_spec i).1
  have hrot_W : ∀ i : Fin k, ∀ w ∈ W, eucRot ⟨g i, hP₀'_le (hg_mem i)⟩ w = w :=
    fun i w hw ↦ hV₀_fix (g i) (hg_mem i) w (hW_le hw)
  have hrot_orth : ∀ i : Fin k, ∀ u ∈ Wᗮ, eucRot ⟨g i, hP₀'_le (hg_mem i)⟩ u ∈ Wᗮ := by
    intro i u hu w hw
    rw [← (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm.inner_map_map w _,
      LinearIsometryEquiv.symm_apply_apply]
    have hsymm_w : (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm w = w := by
      apply (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hrot_W i w hw]
    rw [hsymm_w]; exact hu w hw
  have hrot_orth_symm : ∀ i : Fin k, ∀ u ∈ Wᗮ,
      (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm u ∈ Wᗮ := by
    intro i u hu w hw
    rw [← (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).inner_map_map w _,
      LinearIsometryEquiv.apply_symm_apply, hrot_W i w hw]
    exact hu w hw
  let A_orth : Fin k → (Wᗮ ≃ₗᵢ[ℝ] Wᗮ) := fun i ↦
    { toFun := fun u ↦ ⟨eucRot ⟨g i, hP₀'_le (hg_mem i)⟩ u.1, hrot_orth i u.1 u.2⟩
      invFun := fun u ↦ ⟨(eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm u.1, hrot_orth_symm i u.1 u.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (map_smul _ a x.1)
      left_inv := fun x ↦ Subtype.ext ((eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext ((eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).apply_symm_apply x.1)
      norm_map' := fun x ↦ (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).norm_map x.1 }
  refine ⟨A_orth, fun i j ↦ ?_, fun c ↦ ?_⟩
  · ext u
    have h1 : (⟨g i, hP₀'_le (hg_mem i)⟩ : lorentzEuclideanSubgroup (E := E)) *
        ⟨g j, hP₀'_le (hg_mem j)⟩ =
        ⟨g j, hP₀'_le (hg_mem j)⟩ * ⟨g i, hP₀'_le (hg_mem i)⟩ := Subtype.ext (hg_comm i j)
    have h2 := congrArg (fun x ↦ eucRot x u.1) h1
    rw [eucRot_mul, eucRot_mul, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, Function.comp_apply] at h2
    change (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩) ((eucRot ⟨g j, hP₀'_le (hg_mem j)⟩) u.1) =
      (eucRot ⟨g j, hP₀'_le (hg_mem j)⟩) ((eucRot ⟨g i, hP₀'_le (hg_mem i)⟩) u.1)
    exact h2
  · have hlist : ∀ L : List (Fin k),
        let prodG : P₀' := (L.map fun i ↦ (⟨g i, hg_mem i⟩ : P₀') ^ c i).prod
        (∀ u : Wᗮ, eucRot ⟨prodG.1, hP₀'_le prodG.2⟩ u.1 =
          ((L.map fun i ↦ A_orth i ^ c i).prod u : E)) ∧
        eucTrans ⟨prodG.1, hP₀'_le prodG.2⟩ = (L.map fun i ↦ (c i : ℝ) • (bW i : E)).sum := by
      intro L
      induction L with
      | nil =>
          refine ⟨fun u ↦ ?_, ?_⟩
          · have h1 : (⟨(1 : P₀').1, hP₀'_le (1 : P₀').2⟩ : lorentzEuclideanSubgroup (E := E))
                = 1 := Subtype.ext rfl
            change eucRot ⟨(1 : P₀').1, hP₀'_le (1 : P₀').2⟩ u.1 = u.1
            rw [h1, eucRot_one]; rfl
          · have h1 : (⟨(1 : P₀').1, hP₀'_le (1 : P₀').2⟩ : lorentzEuclideanSubgroup (E := E))
                = 1 := Subtype.ext rfl
            change eucTrans ⟨(1 : P₀').1, hP₀'_le (1 : P₀').2⟩ = 0
            rw [h1, eucTrans_one]
      | cons i is ih =>
          let aSub : P₀' := (⟨g i, hg_mem i⟩ : P₀') ^ c i
          let bSub : P₀' := (is.map fun j ↦ (⟨g j, hg_mem j⟩ : P₀') ^ c j).prod
          have ha_rt : (∀ u : Wᗮ, eucRot ⟨aSub.1, hP₀'_le aSub.2⟩ u.1 = ((A_orth i ^ c i) u : E))
              ∧ eucTrans ⟨aSub.1, hP₀'_le aSub.2⟩ = (c i : ℝ) • (bW i : E) := by
            have hstep : ∀ n : ℤ,
                let xSub : P₀' := (⟨g i, hg_mem i⟩ : P₀') ^ n
                (∀ u : Wᗮ, eucRot ⟨xSub.1, hP₀'_le xSub.2⟩ u.1 = ((A_orth i ^ n) u : E)) ∧
                eucTrans ⟨xSub.1, hP₀'_le xSub.2⟩ = (n : ℝ) • (bW i : E) := fun n ↦ by
              refine Int.induction_on n ?_ (fun r ihr ↦ ?_) (fun r ihr ↦ ?_)
              · refine ⟨fun u ↦ ?_, ?_⟩
                · have h1 : (⟨((⟨g i, hg_mem i⟩ : P₀') ^ (0 : ℤ)).1,
                      hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ (0 : ℤ)).2⟩ :
                      lorentzEuclideanSubgroup (E := E)) = 1 := Subtype.ext (by simp)
                  change eucRot _ u.1 = _; rw [h1, eucRot_one]; simp
                · have h1 : (⟨((⟨g i, hg_mem i⟩ : P₀') ^ (0 : ℤ)).1,
                      hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ (0 : ℤ)).2⟩ :
                      lorentzEuclideanSubgroup (E := E)) = 1 := Subtype.ext (by simp)
                  change eucTrans _ = _; rw [h1, eucTrans_one]; simp
              · have hmul_sub : (⟨((⟨g i, hg_mem i⟩ : P₀') ^ ((r : ℤ) + 1)).1,
                    hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ ((r : ℤ) + 1)).2⟩ :
                    lorentzEuclideanSubgroup (E := E)) =
                    ⟨((⟨g i, hg_mem i⟩ : P₀') ^ (r : ℤ)).1,
                      hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ (r : ℤ)).2⟩ *
                    ⟨g i, hP₀'_le (hg_mem i)⟩ := Subtype.ext (by simp [zpow_add])
                refine ⟨fun u ↦ ?_, ?_⟩
                · rw [hmul_sub, eucRot_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
                    show eucRot ⟨g i, hP₀'_le (hg_mem i)⟩ u.1 = (A_orth i u : E) from rfl,
                    ihr.1 (A_orth i u), zpow_add, zpow_one]; rfl
                · rw [hmul_sub, eucTrans_mul, (hg_spec i).2,
                    hV₀_fix _ ((⟨g i, hg_mem i⟩ : P₀') ^ (r : ℤ)).2 (bW i : E) (hW_le (bW i).2),
                    ihr.2, add_comm]
                  push_cast; rw [add_smul, one_smul]
              · have hinv_rt : (∀ u : Wᗮ, eucRot ⟨(g i)⁻¹, hP₀'_le (P₀'.inv_mem (hg_mem i))⟩ u.1
                    = ((A_orth i)⁻¹ u : E)) ∧
                    eucTrans ⟨(g i)⁻¹, hP₀'_le (P₀'.inv_mem (hg_mem i))⟩ = -(bW i : E) := by
                  have hinv_sub : (⟨(g i)⁻¹, hP₀'_le (P₀'.inv_mem (hg_mem i))⟩ :
                      lorentzEuclideanSubgroup (E := E)) =
                      (⟨g i, hP₀'_le (hg_mem i)⟩ : lorentzEuclideanSubgroup (E := E))⁻¹ :=
                    Subtype.ext rfl
                  refine ⟨fun u ↦ ?_, ?_⟩
                  · rw [hinv_sub, eucRot_inv]; rfl
                  · rw [hinv_sub, eucTrans_inv, (hg_spec i).2]
                    have hsymm :
                        (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).symm (bW i : E) = (bW i : E) := by
                      apply (eucRot ⟨g i, hP₀'_le (hg_mem i)⟩).injective
                      rw [LinearIsometryEquiv.apply_symm_apply, hrot_W i _ (bW i).2]
                    rw [hsymm]
                have hmul_sub : (⟨((⟨g i, hg_mem i⟩ : P₀') ^ (-(r : ℤ) - 1)).1,
                    hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ (-(r : ℤ) - 1)).2⟩ :
                    lorentzEuclideanSubgroup (E := E)) =
                    ⟨((⟨g i, hg_mem i⟩ : P₀') ^ (-(r : ℤ))).1,
                      hP₀'_le ((⟨g i, hg_mem i⟩ : P₀') ^ (-(r : ℤ))).2⟩ *
                      ⟨(g i)⁻¹, hP₀'_le (P₀'.inv_mem (hg_mem i))⟩ :=
                    Subtype.ext (by simp [zpow_sub])
                refine ⟨fun u ↦ ?_, ?_⟩
                · rw [hmul_sub, eucRot_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
                    hinv_rt.1 u, ihr.1 ((A_orth i)⁻¹ u), zpow_sub, zpow_one]; rfl
                · rw [hmul_sub, eucTrans_mul, hinv_rt.2, map_neg,
                    hV₀_fix _ ((⟨g i, hg_mem i⟩ : P₀') ^ (-(r : ℤ))).2
                      (bW i : E) (hW_le (bW i).2), ihr.2]
                  push_cast; rw [sub_smul, one_smul]; abel
            exact hstep (c i)
          have hmul_sub : (⟨(aSub * bSub).1, hP₀'_le (aSub * bSub).2⟩ :
              lorentzEuclideanSubgroup (E := E)) =
              ⟨aSub.1, hP₀'_le aSub.2⟩ * ⟨bSub.1, hP₀'_le bSub.2⟩ := Subtype.ext rfl
          refine ⟨fun u ↦ ?_, ?_⟩
          · change eucRot ⟨(aSub * bSub).1, hP₀'_le (aSub * bSub).2⟩ u.1 = _
            rw [hmul_sub, eucRot_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
              ih.1 u, ha_rt.1]; rfl
          · change eucTrans ⟨(aSub * bSub).1, hP₀'_le (aSub * bSub).2⟩ = _
            rw [hmul_sub, eucTrans_mul, hV₀_fix aSub.1 aSub.2 _ (hW_le (hW_trans bSub.1 bSub.2)),
              ih.2, ha_rt.2, add_comm]; simp
    have hfin_eq : (List.ofFn fun i : Fin k ↦ g i ^ c i).prod =
        ((List.finRange k).map fun i ↦ (⟨g i, hg_mem i⟩ : P₀') ^ c i).prod.1 := by
      change (List.ofFn fun i ↦ g i ^ c i).prod =
        P₀'.subtype ((List.finRange k).map fun i ↦ (⟨g i, hg_mem i⟩ : P₀') ^ c i).prod
      rw [List.ofFn_eq_map, map_list_prod, List.map_map]; rfl
    have hc_mem : (List.ofFn fun i : Fin k ↦ g i ^ c i).prod ∈ P₀' :=
      P₀'.list_prod_mem fun _ hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact P₀'.zpow_mem (hg_spec i).1 (c i)
    obtain ⟨h1, h2⟩ := hlist (List.finRange k)
    have hsub : (⟨(List.ofFn fun i : Fin k ↦ g i ^ c i).prod, hP₀'_le hc_mem⟩ :
        lorentzEuclideanSubgroup (E := E)) =
        ⟨((List.finRange k).map fun i ↦ (⟨g i, hg_mem i⟩ : P₀') ^ c i).prod.1,
          hP₀'_le ((List.finRange k).map fun i ↦ (⟨g i, hg_mem i⟩ : P₀') ^ c i).prod.2⟩ :=
      Subtype.ext hfin_eq
    exact ⟨fun u ↦ by rw [hsub, h1 u, List.ofFn_eq_map], by rw [hsub, h2, Fin.sum_univ_def]⟩

private theorem lower_rank_cusp_contradiction
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ' P₀' : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ']
    (hΓ'_tf : IsTorsionFree Γ') (hΓ'_vol : HasFiniteCovolume Γ')
    (hξ' : IsParabolicFixedPoint Γ' (sphereInfinity (E := E)))
    (hP₀'_sub_P' : P₀' ≤ parabolicSubgroup Γ' (sphereInfinity (E := E)))
    (hP₀'_fin : (P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E)))).FiniteIndex)
    (hP₀'_le : P₀' ≤ lorentzEuclideanSubgroup)
    {V₀ W : Submodule ℝ E} {k : ℕ}
    {g : Fin k → OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (bW : Module.Basis (Fin k) ℝ W)
    (hW_le : W ≤ V₀) (hk_eq : k = Module.finrank ℝ W)
    (hV₀_fix : ∀ γ (hγ : γ ∈ P₀'), ∀ v ∈ V₀, eucRot ⟨γ, hP₀'_le hγ⟩ v = v)
    (hW_trans : ∀ γ (hγ : γ ∈ P₀'), eucTrans ⟨γ, hP₀'_le hγ⟩ ∈ W)
    (hg_spec : ∀ i : Fin k, ∃ hi : g i ∈ P₀', eucTrans ⟨g i, hP₀'_le hi⟩ = (bW i : E))
    (hg_comm : ∀ i j : Fin k, g i * g j = g j * g i)
    (hP₀'_gen : ∀ γ ∈ P₀', ∃ c : Fin k → ℤ, γ = (List.ofFn fun i ↦ g i ^ c i).prod)
    (hP₀'_ind : ∀ c : Fin k → ℤ, (List.ofFn fun i ↦ g i ^ c i).prod = 1 → c = 0)
    (hk_pos : 1 ≤ k) (hk_lt : k < Module.finrank ℝ E) : False := by
  let m : ℕ := Module.finrank ℝ Wᗮ
  have hm_add : k + m = Module.finrank ℝ E := by
    rw [hk_eq]; exact Submodule.finrank_add_finrank_orthogonal W
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨A_orth, hA_comm, hγOf_rot_trans⟩ :=
    lower_rank_rot_trans_formula bW hP₀'_le hW_le hV₀_fix hW_trans hg_spec hg_comm
  let γOf : (Fin k → ℤ) → OrthochronousLorentz (WithLp 2 (E × ℝ)) := fun c ↦
    (List.ofFn fun i : Fin k ↦ g i ^ c i).prod
  have hγOf_mem : ∀ c : Fin k → ℤ, γOf c ∈ P₀' := fun c ↦
    P₀'.list_prod_mem fun _ hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact P₀'.zpow_mem (hg_spec i).1 (c i)
  let C_b : ℝ := ∑ i : Fin k, ‖(bW i : E)‖
  let ε := margulisConstant E
  have hε_pos : 0 < ε := margulisConstant_pos (E := E)
  let sε : ℝ := Real.sqrt (2 * (Real.cosh ε - 1))
  have hcosh_gt : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε_pos.ne'
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr (by linarith)
  let C₁ : ℝ := (4 * Real.pi + ((2 : ℝ) ^ ((m : ℝ) / k) + 1) * C_b + 1) / sε
  have hC₁_pos : 0 < C₁ := div_pos (by
    have : 0 ≤ C_b := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / k) := by positivity
    have := Real.pi_pos; nlinarith) hsε_pos
  let Q_W : Set W := {w : W | ∀ i : Fin k, 0 ≤ bW.repr w i ∧ bW.repr w i < 1}
  have hcoord_cont : ∀ i : Fin k, Continuous (fun w : W ↦ bW.repr w i) := fun i ↦
    LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply i).comp bW.repr.toLinearMap)
  have hQW_meas : MeasurableSet Q_W := by
    have h1 : Q_W = ⋂ i : Fin k, (fun w : W ↦ bW.repr w i) ⁻¹' Set.Ico 0 1 := by
      ext w; simp [Q_W]
    rw [h1]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (hcoord_cont i).measurable
  have hQW_pos : 0 < volume Q_W := by
    have hopen : IsOpen {w : W | ∀ i : Fin k, 0 < bW.repr w i ∧ bW.repr w i < 1} := by
      have h1 : {w : W | ∀ i : Fin k, 0 < bW.repr w i ∧ bW.repr w i < 1} =
          ⋂ i : Fin k, (fun w : W ↦ bW.repr w i) ⁻¹' Set.Ioo 0 1 := by ext w; simp
      rw [h1]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hcoord_cont i)
    have hne : ({w : W | ∀ i : Fin k, 0 < bW.repr w i ∧ bW.repr w i < 1}).Nonempty :=
      ⟨bW.repr.symm (Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ)), by
        simp only [mem_ofPred_eq, LinearEquiv.apply_symm_apply]
        intro i; simp; norm_num⟩
    exact (hopen.measure_pos volume hne).trans_le
      (measure_mono fun w hw i ↦ ⟨(hw i).1.le, (hw i).2⟩)
  let A₀ : Set Wᗮ := {u : Wᗮ | 1 ≤ ‖u‖ ∧ ‖u‖ < 2}
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_Ici.preimage continuous_norm.measurable).inter
      (measurableSet_Iio.preimage continuous_norm.measurable)
  have hA₀_pos : 0 < volume A₀ := by
    have hopen : IsOpen {u : Wᗮ | 1 < ‖u‖ ∧ ‖u‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    obtain ⟨v₀, hv₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hm_pos
    let u₀ : Wᗮ := ((3 / 2 : ℝ) * ‖v₀‖⁻¹) • v₀
    have hu₀ : ‖u₀‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀), mul_one]
    have hu₀_mem : u₀ ∈ {u : Wᗮ | 1 < ‖u‖ ∧ ‖u‖ < 2} := by
      change 1 < ‖u₀‖ ∧ ‖u₀‖ < 2; rw [hu₀]; constructor <;> norm_num
    exact (hopen.measure_pos volume ⟨u₀, hu₀_mem⟩).trans_le
      (measure_mono fun u hu ↦ ⟨hu.1.le, hu.2⟩)
  let S_orth : ℕ → Set Wᗮ := fun j ↦ ((2 : ℝ) ^ j) • A₀
  let H_j : ℕ → ℝ := fun j ↦ C₁ * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ))
  have hHj_pos : ∀ j : ℕ, 0 < H_j j := fun j ↦ by positivity
  have hstar_zero : ∀ (K : Submodule ℝ E) {u : E}, u ∈ Kᗮ → K.starProjection u = 0 :=
    fun K _ hu ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero K.zero_mem
      fun w hw ↦ by simpa [sub_zero, real_inner_comm] using hu w hw
  let eSplit : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] E :=
    { toFun := fun p ↦ p.fst.1 + p.snd.1
      invFun := fun x ↦ WithLp.toLp 2
        (⟨W.starProjection x, Submodule.starProjection_apply_mem W x⟩,
         ⟨Wᗮ.starProjection x, Submodule.starProjection_apply_mem Wᗮ x⟩)
      map_add' := fun x y ↦ by
        change (x.fst + y.fst : W).1 + (x.snd + y.snd : Wᗮ).1 =
          (x.fst.1 + x.snd.1) + (y.fst.1 + y.snd.1)
        simp only [Submodule.coe_add]; abel
      map_smul' := fun a x ↦ by
        change (a • x.fst : W).1 + (a • x.snd : Wᗮ).1 = a • (x.fst.1 + x.snd.1)
        rw [SetLike.val_smul, SetLike.val_smul, smul_add]
      left_inv := fun p ↦ by
        apply (WithLp.ext_iff 2).mpr; apply Prod.ext <;> apply Subtype.ext
        · simp [map_add, Submodule.starProjection_eq_self_iff.mpr p.fst.2, hstar_zero W p.snd.2]
        · simp [map_add, Submodule.starProjection_eq_self_iff.mpr p.snd.2,
            hstar_zero Wᗮ (Submodule.le_orthogonal_orthogonal W p.fst.2)]
      right_inv := fun x ↦ Submodule.starProjection_add_starProjection_orthogonal x
      norm_map' := fun p ↦ by
        have hsq : ‖p.fst.1 + p.snd.1‖ ^ 2 = ‖p‖ ^ 2 := by
          have h0 : ⟪p.fst.1, p.snd.1⟫ = 0 := p.snd.2 p.fst.1 p.fst.2
          rw [norm_add_sq_real, h0, mul_zero, add_zero]
          exact (WithLp.prod_norm_sq_eq_of_L2 p).symm
        change ‖p.fst.1 + p.snd.1‖ = ‖p‖
        nlinarith [norm_nonneg (p.fst.1 + p.snd.1), norm_nonneg p] }
  let B_j : ℕ → Set (UpperHalfSpace E) := fun j ↦
    {p : UpperHalfSpace E |
      (p : WithLp 2 (E × ℝ)).fst ∈ eSplit '' ((WithLp.toLp 2 : W × Wᗮ → _) '' (Q_W ×ˢ S_orth j)) ∧
      UpperHalfSpace.height p ∈ Set.Ioc (H_j j) (2 * H_j j)}
  let B : Set (UpperHalfSpace E) := ⋃ j : ℕ, B_j j
  have hSj_meas : ∀ j : ℕ, MeasurableSet (S_orth j) := fun j ↦ by
    have h1 : S_orth j = (((2 : ℝ) ^ j)⁻¹ • ·) ⁻¹' A₀ := by
      ext u; simp [S_orth, mem_smul_set_iff_inv_smul_mem₀ (by positivity : (2 : ℝ) ^ j ≠ 0)]
    rw [h1]; exact hA₀_meas.preimage (continuous_const_smul _).measurable
  have hAj_meas : ∀ j : ℕ,
      MeasurableSet (eSplit '' ((WithLp.toLp 2 : W × Wᗮ → _) '' (Q_W ×ˢ S_orth j))) := fun j ↦ by
    have h1 := (WithLp.linearEquiv 2 ℝ (W × Wᗮ)).symm.toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding.measurableSet_image.mpr (hQW_meas.prod (hSj_meas j))
    exact eSplit.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr h1
  have hBj_meas : ∀ j : ℕ, MeasurableSet (B_j j) := fun j ↦
    ((hAj_meas j).preimage ((WithLp.fstL 2 ℝ E ℝ).continuous.comp
      UpperHalfSpace.contMDiff_coe.continuous).measurable).inter
      (measurableSet_Ioc.preimage continuous_upperHalfSpace_height.measurable)
  have hB_thin : cayleyToHyperboloid '' B ⊆
      parabolicThin Γ' ε (sphereInfinity (E := E)) := by
    rintro _ ⟨p, hpB, rfl⟩
    rcases mem_iUnion.mp hpB with ⟨j, hp_xy, hp_t⟩
    rcases hp_xy with ⟨_, ⟨⟨w, u⟩, ⟨hwQ, huS⟩, rfl⟩, hwu_eq⟩
    have hu_lt : ‖(u : E)‖ < 2 ^ (j + 1) := by
      rcases huS with ⟨u₀, hu₀, rfl⟩
      change ‖((2 : ℝ) ^ j) • (u₀ : E)‖ < _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_succ]
      have h2 : ‖(u₀ : E)‖ < 2 := hu₀.2
      linarith [mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    let M_j : ℕ := Nat.ceil (((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)))
    have hMj_ge1 : 1 ≤ M_j := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
      exact Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by
        have h2 : ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) ≤ (M_j : ℝ) := Nat.le_ceil _
        rw [h0, Nat.cast_zero] at h2; linarith)
    obtain ⟨c, hc_ne, hc_le, hrot_le⟩ :=
      exists_small_rot_pow_of_commute hk_pos A_orth hA_comm hMj_ge1
    have hγc_ne : γOf c ≠ 1 := fun h1 ↦ hc_ne (hP₀'_ind c h1)
    refine ⟨γOf c, hP₀'_sub_P' (hγOf_mem c), hγc_ne, ?_⟩
    have hM_lower : ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) ≤ M_j := Nat.le_ceil _
    have hM_upper : (M_j : ℝ) ≤ 2 * ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
      have h2 : (M_j : ℝ) < ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    let N_j : ℕ := Nat.ceil ((M_j : ℝ) ^ ((m : ℝ) / k))
    have h2j_rpow : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
    have hN_upper : (N_j : ℝ) ≤
        ((2 : ℝ) ^ ((m : ℝ) / k) + 1) * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
      have h2 : (N_j : ℝ) < (M_j : ℝ) ^ ((m : ℝ) / k) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpow_le : (M_j : ℝ) ^ ((m : ℝ) / k) ≤
          (2 : ℝ) ^ ((m : ℝ) / k) * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
        calc (M_j : ℝ) ^ ((m : ℝ) / k)
            ≤ (2 * ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ))) ^ ((m : ℝ) / k) :=
              Real.rpow_le_rpow (by positivity) hM_upper (by positivity)
          _ = (2 : ℝ) ^ ((m : ℝ) / k) *
              (((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ))) ^ ((m : ℝ) / k) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((m : ℝ) / k) * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]
              congr 2; field_simp
      nlinarith
    let A_c := eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩
    let b_c := eucTrans ⟨γOf c, hP₀'_le (hγOf_mem c)⟩
    have hp_fst : (p : WithLp 2 (E × ℝ)).fst = w.1 + u.1 := hwu_eq.symm
    have hrot_u : ‖A_c u.1 - u.1‖ ≤ 4 * Real.pi * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
      have h1 : ‖A_c u.1 - u.1‖ ≤ (2 * Real.pi / M_j) * ‖u‖ := by
        let T_op : Wᗮ →L[ℝ] Wᗮ :=
          ((List.ofFn fun i : Fin k ↦ A_orth i ^ c i).prod).toContinuousLinearEquiv
            |>.toContinuousLinearMap
        have h2 := ContinuousLinearMap.le_opNorm (T_op - ContinuousLinearMap.id ℝ Wᗮ) u
        have h3 : (A_c u.1 - u.1) = ((T_op - ContinuousLinearMap.id ℝ Wᗮ) u : E) := by
          dsimp only [A_c]
          rw [(hγOf_rot_trans c).1 u]
          simp only [T_op, sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            Submodule.coe_sub]
        rw [h3]
        exact h2.trans (mul_le_mul_of_nonneg_right hrot_le (norm_nonneg u))
      have hratio : ((2 : ℝ) ^ (j + 1)) / M_j ≤ 2 * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        calc (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
          _ = 2 * (((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) *
              ((2 : ℝ) ^ j) ^ ((k : ℝ) / (k + m : ℝ))) := by
              rw [← Real.rpow_add (by positivity)]
              have hsum : (m : ℝ) / (k + m : ℝ) + (k : ℝ) / (k + m : ℝ) = 1 := by
                have hkm : (k : ℝ) + m ≠ 0 := by positivity
                field_simp [hkm]; ring
              rw [hsum, Real.rpow_one]
          _ ≤ 2 * (((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) * M_j) := by gcongr
          _ = 2 * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) * M_j := by ring
      calc ‖A_c u.1 - u.1‖ ≤ (2 * Real.pi / M_j) * ‖u‖ := h1
        _ ≤ (2 * Real.pi / M_j) * (2 ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hu_lt.le (by positivity)
        _ = 2 * Real.pi * ((2 : ℝ) ^ (j + 1) / M_j) := by ring
        _ ≤ 2 * Real.pi * (2 * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ))) := by gcongr
        _ = 4 * Real.pi * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by ring
    have htr_le : ‖b_c‖ ≤
        ((2 : ℝ) ^ ((m : ℝ) / k) + 1) * C_b * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
      rw [show b_c = ∑ i : Fin k, (c i : ℝ) • (bW i : E) from (hγOf_rot_trans c).2]
      calc ‖∑ i : Fin k, (c i : ℝ) • (bW i : E)‖
          ≤ ∑ i : Fin k, ‖(c i : ℝ) • (bW i : E)‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, |(c i : ℝ)| * ‖(bW i : E)‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin k, (N_j : ℝ) * ‖(bW i : E)‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (by exact_mod_cast hc_le i) (norm_nonneg _)
        _ = (N_j : ℝ) * C_b := by rw [← Finset.mul_sum]
        _ ≤ (((2 : ℝ) ^ ((m : ℝ) / k) + 1) * ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ))) * C_b :=
            mul_le_mul_of_nonneg_right hN_upper (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        _ = _ := by ring
    have hdisp_lt : ‖(p : WithLp 2 (E × ℝ)).fst -
        ((1 : ℝ) • A_c (p : WithLp 2 (E × ℝ)).fst + b_c)‖ < sε * UpperHalfSpace.height p := by
      have heq_v : (p : WithLp 2 (E × ℝ)).fst - ((1 : ℝ) • A_c (p : WithLp 2 (E × ℝ)).fst + b_c) =
          -(A_c u.1 - u.1) - b_c := by
        rw [one_smul, hp_fst, map_add, hV₀_fix (γOf c) (hγOf_mem c) w.1 (hW_le w.2)]; abel
      rw [heq_v]
      have hlt_H : ‖-(A_c u.1 - u.1) - b_c‖ < sε * H_j j := by
        calc ‖-(A_c u.1 - u.1) - b_c‖ ≤ ‖-(A_c u.1 - u.1)‖ + ‖b_c‖ := norm_sub_le _ _
          _ = ‖A_c u.1 - u.1‖ + ‖b_c‖ := by rw [norm_neg]
          _ ≤ (4 * Real.pi + ((2 : ℝ) ^ ((m : ℝ) / k) + 1) * C_b) *
              ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by linarith
          _ < (4 * Real.pi + ((2 : ℝ) ^ ((m : ℝ) / k) + 1) * C_b + 1) *
              ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by
              have hpos : 0 < ((2 : ℝ) ^ j) ^ ((m : ℝ) / (k + m : ℝ)) := by positivity
              nlinarith
          _ = sε * H_j j := by dsimp only [H_j, C₁]; field_simp [hsε_pos.ne']
      exact hlt_H.trans (mul_lt_mul_of_pos_left hp_t.1 hsε_pos)
    have hcosh_lt : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        (γOf c • cayleyToHyperboloid p)) < Real.cosh ε := by
      have hsim := coe_eq_lorentzSimilarity_euc ⟨γOf c, hP₀'_le (hγOf_mem c)⟩
      change Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        ((⟨γOf c, hP₀'_le (hγOf_mem c)⟩ : lorentzEuclideanSubgroup (E := E)).1 •
          cayleyToHyperboloid p)) < Real.cosh ε
      rw [hsim, cosh_hyperboloidDist_lorentzSimilarity_eq, Real.log_one, Real.cosh_zero]
      have hp_pos : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
      have hsq_lt : ‖(p : WithLp 2 (E × ℝ)).fst -
          ((1 : ℝ) • A_c (p : WithLp 2 (E × ℝ)).fst + b_c)‖ ^ 2 <
          (sε * UpperHalfSpace.height p) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg ((p : WithLp 2 (E × ℝ)).fst -
          ((1 : ℝ) • A_c (p : WithLp 2 (E × ℝ)).fst + b_c)), mul_pos hsε_pos hp_pos]) hdisp_lt
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (Real.cosh ε - 1))] at hsq_lt
      have hdiv : ‖(p : WithLp 2 (E × ℝ)).fst -
          ((1 : ℝ) • A_c (p : WithLp 2 (E × ℝ)).fst + b_c)‖ ^ 2 /
          (2 * 1 * UpperHalfSpace.height p ^ 2) < Real.cosh ε - 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      exact lt_sub_iff_add_lt'.mp hdiv
    have habs := Real.cosh_lt_cosh.mp hcosh_lt
    rwa [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _), abs_of_pos hε_pos] at habs
  have hB_disj : ∀ γ ∈ P₀', γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' B) B := by
    intro γ hγ hγ_ne
    obtain ⟨c, rfl⟩ := hP₀'_gen γ hγ
    have hc_ne : c ≠ 0 := fun h0 ↦ hγ_ne (by subst h0; simp)
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpB, rfl⟩ hγpB
    rcases mem_iUnion.mp hpB with ⟨j₁, ⟨_, ⟨⟨w₁', u₁'⟩, ⟨hw₁Q, _⟩, rfl⟩, hp1⟩, _⟩
    rcases mem_iUnion.mp hγpB with ⟨j₂, ⟨_, ⟨⟨w₂', u₂'⟩, ⟨hw₂Q, _⟩, rfl⟩, hp2⟩, _⟩
    have hmove : (lorentzToUpperHalfSpaceIsom (γOf c) p : WithLp 2 (E × ℝ)).fst =
        eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ (p : WithLp 2 (E × ℝ)).fst +
          eucTrans ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ := by
      have h1 := coe_eq_lorentzSimilarity_euc ⟨γOf c, hP₀'_le (hγOf_mem c)⟩
      rw [lorentzToUpperHalfSpaceIsom_apply]
      change (hyperboloidToUpperHalfSpace ((⟨γOf c, hP₀'_le (hγOf_mem c)⟩ :
        lorentzEuclideanSubgroup (E := E)).1 • cayleyToHyperboloid p) : WithLp 2 (E × ℝ)).fst = _
      rw [h1, ← cayleyToHyperboloid_similarity, hyperboloidToUpperHalfSpace_cayley,
        UpperHalfSpace.coe_similarity_apply]
      simp
    have heq_W : w₂' = w₁' + ∑ i : Fin k, (c i : ℝ) • bW i := by
      have hp1' : w₁'.1 + u₁'.1 = (p : WithLp 2 (E × ℝ)).fst := hp1
      have hp2' : w₂'.1 + u₂'.1 =
          (lorentzToUpperHalfSpaceIsom (γOf c) p : WithLp 2 (E × ℝ)).fst := hp2
      have hproj : W.starProjection (w₂'.1 + u₂'.1) =
          W.starProjection ((w₁'.1 + ∑ i : Fin k, (c i : ℝ) • (bW i : E)) +
            (eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ u₁'.1)) := by
        congr 1
        calc w₂'.1 + u₂'.1 = (lorentzToUpperHalfSpaceIsom (γOf c) p : WithLp 2 (E × ℝ)).fst := hp2'
          _ = eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ (w₁'.1 + u₁'.1) +
              eucTrans ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ := by rw [hmove, ← hp1']
          _ = (w₁'.1 + ∑ i : Fin k, (c i : ℝ) • (bW i : E)) +
              eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ u₁'.1 := by
              rw [map_add, hV₀_fix (γOf c) (hγOf_mem c) w₁'.1 (hW_le w₁'.2),
                (hγOf_rot_trans c).2]; abel
      have hu₁_orth : eucRot ⟨γOf c, hP₀'_le (hγOf_mem c)⟩ u₁'.1 ∈ Wᗮ := by
        rw [(hγOf_rot_trans c).1 u₁']; exact ((List.ofFn fun i ↦ A_orth i ^ c i).prod u₁').2
      have hsum_mem : (w₁' + ∑ i : Fin k, (c i : ℝ) • bW i : W).1 =
          w₁'.1 + ∑ i : Fin k, (c i : ℝ) • (bW i : E) := by simp
      rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr w₂'.2,
        hstar_zero W u₂'.2, add_zero, ← hsum_mem,
        Submodule.starProjection_eq_self_iff.mpr (w₁' + ∑ i : Fin k, (c i : ℝ) • bW i : W).2,
        hstar_zero W hu₁_orth, add_zero] at hproj
      exact Subtype.ext hproj
    refine hc_ne (funext fun i ↦ ?_)
    have hrepr : bW.repr w₂' i = bW.repr w₁' i + (c i : ℝ) := by
      rw [heq_W, map_add, map_sum, Finsupp.add_apply]
      change bW.repr w₁' i +
        (Finsupp.lapply (R := ℝ) i) (∑ j : Fin k, bW.repr ((c j : ℝ) • bW j)) = _
      rw [map_sum]; congr 1; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    obtain ⟨ha1, ha2⟩ := hw₁Q i; obtain ⟨hb1, hb2⟩ := hw₂Q i
    have hci_lt : c i < 1 := by exact_mod_cast (by linarith : (c i : ℝ) < 1)
    have hci_gt : -1 < c i := by exact_mod_cast (by linarith : (-1 : ℝ) < (c i : ℝ))
    change c i = 0; omega
  have hBj_disj : Pairwise (Function.onFun Disjoint B_j) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨⟨_, ⟨⟨w₁', u₁'⟩, ⟨_, hu₁S⟩, rfl⟩, hp1⟩, _⟩
      ⟨⟨_, ⟨⟨w₂', u₂'⟩, ⟨_, hu₂S⟩, rfl⟩, hp2⟩, _⟩
    have hu_eq : u₁' = u₂' :=
      congrArg (fun z : WithLp 2 (W × Wᗮ) ↦ z.snd) (eSplit.injective (hp1.trans hp2.symm))
    rcases hu₁S with ⟨a₁, ha₁, ha₁_eq⟩
    rcases hu₂S with ⟨a₂, ha₂, ha₂_eq⟩
    change ((2 : ℝ) ^ j₁) • a₁ = u₁' at ha₁_eq
    change ((2 : ℝ) ^ j₂) • a₂ = u₂' at ha₂_eq
    have hn1 : (2 : ℝ) ^ j₁ ≤ ‖u₁'‖ ∧ ‖u₁'‖ < (2 : ℝ) ^ (j₁ + 1) := by
      rw [← ha₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_succ]
      exact ⟨by nlinarith [ha₁.1, show (0 : ℝ) < (2 : ℝ) ^ j₁ by positivity],
        by nlinarith [ha₁.2, show (0 : ℝ) < (2 : ℝ) ^ j₁ by positivity]⟩
    have hn2 : (2 : ℝ) ^ j₂ ≤ ‖u₁'‖ ∧ ‖u₁'‖ < (2 : ℝ) ^ (j₂ + 1) := by
      rw [hu_eq, ← ha₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_succ]
      exact ⟨by nlinarith [ha₂.1, show (0 : ℝ) < (2 : ℝ) ^ j₂ by positivity],
        by nlinarith [ha₂.2, show (0 : ℝ) < (2 : ℝ) ^ j₂ by positivity]⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hle : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith
    · exact hne rfl
    · have hle : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith
  let c₀ : ℝ≥0∞ :=
    volume Q_W * volume A₀ * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m + 1) * C₁⁻¹ ^ (k + m))
  have hc₀_pos : 0 < c₀ :=
    ENNReal.mul_pos (ENNReal.mul_pos hQW_pos.ne' hA₀_pos.ne').ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hBj_vol : ∀ j : ℕ, c₀ ≤ upperHalfSpaceVolume (B_j j) := fun j ↦ by
    rw [upperHalfSpaceVolume_prod_eq (hAj_meas j) measurableSet_Ioc
      (fun t ht ↦ (hHj_pos j).trans ht.1)]
    have hvol_A : volume (eSplit '' ((WithLp.toLp 2 : W × Wᗮ → _) '' (Q_W ×ˢ S_orth j))) =
        volume Q_W * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ m) * volume A₀) := by
      have hmp1 := eSplit.measurePreserving
      have hemb1 : MeasurableEmbedding (⇑eSplit) :=
        eSplit.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      have hmp2 := WithLp.volume_preserving_toLp W Wᗮ
      have hemb2 : MeasurableEmbedding (WithLp.toLp 2 : W × Wᗮ → WithLp 2 (W × Wᗮ)) :=
        (WithLp.linearEquiv 2 ℝ (W × Wᗮ)).symm.toContinuousLinearEquiv
          |>.toHomeomorph.measurableEmbedding
      rw [← hmp1.map_eq, hemb1.map_apply,
        Set.preimage_image_eq _ eSplit.injective,
        ← hmp2.map_eq, hemb2.map_apply,
        Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
      have hprod : (volume : Measure (W × Wᗮ)) = volume.prod volume := rfl
      rw [hprod, Measure.prod_prod, Measure.addHaar_smul, abs_of_pos (by positivity)]
    have hvol_I : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m + 1) * (H_j j)⁻¹ ^ (k + m)) ≤
        ∫⁻ t in Set.Ioc (H_j j) (2 * H_j j),
          ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
      rw [← hm_add]
      have halg : ∀ a : ℝ, a ≠ 0 →
          (2 : ℝ)⁻¹ ^ (k + m + 1) * a⁻¹ ^ (k + m) = (2 * a)⁻¹ ^ (k + m + 1) * a := fun a ha ↦ by
        rw [mul_inv, mul_pow, pow_succ a⁻¹]; field_simp [ha]
      calc ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m + 1) * (H_j j)⁻¹ ^ (k + m))
          = ENNReal.ofReal ((2 * H_j j)⁻¹ ^ (k + m + 1)) * ENNReal.ofReal (H_j j) := by
              rw [← ENNReal.ofReal_mul (by positivity), halg (H_j j) (hHj_pos j).ne']
        _ = ∫⁻ _t in Set.Ioc (H_j j) (2 * H_j j),
              ENNReal.ofReal ((2 * H_j j)⁻¹ ^ (k + m + 1)) ∂volume := by
              rw [setLIntegral_const, Real.volume_Ioc]; congr 2; ring
        _ ≤ ∫⁻ t in Set.Ioc (H_j j) (2 * H_j j),
              ENNReal.ofReal (t⁻¹ ^ (k + m + 1)) ∂volume :=
              setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
                (pow_le_pow_left₀ (by positivity) (inv_anti₀ ((hHj_pos j).trans ht.1) ht.2) _)
    have hcancel : (((2 : ℝ) ^ j) ^ m) * ((2 : ℝ)⁻¹ ^ (k + m + 1) * (H_j j)⁻¹ ^ (k + m)) =
        (2 : ℝ)⁻¹ ^ (k + m + 1) * C₁⁻¹ ^ (k + m) := by
      have hHj_pow : (H_j j) ^ (k + m) = C₁ ^ (k + m) * ((2 : ℝ) ^ j) ^ m := by
        dsimp only [H_j]
        rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ _), ← Real.rpow_mul (by positivity)]
        have hkm : ((k + m : ℕ) : ℝ) = (k : ℝ) + m := by push_cast; ring
        have hkm_ne : (k : ℝ) + m ≠ 0 := by positivity
        rw [hkm, div_mul_cancel₀ _ hkm_ne, Real.rpow_natCast]
      have halg2 : ∀ a : ℝ, a ^ (k + m) = C₁ ^ (k + m) * ((2 : ℝ) ^ j) ^ m →
          (((2 : ℝ) ^ j) ^ m) * ((2 : ℝ)⁻¹ ^ (k + m + 1) * a⁻¹ ^ (k + m)) =
            (2 : ℝ)⁻¹ ^ (k + m + 1) * C₁⁻¹ ^ (k + m) := fun a ha ↦ by
        rw [inv_pow a, ha, mul_inv, ← inv_pow]
        have h2_ne : ((2 : ℝ) ^ j) ^ m ≠ 0 := by positivity
        field_simp [h2_ne]
      exact halg2 (H_j j) hHj_pow
    rw [hvol_A]
    calc c₀ = volume Q_W * volume A₀ *
          ENNReal.ofReal ((((2 : ℝ) ^ j) ^ m) *
            ((2 : ℝ)⁻¹ ^ (k + m + 1) * (H_j j)⁻¹ ^ (k + m))) := by rw [hcancel]
      _ = volume Q_W * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ m) * volume A₀) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m + 1) * (H_j j)⁻¹ ^ (k + m)) := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ _ := by gcongr
  obtain ⟨V₀', hV₀'_ne, hV₀'⟩ := hΓ'_vol
  have hB_le : upperHalfSpaceVolume B ≤
      ((P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E)))).index : ℝ≥0∞) * V₀' :=
    upperHalfSpaceVolume_le_of_finiteIndex_parabolicThin hΓ'_tf hV₀' hξ' hP₀'_sub_P' hP₀'_fin
      (MeasurableSet.iUnion hBj_meas) hB_thin hB_disj
  have hB_top : upperHalfSpaceVolume B = ⊤ := by
    rw [measure_iUnion hBj_disj hBj_meas]
    exact top_unique (calc (⊤ : ℝ≥0∞) = ∑' _j : ℕ, c₀ := (ENNReal.tsum_const_eq_top_of_ne_zero
        hc₀_pos.ne').symm
      _ ≤ ∑' j : ℕ, upperHalfSpaceVolume (B_j j) := tsum_le_tsum hBj_vol)
  rw [hB_top] at hB_le
  exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hV₀'_ne) (top_unique hB_le)

/-- **Maximal Cusp Rank Theorem**: for any discrete torsion-free subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))`
of finite covolume with a parabolic fixed point at `sphereInfinity`, the Bieberbach abelian
subgroup `P₀` consists purely of horocycle translations (`eucRot = 1`) whose translation vectors
form a full-rank `ℤ`-lattice in `E` (`rank = Module.finrank ℝ E`). -/
theorem bieberbachAbelianSubgroup_isPureTranslation
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E))) :
    let P := parabolicSubgroup Γ (sphereInfinity (E := E))
    let hP := parabolicSubgroup_sphereInfinity_le_euclidean hΓ_tf hξ
    let P₀ := bieberbachAbelianSubgroup P hP
    (∀ γ (hγ : γ ∈ P₀), eucRot ⟨γ, hP (bieberbachAbelianSubgroup_le P hP hγ)⟩ = 1) ∧
    ∃ (g : Fin (Module.finrank ℝ E) → OrthochronousLorentz (WithLp 2 (E × ℝ)))
      (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
      (∀ i, ∃ _hi : g i ∈ P₀, g i = lorentzUpperHorocycle (b i)) ∧
      (∀ i j, g i * g j = g j * g i) ∧
      (∀ γ ∈ P₀, ∃ c : Fin (Module.finrank ℝ E) → ℤ,
        γ = (List.ofFn fun i ↦ g i ^ c i).prod) ∧
      (∀ c : Fin (Module.finrank ℝ E) → ℤ,
        (List.ofFn fun i ↦ g i ^ c i).prod = 1 → c = 0) := by
  intro P hP P₀
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : DiscreteTopology P :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (fun x : P ↦ (⟨x.1, parabolicSubgroup_le Γ _ x.2⟩ : Γ))).discreteTopology
  have hP_tf : IsTorsionFree P := fun g hg hne m hm ↦ hΓ_tf g (parabolicSubgroup_le Γ _ hg) hne m hm
  obtain ⟨_, _, hP₀_fin⟩ := bieberbach_virtual_abelian hP
  obtain ⟨w₁, V₀, W, k, g, bW, hP₀'_le, hW_le, hk_eq, hV₀_fix, hW_trans, hg_spec, hg_comm,
    hP₀'_gen, hP₀'_ind⟩ := exists_bieberbach_block_form hP_tf hP
  let h := lorentzUpperHorocycle (-w₁)
  let Γ' := conjSubgroup h Γ
  let _ : DiscreteTopology Γ' := discreteTopology_conj h Γ
  have hΓ'_tf : IsTorsionFree Γ' := isTorsionFree_conj h hΓ_tf
  have hΓ'_vol : HasFiniteCovolume Γ' := hasFiniteCovolume_conj h hΓ_vol
  have hh_inf : h • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [show h = lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) (-w₁) from
      lorentzUpperHorocycle_eq_similarity (-w₁), lorentzSimilarity_smul_sphereInfinity]
  have hh_inv : h⁻¹ • (sphereInfinity (E := E)) = sphereInfinity := by
    calc h⁻¹ • (sphereInfinity (E := E)) = h⁻¹ • (h • sphereInfinity) := by rw [hh_inf]
      _ = sphereInfinity := by rw [← mul_smul, inv_mul_cancel, one_smul]
  have hξ' : IsParabolicFixedPoint Γ' (sphereInfinity (E := E)) := by
    rcases hξ with ⟨γ, hγ, hγ_para, hγ_fix⟩
    refine ⟨h * γ * h⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ),
      (isParabolic_conj h γ).mpr hγ_para, ?_⟩
    rw [mul_smul, mul_smul, hh_inv, hγ_fix, hh_inf]
  have hP'_eq : parabolicSubgroup Γ' (sphereInfinity (E := E)) = conjSubgroup h P := by
    ext γ
    rw [mem_parabolicSubgroup_iff, mem_conjSubgroup_iff, mem_conjSubgroup_iff,
      mem_parabolicSubgroup_iff]
    constructor
    · rintro ⟨hγ, hfix⟩
      refine ⟨hγ, ?_⟩
      rw [mul_smul, mul_smul, hh_inf, hfix, hh_inv]
    · rintro ⟨hγ, hfix⟩
      refine ⟨hγ, ?_⟩
      have h1 := congrArg (h • ·) hfix
      simp only [mul_smul] at h1
      rw [← mul_smul, mul_inv_cancel, one_smul, hh_inf] at h1
      exact h1
  let P₀' := conjSubgroup h P₀
  have hP₀'_sub_P' : P₀' ≤ parabolicSubgroup Γ' (sphereInfinity (E := E)) := by
    intro γ hγ; rw [hP'_eq, mem_conjSubgroup_iff]
    exact bieberbachAbelianSubgroup_le P hP (mem_conjSubgroup_iff.mp hγ)
  have hP₀'_fin :
      (P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E)))).FiniteIndex := by
    let eP : P ≃* parabolicSubgroup Γ' (sphereInfinity (E := E)) :=
      { toFun := fun x ↦ ⟨h * x.1 * h⁻¹, hP'_eq ▸ mem_conjSubgroup_iff.mpr
            (by simp [mul_assoc, x.2])⟩
        invFun := fun x ↦ ⟨h⁻¹ * x.1 * h, mem_conjSubgroup_iff.mp (hP'_eq ▸ x.2)⟩
        left_inv := fun x ↦ Subtype.ext (by group)
        right_inv := fun x ↦ Subtype.ext (by group)
        map_mul' := fun x y ↦ Subtype.ext (by
          change h * (x.1 * y.1) * h⁻¹ = (h * x.1 * h⁻¹) * (h * y.1 * h⁻¹); group) }
    have hmap : Subgroup.map eP.toMonoidHom (P₀.subgroupOf P) =
        P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E))) := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have h1 : x = h * y.1 * h⁻¹ := (congrArg Subtype.val hyx).symm
        rw [h1]; exact mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hy)
      · intro hx'
        refine ⟨⟨h⁻¹ * x * h, mem_conjSubgroup_iff.mp (hP'_eq ▸ hx)⟩,
          mem_conjSubgroup_iff.mp hx', Subtype.ext (by
            change h * (h⁻¹ * x * h) * h⁻¹ = x; group)⟩
    let _ : (P₀.subgroupOf P).FiniteIndex := hP₀_fin
    have _ : Finite (P ⧸ P₀.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
    let f : (P ⧸ P₀.subgroupOf P) →
        (parabolicSubgroup Γ' (sphereInfinity (E := E)) ⧸
          P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E)))) :=
      Quotient.lift (fun x ↦ QuotientGroup.mk (eP x)) (fun a b hab ↦ by
        apply QuotientGroup.eq.mpr
        rw [← hmap]
        exact ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp [map_mul, map_inv]⟩)
    have hf_surj : Function.Surjective f := fun q ↦ by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      exact ⟨QuotientGroup.mk (eP.symm y), by simp [f]⟩
    let _ : Finite (parabolicSubgroup Γ' (sphereInfinity (E := E)) ⧸
        P₀'.subgroupOf (parabolicSubgroup Γ' (sphereInfinity (E := E)))) :=
      Finite.of_surjective f hf_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  -- Step A: `k ≥ 1` (since `P` contains a nontrivial parabolic and `[P : P₀] < ∞`)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rcases hξ with ⟨γ, hγ, hγ_para, hγ_fix⟩
    have hγP : γ ∈ P := ⟨hγ, hγ_fix⟩
    let _ : (P₀.subgroupOf P).FiniteIndex := hP₀_fin
    have _ : Finite (P ⧸ P₀.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (QuotientGroup.mk (⟨γ, hγP⟩ ^ n : P) : P ⧸ P₀.subgroupOf P))
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    have hpow_mem : γ ^ (n₂ - n₁) ∈ P₀ := by
      have h1 : (⟨γ, hγP⟩ ^ n₁ : P)⁻¹ * (⟨γ, hγP⟩ ^ n₂ : P) ∈ P₀.subgroupOf P :=
        QuotientGroup.eq.mp heq
      have h2 : (⟨γ, hγP⟩ ^ n₁ : P)⁻¹ * (⟨γ, hγP⟩ ^ n₂ : P) = ⟨γ, hγP⟩ ^ (n₂ - n₁) := by
        have h3 : (⟨γ, hγP⟩ ^ n₁ : P)⁻¹ * (⟨γ, hγP⟩ ^ (n₁ + (n₂ - n₁)) : P) =
            ⟨γ, hγP⟩ ^ (n₂ - n₁) := by
          rw [pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [Nat.add_sub_of_le hlt.le] at h3
      rw [h2] at h1; exact h1
    have hconj_mem : h * γ ^ (n₂ - n₁) * h⁻¹ ∈ P₀' :=
      mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpow_mem)
    obtain ⟨c, hc⟩ := hP₀'_gen _ hconj_mem
    have h1 : h * γ ^ (n₂ - n₁) * h⁻¹ = 1 := by
      rw [hc]; subst hk_eq0; rfl
    have hpow1 : γ ^ (n₂ - n₁) = 1 := by
      have h2 := congrArg (fun u ↦ h⁻¹ * u * h) h1; simpa [mul_assoc] using h2
    exact hΓ_tf.pow_ne_one hγ hγ_para.ne_one (Nat.sub_pos_of_lt hlt) hpow1
  -- Step B: Prove `k = Module.finrank ℝ E` by finite covolume!
  have hk_full : k = Module.finrank ℝ E := by
    by_contra hk_ne
    have hk_le : k ≤ Module.finrank ℝ E := hk_eq ▸ Submodule.finrank_le W
    exact lower_rank_cusp_contradiction hΓ'_tf hΓ'_vol hξ' hP₀'_sub_P' hP₀'_fin hP₀'_le bW
      hW_le hk_eq hV₀_fix hW_trans hg_spec hg_comm hP₀'_gen hP₀'_ind hk_pos
      (lt_of_le_of_ne hk_le hk_ne)
  -- Step C: From `k = Module.finrank ℝ E`, deduce `W = ⊤`, `V₀ = ⊤`, hence `P₀' = P₀` is pure
  -- translation with full-rank lattice `b`!
  have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (hk_eq.symm.trans hk_full)
  have hV₀_top : V₀ = ⊤ := top_unique (hW_top ▸ hW_le)
  have hrot_P₀' : ∀ γ (hγ : γ ∈ P₀'), eucRot ⟨γ, hP₀'_le hγ⟩ = 1 := fun γ hγ ↦ by
    ext v; exact hV₀_fix γ hγ v (hV₀_top ▸ trivial)
  have hP₀'_eq_P₀ : P₀' = P₀ := by
    ext γ
    simp only [P₀', mem_conjSubgroup_iff]
    constructor
    · intro hγ
      have h1 : h * (h⁻¹ * γ * h) * h⁻¹ ∈ P₀' :=
        mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ)
      have heq : h * (h⁻¹ * γ * h) * h⁻¹ = γ := by group
      rw [heq] at h1
      have hrot1 := hrot_P₀' γ h1
      have hγ_sim : γ = lorentzUpperHorocycle (eucTrans ⟨γ, hP₀'_le h1⟩) := by
        have h2 := coe_eq_lorentzSimilarity_euc ⟨γ, hP₀'_le h1⟩
        rw [hrot1, show (1 : E ≃ₗᵢ[ℝ] E) = LinearIsometryEquiv.refl ℝ E from rfl,
          ← lorentzUpperHorocycle_eq_similarity] at h2; exact h2
      have hcomm_h : h⁻¹ * γ * h = γ := by
        rw [hγ_sim]; dsimp only [h]
        rw [lorentzUpperHorocycle_inv, ← lorentzUpperHorocycle_add, ← lorentzUpperHorocycle_add]
        congr 1; abel
      rwa [← hcomm_h]
    · intro hγ
      have h1 : h * γ * h⁻¹ ∈ P₀' := mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ)
      have hrot1 := hrot_P₀' (h * γ * h⁻¹) h1
      have hγ_sim : h * γ * h⁻¹ = lorentzUpperHorocycle (eucTrans ⟨h * γ * h⁻¹, hP₀'_le h1⟩) := by
        have h2 := coe_eq_lorentzSimilarity_euc ⟨h * γ * h⁻¹, hP₀'_le h1⟩
        rw [hrot1, show (1 : E ≃ₗᵢ[ℝ] E) = LinearIsometryEquiv.refl ℝ E from rfl,
          ← lorentzUpperHorocycle_eq_similarity] at h2; exact h2
      have hcomm_h : h⁻¹ * γ * h = γ := by
        let bγ : E := eucTrans ⟨h * γ * h⁻¹, hP₀'_le h1⟩
        have h3 : γ = lorentzUpperHorocycle bγ := by
          have h3a := congrArg (fun u ↦ h⁻¹ * u * h) hγ_sim
          have h4 : h⁻¹ * (h * γ * h⁻¹) * h = γ := by group
          rw [h4] at h3a
          calc γ = h⁻¹ * lorentzUpperHorocycle bγ * h := h3a
            _ = lorentzUpperHorocycle (-(-w₁)) * lorentzUpperHorocycle bγ *
                lorentzUpperHorocycle (-w₁) := by
                dsimp only [h]; rw [lorentzUpperHorocycle_inv]
            _ = lorentzUpperHorocycle (-(-w₁) + bγ + -w₁) := by
                rw [← lorentzUpperHorocycle_add, ← lorentzUpperHorocycle_add]
            _ = lorentzUpperHorocycle bγ := by congr 1; abel
        rw [h3]; dsimp only [h]
        rw [lorentzUpperHorocycle_inv, ← lorentzUpperHorocycle_add, ← lorentzUpperHorocycle_add]
        congr 1; abel
      rwa [hcomm_h]
  refine ⟨fun γ hγ ↦ ?_, ?_⟩
  · have hγ' : γ ∈ P₀' := hP₀'_eq_P₀.symm ▸ hγ
    exact hrot_P₀' γ hγ'
  · let eW : W ≃ₗ[ℝ] E := (LinearEquiv.ofTop W hW_top)
    let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
      (bW.map eW).reindex (finCongr hk_full)
    let g' : Fin (Module.finrank ℝ E) → OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
      fun i ↦ g (finCongr hk_full.symm i)
    refine ⟨g', b, fun i ↦ ?_, fun i j ↦ hg_comm _ _, fun γ hγ ↦ ?_, fun c hc ↦ ?_⟩
    · let j := finCongr hk_full.symm i
      have hj_mem : g j ∈ P₀' := (hg_spec j).1
      have hrotj := hrot_P₀' (g j) hj_mem
      have htrj := (hg_spec j).2
      refine ⟨hP₀'_eq_P₀ ▸ hj_mem, ?_⟩
      have h1 := coe_eq_lorentzSimilarity_euc ⟨g j, hP₀'_le hj_mem⟩
      rw [hrotj, htrj, show (1 : E ≃ₗᵢ[ℝ] E) = LinearIsometryEquiv.refl ℝ E from rfl,
        ← lorentzUpperHorocycle_eq_similarity] at h1
      simpa [g', b, eW, j] using h1
    · have hγ' : γ ∈ P₀' := hP₀'_eq_P₀.symm ▸ hγ
      obtain ⟨c, hc⟩ := hP₀'_gen γ hγ'
      refine ⟨fun i ↦ c (finCongr hk_full.symm i), ?_⟩
      rw [hc]
      subst hk_full; rfl
    · have h1 : (List.ofFn fun i : Fin k ↦ g i ^ c (finCongr hk_full i)).prod = 1 := by
        subst hk_full; exact hc
      have h2 := hP₀'_ind (fun i ↦ c (finCongr hk_full i)) h1
      ext i
      have h3 := congrFun h2 (finCongr hk_full.symm i)
      simpa using h3

/-- **Maximal Cusp Rank**: the translation lattice of the Bieberbach abelian subgroup at any cusp
of a finite-covolume discrete torsion-free subgroup spans all of `E`. -/
theorem cusp_rank_eq_finrank
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E))) :
    let P := parabolicSubgroup Γ (sphereInfinity (E := E))
    let hP := parabolicSubgroup_sphereInfinity_le_euclidean hΓ_tf hξ
    let P₀ := bieberbachAbelianSubgroup P hP
    Module.finrank ℝ (Submodule.span ℝ
      {v : E | ∃ (γ : OrthochronousLorentz (WithLp 2 (E × ℝ))) (hγ : γ ∈ P₀),
        eucTrans ⟨γ, hP (bieberbachAbelianSubgroup_le P hP hγ)⟩ = v}) = Module.finrank ℝ E := by
  intro P hP P₀
  obtain ⟨_, g, b, hg_spec, _, _, _⟩ :=
    bieberbachAbelianSubgroup_isPureTranslation hΓ_tf hΓ_vol hξ
  have htop : Submodule.span ℝ {v : E | ∃ (γ : OrthochronousLorentz (WithLp 2 (E × ℝ)))
      (hγ : γ ∈ P₀), eucTrans ⟨γ, hP (bieberbachAbelianSubgroup_le P hP hγ)⟩ = v} = ⊤ := by
    rw [eq_top_iff, ← b.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨hi, hgi⟩ := hg_spec i
    refine ⟨g i, hi, ?_⟩
    have hsub : (⟨g i, hP (bieberbachAbelianSubgroup_le P hP hi)⟩ :
        lorentzEuclideanSubgroup (E := E)) =
        ⟨lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) (b i),
          ⟨_, _, rfl⟩⟩ := Subtype.ext (hgi.trans (lorentzUpperHorocycle_eq_similarity (b i)))
    rw [hsub, eucTrans_lorentzSimilarity]
  rw [htop, finrank_top]

/-- **Cocompact Cusp, Precisely Invariant Horoball, and Uniform Horizontal Displacement**:
at `sphereInfinity`, `P_∞` acts cocompactly on `E` (with a compact fundamental domain `Q ⊆ E`),
there is a standard horoball `horoballAtInfinity T₀` inside `parabolicThin Γ (margulisConstant E)`
(hence precisely invariant under `P_∞`), and `P_∞ \ {1}` has a uniform positive lower bound `δ > 0`
on horizontal displacement `‖p • v - v‖` across all `v ∈ E`. -/
theorem cusp_cocompact_and_bounded_height
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E))) :
    let P := parabolicSubgroup Γ (sphereInfinity (E := E))
    let hP := parabolicSubgroup_sphereInfinity_le_euclidean hΓ_tf hξ
    let P₀ := bieberbachAbelianSubgroup P hP
    ∃ (Q : Set E) (T₀ δ : ℝ),
      IsCompact Q ∧ 0 < T₀ ∧ 0 < δ ∧
      (∀ v : E, ∃ γ : P₀,
        eucRot ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ v +
          eucTrans ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ ∈ Q) ∧
      cayleyToHyperboloid '' horoballAtInfinity T₀ ⊆
        parabolicThin Γ (margulisConstant E) (sphereInfinity (E := E)) ∧
      (∀ γ ∈ Γ,
        (lorentzToUpperHalfSpaceIsom γ '' horoballAtInfinity T₀ ∩
          horoballAtInfinity T₀).Nonempty → γ ∈ P) ∧
      (∀ (p : P), p.1 ≠ 1 → ∀ v : E,
        δ ≤ ‖eucRot ⟨p.1, hP p.2⟩ v + eucTrans ⟨p.1, hP p.2⟩ - v‖) := by
  intro P hP P₀
  obtain ⟨hrot_P₀, g, b, hg_spec, _, hP₀_gen, hP₀_ind⟩ :=
    bieberbachAbelianSubgroup_isPureTranslation hΓ_tf hΓ_vol hξ
  let d := Module.finrank ℝ E
  let Q : Set E := b.repr.symm ''
    (Finsupp.equivFunOnFinite.symm '' Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1))
  have hQ_comp : IsCompact Q := by
    have hpi : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont : Continuous (fun f : Fin d → ℝ ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm f)) :=
      LinearMap.continuous_of_finiteDimensional
        (b.repr.symm.toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin d)).symm.toLinearMap)
    simpa only [Q, image_image] using hpi.image hcont
  have hQ_cov : ∀ v : E, ∃ γ : P₀,
      eucRot ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ v +
        eucTrans ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ ∈ Q := by
    intro v
    let c : Fin d → ℤ := fun i ↦ -Int.floor (b.repr v i)
    let γ_el : OrthochronousLorentz (WithLp 2 (E × ℝ)) := (List.ofFn fun i : Fin d ↦ g i ^ c i).prod
    have hγ_mem : γ_el ∈ P₀ := P₀.list_prod_mem fun _ hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      exact P₀.zpow_mem (hg_spec i).1 (c i)
    have hγ_hor : γ_el = lorentzUpperHorocycle (∑ i : Fin d, (c i : ℝ) • b i) := by
      have hlist : ∀ L : List (Fin d),
          (L.map fun i ↦ g i ^ c i).prod =
            lorentzUpperHorocycle (L.map fun i ↦ (c i : ℝ) • b i).sum := by
        intro L
        induction L with
        | nil => simp [lorentzUpperHorocycle_zero]
        | cons i is ih =>
            have hzpow : ∀ n : ℤ, g i ^ n = lorentzUpperHorocycle ((n : ℝ) • b i) := fun n ↦ by
              rw [(hg_spec i).2]
              refine Int.induction_on n (by simp [lorentzUpperHorocycle_zero])
                (fun r ihr ↦ by
                  rw [zpow_add, zpow_one, ihr, ← lorentzUpperHorocycle_add]; congr 1
                  push_cast; rw [add_smul, one_smul])
                (fun r ihr ↦ by
                  rw [zpow_sub, zpow_one, ihr, lorentzUpperHorocycle_inv,
                    ← lorentzUpperHorocycle_add]; congr 1
                  push_cast; rw [sub_smul, one_smul, sub_eq_add_neg])
            rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hzpow, ih,
              ← lorentzUpperHorocycle_add]
      dsimp only [γ_el]
      rw [List.ofFn_eq_map, hlist, Fin.sum_univ_def]
    refine ⟨⟨γ_el, hγ_mem⟩, ?_⟩
    have hrot1 : eucRot ⟨γ_el, hP (bieberbachAbelianSubgroup_le P hP hγ_mem)⟩ = 1 :=
      hrot_P₀ γ_el hγ_mem
    have htr1 : eucTrans ⟨γ_el, hP (bieberbachAbelianSubgroup_le P hP hγ_mem)⟩ =
        ∑ i : Fin d, (c i : ℝ) • b i := by
      have hsub : (⟨γ_el, hP (bieberbachAbelianSubgroup_le P hP hγ_mem)⟩ :
          lorentzEuclideanSubgroup (E := E)) =
          ⟨lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
            (∑ i : Fin d, (c i : ℝ) • b i), ⟨_, _, rfl⟩⟩ :=
        Subtype.ext (hγ_hor.trans (lorentzUpperHorocycle_eq_similarity _))
      rw [hsub, eucTrans_lorentzSimilarity]
    rw [hrot1, htr1, LinearIsometryEquiv.coe_one, id_eq]
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ b.repr v i - (Int.floor (b.repr v i) : ℝ)),
      ⟨fun i ↦ b.repr v i - (Int.floor (b.repr v i) : ℝ), fun i _ ↦
        ⟨sub_nonneg.mpr (Int.floor_le _),
          (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩, rfl⟩,
      ?_⟩
    apply b.repr.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    rw [map_add, map_sum, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    symm
    change b.repr v i + (Finsupp.lapply (R := ℝ) i) (∑ j : Fin d, b.repr ((c j : ℝ) • b j)) = _
    rw [map_sum, Finset.sum_eq_single i]
    · simp only [c, Int.cast_neg, neg_smul, map_neg, map_smul, Finsupp.lapply_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      ring
    · intro j _ hji
      simp only [c, map_smul, Finsupp.lapply_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hji.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Standard horoball height `T₀ > 0`
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    have _ : Subsingleton E := Module.finrank_zero_iff.mp hd_eq0
    rcases hξ with ⟨γ, hγ, hγ_para, hγ_fix⟩
    have h1 : γ = 1 := by
      have hsim := coe_eq_lorentzSimilarity_euc ⟨γ, hP ⟨hγ, hγ_fix⟩⟩
      have hA : eucRot ⟨γ, hP ⟨hγ, hγ_fix⟩⟩ = LinearIsometryEquiv.refl ℝ E := by
        ext v; exact Subsingleton.elim _ _
      have hb0 : eucTrans ⟨γ, hP ⟨hγ, hγ_fix⟩⟩ = 0 := Subsingleton.elim _ _
      rw [hA, hb0, lorentzSimilarity_one] at hsim
      exact hsim
    exact hγ_para.ne_one h1
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hgi₀_ne : g i₀ ≠ 1 := fun h1 ↦ by
    have hprod1 : (List.ofFn fun i : Fin d ↦ g i ^ (if i = i₀ then (1 : ℤ) else 0)).prod = 1 := by
      rw [List.ofFn_eq_map]
      have hmap : (List.finRange d).map (fun i : Fin d ↦ g i ^ (if i = i₀ then (1 : ℤ) else 0)) =
          (List.finRange d).map (fun _ ↦ (1 : OrthochronousLorentz (WithLp 2 (E × ℝ)))) := by
        refine List.map_congr_left fun i _ ↦ ?_
        split_ifs with hi
        · rw [hi, zpow_one, h1]
        · exact zpow_zero _
      rw [hmap, List.prod_eq_one (by simp)]
    have hc0 := hP₀_ind (fun i ↦ if i = i₀ then 1 else 0) hprod1
    have h0 := congrFun hc0 i₀
    simp at h0
  let ε := margulisConstant E
  have hε_pos : 0 < ε := margulisConstant_pos (E := E)
  have hcosh_gt : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε_pos.ne'
  let T₀ : ℝ := (‖b i₀‖ + 1) / Real.sqrt (2 * (Real.cosh ε - 1))
  have hT₀_pos : 0 < T₀ := div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
  have hhor_thin : cayleyToHyperboloid '' horoballAtInfinity T₀ ⊆
      parabolicThin Γ ε (sphereInfinity (E := E)) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨g i₀, bieberbachAbelianSubgroup_le P hP (hg_spec i₀).1, hgi₀_ne, ?_⟩
    have hcosh_lt : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        (g i₀ • cayleyToHyperboloid p)) < Real.cosh ε := by
      rw [(hg_spec i₀).2, lorentzUpperHorocycle_eq_similarity,
        cosh_hyperboloidDist_lorentzSimilarity_eq, Real.log_one, Real.cosh_zero]
      simp only [one_smul, LinearIsometryEquiv.coe_refl, id_eq, sub_add_eq_sub_sub, sub_self,
        zero_sub, norm_neg, mul_one]
      have hp_pos : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
      have hsε_pos : 0 < Real.sqrt (2 * (Real.cosh ε - 1)) := Real.sqrt_pos.mpr (by linarith)
      have hbi_lt : ‖b i₀‖ < Real.sqrt (2 * (Real.cosh ε - 1)) * UpperHalfSpace.height p := by
        have h1 : ‖b i₀‖ + 1 = Real.sqrt (2 * (Real.cosh ε - 1)) * T₀ := by
          dsimp only [T₀]; field_simp [hsε_pos.ne']
        have h2 : T₀ < UpperHalfSpace.height p := hp
        nlinarith
      have hsq : ‖b i₀‖ ^ 2 < 2 * (Real.cosh ε - 1) * UpperHalfSpace.height p ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [norm_nonneg (b i₀), mul_pos hsε_pos hp_pos]) hbi_lt
        rwa [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (Real.cosh ε - 1))] at h1
      have hdiv : ‖b i₀‖ ^ 2 / (2 * UpperHalfSpace.height p ^ 2) < Real.cosh ε - 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have habs := Real.cosh_lt_cosh.mp hcosh_lt
    rwa [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _), abs_of_pos hε_pos] at habs
  have hhor_inv : ∀ γ ∈ Γ,
      (lorentzToUpperHalfSpaceIsom γ '' horoballAtInfinity T₀ ∩ horoballAtInfinity T₀).Nonempty →
      γ ∈ P := by
    rintro γ hγ ⟨y, ⟨x, hx, rfl⟩, hy⟩
    refine parabolicThin_precisely_invariant hΓ_tf hξ hγ
      ⟨cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ x),
        ⟨cayleyToHyperboloid x, hhor_thin ⟨x, hx, rfl⟩,
          (cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom γ x).symm⟩,
        hhor_thin ⟨_, hy, rfl⟩⟩
  -- Uniform positive lower bound `δ > 0` on horizontal displacement `‖p • v - v‖`
  obtain ⟨R_Q, hRQ⟩ := hQ_comp.isBounded.subset_closedBall (0 : E)
  let K_P : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (lorentzUpperHorocycle '' Metric.closedBall (0 : E) (2 * R_Q + 1)) *
      (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
  have hKP_comp : IsCompact K_P :=
    ((isCompact_closedBall (0 : E) (2 * R_Q + 1)).image continuous_lorentzUpperHorocycle).mul
      isCompact_lorentzBaseStabilizer
  let _ : DiscreteTopology P :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (fun x : P ↦ (⟨x.1, parabolicSubgroup_le Γ _ x.2⟩ : Γ))).discreteTopology
  have hP_fin : (K_P ∩ (P : Set _)).Finite := finite_inter_of_isCompact_discrete P hKP_comp
  let F_P : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) := (K_P ∩ (P : Set _)) \ {1}
  have hFP_fin : F_P.Finite := hP_fin.sdiff
  have hmin_each : ∀ q (hq : q ∈ F_P), ∃ δq > 0, ∀ x ∈ Q,
      δq ≤ ‖eucRot ⟨q, hP hq.1.2⟩ x + eucTrans ⟨q, hP hq.1.2⟩ - x‖ := by
    intro q hq
    have hqP : q ∈ P := hq.1.2
    have hq_ne : q ≠ 1 := hq.2
    let f_q : E → ℝ := fun x ↦ ‖eucRot ⟨q, hP hqP⟩ x + eucTrans ⟨q, hP hqP⟩ - x‖
    have hfq_cont : Continuous f_q := by
      dsimp only [f_q]
      exact (((eucRot ⟨q, hP hqP⟩).continuous.add continuous_const).sub continuous_id).norm
    have hQ_ne : Q.Nonempty := by
      obtain ⟨γ, hγ⟩ := hQ_cov 0
      exact ⟨_, hγ⟩
    obtain ⟨x₀, hx₀Q, hx₀_min⟩ := hQ_comp.exists_isMinOn hQ_ne hfq_cont.continuousOn
    refine ⟨f_q x₀, ?_, fun x hx ↦ hx₀_min hx⟩
    by_contra hle0
    have h0 : f_q x₀ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
    have hfix_x₀ : eucRot ⟨q, hP hqP⟩ x₀ + eucTrans ⟨q, hP hqP⟩ = x₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hp0_pos : 0 < (WithLp.toLp 2 (x₀, (1 : ℝ))).snd := zero_lt_one
    let p₀ : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (x₀, (1 : ℝ))) hp0_pos
    refine hΓ_tf.smul_hyperboloid_ne (parabolicSubgroup_le Γ _ hqP) hq_ne
      (cayleyToHyperboloid p₀) ?_
    have hq_sim := coe_eq_lorentzSimilarity_euc ⟨q, hP hqP⟩
    change (⟨q, hP hqP⟩ : lorentzEuclideanSubgroup (E := E)).1 • cayleyToHyperboloid p₀ = _
    rw [hq_sim, ← cayleyToHyperboloid_similarity]
    congr 1; apply UpperHalfSpace.ext_fst_height
    · rw [UpperHalfSpace.coe_similarity_apply]
      have hp0_fst : (p₀ : WithLp 2 (E × ℝ)).fst = x₀ := by
        dsimp only [p₀]; rw [UpperHalfSpace.coe_mk]; rfl
      simp [hp0_fst, hfix_x₀]
    · simp [p₀]
  let δq_of : OrthochronousLorentz (WithLp 2 (E × ℝ)) → ℝ := fun q ↦
    @dite ℝ (q ∈ F_P) (Classical.propDecidable _) (fun hq ↦ (hmin_each q hq).choose) (fun _ ↦ 1)
  let δ : ℝ := min 1 (@dite ℝ F_P.Nonempty (Classical.propDecidable _)
    (fun hne ↦ hFP_fin.toFinset.inf' (hFP_fin.toFinset_nonempty.mpr hne) δq_of) (fun _ ↦ 1))
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one ?_
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      simp only [δq_of, dite_eq_left hq]
      exact (hmin_each q hq).choose_spec.1
    · exact zero_lt_one
  refine ⟨Q, T₀, δ, hQ_comp, hT₀_pos, hδ_pos, hQ_cov, hhor_thin, hhor_inv, ?_⟩
  intro p hp_ne v
  obtain ⟨γ, hγQ⟩ := hQ_cov v
  have hrotγ : eucRot ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ = 1 := hrot_P₀ γ.1 γ.2
  let x : E := v + eucTrans ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩
  have hxQ : x ∈ Q := by simpa only [hrotγ, LinearIsometryEquiv.coe_one, id_eq] using hγQ
  let q_el := γ.1 * p.1 * γ.1⁻¹
  have hqP : q_el ∈ P :=
    P.mul_mem (P.mul_mem (bieberbachAbelianSubgroup_le P hP γ.2) p.2)
      (P.inv_mem (bieberbachAbelianSubgroup_le P hP γ.2))
  have hq_ne : q_el ≠ 1 := fun h1 ↦ hp_ne (by
    have h2 := congrArg (fun u ↦ γ.1⁻¹ * u * γ.1) h1; simpa [q_el, mul_assoc] using h2)
  have hdisp_eq : ‖eucRot ⟨p.1, hP p.2⟩ v + eucTrans ⟨p.1, hP p.2⟩ - v‖ =
      ‖eucRot ⟨q_el, hP hqP⟩ x + eucTrans ⟨q_el, hP hqP⟩ - x‖ := by
    have hsub : (⟨q_el, hP hqP⟩ : lorentzEuclideanSubgroup (E := E)) =
        ⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩ * ⟨p.1, hP p.2⟩ *
          (⟨γ.1, hP (bieberbachAbelianSubgroup_le P hP γ.2)⟩)⁻¹ := Subtype.ext rfl
    have hsymm1 : (1 : E ≃ₗᵢ[ℝ] E).symm = 1 := rfl
    rw [hsub, eucRot_mul, eucRot_mul, eucRot_inv, eucTrans_mul, eucTrans_mul, eucTrans_inv,
      eucRot_mul, hrotγ, hsymm1]
    simp only [one_mul, inv_one, mul_one, LinearIsometryEquiv.coe_one, id_eq, map_neg,
      map_add, x]
    congr 1; abel
  rw [hdisp_eq]
  by_cases hlt1 : ‖eucRot ⟨q_el, hP hqP⟩ x + eucTrans ⟨q_el, hP hqP⟩ - x‖ < 1
  · have hqK : q_el ∈ K_P := by
      have hxR : ‖x‖ ≤ R_Q := by simpa [Metric.mem_closedBall, dist_zero_right] using hRQ hxQ
      have hb_le : ‖eucTrans ⟨q_el, hP hqP⟩‖ ≤ 2 * R_Q + 1 := by
        have h1 : eucTrans ⟨q_el, hP hqP⟩ =
            (eucRot ⟨q_el, hP hqP⟩ x + eucTrans ⟨q_el, hP hqP⟩ - x) +
              (x - eucRot ⟨q_el, hP hqP⟩ x) := by abel
        rw [h1]
        calc ‖(eucRot ⟨q_el, hP hqP⟩ x + eucTrans ⟨q_el, hP hqP⟩ - x) +
              (x - eucRot ⟨q_el, hP hqP⟩ x)‖
            ≤ ‖eucRot ⟨q_el, hP hqP⟩ x + eucTrans ⟨q_el, hP hqP⟩ - x‖ +
              ‖x - eucRot ⟨q_el, hP hqP⟩ x‖ := norm_add_le _ _
          _ ≤ 1 + (‖x‖ + ‖eucRot ⟨q_el, hP hqP⟩ x‖) := add_le_add hlt1.le (norm_sub_le _ _)
          _ = 1 + (‖x‖ + ‖x‖) := by rw [(eucRot ⟨q_el, hP hqP⟩).norm_map]
          _ ≤ 2 * R_Q + 1 := by linarith
      have hdecomp : q_el = lorentzUpperHorocycle (eucTrans ⟨q_el, hP hqP⟩) *
          lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId (eucRot ⟨q_el, hP hqP⟩)) := by
        calc q_el = lorentzSimilarity 1 one_pos (eucRot ⟨q_el, hP hqP⟩) (eucTrans ⟨q_el, hP hqP⟩) :=
              coe_eq_lorentzSimilarity_euc ⟨q_el, hP hqP⟩
          _ = _ := by
              rw [← lorentzSimilarity_one_zero, lorentzUpperHorocycle_eq_similarity,
                lorentzSimilarity_mul]; simp
      rw [hdecomp]
      exact Set.mul_mem_mul ⟨eucTrans ⟨q_el, hP hqP⟩, by
        simpa [Metric.mem_closedBall, dist_zero_right] using hb_le, rfl⟩
        (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
    have hqFP : q_el ∈ F_P := ⟨⟨hqK, hqP⟩, hq_ne⟩
    have hle_q : δ ≤ δq_of q_el := by
      calc δ ≤ @dite ℝ F_P.Nonempty (Classical.propDecidable _)
            (fun hne ↦ hFP_fin.toFinset.inf' (hFP_fin.toFinset_nonempty.mpr hne) δq_of)
            (fun _ ↦ 1) := min_le_right _ _
        _ = hFP_fin.toFinset.inf' (hFP_fin.toFinset_nonempty.mpr ⟨q_el, hqFP⟩) δq_of :=
            dite_eq_left ⟨q_el, hqFP⟩
        _ ≤ δq_of q_el := Finset.inf'_le _ (hFP_fin.mem_toFinset.mpr hqFP)
    refine hle_q.trans ?_
    simp only [δq_of, dite_eq_left hqFP]
    exact (hmin_each q_el hqFP).choose_spec.2 x hxQ
  · exact (min_le_left _ _).trans (le_of_not_gt hlt1)

/-- **Preservation of Parabolics**: in dimension `Module.finrank ℝ E ≥ 2` (hyperbolic dimension
`≥ 3`), any group isomorphism between discrete torsion-free finite-covolume subgroups preserves
parabolic elements. -/
theorem iso_preserves_isParabolic
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    [DiscreteTopology Γ₁] [DiscreteTopology Γ₂]
    (hΓ₁_tf : IsTorsionFree Γ₁) (hΓ₂_tf : IsTorsionFree Γ₂)
    (hΓ₁_vol : HasFiniteCovolume Γ₁) (hΓ₂_vol : HasFiniteCovolume Γ₂)
    (φ : Γ₁ ≃* Γ₂) (γ : Γ₁) :
    IsParabolic γ.1 ↔ IsParabolic (φ γ).1 := by
  suffices hdir : ∀ {Δ₁ Δ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
      [DiscreteTopology Δ₁] [DiscreteTopology Δ₂],
      IsTorsionFree Δ₁ → IsTorsionFree Δ₂ → HasFiniteCovolume Δ₁ →
      ∀ (ψ : Δ₁ ≃* Δ₂) (x : Δ₁), IsParabolic x.1 → IsParabolic (ψ x).1 by
    exact ⟨hdir hΓ₁_tf hΓ₂_tf hΓ₁_vol φ γ, fun h ↦ by
      have h1 := hdir hΓ₂_tf hΓ₁_tf hΓ₂_vol φ.symm (φ γ) h
      simpa using h1⟩
  intro Δ₁ Δ₂ _ _ hΔ₁_tf hΔ₂_tf hΔ₁_vol ψ x hx_para
  obtain ⟨ξ, hξ_fix, _⟩ := hx_para.existsUnique_fixed_sphere
  obtain ⟨h, hh_ξ⟩ := OrthochronousLorentz.exists_smul_sphere_eq ξ (sphereInfinity (E := E))
  let Δ₁' := conjSubgroup h Δ₁
  let _ : DiscreteTopology Δ₁' := discreteTopology_conj h Δ₁
  have hΔ₁'_tf : IsTorsionFree Δ₁' := isTorsionFree_conj h hΔ₁_tf
  have hΔ₁'_vol : HasFiniteCovolume Δ₁' := hasFiniteCovolume_conj h hΔ₁_vol
  let x' : Δ₁' := ⟨h * x.1 * h⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, x.2])⟩
  have hx'_para : IsParabolic x'.1 := (isParabolic_conj h x.1).mpr hx_para
  have hh_inv : h⁻¹ • (sphereInfinity (E := E)) = ξ := by
    calc h⁻¹ • (sphereInfinity (E := E)) = h⁻¹ • (h • ξ) := by rw [hh_ξ]
      _ = ξ := by rw [← mul_smul, inv_mul_cancel, one_smul]
  have hx'_fix : x'.1 • (sphereInfinity (E := E)) = sphereInfinity := by
    change (h * x.1 * h⁻¹) • sphereInfinity = sphereInfinity
    rw [mul_smul, mul_smul, hh_inv, hξ_fix, hh_ξ]
  have hξ'_para : IsParabolicFixedPoint Δ₁' (sphereInfinity (E := E)) :=
    ⟨x'.1, x'.2, hx'_para, hx'_fix⟩
  let P := parabolicSubgroup Δ₁' (sphereInfinity (E := E))
  let _ : DiscreteTopology P :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (fun u : P ↦
        (⟨u.1, parabolicSubgroup_le Δ₁' _ u.2⟩ : Δ₁'))).discreteTopology
  have hP := parabolicSubgroup_sphereInfinity_le_euclidean hΔ₁'_tf hξ'_para
  let P₀ := bieberbachAbelianSubgroup P hP
  obtain ⟨_, _, hP₀_fin⟩ := bieberbach_virtual_abelian hP
  obtain ⟨_, g, _, hg_spec, hg_comm, _, hP₀_ind⟩ :=
    bieberbachAbelianSubgroup_isPureTranslation hΔ₁'_tf hΔ₁'_vol hξ'_para
  -- Some positive power `x' ^ m` lies in `P₀`
  have hx'P : x'.1 ∈ P := ⟨x'.2, hx'_fix⟩
  let _ : (P₀.subgroupOf P).FiniteIndex := hP₀_fin
  have _ : Finite (P ⧸ P₀.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (⟨x'.1, hx'P⟩ ^ n : P) : P ⧸ P₀.subgroupOf P))
  have hm_ex : ∃ m : ℕ, 0 < m ∧ x'.1 ^ m ∈ P₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : (⟨x'.1, hx'P⟩ ^ n₁ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ n₂ : P) ∈ P₀.subgroupOf P :=
        QuotientGroup.eq.mp heq
      have h2 : (⟨x'.1, hx'P⟩ ^ n₁ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ n₂ : P) = ⟨x'.1, hx'P⟩ ^ (n₂ - n₁) := by
        have h3 : (⟨x'.1, hx'P⟩ ^ n₁ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ (n₁ + (n₂ - n₁)) : P) =
            ⟨x'.1, hx'P⟩ ^ (n₂ - n₁) := by rw [pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [Nat.add_sub_of_le hlt.le] at h3
      rw [h2] at h1; exact h1
    · refine ⟨n₁ - n₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have h1 : (⟨x'.1, hx'P⟩ ^ n₂ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ n₁ : P) ∈ P₀.subgroupOf P :=
        QuotientGroup.eq.mp heq.symm
      have h2 : (⟨x'.1, hx'P⟩ ^ n₂ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ n₁ : P) = ⟨x'.1, hx'P⟩ ^ (n₁ - n₂) := by
        have h3 : (⟨x'.1, hx'P⟩ ^ n₂ : P)⁻¹ * (⟨x'.1, hx'P⟩ ^ (n₂ + (n₁ - n₂)) : P) =
            ⟨x'.1, hx'P⟩ ^ (n₁ - n₂) := by rw [pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [Nat.add_sub_of_le hgt.le] at h3
      rw [h2] at h1; exact h1
  obtain ⟨m, hm_pos, hx'm_mem⟩ := hm_ex
  -- Build injective homomorphism `Multiplicative (ℤ × ℤ) →* Δ₂` commuting with `(ψ x) ^ m`
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h0; have := congrArg Fin.val h0; simp [i0, i1] at this
  let eConj : Δ₁' ≃* Δ₁ :=
    { toFun := fun u ↦ ⟨h⁻¹ * u.1 * h, mem_conjSubgroup_iff.mp u.2⟩
      invFun := fun u ↦ ⟨h * u.1 * h⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, u.2])⟩
      left_inv := fun u ↦ Subtype.ext (by group)
      right_inv := fun u ↦ Subtype.ext (by group)
      map_mul' := fun u v ↦ Subtype.ext (by
        change h⁻¹ * (u.1 * v.1) * h = (h⁻¹ * u.1 * h) * (h⁻¹ * v.1 * h); group) }
  let g0 : Δ₁' :=
    ⟨g i0, parabolicSubgroup_le Δ₁' _ (bieberbachAbelianSubgroup_le P hP (hg_spec i0).1)⟩
  let g1 : Δ₁' :=
    ⟨g i1, parabolicSubgroup_le Δ₁' _ (bieberbachAbelianSubgroup_le P hP (hg_spec i1).1)⟩
  have hg01_comm : g0 * g1 = g1 * g0 := Subtype.ext (hg_comm i0 i1)
  let emb : Multiplicative (ℤ × ℤ) →* Δ₂ :=
    { toFun := fun ab ↦
        let p := Multiplicative.toAdd ab
        ψ (eConj (g0 ^ p.1 * g1 ^ p.2))
      map_one' := by simp
      map_mul' := fun ab₁ ab₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, ← map_mul]
        congr 2
        have hc : Commute (g1 ^ (Multiplicative.toAdd ab₁).2) (g0 ^ (Multiplicative.toAdd ab₂).1) :=
          ((Commute.zpow_right (Commute.zpow_left hg01_comm _) _)).symm
        calc g0 ^ (Multiplicative.toAdd ab₁).1 * g0 ^ (Multiplicative.toAdd ab₂).1 *
              (g1 ^ (Multiplicative.toAdd ab₁).2 * g1 ^ (Multiplicative.toAdd ab₂).2)
            = g0 ^ (Multiplicative.toAdd ab₁).1 *
              (g0 ^ (Multiplicative.toAdd ab₂).1 * g1 ^ (Multiplicative.toAdd ab₁).2) *
              g1 ^ (Multiplicative.toAdd ab₂).2 := by group
          _ = g0 ^ (Multiplicative.toAdd ab₁).1 *
              (g1 ^ (Multiplicative.toAdd ab₁).2 * g0 ^ (Multiplicative.toAdd ab₂).1) *
              g1 ^ (Multiplicative.toAdd ab₂).2 := by rw [hc.symm.eq]
          _ = _ := by group }
  have hemb_inj : Function.Injective emb := by
    intro ab₁ ab₂ heq
    have h1 := eConj.injective (ψ.injective heq)
    have hmul1 : g0 ^ ((Multiplicative.toAdd ab₁).1 - (Multiplicative.toAdd ab₂).1) *
        g1 ^ ((Multiplicative.toAdd ab₁).2 - (Multiplicative.toAdd ab₂).2) = 1 := by
      have hc : Commute (g1 ^ (Multiplicative.toAdd ab₁).2)
          (g0 ^ (-(Multiplicative.toAdd ab₂).1)) :=
        (Commute.zpow_right (Commute.zpow_left hg01_comm _) _).symm
      have hc2 : Commute (g1 ^ (Multiplicative.toAdd ab₂).2)
          (g0 ^ (-(Multiplicative.toAdd ab₂).1)) :=
        (Commute.zpow_right (Commute.zpow_left hg01_comm _) _).symm
      calc g0 ^ ((Multiplicative.toAdd ab₁).1 - (Multiplicative.toAdd ab₂).1) *
            g1 ^ ((Multiplicative.toAdd ab₁).2 - (Multiplicative.toAdd ab₂).2)
          = g0 ^ (Multiplicative.toAdd ab₁).1 *
            (g0 ^ (-(Multiplicative.toAdd ab₂).1) * g1 ^ (Multiplicative.toAdd ab₁).2) *
            g1 ^ (-(Multiplicative.toAdd ab₂).2) := by
            simp only [sub_eq_add_neg, zpow_add]; group
        _ = (g0 ^ (Multiplicative.toAdd ab₂).1 * g1 ^ (Multiplicative.toAdd ab₂).2) *
            (g0 ^ (-(Multiplicative.toAdd ab₂).1) * g1 ^ (-(Multiplicative.toAdd ab₂).2)) := by
            rw [← hc.eq]; rw [show g0 ^ (Multiplicative.toAdd ab₁).1 *
              (g1 ^ (Multiplicative.toAdd ab₁).2 * g0 ^ (-(Multiplicative.toAdd ab₂).1)) *
              g1 ^ (-(Multiplicative.toAdd ab₂).2) =
              (g0 ^ (Multiplicative.toAdd ab₁).1 * g1 ^ (Multiplicative.toAdd ab₁).2) *
              (g0 ^ (-(Multiplicative.toAdd ab₂).1) * g1 ^ (-(Multiplicative.toAdd ab₂).2)) by
              group, h1]
        _ = g0 ^ (Multiplicative.toAdd ab₂).1 *
            (g1 ^ (Multiplicative.toAdd ab₂).2 * g0 ^ (-(Multiplicative.toAdd ab₂).1)) *
            g1 ^ (-(Multiplicative.toAdd ab₂).2) := by group
        _ = (g0 ^ (Multiplicative.toAdd ab₂).1 * g0 ^ (-(Multiplicative.toAdd ab₂).1)) *
            (g1 ^ (Multiplicative.toAdd ab₂).2 * g1 ^ (-(Multiplicative.toAdd ab₂).2)) := by
            rw [hc2.eq]; group
        _ = 1 := by simp
    let c : Fin (Module.finrank ℝ E) → ℤ := fun i ↦
      if i = i0 then (Multiplicative.toAdd ab₁).1 - (Multiplicative.toAdd ab₂).1
      else if i = i1 then (Multiplicative.toAdd ab₁).2 - (Multiplicative.toAdd ab₂).2
      else 0
    have hprod1 : (List.ofFn fun i ↦ g i ^ c i).prod = 1 := by
      have hsplit : ∀ L : List (Fin (Module.finrank ℝ E)), L.Nodup →
          (L.map fun i ↦ g i ^ c i).prod =
            (if i0 ∈ L then g i0 ^ c i0 else 1) * (if i1 ∈ L then g i1 ^ c i1 else 1) := by
        intro L hnd
        induction L with
        | nil => simp
        | cons a as ih =>
            obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.prod_cons, ih hnd_as]
            by_cases ha0 : a = i0
            · subst ha0
              simp only [List.mem_cons, true_or, ↓reduceIte, ha_not, one_mul,
                show i1 = i0 ↔ False from iff_false_intro hi01.symm, false_or]
            · by_cases ha1 : a = i1
              · subst ha1
                simp only [List.mem_cons, true_or, ↓reduceIte, ha_not, mul_one,
                  show i0 = i1 ↔ False from iff_false_intro hi01, false_or]
                split_ifs
                · exact (Commute.zpow_right (Commute.zpow_left (hg_comm i0 i1) _) _).symm.eq
                · simp
              · have hc_a : c a = 0 := by simp [c, ha0, ha1]
                simp [hc_a, show i0 = a ↔ False from iff_false_intro (Ne.symm ha0),
                  show i1 = a ↔ False from iff_false_intro (Ne.symm ha1)]
      rw [List.ofFn_eq_map, hsplit (List.finRange _) (List.nodup_finRange _)]
      simp only [List.mem_finRange, ↓reduceIte, c, hi01.symm]
      simpa only [g0, g1, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_one] using
        congrArg Subtype.val hmul1
    have hc0 := hP₀_ind c hprod1
    exact Multiplicative.toAdd.injective (Prod.ext
      (sub_eq_zero.mp (by simpa [c] using congrFun hc0 i0))
      (sub_eq_zero.mp (by simpa [c, hi01.symm] using congrFun hc0 i1)))
  have hcomm_xm : ∀ ab : Multiplicative (ℤ × ℤ),
      (emb ab).1 * (ψ x).1 ^ m = (ψ x).1 ^ m * (emb ab).1 := by
    intro ab
    obtain ⟨_, hP₀_comm, _⟩ := bieberbach_virtual_abelian hP
    have hcomm_g0 : g0 * x' ^ m = x' ^ m * g0 :=
      Subtype.ext (hP₀_comm _ (hg_spec i0).1 _ hx'm_mem)
    have hcomm_g1 : g1 * x' ^ m = x' ^ m * g1 :=
      Subtype.ext (hP₀_comm _ (hg_spec i1).1 _ hx'm_mem)
    have hcomm_prod : (g0 ^ (Multiplicative.toAdd ab).1 * g1 ^ (Multiplicative.toAdd ab).2) *
        x' ^ m = x' ^ m *
          (g0 ^ (Multiplicative.toAdd ab).1 * g1 ^ (Multiplicative.toAdd ab).2) :=
      ((Commute.zpow_left hcomm_g0 _).mul_left (Commute.zpow_left hcomm_g1 _)).eq
    have hex' : eConj x' = x := Subtype.ext (by change h⁻¹ * (h * x.1 * h⁻¹) * h = x.1; group)
    have h1 := congrArg (fun u : Δ₁' ↦ (ψ (eConj u)).1) hcomm_prod
    simpa only [emb, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, hex',
      Subgroup.coe_mul, Subgroup.coe_pow] using h1
  have hψx_ne : (ψ x).1 ≠ 1 := fun h1 ↦ hx_para.ne_one
    (congrArg Subtype.val (ψ.injective (Subtype.ext (by simpa using h1))))
  rcases hΔ₂_tf.isParabolic_or_isLoxodromic (ψ x).2 hψx_ne with hpara | hlox
  · exact hpara
  · exfalso
    exact not_exists_injective_mulIntProdInt_commute_loxodromic Δ₂
      ((hΔ₂_tf.isLoxodromic_pow_iff (ψ x).2 hψx_ne hm_pos).mpr hlox) emb hcomm_xm hemb_inj

/-- Under an isomorphism `φ : Γ₁ ≃* Γ₂` of discrete torsion-free finite-covolume subgroups in
dimension `finrank ℝ E ≥ 2`, every parabolic fixed point `ξ` of `Γ₁` corresponds to a unique
parabolic fixed point `ξ'` of `Γ₂` with the same stabilizer under `φ`. -/
theorem existsUnique_parabolicFixedPoint_of_iso
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    [DiscreteTopology Γ₁] [DiscreteTopology Γ₂]
    (hΓ₁_tf : IsTorsionFree Γ₁) (hΓ₂_tf : IsTorsionFree Γ₂)
    (hΓ₁_vol : HasFiniteCovolume Γ₁) (hΓ₂_vol : HasFiniteCovolume Γ₂)
    (φ : Γ₁ ≃* Γ₂) {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hξ : IsParabolicFixedPoint Γ₁ ξ) :
    ∃! ξ' : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
      IsParabolicFixedPoint Γ₂ ξ' ∧
      ∀ γ : Γ₁, γ.1 • ξ = ξ ↔ (φ γ).1 • ξ' = ξ' := by
  have himp : ∀ {Δ₁ Δ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
      [DiscreteTopology Δ₁] [DiscreteTopology Δ₂],
      IsTorsionFree Δ₁ → IsTorsionFree Δ₂ → HasFiniteCovolume Δ₁ → HasFiniteCovolume Δ₂ →
      ∀ (ψ : Δ₁ ≃* Δ₂) {η₁ η₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
        {u₀ : Δ₁}, IsParabolic u₀.1 → u₀.1 • η₁ = η₁ → (ψ u₀).1 • η₂ = η₂ →
      ∀ γ : Δ₁, γ.1 • η₁ = η₁ → (ψ γ).1 • η₂ = η₂ := by
    intro Δ₁ Δ₂ _ _ hΔ₁_tf hΔ₂_tf hΔ₁_vol hΔ₂_vol ψ η₁ η₂ u₀ hu₀_para hu₀_fix hψu₀_fix γ hγ_fix
    by_cases hγ1 : γ = 1
    · subst hγ1; simp
    · obtain ⟨h, hh⟩ := OrthochronousLorentz.exists_smul_sphere_eq η₁ (sphereInfinity (E := E))
      let Δ₁' := conjSubgroup h Δ₁
      let _ : DiscreteTopology Δ₁' := discreteTopology_conj h Δ₁
      have hΔ₁'_tf : IsTorsionFree Δ₁' := isTorsionFree_conj h hΔ₁_tf
      have hh_inv : h⁻¹ • (sphereInfinity (E := E)) = η₁ := by
        calc h⁻¹ • (sphereInfinity (E := E)) = h⁻¹ • (h • η₁) := by rw [hh]
          _ = η₁ := by rw [← mul_smul, inv_mul_cancel, one_smul]
      have hη₁' : IsParabolicFixedPoint Δ₁' (sphereInfinity (E := E)) := by
        refine ⟨h * u₀.1 * h⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, u₀.2]),
          (isParabolic_conj h u₀.1).mpr hu₀_para, ?_⟩
        rw [mul_smul, mul_smul, hh_inv, hu₀_fix, hh]
      let P := parabolicSubgroup Δ₁' (sphereInfinity (E := E))
      let _ : DiscreteTopology P :=
        (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (fun u : P ↦
            (⟨u.1, parabolicSubgroup_le Δ₁' _ u.2⟩ : Δ₁'))).discreteTopology
      have hP := parabolicSubgroup_sphereInfinity_le_euclidean hΔ₁'_tf hη₁'
      let P₀ := bieberbachAbelianSubgroup P hP
      obtain ⟨_, hP₀_comm, hP₀_fin⟩ := bieberbach_virtual_abelian hP
      let _ : (P₀.subgroupOf P).FiniteIndex := hP₀_fin
      have _ : Finite (P ⧸ P₀.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
      have hex_pow : ∀ u : Δ₁, u.1 • η₁ = η₁ → ∃ k : ℕ, 0 < k ∧ (h * u.1 * h⁻¹) ^ k ∈ P₀ := by
        intro u hu
        have huP : h * u.1 * h⁻¹ ∈ P := by
          refine ⟨mem_conjSubgroup_iff.mpr (by simp [mul_assoc, u.2]), ?_⟩
          rw [mul_smul, mul_smul, hh_inv, hu, hh]
        obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
          (fun n : ℕ ↦ (QuotientGroup.mk (⟨h * u.1 * h⁻¹, huP⟩ ^ n : P) : P ⧸ P₀.subgroupOf P))
        wlog hlt : n₁ < n₂ generalizing n₁ n₂
        · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
        refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
        have h1 : (⟨h * u.1 * h⁻¹, huP⟩ ^ n₁ : P)⁻¹ * (⟨h * u.1 * h⁻¹, huP⟩ ^ n₂ : P) ∈
            P₀.subgroupOf P := QuotientGroup.eq.mp heq
        have h2 : (⟨h * u.1 * h⁻¹, huP⟩ ^ n₁ : P)⁻¹ * (⟨h * u.1 * h⁻¹, huP⟩ ^ n₂ : P) =
            ⟨h * u.1 * h⁻¹, huP⟩ ^ (n₂ - n₁) := by
          have h3 : (⟨h * u.1 * h⁻¹, huP⟩ ^ n₁ : P)⁻¹ *
              (⟨h * u.1 * h⁻¹, huP⟩ ^ (n₁ + (n₂ - n₁)) : P) =
              ⟨h * u.1 * h⁻¹, huP⟩ ^ (n₂ - n₁) := by
            rw [pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
          rwa [Nat.add_sub_of_le hlt.le] at h3
        rw [h2] at h1; exact h1
      obtain ⟨m, hm, hγm⟩ := hex_pow γ hγ_fix
      obtain ⟨n, hn, hu₀n⟩ := hex_pow u₀ hu₀_fix
      have hconj_pow : ∀ (u : OrthochronousLorentz (WithLp 2 (E × ℝ))) (k : ℕ),
          (h * u * h⁻¹) ^ k = h * u ^ k * h⁻¹ := fun u k ↦ by
        induction k with | zero => simp | succ r ih => rw [pow_succ, pow_succ, ih]; group
      have hc1 : γ ^ m * u₀ ^ n = u₀ ^ n * γ ^ m := by
        apply Subtype.ext
        have hc := hP₀_comm _ hγm _ hu₀n
        rw [hconj_pow, hconj_pow] at hc
        simpa [mul_assoc] using congrArg (fun u ↦ h⁻¹ * u * h) hc
      have hcomm_ψ : (ψ γ).1 ^ m * (ψ u₀).1 ^ n = (ψ u₀).1 ^ n * (ψ γ).1 ^ m := by
        simpa [map_mul, map_pow] using congrArg (fun u : Δ₁ ↦ (ψ u).1) hc1
      have hpow_fix : ∀ (a : OrthochronousLorentz (WithLp 2 (E × ℝ)))
          (η : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) (k : ℕ),
          a • η = η → (a ^ k) • η = η := fun a η k ha ↦ by
        induction k with | zero => simp | succ r ih => rw [pow_succ, mul_smul, ha, ih]
      have hψu₀_para : IsParabolic (ψ u₀).1 :=
        (iso_preserves_isParabolic hdim hΔ₁_tf hΔ₂_tf hΔ₁_vol hΔ₂_vol ψ u₀).mp hu₀_para
      have hψu₀n_para : IsParabolic ((ψ u₀).1 ^ n) :=
        (hΔ₂_tf.isParabolic_pow_iff (ψ u₀).2 hψu₀_para.ne_one hn).mpr hψu₀_para
      have hψu₀n_fix : ((ψ u₀).1 ^ n) • η₂ = η₂ := hpow_fix (ψ u₀).1 η₂ n hψu₀_fix
      have hψγm_fix : ((ψ γ).1 ^ m) • η₂ = η₂ :=
        hψu₀n_para.fixed_sphere_eq_of_commute hcomm_ψ hψu₀n_fix
      have hψγ_para : IsParabolic (ψ γ).1 :=
        (iso_preserves_isParabolic hdim hΔ₁_tf hΔ₂_tf hΔ₁_vol hΔ₂_vol ψ γ).mp
          (IsParabolicFixedPoint.isParabolic_of_mem_parabolicSubgroup hΔ₁_tf
            ⟨u₀.1, u₀.2, hu₀_para, hu₀_fix⟩ ⟨γ.2, hγ_fix⟩ (fun h0 ↦ hγ1 (Subtype.ext h0)))
      obtain ⟨ζ, hζ_fix, _⟩ := hψγ_para.existsUnique_fixed_sphere
      have hζ_pow : ((ψ γ).1 ^ m) • ζ = ζ := hpow_fix (ψ γ).1 ζ m hζ_fix
      have hζ_eq : ζ = η₂ :=
        ((hΔ₂_tf.isParabolic_pow_iff (ψ γ).2 hψγ_para.ne_one hm).mpr
          hψγ_para).existsUnique_fixed_sphere.unique hζ_pow hψγm_fix
      rwa [← hζ_eq]
  obtain ⟨γ₀, hγ₀_mem, hγ₀_para, hγ₀_fix⟩ := hξ
  let u₀ : Γ₁ := ⟨γ₀, hγ₀_mem⟩
  have hφu₀_para : IsParabolic (φ u₀).1 :=
    (iso_preserves_isParabolic hdim hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol φ u₀).mp hγ₀_para
  obtain ⟨ξ', hξ'_fix, hξ'_uniq⟩ := hφu₀_para.existsUnique_fixed_sphere
  refine ⟨ξ', ⟨⟨(φ u₀).1, (φ u₀).2, hφu₀_para, hξ'_fix⟩, fun γ ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact himp hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol φ hγ₀_para hγ₀_fix hξ'_fix γ
  · intro hφγ
    have h1 := himp hΓ₂_tf hΓ₁_tf hΓ₂_vol hΓ₁_vol φ.symm hφu₀_para hξ'_fix
      (by simpa [u₀] using hγ₀_fix) (φ γ) hφγ
    simpa using h1
  · rintro η ⟨_, hη_iff⟩
    exact hξ'_uniq η ((hη_iff u₀).mp hγ₀_fix)

end CuspRankAndHoroballs

end TauCeti
end
