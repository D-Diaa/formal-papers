/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemHom

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Functorial Pullback and Extension-by-Zero on Elementary Schwartz Spaces

This module defines the two fundamental continuous `ℂ`-linear functorial operations on
`ElemLieSchwartz`:
- `SchwartzBruhat.elemSchwartzPullbackCLM`: pullback along a continuous, open, surjective additive
  homomorphism with compact kernel.
- `SchwartzBruhat.elemSchwartzExtendByZeroCLM`: extension by zero along a continuous, open,
  injective additive homomorphism.

## Main declarations

- `SchwartzBruhat.elemSchwartzPullbackCLM`, `SchwartzBruhat.elemSchwartzPullbackCLM_apply`
- `SchwartzBruhat.elemSchwartzExtendByZeroCLM`,
  `SchwartzBruhat.elemSchwartzExtendByZeroCLM_apply_map`,
  `SchwartzBruhat.elemSchwartzExtendByZeroCLM_apply_not_mem`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff

namespace SchwartzBruhat

section ElemFunOps

private lemma iteratedFDeriv_zero_const {n m : ℕ} (p : ℕ) (q : ContPart n m) :
    iteratedFDeriv ℝ p (fun _ : ContPart n m ↦ (0 : ℂ)) q = 0 := by
  cases p with
  | zero => ext; simp
  | succ p' =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ContPart n m)
      (Nat.succ_ne_zero p') (0 : ℂ)) q

private def contSubgroup (n m r : ℕ) (F : Type*) [AddCommGroup F] :
    AddSubgroup (ElemLieModel n m r F) where
  carrier := Set.univ ×ˢ Set.univ ×ˢ ({0} : Set (Fin r → ℤ)) ×ˢ ({0} : Set F)
  zero_mem' := ⟨trivial, trivial, rfl, rfl⟩
  add_mem' := by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, _, ha, hb⟩ ⟨_, _, hc, hd⟩; simp_all
  neg_mem' := by rintro ⟨_, _, _, _⟩ ⟨_, _, ha, hb⟩; simp_all

private lemma isOpen_contSubgroup (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    IsOpen (contSubgroup n m r F : Set (ElemLieModel n m r F)) :=
  isOpen_univ.prod (isOpen_univ.prod ((isOpen_discrete _).prod (isOpen_discrete _)))

private lemma isConnected_contSubgroup (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] :
    IsConnected (contSubgroup n m r F : Set (ElemLieModel n m r F)) :=
  isConnected_univ.prod (isConnected_univ.prod (isConnected_singleton.prod isConnected_singleton))

private lemma map_contSubgroup_eq {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (φ : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂) (hφ_open : IsOpenMap φ) :
    ((contSubgroup n₁ m₁ r₁ F₁).map φ.toAddMonoidHom : Set (ElemLieModel n₂ m₂ r₂ F₂)) =
      contSubgroup n₂ m₂ r₂ F₂ := by
  let U₁ := contSubgroup n₁ m₁ r₁ F₁; let C₂ := contSubgroup n₂ m₂ r₂ F₂
  let M := U₁.map φ.toAddMonoidHom
  have hM_open : IsOpen (M : Set (ElemLieModel n₂ m₂ r₂ F₂)) := by
    rw [AddSubgroup.coe_map]; exact hφ_open _ (isOpen_contSubgroup _ _ _ _)
  have hC₂_open : IsOpen (C₂ : Set (ElemLieModel n₂ m₂ r₂ F₂)) := isOpen_contSubgroup _ _ _ _
  exact Set.Subset.antisymm
    (((isConnected_contSubgroup _ _ _ _).isPreconnected.image φ
      φ.continuous.continuousOn).subset_isClopen
      ⟨C₂.isClosed_of_isOpen hC₂_open, hC₂_open⟩ ⟨0, ⟨0, U₁.zero_mem, map_zero φ⟩, C₂.zero_mem⟩)
    ((isConnected_contSubgroup _ _ _ _).isPreconnected.subset_isClopen
      ⟨M.isClosed_of_isOpen hM_open, hM_open⟩ ⟨0, C₂.zero_mem, M.zero_mem⟩)

private def contSubgroupEquiv (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] :
    ElemLieModel n m 0 Unit ≃ₜ+ contSubgroup n m r F where
  toFun p := ⟨(p.1, p.2.1, 0, 0), ⟨trivial, trivial, rfl, rfl⟩⟩
  invFun p := (p.1.1, p.1.2.1, 0, 0)
  left_inv p := by
    rcases p with ⟨_, _, _, _⟩
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i ↦ Fin.elim0 i) rfl))
  right_inv p := by
    rcases p with ⟨⟨_, _, _, _⟩, h⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext h.2.2.1.symm h.2.2.2.symm)))
  map_add' _ _ := by ext <;> simp
  continuous_toFun :=
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      continuous_const)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk continuous_const)

private lemma toContElem_eq_zero_of_forall_smul {n m r : ℕ} {F : Type*}
    [AddCommGroup F] {w : ContPart n m}
    (hw : ∀ t : ℝ, toContElem (t • w) (0 : Fin r → ℤ) (0 : F) = 0) : w = 0 := by
  have h1 := hw 1; rw [one_smul] at h1
  have hw2 : w.2 = 0 := PiLp.ext fun i ↦ by
    by_contra hi
    have hne : w.2 i ≠ 0 := by simpa using hi
    have hci : (((2 * w.2 i)⁻¹ • w).2 i : UnitAddCircle) = 0 :=
      congrFun (congrArg (fun p ↦ p.2.1) (hw (2 * w.2 i)⁻¹)) i
    have hval : ((2 * w.2 i)⁻¹ • w).2 i = (1 / 2 : ℝ) := by
      change (2 * w.2 i)⁻¹ * w.2 i = 1 / 2; field_simp [hne]
    rw [hval, QuotientAddGroup.eq_zero_iff] at hci
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hci
    have hk2 : (2 * k : ℤ) = 1 := by
      have : ((2 * k : ℤ) : ℝ) = 1 := by
        push_cast; linarith [show (k : ℝ) = 1 / 2 by simpa using hk]
      exact_mod_cast this
    omega
  exact Prod.ext (congrArg Prod.fst h1 : w.1 = 0) hw2

private lemma exists_compact_preimage_of_compact_ker {X Y : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [T2Space Y]
    (q : X →ₜ+ Y) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_ker : IsCompact (q.toAddMonoidHom.ker : Set X))
    {K : Set Y} (hK : IsCompact K) : IsCompact (q ⁻¹' K) := by
  have hcov : ∀ x : X, ∃ W : Set X, IsCompact W ∧ x ∈ interior W := fun x ↦ by
    obtain ⟨W, hWc, hWn⟩ := exists_compact_mem_nhds x
    exact ⟨W, hWc, mem_interior_iff_mem_nhds.mpr hWn⟩
  choose W hW_comp hW_int using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ q '' interior (W x))
    (fun x ↦ hq_open _ isOpen_interior) fun y _ ↦
      let ⟨x, hx⟩ := hq_surj y; Set.mem_iUnion.mpr ⟨x, x, hW_int x, hx⟩
  refine ((s.isCompact_biUnion fun x _ ↦ hW_comp x).add hq_ker).of_isClosed_subset
    (hK.isClosed.preimage q.continuous) fun x hx ↦ ?_
  obtain ⟨x', hx's, d, hd_int, hqd⟩ := Set.mem_iUnion₂.mp (hs hx)
  refine ⟨d, Set.mem_biUnion hx's (interior_subset hd_int), x - d, ?_, by abel_nf⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  change q (x - d) = 0; rw [map_sub, hqd, sub_self]

private lemma seminorm_comp_affine_le {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₂ : Type*}
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (L₀ : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂) (c₀ : ContPart n₂ m₂)
    (z' : Fin r₂ → ℤ) (a' : F₂) (ψ : ElemLieSchwartz n₂ m₂ r₂ F₂)
    {g : ContPart n₁ m₁ → ℂ} (hg : g = fun w ↦ ψ.lift z' a' (L₀ w + c₀))
    {k p : ℕ} {x : EuclideanSpace ℝ (Fin n₁)} {θ : EuclideanSpace ℝ (Fin m₁)}
    {z : Fin r₁ → ℤ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hw : elemWeight x z ≤ C₀ * elemWeight (L₀ (x, θ) + c₀).1 z') :
    elemWeight x z ^ k * ‖iteratedFDeriv ℝ p g (x, θ)‖ ≤
      C₀ ^ k * ‖L₀‖ ^ p * (({(k, p)} : Finset (ℕ × ℕ)).sup
        (elemSchwartzSeminorm n₂ m₂ r₂ F₂)) ψ := by
  rw [hg]
  have hsm : ContDiff ℝ ∞ (fun u : ContPart n₂ m₂ ↦ ψ.lift z' a' (u + c₀)) :=
    (ψ.smooth_lift _ _).comp (contDiff_id.add contDiff_const)
  have hder : ‖iteratedFDeriv ℝ p ((fun u ↦ ψ.lift z' a' (u + c₀)) ∘ L₀) (x, θ)‖ ≤
      ‖iteratedFDeriv ℝ p (ψ.lift z' a') (L₀ (x, θ) + c₀)‖ * ‖L₀‖ ^ p := by
    simpa only [Function.comp_def, iteratedFDeriv_comp_add_right] using
      L₀.norm_iteratedFDeriv_comp_right_le hsm (x, θ) (i := p) (mod_cast le_top)
  have hwp : elemWeight x z ^ k ≤ C₀ ^ k * elemWeight (L₀ (x, θ) + c₀).1 z' ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (elemWeight_nonneg x z) hw k
  have hsem := ψ.le_seminorm k p (L₀ (x, θ) + c₀).1 (L₀ (x, θ) + c₀).2 z' a'
  rw [Finset.sup_singleton]; change _ ≤ C₀ ^ k * ‖L₀‖ ^ p * ElemLieSchwartz.cSeminorm k p ψ
  calc elemWeight x z ^ k * ‖iteratedFDeriv ℝ p ((fun u ↦ ψ.lift z' a' (u + c₀)) ∘ L₀) (x, θ)‖
      ≤ (C₀ ^ k * elemWeight (L₀ (x, θ) + c₀).1 z' ^ k) *
          (‖iteratedFDeriv ℝ p (ψ.lift z' a') (L₀ (x, θ) + c₀)‖ * ‖L₀‖ ^ p) :=
        mul_le_mul hwp hder (norm_nonneg _)
          (mul_nonneg (pow_nonneg hC₀ k) (pow_nonneg (elemWeight_nonneg _ _) k))
    _ = (C₀ ^ k * ‖L₀‖ ^ p) * (elemWeight (L₀ (x, θ) + c₀).1 z' ^ k *
          ‖iteratedFDeriv ℝ p (ψ.lift z' a') (L₀ (x, θ) + c₀)‖) := by ring
    _ ≤ C₀ ^ k * ‖L₀‖ ^ p * ElemLieSchwartz.cSeminorm k p ψ :=
        mul_le_mul_of_nonneg_left hsem
          (mul_nonneg (pow_nonneg hC₀ k) (pow_nonneg (norm_nonneg L₀) p))

private lemma lattice_inv_bound {r₁ r₂ : ℕ} (d₁ : (Fin r₁ → ℤ) →+ (Fin r₂ → ℤ))
    (hd₁_inj : Function.Injective d₁) :
    ∃ B_d : ℝ, 0 ≤ B_d ∧ ∀ z : Fin r₁ → ℤ,
      ∑ i : Fin r₁, |(z i : ℝ)| ≤ B_d * ∑ j : Fin r₂, |(d₁ z j : ℝ)| := by
  let d₁_Q : (Fin r₁ → ℚ) →ₗ[ℚ] (Fin r₂ → ℚ) :=
    { toFun := fun v j ↦ ∑ i : Fin r₁, v i * ((d₁ (Pi.single i 1) j : ℤ) : ℚ)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hd₁_Q_int (w : Fin r₁ → ℤ) (j : Fin r₂) : d₁_Q (fun i ↦ (w i : ℚ)) j = (d₁ w j : ℚ) := by
    have hw : w = ∑ i : Fin r₁, w i • Pi.single i (1 : ℤ) := by
      ext i'; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : d₁ w j = ∑ i : Fin r₁, w i * d₁ (Pi.single i 1) j := by
      conv_lhs => rw [hw, map_sum]
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul]; rfl
    simp [d₁_Q, hmap]
  have hd₁_Q_inj : LinearMap.ker d₁_Q = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv
    let d_den : ℕ := ∏ j : Fin r₁, (v j).den
    let w : Fin r₁ → ℤ := fun j ↦ (v j).num * ↑(∏ j' ∈ Finset.univ.erase j, (v j').den)
    have hd_pos : 0 < d_den := Finset.prod_pos fun j _ ↦ (v j).pos
    have hw_eq (j : Fin r₁) : (w j : ℚ) = (d_den : ℚ) * v j := by
      have hp := (Finset.mul_prod_erase Finset.univ (fun j' ↦ ((v j').den : ℚ))
        (Finset.mem_univ j)).symm
      calc ((w j : ℤ) : ℚ)
          = (v j * ((v j).den : ℚ)) * ∏ j' ∈ Finset.univ.erase j, ((v j').den : ℚ) := by
            simp [w, Rat.mul_den_eq_num]
        _ = (d_den : ℚ) * v j := by simp only [d_den, Nat.cast_prod, hp]; ring
    have hLw : d₁_Q (fun i ↦ (w i : ℚ)) = 0 := by
      rw [show (fun i ↦ (w i : ℚ)) = (d_den : ℚ) • v from funext hw_eq, map_smul, hv, smul_zero]
    have hw0 : w = 0 := hd₁_inj (by
      rw [map_zero]; exact funext fun j ↦
        Int.cast_eq_zero.mp ((hd₁_Q_int w j).symm.trans (congrFun hLw j)))
    exact funext fun i ↦
      (mul_eq_zero.mp (hw_eq i ▸ by simp [hw0])).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  obtain ⟨S_Q, hS_Q⟩ := d₁_Q.exists_leftInverse_of_injective hd₁_Q_inj
  let B_d : ℝ := ∑ i : Fin r₁, ∑ j : Fin r₂, |((S_Q (Pi.single j 1) i : ℚ) : ℝ)|
  refine ⟨B_d, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z ↦ ?_⟩
  have hz_R (i : Fin r₁) :
      (z i : ℝ) = ∑ j : Fin r₂, (d₁ z j : ℝ) * ((S_Q (Pi.single j 1) i : ℚ) : ℝ) := by
    have h1 : (z i : ℚ) = S_Q (d₁_Q (fun i' ↦ (z i' : ℚ))) i := by
      simpa using (congrFun (congrArg (fun f : (Fin r₁ → ℚ) →ₗ[ℚ] (Fin r₁ → ℚ) ↦
        f (fun i' ↦ (z i' : ℚ))) hS_Q) i).symm
    have h2 : d₁_Q (fun i' ↦ (z i' : ℚ)) = ∑ j : Fin r₂, (d₁ z j : ℚ) • Pi.single j (1 : ℚ) := by
      ext j; simp [hd₁_Q_int z j, Finset.sum_apply, Pi.single_apply]
    have hz_Q : (z i : ℚ) = ∑ j : Fin r₂, (d₁ z j : ℚ) * S_Q (Pi.single j 1) i := by
      rw [h1, h2, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
    have h := congrArg ((↑) : ℚ → ℝ) hz_Q; push_cast at h; exact h
  calc ∑ i : Fin r₁, |(z i : ℝ)|
      ≤ ∑ i : Fin r₁, ∑ j : Fin r₂, |(d₁ z j : ℝ)| * |((S_Q (Pi.single j 1) i : ℚ) : ℝ)| :=
        Finset.sum_le_sum fun i _ ↦ (hz_R i ▸ Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
    _ = ∑ j : Fin r₂, |(d₁ z j : ℝ)| * ∑ i : Fin r₁, |((S_Q (Pi.single j 1) i : ℚ) : ℝ)| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ ≤ B_d * ∑ j : Fin r₂, |(d₁ z j : ℝ)| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm (|(d₁ z j : ℝ)|)]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
          (f := fun j' : Fin r₂ ↦ |((S_Q (Pi.single j' 1) i : ℚ) : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)

private lemma pullback_reverse_weight_bound {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Finite F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Finite F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_ker : IsCompact (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁)))
    (L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂)
    (c : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂)
    (d : (Fin r₁ → ℤ) × F₁ → (Fin r₂ → ℤ) × F₂) (C : ℝ) (hC_ge : 1 ≤ C)
    (hLift : ∀ p z a, q (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2)
    (hGrowth : ∀ p z a, elemWeight (L p + c (z, a)).1 (d (z, a)).1 ≤ C * elemWeight p.1 z) :
    ∃ C_rev : ℝ, 0 ≤ C_rev ∧ ∀ p z a,
      elemWeight p.1 z ≤ C_rev * elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by
  let _ : Fintype F₁ := Fintype.ofFinite F₁
  let _ : Fintype F₂ := Fintype.ofFinite F₂
  have h0_eq : toContElem (L 0 + c (0, 0)) (d (0, 0)).1 (d (0, 0)).2 = 0 := by
    rw [← hLift 0 0 0]; exact map_zero q
  have hc0 : (c (0, 0)).1 = 0 := by
    have h0' : (toContElem (L 0 + c (0, 0)) (d (0, 0)).1 (d (0, 0)).2).1 = 0 :=
      congrArg Prod.fst h0_eq
    simpa [toContElem_def] using h0'
  have hd0 : (d (0, 0)).1 = 0 := congrArg (fun p ↦ p.2.2.1) h0_eq
  have hL12 (θ : EuclideanSpace ℝ (Fin m₁)) : (L (0, θ)).1 = 0 := by
    let φ₁₂ : UnitAddTorus (Fin m₁) →ₜ+ EuclideanSpace ℝ (Fin n₂) :=
      { toFun := fun t ↦ (q (0, t, 0, 0)).1
        map_zero' := by change (q (0 : ElemLieModel n₁ m₁ r₁ F₁)).1 = 0; rw [map_zero]; rfl
        map_add' := fun t₁ t₂ ↦ by
          simpa using congrArg Prod.fst (q.map_add (0, t₁, 0, 0) (0, t₂, 0, 0))
        continuous_toFun := continuous_fst.comp (q.continuous.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))) }
    have h1 := DFunLike.congr_fun (hom_torus_to_euclidean_eq_zero φ₁₂)
      (fun i ↦ (θ i : UnitAddCircle))
    have h2 : (q (toContElem (0, θ) 0 0)).1 = (L (0, θ)).1 + (c (0, 0)).1 :=
      congrArg Prod.fst (hLift (0, θ) 0 0)
    change (q (toContElem (0, θ) 0 0)).1 = 0 at h1
    rw [h1, hc0, add_zero] at h2; exact h2.symm
  let L₁₁ : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₂)) (EuclideanSpace ℝ (Fin m₂))).comp
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin m₁))))
  have hL_fst (p : ContPart n₁ m₁) : (L p).1 = L₁₁ p.1 := by
    rcases p with ⟨x, θ⟩
    conv_lhs => rw [show (x, θ) = (x, 0) + (0, θ) by simp, map_add, Prod.fst_add, hL12 θ, add_zero]
    rfl
  let K₀ : Set (ElemLieModel n₂ m₂ r₂ F₂) :=
    ({0} : Set (EuclideanSpace ℝ (Fin n₂))) ×ˢ Set.univ ×ˢ
      ({0} : Set (Fin r₂ → ℤ)) ×ˢ (Set.univ : Set F₂)
  have hP₀_comp : IsCompact (q ⁻¹' K₀) :=
    exists_compact_preimage_of_compact_ker q hq_open hq_surj hq_ker
      (isCompact_singleton.prod (isCompact_univ.prod
        (isCompact_singleton.prod Set.finite_univ.isCompact)))
  have hL₁₁_inj : Function.Injective L₁₁ := by
    change Function.Injective L₁₁.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    obtain ⟨R, hR⟩ := (hP₀_comp.image continuous_fst).isBounded.subset_closedBall 0
    have hsub (k : ℕ) : (k : ℝ) * ‖x‖ ≤ R := by
      have hk_mem : (k • x, 0, 0, 0) ∈ q ⁻¹' K₀ := by
        change q (toContElem (k • x, 0) 0 0) ∈ K₀; rw [hLift (k • x, 0) 0 0]
        refine ⟨?_, trivial, hd0, trivial⟩; change (L (k • x, 0) + c (0, 0)).1 = 0
        rw [Prod.fst_add, hL_fst, hc0, add_zero, map_nsmul, show L₁₁ x = 0 from hx, nsmul_zero]
      have hball := hR ⟨(k • x, 0, 0, 0), hk_mem, rfl⟩; dsimp only at hball
      rw [Metric.mem_closedBall, dist_zero_right, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
        Real.norm_natCast] at hball
      exact hball
    refine norm_eq_zero.mp (by_contra fun hne ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖x‖)
    linarith [(div_lt_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne))).mp hk, hsub k]
  have hL₁₁_surj : Function.Surjective L₁₁ := fun y ↦ by
    have hyM : (y, 0, 0, 0) ∈
        ((contSubgroup n₁ m₁ r₁ F₁).map q.toAddMonoidHom : Set (ElemLieModel n₂ m₂ r₂ F₂)) := by
      rw [map_contSubgroup_eq q hq_open]; exact ⟨trivial, trivial, rfl, rfl⟩
    obtain ⟨⟨x, t, z₁, a₁⟩, ⟨_, _, hz₁, ha₁⟩, hq_eq⟩ := hyM
    simp only [Set.mem_singleton_iff] at hz₁ ha₁; subst hz₁ ha₁
    choose θ hθ using fun i : Fin m₁ ↦ QuotientAddGroup.mk_surjective (t i)
    have htc : toContElem (r := r₁) (F := F₁)
        (x, (EuclideanSpace.equiv (Fin m₁) ℝ).symm θ) 0 0 = (x, t, 0, 0) := by
      ext i <;> [rfl; exact hθ i; rfl; rfl]
    refine ⟨x, ?_⟩
    have hfst' : (q (toContElem (r := r₁) (F := F₁)
        (x, (EuclideanSpace.equiv (Fin m₁) ℝ).symm θ) 0 0)).1 = L₁₁ x := by
      rw [hLift _ 0 0, toContElem_def]; change (L _ + c (0, 0)).1 = L₁₁ x
      rw [Prod.fst_add, hL_fst, hc0, add_zero]
    rw [htc] at hfst'; change q (x, t, 0, 0) = (y, 0, 0, 0) at hq_eq
    exact hfst'.symm.trans (congrArg Prod.fst hq_eq)
  let L₁₁_equiv : EuclideanSpace ℝ (Fin n₁) ≃L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
    (LinearEquiv.ofBijective L₁₁.toLinearMap ⟨hL₁₁_inj, hL₁₁_surj⟩).toContinuousLinearEquiv
  let d₁ : (Fin r₁ → ℤ) →+ (Fin r₂ → ℤ) :=
    { toFun := fun z ↦ (q (0, 0, z, 0)).2.2.1
      map_zero' := by change (q (0 : ElemLieModel n₁ m₁ r₁ F₁)).2.2.1 = 0; rw [map_zero]; rfl
      map_add' := fun z₁ z₂ ↦ by
        simpa using congrArg (fun p ↦ p.2.2.1) (q.map_add (0, 0, z₁, 0) (0, 0, z₂, 0)) }
  have hd₁_eq (z : Fin r₁ → ℤ) : d₁ z = (d (z, 0)).1 := by
    change (q (toContElem 0 z 0)).2.2.1 = (d (z, 0)).1; rw [hLift 0 z 0]; rfl
  have hd_split (z : Fin r₁ → ℤ) (a : F₁) : (d (z, a)).1 = d₁ z + (d (0, a)).1 := by
    have hsplit : toContElem (0 : ContPart n₁ m₁) z a = (0, 0, z, 0) + (0, 0, 0, a) := by
      rw [toContElem_def]; ext i <;> simp
    have hq1 : (q (toContElem (0 : ContPart n₁ m₁) z a)).2.2.1 = (d (z, a)).1 := by
      rw [hLift 0 z a]; rfl
    have hq2 : (q (0, 0, 0, a)).2.2.1 = (d (0, a)).1 := by
      change (q (toContElem 0 0 a)).2.2.1 = (d (0, a)).1; rw [hLift 0 0 a]; rfl
    rw [← hq1, ← hq2, hsplit, map_add]; rfl
  have hd₁_inj : Function.Injective d₁ := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro z hz; rw [AddMonoidHom.mem_ker] at hz
    obtain ⟨x, hx⟩ := hL₁₁_surj (-(c (z, 0)).1)
    have hfin := (hP₀_comp.image (continuous_fst.comp
      (continuous_snd.comp continuous_snd))).finite_of_discrete
    let R : ℝ := ∑ y ∈ hfin.toFinset, ∑ i : Fin r₁, |(y i : ℝ)|
    have hbound (k : ℕ) : (k : ℝ) * ∑ i : Fin r₁, |(z i : ℝ)| ≤ R := by
      have hk_mem : k • (x, 0, z, 0) ∈ q ⁻¹' K₀ := by
        have h1 : q (x, 0, z, 0) ∈ K₀ := by
          change q (toContElem (x, 0) z 0) ∈ K₀; rw [hLift (x, 0) z 0]
          refine ⟨?_, trivial, ?_, trivial⟩
          · change (L (x, 0) + c (z, 0)).1 = 0; rw [Prod.fst_add, hL_fst, hx, neg_add_cancel]
          · change (d (z, 0)).1 = 0; rw [← hd₁_eq, hz]
        change q (k • (x, 0, z, 0)) ∈ K₀; rw [map_nsmul]
        exact ⟨by simpa using congrArg (k • ·) h1.1, trivial,
          by simpa using congrArg (k • ·) h1.2.2.1, trivial⟩
      have hsum_le := Finset.single_le_sum (f := fun y : Fin r₁ → ℤ ↦ ∑ i : Fin r₁, |(y i : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (hfin.mem_toFinset.mpr ⟨k • (x, 0, z, 0), hk_mem, rfl⟩)
      have hscale : ∑ i : Fin r₁, |((k • z) i : ℝ)| = (k : ℝ) * ∑ i : Fin r₁, |(z i : ℝ)| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul]
      exact hscale ▸ hsum_le
    have hsum0 : ∑ i : Fin r₁, |(z i : ℝ)| = 0 := by
      by_contra hne; obtain ⟨k, hk⟩ := exists_nat_gt (R / ∑ i : Fin r₁, |(z i : ℝ)|)
      linarith [(div_lt_iff₀ (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Ne.symm hne))).mp hk, hbound k]
    exact funext fun i ↦ by
      exact_mod_cast abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        hsum0 i (Finset.mem_univ i))
  obtain ⟨B_d, hB_d0, hz_d₁⟩ := lattice_inv_bound d₁ hd₁_inj
  let M_F : ℝ := ∑ a : F₁, ∑ j : Fin r₂, |((d (0, a)).1 j : ℝ)|
  have hz_bound (z : Fin r₁ → ℤ) (a : F₁) :
      ∑ i : Fin r₁, |(z i : ℝ)| ≤ B_d * (∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| + M_F) := by
    have hFa := Finset.single_le_sum (f := fun a' : F₁ ↦ ∑ j : Fin r₂, |((d (0, a')).1 j : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
    have hle : ∑ j : Fin r₂, |(d₁ z j : ℝ)| ≤
        ∑ j : Fin r₂, (|((d (z, a)).1 j : ℝ)| + |((d (0, a)).1 j : ℝ)|) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hdj : (d₁ z j : ℝ) = ((d (z, a)).1 j : ℝ) - ((d (0, a)).1 j : ℝ) := by
          have := congrFun (hd_split z a) j; simp only [Pi.add_apply] at this
          exact_mod_cast eq_sub_of_add_eq this.symm
        rw [hdj]; exact abs_sub _ _
    rw [Finset.sum_add_distrib] at hle
    exact (hz_d₁ z).trans (mul_le_mul_of_nonneg_left (by linarith) hB_d0)
  let N_inv := ‖(L₁₁_equiv.symm : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₁))‖
  have hc_bound (z : Fin r₁ → ℤ) (a : F₁) :
      ‖(c (z, a)).1‖ ≤ C * (1 + ∑ i : Fin r₁, |(z i : ℝ)|) := by
    have hg0 := hGrowth 0 z a; rw [show (L 0 + c (z, a)).1 = (c (z, a)).1 by simp] at hg0
    have hsn : 0 ≤ ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : ‖(c (z, a)).1‖ ≤ elemWeight (c (z, a)).1 (d (z, a)).1 := by
      change ‖(c (z, a)).1‖ ≤ 1 + ‖(c (z, a)).1‖ + _; linarith
    have h2 : elemWeight (0 : ContPart n₁ m₁).1 z = 1 + ∑ i : Fin r₁, |(z i : ℝ)| := by
      change 1 + ‖(0 : EuclideanSpace ℝ (Fin n₁))‖ + _ = _; simp
    exact h1.trans (hg0.trans_eq (by rw [h2]))
  let C_z := B_d * (1 + M_F) + 1
  refine ⟨max 1 (N_inv + (N_inv * C + 1) * C_z), le_trans zero_le_one (le_max_left _ _),
    fun p z a ↦ ?_⟩
  have hw_ge := one_le_elemWeight (L p + c (z, a)).1 (d (z, a)).1
  have hz_le : ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| ≤
      elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by
    change _ ≤ 1 + ‖(L p + c (z, a)).1‖ + _; linarith [norm_nonneg (L p + c (z, a)).1]
  have h1z : 1 + ∑ i : Fin r₁, |(z i : ℝ)| ≤ C_z * elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by
    have hM0 : 0 ≤ M_F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hw_z : ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| + M_F ≤
        (1 + M_F) * elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by nlinarith
    have hz1 := (hz_bound z a).trans (mul_le_mul_of_nonneg_left hw_z hB_d0)
    dsimp only [C_z]; linarith
  have hx_le : ‖p.1‖ ≤ N_inv * (‖(L p + c (z, a)).1‖ + ‖(c (z, a)).1‖) := by
    have hlin : p.1 = L₁₁_equiv.symm ((L p + c (z, a)).1 - (c (z, a)).1) := by
      rw [Prod.fst_add, hL_fst, add_sub_cancel_right]; exact (L₁₁_equiv.symm_apply_apply p.1).symm
    calc ‖p.1‖ ≤ N_inv * ‖(L p + c (z, a)).1 - (c (z, a)).1‖ := by
          rw [hlin]; exact (L₁₁_equiv.symm :
            EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₁)).le_opNorm _
      _ ≤ N_inv * (‖(L p + c (z, a)).1‖ + ‖(c (z, a)).1‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hnorm_le : ‖(L p + c (z, a)).1‖ ≤ elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by
    have hsn : 0 ≤ ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    change ‖(L p + c (z, a)).1‖ ≤ 1 + ‖(L p + c (z, a)).1‖ + _; linarith
  have hcz : N_inv * ‖(c (z, a)).1‖ ≤
      (N_inv * C) * (C_z * elemWeight (L p + c (z, a)).1 (d (z, a)).1) :=
    (mul_le_mul_of_nonneg_left (hc_bound z a) (norm_nonneg _)).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1z (mul_nonneg (norm_nonneg _) (le_trans zero_le_one hC_ge))
  have htot : elemWeight p.1 z ≤
      (N_inv + (N_inv * C + 1) * C_z) * elemWeight (L p + c (z, a)).1 (d (z, a)).1 := by
    change 1 + ‖p.1‖ + ∑ i : Fin r₁, |(z i : ℝ)| ≤ _
    have hnx := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg (L₁₁_equiv.symm :
      EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₁)))
    linarith [mul_add N_inv ‖(L p + c (z, a)).1‖ ‖(c (z, a)).1‖]
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (elemWeight_nonneg _ _))

/-- Precomposition by a continuous, open, surjective additive homomorphism with compact kernel
defines a continuous `ℂ`-linear pullback map on `ElemLieSchwartz` spaces. -/
def elemSchwartzPullbackCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_ker : IsCompact (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁))) :
    ElemLieSchwartz n₂ m₂ r₂ F₂ →L[ℂ] ElemLieSchwartz n₁ m₁ r₁ F₁ :=
  let hAff := elemAbelianModel_hom_affine_lift q
  let L := hAff.choose; let c := hAff.choose_spec.choose
  let d := hAff.choose_spec.choose_spec.choose
  let C := hAff.choose_spec.choose_spec.choose_spec.choose
  let ⟨hC_ge, hLift, hGrowth⟩ := hAff.choose_spec.choose_spec.choose_spec.choose_spec
  let hRev := pullback_reverse_weight_bound q hq_open hq_surj hq_ker L c d C hC_ge hLift hGrowth
  ElemLieSchwartz.mkCLM (fun ψ x ↦ ψ (q x)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun ψ z a ↦ by
      have heq : (fun p : ContPart n₁ m₁ ↦ ψ (q (toContElem p z a))) =
          (ψ.lift (d (z, a)).1 (d (z, a)).2) ∘ fun p ↦ L p + c (z, a) :=
        funext fun p ↦ by rw [hLift]; rfl
      rw [heq]; exact (ψ.smooth_lift _ _).comp (L.contDiff.add contDiff_const))
    fun ⟨k, p⟩ ↦ ⟨{(k, p)}, hRev.choose ^ k * ‖L‖ ^ p,
      mul_nonneg (pow_nonneg hRev.choose_spec.1 k) (pow_nonneg (norm_nonneg L) p),
      fun ψ x θ z a ↦ seminorm_comp_affine_le (F₂ := F₂)
        L (c (z, a)) (d (z, a)).1 (d (z, a)).2 ψ (funext fun w ↦ by rw [hLift]; rfl)
        hRev.choose_spec.1 (hRev.choose_spec.2 (x, θ) z a)⟩

@[simp]
theorem elemSchwartzPullbackCLM_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (hq_ker : IsCompact (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁)))
    (ψ : ElemLieSchwartz n₂ m₂ r₂ F₂) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    elemSchwartzPullbackCLM q hq_open hq_surj hq_ker ψ x = ψ (q x) := by
  dsimp only [elemSchwartzPullbackCLM]; exact ElemLieSchwartz.mkCLM_apply _ _ _ _ _ ψ x

private lemma extendByZero_affine_invertible {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (ι : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hι_open : IsOpenMap ι) (hι_inj : Function.Injective ι)
    (L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂)
    (c : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂)
    (d : (Fin r₁ → ℤ) × F₁ → (Fin r₂ → ℤ) × F₂)
    (hLift : ∀ p z a,
      ι (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2) :
    Function.Injective d ∧ Function.Bijective L := by
  have hc0_elem : toContElem (c (0, 0)) (d (0, 0)).1 (d (0, 0)).2 = 0 := by
    have h0 := (hLift 0 0 0).symm.trans (map_zero ι); simpa only [map_zero, zero_add] using h0
  let U₁ := contSubgroup n₁ m₁ r₁ F₁; let C₂ := contSubgroup n₂ m₂ r₂ F₂
  have hM_eq_C₂ : ((U₁.map ι.toAddMonoidHom : AddSubgroup _) : Set (ElemLieModel n₂ m₂ r₂ F₂)) =
      (C₂ : Set _) := map_contSubgroup_eq ι hι_open
  have hd_inj : Function.Injective d := fun ⟨z₁, a₁⟩ ⟨z₂, a₂⟩ hd_eq ↦ by
    have hdiff : ι (0, 0, z₁ - z₂, a₁ - a₂) ∈ (C₂ : Set _) := by
      have heq1 : ((0, 0, z₁ - z₂, a₁ - a₂) : ElemLieModel n₁ m₁ r₁ F₁) =
          toContElem 0 z₁ a₁ - toContElem 0 z₂ a₂ := by
        rw [toContElem_def, toContElem_def]; ext i <;> simp
      rw [heq1, map_sub, hLift 0 z₁ a₁, hLift 0 z₂ a₂, hd_eq]
      exact ⟨trivial, trivial, sub_self _, sub_self _⟩
    rw [← hM_eq_C₂] at hdiff; obtain ⟨u, huU, hu_eq⟩ := hdiff
    have hz_u : u.2.2.1 = 0 := huU.2.2.1
    have ha_u : u.2.2.2 = 0 := huU.2.2.2
    have hzu' : ((0 : Fin r₁ → ℤ), (0 : F₁)) = (z₁ - z₂, a₁ - a₂) :=
      (Prod.ext hz_u ha_u).symm.trans
        (congrArg (fun p : ElemLieModel n₁ m₁ r₁ F₁ ↦ p.2.2) (hι_inj hu_eq))
    exact Prod.ext (funext fun i ↦ sub_eq_zero.mp (congrFun (congrArg Prod.fst hzu'.symm) i))
      (sub_eq_zero.mp (congrArg Prod.snd hzu'.symm))
  have hL_inj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp; rw [LinearMap.mem_ker] at hp
    refine toContElem_eq_zero_of_forall_smul (r := r₁) (F := F₁) fun t ↦ hι_inj ?_
    rw [map_zero, hLift (t • p) 0 0, map_smul, show L p = 0 from hp, smul_zero, zero_add]
    exact hc0_elem
  let e₁ := contSubgroupEquiv n₁ m₁ r₁ F₁; let e₂ := contSubgroupEquiv n₂ m₂ r₂ F₂
  let ι₀_fun : U₁ → C₂ := fun u ↦ ⟨ι u.1, SetLike.mem_coe.mp (hM_eq_C₂ ▸
    (SetLike.mem_coe.mpr (AddSubgroup.mem_map_of_mem _ u.2) :
      ι u.1 ∈ (U₁.map ι.toAddMonoidHom : Set _)))⟩
  have hι₀_bij : Function.Bijective ι₀_fun :=
    ⟨fun _ _ h ↦ Subtype.ext (hι_inj (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨u, hu, h⟩ := (hM_eq_C₂.symm ▸ hy : y ∈ (U₁.map ι.toAddMonoidHom : Set _))
      exact ⟨⟨u, hu⟩, Subtype.ext h⟩⟩
  have hι₀_open : IsOpenMap ι₀_fun := fun s hs ↦ by
    have himg : ι₀_fun '' s = (Subtype.val : C₂ → _) ⁻¹' (ι '' ((Subtype.val : U₁ → _) '' s)) := by
      ext ⟨y, _⟩; exact ⟨by rintro ⟨u, hu, h⟩; exact ⟨u.1, ⟨u, hu, rfl⟩, congrArg Subtype.val h⟩,
        by rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, Subtype.ext h⟩⟩
    rw [himg]
    exact (hι_open _ ((isOpen_contSubgroup _ _ _ _).isOpenMap_subtype_val s hs)).preimage
      continuous_subtype_val
  let ι₀_homeo : U₁ ≃ₜ C₂ := (IsHomeomorph.mk
    ((ι.continuous.comp continuous_subtype_val).subtype_mk _) hι₀_open hι₀_bij).homeomorph ι₀_fun
  let ψ : ElemLieModel n₂ m₂ 0 Unit →ₜ+ ElemLieModel n₁ m₁ 0 Unit :=
    { toFun := fun y ↦ e₁.symm (ι₀_homeo.symm (e₂ y))
      map_zero' := by
        have h0 : ι₀_homeo (0 : U₁) = 0 := Subtype.ext (map_zero ι)
        rw [map_zero, ← h0, ι₀_homeo.symm_apply_apply, map_zero]
      map_add' := fun y₁ y₂ ↦ by
        apply e₁.injective; rw [map_add e₁, e₁.apply_symm_apply, e₁.apply_symm_apply]
        apply ι₀_homeo.injective
        have h_add (a b : U₁) : ι₀_homeo (a + b) = ι₀_homeo a + ι₀_homeo b :=
          Subtype.ext (ι.map_add a.1 b.1)
        rw [e₁.apply_symm_apply, ι₀_homeo.apply_symm_apply, map_add e₂, h_add,
          ι₀_homeo.apply_symm_apply, ι₀_homeo.apply_symm_apply]
      continuous_toFun := e₁.symm.continuous.comp (ι₀_homeo.symm.continuous.comp e₂.continuous) }
  let hAff' := elemAbelianModel_hom_affine_lift ψ
  let L' := hAff'.choose; let c' := hAff'.choose_spec.choose
  let d' := hAff'.choose_spec.choose_spec.choose
  let hLift' := hAff'.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hc'0 : toContElem (c' (0, ())) (0 : Fin r₁ → ℤ) (0 : F₁) = 0 := by
    have h0 := hLift' 0 0 ()
    change ψ 0 = toContElem (L' 0 + c' (0, ())) (d' (0, ())).1 (d' (0, ())).2 at h0
    rw [map_zero ψ, map_zero, zero_add, toContElem_def] at h0
    have he_fst : (c' (0, ())).1 = 0 := congrArg Prod.fst h0.symm
    have he_tor : ∀ i, ((c' (0, ())).2 i : UnitAddCircle) = 0 :=
      congrFun (congrArg (fun p : ElemLieModel n₁ m₁ 0 Unit ↦ p.2.1) h0.symm)
    rw [toContElem_def]; ext i <;> [exact congrFun (congrArg (·.ofLp) he_fst) i; exact he_tor i;
      rfl; rfl]
  have hc'1 (u : (Fin 0 → ℤ) × Unit) : (c' u).1 = 0 := by
    rw [Subsingleton.elim u (0, ())]; exact congrArg Prod.fst hc'0
  have hc'2 (u : (Fin 0 → ℤ) × Unit) (i : Fin m₁) : ((c' u).2 i : UnitAddCircle) = 0 := by
    rw [Subsingleton.elim u (0, ())]; exact congrFun (congrArg (fun p ↦ p.2.1) hc'0) i
  have hL_rightInv : Function.RightInverse L' L := fun p₂ ↦ by
    have hsub : L (L' p₂) - p₂ = 0 := toContElem_eq_zero_of_forall_smul (r := r₂) (F := F₂)
      fun t ↦ by
        have hback : (ι₀_homeo (e₁ (ψ (toContElem (t • p₂) 0 ())))).1 =
            toContElem (t • p₂) 0 0 := by
          have hi : ι₀_homeo (e₁ (ψ (toContElem (t • p₂) 0 ()))) =
              e₂ (toContElem (t • p₂) 0 ()) := by
            change ι₀_homeo (e₁ (e₁.symm (ι₀_homeo.symm (e₂ (toContElem (t • p₂) 0 ()))))) = _
            rw [e₁.apply_symm_apply, ι₀_homeo.apply_symm_apply]
          rw [hi]; rfl
        have hleft : (ι₀_homeo (e₁ (ψ (toContElem (t • p₂) 0 ())))).1 =
            toContElem (t • L (L' p₂)) 0 0 := by
          rw [hLift' (t • p₂) 0 ()]
          have he1 : (e₁ (toContElem (L' (t • p₂) + c' (0, ()))
              (d' (0, ())).1 (d' (0, ())).2)).1 = toContElem (t • L' p₂) 0 0 := by
            rw [toContElem_def, toContElem_def, map_smul]
            change ((t • L' p₂ + c' (0, ())).1,
              fun i ↦ ((t • L' p₂ + c' (0, ())).2 i : UnitAddCircle), 0, 0) =
              (t • (L' p₂).1, fun i ↦ ((t • (L' p₂).2) i : UnitAddCircle), 0, 0)
            ext i <;> [simp [hc'1 _]; simp [QuotientAddGroup.mk_add, hc'2 _ i]; rfl; rfl]
          change ι (e₁ _).1 = _; rw [he1, hLift (t • L' p₂) 0 0, map_smul]
          have hc01 : (c (0, 0)).1 = 0 := congrArg Prod.fst hc0_elem
          have hc02 : ∀ i, ((c (0, 0)).2 i : UnitAddCircle) = 0 :=
            congrFun (congrArg (fun p ↦ p.2.1) hc0_elem)
          rw [toContElem_def, toContElem_def]; ext i <;> [simp [hc01];
            simp [QuotientAddGroup.mk_add, hc02 i];
            exact congrFun (congrArg (fun p ↦ p.2.2.1) hc0_elem) i;
            exact congrArg (fun p ↦ p.2.2.2) hc0_elem]
        have heq : toContElem (t • (L (L' p₂) - p₂)) (0 : Fin r₂ → ℤ) (0 : F₂) =
            toContElem (t • L (L' p₂)) 0 0 - toContElem (t • p₂) 0 0 := by
          rw [smul_sub, toContElem_def, toContElem_def, toContElem_def]
          ext i <;> simp [QuotientAddGroup.mk_sub]
        rw [heq, ← hleft, hback, sub_self]
    exact sub_eq_zero.mp hsub
  exact ⟨hd_inj, hL_inj, hL_rightInv.surjective⟩

/-- Extension by zero along a continuous, open, injective additive homomorphism defines a
continuous `ℂ`-linear map on `ElemLieSchwartz` spaces. -/
def elemSchwartzExtendByZeroCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (ι : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hι_open : IsOpenMap ι) (hι_inj : Function.Injective ι) :
    ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
  let hAff := elemAbelianModel_hom_affine_lift ι
  let L := hAff.choose; let c := hAff.choose_spec.choose
  let d := hAff.choose_spec.choose_spec.choose
  let C := hAff.choose_spec.choose_spec.choose_spec.choose
  let ⟨hC_ge, hLift, hGrowth⟩ := hAff.choose_spec.choose_spec.choose_spec.choose_spec
  let hInv := extendByZero_affine_invertible ι hι_open hι_inj L c d hLift
  let L_equiv : ContPart n₁ m₁ ≃L[ℝ] ContPart n₂ m₂ :=
    (LinearEquiv.ofBijective L.toLinearMap hInv.2).toContinuousLinearEquiv
  let extFun : ElemLieSchwartz n₁ m₁ r₁ F₁ → ElemLieModel n₂ m₂ r₂ F₂ → ℂ := fun ϕ y ↦
    let _ := Classical.propDecidable (y ∈ Set.range ι)
    if y ∈ Set.range ι then ϕ (Function.invFun ι y) else 0
  have hext_out (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (z₂ : Fin r₂ → ℤ) (a₂ : F₂)
      (hnot : (z₂, a₂) ∉ Set.range d) :
      (fun p₂ : ContPart n₂ m₂ ↦ extFun ϕ (toContElem p₂ z₂ a₂)) = 0 := funext fun p₂ ↦ by
    have hnot_range : toContElem p₂ z₂ a₂ ∉ Set.range ι := by
      rintro ⟨x, hx⟩
      choose θ₁ hθ₁ using fun i : Fin m₁ ↦ QuotientAddGroup.mk_surjective (x.2.1 i)
      have hx_eq :
          toContElem (x.1, (EuclideanSpace.equiv (Fin m₁) ℝ).symm θ₁) x.2.2.1 x.2.2.2 = x := by
        ext i <;> [rfl; exact hθ₁ i; rfl; rfl]
      rw [← hx_eq, hLift _ x.2.2.1 x.2.2.2] at hx
      exact hnot ⟨(x.2.2.1, x.2.2.2), congrArg (fun q ↦ q.2.2) hx⟩
    dsimp only [extFun]; split_ifs; rfl
  have hext_in (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (z₁ : Fin r₁ → ℤ) (a₁ : F₁) (p₂ : ContPart n₂ m₂) :
      extFun ϕ (toContElem p₂ (d (z₁, a₁)).1 (d (z₁, a₁)).2) =
        ϕ.lift z₁ a₁ (L_equiv.symm (p₂ - c (z₁, a₁))) := by
    let p₁ : ContPart n₁ m₁ := L_equiv.symm (p₂ - c (z₁, a₁))
    have hι_eq : ι (toContElem p₁ z₁ a₁) = toContElem p₂ (d (z₁, a₁)).1 (d (z₁, a₁)).2 := by
      rw [hLift p₁ z₁ a₁]
      have hLp : L p₁ + c (z₁, a₁) = p₂ := by
        change L_equiv p₁ + c (z₁, a₁) = p₂; rw [L_equiv.apply_symm_apply, sub_add_cancel]
      rw [hLp]
    have hmem : toContElem p₂ (d (z₁, a₁)).1 (d (z₁, a₁)).2 ∈ Set.range ι := ⟨_, hι_eq⟩
    dsimp only [extFun]; split_ifs
    rw [show Function.invFun ι _ = toContElem p₁ z₁ a₁ from
      hι_inj ((Function.invFun_eq hmem).trans hι_eq.symm)]; rfl
  ElemLieSchwartz.mkCLM extFun
    (fun _ _ _ ↦ by dsimp only [extFun]; split_ifs <;> simp)
    (fun _ _ _ ↦ by dsimp only [extFun]; split_ifs <;> simp)
    (fun ϕ z₂ a₂ ↦ by
      by_cases hmem : (z₂, a₂) ∈ Set.range d
      · obtain ⟨⟨z₁, a₁⟩, hdz⟩ := hmem
        have hfun : (fun p₂ : ContPart n₂ m₂ ↦ extFun ϕ (toContElem p₂ z₂ a₂)) =
            (ϕ.lift z₁ a₁) ∘ (fun p₂ : ContPart n₂ m₂ ↦ L_equiv.symm (p₂ - c (z₁, a₁))) :=
          funext fun p₂ ↦ by
            rw [show z₂ = (d (z₁, a₁)).1 from congrArg Prod.fst hdz.symm,
              show a₂ = (d (z₁, a₁)).2 from congrArg Prod.snd hdz.symm]
            exact hext_in ϕ z₁ a₁ p₂
        rw [hfun]; exact (ϕ.smooth_lift z₁ a₁).comp
          (L_equiv.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
      · rw [hext_out ϕ z₂ a₂ hmem]; exact contDiff_const)
    fun ⟨k, p⟩ ↦ by
      have hC0 : 0 ≤ C := le_trans zero_le_one hC_ge
      refine ⟨{(k, p)}, C ^ k * ‖(L_equiv.symm : ContPart n₂ m₂ →L[ℝ] ContPart n₁ m₁)‖ ^ p,
        by positivity, fun ϕ x₂ θ₂ z₂ a₂ ↦ ?_⟩
      by_cases hmem : (z₂, a₂) ∈ Set.range d
      · obtain ⟨⟨z₁, a₁⟩, hdz⟩ := hmem
        have hz2 : z₂ = (d (z₁, a₁)).1 := congrArg Prod.fst hdz.symm
        have ha2 : a₂ = (d (z₁, a₁)).2 := congrArg Prod.snd hdz.symm
        let p₁ : ContPart n₁ m₁ := L_equiv.symm ((x₂, θ₂) - c (z₁, a₁))
        have hw : elemWeight x₂ z₂ ≤ C * elemWeight p₁.1 z₁ := by
          have hgr := hGrowth p₁ z₁ a₁
          have hx2_eq : (L p₁ + c (z₁, a₁)).1 = x₂ := by
            change (L_equiv p₁ + c (z₁, a₁)).1 = x₂; rw [L_equiv.apply_symm_apply, sub_add_cancel]
          rwa [hx2_eq, ← hz2] at hgr
        refine seminorm_comp_affine_le (r₁ := r₂) (r₂ := r₁) (F₂ := F₁)
          (L_equiv.symm : ContPart n₂ m₂ →L[ℝ] ContPart n₁ m₁)
          (-L_equiv.symm (c (z₁, a₁))) z₁ a₁ ϕ ?_ hC0 (by
            simpa [p₁, map_sub, sub_eq_add_neg] using hw)
        funext p₂; rw [hz2, ha2, hext_in ϕ z₁ a₁ p₂]; simp [sub_eq_add_neg]
      · rw [hext_out ϕ z₂ a₂ hmem]
        change elemWeight x₂ z₂ ^ k *
          ‖iteratedFDeriv ℝ p (fun _ : ContPart n₂ m₂ ↦ (0 : ℂ)) (x₂, θ₂)‖ ≤ _
        rw [iteratedFDeriv_zero_const, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (apply_nonneg _ _)

@[simp]
theorem elemSchwartzExtendByZeroCLM_apply_map {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (ι : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hι_open : IsOpenMap ι) (hι_inj : Function.Injective ι)
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    elemSchwartzExtendByZeroCLM ι hι_open hι_inj ϕ (ι x) = ϕ x := by
  dsimp only [elemSchwartzExtendByZeroCLM]; rw [ElemLieSchwartz.mkCLM_apply]
  have hmem : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [ite_eq_left hmem]; congr 1; exact hι_inj (Function.invFun_eq hmem)

@[simp]
theorem elemSchwartzExtendByZeroCLM_apply_not_mem {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (ι : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hι_open : IsOpenMap ι) (hι_inj : Function.Injective ι)
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) {y : ElemLieModel n₂ m₂ r₂ F₂}
    (hy : y ∉ Set.range ι) :
    elemSchwartzExtendByZeroCLM ι hι_open hι_inj ϕ y = 0 := by
  dsimp only [elemSchwartzExtendByZeroCLM]; rw [ElemLieSchwartz.mkCLM_apply, ite_eq_right hy]

end ElemFunOps

end SchwartzBruhat
