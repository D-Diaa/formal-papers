/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemModel

import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Pontryagin.Torus

/-!
# Homomorphism Lifting and Isomorphism Invariance of `ElemLieSchwartz`

Every continuous additive homomorphism between elementary abelian Lie models
$\mathbb{R}^n \times \mathbb{T}^m \times \mathbb{Z}^r \times F$ admits an affine-linear lift
on the covering spaces $\mathbb{R}^n \times \mathbb{R}^m$ with linear weight growth
(`elemAbelianModel_hom_affine_lift`). Consequently, every topological group isomorphism induces a
continuous linear equivalence between Schwartz spaces (`elemSchwartzCongrCLE`), proving that the
Schwartz space of an elementary abelian Lie group is canonically independent of its coordinate
model.

## Main declarations

- `SchwartzBruhat.existsUnique_linear_lift_addCircle`
- `SchwartzBruhat.hom_torus_to_euclidean_eq_zero`
- `SchwartzBruhat.exists_linear_lift_torus_to_torus`
- `SchwartzBruhat.elemAbelianModel_hom_affine_lift`
- `SchwartzBruhat.elemSchwartzCompCLM`, `SchwartzBruhat.elemSchwartzCongrCLE`
-/

@[expose] public section

noncomputable section

open Filter Set Topology Complex
open scoped BigOperators ContDiff Real

namespace SchwartzBruhat

/-- Every continuous additive homomorphism from a real normed space into `UnitAddCircle` lifts
uniquely to a continuous `ℝ`-linear functional. -/
theorem existsUnique_linear_lift_addCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →ₜ+ UnitAddCircle) :
    ∃! L : E →L[ℝ] ℝ, ∀ x : E, φ x = (L x : UnitAddCircle) := by
  have hopen : IsOpen (AddCircle.equivIco (1 : ℝ) (-1 / 2) ⁻¹'
      {y : Ico (-1 / 2 : ℝ) (-1 / 2 + 1) | |(y : ℝ)| < 1 / 4}) := by
    have hsub : AddCircle.equivIco (1 : ℝ) (-1 / 2) ⁻¹'
        {y : Ico (-1 / 2 : ℝ) (-1 / 2 + 1) | |(y : ℝ)| < 1 / 4} =
        ((↑) : ℝ → UnitAddCircle) '' Ioo (-(1 / 4 : ℝ)) (1 / 4) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]
      constructor
      · intro hu
        refine ⟨(AddCircle.equivIco (1 : ℝ) (-1 / 2) u : ℝ), abs_lt.1 hu, ?_⟩
        exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2) (y := u)
      · rintro ⟨t, ht, rfl⟩
        have hmem : t ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have heq : (AddCircle.equivIco (1 : ℝ) (-1 / 2) (t : UnitAddCircle) : ℝ) = t :=
          congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
        rw [heq]; exact abs_lt.2 ht
    rw [hsub]; exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h0mem : φ 0 ∈ AddCircle.equivIco (1 : ℝ) (-1 / 2) ⁻¹'
      {y : Ico (-1 / 2 : ℝ) (-1 / 2 + 1) | |(y : ℝ)| < 1 / 4} := by
    have h0 : (AddCircle.equivIco (1 : ℝ) (-1 / 2) (0 : UnitAddCircle) : ℝ) = 0 := by
      have hmem : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by norm_num, by norm_num⟩
      simpa using congrArg Subtype.val
        (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
    simp [map_zero, h0]
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 (hopen.preimage φ.continuous) 0 h0mem
  let g : E → ℝ := fun x ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (φ x) : ℝ)
  have hg_lt : ∀ x : E, ‖x‖ < δ → |g x| < 1 / 4 := fun x hx ↦
    hδ (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hg_coe : ∀ x : E, (g x : UnitAddCircle) = φ x := fun x ↦
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2) (y := φ x)
  have hg_add : ∀ x y : E, ‖x‖ < δ → ‖y‖ < δ → ‖x + y‖ < δ → g (x + y) = g x + g y := by
    intro x y hx hy hxy
    have hmem : g x + g y ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      constructor <;> linarith [abs_lt.1 (hg_lt x hx), abs_lt.1 (hg_lt y hy)]
    have hcoe : ((g x + g y : ℝ) : UnitAddCircle) = φ (x + y) := by
      rw [QuotientAddGroup.mk_add, hg_coe, hg_coe, map_add]
    have h := congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
    simpa [g, hcoe] using h
  have hg_pow : ∀ (k : ℕ) (x : E), ‖x‖ < δ → g x = (2 : ℝ) ^ k * g (((2 : ℝ) ^ k)⁻¹ • x) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have hh : ‖(2 : ℝ)⁻¹ • x‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg x]
      have hsum : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x = x := by rw [← add_smul]; norm_num
      have h1 : g x = 2 * g ((2 : ℝ)⁻¹ • x) := by
        have := hg_add ((2 : ℝ)⁻¹ • x) ((2 : ℝ)⁻¹ • x) hh hh (by rwa [hsum])
        rw [hsum] at this; linarith
      rw [h1, ih _ hh, smul_smul, ← mul_assoc, pow_succ', mul_inv]; ring_nf
  have hex_k : ∀ x : E, ∃ k : ℕ, ‖((2 : ℝ) ^ k)⁻¹ • x‖ < δ := fun x ↦ by
    have ht : Tendsto (fun k : ℕ ↦ ‖((2 : ℝ) ^ k)⁻¹ • x‖) atTop (𝓝 0) := by
      have : (fun k : ℕ ↦ ‖((2 : ℝ) ^ k)⁻¹ • x‖) = fun k ↦ ((2 : ℝ) ^ k)⁻¹ * ‖x‖ := by
        funext k; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [this, ← zero_mul ‖x‖]
      exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul_const _
    exact (ht.eventually (gt_mem_nhds hδpos)).exists
  let Lfun : E → ℝ := fun x ↦ (2 : ℝ) ^ (hex_k x).choose * g (((2 : ℝ) ^ (hex_k x).choose)⁻¹ • x)
  have hLfun_eq : ∀ (x : E) (k : ℕ), ‖((2 : ℝ) ^ k)⁻¹ • x‖ < δ →
      Lfun x = (2 : ℝ) ^ k * g (((2 : ℝ) ^ k)⁻¹ • x) := by
    intro x k hk
    set k₀ := (hex_k x).choose
    have hk₀ : ‖((2 : ℝ) ^ k₀)⁻¹ • x‖ < δ := (hex_k x).choose_spec
    change (2 : ℝ) ^ k₀ * g (((2 : ℝ) ^ k₀)⁻¹ • x) = (2 : ℝ) ^ k * g (((2 : ℝ) ^ k)⁻¹ • x)
    rcases le_total k₀ k with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [hg_pow d (((2 : ℝ) ^ k₀)⁻¹ • x) hk₀, smul_smul, ← mul_assoc, pow_add, mul_inv]; ring_nf
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, hg_pow d (((2 : ℝ) ^ k)⁻¹ • x) hk, smul_smul, ← mul_assoc, pow_add, mul_inv]; ring_nf
  have hLfun_ball : ∀ x : E, ‖x‖ < δ → Lfun x = g x := fun x hx ↦ by
    simpa using hLfun_eq x 0 (by simpa using hx)
  let Lhom : E →+ ℝ :=
    { toFun := Lfun
      map_zero' := by
        rw [hLfun_ball 0 (by simpa using hδpos)]
        have hmem : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by norm_num, by norm_num⟩
        simpa [g] using congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
      map_add' := fun x y ↦ by
        obtain ⟨k₁, hk₁⟩ := hex_k x
        obtain ⟨k₂, hk₂⟩ := hex_k y
        obtain ⟨k₃, hk₃⟩ := hex_k (x + y)
        let k : ℕ := max (max k₁ k₂) k₃
        have hshrink : ∀ (v : E) {a b : ℕ}, a ≤ b → ‖((2 : ℝ) ^ a)⁻¹ • v‖ < δ →
            ‖((2 : ℝ) ^ b)⁻¹ • v‖ < δ := fun v a b hab hv ↦ by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hv ⊢
          calc ((2 : ℝ) ^ b)⁻¹ * ‖v‖ ≤ ((2 : ℝ) ^ a)⁻¹ * ‖v‖ := by gcongr; norm_num
            _ < δ := hv
        have hx' : ‖((2 : ℝ) ^ k)⁻¹ • x‖ < δ :=
          hshrink x (le_trans (le_max_left k₁ k₂) (le_max_left (max k₁ k₂) k₃)) hk₁
        have hy' : ‖((2 : ℝ) ^ k)⁻¹ • y‖ < δ :=
          hshrink y (le_trans (le_max_right k₁ k₂) (le_max_left (max k₁ k₂) k₃)) hk₂
        have hxy' : ‖((2 : ℝ) ^ k)⁻¹ • (x + y)‖ < δ :=
          hshrink (x + y) (le_max_right (max k₁ k₂) k₃) hk₃
        rw [hLfun_eq x k hx', hLfun_eq y k hy', hLfun_eq (x + y) k hxy', smul_add,
          hg_add _ _ hx' hy' (by rwa [← smul_add]), mul_add] }
  have hLcont : Continuous Lhom := by
    refine continuous_of_continuousAt_zero Lhom ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε' : 0 < min (1 / 4) ε := lt_min (by norm_num) hε
    have hopenε : IsOpen (((↑) : ℝ → UnitAddCircle) '' Ioo (-min (1 / 4) ε) (min (1 / 4) ε)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have h0ε : φ 0 ∈ ((↑) : ℝ → UnitAddCircle) '' Ioo (-min (1 / 4) ε) (min (1 / 4) ε) :=
      ⟨0, ⟨by linarith, hε'⟩, by simp⟩
    obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.isOpen_iff.1 (hopenε.preimage φ.continuous) 0 h0ε
    refine ⟨min δ δ', lt_min hδpos hδ'pos, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx
    have hxδ : ‖x‖ < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hxδ' : ‖x‖ < δ' := lt_of_lt_of_le hx (min_le_right _ _)
    obtain ⟨t, ht, htx⟩ := hδ' (by simpa [Metric.mem_ball, dist_zero_right] using hxδ')
    have hmem : t ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      have hm : min (1 / 4 : ℝ) ε ≤ 1 / 4 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hgt : g x = t := by
      dsimp [g]; rw [show φ x = (t : UnitAddCircle) from htx.symm]
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
    rw [map_zero, dist_zero_right, Real.norm_eq_abs]
    change |Lfun x| < ε
    rw [hLfun_ball x hxδ, hgt]
    exact (abs_lt.2 ht).trans_le (min_le_right _ _)
  let L : E →L[ℝ] ℝ := Lhom.toRealLinearMap hLcont
  have hLspec : ∀ x : E, φ x = (L x : UnitAddCircle) := fun x ↦ by
    obtain ⟨k, hk⟩ := hex_k x
    have hLx : L x = (2 : ℝ) ^ k * g (((2 : ℝ) ^ k)⁻¹ • x) := hLfun_eq x k hk
    have hmul : (2 ^ k : ℕ) • (((2 : ℝ) ^ k)⁻¹ • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; push_cast
      rw [mul_inv_cancel₀ (by positivity), one_smul]
    calc φ x = φ ((2 ^ k : ℕ) • (((2 : ℝ) ^ k)⁻¹ • x)) := by rw [hmul]
      _ = (2 ^ k : ℕ) • (g (((2 : ℝ) ^ k)⁻¹ • x) : UnitAddCircle) := by rw [map_nsmul, hg_coe]
      _ = (((2 ^ k : ℕ) • g (((2 : ℝ) ^ k)⁻¹ • x) : ℝ) : UnitAddCircle) := by
          rw [← QuotientAddGroup.mk_nsmul]
      _ = (L x : UnitAddCircle) := by rw [hLx, nsmul_eq_mul]; push_cast; rfl
  refine ⟨L, hLspec, fun L' hL' ↦ ?_⟩
  ext x; by_contra hne
  have hsub : L' x - L x ≠ 0 := sub_ne_zero.2 hne
  set t : ℝ := (2 * (L' x - L x))⁻¹
  have heq : (L' (t • x) : UnitAddCircle) = (L (t • x) : UnitAddCircle) :=
    (hL' (t • x)).symm.trans (hLspec (t • x))
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hval : -(L' (t • x)) + L (t • x) = -(1 / 2 : ℝ) := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [t]; field_simp [hsub]; ring
  rw [hval] at hm
  have h2 : (2 * m : ℤ) = -1 := by
    have hm' : (m : ℝ) = -(1 / 2 : ℝ) := by simpa using hm
    have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Every continuous additive homomorphism from `UnitAddTorus (Fin m)` into `ℝ^n` is zero. -/
theorem hom_torus_to_euclidean_eq_zero {m n : ℕ}
    (φ : UnitAddTorus (Fin m) →ₜ+ EuclideanSpace ℝ (Fin n)) : φ = 0 := by
  refine ContinuousAddMonoidHom.ext fun t ↦ ?_
  change φ t = 0
  obtain ⟨R, hR⟩ := (isCompact_range φ.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  by_contra hne
  have hpos : 0 < ‖φ t‖ := norm_pos_iff.2 hne
  obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖φ t‖)
  have hmem : φ (k • t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR ⟨k • t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, Real.norm_natCast] at hmem
  have : R < (k : ℝ) * ‖φ t‖ := (div_lt_iff₀ hpos).1 hk
  linarith

/-- Every continuous additive homomorphism between unit tori lifts to an `ℝ`-linear map between
their covering Euclidean spaces. -/
theorem exists_linear_lift_torus_to_torus {m₁ m₂ : ℕ}
    (φ : UnitAddTorus (Fin m₁) →ₜ+ UnitAddTorus (Fin m₂)) :
    ∃ L : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂),
      ∀ θ : EuclideanSpace ℝ (Fin m₁),
        φ (fun i ↦ (θ i : UnitAddCircle)) = fun j ↦ (L θ j : UnitAddCircle) := by
  have hcontC : Continuous (AddCircle.toCircle (T := (1 : ℝ))) := by
    have heq : (AddCircle.toCircle (T := (1 : ℝ))) = AddCircle.homeomorphCircle one_ne_zero :=
      funext fun u ↦ (AddCircle.homeomorphCircle_apply one_ne_zero u).symm
    rw [heq]; exact (AddCircle.homeomorphCircle one_ne_zero).continuous
  have hcoord : ∀ j : Fin m₂, ∃ row : Fin m₁ → ℤ,
      ∀ t : UnitAddTorus (Fin m₁),
        AddCircle.toCircle (φ t j) = ∏ i : Fin m₁, AddCircle.toCircle (t i) ^ row i := by
    intro j
    let χ : PontryaginDual (Fin m₁ → Circle) :=
      { toFun := fun z ↦
          AddCircle.toCircle (φ (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)) j)
        map_one' := by simp
        map_mul' := fun z₁ z₂ ↦ by
          change AddCircle.toCircle
            (φ (TauCeti.unitAddTorusEquivPiCircle.symm
              (Additive.ofMul z₁ + Additive.ofMul z₂)) j) = _
          rw [map_add, map_add, Pi.add_apply, AddCircle.toCircle_add]
        continuous_toFun :=
          hcontC.comp ((continuous_apply j).comp (φ.continuous.comp
            (TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp continuous_ofMul))) }
    obtain ⟨row, hrow⟩ := TauCeti.circleProductCharacter_surjective χ
    refine ⟨row, fun t ↦ ?_⟩
    have ht := DFunLike.congr_fun hrow (TauCeti.unitAddTorusEquivPiCircle t).toMul
    have hsymm : TauCeti.unitAddTorusEquivPiCircle.symm
        (Additive.ofMul (TauCeti.unitAddTorusEquivPiCircle t).toMul) = t :=
      TauCeti.unitAddTorusEquivPiCircle.symm_apply_apply t
    have hlhs : χ (TauCeti.unitAddTorusEquivPiCircle t).toMul = AddCircle.toCircle (φ t j) := by
      change AddCircle.toCircle (φ (TauCeti.unitAddTorusEquivPiCircle.symm
        (Additive.ofMul (TauCeti.unitAddTorusEquivPiCircle t).toMul)) j) = _
      rw [hsymm]
    rw [← hlhs, ← ht]
    simp [TauCeti.circleProductCharacter_apply, TauCeti.toMul_unitAddTorusEquivPiCircle_apply]
  choose A hA using hcoord
  let Llin : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₂) :=
    { toFun := fun θ ↦ (EuclideanSpace.equiv (Fin m₂) ℝ).symm
        (fun j ↦ ∑ i : Fin m₁, (A j i : ℝ) * θ i)
      map_add' := fun x y ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.continuousLinearEquiv_symm_apply,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
  refine ⟨Llin.toContinuousLinearMap, fun θ ↦ ?_⟩
  ext j
  apply AddCircle.injective_toCircle one_ne_zero
  rw [hA j, AddCircle.toCircle_apply_mk]
  have hLval : (Llin.toContinuousLinearMap θ) j = ∑ i : Fin m₁, (A j i : ℝ) * θ i := rfl
  rw [hLval, div_one, Finset.mul_sum]
  have hexp_sum : ∀ s : Finset (Fin m₁),
      Circle.exp (∑ i ∈ s, 2 * π * ((A j i : ℝ) * θ i)) =
        ∏ i ∈ s, Circle.exp (2 * π * ((A j i : ℝ) * θ i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Circle.exp_add, Finset.prod_insert ha, ih]
  rw [hexp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.toCircle_apply_mk, div_one, ← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1; ring

/-- Every continuous additive homomorphism between elementary abelian Lie models admits an
affine-linear lift on the covering spaces with linear weight growth. -/
theorem elemAbelianModel_hom_affine_lift {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Finite F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (φ : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂) :
    ∃ (L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂)
      (c : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂)
      (d : (Fin r₁ → ℤ) × F₁ → (Fin r₂ → ℤ) × F₂)
      (C : ℝ), 1 ≤ C ∧
      (∀ (p : ContPart n₁ m₁) (z : Fin r₁ → ℤ) (a : F₁),
        φ (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2) ∧
      (∀ (p : ContPart n₁ m₁) (z : Fin r₁ → ℤ) (a : F₁),
        elemWeight (L p + c (z, a)).1 (d (z, a)).1 ≤ C * elemWeight p.1 z) := by
  have _ : Fintype F₁ := Fintype.ofFinite F₁
  have hdisc_zero : ∀ (x : EuclideanSpace ℝ (Fin n₁)) (t : UnitAddTorus (Fin m₁)),
      (φ (x, t, 0, 0)).2.2 = (0, 0) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n₁) × UnitAddTorus (Fin m₁) ↦
        (φ (p.1, p.2, 0, 0)).2.2) :=
      continuous_snd.comp (continuous_snd.comp (φ.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
    intro x t
    have heq := isPreconnected_univ.image _ hcont.continuousOn
    have h0 : ((φ (0, 0, 0, 0)).2.2) = (0, 0) := by
      rw [show ((0, 0, 0, 0) : ElemLieModel n₁ m₁ r₁ F₁) = 0 from rfl, map_zero]; rfl
    exact heq.subsingleton ⟨(x, t), trivial, rfl⟩ ⟨(0, 0), trivial, h0⟩
  let φ₁₁ : EuclideanSpace ℝ (Fin n₁) →ₜ+ EuclideanSpace ℝ (Fin n₂) :=
    { toFun := fun x ↦ (φ (x, 0, 0, 0)).1
      map_zero' := by change (φ (0 : ElemLieModel n₁ m₁ r₁ F₁)).1 = 0; rw [map_zero]; rfl
      map_add' := fun x y ↦ by simpa using congrArg Prod.fst (φ.map_add (x, 0, 0, 0) (y, 0, 0, 0))
      continuous_toFun := continuous_fst.comp (φ.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  let L₁₁ : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
    φ₁₁.toAddMonoidHom.toRealLinearMap φ₁₁.continuous
  let φ₁₂ : UnitAddTorus (Fin m₁) →ₜ+ EuclideanSpace ℝ (Fin n₂) :=
    { toFun := fun t ↦ (φ (0, t, 0, 0)).1
      map_zero' := by change (φ (0 : ElemLieModel n₁ m₁ r₁ F₁)).1 = 0; rw [map_zero]; rfl
      map_add' := fun t₁ t₂ ↦ by
        simpa using congrArg Prod.fst (φ.map_add (0, t₁, 0, 0) (0, t₂, 0, 0))
      continuous_toFun := continuous_fst.comp (φ.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))) }
  have hφ₁₂ : φ₁₂ = 0 := hom_torus_to_euclidean_eq_zero φ₁₂
  have hL₂₁_coord : ∀ j : Fin m₂, ∃ L : EuclideanSpace ℝ (Fin n₁) →L[ℝ] ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n₁), (φ (x, 0, 0, 0)).2.1 j = (L x : UnitAddCircle) := fun j ↦
    (existsUnique_linear_lift_addCircle
      { toFun := fun x ↦ (φ (x, 0, 0, 0)).2.1 j
        map_zero' := by
          change (φ (0 : ElemLieModel n₁ m₁ r₁ F₁)).2.1 j = 0; rw [map_zero]; rfl
        map_add' := fun x y ↦ by
          simpa using
            congrFun (congrArg (fun p ↦ p.2.1) (φ.map_add (x, 0, 0, 0) (y, 0, 0, 0))) j
        continuous_toFun := (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
          (φ.continuous.comp (continuous_id.prodMk continuous_const)))) }).exists
  choose L₂₁_c hL₂₁_c using hL₂₁_coord
  let L₂₁ : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂) :=
    (EuclideanSpace.equiv (Fin m₂) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi L₂₁_c)
  let φ₂₂ : UnitAddTorus (Fin m₁) →ₜ+ UnitAddTorus (Fin m₂) :=
    { toFun := fun t ↦ (φ (0, t, 0, 0)).2.1
      map_zero' := by change (φ (0 : ElemLieModel n₁ m₁ r₁ F₁)).2.1 = 0; rw [map_zero]; rfl
      map_add' := fun t₁ t₂ ↦ by
        simpa using congrArg (fun p ↦ p.2.1) (φ.map_add (0, t₁, 0, 0) (0, t₂, 0, 0))
      continuous_toFun := continuous_fst.comp (continuous_snd.comp (φ.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))) }
  obtain ⟨L₂₂, hL₂₂⟩ := exists_linear_lift_torus_to_torus φ₂₂
  let L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂ :=
    (L₁₁.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((L₂₁.comp (ContinuousLinearMap.fst ℝ _ _)) + (L₂₂.comp (ContinuousLinearMap.snd ℝ _ _)))
  let c : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂ := fun ⟨z, a⟩ ↦
    ((φ (0, 0, z, a)).1,
      (EuclideanSpace.equiv (Fin m₂) ℝ).symm
        (fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 ((φ (0, 0, z, a)).2.1 j) : ℝ)))
  let d : (Fin r₁ → ℤ) × F₁ → (Fin r₂ → ℤ) × F₂ := fun ⟨z, a⟩ ↦ (φ (0, 0, z, a)).2.2
  have hlift : ∀ (p : ContPart n₁ m₁) (z : Fin r₁ → ℤ) (a : F₁),
      φ (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2 := by
    rintro ⟨x, θ⟩ z a
    have hsplit : toContElem (x, θ) z a =
        (x, 0, 0, 0) + (0, fun i ↦ (θ i : UnitAddCircle), 0, 0) + (0, 0, z, a) := by
      ext <;> simp [toContElem_def]
    rw [hsplit, map_add, map_add]
    have h12 : (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).1 = 0 := DFunLike.congr_fun hφ₁₂ _
    have hdz1 : (φ (x, 0, 0, 0)).2.2 = (0, 0) := hdisc_zero x 0
    have hdz2 : (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).2.2 = (0, 0) :=
      hdisc_zero 0 (fun i ↦ (θ i : UnitAddCircle))
    ext j
    · change (φ (x, 0, 0, 0)).1 j + (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).1 j +
        (φ (0, 0, z, a)).1 j = (L₁₁ x + (φ (0, 0, z, a)).1) j
      rw [h12]; simp [L₁₁, φ₁₁]
    · change (φ (x, 0, 0, 0)).2.1 j + (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).2.1 j +
        (φ (0, 0, z, a)).2.1 j =
        (((L₂₁ x + L₂₂ θ + (c (z, a)).2) j : ℝ) : UnitAddCircle)
      simp only [PiLp.add_apply, QuotientAddGroup.mk_add]
      congr 1
      · congr 1
        · exact hL₂₁_c j x
        · exact congrFun (hL₂₂ θ) j
      · exact (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (φ (0, 0, z, a)).2.1 j)).symm
    · change (φ (x, 0, 0, 0)).2.2.1 j + (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).2.2.1 j +
        (φ (0, 0, z, a)).2.2.1 j = (d (z, a)).1 j
      rw [hdz1, hdz2]; simp [d]
    · change (φ (x, 0, 0, 0)).2.2.2 + (φ (0, fun i ↦ (θ i : UnitAddCircle), 0, 0)).2.2.2 +
        (φ (0, 0, z, a)).2.2.2 = (d (z, a)).2
      rw [hdz1, hdz2]; simp [d]
  let Mz : ℝ := ∑ i : Fin r₁, (‖(φ (0, 0, Pi.single i 1, 0)).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|)
  let Mf : ℝ := ∑ a : F₁, (‖(φ (0, 0, 0, a)).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, 0, a)).2.2.1 j : ℝ)|)
  let C : ℝ := max 1 (max ‖L₁₁‖ (1 + Mz + Mf))
  refine ⟨L, c, d, C, le_max_left _ _, hlift, fun ⟨x, θ⟩ z a ↦ ?_⟩
  have hz_decomp : ((0, 0, z, a) : ElemLieModel n₁ m₁ r₁ F₁) =
      (∑ i : Fin r₁, z i • ((0, 0, Pi.single i (1 : ℤ), (0 : F₁)) : ElemLieModel n₁ m₁ r₁ F₁)) +
        (0, 0, 0, a) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum, Prod.snd_sum]
    · ext i; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  have hφ_za : φ (0, 0, z, a) =
      (∑ i : Fin r₁, z i • φ (0, 0, Pi.single i 1, 0)) + φ (0, 0, 0, a) := by
    rw [hz_decomp, map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ map_zsmul φ _ _
  have h1_bound : ‖(φ (0, 0, z, a)).1‖ ≤
      (∑ i : Fin r₁, |(z i : ℝ)| * ‖(φ (0, 0, Pi.single i 1, 0)).1‖) + ‖(φ (0, 0, 0, a)).1‖ := by
    have hfst : (φ (0, 0, z, a)).1 =
        (∑ i : Fin r₁, z i • (φ (0, 0, Pi.single i 1, 0)).1) + (φ (0, 0, 0, a)).1 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hφ_za
    rw [hfst]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
  have h2_bound : ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| ≤
      (∑ i : Fin r₁, |(z i : ℝ)| * ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) +
        ∑ j : Fin r₂, |((φ (0, 0, 0, a)).2.2.1 j : ℝ)| := by
    have hd : (d (z, a)).1 =
        (∑ i : Fin r₁, z i • (φ (0, 0, Pi.single i 1, 0)).2.2.1) + (φ (0, 0, 0, a)).2.2.1 := by
      simpa [d, Prod.fst_sum, Prod.snd_sum] using congrArg (fun p ↦ p.2.2.1) hφ_za
    rw [hd]
    calc ∑ j : Fin r₂,
          |(((∑ i : Fin r₁, z i • (φ (0, 0, Pi.single i 1, 0)).2.2.1) +
            (φ (0, 0, 0, a)).2.2.1) j : ℝ)|
        ≤ ∑ j : Fin r₂,
            ((∑ i : Fin r₁, |(z i : ℝ)| * |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) +
              |((φ (0, 0, 0, a)).2.2.1 j : ℝ)|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Pi.add_apply, Finset.sum_apply, zsmul_eq_mul, Int.cast_add, Int.cast_sum]
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          simp only [Pi.mul_apply, Int.cast_mul, abs_mul]; rfl
      _ = (∑ i : Fin r₁, |(z i : ℝ)| * ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) +
            ∑ j : Fin r₂, |((φ (0, 0, 0, a)).2.2.1 j : ℝ)| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
  have hMz : ∀ i : Fin r₁, ‖(φ (0, 0, Pi.single i 1, 0)).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)| ≤ Mz := fun i ↦
    Finset.single_le_sum (f := fun i' : Fin r₁ ↦ ‖(φ (0, 0, Pi.single i' 1, 0)).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, Pi.single i' 1, 0)).2.2.1 j : ℝ)|)
      (fun _ _ ↦ add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ i)
  have hMf : ‖(φ (0, 0, 0, a)).1‖ + ∑ j : Fin r₂, |((φ (0, 0, 0, a)).2.2.1 j : ℝ)| ≤ Mf :=
    Finset.single_le_sum (f := fun a' : F₁ ↦ ‖(φ (0, 0, 0, a')).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, 0, a')).2.2.1 j : ℝ)|)
      (fun _ _ ↦ add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ a)
  have hsum_z : ∑ i : Fin r₁, |(z i : ℝ)| * (‖(φ (0, 0, Pi.single i 1, 0)).1‖ +
      ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) ≤
      Mz * ∑ i : Fin r₁, |(z i : ℝ)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm Mz]
    exact mul_le_mul_of_nonneg_left (hMz i) (abs_nonneg (z i : ℝ))
  have hL_norm : ‖(L (x, θ) + c (z, a)).1‖ ≤ ‖L₁₁‖ * ‖x‖ + ‖(φ (0, 0, z, a)).1‖ := by
    change ‖L₁₁ x + (φ (0, 0, z, a)).1‖ ≤ _
    exact (norm_add_le _ _).trans (by gcongr; exact L₁₁.le_opNorm x)
  have hcomb : ‖(φ (0, 0, z, a)).1‖ + ∑ j : Fin r₂, |((d (z, a)).1 j : ℝ)| ≤
      Mz * (∑ i : Fin r₁, |(z i : ℝ)|) + Mf := by
    have hsum_add : (∑ i : Fin r₁, |(z i : ℝ)| * ‖(φ (0, 0, Pi.single i 1, 0)).1‖) +
        (∑ i : Fin r₁, |(z i : ℝ)| * ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) =
        ∑ i : Fin r₁, |(z i : ℝ)| * (‖(φ (0, 0, Pi.single i 1, 0)).1‖ +
          ∑ j : Fin r₂, |((φ (0, 0, Pi.single i 1, 0)).2.2.1 j : ℝ)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (mul_add _ _ _).symm
    linarith
  have hMz0 : 0 ≤ Mz := Finset.sum_nonneg fun _ _ ↦
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hMf0 : 0 ≤ Mf := Finset.sum_nonneg fun _ _ ↦
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC_rhs : 1 + Mz + Mf ≤ C := (le_max_right ‖L₁₁‖ (1 + Mz + Mf)).trans (le_max_right _ _)
  have hC1 : 1 + Mf ≤ C := by linarith
  have hC2 : ‖L₁₁‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : Mz ≤ C := by linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin r₁, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [elemWeight_def, elemWeight_def]
  have hL_norm' : ‖(L (x, θ)).1 + (c (z, a)).1‖ ≤ ‖L₁₁‖ * ‖x‖ + ‖(φ (0, 0, z, a)).1‖ := hL_norm
  nlinarith [norm_nonneg x]

/-- Precomposition by a topological group isomorphism `e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+
ElemLieModel n₂ m₂ r₂ F₂` defines a continuous linear map on Schwartz spaces. -/
def elemSchwartzCompCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+ ElemLieModel n₂ m₂ r₂ F₂) :
    ElemLieSchwartz n₂ m₂ r₂ F₂ →L[ℂ] ElemLieSchwartz n₁ m₁ r₁ F₁ :=
  let hf := elemAbelianModel_hom_affine_lift
    ({ e.toAddEquiv.toAddMonoidHom with continuous_toFun := e.continuous } :
      ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
  let hg := elemAbelianModel_hom_affine_lift
    ({ e.symm.toAddEquiv.toAddMonoidHom with continuous_toFun := e.symm.continuous } :
      ElemLieModel n₂ m₂ r₂ F₂ →ₜ+ ElemLieModel n₁ m₁ r₁ F₁)
  let L := hf.choose
  let c := hf.choose_spec.choose
  let d := hf.choose_spec.choose_spec.choose
  let hLift : ∀ p z a,
      e (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2 :=
    hf.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let L' := hg.choose
  let c' := hg.choose_spec.choose
  let d' := hg.choose_spec.choose_spec.choose
  let C₂ := hg.choose_spec.choose_spec.choose_spec.choose
  let hC₂ : 1 ≤ C₂ := hg.choose_spec.choose_spec.choose_spec.choose_spec.1
  let hLift' : ∀ p z a, e.symm (toContElem p z a) =
      toContElem (L' p + c' (z, a)) (d' (z, a)).1 (d' (z, a)).2 :=
    hg.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let hW' : ∀ p z a, elemWeight (L' p + c' (z, a)).1 (d' (z, a)).1 ≤ C₂ * elemWeight p.1 z :=
    hg.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  ElemLieSchwartz.mkCLM (fun ϕ x ↦ ϕ (e x)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun ϕ z a ↦ by
      have heq : (fun q : ContPart n₁ m₁ ↦ ϕ (e (toContElem q z a))) =
          (ϕ.lift (d (z, a)).1 (d (z, a)).2) ∘ fun q ↦ L q + c (z, a) := by
        funext q; simp [hLift]
      rw [heq]
      exact (ϕ.smooth_lift _ _).comp (L.contDiff.add contDiff_const))
    fun ⟨k, p⟩ ↦ by
      have hC₂_nonneg : 0 ≤ C₂ := le_trans zero_le_one hC₂
      refine ⟨{(k, p)}, C₂ ^ k * ‖L‖ ^ p, by positivity, fun ϕ x θ z a ↦ ?_⟩
      have hWrev : elemWeight x z ≤ C₂ * elemWeight (L (x, θ) + c (z, a)).1 (d (z, a)).1 := by
        have hback : toContElem (L' (L (x, θ) + c (z, a)) + c' (d (z, a)))
            (d' (d (z, a))).1 (d' (d (z, a))).2 = toContElem (x, θ) z a := by
          rw [← hLift', ← hLift, e.symm_apply_apply]
        have h1 : (L' (L (x, θ) + c (z, a)) + c' (d (z, a))).1 = x := congrArg Prod.fst hback
        have h2 : (d' (d (z, a))).1 = z := congrArg (fun q ↦ q.2.2.1) hback
        have hw := hW' (L (x, θ) + c (z, a)) (d (z, a)).1 (d (z, a)).2
        rwa [h1, h2] at hw
      have heq : (fun q : ContPart n₁ m₁ ↦ ϕ (e (toContElem q z a))) =
          (fun w ↦ ϕ.lift (d (z, a)).1 (d (z, a)).2 (w + c (z, a))) ∘ L := by
        funext q; simp [hLift]
      rw [heq]
      have hsm : ContDiff ℝ ∞ (fun w : ContPart n₂ m₂ ↦
          ϕ.lift (d (z, a)).1 (d (z, a)).2 (w + c (z, a))) :=
        (ϕ.smooth_lift _ _).comp (contDiff_id.add contDiff_const)
      have hder1 : ‖iteratedFDeriv ℝ p
            ((fun w ↦ ϕ.lift (d (z, a)).1 (d (z, a)).2 (w + c (z, a))) ∘ L) (x, θ)‖ ≤
          ‖iteratedFDeriv ℝ p (ϕ.lift (d (z, a)).1 (d (z, a)).2) (L (x, θ) + c (z, a))‖ *
            ‖L‖ ^ p := by
        have h1 := L.norm_iteratedFDeriv_comp_right_le hsm (x, θ) (i := p) (mod_cast le_top)
        simpa only [Function.comp_def, iteratedFDeriv_comp_add_right] using h1
      have hw : elemWeight x z ^ k ≤
          C₂ ^ k * elemWeight (L (x, θ) + c (z, a)).1 (d (z, a)).1 ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (elemWeight_nonneg x z) hWrev k
      have hsem := ϕ.le_seminorm k p (L (x, θ) + c (z, a)).1 (L (x, θ) + c (z, a)).2
        (d (z, a)).1 (d (z, a)).2
      simp only [Finset.sup_singleton, elemSchwartzSeminorm_apply]
      calc elemWeight x z ^ k *
            ‖iteratedFDeriv ℝ p
              ((fun w ↦ ϕ.lift (d (z, a)).1 (d (z, a)).2 (w + c (z, a))) ∘ L) (x, θ)‖
          ≤ (C₂ ^ k * elemWeight (L (x, θ) + c (z, a)).1 (d (z, a)).1 ^ k) *
              (‖iteratedFDeriv ℝ p (ϕ.lift (d (z, a)).1 (d (z, a)).2) (L (x, θ) + c (z, a))‖ *
                ‖L‖ ^ p) :=
            mul_le_mul hw hder1 (norm_nonneg _)
              (mul_nonneg (pow_nonneg hC₂_nonneg k) (pow_nonneg (elemWeight_nonneg _ _) k))
        _ = (C₂ ^ k * ‖L‖ ^ p) *
              (elemWeight (L (x, θ) + c (z, a)).1 (d (z, a)).1 ^ k *
                ‖iteratedFDeriv ℝ p (ϕ.lift (d (z, a)).1 (d (z, a)).2) (L (x, θ) + c (z, a))‖) := by
            ring
        _ ≤ C₂ ^ k * ‖L‖ ^ p * ElemLieSchwartz.cSeminorm k p ϕ :=
            mul_le_mul_of_nonneg_left hsem (mul_nonneg (pow_nonneg hC₂_nonneg k)
              (pow_nonneg (norm_nonneg L) p))

@[simp]
theorem elemSchwartzCompCLM_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (ϕ : ElemLieSchwartz n₂ m₂ r₂ F₂) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    elemSchwartzCompCLM e ϕ x = ϕ (e x) := rfl

/-- Any topological group isomorphism `e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+
ElemLieModel n₂ m₂ r₂ F₂` induces a continuous `ℂ`-linear equivalence
`ElemLieSchwartz n₁ m₁ r₁ F₁ ≃L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂` by precomposition with `e.symm`. -/
def elemSchwartzCongrCLE {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+ ElemLieModel n₂ m₂ r₂ F₂) :
    ElemLieSchwartz n₁ m₁ r₁ F₁ ≃L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
  ContinuousLinearEquiv.equivOfInverse (elemSchwartzCompCLM e.symm) (elemSchwartzCompCLM e)
    (fun ϕ ↦ ElemLieSchwartz.ext fun x ↦ by simp)
    (fun ψ ↦ ElemLieSchwartz.ext fun y ↦ by simp)

@[simp]
theorem elemSchwartzCongrCLE_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (y : ElemLieModel n₂ m₂ r₂ F₂) :
    elemSchwartzCongrCLE e ϕ y = ϕ (e.symm y) := rfl

@[simp]
theorem elemSchwartzCongrCLE_symm_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e : ElemLieModel n₁ m₁ r₁ F₁ ≃ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (ψ : ElemLieSchwartz n₂ m₂ r₂ F₂) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    (elemSchwartzCongrCLE e).symm ψ x = ψ (e x) := rfl

end SchwartzBruhat
