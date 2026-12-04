module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

import Mathlib.Algebra.Group.Ext
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Cube-Coordinate Permutation Signs, Pointwise Homotopy Groups, and Eckmann--Hilton Agreement

On an arbitrary pointed topological space `(X, x₀)`, permuting the cube coordinates of a finite
nonempty index type `N` by `π : Equiv.Perm N` acts on `HomotopyGroup N X x₀` by raising homotopy
classes to the sign `Equiv.Perm.sign π ∈ {±1}` (`HomotopyGroup.congrEquiv_perm`), established via a
clamped two-plane quarter-turn homotopy on `I × I` (`HomotopyGroup.congrEquiv_swap`).

On a topological group `G`, generalized loop spaces `Ω^ N G 1`, path components
`ZerothHomotopy G`, and homotopy groups `HomotopyGroup N G 1` carry pointwise group structures
induced by multiplication and inversion in `G`, with a multiplicative equivalence
`HomotopyGroup.pointwiseMulEquivZerothHomotopyOfIsEmpty` when `IsEmpty N`. By the Eckmann--Hilton
argument, pointwise multiplication coincides with cubical loop concatenation and is commutative for
every nonempty index type `N` (including singleton index types, so `π_ 1 G 1` is commutative).

## Main declarations

- `HomotopyGroup.congrEquiv_refl`, `HomotopyGroup.congrEquiv_trans`,
  `HomotopyGroup.congrEquiv_swap`, `HomotopyGroup.congrEquiv_perm`: functoriality of cube
  reindexing and the cube-coordinate permutation sign law.
- `GenLoop.pointwiseMul`, `GenLoop.pointwiseInv`, `GenLoop.pointwiseGroup`,
  `GenLoop.pointwiseMul_transAt`: pointwise group operations on `Ω^ N G 1` and strict
  distributivity over cubical concatenation `GenLoop.transAt`.
- `ZerothHomotopy.topologicalMul`, `ZerothHomotopy.topologicalInv`,
  `ZerothHomotopy.topologicalGroup`: induced group structure on `ZerothHomotopy G`.
- `HomotopyGroup.pointwiseMul`, `HomotopyGroup.pointwiseInv`, `HomotopyGroup.pointwiseGroup`,
  `HomotopyGroup.pointwiseMulEquivZerothHomotopyOfIsEmpty`,
  `HomotopyGroup.pi0PointwiseMulEquivZerothHomotopy`: induced pointwise group structure on
  `HomotopyGroup N G 1` and degree-zero multiplicative equivalence with `ZerothHomotopy G`.
- `HomotopyGroup.pointwiseMul_eq_mul`, `HomotopyGroup.pointwiseInv_eq_inv`,
  `HomotopyGroup.pointwiseGroup_eq_group`, `HomotopyGroup.mul_comm_of_topologicalGroup`,
  `HomotopyGroup.commGroupOfTopologicalGroup`, `HomotopyGroup.pi1CommGroupOfTopologicalGroup`:
  Eckmann--Hilton coincidence and commutativity of `HomotopyGroup N G 1` and `π_ 1 G 1`.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

/-! ### Cube-coordinate permutation sign law on arbitrary topological spaces -/

namespace HomotopyGroup

section PermSign

private noncomputable def cubeRotMap : C(I × I × I, I × I) where
  toFun p :=
    (Set.projIcc 0 1 zero_le_one
      (1 / 2 + ((1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) - 1 / 2) - (p.1 : ℝ) * ((p.2.2 : ℝ) - 1 / 2)) /
        ((1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2)),
     Set.projIcc 0 1 zero_le_one
      (1 / 2 + ((p.1 : ℝ) * ((p.2.1 : ℝ) - 1 / 2) + (1 - (p.1 : ℝ)) * ((p.2.2 : ℝ) - 1 / 2)) /
        ((1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2)))
  continuous_toFun := by
    have cs : Continuous (fun p : I × I × I ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have cx : Continuous (fun p : I × I × I ↦ (p.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have cy : Continuous (fun p : I × I × I ↦ (p.2.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hd : ∀ p : I × I × I, (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2 ≠ 0 := fun p ↦
      (show 0 < (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2 by
        rw [show (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2 = 2 * ((p.1 : ℝ) - 1 / 2) ^ 2 + 1 / 2 by ring]
        positivity).ne'
    have cd : Continuous (fun p : I × I × I ↦ (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2) :=
      ((continuous_const.sub cs).pow 2).add (cs.pow 2)
    have hu : Continuous (fun p : I × I × I ↦
        (1 : ℝ) / 2 +
          ((1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) - 1 / 2) - (p.1 : ℝ) * ((p.2.2 : ℝ) - 1 / 2)) /
            ((1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2)) :=
      continuous_const.add (Continuous.div
        (((continuous_const.sub cs).mul (cx.sub continuous_const)).sub
          (cs.mul (cy.sub continuous_const))) cd hd)
    have hv : Continuous (fun p : I × I × I ↦
        (1 : ℝ) / 2 +
          ((p.1 : ℝ) * ((p.2.1 : ℝ) - 1 / 2) + (1 - (p.1 : ℝ)) * ((p.2.2 : ℝ) - 1 / 2)) /
            ((1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2)) :=
      continuous_const.add (Continuous.div
        ((cs.mul (cx.sub continuous_const)).add
          ((continuous_const.sub cs).mul (cy.sub continuous_const))) cd hd)
    exact (continuous_projIcc.comp hu).prodMk (continuous_projIcc.comp hv)

private lemma cubeRotMap_zero (x y : I) : cubeRotMap (0, x, y) = (x, y) := by
  ext <;> simp [cubeRotMap]

private lemma cubeRotMap_one (x y : I) : cubeRotMap (1, x, y) = (σ y, x) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [cubeRotMap, ContinuousMap.coe_mk, Set.Icc.coe_one, unitInterval.coe_symm_eq,
      Set.coe_projIcc]
    rw [show (1 : ℝ) / 2 + ((1 - 1) * ((x : ℝ) - 1 / 2) - 1 * ((y : ℝ) - 1 / 2)) /
        ((1 - 1) ^ 2 + 1 ^ 2) = 1 - (y : ℝ) by ring,
      min_eq_right (by linarith [y.2.1]), max_eq_right (by linarith [y.2.2])]
  · simp only [cubeRotMap, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.coe_projIcc]
    rw [show (1 : ℝ) / 2 + (1 * ((x : ℝ) - 1 / 2) + (1 - 1) * ((y : ℝ) - 1 / 2)) /
        ((1 - 1) ^ 2 + 1 ^ 2) = (x : ℝ) by ring, min_eq_right x.2.2, max_eq_right x.2.1]

private lemma projIcc_eq_zero_or_one_of_le {r : ℝ} (hr : r ≤ 0 ∨ 1 ≤ r) :
    Set.projIcc 0 1 zero_le_one r = 0 ∨ Set.projIcc 0 1 zero_le_one r = 1 :=
  hr.imp (Set.projIcc_of_le_left zero_le_one) (Set.projIcc_of_right_le zero_le_one)

private lemma cubeRotMap_boundary (s x y : I) (hb : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)) :
    ((cubeRotMap (s, x, y)).1 = 0 ∨ (cubeRotMap (s, x, y)).1 = 1) ∨
      ((cubeRotMap (s, x, y)).2 = 0 ∨ (cubeRotMap (s, x, y)).2 = 1) := by
  simp only [cubeRotMap, ContinuousMap.coe_mk]
  set t : ℝ := (s : ℝ); set u : ℝ := (x : ℝ) - 1 / 2; set v : ℝ := (y : ℝ) - 1 / 2
  set us : ℝ := (1 - t) * u - t * v; set vs : ℝ := t * u + (1 - t) * v
  set d : ℝ := (1 - t) ^ 2 + t ^ 2
  have hd : 0 < d := by
    rw [show d = 2 * (t - 1 / 2) ^ 2 + 1 / 2 by simp [d]; ring]; positivity
  have ht0 : 0 ≤ t := s.2.1
  have ht1 : 0 ≤ 1 - t := by linarith [s.2.2]
  have hd_le : d ≤ 1 := by
    have h1 : 1 - d = 2 * t * (1 - t) := by simp [d]; ring
    linarith [mul_nonneg (mul_nonneg zero_le_two ht0) ht1]
  have hu_id : d * u = (1 - t) * us + t * vs := by simp [d, us, vs]; ring
  have hv_id : d * v = -t * us + (1 - t) * vs := by simp [d, us, vs]; ring
  suffices h : (1 / 2 + us / d ≤ 0 ∨ 1 ≤ 1 / 2 + us / d) ∨
      (1 / 2 + vs / d ≤ 0 ∨ 1 ≤ 1 / 2 + vs / d) from
    h.imp projIcc_eq_zero_or_one_of_le projIcc_eq_zero_or_one_of_le
  by_contra! H
  rcases H with ⟨⟨hus0, hus1⟩, ⟨hvs0, hvs1⟩⟩
  have hus_lt : -d / 2 < us ∧ us < d / 2 :=
    ⟨by linarith [(lt_div_iff₀ hd).mp (show -1 / 2 < us / d by linarith)],
     by linarith [(div_lt_iff₀ hd).mp (show us / d < 1 / 2 by linarith)]⟩
  have hvs_lt : -d / 2 < vs ∧ vs < d / 2 :=
    ⟨by linarith [(lt_div_iff₀ hd).mp (show -1 / 2 < vs / d by linarith)],
     by linarith [(div_lt_iff₀ hd).mp (show vs / d < 1 / 2 by linarith)]⟩
  rcases hb with (rfl | rfl) | (rfl | rfl)
  · have hu : u = -1 / 2 := by simp [u]; norm_num
    nlinarith [hu_id, hu, hus_lt.1, hvs_lt.1, ht0, ht1, hd_le, hd,
      mul_nonneg ht1 (sub_nonneg.mpr hus_lt.1.le), mul_nonneg ht0 (sub_nonneg.mpr hvs_lt.1.le)]
  · have hu : u = 1 / 2 := by simp [u]; norm_num
    nlinarith [hu_id, hu, hus_lt.2, hvs_lt.2, ht0, ht1, hd_le, hd,
      mul_nonneg ht1 (sub_nonneg.mpr hus_lt.2.le), mul_nonneg ht0 (sub_nonneg.mpr hvs_lt.2.le)]
  · have hv : v = -1 / 2 := by simp [v]; norm_num
    nlinarith [hv_id, hv, hus_lt.2, hvs_lt.1, ht0, ht1, hd_le, hd,
      mul_nonneg ht0 (sub_nonneg.mpr hus_lt.2.le), mul_nonneg ht1 (sub_nonneg.mpr hvs_lt.1.le)]
  · have hv : v = 1 / 2 := by simp [v]; norm_num
    nlinarith [hv_id, hv, hus_lt.1, hvs_lt.2, ht0, ht1, hd_le, hd,
      mul_nonneg ht0 (sub_nonneg.mpr hus_lt.1.le), mul_nonneg ht1 (sub_nonneg.mpr hvs_lt.2.le)]

private noncomputable def cubeRotAt {N : Type*} [DecidableEq N] (i j : N) :
    C(I × (N → I), N → I) :=
  let pair : C(I × (N → I), I × I) :=
    cubeRotMap.comp (ContinuousMap.fst.prodMk
      (((ContinuousMap.eval i).comp ContinuousMap.snd).prodMk
        ((ContinuousMap.eval j).comp ContinuousMap.snd)))
  ContinuousMap.pi fun k ↦
    if k = i then ContinuousMap.fst.comp pair
    else if k = j then ContinuousMap.snd.comp pair
    else (ContinuousMap.eval k).comp ContinuousMap.snd

private lemma cubeRotAt_apply {N : Type*} [DecidableEq N] (i j : N) (s : I) (z : N → I) (k : N) :
    cubeRotAt i j (s, z) k =
      if k = i then (cubeRotMap (s, z i, z j)).1
      else if k = j then (cubeRotMap (s, z i, z j)).2
      else z k := by
  simp only [cubeRotAt, ContinuousMap.pi_eval]; split_ifs <;> rfl

private lemma genLoop_homotopic_congr_swap_symmAt {N X : Type*} [TopologicalSpace X]
    [DecidableEq N] {x₀ : X} {i j : N} (hij : i ≠ j) (p : Ω^ N X x₀) :
    GenLoop.Homotopic p (GenLoop.congr x₀ (Equiv.swap i j) (GenLoop.symmAt i p)) := by
  refine GenLoop.homotopic_of_continuousMap (p.1.comp (cubeRotAt i j))
    (fun z ↦ ?_) (fun z ↦ ?_) (fun s z ⟨k, hk⟩ ↦ ?_)
  · simp only [ContinuousMap.comp_apply, GenLoop.coe_coe]
    congr 1; funext k; rw [cubeRotAt_apply]
    by_cases hki : k = i
    · subst hki; simp [cubeRotMap_zero]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, cubeRotMap_zero]
      · simp [hki, hkj]
  · simp only [ContinuousMap.comp_apply, GenLoop.coe_coe, GenLoop.congr_apply, GenLoop.symmAt_apply]
    congr 1; funext k; rw [cubeRotAt_apply]
    by_cases hki : k = i
    · subst hki; simp [cubeRotMap_one]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, cubeRotMap_one]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp only [ContinuousMap.comp_apply, GenLoop.coe_coe]
    refine p.2 _ ?_
    by_cases hki : k = i
    · subst hki
      rcases cubeRotMap_boundary s (z k) (z j) (Or.inl hk) with h1 | h2
      · exact ⟨k, by simpa [cubeRotAt_apply] using h1⟩
      · exact ⟨j, by simpa [cubeRotAt_apply, hij.symm] using h2⟩
    · by_cases hkj : k = j
      · subst hkj
        rcases cubeRotMap_boundary s (z i) (z k) (Or.inr hk) with h1 | h2
        · exact ⟨i, by simpa [cubeRotAt_apply] using h1⟩
        · exact ⟨k, by simpa [cubeRotAt_apply, hki] using h2⟩
      · exact ⟨k, by simpa [cubeRotAt_apply, hki, hkj] using hk⟩

/-- Reindexing along the identity equivalence acts as the identity on `HomotopyGroup N X x₀`. -/
@[simp, grind =]
theorem congrEquiv_refl {N X : Type*} [TopologicalSpace X] {x₀ : X} (a : HomotopyGroup N X x₀) :
    congrEquiv (Equiv.refl N) a = a :=
  Quotient.inductionOn a fun p ↦
    (congrEquiv_mk (Equiv.refl N) p).trans (congrArg _ (GenLoop.ext _ _ fun _ ↦ rfl))

/-- Reindexing along a composite equivalence `e₁.trans e₂` composes the induced maps on homotopy
groups. -/
@[simp, grind =]
theorem congrEquiv_trans {M N P X : Type*} [TopologicalSpace X] {x₀ : X}
    (e₁ : M ≃ N) (e₂ : N ≃ P) (a : HomotopyGroup M X x₀) :
    congrEquiv (e₁.trans e₂) a = congrEquiv e₂ (congrEquiv e₁ a) :=
  Quotient.inductionOn a fun p ↦ by
    simp only [congrEquiv_mk]; exact congrArg _ (GenLoop.ext _ _ fun _ ↦ rfl)

/-- Swapping two distinct cube coordinates `i ≠ j` inverts every homotopy class in
`HomotopyGroup N X x₀` via a clamped two-plane quarter-turn homotopy on `I × I`. -/
theorem congrEquiv_swap {N X : Type*} [TopologicalSpace X] [DecidableEq N] [Nonempty N]
    {x₀ : X} {i j : N} (hij : i ≠ j) (a : HomotopyGroup N X x₀) :
    congrEquiv (Equiv.swap i j) a = a⁻¹ := by
  refine Quotient.inductionOn a fun p ↦ ?_
  let b : HomotopyGroup N X x₀ := ⟦p⟧
  change congrEquiv (Equiv.swap i j) b = b⁻¹
  have h1 : b = congrEquiv (Equiv.swap i j) (⟦GenLoop.symmAt i p⟧ : HomotopyGroup N X x₀) :=
    (Quotient.sound (genLoop_homotopic_congr_swap_symmAt hij p)).trans
      (congrEquiv_mk (Equiv.swap i j) (GenLoop.symmAt i p)).symm
  rw [show (⟦GenLoop.symmAt i p⟧ : HomotopyGroup N X x₀) = b⁻¹ from
    (HomotopyGroup.inv_spec (i := i)).symm] at h1
  have h2 := congrArg (congrEquiv (Equiv.swap i j)) h1
  have hswap_self : (Equiv.swap i j).trans (Equiv.swap i j) = Equiv.refl N := by ext k; simp
  rwa [← congrEquiv_trans, hswap_self, congrEquiv_refl] at h2

/-- Permuting the cube coordinates of a finite nonempty index type `N` by `π : Equiv.Perm N` acts
on `HomotopyGroup N X x₀` by raising classes to the sign `Equiv.Perm.sign π ∈ {±1}`. -/
theorem congrEquiv_perm {N X : Type*} [TopologicalSpace X] [Fintype N] [DecidableEq N] [Nonempty N]
    {x₀ : X} (π : Equiv.Perm N) (a : HomotopyGroup N X x₀) :
    congrEquiv π a = a ^ (Equiv.Perm.sign π : ℤ) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    simpa only [Equiv.Perm.one_def, Equiv.Perm.sign_refl, Units.val_one, zpow_one] using
      congrEquiv_refl a
  | swap_mul τ i j hij ih =>
    rw [Equiv.Perm.mul_def, congrEquiv_trans, ih, congrEquiv_swap hij, ← zpow_neg,
      Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one]
    congr 1; ring

end PermSign

end HomotopyGroup

/-! ### Pointwise group structure on generalized loops and homotopy groups -/

namespace GenLoop

section Pointwise

variable {N G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pointwise product `(p ⋆ q)(t) = p(t) * q(t)` of two generalized loops based at `1 : G`. -/
def pointwiseMul (p q : Ω^ N G 1) : Ω^ N G 1 :=
  ⟨⟨fun t ↦ p t * q t, p.1.continuous.mul q.1.continuous⟩, fun t ht ↦ by
    change p t * q t = 1; rw [GenLoop.boundary p t ht, GenLoop.boundary q t ht, mul_one]⟩

/-- Explicit pointwise function formula for `GenLoop.pointwiseMul p q`. -/
theorem pointwiseMul_def (p q : Ω^ N G 1) :
    (pointwiseMul p q : (I^N) → G) = fun t ↦ p t * q t := by ext t; rw [pointwiseMul]; rfl

/-- Pointwise evaluation of `GenLoop.pointwiseMul p q` at `t : I^N`. -/
@[simp, grind =]
theorem pointwiseMul_apply (p q : Ω^ N G 1) (t : I^N) : pointwiseMul p q t = p t * q t := by
  rw [pointwiseMul]; rfl

/-- Pointwise inverse `p^{⋆ -1}(t) = (p(t))⁻¹` of a generalized loop based at `1 : G`. -/
def pointwiseInv (p : Ω^ N G 1) : Ω^ N G 1 :=
  ⟨⟨fun t ↦ (p t)⁻¹, p.1.continuous.inv⟩, fun t ht ↦ by
    change (p t)⁻¹ = 1; rw [GenLoop.boundary p t ht, inv_one]⟩

/-- Explicit pointwise function formula for `GenLoop.pointwiseInv p`. -/
theorem pointwiseInv_def (p : Ω^ N G 1) :
    (pointwiseInv p : (I^N) → G) = fun t ↦ (p t)⁻¹ := by ext t; rw [pointwiseInv]; rfl

/-- Pointwise evaluation of `GenLoop.pointwiseInv p` at `t : I^N`. -/
@[simp, grind =]
theorem pointwiseInv_apply (p : Ω^ N G 1) (t : I^N) : pointwiseInv p t = (p t)⁻¹ := by
  rw [pointwiseInv]; rfl

/-- Left unit law for `GenLoop.pointwiseMul` with the constant loop `const`. -/
@[simp, grind =]
theorem pointwiseMul_const_left (p : Ω^ N G 1) : pointwiseMul const p = p := by ext t; simp

/-- Right unit law for `GenLoop.pointwiseMul` with the constant loop `const`. -/
@[simp, grind =]
theorem pointwiseMul_const_right (p : Ω^ N G 1) : pointwiseMul p const = p := by ext t; simp

/-- Pointwise inverse of the constant loop `const` is `const`. -/
@[simp, grind =]
theorem pointwiseInv_const : pointwiseInv (const : Ω^ N G 1) = const := by ext t; simp

/-- Associativity of `GenLoop.pointwiseMul`. -/
@[grind =]
theorem pointwiseMul_assoc (p q r : Ω^ N G 1) :
    pointwiseMul (pointwiseMul p q) r = pointwiseMul p (pointwiseMul q r) := by
  ext t; simp [mul_assoc]

/-- Left inverse cancellation for `GenLoop.pointwiseMul` and `GenLoop.pointwiseInv`. -/
@[simp, grind =]
theorem pointwiseInv_mul_cancel (p : Ω^ N G 1) :
    pointwiseMul (pointwiseInv p) p = const := by ext t; simp

/-- Right inverse cancellation for `GenLoop.pointwiseMul` and `GenLoop.pointwiseInv`. -/
@[simp, grind =]
theorem pointwiseMul_inv_cancel (p : Ω^ N G 1) :
    pointwiseMul p (pointwiseInv p) = const := by ext t; simp

/-- Pointwise group structure on `Ω^ N G 1` for a topological group `G` and arbitrary index type
`N`. Not registered as a global instance because `Ω^ N G 1` is a set coercion. -/
@[instance_reducible]
def pointwiseGroup : Group (Ω^ N G 1) where
  mul := pointwiseMul
  one := const
  inv := pointwiseInv
  mul_assoc := pointwiseMul_assoc
  one_mul := pointwiseMul_const_left
  mul_one := pointwiseMul_const_right
  inv_mul_cancel := pointwiseInv_mul_cancel

/-- Pointwise multiplication of generalized loops respects homotopy relative to
`Cube.boundary N`. -/
theorem Homotopic.pointwiseMul {p₁ p₂ q₁ q₂ : Ω^ N G 1}
    (hp : Homotopic p₁ p₂) (hq : Homotopic q₁ q₂) :
    Homotopic (GenLoop.pointwiseMul p₁ q₁) (GenLoop.pointwiseMul p₂ q₂) := by
  obtain ⟨Hp⟩ := hp; obtain ⟨Hq⟩ := hq
  exact homotopic_of_continuousMap
    ⟨fun sz : I × (I^N) ↦ Hp sz * Hq sz, Hp.continuous.mul Hq.continuous⟩
    (fun z ↦ by simp [Hp.apply_zero z, Hq.apply_zero z])
    (fun z ↦ by simp [Hp.apply_one z, Hq.apply_one z])
    (fun s z hz ↦ by dsimp; rw [Hp.eq_fst s hz, Hq.eq_fst s hz, p₁.2 z hz, q₁.2 z hz, mul_one])

/-- Pointwise inversion of generalized loops respects homotopy relative to `Cube.boundary N`. -/
theorem Homotopic.pointwiseInv {p₁ p₂ : Ω^ N G 1} (hp : Homotopic p₁ p₂) :
    Homotopic (GenLoop.pointwiseInv p₁) (GenLoop.pointwiseInv p₂) := by
  obtain ⟨Hp⟩ := hp
  exact homotopic_of_continuousMap
    ⟨fun sz : I × (I^N) ↦ (Hp sz)⁻¹, Hp.continuous.inv⟩
    (fun z ↦ by simp [Hp.apply_zero z])
    (fun z ↦ by simp [Hp.apply_one z])
    (fun s z hz ↦ by dsimp; rw [Hp.eq_fst s hz, p₁.2 z hz, inv_one])

/-- Pointwise multiplication distributes strictly over cubical concatenation `GenLoop.transAt i` on
`I^N`. -/
theorem pointwiseMul_transAt [DecidableEq N] (i : N) (p₁ p₂ q₁ q₂ : Ω^ N G 1) :
    pointwiseMul (transAt i p₁ p₂) (transAt i q₁ q₂) =
      transAt i (pointwiseMul p₁ q₁) (pointwiseMul p₂ q₂) := by
  ext t
  by_cases h : (t i : ℝ) ≤ 1 / 2
  · let a : I := Set.projIcc 0 1 zero_le_one (2 * t i)
    have ha : (a : ℝ) = 2 * t i := by
      rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [(t i).2.1])]
    rw [pointwiseMul_apply, transAt_apply_of_le i p₁ p₂ h ha, transAt_apply_of_le i q₁ q₂ h ha,
      transAt_apply_of_le i (pointwiseMul p₁ q₁) (pointwiseMul p₂ q₂) h ha, pointwiseMul_apply]
  · have hlt : 1 / 2 < (t i : ℝ) := lt_of_not_ge h
    let a : I := Set.projIcc 0 1 zero_le_one (2 * t i - 1)
    have ha : (a : ℝ) = 2 * t i - 1 := by
      rw [Set.coe_projIcc, min_eq_right (by linarith [(t i).2.2]), max_eq_right (by linarith)]
    rw [pointwiseMul_apply, transAt_apply_of_lt i p₁ p₂ hlt ha,
      transAt_apply_of_lt i q₁ q₂ hlt ha,
      transAt_apply_of_lt i (pointwiseMul p₁ q₁) (pointwiseMul p₂ q₂) hlt ha, pointwiseMul_apply]

end Pointwise

end GenLoop

/-! ### Induced group structure on path components of a topological group -/

namespace ZerothHomotopy

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pointwise multiplication of path components in a topological group `G`. -/
def topologicalMul : ZerothHomotopy G → ZerothHomotopy G → ZerothHomotopy G :=
  Quotient.map₂ (· * ·) fun {_ _} h₁ {_ _} h₂ ↦ h₁.mul h₂

/-- Definitional unfolding of `ZerothHomotopy.topologicalMul`. -/
theorem topologicalMul_def (a b : ZerothHomotopy G) :
    topologicalMul a b =
      Quotient.map₂ (· * ·) (fun {_ _} (h₁ : Joined _ _) {_ _} (h₂ : Joined _ _) ↦ h₁.mul h₂) a b :=
  by rw [topologicalMul]

/-- Quotient representative formula for `ZerothHomotopy.topologicalMul`. -/
@[simp, grind =]
theorem topologicalMul_mk (g₁ g₂ : G) :
    topologicalMul (ZerothHomotopy.mk g₁) (ZerothHomotopy.mk g₂) =
      ZerothHomotopy.mk (g₁ * g₂) := by rw [topologicalMul]; rfl

/-- Pointwise inversion of path components in a topological group `G`. -/
def topologicalInv : ZerothHomotopy G → ZerothHomotopy G :=
  Quotient.map Inv.inv fun {_ _} h ↦ h.inv

/-- Definitional unfolding of `ZerothHomotopy.topologicalInv`. -/
theorem topologicalInv_def (a : ZerothHomotopy G) :
    topologicalInv a = Quotient.map Inv.inv (fun {_ _} (h : Joined _ _) ↦ h.inv) a := by
  rw [topologicalInv]

/-- Quotient representative formula for `ZerothHomotopy.topologicalInv`. -/
@[simp, grind =]
theorem topologicalInv_mk (g : G) :
    topologicalInv (ZerothHomotopy.mk g) = ZerothHomotopy.mk g⁻¹ := by rw [topologicalInv]; rfl

/-- Group structure on the path components `ZerothHomotopy G` of a topological group `G`. -/
@[instance_reducible]
def topologicalGroup : Group (ZerothHomotopy G) where
  mul := topologicalMul
  one := ZerothHomotopy.mk 1
  inv := topologicalInv
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun g₁ g₂ g₃ ↦
    congrArg ZerothHomotopy.mk (mul_assoc g₁ g₂ g₃)
  one_mul a := Quotient.inductionOn a fun g ↦ congrArg ZerothHomotopy.mk (one_mul g)
  mul_one a := Quotient.inductionOn a fun g ↦ congrArg ZerothHomotopy.mk (mul_one g)
  inv_mul_cancel a := Quotient.inductionOn a fun g ↦ congrArg ZerothHomotopy.mk (inv_mul_cancel g)

end TopologicalGroup

end ZerothHomotopy

namespace HomotopyGroup

section Pointwise

variable {N G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pointwise product of homotopy classes in `HomotopyGroup N G 1` for arbitrary index type `N`. -/
def pointwiseMul : HomotopyGroup N G 1 → HomotopyGroup N G 1 → HomotopyGroup N G 1 :=
  Quotient.map₂ GenLoop.pointwiseMul fun {_ _} hp {_ _} hq ↦ GenLoop.Homotopic.pointwiseMul hp hq

/-- Definitional unfolding of `HomotopyGroup.pointwiseMul`. -/
theorem pointwiseMul_def (α β : HomotopyGroup N G 1) :
    pointwiseMul α β =
      Quotient.map₂ GenLoop.pointwiseMul
        (fun {_ _} hp {_ _} hq ↦ GenLoop.Homotopic.pointwiseMul hp hq) α β := by rw [pointwiseMul]

/-- Quotient representative formula for `HomotopyGroup.pointwiseMul`. -/
@[simp, grind =]
theorem pointwiseMul_mk (p q : Ω^ N G 1) :
    pointwiseMul (⟦p⟧ : HomotopyGroup N G 1) (⟦q⟧ : HomotopyGroup N G 1) =
      ⟦GenLoop.pointwiseMul p q⟧ := by rw [pointwiseMul]; rfl

/-- Pointwise inverse of a homotopy class in `HomotopyGroup N G 1` for arbitrary index type `N`. -/
def pointwiseInv : HomotopyGroup N G 1 → HomotopyGroup N G 1 :=
  Quotient.map GenLoop.pointwiseInv fun {_ _} hp ↦ GenLoop.Homotopic.pointwiseInv hp

/-- Definitional unfolding of `HomotopyGroup.pointwiseInv`. -/
theorem pointwiseInv_def (α : HomotopyGroup N G 1) :
    pointwiseInv α =
      Quotient.map GenLoop.pointwiseInv (fun {_ _} hp ↦ GenLoop.Homotopic.pointwiseInv hp) α := by
  rw [pointwiseInv]

/-- Quotient representative formula for `HomotopyGroup.pointwiseInv`. -/
@[simp, grind =]
theorem pointwiseInv_mk (p : Ω^ N G 1) :
    pointwiseInv (⟦p⟧ : HomotopyGroup N G 1) = ⟦GenLoop.pointwiseInv p⟧ := by
  rw [pointwiseInv]; rfl

/-- Left unit law for `HomotopyGroup.pointwiseMul` at `⟦GenLoop.const⟧`. -/
@[simp, grind =]
theorem pointwiseMul_const_left (α : HomotopyGroup N G 1) :
    pointwiseMul ⟦GenLoop.const⟧ α = α :=
  Quotient.inductionOn α fun p ↦ by rw [pointwiseMul_mk, GenLoop.pointwiseMul_const_left]

/-- Right unit law for `HomotopyGroup.pointwiseMul` at `⟦GenLoop.const⟧`. -/
@[simp, grind =]
theorem pointwiseMul_const_right (α : HomotopyGroup N G 1) :
    pointwiseMul α ⟦GenLoop.const⟧ = α :=
  Quotient.inductionOn α fun p ↦ by rw [pointwiseMul_mk, GenLoop.pointwiseMul_const_right]

/-- `HomotopyGroup.pointwiseInv` fixes the trivial class `⟦GenLoop.const⟧`. -/
theorem pointwiseInv_const :
    pointwiseInv (⟦GenLoop.const⟧ : HomotopyGroup N G 1) = ⟦GenLoop.const⟧ := by
  rw [pointwiseInv_mk, GenLoop.pointwiseInv_const]

/-- Associativity of `HomotopyGroup.pointwiseMul`. -/
theorem pointwiseMul_assoc (α β γ : HomotopyGroup N G 1) :
    pointwiseMul (pointwiseMul α β) γ = pointwiseMul α (pointwiseMul β γ) :=
  Quotient.inductionOn₃ α β γ fun p q r ↦ by
    rw [pointwiseMul_mk p q, pointwiseMul_mk (GenLoop.pointwiseMul p q) r,
      pointwiseMul_mk q r, pointwiseMul_mk p (GenLoop.pointwiseMul q r),
      GenLoop.pointwiseMul_assoc]

/-- Left inverse cancellation for `HomotopyGroup.pointwiseMul` and `HomotopyGroup.pointwiseInv`. -/
@[simp, grind =]
theorem pointwiseInv_pointwiseMul_cancel (α : HomotopyGroup N G 1) :
    pointwiseMul (pointwiseInv α) α = ⟦GenLoop.const⟧ :=
  Quotient.inductionOn α fun p ↦ by
    rw [pointwiseInv_mk, pointwiseMul_mk, GenLoop.pointwiseInv_mul_cancel]

/-- Right inverse cancellation for `HomotopyGroup.pointwiseMul` and `HomotopyGroup.pointwiseInv`. -/
@[simp, grind =]
theorem pointwiseMul_pointwiseInv_cancel (α : HomotopyGroup N G 1) :
    pointwiseMul α (pointwiseInv α) = ⟦GenLoop.const⟧ :=
  Quotient.inductionOn α fun p ↦ by
    rw [pointwiseInv_mk, pointwiseMul_mk, GenLoop.pointwiseMul_inv_cancel]

/-- Pointwise group structure on `HomotopyGroup N G 1` for any index type `N` (including
`IsEmpty N`). Kept as an `@[instance_reducible] def` rather than a global `instance` to avoid a
`Group` diamond with `HomotopyGroup.group` when `[DecidableEq N] [Nonempty N]`. -/
@[instance_reducible]
def pointwiseGroup : Group (HomotopyGroup N G 1) where
  mul := pointwiseMul
  one := ⟦GenLoop.const⟧
  inv := pointwiseInv
  mul_assoc := pointwiseMul_assoc
  one_mul := pointwiseMul_const_left
  mul_one := pointwiseMul_const_right
  inv_mul_cancel := pointwiseInv_pointwiseMul_cancel

/-- For an empty index type `N`, `homotopyGroupEquivZerothHomotopyOfIsEmpty N 1` upgrades to a
multiplicative isomorphism between `HomotopyGroup N G 1` (with `pointwiseGroup`) and
`ZerothHomotopy G` (with `ZerothHomotopy.topologicalGroup`). -/
def pointwiseMulEquivZerothHomotopyOfIsEmpty [IsEmpty N] :
    @MulEquiv (HomotopyGroup N G 1) (ZerothHomotopy G)
      pointwiseGroup.toMul ZerothHomotopy.topologicalGroup.toMul :=
  let _ : Group (HomotopyGroup N G 1) := pointwiseGroup
  let _ : Group (ZerothHomotopy G) := ZerothHomotopy.topologicalGroup
  { homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G) with
    map_mul' := fun α β ↦ Quotient.inductionOn₂ α β fun p q ↦ by
      change homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G)
        (pointwiseMul (⟦p⟧ : HomotopyGroup N G 1) ⟦q⟧) =
        ZerothHomotopy.topologicalMul
          (homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G) ⟦p⟧)
          (homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G) ⟦q⟧)
      rw [pointwiseMul_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk,
        homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk,
        ZerothHomotopy.topologicalMul_mk, GenLoop.pointwiseMul_apply] }

/-- Forward evaluation of `pointwiseMulEquivZerothHomotopyOfIsEmpty`. -/
@[simp]
theorem pointwiseMulEquivZerothHomotopyOfIsEmpty_apply [IsEmpty N]
    (α : HomotopyGroup N G 1) :
    pointwiseMulEquivZerothHomotopyOfIsEmpty α =
      homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G) α := by
  rw [pointwiseMulEquivZerothHomotopyOfIsEmpty]; rfl

/-- Inverse evaluation of `pointwiseMulEquivZerothHomotopyOfIsEmpty`. -/
@[simp]
theorem pointwiseMulEquivZerothHomotopyOfIsEmpty_symm_apply [IsEmpty N]
    (c : ZerothHomotopy G) :
    (@MulEquiv.symm (HomotopyGroup N G 1) (ZerothHomotopy G)
      pointwiseGroup.toMul ZerothHomotopy.topologicalGroup.toMul
      pointwiseMulEquivZerothHomotopyOfIsEmpty) c =
      (homotopyGroupEquivZerothHomotopyOfIsEmpty N (1 : G)).symm c := by
  rw [pointwiseMulEquivZerothHomotopyOfIsEmpty]; rfl

/-- Degree-zero multiplicative equivalence `π_ 0 G 1 ≃* ZerothHomotopy G` for the pointwise group
structures on a topological group `G`. -/
def pi0PointwiseMulEquivZerothHomotopy :
    @MulEquiv (π_ 0 G 1) (ZerothHomotopy G)
      pointwiseGroup.toMul ZerothHomotopy.topologicalGroup.toMul :=
  pointwiseMulEquivZerothHomotopyOfIsEmpty (N := Fin 0)

/-- Forward evaluation of `pi0PointwiseMulEquivZerothHomotopy`. -/
@[simp]
theorem pi0PointwiseMulEquivZerothHomotopy_apply (α : π_ 0 G 1) :
    pi0PointwiseMulEquivZerothHomotopy α = pi0EquivZerothHomotopy α := by
  rw [pi0PointwiseMulEquivZerothHomotopy, pointwiseMulEquivZerothHomotopyOfIsEmpty_apply]; rfl

/-- Inverse evaluation of `pi0PointwiseMulEquivZerothHomotopy`. -/
@[simp]
theorem pi0PointwiseMulEquivZerothHomotopy_symm_apply (c : ZerothHomotopy G) :
    (@MulEquiv.symm (π_ 0 G 1) (ZerothHomotopy G)
      pointwiseGroup.toMul ZerothHomotopy.topologicalGroup.toMul
      pi0PointwiseMulEquivZerothHomotopy) c =
      pi0EquivZerothHomotopy.symm c := by
  rw [pi0PointwiseMulEquivZerothHomotopy, pointwiseMulEquivZerothHomotopyOfIsEmpty_symm_apply]; rfl

/-! ### Eckmann--Hilton coincidence and commutativity of `HomotopyGroup N G 1` -/

section EckmannHilton

variable [DecidableEq N] [Nonempty N]

private lemma isUnital_pointwiseMul :
    EckmannHilton.IsUnital (pointwiseMul (N := N) (G := G)) (1 : HomotopyGroup N G 1) where
  left_id := pointwiseMul_const_left
  right_id := pointwiseMul_const_right

private lemma distrib_pointwiseMul_mul (a b c d : HomotopyGroup N G 1) :
    pointwiseMul (a * b) (c * d) = pointwiseMul a c * pointwiseMul b d := by
  let cl : Ω^ N G 1 → HomotopyGroup N G 1 := fun r ↦ ⟦r⟧
  obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep a; obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep b
  obtain ⟨q₁, hq₁⟩ := Quotient.exists_rep c; obtain ⟨q₂, hq₂⟩ := Quotient.exists_rep d
  rw [show a = cl p₁ from hp₁.symm, show b = cl p₂ from hp₂.symm,
    show c = cl q₁ from hq₁.symm, show d = cl q₂ from hq₂.symm]
  let i : N := Classical.arbitrary N
  have hmul : ∀ r s : Ω^ N G 1, cl r * cl s = cl (GenLoop.transAt i s r) :=
    fun r s ↦ HomotopyGroup.mul_spec (i := i) (p := r) (q := s)
  have hpm : ∀ r s : Ω^ N G 1, pointwiseMul (cl r) (cl s) = cl (GenLoop.pointwiseMul r s) :=
    pointwiseMul_mk
  rw [hmul, hmul, hpm, hpm, hpm, hmul, GenLoop.pointwiseMul_transAt]

/-- By the Eckmann--Hilton argument, pointwise multiplication on `HomotopyGroup N G 1` coincides
with cubical loop concatenation for every nonempty index type `N`. -/
theorem pointwiseMul_eq_mul (α β : HomotopyGroup N G 1) : pointwiseMul α β = α * β :=
  congrFun₂ (EckmannHilton.mul isUnital_pointwiseMul EckmannHilton.MulOneClass.isUnital
    distrib_pointwiseMul_mul) α β

/-- Multiplication in `HomotopyGroup N G 1` is commutative for every nonempty index type `N`
(including `Unique N`, where `N` has a single coordinate). -/
theorem mul_comm_of_topologicalGroup (α β : HomotopyGroup N G 1) : α * β = β * α :=
  (EckmannHilton.mul_comm isUnital_pointwiseMul EckmannHilton.MulOneClass.isUnital
    distrib_pointwiseMul_mul).comm α β

/-- Commutative group structure on `HomotopyGroup N G 1` for a topological group `G` and any
nonempty index type `N`, extending `HomotopyGroup.group`. -/
@[instance_reducible]
noncomputable def commGroupOfTopologicalGroup : CommGroup (HomotopyGroup N G 1) :=
  EckmannHilton.commGroup isUnital_pointwiseMul distrib_pointwiseMul_mul

/-- Commutative group structure on the first homotopy group `π_ 1 G 1` of a topological group
`G`. -/
@[instance_reducible]
noncomputable def pi1CommGroupOfTopologicalGroup : CommGroup (π_ 1 G 1) :=
  commGroupOfTopologicalGroup (N := Fin 1) (G := G)

/-- Pointwise inversion on `HomotopyGroup N G 1` coincides with the cubical concatenation inverse
for every nonempty index type `N`. -/
theorem pointwiseInv_eq_inv (α : HomotopyGroup N G 1) : pointwiseInv α = α⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← pointwiseMul_eq_mul, pointwiseInv_pointwiseMul_cancel, mk_const_eq_one])

/-- The pointwise `Group` structure on `HomotopyGroup N G 1` is equal to the cubical concatenation
`Group` structure whenever `N` is nonempty. -/
theorem pointwiseGroup_eq_group : pointwiseGroup (N := N) (G := G) = HomotopyGroup.group N :=
  Group.ext (funext₂ pointwiseMul_eq_mul)

end EckmannHilton

end Pointwise

end HomotopyGroup
