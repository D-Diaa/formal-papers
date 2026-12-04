/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Ring.FormallyRealLevel
public import PaperLib.Algebra.Superalgebra.EvenEndomorphism

import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Formally Real Division Rings and Endomorphism Ring Dichotomy

This module studies formal reality of endomorphism rings `Module.End D V` over a division ring
`D`, establishing the equivalence `IsFormallyReal (Module.End R R) ↔ IsFormallyReal R`, the
rank-`≤ 1` dichotomy for division-ring modules with formally real endomorphism rings, absence of
nonzero nilpotents, ascent-one stabilization, and left multiplications on purely even division
superalgebras.

## Main results

- `PaperLib.RingTheory.DivisionRing.isFormallyReal_end_self_iff`: formal reality of
  `Module.End R R` is equivalent to formal reality of `R`.
- `PaperLib.RingTheory.DivisionRing.divisionRing_end_self_eq_zero_or_isUnit`: every endomorphism
  of a division ring over itself is zero or a unit.
- `PaperLib.RingTheory.DivisionRing.isFormallyReal_divisionRing_noNilpotentEnd`: on a formally
  real division ring `D`, `Module.End D D` is formally real with infinite level, no nonzero
  nilpotents, and every endomorphism has ascent and descent at `1`.
- `PaperLib.RingTheory.DivisionRing.not_isFormallyReal_end_of_two_le_card`: `Module.End D (ι → D)`
  is never formally real when `2 ≤ Fintype.card ι`.
- `PaperLib.RingTheory.DivisionRing.exists_sq_zero_ne_zero_of_linearIndependent_pair`: any
  linearly independent pair in a division-ring module yields a nonzero square-zero endomorphism.
- `PaperLib.RingTheory.DivisionRing.isFormallyReal_end_noNilpotent_and_ascentOne`: if
  `Module.End D V` is formally real, then every endomorphism has ascent and descent at `1` and
  no nonzero nilpotents exist.
- `PaperLib.RingTheory.DivisionRing.purelyEven_formallyReal_divisionAlgebra_leftMul`: left
  multiplications on a purely even formally real division algebra have ascent and descent at `1`
  with no nonzero nilpotents.

## References

- T. Y. Lam, *An introduction to real algebra*, Rocky Mountain Journal of Mathematics 14 (1984),
  767–814.
- N. Jacobson, *Basic Algebra II*, 2nd ed., W. H. Freeman, New York, 1989.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer,
  New York, 1999.

## Tags

formally real ring, division ring, endomorphism ring, nilpotent, ascent, descent
-/

public section

namespace PaperLib.RingTheory.DivisionRing

open PaperLib.Algebra.Ring PaperLib.Algebra.Module PaperLib.Algebra.Superalgebra

private lemma hasAscentAt_and_hasDescentAt_one_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] :
    (0 : Module.End R M).HasAscentAt 1 ∧ (0 : Module.End R M).HasDescentAt 1 := by
  simp [Module.End.hasAscentAt_iff, Module.End.hasDescentAt_iff, pow_succ]

private lemma hasAscentAt_and_hasDescentAt_one_of_bijective {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} (hbij : Function.Bijective T) :
    T.HasAscentAt 1 ∧ T.HasDescentAt 1 := by
  have h0a : T.HasAscentAt 0 := (Module.End.ascent_le_natCast_iff T 0).mp (by
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Module.End.ascent_eq_zero_iff]
    exact LinearMap.ker_eq_bot.mpr hbij.1)
  have h0d : T.HasDescentAt 0 := (Module.End.descent_le_natCast_iff T 0).mp (by
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Module.End.descent_eq_zero_iff]
    exact LinearMap.range_eq_top.mpr hbij.2)
  exact ⟨h0a.mono (Nat.zero_le 1), h0d.mono (Nat.zero_le 1)⟩

section DivisionRingEndomorphisms

/-- `Module.End R R` is formally real if and only if `R` is formally real, via
`RingEquiv.moduleEndSelf : Rᵐᵒᵖ ≃+* Module.End R R`. -/
theorem isFormallyReal_end_self_iff (R : Type*) [Ring R] :
    IsFormallyReal (Module.End R R) ↔ IsFormallyReal R := by
  rw [← (RingEquiv.moduleEndSelf R).isFormallyReal_iff, isFormallyReal_mulOpposite_iff]

/-- Every endomorphism of a division ring $D$ over itself is either $0$ or a unit. -/
theorem divisionRing_end_self_eq_zero_or_isUnit {D : Type*} [DivisionRing D]
    (T : Module.End D D) : T = 0 ∨ IsUnit T := by
  by_cases h1 : T 1 = 0
  · left
    refine LinearMap.ext fun x ↦ ?_
    have hx : T x = T (x • (1 : D)) := by rw [smul_eq_mul, mul_one]
    rw [hx, map_smul, h1, smul_zero, LinearMap.zero_apply]
  · right
    have hu : IsUnit ((RingEquiv.moduleEndSelf D).symm T) := by
      rw [RingEquiv.moduleEndSelf_symm_apply]
      exact (IsUnit.mk0 (T 1) h1).op
    have hunit := hu.map (RingEquiv.moduleEndSelf D : Dᵐᵒᵖ →+* Module.End D D)
    rwa [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at hunit

/-- **Formally real division ring endomorphism theorem**: for any formally real division ring $D$,
$\mathrm{End}_D(D)$ is both formally real and semireal with infinite level
`Ring.level (Module.End D D) = ⊤`, admits no nonzero nilpotent endomorphisms, and every
$T \in \mathrm{End}_D(D)$ has ascent and descent at $1$. -/
theorem isFormallyReal_divisionRing_noNilpotentEnd {D : Type*} [DivisionRing D]
    [IsFormallyReal D] :
    IsFormallyReal (Module.End D D) ∧
      IsSemireal (Module.End D D) ∧
      Ring.level (Module.End D D) = ⊤ ∧
      (∀ T : Module.End D D, IsNilpotent T → T = 0) ∧
      (∀ T : Module.End D D, T.HasAscentAt 1 ∧ T.HasDescentAt 1) := by
  have hfr : IsFormallyReal (Module.End D D) := (isFormallyReal_end_self_iff D).mpr inferInstance
  have : IsFormallyReal (Module.End D D) := hfr
  have hsr : IsSemireal (Module.End D D) := IsFormallyReal.toIsSemireal
  have hlvl : Ring.level (Module.End D D) = ⊤ :=
    Ring.level_eq_top_iff_isSemireal.mpr hsr
  have hnil : ∀ T : Module.End D D, IsNilpotent T → T = 0 := fun _ hT ↦ IsNilpotent.eq_zero hT
  have hasc : ∀ T : Module.End D D, T.HasAscentAt 1 ∧ T.HasDescentAt 1 := fun T ↦ by
    rcases divisionRing_end_self_eq_zero_or_isUnit T with rfl | ⟨u, rfl⟩
    · exact hasAscentAt_and_hasDescentAt_one_zero
    · exact hasAscentAt_and_hasDescentAt_one_of_bijective
        (LinearMap.GeneralLinearGroup.toLinearEquiv u).bijective
  exact ⟨hfr, hsr, hlvl, hnil, hasc⟩

/-- Over any division ring $D$ and finite index set $\iota$ with $2 \le |\iota|$, the endomorphism
ring $\mathrm{End}_D(\iota \to D)$ is never formally real, via `LinearMap.toMatrixRight'`. -/
theorem not_isFormallyReal_end_of_two_le_card {ι D : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) [DivisionRing D] :
    ¬ IsFormallyReal (Module.End D (ι → D)) := by
  classical
  let e : Module.End D (ι → D) ≃+* (Matrix ι ι D)ᵐᵒᵖ :=
    { toFun := fun f ↦ MulOpposite.op (LinearMap.toMatrixRight' f)
      invFun := fun A ↦ Matrix.toLinearMapRight' A.unop
      left_inv := fun f ↦
        (LinearMap.toMatrixRight' : Module.End D (ι → D) ≃ₗ[Dᵐᵒᵖ] _).symm_apply_apply f
      right_inv := fun A ↦ by
        apply MulOpposite.unop_injective
        exact (LinearMap.toMatrixRight' : Module.End D (ι → D) ≃ₗ[Dᵐᵒᵖ] _).apply_symm_apply A.unop
      map_mul' := fun f g ↦ by
        apply MulOpposite.unop_injective
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
          MulOpposite.unop_op, Module.End.mul_eq_comp, LinearMap.toMatrixRight'_comp]
      map_add' := fun f g ↦ by
        apply MulOpposite.unop_injective
        simp }
  rw [e.isFormallyReal_iff, isFormallyReal_mulOpposite_iff]
  exact Matrix.not_isFormallyReal hι

/-- Over any division ring $D$, any linearly independent pair $(v_0, v_1)$ in a left $D$-module
$V$ generates a nonzero endomorphism $N \in \mathrm{End}_D(V)$ with $N^2 = 0$. -/
theorem exists_sq_zero_ne_zero_of_linearIndependent_pair {D V : Type*} [DivisionRing D]
    [AddCommGroup V] [Module D V] {v₀ v₁ : V} (hli : LinearIndependent D ![v₀, v₁]) :
    ∃ N : Module.End D V, N ≠ 0 ∧ N ^ 2 = 0 := by
  let S : Submodule D V := Submodule.span D (Set.range ![v₀, v₁])
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  let b : Module.Basis (Fin 2) D S := Module.Basis.span hli
  let eS : S ≃ₗ[D] (Fin 2 → D) := b.equivFun
  let eV : V ≃ₗ[D] S × W := (S.prodEquivOfIsCompl W hSW).symm
  let N₀ : Module.End D S :=
    eS.symm.conjRingEquiv (Module.End.nilpotentShift : Module.End D (Fin 2 → D))
  let N : Module.End D V := eV.symm.conjRingEquiv (N₀.prodMap (0 : Module.End D W))
  have hN_sq : N ^ 2 = 0 := by
    have h0 : N₀ ^ 2 = 0 := by
      dsimp only [N₀]
      rw [← map_pow eS.symm.conjRingEquiv, Module.End.nilpotentShift_sq, map_zero]
    have hp : (N₀.prodMap (0 : Module.End D W)) ^ 2 = 0 := by
      rw [LinearMap.prodMap_pow, h0, zero_pow (by decide), LinearMap.prodMap_zero]
    dsimp only [N]
    rw [← map_pow eV.symm.conjRingEquiv, hp, map_zero]
  have hN_v1 : N v₁ = v₀ := by
    have hv1_mem : v₁ ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hb1 : b 1 = ⟨v₁, hv1_mem⟩ := Module.Basis.span_apply hli 1
    have hb0 : b 0 = ⟨v₀, Submodule.subset_span ⟨0, rfl⟩⟩ := Module.Basis.span_apply hli 0
    have heS1 : eS ⟨v₁, hv1_mem⟩ = fun i : Fin 2 ↦ if i = 1 then (1 : D) else 0 := by
      ext i
      rw [← hb1]
      change b.equivFun (b 1) i = _
      rw [Module.Basis.equivFun_self]
      fin_cases i <;> simp
    have hshift : Module.End.nilpotentShift (eS ⟨v₁, hv1_mem⟩) = eS (b 0) := by
      rw [heS1]
      ext i
      change Module.End.nilpotentShift (fun j : Fin 2 ↦ if j = 1 then (1 : D) else 0) i =
        b.equivFun (b 0) i
      rw [Module.End.nilpotentShift_def, Module.Basis.equivFun_self]
      fin_cases i <;> simp
    have hN0_v1 : N₀ ⟨v₁, hv1_mem⟩ = b 0 := by
      dsimp only [N₀]
      change eS.symm (Module.End.nilpotentShift (eS.symm.symm ⟨v₁, hv1_mem⟩)) = b 0
      rw [LinearEquiv.symm_symm, hshift, eS.symm_apply_apply]
    have heVv1 : eV v₁ = (⟨v₁, hv1_mem⟩, 0) := by
      rw [← LinearEquiv.eq_symm_apply]
      change v₁ = (S.prodEquivOfIsCompl W hSW) (⟨v₁, hv1_mem⟩, 0)
      simp
    dsimp only [N]
    change eV.symm ((N₀.prodMap (0 : Module.End D W)) (eV.symm.symm v₁)) = v₀
    rw [LinearEquiv.symm_symm, heVv1, LinearMap.prodMap_apply, hN0_v1, LinearMap.zero_apply]
    change (S.prodEquivOfIsCompl W hSW) (b 0, 0) = v₀
    simp [hb0]
  have hv0_ne : v₀ ≠ 0 := hli.ne_zero 0
  have hN_ne : N ≠ 0 := fun h ↦ by
    have h0 : N v₁ = 0 := by rw [h, LinearMap.zero_apply]
    exact hv0_ne (hN_v1.symm.trans h0)
  exact ⟨N, hN_ne, hN_sq⟩

/-- For an arbitrary (possibly infinite-dimensional) left $D$-module $V$ over a division ring $D$,
if $\mathrm{End}_D(V)$ is formally real, then no nonzero nilpotent endomorphism exists on $V$,
every two vectors in $V$ are linearly dependent, and every $T \in \mathrm{End}_D(V)$ has both
ascent and descent at $1$. -/
theorem isFormallyReal_end_noNilpotent_and_ascentOne {D V : Type*} [DivisionRing D]
    [AddCommGroup V] [Module D V] [IsFormallyReal (Module.End D V)] (T : Module.End D V) :
    (IsNilpotent T → T = 0) ∧ T.HasAscentAt 1 ∧ T.HasDescentAt 1 := by
  have hnil : IsNilpotent T → T = 0 := IsNilpotent.eq_zero
  have hdep : ∀ v₀ v₁ : V, ¬ LinearIndependent D ![v₀, v₁] := fun v₀ v₁ hli ↦ by
    obtain ⟨N, hN_ne, hN_sq⟩ := exists_sq_zero_ne_zero_of_linearIndependent_pair hli
    exact hN_ne (IsNilpotent.eq_zero ⟨2, hN_sq⟩)
  have hscale : ∀ {c₀ c₁ : D} {w₀ w₁ : V}, c₀ ≠ 0 → c₀ • w₀ + c₁ • w₁ = 0 →
      w₀ = (-c₀⁻¹ * c₁) • w₁ := by
    intro c₀ c₁ w₀ w₁ hc₀ hw
    have hsol : c₀ • w₀ = -(c₁ • w₁) := eq_neg_of_add_eq_zero_left hw
    calc
      w₀ = (1 : D) • w₀ := (one_smul D w₀).symm
      _ = (c₀⁻¹ * c₀) • w₀ := by rw [inv_mul_cancel₀ hc₀]
      _ = c₀⁻¹ • (c₀ • w₀) := mul_smul _ _ _
      _ = c₀⁻¹ • (-(c₁ • w₁)) := by rw [hsol]
      _ = (-c₀⁻¹ * c₁) • w₁ := by rw [smul_neg, smul_smul, ← neg_smul, ← neg_mul]
  have hT_cases : T = 0 ∨ Function.Bijective T := by
    by_cases h0 : T = 0
    · exact Or.inl h0
    · right
      obtain ⟨z, hz⟩ : ∃ z : V, T z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (LinearMap.ext hall)
      have hpair : ∀ u : V, ∃ c : D, u = c • z ∨ z = c • u := fun u ↦ by
        have hnli := hdep u z
        rw [Fintype.linearIndependent_iff] at hnli
        push Not at hnli
        obtain ⟨g, hg, i, hi⟩ := hnli
        rw [Fin.sum_univ_two] at hg
        fin_cases i
        · exact ⟨_, Or.inl (hscale hi hg)⟩
        · exact ⟨_, Or.inr (hscale hi ((add_comm _ _).trans hg))⟩
      have hinj : Function.Injective T := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        rcases hpair u with ⟨c, rfl | hzu⟩
        · rw [map_smul] at hu
          rcases smul_eq_zero.mp hu with rfl | hz0
          · simp
          · exact absurd hz0 hz
        · exfalso
          exact hz (by rw [hzu, map_smul, hu, smul_zero])
      have hsurj : Function.Surjective T := fun y ↦ by
        have hnli := hdep y (T z)
        rw [Fintype.linearIndependent_iff] at hnli
        push Not at hnli
        obtain ⟨g, hg, i, hi⟩ := hnli
        rw [Fin.sum_univ_two] at hg
        have hg0_ne : g 0 ≠ 0 := by
          fin_cases i
          · exact hi
          · intro hg0
            rw [hg0, zero_smul, zero_add] at hg
            rcases smul_eq_zero.mp hg with hg1 | htz0
            · exact hi hg1
            · exact hz htz0
        refine ⟨(-(g 0)⁻¹ * g 1) • z, ?_⟩
        rw [map_smul]
        exact (hscale hg0_ne hg).symm
      exact ⟨hinj, hsurj⟩
  refine ⟨hnil, ?_⟩
  rcases hT_cases with rfl | hbij
  · exact hasAscentAt_and_hasDescentAt_one_zero
  · exact hasAscentAt_and_hasDescentAt_one_of_bijective hbij

/-- For any commutative field `K` and formally real division $K$-algebra $D$, the purely even
superalgebra `(D, purelyEvenGrading K D, LinearMap.mul K D)` is associative, `D` has infinite
level `Ring.level D = ⊤`, and every left multiplication `LinearMap.leftMul (LinearMap.mul K D) a`
is either `0` or invertible (hence has `HasAscentAt 1` and `HasDescentAt 1`, with no nonzero
nilpotents). -/
theorem purelyEven_formallyReal_divisionAlgebra_leftMul {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [IsFormallyReal D] (a : D) :
    Superalgebra.IsAssociativeSuper (Superalgebra.purelyEvenGrading K D) (LinearMap.mul K D) ∧
      Ring.level D = ⊤ ∧
      (IsNilpotent (LinearMap.leftMul (LinearMap.mul K D) a) → a = 0) ∧
      (LinearMap.leftMul (LinearMap.mul K D) a).HasAscentAt 1 ∧
      (LinearMap.leftMul (LinearMap.mul K D) a).HasDescentAt 1 := by
  have hass := (isAssociativeSuper_purelyEven_algMul (R := K) (A := D)).1
  have hlvl : Ring.level D = ⊤ := ringLevel_eq_top_of_isFormallyReal
  have hnil : IsNilpotent (LinearMap.leftMul (LinearMap.mul K D) a) → a = 0 := fun hn ↦ by
    rw [isNilpotent_leftMul_alg_iff] at hn
    exact IsNilpotent.eq_zero hn
  have h1 : (LinearMap.leftMul (LinearMap.mul K D) a).HasAscentAt 1 ∧
      (LinearMap.leftMul (LinearMap.mul K D) a).HasDescentAt 1 := by
    by_cases ha0 : a = 0
    · subst ha0
      rw [LinearMap.leftMul_zero]
      exact hasAscentAt_and_hasDescentAt_one_zero
    · refine hasAscentAt_and_hasDescentAt_one_of_bijective ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · exact mul_left_cancel₀ ha0 hxy
      · refine ⟨a⁻¹ * y, ?_⟩
        change a * (a⁻¹ * y) = y
        rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  exact ⟨hass, hlvl, hnil, h1⟩

end DivisionRingEndomorphisms

end PaperLib.RingTheory.DivisionRing

end
