module

public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Kernel-Image Separation for `𝔰𝔩₂`-Modules

This module establishes the uniform kernel-image separation theorem for finite-dimensional
`𝔰𝔩₂`-modules over any field `F` of characteristic zero (`IsSl2Triple.exists_ker_map_separation`),
simultaneous adjoint and module semisimplicity
(`IsSl2Triple.exists_ad_semisimple_ker_map_separation`), specialization to
`LieAlgebra.SpecialLinear.sl (Fin 2) F` (`LieAlgebra.SpecialLinear.exists_sl2_ker_map_separation`),
and positive/negative witnesses on `TauCeti.Sl2Std ℚ 2` (`TauCeti.Sl2Std.ker_map_separation_two`,
`TauCeti.Sl2Std.ker_map_self_ne_bot_two`).
-/

public section

namespace IsSl2Triple

open LieAlgebra LieModule Module

section SemisimpleSplitting

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma mapsTo_ker_of_commute {S A : Module.End F V} (h : Commute S A) :
    ∀ x ∈ LinearMap.ker S, A x ∈ LinearMap.ker S := fun x hx ↦ by
  rw [LinearMap.mem_ker] at hx ⊢; rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp, hx, map_zero]

private lemma mapsTo_range_of_commute {S A : Module.End F V} (h : Commute S A) :
    ∀ x ∈ LinearMap.range S, A x ∈ LinearMap.range S := by
  rintro _ ⟨y, rfl⟩; exact ⟨A y, by rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]⟩

variable [FiniteDimensional F V]

private lemma isCompl_ker_range_of_isSemisimple {S : Module.End F V} (hS : S.IsSemisimple) :
    IsCompl (LinearMap.ker S) (LinearMap.range S) := by
  have hk : LinearMap.ker (S ^ 2) = LinearMap.ker S := by
    have := hS.isFinitelySemisimple.genEigenspace_eq_eigenspace 0
      (k := ((2 : ℕ) : ℕ∞)) (by norm_num)
    rwa [Module.End.genEigenspace_zero_nat, Module.End.eigenspace_zero] at this
  refine (Submodule.isCompl_iff_disjoint _ _
    (by have := LinearMap.finrank_range_add_finrank_ker S; omega)).mpr ?_
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, rfl⟩
  exact LinearMap.mem_ker.mp (hk ▸ show y ∈ LinearMap.ker (S ^ 2) by
    rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hx)

private noncomputable def restrictRangeEquiv {S : Module.End F V} (hS : S.IsSemisimple) :
    LinearMap.range S ≃ₗ[F] LinearMap.range S := by
  refine LinearEquiv.ofBijective (S.restrict (mapsTo_range_of_commute (Commute.refl S))) ?_
  have hinj : Function.Injective (S.restrict (mapsTo_range_of_commute (Commute.refl S))) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    exact fun x hx ↦ Subtype.ext ((isCompl_ker_range_of_isSemisimple hS).disjoint.le_bot
      ⟨by simpa [LinearMap.mem_ker] using congrArg Subtype.val (LinearMap.mem_ker.mp hx), x.2⟩)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

variable [CharZero F]

private lemma exists_ne_zero_ker_add_smul_eq_inf {S H : Module.End F V}
    (hS : S.IsSemisimple) (hSH : Commute S H) :
    ∃ t₀ : F, t₀ ≠ 0 ∧ LinearMap.ker (S + t₀ • H) = LinearMap.ker S ⊓ LinearMap.ker H := by
  have hcompl := isCompl_ker_range_of_isSemisimple hS
  let S₁ := restrictRangeEquiv hS
  let H₁ : Module.End F (LinearMap.range S) := H.restrict (mapsTo_range_of_commute hSH)
  let B : Module.End F (LinearMap.range S) := S₁.symm.toLinearMap ∘ₗ H₁
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    (B.finite_hasEigenvalue.union (Set.finite_singleton 0)).toFinset
  rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hμ
  obtain ⟨hBeig, hμ0⟩ := hμ
  refine ⟨-μ⁻¹, neg_ne_zero.mpr (inv_ne_zero hμ0), le_antisymm ?_ fun v hv ↦ by
    rw [LinearMap.mem_ker]; simp [LinearMap.mem_ker.mp hv.1, LinearMap.mem_ker.mp hv.2]⟩
  intro v hv; rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] at hv
  set v₀ := (LinearMap.ker S).projection (LinearMap.range S) hcompl v
  set v₁ := (LinearMap.range S).projection (LinearMap.ker S) hcompl.symm v
  have hvdecomp : v₀ + v₁ = v := Submodule.projection_add_projection_eq_self hcompl v
  have hHv₀ := mapsTo_ker_of_commute hSH v₀ (Submodule.projection_apply_mem hcompl v)
  have hHv₁ := mapsTo_range_of_commute hSH v₁ (Submodule.projection_apply_mem hcompl.symm v)
  have hsum : (-μ⁻¹ • H v₀) + (S v₁ + -μ⁻¹ • H v₁) = 0 := by
    rw [← hv, ← hvdecomp, map_add, map_add, smul_add,
      LinearMap.mem_ker.mp (Submodule.projection_apply_mem hcompl v), zero_add]; abel
  have h₁ : S v₁ + -μ⁻¹ • H v₁ = 0 := hcompl.symm.disjoint.le_bot
    ⟨(LinearMap.range S).add_mem (LinearMap.mem_range_self S v₁)
      ((LinearMap.range S).smul_mem _ hHv₁),
     eq_neg_of_add_eq_zero_right hsum ▸ (LinearMap.ker S).neg_mem
      ((LinearMap.ker S).smul_mem _ hHv₀)⟩
  have hHv₀_zero : H v₀ = 0 := (smul_eq_zero.mp (by rwa [h₁, add_zero] at hsum)).resolve_left
    (neg_ne_zero.mpr (inv_ne_zero hμ0))
  let w₁ : LinearMap.range S := ⟨v₁, Submodule.projection_apply_mem hcompl.symm v⟩
  have hSw₁ : S₁ w₁ = μ⁻¹ • H₁ w₁ := by
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left (Subtype.ext h₁ : S₁ w₁ + -μ⁻¹ • H₁ w₁ = 0)
  have hBw₁ : B w₁ = μ • w₁ := by
    have h3 : w₁ = μ⁻¹ • B w₁ := by
      have := congrArg S₁.symm hSw₁
      simpa [B] using this
    calc B w₁ = (μ * μ⁻¹) • B w₁ := by rw [mul_inv_cancel₀ hμ0, one_smul]
      _ = μ • w₁ := by rw [mul_smul, ← h3]
  have hv₁0 : v₁ = 0 := congrArg Subtype.val <| by_contra fun hw₁ne ↦ hBeig
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hBw₁, hw₁ne⟩)
  rw [← hvdecomp, hv₁0, add_zero]
  exact ⟨Submodule.projection_apply_mem hcompl v, LinearMap.mem_ker.mpr hHv₀_zero⟩

end SemisimpleSplitting

section ExpAndInvariants

attribute [local instance 100] LieRing.ofAssociativeRing

@[instance_reducible]
private noncomputable def instAlgebraRatEnd (F V : Type*) [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] : Algebra ℚ (Module.End F V) :=
  Algebra.restrictScalars ℚ F (Module.End F V)

attribute [local instance] instAlgebraRatEnd

variable {F L V : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V] {h e f : L}

private lemma commute_exp_of_commute {A B : Module.End F V} (hAB : Commute A B)
    (hB : IsNilpotent B) : Commute A (IsNilpotent.exp B) := by
  obtain ⟨k, hk⟩ := hB; rw [IsNilpotent.exp_eq_sum hk]
  exact Commute.sum_right _ _ _ fun i _ ↦ (hAB.pow_right i).smul_right _

variable [FiniteDimensional F V]

private lemma exp_toEnd_f_conj_toEnd_h (t : IsSl2Triple h e f) :
    IsNilpotent.exp (toEnd F L V f) * toEnd F L V h * IsNilpotent.exp (-toEnd F L V f) =
      toEnd F L V (h + (2 : F) • f) := by
  let _ : LieAlgebra ℚ (Module.End F V) :=
    { lie_smul := fun q x y ↦ lie_smul (algebraMap ℚ F q) x y }
  rw [← TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := F) t.isNilpotent_toEnd_f]
  have hfh : ⁅toEnd F L V f, toEnd F L V h⁆ = (2 : F) • toEnd F L V f := by
    rw [← LieHom.map_lie, ← lie_skew, t.lie_lie_smul_f F, neg_neg, map_smul]
  rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by rw [hfh, lie_smul, lie_self, smul_zero]),
    hfh, map_add, map_smul]

private lemma ker_add_toEnd_conj_f (t : IsSl2Triple h e f) {S : Module.End F V}
    (hSf : Commute S (toEnd F L V f)) (t₀ : F) :
    LinearMap.ker (S + toEnd F L V (t₀ • (h + (2 : F) • f))) =
      (LinearMap.ker (S + toEnd F L V (t₀ • h))).map (IsNilpotent.exp (toEnd F L V f)) := by
  have hf_nil : IsNilpotent (toEnd F L V f) := t.isNilpotent_toEnd_f
  let u : (Module.End F V)ˣ := TauCeti.nilpotentExpUnit hf_nil
  have hSu : Commute S (u : Module.End F V) :=
    TauCeti.coe_nilpotentExpUnit hf_nil ▸ commute_exp_of_commute hSf hf_nil
  have hconj : (u : Module.End F V) * (S + toEnd F L V (t₀ • h)) * (↑u⁻¹ : Module.End F V) =
      S + toEnd F L V (t₀ • (h + (2 : F) • f)) := by
    rw [mul_add, add_mul, show (u : Module.End F V) * S * (↑u⁻¹ : Module.End F V) = S by
        rw [← hSu.eq, mul_assoc, Units.mul_inv, mul_one],
      show (u : Module.End F V) * toEnd F L V (t₀ • h) * (↑u⁻¹ : Module.End F V) =
          toEnd F L V (t₀ • (h + (2 : F) • f)) by
        rw [map_smul, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          TauCeti.coe_nilpotentExpUnit, TauCeti.coe_inv_nilpotentExpUnit,
          t.exp_toEnd_f_conj_toEnd_h]]
  ext x; rw [Submodule.mem_map, LinearMap.mem_ker]
  refine ⟨fun hx ↦ ⟨(↑u⁻¹ : Module.End F V) x, LinearMap.mem_ker.mpr ?_, ?_⟩, fun ⟨w, hw, hw'⟩ ↦ ?_⟩
  · have hu_inj : Function.Injective (u : Module.End F V) := fun a b hab ↦ by
      simpa [← mul_apply_eq_comp] using congrArg (↑u⁻¹ : Module.End F V) hab
    have hx' : ((u : Module.End F V) * (S + toEnd F L V (t₀ • h)) * (↑u⁻¹ : Module.End F V)) x =
        0 := by rwa [hconj]
    exact hu_inj (by rw [map_zero]; simpa [mul_assoc, mul_apply_eq_comp] using hx')
  · rw [← TauCeti.coe_nilpotentExpUnit hf_nil, ← mul_apply_eq_comp, Units.mul_inv,
      one_apply_eq_self]
  · rw [← hw', ← hconj, ← TauCeti.coe_nilpotentExpUnit hf_nil, ← mul_apply_eq_comp, mul_assoc,
      Units.inv_mul, mul_one, mul_apply_eq_comp, LinearMap.mem_ker.mp hw, map_zero]

/-- The Cartan element `h` of an `𝔰𝔩₂`-triple acts semisimply on every finite-dimensional module
in characteristic zero. -/
theorem isSemisimple_toEnd_h (t : IsSl2Triple h e f) : (toEnd F L V h).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (TauCeti.iSup_eigenspace_toEnd_eq_top (M := V) t)

/-- The `exp (ad f)`-conjugate `h + 2 • f` of `h` acts semisimply on every finite-dimensional
module in characteristic zero. -/
theorem isSemisimple_toEnd_h_add_two_f (t : IsSl2Triple h e f) :
    (toEnd F L V (h + (2 : F) • f)).IsSemisimple := by
  have hf_nil : IsNilpotent (toEnd F L V f) := t.isNilpotent_toEnd_f
  let u : (Module.End F V)ˣ := TauCeti.nilpotentExpUnit hf_nil
  let eu : V ≃ₗ[F] V := LinearMap.GeneralLinearGroup.toLinearEquiv u
  have heq : eu.toLinearMap ∘ₗ toEnd F L V h =
      toEnd F L V (h + (2 : F) • f) ∘ₗ eu.toLinearMap := by
    change (u : Module.End F V) * toEnd F L V h =
      toEnd F L V (h + (2 : F) • f) * (u : Module.End F V)
    rw [← t.exp_toEnd_f_conj_toEnd_h, ← TauCeti.coe_nilpotentExpUnit hf_nil,
      ← TauCeti.coe_inv_nilpotentExpUnit hf_nil, mul_assoc, Units.inv_mul, mul_one]
  exact (eu.isSemisimple_iff (toEnd F L V h) (toEnd F L V (h + (2 : F) • f)) heq).mp
    t.isSemisimple_toEnd_h

private lemma lie_f_eq_zero_of_lie_h_eq_zero_of_lie_e_eq_zero (t : IsSl2Triple h e f) {u : V}
    (hh : (toEnd F L V h) u = 0) (he : ⁅e, u⁆ = 0) : ⁅f, u⁆ = 0 := by
  rw [toEnd_apply_apply] at hh; by_contra hfu
  let hp : t.HasPrimitiveVectorWith ⁅f, u⁆ (-2 : F) :=
    { ne_zero := hfu
      lie_h := by rw [leibniz_lie, t.lie_h_f_nsmul, hh, lie_zero, add_zero, neg_lie, two_nsmul,
        add_lie, neg_smul, two_smul, neg_add]
      lie_e := by rw [leibniz_lie, t.lie_e_f, hh, he, lie_zero, zero_add] }
  obtain ⟨n, hn⟩ := hp.exists_nat
  have : (-2 : ℤ) = (n : ℤ) := by exact_mod_cast hn
  omega

private lemma eq_zero_of_lie_h_eq_two_smul_of_lie_f_eq_zero (t : IsSl2Triple h e f) {w : V}
    (hh : ⁅h, w⁆ = (2 : F) • w) (hf : ⁅f, w⁆ = 0) : w = 0 := by
  by_contra hw
  let t_op : IsSl2Triple (-h) f e :=
    { h_ne_zero := neg_ne_zero.mpr t.h_ne_zero, lie_e_f := by rw [← lie_skew, t.lie_e_f]
      lie_h_e_nsmul := by rw [neg_lie, t.lie_h_f_nsmul, neg_neg]
      lie_h_f_nsmul := by rw [neg_lie, t.lie_h_e_nsmul] }
  let hp : t_op.HasPrimitiveVectorWith w (-2 : F) :=
    { ne_zero := hw, lie_h := by rw [neg_lie, hh, neg_smul], lie_e := hf }
  obtain ⟨n, hn⟩ := hp.exists_nat
  have : (-2 : ℤ) = (n : ℤ) := by exact_mod_cast hn
  omega

end ExpAndInvariants

section KillingSplitting

private lemma isCompl_maxTrivSubmodule_lie_top {K' L' U : Type*} [Field K'] [CharZero K']
    [LieRing L'] [LieAlgebra K' L'] [LieAlgebra.IsKilling K' L']
    [AddCommGroup U] [Module K' U] [LieRingModule L' U] [LieModule K' L' U]
    [FiniteDimensional K' U] :
    IsCompl (LieModule.maxTrivSubmodule K' L' U)
      ⁅(⊤ : LieIdeal K' L'), (⊤ : LieSubmodule K' L' U)⁆ := by
  obtain ⟨Q, hQ⟩ := TauCeti.exists_isCompl_of_isKilling (LieModule.maxTrivSubmodule K' L' U)
  have hle : ⁅(⊤ : LieIdeal K' L'), (⊤ : LieSubmodule K' L' U)⁆ ≤ Q := by
    rw [← hQ.sup_eq_top, LieSubmodule.lie_sup, LieModule.ideal_oper_maxTrivSubmodule_eq_bot,
      bot_sup_eq]
    exact LieSubmodule.lie_le_right _ _
  have hQle : Q ≤ ⁅(⊤ : LieIdeal K' L'), (⊤ : LieSubmodule K' L' U)⁆ := by
    set B := ⁅(⊤ : LieIdeal K' L'), Q⁆
    obtain ⟨C, hC⟩ := TauCeti.exists_isCompl_of_isKilling (B.comap Q.incl)
    have htriv : C.map Q.incl ≤ LieModule.maxTrivSubmodule K' L' U := by
      intro w hw; rw [LieSubmodule.mem_map] at hw; obtain ⟨q, hq, rfl⟩ := hw
      rw [LieSubmodule.incl_apply, LieModule.mem_maxTrivSubmodule]
      intro x
      have hxB : ⁅x, q⁆ ∈ B.comap Q.incl := by
        rw [LieSubmodule.mem_comap, LieSubmodule.incl_apply, LieSubmodule.coe_bracket]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) q.2
      exact by simpa [LieSubmodule.coe_bracket] using
        congrArg Subtype.val (hC.disjoint.le_bot ⟨hxB, C.lie_mem hq⟩)
    have hCbot : C = ⊥ := eq_bot_iff.mpr fun q hq ↦ Subtype.ext <|
      hQ.symm.disjoint.le_bot ⟨q.2, htriv (LieSubmodule.mem_map_of_mem hq)⟩
    have hBtop : B.comap Q.incl = ⊤ := by simpa [hCbot] using hC.sup_eq_top
    intro u hu
    exact LieSubmodule.mono_lie_right _ le_top
      (by simpa [LieSubmodule.mem_comap] using
        (hBtop.symm ▸ trivial : (⟨u, hu⟩ : Q) ∈ B.comap Q.incl))
  rwa [le_antisymm hle hQle]

end KillingSplitting

section MainSeparation

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] instAlgebraRatEnd

variable {F L V : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V] [FiniteDimensional F V]
  {h e f : L}

omit [CharZero F] [FiniteDimensional F V] in
private lemma commute_toEnd_apply {T : Module.End F V} {x : L}
    (hTx : Commute T (toEnd F L V x)) (m : V) : T ⁅x, m⁆ = ⁅x, T m⁆ := by
  simpa only [mul_apply_eq_comp, toEnd_apply_apply] using DFunLike.congr_fun hTx.eq m

omit [FiniteDimensional F V] in
private lemma lie_pow_f_mem_eigenspace_neg_two_mul (t : IsSl2Triple h e f) {u : V}
    (hu : u ∈ (toEnd F L V h).eigenspace 0) (i : ℕ) :
    ((toEnd F L V f ^ i) u) ∈ (toEnd F L V h).eigenspace (-(2 : F) * i) := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    convert TauCeti.lie_mem_eigenspace_sub_two t ih using 2; push_cast; ring

private noncomputable def weightProj (t : IsSl2Triple h e f) (m : ℤ) :
    V →ₗ[F] (toEnd F L V h).eigenspace (m : F) :=
  TauCeti.internalProjection ((toEnd F L V h).eigenspaces_iSupIndep.comp Int.cast_injective)
    (TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (M := V) t) m

private lemma weightProj_eq_self (t : IsSl2Triple h e f) {m : ℤ} {v : V}
    (hv : v ∈ (toEnd F L V h).eigenspace (m : F)) :
    (t.weightProj (F := F) (V := V) m v : V) = v := by
  unfold weightProj
  exact congrArg Subtype.val (TauCeti.internalProjection_apply_of_mem
    ((toEnd F L V h).eigenspaces_iSupIndep.comp Int.cast_injective)
    (TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (M := V) t) hv)

private lemma weightProj_eq_zero (t : IsSl2Triple h e f) {m k : ℤ} (hmk : k ≠ m) {v : V}
    (hv : v ∈ (toEnd F L V h).eigenspace (k : F)) :
    t.weightProj (F := F) (V := V) m v = 0 := by
  unfold weightProj
  exact TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne
    ((toEnd F L V h).eigenspaces_iSupIndep.comp Int.cast_injective)
    (TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (M := V) t) hmk hv

omit [CharZero F] in
private lemma eq_lie_e_of_mem_ker_map {S T : Module.End F V} (hS : S.IsSemisimple)
    (hSe : Commute S (toEnd F L V e)) (hST : Commute S T) (hTe : Commute T (toEnd F L V e))
    {y : V} (hy_kerS : y ∈ LinearMap.ker S) (hyT : y ∈ (LinearMap.ker T).map (S + toEnd F L V e)) :
    ∃ w₀ ∈ LinearMap.ker S, y = ⁅e, w₀⁆ ∧ T y = 0 := by
  obtain ⟨w, hwT, rfl⟩ := Submodule.mem_map.mp hyT
  have hScompl := isCompl_ker_range_of_isSemisimple hS
  set w₀ := (LinearMap.ker S).projection (LinearMap.range S) hScompl w
  set w₁ := (LinearMap.range S).projection (LinearMap.ker S) hScompl.symm w
  have hw_decomp : w₀ + w₁ = w := Submodule.projection_add_projection_eq_self hScompl w
  have hw₀_kerS : w₀ ∈ LinearMap.ker S := Submodule.projection_apply_mem hScompl w
  have hw₁_ranS : w₁ ∈ LinearMap.range S := Submodule.projection_apply_mem hScompl.symm w
  have hSew₀_kerS : (S + toEnd F L V e) w₀ ∈ LinearMap.ker S := by
    rw [LinearMap.add_apply, LinearMap.mem_ker.mp hw₀_kerS, zero_add]
    exact mapsTo_ker_of_commute hSe w₀ hw₀_kerS
  have hSew₁_zero : (S + toEnd F L V e) w₁ = 0 := hScompl.symm.disjoint.le_bot
    ⟨(LinearMap.range S).add_mem (LinearMap.mem_range_self S w₁)
       (mapsTo_range_of_commute hSe w₁ hw₁_ranS),
     (show (S + toEnd F L V e) w₁ = (S + toEnd F L V e) w - (S + toEnd F L V e) w₀ by
        rw [← hw_decomp, map_add, add_sub_cancel_left]) ▸
       (LinearMap.ker S).sub_mem hy_kerS hSew₀_kerS⟩
  have hy_eq : (S + toEnd F L V e) w = ⁅e, w₀⁆ := by
    rw [← hw_decomp, map_add, hSew₁_zero, add_zero, LinearMap.add_apply,
      LinearMap.mem_ker.mp hw₀_kerS, zero_add, toEnd_apply_apply]
  have hTw₀_zero : T w₀ = 0 := hScompl.disjoint.le_bot
    ⟨mapsTo_ker_of_commute hST w₀ hw₀_kerS,
     eq_neg_of_add_eq_zero_left
       (by rw [← map_add, hw_decomp, LinearMap.mem_ker.mp hwT] : T w₀ + T w₁ = 0) ▸
       (LinearMap.range S).neg_mem (mapsTo_range_of_commute hST w₁ hw₁_ranS)⟩
  exact ⟨w₀, hw₀_kerS, hy_eq, by rw [hy_eq, commute_toEnd_apply hTe, hTw₀_zero, lie_zero]⟩

private lemma lie_e_eq_zero_of_add_eq_zero (t : IsSl2Triple h e f) {z z' : V}
    (hz : toEnd F L V h z = 0) (hz' : toEnd F L V h z' = 0) (hsum : ⁅e, z⁆ + z' = 0) :
    ⁅e, z⁆ = 0 := by
  have he2 : ⁅e, z⁆ ∈ (toEnd F L V h).eigenspace ((2 : ℤ) : F) := by
    simpa using TauCeti.lie_mem_eigenspace_add_two t
      (by rwa [Module.End.mem_eigenspace_iff, zero_smul] : z ∈ (toEnd F L V h).eigenspace 0)
  have h0_eig : z' ∈ (toEnd F L V h).eigenspace ((0 : ℤ) : F) := by
    rwa [Int.cast_zero, Module.End.mem_eigenspace_iff, zero_smul]
  have hπ := congrArg Subtype.val (congrArg (t.weightProj (F := F) (V := V) 2) hsum)
  rwa [map_add, AddMemClass.coe_add, t.weightProj_eq_self he2,
    t.weightProj_eq_zero (by decide : (0 : ℤ) ≠ 2) h0_eig, ZeroMemClass.coe_zero, add_zero,
    map_zero, ZeroMemClass.coe_zero] at hπ

private lemma lie_e_eq_zero_of_exp_f_add_eq_zero (t : IsSl2Triple h e f) {z z' : V}
    (hz : ⁅h, z⁆ = 0) (hz' : ⁅h, z'⁆ = 0)
    (hsum : ⁅e, IsNilpotent.exp (toEnd F L V f) z⁆ + IsNilpotent.exp (toEnd F L V f) z' = 0) :
    ⁅e, z⁆ = 0 := by
  obtain ⟨kf, hkf⟩ := t.isNilpotent_toEnd_f (K := F) (M := V)
  have hz_eig : z ∈ (toEnd F L V h).eigenspace 0 := by
    rwa [Module.End.mem_eigenspace_iff, zero_smul, toEnd_apply_apply]
  have hz'_eig : z' ∈ (toEnd F L V h).eigenspace 0 := by
    rwa [Module.End.mem_eigenspace_iff, zero_smul, toEnd_apply_apply]
  have hπ2_second : t.weightProj (F := F) (V := V) 2 (IsNilpotent.exp (toEnd F L V f) z') = 0 := by
    rw [IsNilpotent.exp_eq_sum hkf, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ t.weightProj_eq_zero (k := -2 * (i : ℤ)) (by omega) ?_
    have hcast : ((-2 * (i : ℤ) : ℤ) : F) = -(2 : F) * i := by push_cast; ring
    exact hcast ▸ Submodule.smul_mem _ _ (t.lie_pow_f_mem_eigenspace_neg_two_mul hz'_eig i)
  have hπ2_first : (t.weightProj (F := F) (V := V) 2 ⁅e, IsNilpotent.exp (toEnd F L V f) z⁆ : V) =
      ⁅e, z⁆ := by
    rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ kf) hkf), Finset.sum_range_succ',
      LinearMap.add_apply, LinearMap.sum_apply, lie_add, map_add]
    have hterm0 : (((Nat.factorial 0 : ℚ)⁻¹) • (toEnd F L V f ^ 0)) z = z := by simp
    have hrest : t.weightProj (F := F) (V := V) 2 ⁅e, ∑ x ∈ Finset.range kf,
        (((x + 1).factorial : ℚ)⁻¹ • (toEnd F L V f ^ (x + 1))) z⁆ = 0 := by
      rw [lie_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦
        t.weightProj_eq_zero (k := 2 - 2 * ((i : ℤ) + 1)) (by omega) ?_
      change ⁅e, algebraMap ℚ F ((i + 1).factorial : ℚ)⁻¹ • ((toEnd F L V f ^ (i + 1)) z)⁆ ∈ _
      convert TauCeti.lie_mem_eigenspace_add_two t
        (Submodule.smul_mem _ _ (t.lie_pow_f_mem_eigenspace_neg_two_mul hz_eig (i + 1))) using 2
      push_cast; ring
    rw [hterm0, hrest, zero_add,
      t.weightProj_eq_self (by simpa using TauCeti.lie_mem_eigenspace_add_two t hz_eig)]
  have hπ := congrArg Subtype.val (congrArg (t.weightProj (F := F) (V := V) 2) hsum)
  rwa [map_add, AddMemClass.coe_add, hπ2_first, hπ2_second, ZeroMemClass.coe_zero, add_zero,
    map_zero, ZeroMemClass.coe_zero] at hπ

private lemma lie_e_eq_zero_of_lie_e_eq_lie_e_exp_f (t : IsSl2Triple h e f) {b₀ b₁ : V}
    (hb₀ : ⁅h, b₀⁆ = 0) (hb₁ : ⁅h, b₁⁆ = 0)
    (heq : ⁅e, b₀⁆ = ⁅e, IsNilpotent.exp (toEnd F L V f) b₁⁆) : ⁅e, b₁⁆ = 0 := by
  obtain ⟨kf, hkf⟩ := t.isNilpotent_toEnd_f (K := F) (M := V)
  have hb₀_eig : b₀ ∈ (toEnd F L V h).eigenspace 0 := by
    rwa [Module.End.mem_eigenspace_iff, zero_smul, toEnd_apply_apply]
  have hb₁_eig : b₁ ∈ (toEnd F L V h).eigenspace 0 := by
    rwa [Module.End.mem_eigenspace_iff, zero_smul, toEnd_apply_apply]
  have hπ0_lhs : t.weightProj (F := F) (V := V) 0 ⁅e, b₀⁆ = 0 :=
    t.weightProj_eq_zero (by decide : (2 : ℤ) ≠ 0)
      (by simpa using TauCeti.lie_mem_eigenspace_add_two t hb₀_eig)
  have hkf2 : toEnd F L V f ^ (kf + 2) = 0 := pow_eq_zero_of_le (by omega) hkf
  have hπ0_rhs : (t.weightProj (F := F) (V := V) 0 ⁅e, IsNilpotent.exp (toEnd F L V f) b₁⁆ : V) =
      ⁅e, ⁅f, b₁⁆⁆ := by
    rw [IsNilpotent.exp_eq_sum hkf2, Finset.sum_range_succ', Finset.sum_range_succ',
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply, lie_add, lie_add,
      map_add, map_add]
    have hterm0 : (((Nat.factorial 0 : ℚ)⁻¹) • (toEnd F L V f ^ 0)) b₁ = b₁ := by simp
    have hterm1 : (((Nat.factorial (0 + 1) : ℚ)⁻¹) • (toEnd F L V f ^ (0 + 1))) b₁ = ⁅f, b₁⁆ := by
      simp
    have hπ0_t0 : t.weightProj (F := F) (V := V) 0 ⁅e, b₁⁆ = 0 :=
      t.weightProj_eq_zero (by decide : (2 : ℤ) ≠ 0)
        (by simpa using TauCeti.lie_mem_eigenspace_add_two t hb₁_eig)
    have hπ0_rest : t.weightProj (F := F) (V := V) 0 ⁅e, ∑ x ∈ Finset.range kf,
        (((x + 1 + 1).factorial : ℚ)⁻¹ • (toEnd F L V f ^ (x + 1 + 1))) b₁⁆ = 0 := by
      rw [lie_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦
        t.weightProj_eq_zero (k := 2 - 2 * ((i : ℤ) + 2)) (by omega) ?_
      change ⁅e, algebraMap ℚ F ((i + 2).factorial : ℚ)⁻¹ • ((toEnd F L V f ^ (i + 2)) b₁)⁆ ∈ _
      convert TauCeti.lie_mem_eigenspace_add_two t
        (Submodule.smul_mem _ _ (t.lie_pow_f_mem_eigenspace_neg_two_mul hb₁_eig (i + 2))) using 2
      push_cast; ring
    have hefb₁_eig : ⁅e, ⁅f, b₁⁆⁆ ∈ (toEnd F L V h).eigenspace ((0 : ℤ) : F) := by
      simpa using TauCeti.lie_mem_eigenspace_add_two t
        (TauCeti.lie_mem_eigenspace_sub_two t hb₁_eig)
    rw [hterm0, hterm1, hπ0_rest, hπ0_t0, zero_add, add_zero, t.weightProj_eq_self hefb₁_eig]
  have hefb₁_zero : ⁅e, ⁅f, b₁⁆⁆ = 0 := by
    have hπ := congrArg Subtype.val (congrArg (t.weightProj (F := F) (V := V) 0) heq)
    rwa [hπ0_lhs, ZeroMemClass.coe_zero, hπ0_rhs, eq_comm] at hπ
  have hfeb₁_zero : ⁅f, ⁅e, b₁⁆⁆ = 0 := by
    have hcomm : ⁅e, ⁅f, b₁⁆⁆ - ⁅f, ⁅e, b₁⁆⁆ = ⁅h, b₁⁆ := by rw [← t.lie_e_f, lie_lie]
    rwa [hefb₁_zero, hb₁, zero_sub, neg_eq_zero] at hcomm
  exact t.eq_zero_of_lie_h_eq_two_smul_of_lie_f_eq_zero
    (by simpa [Module.End.mem_eigenspace_iff] using TauCeti.lie_mem_eigenspace_add_two t hb₁_eig)
    hfeb₁_zero

private lemma exp_f_mem_derived (t : IsSl2Triple h e f) {S : Module.End F V}
    (hSf : Commute S (toEnd F L V f)) {U : LieSubmodule F (t.toLieSubalgebra F) V}
    (hmemU : ∀ v : V, v ∈ U ↔ v ∈ LinearMap.ker S) {b : U}
    (hb : b ∈ ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)),
      (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆) :
    (⟨IsNilpotent.exp (toEnd F L V f) (b : V), (hmemU _).mpr
      (mapsTo_ker_of_commute (commute_exp_of_commute hSf t.isNilpotent_toEnd_f) _
        ((hmemU _).mp b.2))⟩ : U) ∈
      ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)),
        (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆ := by
  set W := ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)),
    (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆
  obtain ⟨kf, hkf⟩ := t.isNilpotent_toEnd_f (K := F) (M := V)
  have hpow_W : ∀ i : ℕ, (⟨(toEnd F L V f ^ i) (b : V), (hmemU _).mpr
      (mapsTo_ker_of_commute (hSf.pow_right i) _ ((hmemU _).mp b.2))⟩ : U) ∈ W := fun i ↦ by
    induction i with
    | zero => simpa using hb
    | succ i ih =>
      have hstep := W.lie_mem (x := ⟨f, t.f_mem_toLieSubalgebra⟩) ih
      have hval : ((toEnd F L V f ^ (i + 1)) (b : V)) =
          ⁅(⟨f, t.f_mem_toLieSubalgebra⟩ : t.toLieSubalgebra F),
            (⟨(toEnd F L V f ^ i) (b : V), (hmemU _).mpr
              (mapsTo_ker_of_commute (hSf.pow_right i) _ ((hmemU _).mp b.2))⟩ : U)⁆.1 := by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      exact (Subtype.ext hval : (⟨(toEnd F L V f ^ (i + 1)) (b : V), _⟩ : U) = _) ▸ hstep
  have heq_sum : (⟨IsNilpotent.exp (toEnd F L V f) (b : V), (hmemU _).mpr
      (mapsTo_ker_of_commute (commute_exp_of_commute hSf t.isNilpotent_toEnd_f) _
        ((hmemU _).mp b.2))⟩ : U) =
      ∑ i ∈ Finset.range kf, (algebraMap ℚ F ((i.factorial : ℚ)⁻¹)) •
        (⟨(toEnd F L V f ^ i) (b : V), (hmemU _).mpr
          (mapsTo_ker_of_commute (hSf.pow_right i) _ ((hmemU _).mp b.2))⟩ : U) := Subtype.ext <| by
    change IsNilpotent.exp (toEnd F L V f) (b : V) = U.toSubmodule.subtype _
    rw [IsNilpotent.exp_eq_sum hkf, LinearMap.sum_apply, map_sum]; rfl
  exact heq_sum ▸ W.toSubmodule.sum_mem fun i _ ↦ W.toSubmodule.smul_mem _ (hpow_W i)

private lemma exp_f_eq_self_of_lie_f_eq_zero (t : IsSl2Triple h e f) {a : V}
    (hfa : toEnd F L V f a = 0) : IsNilpotent.exp (toEnd F L V f) a = a := by
  obtain ⟨kf, hkf⟩ := t.isNilpotent_toEnd_f (K := F) (M := V)
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ kf) hkf), Finset.sum_range_succ',
    LinearMap.add_apply, LinearMap.sum_apply]
  have htail : ∑ x ∈ Finset.range kf,
      (((x + 1).factorial : ℚ)⁻¹ • (toEnd F L V f ^ (x + 1))) a = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      change algebraMap ℚ F ((x + 1).factorial : ℚ)⁻¹ • ((toEnd F L V f ^ (x + 1)) a) = 0
      rw [pow_succ, mul_apply_eq_comp, hfa, map_zero, smul_zero]
  rw [htail, zero_add]; simp

private noncomputable def restrictLieModuleHom (t : IsSl2Triple h e f) {S T : Module.End F V}
    (hST : Commute S T) (hTh : Commute T (toEnd F L V h))
    (hTe : Commute T (toEnd F L V e)) (hTf : Commute T (toEnd F L V f))
    {U : LieSubmodule F (t.toLieSubalgebra F) V}
    (hmemU : ∀ v : V, v ∈ U ↔ v ∈ LinearMap.ker S) :
    U →ₗ⁅F,t.toLieSubalgebra F⁆ U where
  toLinearMap := T.restrict fun x hx ↦
    (hmemU _).mpr (mapsTo_ker_of_commute hST x ((hmemU x).mp hx))
  map_lie' := fun {x m} ↦ Subtype.ext <| by
    obtain ⟨c₁, c₂, c₃, hx⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp x.2
    have hcoe : (x : L) = c₁ • e + c₂ • f + c₃ • h := by rw [hx, t.lie_e_f]
    change T ⁅(x : L), (m : V)⁆ = ⁅(x : L), T (m : V)⁆
    rw [hcoe, add_lie, add_lie, smul_lie, smul_lie, smul_lie, map_add, map_add, map_smul,
      map_smul, map_smul, commute_toEnd_apply hTe, commute_toEnd_apply hTf,
      commute_toEnd_apply hTh, add_lie, add_lie, smul_lie, smul_lie, smul_lie]

private lemma derived_proj_eq (t : IsSl2Triple h e f) {S T : Module.End F V}
    (hSe : Commute S (toEnd F L V e))
    (hST : Commute S T) (hTh : Commute T (toEnd F L V h))
    (hTe : Commute T (toEnd F L V e)) (hTf : Commute T (toEnd F L V f))
    {U : LieSubmodule F (t.toLieSubalgebra F) V}
    (hmemU : ∀ v : V, v ∈ U ↔ v ∈ LinearMap.ker S)
    {a b yU : U}
    (ha : a ∈ LieModule.maxTrivSubmodule F (t.toLieSubalgebra F) U)
    (hb : b ∈ ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)),
      (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆)
    (hyW : yU ∈ ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)),
      (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆)
    (hsum : (S + toEnd F L V e + T) ((a : V) + (b : V)) = (yU : V)) :
    ⁅e, (b : V)⁆ + T (b : V) = (yU : V) := by
  have _ : LieAlgebra.IsKilling F (t.toLieSubalgebra F) := (t.toLieSubalgebraEquiv F).isKilling
  let Utriv := LieModule.maxTrivSubmodule F (t.toLieSubalgebra F) U
  let W := ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)), (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆
  have hUW : IsCompl Utriv.toSubmodule W.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr isCompl_maxTrivSubmodule_lie_top
  let TU := t.restrictLieModuleHom hST hTh hTe hTf hmemU
  have hTU_triv : TU a ∈ Utriv := (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun x ↦ by
    rw [← TU.map_lie, (LieModule.mem_maxTrivSubmodule _ _ _ _).mp ha x, map_zero]
  have hTU_W : TU b ∈ W := (show W.map TU ≤ W by
    rw [LieSubmodule.map_bracket_eq]; exact LieSubmodule.mono_lie_right _ le_top)
      (LieSubmodule.mem_map_of_mem hb)
  have hea : ⁅e, (a : V)⁆ = 0 := by
    simpa [LieSubmodule.coe_bracket] using congrArg Subtype.val
      ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp ha ⟨e, t.e_mem_toLieSubalgebra⟩)
  let eb : U := ⟨⁅e, (b : V)⁆, (hmemU _).mpr (mapsTo_ker_of_commute hSe _ ((hmemU _).mp b.2))⟩
  have hsumU : TU a + (eb + TU b) = yU := Subtype.ext <| by
    have hSet_a : (S + toEnd F L V e + T) (a : V) = (TU a : V) := by
      simp [LinearMap.add_apply, LinearMap.mem_ker.mp ((hmemU _).mp a.2), hea]; rfl
    have hSet_b : (S + toEnd F L V e + T) (b : V) = ((eb + TU b : U) : V) := by
      simp [LinearMap.add_apply, LinearMap.mem_ker.mp ((hmemU _).mp b.2), eb]; rfl
    change (TU a : V) + ((eb + TU b : U) : V) = (yU : V)
    rw [← hSet_a, ← hSet_b, ← map_add, hsum]
  have hTa0 : TU a = 0 := hUW.disjoint.le_bot
    ⟨hTU_triv, (eq_sub_iff_add_eq.mpr hsumU) ▸ W.sub_mem hyW
      (W.add_mem (W.lie_mem (x := ⟨e, t.e_mem_toLieSubalgebra⟩) hb) hTU_W)⟩
  rw [hTa0, zero_add] at hsumU; exact congrArg Subtype.val hsumU

private lemma ker_map_separation_of_ker_eq_inf (t : IsSl2Triple h e f)
    {S T : Module.End F V} (hS : S.IsSemisimple)
    (hSe : Commute S (toEnd F L V e)) (hSf : Commute S (toEnd F L V f))
    (hST : Commute S T) (hTh : Commute T (toEnd F L V h))
    (hTe : Commute T (toEnd F L V e)) (hTf : Commute T (toEnd F L V f))
    {t₀ : F} (hker₀ : LinearMap.ker (S + toEnd F L V (t₀ • h)) =
      LinearMap.ker S ⊓ LinearMap.ker (toEnd F L V h)) :
    (LinearMap.ker (S + toEnd F L V (t₀ • h))).map (S + toEnd F L V e + T) ⊓
      (LinearMap.ker (S + toEnd F L V (t₀ • (h + (2 : F) • f)))).map (S + toEnd F L V e + T) ⊓
      (LinearMap.ker T).map (S + toEnd F L V e) = ⊥ := by
  have he_kerS : ∀ m ∈ LinearMap.ker S, ⁅e, m⁆ ∈ LinearMap.ker S := mapsTo_ker_of_commute hSe
  have hf_kerS : ∀ m ∈ LinearMap.ker S, ⁅f, m⁆ ∈ LinearMap.ker S := mapsTo_ker_of_commute hSf
  set U : LieSubmodule F (t.toLieSubalgebra F) V :=
    t.lieSubmoduleOfStable (LinearMap.ker S) he_kerS hf_kerS with hU_def
  have hmemU : ∀ v : V, v ∈ U ↔ v ∈ LinearMap.ker S := fun v ↦ by
    rw [hU_def, IsSl2Triple.mem_lieSubmoduleOfStable]
  have _ : LieAlgebra.IsKilling F (t.toLieSubalgebra F) := (t.toLieSubalgebraEquiv F).isKilling
  let Utriv := LieModule.maxTrivSubmodule F (t.toLieSubalgebra F) U
  let W := ⁅(⊤ : LieIdeal F (t.toLieSubalgebra F)), (⊤ : LieSubmodule F (t.toLieSubalgebra F) U)⁆
  have hUW : IsCompl Utriv.toSubmodule W.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr isCompl_maxTrivSubmodule_lie_top
  let TU := t.restrictLieModuleHom hST hTh hTe hTf hmemU
  have hTU_W : ∀ u ∈ W, TU u ∈ W := fun u hu ↦
    (show W.map TU ≤ W by
      rw [LieSubmodule.map_bracket_eq]; exact LieSubmodule.mono_lie_right _ le_top)
      (LieSubmodule.mem_map_of_mem hu)
  have htriv_lie : ∀ {a : U}, a ∈ Utriv → ∀ x : t.toLieSubalgebra F, ⁅(x : L), (a : V)⁆ = 0 :=
    fun ha x ↦ by
      simpa [LieSubmodule.coe_bracket] using
        congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp ha x)
  have he_inj_W : ∀ u : U, u ∈ W → ⁅h, (u : V)⁆ = 0 → ⁅e, (u : V)⁆ = 0 → u = 0 := by
    intro u huW hhu heu
    have hfu := t.lie_f_eq_zero_of_lie_h_eq_zero_of_lie_e_eq_zero
      (show (toEnd F L V h) (u : V) = 0 by rwa [toEnd_apply_apply]) heu
    refine hUW.disjoint.le_bot ⟨(LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun x ↦ Subtype.ext ?_,
      huW⟩
    obtain ⟨c₁, c₂, c₃, hx⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp x.2
    have hcoe : (x : L) = c₁ • e + c₂ • f + c₃ • h := by rw [hx, t.lie_e_f]
    simp [LieSubalgebra.coe_bracket_of_module, hcoe, add_lie, smul_lie, heu, hfu, hhu]
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
  rw [Submodule.mem_inf, Submodule.mem_inf] at hy; rcases hy with ⟨⟨hy₀, hy₁⟩, hyT⟩
  obtain ⟨v₀, hv₀, hy_v₀⟩ := Submodule.mem_map.mp hy₀; rw [hker₀] at hv₀
  have hy_kerS : y ∈ LinearMap.ker S := by
    rw [← hy_v₀, LinearMap.add_apply, LinearMap.add_apply, LinearMap.mem_ker.mp hv₀.1, zero_add]
    exact (LinearMap.ker S).add_mem (he_kerS v₀ hv₀.1) (mapsTo_ker_of_commute hST v₀ hv₀.1)
  obtain ⟨w₀, hw₀_kerS, hy_ew₀, hTy_zero⟩ := eq_lie_e_of_mem_ker_map hS hSe hST hTe hy_kerS hyT
  let yU : U := ⟨y, (hmemU _).mpr hy_kerS⟩
  have hy_in_W : yU ∈ W := by
    have hbr : ⁅(⟨e, t.e_mem_toLieSubalgebra⟩ : t.toLieSubalgebra F),
        (⟨w₀, (hmemU _).mpr hw₀_kerS⟩ : U)⁆ ∈ W :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    convert hbr using 1; exact Subtype.ext (by simpa [yU, LieSubmodule.coe_bracket] using hy_ew₀)
  rw [t.ker_add_toEnd_conj_f hSf t₀, Submodule.mem_map] at hy₁
  obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hy_v₁⟩ := hy₁; rw [hker₀] at hv₁
  let u₀ : U := ⟨v₀, (hmemU _).mpr hv₀.1⟩; let u₁ : U := ⟨v₁, (hmemU _).mpr hv₁.1⟩
  set a₀ := Utriv.toSubmodule.projection W.toSubmodule hUW u₀
  set b₀ := W.toSubmodule.projection Utriv.toSubmodule hUW.symm u₀
  set a₁ := Utriv.toSubmodule.projection W.toSubmodule hUW u₁
  set b₁ := W.toSubmodule.projection Utriv.toSubmodule hUW.symm u₁
  have hdec₀ : (a₀ : V) + (b₀ : V) = v₀ :=
    congrArg Subtype.val (Submodule.projection_add_projection_eq_self hUW u₀)
  have hdec₁ : (a₁ : V) + (b₁ : V) = v₁ :=
    congrArg Subtype.val (Submodule.projection_add_projection_eq_self hUW u₁)
  have hb₀_W := Submodule.projection_apply_mem hUW.symm u₀
  have hb₁_W := Submodule.projection_apply_mem hUW.symm u₁
  have hb₀_h : ⁅h, (b₀ : V)⁆ = 0 := by
    have hv₀_h : ⁅h, v₀⁆ = 0 := LinearMap.mem_ker.mp hv₀.2
    rwa [← hdec₀, lie_add, htriv_lie (Submodule.projection_apply_mem hUW u₀)
      ⟨h, t.h_mem_toLieSubalgebra⟩, zero_add] at hv₀_h
  have hb₁_h : ⁅h, (b₁ : V)⁆ = 0 := by
    have hv₁_h : ⁅h, v₁⁆ = 0 := LinearMap.mem_ker.mp hv₁.2
    rwa [← hdec₁, lie_add, htriv_lie (Submodule.projection_apply_mem hUW u₁)
      ⟨h, t.h_mem_toLieSubalgebra⟩, zero_add] at hv₁_h
  have hy_b₀ : ⁅e, (b₀ : V)⁆ + T (b₀ : V) = y :=
    t.derived_proj_eq hSe hST hTh hTe hTf hmemU
      (Submodule.projection_apply_mem hUW u₀) hb₀_W hy_in_W (by rw [hdec₀, hy_v₀])
  let eb₁ : U := ⟨IsNilpotent.exp (toEnd F L V f) (b₁ : V), (hmemU _).mpr
    (mapsTo_ker_of_commute (commute_exp_of_commute hSf t.isNilpotent_toEnd_f) _
      ((hmemU _).mp b₁.2))⟩
  have hy_b₁ : ⁅e, (eb₁ : V)⁆ + T (eb₁ : V) = y :=
    t.derived_proj_eq hSe hST hTh hTe hTf hmemU
      (Submodule.projection_apply_mem hUW u₁) (t.exp_f_mem_derived hSf hmemU hb₁_W) hy_in_W <| by
        have hexp_a₁ := t.exp_f_eq_self_of_lie_f_eq_zero (F := F)
          (htriv_lie (Submodule.projection_apply_mem hUW u₁) ⟨f, t.f_mem_toLieSubalgebra⟩)
        rw [show (a₁ : V) + (eb₁ : V) = IsNilpotent.exp (toEnd F L V f) v₁ by
          rw [← hdec₁, map_add, hexp_a₁], hy_v₁]
  have hTb₀_V : T (b₀ : V) = 0 := by
    have hTb₀_h : ⁅h, T (b₀ : V)⁆ = 0 := by rw [← commute_toEnd_apply hTh, hb₀_h, map_zero]
    have hTTb₀_h : ⁅h, T (T (b₀ : V))⁆ = 0 := by rw [← commute_toEnd_apply hTh, hTb₀_h, map_zero]
    exact congrArg Subtype.val <| he_inj_W (TU b₀) (hTU_W b₀ hb₀_W) hTb₀_h <|
      t.lie_e_eq_zero_of_add_eq_zero
        (show toEnd F L V h (T (b₀ : V)) = 0 from hTb₀_h)
        (show toEnd F L V h (T (T (b₀ : V))) = 0 from hTTb₀_h) <| by
        change ⁅e, T (b₀ : V)⁆ + T (T (b₀ : V)) = 0
        rw [← commute_toEnd_apply hTe, ← map_add, hy_b₀, hTy_zero]
  have hTexp_comm : Commute T (IsNilpotent.exp (toEnd F L V f)) :=
    commute_exp_of_commute hTf t.isNilpotent_toEnd_f
  have hTb₁_V : T (b₁ : V) = 0 := by
    have hTb₁_h : ⁅h, T (b₁ : V)⁆ = 0 := by rw [← commute_toEnd_apply hTh, hb₁_h, map_zero]
    have hTTb₁_h : ⁅h, T (T (b₁ : V))⁆ = 0 := by rw [← commute_toEnd_apply hTh, hTb₁_h, map_zero]
    have h0 : ⁅e, IsNilpotent.exp (toEnd F L V f) (T (b₁ : V))⁆ +
        IsNilpotent.exp (toEnd F L V f) (T (T (b₁ : V))) = 0 := by
      have h1 : T ⁅e, (eb₁ : V)⁆ = ⁅e, IsNilpotent.exp (toEnd F L V f) (T (b₁ : V))⁆ := by
        rw [commute_toEnd_apply hTe]
        change ⁅e, (T * IsNilpotent.exp (toEnd F L V f)) (b₁ : V)⁆ = _
        rw [hTexp_comm.eq, mul_apply_eq_comp]
      have h2 : T (T (eb₁ : V)) = IsNilpotent.exp (toEnd F L V f) (T (T (b₁ : V))) := by
        change (T * (T * IsNilpotent.exp (toEnd F L V f))) (b₁ : V) = _
        rw [hTexp_comm.eq, ← mul_assoc, hTexp_comm.eq, mul_assoc, mul_apply_eq_comp,
          mul_apply_eq_comp]
      rw [← h1, ← h2, ← map_add, hy_b₁, hTy_zero]
    exact congrArg Subtype.val (he_inj_W (TU b₁) (hTU_W b₁ hb₁_W) hTb₁_h
      (t.lie_e_eq_zero_of_exp_f_add_eq_zero hTb₁_h hTTb₁_h h0))
  have hT_eb₁ : T (eb₁ : V) = 0 := by
    change (T * IsNilpotent.exp (toEnd F L V f)) (b₁ : V) = 0
    rw [hTexp_comm.eq, mul_apply_eq_comp, hTb₁_V, map_zero]
  rw [hTb₀_V, add_zero] at hy_b₀; rw [hT_eb₁, add_zero] at hy_b₁
  have hb₁_V_zero : (b₁ : V) = 0 := congrArg Subtype.val <| he_inj_W b₁ hb₁_W hb₁_h <|
    t.lie_e_eq_zero_of_lie_e_eq_lie_e_exp_f hb₀_h hb₁_h (hy_b₀.trans hy_b₁.symm)
  rw [← hy_b₁]; change ⁅e, IsNilpotent.exp (toEnd F L V f) (b₁ : V)⁆ = 0
  rw [hb₁_V_zero, map_zero, lie_zero]

/-- **Uniform kernel-image separation for an `𝔰𝔩₂`-triple in characteristic zero.** -/
theorem exists_ker_map_separation (t : IsSl2Triple h e f) {S : Module.End F V}
    (hS : S.IsSemisimple) (hSh : Commute S (toEnd F L V h))
    (hSe : Commute S (toEnd F L V e)) (hSf : Commute S (toEnd F L V f)) :
    ∃ t₀ : F, t₀ ≠ 0 ∧
      (toEnd F L V (t₀ • h)).IsSemisimple ∧
      (toEnd F L V (t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (S + toEnd F L V (t₀ • h)).IsSemisimple ∧
      (S + toEnd F L V (t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (∀ T : Module.End F V,
        Commute S T → Commute T (toEnd F L V h) →
        Commute T (toEnd F L V e) → Commute T (toEnd F L V f) →
        (LinearMap.ker (S + toEnd F L V (t₀ • h))).map (S + toEnd F L V e + T) ⊓
          (LinearMap.ker (S + toEnd F L V (t₀ • (h + (2 : F) • f)))).map (S + toEnd F L V e + T) ⊓
          (LinearMap.ker T).map (S + toEnd F L V e) = ⊥) ∧
      (LinearMap.ker (S + toEnd F L V (t₀ • h))).map (S + toEnd F L V e) ⊓
        (LinearMap.ker (S + toEnd F L V (t₀ • (h + (2 : F) • f)))).map (S + toEnd F L V e) = ⊥ := by
  obtain ⟨t₀, ht₀, hker₀⟩ := exists_ne_zero_ker_add_smul_eq_inf hS hSh
  have hker₀' : LinearMap.ker (S + toEnd F L V (t₀ • h)) =
      LinearMap.ker S ⊓ LinearMap.ker (toEnd F L V h) := by rwa [map_smul]
  have hq₀_ss : (toEnd F L V (t₀ • h)).IsSemisimple := by
    rw [map_smul]; exact Module.End.IsSemisimple_smul t₀ t.isSemisimple_toEnd_h
  have hq₁_ss : (toEnd F L V (t₀ • (h + (2 : F) • f))).IsSemisimple := by
    rw [map_smul]; exact Module.End.IsSemisimple_smul t₀ t.isSemisimple_toEnd_h_add_two_f
  have h3 : ∀ T : Module.End F V, Commute S T → Commute T (toEnd F L V h) →
      Commute T (toEnd F L V e) → Commute T (toEnd F L V f) →
      (LinearMap.ker (S + toEnd F L V (t₀ • h))).map (S + toEnd F L V e + T) ⊓
        (LinearMap.ker (S + toEnd F L V (t₀ • (h + (2 : F) • f)))).map (S + toEnd F L V e + T) ⊓
        (LinearMap.ker T).map (S + toEnd F L V e) = ⊥ := fun T hST hTh hTe hTf ↦
    t.ker_map_separation_of_ker_eq_inf hS hSe hSf hST hTh hTe hTf hker₀'
  have hSq₀ : Commute S (toEnd F L V (t₀ • h)) := by rw [map_smul]; exact hSh.smul_right t₀
  have hSq₁ : Commute S (toEnd F L V (t₀ • (h + (2 : F) • f))) := by
    rw [map_smul, map_add, map_smul]; exact (hSh.add_right (hSf.smul_right 2)).smul_right t₀
  refine ⟨t₀, ht₀, hq₀_ss, hq₁_ss, Module.End.IsSemisimple.add_of_commute hSq₀ hS hq₀_ss,
    Module.End.IsSemisimple.add_of_commute hSq₁ hS hq₁_ss, h3, ?_⟩
  have h0 := h3 0 (Commute.zero_right S) (Commute.zero_left _) (Commute.zero_left _)
    (Commute.zero_left _)
  rw [add_zero, LinearMap.ker_zero, Submodule.map_top] at h0
  rwa [inf_eq_left.mpr (inf_le_left.trans LinearMap.map_le_range)] at h0

/-- **Simultaneous adjoint and module kernel-image separation for finite-dimensional `L`.** -/
theorem exists_ad_semisimple_ker_map_separation [FiniteDimensional F L]
    (t : IsSl2Triple h e f) {s : L}
    (hs_ad : (ad F L s).IsSemisimple) (hs_mod : (toEnd F L V s).IsSemisimple)
    (hsh : ⁅s, h⁆ = 0) (hse : ⁅s, e⁆ = 0) (hsf : ⁅s, f⁆ = 0) :
    ∃ t₀ : F, t₀ ≠ 0 ∧
      (ad F L (t₀ • h)).IsSemisimple ∧
      (ad F L (t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (ad F L (s + t₀ • h)).IsSemisimple ∧
      (ad F L (s + t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (toEnd F L V (t₀ • h)).IsSemisimple ∧
      (toEnd F L V (t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (toEnd F L V (s + t₀ • h)).IsSemisimple ∧
      (toEnd F L V (s + t₀ • (h + (2 : F) • f))).IsSemisimple ∧
      (∀ T : Module.End F V,
        Commute (toEnd F L V s) T → Commute T (toEnd F L V h) →
        Commute T (toEnd F L V e) → Commute T (toEnd F L V f) →
        (LinearMap.ker (toEnd F L V (s + t₀ • h))).map (toEnd F L V (s + e) + T) ⊓
          (LinearMap.ker (toEnd F L V (s + t₀ • (h + (2 : F) • f)))).map
            (toEnd F L V (s + e) + T) ⊓
          (LinearMap.ker T).map (toEnd F L V (s + e)) = ⊥) ∧
      (LinearMap.ker (toEnd F L V (s + t₀ • h))).map (toEnd F L V (s + e)) ⊓
        (LinearMap.ker (toEnd F L V (s + t₀ • (h + (2 : F) • f)))).map
          (toEnd F L V (s + e)) = ⊥ := by
  have comm_of_lie_zero : ∀ {x : L}, ⁅s, x⁆ = 0 →
      Commute (toEnd F L V s) (toEnd F L V x) ∧ Commute (ad F L s) (ad F L x) := fun {x} hx ↦
    ⟨by rw [Commute, SemiconjBy, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket,
        ← LieHom.map_lie, hx, map_zero],
     by rw [Commute, SemiconjBy, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket,
        ← LieHom.map_lie, hx, map_zero]⟩
  obtain ⟨hSh, had_sh⟩ := comm_of_lie_zero hsh
  obtain ⟨hSe, _⟩ := comm_of_lie_zero hse
  obtain ⟨hSf, had_sf⟩ := comm_of_lie_zero hsf
  obtain ⟨t₀, ht₀, hq₀_mod, hq₁_mod, hsq₀_mod, hsq₁_mod, h3, h2⟩ :=
    t.exists_ker_map_separation hs_mod hSh hSe hSf
  have hq₀_ad : (ad F L (t₀ • h)).IsSemisimple := by
    rw [map_smul]; exact Module.End.IsSemisimple_smul t₀ (t.isSemisimple_toEnd_h (V := L))
  have hq₁_ad : (ad F L (t₀ • (h + (2 : F) • f))).IsSemisimple := by
    rw [map_smul]; exact Module.End.IsSemisimple_smul t₀ (t.isSemisimple_toEnd_h_add_two_f (V := L))
  have had₀ : Commute (ad F L s) (ad F L (t₀ • h)) := by rw [map_smul]; exact had_sh.smul_right t₀
  have had₁ : Commute (ad F L s) (ad F L (t₀ • (h + (2 : F) • f))) := by
    rw [map_smul, map_add, map_smul]; exact (had_sh.add_right (had_sf.smul_right 2)).smul_right t₀
  refine ⟨t₀, ht₀, hq₀_ad, hq₁_ad,
    by rw [map_add]; exact Module.End.IsSemisimple.add_of_commute had₀ hs_ad hq₀_ad,
    by rw [map_add]; exact Module.End.IsSemisimple.add_of_commute had₁ hs_ad hq₁_ad,
    hq₀_mod, hq₁_mod, by rwa [map_add], by rwa [map_add],
    fun T hST hTh hTe hTf ↦ by simpa only [map_add] using h3 T hST hTh hTe hTf,
    by simpa only [map_add] using h2⟩

end MainSeparation

end IsSl2Triple

namespace LieAlgebra.SpecialLinear

open LieAlgebra LieModule Module

/-- **Kernel-image separation for finite-dimensional `𝔰𝔩₂(F)`-modules in characteristic zero.** -/
theorem exists_sl2_ker_map_separation {F V : Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [LieRingModule (sl (Fin 2) F) V]
    [LieModule F (sl (Fin 2) F) V] [FiniteDimensional F V]
    (S : V →ₗ⁅F,sl (Fin 2) F⁆ V) (hS : Module.End.IsSemisimple S.toLinearMap) :
    let e : sl (Fin 2) F := single 0 1 Fin.zero_ne_one 1
    ∃ q₀ q₁ : sl (Fin 2) F,
      (ad F (sl (Fin 2) F) q₀).IsSemisimple ∧
      (ad F (sl (Fin 2) F) q₁).IsSemisimple ∧
      (toEnd F (sl (Fin 2) F) V q₀).IsSemisimple ∧
      (toEnd F (sl (Fin 2) F) V q₁).IsSemisimple ∧
      Module.End.IsSemisimple (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₀) ∧
      Module.End.IsSemisimple (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₁) ∧
      (∀ T : V →ₗ⁅F,sl (Fin 2) F⁆ V,
        Commute S.toLinearMap T.toLinearMap →
        (LinearMap.ker (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₀)).map
          (S.toLinearMap + toEnd F (sl (Fin 2) F) V e + T.toLinearMap) ⊓
        (LinearMap.ker (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₁)).map
          (S.toLinearMap + toEnd F (sl (Fin 2) F) V e + T.toLinearMap) ⊓
        (LinearMap.ker T.toLinearMap).map
          (S.toLinearMap + toEnd F (sl (Fin 2) F) V e) = ⊥) ∧
      (LinearMap.ker (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₀)).map
        (S.toLinearMap + toEnd F (sl (Fin 2) F) V e) ⊓
      (LinearMap.ker (S.toLinearMap + toEnd F (sl (Fin 2) F) V q₁)).map
        (S.toLinearMap + toEnd F (sl (Fin 2) F) V e) = ⊥ := by
  intro e
  have t : IsSl2Triple (singleSubSingle (0 : Fin 2) 1 (1 : F)) e
      (single 1 0 Fin.zero_ne_one.symm 1) := TauCeti.isSl2Triple_single Fin.zero_ne_one
  have comm_hom : ∀ (A : V →ₗ⁅F,sl (Fin 2) F⁆ V) (x : sl (Fin 2) F),
      Commute A.toLinearMap (toEnd F (sl (Fin 2) F) V x) := fun A x ↦ by
    ext m; simp [mul_apply_eq_comp]
  obtain ⟨t₀, _, hq₀_mod, hq₁_mod, hSq₀_mod, hSq₁_mod, h3, h2⟩ :=
    t.exists_ker_map_separation hS (comm_hom S _) (comm_hom S _) (comm_hom S _)
  have hq₀_ad :
      (ad F (sl (Fin 2) F) (t₀ • singleSubSingle (0 : Fin 2) 1 (1 : F))).IsSemisimple := by
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t₀ (t.isSemisimple_toEnd_h (V := sl (Fin 2) F))
  have hq₁_ad : (ad F (sl (Fin 2) F)
      (t₀ • (singleSubSingle (0 : Fin 2) 1 (1 : F) +
        (2 : F) • single 1 0 Fin.zero_ne_one.symm 1))).IsSemisimple := by
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t₀ (t.isSemisimple_toEnd_h_add_two_f (V := sl (Fin 2) F))
  exact ⟨t₀ • singleSubSingle (0 : Fin 2) 1 (1 : F),
    t₀ • (singleSubSingle (0 : Fin 2) 1 (1 : F) + (2 : F) • single 1 0 Fin.zero_ne_one.symm 1),
    hq₀_ad, hq₁_ad, hq₀_mod, hq₁_mod, hSq₀_mod, hSq₁_mod,
    fun T hST ↦ h3 T.toLinearMap hST (comm_hom T _) (comm_hom T _) (comm_hom T _), h2⟩

end LieAlgebra.SpecialLinear

namespace TauCeti.Sl2Std

open _root_.LieAlgebra.SpecialLinear _root_.LieModule

/-- **Positive nontriviality witness on `Sl2Std ℚ 2`.** -/
theorem ker_map_separation_two :
    let h : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 1
    let e : sl (Fin 2) ℚ := single (0 : Fin 2) 1 Fin.zero_ne_one 1
    let f : sl (Fin 2) ℚ := single (1 : Fin 2) 0 Fin.zero_ne_one.symm 1
    (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h)).map
      (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) ≠ ⊥ ∧
    (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h)).map
      (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) ⊓
    (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) (h + (2 : ℚ) • f))).map
      (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) = ⊥ := by
  intro h e f
  have hv₁_ker : basis ℚ 2 1 ∈ LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h) := by
    rw [LinearMap.mem_ker, toEnd_apply_apply]; dsimp [h]
    rw [← TauCeti.slFinTwoBasis_two ℚ, lie_slFinTwoBasis_two, diag_basis]; norm_num
  have hev₁ : toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e (basis ℚ 2 1) = basis ℚ 2 0 := by
    rw [toEnd_apply_apply]; dsimp [e]
    rw [← TauCeti.slFinTwoBasis_zero ℚ, lie_slFinTwoBasis_zero, raise_basis]; simp
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hmem : basis ℚ 2 0 ∈ (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h)).map
        (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) := ⟨basis ℚ 2 1, hv₁_ker, hev₁⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun (show (basis ℚ 2 0 : Fin 3 → ℚ) = (0 : Fin 3 → ℚ) from hmem) 0
    simp [basis_apply] at h0
  · have t : IsSl2Triple h e f := TauCeti.isSl2Triple_single Fin.zero_ne_one
    have hsep := t.ker_map_separation_of_ker_eq_inf (V := Sl2Std ℚ 2) (S := 0) (T := 0)
      Module.End.isSemisimple_zero (Commute.zero_left _) (Commute.zero_left _)
      (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _)
      (t₀ := (1 : ℚ)) (by simp)
    simp only [zero_add, add_zero, one_smul, LinearMap.ker_zero, Submodule.map_top] at hsep
    rwa [inf_eq_left.mpr (inf_le_left.trans LinearMap.map_le_range)] at hsep

/-- **Negative sharpness witness on `Sl2Std ℚ 2`.** -/
theorem ker_map_self_ne_bot_two :
    let h : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 1
    let e : sl (Fin 2) ℚ := single (0 : Fin 2) 1 Fin.zero_ne_one 1
    (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h)).map
      (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) ⊓
    (LinearMap.ker (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) h)).map
      (toEnd ℚ (sl (Fin 2) ℚ) (Sl2Std ℚ 2) e) ≠ ⊥ := by
  intro h e; rw [inf_idem]; exact ker_map_separation_two.1

end TauCeti.Sl2Std

end
