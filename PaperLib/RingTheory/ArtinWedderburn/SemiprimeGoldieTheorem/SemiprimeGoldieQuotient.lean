module

public import PaperLib.RingTheory.OreLocalization.DenominatorClassicalQuotient.RightDenominatorRing
public import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie

import PaperLib.RingTheory.ArtinWedderburn.DensitySemisimple.JacobsonWedderburn
import PaperLib.RingTheory.OreLocalization.DenominatorSet
import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import PaperLib.RingTheory.TwoSidedIdeal.Mul
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Submonoid.MulOpposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Right Goldie Theory, Classical Right Quotients, and Minimal Prime Decomposition

Right-handed Goldie structure theory and minimal prime decomposition over canonical
`IsRightGoldieRing` and `OreLocalization.IsRightOreLocalization` carriers under standard Lean
axioms: right nonsingularity (`Ring.isRightNonsingular_iff_forall_essential_rightAnnihilator`,
`IsSemiprimeRing.isRightNonsingular`), Goldie's regular element theorem for essential right and
left ideals, denominator set and opposite-ring duality for classical right quotient rings, Goldie's
First and Second Theorems (including the Wedderburn–Artin matrix equivalence), finite minimal prime
decomposition for semiprime left and right Goldie rings, right Noetherian specializations, and
concrete non-vacuity witnesses (`M₂(ℤ)`, `ℤ × ℤ`).
-/

public section

open scoped nonZeroDivisors

universe u v

/-! ### 1. Right Nonsingularity -/

section RightNonsingular

/-- A ring $R$ is right nonsingular if and only if no nonzero element has essential right
annihilator. -/
theorem Ring.isRightNonsingular_iff_forall_essential_rightAnnihilator (R : Type u) [Ring R] :
    Ring.IsRightNonsingular R ↔
      ∀ x : R, TauCeti.IsEssential (Ring.rightAnnihilator ({x} : Set R)) → x = 0 := by
  rw [Ring.isRightNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
  · rw [Ideal.torsionOf_mulOpposite_self_eq_map_rightAnnihilator_singleton]
    exact (TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ)).mpr hx
  · rw [Ideal.torsionOf_mulOpposite_self_eq_map_rightAnnihilator_singleton,
      TauCeti.isEssential_map_equiv_iff] at hx
    exact hx

/-- Every semiprime right Goldie ring is right nonsingular ($Z(R_R) = 0$). -/
theorem IsSemiprimeRing.isRightNonsingular {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) : Ring.IsRightNonsingular R :=
  hsp.isRightNonsingular_of_hasRightAnnihilatorACC hG.hasRightAnnihilatorACC

end RightNonsingular

/-! ### 2. Right Goldie Regular Element Theorem -/

section RegularElementTheorem

private def opOpEquiv (R : Type*) [Ring R] : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun x := MulOpposite.op (MulOpposite.op x)
  invFun y := y.unop.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def rightMulLeftMap {R : Type*} [Ring R] (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun x := a * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := by
    change a * (x * c.unop) = (a * x) * c.unop
    rw [mul_assoc]

private theorem mem_span_mulOpposite_singleton_iff {R : Type*} [Ring R] {c y : R} :
    y ∈ Submodule.span Rᵐᵒᵖ ({c} : Set R) ↔ ∃ r : R, y = c * r := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, hr.symm⟩⟩

private theorem isEssential_map_rightMulLeft_of_isEssential {R : Type u} [Ring R]
    (hns : Ring.IsRightNonsingular R) {c : R}
    (hc : TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({c} : Set R)))
    {E : Submodule Rᵐᵒᵖ R} (hE : TauCeti.IsEssential E) :
    TauCeti.IsEssential (E.map (rightMulLeftMap c)) := by
  rw [TauCeti.isEssential_iff]
  intro K hK
  by_contra hKne
  have hKc : Submodule.span Rᵐᵒᵖ ({c} : Set R) ⊓ K ≠ ⊥ := by
    intro hbot
    exact hKne ((TauCeti.isEssential_iff.mp hc) K hbot)
  rw [Submodule.ne_bot_iff] at hKc
  rcases hKc with ⟨k, ⟨hkc, hkK⟩, hk0⟩
  rcases mem_span_mulOpposite_singleton_iff.mp hkc with ⟨r, rfl⟩
  let I : Submodule Rᵐᵒᵖ R := E.comap (rightMulLeftMap r)
  have hI : TauCeti.IsEssential I := TauCeti.IsEssential.comap hE (rightMulLeftMap r)
  have hnot : ¬ (I ≤ Ring.rightAnnihilator ({c * r} : Set R)) := by
    intro hle
    have hann_ess : TauCeti.IsEssential (Ring.rightAnnihilator ({c * r} : Set R)) :=
      TauCeti.IsEssential.mono hI hle
    exact hk0 ((Ring.isRightNonsingular_iff_forall_essential_rightAnnihilator R).mp hns
      (c * r) hann_ess)
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  rcases hnot with ⟨s, hsI, hsAnn⟩
  have hsAnn' : ¬ ∀ w ∈ ({c * r} : Set R), w * s = 0 := hsAnn
  push Not at hsAnn'
  rcases hsAnn' with ⟨x, hx, hmul_ne⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hmem_map : c * (r * s) ∈ E.map (rightMulLeftMap c) := ⟨r * s, hsI, rfl⟩
  have hmem_K : c * (r * s) ∈ K := by
    rw [← mul_assoc]
    exact K.smul_mem (MulOpposite.op s) hkK
  have hmem_inf : c * (r * s) ∈ E.map (rightMulLeftMap c) ⊓ K := ⟨hmem_map, hmem_K⟩
  rw [hK, Submodule.mem_bot, ← mul_assoc] at hmem_inf
  exact hmul_ne hmem_inf

private theorem isEssential_span_pow_of_isEssential {R : Type u} [Ring R]
    (hns : Ring.IsRightNonsingular R) {c : R}
    (hc : TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({c} : Set R))) :
    ∀ n : ℕ, TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({c ^ n} : Set R)) := by
  intro n
  induction n with
  | zero =>
    have htop : Submodule.span Rᵐᵒᵖ ({(1 : R)} : Set R) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ mem_span_mulOpposite_singleton_iff.mpr ⟨x, (one_mul x).symm⟩
    rw [pow_zero, htop]
    exact TauCeti.isEssential_top
  | succ n ih =>
    have hmap : (Submodule.span Rᵐᵒᵖ ({c ^ n} : Set R)).map (rightMulLeftMap c) =
        Submodule.span Rᵐᵒᵖ ({c ^ (n + 1)} : Set R) := by
      ext y
      simp only [Submodule.mem_map, rightMulLeftMap, LinearMap.coe_mk, AddHom.coe_mk,
        mem_span_mulOpposite_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨r, by rw [pow_succ', mul_assoc]⟩
      · rintro ⟨r, rfl⟩
        exact ⟨c ^ n * r, ⟨r, rfl⟩, by rw [pow_succ', mul_assoc]⟩
    rw [← hmap]
    exact isEssential_map_rightMulLeft_of_isEssential hns hc ih

private theorem rightAnnihilator_singleton_eq_bot_of_isEssential {R : Type u} [Ring R]
    (hns : Ring.IsRightNonsingular R) (hacc : HasRightAnnihilatorACC R) {c : R}
    (hc : TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({c} : Set R))) :
    Ring.rightAnnihilator ({c} : Set R) = ⊥ := by
  let f : ℕ →o {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
    { toFun := fun n ↦ ⟨Ring.rightAnnihilator ({c ^ n} : Set R), ⟨{c ^ n}, rfl⟩⟩
      monotone' := fun m n hmn x hx y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have hmx : c ^ m * x = 0 := hx (c ^ m) rfl
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
        rw [pow_add, mul_assoc, hmx, mul_zero] }
  have hwf : WellFoundedGT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
    (hasRightAnnihilatorACC_iff R).mp hacc
  obtain ⟨n, hn⟩ := @WellFoundedGT.monotone_chain_condition _ _ hwf f
  have hstab : Ring.rightAnnihilator ({c ^ (n + 1)} : Set R) =
      Ring.rightAnnihilator ({c ^ n} : Set R) :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n)).symm
  have hdisj : Ring.rightAnnihilator ({c} : Set R) ⊓
      Submodule.span Rᵐᵒᵖ ({c ^ n} : Set R) = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hy1, hy2⟩
    have hcy : c * y = 0 := hy1 c rfl
    rcases mem_span_mulOpposite_singleton_iff.mp hy2 with ⟨z, rfl⟩
    have hz1 : z ∈ Ring.rightAnnihilator ({c ^ (n + 1)} : Set R) := by
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      rw [pow_succ', mul_assoc]
      exact hcy
    rw [hstab] at hz1
    have hcz : c ^ n * z = 0 := hz1 (c ^ n) rfl
    exact (Submodule.mem_bot Rᵐᵒᵖ).mpr hcz
  have hess := isEssential_span_pow_of_isEssential hns hc n
  exact (TauCeti.isEssential_iff.mp hess) (Ring.rightAnnihilator ({c} : Set R))
    (by rw [inf_comm]; exact hdisj)

/-- **Goldie's Regular Element Theorem (right ideals)**: in a semiprime right Goldie ring $R$,
a right ideal $I$ is essential if and only if $I$ contains a two-sided regular element
$c \in R^0$. -/
theorem IsSemiprimeRing.isEssential_rightIdeal_iff_exists_mem_nonZeroDivisors {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) {I : Submodule Rᵐᵒᵖ R} :
    TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰ := by
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr hsp
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  rw [← TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ),
    IsSemiprimeRing.isEssential_iff_exists_mem_nonZeroDivisors hsp_op hG_op]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxreg⟩
    rcases hx with ⟨c, hc, rfl⟩
    exact ⟨c, hc, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp hxreg⟩
  · rintro ⟨c, hc, hcreg⟩
    exact ⟨MulOpposite.op c, ⟨c, hc, rfl⟩,
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr hcreg⟩

/-- In a semiprime right Goldie ring $R$, an element $c \in R$ is regular ($c \in R^0$) if and
only if the principal right ideal $c R$ is essential in $R_R$. -/
theorem IsSemiprimeRing.mem_nonZeroDivisors_iff_isEssential_rightSpan {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) {c : R} :
    c ∈ R⁰ ↔ TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({c} : Set R)) := by
  have hdim_op : Module.HasFiniteGoldieDim Rᵐᵒᵖ Rᵐᵒᵖ := by
    have hdim_r : Module.HasFiniteGoldieDim Rᵐᵒᵖ R := hG.hasFiniteGoldieDim
    exact (LinearEquiv.hasFiniteGoldieDim_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ)).mpr hdim_r
  have hns : Ring.IsRightNonsingular R := hsp.isRightNonsingular hG
  have hns_op : Ring.IsLeftNonsingular Rᵐᵒᵖ :=
    Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite.mp hns
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hcop : MulOpposite.op c ∈ (Rᵐᵒᵖ)⁰ :=
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr hc
    have htor : Ideal.torsionOf Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_torsionOf_iff] at hx
      exact (Submodule.mem_bot Rᵐᵒᵖ).mpr ((mem_nonZeroDivisors_iff.mp hcop).2 x hx)
    have hess_op : TauCeti.IsEssential (Submodule.span Rᵐᵒᵖ ({MulOpposite.op c} : Set Rᵐᵒᵖ)) :=
      isEssential_span_singleton_of_torsionOf_eq_bot hdim_op htor
    have hmap : (Submodule.span Rᵐᵒᵖ ({c} : Set R)).map
        (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap =
        Submodule.span Rᵐᵒᵖ ({MulOpposite.op c} : Set Rᵐᵒᵖ) := by
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
      · intro hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
        exact ⟨r • c, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, rfl⟩
    rw [← TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ), hmap]
    exact hess_op
  · have hann : Ring.rightAnnihilator ({c} : Set R) = ⊥ :=
      rightAnnihilator_singleton_eq_bot_of_isEssential hns hG.hasRightAnnihilatorACC hc
    have htor : Ideal.torsionOf Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_torsionOf_iff] at hx
      have hunop : x.unop ∈ Ring.rightAnnihilator ({c} : Set R) := by
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact congrArg MulOpposite.unop hx
      rw [hann, Submodule.mem_bot] at hunop
      exact (Submodule.mem_bot Rᵐᵒᵖ).mpr (MulOpposite.unop_injective hunop)
    exact OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp
      (mem_nonZeroDivisors_of_torsionOf_eq_bot hdim_op hns_op htor)

/-- In a semiprime left Goldie ring $R$, an element $c \in R$ is regular ($c \in R^0$) if and
only if the principal left ideal $R c$ is essential in ${}_R R$. -/
theorem IsSemiprimeRing.mem_nonZeroDivisors_iff_isEssential_leftSpan {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) {c : R} :
    c ∈ R⁰ ↔ TauCeti.IsEssential (Submodule.span R ({c} : Set R)) := by
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr hsp
  have hG_op : IsRightGoldieRing Rᵐᵒᵖ := by
    rw [isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite]
    exact RingEquiv.isLeftGoldieRing (opOpEquiv R) hG
  have heq : c ∈ R⁰ ↔ MulOpposite.op c ∈ (Rᵐᵒᵖ)⁰ :=
    OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.symm
  rw [heq, IsSemiprimeRing.mem_nonZeroDivisors_iff_isEssential_rightSpan hsp_op hG_op,
    TauCeti.isEssential_iff, TauCeti.isEssential_iff]
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · let K_op : Submodule (Rᵐᵒᵖ)ᵐᵒᵖ Rᵐᵒᵖ :=
      { carrier := MulOpposite.op '' (K : Set R)
        add_mem' := fun ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦
          ⟨a + b, K.add_mem ha hb, by rw [← hax, ← hby, MulOpposite.op_add]⟩
        zero_mem' := ⟨0, K.zero_mem, rfl⟩
        smul_mem' := fun r _ ⟨a, ha, hax⟩ ↦
          ⟨r.unop.unop • a, K.smul_mem _ ha, by rw [← hax]; rfl⟩ }
    have hK_op : Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ ({MulOpposite.op c} : Set Rᵐᵒᵖ) ⊓ K_op = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨r, rfl⟩
      rcases hx2 with ⟨k, hk, hkx⟩
      have heq_k : r.unop.unop • c = k := by
        apply MulOpposite.op_injective
        simpa [smul_eq_mul] using hkx.symm
      have hk_in : r.unop.unop • c ∈ Submodule.span R ({c} : Set R) ⊓ K :=
        ⟨Submodule.mem_span_singleton.mpr ⟨r.unop.unop, rfl⟩, heq_k ▸ hk⟩
      rw [hK, Submodule.mem_bot] at hk_in
      rw [Submodule.mem_bot, ← hkx, MulOpposite.op_eq_zero_iff]
      exact heq_k ▸ hk_in
    have hbot := h K_op hK_op
    rw [eq_bot_iff]
    intro k hk
    have hkop : MulOpposite.op k ∈ K_op := ⟨k, hk, rfl⟩
    rw [hbot, Submodule.mem_bot, MulOpposite.op_eq_zero_iff] at hkop
    exact (Submodule.mem_bot R).mpr hkop
  · let K' : Submodule R R :=
      { carrier := MulOpposite.unop '' (K : Set Rᵐᵒᵖ)
        add_mem' := fun ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦
          ⟨a + b, K.add_mem ha hb, by rw [← hax, ← hby, MulOpposite.unop_add]⟩
        zero_mem' := ⟨0, K.zero_mem, rfl⟩
        smul_mem' := fun r _ ⟨a, ha, hax⟩ ↦
          ⟨MulOpposite.op (MulOpposite.op r) • a, K.smul_mem _ ha, by rw [← hax]; rfl⟩ }
    have hK' : Submodule.span R ({c} : Set R) ⊓ K' = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨r, rfl⟩
      rcases hx2 with ⟨k, hk, hkx⟩
      have heq_k : MulOpposite.op (MulOpposite.op r) • MulOpposite.op c = k := by
        apply MulOpposite.unop_injective
        simpa [smul_eq_mul] using hkx.symm
      have hk_in : MulOpposite.op (MulOpposite.op r) • MulOpposite.op c ∈
          Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ ({MulOpposite.op c} : Set Rᵐᵒᵖ) ⊓ K :=
        ⟨Submodule.mem_span_singleton.mpr ⟨MulOpposite.op (MulOpposite.op r), rfl⟩, heq_k ▸ hk⟩
      rw [hK, Submodule.mem_bot] at hk_in
      rw [Submodule.mem_bot]
      exact by simpa [← MulOpposite.op_mul] using hk_in
    have hbot := h K' hK'
    rw [eq_bot_iff]
    intro k hk
    have hk' : k.unop ∈ K' := ⟨k, hk, rfl⟩
    rw [hbot, Submodule.mem_bot] at hk'
    exact (Submodule.mem_bot (Rᵐᵒᵖ)ᵐᵒᵖ).mpr (MulOpposite.unop_injective hk')

end RegularElementTheorem

/-! ### 3. Denominator Set, Classical Right Quotient Existence, and Opposite Duality -/

section RightOreAndQuotientDuality

/-- In any nontrivial semiprime right Goldie ring $R$, $R^0$ is a right denominator set. -/
theorem IsSemiprimeRing.isRightDenominatorSet_nonZeroDivisors {R : Type u} [Ring R] [Nontrivial R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    OreLocalization.IsRightDenominatorSet R⁰ :=
  OreLocalization.isRightDenominatorSet_of_isRegularSubmonoid le_rfl
    (hsp.satisfiesRightOre_nonZeroDivisors hG)

/-- Every semiprime right Goldie ring $R$ admits a classical right quotient ring. -/
theorem IsSemiprimeRing.hasRightClassicalQuotient {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    OreLocalization.HasRightClassicalQuotient R :=
  (OreLocalization.hasRightClassicalQuotient_iff_satisfiesRightOre R).mpr
    (hsp.satisfiesRightOre_nonZeroDivisors hG)

/-- Duality between classical right quotient rings `OreLocalization.IsRightOreLocalization R⁰ h`
and left Ore localizations `OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op`. -/
theorem OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization {R : Type u}
    {Q : Type v} [Ring R] [Ring Q] {h : R →+* Q} :
    OreLocalization.IsRightOreLocalization R⁰ h ↔
      OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op := by
  rw [OreLocalization.isRightOreLocalization_iff, OreLocalization.isLeftOreLocalization_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine ⟨fun hinj a b hab ↦ MulOpposite.unop_injective (hinj (congrArg MulOpposite.unop hab)),
      fun hinj a b hab ↦ MulOpposite.op_injective (hinj (congrArg MulOpposite.op hab))⟩
  · refine ⟨fun hunit s ↦ ?_, fun hunit c ↦ ?_⟩
    · have hc : s.1.unop ∈ R⁰ := by
        simpa [MulOpposite.op_unop] using
          (OreLocalization.mem_nonZeroDivisors_mulOpposite_iff (x := s.1.unop)).mp s.2
      exact (hunit ⟨s.1.unop, hc⟩).op
    · exact isUnit_op.mp (hunit ⟨MulOpposite.op c.1,
        OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr c.2⟩)
  · refine ⟨fun hfrac q ↦ ?_, fun hfrac q ↦ ?_⟩
    · rcases hfrac q.unop with ⟨r, c, hrc⟩
      exact ⟨MulOpposite.op r,
        ⟨MulOpposite.op c.1, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr c.2⟩,
        MulOpposite.unop_injective (by simpa using hrc)⟩
    · rcases hfrac (MulOpposite.op q) with ⟨a, s, hsa⟩
      have hs : s.1.unop ∈ R⁰ := by
        simpa [MulOpposite.op_unop] using
          (OreLocalization.mem_nonZeroDivisors_mulOpposite_iff (x := s.1.unop)).mp s.2
      exact ⟨a.unop, ⟨s.1.unop, hs⟩, MulOpposite.op_injective (by simpa using hsa)⟩

end RightOreAndQuotientDuality

/-! ### 4. Goldie's First and Second Theorems (Classical Right Quotients) -/

section GoldieFirstAndSecondTheorems

private theorem isArtinianRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    [IsArtinianRing A] : IsArtinianRing B := by
  rw [isArtinianRing_iff] at *
  let l : A →ₛₗ[e.toRingHom] B :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun r x ↦ e.map_mul r x }
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  exact (LinearMap.isArtinian_iff_of_bijective l e.bijective).mp inferInstance

private theorem isArtinianRing_of_isSemisimpleRing {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] : IsArtinianRing Q := by
  obtain ⟨k, D, n, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing Q
  have : ∀ i : Fin k, IsArtinianRing (Matrix (Fin (n i)) (Fin (n i)) (D i)) := fun i ↦
    (RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian (D i) (n i)).2
  have hpi_art : IsArtinianRing (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) (D i)) :=
    inferInstance
  exact isArtinianRing_of_ringEquiv e.symm

private theorem isSimpleRing_mulOpposite {Q : Type*} [Ring Q] [hQ : IsSimpleRing Q] :
    IsSimpleRing Qᵐᵒᵖ := by
  rw [isSimpleRing_iff_isTwoSided_imp] at hQ ⊢
  have : Nontrivial Q := hQ.1
  refine ⟨inferInstance, fun J hJ ↦ ?_⟩
  let I : Ideal Q :=
    { carrier := MulOpposite.unop '' (J : Set Qᵐᵒᵖ)
      add_mem' := fun ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦
        ⟨a + b, J.add_mem ha hb, by rw [MulOpposite.unop_add, hax, hby]⟩
      zero_mem' := ⟨0, J.zero_mem, rfl⟩
      smul_mem' := fun r _ ⟨a, ha, hax⟩ ↦ by
        rw [← hax, smul_eq_mul]
        exact ⟨a * MulOpposite.op r, hJ.mul_mem_of_left (MulOpposite.op r) ha, rfl⟩ }
  have hI_two : I.IsTwoSided :=
    ⟨fun {x b} hx ↦ by
      rcases hx with ⟨a, ha, rfl⟩
      exact ⟨MulOpposite.op b * a, J.mul_mem_left (MulOpposite.op b) ha, rfl⟩⟩
  rcases hQ.2 I hI_two with hbot | htop
  · left
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ J.zero_mem⟩
    have hunop : x.unop ∈ I := ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hunop
    exact MulOpposite.unop_injective hunop
  · right
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hunop : x.unop ∈ I := htop ▸ Submodule.mem_top
    rcases hunop with ⟨a, ha, hax⟩
    have hxa : x = a := MulOpposite.unop_injective hax.symm
    exact hxa ▸ ha

private theorem isSimpleArtinian_mulOpposite {Q : Type*} [Ring Q]
    [IsSimpleRing Q] [IsArtinianRing Q] :
    IsSimpleRing Qᵐᵒᵖ ∧ IsArtinianRing Qᵐᵒᵖ := by
  have hsimp : IsSimpleRing Qᵐᵒᵖ := isSimpleRing_mulOpposite
  have hss : IsSemisimpleRing Qᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  exact ⟨hsimp, IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mp hss⟩

/-- **Goldie's First Theorem (Forward)**: the classical right quotient ring $Q$ of a semiprime
right Goldie ring $R$ is semisimple Artinian. -/
theorem IsSemiprimeRing.isSemisimple_and_isArtinian_of_isRightOreLocalization
    {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R)
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsSemisimpleRing Q ∧ IsArtinianRing Q := by
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr hsp
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  let _ : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hsp_op.oreSetLeftGoldie hG_op
  have hh_op : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op :=
    OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization.mp hh
  have hss_gq : IsSemisimpleRing (GoldieQuotient Rᵐᵒᵖ) :=
    hsp_op.isSemisimpleRing_goldieQuotient hG_op
  have hss_op : IsSemisimpleRing Qᵐᵒᵖ :=
    (RingEquiv.isSemisimpleRing_iff hh_op.ringEquiv).mp hss_gq
  have hss : IsSemisimpleRing Q := isSemisimpleRing_mulOpposite_iff.mp hss_op
  exact ⟨hss, isArtinianRing_of_isSemisimpleRing⟩

/-- **Goldie's First Theorem (Converse)**: if $h : R \to+* Q$ is a classical right quotient ring and
$Q$ is semisimple, then $R$ is a semiprime right Goldie ring. -/
theorem OreLocalization.isSemiprimeRing_and_isRightGoldieRing_of_isRightOreLocalization
    {R : Type u} {Q : Type v} [Ring R] [Ring Q] [IsSemisimpleRing Q]
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsSemiprimeRing R ∧ IsRightGoldieRing R := by
  have hss_op : IsSemisimpleRing Qᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  have hh_op : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op :=
    OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization.mp hh
  have hres := isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh_op
  exact ⟨isSemiprimeRing_mulOpposite_iff.mp hres.1,
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr hres.2⟩

/-- **Goldie's First Theorem (Equivalence)**: a ring $R$ is semiprime right Goldie if and only if
it admits a semisimple Artinian classical right quotient ring. -/
theorem Ring.isSemiprimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization
    (R : Type u) [Ring R] :
    (IsSemiprimeRing R ∧ IsRightGoldieRing R) ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSemisimpleRing Q ∧ IsArtinianRing Q := by
  refine ⟨fun ⟨hsp, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, hss, _⟩ ↦
    OreLocalization.isSemiprimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh⟩
  obtain ⟨Q, _, h, hh⟩ :=
    (OreLocalization.hasRightClassicalQuotient_iff R).mp (hsp.hasRightClassicalQuotient hG)
  have hqa := hsp.isSemisimple_and_isArtinian_of_isRightOreLocalization hG hh
  exact ⟨Q, inferInstance, h, hh, hqa.1, hqa.2⟩

/-- **Goldie's Second Theorem (Forward)**: the classical right quotient ring $Q$ of a prime right
Goldie ring $R$ is simple Artinian. -/
theorem IsPrimeRing.isSimpleRing_and_isArtinianRing_of_isRightOreLocalization
    {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    (hp : IsPrimeRing R) (hG : IsRightGoldieRing R)
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsSimpleRing Q ∧ IsArtinianRing Q := by
  have hp_op : IsPrimeRing Rᵐᵒᵖ := by
    rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hp ⊢
    have : Nontrivial R := hp.1
    refine ⟨inferInstance, fun a b hab ↦ ?_⟩
    have hmul : ∀ r : R, b.unop * r * a.unop = 0 := fun r ↦ by
      have h1 := congrArg MulOpposite.unop (hab (MulOpposite.op r))
      simpa [mul_assoc] using h1
    rcases hp.2 b.unop a.unop hmul with hb | ha
    · exact Or.inr (MulOpposite.unop_injective hb)
    · exact Or.inl (MulOpposite.unop_injective ha)
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  let _ : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ := hp_op.toIsSemiprimeRing.oreSetLeftGoldie hG_op
  have hh_op : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op :=
    OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization.mp hh
  have hgq := hp_op.isSimpleRing_and_isArtinianRing_goldieQuotient hG_op
  have hsimp_op : IsSimpleRing Qᵐᵒᵖ := IsSimpleRing.of_ringEquiv hh_op.ringEquiv hgq.1
  have hart_op : IsArtinianRing Qᵐᵒᵖ := by
    have : IsArtinianRing (GoldieQuotient Rᵐᵒᵖ) := hgq.2
    exact isArtinianRing_of_ringEquiv hh_op.ringEquiv
  have hsimp : IsSimpleRing Q := by
    have : IsSimpleRing Qᵐᵒᵖ := hsimp_op
    exact IsSimpleRing.of_ringEquiv (opOpEquiv Q).symm isSimpleRing_mulOpposite
  have hss : IsSemisimpleRing Q := by
    have : IsSimpleRing Qᵐᵒᵖ := hsimp_op
    have : IsArtinianRing Qᵐᵒᵖ := hart_op
    exact isSemisimpleRing_mulOpposite_iff.mp inferInstance
  exact ⟨hsimp, isArtinianRing_of_isSemisimpleRing⟩

/-- **Goldie's Second Theorem (Converse)**: if $h : R \to+* Q$ is a classical right quotient ring
and $Q$ is simple Artinian, then $R$ is a prime right Goldie ring. -/
theorem OreLocalization.isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization
    {R : Type u} {Q : Type v} [Ring R] [Ring Q] [IsSimpleRing Q] [IsArtinianRing Q]
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    IsPrimeRing R ∧ IsRightGoldieRing R := by
  have hqa := isSimpleArtinian_mulOpposite (Q := Q)
  have : IsSimpleRing Qᵐᵒᵖ := hqa.1
  have : IsArtinianRing Qᵐᵒᵖ := hqa.2
  have hh_op : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ h.op :=
    OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization.mp hh
  have hres := isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh_op
  have hp : IsPrimeRing R := by
    have hp_op : IsPrimeRing Rᵐᵒᵖ := hres.1
    rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hp_op ⊢
    have : Nontrivial Rᵐᵒᵖ := hp_op.1
    rcases exists_pair_ne Rᵐᵒᵖ with ⟨x, y, hxy⟩
    have hnt : Nontrivial R := ⟨⟨x.unop, y.unop, fun h ↦ hxy (MulOpposite.unop_injective h)⟩⟩
    refine ⟨hnt, fun a b hab ↦ ?_⟩
    have hmul : ∀ r : Rᵐᵒᵖ, MulOpposite.op b * r * MulOpposite.op a = 0 := fun r ↦ by
      rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc,
        hab r.unop, MulOpposite.op_zero]
    rcases hp_op.2 (MulOpposite.op b) (MulOpposite.op a) hmul with hb | ha
    · exact Or.inr (MulOpposite.op_injective hb)
    · exact Or.inl (MulOpposite.op_injective ha)
  exact ⟨hp, isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr hres.2⟩

/-- **Goldie's Second Theorem (Simple Artinian Characterization)**: a ring $R$ is prime
right Goldie if and only if it admits a simple Artinian classical right quotient ring. -/
theorem Ring.isPrimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization
    (R : Type u) [Ring R] :
    (IsPrimeRing R ∧ IsRightGoldieRing R) ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSimpleRing Q ∧ IsArtinianRing Q := by
  refine ⟨fun ⟨hp, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, hsimp, hart⟩ ↦
    OreLocalization.isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh⟩
  obtain ⟨Q, _, h, hh⟩ :=
    (OreLocalization.hasRightClassicalQuotient_iff R).mp
      (hp.toIsSemiprimeRing.hasRightClassicalQuotient hG)
  have hqa := hp.isSimpleRing_and_isArtinianRing_of_isRightOreLocalization hG hh
  exact ⟨Q, inferInstance, h, hh, hqa.1, hqa.2⟩

/-- Wedderburn–Artin matrix form of Goldie's Second Theorem for any classical right quotient ring
$h : R \to+* Q$ of a prime right Goldie ring $R$: $Q \simeq+* M_n(D)$ with $n > 0$ and
`DivisionRing D`. -/
theorem IsPrimeRing.exists_ringEquiv_matrix_divisionRing_of_isRightOreLocalization
    {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    (hp : IsPrimeRing R) (hG : IsRightGoldieRing R)
    {h : R →+* Q} (hh : OreLocalization.IsRightOreLocalization R⁰ h) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type v) (_ : DivisionRing D),
      Nonempty (Q ≃+* Matrix (Fin n) (Fin n) D) := by
  have hqa := hp.isSimpleRing_and_isArtinianRing_of_isRightOreLocalization hG hh
  have : IsSimpleRing Q := hqa.1
  have : IsArtinianRing Q := hqa.2
  exact RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_exists_divisionRing Q

/-- **Goldie's Second Theorem (Matrix-Ring Equivalence)**: a ring $R$ is prime right Goldie if and
only if there exist $n > 0$, a division ring $D$, and a classical right quotient map
$R \to+* M_n(D)$. -/
theorem Ring.isPrimeRing_and_isRightGoldieRing_iff_exists_matrix_isRightOreLocalization
    (R : Type u) [Ring R] :
    (IsPrimeRing R ∧ IsRightGoldieRing R) ↔
      ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D)
        (h : R →+* Matrix (Fin n) (Fin n) D), OreLocalization.IsRightOreLocalization R⁰ h := by
  refine ⟨fun ⟨hp, hG⟩ ↦ ?_, fun ⟨n, _, D, _, h, hh⟩ ↦ ?_⟩
  · obtain ⟨Q, _, h, hh, _, _⟩ :=
      (Ring.isPrimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization R).mp ⟨hp, hG⟩
    obtain ⟨n, hn, D, hD, ⟨e⟩⟩ :=
      hp.exists_ringEquiv_matrix_divisionRing_of_isRightOreLocalization hG hh
    have hcomp : OreLocalization.IsRightOreLocalization R⁰ (e.toRingHom.comp h) := by
      rw [OreLocalization.isRightOreLocalization_iff] at hh ⊢
      refine ⟨e.injective.comp hh.1, fun c ↦ ?_, fun m ↦ ?_⟩
      · exact (hh.2.1 c).map e.toRingHom
      · rcases hh.2.2 (e.symm m) with ⟨r, c, hrc⟩
        refine ⟨r, c, ?_⟩
        have h' := congrArg e hrc
        simpa using h'
    exact ⟨n, hn, D, hD, e.toRingHom.comp h, hcomp⟩
  · have hqa := RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian D n
    have : IsSimpleRing (Matrix (Fin n) (Fin n) D) := hqa.1
    have : IsArtinianRing (Matrix (Fin n) (Fin n) D) := hqa.2
    exact OreLocalization.isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh

end GoldieFirstAndSecondTheorems

/-! ### 5. Minimal Prime Decomposition of Semiprime Left and Right Goldie Rings -/

section MinimalPrimeDecomposition

private def kerLiftRingHom {A B : Type*} [Ring A] [Ring B] (f : A →+* B) :
    A ⧸ TwoSidedIdeal.ker f →+* B :=
  { TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom
      (fun _ hx ↦ (TwoSidedIdeal.mem_ker _).mp hx) with
    map_one' := by
      change TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _ 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one, TwoSidedIdeal.Quotient.lift_mk]
      exact f.map_one }

private theorem kerLiftRingHom_mk {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (a : A) :
    kerLiftRingHom f (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) = f a :=
  TwoSidedIdeal.Quotient.lift_mk (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _ a

private theorem kerLiftRingHom_injective {A B : Type*} [Ring A] [Ring B] (f : A →+* B) :
    Function.Injective (kerLiftRingHom f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases TwoSidedIdeal.Quotient.mk_surjective (TwoSidedIdeal.ker f) x with ⟨a, rfl⟩
  rw [kerLiftRingHom_mk] at hx
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((TwoSidedIdeal.mem_ker _).mpr hx)

private theorem isLeftOreLocalization_comp_ringEquiv {R Q Q' : Type*} [Ring R] [Ring Q] [Ring Q']
    {S : Submonoid R} {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization S h)
    (e : Q ≃+* Q') : OreLocalization.IsLeftOreLocalization S (e.toRingHom.comp h) := by
  rw [OreLocalization.isLeftOreLocalization_iff] at hh ⊢
  refine ⟨e.injective.comp hh.1, fun s ↦ (hh.2.1 s).map e.toRingHom, fun q' ↦ ?_⟩
  rcases hh.2.2 (e.symm q') with ⟨a, s, hsa⟩
  exact ⟨a, s, by simpa using congrArg e hsa⟩

private theorem list_prod_le_of_iInf_le {R : Type*} [Ring R] {A : TwoSidedIdeal R} :
    ∀ L : List (TwoSidedIdeal R), A.IsPrime →
      (∀ P ∈ L, ¬ P ≤ A) → ∀ K : TwoSidedIdeal R, (List.foldr (· * ·) K L) ≤ A → K ≤ A := by
  intro L hA hnot K hle
  induction L with
  | nil => exact hle
  | cons P Ps ih =>
    have hPnot : ¬ P ≤ A := hnot P (by simp)
    have hPs : ∀ Q ∈ Ps, ¬ Q ≤ A := fun Q hQ ↦ hnot Q (by simp [hQ])
    rcases hA.le_or_le hle with hP | hrest
    · exact absurd hP hPnot
    · exact ih hPs hrest

private theorem foldr_mul_le_mem {R : Type*} [Ring R] :
    ∀ L : List (TwoSidedIdeal R), ∀ P ∈ L,
      List.foldr (· * ·) (⊤ : TwoSidedIdeal R) L ≤ P := by
  intro L P hP
  induction L with
  | nil => simp at hP
  | cons Q Qs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hP with rfl | hmem
    · exact TwoSidedIdeal.mul_le_left
    · exact TwoSidedIdeal.mul_le_right.trans (ih hmem)

/-- **Minimal Prime Decomposition (Left Goldie)**: every semiprime left Goldie ring $R$ admits a
left Ore localization $h : R \to+* \prod_{i < s} B_i$ into a finite product of simple Artinian
rings whose coordinate kernels $P_i = \ker(\mathrm{ev}_i \circ h)$ are pairwise incomparable
prime ideals with $\bigcap_i P_i = \bot$, minimal among all prime ideals of $R$. -/
theorem IsSemiprimeRing.exists_finitePrimeDecomposition_leftGoldie {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    ∃ (s : ℕ) (B : Fin s → Type u) (_ : ∀ i, Ring (B i))
      (_ : ∀ i, IsSimpleRing (B i)) (_ : ∀ i, IsArtinianRing (B i))
      (h : R →+* ∀ i, B i) (P : Fin s → TwoSidedIdeal R),
      OreLocalization.IsLeftOreLocalization R⁰ h ∧
      (∀ i, P i = TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) ∧
      (⨅ i : Fin s, P i) = ⊥ ∧
      (∀ i, (P i).IsPrime) ∧
      (∀ i, ∃ φ : R ⧸ P i →+* B i,
        (∀ r, φ (TwoSidedIdeal.Quotient.mk (P i) r) = h r i) ∧
        OreLocalization.IsLeftOreLocalization (R ⧸ P i)⁰ φ) ∧
      (∀ i, IsPrimeRing (R ⧸ P i) ∧ IsLeftGoldieRing (R ⧸ P i)) ∧
      (∀ (i : Fin s) {c : R}, c ∈ R⁰ → TwoSidedIdeal.Quotient.mk (P i) c ∈ (R ⧸ P i)⁰) ∧
      (∀ i j : Fin s, P i ≤ P j → i = j) ∧
      (∀ A : TwoSidedIdeal R, A.IsPrime → ∃ i : Fin s, P i ≤ A) := by
  classical
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie hG
  have _ : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  obtain ⟨s, D, n, hD, hn, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (GoldieQuotient R)
  let B : Fin s → Type u := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) (D i)
  have hSimp : ∀ i, IsSimpleRing (B i) := fun i ↦
    (RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian (D i) (n i)).1
  have hArt : ∀ i, IsArtinianRing (B i) := fun i ↦
    (RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian (D i) (n i)).2
  let h : R →+* ∀ i, B i := e.toRingHom.comp OreLocalization.numeratorRingHom
  have hh : OreLocalization.IsLeftOreLocalization R⁰ h :=
    isLeftOreLocalization_comp_ringEquiv GoldieQuotient.isLeftOreLocalization_numeratorRingHom e
  let P : Fin s → TwoSidedIdeal R := fun i ↦ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)
  have hInf : (⨅ i : Fin s, P i) = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have h0 : h r = 0 := by
      apply funext
      intro i
      have hmem : r ∈ P i := (TwoSidedIdeal.mem_iInf R).mp hr i
      exact (TwoSidedIdeal.mem_ker _).mp hmem
    exact (TwoSidedIdeal.mem_bot R).mpr (hh.injective (h0.trans (map_zero h).symm))
  have hReg : ∀ (i : Fin s) {c : R}, c ∈ R⁰ →
      TwoSidedIdeal.Quotient.mk (P i) c ∈ (R ⧸ P i)⁰ := by
    intro i c hc
    have hunit : IsUnit (h c i) := (hh.isUnit ⟨c, hc⟩).map (Pi.evalRingHom B i)
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases TwoSidedIdeal.Quotient.mk_surjective (P i) x with ⟨r, rfl⟩
      rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_ker] at hx
      have h0 : h c i * h r i = 0 := by simpa [map_mul] using hx
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        ((TwoSidedIdeal.mem_ker _).mpr (hunit.mul_right_eq_zero.mp h0))
    · rcases TwoSidedIdeal.Quotient.mk_surjective (P i) x with ⟨r, rfl⟩
      rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_ker] at hx
      have h0 : h r i * h c i = 0 := by simpa [map_mul] using hx
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        ((TwoSidedIdeal.mem_ker _).mpr (hunit.mul_left_eq_zero.mp h0))
  have hLoc : ∀ i : Fin s,
      OreLocalization.IsLeftOreLocalization (R ⧸ P i)⁰
        (kerLiftRingHom ((Pi.evalRingHom B i).comp h)) := by
    intro i
    let fi := (Pi.evalRingHom B i).comp h
    have : IsArtinianRing (B i) := hArt i
    rw [OreLocalization.isLeftOreLocalization_iff]
    refine ⟨kerLiftRingHom_injective fi, fun u ↦ ?_, fun q ↦ ?_⟩
    · rcases TwoSidedIdeal.Quotient.mk_surjective (P i) u.1 with ⟨c, hcu⟩
      rw [← hcu, kerLiftRingHom_mk]
      change IsUnit (h c i)
      rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight]
      intro b hb
      let q : ∀ j, B j := Function.update 0 i b
      rcases hh.exists_mul_eq q with ⟨a, t, hta⟩
      have ha0 : h a i * h c i = 0 := by
        have h1 : (h t * q) i * h c i = h a i * h c i := by
          have := congrFun hta i
          simp only [Pi.mul_apply] at this ⊢
          rw [this]
        have hqi : q i = b := Function.update_self i b 0
        rw [Pi.mul_apply, hqi, mul_assoc, hb, mul_zero] at h1
        exact h1.symm
      have has0 : h (a * c) = 0 := by
        apply funext
        intro j
        by_cases hj : j = i
        · subst hj; simpa [map_mul] using ha0
        · have h1 := congrFun hta j
          have hqj : q j = 0 := Function.update_of_ne hj b 0
          simp only [Pi.mul_apply, hqj, mul_zero] at h1
          simp [map_mul, ← h1]
      have hac : a * c = 0 := hh.injective (has0.trans (map_zero h).symm)
      have hmka : TwoSidedIdeal.Quotient.mk (P i) a = 0 := by
        have hprod : TwoSidedIdeal.Quotient.mk (P i) a * u.1 = 0 := by
          rw [← hcu, ← map_mul, hac, map_zero]
        exact (mem_nonZeroDivisors_iff.mp u.2).2 _ hprod
      have hai0 : h a i = 0 := (TwoSidedIdeal.mem_ker _).mp
        (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hmka)
      have htq : h t i * b = 0 := by
        have h1 := congrFun hta i
        have hqi : q i = b := Function.update_self i b 0
        simpa [Pi.mul_apply, hqi, hai0] using h1
      have htu : IsUnit (h t i) := (hh.isUnit t).map (Pi.evalRingHom B i)
      exact htu.mul_right_eq_zero.mp htq
    · let q' : ∀ j, B j := Function.update 0 i q
      rcases hh.exists_mul_eq q' with ⟨a, t, hta⟩
      refine ⟨TwoSidedIdeal.Quotient.mk (P i) a,
        ⟨TwoSidedIdeal.Quotient.mk (P i) t, hReg i t.2⟩, ?_⟩
      rw [kerLiftRingHom_mk, kerLiftRingHom_mk]
      have h1 := congrFun hta i
      have hqi : q' i = q := Function.update_self i q 0
      simpa [fi, Pi.mul_apply, hqi] using h1
  have hPG : ∀ i, IsPrimeRing (R ⧸ P i) ∧ IsLeftGoldieRing (R ⧸ P i) := fun i ↦ by
    have : IsSimpleRing (B i) := hSimp i
    have : IsArtinianRing (B i) := hArt i
    exact isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization (hLoc i)
  have hPrime : ∀ i, (P i).IsPrime := fun i ↦
    TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mpr (hPG i).1
  have hIncomp : ∀ i j : Fin s, P i ≤ P j → i = j := fun i j hij ↦ by
    by_contra hne
    have : IsSimpleRing (B j) := hSimp j
    let q : ∀ k, B k := Function.update 0 j (1 : B j)
    rcases hh.exists_mul_eq q with ⟨a, t, hta⟩
    have hai0 : h a i = 0 := by
      have h1 := congrFun hta i
      have hqi : q i = 0 := Function.update_of_ne hne (1 : B j) 0
      simpa [Pi.mul_apply, hqi] using h1.symm
    have haj0 : h a j = 0 :=
      (TwoSidedIdeal.mem_ker _).mp (hij ((TwoSidedIdeal.mem_ker _).mpr hai0))
    have htj : h t j = 0 := by
      have h1 := congrFun hta j
      have hqj : q j = 1 := Function.update_self j (1 : B j) 0
      simpa [Pi.mul_apply, hqj, haj0] using h1
    have hunit : IsUnit (h t j) := (hh.isUnit t).map (Pi.evalRingHom B j)
    rw [htj] at hunit
    rcases hunit with ⟨u, hu⟩
    have h01 : (u : B j) * ((u⁻¹ : (B j)ˣ) : B j) = 1 := Units.mul_inv u
    rw [hu, zero_mul] at h01
    exact zero_ne_one h01
  have hMin : ∀ A : TwoSidedIdeal R, A.IsPrime → ∃ i : Fin s, P i ≤ A := fun A hA ↦ by
    by_contra hall
    push Not at hall
    let L : List (TwoSidedIdeal R) := List.ofFn P
    have hfold : List.foldr (· * ·) (⊤ : TwoSidedIdeal R) L ≤ A := by
      intro x hx
      have hx_in : x ∈ ⨅ i : Fin s, P i := by
        rw [TwoSidedIdeal.mem_iInf]
        intro i
        exact foldr_mul_le_mem L (P i) (List.mem_ofFn.mpr ⟨i, rfl⟩) hx
      rw [hInf] at hx_in
      have hx0 : x = 0 := (TwoSidedIdeal.mem_bot R).mp hx_in
      exact hx0 ▸ A.zero_mem
    have hnotL : ∀ Q ∈ L, ¬ Q ≤ A := fun Q hQ ↦ by
      rcases List.mem_ofFn.mp hQ with ⟨i, rfl⟩
      exact hall i
    have htop : (⊤ : TwoSidedIdeal R) ≤ A :=
      list_prod_le_of_iInf_le L hA hnotL ⊤ hfold
    exact hA.ne_top (top_le_iff.mp htop)
  exact ⟨s, B, fun _ ↦ inferInstance, hSimp, hArt, h, P, hh, fun _ ↦ rfl, hInf, hPrime,
    fun i ↦ ⟨kerLiftRingHom ((Pi.evalRingHom B i).comp h),
      fun r ↦ kerLiftRingHom_mk _ r, hLoc i⟩,
    hPG, hReg, hIncomp, hMin⟩

private def twoSidedIdealOp {R : Type*} [Ring R] (I : TwoSidedIdeal R) : TwoSidedIdeal Rᵐᵒᵖ :=
  TwoSidedIdeal.mk' (MulOpposite.op '' (I : Set R)) ⟨0, I.zero_mem, rfl⟩
    (fun ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦ ⟨a + b, I.add_mem ha hb, by rw [← hax, ← hby]; rfl⟩)
    (fun ⟨a, ha, hax⟩ ↦ ⟨-a, I.neg_mem ha, by rw [← hax]; rfl⟩)
    (fun {r _} ⟨a, ha, hax⟩ ↦ ⟨a * r.unop, I.mul_mem_right a r.unop ha, by rw [← hax]; rfl⟩)
    (fun {_ r} ⟨a, ha, hax⟩ ↦ ⟨r.unop * a, I.mul_mem_left r.unop a ha, by rw [← hax]; rfl⟩)

private theorem mem_twoSidedIdealOp {R : Type*} [Ring R] {I : TwoSidedIdeal R} {x : Rᵐᵒᵖ} :
    x ∈ twoSidedIdealOp I ↔ x.unop ∈ I := by
  change x - 0 ∈ MulOpposite.op '' (I : Set R) ↔ x.unop ∈ I
  rw [sub_zero]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.unop, hx, MulOpposite.op_unop x⟩⟩

private def twoSidedIdealUnop {R : Type*} [Ring R] (J : TwoSidedIdeal Rᵐᵒᵖ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (MulOpposite.unop '' (J : Set Rᵐᵒᵖ)) ⟨0, J.zero_mem, rfl⟩
    (fun ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦ ⟨a + b, J.add_mem ha hb, by rw [← hax, ← hby]; rfl⟩)
    (fun ⟨a, ha, hax⟩ ↦ ⟨-a, J.neg_mem ha, by rw [← hax]; rfl⟩)
    (fun {r _} ⟨a, ha, hax⟩ ↦ ⟨a * MulOpposite.op r, J.mul_mem_right a _ ha, by rw [← hax]; rfl⟩)
    (fun {_ r} ⟨a, ha, hax⟩ ↦ ⟨MulOpposite.op r * a, J.mul_mem_left _ a ha, by rw [← hax]; rfl⟩)

private theorem mem_twoSidedIdealUnop {R : Type*} [Ring R] {J : TwoSidedIdeal Rᵐᵒᵖ} {x : R} :
    x ∈ twoSidedIdealUnop J ↔ MulOpposite.op x ∈ J := by
  change x - 0 ∈ MulOpposite.unop '' (J : Set Rᵐᵒᵖ) ↔ MulOpposite.op x ∈ J
  rw [sub_zero]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨MulOpposite.op x, hx, rfl⟩⟩

private def quotientOpFwd {R : Type*} [Ring R] (P : TwoSidedIdeal R) :
    R ⧸ P →ₙ+* (Rᵐᵒᵖ ⧸ twoSidedIdealOp P)ᵐᵒᵖ :=
  TwoSidedIdeal.Quotient.lift P
    { toFun := fun r ↦ MulOpposite.op (TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P)
        (MulOpposite.op r))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
      map_mul' := fun _ _ ↦ by rw [MulOpposite.op_mul, map_mul, ← MulOpposite.op_mul] }
    (fun a ha ↦ by
      have h0 : TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) (MulOpposite.op a) = 0 :=
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (mem_twoSidedIdealOp.mpr ha)
      change MulOpposite.op (TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) (MulOpposite.op a)) = 0
      rw [h0, MulOpposite.op_zero])

private def quotientOpBwd {R : Type*} [Ring R] (P : TwoSidedIdeal R) :
    Rᵐᵒᵖ ⧸ twoSidedIdealOp P →ₙ+* (R ⧸ P)ᵐᵒᵖ :=
  TwoSidedIdeal.Quotient.lift (twoSidedIdealOp P)
    { toFun := fun r ↦ MulOpposite.op (TwoSidedIdeal.Quotient.mk P r.unop)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.op_add]
      map_mul' := fun _ _ ↦ by rw [MulOpposite.unop_mul, map_mul, ← MulOpposite.op_mul] }
    (fun a ha ↦ by
      change MulOpposite.op (TwoSidedIdeal.Quotient.mk P a.unop) = 0
      rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (mem_twoSidedIdealOp.mp ha),
        MulOpposite.op_zero])

private def quotientOpRingEquiv {R : Type*} [Ring R] (P : TwoSidedIdeal R) :
    (R ⧸ P)ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⧸ twoSidedIdealOp P where
  toFun q := (quotientOpFwd P q.unop).unop
  invFun q := quotientOpBwd P q
  left_inv q := by
    rcases MulOpposite.op_surjective q with ⟨x, rfl⟩
    rcases TwoSidedIdeal.Quotient.mk_surjective P x with ⟨r, rfl⟩
    change quotientOpBwd P (quotientOpFwd P (TwoSidedIdeal.Quotient.mk P r)).unop =
      MulOpposite.op (TwoSidedIdeal.Quotient.mk P r)
    rw [quotientOpFwd, TwoSidedIdeal.Quotient.lift_mk]
    change quotientOpBwd P (TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) (MulOpposite.op r)) = _
    rw [quotientOpBwd, TwoSidedIdeal.Quotient.lift_mk]
    rfl
  right_inv q := by
    rcases TwoSidedIdeal.Quotient.mk_surjective (twoSidedIdealOp P) q with ⟨r, rfl⟩
    change (quotientOpFwd P (quotientOpBwd P
      (TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) r)).unop).unop = _
    rw [quotientOpBwd, TwoSidedIdeal.Quotient.lift_mk]
    change (quotientOpFwd P (TwoSidedIdeal.Quotient.mk P r.unop)).unop = _
    rw [quotientOpFwd, TwoSidedIdeal.Quotient.lift_mk]
    change TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) (MulOpposite.op r.unop) = _
    rw [MulOpposite.op_unop]
  map_add' q₁ q₂ := by rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]
  map_mul' q₁ q₂ := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]

private theorem quotientOpRingEquiv_mk {R : Type*} [Ring R] (P : TwoSidedIdeal R) (r : R) :
    quotientOpRingEquiv P (MulOpposite.op (TwoSidedIdeal.Quotient.mk P r)) =
      TwoSidedIdeal.Quotient.mk (twoSidedIdealOp P) (MulOpposite.op r) := by
  change (quotientOpFwd P (TwoSidedIdeal.Quotient.mk P r)).unop = _
  rw [quotientOpFwd, TwoSidedIdeal.Quotient.lift_mk]
  rfl

/-- **Minimal Prime Decomposition (Right Goldie)**: every semiprime right Goldie ring $R$ admits a
classical right quotient map $h : R \to+* \prod_{i < s} B_i$ into a finite product of simple
Artinian rings whose coordinate kernels $P_i = \ker(\mathrm{ev}_i \circ h)$ are pairwise
incomparable prime ideals with $\bigcap_i P_i = \bot$, minimal among all prime ideals of $R$. -/
theorem IsSemiprimeRing.exists_finitePrimeDecomposition_rightGoldie {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    ∃ (s : ℕ) (B : Fin s → Type u) (_ : ∀ i, Ring (B i))
      (_ : ∀ i, IsSimpleRing (B i)) (_ : ∀ i, IsArtinianRing (B i))
      (h : R →+* ∀ i, B i) (P : Fin s → TwoSidedIdeal R),
      OreLocalization.IsRightOreLocalization R⁰ h ∧
      (∀ i, P i = TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) ∧
      (⨅ i : Fin s, P i) = ⊥ ∧
      (∀ i, (P i).IsPrime) ∧
      (∀ i, ∃ φ : R ⧸ P i →+* B i,
        (∀ r, φ (TwoSidedIdeal.Quotient.mk (P i) r) = h r i) ∧
        OreLocalization.IsRightOreLocalization (R ⧸ P i)⁰ φ) ∧
      (∀ i, IsPrimeRing (R ⧸ P i) ∧ IsRightGoldieRing (R ⧸ P i)) ∧
      (∀ (i : Fin s) {c : R}, c ∈ R⁰ → TwoSidedIdeal.Quotient.mk (P i) c ∈ (R ⧸ P i)⁰) ∧
      (∀ i j : Fin s, P i ≤ P j → i = j) ∧
      (∀ A : TwoSidedIdeal R, A.IsPrime → ∃ i : Fin s, P i ≤ A) := by
  have hsp_op : IsSemiprimeRing Rᵐᵒᵖ := isSemiprimeRing_mulOpposite_iff.mpr hsp
  have hG_op : IsLeftGoldieRing Rᵐᵒᵖ := isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG
  obtain ⟨s, B_op, hRing_op, hSimp_op, hArt_op, h_op, P_op, hh_op, hPker_op, hInf_op,
    hPrime_op, hφ_op, hPG_op, hReg_op, hIncomp_op, hMin_op⟩ :=
    hsp_op.exists_finitePrimeDecomposition_leftGoldie hG_op
  let B : Fin s → Type u := fun i ↦ (B_op i)ᵐᵒᵖ
  have hSimp : ∀ i, IsSimpleRing (B i) := fun i ↦ by
    have : IsSimpleRing (B_op i) := hSimp_op i
    exact isSimpleRing_mulOpposite
  have hArt : ∀ i, IsArtinianRing (B i) := fun i ↦ by
    have : IsSimpleRing (B_op i) := hSimp_op i
    have : IsArtinianRing (B_op i) := hArt_op i
    exact (isSimpleArtinian_mulOpposite (Q := B_op i)).2
  let h : R →+* ∀ i, B i :=
    { toFun := fun r i ↦ MulOpposite.op (h_op (MulOpposite.op r) i)
      map_one' := by apply funext; intro i; change MulOpposite.op (h_op 1 i) = 1; simp
      map_mul' := fun a b ↦ by
        apply funext
        intro i
        change MulOpposite.op (h_op (MulOpposite.op b * MulOpposite.op a) i) =
          MulOpposite.op (h_op (MulOpposite.op a) i) * MulOpposite.op (h_op (MulOpposite.op b) i)
        rw [map_mul, Pi.mul_apply, ← MulOpposite.op_mul]
      map_zero' := by apply funext; intro i; change MulOpposite.op (h_op 0 i) = 0; simp
      map_add' := fun a b ↦ by
        apply funext
        intro i
        change MulOpposite.op (h_op (MulOpposite.op a + MulOpposite.op b) i) =
          MulOpposite.op (h_op (MulOpposite.op a) i) + MulOpposite.op (h_op (MulOpposite.op b) i)
        rw [map_add, Pi.add_apply, ← MulOpposite.op_add] }
  let eProd : (∀ i, B_op i) ≃+* (∀ i, B i)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op fun i ↦ MulOpposite.op (x i)
      invFun := fun y i ↦ (y.unop i).unop
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ MulOpposite.unop_injective (funext fun i ↦ MulOpposite.op_unop _)
      map_add' := fun x y ↦ MulOpposite.unop_injective (funext fun _ ↦ rfl)
      map_mul' := fun x y ↦ MulOpposite.unop_injective (funext fun _ ↦ rfl) }
  have hh : OreLocalization.IsRightOreLocalization R⁰ h := by
    rw [OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization]
    have hcomp : h.op = eProd.toRingHom.comp h_op := by
      ext r
      rfl
    rw [hcomp]
    exact isLeftOreLocalization_comp_ringEquiv hh_op eProd
  let P : Fin s → TwoSidedIdeal R := fun i ↦ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)
  have hP_iff : ∀ (i : Fin s) (x : R), x ∈ P i ↔ MulOpposite.op x ∈ P_op i := fun i x ↦ by
    rw [TwoSidedIdeal.mem_ker, hPker_op i, TwoSidedIdeal.mem_ker]
    change MulOpposite.op (h_op (MulOpposite.op x) i) = 0 ↔ h_op (MulOpposite.op x) i = 0
    exact ⟨fun hx ↦ MulOpposite.op_injective hx, fun hx ↦ congrArg MulOpposite.op hx⟩
  have hP_op_eq : ∀ i : Fin s, twoSidedIdealOp (P i) = P_op i := fun i ↦ by
    ext x
    rw [mem_twoSidedIdealOp, hP_iff i x.unop, MulOpposite.op_unop]
  have hInf : (⨅ i : Fin s, P i) = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have hr_op : MulOpposite.op r ∈ ⨅ i : Fin s, P_op i := by
      rw [TwoSidedIdeal.mem_iInf]
      intro i
      exact (hP_iff i r).mp ((TwoSidedIdeal.mem_iInf R).mp hr i)
    rw [hInf_op, TwoSidedIdeal.mem_bot] at hr_op
    exact (TwoSidedIdeal.mem_bot R).mpr (MulOpposite.op_injective hr_op)
  have hReg : ∀ (i : Fin s) {c : R}, c ∈ R⁰ →
      TwoSidedIdeal.Quotient.mk (P i) c ∈ (R ⧸ P i)⁰ := by
    intro i c hc
    have hunit : IsUnit (h c i) := (hh.isUnit ⟨c, hc⟩).map (Pi.evalRingHom B i)
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases TwoSidedIdeal.Quotient.mk_surjective (P i) x with ⟨r, rfl⟩
      rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_ker] at hx
      have h0 : h c i * h r i = 0 := by simpa [map_mul] using hx
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        ((TwoSidedIdeal.mem_ker _).mpr (hunit.mul_right_eq_zero.mp h0))
    · rcases TwoSidedIdeal.Quotient.mk_surjective (P i) x with ⟨r, rfl⟩
      rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_ker] at hx
      have h0 : h r i * h c i = 0 := by simpa [map_mul] using hx
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        ((TwoSidedIdeal.mem_ker _).mpr (hunit.mul_left_eq_zero.mp h0))
  have hφ : ∀ i, ∃ φ : R ⧸ P i →+* B i,
      (∀ r, φ (TwoSidedIdeal.Quotient.mk (P i) r) = h r i) ∧
      OreLocalization.IsRightOreLocalization (R ⧸ P i)⁰ φ := by
    intro i
    rcases hφ_op i with ⟨φ_op, hφ_eval, hφ_loc⟩
    let φ : R ⧸ P i →+* B i := kerLiftRingHom ((Pi.evalRingHom B i).comp h)
    refine ⟨φ, fun r ↦ kerLiftRingHom_mk _ r, ?_⟩
    rw [OreLocalization.isRightOreLocalization_iff_op_isLeftOreLocalization]
    let eqv : (R ⧸ P i)ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⧸ P_op i :=
      (quotientOpRingEquiv (P i)).trans (TwoSidedIdeal.quotEquivOfEq (hP_op_eq i))
    let ψ : (R ⧸ P i)ᵐᵒᵖ →+* (B i)ᵐᵒᵖ :=
      ((opOpEquiv (B_op i)).toRingHom.comp φ_op).comp eqv.toRingHom
    have hψ_eq : φ.op = ψ := by
      ext x
      rcases MulOpposite.op_surjective x with ⟨q, rfl⟩
      rcases TwoSidedIdeal.Quotient.mk_surjective (P i) q with ⟨r, rfl⟩
      have h1 : φ.op (MulOpposite.op (TwoSidedIdeal.Quotient.mk (P i) r)) =
          MulOpposite.op (h r i) := by
        change MulOpposite.op (φ (TwoSidedIdeal.Quotient.mk (P i) r)) = MulOpposite.op (h r i)
        rw [kerLiftRingHom_mk]; rfl
      have hmk : eqv (MulOpposite.op (TwoSidedIdeal.Quotient.mk (P i) r)) =
          TwoSidedIdeal.Quotient.mk (P_op i) (MulOpposite.op r) := by
        change TwoSidedIdeal.quotEquivOfEq (hP_op_eq i)
            ((quotientOpRingEquiv (P i)) (MulOpposite.op (TwoSidedIdeal.Quotient.mk (P i) r))) =
          TwoSidedIdeal.Quotient.mk (P_op i) (MulOpposite.op r)
        rw [quotientOpRingEquiv_mk]
        exact TwoSidedIdeal.quotEquivOfEq_mk (hP_op_eq i) (MulOpposite.op r)
      have h2 : ψ (MulOpposite.op (TwoSidedIdeal.Quotient.mk (P i) r)) =
          MulOpposite.op (h r i) := by
        change MulOpposite.op (MulOpposite.op
            (φ_op (eqv (MulOpposite.op (TwoSidedIdeal.Quotient.mk (P i) r))))) =
          MulOpposite.op (h r i)
        rw [hmk, hφ_eval]
        rfl
      exact h1.trans h2.symm
    rw [hψ_eq]
    have hφ1 : OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ ⧸ P_op i)⁰
        ((opOpEquiv (B_op i)).toRingHom.comp φ_op) :=
      isLeftOreLocalization_comp_ringEquiv hφ_loc (opOpEquiv (B_op i))
    rw [OreLocalization.isLeftOreLocalization_iff] at hφ1 ⊢
    have heqv_reg : ∀ {u : (R ⧸ P i)ᵐᵒᵖ}, u ∈ ((R ⧸ P i)ᵐᵒᵖ)⁰ → eqv u ∈ (Rᵐᵒᵖ ⧸ P_op i)⁰ := by
      intro u hu
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx' : eqv (u * eqv.symm x) = 0 := by simpa using hx
        have hx0 : eqv.symm x = 0 := (mem_nonZeroDivisors_iff.mp hu).1 (eqv.symm x)
          (eqv.injective (hx'.trans (map_zero eqv).symm))
        exact eqv.symm.injective (hx0.trans (map_zero eqv.symm).symm)
      · have hx' : eqv (eqv.symm x * u) = 0 := by simpa using hx
        have hx0 : eqv.symm x = 0 := (mem_nonZeroDivisors_iff.mp hu).2 (eqv.symm x)
          (eqv.injective (hx'.trans (map_zero eqv).symm))
        exact eqv.symm.injective (hx0.trans (map_zero eqv.symm).symm)
    have heqv_symm_reg : ∀ {v : Rᵐᵒᵖ ⧸ P_op i}, v ∈ (Rᵐᵒᵖ ⧸ P_op i)⁰ →
        eqv.symm v ∈ ((R ⧸ P i)ᵐᵒᵖ)⁰ := by
      intro v hv
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx' : eqv.symm (v * eqv x) = 0 := by simpa using hx
        have hx0 : eqv x = 0 := (mem_nonZeroDivisors_iff.mp hv).1 (eqv x)
          (eqv.symm.injective (hx'.trans (map_zero eqv.symm).symm))
        exact eqv.injective (hx0.trans (map_zero eqv).symm)
      · have hx' : eqv.symm (eqv x * v) = 0 := by simpa using hx
        have hx0 : eqv x = 0 := (mem_nonZeroDivisors_iff.mp hv).2 (eqv x)
          (eqv.symm.injective (hx'.trans (map_zero eqv.symm).symm))
        exact eqv.injective (hx0.trans (map_zero eqv).symm)
    refine ⟨hφ1.1.comp eqv.injective, fun u ↦ hφ1.2.1 ⟨eqv u.1, heqv_reg u.2⟩, fun q ↦ ?_⟩
    rcases hφ1.2.2 q with ⟨a, s, hsa⟩
    refine ⟨eqv.symm a, ⟨eqv.symm s.1, heqv_symm_reg s.2⟩, ?_⟩
    simpa [ψ] using hsa
  have hPG : ∀ i, IsPrimeRing (R ⧸ P i) ∧ IsRightGoldieRing (R ⧸ P i) := fun i ↦ by
    rcases hφ i with ⟨φ, _, hφ_quot⟩
    have : IsSimpleRing (B i) := hSimp i
    have : IsArtinianRing (B i) := hArt i
    exact OreLocalization.isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization hφ_quot
  have hPrime : ∀ i, (P i).IsPrime := fun i ↦
    TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mpr (hPG i).1
  have hIncomp : ∀ i j : Fin s, P i ≤ P j → i = j := fun i j hij ↦ by
    apply hIncomp_op i j
    intro x hx
    rw [← MulOpposite.op_unop x, ← hP_iff i x.unop] at hx
    rw [← MulOpposite.op_unop x, ← hP_iff j x.unop]
    exact hij hx
  have hMin : ∀ A : TwoSidedIdeal R, A.IsPrime → ∃ i : Fin s, P i ≤ A := fun A hA ↦ by
    have hA_op : (twoSidedIdealOp A).IsPrime := by
      rw [TwoSidedIdeal.isPrime_iff] at hA ⊢
      refine ⟨fun htop ↦ hA.1 (top_le_iff.mp fun x _ ↦ ?_), fun I J hIJ ↦ ?_⟩
      · exact mem_twoSidedIdealOp.mp (htop ▸ TwoSidedIdeal.mem_top _)
      · have hIJ' : twoSidedIdealUnop J * twoSidedIdealUnop I ≤ A := by
          refine TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ mem_twoSidedIdealOp.mp ?_
          exact hIJ (TwoSidedIdeal.mul_mem_mul (mem_twoSidedIdealUnop.mp hy)
            (mem_twoSidedIdealUnop.mp hx))
        rcases hA.2 hIJ' with hJ | hI
        · exact Or.inr fun x hx ↦ mem_twoSidedIdealOp.mpr
            (hJ (mem_twoSidedIdealUnop.mpr (by simpa using hx)))
        · exact Or.inl fun x hx ↦ mem_twoSidedIdealOp.mpr
            (hI (mem_twoSidedIdealUnop.mpr (by simpa using hx)))
    obtain ⟨i, hi⟩ := hMin_op (twoSidedIdealOp A) hA_op
    exact ⟨i, fun x hx ↦ mem_twoSidedIdealOp.mp (hi ((hP_iff i x).mp hx))⟩
  exact ⟨s, B, fun _ ↦ inferInstance, hSimp, hArt, h, P, hh, fun _ ↦ rfl, hInf, hPrime,
    hφ, hPG, hReg, hIncomp, hMin⟩

end MinimalPrimeDecomposition

/-! ### 6. Right Noetherian Specializations and Non-Vacuity Witnesses -/

section NoetherianAndWitnesses

/-- Every semiprime right Noetherian ring admits a semisimple Artinian classical right quotient
ring. -/
theorem IsSemiprimeRing.exists_semisimpleArtinian_rightQuot_of_isNoetherian_op
    {R : Type u} [Ring R] [IsNoetherian Rᵐᵒᵖ R] (hsp : IsSemiprimeRing R) :
    ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
      OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSemisimpleRing Q ∧ IsArtinianRing Q :=
  (Ring.isSemiprimeRing_and_isRightGoldieRing_iff_exists_isRightOreLocalization R).mp
    ⟨hsp, isRightGoldieRing_of_isNoetherian_mulOpposite⟩

/-- Every prime right Noetherian ring embeds as a classical right order in a matrix ring
$M_n(D)$ ($n > 0$) over a division ring $D$. -/
theorem IsPrimeRing.exists_matrix_isRightOreLocalization_of_isNoetherian_op
    {R : Type u} [Ring R] [IsNoetherian Rᵐᵒᵖ R] (hp : IsPrimeRing R) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D)
      (h : R →+* Matrix (Fin n) (Fin n) D), OreLocalization.IsRightOreLocalization R⁰ h :=
  (Ring.isPrimeRing_and_isRightGoldieRing_iff_exists_matrix_isRightOreLocalization R).mp
    ⟨hp, isRightGoldieRing_of_isNoetherian_mulOpposite⟩

/-- Noncommutative prime right Goldie witness: $M_2(\mathbb{Z})$ is a noncommutative prime right
Goldie ring with classical right quotient ring $M_2(\mathbb{Q})$. -/
theorem IsPrimeRing.exists_noncomm_rightGoldie_matrix_witness :
    ∃ (R : Type) (_ : Ring R) (h : R →+* Matrix (Fin 2) (Fin 2) ℚ),
      IsPrimeRing R ∧ IsRightGoldieRing R ∧ ¬ (∀ a b : R, a * b = b * a) ∧
        OreLocalization.IsRightOreLocalization R⁰ h := by
  let h : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
    RingHom.mapMatrix (Int.castRingHom ℚ)
  have hinj : Function.Injective h := fun A B hAB ↦ by
    ext i j
    exact Int.cast_injective (congrFun (congrFun hAB i) j)
  have hunit : ∀ c : (Matrix (Fin 2) (Fin 2) ℤ)⁰, IsUnit (h c) := fun c ↦ by
    rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisorsRight]
    intro x hx
    let D : ℕ := ∏ i : Fin 2, ∏ j : Fin 2, (x i j).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (x i j).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hdvd : ∀ i j : Fin 2, (x i j).den ∣ D := fun i j ↦
      (Finset.dvd_prod_of_mem (fun j' ↦ (x i j').den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : Fin 2, (x i' j').den) (Finset.mem_univ i))
    let y : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ (x i j).num * ((D / (x i j).den : ℕ) : ℤ)
    have hy_eq : h y = (D : ℚ) • x := by
      ext i j
      change ((y i j : ℤ) : ℚ) = (D : ℚ) * x i j
      dsimp [y]
      have hdiv := Nat.mul_div_cancel' (hdvd i j)
      calc
        (((x i j).num * ((D / (x i j).den : ℕ) : ℤ) : ℤ) : ℚ)
            = (x i j).num * ((D / (x i j).den : ℕ) : ℚ) := by push_cast; rfl
        _ = (x i j * ((x i j).den : ℚ)) * ((D / (x i j).den : ℕ) : ℚ) := by
          rw [Rat.mul_den_eq_num]
        _ = x i j * (((x i j).den * (D / (x i j).den) : ℕ) : ℚ) := by
          rw [mul_assoc]; push_cast; rfl
        _ = (D : ℚ) * x i j := by rw [hdiv, mul_comm]
    have hyc : h (y * c.1) = 0 := by
      rw [map_mul, hy_eq, smul_mul_assoc, hx, smul_zero]
    have hy0 : y = 0 := (mem_nonZeroDivisors_iff.mp c.2).2 y (hinj (hyc.trans (map_zero h).symm))
    ext i j
    have hij : (D : ℚ) * x i j = 0 := by
      have h1 := congrFun (congrFun hy_eq i) j
      rw [hy0, map_zero, Matrix.zero_apply] at h1
      exact h1.symm
    exact (mul_eq_zero.mp hij).resolve_left hD_ne
  have hfrac : ∀ q : Matrix (Fin 2) (Fin 2) ℚ,
      ∃ (r : Matrix (Fin 2) (Fin 2) ℤ) (c : (Matrix (Fin 2) (Fin 2) ℤ)⁰), q * h c = h r := by
    intro q
    let D : ℕ := ∏ i : Fin 2, ∏ j : Fin 2, (q i j).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (q i j).pos
    have hD_int : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD_pos.ne'
    have hdvd : ∀ i j : Fin 2, (q i j).den ∣ D := fun i j ↦
      (Finset.dvd_prod_of_mem (fun j' ↦ (q i j').den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : Fin 2, (q i' j').den) (Finset.mem_univ i))
    let c0 : Matrix (Fin 2) (Fin 2) ℤ := (D : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
    have hc0 : c0 ∈ (Matrix (Fin 2) (Fin 2) ℤ)⁰ := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
      · ext i j
        have h1 := congrFun (congrFun hA i) j
        simp only [c0, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left hD_int
      · ext i j
        have h1 := congrFun (congrFun hA i) j
        simp only [c0, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left hD_int
    let r : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ (q i j).num * ((D / (q i j).den : ℕ) : ℤ)
    refine ⟨r, ⟨c0, hc0⟩, ?_⟩
    ext i j
    have hhc : h c0 = (D : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext a b
      simp only [h, c0, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      split_ifs <;> simp
    rw [hhc, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
    change (D : ℚ) * q i j = ((r i j : ℤ) : ℚ)
    have hdiv := Nat.mul_div_cancel' (hdvd i j)
    dsimp [r]
    calc
      (D : ℚ) * q i j = (((q i j).den * (D / (q i j).den) : ℕ) : ℚ) * q i j := by rw [hdiv]
      _ = (q i j * ((q i j).den : ℚ)) * ((D / (q i j).den : ℕ) : ℚ) := by
        push_cast; ring
      _ = (q i j).num * ((D / (q i j).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((q i j).num * ((D / (q i j).den : ℕ) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hh : OreLocalization.IsRightOreLocalization (Matrix (Fin 2) (Fin 2) ℤ)⁰ h :=
    OreLocalization.isRightOreLocalization_iff.mpr ⟨hinj, hunit, hfrac⟩
  have hqa := RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian ℚ 2
  have : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := hqa.1
  have : IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) := hqa.2
  have hpG := OreLocalization.isPrimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh
  have hnoncomm : ¬ (∀ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b = b * a) := by
    intro hcomm
    let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![0, 0]]
    let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![1, 0]]
    have h00 := congrFun (congrFun (hcomm a b) 0) 0
    simp [a, b, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, h, hpG.1, hpG.2, hnoncomm, hh⟩

/-- Semiprime non-prime right Goldie witness: $\mathbb{Z} \times \mathbb{Z}$ is semiprime right
Goldie and not prime, with semisimple Artinian classical right quotient ring
$\mathbb{Q} \times \mathbb{Q}$. -/
theorem IsSemiprimeRing.exists_nonPrime_rightGoldie_witness :
    ∃ (R : Type) (_ : Ring R) (Q : Type) (_ : Ring Q) (h : R →+* Q),
      IsSemiprimeRing R ∧ IsRightGoldieRing R ∧ ¬ IsPrimeRing R ∧
        OreLocalization.IsRightOreLocalization R⁰ h ∧ IsSemisimpleRing Q ∧ IsArtinianRing Q := by
  let h : ℤ × ℤ →+* ℚ × ℚ :=
    { toFun := fun p ↦ (p.1, p.2)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp
      map_zero' := rfl
      map_add' := fun _ _ ↦ by simp }
  have hh : OreLocalization.IsRightOreLocalization (ℤ × ℤ)⁰ h := by
    rw [OreLocalization.isRightOreLocalization_iff]
    refine ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab ↦ ?_, fun c ↦ ?_, fun ⟨q₁, q₂⟩ ↦ ?_⟩
    · exact Prod.ext (Int.cast_injective (congrArg Prod.fst hab))
        (Int.cast_injective (congrArg Prod.snd hab))
    · have hc1 : c.1.1 ≠ 0 := fun h0 ↦ by
        have hm : (1, 0) * c.1 = (0, 0) := Prod.ext (by simp [h0]) (zero_mul _)
        exact one_ne_zero (congrArg Prod.fst ((mem_nonZeroDivisors_iff.mp c.2).2 (1, 0) hm))
      have hc2 : c.1.2 ≠ 0 := fun h0 ↦ by
        have hm : (0, 1) * c.1 = (0, 0) := Prod.ext (zero_mul _) (by simp [h0])
        exact one_ne_zero (congrArg Prod.snd ((mem_nonZeroDivisors_iff.mp c.2).2 (0, 1) hm))
      change IsUnit ((c.1.1 : ℚ), (c.1.2 : ℚ))
      rw [Prod.isUnit_iff]
      exact ⟨isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc1),
        isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc2)⟩
    · refine ⟨(q₁.num, q₂.num),
        ⟨((q₁.den : ℤ), (q₂.den : ℤ)), ?_⟩, ?_⟩
      · rw [mem_nonZeroDivisors_iff]
        refine ⟨fun ⟨x₁, x₂⟩ hx ↦ ?_, fun ⟨x₁, x₂⟩ hx ↦ ?_⟩
        · simp only [Prod.mk_mul_mk, Prod.mk_eq_zero] at hx
          exact Prod.ext
            ((mul_eq_zero.mp hx.1).resolve_left (by exact_mod_cast q₁.den_nz))
            ((mul_eq_zero.mp hx.2).resolve_left (by exact_mod_cast q₂.den_nz))
        · simp only [Prod.mk_mul_mk, Prod.mk_eq_zero] at hx
          exact Prod.ext
            ((mul_eq_zero.mp hx.1).resolve_right (by exact_mod_cast q₁.den_nz))
            ((mul_eq_zero.mp hx.2).resolve_right (by exact_mod_cast q₂.den_nz))
      · ext <;> simp [h, Rat.mul_den_eq_num]
  let e : ℚ × ℚ ≃+* ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℚ :=
    { toFun := fun p i ↦ Matrix.of fun _ _ ↦ if i = 0 then p.1 else p.2
      invFun := fun f ↦ (f 0 0 0, f 1 0 0)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun f ↦ by
        ext i a b
        fin_cases a; fin_cases b; fin_cases i <;> rfl
      map_add' := fun a b ↦ by
        ext i j k
        fin_cases i <;> rfl
      map_mul' := fun a b ↦ by
        ext i j k
        fin_cases j; fin_cases k; fin_cases i <;>
          simp [Matrix.mul_apply] }
  have hss : IsSemisimpleRing (ℚ × ℚ) :=
    isSemisimpleRing_iff_pi_matrix_divisionRing.mpr
      ⟨2, fun _ ↦ ℚ, fun _ ↦ 1, fun _ ↦ inferInstance, ⟨e⟩⟩
  have hspG := OreLocalization.isSemiprimeRing_and_isRightGoldieRing_of_isRightOreLocalization hh
  have hnotp : ¬ IsPrimeRing (ℤ × ℤ) := by
    intro hp
    rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hp
    rcases hp.2 (1, 0) (0, 1) (fun r ↦ by ext <;> simp) with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  exact ⟨ℤ × ℤ, inferInstance, ℚ × ℚ, inferInstance, h, hspG.1, hspG.2, hnotp, hh, hss,
    isArtinianRing_of_isSemisimpleRing⟩

end NoetherianAndWitnesses
