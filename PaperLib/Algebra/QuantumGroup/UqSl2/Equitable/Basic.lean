/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import TauCeti.QuantumGroups.UqSl2.Casimir.Basic

import Mathlib.Tactic

/-!
# The Equitable Presentation and Non-Homogeneous Borel Subalgebra of $U_q(\mathfrak{sl}_2)$

This module formalizes the Chevalley presentation `QuantumGroup.Chevalley 𝕜 q`, the equitable
presentation `QuantumGroup.Equitable 𝕜 q`, and the non-homogeneous Borel algebra
`QuantumGroup.BorelAlg 𝕜 q` of $U_q(\mathfrak{sl}_2)$ over an arbitrary field `𝕜` with parameter
`q : 𝕜`, establishes the algebra isomorphism between `QuantumGroup.Equitable 𝕜 q` and
`QuantumGroup.Chevalley 𝕜 q` (and over `ℂ` with `TauCeti.UqSl2 q`), and identifies the equitable
Casimir element $\Omega_e = q X + q^{-1} Y + q Z - q X Y Z$ as central.

## Main declarations

* `QuantumGroup.ChevalleyGen`, `QuantumGroup.ChevalleyRel`, `QuantumGroup.Chevalley`,
  `QuantumGroup.chevE`, `QuantumGroup.chevF`, `QuantumGroup.chevK`, `QuantumGroup.chevKInv`,
  `QuantumGroup.chevKUnit`, `QuantumGroup.chevLift`, `QuantumGroup.chev_hom_ext`,
  `QuantumGroup.chev_induction`, `QuantumGroup.chevCasimir`,
  `QuantumGroup.chevCasimir_mem_center`, `QuantumGroup.chevAut`,
  `QuantumGroup.chevRescale`, `QuantumGroup.chevalleyEquivTauCeti`.
* `QuantumGroup.EquitableGen`, `QuantumGroup.EquitableRel`, `QuantumGroup.Equitable`,
  `QuantumGroup.eqX`, `QuantumGroup.eqXInv`, `QuantumGroup.eqY`, `QuantumGroup.eqZ`,
  `QuantumGroup.eqXUnit`, `QuantumGroup.eqLift`, `QuantumGroup.eq_hom_ext`,
  `QuantumGroup.eq_induction`, `QuantumGroup.eqCasimir`, `QuantumGroup.eqCasimir_mem_center`.
* `QuantumGroup.BorelGen`, `QuantumGroup.BorelRel`, `QuantumGroup.BorelAlg`,
  `QuantumGroup.borelY`, `QuantumGroup.borelZ`, `QuantumGroup.borelLift`,
  `QuantumGroup.borel_hom_ext`, `QuantumGroup.borelToEquitable`,
  `QuantumGroup.equitableBorel`.
* `QuantumGroup.equitableEquivChevalley`, `QuantumGroup.equitableEquivChevalley_eqCasimir`,
  `QuantumGroup.equitableEquivChevalleyAlt`, `QuantumGroup.equitableEquivTauCeti`,
  `QuantumGroup.equitableEquivTauCetiAlt`.
-/

@[expose] public section

namespace QuantumGroup

open TauCeti TauCeti.UqSl2

/-! ### 1. Chevalley $U_q(\mathfrak{sl}_2)$ over an arbitrary field -/

section ChevalleyPresentation

/-- The four generator labels of the Chevalley presentation of $U_q(\mathfrak{sl}_2)$. -/
inductive ChevalleyGen | e | f | k | kInv deriving DecidableEq

/-- The defining relations of the Chevalley presentation of $U_q(\mathfrak{sl}_2)$ over `𝕜`. -/
inductive ChevalleyRel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 ChevalleyGen → FreeAlgebra 𝕜 ChevalleyGen → Prop
  | k_mul_kInv : ChevalleyRel q (FreeAlgebra.ι 𝕜 .k * FreeAlgebra.ι 𝕜 .kInv) 1
  | kInv_mul_k : ChevalleyRel q (FreeAlgebra.ι 𝕜 .kInv * FreeAlgebra.ι 𝕜 .k) 1
  | k_mul_e : ChevalleyRel q (FreeAlgebra.ι 𝕜 .k * FreeAlgebra.ι 𝕜 .e)
      (q ^ 2 • (FreeAlgebra.ι 𝕜 .e * FreeAlgebra.ι 𝕜 .k))
  | k_mul_f : ChevalleyRel q (FreeAlgebra.ι 𝕜 .k * FreeAlgebra.ι 𝕜 .f)
      (q⁻¹ ^ 2 • (FreeAlgebra.ι 𝕜 .f * FreeAlgebra.ι 𝕜 .k))
  | e_mul_f_sub_f_mul_e : ChevalleyRel q
      (FreeAlgebra.ι 𝕜 .e * FreeAlgebra.ι 𝕜 .f - FreeAlgebra.ι 𝕜 .f * FreeAlgebra.ι 𝕜 .e)
      ((q - q⁻¹)⁻¹ • (FreeAlgebra.ι 𝕜 .k - FreeAlgebra.ι 𝕜 .kInv))

/-- The Chevalley presentation of $U_q(\mathfrak{sl}_2)$ over an arbitrary field `𝕜`. -/
def Chevalley (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (ChevalleyRel (𝕜 := 𝕜) q)

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (Chevalley 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (ChevalleyRel (𝕜 := 𝕜) q)))

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (Chevalley 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (ChevalleyRel (𝕜 := 𝕜) q)))

section ChevalleyAPI

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient map from the free algebra to `Chevalley 𝕜 q`. -/
def chevMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 ChevalleyGen →ₐ[𝕜] Chevalley 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (ChevalleyRel (𝕜 := 𝕜) q)

/-- The image of a generator label in `Chevalley 𝕜 q`. -/
def chevGenerator (q : 𝕜) (g : ChevalleyGen) : Chevalley 𝕜 q := chevMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem chevMkAlgHom_ι (q : 𝕜) (g : ChevalleyGen) :
    chevMkAlgHom q (FreeAlgebra.ι 𝕜 g) = chevGenerator q g := (rfl)

/-- The raising generator `E` of `Chevalley 𝕜 q`. -/
abbrev chevE (q : 𝕜) : Chevalley 𝕜 q := chevGenerator q .e

/-- The lowering generator `F` of `Chevalley 𝕜 q`. -/
abbrev chevF (q : 𝕜) : Chevalley 𝕜 q := chevGenerator q .f

/-- The Cartan generator `K` of `Chevalley 𝕜 q`. -/
abbrev chevK (q : 𝕜) : Chevalley 𝕜 q := chevGenerator q .k

/-- The inverse Cartan generator `K⁻¹` of `Chevalley 𝕜 q`. -/
abbrev chevKInv (q : 𝕜) : Chevalley 𝕜 q := chevGenerator q .kInv

private lemma chev_rel {a b : FreeAlgebra 𝕜 ChevalleyGen} (h : ChevalleyRel (𝕜 := 𝕜) q a b) :
    chevMkAlgHom q a = chevMkAlgHom q b := RingQuot.mkAlgHom_rel 𝕜 h

/-- `K` is a left inverse of `K⁻¹` in `Chevalley 𝕜 q`. -/
@[simp] theorem chevK_mul_chevKInv : chevK q * chevKInv q = 1 := by
  simpa only [map_mul, map_one, chevMkAlgHom_ι] using chev_rel (.k_mul_kInv : ChevalleyRel q _ _)

/-- `K⁻¹` is a left inverse of `K` in `Chevalley 𝕜 q`. -/
@[simp] theorem chevKInv_mul_chevK : chevKInv q * chevK q = 1 := by
  simpa only [map_mul, map_one, chevMkAlgHom_ι] using chev_rel (.kInv_mul_k : ChevalleyRel q _ _)

/-- The defining commutation relation `K E = q² E K` in `Chevalley 𝕜 q`. -/
theorem chevK_mul_chevE : chevK q * chevE q = q ^ 2 • (chevE q * chevK q) := by
  simpa only [map_mul, map_smul, chevMkAlgHom_ι] using chev_rel (.k_mul_e : ChevalleyRel q _ _)

/-- The defining commutation relation `K F = q⁻² F K` in `Chevalley 𝕜 q`. -/
theorem chevK_mul_chevF : chevK q * chevF q = q⁻¹ ^ 2 • (chevF q * chevK q) := by
  simpa only [map_mul, map_smul, chevMkAlgHom_ι] using chev_rel (.k_mul_f : ChevalleyRel q _ _)

/-- The defining commutator relation `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)` in `Chevalley 𝕜 q`. -/
theorem chevE_mul_chevF_sub :
    chevE q * chevF q - chevF q * chevE q = (q - q⁻¹)⁻¹ • (chevK q - chevKInv q) := by
  simpa only [map_sub, map_mul, map_smul, chevMkAlgHom_ι] using
    chev_rel (.e_mul_f_sub_f_mul_e : ChevalleyRel q _ _)

/-- The Cartan generator `K` packaged as a unit in `Chevalley 𝕜 q`. -/
def chevKUnit (q : 𝕜) : (Chevalley 𝕜 q)ˣ :=
  ⟨chevK q, chevKInv q, chevK_mul_chevKInv, chevKInv_mul_chevK⟩

@[simp] theorem chevKUnit_val : (chevKUnit q : Chevalley 𝕜 q) = chevK q := (rfl)

@[simp] theorem chevKUnit_inv : ↑(chevKUnit q)⁻¹ = chevKInv q := (rfl)

@[simp] theorem chevK_mul_chevKInv_mul (a : Chevalley 𝕜 q) : chevK q * (chevKInv q * a) = a :=
  Units.mul_inv_cancel_left (chevKUnit q) a

@[simp] theorem chevKInv_mul_chevK_mul (a : Chevalley 𝕜 q) : chevKInv q * (chevK q * a) = a :=
  Units.inv_mul_cancel_left (chevKUnit q) a

@[simp] private theorem chevE_zero : chevE (0 : 𝕜) = 0 := by
  rw [← chevKInv_mul_chevK_mul (chevE (0 : 𝕜)), chevK_mul_chevE]; simp

@[simp] private theorem chevF_zero : chevF (0 : 𝕜) = 0 := by
  rw [← chevKInv_mul_chevK_mul (chevF (0 : 𝕜)), chevK_mul_chevF]; simp

/-- The derived commutation relation `E K⁻¹ = q² K⁻¹ E`. -/
theorem chevE_mul_chevKInv : chevE q * chevKInv q = q ^ 2 • (chevKInv q * chevE q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := chevKUnit q) (x := chevE q)
    (y := q ^ 2 • chevE q) (by rw [SemiconjBy, chevKUnit_val, chevK_mul_chevE,
      smul_mul_assoc])).eq
  rw [chevKUnit_inv, mul_smul_comm] at h; exact h.symm

/-- The derived commutation relation `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem chevKInv_mul_chevE : chevKInv q * chevE q = q⁻¹ ^ 2 • (chevE q * chevKInv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [chevE_mul_chevKInv, smul_smul, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul]

/-- The derived commutation relation `F K⁻¹ = q⁻² K⁻¹ F`. -/
theorem chevF_mul_chevKInv : chevF q * chevKInv q = q⁻¹ ^ 2 • (chevKInv q * chevF q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := chevKUnit q) (x := chevF q)
    (y := q⁻¹ ^ 2 • chevF q) (by rw [SemiconjBy, chevKUnit_val, chevK_mul_chevF,
      smul_mul_assoc])).eq
  rw [chevKUnit_inv, mul_smul_comm] at h; exact h.symm

/-- The derived commutation relation `K⁻¹ F = q² F K⁻¹`. -/
theorem chevKInv_mul_chevF : chevKInv q * chevF q = q ^ 2 • (chevF q * chevKInv q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [chevF_mul_chevKInv, smul_smul, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_smul]

/-- The derived commutation relation `E K = q⁻² K E`. -/
theorem chevE_mul_chevK : chevE q * chevK q = q⁻¹ ^ 2 • (chevK q * chevE q) := by
  calc chevE q * chevK q = chevK q * (chevKInv q * chevE q) * chevK q := by
        rw [chevK_mul_chevKInv_mul]
    _ = q⁻¹ ^ 2 • (chevK q * chevE q) := by
        rw [chevKInv_mul_chevE, mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc, chevKInv_mul_chevK, mul_one]

/-- The derived commutation relation `F K = q² K F`. -/
theorem chevF_mul_chevK : chevF q * chevK q = q ^ 2 • (chevK q * chevF q) := by
  calc chevF q * chevK q = chevK q * (chevKInv q * chevF q) * chevK q := by
        rw [chevK_mul_chevKInv_mul]
    _ = q ^ 2 • (chevK q * chevF q) := by
        rw [chevKInv_mul_chevF, mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc, chevKInv_mul_chevK, mul_one]

/-- The Cartan unit `chevKUnit q` commutes with `chevF q * chevE q`. -/
theorem commute_chevKUnit_chevF_mul_chevE :
    Commute (chevKUnit q : Chevalley 𝕜 q) (chevF q * chevE q) := by
  rw [Units.commute_iff_mul_inv_cancel]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · calc (chevKUnit q : Chevalley 𝕜 q) * (chevF q * chevE q) * ↑(chevKUnit q)⁻¹
        = (chevK q * chevF q) * (chevE q * chevKInv q) := by
          rw [chevKUnit_val, chevKUnit_inv]; simp only [mul_assoc]
      _ = (q⁻¹ ^ 2 * q ^ 2) • (chevF q * (chevK q * (chevKInv q * chevE q))) := by
          rw [chevK_mul_chevF, chevE_mul_chevKInv, smul_mul_smul_comm]; simp only [mul_assoc]
      _ = chevF q * chevE q := by
          rw [← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul, chevK_mul_chevKInv_mul]

/-- Universal property of `Chevalley 𝕜 q`: any four elements satisfying the defining relations
induce a `𝕜`-algebra homomorphism `Chevalley 𝕜 q →ₐ[𝕜] B`. -/
def chevLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk : vk * vkInv = 1) (hk' : vkInv * vk = 1)
    (hke : vk * ve = q ^ 2 • (ve * vk)) (hkf : vk * vf = q⁻¹ ^ 2 • (vf * vk))
    (hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vk - vkInv)) : Chevalley 𝕜 q →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜
    (fun | .e => ve | .f => vf | .k => vk | .kInv => vkInv), by
    rintro _ _ (h | h | h | h | h)
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk'
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hke
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hkf
    · simpa only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hef⟩

section LiftProps
variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp] theorem chevLift_e (q : 𝕜) (ve vf vk vkInv : B) (hk hk' hke hkf hef) :
    chevLift q ve vf vk vkInv hk hk' hke hkf hef (chevE q) = ve :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem chevLift_f (q : 𝕜) (ve vf vk vkInv : B) (hk hk' hke hkf hef) :
    chevLift q ve vf vk vkInv hk hk' hke hkf hef (chevF q) = vf :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem chevLift_k (q : 𝕜) (ve vf vk vkInv : B) (hk hk' hke hkf hef) :
    chevLift q ve vf vk vkInv hk hk' hke hkf hef (chevK q) = vk :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem chevLift_kInv (q : 𝕜) (ve vf vk vkInv : B) (hk hk' hke hkf hef) :
    chevLift q ve vf vk vkInv hk hk' hke hkf hef (chevKInv q) = vkInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms from `Chevalley 𝕜 q` agreeing on `E`, `F`, `K` are equal. -/
@[ext high]
theorem chev_hom_ext {F G : Chevalley 𝕜 q →ₐ[𝕜] B}
    (he : F (chevE q) = G (chevE q)) (hf : F (chevF q) = G (chevF q))
    (hk : F (chevK q) = G (chevK q)) : F = G := by
  have hkInv : F (chevKInv q) = G (chevKInv q) :=
    left_inv_eq_right_inv (a := G (chevK q))
      (by rw [← hk, ← map_mul, chevKInv_mul_chevK, map_one])
      (by rw [← map_mul, chevK_mul_chevKInv, map_one])
  apply RingQuot.ringQuot_ext' 𝕜 F G; apply FreeAlgebra.hom_ext; funext g; cases g <;> assumption
end LiftProps

/-- The four Chevalley generators generate `Chevalley 𝕜 q` as a `𝕜`-algebra. -/
theorem chev_adjoin_range_generator (q : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (chevGenerator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (chevGenerator q) = chevMkAlgHom q := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]; exact RingQuot.mkAlgHom_surjective 𝕜 (ChevalleyRel (𝕜 := 𝕜) q)

/-- Algebraic induction principle for `Chevalley 𝕜 q`. -/
@[elab_as_elim]
theorem chev_induction {C : Chevalley 𝕜 q → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (Chevalley 𝕜 q) c))
    (generator : ∀ g, C (chevGenerator q g)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : Chevalley 𝕜 q) : C a := by
  induction (chev_adjoin_range_generator q ▸ Algebra.mem_top :
      a ∈ Algebra.adjoin 𝕜 (Set.range (chevGenerator q))) using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨g, rfl⟩ := hx; exact generator g
  | algebraMap c => exact algebraMap c
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | mul _ _ _ _ hx hy => exact mul _ _ hx hy

/-- An element of `Chevalley 𝕜 q` commuting with `E`, `F`, and `K` is central. -/
theorem chev_commute_of_commute_generators {z : Chevalley 𝕜 q}
    (he : Commute (chevE q) z) (hf : Commute (chevF q) z)
    (hk : Commute (chevK q) z) (a : Chevalley 𝕜 q) : Commute a z := by
  have hkInv : Commute (chevKInv q) z := by
    rw [← chevKUnit_inv]; exact Commute.units_inv_left (by rwa [chevKUnit_val])
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := 𝕜)
    (s := Set.range (chevGenerator q)) (chev_adjoin_range_generator q ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨g, rfl⟩; cases g; exacts [he.symm, hf.symm, hk.symm, hkInv.symm]

/-- The quantum Casimir element $\Omega_c = F E + (q - q^{-1})^{-2} (q K + q^{-1} K^{-1})$. -/
def chevCasimir (q : 𝕜) : Chevalley 𝕜 q :=
  chevF q * chevE q + ((q - q⁻¹) ^ 2)⁻¹ • (q • chevK q + q⁻¹ • chevKInv q)

/-- Defining formula for `chevCasimir`. -/
theorem chevCasimir_def (q : 𝕜) :
    chevCasimir q = chevF q * chevE q + ((q - q⁻¹) ^ 2)⁻¹ • (q • chevK q + q⁻¹ • chevKInv q) :=
  (rfl)

/-- Normal-ordered form $\Omega_c = E F + (q - q^{-1})^{-2} (q^{-1} K + q K^{-1})$. -/
theorem chevCasimir_eq_e_mul_f :
    chevCasimir q = chevE q * chevF q + ((q - q⁻¹) ^ 2)⁻¹ • (q⁻¹ • chevK q + q • chevKInv q) := by
  rw [chevCasimir_def, eq_add_of_sub_eq' (chevE_mul_chevF_sub (q := q))]
  match_scalars; · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd <;>
      [simp [hd]; (have hq := ne_zero_of_sub_inv_ne_zero hd; field_simp; ring)]

private lemma commute_chevK_chevCasimir : Commute (chevK q) (chevCasimir q) := by
  have hfe : Commute (chevK q) (chevF q * chevE q) := by
    simpa [chevKUnit_val] using commute_chevKUnit_chevF_mul_chevE (q := q)
  have hkInv : Commute (chevK q) (chevKInv q) := by
    rw [Commute, SemiconjBy, chevK_mul_chevKInv, chevKInv_mul_chevK]
  rw [chevCasimir_def]
  exact hfe.add_right (((Commute.refl _).smul_right q).add_right
    (hkInv.smul_right q⁻¹) |>.smul_right _)

private lemma commute_chevE_chevCasimir : Commute (chevE q) (chevCasimir q) := by
  rw [Commute, SemiconjBy, chevCasimir_def, mul_add, add_mul, ← mul_assoc,
    eq_add_of_sub_eq' (chevE_mul_chevF_sub (q := q))]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc, chevK_mul_chevE,
    chevKInv_mul_chevE]
  match_scalars; · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd <;>
      [simp [hd]; (have hq := ne_zero_of_sub_inv_ne_zero hd; field_simp; ring)]

private lemma commute_chevF_chevCasimir : Commute (chevF q) (chevCasimir q) := by
  have hfe : chevF q * chevE q = chevE q * chevF q - (q - q⁻¹)⁻¹ • (chevK q - chevKInv q) := by
    rw [← chevE_mul_chevF_sub]; abel
  rw [Commute, SemiconjBy, chevCasimir_eq_e_mul_f, mul_add, add_mul, ← mul_assoc, hfe]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc, chevK_mul_chevF,
    chevKInv_mul_chevF]
  match_scalars; · rfl
  all_goals
    rcases eq_or_ne (q - q⁻¹) 0 with hd | hd <;>
      [simp [hd]; (have hq := ne_zero_of_sub_inv_ne_zero hd; field_simp; ring)]

/-- The quantum Casimir element `chevCasimir q` lies in the center of `Chevalley 𝕜 q`. -/
theorem chevCasimir_mem_center : chevCasimir q ∈ Subalgebra.center 𝕜 (Chevalley 𝕜 q) :=
  Subalgebra.mem_center_iff.mpr fun a ↦
    (chev_commute_of_commute_generators commute_chevE_chevCasimir commute_chevF_chevCasimir
      commute_chevK_chevCasimir a).eq

/-- The Chevalley involution on `Chevalley 𝕜 q`, exchanging `E ↔ F` and `K ↔ K⁻¹`. -/
def chevAut (q : 𝕜) : Chevalley 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  let φ : Chevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q :=
    chevLift q (chevF q) (chevE q) (chevKInv q) (chevK q)
      chevKInv_mul_chevK chevK_mul_chevKInv chevKInv_mul_chevF chevKInv_mul_chevE (by
        rw [← neg_sub (chevE q * chevF q), chevE_mul_chevF_sub, ← smul_neg, neg_sub])
  have hφ : φ.comp φ = AlgHom.id 𝕜 (Chevalley 𝕜 q) := by apply chev_hom_ext <;> simp [φ]
  AlgEquiv.ofAlgHom φ φ hφ hφ

@[simp] theorem chevAut_e : chevAut q (chevE q) = chevF q := by dsimp [chevAut]; exact chevLift_e ..

@[simp] theorem chevAut_f : chevAut q (chevF q) = chevE q := by dsimp [chevAut]; exact chevLift_f ..

@[simp] theorem chevAut_k : chevAut q (chevK q) = chevKInv q := by
  dsimp [chevAut]; exact chevLift_k ..

@[simp] theorem chevAut_kInv : chevAut q (chevKInv q) = chevK q := by
  dsimp [chevAut]; exact chevLift_kInv ..

@[simp] theorem chevAut_symm : (chevAut q).symm = chevAut q := (rfl)

@[simp] theorem chevAut_chevAut (a : Chevalley 𝕜 q) : chevAut q (chevAut q a) = a :=
  (chevAut q).left_inv a

@[simp] theorem chevAut_casimir : chevAut q (chevCasimir q) = chevCasimir q := by
  nth_rw 1 [chevCasimir_def]
  simp only [map_add, map_mul, map_smul, chevAut_f, chevAut_e, chevAut_k, chevAut_kInv]
  rw [add_comm (q • chevKInv q), ← chevCasimir_eq_e_mul_f]

/-- The rescaling automorphism of `Chevalley 𝕜 q` sending `E ↦ a E K^ℓ`, `F ↦ a⁻¹ K^{-ℓ} F`,
and `K ↦ K`. -/
def chevRescale (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) : Chevalley 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  let hom (c : 𝕜) (hc : c ≠ 0) (m : ℤ) : Chevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q :=
    chevLift q
      (c • (chevE q * ((chevKUnit q ^ m : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q)))
      (c⁻¹ • (((chevKUnit q ^ (-m) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) * chevF q))
      (chevK q) (chevKInv q) chevK_mul_chevKInv chevKInv_mul_chevK
      (by
        have hcK : Commute (chevK q) ((chevKUnit q ^ m : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) :=
          Commute.units_zpow_right (by simpa only [chevKUnit_val] using Commute.refl (chevK q)) m
        rw [mul_smul_comm, ← mul_assoc, chevK_mul_chevE, smul_mul_assoc, smul_comm, mul_assoc,
          hcK.eq, ← mul_assoc, smul_mul_assoc])
      (by
        have hcK :
            Commute (chevK q) ((chevKUnit q ^ (-m) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) :=
          Commute.units_zpow_right (by simpa only [chevKUnit_val] using Commute.refl (chevK q))
            (-m)
        rw [mul_smul_comm, ← mul_assoc, hcK.eq, mul_assoc, chevK_mul_chevF, mul_smul_comm,
          smul_comm c⁻¹, smul_mul_assoc, mul_assoc])
      (by
        have hkl : ((chevKUnit q ^ m : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) *
            ((chevKUnit q ^ (-m) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        have hlk : ((chevKUnit q ^ (-m) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) *
            ((chevKUnit q ^ m : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        have hcF := (commute_chevKUnit_chevF_mul_chevE (q := q)).units_zpow_left (-m)
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc,
          one_smul, one_smul, mul_assoc (chevE q), ← mul_assoc _ _ (chevF q), hkl, one_mul,
          mul_assoc _ (chevF q), ← mul_assoc (chevF q), ← mul_assoc _ (chevF q * chevE q), hcF.eq,
          mul_assoc, hlk, mul_one, chevE_mul_chevF_sub])
  have hkUnit (c : 𝕜) (hc : c ≠ 0) (m r : ℤ) :
      hom c hc m ((chevKUnit q ^ r : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) =
        ((chevKUnit q ^ r : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) := by
    let φ : Chevalley 𝕜 q →* Chevalley 𝕜 q := hom c hc m
    have hu : Units.map φ (chevKUnit q) = chevKUnit q := by ext; simp [φ, hom]
    simpa only [hu, Units.coe_map, φ, AlgHom.coe_toMonoidHom] using
      congrArg (fun u : (Chevalley 𝕜 q)ˣ ↦ (u : Chevalley 𝕜 q))
        ((Units.map φ).map_zpow (chevKUnit q) r)
  have hcomp (c : 𝕜) (hc : c ≠ 0) (m : ℤ) :
      (hom c hc m).comp (hom c⁻¹ (inv_ne_zero hc) (-m)) = AlgHom.id 𝕜 (Chevalley 𝕜 q) := by
    apply chev_hom_ext
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom, chevLift_e, map_smul, map_mul, inv_inv]
      change _ • (_ * hom c hc m ↑(chevKUnit q ^ (-m))) = _
      rw [hkUnit c hc, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_assoc,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hom, chevLift_f, map_smul, map_mul, neg_neg,
        inv_inv]
      change _ • (hom c hc m ↑(chevKUnit q ^ m) * _) = _
      rw [hkUnit c hc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul, ← mul_assoc,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
    · simp [hom]
  AlgEquiv.ofAlgHom (hom a ha ℓ) (hom a⁻¹ (inv_ne_zero ha) (-ℓ)) (hcomp a ha ℓ)
    (by simpa only [inv_inv, neg_neg] using hcomp a⁻¹ (inv_ne_zero ha) (-ℓ))

@[simp] theorem chevRescale_e (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevE q) =
      a • (chevE q * ((chevKUnit q ^ ℓ : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q)) := by
  dsimp [chevRescale]; exact chevLift_e ..

@[simp] theorem chevRescale_f (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevF q) =
      a⁻¹ • (((chevKUnit q ^ (-ℓ) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) * chevF q) := by
  dsimp [chevRescale]; exact chevLift_f ..

@[simp] theorem chevRescale_k (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevK q) = chevK q := by dsimp [chevRescale]; exact chevLift_k ..

@[simp] theorem chevRescale_kInv (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevKInv q) = chevKInv q := by dsimp [chevRescale]; exact chevLift_kInv ..

@[simp] theorem chevRescale_kUnit_zpow (q a : 𝕜) (ha : a ≠ 0) (ℓ r : ℤ) :
    chevRescale q a ha ℓ ((chevKUnit q ^ r : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) =
      ((chevKUnit q ^ r : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) := by
  let φ : Chevalley 𝕜 q →* Chevalley 𝕜 q :=
    (chevRescale q a ha ℓ : Chevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q)
  have hu : Units.map φ (chevKUnit q) = chevKUnit q := by ext; simp [φ]
  simpa only [hu, Units.coe_map, φ, AlgHom.coe_toMonoidHom, AlgEquiv.coe_toAlgHom] using
    congrArg (fun u : (Chevalley 𝕜 q)ˣ ↦ (u : Chevalley 𝕜 q))
      ((Units.map φ).map_zpow (chevKUnit q) r)

@[simp] theorem chevRescale_symm (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    (chevRescale q a ha ℓ).symm = chevRescale q a⁻¹ (inv_ne_zero ha) (-ℓ) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply chev_hom_ext
  · change (chevRescale q a ha ℓ).symm (chevE q) =
      (chevRescale q a⁻¹ (inv_ne_zero ha) (-ℓ)) (chevE q)
    rw [AlgEquiv.symm_apply_eq, chevRescale_e, map_smul, map_mul, chevRescale_e,
      chevRescale_kUnit_zpow, smul_mul_assoc, smul_smul, inv_mul_cancel₀ ha, one_smul, mul_assoc,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
  · change (chevRescale q a ha ℓ).symm (chevF q) =
      (chevRescale q a⁻¹ (inv_ne_zero ha) (-ℓ)) (chevF q)
    rw [AlgEquiv.symm_apply_eq, chevRescale_f, inv_inv, neg_neg, map_smul, map_mul, chevRescale_f,
      chevRescale_kUnit_zpow, mul_smul_comm, smul_smul, mul_inv_cancel₀ ha, one_smul, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  · change (chevRescale q a ha ℓ).symm (chevK q) =
      (chevRescale q a⁻¹ (inv_ne_zero ha) (-ℓ)) (chevK q)
    rw [AlgEquiv.symm_apply_eq, chevRescale_k, chevRescale_k]

end ChevalleyAPI

/-- Canonical `ℂ`-algebra isomorphism between `Chevalley ℂ q` and `TauCeti.UqSl2 q`. -/
noncomputable def chevalleyEquivTauCeti (q : ℂ) : Chevalley ℂ q ≃ₐ[ℂ] UqSl2 q :=
  let fwd : Chevalley ℂ q →ₐ[ℂ] UqSl2 q :=
    chevLift q (e q) (f q) (k q) (kInv q) k_mul_kInv kInv_mul_k k_mul_e k_mul_f
      e_mul_f_sub_f_mul_e
  let bwd : UqSl2 q →ₐ[ℂ] Chevalley ℂ q :=
    UqSl2.lift ⟨chevE q, chevF q, chevK q, chevKInv q, chevK_mul_chevKInv, chevKInv_mul_chevK,
      chevK_mul_chevE, chevK_mul_chevF, chevE_mul_chevF_sub⟩
  AlgEquiv.ofAlgHom fwd bwd
    (by apply UqSl2.hom_ext <;> simp [fwd, bwd])
    (by apply chev_hom_ext <;> simp [fwd, bwd])

@[simp] theorem chevalleyEquivTauCeti_e (q : ℂ) : chevalleyEquivTauCeti q (chevE q) = e q := by
  dsimp [chevalleyEquivTauCeti]; exact chevLift_e ..

@[simp] theorem chevalleyEquivTauCeti_f (q : ℂ) : chevalleyEquivTauCeti q (chevF q) = f q := by
  dsimp [chevalleyEquivTauCeti]; exact chevLift_f ..

@[simp] theorem chevalleyEquivTauCeti_k (q : ℂ) : chevalleyEquivTauCeti q (chevK q) = k q := by
  dsimp [chevalleyEquivTauCeti]; exact chevLift_k ..

@[simp] theorem chevalleyEquivTauCeti_kInv (q : ℂ) :
    chevalleyEquivTauCeti q (chevKInv q) = kInv q := by
  dsimp [chevalleyEquivTauCeti]; exact chevLift_kInv ..

@[simp] theorem chevalleyEquivTauCeti_symm_e (q : ℂ) :
    (chevalleyEquivTauCeti q).symm (e q) = chevE q := by
  rw [AlgEquiv.symm_apply_eq, chevalleyEquivTauCeti_e]

@[simp] theorem chevalleyEquivTauCeti_symm_f (q : ℂ) :
    (chevalleyEquivTauCeti q).symm (f q) = chevF q := by
  rw [AlgEquiv.symm_apply_eq, chevalleyEquivTauCeti_f]

@[simp] theorem chevalleyEquivTauCeti_symm_k (q : ℂ) :
    (chevalleyEquivTauCeti q).symm (k q) = chevK q := by
  rw [AlgEquiv.symm_apply_eq, chevalleyEquivTauCeti_k]

@[simp] theorem chevalleyEquivTauCeti_symm_kInv (q : ℂ) :
    (chevalleyEquivTauCeti q).symm (kInv q) = chevKInv q := by
  rw [AlgEquiv.symm_apply_eq, chevalleyEquivTauCeti_kInv]

/-- `chevalleyEquivTauCeti q` maps `chevCasimir q` to `TauCeti.UqSl2.casimir q`. -/
@[simp] theorem chevalleyEquivTauCeti_casimir (q : ℂ) :
    chevalleyEquivTauCeti q (chevCasimir q) = casimir q := by
  rw [chevCasimir_def, casimir_def, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    chevalleyEquivTauCeti_f, chevalleyEquivTauCeti_e, chevalleyEquivTauCeti_k,
    chevalleyEquivTauCeti_kInv]

end ChevalleyPresentation

/-! ### 2. Equitable presentation and non-homogeneous Borel subalgebra -/

section EquitablePresentation

/-- The four generator labels of the equitable presentation of $U_q(\mathfrak{sl}_2)$. -/
inductive EquitableGen | x | xInv | y | z deriving DecidableEq

/-- The defining relations of the equitable presentation of $U_q(\mathfrak{sl}_2)$ over `𝕜`. -/
inductive EquitableRel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 EquitableGen → FreeAlgebra 𝕜 EquitableGen → Prop
  | x_mul_xInv : EquitableRel q (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .xInv) 1
  | xInv_mul_x : EquitableRel q (FreeAlgebra.ι 𝕜 .xInv * FreeAlgebra.ι 𝕜 .x) 1
  | x_qcomm_y : EquitableRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .y) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .y * FreeAlgebra.ι 𝕜 .x))) 1
  | y_qcomm_z : EquitableRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .y * FreeAlgebra.ι 𝕜 .z) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .z * FreeAlgebra.ι 𝕜 .y))) 1
  | z_qcomm_x : EquitableRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .z * FreeAlgebra.ι 𝕜 .x) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .z))) 1

/-- The equitable presentation of $U_q(\mathfrak{sl}_2)$ over an arbitrary field `𝕜`. -/
def Equitable (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ := RingQuot (EquitableRel (𝕜 := 𝕜) q)

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (Equitable 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (EquitableRel (𝕜 := 𝕜) q)))

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (Equitable 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (EquitableRel (𝕜 := 𝕜) q)))

section EquitableAPI

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient map from the free algebra to `Equitable 𝕜 q`. -/
def eqMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 EquitableGen →ₐ[𝕜] Equitable 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (EquitableRel (𝕜 := 𝕜) q)

/-- The image of a generator label in `Equitable 𝕜 q`. -/
def eqGenerator (q : 𝕜) (g : EquitableGen) : Equitable 𝕜 q := eqMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem eqMkAlgHom_ι (q : 𝕜) (g : EquitableGen) :
    eqMkAlgHom q (FreeAlgebra.ι 𝕜 g) = eqGenerator q g := (rfl)

/-- The generator `X` of `Equitable 𝕜 q`. -/
abbrev eqX (q : 𝕜) : Equitable 𝕜 q := eqGenerator q .x

/-- The inverse generator `X⁻¹` of `Equitable 𝕜 q`. -/
abbrev eqXInv (q : 𝕜) : Equitable 𝕜 q := eqGenerator q .xInv

/-- The generator `Y` of `Equitable 𝕜 q`. -/
abbrev eqY (q : 𝕜) : Equitable 𝕜 q := eqGenerator q .y

/-- The generator `Z` of `Equitable 𝕜 q`. -/
abbrev eqZ (q : 𝕜) : Equitable 𝕜 q := eqGenerator q .z

private lemma eq_rel {a b : FreeAlgebra 𝕜 EquitableGen} (h : EquitableRel (𝕜 := 𝕜) q a b) :
    eqMkAlgHom q a = eqMkAlgHom q b := RingQuot.mkAlgHom_rel 𝕜 h

/-- `X` is a left inverse of `X⁻¹` in `Equitable 𝕜 q`. -/
@[simp] theorem eqX_mul_eqXInv : eqX q * eqXInv q = 1 := by
  simpa only [map_mul, map_one, eqMkAlgHom_ι] using eq_rel (.x_mul_xInv : EquitableRel q _ _)

/-- `X⁻¹` is a left inverse of `X` in `Equitable 𝕜 q`. -/
@[simp] theorem eqXInv_mul_eqX : eqXInv q * eqX q = 1 := by
  simpa only [map_mul, map_one, eqMkAlgHom_ι] using eq_rel (.xInv_mul_x : EquitableRel q _ _)

/-- The normalized $q$-commutation relation between `X` and `Y`. -/
theorem eqX_qcomm_eqY : (q - q⁻¹)⁻¹ • (q • (eqX q * eqY q) - q⁻¹ • (eqY q * eqX q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, eqMkAlgHom_ι] using
    eq_rel (.x_qcomm_y : EquitableRel q _ _)

/-- The normalized $q$-commutation relation between `Y` and `Z`. -/
theorem eqY_qcomm_eqZ : (q - q⁻¹)⁻¹ • (q • (eqY q * eqZ q) - q⁻¹ • (eqZ q * eqY q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, eqMkAlgHom_ι] using
    eq_rel (.y_qcomm_z : EquitableRel q _ _)

/-- The normalized $q$-commutation relation between `Z` and `X`. -/
theorem eqZ_qcomm_eqX : (q - q⁻¹)⁻¹ • (q • (eqZ q * eqX q) - q⁻¹ • (eqX q * eqZ q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, eqMkAlgHom_ι] using
    eq_rel (.z_qcomm_x : EquitableRel q _ _)

private lemma smul_qcomm_eq_one_imp {A : Type*} [Ring A] [Algebra 𝕜 A] {d : 𝕜} (hd : d ≠ 0)
    {u : A} (h : d⁻¹ • u = 1) : u = d • 1 := by
  simpa only [smul_smul, mul_inv_cancel₀ hd, one_smul] using congrArg (d • ·) h

/-- Expanded equitable relation `q X Y - q⁻¹ Y X = (q - q⁻¹) • 1` when `q - q⁻¹ ≠ 0`. -/
theorem eqX_mul_eqY_sub (hqd : q - q⁻¹ ≠ 0) :
    q • (eqX q * eqY q) - q⁻¹ • (eqY q * eqX q) = (q - q⁻¹) • (1 : Equitable 𝕜 q) :=
  smul_qcomm_eq_one_imp hqd eqX_qcomm_eqY

/-- Expanded equitable relation `q Y Z - q⁻¹ Z Y = (q - q⁻¹) • 1` when `q - q⁻¹ ≠ 0`. -/
theorem eqY_mul_eqZ_sub (hqd : q - q⁻¹ ≠ 0) :
    q • (eqY q * eqZ q) - q⁻¹ • (eqZ q * eqY q) = (q - q⁻¹) • (1 : Equitable 𝕜 q) :=
  smul_qcomm_eq_one_imp hqd eqY_qcomm_eqZ

/-- Expanded equitable relation `q Z X - q⁻¹ X Z = (q - q⁻¹) • 1` when `q - q⁻¹ ≠ 0`. -/
theorem eqZ_mul_eqX_sub (hqd : q - q⁻¹ ≠ 0) :
    q • (eqZ q * eqX q) - q⁻¹ • (eqX q * eqZ q) = (q - q⁻¹) • (1 : Equitable 𝕜 q) :=
  smul_qcomm_eq_one_imp hqd eqZ_qcomm_eqX

/-- The equitable generator `X` packaged as a unit in `Equitable 𝕜 q`. -/
def eqXUnit (q : 𝕜) : (Equitable 𝕜 q)ˣ := ⟨eqX q, eqXInv q, eqX_mul_eqXInv, eqXInv_mul_eqX⟩

@[simp] theorem eqXUnit_val : (eqXUnit q : Equitable 𝕜 q) = eqX q := (rfl)

@[simp] theorem eqXUnit_inv : ↑(eqXUnit q)⁻¹ = eqXInv q := (rfl)

@[simp] theorem eqX_mul_eqXInv_mul (a : Equitable 𝕜 q) : eqX q * (eqXInv q * a) = a :=
  Units.mul_inv_cancel_left (eqXUnit q) a

@[simp] theorem eqXInv_mul_eqX_mul (a : Equitable 𝕜 q) : eqXInv q * (eqX q * a) = a :=
  Units.inv_mul_cancel_left (eqXUnit q) a

/-- Universal property of `Equitable 𝕜 q`: four elements satisfying the equitable relations induce
a `𝕜`-algebra homomorphism `Equitable 𝕜 q →ₐ[𝕜] B`. -/
def eqLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx : vx * vxInv = 1) (hx' : vxInv * vx = 1)
    (hxy : (q - q⁻¹)⁻¹ • (q • (vx * vy) - q⁻¹ • (vy * vx)) = 1)
    (hyz : (q - q⁻¹)⁻¹ • (q • (vy * vz) - q⁻¹ • (vz * vy)) = 1)
    (hzx : (q - q⁻¹)⁻¹ • (q • (vz * vx) - q⁻¹ • (vx * vz)) = 1) : Equitable 𝕜 q →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜
    (fun | .x => vx | .xInv => vxInv | .y => vy | .z => vz), by
    rintro _ _ (h | h | h | h | h)
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hx
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hx'
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hxy
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hyz
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hzx⟩

section EqLiftProps
variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp] theorem eqLift_x (q : 𝕜) (vx vxInv vy vz : B) (hx hx' hxy hyz hzx) :
    eqLift q vx vxInv vy vz hx hx' hxy hyz hzx (eqX q) = vx :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem eqLift_xInv (q : 𝕜) (vx vxInv vy vz : B) (hx hx' hxy hyz hzx) :
    eqLift q vx vxInv vy vz hx hx' hxy hyz hzx (eqXInv q) = vxInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem eqLift_y (q : 𝕜) (vx vxInv vy vz : B) (hx hx' hxy hyz hzx) :
    eqLift q vx vxInv vy vz hx hx' hxy hyz hzx (eqY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem eqLift_z (q : 𝕜) (vx vxInv vy vz : B) (hx hx' hxy hyz hzx) :
    eqLift q vx vxInv vy vz hx hx' hxy hyz hzx (eqZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms from `Equitable 𝕜 q` agreeing on `X`, `Y`, `Z` are equal. -/
@[ext high]
theorem eq_hom_ext {F G : Equitable 𝕜 q →ₐ[𝕜] B}
    (hx : F (eqX q) = G (eqX q)) (hy : F (eqY q) = G (eqY q))
    (hz : F (eqZ q) = G (eqZ q)) : F = G := by
  have hxInv : F (eqXInv q) = G (eqXInv q) :=
    left_inv_eq_right_inv (a := G (eqX q))
      (by rw [← hx, ← map_mul, eqXInv_mul_eqX, map_one])
      (by rw [← map_mul, eqX_mul_eqXInv, map_one])
  apply RingQuot.ringQuot_ext' 𝕜 F G; apply FreeAlgebra.hom_ext; funext g; cases g <;> assumption
end EqLiftProps

/-- The four equitable generators generate `Equitable 𝕜 q` as a `𝕜`-algebra. -/
theorem eq_adjoin_range_generator (q : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (eqGenerator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (eqGenerator q) = eqMkAlgHom q := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]; exact RingQuot.mkAlgHom_surjective 𝕜 (EquitableRel (𝕜 := 𝕜) q)

/-- Algebraic induction principle for `Equitable 𝕜 q`. -/
@[elab_as_elim]
theorem eq_induction {C : Equitable 𝕜 q → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (Equitable 𝕜 q) c))
    (generator : ∀ g, C (eqGenerator q g)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : Equitable 𝕜 q) : C a := by
  induction (eq_adjoin_range_generator q ▸ Algebra.mem_top :
      a ∈ Algebra.adjoin 𝕜 (Set.range (eqGenerator q))) using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨g, rfl⟩ := hx; exact generator g
  | algebraMap c => exact algebraMap c
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | mul _ _ _ _ hx hy => exact mul _ _ hx hy

/-- An element of `Equitable 𝕜 q` commuting with `X`, `Y`, and `Z` is central. -/
theorem eq_commute_of_commute_generators {z : Equitable 𝕜 q}
    (hx : Commute (eqX q) z) (hy : Commute (eqY q) z)
    (hz : Commute (eqZ q) z) (a : Equitable 𝕜 q) : Commute a z := by
  have hxInv : Commute (eqXInv q) z := by
    rw [← eqXUnit_inv]; exact Commute.units_inv_left (by rwa [eqXUnit_val])
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := 𝕜)
    (s := Set.range (eqGenerator q)) (eq_adjoin_range_generator q ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨g, rfl⟩; cases g; exacts [hx.symm, hxInv.symm, hy.symm, hz.symm]

/-- The equitable quantum Casimir element $\Omega_e = q X + q^{-1} Y + q Z - q X Y Z$. -/
def eqCasimir (q : 𝕜) : Equitable 𝕜 q :=
  q • eqX q + q⁻¹ • eqY q + q • eqZ q - q • (eqX q * eqY q * eqZ q)

/-- Defining formula for `eqCasimir`. -/
theorem eqCasimir_def (q : 𝕜) :
    eqCasimir q = q • eqX q + q⁻¹ • eqY q + q • eqZ q - q • (eqX q * eqY q * eqZ q) := (rfl)

end EquitableAPI

section BorelSubalgebra

/-- The two generator labels of the non-homogeneous Borel algebra. -/
inductive BorelGen | y | z deriving DecidableEq

/-- The defining relation of the non-homogeneous Borel algebra generated by $Y$ and $Z$. -/
inductive BorelRel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 BorelGen → FreeAlgebra 𝕜 BorelGen → Prop
  | y_qcomm_z : BorelRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .y * FreeAlgebra.ι 𝕜 .z) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .z * FreeAlgebra.ι 𝕜 .y))) 1

/-- The non-homogeneous Borel algebra of $U_q(\mathfrak{sl}_2)$ over an arbitrary field `𝕜`. -/
def BorelAlg (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ := RingQuot (BorelRel (𝕜 := 𝕜) q)

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (BorelAlg 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (BorelRel (𝕜 := 𝕜) q)))

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (BorelAlg 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (BorelRel (𝕜 := 𝕜) q)))

section BorelAPI

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient map from the free algebra to `BorelAlg 𝕜 q`. -/
def borelMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 BorelGen →ₐ[𝕜] BorelAlg 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (BorelRel (𝕜 := 𝕜) q)

/-- The image of a generator label in `BorelAlg 𝕜 q`. -/
def borelGenerator (q : 𝕜) (g : BorelGen) : BorelAlg 𝕜 q := borelMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem borelMkAlgHom_ι (q : 𝕜) (g : BorelGen) :
    borelMkAlgHom q (FreeAlgebra.ι 𝕜 g) = borelGenerator q g := (rfl)

/-- The generator `Y` of `BorelAlg 𝕜 q`. -/
abbrev borelY (q : 𝕜) : BorelAlg 𝕜 q := borelGenerator q .y

/-- The generator `Z` of `BorelAlg 𝕜 q`. -/
abbrev borelZ (q : 𝕜) : BorelAlg 𝕜 q := borelGenerator q .z

private lemma borel_rel {a b : FreeAlgebra 𝕜 BorelGen} (h : BorelRel (𝕜 := 𝕜) q a b) :
    borelMkAlgHom q a = borelMkAlgHom q b := RingQuot.mkAlgHom_rel 𝕜 h

/-- The defining $q$-commutation relation of `BorelAlg 𝕜 q`. -/
theorem borelY_qcomm_borelZ :
    (q - q⁻¹)⁻¹ • (q • (borelY q * borelZ q) - q⁻¹ • (borelZ q * borelY q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, borelMkAlgHom_ι] using
    borel_rel (.y_qcomm_z : BorelRel q _ _)

/-- Expanded relation `q Y Z - q⁻¹ Z Y = (q - q⁻¹) • 1` in `BorelAlg 𝕜 q`. -/
theorem borelY_mul_borelZ_sub (hqd : q - q⁻¹ ≠ 0) :
    q • (borelY q * borelZ q) - q⁻¹ • (borelZ q * borelY q) = (q - q⁻¹) • (1 : BorelAlg 𝕜 q) :=
  smul_qcomm_eq_one_imp hqd borelY_qcomm_borelZ

/-- Universal property of `BorelAlg 𝕜 q`: two elements satisfying the normalized $q$-commutation
relation induce a `𝕜`-algebra homomorphism `BorelAlg 𝕜 q →ₐ[𝕜] B`. -/
def borelLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vy vz : B)
    (hyz : (q - q⁻¹)⁻¹ • (q • (vy * vz) - q⁻¹ • (vz * vy)) = 1) : BorelAlg 𝕜 q →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜 (fun | .y => vy | .z => vz), by
    rintro _ _ ⟨⟩
    simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hyz⟩

section BorelLiftProps
variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp] theorem borelLift_y (q : 𝕜) (vy vz : B) (hyz) : borelLift q vy vz hyz (borelY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem borelLift_z (q : 𝕜) (vy vz : B) (hyz) : borelLift q vy vz hyz (borelZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms from `BorelAlg 𝕜 q` agreeing on `Y` and `Z` are equal. -/
@[ext high]
theorem borel_hom_ext {F G : BorelAlg 𝕜 q →ₐ[𝕜] B}
    (hy : F (borelY q) = G (borelY q)) (hz : F (borelZ q) = G (borelZ q)) : F = G := by
  apply RingQuot.ringQuot_ext' 𝕜 F G; apply FreeAlgebra.hom_ext; funext g; cases g <;> assumption
end BorelLiftProps

/-- The two Borel generators generate `BorelAlg 𝕜 q` as a `𝕜`-algebra. -/
theorem borel_adjoin_range_generator (q : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (borelGenerator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (borelGenerator q) = borelMkAlgHom q := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]; exact RingQuot.mkAlgHom_surjective 𝕜 (BorelRel (𝕜 := 𝕜) q)

/-- Algebraic induction principle for `BorelAlg 𝕜 q`. -/
@[elab_as_elim]
theorem borel_induction {C : BorelAlg 𝕜 q → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (BorelAlg 𝕜 q) c))
    (generator : ∀ g, C (borelGenerator q g)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : BorelAlg 𝕜 q) : C a := by
  induction (borel_adjoin_range_generator q ▸ Algebra.mem_top :
      a ∈ Algebra.adjoin 𝕜 (Set.range (borelGenerator q))) using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨g, rfl⟩ := hx; exact generator g
  | algebraMap c => exact algebraMap c
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | mul _ _ _ _ hx hy => exact mul _ _ hx hy

/-- The canonical `𝕜`-algebra homomorphism from `BorelAlg 𝕜 q` into `Equitable 𝕜 q`. -/
def borelToEquitable (q : 𝕜) : BorelAlg 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
  borelLift q (eqY q) (eqZ q) eqY_qcomm_eqZ

@[simp] theorem borelToEquitable_y (q : 𝕜) : borelToEquitable q (borelY q) = eqY q := borelLift_y ..

@[simp] theorem borelToEquitable_z (q : 𝕜) : borelToEquitable q (borelZ q) = eqZ q := borelLift_z ..

end BorelAPI

/-- The non-homogeneous Borel subalgebra of `Equitable 𝕜 q` generated by `Y` and `Z`. -/
def equitableBorel (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Subalgebra 𝕜 (Equitable 𝕜 q) :=
  Algebra.adjoin 𝕜 {eqY q, eqZ q}

/-- Defining formula for `equitableBorel`. -/
theorem equitableBorel_def (𝕜 : Type*) [Field 𝕜] (q : 𝕜) :
    equitableBorel 𝕜 q = Algebra.adjoin 𝕜 {eqY q, eqZ q} := (rfl)

/-- The generator `Y` belongs to `equitableBorel 𝕜 q`. -/
theorem eqY_mem_equitableBorel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) : eqY q ∈ equitableBorel 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The generator `Z` belongs to `equitableBorel 𝕜 q`. -/
theorem eqZ_mem_equitableBorel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) : eqZ q ∈ equitableBorel 𝕜 q :=
  Algebra.subset_adjoin (by simp)

/-- The image of `borelToEquitable q` equals `equitableBorel 𝕜 q`. -/
theorem borelToEquitable_range {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    (borelToEquitable q).range = equitableBorel 𝕜 q := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    induction a using borel_induction with
    | algebraMap c =>
      change (borelToEquitable q) (algebraMap 𝕜 (BorelAlg 𝕜 q) c) ∈ equitableBorel 𝕜 q
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | generator g => cases g <;> simp [eqY_mem_equitableBorel, eqZ_mem_equitableBorel]
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · rw [equitableBorel_def]; refine Algebra.adjoin_le ?_; rintro _ (rfl | rfl)
    · exact ⟨borelY q, borelToEquitable_y q⟩
    · exact ⟨borelZ q, borelToEquitable_z q⟩

end BorelSubalgebra

end EquitablePresentation

/-! ### 3. Isomorphism between equitable and Chevalley presentations -/

section EquitableChevalleyIso

variable {𝕜 : Type*} [Field 𝕜]

private lemma q_sq_sub_one_ne_zero {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : q ^ 2 - 1 ≠ 0 := by
  intro h; apply hqd
  rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp, h, zero_div]

/-- Rewriting `Y X` in terms of `X Y` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem eqY_mul_eqX {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqY q * eqX q = q ^ 2 • (eqX q * eqY q) - (q * (q - q⁻¹)) • 1 := by
  have h := congrArg (q • ·) (eqX_mul_eqY_sub hqd)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, ← sq] at h
  exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm

/-- Rewriting `Z X` in terms of `X Z` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem eqZ_mul_eqX {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqZ q * eqX q = q⁻¹ ^ 2 • (eqX q * eqZ q) + (q⁻¹ * (q - q⁻¹)) • 1 := by
  have h := congrArg (q⁻¹ • ·) (eqZ_mul_eqX_sub hqd)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq] at h
  exact eq_add_of_sub_eq' h

/-- Rewriting `Z Y` in terms of `Y Z` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem eqZ_mul_eqY {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqZ q * eqY q = q ^ 2 • (eqY q * eqZ q) - (q * (q - q⁻¹)) • 1 := by
  have h := congrArg (q • ·) (eqY_mul_eqZ_sub hqd)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, ← sq] at h
  exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm

/-- Conjugation formula `X Z X⁻¹ = q² Z - q (q - q⁻¹) X⁻¹` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem eqX_mul_eqZ_mul_eqXInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqX q * eqZ q * eqXInv q = q ^ 2 • eqZ q - (q * (q - q⁻¹)) • eqXInv q := by
  have h := congrArg (fun u ↦ q ^ 2 • (u * eqXInv q)) (eqZ_mul_eqX hq hqd)
  simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, eqX_mul_eqXInv, mul_one, smul_add,
    smul_smul] at h
  rw [show q ^ 2 * q⁻¹ ^ 2 = (1 : 𝕜) by field_simp,
    show q ^ 2 * (q⁻¹ * (q - q⁻¹)) = q * (q - q⁻¹) by field_simp, one_smul] at h
  have hsub := congrArg (· - (q * (q - q⁻¹)) • eqXInv q) h
  simpa only [add_sub_cancel_right, ← mul_assoc] using hsub.symm

/-- Algebra isomorphism `Equitable 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q` whenever `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
def equitableEquivChevalley {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  have hq2 : q ^ 2 - 1 ≠ 0 := fun h ↦ hqd (by
    rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp, h, zero_div])
  let fwd : Equitable 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q :=
    eqLift q (chevK q) (chevKInv q) (chevKInv q + (q - q⁻¹) • chevF q)
      (chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q))
      chevK_mul_chevKInv chevKInv_mul_chevK
      (by
        simp only [mul_add, add_mul, chevK_mul_chevKInv, chevKInv_mul_chevK, mul_smul_comm,
          smul_mul_assoc, chevK_mul_chevF, smul_smul]
        match_scalars
        all_goals first | (field_simp; ring) | field_simp)
      (by
        have hfe : chevF q * (chevKInv q * chevE q) =
            q⁻¹ ^ 2 • (chevKInv q * (chevF q * chevE q)) := by
          rw [← mul_assoc, chevF_mul_chevKInv, smul_mul_assoc, mul_assoc]
        have hef : chevE q * chevF q =
            chevF q * chevE q + (q - q⁻¹)⁻¹ • (chevK q - chevKInv q) :=
          eq_add_of_sub_eq' chevE_mul_chevF_sub
        simp only [add_mul, mul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        rw [chevF_mul_chevKInv, mul_assoc (chevKInv q) (chevE q) (chevKInv q),
          chevE_mul_chevKInv, mul_assoc (chevKInv q) (chevE q) (chevF q), hfe, hef]
        simp only [mul_add, mul_sub, mul_smul_comm, chevKInv_mul_chevK, smul_add, smul_sub,
          smul_smul]
        match_scalars
        all_goals first | (field_simp; ring) | field_simp)
      (by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, chevKInv_mul_chevK]
        rw [← mul_assoc (chevK q) (chevKInv q), chevK_mul_chevKInv, one_mul, mul_assoc,
          chevE_mul_chevK, mul_smul_comm, ← mul_assoc (chevKInv q) (chevK q), chevKInv_mul_chevK,
          one_mul]
        simp only [smul_sub, smul_smul]
        match_scalars
        all_goals first | (field_simp; ring) | field_simp)
  let bwd : Chevalley 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
    chevLift q ((q⁻¹ * (q - q⁻¹)⁻¹) • (1 - eqX q * eqZ q)) ((q - q⁻¹)⁻¹ • (eqY q - eqXInv q))
      (eqX q) (eqXInv q) eqX_mul_eqXInv eqXInv_mul_eqX
      (by
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
        rw [eqZ_mul_eqX hq hqd]; simp only [mul_add, mul_smul_comm, mul_one]
        rw [← mul_assoc (eqX q) (eqX q) (eqZ q)]
        simp only [smul_add, smul_sub, smul_smul]
        match_scalars
        all_goals first | (field_simp; ring) | field_simp)
      (by
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, eqX_mul_eqXInv, eqXInv_mul_eqX]
        rw [eqY_mul_eqX hq hqd]; simp only [smul_sub, smul_smul]
        match_scalars
        all_goals first | (field_simp; ring) | field_simp)
      (by
        simp only [smul_mul_smul_comm]
        have hnum : (1 - eqX q * eqZ q) * (eqY q - eqXInv q) -
            (eqY q - eqXInv q) * (1 - eqX q * eqZ q) =
            (q * (q - q⁻¹)) • (eqX q - eqXInv q) := by
          have h1 : (1 - eqX q * eqZ q) * (eqY q - eqXInv q) -
              (eqY q - eqXInv q) * (1 - eqX q * eqZ q) =
              eqY q * eqX q * eqZ q - eqX q * (eqZ q * eqY q) +
                (eqX q * eqZ q * eqXInv q - eqZ q) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, eqXInv_mul_eqX_mul]; abel
          rw [h1, eqZ_mul_eqY hq hqd, eqX_mul_eqZ_mul_eqXInv hq hqd, eqY_mul_eqX hq hqd]
          simp only [sub_mul, mul_sub (eqX q), smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
            mul_assoc, smul_sub]
          have hZ : -((q * (q - q⁻¹)) • eqZ q) + (q ^ 2 • eqZ q - eqZ q) = 0 := by
            rw [← neg_smul, show -(q * (q - q⁻¹)) • eqZ q + (q ^ 2 • eqZ q - eqZ q) =
              (-(q * (q - q⁻¹)) + (q ^ 2 - 1)) • eqZ q by rw [add_smul, sub_smul, one_smul],
              show -(q * (q - q⁻¹)) + (q ^ 2 - 1) = 0 by field_simp; ring, zero_smul]
          calc
            q ^ 2 • (eqX q * (eqY q * eqZ q)) - (q * (q - q⁻¹)) • eqZ q -
                (q ^ 2 • (eqX q * (eqY q * eqZ q)) - (q * (q - q⁻¹)) • eqX q) +
                (q ^ 2 • eqZ q - (q * (q - q⁻¹)) • eqXInv q - eqZ q)
              = (-((q * (q - q⁻¹)) • eqZ q) + (q ^ 2 • eqZ q - eqZ q)) +
                  ((q * (q - q⁻¹)) • eqX q - (q * (q - q⁻¹)) • eqXInv q) := by abel
            _ = (q * (q - q⁻¹)) • eqX q - (q * (q - q⁻¹)) • eqXInv q := by rw [hZ, zero_add]
        rw [mul_left_comm (q - q⁻¹)⁻¹ q⁻¹ (q - q⁻¹)⁻¹, ← mul_assoc, ← smul_sub, hnum, smul_smul,
          show q⁻¹ * (q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹ * (q * (q - q⁻¹)) = (q - q⁻¹)⁻¹ by field_simp])
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply chev_hom_ext
      · dsimp [fwd, bwd]
        rw [chevLift_e, map_smul, map_sub, map_one, map_mul, eqLift_x, eqLift_z, mul_sub,
          chevK_mul_chevKInv, mul_smul_comm, ← mul_assoc, chevK_mul_chevKInv, one_mul,
          sub_sub_cancel, smul_smul, show q⁻¹ * (q - q⁻¹)⁻¹ * (q * (q - q⁻¹)) = 1 by field_simp,
          one_smul]
      · dsimp [fwd, bwd]
        rw [chevLift_f, map_smul, map_sub, eqLift_y, eqLift_xInv, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hqd, one_smul]
      · dsimp [fwd, bwd]; rw [chevLift_k, eqLift_x])
    (by
      apply eq_hom_ext
      · dsimp [fwd, bwd]; rw [eqLift_x, chevLift_k]
      · dsimp [fwd, bwd]
        rw [eqLift_y, map_add, map_smul, chevLift_kInv, chevLift_f, smul_smul,
          mul_inv_cancel₀ hqd, one_smul, add_sub_cancel]
      · dsimp [fwd, bwd]
        rw [eqLift_z, map_sub, map_smul, map_mul, chevLift_kInv, chevLift_e, mul_smul_comm,
          smul_smul, mul_sub (eqXInv q), mul_one, ← mul_assoc (eqXInv q), eqXInv_mul_eqX, one_mul,
          show q * (q - q⁻¹) * (q⁻¹ * (q - q⁻¹)⁻¹) = 1 by field_simp,
          one_smul, sub_sub_cancel])

@[simp] theorem equitableEquivChevalley_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqX q) = chevK q := by
  dsimp [equitableEquivChevalley]; exact eqLift_x ..

@[simp] theorem equitableEquivChevalley_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqXInv q) = chevKInv q := by
  dsimp [equitableEquivChevalley]; exact eqLift_xInv ..

@[simp] theorem equitableEquivChevalley_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqY q) = chevKInv q + (q - q⁻¹) • chevF q := by
  dsimp [equitableEquivChevalley]; exact eqLift_y ..

@[simp] theorem equitableEquivChevalley_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqZ q) =
      chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q) := by
  dsimp [equitableEquivChevalley]; exact eqLift_z ..

@[simp] theorem equitableEquivChevalley_symm_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevK q) = eqX q := by
  rw [AlgEquiv.symm_apply_eq, equitableEquivChevalley_x]

@[simp] theorem equitableEquivChevalley_symm_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevKInv q) = eqXInv q := by
  rw [AlgEquiv.symm_apply_eq, equitableEquivChevalley_xInv]

@[simp] theorem equitableEquivChevalley_symm_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevF q) = (q - q⁻¹)⁻¹ • (eqY q - eqXInv q) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, map_sub, equitableEquivChevalley_y,
    equitableEquivChevalley_xInv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hqd, one_smul]

@[simp] theorem equitableEquivChevalley_symm_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevE q) =
      (q⁻¹ * (q - q⁻¹)⁻¹) • (1 - eqX q * eqZ q) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, map_sub, map_one, map_mul, equitableEquivChevalley_x,
    equitableEquivChevalley_z, mul_sub, chevK_mul_chevKInv, mul_smul_comm, ← mul_assoc,
    chevK_mul_chevKInv, one_mul, sub_sub_cancel, smul_smul,
    show q⁻¹ * (q - q⁻¹)⁻¹ * (q * (q - q⁻¹)) = 1 by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hq, inv_mul_cancel₀ hqd, mul_one], one_smul]

/-- Under `equitableEquivChevalley`, the equitable Casimir $\Omega_e$ maps to
$(q - q^{-1})^2 \Omega_c$. -/
@[simp]
theorem equitableEquivChevalley_eqCasimir {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqCasimir q) = (q - q⁻¹) ^ 2 • chevCasimir q := by
  have hq2 := q_sq_sub_one_ne_zero hq hqd
  rw [eqCasimir_def, chevCasimir_def]
  simp only [map_sub, map_add, map_smul, map_mul, equitableEquivChevalley_x,
    equitableEquivChevalley_y, equitableEquivChevalley_z]
  have hxy : chevK q * (chevKInv q + (q - q⁻¹) • chevF q) =
      1 + ((q - q⁻¹) * q⁻¹ ^ 2) • (chevF q * chevK q) := by
    rw [mul_add, chevK_mul_chevKInv, mul_smul_comm, chevK_mul_chevF, smul_smul, mul_comm (q - q⁻¹)]
  have hxyz : chevK q * (chevKInv q + (q - q⁻¹) • chevF q) *
      (chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q)) =
      chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q) +
        ((q - q⁻¹) * q⁻¹ ^ 2) • (chevF q - (q * (q - q⁻¹)) • (chevF q * chevE q)) := by
    rw [hxy, add_mul, one_mul, smul_mul_assoc]
    simp only [mul_sub, mul_smul_comm, mul_assoc, chevK_mul_chevKInv_mul, chevK_mul_chevKInv,
      mul_one]
  rw [hxyz]; simp only [smul_add, smul_sub, smul_smul]
  match_scalars
  all_goals first | (field_simp; ring) | field_simp

/-- The equitable Casimir element `eqCasimir q` lies in the center of `Equitable 𝕜 q`. -/
theorem eqCasimir_mem_center {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqCasimir q ∈ Subalgebra.center 𝕜 (Equitable 𝕜 q) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  apply (equitableEquivChevalley hq hqd).injective
  rw [map_mul, map_mul, equitableEquivChevalley_eqCasimir]
  exact (Commute.smul_right (Subalgebra.mem_center_iff.mp chevCasimir_mem_center
    (equitableEquivChevalley hq hqd a)) _).eq

/-- Alternative equitable-to-Chevalley isomorphism obtained by composing with `chevAut`. -/
def equitableEquivChevalleyAlt {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  (equitableEquivChevalley hq hqd).trans (chevAut q)

@[simp] theorem equitableEquivChevalleyAlt_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqX q) = chevKInv q := by simp [equitableEquivChevalleyAlt]

@[simp] theorem equitableEquivChevalleyAlt_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqXInv q) = chevK q := by simp [equitableEquivChevalleyAlt]

@[simp] theorem equitableEquivChevalleyAlt_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqY q) = chevK q + (q - q⁻¹) • chevE q := by
  simp [equitableEquivChevalleyAlt]

@[simp] theorem equitableEquivChevalleyAlt_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqZ q) =
      chevK q - (q * (q - q⁻¹)) • (chevK q * chevF q) := by simp [equitableEquivChevalleyAlt]

@[simp] theorem equitableEquivChevalleyAlt_eqCasimir {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqCasimir q) = (q - q⁻¹) ^ 2 • chevCasimir q := by
  simp [equitableEquivChevalleyAlt]

section TauCetiEquitable

/-- Canonical `ℂ`-algebra isomorphism between `Equitable ℂ q` and `TauCeti.UqSl2 q`. -/
noncomputable def equitableEquivTauCeti {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable ℂ q ≃ₐ[ℂ] UqSl2 q :=
  (equitableEquivChevalley hq hqd).trans (chevalleyEquivTauCeti q)

@[simp] theorem equitableEquivTauCeti_x {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCeti hq hqd (eqX q) = k q := by simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_xInv {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCeti hq hqd (eqXInv q) = kInv q := by simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_y {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCeti hq hqd (eqY q) = kInv q + (q - q⁻¹) • f q := by
  simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_z {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCeti hq hqd (eqZ q) = kInv q - (q * (q - q⁻¹)) • (kInv q * e q) := by
  simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_symm_k {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivTauCeti hq hqd).symm (k q) = eqX q := by simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_symm_kInv {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivTauCeti hq hqd).symm (kInv q) = eqXInv q := by simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_symm_f {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivTauCeti hq hqd).symm (f q) = (q - q⁻¹)⁻¹ • (eqY q - eqXInv q) := by
  simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_symm_e {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivTauCeti hq hqd).symm (e q) = (q⁻¹ * (q - q⁻¹)⁻¹) • (1 - eqX q * eqZ q) := by
  simp [equitableEquivTauCeti]

@[simp] theorem equitableEquivTauCeti_eqCasimir {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCeti hq hqd (eqCasimir q) = (q - q⁻¹) ^ 2 • casimir q := by
  simp [equitableEquivTauCeti]

/-- Alternative `ℂ`-algebra isomorphism between `Equitable ℂ q` and `TauCeti.UqSl2 q`, equal to
`(equitableEquivTauCeti hq hqd).trans (chevalley q)`. -/
noncomputable def equitableEquivTauCetiAlt {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable ℂ q ≃ₐ[ℂ] UqSl2 q :=
  (equitableEquivChevalleyAlt hq hqd).trans (chevalleyEquivTauCeti q)

@[simp] theorem equitableEquivTauCetiAlt_x {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCetiAlt hq hqd (eqX q) = kInv q := by simp [equitableEquivTauCetiAlt]

@[simp] theorem equitableEquivTauCetiAlt_xInv {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCetiAlt hq hqd (eqXInv q) = k q := by simp [equitableEquivTauCetiAlt]

@[simp] theorem equitableEquivTauCetiAlt_y {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCetiAlt hq hqd (eqY q) = k q + (q - q⁻¹) • e q := by
  simp [equitableEquivTauCetiAlt]

@[simp] theorem equitableEquivTauCetiAlt_z {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCetiAlt hq hqd (eqZ q) = k q - (q * (q - q⁻¹)) • (k q * f q) := by
  simp [equitableEquivTauCetiAlt]

@[simp] theorem equitableEquivTauCetiAlt_eqCasimir {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivTauCetiAlt hq hqd (eqCasimir q) = (q - q⁻¹) ^ 2 • casimir q := by
  simp [equitableEquivTauCetiAlt]

end TauCetiEquitable

end EquitableChevalleyIso

end QuantumGroup
