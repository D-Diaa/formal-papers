/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.IntermediateJacobian.Basic
public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm

/-!
# Griffiths versus Weil Complex Structures and Level-One Polarization

Griffiths and Weil almost complex structures on odd-weight pure Hodge structures, exact parity
criteria for their agreement up to sign, level-one Riemann-form polarization, and an explicit
weight-three witness where $J_{\mathrm{Griff}} \ne \pm J_{\mathrm{Weil}}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace PaperLib.AlgebraicGeometry.HodgeStructure`:

1. **Griffiths versus Weil complex structures**: `griffithsAlmostComplexStructure`, action
   formulas on `z + ω.toEquiv z`, `iff` criteria `griffithsAlmostComplexStructure_eq_neg_iff` and
   `griffithsAlmostComplexStructure_eq_iff`, and agreement in `hodgeLevel ≤ 1`.
2. **Realification complex structure and polarization**:
   `griffithsLatticeAlmostComplexStructure`, agreement with `-hs.latticeAlmostComplexStructure`
   in `hodgeLevel ≤ 1`, and level-one Riemann-form polarization `-Q`.
3. **Weight-three witness**: `swapConjProd`, `weightThreeMixedParity`, and
   `exists_nontrivial_weight_three_griffiths_ne_weil_and_neg_weil`.

## Main definitions

Inside `namespace PaperLib.AlgebraicGeometry.HodgeStructure`:

* `griffithsAlmostComplexStructure`, `griffithsLatticeAlmostComplexStructure`,
  `swapConjProd`, `weightThreeMixedParity`.

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.HodgeStructure`:

* `oddWeightRealTorusEquiv_griffithsAlmostComplexStructure`,
  `coe_griffithsAlmostComplexStructure_add_conj`, `coe_realAlmostComplexStructure_add_conj`,
  `realAlmostComplexStructure_add_conj_eq_smul_griffiths`,
  `griffithsAlmostComplexStructure_eq_neg_iff`,
  `griffithsAlmostComplexStructure_toLinearMap_eq_neg_iff`,
  `griffithsAlmostComplexStructure_eq_iff`,
  `griffithsAlmostComplexStructure_eq_neg_of_hodgeLevel_le_one`,
  `griffithsLatticeAlmostComplexStructure_eq_neg`,
  `isRiemannForm_neg_griffithsLatticeAlmostComplexStructure`,
  `weightThreeMixedParity_griffiths_ne_weil_and_neg_weil`,
  `exists_nontrivial_weight_three_griffiths_ne_weil_and_neg_weil`.

## References

* C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I* (2002), Cambridge Studies in Advanced
  Mathematics 76, Ch. 12, §12.1, ISBN 978-0-521-80260-4.

## Tags

Hodge structure, intermediate Jacobian, Griffiths complex structure, Weil operator, Riemann form
-/

public section

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open TauCeti TauCeti.Hodge IsBaseChange
open TauCeti.Hodge.HodgeStructureOn
  (add_conj_mem_realPoints oddWeightRealTorusEquiv_apply coe_realAlmostComplexStructure_apply)
open scoped TensorProduct ComplexOrder

universe u v

/-! ### 1. Griffiths versus Weil complex structures and level-one polarization -/

section GriffithsVsWeil

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n p : ℤ}

private noncomputable def quotientMulI (U : Submodule ℂ W) :
    AlmostComplexStructure (W ⧸ U.restrictScalars ℝ) where
  toLinearMap := (U.restrictScalars ℝ).mapQ (U.restrictScalars ℝ)
    ((LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ) fun _ hx ↦ U.smul_mem Complex.I hx
  square_neg := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
    change Submodule.Quotient.mk (Complex.I • (Complex.I • x)) = -Submodule.Quotient.mk x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, Submodule.Quotient.mk_neg]

/-- The **Griffiths almost complex structure** $J_{\mathrm{Griff}} \in \mathrm{End}_{\mathbb{R}}
(W^{\omega = 1})$ on the real fixed subspace in odd weight `n = 2 * p - 1`. -/
noncomputable def griffithsAlmostComplexStructure (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) : AlmostComplexStructure (realPoints ω.toEquiv.toLinearMap) where
  toLinearMap := (hs.oddWeightRealTorusEquiv hn).symm.toLinearMap ∘ₗ
    (quotientMulI (hs.F p)).toLinearMap ∘ₗ (hs.oddWeightRealTorusEquiv hn).toLinearMap
  square_neg := LinearMap.ext fun x ↦ by
    have hsq := DFunLike.congr_fun (quotientMulI (hs.F p)).square_neg
      (hs.oddWeightRealTorusEquiv hn x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply, LinearMap.id_apply] at hsq ⊢
    rw [hsq, map_neg, LinearEquiv.symm_apply_apply]

/-- Unfolding identity for `(griffithsAlmostComplexStructure hs hn).toLinearMap`. -/
theorem griffithsAlmostComplexStructure_def (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) :
    (griffithsAlmostComplexStructure hs hn).toLinearMap =
      (hs.oddWeightRealTorusEquiv hn).symm.toLinearMap ∘ₗ
        ((hs.F p).restrictScalars ℝ).mapQ ((hs.F p).restrictScalars ℝ)
          ((LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ)
          (fun _ hx ↦ (hs.F p).smul_mem Complex.I hx) ∘ₗ
          (hs.oddWeightRealTorusEquiv hn).toLinearMap := by
  rw [griffithsAlmostComplexStructure]; rfl

/-- Under `oddWeightRealTorusEquiv`, the Griffiths almost complex structure corresponds to
multiplication by `Complex.I` on the quotient `W ⧸ F^p`. -/
theorem oddWeightRealTorusEquiv_griffithsAlmostComplexStructure
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) (x : realPoints ω.toEquiv.toLinearMap) :
    hs.oddWeightRealTorusEquiv hn (griffithsAlmostComplexStructure hs hn x) =
      Submodule.Quotient.mk (Complex.I • x.1) := by
  rw [show griffithsAlmostComplexStructure hs hn x =
      (griffithsAlmostComplexStructure hs hn).toLinearMap x from rfl,
    griffithsAlmostComplexStructure_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe,
    oddWeightRealTorusEquiv_apply]
  rfl

/-- Both $J_{\mathrm{Griff}}$ and $J_{\mathrm{Weil}}$ satisfy $J^2 = -\mathrm{id}$. -/
theorem griffithsAlmostComplexStructure_sq_and_realAlmostComplexStructure_sq
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) :
    (griffithsAlmostComplexStructure hs hn).toLinearMap.comp
        (griffithsAlmostComplexStructure hs hn).toLinearMap = -LinearMap.id ∧
      (hs.realAlmostComplexStructure ⟨p - 1, by omega⟩).toLinearMap.comp
        (hs.realAlmostComplexStructure ⟨p - 1, by omega⟩).toLinearMap = -LinearMap.id :=
  ⟨(griffithsAlmostComplexStructure hs hn).square_neg,
    (hs.realAlmostComplexStructure ⟨p - 1, by omega⟩).square_neg⟩

/-- Action of $J_{\mathrm{Griff}}$ on `x = z + ω.toEquiv z` (`z ∈ hs.piece q`, `q ≥ p`). -/
theorem coe_griffithsAlmostComplexStructure_add_conj (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) {q : ℤ} (hq : p ≤ q) {z : W} (hz : z ∈ hs.piece q) :
    (griffithsAlmostComplexStructure hs hn ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ : W) =
      -(Complex.I • z) + Complex.I • ω.toEquiv z := by
  have hzF : z ∈ hs.F p := hs.F_antitone hq (hs.piece_le_F q hz)
  have hconj : ω.toEquiv (-(Complex.I • z)) = Complex.I • ω.toEquiv z := by
    rw [map_neg, ω.toEquiv.map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  have hmk : Submodule.Quotient.mk (p := (hs.F p).restrictScalars ℝ)
      (Complex.I • (z + ω.toEquiv z)) =
      Submodule.Quotient.mk (0 + ω.toEquiv (-(Complex.I • z))) := by
    rw [Submodule.Quotient.eq, zero_add, hconj, smul_add]
    change (Complex.I • z + Complex.I • ω.toEquiv z) - Complex.I • ω.toEquiv z ∈ hs.F p
    rw [add_sub_cancel_right]; exact (hs.F p).smul_mem Complex.I hzF
  have happ : griffithsAlmostComplexStructure hs hn
      ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ =
      (hs.oddWeightRealTorusEquiv hn).symm
        (Submodule.Quotient.mk (Complex.I • (z + ω.toEquiv z))) :=
    (hs.oddWeightRealTorusEquiv hn).injective (by
      rw [oddWeightRealTorusEquiv_griffithsAlmostComplexStructure, LinearEquiv.apply_symm_apply])
  simpa only [hconj] using congrArg Subtype.val
    (happ.trans ((congrArg (hs.oddWeightRealTorusEquiv hn).symm hmk).trans
      (hs.oddWeightRealTorusEquiv_symm_mk_add_conj hn (hs.F p).zero_mem
        ((hs.F p).neg_mem ((hs.F p).smul_mem Complex.I hzF)))))

private theorem I_zpow_two_mul_add_one (m : ℤ) :
    Complex.I ^ (2 * m + 1) = ((-1 : ℂ) ^ m) * Complex.I := by
  rw [zpow_add₀ Complex.I_ne_zero, zpow_one, zpow_mul,
    show Complex.I ^ (2 : ℤ) = -1 by exact Complex.I_sq]

/-- Action of $J_{\mathrm{Weil}}$ on `x = z + ω.toEquiv z` (`z ∈ hs.piece q`), with real sign
scalar `(-1 : ℝ) ^ (q - p)`. -/
theorem coe_realAlmostComplexStructure_add_conj (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) (hn_odd : Odd n) {q : ℤ} {z : W} (hz : z ∈ hs.piece q) :
    (hs.realAlmostComplexStructure hn_odd ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ : W) =
      ((-1 : ℝ) ^ (q - p)) • (Complex.I • z - Complex.I • ω.toEquiv z) := by
  rw [coe_realAlmostComplexStructure_apply, map_add, hs.weilOperator_apply_of_mem hz,
    hs.weilOperator_apply_of_mem (hs.conj_mem_piece hz),
    show 2 * q - n = 2 * (q - p) + 1 by omega, show 2 * (n - q) - n = 2 * (p - 1 - q) + 1 by omega,
    I_zpow_two_mul_add_one, I_zpow_two_mul_add_one]
  have hsign : (-1 : ℂ) ^ (p - 1 - q) = -((-1 : ℂ) ^ (q - p)) := by
    rcases Int.even_or_odd (q - p) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Odd.neg_one_zpow ⟨-k - 1, by omega⟩, Even.neg_one_zpow ⟨k, hk⟩]
    · rw [Even.neg_one_zpow ⟨-k - 1, by omega⟩, Odd.neg_one_zpow ⟨k, hk⟩, neg_neg]
  rw [hsign, ← Complex.coe_smul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
    smul_sub, mul_smul, mul_smul, neg_smul]
  abel

/-- Comparison $J_{\mathrm{Weil}}(x) = (-1)^{q - p + 1} J_{\mathrm{Griff}}(x)$ on
`x = z + ω.toEquiv z` (`z ∈ hs.piece q`, `q ≥ p`). -/
theorem realAlmostComplexStructure_add_conj_eq_smul_griffiths (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) (hn_odd : Odd n) {q : ℤ} (hq : p ≤ q) {z : W} (hz : z ∈ hs.piece q) :
    hs.realAlmostComplexStructure hn_odd ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ =
      ((-1 : ℝ) ^ (q - p + 1)) •
        griffithsAlmostComplexStructure hs hn ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ := by
  ext
  rw [Submodule.coe_smul_of_tower, coe_realAlmostComplexStructure_add_conj hs hn hn_odd hz,
    coe_griffithsAlmostComplexStructure_add_conj hs hn hq hz,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one, neg_smul, ← smul_neg]
  congr 1; abel

private theorem conj_proj_eq (hs : HodgeStructureOn W ω n) (q : ℤ) (w : W) :
    ω.toEquiv (hs.proj q w) = hs.proj (n - q) (ω.toEquiv w) := by
  refine hs.piece_induction_on
    (motive := fun v ↦ ω.toEquiv (hs.proj q v) = hs.proj (n - q) (ω.toEquiv v)) w
    (fun r y hy ↦ ?_) fun y z hy hz ↦ by simp only [map_add, hy, hz]
  rcases eq_or_ne r q with rfl | hrq
  · rw [hs.proj_apply_of_mem hy, hs.proj_apply_of_mem (hs.conj_mem_piece hy)]
  · rw [hs.proj_apply_eq_zero_of_mem_of_ne hy hrq, map_zero,
      hs.proj_apply_eq_zero_of_mem_of_ne (hs.conj_mem_piece hy) (by omega)]

private theorem realPoints_eq_sum_proj_add_conj (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1)
    (w : realPoints ω.toEquiv.toLinearMap) :
    w = ∑ q ∈ hs.hodgeSupport with p ≤ q,
      (⟨hs.proj q w.1 + ω.toEquiv (hs.proj q w.1),
        add_conj_mem_realPoints ω (hs.proj q w.1)⟩ : realPoints ω.toEquiv.toLinearMap) := by
  ext; rw [Submodule.coe_sum]
  have hwR : ω.toEquiv w.1 = w.1 := by simpa only [LinearEquiv.coe_coe] using mem_realPoints.mp w.2
  -- Step 1: split `hs.hodgeSupport` at `p` into `p ≤ q` and `q < p`.
  have hpart : hs.hodgeSupport =
      ({q ∈ hs.hodgeSupport | p ≤ q} : Finset ℤ) ∪
        ({q ∈ hs.hodgeSupport | q < p} : Finset ℤ) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hq ↦ (le_or_gt p q).elim (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ({q ∈ hs.hodgeSupport | p ≤ q} : Finset ℤ)
      ({q ∈ hs.hodgeSupport | q < p} : Finset ℤ) :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
  -- Step 2: match the `r < p` half with the conjugated `q ≥ p` half via `r ↦ n - r`.
  have hbij : ∑ r ∈ hs.hodgeSupport with r < p, hs.proj r w.1 =
      ∑ q ∈ hs.hodgeSupport with p ≤ q, ω.toEquiv (hs.proj q w.1) :=
    Finset.sum_bij (fun r _ ↦ n - r)
      (fun r hr ↦ by
        rw [Finset.mem_filter] at hr ⊢; exact ⟨hs.sub_mem_hodgeSupport_iff.mpr hr.1, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨n - q, by
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨hs.sub_mem_hodgeSupport_iff.mpr hq.1, by omega⟩, by omega⟩)
      fun r _ ↦ by rw [conj_proj_eq hs (n - r) w.1, sub_sub_cancel, hwR]
  -- Step 3: reassemble the two halves into the sum of `hs.proj q w.1 + ω.toEquiv (hs.proj q w.1)`.
  calc w.1 = ∑ q ∈ hs.hodgeSupport, hs.proj q w.1 := (hs.sum_hodgeSupport_proj w.1).symm
    _ = (∑ q ∈ hs.hodgeSupport with p ≤ q, hs.proj q w.1) +
          ∑ r ∈ hs.hodgeSupport with r < p, hs.proj r w.1 := by
        conv_lhs => rw [hpart]
        exact Finset.sum_union hdisj
    _ = ∑ q ∈ hs.hodgeSupport with p ≤ q, (hs.proj q w.1 + ω.toEquiv (hs.proj q w.1)) := by
        rw [hbij, ← Finset.sum_add_distrib]

private theorem eq_zero_of_add_conj_eq_zero (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1)
    {q : ℤ} (hq : p ≤ q) {z : W} (hz : z ∈ hs.piece q) (hsum0 : z + ω.toEquiv z = 0) : z = 0 := by
  have hzF : z ∈ hs.F p := hs.F_antitone hq (hs.piece_le_F q hz)
  exact Disjoint.le_bot (hs.isCompl_F_conjF_of_odd_weight hn).disjoint
    ⟨hzF, (eq_neg_of_add_eq_zero_left hsum0) ▸ (hs.conjF p).neg_mem
      ((hs.mem_conjF_iff p _).mpr (by simpa only [ω.apply_apply] using hzF))⟩

private theorem eq_zero_of_realACS_add_conj_eq_neg (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) (hn_odd : Odd n) {q : ℤ} (hq : p ≤ q) {z : W} (hz : z ∈ hs.piece q)
    (hneg : hs.realAlmostComplexStructure hn_odd
        ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ =
      -hs.realAlmostComplexStructure hn_odd
        ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩) : z = 0 := by
  have h2 : (2 : ℝ) • hs.realAlmostComplexStructure hn_odd
      ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ = 0 := by
    rw [two_smul]; nth_rewrite 2 [hneg]; exact add_neg_cancel _
  have hx0 := (hs.realAlmostComplexStructure hn_odd).map_eq_zero_iff.mp
    ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact eq_zero_of_add_conj_eq_zero hs hn hq hz (congrArg Subtype.val hx0)

private theorem eq_of_hodgeSupport_proj_add_conj (hs : HodgeStructureOn W ω n)
    (hn : n = 2 * p - 1) (J₁ J₂ : AlmostComplexStructure (realPoints ω.toEquiv.toLinearMap))
    (hJ : ∀ q ∈ hs.hodgeSupport, p ≤ q → ∀ z ∈ hs.piece q,
      J₁ ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩ =
        J₂ ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩) :
    J₁ = J₂ := by
  refine AlmostComplexStructure.ext fun w ↦ ?_
  rw [realPoints_eq_sum_proj_add_conj hs hn w, map_sum J₁.toLinearMap, map_sum J₂.toLinearMap]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq
  exact hJ q hq.1 hq.2 (hs.proj q w.1) (hs.proj_mem q w.1)

/-- Exact characterization: $J_{\mathrm{Griff}} = -J_{\mathrm{Weil}}$ iff $H^{q, 2p - 1 - q} = 0$
for every `q ≥ p` with `q - p` odd. -/
theorem griffithsAlmostComplexStructure_eq_neg_iff
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) (hn_odd : Odd n) :
    griffithsAlmostComplexStructure hs hn = -hs.realAlmostComplexStructure hn_odd ↔
      ∀ q ≥ p, Odd (q - p) → hs.piece q = ⊥ := by
  refine ⟨fun heq q hq ⟨k, hk⟩ ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_, fun hvan ↦ ?_⟩
  · have hrel := realAlmostComplexStructure_add_conj_eq_smul_griffiths hs hn hn_odd hq hz
    rw [Even.neg_one_zpow ⟨k + 1, by omega⟩, one_smul] at hrel
    have hneg := congrArg (fun J : AlmostComplexStructure _ ↦
      J ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩) heq
    exact eq_zero_of_realACS_add_conj_eq_neg hs hn hn_odd hq hz (hrel.trans hneg)
  · refine eq_of_hodgeSupport_proj_add_conj hs hn _ (-hs.realAlmostComplexStructure hn_odd)
      fun q hq hqp z hz ↦ ?_
    rcases Int.even_or_odd (q - p) with ⟨k, hk⟩ | hodd
    · have hrel := realAlmostComplexStructure_add_conj_eq_smul_griffiths hs hn hn_odd hqp hz
      rw [Odd.neg_one_zpow ⟨k, by omega⟩, neg_one_smul] at hrel
      rw [AlmostComplexStructure.neg_apply, hrel, neg_neg]
    · exact False.elim ((hs.mem_hodgeSupport_iff.mp hq) (hvan q hqp hodd))

/-- Linear-map spelling of `griffithsAlmostComplexStructure_eq_neg_iff`. -/
theorem griffithsAlmostComplexStructure_toLinearMap_eq_neg_iff
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) (hn_odd : Odd n) :
    (griffithsAlmostComplexStructure hs hn).toLinearMap =
        -(hs.realAlmostComplexStructure hn_odd).toLinearMap ↔
      ∀ q ≥ p, Odd (q - p) → hs.piece q = ⊥ := by
  rw [← AlmostComplexStructure.neg_toLinearMap, AlmostComplexStructure.toLinearMap_injective.eq_iff,
    griffithsAlmostComplexStructure_eq_neg_iff hs hn hn_odd]

/-- Exact characterization: $J_{\mathrm{Griff}} = J_{\mathrm{Weil}}$ iff $H^{q, 2p - 1 - q} = 0$
for every `q ≥ p` with `q - p` even. -/
theorem griffithsAlmostComplexStructure_eq_iff
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) (hn_odd : Odd n) :
    griffithsAlmostComplexStructure hs hn = hs.realAlmostComplexStructure hn_odd ↔
      ∀ q ≥ p, Even (q - p) → hs.piece q = ⊥ := by
  refine ⟨fun heq q hq ⟨k, hk⟩ ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_, fun hvan ↦ ?_⟩
  · have hrel := realAlmostComplexStructure_add_conj_eq_smul_griffiths hs hn hn_odd hq hz
    rw [Odd.neg_one_zpow ⟨k, by omega⟩, neg_one_smul] at hrel
    have hpos := congrArg (fun J : AlmostComplexStructure _ ↦
      J ⟨z + ω.toEquiv z, add_conj_mem_realPoints ω z⟩) heq
    exact eq_zero_of_realACS_add_conj_eq_neg hs hn hn_odd hq hz
      (by nth_rewrite 1 [hrel]; rw [hpos])
  · refine eq_of_hodgeSupport_proj_add_conj hs hn _ (hs.realAlmostComplexStructure hn_odd)
      fun q hq hqp z hz ↦ ?_
    rcases Int.even_or_odd (q - p) with heven | ⟨k, hk⟩
    · exact False.elim ((hs.mem_hodgeSupport_iff.mp hq) (hvan q hqp heven))
    · have hrel := realAlmostComplexStructure_add_conj_eq_smul_griffiths hs hn hn_odd hqp hz
      rw [Even.neg_one_zpow ⟨k + 1, by omega⟩, one_smul] at hrel
      exact hrel.symm

/-- When `hs.hodgeLevel ≤ 1` in odd weight `n = 2 * p - 1`, `griffiths = -weil`. -/
theorem griffithsAlmostComplexStructure_eq_neg_of_hodgeLevel_le_one
    (hs : HodgeStructureOn W ω n) (hn : n = 2 * p - 1) (hn_odd : Odd n)
    (hlev : hs.hodgeLevel ≤ 1) :
    griffithsAlmostComplexStructure hs hn = -hs.realAlmostComplexStructure hn_odd := by
  rw [griffithsAlmostComplexStructure_eq_neg_iff hs hn hn_odd]
  intro q hq ⟨k, hk⟩; by_contra hne
  have := (hs.hodgeLevel_le_one_iff_of_odd (m := p - 1) (by omega)).mp hlev q
    (hs.mem_hodgeSupport_iff.mpr hne)
  omega

end GriffithsVsWeil

section GriffithsLattice

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n p : ℤ}

private noncomputable def realificationEquivBundledRealPoints (hℂ : IsBaseChange ℂ ιℂ) :
    Realification V ≃ₗ[ℝ] realPoints (latticeConjugation hℂ).toEquiv.toLinearMap :=
  (realificationLinearEquivRealPoints hℂ).trans
    (LinearEquiv.ofEq _ _ (realPoints_latticeConjugation_eq hℂ).symm)

@[simp]
private theorem coe_realificationEquivBundledRealPoints_apply (hℂ : IsBaseChange ℂ ιℂ)
    (x : Realification V) :
    (realificationEquivBundledRealPoints hℂ x : Vℂ) =
      realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x) := by simp [realificationEquivBundledRealPoints]

/-- The **Griffiths complex structure on the realification** $\mathbb{R} \otimes_{\mathbb{Z}} V$ of
an integral pure Hodge structure of odd weight `n = 2 * p - 1`. -/
noncomputable def griffithsLatticeAlmostComplexStructure (hs : HodgeStructure hℂ n)
    (hn : n = 2 * p - 1) : AlmostComplexStructure (Realification V) where
  toLinearMap := (realificationEquivBundledRealPoints hℂ).symm.toLinearMap ∘ₗ
    (griffithsAlmostComplexStructure hs hn).toLinearMap ∘ₗ
      (realificationEquivBundledRealPoints hℂ).toLinearMap
  square_neg := LinearMap.ext fun x ↦ by
    let eB := realificationEquivBundledRealPoints hℂ
    have hsq := (griffithsAlmostComplexStructure hs hn).apply_apply (eB x)
    change eB.symm (griffithsAlmostComplexStructure hs hn
      (eB (eB.symm (griffithsAlmostComplexStructure hs hn (eB x))))) = -x
    rw [eB.apply_symm_apply, hsq, map_neg, eB.symm_apply_apply]

/-- Complexified action formula for `griffithsLatticeAlmostComplexStructure` on `1 ⊗ₜ[ℝ] x`. -/
theorem griffithsLatticeAlmostComplexStructure_def (hs : HodgeStructure hℂ n)
    (hn : n = 2 * p - 1) (x : Realification V) :
    realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] (griffithsLatticeAlmostComplexStructure hs hn x)) =
      (griffithsAlmostComplexStructure hs hn
        ⟨realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x),
          by rw [mem_realPoints, LinearEquiv.coe_coe, latticeConjugation_toEquiv_apply,
            latticeConj_realificationComplexEquiv_one_tmul]⟩ : Vℂ) := by
  have h1 : realificationEquivBundledRealPoints hℂ
      (griffithsLatticeAlmostComplexStructure hs hn x) =
      griffithsAlmostComplexStructure hs hn (realificationEquivBundledRealPoints hℂ x) :=
    (realificationEquivBundledRealPoints hℂ).apply_symm_apply _
  rw [← coe_realificationEquivBundledRealPoints_apply hℂ, h1]
  exact congrArg Subtype.val (congrArg (griffithsAlmostComplexStructure hs hn)
    (Subtype.ext (coe_realificationEquivBundledRealPoints_apply hℂ x)))

/-- On `Realification V`, `griffithsLatticeAlmostComplexStructure` equals
`-latticeAlmostComplexStructure` whenever `hs.hodgeLevel ≤ 1`. -/
theorem griffithsLatticeAlmostComplexStructure_eq_neg
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (hn_odd : Odd n)
    (hlev : hs.hodgeLevel ≤ 1) :
    griffithsLatticeAlmostComplexStructure hs hn = -hs.latticeAlmostComplexStructure hn_odd := by
  ext x; apply (realificationEquivBundledRealPoints hℂ).injective; ext
  rw [coe_realificationEquivBundledRealPoints_apply,
    griffithsLatticeAlmostComplexStructure_def hs hn x, AlmostComplexStructure.neg_apply,
    map_neg, Submodule.coe_neg, coe_realificationEquivBundledRealPoints_apply,
    ← AlmostComplexStructure.latticeComplexification_realificationComplexEquiv_one_tmul,
    hs.latticeComplexification_latticeAlmostComplexStructure hn_odd,
    griffithsAlmostComplexStructure_eq_neg_of_hodgeLevel_le_one hs hn hn_odd hlev,
    AlmostComplexStructure.neg_apply, Submodule.coe_neg, coe_realAlmostComplexStructure_apply]

/-- **Level-one Griffiths polarization**: on `[Module.Flat ℤ V]` with `hs.hodgeLevel ≤ 1` in weight
`n = 2 * p - 1`, if `Q` polarizes `hs` then `-Q` is a Riemann form for
`griffithsLatticeAlmostComplexStructure hs hn`. -/
theorem isRiemannForm_neg_griffithsLatticeAlmostComplexStructure [Module.Flat ℤ V]
    (hs : HodgeStructure hℂ n) (hn : n = 2 * p - 1) (hlev : hs.hodgeLevel ≤ 1)
    {Q : LinearMap.BilinForm ℤ V} (hQ : IsPolarization hℂ hs Q) :
    (griffithsLatticeAlmostComplexStructure hs hn).IsRiemannForm (-Q) := by
  have hn_odd : Odd n := ⟨p - 1, by omega⟩
  rw [griffithsLatticeAlmostComplexStructure_eq_neg hs hn hn_odd hlev]
  -- Step 1: `-Q` is alternating since `Q` is skew-symmetric in odd weight.
  have hQ_alt : Q.IsAlt := fun v ↦ by
    have hskew := hQ.eq_neg_of_odd hn_odd v v
    have htwo : (2 : ℤ) • Q v v = 0 := by
      rw [two_smul]; nth_rewrite 1 [hskew]; exact neg_add_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by decide)
  have hbase_neg : (-Q).baseChange ℝ = -(Q.baseChange ℝ) := by
    ext a b; simp [LinearMap.BilinForm.baseChange]
  refine ⟨fun v ↦ by simp [hQ_alt v], fun x y ↦ ?_, fun x hx0 ↦ ?_⟩
  -- Step 2: `(-Q).baseChange ℝ` is invariant under `-J_Weil`.
  · have hiso := hQ.isOrthogonal_weilOperator (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x))
      (realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] y))
    rw [← hs.latticeComplexification_latticeAlmostComplexStructure hn_odd,
      AlmostComplexStructure.latticeComplexification_realificationComplexEquiv_one_tmul,
      AlmostComplexStructure.latticeComplexification_realificationComplexEquiv_one_tmul,
      bilinForm_realificationComplexEquiv_one_tmul,
      bilinForm_realificationComplexEquiv_one_tmul] at hiso
    have hisoR : Q.baseChange ℝ (hs.latticeAlmostComplexStructure hn_odd x)
        (hs.latticeAlmostComplexStructure hn_odd y) = Q.baseChange ℝ x y := by exact_mod_cast hiso
    rw [hbase_neg]
    simp only [AlmostComplexStructure.neg_apply, map_neg, LinearMap.neg_apply, neg_neg, hisoR]
  -- Step 3: positivity `0 < (-Q).baseChange ℝ ((-J_Weil) x) x = Q.baseChange ℝ (J_Weil x) x`.
  · have hne : realificationComplexEquiv hℂ (1 ⊗ₜ[ℝ] x) ≠ 0 := by
      rw [ne_eq, LinearEquiv.map_eq_zero_iff]
      exact fun h0 ↦ hx0 (Module.Flat.tensorProduct_mk_injective ℝ (Realification V) ℂ
        (by simpa using h0))
    have hpos := hQ.bilinForm_weilOperator_self_pos
      (mem_realPoints.mpr (latticeConj_realificationComplexEquiv_one_tmul hℂ x)) hne
    rw [← hs.latticeComplexification_latticeAlmostComplexStructure hn_odd,
      AlmostComplexStructure.latticeComplexification_realificationComplexEquiv_one_tmul,
      bilinForm_realificationComplexEquiv_one_tmul] at hpos
    rw [hbase_neg]
    simpa only [AlmostComplexStructure.neg_apply, map_neg, LinearMap.neg_apply, neg_neg] using
      Complex.zero_lt_real.mp hpos

end GriffithsLattice

/-! ### 2. Weight-three witness where Griffiths and Weil complex structures differ -/

section WeightThreeWitness

/-- Product conjugation `(x, y) ↦ (swapConj x, swapConj y)` on `(ℂ × ℂ) × (ℂ × ℂ)`. -/
def swapConjProd : Conjugation ((ℂ × ℂ) × (ℂ × ℂ)) where
  toEquiv :=
    { toFun := fun x ↦ (swapConj.toEquiv x.1, swapConj.toEquiv x.2)
      invFun := fun x ↦ (swapConj.toEquiv x.1, swapConj.toEquiv x.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  involutive _ := by ext <;> simp

/-- Coordinatewise evaluation of `swapConjProd.toEquiv`. -/
@[simp]
theorem swapConjProd_toEquiv_apply (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    swapConjProd.toEquiv x = (swapConj.toEquiv x.1, swapConj.toEquiv x.2) := by
  rw [swapConjProd]; rfl

/-- Effective pure Hodge structure of weight `3` on `(ℂ × ℂ) × (ℂ × ℂ)` with $H^{2, 1} \oplus
H^{1, 2}$ and $H^{3, 0} \oplus H^{0, 3}$ both nonzero. -/
noncomputable def weightThreeMixedParity : HodgeStructureOn ((ℂ × ℂ) × (ℂ × ℂ)) swapConjProd 3 :=
  (swapBidegree 2 1 3 (by decide) (by decide)).prod
    (swapBidegree 3 0 3 (by decide) (by decide)) swapConjProd_toEquiv_apply

/-- Unfolding identity for `weightThreeMixedParity`. -/
theorem weightThreeMixedParity_def :
    weightThreeMixedParity =
      (swapBidegree 2 1 3 (by decide) (by decide)).prod
        (swapBidegree 3 0 3 (by decide) (by decide)) swapConjProd_toEquiv_apply := by
  rw [weightThreeMixedParity]

/-- On `weightThreeMixedParity`, `griffiths ≠ weil` and `griffiths ≠ -weil`. -/
theorem weightThreeMixedParity_griffiths_ne_weil_and_neg_weil :
    griffithsAlmostComplexStructure weightThreeMixedParity (p := 2) (by decide) ≠
        weightThreeMixedParity.realAlmostComplexStructure ⟨1, by decide⟩ ∧
      griffithsAlmostComplexStructure weightThreeMixedParity (p := 2) (by decide) ≠
        -weightThreeMixedParity.realAlmostComplexStructure ⟨1, by decide⟩ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hbot := (griffithsAlmostComplexStructure_eq_iff weightThreeMixedParity
      (p := 2) (by decide) ⟨1, by decide⟩).mp heq 2 (by decide) ⟨0, by decide⟩
    rw [weightThreeMixedParity_def, HodgeStructureOn.prod_piece, swapBidegree_piece_fst] at hbot
    have hm : (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) ∈
        ((⊤ : Submodule ℂ ℂ).prod (⊥ : Submodule ℂ ℂ)).prod
          ((swapBidegree 3 0 3 (by decide) (by decide)).piece 2) :=
      ⟨⟨Submodule.mem_top, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.1.1) hm)
  · have hbot := (griffithsAlmostComplexStructure_eq_neg_iff weightThreeMixedParity
      (p := 2) (by decide) ⟨1, by decide⟩).mp heq 3 (by decide) ⟨0, by decide⟩
    rw [weightThreeMixedParity_def, HodgeStructureOn.prod_piece, swapBidegree_piece_fst] at hbot
    have hm : (((0 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))) ∈
        ((swapBidegree 2 1 3 (by decide) (by decide)).piece 3).prod
          ((⊤ : Submodule ℂ ℂ).prod (⊥ : Submodule ℂ ℂ)) :=
      ⟨Submodule.zero_mem _, ⟨Submodule.mem_top, Submodule.zero_mem _⟩⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.2.1) hm)

/-- Explicit nontrivial weight-`3` (`p = 2`) pure Hodge structure witness for which
$J_{\mathrm{Griff}} \ne J_{\mathrm{Weil}}$ and $J_{\mathrm{Griff}} \ne -J_{\mathrm{Weil}}$. -/
theorem exists_nontrivial_weight_three_griffiths_ne_weil_and_neg_weil :
    ∃ (W : Type) (instACG : AddCommGroup W) (instMod : Module ℂ W) (ω : Conjugation W)
      (hs : HodgeStructureOn W ω 3), Nontrivial W ∧
      griffithsAlmostComplexStructure hs (p := 2) (by decide) ≠
          hs.realAlmostComplexStructure ⟨1, by decide⟩ ∧
        griffithsAlmostComplexStructure hs (p := 2) (by decide) ≠
          -hs.realAlmostComplexStructure ⟨1, by decide⟩ :=
  ⟨(ℂ × ℂ) × (ℂ × ℂ), inferInstance, inferInstance, swapConjProd, weightThreeMixedParity,
    inferInstance, weightThreeMixedParity_griffiths_ne_weil_and_neg_weil⟩

end WeightThreeWitness

end PaperLib.AlgebraicGeometry.HodgeStructure
