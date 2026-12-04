/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Degree Cyclic Galois and CM Representation Descent

Self-contained graduate formalization of prime-degree cyclic Galois and CM representation descent,
Schur intertwiner normalization, character-twist orbits, and split-versus-inert Frobenius trace
rigidity over concrete algebraic structures:
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Etudes Sci. 108 (2008), 1-181,
  Section 4.

## Main declarations

* Prime-degree cyclic Galois and normal-coset algebra: `gal_card_eq_prime`, `gal_isCyclic_prime`,
  `exists_gal_gen`, `nf_cyclic_gal_gen`, `CyclicFrame`, `IsPrimeFrame`, `lift_notMem_subgrp`,
  `primeFrame_of_cov`, `cosetExp`, `cosetElem`, `coset_decomp_eq`, `coset_decomp_uniq`,
  `cosetExp_zero_iff`, `nonMem_coprime_exp`, `galTowerFrame`, `exists_tower_frame`.
* Schur normalization and cyclic extension: `conjSub`, `coe_conjSub`, `conjSub_mul_comp`,
  `conjRep`, `conjRep_apply`, `IsScalarIrred`, `Intertwines`, `scaleGL`, `coe_scaleGL`,
  `intertwines_pow`, `schur_intertwiner`, `norm_intertwiner`, `IsNormIntertwiner`, `extRep`,
  `extRep_coset_pow`, `extRep_mem_subgrp`, `extRep_comp_subgrp`, `extRep_apply_lift`,
  `CyclicDescent`, `normIntertwiner`, `IsPrimeDescent`, `descent_extRep`.
* Character twist orbit and Frobenius trace pinning: `twistRep`, `coe_twistRep`, `trace_twistRep`,
  `det_twistRep`, `cosetChar`, `cosetChar_mem`, `cosetChar_lift`, `mulCharTwist`,
  `mulCharTwist_trace`, `twist_char_uniq`, `orbitRep`, `orbitRep_inj`, `orbitRep_exhaust`,
  `frob_trace_pin`, `frob_coset_pin`.
* Obstructions and ground producers: `split_trace_ambig`, `dihRotMat`, `dihRefMat`, `dihGroup`,
  `dihFrame`, `dihRepPos`, `dihRepNeg`, `dih_zero_trace_obs`, `redDiagHom`, `redBaseRep`,
  `redExtOne`, `redExtFlip`, `red_ext_non_twist`, `hexRotMat`, `hexRefMat`, `hexLiftMat`,
  `hexGroup`, `hexFrame`, `hexDescent`, `hexFrame_isPrime`, `hexDescent_sound`, `hex_noncomm_pin`,
  `altDiagMat`, `altPermMat`, `altSubgrp`, `altFrame`, `altDescent`, `altFrame_isPrime`,
  `altDescent_sound`, `alt_noncomm_pin`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.CyclicPrimeDescent

/-! ### 1. Concrete Prime-Degree Cyclic Galois and Normal Subgroup Coset Algebra -/

/-- For a Galois field extension `L / E` of prime degree `q`, `Nat.card (L ≃ₐ[E] L) = q ≥ 2`. -/
theorem gal_card_eq_prime {E L : Type*} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] {q : ℕ} (hdeg : Module.finrank E L = q) (hq : Nat.Prime q) :
    Nat.card (L ≃ₐ[E] L) = q ∧ 2 ≤ Nat.card (L ≃ₐ[E] L) := by
  have hcard : Nat.card (L ≃ₐ[E] L) = q := (IsGalois.card_aut_eq_finrank E L).trans hdeg
  exact ⟨hcard, hcard.symm ▸ hq.two_le⟩
/-- A Galois field extension `L / E` of prime degree `q` has cyclic, commutative Galois group. -/
theorem gal_isCyclic_prime {E L : Type*} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] {q : ℕ} (hdeg : Module.finrank E L = q) (hq : Nat.Prime q) :
    IsCyclic (L ≃ₐ[E] L) ∧ ∀ σ τ : L ≃ₐ[E] L, σ * τ = τ * σ := by
  have hfact : Fact (Nat.Prime q) := ⟨hq⟩
  have hcyc : IsCyclic (L ≃ₐ[E] L) := isCyclic_of_prime_card (gal_card_eq_prime hdeg hq).1
  exact ⟨hcyc, fun σ τ => (@IsCyclic.commGroup (L ≃ₐ[E] L) _ hcyc).mul_comm σ τ⟩
private theorem pow_inj_fin_of_orderOf {G : Type*} [Group G] {σ : G} {q : ℕ}
    (hord : orderOf σ = q) {r₁ r₂ : Fin q} (hpow : σ ^ (r₁ : ℕ) = σ ^ (r₂ : ℕ)) : r₁ = r₂ := by
  have hmod : (r₁ : ℕ) % orderOf σ = (r₂ : ℕ) % orderOf σ := (pow_eq_pow_iff_modEq).mp hpow
  rw [hord, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
  exact Fin.ext hmod
private theorem zpow_eq_pow_fin {G : Type*} [Group G] {σ : G} {q : ℕ}
    (hq : 0 < q) (hσq : σ ^ q = 1) (m : ℤ) : ∃ r : Fin q, σ ^ m = σ ^ (r : ℕ) := by
  have hmod : ∀ a : ℕ, σ ^ a = σ ^ (a % q) := fun a => by
    have hdiv : a % q + q * (a / q) = a := (add_comm _ _).trans (Nat.div_add_mod a q)
    calc σ ^ a = σ ^ (a % q) * (σ ^ q) ^ (a / q) := by rw [← pow_mul, ← pow_add, hdiv]
      _ = σ ^ (a % q) := by rw [hσq, one_pow, mul_one]
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · exact ⟨⟨a % q, Nat.mod_lt a hq⟩, (zpow_natCast σ a).trans (hmod a)⟩
  · by_cases hrem : a % q = 0
    · exact ⟨⟨0, hq⟩, by rw [zpow_neg, zpow_natCast, hmod a, hrem, pow_zero, inv_one]⟩
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.mod_lt a hq)
      refine ⟨⟨c + 1, by omega⟩, ?_⟩
      rw [zpow_neg, zpow_natCast, hmod a]
      exact inv_eq_of_mul_eq_one_right
        (by rw [← pow_add, show a % q + (c + 1) = q by omega, hσq])
/-- Every Galois extension `L / E` of prime degree `q` admits a generator `σ : L ≃ₐ[E] L` of order
`q` whose bounded powers `σ ^ r` (`r : Fin q`) enumerate `L ≃ₐ[E] L` bijectively. -/
theorem exists_gal_gen {E L : Type*} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] {q : ℕ} (hdeg : Module.finrank E L = q) (hq : Nat.Prime q) :
    ∃ σ : L ≃ₐ[E] L, orderOf σ = q ∧ ∀ τ : L ≃ₐ[E] L, ∃! r : Fin q, σ ^ (r : ℕ) = τ := by
  have hcard : Nat.card (L ≃ₐ[E] L) = q := (gal_card_eq_prime hdeg hq).1
  obtain ⟨σ, hσ⟩ := @IsCyclic.exists_ofOrder_eq_natCard (L ≃ₐ[E] L) _ (gal_isCyclic_prime hdeg hq).1
  rw [hcard] at hσ
  refine ⟨σ, hσ, fun τ => ?_⟩
  have hfin : Finite (L ≃ₐ[E] L) := Nat.finite_of_card_ne_zero (hcard.symm ▸ hq.ne_zero)
  have htop : Subgroup.zpowers σ = ⊤ :=
    (Subgroup.zpowers σ).eq_top_of_card_eq (by rw [Nat.card_zpowers, hσ, hcard])
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top τ)
  obtain ⟨r, hr⟩ := zpow_eq_pow_fin hq.pos (hσ ▸ pow_orderOf_eq_one σ) m
  exact ⟨r, hr.symm.trans hm,
    fun s hs => pow_inj_fin_of_orderOf hσ (hs.trans (hr.symm.trans hm).symm)⟩
/-- Specialization of cyclic Galois generation to `NumberField` extensions `L / E` of prime degree
`q`, inferring finite-dimensionality over `E` from finite degree over `ℚ`. -/
theorem nf_cyclic_gal_gen {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] [IsGalois E L] {q : ℕ} (hdeg : Module.finrank E L = q) (hq : Nat.Prime q) :
    Nat.card (L ≃ₐ[E] L) = q ∧
      ∃ σ : L ≃ₐ[E] L, orderOf σ = q ∧ ∀ τ : L ≃ₐ[E] L, ∃! r : Fin q, σ ^ (r : ℕ) = τ := by
  have hsc : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => by simp)
  have hfd : FiniteDimensional E L := Module.Finite.right ℚ E L
  exact ⟨(gal_card_eq_prime hdeg hq).1, exists_gal_gen hdeg hq⟩
/-- Concrete prime-degree cyclic coset frame `(q, H, g₀)` for a subgroup `H ≤ G` and lift `g₀`. -/
structure CyclicFrame (G : Type*) [Group G] where
  /-- Prime index degree `q` of the cyclic quotient. -/
  deg : ℕ
  /-- Base-change normal subgroup `H ≤ G`. -/
  subgrp : Subgroup G
  /-- Chosen coset generator lift `g₀ ∈ G`. -/
  lift : G
/-- Predicate certifying that `F : CyclicFrame G` is a normal prime-index cyclic coset frame with
`g₀ ^ q ∈ H` and unique bounded coset exponents `r : Fin q`. -/
def IsPrimeFrame {G : Type*} [Group G] (F : CyclicFrame G) : Prop :=
  Nat.Prime F.deg ∧ F.subgrp.Normal ∧ F.lift ^ F.deg ∈ F.subgrp ∧
    ∀ g : G, ∃! r : Fin F.deg, (F.lift ^ (r : ℕ))⁻¹ * g ∈ F.subgrp
/-- In any `IsPrimeFrame`, neither `F.lift` nor any nontrivial power `F.lift ^ k` (`1 ≤ k < q`)
belongs to `F.subgrp`. -/
theorem lift_notMem_subgrp {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F) :
    F.lift ∉ F.subgrp ∧ ∀ k : ℕ, 1 ≤ k → k < F.deg → F.lift ^ k ∉ F.subgrp := by
  have hpow : ∀ k : ℕ, 1 ≤ k → k < F.deg → F.lift ^ k ∉ F.subgrp := fun k _ hklt hmem => by
    obtain ⟨r, _, huniq⟩ := hF.2.2.2 (F.lift ^ k)
    have h0k : (⟨0, hF.1.pos⟩ : Fin F.deg) = ⟨k, hklt⟩ :=
      (huniq ⟨0, hF.1.pos⟩ (by simpa using hmem)).trans (huniq ⟨k, hklt⟩ (by simp)).symm
    exact absurd (Fin.mk.inj h0k) (by omega)
  exact ⟨fun hmem => hpow 1 (le_refl 1) hF.1.one_lt (by simpa using hmem), hpow⟩
private theorem bezout_mem_subgrp {G : Type*} [Group G] {H : Subgroup G} {g₀ : G} {d q : ℕ}
    (hcop : Nat.Coprime d q) (hd : g₀ ^ d ∈ H) (hq : g₀ ^ q ∈ H) : g₀ ∈ H := by
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab d q
  have hprod : g₀ ^ ((d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q) ∈ H := by
    rw [zpow_add, zpow_mul, zpow_mul]
    exact H.mul_mem (zpow_natCast g₀ d ▸ H.zpow_mem hd _) (zpow_natCast g₀ q ▸ H.zpow_mem hq _)
  rwa [← hbez, zpow_one] at hprod
private theorem distinct_exp_absurd {G : Type*} [Group G] {H : Subgroup G} {g₀ g : G} {q : ℕ}
    (hq : Nat.Prime q) (hnot : g₀ ∉ H) (hqpow : g₀ ^ q ∈ H) {a b : ℕ} (hab : a < b)
    (hb_lt : b < q) (ha : (g₀ ^ a)⁻¹ * g ∈ H) (hb : (g₀ ^ b)⁻¹ * g ∈ H) : False := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hab
  have hquo : (g₀ ^ a)⁻¹ * g₀ ^ b ∈ H :=
    by simpa [mul_assoc, mul_inv_rev, inv_inv] using H.mul_mem ha (H.inv_mem hb)
  have hpow_d : g₀ ^ (c + 1) ∈ H := by
    rwa [show b = a + (c + 1) by omega, pow_add, inv_mul_cancel_left] at hquo
  have hcop : Nat.Coprime (c + 1) q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  exact hnot (bezout_mem_subgrp hcop hpow_d hqpow)
/-- Criterion establishing `IsPrimeFrame F` from prime `q`, normality of `H`, `g₀ ∉ H`,
`g₀ ^ q ∈ H`, and coset covering over `Fin q`. -/
theorem primeFrame_of_cov {G : Type*} [Group G] {F : CyclicFrame G} (hq : Nat.Prime F.deg)
    (hN : F.subgrp.Normal) (hnot : F.lift ∉ F.subgrp) (hqpow : F.lift ^ F.deg ∈ F.subgrp)
    (hcov : ∀ g : G, ∃ r : Fin F.deg, (F.lift ^ (r : ℕ))⁻¹ * g ∈ F.subgrp) : IsPrimeFrame F := by
  refine ⟨hq, hN, hqpow, fun g => ?_⟩
  obtain ⟨r, hr⟩ := hcov g
  refine ⟨r, hr, fun s hs => ?_⟩
  by_contra hne
  rcases lt_trichotomy (s : ℕ) (r : ℕ) with hlt | heq | hgt
  · exact distinct_exp_absurd hq hnot hqpow hlt r.isLt hs hr
  · exact hne (Fin.ext heq)
  · exact distinct_exp_absurd hq hnot hqpow hgt s.isLt hr hs
/-- Canonical coset exponent `r : Fin F.deg` attached to `g : G` under `hF : IsPrimeFrame F`. -/
noncomputable def cosetExp {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    (g : G) : Fin F.deg :=
  (hF.2.2.2 g).choose
/-- Canonical subgroup component `h : F.subgrp` attached to `g : G` under `hF : IsPrimeFrame F`. -/
noncomputable def cosetElem {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    (g : G) : F.subgrp :=
  ⟨(F.lift ^ (cosetExp F hF g : ℕ))⁻¹ * g, (hF.2.2.2 g).choose_spec.1⟩
/-- Exact coset reconstruction identity `g₀ ^ r * h = g` for `cosetExp` and `cosetElem`. -/
@[scoped simp] theorem coset_decomp_eq {G : Type*} [Group G] (F : CyclicFrame G)
    (hF : IsPrimeFrame F) (g : G) :
    F.lift ^ (cosetExp F hF g : ℕ) * (cosetElem F hF g : G) = g :=
  mul_inv_cancel_left (F.lift ^ (cosetExp F hF g : ℕ)) g
/-- Uniqueness of the bounded coset decomposition `g = g₀ ^ r * h` (`r : Fin F.deg`,
`h : F.subgrp`). -/
theorem coset_decomp_uniq {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {g : G} {r : Fin F.deg} {h : F.subgrp} (hg : g = F.lift ^ (r : ℕ) * (h : G)) :
    r = cosetExp F hF g ∧ h = cosetElem F hF g := by
  have hr : r = cosetExp F hF g := (hF.2.2.2 g).choose_spec.2 r (by simp [hg])
  refine ⟨hr, Subtype.ext ?_⟩
  change (h : G) = (F.lift ^ (cosetExp F hF g : ℕ))⁻¹ * g
  rw [← hr, hg, inv_mul_cancel_left]
/-- An element `g : G` belongs to `F.subgrp` iff its coset exponent `cosetExp F hF g` vanishes. -/
theorem cosetExp_zero_iff {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    (g : G) : (cosetExp F hF g : ℕ) = 0 ↔ g ∈ F.subgrp := by
  refine ⟨fun hz => ?_, fun hg => ?_⟩
  · have hdec := coset_decomp_eq F hF g
    rw [hz, pow_zero, one_mul] at hdec
    exact hdec ▸ (cosetElem F hF g).2
  · have hdec : g = F.lift ^ ((⟨0, hF.1.pos⟩ : Fin F.deg) : ℕ) * (⟨g, hg⟩ : F.subgrp) := by simp
    exact congrArg Fin.val (coset_decomp_uniq hF hdec).1.symm
/-- Every non-split element `g ∉ F.subgrp` has coset exponent `1 ≤ r < q` coprime to `q`. -/
theorem nonMem_coprime_exp {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {g : G} (hg : g ∉ F.subgrp) :
    1 ≤ (cosetExp F hF g : ℕ) ∧ (cosetExp F hF g : ℕ) < F.deg ∧
      Nat.Coprime (cosetExp F hF g : ℕ) F.deg := by
  have hpos : 1 ≤ (cosetExp F hF g : ℕ) :=
    Nat.one_le_iff_ne_zero.mpr fun hz => hg ((cosetExp_zero_iff hF g).mp hz)
  have hlt : (cosetExp F hF g : ℕ) < F.deg := (cosetExp F hF g).isLt
  exact ⟨hpos, hlt, (hF.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm⟩
/-- Canonical `CyclicFrame` on `M ≃ₐ[E] M` associated to a normal field tower `E / L / M`. -/
noncomputable def galTowerFrame (E L M : Type*) [Field E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] [Algebra L M] [IsScalarTower E L M] [Normal E L] (q : ℕ) (g₀ : M ≃ₐ[E] M) :
    CyclicFrame (M ≃ₐ[E] M) :=
  { deg := q, subgrp := (AlgEquiv.restrictNormalHom L).ker, lift := g₀ }
/-- Lifting a generator of `L ≃ₐ[E] L` along `AlgEquiv.restrictNormalHom L` in a tower `E / L / M`
with `L / E` Galois of prime degree `q` produces a verified `IsPrimeFrame` on `M ≃ₐ[E] M`. -/
theorem exists_tower_frame (E L M : Type*) [Field E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] [Algebra L M] [IsScalarTower E L M] [FiniteDimensional E L] [IsGalois E L]
    [Normal E M] {q : ℕ} (hdeg : Module.finrank E L = q) (hq : Nat.Prime q) :
    ∃ g₀ : M ≃ₐ[E] M, IsPrimeFrame (galTowerFrame E L M q g₀) ∧
      orderOf (AlgEquiv.restrictNormalHom L g₀) = q := by
  obtain ⟨σ, hσ_ord, hσ_gen⟩ := exists_gal_gen hdeg hq
  obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective M σ
  refine ⟨g₀, primeFrame_of_cov hq (AlgEquiv.restrictNormalHom L).normal_ker
    (fun hker => absurd (hσ_ord.symm.trans ((hg₀ ▸ MonoidHom.mem_ker.mp hker) ▸ orderOf_one))
      (ne_of_gt hq.one_lt))
    (by simp [galTowerFrame, MonoidHom.mem_ker, hg₀, ← hσ_ord, pow_orderOf_eq_one])
    (fun g => ⟨(hσ_gen (AlgEquiv.restrictNormalHom L g)).choose, by
      simp [galTowerFrame, MonoidHom.mem_ker, hg₀,
        (hσ_gen (AlgEquiv.restrictNormalHom L g)).choose_spec.1]⟩), hg₀ ▸ hσ_ord⟩

/-! ### 2. Schur Intertwiner Normalization and Explicit Cyclic Extension -/

/-- Conjugation automorphism `h ↦ x * h * x⁻¹` on a normal subgroup `H ≤ G`. -/
def conjSub {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (x : G) : H →* H where
  toFun h := ⟨x * (h : G) * x⁻¹, hN.conj_mem h.1 h.2 x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' h₁ h₂ := Subtype.ext (by
    change x * ((h₁ : G) * (h₂ : G)) * x⁻¹ = (x * (h₁ : G) * x⁻¹) * (x * (h₂ : G) * x⁻¹)
    group)
/-- Underlying ambient group element of `conjSub H x h` equals `x * h * x⁻¹`. -/
@[scoped simp] theorem coe_conjSub {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (x : G)
    (h : H) : (conjSub H x h : G) = x * (h : G) * x⁻¹ := rfl
/-- Composition and identity laws for subgroup conjugation `conjSub`. -/
theorem conjSub_mul_comp {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (x y : G) :
    conjSub H (x * y) = (conjSub H x).comp (conjSub H y) ∧ conjSub H (1 : G) = MonoidHom.id H := by
  refine ⟨MonoidHom.ext fun h => Subtype.ext ?_, MonoidHom.ext fun h => Subtype.ext ?_⟩
  · change (x * y) * (h : G) * (x * y)⁻¹ = x * (y * (h : G) * y⁻¹) * x⁻¹
    group
  · change (1 : G) * (h : G) * (1 : G)⁻¹ = (h : G)
    group
/-- Conjugation-twisted matrix representation `(conjRep x ρ)(h) = ρ(x * h * x⁻¹)` on `H`. -/
def conjRep {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K] {n : ℕ}
    (x : G) (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K) :
    H →* Matrix.GeneralLinearGroup (Fin n) K :=
  ρ.comp (conjSub H x)
/-- Pointwise evaluation of `conjRep x ρ` on `h : H`. -/
@[scoped simp] theorem conjRep_apply {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    {K : Type*} [Field K] {n : ℕ} (x : G) (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K)
    (h : H) : conjRep x ρ h = ρ (conjSub H x h) := rfl
/-- Scalar-centralizer irreducibility: every matrix over `K` commuting with `ρ(H)` is scalar. -/
def IsScalarIrred {H : Type*} [Group H] {K : Type*} [Field K] {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) K,
    (∀ h : H, M * (ρ h).1 = (ρ h).1 * M) → ∃ c : K, M = Matrix.scalar (Fin n) c
/-- Intertwining relation `A * ρ(h) = ρ(g₀ * h * g₀⁻¹) * A` for `A ∈ GL_n(K)`. -/
def Intertwines {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K] {n : ℕ}
    (g₀ : G) (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K)
    (A : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ h : H, A.1 * (ρ h).1 = (conjRep g₀ ρ h).1 * A.1
/-- Central unit scaling `α • A` inside `GL_n(K)`. -/
def scaleGL {K : Type*} [Field K] {n : ℕ} (α : Kˣ) (A : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  Matrix.GeneralLinearGroup.scalar (Fin n) α * A
private theorem mat_scalar_eq_smul_one {K : Type*} [Field K] {n : ℕ} (c : K) :
    Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  by_cases hij : i = j
  · simp [hij, Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
/-- Underlying matrix of `scaleGL α A` is `(α : K) • A.1`. -/
@[scoped simp] theorem coe_scaleGL {K : Type*} [Field K] {n : ℕ} (α : Kˣ)
    (A : Matrix.GeneralLinearGroup (Fin n) K) : (scaleGL α A).1 = (α : K) • A.1 := by
  change (Matrix.GeneralLinearGroup.scalar (Fin n) α : Matrix (Fin n) (Fin n) K) * A.1 =
    (α : K) • A.1
  rw [Matrix.GeneralLinearGroup.coe_scalar, mat_scalar_eq_smul_one, smul_mul_assoc, one_mul]
private theorem gl_ext_val {K : Type*} [Field K] {n : ℕ}
    {X Y : Matrix.GeneralLinearGroup (Fin n) K} (h : X.1 = Y.1) : X = Y := Units.ext h
private theorem scalar_gl_comm {K : Type*} [Field K] {n : ℕ} (α : Kˣ)
    (X : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup.scalar (Fin n) α * X =
      X * Matrix.GeneralLinearGroup.scalar (Fin n) α := by
  apply gl_ext_val
  change (Matrix.GeneralLinearGroup.scalar (Fin n) α : Matrix (Fin n) (Fin n) K) * X.1 =
    X.1 * (Matrix.GeneralLinearGroup.scalar (Fin n) α : Matrix (Fin n) (Fin n) K)
  rw [Matrix.GeneralLinearGroup.coe_scalar, mat_scalar_eq_smul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one]
private theorem scalar_gl_inj {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {α β : Kˣ}
    (h : Matrix.GeneralLinearGroup.scalar (Fin n) α =
      Matrix.GeneralLinearGroup.scalar (Fin n) β) : α = β := by
  apply Units.ext
  let i₀ : Fin n := ⟨0, hn⟩
  have hmat : (Matrix.GeneralLinearGroup.scalar (Fin n) α : Matrix (Fin n) (Fin n) K) i₀ i₀ =
      (Matrix.GeneralLinearGroup.scalar (Fin n) β : Matrix (Fin n) (Fin n) K) i₀ i₀ := by rw [h]
  simpa [Matrix.GeneralLinearGroup.coe_scalar] using hmat
private theorem unit_of_comm_irred {H : Type*} [Group H] {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {ρ : H →* Matrix.GeneralLinearGroup (Fin n) K} (hirr : IsScalarIrred ρ)
    (U : Matrix.GeneralLinearGroup (Fin n) K) (hcomm : ∀ h : H, U * ρ h = ρ h * U) :
    ∃! μ : Kˣ, U = Matrix.GeneralLinearGroup.scalar (Fin n) μ := by
  obtain ⟨c, hc⟩ := hirr U.1 (fun h => congrArg Units.val (hcomm h))
  have hc_ne : c ≠ 0 := fun hc0 => by
    have hmul : U.1 * (U⁻¹).1 = 1 := Units.mul_inv U
    rw [hc, hc0, map_zero, zero_mul] at hmul
    exact one_ne_zero (congrFun (congrFun hmul ⟨0, hn⟩) ⟨0, hn⟩).symm
  let μ : Kˣ := Units.mk0 c hc_ne
  have hU : U = Matrix.GeneralLinearGroup.scalar (Fin n) μ :=
    gl_ext_val (hc.trans (Matrix.GeneralLinearGroup.coe_scalar μ).symm)
  exact ⟨μ, hU, fun ν hν => scalar_gl_inj hn (hν.symm.trans hU)⟩
/-- Iterated power intertwining `A ^ k * ρ(h) = conjRep (g₀ ^ k) ρ h * A ^ k` and right-shift
commutation `ρ(h) * A ^ k = A ^ k * ρ(g₀⁻ᵏ * h * g₀ ^ k)`. -/
theorem intertwines_pow {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K]
    {n : ℕ} {g₀ : G} {ρ : H →* Matrix.GeneralLinearGroup (Fin n) K}
    {A : Matrix.GeneralLinearGroup (Fin n) K} (hA : Intertwines g₀ ρ A) (k : ℕ) (h : H) :
    A ^ k * ρ h = conjRep (g₀ ^ k) ρ h * A ^ k ∧
      ρ h * A ^ k = A ^ k * ρ (conjSub H ((g₀ ^ k)⁻¹) h) := by
  have hfwd : ∀ m : ℕ, ∀ x : H, A ^ m * ρ x = conjRep (g₀ ^ m) ρ x * A ^ m := by
    intro m
    induction m with
    | zero => exact fun x => by simp [conjRep, (conjSub_mul_comp H 1 1).2]
    | succ m ih =>
      refine fun x => ?_
      calc
        A ^ (m + 1) * ρ x = (A ^ m * ρ (conjSub H g₀ x)) * A := by
          rw [pow_succ, mul_assoc, (Units.ext (hA x) : A * ρ x = conjRep g₀ ρ x * A)]
          simp [conjRep, mul_assoc]
        _ = conjRep (g₀ ^ (m + 1)) ρ x * A ^ (m + 1) := by
          rw [ih (conjSub H g₀ x)]
          simp [conjRep, pow_succ, (conjSub_mul_comp H (g₀ ^ m) g₀).1, mul_assoc]
  refine ⟨hfwd k h, ?_⟩
  have hrev := hfwd k (conjSub H ((g₀ ^ k)⁻¹) h)
  have hsub : conjSub H (g₀ ^ k) (conjSub H ((g₀ ^ k)⁻¹) h) = h := Subtype.ext (by
    change g₀ ^ k * ((g₀ ^ k)⁻¹ * (h : G) * ((g₀ ^ k)⁻¹)⁻¹) * (g₀ ^ k)⁻¹ = (h : G)
    group)
  rw [conjRep_apply, hsub] at hrev
  exact hrev.symm
/-- Schur intertwiner normalization scalar: if `ρ` has scalar centralizer (`1 ≤ n`), `g₀ ^ q ∈ H`,
and `Intertwines g₀ ρ A`, then `(A.1) ^ q = μ • ρ(g₀ ^ q)` for a unique unit `μ ∈ Kˣ`. -/
theorem schur_intertwiner {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K]
    {n q : ℕ} (hn : 1 ≤ n) {g₀ : G} {ρ : H →* Matrix.GeneralLinearGroup (Fin n) K}
    (hirr : IsScalarIrred ρ) (hq : g₀ ^ q ∈ H) {A : Matrix.GeneralLinearGroup (Fin n) K}
    (hA : Intertwines g₀ ρ A) : ∃! μ : Kˣ, (A.1) ^ q = (μ : K) • (ρ ⟨g₀ ^ q, hq⟩).1 := by
  let h_q : H := ⟨g₀ ^ q, hq⟩
  have hcomm : ∀ h : H, ((ρ h_q)⁻¹ * A ^ q) * ρ h = ρ h * ((ρ h_q)⁻¹ * A ^ q) := fun h => by
    have hpow := (intertwines_pow hA q h).1
    rw [conjRep_apply, show conjSub H (g₀ ^ q) h = h_q * h * h_q⁻¹ from Subtype.ext rfl,
      map_mul, map_mul, map_inv] at hpow
    calc ((ρ h_q)⁻¹ * A ^ q) * ρ h = (ρ h_q)⁻¹ * (A ^ q * ρ h) := by group
      _ = ρ h * ((ρ h_q)⁻¹ * A ^ q) := by
        rw [hpow]
        group
  obtain ⟨μ, hμ, hμ_uniq⟩ := unit_of_comm_irred hn hirr ((ρ h_q)⁻¹ * A ^ q) hcomm
  have hAq_gl : A ^ q = scaleGL μ (ρ h_q) := by
    calc A ^ q = ρ h_q * ((ρ h_q)⁻¹ * A ^ q) := by group
      _ = scaleGL μ (ρ h_q) := by
        rw [hμ, ← scalar_gl_comm μ (ρ h_q)]
        rfl
  refine ⟨μ, by simpa [coe_scaleGL, Units.val_pow_eq_pow_val] using congrArg Units.val hAq_gl,
    fun ν hν => hμ_uniq ν ?_⟩
  have hν_gl : A ^ q = scaleGL ν (ρ h_q) :=
    gl_ext_val (by simpa [coe_scaleGL, Units.val_pow_eq_pow_val] using hν)
  rw [hν_gl, scaleGL, scalar_gl_comm]
  group
/-- Given `(A.1) ^ q = μ • ρ(g₀ ^ q)` and `α ^ q = μ⁻¹`, `B = scaleGL α A` satisfies
`B ^ q = ρ(g₀ ^ q)` and conjugates `ρ` to `conjRep g₀ ρ`. -/
theorem norm_intertwiner {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K]
    {n q : ℕ} {g₀ : G} {ρ : H →* Matrix.GeneralLinearGroup (Fin n) K} (hq : g₀ ^ q ∈ H)
    {A : Matrix.GeneralLinearGroup (Fin n) K} (hA : Intertwines g₀ ρ A) {μ α : Kˣ}
    (hμ : (A.1) ^ q = (μ : K) • (ρ ⟨g₀ ^ q, hq⟩).1) (hα : α ^ q = μ⁻¹) :
    (scaleGL α A) ^ q = ρ ⟨g₀ ^ q, hq⟩ ∧ Intertwines g₀ ρ (scaleGL α A) ∧
      ∀ h : H, scaleGL α A * ρ h * (scaleGL α A)⁻¹ = conjRep g₀ ρ h := by
  have hAq_gl : A ^ q = scaleGL μ (ρ ⟨g₀ ^ q, hq⟩) :=
    gl_ext_val (by simpa [coe_scaleGL, Units.val_pow_eq_pow_val] using hμ)
  have hBq : (scaleGL α A) ^ q = ρ ⟨g₀ ^ q, hq⟩ := by
    change (Matrix.GeneralLinearGroup.scalar (Fin n) α * A) ^ q = ρ ⟨g₀ ^ q, hq⟩
    rw [Commute.mul_pow (scalar_gl_comm α A) q, ← map_pow, hα, hAq_gl]
    change Matrix.GeneralLinearGroup.scalar (Fin n) μ⁻¹ *
      (Matrix.GeneralLinearGroup.scalar (Fin n) μ * ρ ⟨g₀ ^ q, hq⟩) = _
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hB_int : Intertwines g₀ ρ (scaleGL α A) := fun h => by
    rw [coe_scaleGL, smul_mul_assoc, hA h, mul_smul_comm]
  refine ⟨hBq, hB_int, fun h => ?_⟩
  have hB_eq : scaleGL α A * ρ h = conjRep g₀ ρ h * scaleGL α A := Units.ext (hB_int h)
  rw [hB_eq]
  group
/-- Normalized intertwiner condition combining `Intertwines g₀ ρ B` with `B ^ q = ρ(g₀ ^ q)`. -/
def IsNormIntertwiner {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K]
    {n q : ℕ} (g₀ : G) (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K) (hq : g₀ ^ q ∈ H) : Prop :=
  Intertwines g₀ ρ B ∧ B ^ q = ρ ⟨g₀ ^ q, hq⟩
private theorem euclid_coset_eq {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} {ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K}
    {B : Matrix.GeneralLinearGroup (Fin n) K} (hBq : B ^ F.deg = ρ ⟨F.lift ^ F.deg, hF.2.2.1⟩)
    (k : ℕ) (h : F.subgrp) :
    let r : Fin F.deg := ⟨k % F.deg, Nat.mod_lt k hF.1.pos⟩
    let h_q : F.subgrp := ⟨F.lift ^ F.deg, hF.2.2.1⟩
    F.lift ^ k * (h : G) = F.lift ^ (r : ℕ) * ((h_q ^ (k / F.deg) * h : F.subgrp) : G) ∧
      B ^ k * ρ h = B ^ (r : ℕ) * ρ (h_q ^ (k / F.deg) * h) := by
  have hdiv : k % F.deg + F.deg * (k / F.deg) = k :=
    (add_comm _ _).trans (Nat.div_add_mod k F.deg)
  refine ⟨?_, ?_⟩
  · calc
      F.lift ^ k * (h : G) = F.lift ^ (k % F.deg) * ((F.lift ^ F.deg) ^ (k / F.deg) * (h : G)) := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, hdiv]
      _ = _ := rfl
  · calc
      B ^ k * ρ h = B ^ (k % F.deg) * ((B ^ F.deg) ^ (k / F.deg) * ρ h) := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, hdiv]
      _ = _ := by rw [hBq, ← map_pow, ← map_mul]
private theorem pow_rep_well_def {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} {ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K}
    {B : Matrix.GeneralLinearGroup (Fin n) K} (hBq : B ^ F.deg = ρ ⟨F.lift ^ F.deg, hF.2.2.1⟩)
    {k₁ k₂ : ℕ} {h₁ h₂ : F.subgrp} (heq : F.lift ^ k₁ * (h₁ : G) = F.lift ^ k₂ * (h₂ : G)) :
    B ^ k₁ * ρ h₁ = B ^ k₂ * ρ h₂ := by
  obtain ⟨hg₁, hB₁⟩ := euclid_coset_eq hF hBq k₁ h₁
  obtain ⟨hg₂, hB₂⟩ := euclid_coset_eq hF hBq k₂ h₂
  rw [hB₁, hB₂, (coset_decomp_uniq hF hg₁).1, (coset_decomp_uniq hF hg₁).2,
    (coset_decomp_uniq hF (heq.trans hg₂)).1, (coset_decomp_uniq hF (heq.trans hg₂)).2]
/-- Explicit homomorphic extension `extRep : G →* GL_n(K)` constructed from `IsPrimeFrame F`, base
representation `ρ` on `F.subgrp`, and normalized intertwiner `B`. -/
noncomputable def extRep {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K)
    (hB : @IsNormIntertwiner G _ F.subgrp hF.2.1 K _ n F.deg F.lift ρ B hF.2.2.1) :
    G →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun g := B ^ (cosetExp F hF g : ℕ) * ρ (cosetElem F hF g)
  map_one' := by
    have h1 : F.lift ^ (cosetExp F hF 1 : ℕ) * (cosetElem F hF 1 : G) =
        F.lift ^ 0 * ((1 : F.subgrp) : G) := by simp [coset_decomp_eq]
    simpa using pow_rep_well_def hF hB.2 h1
  map_mul' g₁ g₂ := by
    let r₁ : ℕ := cosetExp F hF g₁
    let r₂ : ℕ := cosetExp F hF g₂
    let h₁ : F.subgrp := cosetElem F hF g₁
    let h₂ : F.subgrp := cosetElem F hF g₂
    let h₁' : F.subgrp := @conjSub G _ F.subgrp hF.2.1 ((F.lift ^ r₂)⁻¹) h₁
    have hg_prod : F.lift ^ (cosetExp F hF (g₁ * g₂) : ℕ) * (cosetElem F hF (g₁ * g₂) : G) =
        F.lift ^ (r₁ + r₂) * ((h₁' * h₂ : F.subgrp) : G) := by
      rw [coset_decomp_eq]
      conv_lhs => rw [← coset_decomp_eq F hF g₁, ← coset_decomp_eq F hF g₂]
      change (F.lift ^ r₁ * (h₁ : G)) * (F.lift ^ r₂ * (h₂ : G)) =
        F.lift ^ (r₁ + r₂) * (((F.lift ^ r₂)⁻¹ * (h₁ : G) * ((F.lift ^ r₂)⁻¹)⁻¹) * (h₂ : G))
      rw [pow_add]
      group
    rw [pow_rep_well_def hF hB.2 hg_prod, pow_add, map_mul, mul_assoc (B ^ r₁),
      ← mul_assoc (B ^ r₂), ← (@intertwines_pow G _ F.subgrp hF.2.1 K _ n F.lift ρ B hB.1 r₂ h₁).2]
    dsimp only [r₁, r₂, h₁, h₂]
    group
/-- Evaluation of `extRep` on any product `g₀ ^ k * h` (`k : ℕ`, `h : F.subgrp`). -/
theorem extRep_coset_pow {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K)
    (hB : @IsNormIntertwiner G _ F.subgrp hF.2.1 K _ n F.deg F.lift ρ B hF.2.2.1) (k : ℕ)
    (h : F.subgrp) : extRep hF ρ B hB (F.lift ^ k * (h : G)) = B ^ k * ρ h :=
  pow_rep_well_def hF hB.2 (coset_decomp_eq F hF (F.lift ^ k * (h : G)))
/-- Restriction of `extRep` to an element `h : F.subgrp` recovers `ρ h`. -/
@[scoped simp] theorem extRep_mem_subgrp {G : Type*} [Group G] {F : CyclicFrame G}
    (hF : IsPrimeFrame F) {K : Type*} [Field K] {n : ℕ}
    (ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K)
    (hB : @IsNormIntertwiner G _ F.subgrp hF.2.1 K _ n F.deg F.lift ρ B hF.2.2.1) (h : F.subgrp) :
    extRep hF ρ B hB (h : G) = ρ h := by simpa using extRep_coset_pow hF ρ B hB 0 h
/-- Restriction homomorphism identity `(extRep hF ρ B hB).comp F.subgrp.subtype = ρ`. -/
theorem extRep_comp_subgrp {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K)
    (hB : @IsNormIntertwiner G _ F.subgrp hF.2.1 K _ n F.deg F.lift ρ B hF.2.2.1) :
    (extRep hF ρ B hB).comp F.subgrp.subtype = ρ :=
  MonoidHom.ext fun h => extRep_mem_subgrp hF ρ B hB h
/-- Evaluation of `extRep` on the chosen coset generator lift `F.lift` yields `B`. -/
@[scoped simp] theorem extRep_apply_lift {G : Type*} [Group G] {F : CyclicFrame G}
    (hF : IsPrimeFrame F) {K : Type*} [Field K] {n : ℕ}
    (ρ : F.subgrp →* Matrix.GeneralLinearGroup (Fin n) K)
    (B : Matrix.GeneralLinearGroup (Fin n) K)
    (hB : @IsNormIntertwiner G _ F.subgrp hF.2.1 K _ n F.deg F.lift ρ B hF.2.2.1) :
    extRep hF ρ B hB F.lift = B := by simpa using extRep_coset_pow hF ρ B hB 1 1
/-- Concrete cyclic prime descent record packaging `(frame, baseRep, intertwiner, rootScale)`. -/
structure CyclicDescent (G : Type*) [Group G] (K : Type*) [Field K] (n : ℕ) where
  /-- Underlying prime-index cyclic coset frame `(q, H, g₀)`. -/
  frame : CyclicFrame G
  /-- Base representation `ρ : H →* GL_n(K)` on the normal subgroup `H`. -/
  baseRep : frame.subgrp →* Matrix.GeneralLinearGroup (Fin n) K
  /-- Unnormalized conjugation intertwiner `A ∈ GL_n(K)`. -/
  intertwiner : Matrix.GeneralLinearGroup (Fin n) K
  /-- Normalizing scalar root `α ∈ Kˣ` scaling `A` to `B = α • A`. -/
  rootScale : Kˣ
/-- Normalized intertwiner `B = α • A ∈ GL_n(K)` extracted from `D : CyclicDescent G K n`. -/
def normIntertwiner {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (D : CyclicDescent G K n) : Matrix.GeneralLinearGroup (Fin n) K :=
  scaleGL D.rootScale D.intertwiner
/-- Soundness predicate on `D : CyclicDescent G K n` asserting `2 ≤ n`, `IsScalarIrred`,
`Intertwines`, and normalized `q`-th power matching. -/
def IsPrimeDescent {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (D : CyclicDescent G K n) : Prop :=
  2 ≤ n ∧ IsScalarIrred D.baseRep ∧
    ∃ hF : IsPrimeFrame D.frame,
      @Intertwines G _ D.frame.subgrp hF.2.1 K _ n D.frame.lift D.baseRep D.intertwiner ∧
        (normIntertwiner D) ^ D.frame.deg = D.baseRep ⟨D.frame.lift ^ D.frame.deg, hF.2.2.1⟩
/-- Every `IsPrimeDescent D` determines the Schur scalar `(D.rootScale ^ q)⁻¹` of `intertwiner ^ q`
and produces `R : G →* GL_n(K)` restricting to `baseRep` with `R(g₀) = normIntertwiner D`. -/
theorem descent_extRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    {D : CyclicDescent G K n} (hD : IsPrimeDescent D) :
    ∃ R : G →* Matrix.GeneralLinearGroup (Fin n) K,
      R.comp D.frame.subgrp.subtype = D.baseRep ∧ R D.frame.lift = normIntertwiner D ∧
        (D.intertwiner.1) ^ D.frame.deg =
          (((D.rootScale ^ D.frame.deg)⁻¹ : Kˣ) : K) •
            (D.baseRep ⟨D.frame.lift ^ D.frame.deg, hD.2.2.choose.2.2.1⟩).1 := by
  obtain ⟨_, _, hF, hInt, hNormPow⟩ := hD
  have hNorm : D.frame.subgrp.Normal := hF.2.1
  have hIntB : @Intertwines G _ D.frame.subgrp hNorm K _ n D.frame.lift
      D.baseRep (normIntertwiner D) := fun h => by
    rw [normIntertwiner, coe_scaleGL, smul_mul_assoc, hInt h, mul_smul_comm]
  have hB : @IsNormIntertwiner G _ D.frame.subgrp hNorm K _ n D.frame.deg
      D.frame.lift D.baseRep (normIntertwiner D) hF.2.2.1 := ⟨hIntB, hNormPow⟩
  refine ⟨extRep hF D.baseRep (normIntertwiner D) hB,
    extRep_comp_subgrp hF D.baseRep (normIntertwiner D) hB,
    extRep_apply_lift hF D.baseRep (normIntertwiner D) hB, ?_⟩
  have hpow_comm := Commute.mul_pow (scalar_gl_comm D.rootScale D.intertwiner) D.frame.deg
  have hnorm_eq : Matrix.GeneralLinearGroup.scalar (Fin n) (D.rootScale ^ D.frame.deg) *
      D.intertwiner ^ D.frame.deg = D.baseRep ⟨D.frame.lift ^ D.frame.deg, hF.2.2.1⟩ := by
    rw [map_pow, ← hpow_comm]
    exact hNormPow
  have hApow : D.intertwiner ^ D.frame.deg =
      scaleGL ((D.rootScale ^ D.frame.deg)⁻¹)
        (D.baseRep ⟨D.frame.lift ^ D.frame.deg, hF.2.2.1⟩) := by
    rw [scaleGL, map_inv, ← hnorm_eq]
    group
  simpa [coe_scaleGL, Units.val_pow_eq_pow_val] using congrArg Units.val hApow

/-! ### 3. Character Twist Orbit and Unramified Split-Frobenius Trace Rigidity -/

/-- Character twist `(χ ⊗ R)(g) = χ(g) • R(g)` of `R : G →* GL_n(K)` by `χ : G →* Kˣ`. -/
def twistRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ} (χ : G →* Kˣ)
    (R : G →* Matrix.GeneralLinearGroup (Fin n) K) : G →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun g := scaleGL (χ g) (R g)
  map_one' := by simp [scaleGL]
  map_mul' g₁ g₂ := by
    simp only [scaleGL, map_mul, mul_assoc]
    rw [← mul_assoc (R g₁), ← scalar_gl_comm (χ g₂) (R g₁), mul_assoc]
/-- Underlying matrix of `twistRep χ R g` equals `(χ g : K) • (R g).1`. -/
@[scoped simp] theorem coe_twistRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (χ : G →* Kˣ) (R : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    (twistRep χ R g).1 = (χ g : K) • (R g).1 := coe_scaleGL (χ g) (R g)
/-- Matrix trace of `twistRep χ R g` scales by `(χ g : K)`. -/
@[scoped simp] theorem trace_twistRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (χ : G →* Kˣ) (R : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    ((twistRep χ R g).1).trace = (χ g : K) * ((R g).1).trace := by
  rw [coe_twistRep, Matrix.trace_smul, smul_eq_mul]
/-- Determinant of `twistRep χ R g` scales by `χ(g) ^ n`. -/
theorem det_twistRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ} (χ : G →* Kˣ)
    (R : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    Matrix.GeneralLinearGroup.det (twistRep χ R g) =
      χ g ^ n * Matrix.GeneralLinearGroup.det (R g) := by
  apply Units.ext
  change ((twistRep χ R g).1).det = ((χ g : K) ^ n) * ((R g).1).det
  rw [coe_twistRep, Matrix.det_smul, Fintype.card_fin]
/-- Cyclic coset character `cosetChar : G →* Kˣ` sending `g₀ ^ r * h` to `u ^ r` (`u ^ q = 1`). -/
noncomputable def cosetChar {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    {K : Type*} [Field K] (u : Kˣ) (hu : u ^ F.deg = 1) : G →* Kˣ where
  toFun g := u ^ (cosetExp F hF g : ℕ)
  map_one' := by rw [(cosetExp_zero_iff hF 1).mpr F.subgrp.one_mem, pow_zero]
  map_mul' g₁ g₂ := by
    have hpow_mod : ∀ k : ℕ, ∀ h : F.subgrp,
        u ^ (cosetExp F hF (F.lift ^ k * (h : G)) : ℕ) = u ^ k := fun k h => by
      have hdiv : k % F.deg + F.deg * (k / F.deg) = k :=
        (add_comm _ _).trans (Nat.div_add_mod k F.deg)
      have hg : F.lift ^ k * (h : G) = F.lift ^ ((⟨k % F.deg, Nat.mod_lt k hF.1.pos⟩ : Fin F.deg) :
          ℕ) * ((⟨F.lift ^ F.deg, hF.2.2.1⟩ ^ (k / F.deg) * h : F.subgrp) : G) := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul, mul_assoc]
        rfl
      rw [← (coset_decomp_uniq hF hg).1]
      calc u ^ (k % F.deg) = u ^ (k % F.deg) * (u ^ F.deg) ^ (k / F.deg) := by simp [hu]
        _ = u ^ k := by rw [← pow_mul, ← pow_add, hdiv]
    let r₁ : ℕ := cosetExp F hF g₁
    let r₂ : ℕ := cosetExp F hF g₂
    let h₁ : F.subgrp := cosetElem F hF g₁
    let h₂ : F.subgrp := cosetElem F hF g₂
    let h₁' : F.subgrp := @conjSub G _ F.subgrp hF.2.1 ((F.lift ^ r₂)⁻¹) h₁
    have hg_prod : g₁ * g₂ = F.lift ^ (r₁ + r₂) * ((h₁' * h₂ : F.subgrp) : G) := by
      conv_lhs => rw [← coset_decomp_eq F hF g₁, ← coset_decomp_eq F hF g₂]
      change (F.lift ^ r₁ * (h₁ : G)) * (F.lift ^ r₂ * (h₂ : G)) =
        F.lift ^ (r₁ + r₂) * (((F.lift ^ r₂)⁻¹ * (h₁ : G) * ((F.lift ^ r₂)⁻¹)⁻¹) * (h₂ : G))
      rw [pow_add]
      group
    rw [hg_prod, hpow_mod (r₁ + r₂) (h₁' * h₂), pow_add]
/-- Every element `h : F.subgrp` lies in the kernel of `cosetChar`. -/
@[scoped simp] theorem cosetChar_mem {G : Type*} [Group G] (F : CyclicFrame G)
    (hF : IsPrimeFrame F) {K : Type*} [Field K] (u : Kˣ) (hu : u ^ F.deg = 1) (h : F.subgrp) :
    cosetChar F hF u hu (h : G) = 1 := by
  change u ^ (cosetExp F hF (h : G) : ℕ) = 1
  rw [(cosetExp_zero_iff hF (h : G)).mpr h.2, pow_zero]
/-- Evaluation of `cosetChar` on the coset lift `F.lift` equals `u`. -/
@[scoped simp] theorem cosetChar_lift {G : Type*} [Group G] (F : CyclicFrame G)
    (hF : IsPrimeFrame F) {K : Type*} [Field K] (u : Kˣ) (hu : u ^ F.deg = 1) :
    cosetChar F hF u hu F.lift = u := by
  have hdec : F.lift = F.lift ^ ((⟨1, hF.1.one_lt⟩ : Fin F.deg) : ℕ) * ((1 : F.subgrp) : G) := by
    simp
  change u ^ (cosetExp F hF F.lift : ℕ) = u
  rw [← (coset_decomp_uniq hF hdec).1]
  exact pow_one u
/-- Twist of `R₁ : G →* GL_n(K)` by `ψ : MulChar A K` along a unit homomorphism `π : G →* Aˣ`. -/
def mulCharTwist {G A K : Type*} [Group G] [CommRing A] [Field K] {n : ℕ} (ψ : MulChar A K)
    (π : G →* Aˣ) (R₁ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    G →* Matrix.GeneralLinearGroup (Fin n) K :=
  twistRep (ψ.toUnitHom.comp π) R₁
/-- Trace scaling and subgroup restriction of `mulCharTwist ψ π R₁`. -/
theorem mulCharTwist_trace {G A K : Type*} [Group G] [CommRing A] [Field K] {n : ℕ}
    (ψ : MulChar A K) (π : G →* Aˣ) (R₁ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    {H : Subgroup G} (hker : H ≤ π.ker) (g : G) :
    ((mulCharTwist ψ π R₁ g).1).trace = ψ (π g : A) * ((R₁ g).1).trace ∧
      (mulCharTwist ψ π R₁).comp H.subtype = R₁.comp H.subtype := by
  refine ⟨?_, MonoidHom.ext fun h => gl_ext_val ?_⟩
  · rw [mulCharTwist, trace_twistRep]
    rfl
  · have hπ1 : π (h : G) = 1 := hker h.2
    simp [mulCharTwist, coe_twistRep, hπ1]
/-- Any two extensions `R₁, R₂` (`1 ≤ n`) restricting to the same scalar-centralizer irreducible
representation on `H ◁ G` differ by a unique character `χ : G →* Kˣ`, with `χ|_H = 1`. -/
theorem twist_char_uniq {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {K : Type*} [Field K]
    {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hirr : IsScalarIrred (R₁.comp H.subtype)) (hres : R₂.comp H.subtype = R₁.comp H.subtype) :
    ∃! χ : G →* Kˣ, R₂ = twistRep χ R₁ ∧ ∀ h : H, χ (h : G) = 1 := by
  have hEqH : ∀ h : H, R₂ (h : G) = R₁ (h : G) := fun h => DFunLike.congr_fun hres h
  have hex : ∀ g : G, ∃! c : Kˣ,
      R₂ g * (R₁ g)⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin n) c := fun g => by
    apply unit_of_comm_irred hn hirr (R₂ g * (R₁ g)⁻¹)
    intro h
    let h' : H := conjSub H g⁻¹ h
    have hgh : (h : G) * g = g * (h' : G) := by
      change (h : G) * g = g * (g⁻¹ * (h : G) * (g⁻¹)⁻¹)
      group
    have hR₁_conj : (R₁ g)⁻¹ * R₁ (h : G) = R₁ (h' : G) * (R₁ g)⁻¹ := by
      calc (R₁ g)⁻¹ * R₁ (h : G) = (R₁ g)⁻¹ * R₁ ((h : G) * g) * (R₁ g)⁻¹ := by
            rw [map_mul]
            group
        _ = R₁ (h' : G) * (R₁ g)⁻¹ := by
            rw [hgh, map_mul]
            group
    calc (R₂ g * (R₁ g)⁻¹) * (R₁.comp H.subtype) h = R₂ (g * (h' : G)) * (R₁ g)⁻¹ := by
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, mul_assoc, hR₁_conj, ← hEqH h']
          rw [map_mul, mul_assoc]
      _ = (R₁.comp H.subtype) h * (R₂ g * (R₁ g)⁻¹) := by
          rw [← hgh, map_mul, hEqH h]
          simp [mul_assoc]
  let χ_fn : G → Kˣ := fun g => (hex g).choose
  have hχ_spec : ∀ g : G, R₂ g = scaleGL (χ_fn g) (R₁ g) := fun g => by
    rw [scaleGL, ← (hex g).choose_spec.1]
    group
  let χ : G →* Kˣ := {
    toFun := χ_fn
    map_one' := ((hex 1).choose_spec.2 1 (by simp)).symm
    map_mul' := fun g₁ g₂ => ((hex (g₁ * g₂)).choose_spec.2 (χ_fn g₁ * χ_fn g₂) (by
      dsimp only
      rw [map_mul, map_mul, hχ_spec g₁, hχ_spec g₂, scaleGL, scaleGL, map_mul]
      calc
        (Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₁) * R₁ g₁) *
            (Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₂) * R₁ g₂) *
            (R₁ g₁ * R₁ g₂)⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₁) *
            (R₁ g₁ * Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₂)) *
            (R₁ g₂ * (R₁ g₂)⁻¹ * (R₁ g₁)⁻¹) := by group
        _ = Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₁) *
            Matrix.GeneralLinearGroup.scalar (Fin n) (χ_fn g₂) := by
          rw [← scalar_gl_comm (χ_fn g₂) (R₁ g₁)]
          group)).symm }
  have hR₂ : R₂ = twistRep χ R₁ := MonoidHom.ext fun g => hχ_spec g
  have htriv : ∀ h : H, χ (h : G) = 1 := fun h =>
    ((hex (h : G)).choose_spec.2 1 (by
      dsimp only
      rw [hEqH h, mul_inv_cancel, map_one])).symm
  refine ⟨χ, ⟨hR₂, htriv⟩, fun χ' hχ' => MonoidHom.ext fun g => ?_⟩
  have heq_g : twistRep χ' R₁ g = twistRep χ R₁ g := by rw [← hχ'.1, ← hR₂]
  exact scalar_gl_inj hn (mul_right_cancel heq_g)
/-- The `i`-th cyclic character-twist extension `(ζ ^ i)-coset ⊗ R₁` over `IsPrimitiveRoot ζ q`. -/
noncomputable def orbitRep {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (R₁ : G →* Matrix.GeneralLinearGroup (Fin n) K) (ζ : Kˣ)
    (hζ : IsPrimitiveRoot ζ F.deg) (i : Fin F.deg) : G →* Matrix.GeneralLinearGroup (Fin n) K :=
  twistRep (cosetChar F hF (ζ ^ (i : ℕ))
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])) R₁
/-- Injectivity of `orbitRep`: the `q` twists over `IsPrimitiveRoot ζ q` are distinct. -/
theorem orbitRep_inj {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (R₁ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ F.deg) : Function.Injective (orbitRep F hF R₁ ζ hζ) := by
  intro i j hij
  have hmul : Matrix.GeneralLinearGroup.scalar (Fin n) (ζ ^ (i : ℕ)) * R₁ F.lift =
      Matrix.GeneralLinearGroup.scalar (Fin n) (ζ ^ (j : ℕ)) * R₁ F.lift := by
    simpa [orbitRep, twistRep, scaleGL, cosetChar_lift] using DFunLike.congr_fun hij F.lift
  exact pow_inj_fin_of_orderOf hζ.eq_orderOf.symm (scalar_gl_inj hn (mul_right_cancel hmul))
/-- Exhaustiveness of `orbitRep`: every extension `R₂` agreeing with `R₁` on `F.subgrp` equals
`orbitRep F hF R₁ ζ hζ i` for a unique `i : Fin F.deg`. -/
theorem orbitRep_exhaust {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hirr : IsScalarIrred (R₁.comp F.subgrp.subtype))
    (hres : R₂.comp F.subgrp.subtype = R₁.comp F.subgrp.subtype) (ζ : Kˣ)
    (hζ : IsPrimitiveRoot ζ F.deg) : ∃! i : Fin F.deg, R₂ = orbitRep F hF R₁ ζ hζ i := by
  have hNorm : F.subgrp.Normal := hF.2.1
  obtain ⟨χ, ⟨hR₂, htriv⟩, _⟩ := @twist_char_uniq G _ F.subgrp hNorm K _ n hn R₁ R₂ hirr hres
  have hχ_pow : (χ F.lift) ^ F.deg = 1 := map_pow χ F.lift F.deg ▸ htriv ⟨_, hF.2.2.1⟩
  have hne0 : NeZero F.deg := ⟨hF.1.ne_zero⟩
  obtain ⟨i, hi_lt, hi_pow⟩ :=
    hζ.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity F.deg (χ F.lift)).mpr hχ_pow)
  have hχ_eq : χ = cosetChar F hF (ζ ^ i)
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) := MonoidHom.ext fun g => by
    change χ g = (ζ ^ i) ^ (cosetExp F hF g : ℕ)
    conv_lhs => rw [← coset_decomp_eq F hF g]
    rw [map_mul, map_pow, htriv (cosetElem F hF g), mul_one, hi_pow]
  refine ⟨⟨i, hi_lt⟩, ?_, fun j hj => orbitRep_inj F hF hn R₁ ζ hζ ?_⟩
  · rw [hR₂, hχ_eq]
    rfl
  · rw [← hj, hR₂, hχ_eq]
    rfl
/-- Automorphic Frobenius-trace uniqueness: equal traces across `S : Set G` containing at least one
non-split element `g ∉ F.subgrp` with `(R₁ g).1.trace ≠ 0` force `R₁ = R₂` on all of `G`. -/
theorem frob_trace_pin {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hirr : IsScalarIrred (R₁.comp F.subgrp.subtype))
    (hres : R₂.comp F.subgrp.subtype = R₁.comp F.subgrp.subtype)
    {S : Set G} (htr : ∀ g ∈ S, ((R₁ g).1).trace = ((R₂ g).1).trace)
    (hpin : ∃ g ∈ S, g ∉ F.subgrp ∧ ((R₁ g).1).trace ≠ 0) : R₁ = R₂ := by
  obtain ⟨χ, ⟨hR₂, htriv⟩, _⟩ := @twist_char_uniq G _ F.subgrp hF.2.1 K _ n hn R₁ R₂ hirr hres
  obtain ⟨g, hgS, hg_not, hg_tr⟩ := hpin
  have htr_eq : ((R₁ g).1).trace = (χ g : K) * ((R₁ g).1).trace := by
    simpa [hR₂, trace_twistRep] using htr g hgS
  have hχg : χ g = 1 := Units.ext <| mul_right_cancel₀ hg_tr <| by
    rw [Units.val_one, one_mul]
    exact htr_eq.symm
  obtain ⟨_, _, hcop⟩ := nonMem_coprime_exp hF hg_not
  let k : ℕ := cosetExp F hF g
  have hχ_pow_k : (χ F.lift) ^ k = 1 := by
    have hmul : χ (F.lift ^ k * (cosetElem F hF g : G)) = 1 := (coset_decomp_eq F hF g).symm ▸ hχg
    rwa [map_mul, map_pow, htriv (cosetElem F hF g), mul_one] at hmul
  have hχ_pow_q : (χ F.lift) ^ F.deg = 1 := map_pow χ F.lift F.deg ▸ htriv ⟨_, hF.2.2.1⟩
  have hχ_lift : χ F.lift = 1 := Subgroup.mem_bot.mp
    (bezout_mem_subgrp hcop (Subgroup.mem_bot.mpr hχ_pow_k) (Subgroup.mem_bot.mpr hχ_pow_q))
  have hχ_one : χ = 1 := MonoidHom.ext fun x => by
    change χ x = 1
    rw [← coset_decomp_eq F hF x, map_mul, map_pow, hχ_lift, one_pow, htriv _, mul_one]
  rw [hR₂, hχ_one]
  exact (MonoidHom.ext fun x => by simp [twistRep, scaleGL]).symm
/-- Explicit coset-exponent form of Frobenius-trace pinning at `g = g₀ ^ k * h` (`1 ≤ k < q`). -/
theorem frob_coset_pin {G : Type*} [Group G] {F : CyclicFrame G} (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hirr : IsScalarIrred (R₁.comp F.subgrp.subtype))
    (hres : R₂.comp F.subgrp.subtype = R₁.comp F.subgrp.subtype)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < F.deg) (h : F.subgrp)
    (htr : ((R₁ (F.lift ^ k * (h : G))).1).trace = ((R₂ (F.lift ^ k * (h : G))).1).trace)
    (hnz : ((R₁ (F.lift ^ k * (h : G))).1).trace ≠ 0) : R₁ = R₂ := by
  let g : G := F.lift ^ k * (h : G)
  have hg_not : g ∉ F.subgrp := fun hg_mem =>
    (lift_notMem_subgrp hF).2 k hk1 hklt
      (by simpa [g, mul_assoc] using F.subgrp.mul_mem hg_mem (F.subgrp.inv_mem h.2))
  exact frob_trace_pin hF hn hirr hres (S := {g})
    (fun x hx => (Set.mem_singleton_iff.mp hx) ▸ htr) ⟨g, rfl, hg_not, hnz⟩

/-! ### 4. Sharpness and Obstruction Counterexamples -/

/-- Split-place trace ambiguity: over `IsPrimitiveRoot ζ q` (`1 ≤ n`), `orbitRep ... 0` and
`orbitRep ... ⟨1, ...⟩` are distinct, yet all `q` twists share identical traces on `F.subgrp`. -/
theorem split_trace_ambig {G : Type*} [Group G] (F : CyclicFrame G) (hF : IsPrimeFrame F)
    {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (R₁ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ F.deg) :
    orbitRep F hF R₁ ζ hζ ⟨0, hF.1.pos⟩ ≠ orbitRep F hF R₁ ζ hζ ⟨1, hF.1.one_lt⟩ ∧
      ∀ i : Fin F.deg, ∀ g ∈ F.subgrp,
        ((orbitRep F hF R₁ ζ hζ i g).1).trace = ((R₁ g).1).trace := by
  refine ⟨fun heq => absurd (Fin.mk.inj (orbitRep_inj F hF hn R₁ ζ hζ heq)) (by omega),
    fun i g hg => ?_⟩
  have hchar := cosetChar_mem F hF (ζ ^ (i : ℕ))
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) ⟨g, hg⟩
  change ((twistRep _ R₁ g).1).trace = ((R₁ g).1).trace
  rw [trace_twistRep]
  change ((cosetChar F hF (ζ ^ (i : ℕ)) _ (⟨g, hg⟩ : F.subgrp) : Kˣ) : K) *
    ((R₁ g).1).trace = ((R₁ g).1).trace
  rw [hchar, Units.val_one, one_mul]
private theorem mat2_eq_iff {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R} :
    M = N ↔ (M 0 0 = N 0 0 ∧ M 0 1 = N 0 1) ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  refine ⟨fun h => by simp [h], fun h => Matrix.ext fun i j => ?_⟩
  fin_cases i
  · fin_cases j
    exacts [h.1.1, h.1.2]
  · fin_cases j
    exacts [h.2.1, h.2.2]
private theorem mat3_eq_iff {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R} :
    M = N ↔ (M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 0 2 = N 0 2) ∧
      (M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 ∧ M 1 2 = N 1 2) ∧
      M 2 0 = N 2 0 ∧ M 2 1 = N 2 1 ∧ M 2 2 = N 2 2 := by
  refine ⟨fun h => by simp [h], fun h => Matrix.ext fun i j => ?_⟩
  fin_cases i
  · fin_cases j
    exacts [h.1.1, h.1.2.1, h.1.2.2]
  · fin_cases j
    exacts [h.2.1.1, h.2.1.2.1, h.2.1.2.2]
  · fin_cases j
    exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
private def cosetTwoSubgrp {M : Type*} [Group M] (H₀ : Subgroup M) (g₀ : M)
    (hinv : ∀ h ∈ H₀, g₀⁻¹ * h * g₀ ∈ H₀) (hsq : g₀ ^ 2 ∈ H₀) : Subgroup M where
  carrier := { x : M | x ∈ H₀ ∨ g₀⁻¹ * x ∈ H₀ }
  one_mem' := Or.inl H₀.one_mem
  mul_mem' {x y} hx hy := by
    rcases hx with hx0 | hx1
    · rcases hy with hy0 | hy1
      · exact Or.inl (H₀.mul_mem hx0 hy0)
      · exact Or.inr ((show g₀⁻¹ * (x * y) = (g₀⁻¹ * x * g₀) * (g₀⁻¹ * y) by group) ▸
          H₀.mul_mem (hinv x hx0) hy1)
    · rcases hy with hy0 | hy1
      · exact Or.inr ((show g₀⁻¹ * (x * y) = (g₀⁻¹ * x) * y by group) ▸ H₀.mul_mem hx1 hy0)
      · have heq : x * y = g₀ ^ 2 * (g₀⁻¹ * (g₀⁻¹ * x) * g₀) * (g₀⁻¹ * y) := by
          rw [sq]
          group
        exact Or.inl (heq ▸ H₀.mul_mem (H₀.mul_mem hsq (hinv (g₀⁻¹ * x) hx1)) hy1)
  inv_mem' {x} hx := by
    rcases hx with hx0 | hx1
    · exact Or.inl (H₀.inv_mem hx0)
    · have heq : g₀⁻¹ * x⁻¹ = (g₀⁻¹ * (g₀⁻¹ * x)⁻¹ * g₀) * (g₀ ^ 2)⁻¹ := by
        rw [sq]
        group
      exact Or.inr (heq ▸ H₀.mul_mem (hinv (g₀⁻¹ * x)⁻¹ (H₀.inv_mem hx1)) (H₀.inv_mem hsq))
private theorem closure_indexTwo_prime {M : Type*} [Group M] {G H₀ : Subgroup M} {g₀ : M}
    (hfwd : ∀ h ∈ H₀, g₀ * h * g₀⁻¹ ∈ H₀) (hinv : ∀ h ∈ H₀, g₀⁻¹ * h * g₀ ∈ H₀)
    (hsq : g₀ ^ 2 ∈ H₀) (hle : G ≤ cosetTwoSubgrp H₀ g₀ hinv hsq) (hnot : g₀ ∉ H₀)
    (hg₀ : g₀ ∈ G) :
    IsPrimeFrame ({ deg := 2, subgrp := H₀.comap G.subtype, lift := ⟨g₀, hg₀⟩ } :
      CyclicFrame G) := by
  have hN : (H₀.comap G.subtype).Normal := ⟨fun n hn g => by
    change (g : M) * (n : M) * (g : M)⁻¹ ∈ H₀
    rcases hle g.2 with hg0 | hg1
    · exact H₀.mul_mem (H₀.mul_mem hg0 hn) (H₀.inv_mem hg0)
    · have heq : (g : M) * (n : M) * (g : M)⁻¹ =
          g₀ * ((g₀⁻¹ * (g : M)) * (n : M) * (g₀⁻¹ * (g : M))⁻¹) * g₀⁻¹ := by group
      exact heq ▸ hfwd _ (H₀.mul_mem (H₀.mul_mem hg1 hn) (H₀.inv_mem hg1))⟩
  refine primeFrame_of_cov Nat.prime_two hN hnot hsq fun g => ?_
  rcases hle g.2 with hg0 | hg1
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    rw [pow_zero, inv_one, one_mul]
    exact hg0
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    rw [pow_one]
    exact hg1
/-- Quarter-turn rotation matrix `J = [[0, -1], [1, 0]] ∈ GL_2(ℚ)` of order `4`. -/
def dihRotMat : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℚ), -1], ![1, 0]])
    (by norm_num [Matrix.det_fin_two, Matrix.of_apply])
/-- Reflection matrix `S = [[1, 0], [0, -1]] ∈ GL_2(ℚ)` of order `2` and determinant `-1`. -/
def dihRefMat : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(1 : ℚ), 0], ![0, -1]])
    (by norm_num [Matrix.det_fin_two, Matrix.of_apply])
private theorem dihRotMat_val : dihRotMat.1 = Matrix.of ![![(0 : ℚ), -1], ![1, 0]] := rfl
private theorem dihRefMat_val : dihRefMat.1 = Matrix.of ![![(1 : ℚ), 0], ![0, -1]] := rfl
/-- Dihedral subgroup `D_8 ≤ GL_2(ℚ)` generated by `dihRotMat` and `dihRefMat`. -/
def dihGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
  Subgroup.closure {dihRotMat, dihRefMat}
/-- Index-`2` cyclic frame on `dihGroup` over the cyclic rotation subgroup `C_4 = ⟨dihRotMat⟩`. -/
def dihFrame : CyclicFrame dihGroup :=
  { deg := 2, subgrp := (Subgroup.zpowers dihRotMat).comap dihGroup.subtype,
    lift := ⟨dihRefMat, Subgroup.subset_closure (by simp)⟩ }
/-- Untwisted `GL_2(ℚ)` representation of `dihGroup` given by ambient matrix inclusion. -/
def dihRepPos : dihGroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ := dihGroup.subtype
/-- Determinant-sign-twisted `GL_2(ℚ)` representation `g ↦ det(g) • g` of `dihGroup`. -/
def dihRepNeg : dihGroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  twistRep (Matrix.GeneralLinearGroup.det.comp dihGroup.subtype) dihRepPos
private theorem dih_rot_props {x : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (hx : x ∈ Subgroup.zpowers dihRotMat) :
    x.1 0 0 = x.1 1 1 ∧ (Matrix.GeneralLinearGroup.det x : ℚ) = 1 := by
  have hpow4 : dihRotMat ^ 4 = 1 := by
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [dihRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨r, hr⟩ := zpow_eq_pow_fin (by norm_num : 0 < 4) hpow4 m
  rw [hr]
  have hdetJ : (Matrix.GeneralLinearGroup.det dihRotMat : ℚ) = 1 := by
    change dihRotMat.1.det = 1
    norm_num [dihRotMat_val, Matrix.det_fin_two]
  refine ⟨?_, by rw [map_pow, Units.val_pow_eq_pow_val, hdetJ, one_pow]⟩
  fin_cases r
  · simp
  · dsimp
    norm_num [pow_one, dihRotMat_val]
  · dsimp
    rw [pow_succ, pow_one]
    change (dihRotMat.1 * dihRotMat.1) 0 0 = (dihRotMat.1 * dihRotMat.1) 1 1
    norm_num [dihRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp
    rw [pow_succ, pow_succ, pow_one]
    change (dihRotMat.1 * dihRotMat.1 * dihRotMat.1) 0 0 =
      (dihRotMat.1 * dihRotMat.1 * dihRotMat.1) 1 1
    norm_num [dihRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]
/-- Vanishing-trace dihedral obstruction: `dihFrame` is a valid prime-index (`q = 2`) frame, and
`dihRepPos` and `dihRepNeg` agree on `dihFrame.subgrp` and have identical traces on all of
`dihGroup`, yet `dihRepPos ≠ dihRepNeg`. -/
theorem dih_zero_trace_obs :
    IsPrimeFrame dihFrame ∧
      dihRepNeg.comp dihFrame.subgrp.subtype = dihRepPos.comp dihFrame.subgrp.subtype ∧
      (∀ g : dihGroup, ((dihRepPos g).1).trace = ((dihRepNeg g).1).trace) ∧
      dihRepPos ≠ dihRepNeg := by
  have href_sq : dihRefMat ^ 2 = 1 := by
    rw [sq]
    exact gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [dihRefMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  have href_inv : dihRefMat⁻¹ = dihRefMat := inv_eq_of_mul_eq_one_right (sq dihRefMat ▸ href_sq)
  have hconj : dihRefMat * dihRotMat * dihRefMat⁻¹ = dihRotMat⁻¹ := by
    rw [href_inv]
    exact eq_inv_of_mul_eq_one_left (gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [dihRefMat_val, dihRotMat_val, Matrix.mul_apply, Fin.sum_univ_two])))
  have hfwd : ∀ h ∈ Subgroup.zpowers dihRotMat,
      dihRefMat * h * dihRefMat⁻¹ ∈ Subgroup.zpowers dihRotMat := fun h hh => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have hφ : dihRefMat * dihRotMat ^ m * dihRefMat⁻¹ = (MulAut.conj dihRefMat dihRotMat) ^ m := by
      simp [MulAut.conj_apply]
    rw [hφ, show MulAut.conj dihRefMat dihRotMat = dihRotMat⁻¹ from hconj, inv_zpow, ← zpow_neg]
    exact Subgroup.zpow_mem_zpowers dihRotMat (-m)
  have hinv : ∀ h ∈ Subgroup.zpowers dihRotMat,
      dihRefMat⁻¹ * h * dihRefMat ∈ Subgroup.zpowers dihRotMat := fun h hh => by
    simpa [href_inv] using hfwd h hh
  have hsq_mem : dihRefMat ^ 2 ∈ Subgroup.zpowers dihRotMat :=
    href_sq.symm ▸ (Subgroup.zpowers dihRotMat).one_mem
  have hle : dihGroup ≤ cosetTwoSubgrp (Subgroup.zpowers dihRotMat) dihRefMat hinv hsq_mem := by
    rw [dihGroup, Subgroup.closure_le]
    rintro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact Or.inl (Subgroup.mem_zpowers dihRotMat)
    · rw [Set.mem_singleton_iff.mp hx1]
      exact Or.inr ((inv_mul_cancel dihRefMat).symm ▸ (Subgroup.zpowers dihRotMat).one_mem)
  have hdet_ref : (Matrix.GeneralLinearGroup.det dihRefMat : ℚ) = -1 := by
    change dihRefMat.1.det = -1
    norm_num [dihRefMat_val, Matrix.det_fin_two]
  have href_not : dihRefMat ∉ Subgroup.zpowers dihRotMat := fun hmem => by
    have h1 := (dih_rot_props hmem).2
    linarith
  refine ⟨closure_indexTwo_prime hfwd hinv hsq_mem hle href_not
    (Subgroup.subset_closure (by simp)), MonoidHom.ext fun h => gl_ext_val ?_, fun g => ?_, ?_⟩
  · have hdet1 : (Matrix.GeneralLinearGroup.det h.1.1 : ℚ) = 1 := (dih_rot_props h.2).2
    simp only [MonoidHom.comp_apply, dihRepNeg, dihRepPos, coe_twistRep]
    change (Matrix.GeneralLinearGroup.det h.1.1 : ℚ) • (dihRepPos h.1).1 = (dihRepPos h.1).1
    rw [hdet1, one_smul]
  · rcases hle g.2 with hg0 | hg1
    · have hdet1 : (Matrix.GeneralLinearGroup.det g.1 : ℚ) = 1 := (dih_rot_props hg0).2
      rw [dihRepNeg, trace_twistRep]
      change ((dihRepPos g).1).trace =
        (Matrix.GeneralLinearGroup.det g.1 : ℚ) * ((dihRepPos g).1).trace
      rw [hdet1, one_mul]
    · have hdiag := (dih_rot_props hg1).1
      let y : Matrix.GeneralLinearGroup (Fin 2) ℚ := dihRefMat⁻¹ * g.1
      have htr0 : ((dihRepPos g).1).trace = 0 := by
        change g.1.1.trace = 0
        rw [show g.1 = dihRefMat * y by simp [y]]
        change (dihRefMat.1 * y.1).trace = 0
        rw [dihRefMat_val, Matrix.trace_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hy : y.1 0 0 = y.1 1 1 := hdiag
        linarith
      rw [dihRepNeg, trace_twistRep, htr0, mul_zero]
  · intro heq
    have heval := congrArg (fun U : Matrix.GeneralLinearGroup (Fin 2) ℚ => U.1 0 0)
      (DFunLike.congr_fun heq dihFrame.lift)
    simp only [dihRepPos, dihRepNeg, coe_twistRep, MonoidHom.comp_apply, dihFrame] at heval
    change dihRefMat.1 0 0 = ((Matrix.GeneralLinearGroup.det dihRefMat : ℚ) • dihRefMat.1) 0 0
      at heval
    norm_num [hdet_ref, dihRefMat_val] at heval
/-- Diagonal sign character homomorphism `ℤˣ →* GL_2(ℚ)` sending `-1` to `diag(1, -1)`. -/
def redDiagHom : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun x := if x = 1 then 1 else dihRefMat
  map_one' := by simp
  map_mul' x y := by
    have hne : (-1 : ℤˣ) ≠ 1 := fun h => by
      have hv := congrArg Units.val h
      norm_num at hv
    have hsq : dihRefMat * dihRefMat = 1 := gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [dihRefMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
    rcases Int.units_eq_one_or x with rfl | rfl
    · simp
    · rcases Int.units_eq_one_or y with rfl | rfl
      · simp
      · rw [show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from Units.ext (by norm_num)]
        simp [hne, hsq]
/-- Reducible diagonal base representation on `ker(fst) ≤ ℤˣ × ℤˣ` sending `(1, y)` to
`diag(1, y)`. -/
def redBaseRep : (MonoidHom.fst ℤˣ ℤˣ).ker →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  redDiagHom.comp ((MonoidHom.snd ℤˣ ℤˣ).comp (MonoidHom.fst ℤˣ ℤˣ).ker.subtype)
/-- First extension of `redBaseRep` trivial on the first factor `(x, 1) ↦ I_2`. -/
def redExtOne : ℤˣ × ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  redDiagHom.comp (MonoidHom.snd ℤˣ ℤˣ)
/-- Second extension of `redBaseRep` acting via `diag(1, -1)` on the first factor as well. -/
def redExtFlip : ℤˣ × ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  redDiagHom.comp (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)
/-- Reducible-base counterexample: when `IsScalarIrred` fails (`redBaseRep`), `redExtOne` and
`redExtFlip` agree on `ker(fst)` without differing by any scalar character twist `χ`. -/
theorem red_ext_non_twist :
    redExtOne.comp (MonoidHom.fst ℤˣ ℤˣ).ker.subtype = redBaseRep ∧
      redExtFlip.comp (MonoidHom.fst ℤˣ ℤˣ).ker.subtype = redBaseRep ∧
      ¬ IsScalarIrred redBaseRep ∧
      ¬ ∃ χ : ℤˣ × ℤˣ →* ℚˣ, redExtFlip = twistRep χ redExtOne := by
  let H := (MonoidHom.fst ℤˣ ℤˣ).ker
  refine ⟨MonoidHom.ext fun _ => rfl, MonoidHom.ext fun h => ?_, fun hirr => ?_, ?_⟩
  · simp [redExtFlip, redBaseRep, show h.1.1 = 1 from h.2]
  · have hcomm : ∀ h : H, dihRefMat.1 * (redBaseRep h).1 = (redBaseRep h).1 * dihRefMat.1 := by
      intro h
      by_cases hy : h.1.2 = 1
      · simp [redBaseRep, redDiagHom, hy]
      · simp [redBaseRep, redDiagHom, hy]
    obtain ⟨c, hc⟩ := hirr dihRefMat.1 hcomm
    have h00 : (1 : ℚ) = c := by simpa [dihRefMat_val] using congrFun (congrFun hc 0) 0
    have h11 : (-1 : ℚ) = c := by simpa [dihRefMat_val] using congrFun (congrFun hc 1) 1
    linarith
  · rintro ⟨χ, hχ⟩
    let g₀ : ℤˣ × ℤˣ := (-1, 1)
    have hne : (-1 : ℤˣ) ≠ 1 := fun h => by
      have hv := congrArg Units.val h
      norm_num at hv
    have heval : dihRefMat.1 = (χ g₀ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      simpa [redExtFlip, redExtOne, coe_twistRep, g₀, redDiagHom, hne] using
        congrArg Units.val (DFunLike.congr_fun hχ g₀)
    have h00 : (1 : ℚ) = (χ g₀ : ℚ) := by simpa [dihRefMat_val] using congrFun (congrFun heval 0) 0
    have h11 : (-1 : ℚ) = (χ g₀ : ℚ) := by simpa [dihRefMat_val] using congrFun (congrFun heval 1) 1
    linarith

/-! ### 5. Concrete Non-Abelian Ground Producers at `(q = 2, n = 2)` and `(q = 3, n = 3)` -/

/-- Order-`3` rotation matrix `R₃ = [[0, -1], [1, -1]] ∈ GL_2(ℚ)` in the root lattice `A_2`. -/
def hexRotMat : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℚ), -1], ![1, -1]])
    (by norm_num [Matrix.det_fin_two, Matrix.of_apply])
/-- Coordinate-swap reflection matrix `T = [[0, 1], [1, 0]] ∈ GL_2(ℚ)` of order `2`. -/
def hexRefMat : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℚ), 1], ![1, 0]])
    (by norm_num [Matrix.det_fin_two, Matrix.of_apply])
/-- Order-`6` coset generator lift `g₀ = [[0, 1], [-1, 1]] ∈ GL_2(ℚ)` with trace `1`. -/
def hexLiftMat : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℚ), 1], ![-1, 1]])
    (by norm_num [Matrix.det_fin_two, Matrix.of_apply])
private theorem hexRotMat_val : hexRotMat.1 = Matrix.of ![![(0 : ℚ), -1], ![1, -1]] := rfl
private theorem hexRefMat_val : hexRefMat.1 = Matrix.of ![![(0 : ℚ), 1], ![1, 0]] := rfl
private theorem hexLiftMat_val : hexLiftMat.1 = Matrix.of ![![(0 : ℚ), 1], ![-1, 1]] := rfl
private theorem hex_mat_relations :
    hexLiftMat ^ 2 = hexRotMat ^ 2 ∧ hexLiftMat * hexRotMat * hexLiftMat⁻¹ = hexRotMat ∧
      hexLiftMat * hexRefMat * hexLiftMat⁻¹ = hexRotMat * hexRefMat * hexRotMat ^ 2 ∧
      hexLiftMat⁻¹ * hexRefMat * hexLiftMat = hexRotMat ^ 2 * hexRefMat * hexRotMat := by
  have hcomm : hexLiftMat * hexRotMat = hexRotMat * hexLiftMat := gl_ext_val (mat2_eq_iff.mpr
    (by norm_num [hexLiftMat_val, hexRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  have hc_ref : hexLiftMat * hexRefMat = (hexRotMat * hexRefMat * hexRotMat ^ 2) * hexLiftMat := by
    rw [sq]
    exact gl_ext_val (mat2_eq_iff.mpr (by
      norm_num [hexLiftMat_val, hexRotMat_val, hexRefMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  have hi_ref : hexRefMat * hexLiftMat = hexLiftMat * (hexRotMat ^ 2 * hexRefMat * hexRotMat) := by
    rw [sq]
    exact gl_ext_val (mat2_eq_iff.mpr (by
      norm_num [hexLiftMat_val, hexRotMat_val, hexRefMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq, sq]
    exact gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [hexLiftMat_val, hexRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  · rw [hcomm]
    group
  · rw [hc_ref]
    group
  · rw [mul_assoc, hi_ref]
    group
private theorem vec2_eq_iff {u v : Fin 2 → ℚ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  refine ⟨fun h => by simp [h], fun h => funext fun i => ?_⟩
  fin_cases i
  exacts [h.1, h.2]
private theorem hex_norm_closure :
    let H₀ := Subgroup.closure ({hexRotMat, hexRefMat} : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))
    (∀ h ∈ H₀, hexLiftMat * h * hexLiftMat⁻¹ ∈ H₀) ∧
      (∀ h ∈ H₀, hexLiftMat⁻¹ * h * hexLiftMat ∈ H₀) ∧
      hexLiftMat ^ 2 ∈ H₀ ∧ hexLiftMat ∉ H₀ := by
  intro H₀
  have hrot_mem : hexRotMat ∈ H₀ := Subgroup.subset_closure (by simp)
  have href_mem : hexRefMat ∈ H₀ := Subgroup.subset_closure (by simp)
  obtain ⟨hsq, hc_rot, hc_ref, hi_ref⟩ := hex_mat_relations
  have hfwd : ∀ h ∈ H₀, hexLiftMat * h * hexLiftMat⁻¹ ∈ H₀ := fun h hh => by
    have hle : H₀ ≤ H₀.comap (MulAut.conj hexLiftMat).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx1
      · change hexLiftMat * hexRotMat * hexLiftMat⁻¹ ∈ H₀
        exact hc_rot.symm ▸ hrot_mem
      · rw [Set.mem_singleton_iff.mp hx1]
        change hexLiftMat * hexRefMat * hexLiftMat⁻¹ ∈ H₀
        rw [hc_ref]
        exact H₀.mul_mem (H₀.mul_mem hrot_mem href_mem) (H₀.pow_mem hrot_mem 2)
    exact hle hh
  have hinv : ∀ h ∈ H₀, hexLiftMat⁻¹ * h * hexLiftMat ∈ H₀ := fun h hh => by
    have hle : H₀ ≤ H₀.comap (MulAut.conj hexLiftMat⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx1
      · change hexLiftMat⁻¹ * hexRotMat * (hexLiftMat⁻¹)⁻¹ ∈ H₀
        have heq : hexLiftMat⁻¹ * hexRotMat * (hexLiftMat⁻¹)⁻¹ = hexRotMat := by
          calc
            hexLiftMat⁻¹ * hexRotMat * (hexLiftMat⁻¹)⁻¹ =
                hexLiftMat⁻¹ * (hexLiftMat * hexRotMat * hexLiftMat⁻¹) * hexLiftMat := by
              rw [hc_rot, inv_inv]
            _ = hexRotMat := by group
        exact heq.symm ▸ hrot_mem
      · rw [Set.mem_singleton_iff.mp hx1]
        change hexLiftMat⁻¹ * hexRefMat * (hexLiftMat⁻¹)⁻¹ ∈ H₀
        rw [inv_inv, hi_ref]
        exact H₀.mul_mem (H₀.mul_mem (H₀.pow_mem hrot_mem 2) href_mem) hrot_mem
    exact hle hh
  refine ⟨hfwd, hinv, hsq.symm ▸ H₀.pow_mem hrot_mem 2, ?_⟩
  have hrot_cube : hexRotMat ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]
    exact gl_ext_val (mat2_eq_iff.mpr
      (by norm_num [hexRotMat_val, Matrix.mul_apply, Fin.sum_univ_two]))
  have hrot_inv_eq : hexRotMat⁻¹ = hexRotMat ^ 2 :=
    inv_eq_of_mul_eq_one_right (pow_succ' hexRotMat 2 ▸ hrot_cube)
  let Δ : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1], ![-1, -1]}
  have hstab_rot : ∀ v ∈ Δ, Matrix.mulVec hexRotMat.1 v ∈ Δ := by
    rintro v (rfl | rfl | hv3)
    · exact Or.inr (Or.inl (vec2_eq_iff.mpr
        (by norm_num [hexRotMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two])))
    · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (vec2_eq_iff.mpr
        (by norm_num [hexRotMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))))
    · rw [Set.mem_singleton_iff.mp hv3]
      exact Or.inl (vec2_eq_iff.mpr
        (by norm_num [hexRotMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
  have hstab_rot_inv : ∀ v ∈ Δ, Matrix.mulVec (hexRotMat⁻¹).1 v ∈ Δ := fun v hv => by
    rw [hrot_inv_eq, sq]
    change Matrix.mulVec (hexRotMat.1 * hexRotMat.1) v ∈ Δ
    rw [← Matrix.mulVec_mulVec]
    exact hstab_rot _ (hstab_rot v hv)
  have href_inv_eq : hexRefMat⁻¹ = hexRefMat := inv_eq_of_mul_eq_one_right (gl_ext_val
    (mat2_eq_iff.mpr (by norm_num [hexRefMat_val, Matrix.mul_apply, Fin.sum_univ_two])))
  have hstab_ref : ∀ v ∈ Δ, Matrix.mulVec hexRefMat.1 v ∈ Δ := by
    rintro v (rfl | rfl | hv3)
    · exact Or.inr (Or.inl (vec2_eq_iff.mpr
        (by norm_num [hexRefMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two])))
    · exact Or.inl (vec2_eq_iff.mpr
        (by norm_num [hexRefMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    · rw [Set.mem_singleton_iff.mp hv3]
      exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (vec2_eq_iff.mpr
        (by norm_num [hexRefMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))))
  let S_Δ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) := {
    carrier := { X | (∀ v ∈ Δ, Matrix.mulVec X.1 v ∈ Δ) ∧ (∀ v ∈ Δ, Matrix.mulVec (X⁻¹).1 v ∈ Δ) }
    one_mem' := by simp
    mul_mem' := fun {X Y} hX hY => ⟨fun v hv => by
      simpa [Matrix.mulVec_mulVec] using hX.1 _ (hY.1 v hv), fun v hv => by
      simpa [mul_inv_rev, Matrix.mulVec_mulVec] using hY.2 _ (hX.2 v hv)⟩
    inv_mem' := fun {X} hX => ⟨hX.2, by simpa using hX.1⟩ }
  have hle_Δ : H₀ ≤ S_Δ := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact ⟨hstab_rot, hstab_rot_inv⟩
    · rw [Set.mem_singleton_iff.mp hx1]
      exact ⟨hstab_ref, href_inv_eq.symm ▸ hstab_ref⟩
  intro hmem
  have himg := (hle_Δ hmem).1 ![1, 0] (Or.inl rfl)
  have hv_val : Matrix.mulVec hexLiftMat.1 ![1, 0] = ![0, -1] := vec2_eq_iff.mpr
    (by norm_num [hexLiftMat_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [hv_val] at himg
  rcases himg with h1 | h2 | h3
  · exact absurd (congrFun h1 0) (by norm_num)
  · exact absurd (congrFun h2 1) (by norm_num)
  · exact absurd (congrFun (Set.mem_singleton_iff.mp h3) 0) (by norm_num)
/-- Concrete non-abelian hexagonal group `hexGroup ≤ GL_2(ℚ)` (`D_{12}`). -/
def hexGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
  Subgroup.closure {hexRotMat, hexRefMat, hexLiftMat}
/-- Closed `0`-binder prime-index (`q = 2`) `CyclicFrame` ground producer on `hexGroup`. -/
def hexFrame : CyclicFrame hexGroup :=
  { deg := 2, subgrp := (Subgroup.closure {hexRotMat, hexRefMat}).comap hexGroup.subtype,
    lift := ⟨hexLiftMat, Subgroup.subset_closure (by simp)⟩ }
/-- Closed `0`-binder `CyclicDescent` ground producer at `(q = 2, n = 2)` over `ℚ` with
unnormalized intertwiner `3 • hexLiftMat` (`μ = 9`) and normalizing root `1 / 3`. -/
def hexDescent : CyclicDescent hexGroup ℚ 2 :=
  { frame := hexFrame, baseRep := hexGroup.subtype.comp hexFrame.subgrp.subtype,
    intertwiner := scaleGL (Units.mk0 (3 : ℚ) (by norm_num)) hexLiftMat,
    rootScale := Units.mk0 (1 / 3 : ℚ) (by norm_num) }
/-- Ground verification of `hexFrame` at `q = 2` with non-trivial coset square `lift ^ 2 ≠ 1`. -/
theorem hexFrame_isPrime :
    IsPrimeFrame hexFrame ∧ hexFrame.deg = 2 ∧ (hexFrame.lift ^ 2 : hexGroup) ≠ 1 := by
  let H₀ := Subgroup.closure ({hexRotMat, hexRefMat} : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))
  obtain ⟨hfwd, hinv, hsq_mem, hnot⟩ := hex_norm_closure
  have hle : hexGroup ≤ cosetTwoSubgrp H₀ hexLiftMat hinv hsq_mem := by
    rw [hexGroup, Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact Or.inl (Subgroup.subset_closure (by simp))
    · rcases Set.mem_insert_iff.mp hx1 with rfl | hx2
      · exact Or.inl (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hx2]
        exact Or.inr ((inv_mul_cancel hexLiftMat).symm ▸ H₀.one_mem)
  refine ⟨closure_indexTwo_prime hfwd hinv hsq_mem hle hnot (Subgroup.subset_closure (by simp)),
    rfl, fun hsq1 => ?_⟩
  rw [sq] at hsq1
  have hmat := congrArg (fun x : hexGroup => x.1.1 0 0) hsq1
  change (hexLiftMat.1 * hexLiftMat.1) 0 0 = 1 at hmat
  norm_num [hexLiftMat_val, Matrix.mul_apply, Fin.sum_univ_two] at hmat
/-- Ground verification of `hexDescent` at `(q = 2, n = 2)` over `ℚ`, certifying `IsPrimeDescent`,
normalizing root `1 / 3`, and Schur scalar `9` on `intertwiner ^ 2`. -/
theorem hexDescent_sound :
    IsPrimeDescent hexDescent ∧ (hexDescent.rootScale : ℚ) = 1 / 3 ∧
      (hexDescent.intertwiner.1) ^ 2 = (9 : ℚ) • (hexRotMat.1 ^ 2) := by
  have hF : IsPrimeFrame hexFrame := hexFrame_isPrime.1
  have hirr : IsScalarIrred hexDescent.baseRep := fun M hcomm => by
    let h_rot : hexFrame.subgrp :=
      ⟨⟨hexRotMat, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp)⟩
    let h_ref : hexFrame.subgrp :=
      ⟨⟨hexRefMat, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp)⟩
    have hcT : M * hexRefMat.1 = hexRefMat.1 * M := hcomm h_ref
    have hcR : M * hexRotMat.1 = hexRotMat.1 * M := hcomm h_rot
    have ht00 := congrFun (congrFun hcT 0) 0
    have ht01 := congrFun (congrFun hcT 0) 1
    have hr00 := congrFun (congrFun hcR 0) 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexRefMat_val, Matrix.of_apply] at ht00 ht01
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexRotMat_val, Matrix.of_apply] at hr00
    exact ⟨M 0 0, mat2_eq_iff.mpr ⟨⟨by simp, by simp [show M 0 1 = 0 by linarith]⟩,
      by simp [show M 1 0 = 0 by linarith], by simp [show M 1 1 = M 0 0 by linarith]⟩⟩
  have hInt : @Intertwines hexGroup _ hexFrame.subgrp hF.2.1 ℚ _ 2 hexFrame.lift
      hexDescent.baseRep hexDescent.intertwiner := fun h => by
    simp only [hexDescent, conjRep_apply, coe_scaleGL, smul_mul_assoc, mul_smul_comm]
    exact congrArg ((3 : ℚ) • ·) (congrArg Units.val
      (show hexLiftMat * h.1.1 = (hexLiftMat * h.1.1 * hexLiftMat⁻¹) * hexLiftMat by group))
  have hnorm_eq : normIntertwiner hexDescent = hexLiftMat :=
    gl_ext_val (by simp [normIntertwiner, hexDescent, coe_scaleGL, smul_smul])
  have hNormPow : (normIntertwiner hexDescent) ^ hexDescent.frame.deg =
      hexDescent.baseRep ⟨hexDescent.frame.lift ^ hexDescent.frame.deg, hF.2.2.1⟩ := by
    change (normIntertwiner hexDescent) ^ 2 = hexDescent.baseRep ⟨hexFrame.lift ^ 2, hF.2.2.1⟩
    rw [hnorm_eq]
    rfl
  refine ⟨⟨by norm_num, hirr, hF, hInt, hNormPow⟩, rfl, ?_⟩
  calc (hexDescent.intertwiner.1) ^ 2 = ((3 : ℚ) • hexLiftMat.1) ^ 2 := by
        simp [hexDescent, coe_scaleGL]
    _ = (9 : ℚ) • (hexRotMat.1 ^ 2) := by
        rw [smul_pow, ← Units.val_pow_eq_pow_val, hex_mat_relations.1, Units.val_pow_eq_pow_val]
        norm_num
/-- Closed `0`-binder non-commutativity, non-trivial conjugation, and Frobenius-trace (`trace = 1`)
verification for `hexDescent` at `(q = 2, n = 2)` over `ℚ`. -/
theorem hex_noncomm_pin :
    (∃ h₁ h₂ : hexFrame.subgrp,
      hexDescent.baseRep h₁ * hexDescent.baseRep h₂ ≠
        hexDescent.baseRep h₂ * hexDescent.baseRep h₁) ∧
      @conjRep hexGroup _ hexFrame.subgrp hexFrame_isPrime.1.2.1 ℚ _ 2
        hexFrame.lift hexDescent.baseRep ≠ hexDescent.baseRep ∧
      ((normIntertwiner hexDescent).1).trace = 1 := by
  let h_rot : hexFrame.subgrp :=
    ⟨⟨hexRotMat, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp)⟩
  let h_ref : hexFrame.subgrp :=
    ⟨⟨hexRefMat, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp)⟩
  refine ⟨⟨h_rot, h_ref, fun heq => ?_⟩, fun heq => ?_, ?_⟩
  · have e00 := congrArg (fun U : Matrix.GeneralLinearGroup (Fin 2) ℚ => U.1 0 0) heq
    change (hexRotMat.1 * hexRefMat.1) 0 0 = (hexRefMat.1 * hexRotMat.1) 0 0 at e00
    norm_num [hexRotMat_val, hexRefMat_val, Matrix.mul_apply, Fin.sum_univ_two] at e00
  · have heval : hexLiftMat * hexRefMat * hexLiftMat⁻¹ = hexRefMat :=
      DFunLike.congr_fun heq h_ref
    rw [hex_mat_relations.2.2.1, sq] at heval
    have e00 := congrArg (fun U : Matrix.GeneralLinearGroup (Fin 2) ℚ => U.1 0 0) heval
    change ((hexRotMat.1 * hexRefMat.1) * (hexRotMat.1 * hexRotMat.1)) 0 0 =
      hexRefMat.1 0 0 at e00
    norm_num [hexRotMat_val, hexRefMat_val, Matrix.mul_apply, Fin.sum_univ_two] at e00
  · have hnorm_eq : normIntertwiner hexDescent = hexLiftMat :=
      gl_ext_val (by simp [normIntertwiner, hexDescent, coe_scaleGL, smul_smul])
    rw [hnorm_eq, hexLiftMat_val, Matrix.trace_fin_two]
    norm_num
/-- Diagonal Klein-four generator `diag(1, -1, -1) ∈ GL_3(ℚ)` of determinant `1`. -/
def altDiagMat : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![(1 : ℚ), 0, 0], ![0, -1, 0], ![0, 0, -1]])
    (by norm_num [Matrix.det_fin_three, Matrix.of_apply])
/-- Cyclic permutation matrix `P₃ = [[0, 0, 1], [1, 0, 0], [0, 1, 0]] ∈ GL_3(ℚ)` of order `3`. -/
def altPermMat : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![(0 : ℚ), 0, 1], ![1, 0, 0], ![0, 1, 0]])
    (by norm_num [Matrix.det_fin_three, Matrix.of_apply])
private theorem altDiagMat_val :
    altDiagMat.1 = Matrix.of ![![(1 : ℚ), 0, 0], ![0, -1, 0], ![0, 0, -1]] := rfl
private theorem altPermMat_val :
    altPermMat.1 = Matrix.of ![![(0 : ℚ), 0, 1], ![1, 0, 0], ![0, 1, 0]] := rfl
/-- Alternating-`4` signed permutation subgroup `altSubgrp ≤ GL_3(ℚ)`. -/
def altSubgrp : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℚ) :=
  Subgroup.closure {altDiagMat, altPermMat}
/-- Closed `0`-binder prime-index (`q = 3`) `CyclicFrame` ground producer on
`Multiplicative (ZMod 3) × altSubgrp` with non-central lift `(ofAdd 1, altPermMat)`. -/
def altFrame : CyclicFrame (Multiplicative (ZMod 3) × altSubgrp) :=
  { deg := 3, subgrp := (MonoidHom.fst (Multiplicative (ZMod 3)) altSubgrp).ker,
    lift := (Multiplicative.ofAdd 1, ⟨altPermMat, Subgroup.subset_closure (by simp)⟩) }
/-- Closed `0`-binder `CyclicDescent` ground producer at `(q = 3, n = 3)` over `ℚ` with
unnormalized intertwiner `2 • altPermMat` (`μ = 8`) and normalizing cube root `1 / 2`. -/
def altDescent : CyclicDescent (Multiplicative (ZMod 3) × altSubgrp) ℚ 3 :=
  { frame := altFrame,
    baseRep := altSubgrp.subtype.comp
      ((MonoidHom.snd (Multiplicative (ZMod 3)) altSubgrp).comp altFrame.subgrp.subtype),
    intertwiner := scaleGL (Units.mk0 (2 : ℚ) (by norm_num)) altPermMat,
    rootScale := Units.mk0 (1 / 2 : ℚ) (by norm_num) }
private theorem altPerm_cube : altPermMat ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  exact gl_ext_val (mat3_eq_iff.mpr
    (by norm_num [altPermMat_val, Matrix.mul_apply, Fin.sum_univ_three]))
/-- Ground verification of `altFrame`: `IsPrimeFrame altFrame` holds at odd prime degree `q = 3`. -/
theorem altFrame_isPrime :
    IsPrimeFrame altFrame ∧ altFrame.deg = 3 ∧ altFrame.lift.1 = Multiplicative.ofAdd 1 := by
  refine ⟨primeFrame_of_cov Nat.prime_three
    (MonoidHom.fst (Multiplicative (ZMod 3)) altSubgrp).normal_ker
    (fun hker => one_ne_zero (Multiplicative.ofAdd.injective hker))
    (by
      change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1
      rw [← ofAdd_nsmul]
      rfl)
    (fun g => ?_), rfl, rfl⟩
  let a : ZMod 3 := Multiplicative.toAdd g.1
  refine ⟨⟨a.val, ZMod.val_lt a⟩, ?_⟩
  change ((Multiplicative.ofAdd (1 : ZMod 3)) ^ a.val)⁻¹ * g.1 = 1
  have ha : g.1 = Multiplicative.ofAdd a := rfl
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ← ha, inv_mul_cancel]
/-- Ground verification of `altDescent` at `(q = 3, n = 3)` over `ℚ`, certifying `IsPrimeDescent`,
normalizing cube root `1 / 2`, and Schur scalar `8` on `intertwiner ^ 3`. -/
theorem altDescent_sound :
    IsPrimeDescent altDescent ∧ (altDescent.rootScale : ℚ) = 1 / 2 ∧
      (altDescent.intertwiner.1) ^ 3 = Matrix.scalar (Fin 3) (8 : ℚ) := by
  have hF : IsPrimeFrame altFrame := altFrame_isPrime.1
  have hirr : IsScalarIrred altDescent.baseRep := fun M hcomm => by
    let h_d : altFrame.subgrp := ⟨(1, ⟨altDiagMat, Subgroup.subset_closure (by simp)⟩), rfl⟩
    let h_p : altFrame.subgrp := ⟨(1, ⟨altPermMat, Subgroup.subset_closure (by simp)⟩), rfl⟩
    have hcD : M * altDiagMat.1 = altDiagMat.1 * M := hcomm h_d
    have hcP : M * altPermMat.1 = altPermMat.1 * M := hcomm h_p
    have hd01 := congrFun (congrFun hcD 0) 1
    have hd02 := congrFun (congrFun hcD 0) 2
    have hd10 := congrFun (congrFun hcD 1) 0
    have hd20 := congrFun (congrFun hcD 2) 0
    have hp00 := congrFun (congrFun hcP 0) 0
    have hp11 := congrFun (congrFun hcP 1) 1
    have hp01 := congrFun (congrFun hcP 0) 1
    have hp10 := congrFun (congrFun hcP 1) 0
    have hp21 := congrFun (congrFun hcP 2) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, altDiagMat_val, Matrix.of_apply]
      at hd01 hd02 hd10 hd20
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, altPermMat_val, Matrix.of_apply]
      at hp00 hp11 hp01 hp10 hp21
    exact ⟨M 0 0, mat3_eq_iff.mpr ⟨⟨by simp, by simp [show M 0 1 = 0 by linarith],
      by simp [show M 0 2 = 0 by linarith]⟩,
      ⟨by simp [show M 1 0 = 0 by linarith], by simp [show M 1 1 = M 0 0 by linarith],
      by simp [show M 1 2 = 0 by linarith]⟩,
      by simp [show M 2 0 = 0 by linarith], by simp [show M 2 1 = 0 by linarith],
      by simp [show M 2 2 = M 0 0 by linarith]⟩⟩
  have hInt : @Intertwines (Multiplicative (ZMod 3) × altSubgrp) _ altFrame.subgrp hF.2.1
      ℚ _ 3 altFrame.lift altDescent.baseRep altDescent.intertwiner := fun h => by
    simp only [altDescent, conjRep_apply, coe_scaleGL, smul_mul_assoc, mul_smul_comm]
    exact congrArg ((2 : ℚ) • ·) (congrArg Units.val
      (show altPermMat * h.1.2.1 = (altPermMat * h.1.2.1 * altPermMat⁻¹) * altPermMat by group))
  have hnorm_eq : normIntertwiner altDescent = altPermMat :=
    gl_ext_val (by simp [normIntertwiner, altDescent, coe_scaleGL, smul_smul])
  have hNormPow : (normIntertwiner altDescent) ^ altDescent.frame.deg =
      altDescent.baseRep ⟨altDescent.frame.lift ^ altDescent.frame.deg, hF.2.2.1⟩ := by
    change (normIntertwiner altDescent) ^ 3 = altDescent.baseRep ⟨altFrame.lift ^ 3, hF.2.2.1⟩
    rw [hnorm_eq, altPerm_cube]
    exact gl_ext_val (congrArg Units.val altPerm_cube).symm
  refine ⟨⟨by norm_num, hirr, hF, hInt, hNormPow⟩, rfl, ?_⟩
  calc (altDescent.intertwiner.1) ^ 3 = ((2 : ℚ) • altPermMat.1) ^ 3 := by
        simp [altDescent, coe_scaleGL]
    _ = Matrix.scalar (Fin 3) (8 : ℚ) := by
        rw [smul_pow, ← Units.val_pow_eq_pow_val, altPerm_cube, Units.val_one,
          mat_scalar_eq_smul_one]
        norm_num
/-- Closed `0`-binder non-commutativity, non-trivial conjugation, and non-split trace evaluation
(`trace = 3 ≠ 0` on `(ofAdd 1, 1) ∉ altFrame.subgrp`) for `altDescent` at `(q = 3, n = 3)`. -/
theorem alt_noncomm_pin :
    altDiagMat * altPermMat ≠ altPermMat * altDiagMat ∧
      @conjRep (Multiplicative (ZMod 3) × altSubgrp) _ altFrame.subgrp altFrame_isPrime.1.2.1
        ℚ _ 3 altFrame.lift altDescent.baseRep ≠ altDescent.baseRep ∧
      ∃ R : Multiplicative (ZMod 3) × altSubgrp →* Matrix.GeneralLinearGroup (Fin 3) ℚ,
        R.comp altFrame.subgrp.subtype = altDescent.baseRep ∧
          ((R (Multiplicative.ofAdd 1, 1)).1).trace = 3 := by
  let h_d : altFrame.subgrp := ⟨(1, ⟨altDiagMat, Subgroup.subset_closure (by simp)⟩), rfl⟩
  refine ⟨fun heq => ?_, fun heq => ?_, ?_⟩
  · have e02 := congrArg (fun U : Matrix.GeneralLinearGroup (Fin 3) ℚ => U.1 0 2) heq
    change (altDiagMat.1 * altPermMat.1) 0 2 = (altPermMat.1 * altDiagMat.1) 0 2 at e02
    norm_num [altDiagMat_val, altPermMat_val, Matrix.mul_apply, Fin.sum_univ_three] at e02
  · have heval : altPermMat * altDiagMat * altPermMat⁻¹ = altDiagMat :=
      DFunLike.congr_fun heq h_d
    have hmul : altPermMat * altDiagMat = altDiagMat * altPermMat := by
      conv_rhs => rw [← heval]
      group
    have e02 := congrArg (fun U : Matrix.GeneralLinearGroup (Fin 3) ℚ => U.1 0 2) hmul
    change (altPermMat.1 * altDiagMat.1) 0 2 = (altDiagMat.1 * altPermMat.1) 0 2 at e02
    norm_num [altDiagMat_val, altPermMat_val, Matrix.mul_apply, Fin.sum_univ_three] at e02
  · obtain ⟨R, hR_res, hR_lift, _⟩ := descent_extRep altDescent_sound.1
    let h_inv : altFrame.subgrp :=
      ⟨(1, ⟨altPermMat⁻¹, altSubgrp.inv_mem (Subgroup.subset_closure (by simp))⟩), rfl⟩
    have hg_eq : ((Multiplicative.ofAdd (1 : ZMod 3), (1 : altSubgrp)) :
        Multiplicative (ZMod 3) × altSubgrp) = altFrame.lift * (h_inv : _) :=
      Prod.ext (mul_one (Multiplicative.ofAdd (1 : ZMod 3))).symm
        (Subtype.ext (mul_inv_cancel altPermMat).symm)
    have hnorm_eq : normIntertwiner altDescent = altPermMat :=
      gl_ext_val (by simp [normIntertwiner, altDescent, coe_scaleGL, smul_smul])
    have hR_val : R (Multiplicative.ofAdd 1, 1) = 1 := by
      rw [hg_eq, map_mul, show R altFrame.lift = normIntertwiner altDescent from hR_lift, hnorm_eq,
        show R (h_inv : _) = altPermMat⁻¹ from DFunLike.congr_fun hR_res h_inv, mul_inv_cancel]
    refine ⟨R, hR_res, ?_⟩
    rw [hR_val, Units.val_one, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- Closed generator relations for `dihRotMat`, `dihRefMat`, `redDiagHom`, and `redBaseRep`. -/
theorem dih_red_gens :
    dihRotMat ^ 4 = 1 ∧ dihRefMat ^ 2 = 1 ∧ redDiagHom (-1) = dihRefMat ∧ redBaseRep 1 = 1 := by
  refine ⟨?_, ?_, ?_, MonoidHom.map_one redBaseRep⟩
  · rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact gl_ext_val (mat2_eq_iff.mpr (by norm_num [dihRotMat_val, Matrix.mul_apply]))
  · rw [sq]
    exact gl_ext_val (mat2_eq_iff.mpr (by norm_num [dihRefMat_val, Matrix.mul_apply]))
  · have hne : (-1 : ℤˣ) ≠ 1 := fun h => by norm_num [Units.ext_iff] at h
    exact gl_ext_val (by simp [redDiagHom, dihRefMat_val, hne])
/-- Closed generator relations for `hexRefMat`, `hexLiftMat`, `altDiagMat`, and `altPermMat`. -/
theorem hex_alt_gens :
    hexRefMat ^ 2 = 1 ∧ hexLiftMat ^ 2 = hexRotMat ^ 2 ∧
      altDiagMat ^ 2 = 1 ∧ altPermMat ^ 3 = 1 := by
  refine ⟨?_, hex_mat_relations.1, ?_, altPerm_cube⟩
  · rw [sq]
    exact gl_ext_val (mat2_eq_iff.mpr (by norm_num [hexRefMat_val, Matrix.mul_apply]))
  · rw [sq]
    exact gl_ext_val (mat3_eq_iff.mpr
      (by norm_num [altDiagMat_val, Matrix.mul_apply, Fin.sum_univ_three]))
/-- Closed `0`-binder witness for `IsPrimeDescent`, `IsScalarIrred`, and `IsNormIntertwiner`. -/
theorem hexDescent_witness :
    IsPrimeDescent hexDescent ∧ IsScalarIrred hexDescent.baseRep ∧
      @Intertwines hexGroup _ hexFrame.subgrp hexFrame_isPrime.1.2.1 ℚ _ 2
        hexFrame.lift hexDescent.baseRep (normIntertwiner hexDescent) ∧
      @IsNormIntertwiner hexGroup _ hexFrame.subgrp hexFrame_isPrime.1.2.1 ℚ _ 2 2
        hexFrame.lift hexDescent.baseRep (normIntertwiner hexDescent)
        hexFrame_isPrime.1.2.2.1 := by
  obtain ⟨hF, hInt, hPow⟩ := hexDescent_sound.1.2.2
  have hNormInt : @Intertwines hexGroup _ hexFrame.subgrp hexFrame_isPrime.1.2.1 ℚ _ 2
      hexFrame.lift hexDescent.baseRep (normIntertwiner hexDescent) := fun h => by
    simp only [normIntertwiner, coe_scaleGL, smul_mul_assoc, mul_smul_comm]
    exact congrArg ((hexDescent.rootScale : ℚ) • ·) (hInt h)
  exact ⟨hexDescent_sound.1, hexDescent_sound.1.2.1, hNormInt, ⟨hNormInt, hPow⟩⟩

end NumberTheory.GaloisRepresentations.CyclicPrimeDescent
