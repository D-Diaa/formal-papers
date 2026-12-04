/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.PrimeObstruction
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Data.Nat.Factorization.Basic
import PaperLib.CategoryTheory.FusionCategory.EquivalenceInvariance
import PaperLib.CategoryTheory.FusionCategory.PointedModular

/-!
# Prime-Power Factorization of Braided Nilpotent Fusion Categories

Proves the Drinfeld–Gelaki–Nikshych–Ostrik prime-power factorization theorem
(`[DGNO10, Theorem 1.1]`) for any braided nilpotent complex fusion category equipped with its
canonical positive spherical pivotal structure (`leftDim X = FPdim(X) • 𝟙`):

If `FPdim(C) = p ^ a * M` with `p` prime and `Nat.Coprime p M`, then `C` decomposes as a braided
`ℂ`-linear additive Deligne tensor product `DeligneProd ℂ C_p C_cop ≌ C` where `C_p` is a braided
`p`-fusion category of dimension `p ^ a` and `C_cop` is a braided nilpotent fusion category of
dimension `M`.

## Main declarations

* `PaperLib.CategoryTheory.braidedNilpotent_prime_split_of_hpos`: the full prime-power Deligne
  factorization theorem in arbitrary universes `u, v, w'`, given the positive spherical pivotal
  structure.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119, Theorem 1.1][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [S. Gelaki, D. Nikshych, *Nilpotent fusion categories*, Adv. Math. 217 (2008), 1053–1071][GN08]
  (DOI `10.1016/j.aim.2007.08.001`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TauCeti
open scoped MonObj

universe w' v u

namespace PaperLib.CategoryTheory

/-! ### 1. Finite Abelian Group and Arithmetic Helpers -/

section GroupAndArith

/-- In a finite commutative group `G` of order `m * k` with `Nat.Coprime m k`, the `m`-torsion
subgroup `{ g : G | g ^ m = 1 }` has cardinality `m`. -/
private lemma exists_subgroup_card_eq_of_coprime {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x) {m k : ℕ}
    (hcard : Nat.card G = m * k) (hcop : Nat.Coprime m k) :
    ∃ H : Subgroup G, Nat.card H = m := by
  classical
  let H : Subgroup G :=
    { carrier := { g : G | g ^ m = 1 }, one_mem' := one_pow m
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y) ^ m = 1; rw [Commute.mul_pow (hcomm x y) m, hx, hy, one_mul]
      inv_mem' := fun {x} hx ↦ by change x⁻¹ ^ m = 1; rw [inv_pow, hx, inv_one] }
  let K : Subgroup G :=
    { carrier := { g : G | g ^ k = 1 }, one_mem' := one_pow k
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y) ^ k = 1; rw [Commute.mul_pow (hcomm x y) k, hx, hy, one_mul]
      inv_mem' := fun {x} hx ↦ by change x⁻¹ ^ k = 1; rw [inv_pow, hx, inv_one] }
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m k + (k : ℤ) * Nat.gcdB m k := by
    have h := Nat.gcd_eq_gcd_ab m k; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
  have hHK_eq_one : ∀ x : G, x ∈ H → x ∈ K → x = 1 := by
    intro x hxH hxK; have h1 : x ^ (1 : ℤ) = x := zpow_one x
    rw [← h1, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      hxH, hxK, one_zpow, one_zpow, one_mul]
  let mulMap : H × K → G := fun p ↦ p.1.1 * p.2.1
  have hbij : Function.Bijective mulMap := by
    constructor
    · rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ hxy
      change x₁ * y₁ = x₂ * y₂ at hxy
      have hrel : x₂⁻¹ * x₁ = y₂ * y₁⁻¹ := by
        calc x₂⁻¹ * x₁ = x₂⁻¹ * (x₁ * y₁) * y₁⁻¹ := by group
          _ = x₂⁻¹ * (x₂ * y₂) * y₁⁻¹ := by rw [hxy]
          _ = y₂ * y₁⁻¹ := by group
      have hH : x₂⁻¹ * x₁ ∈ H := H.mul_mem (H.inv_mem hx₂) hx₁
      have hK : x₂⁻¹ * x₁ ∈ K := hrel ▸ K.mul_mem hy₂ (K.inv_mem hy₁)
      have hx : x₂⁻¹ * x₁ = 1 := hHK_eq_one _ hH hK
      have hy : y₂ * y₁⁻¹ = 1 := hrel.symm.trans hx
      have hx_eq : x₁ = x₂ := (eq_of_inv_mul_eq_one hx).symm
      have hy_eq : y₁ = y₂ := (eq_of_mul_inv_eq_one hy).symm
      exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)
    · intro g
      let _ : Fintype G := Fintype.ofFinite G
      have hg_mk : g ^ (m * k) = 1 := by
        rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      let u : G := g ^ ((k : ℤ) * Nat.gcdB m k)
      let v : G := g ^ ((m : ℤ) * Nat.gcdA m k)
      have hu : u ∈ H := by
        change (g ^ ((k : ℤ) * Nat.gcdB m k)) ^ m = 1
        rw [← zpow_natCast, ← zpow_mul]
        have he : (k : ℤ) * Nat.gcdB m k * (m : ℤ) = ((m * k : ℕ) : ℤ) * Nat.gcdB m k := by
          push_cast; ring
        rw [he, zpow_mul, zpow_natCast, hg_mk, one_zpow]
      have hv : v ∈ K := by
        change (g ^ ((m : ℤ) * Nat.gcdA m k)) ^ k = 1
        rw [← zpow_natCast, ← zpow_mul]
        have he : (m : ℤ) * Nat.gcdA m k * (k : ℤ) = ((m * k : ℕ) : ℤ) * Nat.gcdA m k := by
          push_cast; ring
        rw [he, zpow_mul, zpow_natCast, hg_mk, one_zpow]
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
      change g ^ ((k : ℤ) * Nat.gcdB m k) * g ^ ((m : ℤ) * Nat.gcdA m k) = g
      rw [← zpow_add, add_comm, ← hbez, zpow_one]
  have hprod : Nat.card H * Nat.card K = m * k := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective mulMap hbij), hcard]
  have hcop_tors : ∀ (S : Subgroup G) (a b : ℕ), (∀ x ∈ S, x ^ a = 1) → Nat.Coprime a b →
      Nat.Coprime (Nat.card S) b := fun S a b hpow hab ↦ by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hrS : r ∣ Nat.card S := dvd_trans hr_dvd (Nat.gcd_dvd_left _ _)
    have hrb : r ∣ b := dvd_trans hr_dvd (Nat.gcd_dvd_right _ _)
    let _ : Fintype S := Fintype.ofFinite S; let _ : Fact (Nat.Prime r) := ⟨hr⟩
    rw [Nat.card_eq_fintype_card] at hrS
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card r hrS
    have hra : r ∣ a := hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow x.1 x.2))
    exact hr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb)
  have hcop_Hk : Nat.Coprime (Nat.card H) k := hcop_tors H m k (fun _ hx ↦ hx) hcop
  have hcop_mK : Nat.Coprime m (Nat.card K) := (hcop_tors K k m (fun _ hx ↦ hx) hcop.symm).symm
  exact ⟨H, Nat.dvd_antisymm (hcop_Hk.dvd_of_dvd_mul_right ⟨Nat.card K, hprod.symm⟩)
    (hcop_mK.dvd_of_dvd_mul_right ⟨k, hprod⟩)⟩

/-- Every composite natural number `M ≥ 2` admits a prime-power factorization `M = q ^ b * M'`
with `q` prime, `1 ≤ b`, `Nat.Coprime q M'`, `q ≠ 2 ∨ 2 ≤ b`, and `q < M`. -/
private lemma exists_prime_pow_factor_of_not_prime {M : ℕ} (hM2 : 2 ≤ M)
    (hnp : ¬ Nat.Prime M) :
    ∃ q b M' : ℕ, Nat.Prime q ∧ 1 ≤ b ∧ Nat.Coprime q M' ∧ M = q ^ b * M' ∧
      (q ≠ 2 ∨ 2 ≤ b) ∧ q < M := by
  have hM0 : M ≠ 0 := by omega
  by_cases hodd : ∃ q : ℕ, Nat.Prime q ∧ q ∣ M ∧ q ≠ 2
  · obtain ⟨q, hq, hqM, hq2⟩ := hodd
    let b := M.factorization q
    have hb : 1 ≤ b := hq.factorization_pos_of_dvd hM0 hqM
    have hqb_dvd : q ^ b ∣ M := Nat.ordProj_dvd M q
    let M' := M / q ^ b
    have hM_eq : M = q ^ b * M' := (Nat.mul_div_cancel' hqb_dvd).symm
    have hcop : Nat.Coprime q M' := by
      refine hq.coprime_iff_not_dvd.mpr fun hqM' ↦ ?_
      have h1 : q ^ (b + 1) ∣ M := by
        rw [hM_eq, pow_succ]; exact mul_dvd_mul_left (q ^ b) hqM'
      have h2 := (hq.pow_dvd_iff_le_factorization hM0).mp h1; omega
    have hq_lt : q < M := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqM) fun h ↦ hnp (h ▸ hq)
    exact ⟨q, b, M', hq, hb, hcop, hM_eq, Or.inl hq2, hq_lt⟩
  · push Not at hodd
    let b := M.factorization 2
    have h2b_dvd : 2 ^ b ∣ M := Nat.ordProj_dvd M 2
    have hM_div : M / 2 ^ b = 1 := by
      by_contra hne1
      obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hrM : r ∣ M := dvd_trans hr_dvd (Nat.div_dvd_of_dvd h2b_dvd)
      rw [hodd r hr hrM] at hr_dvd
      have h1 : 2 ^ (b + 1) ∣ M := by
        rw [← Nat.mul_div_cancel' h2b_dvd, pow_succ]; exact mul_dvd_mul_left (2 ^ b) hr_dvd
      have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization hM0).mp h1; omega
    have hM_eq : M = 2 ^ b := by rw [← Nat.mul_div_cancel' h2b_dvd, hM_div, mul_one]
    have hb2 : 2 ≤ b := by
      by_contra hlt; interval_cases b
      · rw [pow_zero] at hM_eq; omega
      · rw [pow_one] at hM_eq; exact hnp (hM_eq ▸ Nat.prime_two)
    have h2_lt : 2 < M := by
      have : 4 ≤ 2 ^ b := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hb2)
      omega
    exact ⟨2, b, 1, Nat.prime_two, by omega, Nat.coprime_one_right 2,
      by rw [hM_eq, mul_one], Or.inr hb2, h2_lt⟩

/-- A nontrivial nilpotent fusion category (`FPdim(C) > 1`) has nontrivial universal grading
group. -/
private lemma one_lt_card_universalGradingGroup_of_nilpotent
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]
    (hNil : IsNilpotentFusion C)
    (hgt1 : (1 : ℝ) < TauCeti.frobeniusPerronGlobalDim.{0} ℂ C) :
    1 < Nat.card (universalGradingGroup C) := by
  by_contra hle
  have hpos : 0 < Nat.card (universalGradingGroup C) := Nat.card_pos
  have hcard1 : Nat.card (universalGradingGroup C) = 1 := by omega
  have hsub : Subsingleton (universalGradingGroup C) :=
    (Finite.card_le_one_iff_subsingleton).mp (le_of_eq hcard1)
  have hall_adj : upperCentralSeriesSimpleSet C 1 = Set.univ := by
    rw [upperCentralSeriesSimpleSet_one]
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      ← universalGradingGroup.degree_eq_one_iff]
    exact Subsingleton.elim _ _
  have hall : ∀ r : ℕ, upperCentralSeriesSimpleSet C r = Set.univ := by
    intro r
    induction r with
    | zero => exact upperCentralSeriesSimpleSet_zero
    | succ r ih => rw [upperCentralSeriesSimpleSet_succ, ih]; exact hall_adj
  obtain ⟨m, hm⟩ := hNil
  rw [hall m] at hm
  have hS_eq : ∀ S : SimpleClasses C, S = SimpleClasses.classOf (𝟙_ C) := fun S ↦ by
    have : S ∈ ({SimpleClasses.classOf (𝟙_ C)} : Set (SimpleClasses C)) := by
      rw [← hm]; trivial
    exact Set.mem_singleton_iff.mp this
  have hdim1 : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = 1 := by
    rw [frobeniusPerronGlobalDim_def]
    have huniv : (Finset.univ : Finset (SimpleClasses C)) = {SimpleClasses.classOf (𝟙_ C)} := by
      ext S; simp [hS_eq S]
    rw [huniv, Finset.sum_singleton,
      frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ C)),
      frobeniusPerronDim_tensorUnit, one_pow]
  linarith

end GroupAndArith

/-! ### 2. Subcategory Pushforward and Galois Invariance -/

section SubcatPushAndGalois

/-- Push forward a fusion subcategory `Q` of `P.FullSubcategory` to a fusion subcategory of `C`. -/
private def pushSubcat {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
    (P : ObjectProperty C) (Q : ObjectProperty P.FullSubcategory) : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | ∃ h : P S.repr, Q ⟨S.repr, h⟩ }

private lemma pushSubcat_le {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C]
    (P : ObjectProperty C) [IsFusionSubcategory P]
    (Q : ObjectProperty P.FullSubcategory) : pushSubcat P Q ≤ P := by
  intro X hX
  rw [IsFusionSubcategory.eq_simpleSetObjProp P]
  intro S hS
  exact (hX S hS).1

private lemma isFusionSubcategory_pushSubcat {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P
    ∀ (Q : ObjectProperty P.FullSubcategory) [IsFusionSubcategory Q],
      IsFusionSubcategory (pushSubcat P Q) := by
  dsimp only
  let _ := fullSubcategoryRigidCategory P
  intro Q _
  rw [pushSubcat, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h1P : P (SimpleClasses.classOf (𝟙_ C)).repr :=
      P.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm P.prop_unit
    exact ⟨h1P, Q.prop_of_iso (P.isoMk (SimpleClasses.classOfReprIso (𝟙_ C)).symm) Q.prop_unit⟩
  · rintro S ⟨hSP, hSQ⟩ T ⟨hTP, hTQ⟩ U hU
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    have hUP : P U.repr := prop_of_isSplitMono f (P.prop_tensor hSP hTP)
    refine ⟨hUP, ?_⟩
    let fP : (⟨U.repr, hUP⟩ : P.FullSubcategory) ⟶ ⟨S.repr, hSP⟩ ⊗ ⟨T.repr, hTP⟩ := P.homMk f
    have _ : IsSplitMono fP :=
      IsSplitMono.mk' ⟨P.homMk (retraction f), ObjectProperty.hom_ext _ (IsSplitMono.id f)⟩
    exact prop_of_isSplitMono fP (Q.prop_tensor hSQ hTQ)
  · rintro S ⟨hSP, hSQ⟩
    have hSdP : P S.dual.repr :=
      P.prop_of_iso (SimpleClasses.dualReprIso S).symm (IsFusionSubcategory.rightDual hSP)
    exact ⟨hSdP, Q.prop_of_iso (P.isoMk (SimpleClasses.dualReprIso S).symm)
      (IsFusionSubcategory.rightDual (P := Q) hSQ)⟩

private lemma frobeniusPerronGlobalDim_pushSubcat {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P
    ∀ (Q : ObjectProperty P.FullSubcategory) [IsFusionSubcategory Q],
      let _ := isFusionSubcategory_pushSubcat P Q
      let _ := fullSubcategoryRigidCategory (pushSubcat P Q)
      let _ := fullSubcategoryRigidCategory Q
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (pushSubcat P Q).FullSubcategory =
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ Q.FullSubcategory := by
  classical
  dsimp only
  let _ := fullSubcategoryRigidCategory P
  intro Q _
  let _ := isFusionSubcategory_pushSubcat P Q
  let _ := fullSubcategoryRigidCategory (pushSubcat P Q)
  let _ := fullSubcategoryRigidCategory Q
  rw [frobeniusPerronGlobalDim_fullSubcategory (pushSubcat P Q) ℂ,
    frobeniusPerronGlobalDim_fullSubcategory Q ℂ]
  refine (Finset.sum_bij (fun (T : SimpleClasses P.FullSubcategory) _ ↦
      (simpleClassesFullSubcategoryEquiv P T).1) ?_ ?_ ?_ ?_).symm
  · intro T hT
    have hTQ : Q T.repr := (Finset.mem_filter.mp hT).2
    have hTP : P (simpleClassesFullSubcategoryEquiv P T).1.repr :=
      (simpleClassesFullSubcategoryEquiv P T).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pushSubcat, simpleSetObjProp_repr_iff]
    exact ⟨hTP, Q.prop_of_iso (P.isoMk (simpleClassesFullSubcategoryEquivReprIso P T).symm) hTQ⟩
  · intro T₁ _ T₂ _ h; exact (simpleClassesFullSubcategoryEquiv P).injective (Subtype.ext h)
  · intro S hS
    have hSm : ∃ h : P S.repr, Q ⟨S.repr, h⟩ := by
      have := (Finset.mem_filter.mp hS).2
      rwa [pushSubcat, simpleSetObjProp_repr_iff] at this
    obtain ⟨hSP, hSQ⟩ := hSm
    let T := (simpleClassesFullSubcategoryEquiv P).symm ⟨S, hSP⟩
    have hT_eq : (simpleClassesFullSubcategoryEquiv P T).1 = S :=
      congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv P).apply_symm_apply ⟨S, hSP⟩)
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hT_eq⟩
    have eT : T.repr ≅ ⟨S.repr, hSP⟩ :=
      P.isoMk ((simpleClassesFullSubcategoryEquivReprIso P T).symm.trans
        (eqToIso (congrArg SimpleClasses.repr hT_eq)))
    exact Q.prop_of_iso eT.symm hSQ
  · intro T _
    rw [frobeniusPerronDim_fullSubcategory_eq P ℂ T.repr,
      frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso P T).symm]

/-- The trivial pointed subcategory `pointedSubgroupProp ℂ ⊥` lies inside any fusion subcategory
`P` and has Frobenius–Perron dimension `1`. -/
private lemma pointedBot_le {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Finite (SimpleClasses C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    pointedSubgroupProp.{0} ℂ (⊥ : Subgroup (InvertibleSimpleClasses.{0} ℂ C)) ≤ P := by
  intro X hX
  rw [IsFusionSubcategory.eq_simpleSetObjProp P]
  intro S hS
  obtain ⟨g, hgS⟩ := hX S hS
  have hg1 : g.1 = 1 := Subgroup.mem_bot.mp g.2
  rw [← hgS, hg1, invertibleSimpleClasses_one_val ℂ]
  exact P.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm P.prop_unit

private lemma frobeniusPerronGlobalDim_pointedBot {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)] :
    let _ := fullSubcategoryRigidCategory
      (pointedSubgroupProp.{0} ℂ (⊥ : Subgroup (InvertibleSimpleClasses.{0} ℂ C)))
    TauCeti.frobeniusPerronGlobalDim.{0} ℂ
      (pointedSubgroupProp.{0} ℂ (⊥ : Subgroup (InvertibleSimpleClasses.{0} ℂ C))).FullSubcategory =
        (1 : ℝ) := by
  let _ := fullSubcategoryRigidCategory
    (pointedSubgroupProp.{0} ℂ (⊥ : Subgroup (InvertibleSimpleClasses.{0} ℂ C)))
  dsimp only
  rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ
    (⊥ : Subgroup (InvertibleSimpleClasses.{0} ℂ C)), Subgroup.card_bot, Nat.cast_one]

/-- In the cyclic de-equivariantization `E := Mod C d.algebra`, if `E₁, E₂ ⊆ E` are fusion
subcategories of coprime integer dimensions `d₁, d₂` with `d₁ * d₂ = FPdim(E)`, then `E₁` is
invariant under all cyclic Galois twists `Mod.comap (d.cyclicAut (ζ^j)).hom`. -/
private lemma galois_invariant_of_coprime_split {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    [Finite (SimpleClasses C)] (d : CyclicBosonAlgebra C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
    let _ := modMonoidalLinear (C := C) (A := d.algebra)
    let _ := modFiniteDimensional (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
    let _ := Fintype.ofFinite (SimpleClasses (Mod C d.algebra))
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ := d.modPivotalCategory hpos
    ∀ (E₁ E₂ : ObjectProperty (Mod C d.algebra)) [IsFusionSubcategory E₁]
      [IsFusionSubcategory E₂] {d₁ d₂ : ℕ}, Nat.Coprime d₁ d₂ →
      (let _ := fullSubcategoryRigidCategory E₁
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ E₁.FullSubcategory = (d₁ : ℝ)) →
      (let _ := fullSubcategoryRigidCategory E₂
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ E₂.FullSubcategory = (d₂ : ℝ)) →
      ((d₁ * d₂ : ℕ) : ℝ) = TauCeti.frobeniusPerronGlobalDim.{0} ℂ (Mod C d.algebra) →
      ∀ (j : Fin d.q) (M : Mod C d.algebra), E₁ M →
        let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
        E₁ ((Mod.comap (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom).obj M) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E₁ E₂ hE₁ hE₂ d₁ d₂ hcop hd₁ hd₂ hprod j M hM
  let E := CategoryTheory.Mod C d.algebra
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let ζ := d.primRoot ^ j.1
  have hζ : ζ ^ d.q = 1 := d.primRoot_pow_q j.1
  have hζi : ζ⁻¹ ^ d.q = 1 := by rw [inv_pow, hζ, inv_one]
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ hζ).inv := d.isMonHom_cyclicAut_inv ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ⁻¹ hζi).hom := d.isMonHom_cyclicAut ζ⁻¹ hζi
  have hinv_eq : (d.cyclicAut ζ hζ).inv = (d.cyclicAut ζ⁻¹ hζi).hom := by
    have hinv : ζ ^ (d.q - 1) = ζ⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel d.hq, hζ])).symm
    apply biproduct.hom_ext'
    intro k
    rw [d.ι_cyclicAut_inv ζ hζ k, d.ι_cyclicAut_hom ζ⁻¹ _ k, hinv]
  let F : E ⥤ E := Mod.comap (d.cyclicAut ζ hζ).inv
  let G : E ⥤ E := Mod.comap (d.cyclicAut ζ⁻¹ hζi).hom
  let eqv := Mod.comapEquivalence (D := C) (d.cyclicAut ζ hζ)
  have hFG : ∀ X : E, F.obj X ≅ G.obj X := fun X ↦
    { hom := Mod.Hom.mk' (𝟙 X.X) (by
        change ((d.cyclicAut ζ hζ).inv ▷ X.X ≫ X.mod.smul) ≫ 𝟙 X.X =
          d.algebra ◁ 𝟙 X.X ≫ ((d.cyclicAut ζ⁻¹ hζi).hom ▷ X.X ≫ X.mod.smul)
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, hinv_eq])
      inv := Mod.Hom.mk' (𝟙 X.X) (by
        change ((d.cyclicAut ζ⁻¹ hζi).hom ▷ X.X ≫ X.mod.smul) ≫ 𝟙 X.X =
          d.algebra ◁ 𝟙 X.X ≫ ((d.cyclicAut ζ hζ).inv ▷ X.X ≫ X.mod.smul)
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, hinv_eq])
      hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
      inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }
  let E₁' : ObjectProperty E :=
    simpleSetObjProp { S : SimpleClasses E | E₁ (F.obj S.repr) }
  have hE₁'_fus : IsFusionSubcategory E₁' := by
    rw [isFusionSubcategory_simpleSetObjProp_iff]
    refine ⟨?_, ?_, ?_⟩
    · change E₁ (F.obj (SimpleClasses.classOf (𝟙_ E)).repr)
      exact E₁.prop_of_iso
        ((F.mapIso (SimpleClasses.classOfReprIso (𝟙_ E)) ≪≫
          hFG (𝟙_ E) ≪≫ (d.comapUnitIso ζ⁻¹ hζi).symm).symm) hE₁.prop_unit
    · intro S hS T hT U hU
      rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
      obtain ⟨f, hf⟩ := hU
      have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
      have _ : IsSplitMono (F.map f) :=
        IsSplitMono.mk' ⟨F.map (retraction f), by rw [← F.map_comp, IsSplitMono.id, F.map_id]⟩
      have hmem : E₁ (F.obj (S.repr ⊗ T.repr)) := by
        refine E₁.prop_of_iso
          ((hFG (S.repr ⊗ T.repr) ≪≫ (d.comapTensorIso ζ⁻¹ hζi S.repr T.repr).symm ≪≫
            ((hFG S.repr).symm ⊗ᵢ (hFG T.repr).symm)).symm) ?_
        exact hE₁.prop_tensor _ _ hS hT
      change E₁ (F.obj U.repr)
      exact prop_of_isSplitMono (P := E₁) (F.map f) hmem
    · intro S hS
      let dFS : E := d.dualMod (F.obj S.repr)
      let dGS : E := d.dualMod (G.obj S.repr)
      let dS : E := d.dualMod S.repr
      have hdual : E₁ dFS := hE₁.prop_rightDual _ hS
      have he1 : S.dual.repr ≅ dS := SimpleClasses.dualReprIso S
      let smF : d.algebra ⊗ S.repr.Xᘁ ⟶ S.repr.Xᘁ := d.dualSmulHom (F.obj S.repr)
      let smG : d.algebra ⊗ S.repr.Xᘁ ⟶ S.repr.Xᘁ := d.dualSmulHom (G.obj S.repr)
      have hsmFG : smG = smF := by
        apply ExactPairing.rightHom_ext (X := S.repr.X) (Y := S.repr.Xᘁ)
        have h1 : smG ▷ S.repr.X ≫ ε_ S.repr.X S.repr.Xᘁ =
            (β_ d.algebra S.repr.Xᘁ).hom ▷ S.repr.X ≫ (α_ S.repr.Xᘁ d.algebra S.repr.X).hom ≫
              S.repr.Xᘁ ◁ ((d.cyclicAut ζ⁻¹ hζi).hom ▷ S.repr.X ≫ S.repr.mod.smul) ≫
              ε_ S.repr.X S.repr.Xᘁ := d.dualSmulHom_eval (G.obj S.repr)
        have h2 : smF ▷ S.repr.X ≫ ε_ S.repr.X S.repr.Xᘁ =
            (β_ d.algebra S.repr.Xᘁ).hom ▷ S.repr.X ≫ (α_ S.repr.Xᘁ d.algebra S.repr.X).hom ≫
              S.repr.Xᘁ ◁ ((d.cyclicAut ζ hζ).inv ▷ S.repr.X ≫ S.repr.mod.smul) ≫
              ε_ S.repr.X S.repr.Xᘁ := d.dualSmulHom_eval (F.obj S.repr)
        rw [h1, h2, hinv_eq]
      have he2 : dGS ≅ dFS :=
        { hom := Mod.Hom.mk' (𝟙 S.repr.Xᘁ) (by
            change smG ≫ 𝟙 S.repr.Xᘁ = d.algebra ◁ 𝟙 S.repr.Xᘁ ≫ smF
            rw [hsmFG, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
          inv := Mod.Hom.mk' (𝟙 S.repr.Xᘁ) (by
            change smF ≫ 𝟙 S.repr.Xᘁ = d.algebra ◁ 𝟙 S.repr.Xᘁ ≫ smG
            rw [hsmFG, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
          hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
          inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }
      exact E₁.prop_of_iso
        ((F.mapIso he1 ≪≫ hFG dS ≪≫ d.comapDualIso ζ⁻¹ hζi S.repr ≪≫ he2).symm)
        hdual
  let _ := hE₁'_fus
  have hE₁'_dim : let _ := fullSubcategoryRigidCategory E₁'
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ E₁'.FullSubcategory = (d₁ : ℝ) := by
    let _ := fullSubcategoryRigidCategory E₁'
    let _ := fullSubcategoryRigidCategory E₁
    dsimp only at hd₁ ⊢
    rw [← hd₁, frobeniusPerronGlobalDim_fullSubcategory E₁' ℂ,
      frobeniusPerronGlobalDim_fullSubcategory E₁ ℂ]
    let σ : SimpleClasses E ≃ SimpleClasses E := SimpleClasses.equiv eqv.symm
    refine Finset.sum_bij (fun S _ ↦ σ S) ?_ ?_ ?_ ?_
    · intro S hS
      have hSE : E₁ (F.obj S.repr) := by
        have h1 := (Finset.mem_filter.mp hS).2
        dsimp only [E₁'] at h1
        rwa [simpleSetObjProp_repr_iff] at h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact E₁.prop_of_iso (SimpleClasses.equivApplyReprIso eqv.symm S).symm hSE
    · intro S₁ _ S₂ _ h; exact σ.injective h
    · intro T hT
      have hTE : E₁ T.repr := (Finset.mem_filter.mp hT).2
      refine ⟨σ.symm T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply T⟩
      dsimp only [E₁']
      rw [simpleSetObjProp_repr_iff]
      have hiso : F.obj (σ.symm T).repr ≅ T.repr :=
        (SimpleClasses.equivApplyReprIso eqv.symm (σ.symm T)).symm ≪≫
          eqToIso (congrArg SimpleClasses.repr (σ.apply_symm_apply T))
      exact E₁.prop_of_iso hiso.symm hTE
    · intro S _
      have h1 : TauCeti.frobeniusPerronDim.{0} ℂ (σ S).repr =
          TauCeti.frobeniusPerronDim.{0} ℂ (F.obj S.repr) :=
        TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.equivApplyReprIso eqv.symm S)
      rw [h1, d.mod_frobeniusPerronDim hpos hg_ord (F.obj S.repr),
        d.mod_frobeniusPerronDim hpos hg_ord S.repr]
      rfl
  have hposE : ∀ X : E,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ E) :=
    d.mod_leftDim_eq_frobeniusPerronDim hpos hg_ord
  have hprod' : ((d₂ * d₁ : ℕ) : ℝ) = TauCeti.frobeniusPerronGlobalDim.{0} ℂ E := by
    rw [Nat.mul_comm]; exact hprod
  have hEq : E₁' = E₁ :=
    coprime_subcat_unique hposE E₂ E₁ E₁' hcop.symm hd₂ hd₁ hprod' hE₁'_dim
  rw [← hEq]
  intro _ S hS
  rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
  obtain ⟨f, hf⟩ := hS
  have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
  have _ : IsSplitMono (F.map f) :=
    IsSplitMono.mk' ⟨F.map (retraction f), by rw [← F.map_comp, IsSplitMono.id, F.map_id]⟩
  have hMF : E₁ (F.obj ((Mod.comap (d.cyclicAut ζ hζ).hom).obj M)) :=
    E₁.prop_of_iso (eqv.unitIso.app M) hM
  change E₁ (F.obj S.repr)
  exact prop_of_isSplitMono (P := E₁) (F.map f) hMF

end SubcatPushAndGalois

/-! ### 3. Universe-Lifting Wrapper `ObjLift` -/

section ObjLiftSection

/-- Universe-lifting wrapper lifting objects of `C : Type u` to `Type (max u v)` while preserving
morphisms (`Type v`) and all monoidal, braided, rigid, and pivotal structures definitionally. -/
private structure ObjLift (C : Type u) : Type (max u v) where
  down : C

private instance instCategoryObjLift {C : Type u} [Category.{v} C] :
    Category.{v} (ObjLift.{v} C) where
  Hom X Y := X.down ⟶ Y.down
  id X := 𝟙 X.down
  comp f g := CategoryStruct.comp (obj := C) f g

private def objLiftDownFunctor (C : Type u) [Category.{v} C] : ObjLift.{v} C ⥤ C where
  obj X := X.down
  map f := f

private def objLiftUpFunctor (C : Type u) [Category.{v} C] : C ⥤ ObjLift.{v} C where
  obj X := ⟨X⟩
  map f := f

private def objLiftEquiv (C : Type u) [Category.{v} C] : ObjLift.{v} C ≌ C where
  functor := objLiftDownFunctor.{v} C
  inverse := objLiftUpFunctor.{v} C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

private instance instPreadditiveObjLift {C : Type u} [Category.{v} C] [Preadditive C] :
    Preadditive (ObjLift.{v} C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp _ _ _ f f' g := @Preadditive.add_comp C _ _ _ _ _ f f' g
  comp_add _ _ _ f g g' := @Preadditive.comp_add C _ _ _ _ _ f g g'

private instance instLinearObjLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] :
    Linear ℂ (ObjLift.{v} C) where
  homModule X Y := inferInstanceAs (Module ℂ (X.down ⟶ Y.down))
  smul_comp _ _ _ r f g := @Linear.smul_comp ℂ _ C _ _ _ _ _ _ r f g
  comp_smul _ _ _ f r g := @Linear.comp_smul ℂ _ C _ _ _ _ _ _ f r g

private instance instFiniteDimensionalObjLift {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (X Y : ObjLift.{v} C) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (X.down ⟶ Y.down))

private instance instHasLimitsOfShapeObjLift {C : Type u} [Category.{v} C]
    {J : Type*} [Category* J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (ObjLift.{v} C) :=
  Adjunction.hasLimitsOfShape_of_equivalence (objLiftEquiv.{v} C).functor

private instance instHasFiniteProductsObjLift {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] : HasFiniteProducts (ObjLift.{v} C) :=
  ⟨fun _ ↦ inferInstance⟩

private instance instAbelianObjLift {C : Type u} [Category.{v} C] [Abelian C] :
    Abelian (ObjLift.{v} C) :=
  abelianOfEquivalence (objLiftEquiv.{v} C).functor

private instance instIsFiniteSemisimpleObjLift {C : Type u} [Category.{v} C] [Abelian C]
    [IsFiniteSemisimpleCategory C] : IsFiniteSemisimpleCategory (ObjLift.{v} C) :=
  IsFiniteSemisimpleCategory.of_equivalence (objLiftEquiv.{v} C).symm

private instance instMonoidalObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    MonoidalCategory (ObjLift.{v} C) where
  tensorObj X Y := ⟨X.down ⊗ Y.down⟩
  whiskerLeft X _ _ f := MonoidalCategory.whiskerLeft (C := C) X.down f
  whiskerRight f Y := MonoidalCategory.whiskerRight (C := C) f Y.down
  tensorHom f g := MonoidalCategory.tensorHom (C := C) f g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := ⟨(α_ X.down Y.down Z.down).hom, (α_ X.down Y.down Z.down).inv,
    (α_ X.down Y.down Z.down).hom_inv_id, (α_ X.down Y.down Z.down).inv_hom_id⟩
  leftUnitor X := ⟨(λ_ X.down).hom, (λ_ X.down).inv,
    (λ_ X.down).hom_inv_id, (λ_ X.down).inv_hom_id⟩
  rightUnitor X := ⟨(ρ_ X.down).hom, (ρ_ X.down).inv,
    (ρ_ X.down).hom_inv_id, (ρ_ X.down).inv_hom_id⟩
  tensorHom_def f g := @tensorHom_def C _ _ _ _ _ _ f g
  id_tensorHom_id X Y := @id_tensorHom_id C _ _ X.down Y.down
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := @tensorHom_comp_tensorHom C _ _ _ _ _ _ _ _ f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := @whiskerLeft_id C _ _ X.down Y.down
  id_whiskerRight X Y := @id_whiskerRight C _ _ X.down Y.down
  associator_naturality f₁ f₂ f₃ := @associator_naturality C _ _ _ _ _ _ _ _ f₁ f₂ f₃
  leftUnitor_naturality f := @leftUnitor_naturality C _ _ _ _ f
  rightUnitor_naturality f := @rightUnitor_naturality C _ _ _ _ f
  pentagon W X Y Z := @pentagon C _ _ W.down X.down Y.down Z.down
  triangle X Y := @triangle C _ _ X.down Y.down

private instance instMonoidalPreadditiveObjLift {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : MonoidalPreadditive (ObjLift.{v} C) where
  whiskerLeft_zero {_ _ _} := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight {_ _ _} := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add {_ _ _} f g := MonoidalPreadditive.whiskerLeft_add (C := C) f g
  add_whiskerRight {_ _ _} f g := MonoidalPreadditive.add_whiskerRight (C := C) f g

private instance instMonoidalLinearObjLift {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] :
    MonoidalLinear ℂ (ObjLift.{v} C) where
  whiskerLeft_smul X {_ _} r f := MonoidalLinear.whiskerLeft_smul (R := ℂ) (C := C) X.down r f
  smul_whiskerRight r {_ _} f Z := MonoidalLinear.smul_whiskerRight (R := ℂ) (C := C) r f Z.down

private instance instBraidedObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : BraidedCategory (ObjLift.{v} C) where
  braiding X Y := ⟨(β_ X.down Y.down).hom, (β_ X.down Y.down).inv,
    (β_ X.down Y.down).hom_inv_id, (β_ X.down Y.down).inv_hom_id⟩
  braiding_naturality_right X {_ _} f := braiding_naturality_right (C := C) X.down f
  braiding_naturality_left {_ _} f Z := braiding_naturality_left (C := C) f Z.down
  hexagon_forward X Y Z := hexagon_forward (C := C) X.down Y.down Z.down
  hexagon_reverse X Y Z := hexagon_reverse (C := C) X.down Y.down Z.down

private instance instHasRightDualObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (X : ObjLift.{v} C) : HasRightDual X where
  rightDual := ⟨X.downᘁ⟩
  exact := ⟨η_ X.down (X.downᘁ), ε_ X.down (X.downᘁ),
    ExactPairing.coevaluation_evaluation X.down (X.downᘁ),
    ExactPairing.evaluation_coevaluation X.down (X.downᘁ)⟩

private instance instHasLeftDualObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (X : ObjLift.{v} C) : HasLeftDual X where
  leftDual := ⟨ᘁX.down⟩
  exact := ⟨η_ (ᘁX.down) X.down, ε_ (ᘁX.down) X.down,
    ExactPairing.coevaluation_evaluation (ᘁX.down) X.down,
    ExactPairing.evaluation_coevaluation (ᘁX.down) X.down⟩

private instance instRigidObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] : RigidCategory (ObjLift.{v} C) where
  rightDual X := instHasRightDualObjLift X
  leftDual X := instHasLeftDualObjLift X

private lemma rightMate_objLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing (⟨X⟩ : ObjLift.{v} C) ⟨X'⟩) (qY : ExactPairing (⟨Y⟩ : ObjLift.{v} C) ⟨Y'⟩)
    (heX : @ExactPairing.evaluation (ObjLift.{v} C) _ _ ⟨X⟩ ⟨X'⟩ qX =
      @ExactPairing.evaluation C _ _ X X' pX)
    (heY : @ExactPairing.evaluation (ObjLift.{v} C) _ _ ⟨Y⟩ ⟨Y'⟩ qY =
      @ExactPairing.evaluation C _ _ Y Y' pY)
    (f : X ⟶ Y) : ExactPairing.rightMate qX qY f = ExactPairing.rightMate pX pY f := by
  refine @ExactPairing.rightHom_ext C _ _ X X' Y' pX _ _ ?_
  have h1 := @ExactPairing.rightMate_comp_evaluation (ObjLift.{v} C) _ _ ⟨X⟩ ⟨X'⟩ ⟨Y⟩ ⟨Y'⟩ qX qY f
  have h2 := @ExactPairing.rightMate_comp_evaluation C _ _ X X' Y Y' pX pY f
  rw [heX, heY] at h1
  exact h1.trans h2.symm

private lemma rightAdjointMate_objLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (f : X ⟶ Y) :
    let f' : (⟨X⟩ : ObjLift.{v} C) ⟶ ⟨Y⟩ := f; f'ᘁ = (fᘁ : Yᘁ ⟶ Xᘁ) := by
  intro f'
  rw [TauCeti.rightAdjointMate_eq_rightMate (C := ObjLift.{v} C) f',
    TauCeti.rightAdjointMate_eq_rightMate (C := C) f]
  exact rightMate_objLift _ _ _ _ rfl rfl f

private instance instPivotalObjLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] : PivotalCategory (ObjLift.{v} C) where
  pivotalIso := NatIso.ofComponents
    (fun X ↦ ⟨(TauCeti.pivotalIsoApp X.down).hom, (TauCeti.pivotalIsoApp X.down).inv,
      (TauCeti.pivotalIsoApp X.down).hom_inv_id, (TauCeti.pivotalIsoApp X.down).inv_hom_id⟩)
    (fun {X Y} f ↦ by
      cases X with | mk X => cases Y with | mk Y =>
      let f0 : X ⟶ Y := f; let f' : (⟨X⟩ : ObjLift.{v} C) ⟶ ⟨Y⟩ := f0
      have h1 : f'ᘁ = (f0ᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) := rightAdjointMate_objLift f0
      have h2 : (f'ᘁ)ᘁ = (((f0ᘁ : (Yᘁ : C) ⟶ (Xᘁ : C))ᘁ) :
          ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C)) := by
        rw [h1]; exact rightAdjointMate_objLift (f0ᘁ)
      exact (TauCeti.pivotalIsoApp_hom_naturality (C := C) f0).trans
        (congrArg ((TauCeti.pivotalIsoApp X).hom ≫ ·) h2.symm))
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp, TauCeti.doubleRightDualFunctor_ε]
        have h := TauCeti.pivotalIsoApp_unit_hom (C := C)
        rw [TauCeti.doubleRightDualFunctor_ε] at h
        let eR := (RightRigidCategory.rightDual (𝟙_ (ObjLift.{v} C))).exact
        let eC := (RightRigidCategory.rightDual (𝟙_ C)).exact
        have hi : (rightDualIso eR exactPairingUnit).inv =
            (rightDualIso eC exactPairingUnit).inv := by
          rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
          exact rightMate_objLift _ _ _ _ rfl rfl (𝟙 (𝟙_ C))
        have hh : (rightDualIso eR exactPairingUnit).hom =
            (rightDualIso eC exactPairingUnit).hom := by
          rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
          exact rightMate_objLift _ _ _ _ rfl rfl (𝟙 (𝟙_ C))
        have hrm :
            ExactPairing.rightMate
              (@HasRightDual.exact (ObjLift.{v} C) _ _ _ (RightRigidCategory.rightDual _)) eR
              (rightDualIso eR exactPairingUnit).hom =
            ExactPairing.rightMate
              (@HasRightDual.exact C _ _ _ (RightRigidCategory.rightDual _)) eC
              (rightDualIso eC exactPairingUnit).hom :=
          (rightMate_objLift _ _ _ _ rfl rfl _).trans (congrArg (ExactPairing.rightMate _ _) hh)
        exact h.trans (congrArg₂ (· ≫ ·) hi.symm hrm.symm)
      tensor X Y := by
        cases X with | mk X => cases Y with | mk Y =>
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
        have h := TauCeti.pivotalIsoApp_tensor_hom (C := C) X Y
        rw [TauCeti.doubleRightDualFunctor_μ] at h
        have hti : (rightDualTensorIso (⟨Yᘁ⟩ : ObjLift.{v} C) ⟨Xᘁ⟩).inv =
            (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv :=
          @ExactPairing.rightHom_ext C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) HasRightDual.exact
            _ _ ((TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation (C := ObjLift.{v} C)
              ⟨Yᘁ⟩ ⟨Xᘁ⟩).trans
              (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation
                (C := C) (Yᘁ : C) (Xᘁ : C)).symm)
        have hth : (rightDualTensorIso (⟨X⟩ : ObjLift.{v} C) ⟨Y⟩).hom =
            (rightDualTensorIso X Y).hom :=
          @ExactPairing.rightHom_ext C _ _ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C)
            inferInstance _ _ ((TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation
              (C := ObjLift.{v} C) ⟨X⟩ ⟨Y⟩).trans
              (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation (C := C) X Y).symm)
        have hmate : ((rightDualTensorIso (⟨X⟩ : ObjLift.{v} C) ⟨Y⟩).hom :
              (⟨(X ⊗ Y)ᘁ⟩ : ObjLift.{v} C) ⟶ ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩)ᘁ =
            ((rightDualTensorIso X Y).hom)ᘁ := by
          rw [hth]; exact rightAdjointMate_objLift (rightDualTensorIso X Y).hom
        exact h.trans (congrArg
          (((TauCeti.pivotalIsoApp X).hom ⊗ₘ (TauCeti.pivotalIsoApp Y).hom) ≫ ·)
          (congrArg₂ (· ≫ ·) hti.symm hmate.symm)) }

private lemma leftDim_objLift {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (X : ObjLift.{v} C) :
    TauCeti.leftDim X = TauCeti.leftDim X.down := by
  cases X with | mk X =>
  have hhom : (TauCeti.pivotalIsoApp (⟨X⟩ : ObjLift.{v} C)).hom =
      (TauCeti.pivotalIsoApp X).hom := by
    rw [← TauCeti.pivotalIso_hom_app (C := ObjLift.{v} C)]; rfl
  have hinv : (TauCeti.pivotalIsoApp (⟨X⟩ : ObjLift.{v} C)).inv =
      (TauCeti.pivotalIsoApp X).inv := by
    rw [← TauCeti.pivotalIso_inv_app (C := ObjLift.{v} C)]; rfl
  rw [TauCeti.leftDim_eq_leftTrace, TauCeti.leftDim_eq_leftTrace,
    TauCeti.leftTrace_eq_pivotalIsoApp, TauCeti.leftTrace_eq_pivotalIsoApp, hhom, hinv]
  rfl

private instance instAdditiveObjLiftDown {C : Type u} [Category.{v} C] [Preadditive C] :
    (objLiftEquiv.{v} C).functor.Additive where

private instance instMonoidalObjLiftDown {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (objLiftEquiv.{v} C).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso X Y := Iso.refl (X.down ⊗ Y.down)
      μIso_hom_natural_left f X' := by
        change MonoidalCategory.whiskerRight (C := C) f X'.down ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerRight (C := C) f X'.down; simp
      μIso_hom_natural_right X' f := by
        change MonoidalCategory.whiskerLeft (C := C) X'.down f ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerLeft (C := C) X'.down f; simp
      associativity X Y Z := by
        change 𝟙 (X.down ⊗ Y.down) ▷ Z.down ≫ 𝟙 _ ≫ (α_ X.down Y.down Z.down).hom =
          (α_ X.down Y.down Z.down).hom ≫ X.down ◁ 𝟙 (Y.down ⊗ Z.down) ≫ 𝟙 _; simp
      left_unitality X := by
        change (λ_ X.down).hom = 𝟙 (𝟙_ C) ▷ X.down ≫ 𝟙 _ ≫ (λ_ X.down).hom; simp
      right_unitality X := by
        change (ρ_ X.down).hom = X.down ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.down).hom; simp }

private instance instSimpleUnitObjLift {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [Simple (𝟙_ C)] : Simple (𝟙_ (ObjLift.{v} C)) :=
  CategoryTheory.simple_obj (objLiftEquiv.{v} C).symm.functor (𝟙_ C)

private lemma isNilpotentFusion_objLift {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (hNil : IsNilpotentFusion C) : IsNilpotentFusion (ObjLift.{v} C) := by
  let e := objLiftEquiv.{v} C
  have hsub : ∀ n : ℕ, ∀ S ∈ upperCentralSeriesSimpleSet (ObjLift.{v} C) n,
      SimpleClasses.equiv e S ∈ upperCentralSeriesSimpleSet C n := by
    intro n
    induction n with
    | zero => intro S _; trivial
    | succ n ih =>
      intro S hS
      rw [upperCentralSeriesSimpleSet_succ] at hS ⊢
      induction hS with
      | of_tensor_rightDual X U hX f hf =>
        let eX := SimpleClasses.equivApplyReprIso e X; let eU := SimpleClasses.equivApplyReprIso e U
        let eXX := tensorIso eX.symm eX.rightAdjointMate
        let fC : e.functor.obj U.repr ⟶ e.functor.obj X.repr ⊗ (e.functor.obj X.repr)ᘁ := f
        let g : (SimpleClasses.equiv e U).repr ⟶
            (SimpleClasses.equiv e X).repr ⊗ (SimpleClasses.equiv e X).reprᘁ :=
          eU.hom ≫ fC ≫ eXX.hom
        have hg : g ≠ 0 := fun h0 ↦ hf <| by
          have h1 := congrArg (fun u ↦ eU.inv ≫ u ≫ eXX.inv) h0
          simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id,
            Iso.inv_hom_id_assoc, comp_zero, zero_comp] at h1
          exact h1
        exact .of_tensor_rightDual _ _ (ih X hX) g hg
      | of_tensor A B U f _ _ hf ihA ihB =>
        let eA := SimpleClasses.equivApplyReprIso e A; let eB := SimpleClasses.equivApplyReprIso e B
        let eU := SimpleClasses.equivApplyReprIso e U; let eAB := tensorIso eA.symm eB.symm
        let fC : e.functor.obj U.repr ⟶ e.functor.obj A.repr ⊗ e.functor.obj B.repr := f
        let g : (SimpleClasses.equiv e U).repr ⟶
            (SimpleClasses.equiv e A).repr ⊗ (SimpleClasses.equiv e B).repr :=
          eU.hom ≫ fC ≫ eAB.hom
        have hg : g ≠ 0 := fun h0 ↦ hf <| by
          have h1 := congrArg (fun u ↦ eU.inv ≫ u ≫ eAB.inv) h0
          simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id,
            Iso.inv_hom_id_assoc, comp_zero, zero_comp] at h1
          exact h1
        exact .of_tensor _ _ _ g ihA ihB hg
  obtain ⟨m, hm⟩ := hNil
  refine ⟨m, Set.ext fun S ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩⟩
  · have h1 := hsub m S hS
    rw [hm, Set.mem_singleton_iff] at h1
    have hunit : SimpleClasses.equiv e (SimpleClasses.classOf (𝟙_ (ObjLift.{v} C))) =
        SimpleClasses.classOf (𝟙_ C) :=
      (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
        ⟨SimpleClasses.equivApplyReprIso e _ ≪≫
          e.functor.mapIso (SimpleClasses.classOfReprIso (𝟙_ (ObjLift.{v} C))) ≪≫
          (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
    exact Set.mem_singleton_iff.mpr ((SimpleClasses.equiv e).injective (h1.trans hunit.symm))
  · rw [Set.mem_singleton_iff.mp hS]
    have hfus : IsFusionSubcategory
        (simpleSetObjProp (upperCentralSeriesSimpleSet (ObjLift.{v} C) m)) :=
      instIsFusionSubcategoryUpperCentralSeries m
    exact ((isFusionSubcategory_simpleSetObjProp_iff _).mp hfus).1

/-- Pull back a fusion subcategory of `ObjLift.{v} C` to `C`. -/
private def pullDownSubcat {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
    (P : ObjectProperty (ObjLift.{v} C)) : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | P ⟨S.repr⟩ }

private lemma isFusionSubcategory_pullDownSubcat {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (P : ObjectProperty (ObjLift.{v} C)) [IsFusionSubcategory P] :
    IsFusionSubcategory (pullDownSubcat.{v} P) := by
  rw [pullDownSubcat, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact P.prop_of_iso
      ((objLiftEquiv.{v} C).symm.functor.mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm)
      P.prop_unit
  · intro S hS T hT U hU
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have hf_sm : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    let f' : (⟨U.repr⟩ : ObjLift.{v} C) ⟶ ⟨S.repr⟩ ⊗ ⟨T.repr⟩ := f
    have _ : IsSplitMono f' :=
      IsSplitMono.mk' ⟨@retraction C _ _ _ f hf_sm, @IsSplitMono.id C _ _ _ f hf_sm⟩
    change P ⟨U.repr⟩
    exact prop_of_isSplitMono (P := P) f' (P.prop_tensor hS hT)
  · intro S hS
    exact P.prop_of_iso
      ((objLiftEquiv.{v} C).symm.functor.mapIso (SimpleClasses.dualReprIso S).symm)
      (IsFusionSubcategory.rightDual (P := P) hS)

private lemma frobeniusPerronGlobalDim_pullDownSubcat {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]
    [EssentiallySmall.{0} (ObjLift.{v} C)] [Fintype (SimpleClasses (ObjLift.{v} C))]
    (P : ObjectProperty (ObjLift.{v} C)) [IsFusionSubcategory P] :
    let _ := isFusionSubcategory_pullDownSubcat.{v} P
    let _ := fullSubcategoryRigidCategory (pullDownSubcat.{v} P)
    let _ := fullSubcategoryRigidCategory P
    TauCeti.frobeniusPerronGlobalDim.{0} ℂ (pullDownSubcat.{v} P).FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ P.FullSubcategory := by
  classical
  let _ := isFusionSubcategory_pullDownSubcat.{v} P
  let _ := fullSubcategoryRigidCategory (pullDownSubcat.{v} P)
  let _ := fullSubcategoryRigidCategory P
  dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory (pullDownSubcat.{v} P) ℂ,
    frobeniusPerronGlobalDim_fullSubcategory P ℂ]
  let e := objLiftEquiv.{v} C
  let σ : SimpleClasses (ObjLift.{v} C) ≃ SimpleClasses C := SimpleClasses.equiv e
  refine (Finset.sum_bij (fun S _ ↦ σ S) ?_ ?_ ?_ ?_).symm
  · intro S hS
    have hSP : P S.repr := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pullDownSubcat, simpleSetObjProp_repr_iff]
    exact P.prop_of_iso
      (e.symm.functor.mapIso (SimpleClasses.equivApplyReprIso e S).symm) hSP
  · intro S₁ _ S₂ _ h; exact σ.injective h
  · intro T hT
    have hTP : P ⟨T.repr⟩ := by
      have := (Finset.mem_filter.mp hT).2
      rwa [pullDownSubcat, simpleSetObjProp_repr_iff] at this
    refine ⟨σ.symm T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply T⟩
    have h1 : (σ.symm T).repr.down ≅ T.repr :=
      (SimpleClasses.equivApplyReprIso e (σ.symm T)).symm ≪≫
        eqToIso (congrArg SimpleClasses.repr (σ.apply_symm_apply T))
    exact P.prop_of_iso (e.symm.functor.mapIso h1.symm) hTP
  · intro S _
    rw [simpleClasses_dim_eq_of_equivalence ℂ e S]

end ObjLiftSection

/-! ### 4. Strong Induction in Universe `Type (max u v)` -/

section MainInduction

/-- Given a transparent boson `g` of prime order `q` in `C` (`FPdim(C) = q * (d₁ * d₂)`,
`Nat.Coprime d₁ d₂`), if the cyclic de-equivariantization `E = Mod C A` splits into fusion
subcategories of dimensions `d₁, d₂`, then pulling back those Galois-invariant subcategories
yields fusion subcategories of `C` of dimensions `q * d₁` and `q * d₂`. -/
private lemma deequiv_coprime_step
    {C : Type (max u v)} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    [Fintype (SimpleClasses C)]
    (hNil : IsNilpotentFusion C)
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {q d₁ d₂ : ℕ} (hq : Nat.Prime q) (hcop : Nat.Coprime d₁ d₂)
    (hdim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((q * (d₁ * d₂) : ℕ) : ℝ))
    (g : InvertibleSimpleClasses.{0} ℂ C) (hord : orderOf g = q)
    (hg_trans : ∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y))
    (hg_bos : (β_ g.1.repr g.1.repr).hom = 𝟙 (g.1.repr ⊗ g.1.repr))
    (hsplitE : ∀ {E : Type (max u v)} [Category.{v} E] [Abelian E] [Linear ℂ E]
      [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [BraidedCategory E]
      [RigidCategory E] [PivotalCategory E] [IsFiniteSemisimpleCategory E]
      [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ E)] [EssentiallySmall.{0} E]
      [Fintype (SimpleClasses E)],
      IsNilpotentFusion E →
      (∀ X : E, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ E)) →
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ E = ((d₁ * d₂ : ℕ) : ℝ) →
      ∃ (E₁ E₂ : ObjectProperty E) (_ : IsFusionSubcategory E₁) (_ : IsFusionSubcategory E₂),
        (let _ := fullSubcategoryRigidCategory E₁
         TauCeti.frobeniusPerronGlobalDim.{0} ℂ E₁.FullSubcategory = (d₁ : ℝ)) ∧
        (let _ := fullSubcategoryRigidCategory E₂
         TauCeti.frobeniusPerronGlobalDim.{0} ℂ E₂.FullSubcategory = (d₂ : ℝ))) :
    ∃ (P₁ P₂ : ObjectProperty C) (_ : IsFusionSubcategory P₁) (_ : IsFusionSubcategory P₂),
      (let _ := fullSubcategoryRigidCategory P₁
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ P₁.FullSubcategory = ((q * d₁ : ℕ) : ℝ)) ∧
      (let _ := fullSubcategoryRigidCategory P₂
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ P₂.FullSubcategory = ((q * d₂ : ℕ) : ℝ)) := by
  classical
  have hpow_q : g ^ q = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hφ_ne : Nonempty (gPow g.1.repr q ≅ 𝟙_ C) := by
    obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g q
    exact ⟨ep ≪≫
      eqToIso (congrArg (fun x : InvertibleSimpleClasses.{0} ℂ C ↦ x.1.repr) hpow_q) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C)⟩
  let d : CyclicBosonAlgebra C :=
    { g := g.1.repr, q := q, hq := hq.pos, hg_boson := hg_bos, hg_trans := hg_trans,
      φ := Classical.choice hφ_ne }
  have hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C) :=
    gPow_isEmpty_iso_unit_of_orderOf g hord
  let _ := d.monObj
  let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesColimits_tensorLeft
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
    preservesColimits_tensorRight
  let E := CategoryTheory.Mod C d.algebra
  let _ : Abelian E := modAbelian (C := C) (A := d.algebra)
  let _ : Linear ℂ E := modLinear (C := C) (A := d.algebra)
  let _ : MonoidalPreadditive E := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ : MonoidalLinear ℂ E := modMonoidalLinear (C := C) (A := d.algebra)
  let _ : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y) := modFiniteDimensional
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory E := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses E) := d.modFiniteSimpleClasses ℂ
  let _ : Fintype (SimpleClasses E) := Fintype.ofFinite _
  let _ : Simple (𝟙_ E) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} E := d.modEssentiallySmall ℂ
  let _ : BraidedCategory E := modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory E := d.modRigidCategory ℂ
  let _ : PivotalCategory E := d.modPivotalCategory hpos
  have hposE : ∀ X : E,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ E) :=
    d.mod_leftDim_eq_frobeniusPerronDim hpos hg_ord
  have hNilE : IsNilpotentFusion E := d.isNilpotentFusion_mod hpos hg_ord hNil
  have hdimE : TauCeti.frobeniusPerronGlobalDim.{0} ℂ E = ((d₁ * d₂ : ℕ) : ℝ) := by
    rw [d.mod_frobeniusPerronGlobalDim hpos hg_ord, hdim]
    change ((q * (d₁ * d₂) : ℕ) : ℝ) / (q : ℝ) = ((d₁ * d₂ : ℕ) : ℝ)
    push_cast; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne_zero)
  obtain ⟨E₁, E₂, hE₁_f, hE₂_f, hE₁_dim, hE₂_dim⟩ := hsplitE hNilE hposE hdimE
  let _ := hE₁_f; let _ := hE₂_f
  have hE₁_inv := galois_invariant_of_coprime_split d hpos hg_ord E₁ E₂ hcop
    hE₁_dim hE₂_dim hdimE.symm
  have hE₂_inv := galois_invariant_of_coprime_split d hpos hg_ord E₂ E₁ hcop.symm
    hE₂_dim hE₁_dim (by rw [Nat.mul_comm]; exact hdimE.symm)
  let P₁ := d.pullbackSubcat E₁; let P₂ := d.pullbackSubcat E₂
  let _ : IsFusionSubcategory P₁ := d.isFusionSubcategory_pullbackSubcat hpos hg_ord E₁
  let _ : IsFusionSubcategory P₂ := d.isFusionSubcategory_pullbackSubcat hpos hg_ord E₂
  refine ⟨P₁, P₂, inferInstance, inferInstance, ?_, ?_⟩
  · let _ := fullSubcategoryRigidCategory P₁; dsimp only [P₁]
    have h1 := d.frobeniusPerronGlobalDim_pullbackSubcat hpos hg_ord E₁ hE₁_inv
    dsimp only at h1 hE₁_dim
    convert h1.trans ((congrArg ((q : ℝ) * ·) (by convert hE₁_dim)).trans
      (Nat.cast_mul q d₁).symm)
  · let _ := fullSubcategoryRigidCategory P₂; dsimp only [P₂]
    have h1 := d.frobeniusPerronGlobalDim_pullbackSubcat hpos hg_ord E₂ hE₂_inv
    dsimp only at h1 hE₂_dim
    convert h1.trans ((congrArg ((q : ℝ) * ·) (by convert hE₂_dim)).trans
      (Nat.cast_mul q d₂).symm)

/-- Core strong induction on `n = p ^ a * M` (`p` prime, `1 ≤ a`, `2 ≤ M`, `Nat.Coprime p M`)
for braided nilpotent fusion categories in `Type (max u v)` with homs in `Type v`. -/
private theorem braidedNilpotent_prime_split_subcats_lift :
    ∀ n : ℕ,
      ∀ {C : Type (max u v)} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
        [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
        [PivotalCategory C] [IsFiniteSemisimpleCategory C]
        [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
        [Fintype (SimpleClasses C)],
        IsNilpotentFusion C →
        (∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) →
        ∀ {p a M : ℕ}, Nat.Prime p → 1 ≤ a → 2 ≤ M → Nat.Coprime p M →
        n = p ^ a * M →
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = (n : ℝ) →
        ∃ (A B : ObjectProperty C) (_ : IsFusionSubcategory A) (_ : IsFusionSubcategory B),
          (let _ := fullSubcategoryRigidCategory A
           TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = ((p ^ a : ℕ) : ℝ)) ∧
          (let _ := fullSubcategoryRigidCategory B
           TauCeti.frobeniusPerronGlobalDim.{0} ℂ B.FullSubcategory = (M : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNil hpos p a M hp ha hM2 hcop hn hdim
    classical
    have hpa_ge2 : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hn_gt1 : 1 < n := by nlinarith only [hn, hpa_ge2, hM2]
    have hdim_gt1 : (1 : ℝ) < TauCeti.frobeniusPerronGlobalDim.{0} ℂ C := by
      rw [hdim]; exact_mod_cast hn_gt1
    have hU_gt1 : 1 < Nat.card (universalGradingGroup C) :=
      one_lt_card_universalGradingGroup_of_nilpotent hNil hdim_gt1
    let Cad := adjointSubcatProp C
    let _ := fullSubcategoryRigidCategory Cad; let _ := fullSubcategoryPivotalCategory Cad
    have hNil_ad : IsNilpotentFusion Cad.FullSubcategory :=
      isNilpotentFusion_fullSubcategory Cad hNil
    obtain ⟨d_ad, hd_ad⟩ := isWeaklyIntegral_of_isNilpotentFusion (k := ℂ) hNil_ad
    have hfac_real : (n : ℝ) = (Nat.card (universalGradingGroup C) : ℝ) * (d_ad : ℝ) := by
      rw [← hdim, frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint ℂ, hd_ad]
    have hfac_nat : n = Nat.card (universalGradingGroup C) * d_ad := by exact_mod_cast hfac_real
    have hU0 : Nat.card (universalGradingGroup C) ≠ 0 := by omega
    let c := (Nat.card (universalGradingGroup C)).factorization p
    have hpc_dvd_U : p ^ c ∣ Nat.card (universalGradingGroup C) :=
      Nat.ordProj_dvd (Nat.card (universalGradingGroup C)) p
    let K := Nat.card (universalGradingGroup C) / p ^ c
    have hU_eq : Nat.card (universalGradingGroup C) = p ^ c * K :=
      (Nat.mul_div_cancel' hpc_dvd_U).symm
    have hcop_pK : Nat.Coprime p K := by
      refine hp.coprime_iff_not_dvd.mpr fun hpK ↦ ?_
      have h1 : p ^ (c + 1) ∣ Nat.card (universalGradingGroup C) := by
        rw [hU_eq, pow_succ]; exact mul_dvd_mul_left (p ^ c) hpK
      have h2 := (hp.pow_dvd_iff_le_factorization hU0).mp h1; omega
    have hpc_dvd_n : p ^ c ∣ p ^ a * M := by
      rw [← hn, hfac_nat, hU_eq, mul_assoc]; exact dvd_mul_right _ _
    have hc_le_a : c ≤ a :=
      (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        ((hcop.pow_left c).dvd_of_dvd_mul_right hpc_dvd_n)
    have hK_dvd_n : K ∣ p ^ a * M := by
      rw [← hn, hfac_nat, hU_eq]; exact ⟨p ^ c * d_ad, by ring⟩
    have hK_dvd_M : K ∣ M := (hcop_pK.symm.pow_right a).dvd_of_dvd_mul_left hK_dvd_n
    have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hU_eq; omega
    have hMK_pos : 0 < M / K := Nat.div_pos (Nat.le_of_dvd (by omega) hK_dvd_M) hK_pos
    have hd_ad_eq : d_ad = p ^ (a - c) * (M / K) := by
      have h1 : p ^ c * K * d_ad = p ^ c * K * (p ^ (a - c) * (M / K)) := by
        calc p ^ c * K * d_ad = n := by rw [← hU_eq, ← hfac_nat]
          _ = p ^ a * M := hn
          _ = (p ^ c * p ^ (a - c)) * (K * (M / K)) := by
                rw [← pow_add, Nat.add_sub_of_le hc_le_a, Nat.mul_div_cancel' hK_dvd_M]
          _ = p ^ c * K * (p ^ (a - c) * (M / K)) := by ring
      exact mul_left_cancel₀ (by rw [← hU_eq]; omega) h1
    have hpos_sub : ∀ (P : ObjectProperty C) [IsFusionSubcategory P],
        let _ := fullSubcategoryRigidCategory P
        let _ := fullSubcategoryPivotalCategory P
        ∀ X : P.FullSubcategory,
          TauCeti.leftDim X =
            (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ P.FullSubcategory) :=
      fun P _ X ↦ by
        let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
        apply ObjectProperty.hom_ext
        rw [leftDim_fullSubcategory P X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq P ℂ X]
        rfl
    have hcop_pcK : Nat.Coprime (p ^ c) K := hcop_pK.pow_left c
    by_cases hc0 : c = 0
    · -- CASE 2: `c = 0`, so `2 ≤ K` and `Nat.Coprime p |U(C)|`
      have hU_eq_K : Nat.card (universalGradingGroup C) = K := by
        rw [hU_eq, hc0, pow_zero, one_mul]
      have hK2 : 2 ≤ K := by omega
      have hcop_pU : Nat.Coprime p (Nat.card (universalGradingGroup C)) := by
        rw [hU_eq_K]; exact hcop_pK
      have hd_ad_eq' : d_ad = p ^ a * (M / K) := by simpa [hc0] using hd_ad_eq
      have hd_ad_pos : 0 < d_ad := by rw [hd_ad_eq']; exact Nat.mul_pos (pow_pos hp.pos _) hMK_pos
      have hd_ad_lt : d_ad < n := by rw [hfac_nat]; exact lt_mul_of_one_lt_left hd_ad_pos hU_gt1
      have hAd_split :
          ∃ (Ap D : ObjectProperty C) (_ : IsFusionSubcategory Ap) (_ : IsFusionSubcategory D),
            Ap ≤ Cad ∧ D ≤ Cad ∧
            (let _ := fullSubcategoryRigidCategory Ap
             TauCeti.frobeniusPerronGlobalDim.{0} ℂ Ap.FullSubcategory = ((p ^ a : ℕ) : ℝ)) ∧
            (let _ := fullSubcategoryRigidCategory D
             TauCeti.frobeniusPerronGlobalDim.{0} ℂ D.FullSubcategory = ((M / K : ℕ) : ℝ)) := by
        by_cases hMK1 : M / K = 1
        · refine ⟨Cad, pointedSubgroupProp.{0} ℂ ⊥, inferInstance, inferInstance,
            le_rfl, pointedBot_le Cad, ?_, ?_⟩
          · dsimp only; rw [hd_ad, hd_ad_eq', hMK1, mul_one]
          · dsimp only; rw [hMK1, Nat.cast_one]; exact frobeniusPerronGlobalDim_pointedBot
        · have hMK2 : 2 ≤ M / K := by omega
          have hcop_pMK : Nat.Coprime p (M / K) :=
            hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hK_dvd_M)
          obtain ⟨Ap', D', hAp'_f, hD'_f, hAp'_d, hD'_d⟩ :=
            ih d_ad hd_ad_lt hNil_ad (hpos_sub Cad) hp ha hMK2 hcop_pMK hd_ad_eq' hd_ad
          let _ := hAp'_f; let _ := hD'_f
          refine ⟨pushSubcat Cad Ap', pushSubcat Cad D',
            isFusionSubcategory_pushSubcat Cad Ap', isFusionSubcategory_pushSubcat Cad D',
            pushSubcat_le Cad Ap', pushSubcat_le Cad D', ?_, ?_⟩
          · dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat Cad Ap']; exact hAp'_d
          · dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat Cad D']; exact hD'_d
      obtain ⟨Ap, D, hAp_f, hD_f, hAp_ad, hD_ad, hAp_dim, hD_dim⟩ := hAd_split
      let _ := hAp_f; let _ := hD_f
      by_cases ha1 : a = 1
      · -- Case 2a (`a = 1`): ruled out by `braidedNilpotent_not_prime_adjoint_split`
        have hcop_pMK : Nat.Coprime p (M / K) :=
          hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hK_dvd_M)
        have hdim' : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((p * M : ℕ) : ℝ) := by
          rw [hdim, hn, ha1, pow_one]
        have hAp_dim' : let _ := fullSubcategoryRigidCategory Ap
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ Ap.FullSubcategory = (p : ℝ) := by
          simpa [ha1] using hAp_dim
        have hCad_dim' : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
              ((p * (M / K) : ℕ) : ℝ) := by
          dsimp only; rw [hd_ad, hd_ad_eq', ha1, pow_one]
        exact False.elim (braidedNilpotent_not_prime_adjoint_split hNil hpos hp hcop hcop_pMK
          hcop_pU hdim' Ap D hAp_ad hD_ad hAp_dim' hD_dim hCad_dim')
      · -- Case 2b (`2 ≤ a`): de-equivariantize by a transparent boson `g ∈ A_p` of order `p`
        have ha2 : 2 ≤ a := by omega
        obtain ⟨g, _, hord, hg_trans, hg_bos⟩ :=
          exists_bosonic_transparent_prime_order hpos Ap hp ha hAp_dim hcop_pU (Or.inr ha2)
        have hn_eq_pE : n = p * (p ^ (a - 1) * M) := by
          rw [hn, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
        have hnE_lt : p ^ (a - 1) * M < n := by
          rw [hn_eq_pE]
          exact lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hp.pos _) (by omega)) hp.one_lt
        have hdim_fac : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C =
            ((p * (p ^ (a - 1) * M) : ℕ) : ℝ) := by rw [hdim, hn_eq_pE]
        obtain ⟨A, G, hA_f, hG_f, hA_d, hG_d⟩ :=
          deequiv_coprime_step hNil hpos hp (hcop.pow_left (a - 1)) hdim_fac g hord hg_trans hg_bos
            (fun hNilE hposE hdimE ↦
              ih (p ^ (a - 1) * M) hnE_lt hNilE hposE hp (by omega) hM2 hcop rfl hdimE)
        let _ := hA_f; let _ := hG_f
        have hA_dim : let _ := fullSubcategoryRigidCategory A
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = ((p ^ a : ℕ) : ℝ) := by
          dsimp only at hA_d ⊢; rw [hA_d, ← pow_succ', Nat.sub_add_cancel ha]
        have hG_dim : let _ := fullSubcategoryRigidCategory G
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ G.FullSubcategory = ((p ^ 1 * M : ℕ) : ℝ) := by
          dsimp only at hG_d ⊢; rw [hG_d, pow_one]
        have hpM_lt : p ^ 1 * M < n := by
          rw [hn, pow_one]
          exact Nat.mul_lt_mul_of_pos_right
            (calc p = p ^ 1 := (pow_one p).symm
              _ < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)) (by omega)
        let _ := fullSubcategoryRigidCategory G; let _ := fullSubcategoryPivotalCategory G
        obtain ⟨_, B', _, hB'_f, _, hB'_dim⟩ :=
          ih (p ^ 1 * M) hpM_lt (isNilpotentFusion_fullSubcategory G hNil)
            (hpos_sub G) hp le_rfl hM2 hcop rfl hG_dim
        let _ := hB'_f
        refine ⟨A, pushSubcat G B', inferInstance, isFusionSubcategory_pushSubcat G B',
          hA_dim, ?_⟩
        dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat G B']; exact hB'_dim
    · have hc1 : 1 ≤ c := by omega
      by_cases hK1 : K = 1
      · -- CASE 3: `1 ≤ c` and `K = 1`, so `|U(C)| = p ^ c` and `Nat.Coprime M |U(C)|`
        have hU_eq_pc : Nat.card (universalGradingGroup C) = p ^ c := by
          rw [hU_eq, hK1, mul_one]
        have hcop_MU : Nat.Coprime M (Nat.card (universalGradingGroup C)) := by
          rw [hU_eq_pc]; exact hcop.symm.pow_right c
        have hd_ad_eq' : d_ad = p ^ (a - c) * M := by simpa [hK1, Nat.div_one] using hd_ad_eq
        have hd_ad_pos : 0 < d_ad := by
          rw [hd_ad_eq']; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
        have hd_ad_lt : d_ad < n := by rw [hfac_nat]; exact lt_mul_of_one_lt_left hd_ad_pos hU_gt1
        have hAd_split :
            ∃ (A₀ Bad : ObjectProperty C) (_ : IsFusionSubcategory A₀)
              (_ : IsFusionSubcategory Bad),
              A₀ ≤ Cad ∧ Bad ≤ Cad ∧
              (let _ := fullSubcategoryRigidCategory A₀
               TauCeti.frobeniusPerronGlobalDim.{0} ℂ A₀.FullSubcategory =
                 ((p ^ (a - c) : ℕ) : ℝ)) ∧
              (let _ := fullSubcategoryRigidCategory Bad
               TauCeti.frobeniusPerronGlobalDim.{0} ℂ Bad.FullSubcategory = (M : ℝ)) := by
          by_cases hac0 : a - c = 0
          · refine ⟨pointedSubgroupProp.{0} ℂ ⊥, Cad, inferInstance, inferInstance,
              pointedBot_le Cad, le_rfl, ?_, ?_⟩
            · dsimp only; rw [hac0, pow_zero, Nat.cast_one]
              exact frobeniusPerronGlobalDim_pointedBot
            · dsimp only; rw [hd_ad, hd_ad_eq', hac0, pow_zero, one_mul]
          · have hac1 : 1 ≤ a - c := by omega
            obtain ⟨A₀', Bad', hA₀'_f, hBad'_f, hA₀'_d, hBad'_d⟩ :=
              ih d_ad hd_ad_lt hNil_ad (hpos_sub Cad) hp hac1 hM2 hcop hd_ad_eq' hd_ad
            let _ := hA₀'_f; let _ := hBad'_f
            refine ⟨pushSubcat Cad A₀', pushSubcat Cad Bad',
              isFusionSubcategory_pushSubcat Cad A₀', isFusionSubcategory_pushSubcat Cad Bad',
              pushSubcat_le Cad A₀', pushSubcat_le Cad Bad', ?_, ?_⟩
            · dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat Cad A₀']; exact hA₀'_d
            · dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat Cad Bad']; exact hBad'_d
        obtain ⟨A₀, Bad, hA₀_f, hBad_f, hA₀_ad, hBad_ad, hA₀_dim, hBad_dim⟩ := hAd_split
        let _ := hA₀_f; let _ := hBad_f
        by_cases hMp : Nat.Prime M
        · -- Case 3a (`Nat.Prime M`): ruled out by `braidedNilpotent_not_prime_adjoint_split`
          have hdim' : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((M * p ^ a : ℕ) : ℝ) := by
            rw [hdim, hn, Nat.mul_comm]
          have hCad_dim' : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
              TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
                ((M * p ^ (a - c) : ℕ) : ℝ) := by
            dsimp only; rw [hd_ad, hd_ad_eq', Nat.mul_comm]
          exact False.elim (braidedNilpotent_not_prime_adjoint_split hNil hpos hMp
            (hcop.symm.pow_right a) (hcop.symm.pow_right (a - c)) hcop_MU hdim'
            Bad A₀ hBad_ad hA₀_ad hBad_dim hA₀_dim hCad_dim')
        · -- Case 3b (`¬ Nat.Prime M`): de-equivariantize by a transparent boson of order `q ∣ M`
          obtain ⟨q, b, M', hq, hb, hcop_qM', hM_eq, hcase, hq_lt_M⟩ :=
            exists_prime_pow_factor_of_not_prime hM2 hMp
          have hq_dvd_M : q ∣ M := by
            rw [hM_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) M'
          have hcop_qU : Nat.Coprime q (Nat.card (universalGradingGroup C)) :=
            hcop_MU.coprime_dvd_left hq_dvd_M
          have hcop_pq : Nat.Coprime p q := hcop.coprime_dvd_right hq_dvd_M
          have hBq_ex : ∃ (Bq : ObjectProperty C) (_ : IsFusionSubcategory Bq),
              let _ := fullSubcategoryRigidCategory Bq
              TauCeti.frobeniusPerronGlobalDim.{0} ℂ Bq.FullSubcategory = ((q ^ b : ℕ) : ℝ) := by
            by_cases hM'1 : M' = 1
            · refine ⟨Bad, inferInstance, ?_⟩; dsimp only; rw [hBad_dim, hM_eq, hM'1, mul_one]
            · have hM'0 : M' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hM_eq; omega
              have hM'2 : 2 ≤ M' := by omega
              have hM_lt_n : M < n := by
                rw [hn]; exact lt_mul_of_one_lt_left (by omega) (by omega : 1 < p ^ a)
              let _ := fullSubcategoryRigidCategory Bad
              let _ := fullSubcategoryPivotalCategory Bad
              obtain ⟨Bq', _, hBq'_f, _, hBq'_dim, _⟩ :=
                ih M hM_lt_n (isNilpotentFusion_fullSubcategory Bad hNil) (hpos_sub Bad)
                  hq hb hM'2 hcop_qM' hM_eq hBad_dim
              let _ := hBq'_f
              refine ⟨pushSubcat Bad Bq', isFusionSubcategory_pushSubcat Bad Bq', ?_⟩
              dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat Bad Bq']; exact hBq'_dim
          obtain ⟨Bq, hBq_f, hBq_dim⟩ := hBq_ex
          let _ := hBq_f
          obtain ⟨g, _, hord, hg_trans, hg_bos⟩ :=
            exists_bosonic_transparent_prime_order hpos Bq hq hb hBq_dim hcop_qU hcase
          let Mq := M / q
          have hqMq : q * Mq = M := Nat.mul_div_cancel' hq_dvd_M
          have hMq2 : 2 ≤ Mq := by
            by_contra hle
            have hle1 : q * Mq ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
            omega
          have hn_eq_qE : n = q * (p ^ a * Mq) := by rw [hn, ← hqMq]; ring
          have hnE_lt : p ^ a * Mq < n := by
            rw [hn_eq_qE]
            exact lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hp.pos _) (by omega)) hq.one_lt
          have hdim_fac : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C =
              ((q * (p ^ a * Mq) : ℕ) : ℝ) := by rw [hdim, hn_eq_qE]
          have hcop_pMq : Nat.Coprime p Mq := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hq_dvd_M)
          obtain ⟨G, B, hG_f, hB_f, hG_d, hB_d⟩ :=
            deequiv_coprime_step hNil hpos hq (hcop_pMq.pow_left a) hdim_fac g hord hg_trans hg_bos
              (fun hNilE hposE hdimE ↦
                ih (p ^ a * Mq) hnE_lt hNilE hposE hp ha hMq2 hcop_pMq rfl hdimE)
          let _ := hG_f; let _ := hB_f
          have hB_dim : let _ := fullSubcategoryRigidCategory B
              TauCeti.frobeniusPerronGlobalDim.{0} ℂ B.FullSubcategory = (M : ℝ) := by
            dsimp only at hB_d ⊢; rw [hB_d, hqMq]
          have hG_dim : let _ := fullSubcategoryRigidCategory G
              TauCeti.frobeniusPerronGlobalDim.{0} ℂ G.FullSubcategory = ((p ^ a * q : ℕ) : ℝ) := by
            dsimp only at hG_d ⊢; rw [hG_d, Nat.mul_comm]
          have hpaq_lt : p ^ a * q < n := by
            rw [hn]; exact Nat.mul_lt_mul_of_pos_left hq_lt_M (pow_pos hp.pos _)
          let _ := fullSubcategoryRigidCategory G; let _ := fullSubcategoryPivotalCategory G
          obtain ⟨A', _, hA'_f, _, hA'_dim, _⟩ :=
            ih (p ^ a * q) hpaq_lt (isNilpotentFusion_fullSubcategory G hNil)
              (hpos_sub G) hp ha hq.two_le hcop_pq rfl hG_dim
          let _ := hA'_f
          refine ⟨pushSubcat G A', B, isFusionSubcategory_pushSubcat G A', inferInstance,
            ?_, hB_dim⟩
          dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat G A']; exact hA'_dim
      · -- CASE 1: `1 ≤ c` and `2 ≤ K` — both graded subgroups are proper!
        have hK2 : 2 ≤ K := by omega
        obtain ⟨Hp, hHp_card⟩ :=
          exists_subgroup_card_eq_of_coprime universalGradingGroup_mul_comm hU_eq hcop_pcK
        obtain ⟨HK, hHK_card⟩ :=
          exists_subgroup_card_eq_of_coprime universalGradingGroup_mul_comm
            (by rw [hU_eq, mul_comm]) hcop_pcK.symm
        let C1 := gradedSubgroupProp Hp; let C2 := gradedSubgroupProp HK
        let _ := fullSubcategoryRigidCategory C1; let _ := fullSubcategoryRigidCategory C2
        let _ := fullSubcategoryPivotalCategory C1; let _ := fullSubcategoryPivotalCategory C2
        have hC1_dim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C1.FullSubcategory =
            ((p ^ a * (M / K) : ℕ) : ℝ) := by
          rw [frobeniusPerronGlobalDim_gradedSubgroupProp Hp, hHp_card, hd_ad, hd_ad_eq]
          have hnat : p ^ c * (p ^ (a - c) * (M / K)) = p ^ a * (M / K) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hc_le_a]
          rw [← Nat.cast_mul, hnat]
        have hC2_dim : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C2.FullSubcategory =
            ((p ^ (a - c) * M : ℕ) : ℝ) := by
          rw [frobeniusPerronGlobalDim_gradedSubgroupProp HK, hHK_card, hd_ad, hd_ad_eq]
          have hnat : K * (p ^ (a - c) * (M / K)) = p ^ (a - c) * M := by
            calc K * (p ^ (a - c) * (M / K)) = p ^ (a - c) * (K * (M / K)) := by ring
              _ = p ^ (a - c) * M := by rw [Nat.mul_div_cancel' hK_dvd_M]
          rw [← Nat.cast_mul, hnat]
        have hA_ex : ∃ (A : ObjectProperty C) (_ : IsFusionSubcategory A),
            let _ := fullSubcategoryRigidCategory A
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = ((p ^ a : ℕ) : ℝ) := by
          by_cases hMK1 : M / K = 1
          · refine ⟨C1, inferInstance, ?_⟩; dsimp only; simpa [hMK1] using hC1_dim
          · have hMK2 : 2 ≤ M / K := by omega
            have hMK_lt : M / K < M := Nat.div_lt_self (by omega) (by omega)
            have hlt : p ^ a * (M / K) < n := by
              rw [hn]; exact Nat.mul_lt_mul_of_pos_left hMK_lt (pow_pos hp.pos _)
            have hcop_pMK : Nat.Coprime p (M / K) :=
              hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hK_dvd_M)
            obtain ⟨A', _, hA'_f, _, hA'_dim, _⟩ :=
              ih (p ^ a * (M / K)) hlt (isNilpotentFusion_fullSubcategory C1 hNil)
                (hpos_sub C1) hp ha hMK2 hcop_pMK rfl hC1_dim
            let _ := hA'_f
            refine ⟨pushSubcat C1 A', isFusionSubcategory_pushSubcat C1 A', ?_⟩
            dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat C1 A']; exact hA'_dim
        have hB_ex : ∃ (B : ObjectProperty C) (_ : IsFusionSubcategory B),
            let _ := fullSubcategoryRigidCategory B
            TauCeti.frobeniusPerronGlobalDim.{0} ℂ B.FullSubcategory = (M : ℝ) := by
          by_cases hac0 : a - c = 0
          · refine ⟨C2, inferInstance, ?_⟩; dsimp only; simpa [hac0] using hC2_dim
          · have hac1 : 1 ≤ a - c := by omega
            have hlt : p ^ (a - c) * M < n := by
              rw [hn]
              exact Nat.mul_lt_mul_of_pos_right
                (Nat.pow_lt_pow_right hp.one_lt (by omega)) (by omega)
            obtain ⟨_, B', _, hB'_f, _, hB'_dim⟩ :=
              ih (p ^ (a - c) * M) hlt (isNilpotentFusion_fullSubcategory C2 hNil)
                (hpos_sub C2) hp hac1 hM2 hcop rfl hC2_dim
            let _ := hB'_f
            refine ⟨pushSubcat C2 B', isFusionSubcategory_pushSubcat C2 B', ?_⟩
            dsimp only; rw [frobeniusPerronGlobalDim_pushSubcat C2 B']; exact hB'_dim
        obtain ⟨A, hA_f, hA_dim⟩ := hA_ex
        obtain ⟨B, hB_f, hB_dim⟩ := hB_ex
        exact ⟨A, B, hA_f, hB_f, hA_dim, hB_dim⟩

end MainInduction

/-! ### 5. Main Prime-Power Factorization Theorem in Arbitrary Universes -/

section MainTheorem

/-- **Drinfeld–Gelaki–Nikshych–Ostrik prime factorization** (`[DGNO10, Theorem 1.1]`) assuming the
canonical positive spherical pivotal structure (`leftDim X = FPdim(X) • 𝟙`): every braided
nilpotent complex fusion category of Frobenius–Perron dimension `p ^ a * M` (`p` prime,
`Nat.Coprime p M`) decomposes as a braided `ℂ`-linear additive Deligne tensor product
`DeligneProd ℂ C_p C_cop ≌ C` with `IsPFusion ℂ C_p p`, `IsNilpotentFusion C_cop`,
`FPdim(C_p) = p ^ a`, and `FPdim(C_cop) = M`. -/
theorem braidedNilpotent_prime_split_of_hpos
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
    [Fintype (SimpleClasses C)]
    (hNil : IsNilpotentFusion C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {p a M : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p M)
    (hdim : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    ∃ (C_p : Type u) (_ : Category.{v} C_p) (_ : Abelian C_p) (_ : Linear ℂ C_p)
      (_ : MonoidalCategory C_p) (_ : MonoidalPreadditive C_p) (_ : MonoidalLinear ℂ C_p)
      (_ : BraidedCategory C_p) (_ : RigidCategory C_p)
      (_ : IsFiniteSemisimpleCategory C_p) (_ : ∀ X Y : C_p, FiniteDimensional ℂ (X ⟶ Y))
      (_ : Simple (𝟙_ C_p)) (_ : EssentiallySmall.{0} C_p) (_ : Fintype (SimpleClasses C_p))
      (C_cop : Type u) (_ : Category.{v} C_cop) (_ : Abelian C_cop) (_ : Linear ℂ C_cop)
      (_ : MonoidalCategory C_cop) (_ : MonoidalPreadditive C_cop) (_ : MonoidalLinear ℂ C_cop)
      (_ : BraidedCategory C_cop) (_ : RigidCategory C_cop)
      (_ : IsFiniteSemisimpleCategory C_cop) (_ : ∀ X Y : C_cop, FiniteDimensional ℂ (X ⟶ Y))
      (_ : Simple (𝟙_ C_cop)) (_ : EssentiallySmall.{0} C_cop) (_ : Fintype (SimpleClasses C_cop))
      (e : DeligneProd ℂ C_p C_cop ≌ C),
      ∃ (_ : e.functor.Additive) (_ : Functor.Linear ℂ e.functor) (_ : e.functor.Braided),
        IsPFusion.{0} ℂ C_p p ∧
          IsNilpotentFusion C_cop ∧
          TauCeti.frobeniusPerronGlobalDim.{0} ℂ C_p = ((p ^ a : ℕ) : ℝ) ∧
          TauCeti.frobeniusPerronGlobalDim.{0} ℂ C_cop = (M : ℝ) := by
  classical
  let _ : EssentiallySmall.{0} C := essentiallySmall_zero_of_fusion
  have hfp_eq : ∀ X : C,
      TauCeti.frobeniusPerronDim.{0} ℂ X = TauCeti.frobeniusPerronDim.{w'} ℂ X := fun X ↦
    frobeniusPerronDim_map_of_monoidal.{0, w'} ℂ (𝟭 C) X
  have hpos₀ : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C) := fun X ↦ by
    rw [hpos X, hfp_eq X]
  have hdim₀ : TauCeti.frobeniusPerronGlobalDim.{0} ℂ C = ((p ^ a * M : ℕ) : ℝ) := by
    rw [← hdim, frobeniusPerronGlobalDim_def, frobeniusPerronGlobalDim_def]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hfp_eq S.repr]
  have hM_pos : 0 < M := by
    have h1 := one_le_frobeniusPerronGlobalDim.{0} ℂ (C := C)
    rw [hdim₀] at h1
    have h2 : 1 ≤ p ^ a * M := by exact_mod_cast h1
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h2; omega
  have hAB : ∃ (A B : ObjectProperty C) (_ : IsFusionSubcategory A) (_ : IsFusionSubcategory B),
      (let _ := fullSubcategoryRigidCategory A
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = ((p ^ a : ℕ) : ℝ)) ∧
      (let _ := fullSubcategoryRigidCategory B
       TauCeti.frobeniusPerronGlobalDim.{0} ℂ B.FullSubcategory = (M : ℝ)) := by
    let TopP : ObjectProperty C := simpleSetObjProp Set.univ
    have hTopP_fus : IsFusionSubcategory TopP := by
      rw [isFusionSubcategory_simpleSetObjProp_iff]
      exact ⟨trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
    have hTopP_dim : let _ := fullSubcategoryRigidCategory TopP
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ TopP.FullSubcategory =
          TauCeti.frobeniusPerronGlobalDim.{0} ℂ C := by
      let _ := fullSubcategoryRigidCategory TopP; dsimp only
      rw [frobeniusPerronGlobalDim_fullSubcategory TopP ℂ, frobeniusPerronGlobalDim_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp [TopP]
    by_cases ha0 : a = 0
    · refine ⟨pointedSubgroupProp.{0} ℂ ⊥, TopP, inferInstance, hTopP_fus, ?_, ?_⟩
      · dsimp only; rw [ha0, pow_zero, Nat.cast_one]; exact frobeniusPerronGlobalDim_pointedBot
      · dsimp only; rw [hTopP_dim, hdim₀, ha0, pow_zero, one_mul]
    · by_cases hM1 : M = 1
      · refine ⟨TopP, pointedSubgroupProp.{0} ℂ ⊥, hTopP_fus, inferInstance, ?_, ?_⟩
        · dsimp only; rw [hTopP_dim, hdim₀, hM1, mul_one]
        · dsimp only; rw [hM1, Nat.cast_one]; exact frobeniusPerronGlobalDim_pointedBot
      · have ha1 : 1 ≤ a := by omega
        have hM2 : 2 ≤ M := by omega
        let L := ObjLift.{v} C
        let _ : Finite (SimpleClasses L) :=
          Finite.of_equiv _ (SimpleClasses.equiv (objLiftEquiv.{v} C)).symm
        let _ : Fintype (SimpleClasses L) := Fintype.ofFinite _
        let _ : EssentiallySmall.{0} L := essentiallySmall_zero_of_fusion
        have hNilL : IsNilpotentFusion L := isNilpotentFusion_objLift.{v} hNil
        have hposL : ∀ X : L,
            TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ L) := fun X ↦ by
          rw [leftDim_objLift, hpos₀ X.down]
          have hd : TauCeti.frobeniusPerronDim.{0} ℂ X =
              TauCeti.frobeniusPerronDim.{0} ℂ X.down :=
            (frobeniusPerronDim_map_of_monoidal ℂ (objLiftEquiv.{v} C).functor X).symm
          rw [hd]; rfl
        have hdimL : TauCeti.frobeniusPerronGlobalDim.{0} ℂ L = ((p ^ a * M : ℕ) : ℝ) := by
          rw [frobeniusPerronGlobalDim_eq_of_monoidal_equivalence.{0, 0} ℂ (objLiftEquiv.{v} C),
            hdim₀]
        obtain ⟨AL, BL, hAL_f, hBL_f, hAL_dim, hBL_dim⟩ :=
          braidedNilpotent_prime_split_subcats_lift (p ^ a * M) hNilL hposL hp ha1 hM2 hcop rfl
            hdimL
        let _ := hAL_f; let _ := hBL_f
        refine ⟨pullDownSubcat.{v} AL, pullDownSubcat.{v} BL,
          isFusionSubcategory_pullDownSubcat.{v} AL,
          isFusionSubcategory_pullDownSubcat.{v} BL, ?_, ?_⟩
        · dsimp only; rw [frobeniusPerronGlobalDim_pullDownSubcat.{v} AL]; exact hAL_dim
        · dsimp only; rw [frobeniusPerronGlobalDim_pullDownSubcat.{v} BL]; exact hBL_dim
  obtain ⟨A, B, hA_f, hB_f, hA_dim, hB_dim⟩ := hAB
  let _ := hA_f; let _ := hB_f
  let _ := fullSubcategoryRigidCategory A; let _ := fullSubcategoryRigidCategory B
  let _ : EssentiallySmall.{0} A.FullSubcategory := essentiallySmall_zero_of_fusion
  let _ : EssentiallySmall.{0} B.FullSubcategory := essentiallySmall_zero_of_fusion
  obtain ⟨e, _, hadd, hlin, hbr, _⟩ :=
    coprimeDeligneEquiv hpos₀ A B (hcop.pow_left a) hA_dim hB_dim hdim₀.symm
  refine ⟨A.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    B.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    e, hadd, hlin, hbr, ⟨hp, a, hA_dim⟩, isNilpotentFusion_fullSubcategory B hNil,
    hA_dim, hB_dim⟩

end MainTheorem

end PaperLib.CategoryTheory

end

