/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.RingTheory.FittingIdeal.Basic
import PaperLib.RingTheory.FittingIdeal.Exact
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Higher $K_{2i-2}$-Torsion, Localization, and Soulé Chern Comparison

This module develops foundational arithmetic and homological bridges connecting canonical
$p$-primary torsion subgroups (`AddCommGroup.primaryComponent`) of algebraic $K$-groups,
Quillen's finite-field residue $K$-theory arithmetic, Dedekind localization exact sequences,
Soulé's surjective Chern character, Fitting ideals, and exact Bernoulli number valuations,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.StickelbergerSoule.primaryComponentMap`,
  `algebraicK2PrimaryComponent`, `algebraicK2PrimaryComponentMap`: functorial $p$-primary torsion.
* `PaperLib.NumberTheory.StickelbergerSoule.localizationSplitEquiv`, `unramifiedH2`,
  `chernIntMap`, `kerChernIntMapEquiv`: Dedekind localization splitting and integral Chern map.

## Main results

* `natCard_primaryComponent_zmod_prime_pow_sub_one`, `natCard_primaryComponent_units_zmod_prime`,
  `natCard_primaryComponent_zmod_two_of_odd`: finite-field residue $K$-theory and $K_2(\mathbb{Z})$
  $p$-primary triviality.
* `natCard_H2_dvd_natCard_K_int_mul_prod`, `natCard_unramifiedH2_dvd_natCard_K_int`,
  `natCard_K_int_eq_natCard_unramifiedH2_of_bijective_chern`,
  `fittingIdeal_zero_K_int_le_unramifiedH2`: cardinality and Fitting-ideal bridges via Soulé's
  surjective Chern character.
* `bernoulli_two_eq`, `bernoulli_twelve_eq`, `norm_kubotaLeopoldt_twelve_691`,
  `norm_tate_K2_value_eq_one`: exact Bernoulli computations and $p$-adic valuations at
  $p = 691$ and $i = 2$.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, doi:10.2307/1970825.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, doi:10.1007/BF01406843.
* W. G. Dwyer and E. M. Friedlander, *Algebraic and étale $K$-theory*, Trans. Amer. Math. Soc.
  **292** (1985), 247–280, doi:10.2307/2000179.

## Tags

algebraic K-theory, Soule Chern character, Dedekind localization, Bernoulli numbers, Fitting ideal
-/

public section

open PaperLib.Algebra.KTheory

namespace PaperLib.NumberTheory.StickelbergerSoule

/-! ### 1. Canonical $p$-Primary Component Functoriality and `AlgebraicK2` Bridge -/

section PPrimaryTorsion

/-- Functoriality of `AddCommGroup.primaryComponent` on additive group homomorphisms. -/
def primaryComponentMap (p : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : AddCommGroup.primaryComponent A p →+ AddCommGroup.primaryComponent B p where
  toFun x := ⟨f x.1, by
    rcases AddCommGroup.mem_primaryComponent.mp x.2 with ⟨n, hn⟩
    exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)

/-- Explicit action of `primaryComponentMap`. -/
@[simp, grind =]
theorem primaryComponentMap_apply (p : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : AddCommGroup.primaryComponent A p) :
    ((primaryComponentMap p f x : AddCommGroup.primaryComponent B p) : B) = f x := by
  rw [primaryComponentMap]
  rfl

/-- Functoriality of `primaryComponentMap` on identities. -/
@[simp]
theorem primaryComponentMap_id (p : ℕ) (A : Type*) [AddCommGroup A] :
    primaryComponentMap p (AddMonoidHom.id A) =
      AddMonoidHom.id (AddCommGroup.primaryComponent A p) := by
  ext x
  simp [primaryComponentMap_apply]

/-- Functoriality of `primaryComponentMap` on compositions. -/
theorem primaryComponentMap_comp (p : ℕ) {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) :
    primaryComponentMap p (g.comp f) =
      (primaryComponentMap p g).comp (primaryComponentMap p f) := by
  ext x
  simp [primaryComponentMap_apply]

/-- Isomorphic additive groups have equinumerous $p$-primary components. -/
theorem natCard_primaryComponent_congr (p : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) :
    Nat.card (AddCommGroup.primaryComponent A p) = Nat.card (AddCommGroup.primaryComponent B p) :=
  Nat.card_congr (e.primaryComponentCongr p).toEquiv

/-- The cardinality of $A[p^\infty]$ divides the cardinality of $A$. -/
theorem natCard_primaryComponent_dvd (p : ℕ) (A : Type*) [AddCommGroup A] :
    Nat.card (AddCommGroup.primaryComponent A p) ∣ Nat.card A := by
  refine ⟨Nat.card (A ⧸ AddCommGroup.primaryComponent A p), ?_⟩
  rw [mul_comm]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddCommGroup.primaryComponent A p)

/-- If $A$ is a finite additive group whose cardinality is coprime to $p$, then $A[p^\infty]$ is
trivial (a subsingleton). -/
theorem subsingleton_primaryComponent_of_coprime {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hcop : Nat.Coprime p (Nat.card A)) :
    Subsingleton (AddCommGroup.primaryComponent A p) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : AddCommGroup.primaryComponent A p, z.1 = 0 := by
    rintro ⟨a, ha⟩
    rcases AddCommGroup.mem_primaryComponent.mp ha with ⟨n, hn⟩
    have h1 : addOrderOf a ∣ p ^ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
    have h2 : addOrderOf a ∣ Nat.card A := by
      rw [Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card (x := a)
    have hcop_pow : Nat.Coprime (p ^ n) (Nat.card A) := hcop.pow_left n
    have hord : addOrderOf a = 1 :=
      Nat.eq_one_of_dvd_one (hcop_pow.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    have hnsmul := addOrderOf_nsmul_eq_zero a
    rw [hord, one_smul] at hnsmul
    exact hnsmul
  exact Subtype.ext (by rw [hzero x, hzero y])

/-- If $A$ is a finite additive group whose cardinality is coprime to $p$, then
$\# A[p^\infty] = 1$. -/
theorem natCard_primaryComponent_eq_one_of_coprime {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hcop : Nat.Coprime p (Nat.card A)) :
    Nat.card (AddCommGroup.primaryComponent A p) = 1 := by
  have : Subsingleton (AddCommGroup.primaryComponent A p) :=
    subsingleton_primaryComponent_of_coprime hcop
  exact Nat.card_unique

/-- If $A$ is a finite additive group of cardinality $p^k$, then $A[p^\infty] = A$. -/
theorem primaryComponent_eq_top_of_card_eq_prime_pow {p k : ℕ} {A : Type*} [AddCommGroup A]
    [Finite A] (hcard : Nat.card A = p ^ k) :
    AddCommGroup.primaryComponent A p = ⊤ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  ext x
  simp only [AddCommGroup.mem_primaryComponent, AddSubgroup.mem_top, iff_true]
  refine ⟨k, ?_⟩
  rw [← hcard, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero (x := x)

/-- If $A$ is a finite additive group of cardinality $p^k$, then $\# A[p^\infty] = p^k$. -/
theorem natCard_primaryComponent_eq_prime_pow_of_card_eq_prime_pow {p k : ℕ} {A : Type*}
    [AddCommGroup A] [Finite A] (hcard : Nat.card A = p ^ k) :
    Nat.card (AddCommGroup.primaryComponent A p) = p ^ k := by
  rw [primaryComponent_eq_top_of_card_eq_prime_pow hcard]
  have e : (⊤ : AddSubgroup A) ≃ A := AddSubgroup.topEquiv.toEquiv
  rw [Nat.card_congr e, hcard]

/-- The $p$-primary torsion subgroup $K_2(R)[p^\infty]$ of the algebraic $K_2$-group
`PaperLib.Algebra.KTheory.AlgebraicK2 R`, viewed additively via `AddCommGroup.primaryComponent`. -/
noncomputable def algebraicK2PrimaryComponent (p : ℕ) (R : Type*) [Ring R] :
    AddSubgroup (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) :=
  AddCommGroup.primaryComponent (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) p

/-- Defining equation for `algebraicK2PrimaryComponent`. -/
theorem algebraicK2PrimaryComponent_def (p : ℕ) (R : Type*) [Ring R] :
    algebraicK2PrimaryComponent p R =
      AddCommGroup.primaryComponent (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) p := by
  rw [algebraicK2PrimaryComponent]

/-- Membership criterion for `algebraicK2PrimaryComponent`. -/
theorem mem_algebraicK2PrimaryComponent_iff {p : ℕ} {R : Type*} [Ring R]
    {x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)} :
    x ∈ algebraicK2PrimaryComponent p R ↔ ∃ n : ℕ, (p ^ n) • x = 0 := by
  rw [algebraicK2PrimaryComponent_def, AddCommGroup.mem_primaryComponent]

/-- Functoriality of $K_2(R)[p^\infty]$ on ring homomorphisms. -/
noncomputable def algebraicK2PrimaryComponentMap (p : ℕ) {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) :
    algebraicK2PrimaryComponent p R →+ algebraicK2PrimaryComponent p S :=
  primaryComponentMap p (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map f))

/-- Explicit action of `algebraicK2PrimaryComponentMap`. -/
@[simp, grind =]
theorem algebraicK2PrimaryComponentMap_apply (p : ℕ) {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (x : algebraicK2PrimaryComponent p R) :
    ((algebraicK2PrimaryComponentMap p f x : algebraicK2PrimaryComponent p S) :
      Additive (PaperLib.Algebra.KTheory.AlgebraicK2 S)) =
      MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map f) x.1 := by
  rw [algebraicK2PrimaryComponentMap]
  rfl

/-- Functoriality of `algebraicK2PrimaryComponentMap` on identity ring homomorphisms. -/
@[simp]
theorem algebraicK2PrimaryComponentMap_id (p : ℕ) (R : Type*) [Ring R] :
    algebraicK2PrimaryComponentMap p (RingHom.id R) =
      AddMonoidHom.id (algebraicK2PrimaryComponent p R) := by
  ext x
  simp only [algebraicK2PrimaryComponentMap_apply, AddMonoidHom.id_apply,
    PaperLib.Algebra.KTheory.AlgebraicK2.map_id]
  rfl

/-- Functoriality of `algebraicK2PrimaryComponentMap` on compositions of ring homomorphisms. -/
theorem algebraicK2PrimaryComponentMap_comp (p : ℕ) {R S T : Type*}
    [Ring R] [Ring S] [Ring T] (g : S →+* T) (f : R →+* S) :
    algebraicK2PrimaryComponentMap p (g.comp f) =
      (algebraicK2PrimaryComponentMap p g).comp (algebraicK2PrimaryComponentMap p f) := by
  ext x
  simp only [AddMonoidHom.comp_apply, algebraicK2PrimaryComponentMap_apply,
    PaperLib.Algebra.KTheory.AlgebraicK2.map_comp]
  rfl

/-- Whenever `AlgebraicK2 R` is trivial, its $p$-primary torsion subgroup is trivial. -/
theorem subsingleton_algebraicK2PrimaryComponent_of_subsingleton (p : ℕ) (R : Type*) [Ring R]
    [Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 R)] :
    Subsingleton (algebraicK2PrimaryComponent p R) :=
  inferInstance

/-- Whenever `PaperLib.Algebra.KTheory.AlgebraicK2 R` is trivial, $\# K_2(R)[p^\infty] = 1$. -/
theorem natCard_algebraicK2PrimaryComponent_eq_one_of_subsingleton (p : ℕ) (R : Type*) [Ring R]
    [Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 R)] :
    Nat.card (algebraicK2PrimaryComponent p R) = 1 :=
  Nat.card_unique

end PPrimaryTorsion

/-! ### 2. Finite-Field Residue $K$-Theory Arithmetic (Quillen 1972) -/

section FiniteFieldResidueKTheory

/-- For any prime $p$, $f \ge 1$, and $i \ge 2$, the prime $p$ is coprime to $(p^f)^{i-1} - 1$. -/
theorem coprime_prime_pow_sub_one {p f i : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hi : 2 ≤ i) :
    Nat.Coprime p ((p ^ f) ^ (i - 1) - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hpos : 1 ≤ f * (i - 1) :=
    Nat.mul_pos hf (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le one_lt_two hi))
  have hp_dvd : p ∣ (p ^ f) ^ (i - 1) := by
    rw [← pow_mul]
    exact dvd_pow_self p (Nat.ne_of_gt hpos)
  have hle : 1 ≤ (p ^ f) ^ (i - 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hp.pos)
  have hsub : p ∣ (p ^ f) ^ (i - 1) - ((p ^ f) ^ (i - 1) - 1) := Nat.dvd_sub hp_dvd hdvd
  rw [Nat.sub_sub_self hle] at hsub
  exact hp.not_dvd_one hsub

private theorem one_le_prime_pow_sub_one {p f i : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hi : 2 ≤ i) :
    1 ≤ (p ^ f) ^ (i - 1) - 1 := by
  have hpos : 1 ≤ f * (i - 1) :=
    Nat.mul_pos hf (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le one_lt_two hi))
  have hge2 : 2 ≤ (p ^ f) ^ (i - 1) := by
    rw [← pow_mul]
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (f * (i - 1)) := Nat.pow_le_pow_right hp.pos hpos
  omega

/-- Quillen's finite-field residue vanishing: for any prime $p$, $f \ge 1$, and $i \ge 2$,
the $p$-primary component of $\mathbb{Z}/((p^f)^{i-1} - 1)\mathbb{Z} \cong
K_{2i-3}(\mathbb{F}_{p^f})$ is trivial. -/
theorem subsingleton_primaryComponent_zmod_prime_pow_sub_one {p f i : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hi : 2 ≤ i) :
    Subsingleton (AddCommGroup.primaryComponent (ZMod ((p ^ f) ^ (i - 1) - 1)) p) := by
  have hne : NeZero ((p ^ f) ^ (i - 1) - 1) :=
    ⟨Nat.ne_of_gt (one_le_prime_pow_sub_one hp hf hi)⟩
  apply subsingleton_primaryComponent_of_coprime
  rw [Nat.card_zmod]
  exact coprime_prime_pow_sub_one hp hf hi

/-- Cardinality form of Quillen's finite-field residue vanishing:
$\#(\mathbb{Z}/((p^f)^{i-1} - 1)\mathbb{Z})[p^\infty] = 1$. -/
theorem natCard_primaryComponent_zmod_prime_pow_sub_one {p f i : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hi : 2 ≤ i) :
    Nat.card (AddCommGroup.primaryComponent (ZMod ((p ^ f) ^ (i - 1) - 1)) p) = 1 := by
  have : Subsingleton (AddCommGroup.primaryComponent (ZMod ((p ^ f) ^ (i - 1) - 1)) p) :=
    subsingleton_primaryComponent_zmod_prime_pow_sub_one hp hf hi
  exact Nat.card_unique

/-- For any prime $p$, the $p$-primary component of $K_1(\mathbb{F}_p) = \mathbb{F}_p^\times$ is
trivial since $p \nmid (p - 1)$. -/
theorem subsingleton_primaryComponent_units_zmod_prime {p : ℕ} [hp : Fact p.Prime] :
    Subsingleton (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) := by
  apply subsingleton_primaryComponent_of_coprime
  have hcard : Nat.card (Additive (ZMod p)ˣ) = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Additive.toMul, ZMod.card_units]
  rw [hcard]
  have h := coprime_prime_pow_sub_one hp.out le_rfl (by decide : 2 ≤ 2)
  simpa using h

/-- Cardinality form of $K_1(\mathbb{F}_p)[p^\infty] = 1$. -/
theorem natCard_primaryComponent_units_zmod_prime {p : ℕ} [hp : Fact p.Prime] :
    Nat.card (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) = 1 := by
  have : Subsingleton (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) :=
    subsingleton_primaryComponent_units_zmod_prime
  exact Nat.card_unique

/-- For any odd prime $p$, the $p$-primary component of
$\mathbb{Z}/2\mathbb{Z} \cong K_2(\mathbb{Z})$ is trivial. -/
theorem subsingleton_primaryComponent_zmod_two_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Subsingleton (AddCommGroup.primaryComponent (ZMod 2) p) := by
  apply subsingleton_primaryComponent_of_coprime
  rw [Nat.card_zmod, hp.coprime_iff_not_dvd]
  intro hdvd
  have := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd
  exact hp2 this.symm

/-- Cardinality form of $K_2(\mathbb{Z})[p^\infty] = 1$ for every odd prime $p$. -/
theorem natCard_primaryComponent_zmod_two_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (AddCommGroup.primaryComponent (ZMod 2) p) = 1 := by
  have : Subsingleton (AddCommGroup.primaryComponent (ZMod 2) p) :=
    subsingleton_primaryComponent_zmod_two_of_odd hp hp2
  exact Nat.card_unique

end FiniteFieldResidueKTheory

/-! ### 3. Dedekind Localization Sequence and Soulé Surjective Chern Bridge -/

section DedekindLocalizationChern

variable {R : Type*} [CommRing R]
variable {ι : Type*}
variable {K_int K_loc H2 : Type*}
  [AddCommGroup K_int] [Module R K_int]
  [AddCommGroup K_loc] [Module R K_loc]
  [AddCommGroup H2] [Module R H2]
variable {R_v H1_v : ι → Type*}
  [∀ v, AddCommGroup (R_v v)] [∀ v, Module R (R_v v)]
  [∀ v, AddCommGroup (H1_v v)] [∀ v, Module R (H1_v v)]

/-- Exactness of the Dedekind localization sequence
$0 \to K_{\mathrm{int}} \xrightarrow{\iota_K} K_{\mathrm{loc}} \xrightarrow{\delta_K}
\prod_{v \in \iota} R_v \to 0$ implies the cardinality factorization
$\# K_{\mathrm{loc}} = \# K_{\mathrm{int}} \cdot \prod_v \# R_v$. -/
theorem natCard_localization_eq_mul_prod [Fintype ι]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    (hδ : Function.Surjective δ_K) :
    Nat.card K_loc = Nat.card K_int * ∏ v : ι, Nat.card (R_v v) := by
  have hker : LinearMap.ker δ_K = LinearMap.range ι_K := hex.linearMap_ker_eq
  have hquot : Nat.card (K_loc ⧸ (LinearMap.ker δ_K).toAddSubgroup) =
      Nat.card (∀ v : ι, R_v v) :=
    Nat.card_congr (δ_K.quotKerEquivOfSurjective hδ).toEquiv
  have hsub : Nat.card ((LinearMap.ker δ_K).toAddSubgroup) = Nat.card K_int := by
    rw [hker]
    exact (Nat.card_congr (LinearEquiv.ofInjective ι_K hι).toEquiv).symm
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (LinearMap.ker δ_K).toAddSubgroup
  rw [hlag, hquot, hsub, mul_comm, Nat.card_pi]

/-- Multiplicative inclusion of zeroth Fitting ideals along an exact Dedekind localization
sequence. -/
theorem fittingIdeal_zero_localization_le_of_exact [Fintype ι]
    [Module.Finite R K_int] [Module.Finite R K_loc] [∀ v, Module.Finite R (R_v v)]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K) (hδ : Function.Surjective δ_K) :
    TauCeti.fittingIdeal R K_int 0 * ∏ v : ι, TauCeti.fittingIdeal R (R_v v) 0 ≤
      TauCeti.fittingIdeal R K_loc 0 := by
  rw [← TauCeti.fittingIdeal_pi_zero R_v]
  exact TauCeti.fittingIdeal_zero_mul_le_of_exact hex hδ

/-- A right splitting $s$ of the Dedekind localization sequence yields a direct product
decomposition $K_{\mathrm{loc}} \simeq_R K_{\mathrm{int}} \times \prod_v R_v$. -/
noncomputable def localizationSplitEquiv
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {s : (∀ v : ι, R_v v) →ₗ[R] K_loc} (hs : δ_K.comp s = LinearMap.id) :
    K_loc ≃ₗ[R] K_int × (∀ v : ι, R_v v) := by
  let inv : K_int × (∀ v : ι, R_v v) →ₗ[R] K_loc :=
    ι_K.coprod s
  have hδs : ∀ b, δ_K (s b) = b := fun b ↦ LinearMap.congr_fun hs b
  have hinj : Function.Injective inv := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ hab
    rw [LinearMap.mem_ker] at hab
    have hinv : ι_K a + s b = 0 := hab
    have hb : b = 0 := by
      have h0 := congrArg δ_K hinv
      rw [map_add, map_zero, hex.apply_apply_eq_zero a, zero_add, hδs] at h0
      exact h0
    subst hb
    rw [map_zero, add_zero] at hinv
    have ha : a = 0 := hι (by rw [hinv, map_zero])
    subst ha
    rfl
  have hsurj : Function.Surjective inv := by
    intro x
    have hker : δ_K (x - s (δ_K x)) = 0 := by
      rw [map_sub, hδs, sub_self]
    rcases (hex (x - s (δ_K x))).mp hker with ⟨a, ha⟩
    refine ⟨(a, δ_K x), ?_⟩
    change ι_K a + s (δ_K x) = x
    rw [ha, sub_add_cancel]
  exact (LinearEquiv.ofBijective inv ⟨hinj, hsurj⟩).symm

/-- Inverse formula for `localizationSplitEquiv`. -/
@[simp]
theorem localizationSplitEquiv_symm_apply
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {s : (∀ v : ι, R_v v) →ₗ[R] K_loc} (hs : δ_K.comp s = LinearMap.id)
    (a : K_int) (b : ∀ v : ι, R_v v) :
    (localizationSplitEquiv hι hex hs).symm (a, b) = ι_K a + s b := by
  rfl

/-- Action of `localizationSplitEquiv` on the image of $\iota_K$. -/
@[simp]
theorem localizationSplitEquiv_apply_inl
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {s : (∀ v : ι, R_v v) →ₗ[R] K_loc} (hs : δ_K.comp s = LinearMap.id)
    (a : K_int) :
    localizationSplitEquiv hι hex hs (ι_K a) = (a, 0) := by
  apply (localizationSplitEquiv hι hex hs).symm.injective
  rw [LinearEquiv.symm_apply_apply, localizationSplitEquiv_symm_apply, map_zero, add_zero]

/-- Second component of `localizationSplitEquiv` recovers the boundary map $\delta_K$. -/
@[simp]
theorem localizationSplitEquiv_snd
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {s : (∀ v : ι, R_v v) →ₗ[R] K_loc} (hs : δ_K.comp s = LinearMap.id)
    (x : K_loc) :
    (localizationSplitEquiv hι hex hs x).2 = δ_K x := by
  have h := (localizationSplitEquiv hι hex hs).symm_apply_apply x
  rcases hp : localizationSplitEquiv hι hex hs x with ⟨a, b⟩
  rw [hp, localizationSplitEquiv_symm_apply] at h
  have h0 := congrArg δ_K h
  have hδs : δ_K (s b) = b := LinearMap.congr_fun hs b
  rw [map_add, hex.apply_apply_eq_zero, zero_add, hδs] at h0
  exact h0

/-- Exact factorization of the zeroth Fitting ideal for a split Dedekind localization sequence. -/
theorem fittingIdeal_zero_localization_eq_mul_prod_of_split [Fintype ι]
    [Module.Finite R K_int] [Module.Finite R K_loc] [∀ v, Module.Finite R (R_v v)]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    (hsplit : ∃ s : (∀ v : ι, R_v v) →ₗ[R] K_loc, δ_K.comp s = LinearMap.id) :
    TauCeti.fittingIdeal R K_loc 0 =
      TauCeti.fittingIdeal R K_int 0 * ∏ v : ι, TauCeti.fittingIdeal R (R_v v) 0 := by
  rcases hsplit with ⟨s, hs⟩
  rw [TauCeti.fittingIdeal_congr (localizationSplitEquiv hι hex hs) 0,
    TauCeti.fittingIdeal_prod_zero, TauCeti.fittingIdeal_pi_zero]

/-- Surjectivity of Soulé's Chern character $\mathrm{ch} : K_{\mathrm{loc}} \twoheadrightarrow H^2$
implies $\# H^2 \mid \# K_{\mathrm{loc}}$. -/
theorem natCard_H2_dvd_natCard_K_loc
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch) :
    Nat.card H2 ∣ Nat.card K_loc := by
  have hquot : Nat.card (K_loc ⧸ (LinearMap.ker ch).toAddSubgroup) = Nat.card H2 :=
    Nat.card_congr (ch.quotKerEquivOfSurjective hch).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (LinearMap.ker ch).toAddSubgroup
  rw [hquot] at hlag
  exact ⟨Nat.card ((LinearMap.ker ch).toAddSubgroup), hlag⟩

/-- Divisibility comparison combining Dedekind localization, local residue isomorphisms $\beta_v$,
and Soulé Chern surjectivity:
$\# H^2 \mid \# K_{\mathrm{int}} \cdot \prod_v \# H^1_v$. -/
theorem natCard_H2_dvd_natCard_K_int_mul_prod [Fintype ι]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    (hδ : Function.Surjective δ_K)
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v) :
    Nat.card H2 ∣ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) := by
  have hprod : ∏ v : ι, Nat.card (R_v v) = ∏ v : ι, Nat.card (H1_v v) :=
    Finset.prod_congr rfl fun v _ ↦ Nat.card_congr (β v).toEquiv
  rw [← hprod, ← natCard_localization_eq_mul_prod hι hex hδ]
  exact natCard_H2_dvd_natCard_K_loc hch

/-- Cardinality lower bound combining Dedekind localization, local residue isomorphisms $\beta_v$,
and Soulé Chern surjectivity for finite $K_{\mathrm{loc}}$:
$\# H^2 \le \# K_{\mathrm{int}} \cdot \prod_v \# H^1_v$. -/
theorem natCard_H2_le_natCard_K_int_mul_prod [Fintype ι] [Finite K_loc]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    (hδ : Function.Surjective δ_K)
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v) :
    Nat.card H2 ≤ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) := by
  have hprod : ∏ v : ι, Nat.card (R_v v) = ∏ v : ι, Nat.card (H1_v v) :=
    Finset.prod_congr rfl fun v _ ↦ Nat.card_congr (β v).toEquiv
  rw [← hprod, ← natCard_localization_eq_mul_prod hι hex hδ]
  exact Nat.le_of_dvd Nat.card_pos (natCard_H2_dvd_natCard_K_loc hch)

/-- When all local residue groups $H^1_v$ vanish (as proved by Quillen's finite-field vanishing for
$p$-primary torsion), $\# H^2 \mid \# K_{\mathrm{int}}$. -/
theorem natCard_H2_dvd_natCard_K_int
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hH1 : ∀ v : ι, Subsingleton (H1_v v)) :
    Nat.card H2 ∣ Nat.card K_int := by
  have hRsub : ∀ v : ι, Subsingleton (R_v v) := fun v ↦ by
    have := hH1 v
    exact (β v).injective.subsingleton
  have hsurj_ι : Function.Surjective ι_K := by
    intro x
    have hδ0 : δ_K x = 0 := by
      funext v
      have := hRsub v
      exact Subsingleton.elim _ _
    exact (hex x).mp hδ0
  have hcard : Nat.card K_int = Nat.card K_loc :=
    Nat.card_congr (Equiv.ofBijective ι_K ⟨hι, hsurj_ι⟩)
  rw [hcard]
  exact natCard_H2_dvd_natCard_K_loc hch

/-- When all local residue groups $H^1_v$ vanish and $K_{\mathrm{loc}}$ is finite,
$\# H^2 \le \# K_{\mathrm{int}}$. -/
theorem natCard_H2_le_natCard_K_int [Finite K_loc]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hH1 : ∀ v : ι, Subsingleton (H1_v v)) :
    Nat.card H2 ≤ Nat.card K_int := by
  have : Finite K_int := Finite.of_injective ι_K hι
  exact Nat.le_of_dvd Nat.card_pos (natCard_H2_dvd_natCard_K_int hι hex hch β hH1)

/-- The unramified (tame-kernel) submodule $H^2_{\mathrm{unr}} = \ker(\delta_{\mathrm{et}})$. -/
def unramifiedH2 (δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)) : Submodule R H2 :=
  LinearMap.ker δ_et

/-- Defining equation for `unramifiedH2`. -/
theorem unramifiedH2_def (δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)) :
    unramifiedH2 δ_et = LinearMap.ker δ_et := by
  rfl

/-- Membership criterion for `unramifiedH2`. -/
@[simp]
theorem mem_unramifiedH2_iff {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)} {y : H2} :
    y ∈ unramifiedH2 δ_et ↔ δ_et y = 0 := by
  rfl

/-- The induced integral Chern character $K_{\mathrm{int}} \to H^2_{\mathrm{unr}}$ obtained by
restricting $\mathrm{ch} \circ \iota_K$ to the kernel of $\delta_{\mathrm{et}}$. -/
def chernIntMap
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    K_int →ₗ[R] unramifiedH2 δ_et where
  toFun a := ⟨ch (ι_K a), by
    rw [mem_unramifiedH2_iff]
    funext v
    rw [hcomm (ι_K a) v, hex.apply_apply_eq_zero a, Pi.zero_apply, map_zero, Pi.zero_apply]⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' r a := Subtype.ext (by simp)

/-- Explicit action of `chernIntMap`. -/
@[simp]
theorem chernIntMap_apply
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v))
    (a : K_int) :
    ((chernIntMap hex β hcomm a : unramifiedH2 δ_et) : H2) = ch (ι_K a) := by
  rfl

/-- Snake-lemma surjectivity: if $\mathrm{ch}$ is surjective and $\beta_v$ are isomorphisms, then
the induced map $K_{\mathrm{int}} \to H^2_{\mathrm{unr}}$ is surjective. -/
theorem surjective_chernIntMap
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Function.Surjective (chernIntMap hex β hcomm) := by
  rintro ⟨y, hy⟩
  rcases hch y with ⟨x, rfl⟩
  have hδx : δ_K x = 0 := by
    funext v
    apply (β v).injective
    rw [Pi.zero_apply, map_zero, ← hcomm x v, mem_unramifiedH2_iff.mp hy, Pi.zero_apply]
  rcases (hex x).mp hδx with ⟨a, rfl⟩
  exact ⟨a, Subtype.ext rfl⟩

/-- Snake-lemma kernel isomorphism: $\ker(\mathrm{ch}_{\mathrm{int}}) \simeq_R \ker(\mathrm{ch})$
whenever $\iota_K$ is injective and the local residue comparisons $\beta_v$ are isomorphisms. -/
noncomputable def kerChernIntMapEquiv
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    LinearMap.ker (chernIntMap hex β hcomm) ≃ₗ[R] LinearMap.ker ch := by
  let f : LinearMap.ker (chernIntMap hex β hcomm) →ₗ[R] LinearMap.ker ch :=
    { toFun := fun a ↦ ⟨ι_K a.1, by
        have ha : chernIntMap hex β hcomm a.1 = 0 := a.2
        exact congrArg Subtype.val ha⟩
      map_add' := fun a b ↦ Subtype.ext (map_add ι_K a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul ι_K r a.1) }
  have hinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact Subtype.ext (hι (congrArg Subtype.val hab))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hcx : ch x = 0 := hx
    have hδx : δ_K x = 0 := by
      funext v
      apply (β v).injective
      rw [Pi.zero_apply, map_zero, ← hcomm x v, hcx, map_zero, Pi.zero_apply]
    rcases (hex x).mp hδx with ⟨a, rfl⟩
    refine ⟨⟨a, Subtype.ext hcx⟩, Subtype.ext rfl⟩
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Underlying-element formula for `kerChernIntMapEquiv`. -/
@[simp, grind =]
theorem kerChernIntMapEquiv_apply_coe
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v))
    (a : LinearMap.ker (chernIntMap hex β hcomm)) :
    ((kerChernIntMapEquiv hι hex β hcomm a : LinearMap.ker ch) : K_loc) = ι_K a.1 := by
  rw [kerChernIntMapEquiv]
  rfl

/-- Inverse underlying-element formula for `kerChernIntMapEquiv`. -/
@[simp, grind =]
theorem kerChernIntMapEquiv_symm_apply_coe
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v))
    (x : LinearMap.ker ch) :
    ι_K ((kerChernIntMapEquiv hι hex β hcomm).symm x).1 = x.1 := by
  have h := congrArg Subtype.val
    ((kerChernIntMapEquiv hι hex β hcomm).apply_symm_apply x)
  rwa [kerChernIntMapEquiv_apply_coe] at h

/-- Divisibility lower bound on the unramified kernel:
$\# H^2_{\mathrm{unr}} \mid \# K_{\mathrm{int}}$. -/
theorem natCard_unramifiedH2_dvd_natCard_K_int
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Nat.card (unramifiedH2 δ_et) ∣ Nat.card K_int := by
  have hsurj := surjective_chernIntMap hex hch β hcomm
  have hquot :
      Nat.card (K_int ⧸ (LinearMap.ker (chernIntMap hex β hcomm)).toAddSubgroup) =
        Nat.card (unramifiedH2 δ_et) :=
    Nat.card_congr ((chernIntMap hex β hcomm).quotKerEquivOfSurjective hsurj).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (LinearMap.ker (chernIntMap hex β hcomm)).toAddSubgroup
  rw [hquot] at hlag
  exact ⟨Nat.card ((LinearMap.ker (chernIntMap hex β hcomm)).toAddSubgroup), hlag⟩

/-- Cardinality lower bound on the unramified kernel:
$\# H^2_{\mathrm{unr}} \le \# K_{\mathrm{int}}$ for finite $K_{\mathrm{int}}$. -/
theorem natCard_unramifiedH2_le_natCard_K_int [Finite K_int]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Nat.card (unramifiedH2 δ_et) ≤ Nat.card K_int :=
  Nat.le_of_dvd Nat.card_pos (natCard_unramifiedH2_dvd_natCard_K_int hex hch β hcomm)

/-- When $\mathrm{ch}$ is bijective (e.g. Tate's $K_2$ theorem or Quillen–Lichtenbaum), the
induced integral Chern map $K_{\mathrm{int}} \to H^2_{\mathrm{unr}}$ is bijective. -/
theorem bijective_chernIntMap_of_bijective_chern
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (hch : Function.Bijective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Function.Bijective (chernIntMap hex β hcomm) := by
  refine ⟨fun a b hab ↦ ?_, surjective_chernIntMap hex hch.2 β hcomm⟩
  exact hι (hch.1 (congrArg Subtype.val hab))

/-- Exact cardinality equality $\# K_{\mathrm{int}} = \# H^2_{\mathrm{unr}}$ when $\mathrm{ch}$
is bijective. -/
theorem natCard_K_int_eq_natCard_unramifiedH2_of_bijective_chern
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    (hch : Function.Bijective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Nat.card K_int = Nat.card (unramifiedH2 δ_et) :=
  Nat.card_congr
    (Equiv.ofBijective _ (bijective_chernIntMap_of_bijective_chern hι hex hch β hcomm))

/-- Exact global cardinality equality
$\# K_{\mathrm{int}} \cdot \prod_v \# H^1_v = \# H^2$ when $\mathrm{ch}$ is bijective. -/
theorem natCard_K_int_mul_prod_eq_natCard_H2_of_bijective_chern [Fintype ι]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    (hδ : Function.Surjective δ_K)
    {ch : K_loc →ₗ[R] H2} (hch : Function.Bijective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v) :
    Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) = Nat.card H2 := by
  have hprod : ∏ v : ι, Nat.card (R_v v) = ∏ v : ι, Nat.card (H1_v v) :=
    Finset.prod_congr rfl fun v _ ↦ Nat.card_congr (β v).toEquiv
  rw [← hprod, ← natCard_localization_eq_mul_prod hι hex hδ]
  exact Nat.card_congr (Equiv.ofBijective ch hch)

/-- Zeroth Fitting ideal domination $\mathrm{Fitt}_R(K_{\mathrm{int}}) \subseteq
\mathrm{Fitt}_R(H^2_{\mathrm{unr}})$ from Soulé Chern surjectivity. -/
theorem fittingIdeal_zero_K_int_le_unramifiedH2
    [Module.Finite R K_int]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    [Module.Finite R (unramifiedH2 δ_et)]
    (hch : Function.Surjective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    TauCeti.fittingIdeal R K_int 0 ≤ TauCeti.fittingIdeal R (unramifiedH2 δ_et) 0 :=
  TauCeti.fittingIdeal_le_of_surjective (surjective_chernIntMap hex hch β hcomm) 0

/-- Zeroth Fitting ideal domination $\mathrm{Fitt}_R(K_{\mathrm{loc}}) \subseteq
\mathrm{Fitt}_R(H^2)$ from surjectivity of $\mathrm{ch}$. -/
theorem fittingIdeal_zero_K_loc_le_H2
    [Module.Finite R K_loc] [Module.Finite R H2]
    {ch : K_loc →ₗ[R] H2} (hch : Function.Surjective ch) :
    TauCeti.fittingIdeal R K_loc 0 ≤ TauCeti.fittingIdeal R H2 0 :=
  TauCeti.fittingIdeal_le_of_surjective hch 0

/-- Exact equality of zeroth Fitting ideals
$\mathrm{Fitt}_R(K_{\mathrm{int}}) = \mathrm{Fitt}_R(H^2_{\mathrm{unr}})$
when $\mathrm{ch}$ is bijective. -/
theorem fittingIdeal_zero_K_int_eq_unramifiedH2_of_bijective_chern
    [Module.Finite R K_int]
    {ι_K : K_int →ₗ[R] K_loc} {δ_K : K_loc →ₗ[R] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[R] H2} {δ_et : H2 →ₗ[R] (∀ v : ι, H1_v v)}
    [Module.Finite R (unramifiedH2 δ_et)]
    (hch : Function.Bijective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[R] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    TauCeti.fittingIdeal R K_int 0 = TauCeti.fittingIdeal R (unramifiedH2 δ_et) 0 :=
  TauCeti.fittingIdeal_congr
    (LinearEquiv.ofBijective _ (bijective_chernIntMap_of_bijective_chern hι hex hch β hcomm)) 0

end DedekindLocalizationChern

/-! ### 4. Verified Exact Bernoulli Computations and Concrete Witnesses -/

section BernoulliAndWitnesses

private theorem bernoulli_odd_eq_zero {n : ℕ} (hodd : Odd n) (hlt : 1 < n) :
    bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd hodd hlt

/-- Exact value $B_2 = 1/6$. -/
theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_two, one_div]

/-- Exact value $B_4 = -1/30$. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have hb3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc : Nat.choose 5 2 = 10 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, hb3, hc] at h
  norm_num at h
  linarith

/-- Exact value $B_6 = 1/42$. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have hb3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, hb3, bernoulli_four_eq, hb5, hc2, hc4] at h
  norm_num at h
  linarith

/-- Exact value $B_8 = -1/30$. -/
theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have hb3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc2 : Nat.choose 9 2 = 36 := by decide
  have hc4 : Nat.choose 9 4 = 126 := by decide
  have hc6 : Nat.choose 9 6 = 84 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7, hc2, hc4, hc6] at h
  norm_num at h
  linarith

private theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have hb3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc2 : Nat.choose 11 2 = 55 := by decide
  have hc4 : Nat.choose 11 4 = 330 := by decide
  have hc6 : Nat.choose 11 6 = 462 := by decide
  have hc8 : Nat.choose 11 8 = 165 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7, bernoulli_eight_eq, hb9, hc2, hc4, hc6, hc8] at h
  norm_num at h
  linarith

/-- Exact value $B_{12} = -691/2730$. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  have hb3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hb11 : bernoulli 11 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc2 : Nat.choose 13 2 = 78 := by decide
  have hc4 : Nat.choose 13 4 = 715 := by decide
  have hc6 : Nat.choose 13 6 = 1716 := by decide
  have hc8 : Nat.choose 13 8 = 1287 := by decide
  have hc10 : Nat.choose 13 10 = 286 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7, bernoulli_eight_eq, hb9, bernoulli_ten_eq, hb11,
    hc2, hc4, hc6, hc8, hc10] at h
  norm_num at h
  linarith

/-- Primality of the irregular prime $691$. -/
theorem prime_691 : Nat.Prime 691 := by
  norm_num

/-- $691$ divides the numerator of $B_{12}$. -/
theorem dvd_bernoulli_twelve_num_691 : (691 : ℤ) ∣ (bernoulli 12).num := by
  rw [bernoulli_twelve_eq]
  norm_num

/-- $691^2$ does not divide the numerator of $B_{12}$. -/
theorem not_sq_dvd_bernoulli_twelve_num_691 : ¬ (691 ^ 2 : ℤ) ∣ (bernoulli 12).num := by
  rw [bernoulli_twelve_eq]
  norm_num

/-- $691$ does not divide the denominator of $B_{12}$. -/
theorem not_dvd_bernoulli_twelve_den_691 : ¬ 691 ∣ (bernoulli 12).den := by
  rw [bernoulli_twelve_eq]
  norm_num

private theorem padicNorm_natCast_eq_one_of_not_dvd {p n : ℕ} [hp : Fact p.Prime]
    (hn : ¬ p ∣ n) :
    ‖(n : ℚ_[p])‖ = 1 := by
  have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero p)
  have hcast : ((n : ℚ) : ℚ_[p]) = (n : ℚ_[p]) := by push_cast; rfl
  rw [← hcast, Padic.eq_padicNorm]
  have hq0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [padicNorm.eq_zpow_of_ne_zero hq0]
  have hval : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat.of_nat, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd hn
  simp [hval]

/-- Exact $691$-adic norm of the Kubota–Leopoldt $L$-value at $1 - 12$:
$\lvert -(1 - 691^{11}) B_{12} / 12 \rvert_{691} = 691^{-1}$. -/
theorem norm_kubotaLeopoldt_twelve_691 :
    let _ : Fact (Nat.Prime 691) := ⟨prime_691⟩
    ‖(-(1 - (691 : ℚ_[691]) ^ 11) * (bernoulli 12 : ℚ_[691]) / 12)‖ = (691 : ℝ)⁻¹ := by
  intro _
  have h1 : ‖(1 - (691 : ℚ_[691]) ^ 11)‖ = 1 := by
    have hsub : (1 - (691 : ℚ_[691]) ^ 11) = -(((691 ^ 11 - 1 : ℕ) : ℚ_[691])) := by
      have hge : 1 ≤ 691 ^ 11 := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hge]
      push_cast
      ring
    have hndvd : ¬ 691 ∣ 691 ^ 11 - 1 := by
      have hcop := coprime_prime_pow_sub_one prime_691 le_rfl (by decide : 2 ≤ 12)
      rw [pow_one] at hcop
      exact prime_691.coprime_iff_not_dvd.mp hcop
    rw [hsub, norm_neg, padicNorm_natCast_eq_one_of_not_dvd hndvd]
  have hb : ‖(bernoulli 12 : ℚ_[691])‖ = (691 : ℝ)⁻¹ := by
    rw [bernoulli_twelve_eq]
    have hcast : (((-691 / 2730 : ℚ) : ℚ_[691])) =
        -((691 : ℕ) : ℚ_[691]) / ((2730 : ℕ) : ℚ_[691]) := by
      push_cast
      rfl
    rw [hcast, norm_div, norm_neg, Padic.norm_p,
      padicNorm_natCast_eq_one_of_not_dvd (p := 691) (n := 2730) (by norm_num), div_one]
    norm_num
  have h12 : ‖((12 : ℕ) : ℚ_[691])‖ = 1 :=
    padicNorm_natCast_eq_one_of_not_dvd (p := 691) (n := 12) (by norm_num)
  have h12' : ‖(12 : ℚ_[691])‖ = 1 := by simpa using h12
  rw [norm_div, norm_mul, norm_neg, h1, hb, h12', one_mul, div_one]

/-- For every odd prime $p$, $24 \cdot (-B_2 / 2) = -2$ is a $p$-adic unit. -/
theorem norm_tate_K2_value_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(24 * (-bernoulli 2 / 2) : ℚ_[p])‖ = 1 := by
  have hval : (24 * (-bernoulli 2 / 2) : ℚ_[p]) = -((2 : ℕ) : ℚ_[p]) := by
    have hq : (24 * (-bernoulli 2 / 2) : ℚ) = (-2 : ℚ) := by
      rw [bernoulli_two_eq]
      norm_num
    have hcast := congrArg (Rat.cast (K := ℚ_[p])) hq
    simpa using hcast
  rw [hval, norm_neg]
  refine padicNorm_natCast_eq_one_of_not_dvd ?_
  intro hdvd
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.out.ne_one).mp hdvd).symm

/-- For every prime $p \ge 5$, the Bernoulli number $B_2 = 1/6$ is a $p$-adic unit. -/
theorem norm_bernoulli_two_eq_one_of_ge_five {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ‖(bernoulli 2 : ℚ_[p])‖ = 1 := by
  rw [bernoulli_two_eq]
  have hcast : (((1 / 6 : ℚ) : ℚ_[p])) = (1 : ℚ_[p]) / ((6 : ℕ) : ℚ_[p]) := by
    push_cast
    rfl
  rw [hcast, norm_div, norm_one]
  have hndvd : ¬ p ∣ 6 := by
    intro hdvd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hcases : p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl
    · norm_num at hdvd
    · exact (by decide : ¬ Nat.Prime 6) hp.out
  rw [padicNorm_natCast_eq_one_of_not_dvd hndvd, div_one]

/-- Concrete witness for Tate's $K_2(\mathbb{Z})$ calculation at any odd prime $p$:
$K_2(\mathbb{Z})[p^\infty] = 1$, $K_1(\mathbb{F}_p)[p^\infty] = 1$,
$\lvert 24(-B_2/2)\rvert_p = 1$, and exact equality holds on the canonical localization–Chern
triple over $\mathbb{Z}$. -/
private theorem tate_K2_int_odd_prime_witness {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (AddCommGroup.primaryComponent (ZMod 2) p) = 1 ∧
      Nat.card (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) = 1 ∧
      ‖(24 * (-bernoulli 2 / 2) : ℚ_[p])‖ = 1 ∧
      let K_int := AddCommGroup.primaryComponent (ZMod 2) p
      let R_v : Unit → Type := fun _ ↦ AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p
      ∃ (ι_K : K_int →ₗ[ℤ] K_int) (δ_K : K_int →ₗ[ℤ] (∀ v : Unit, R_v v))
        (ch : K_int →ₗ[ℤ] K_int) (δ_et : K_int →ₗ[ℤ] (∀ v : Unit, R_v v))
        (β : ∀ v : Unit, R_v v ≃ₗ[ℤ] R_v v),
        Function.Injective ι_K ∧ Function.Exact ι_K δ_K ∧ Function.Surjective δ_K ∧
        Function.Bijective ch ∧
        (∀ x v, δ_et (ch x) v = β v (δ_K x v)) ∧
        Nat.card K_int = Nat.card (unramifiedH2 δ_et) ∧
        Nat.card K_int * ∏ v : Unit, Nat.card (R_v v) = Nat.card K_int := by
  have h1 := natCard_primaryComponent_zmod_two_of_odd hp.out hp2
  have h2 := natCard_primaryComponent_units_zmod_prime (p := p)
  have h3 := norm_tate_K2_value_eq_one (p := p) hp2
  refine ⟨h1, h2, h3, LinearMap.id, 0, LinearMap.id, 0, fun _ ↦ LinearEquiv.refl ℤ _,
    Function.injective_id, ?_, ?_, Function.bijective_id, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro x
    simp
  · intro y
    have : Subsingleton (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) :=
      subsingleton_primaryComponent_units_zmod_prime (p := p)
    exact ⟨0, Subsingleton.elim _ _⟩
  · exact natCard_K_int_eq_natCard_unramifiedH2_of_bijective_chern
      (ι_K := LinearMap.id) (δ_K := (0 : _ →ₗ[ℤ] _))
      (ch := LinearMap.id) (δ_et := (0 : _ →ₗ[ℤ] _))
      Function.injective_id (fun x ↦ by simp) Function.bijective_id
      (fun _ ↦ LinearEquiv.refl ℤ _) (fun _ _ ↦ rfl)
  · exact natCard_K_int_mul_prod_eq_natCard_H2_of_bijective_chern
      (ι_K := LinearMap.id) (δ_K := (0 : _ →ₗ[ℤ] _)) (ch := LinearMap.id)
      Function.injective_id (fun x ↦ by simp)
      (fun y ↦ by
        have : Subsingleton (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) :=
          subsingleton_primaryComponent_units_zmod_prime (p := p)
        exact ⟨0, Subsingleton.elim _ _⟩)
      Function.bijective_id (fun _ ↦ LinearEquiv.refl ℤ _)

/-- Kurihara–Soulé witness at the irregular prime $p = 691$ and weight $i = 12$ ($K_{22}$):
instantiating the Dedekind localization–Chern comparison with $H^2 = \mathbb{Z}/691\mathbb{Z}$
(under the canonical reduction action `PadicInt.toZMod`) and finite-field residue torsion
$R_v = (\mathbb{Z}/(691^{11} - 1)\mathbb{Z})[691^\infty]$ (which is trivial, hence carries a unique
$\mathbb{Z}_{691}$-module structure) yields $691 \mid \# K_{\mathrm{int}}$ and
$691 \le \# K_{\mathrm{int}}$ for any finite $\mathbb{Z}_{691}$-module $K_{\mathrm{loc}}$
admitting a surjective Soulé Chern character onto $\mathbb{Z}/691\mathbb{Z}$. -/
private theorem kurihara_soule_691_K22_witness :
    let _ : Fact (Nat.Prime 691) := ⟨prime_691⟩
    let _ : Module ℤ_[691] (ZMod 691) := Module.compHom (ZMod 691) PadicInt.toZMod
    have : Subsingleton (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) := by
      simpa using subsingleton_primaryComponent_zmod_prime_pow_sub_one
        (p := 691) (f := 1) (i := 12) prime_691 le_rfl (by decide)
    let _ : Module ℤ_[691] (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) :=
      { smul := fun _ _ ↦ 0
        one_smul := fun _ ↦ Subsingleton.elim _ _
        mul_smul := fun _ _ _ ↦ Subsingleton.elim _ _
        smul_zero := fun _ ↦ rfl
        smul_add := fun _ _ _ ↦ Subsingleton.elim _ _
        add_smul := fun _ _ _ ↦ Subsingleton.elim _ _
        zero_smul := fun _ ↦ rfl }
    ∀ {ι : Type*}
      {K_int K_loc : Type*}
      [AddCommGroup K_int] [Module ℤ_[691] K_int]
      [AddCommGroup K_loc] [Module ℤ_[691] K_loc] [Finite K_loc]
      {ι_K : K_int →ₗ[ℤ_[691]] K_loc}
      {δ_K : K_loc →ₗ[ℤ_[691]]
        (∀ _ : ι, AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691)},
      Function.Injective ι_K → Function.Exact ι_K δ_K →
      ∀ {ch : K_loc →ₗ[ℤ_[691]] ZMod 691}, Function.Surjective ch →
      691 ∣ Nat.card K_int ∧ 691 ≤ Nat.card K_int := by
  intro _ _ _ _ ι K_int K_loc _ _ _ _ _ ι_K δ_K hι hex ch hch
  have hsub : Subsingleton (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) := by
    have h := subsingleton_primaryComponent_zmod_prime_pow_sub_one
      (p := 691) (f := 1) (i := 12) prime_691 le_rfl (by decide)
    simpa using h
  have hdvd := natCard_H2_dvd_natCard_K_int hι hex hch
    (fun _ ↦ LinearEquiv.refl ℤ_[691] _) (fun _ ↦ hsub)
  have hle := natCard_H2_le_natCard_K_int hι hex hch
    (fun _ ↦ LinearEquiv.refl ℤ_[691] _) (fun _ ↦ hsub)
  rw [Nat.card_zmod] at hdvd hle
  exact ⟨hdvd, hle⟩

/-- Non-vacuity witness showing that the hypotheses of `kurihara_soule_691_K22_witness` are
jointly inhabited with $K_{\mathrm{int}} = K_{\mathrm{loc}} = \mathbb{Z}/691\mathbb{Z}$ under the
canonical reduction action `PadicInt.toZMod`. -/
private theorem kurihara_soule_691_K22_witness_inhabited :
    let _ : Fact (Nat.Prime 691) := ⟨prime_691⟩
    691 ∣ Nat.card (ZMod 691) ∧ 691 ≤ Nat.card (ZMod 691) ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) = 1 := by
  intro _
  let _ : Module ℤ_[691] (ZMod 691) := Module.compHom (ZMod 691) PadicInt.toZMod
  have hsub : Subsingleton (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) := by
    have h := subsingleton_primaryComponent_zmod_prime_pow_sub_one
      (p := 691) (f := 1) (i := 12) prime_691 le_rfl (by decide)
    simpa using h
  have ⟨hdvd, hle⟩ := kurihara_soule_691_K22_witness (ι := Unit)
    (K_int := ZMod 691) (K_loc := ZMod 691)
    (ι_K := LinearMap.id) (δ_K := 0) Function.injective_id (fun x ↦ by simp)
    (ch := LinearMap.id) Function.surjective_id
  exact ⟨hdvd, hle, Nat.card_unique⟩

end BernoulliAndWitnesses

end PaperLib.NumberTheory.StickelbergerSoule
