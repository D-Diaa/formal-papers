/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.RepresentationTheory.RepresentationRing.CharacterPairing

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Lifting Embeddings and Brauer Eigenvalue Sums

For a finite field `F` with algebraic closure `AlgebraicClosure F`, this module establishes the
unconditional existence of an injective multiplicative embedding `(AlgebraicClosure F)ˣ ↪ ℂˣ`
and develops the algebraic theory of Brauer eigenvalue sums `polyBrauerSum`, lifted class functions
`fdRepBrauerChar` on finite-dimensional representations `FDRep K G`, and matrix-representation
Brauer class functions `matrixBrauerChar` and `definingBrauerChar`.

## Main definitions

* `PaperLib.Algebra.KTheory.QuillenFiniteField.liftUnitZero`: extends `σ : Kˣ →* ℂˣ` by `0 ↦ 0`
  as a `MonoidWithZeroHom K ℂ`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.polyBrauerSum`: sums `liftUnitZero σ λ` over the
  root multiset of a polynomial `P : Polynomial K`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.fdRepBrauerChar`: Brauer lifted class function of a
  finite-dimensional representation `V : FDRep K G`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.matrixToFDRep`, `matrixBrauerChar`, and
  `definingBrauerChar`: bundling and Brauer class functions of matrix representations
  `ρ : G →* GL (Fin N) F` and the defining representation of `GL (Fin N) F`.

## Main results

* `PaperLib.Algebra.KTheory.QuillenFiniteField.exists_injective_units_algebraicClosure_to_complex`:
  unconditional existence of an injective group homomorphism `(AlgebraicClosure F)ˣ →* ℂˣ` for
  every finite field `F`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.polyBrauerSum_X_pow_sub_C`: exact evaluation of
  `polyBrauerSum` on binomials `X ^ d - C a` when `(d : K) ≠ 0` and `σ` is injective.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.fdRepBrauerChar_eq_add_quotient`: additivity of
  `fdRepBrauerChar` on invariant subrepresentations `U ≤ V`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Annals of Mathematics 96 (1972), no. 3, 552–586, §2.
* R. Brauer, *On Artin's L-series with general group characters*, Annals of Mathematics 48 (1947),
  no. 2, 502–514.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §18.
-/

public section

open CategoryTheory Polynomial
open scoped BigOperators Pointwise

universe u v

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### Multiplicative Lifting Embedding `(AlgebraicClosure F)ˣ ↪ ℂˣ` -/

section EmbeddingExistence

private structure PartialInjComplexHom (A : Type*) [CommGroup A] where
  domain : Subgroup A
  hom : domain →* ℂˣ
  inj : Function.Injective hom

private instance {A : Type*} [CommGroup A] : PartialOrder (PartialInjComplexHom A) where
  le p q := ∃ h : p.domain ≤ q.domain, ∀ x : p.domain, q.hom (Subgroup.inclusion h x) = p.hom x
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr := by
    rcases hpq with ⟨h₁, hf₁⟩
    rcases hqr with ⟨h₂, hf₂⟩
    exact ⟨h₁.trans h₂, fun x ↦ (hf₂ (Subgroup.inclusion h₁ x)).trans (hf₁ x)⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with ⟨h₁, hf₁⟩
    rcases hqp with ⟨h₂, _⟩
    have hdom : p.domain = q.domain := le_antisymm h₁ h₂
    cases p with | mk dp hp ip =>
    cases q with | mk dq hq iq =>
    dsimp only at hdom h₁ hf₁
    subst hdom
    congr 1
    ext x
    exact congrArg Units.val (hf₁ x).symm

private theorem exists_extend_partialInjComplexHom {A : Type*} [CommGroup A]
    (p : PartialInjComplexHom A) {t : A} {q : ℕ} (htq : t ^ q ∈ p.domain)
    (ht_dvd : ∀ k : ℤ, t ^ k ∈ p.domain → (q : ℤ) ∣ k)
    {z : ℂˣ} (hzq : z ^ q = p.hom ⟨t ^ q, htq⟩)
    (hker : ∀ (m : p.domain) (k : ℤ), p.hom m * z ^ k = 1 → (m : A) * t ^ k = 1) :
    ∃ p' : PartialInjComplexHom A, p ≤ p' ∧ t ∈ p'.domain := by
  classical
  let H : Subgroup A := p.domain ⊔ Subgroup.zpowers t
  have hmem : ∀ x : H, ∃ (m : p.domain) (k : ℤ), (m : A) * t ^ k = (x : A) := by
    intro x
    have hx : (x : A) ∈ (p.domain : Set A) * (Subgroup.zpowers t : Set A) := by
      rw [← Subgroup.mul_normal p.domain (Subgroup.zpowers t)]
      exact x.2
    rcases Set.mem_mul.mp hx with ⟨m, hm, y, hy, hxy⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
    exact ⟨⟨m, hm⟩, k, hxy⟩
  have huniq : ∀ (m₁ m₂ : p.domain) (k₁ k₂ : ℤ),
      (m₁ : A) * t ^ k₁ = (m₂ : A) * t ^ k₂ → p.hom m₁ * z ^ k₁ = p.hom m₂ * z ^ k₂ := by
    intro m₁ m₂ k₁ k₂ h
    have htk : t ^ (k₁ - k₂) = ((m₁⁻¹ * m₂ : p.domain) : A) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, zpow_sub]
      calc t ^ k₁ * (t ^ k₂)⁻¹
          = (m₁ : A)⁻¹ * ((m₁ : A) * t ^ k₁) * (t ^ k₂)⁻¹ := by group
        _ = (m₁ : A)⁻¹ * ((m₂ : A) * t ^ k₂) * (t ^ k₂)⁻¹ := by rw [h]
        _ = (m₁ : A)⁻¹ * (m₂ : A) := by group
    have hmemk : t ^ (k₁ - k₂) ∈ p.domain := htk ▸ (m₁⁻¹ * m₂).2
    rcases ht_dvd (k₁ - k₂) hmemk with ⟨r, hr⟩
    have htr : ((⟨t ^ q, htq⟩ : p.domain) ^ r : p.domain) = m₁⁻¹ * m₂ := by
      apply Subtype.ext
      rw [Subgroup.coe_zpow]
      change (t ^ q) ^ r = ((m₁⁻¹ * m₂ : p.domain) : A)
      rw [← zpow_natCast, ← zpow_mul, ← hr, htk]
    have hzr : z ^ (k₁ - k₂) = p.hom (m₁⁻¹ * m₂) := by
      rw [hr, zpow_mul, zpow_natCast, hzq, ← map_zpow, htr]
    rw [zpow_sub, map_mul, map_inv] at hzr
    calc p.hom m₁ * z ^ k₁
        = p.hom m₁ * (z ^ k₁ * (z ^ k₂)⁻¹) * z ^ k₂ := by group
      _ = p.hom m₁ * ((p.hom m₁)⁻¹ * p.hom m₂) * z ^ k₂ := by rw [hzr]
      _ = p.hom m₂ * z ^ k₂ := by group
  let fFun : H → ℂˣ := fun x ↦
    p.hom (hmem x).choose * z ^ (hmem x).choose_spec.choose
  have hfFun_eq : ∀ (x : H) (m : p.domain) (k : ℤ),
      (m : A) * t ^ k = (x : A) → fFun x = p.hom m * z ^ k := by
    intro x m k hmk
    exact huniq _ m _ k ((hmem x).choose_spec.choose_spec.trans hmk.symm)
  let fHom : H →* ℂˣ :=
    { toFun := fFun
      map_one' := by
        have h1 : fFun 1 = p.hom 1 * z ^ (0 : ℤ) := hfFun_eq 1 1 0 (by simp)
        simpa using h1
      map_mul' := fun x y ↦ by
        rcases hmem x with ⟨m₁, k₁, hx⟩
        rcases hmem y with ⟨m₂, k₂, hy⟩
        have hxy : ((m₁ * m₂ : p.domain) : A) * t ^ (k₁ + k₂) = ((x * y : H) : A) := by
          rw [Subgroup.coe_mul, zpow_add]
          calc (m₁ : A) * (m₂ : A) * (t ^ k₁ * t ^ k₂)
              = ((m₁ : A) * t ^ k₁) * ((m₂ : A) * t ^ k₂) := by
                rw [mul_assoc (m₁ : A), ← mul_assoc (m₂ : A), mul_comm (m₂ : A) (t ^ k₁),
                  mul_assoc, mul_assoc]
            _ = (x : A) * (y : A) := by rw [hx, hy]
        rw [hfFun_eq (x * y) (m₁ * m₂) (k₁ + k₂) hxy, hfFun_eq x m₁ k₁ hx, hfFun_eq y m₂ k₂ hy,
          map_mul, zpow_add]
        calc p.hom m₁ * p.hom m₂ * (z ^ k₁ * z ^ k₂)
            = p.hom m₁ * z ^ k₁ * (p.hom m₂ * z ^ k₂) := by
              rw [mul_assoc (p.hom m₁), ← mul_assoc (p.hom m₂), mul_comm (p.hom m₂) (z ^ k₁),
                mul_assoc, mul_assoc] }
  have hfinj : Function.Injective fHom := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rcases hmem x with ⟨m, k, hmk⟩
    have h1 : p.hom m * z ^ k = 1 := (hfFun_eq x m k hmk).symm.trans hx
    apply Subtype.ext
    exact hmk.symm.trans (hker m k h1)
  refine ⟨⟨H, fHom, hfinj⟩, ⟨le_sup_left, fun x ↦ ?_⟩,
    Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩
  have h1 := hfFun_eq (Subgroup.inclusion le_sup_left x) x 0 (by simp)
  simpa [fHom] using h1

private theorem exists_pow_eq_units_complex {n : ℕ} (hn : n ≠ 0) (c : ℂˣ) :
    ∃ z : ℂˣ, z ^ n = c := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (Nat.pos_of_ne_zero hn)
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at hr
    exact c.ne_zero hr.symm
  exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩

private theorem exists_orderOf_eq_prime_complex {q : ℕ} (hq : q.Prime) :
    ∃ z : ℂˣ, orderOf z = q := by
  have : NeZero (q : ℂ) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ q
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hq.ne_zero
  refine ⟨Units.mk0 ζ hζ0, ?_⟩
  have hord : orderOf (Units.mk0 ζ hζ0) = orderOf ζ :=
    (orderOf_injective (Units.coeHom ℂ) Units.val_injective (Units.mk0 ζ hζ0)).symm
  rw [hord]
  exact hζ.eq_orderOf.symm

private theorem isOfFinOrder_units_algebraicClosure (F : Type*) [Field F] [Finite F]
    (a : (AlgebraicClosure F)ˣ) : IsOfFinOrder a := by
  let _ : Fintype F := Fintype.ofFinite F
  have hint : IsIntegral F (a : AlgebraicClosure F) :=
    Algebra.IsIntegral.isIntegral (R := F) (a : AlgebraicClosure F)
  let E := IntermediateField.adjoin F ({(a : AlgebraicClosure F)} : Set (AlgebraicClosure F))
  have _ : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hint
  have _ : Finite E := Module.finite_of_finite F
  have haE : (a : AlgebraicClosure F) ∈ E :=
    IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  let u : Eˣ := Units.mk0 ⟨(a : AlgebraicClosure F), haE⟩
    (fun h0 ↦ a.ne_zero (congrArg Subtype.val h0))
  have hu : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hmap : Units.map (E.val : E →* AlgebraicClosure F) u = a := Units.ext rfl
  rcases isOfFinOrder_iff_pow_eq_one.mp hu with ⟨n, hn, h1⟩
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← hmap, ← map_pow, h1, map_one]

private theorem mem_zpowers_of_pow_eq_one_prime {K : Type*} [Field K] {q : ℕ} (hq : q.Prime)
    {w : Kˣ} (hw1 : w ≠ 1) (hwq : w ^ q = 1) {a : Kˣ} (haq : a ^ q = 1) :
    a ∈ Subgroup.zpowers w := by
  classical
  have hord : orderOf w = q := by
    have hdvd : orderOf w ∣ q := orderOf_dvd_of_pow_eq_one hwq
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hw1
    · exact hq'
  let S : Finset K := (Finset.range q).image fun k ↦ ((w ^ k : Kˣ) : K)
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hw_eq : w ^ i = w ^ j := Units.ext hij
    exact pow_injOn_Iio_orderOf (hord.symm ▸ hi) (hord.symm ▸ hj) hw_eq
  let P : Polynomial K := X ^ q - 1
  have hPne : P ≠ 0 := by
    have hmon : (X ^ q - C (1 : K)).Monic := monic_X_pow_sub_C (1 : K) hq.ne_zero
    simpa [P] using hmon.ne_zero
  have hSsub : S ⊆ P.roots.toFinset := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    have hwk : ((w ^ k : Kˣ) : K) ^ q = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k q, pow_mul, hwq, one_pow, Units.val_one]
    rw [eval_sub, eval_pow, eval_X, eval_one, hwk, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ q := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := card_roots' P
      _ ≤ q := by
        calc (X ^ q - (1 : Polynomial K)).natDegree
            ≤ max (X ^ q : Polynomial K).natDegree (1 : Polynomial K).natDegree :=
              natDegree_sub_le _ _
          _ ≤ q := by simp
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (hScard.symm ▸ hcard_le)
  have ha_mem : (a : K) ∈ S := by
    rw [hSeq, Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    have ha' : (a : K) ^ q = 1 := by rw [← Units.val_pow_eq_pow_val, haq, Units.val_one]
    rw [eval_sub, eval_pow, eval_X, eval_one, ha', sub_self]
  rcases Finset.mem_image.mp ha_mem with ⟨k, _, hk⟩
  exact ⟨(k : ℤ), Units.ext (by simpa using hk)⟩

/-- **Existence of a multiplicative lifting embedding `(AlgebraicClosure F)ˣ ↪ ℂˣ`**:
for every finite field `F`, there exists an injective group homomorphism from the unit group of
`AlgebraicClosure F` into `ℂˣ`. -/
theorem exists_injective_units_algebraicClosure_to_complex (F : Type*) [Field F] [Finite F] :
    ∃ σ : (AlgebraicClosure F)ˣ →* ℂˣ, Function.Injective σ := by
  classical
  let A := (AlgebraicClosure F)ˣ
  have hchain : ∀ c : Set (PartialInjComplexHom A), IsChain (· ≤ ·) c →
      ∃ ub : PartialInjComplexHom A, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨⊥, 1, fun x y _ ↦ Subtype.ext (by rw [Subgroup.mem_bot.mp x.2,
        Subgroup.mem_bot.mp y.2])⟩, fun _ h ↦ h.elim⟩
    · have : Nonempty c := ⟨⟨p₀, hp₀⟩⟩
      have hdir : Directed (· ≤ ·) (fun p : c ↦ p.1.domain) := by
        intro p q
        rcases hc.total p.2 q.2 with ⟨hpq, _⟩ | ⟨hqp, _⟩
        · exact ⟨q, hpq, le_rfl⟩
        · exact ⟨p, le_rfl, hqp⟩
      let H : Subgroup A := ⨆ p : c, p.1.domain
      have hHmem : ∀ x : H, ∃ p : c, (x : A) ∈ p.1.domain := fun x ↦
        (Subgroup.mem_iSup_of_directed hdir).mp x.2
      have hagree : ∀ {p q : c} {x : A} (hxp : x ∈ p.1.domain) (hxq : x ∈ q.1.domain),
          p.1.hom ⟨x, hxp⟩ = q.1.hom ⟨x, hxq⟩ := by
        intro p q x hxp hxq
        rcases hc.total p.2 q.2 with ⟨_, hf⟩ | ⟨_, hf⟩
        · exact (hf ⟨x, hxp⟩).symm
        · exact hf ⟨x, hxq⟩
      let fFun : H → ℂˣ := fun x ↦
        (hHmem x).choose.1.hom ⟨(x : A), (hHmem x).choose_spec⟩
      have hfFun_eq : ∀ {p : c} {x : H} (hxp : (x : A) ∈ p.1.domain),
          fFun x = p.1.hom ⟨(x : A), hxp⟩ := fun hxp ↦
        hagree (hHmem _).choose_spec hxp
      let fHom : H →* ℂˣ :=
        { toFun := fFun
          map_one' := by
            rw [hfFun_eq (p := ⟨p₀, hp₀⟩) p₀.domain.one_mem]
            exact p₀.hom.map_one
          map_mul' := fun x y ↦ by
            rcases hHmem x with ⟨p, hxp⟩
            rcases hHmem y with ⟨q, hyq⟩
            rcases hc.total p.2 q.2 with ⟨hpq, _⟩ | ⟨hqp, _⟩
            · have hxq : (x : A) ∈ q.1.domain := hpq hxp
              rw [hfFun_eq (p := q) (q.1.domain.mul_mem hxq hyq), hfFun_eq (p := q) hxq,
                hfFun_eq (p := q) hyq]
              exact q.1.hom.map_mul ⟨(x : A), hxq⟩ ⟨(y : A), hyq⟩
            · have hyp : (y : A) ∈ p.1.domain := hqp hyq
              rw [hfFun_eq (p := p) (p.1.domain.mul_mem hxp hyp), hfFun_eq (p := p) hxp,
                hfFun_eq (p := p) hyp]
              exact p.1.hom.map_mul ⟨(x : A), hxp⟩ ⟨(y : A), hyp⟩ }
      have hfinj : Function.Injective fHom := by
        rw [injective_iff_map_eq_one]
        intro x hx
        rcases hHmem x with ⟨p, hxp⟩
        have h1 : p.1.hom ⟨(x : A), hxp⟩ = 1 := (hfFun_eq (p := p) hxp).symm.trans hx
        have hx1 : (⟨(x : A), hxp⟩ : p.1.domain) = 1 := p.1.inj (h1.trans p.1.hom.map_one.symm)
        have hval : (x : A) = 1 := congrArg Subtype.val hx1
        exact Subtype.ext hval
      refine ⟨⟨H, fHom, hfinj⟩, fun p hp ↦ ⟨le_iSup (fun r : c ↦ r.1.domain) ⟨p, hp⟩, fun x ↦ ?_⟩⟩
      exact hfFun_eq (p := ⟨p, hp⟩) x.2
  obtain ⟨M, hMmax⟩ := zorn_le hchain
  have hMtop : M.domain = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hxM
    have hfin : IsOfFinOrder x := isOfFinOrder_units_algebraicClosure F x
    have hex : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ M.domain :=
      ⟨orderOf x, hfin.orderOf_pos, by rw [pow_orderOf_eq_one]; exact M.domain.one_mem⟩
    let n : ℕ := Nat.find hex
    have hn_pos : 0 < n := (Nat.find_spec hex).1
    have hxn : x ^ n ∈ M.domain := (Nat.find_spec hex).2
    have hn_ne1 : n ≠ 1 := fun h1 ↦ hxM (by simpa [h1] using hxn)
    let q : ℕ := n.minFac
    have hq : q.Prime := Nat.minFac_prime hn_ne1
    have hqn : q ∣ n := Nat.minFac_dvd n
    let y : A := x ^ (n / q)
    have hyM : y ∉ M.domain := by
      have hlt : n / q < n := Nat.div_lt_self hn_pos hq.one_lt
      have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqn) hq.pos
      exact fun hy ↦ Nat.find_min hex hlt ⟨hpos, hy⟩
    have hyq : y ^ q ∈ M.domain := by
      rw [← pow_mul, Nat.div_mul_cancel hqn]
      exact hxn
    have hdvd_of_notMem : ∀ t : A, t ∉ M.domain → t ^ q ∈ M.domain →
        ∀ k : ℤ, t ^ k ∈ M.domain → (q : ℤ) ∣ k := by
      intro t htM htq k htk
      by_contra hndvd
      have hcop : IsCoprime (q : ℤ) k :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hndvd
      rcases hcop with ⟨u, v, huv⟩
      have ht_in : t ∈ M.domain := by
        have h1 : t = (t ^ q) ^ u * (t ^ k) ^ v := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (q : ℤ) u,
            mul_comm k v, huv, zpow_one]
        rw [h1]
        exact M.domain.mul_mem (M.domain.zpow_mem htq u) (M.domain.zpow_mem htk v)
      exact htM ht_in
    by_cases hw : ∃ w : A, w ∉ M.domain ∧ w ^ q = 1
    · rcases hw with ⟨w, hwM, hwq⟩
      have hw1 : w ≠ 1 := fun h1 ↦ hwM (h1 ▸ M.domain.one_mem)
      have hMq_triv : ∀ m : M.domain, (m : A) ^ q = 1 → m = 1 := by
        intro m hmq
        by_contra hm1
        have hmne : (m : A) ≠ 1 := fun h ↦ hm1 (Subtype.ext h)
        rcases Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_pow_eq_one_prime hq hw1 hwq hmq) with
          ⟨k, hk⟩
        have hndvd : ¬ ((q : ℤ) ∣ k) := by
          rintro ⟨r, rfl⟩
          apply hmne
          rw [← hk, zpow_mul, zpow_natCast, hwq, one_zpow]
        have hcop : IsCoprime (q : ℤ) k :=
          (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hndvd
        rcases hcop with ⟨u, v, huv⟩
        have hw_in : w ∈ M.domain := by
          have h1 : w = (w ^ q) ^ u * (w ^ k) ^ v := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (q : ℤ) u,
              mul_comm k v, huv, zpow_one]
          rw [h1, hwq, one_zpow, one_mul, hk]
          exact M.domain.zpow_mem m.2 v
        exact hwM hw_in
      obtain ⟨z, hzq_ord⟩ := exists_orderOf_eq_prime_complex hq
      have hzq1 : z ^ q = 1 := by rw [← hzq_ord, pow_orderOf_eq_one]
      have hwqM : w ^ q ∈ M.domain := hwq.symm ▸ M.domain.one_mem
      have hzq : z ^ q = M.hom ⟨w ^ q, hwqM⟩ := by
        have : (⟨w ^ q, hwqM⟩ : M.domain) = 1 := Subtype.ext hwq
        rw [this, map_one, hzq1]
      have hker : ∀ (m : M.domain) (k : ℤ), M.hom m * z ^ k = 1 → (m : A) * w ^ k = 1 := by
        intro m k hmk
        have hmq1 : M.hom (m ^ q) = 1 := by
          rw [map_pow]
          have h1 : (M.hom m * z ^ k) ^ q = 1 := by rw [hmk, one_pow]
          have hzkq : (z ^ k) ^ q = 1 := by
            rw [← zpow_natCast (z ^ k), ← zpow_mul, mul_comm k (q : ℤ), zpow_mul, zpow_natCast,
              hzq1, one_zpow]
          rw [mul_pow, hzkq, mul_one] at h1
          exact h1
        have hm_pow : m ^ q = 1 := M.inj (hmq1.trans M.hom.map_one.symm)
        have hm1 : m = 1 := hMq_triv m (by simpa using congrArg Subtype.val hm_pow)
        rw [hm1, map_one, one_mul] at hmk
        have hqk : (q : ℤ) ∣ k := by
          rw [← hzq_ord]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hmk
        rcases hqk with ⟨r, rfl⟩
        rw [hm1, Subgroup.coe_one, one_mul, zpow_mul, zpow_natCast, hwq, one_zpow]
      obtain ⟨M', hle, hw_in⟩ :=
        exists_extend_partialInjComplexHom M hwqM (hdvd_of_notMem w hwM hwqM) hzq hker
      have hM'eq : M' = M := le_antisymm (hMmax hle) hle
      exact hwM (hM'eq ▸ hw_in)
    · push Not at hw
      obtain ⟨z, hzq⟩ := exists_pow_eq_units_complex hq.ne_zero (M.hom ⟨y ^ q, hyq⟩)
      have hker : ∀ (m : M.domain) (k : ℤ), M.hom m * z ^ k = 1 → (m : A) * y ^ k = 1 := by
        intro m k hmk
        have hpow_hom : M.hom (m ^ q * ⟨y ^ q, hyq⟩ ^ k) = 1 := by
          rw [map_mul, map_pow, map_zpow, ← hzq]
          calc M.hom m ^ q * (z ^ q) ^ k
              = M.hom m ^ q * (z ^ k) ^ q := by
                rw [← zpow_natCast z, ← zpow_natCast (z ^ k), ← zpow_mul, ← zpow_mul,
                  mul_comm (q : ℤ) k]
            _ = (M.hom m * z ^ k) ^ q := (mul_pow _ _ _).symm
            _ = 1 := by rw [hmk, one_pow]
        have hpow_eq : m ^ q * ⟨y ^ q, hyq⟩ ^ k = 1 := M.inj (hpow_hom.trans M.hom.map_one.symm)
        have hmyq : ((m : A) * y ^ k) ^ q = 1 := by
          have hv := congrArg Subtype.val hpow_eq
          simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one] at hv
          rw [mul_pow, ← zpow_natCast (y ^ k), ← zpow_mul, mul_comm k (q : ℤ), zpow_mul,
            zpow_natCast]
          exact hv
        have hmyM : (m : A) * y ^ k ∈ M.domain := by
          by_contra hnot
          exact hw ((m : A) * y ^ k) hnot hmyq
        have hykM : y ^ k ∈ M.domain := by
          have : y ^ k = (m : A)⁻¹ * ((m : A) * y ^ k) := by group
          rw [this]
          exact M.domain.mul_mem (M.domain.inv_mem m.2) hmyM
        rcases hdvd_of_notMem y hyM hyq k hykM with ⟨r, rfl⟩
        have hmy_eq : (⟨(m : A) * y ^ ((q : ℤ) * r), hmyM⟩ : M.domain) = m * ⟨y ^ q, hyq⟩ ^ r := by
          apply Subtype.ext
          simp [zpow_mul]
        have hhom1 : M.hom (m * ⟨y ^ q, hyq⟩ ^ r) = 1 := by
          rw [map_mul, map_zpow, ← hzq, ← zpow_natCast z, ← zpow_mul]
          exact hmk
        have h1 : m * ⟨y ^ q, hyq⟩ ^ r = 1 := M.inj (hhom1.trans M.hom.map_one.symm)
        have h2 := congrArg Subtype.val (hmy_eq.trans h1)
        simpa using h2
      obtain ⟨M', hle, hy_in⟩ :=
        exists_extend_partialInjComplexHom M hyq (hdvd_of_notMem y hyM hyq) hzq hker
      have hM'eq : M' = M := le_antisymm (hMmax hle) hle
      exact hyM (hM'eq ▸ hy_in)
  let eTop : A ≃* M.domain :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hMtop.symm)
  exact ⟨M.hom.comp eTop.toMonoidHom, M.inj.comp eTop.injective⟩

end EmbeddingExistence

/-! ### Brauer Eigenvalue Sum and Lifted Class Functions -/

section BrauerSum

variable {K : Type*} [Field K]

/-- Extend a multiplicative character `σ : Kˣ →* ℂˣ` by `0 ↦ 0` to a `MonoidWithZeroHom K ℂ`. -/
noncomputable def liftUnitZero (σ : Kˣ →* ℂˣ) : K →*₀ ℂ where
  toFun a := by
    classical
    exact if ha : a = 0 then 0 else (σ (Units.mk0 a ha) : ℂ)
  map_zero' := by classical simp
  map_one' := by classical simp
  map_mul' a b := by
    classical
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hunit : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := Units.ext rfl
    simp [ha, hb, hab, hunit]

@[simp]
theorem liftUnitZero_zero (σ : Kˣ →* ℂˣ) : liftUnitZero σ 0 = 0 :=
  map_zero _

@[simp]
theorem liftUnitZero_one (σ : Kˣ →* ℂˣ) : liftUnitZero σ 1 = 1 :=
  map_one _

@[simp]
theorem liftUnitZero_units (σ : Kˣ →* ℂˣ) (u : Kˣ) :
    liftUnitZero σ (u : K) = (σ u : ℂ) := by
  classical
  change (if h : (u : K) = 0 then 0 else (σ (Units.mk0 (u : K) h) : ℂ)) = (σ u : ℂ)
  simp [u.ne_zero]

/-- The Brauer eigenvalue sum of a polynomial `P : Polynomial K` with respect to `σ : Kˣ →* ℂˣ`,
defined by summing `liftUnitZero σ λ` over the root multiset of `P`. -/
noncomputable def polyBrauerSum (σ : Kˣ →* ℂˣ) (P : Polynomial K) : ℂ :=
  (P.roots.map (liftUnitZero σ)).sum

theorem polyBrauerSum_def (σ : Kˣ →* ℂˣ) (P : Polynomial K) :
    polyBrauerSum σ P = (P.roots.map (liftUnitZero σ)).sum := by
  rw [polyBrauerSum]

@[simp]
theorem polyBrauerSum_one (σ : Kˣ →* ℂˣ) : polyBrauerSum σ 1 = 0 := by
  simp [polyBrauerSum]

theorem polyBrauerSum_mul (σ : Kˣ →* ℂˣ) {P Q : Polynomial K} (hPQ : P * Q ≠ 0) :
    polyBrauerSum σ (P * Q) = polyBrauerSum σ P + polyBrauerSum σ Q := by
  simp [polyBrauerSum, Polynomial.roots_mul hPQ]

theorem polyBrauerSum_prod {ι : Type*} (σ : Kˣ →* ℂˣ) (s : Finset ι) (P : ι → Polynomial K)
    (hP : ∀ i ∈ s, P i ≠ 0) :
    polyBrauerSum σ (∏ i ∈ s, P i) = ∑ i ∈ s, polyBrauerSum σ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, polyBrauerSum_mul, ih]
    · exact fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    · exact mul_ne_zero (hP a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

@[simp]
theorem polyBrauerSum_X_sub_C (σ : Kˣ →* ℂˣ) (a : K) :
    polyBrauerSum σ (X - C a) = liftUnitZero σ a := by
  simp [polyBrauerSum, Polynomial.roots_X_sub_C]

theorem polyBrauerSum_prod_X_sub_C {ι : Type*} (σ : Kˣ →* ℂˣ) (s : Finset ι) (f : ι → K) :
    polyBrauerSum σ (∏ i ∈ s, (X - C (f i))) = ∑ i ∈ s, liftUnitZero σ (f i) := by
  rw [polyBrauerSum_prod σ s _ (fun i _ ↦ X_sub_C_ne_zero (f i))]
  simp

theorem polyBrauerSum_pow (σ : Kˣ →* ℂˣ) (P : Polynomial K) (n : ℕ) :
    polyBrauerSum σ (P ^ n) = (n : ℂ) * polyBrauerSum σ P := by
  rw [polyBrauerSum, Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  rfl

/-- For a binomial `X^d - a` with `a ∈ Kˣ`, `d ≥ 1`, `(d : K) ≠ 0`, `K` algebraically closed, and
`σ : Kˣ →* ℂˣ` injective, the Brauer eigenvalue sum is `σ(a)` if `d = 1` and `0` if `d > 1`. -/
theorem polyBrauerSum_X_pow_sub_C [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {d : ℕ} (hd : 1 ≤ d) (hdK : (d : K) ≠ 0) (a : Kˣ) :
    polyBrauerSum σ (X ^ d - C (a : K)) = if d = 1 then (σ a : ℂ) else 0 := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    simp
  · rw [ite_eq_right hd1]
    have hd_pos : 0 < d := hd
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hd_pos
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow hd_pos.ne'] at hα
      exact a.ne_zero hα.symm
    have : NeZero (d : K) := ⟨hdK⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hd_pos.ne'
    let P : Polynomial K := X ^ d - C (a : K)
    let Q : Polynomial K := ∏ j : Fin d, (X - C (α * ζ ^ (j : ℕ)))
    have hPmonic : P.Monic := monic_X_pow_sub_C (a : K) hd_pos.ne'
    have hQmonic : Q.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hPdeg : P.natDegree = d := by rw [natDegree_X_pow_sub_C]
    have hQdeg : Q.natDegree = d := by
      rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
      have h1 : ∀ j : Fin d, (X - C (α * ζ ^ (j : ℕ))).natDegree = 1 := fun _ ↦ natDegree_X_sub_C _
      calc ∑ j : Fin d, (X - C (α * ζ ^ (j : ℕ))).natDegree = ∑ _j : Fin d, 1 :=
            Finset.sum_congr rfl fun j _ ↦ h1 j
        _ = d := by simp
    let img : Finset K := Finset.univ.image (fun j : Fin d ↦ α * ζ ^ (j : ℕ))
    have hQdvdP : Q ∣ P := by
      have hinj : Set.InjOn (fun j : Fin d ↦ α * ζ ^ (j : ℕ)) (Finset.univ : Finset (Fin d)) := by
        intro i _ j _ hij
        have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel₀ hα0 hij
        exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hpow)
      rw [show Q = img.prod (fun r ↦ X - C r) by rw [Finset.prod_image hinj]]
      rw [Finset.prod_eq_multiset_prod,
        Multiset.prod_X_sub_C_dvd_iff_le_roots hPmonic.ne_zero]
      refine Multiset.le_iff_count.mpr fun r ↦ ?_
      by_cases hr : r ∈ img
      · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
        rw [Multiset.count_eq_one_of_mem img.nodup hr]
        refine Multiset.one_le_count_iff_mem.mpr ((mem_roots hPmonic.ne_zero).mpr ?_)
        have hroot : (α * ζ ^ (j : ℕ)) ^ d = (a : K) := by
          rw [mul_pow, hα, ← pow_mul, mul_comm (j : ℕ) d, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, hroot, sub_self]
      · have hr' : r ∉ img.val := hr
        rw [Multiset.count_eq_zero_of_notMem hr']
        exact Nat.zero_le _
    have hPQ : P = Q := by
      rcases hQdvdP with ⟨R, hR⟩
      have hRne : R ≠ 0 := fun h0 ↦ hPmonic.ne_zero (by rw [hR, h0, mul_zero])
      have hRdeg : R.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hR
        rw [hPdeg, natDegree_mul hQmonic.ne_zero hRne, hQdeg] at hdeg
        omega
      have hR1 : R = 1 := by
        have hRmonic : R.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hR
          rw [hPmonic.leadingCoeff, leadingCoeff_mul, hQmonic.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        exact eq_one_of_monic_natDegree_zero hRmonic hRdeg
      rw [hR, hR1, mul_one]
    rw [show X ^ d - C (a : K) = Q from hPQ, polyBrauerSum_prod_X_sub_C]
    let αu : Kˣ := Units.mk0 α hα0
    let ζu : Kˣ := Units.mk0 ζ hζ0
    have hsum : ∑ j : Fin d, liftUnitZero σ (α * ζ ^ (j : ℕ)) =
        (σ αu : ℂ) * ∑ j ∈ Finset.range d, (σ ζu : ℂ) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ liftUnitZero σ (α * ζ ^ j)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, show α = (αu : K) from rfl, show ζ = (ζu : K) from rfl,
        liftUnitZero_units, liftUnitZero_units]
    rw [hsum]
    have hζ_ne1 : (σ ζu : ℂ) ≠ 1 := by
      intro h1
      have hζu1 : ζu = 1 := hσ (Units.ext (by simpa using h1))
      have hζ1 : ζ = 1 := congrArg Units.val hζu1
      have hord := hζ.eq_orderOf
      rw [hζ1, orderOf_one] at hord
      exact hd1 hord
    have hgeom : (∑ j ∈ Finset.range d, (σ ζu : ℂ) ^ j) * ((σ ζu : ℂ) - 1) = 0 := by
      rw [geom_sum_mul]
      have hpow : (σ ζu : ℂ) ^ d = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow]
        have : ζu ^ d = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
        rw [this, map_one, Units.val_one]
      rw [hpow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range d, (σ ζu : ℂ) ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum0, mul_zero]

/-- The Brauer lifted class function of a finite-dimensional representation `V : FDRep K G`. -/
noncomputable def fdRepBrauerChar {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) (V : FDRep K G) (g : G) :
    ℂ :=
  polyBrauerSum σ (LinearMap.charpoly (V.ρ g))

theorem fdRepBrauerChar_def {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) (V : FDRep K G) (g : G) :
    fdRepBrauerChar σ V g = polyBrauerSum σ (LinearMap.charpoly (V.ρ g)) := by
  rw [fdRepBrauerChar]

theorem fdRepBrauerChar_iso {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) {V W : FDRep K G}
    (e : V ≅ W) : fdRepBrauerChar σ V = fdRepBrauerChar σ W := by
  funext g
  simp only [fdRepBrauerChar]
  congr 1
  let eqv := FDRep.isoToEquiv e
  let leq : V ≃ₗ[K] W := eqv.toLinearEquiv
  have hconj : leq.conj (V.ρ g) = W.ρ g := by
    ext w
    have hi := Representation.IntertwiningMap.isIntertwining _ _ eqv.toIntertwiningMap g
      (leq.symm w)
    change leq (V.ρ g (leq.symm w)) = W.ρ g (leq (leq.symm w)) at hi
    simpa [LinearEquiv.conj_apply] using hi
  rw [← hconj, leq.charpoly_conj]

theorem fdRepBrauerChar_conj {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) (V : FDRep K G) (h g : G) :
    fdRepBrauerChar σ V (h * g * h⁻¹) = fdRepBrauerChar σ V g := by
  simp only [fdRepBrauerChar]
  congr 1
  let leq : V ≃ₗ[K] V := LinearEquiv.ofLinearMap (V.ρ h) (V.ρ h⁻¹)
    (by
      ext v
      change V.ρ h (V.ρ h⁻¹ v) = v
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl)
    (by
      ext v
      change V.ρ h⁻¹ (V.ρ h v) = v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl)
  have hconj : leq.conj (V.ρ g) = V.ρ (h * g * h⁻¹) := by
    ext v
    simp [leq, LinearEquiv.conj_apply, map_mul]
  rw [← hconj, leq.charpoly_conj]

theorem fdRepBrauerChar_mem_classFunction {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) (V : FDRep K G) :
    fdRepBrauerChar σ V ∈ TauCeti.ClassFunction ℂ G := by
  rw [TauCeti.ClassFunction.mem_iff]
  intro g h
  simpa [mul_assoc] using fdRepBrauerChar_conj σ V h g

theorem fdRepBrauerChar_one {G : Type*} [Group G] (σ : Kˣ →* ℂˣ) (V : FDRep K G) :
    fdRepBrauerChar σ V 1 = (Module.finrank K V : ℂ) := by
  classical
  simp only [fdRepBrauerChar, map_one]
  let b := Module.finBasis K V
  have h1 : (1 : Module.End K V).charpoly =
      (LinearMap.toMatrix b b (1 : Module.End K V)).charpoly :=
    (LinearMap.charpoly_toMatrix (1 : Module.End K V) b).symm
  rw [h1, LinearMap.toMatrix_one]
  have hcp : (1 : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K).charpoly =
      (X - 1) ^ Module.finrank K V := by
    rw [Matrix.charpoly_one, Fintype.card_fin]
  rw [hcp, polyBrauerSum_pow, show (X - 1 : Polynomial K) = X - C 1 by simp,
    polyBrauerSum_X_sub_C, liftUnitZero_one, mul_one]

end BrauerSum

section MatrixBrauerChar

/-- Additivity of `fdRepBrauerChar` on an invariant subrepresentation `U ≤ V`. -/
theorem fdRepBrauerChar_eq_add_quotient {K : Type u} {G : Type v} [Field K] [Group G]
    (σ : Kˣ →* ℂˣ) (V : FDRep K G) (U : Subrepresentation V.ρ) :
    fdRepBrauerChar σ V =
      fdRepBrauerChar σ (FDRep.of U.toRepresentation) +
        fdRepBrauerChar σ (FDRep.of U.quotient) := by
  classical
  funext g
  simp only [Pi.add_apply, fdRepBrauerChar]
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U.toSubmodule
  let eUW : (U.toSubmodule × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U.toSubmodule W hUW
  let eQ : W ≃ₗ[K] (V ⧸ U.toSubmodule) :=
    (Submodule.quotientEquivOfIsCompl U.toSubmodule W hUW).symm
  let bU := Module.finBasis K U.toSubmodule
  let bW := Module.finBasis K W
  let bV : Module.Basis (Fin (Module.finrank K U.toSubmodule) ⊕ Fin (Module.finrank K W)) K V :=
    (bU.prod bW).map eUW
  let bQ : Module.Basis (Fin (Module.finrank K W)) K (V ⧸ U.toSubmodule) := bW.map eQ
  let M := LinearMap.toMatrix bV bV (V.ρ g)
  let M₁₁ := LinearMap.toMatrix bU bU (U.toRepresentation g)
  let M₂₂ := LinearMap.toMatrix bQ bQ (U.quotient g)
  have hM : M = Matrix.fromBlocks M₁₁ (M.toBlocks₁₂) 0 M₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hmem : V.ρ g (bU j : V) ∈ U.toSubmodule := U.apply_mem_toSubmodule g (bU j).2
      have hsymm : eUW.symm (V.ρ g (bU j : V)) = (⟨V.ρ g (bU j : V), hmem⟩, 0) := by
        apply eUW.injective
        rw [eUW.apply_symm_apply]
        change V.ρ g (bU j : V) = V.ρ g (bU j : V) + 0
        rw [add_zero]
      simp only [M, M₁₁, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, bV,
        Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
      change bU.repr (eUW.symm (V.ρ g (eUW (bU j, 0)))).1 i =
        bU.repr (U.toRepresentation g (bU j)) i
      have h0 : eUW (bU j, 0) = (bU j : V) := by
        change (bU j : V) + 0 = (bU j : V)
        rw [add_zero]
      rw [h0, hsymm]
      rfl
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
    · have hmem : V.ρ g (bU j : V) ∈ U.toSubmodule := U.apply_mem_toSubmodule g (bU j).2
      have hsymm : eUW.symm (V.ρ g (bU j : V)) = (⟨V.ρ g (bU j : V), hmem⟩, 0) := by
        apply eUW.injective
        rw [eUW.apply_symm_apply]
        change V.ρ g (bU j : V) = V.ρ g (bU j : V) + 0
        rw [add_zero]
      simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply, bV,
        Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
      change bW.repr (eUW.symm (V.ρ g (eUW (bU j, 0)))).2 i = 0
      have h0 : eUW (bU j, 0) = (bU j : V) := by
        change (bU j : V) + 0 = (bU j : V)
        rw [add_zero]
      rw [h0, hsymm, map_zero]
      rfl
    · have hproj : eQ (eUW.symm (V.ρ g (bW j : V))).2 =
          Submodule.Quotient.mk (V.ρ g (bW j : V)) := by
        have hdecomp : ((eUW.symm (V.ρ g (bW j : V))).1 : V) +
            ((eUW.symm (V.ρ g (bW j : V))).2 : V) = V.ρ g (bW j : V) :=
          eUW.apply_symm_apply (V.ρ g (bW j : V))
        have hmk : Submodule.Quotient.mk (p := U.toSubmodule) (V.ρ g (bW j : V)) =
            Submodule.Quotient.mk (p := U.toSubmodule) ((eUW.symm (V.ρ g (bW j : V))).2 : V) := by
          conv_lhs => rw [← hdecomp]
          rw [Submodule.Quotient.mk_add,
            (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr (eUW.symm (V.ρ g (bW j : V))).1.2,
            zero_add]
        rw [hmk]
        rfl
      simp only [M, M₂₂, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, bV, bQ,
        Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
      change bW.repr (eUW.symm (V.ρ g (eUW (0, bW j)))).2 i =
        bW.repr (eQ.symm (U.quotient g (eQ (bW j)))) i
      have h0 : eUW (0, bW j) = (bW j : V) := by
        change (0 : V) + (bW j : V) = (bW j : V)
        rw [zero_add]
      have hquot : U.quotient g (eQ (bW j)) = Submodule.Quotient.mk (V.ρ g (bW j : V)) := rfl
      rw [h0, hquot, ← hproj, eQ.symm_apply_apply]
  have hcp : LinearMap.charpoly (V.ρ g) =
      LinearMap.charpoly (U.toRepresentation g) * LinearMap.charpoly (U.quotient g) := by
    rw [← LinearMap.charpoly_toMatrix (V.ρ g) bV,
      ← LinearMap.charpoly_toMatrix (U.toRepresentation g) bU,
      ← LinearMap.charpoly_toMatrix (U.quotient g) bQ]
    change M.charpoly = M₁₁.charpoly * M₂₂.charpoly
    rw [hM, Matrix.charpoly_fromBlocks_zero₂₁]
  rw [hcp, polyBrauerSum_mul σ
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero)]
  rfl

/-- Bundle a matrix representation `ρ : G →* GL (Fin N) F` as an object of `FDRep K G` via
`algebraMap F K`. -/
noncomputable def matrixToFDRep {F : Type*} [Field F] (K : Type u) [Field K] [Algebra F K]
    {G : Type v} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) F) : FDRep K G :=
  FDRep.of
    { toFun := fun g ↦
        Matrix.toLin' ((ρ g : Matrix (Fin N) (Fin N) F).map (algebraMap F K))
      map_one' := by
        simp [Matrix.map_one]
        rfl
      map_mul' := fun g h ↦ by
        simp [Units.val_mul, Matrix.map_mul, Matrix.toLin'_mul]
        rfl }

/-- The Brauer lifted class function of a matrix representation `ρ : G →* GL (Fin N) F`. -/
noncomputable def matrixBrauerChar {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) {G : Type*} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) F) (g : G) : ℂ :=
  polyBrauerSum σ (((ρ g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly)

theorem matrixBrauerChar_def {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) {G : Type*} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) F) (g : G) :
    matrixBrauerChar K σ ρ g =
      polyBrauerSum σ (((ρ g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly) := by
  rw [matrixBrauerChar]

theorem matrixBrauerChar_eq_fdRepBrauerChar {F : Type*} [Field F] (K : Type u) [Field K]
    [Algebra F K] (σ : Kˣ →* ℂˣ) {G : Type v} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) F) :
    matrixBrauerChar K σ ρ = fdRepBrauerChar σ (matrixToFDRep K ρ) := by
  funext g
  rw [matrixBrauerChar, fdRepBrauerChar]
  change polyBrauerSum σ (((ρ g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly) =
    polyBrauerSum σ (Matrix.toLin' ((ρ g : Matrix (Fin N) (Fin N) F).map (algebraMap F K))).charpoly
  rw [Matrix.charpoly_toLin']

/-- The Brauer lifted class function of the defining representation of `GL (Fin N) F`. -/
noncomputable def definingBrauerChar (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) (N : ℕ) : GL (Fin N) F → ℂ :=
  matrixBrauerChar K σ (MonoidHom.id (GL (Fin N) F))

theorem definingBrauerChar_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) (N : ℕ) (g : GL (Fin N) F) :
    definingBrauerChar F K σ N g =
      polyBrauerSum σ (((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly) := by
  rw [definingBrauerChar, matrixBrauerChar]
  rfl

end MatrixBrauerChar

end PaperLib.Algebra.KTheory.QuillenFiniteField
