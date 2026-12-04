module

public import PaperLib.KnotTheory.Genus.SeifertGenusSchubertAdd.SeifertEulerGenus
public import PaperLib.KnotTheory.TorusKnot.AlexanderGroupFormula.AlexanderSignatureMilnor
public import PaperLib.NumberTheory.NumericalSemigroup.HilbertSeries
public import TauCeti.KnotTheory.Burau.Reduced.Basic
public import TauCeti.KnotTheory.Markov.Alexander

import PaperLib.NumberTheory.NumericalSemigroup.Irreducible
import TauCeti.GroupTheory.Coprod.Commute
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.Burau.Reduced.Alexander

import all TauCeti.KnotTheory.Markov.Basic

/-!
# Torus-Knot Groups, Numerical Semigroup Alexander Polynomials, and Braid-Seifert Genus

For coprime positive integers `p, q ≥ 1`, this module develops the algebraic, semigroup-theoretic,
and braid-theoretic invariants of the `(p, q)` torus knot under standard Lean axioms:

1. **Torus-knot group**: `x ^ p = y ^ q` generates the center of `TorusKnotGroup p q`
   (`p, q ≥ 2`), with quotient `(ℤ / pℤ) ∗ (ℤ / qℤ)` and Schreier classification
   `TorusKnotGroup p₁ q₁ ≃* TorusKnotGroup p₂ q₂ ↔ {p₁, q₁} = {p₂, q₂}`.
2. **Numerical semigroup and Alexander polynomial**: `S = ⟨p, q⟩` satisfies Sylvester's gap
   pairing, has conductor `(p - 1) * (q - 1)`, and satisfies
   `Δ_{p,q}(X) = 1 - (1 - X) Φ_S(X)`, matching the reduced Burau determinant of `(σ₀ ⋯ σ_{p-2})^q`
   and its Seifert-matrix Conway polynomial.
3. **Genus equality**: `S.numericalGenus`, `algebraicGenus`, and `braidSeifertGenus` all equal
   `(p - 1) * (q - 1) / 2`, bridged with `TauCeti.torusKnot` and `TauCeti.rightHandedTrefoil`.

## Main definitions

* `PaperLib.KnotTheory.TorusKnot.torusKnotQuotientEquivCoprod`: isomorphism
  `TorusKnotGroup p q ⧸ Subgroup.zpowers (x ^ p) ≃* (ℤ / pℤ) ∗ (ℤ / qℤ)`.
* `PaperLib.KnotTheory.TorusKnot.zpowersXPowEquivInt`: isomorphism between the central fiber
  subgroup `⟨x ^ p⟩` and `Multiplicative ℤ` for `p, q ≥ 1`.
* `PaperLib.KnotTheory.TorusKnot.torusBraid`,
  `PaperLib.KnotTheory.TorusKnot.torusBraidWord`,
  `PaperLib.KnotTheory.TorusKnot.torusBraidMarkov`: the `p`-strand single-twist torus braid
  `σ₀ ⋯ σ_{p-2}`, its `q`-fold positive braid word, and its Markov closure.
* `PaperLib.KnotTheory.TorusKnot.torusBurauMatrix`: the `m × m` companion matrix representing the
  reduced Burau action of `torusBraid (m + 1)`.

## Main results

* `PaperLib.KnotTheory.TorusKnot.center_torusKnotGroup`,
  `PaperLib.KnotTheory.TorusKnot.orderOf_x_pow_eq_zero`,
  `PaperLib.KnotTheory.TorusKnot.nonempty_torusKnotGroup_mulEquiv_iff`,
  `PaperLib.KnotTheory.TorusKnot.torusKnotGroup_centerQuotient_classification`: center, infinite
  order of `x ^ p`, and Schreier classification of torus-knot groups.
* `PaperLib.KnotTheory.TorusKnot.mem_closure_pair_iff_not_mem_frobenius_sub`,
  `PaperLib.KnotTheory.TorusKnot.numericalConductor_closure_pair`,
  `PaperLib.KnotTheory.TorusKnot.numericalGenus_closure_pair`: Sylvester pairing, conductor, and
  genus of `⟨p, q⟩`.
* `PaperLib.KnotTheory.TorusKnot.torusKnotAlexanderPoly_eq_one_sub_mul_gapPolynomial`,
  `PaperLib.KnotTheory.TorusKnot.coeff_torusKnotAlexanderPoly_mem`,
  `PaperLib.KnotTheory.TorusKnot.one_sub_X_mul_hilbertSeries_eq_torusKnotAlexanderPoly`:
  semigroup-gap formula, `{-1, 0, 1}` coefficient bound, and Hilbert-series identity.
* `PaperLib.KnotTheory.TorusKnot.det_reducedBurauCol_torusBraid_pow_sub_one`,
  `PaperLib.KnotTheory.TorusKnot.normalizedBurauAlexander_torusBraidMarkov`,
  `PaperLib.KnotTheory.TorusKnot.natDegree_conwayPolynomial_torusBraidMarkov`,
  `PaperLib.KnotTheory.TorusKnot.torusKnot_alexanderCyclotomic_quotient_eq`: reduced Burau
  determinant and Conway/Alexander identification.
* `PaperLib.KnotTheory.TorusKnot.algebraicGenus_torusBraidMarkov`,
  `PaperLib.KnotTheory.TorusKnot.braidSeifertGenus_torusBraidMarkov`,
  `PaperLib.KnotTheory.TorusKnot.torusKnot_numericalSemigroup_frobeniusGenus`: equality of
  semigroup genus, algebraic genus, and braid-Seifert genus.

## References

* J. S. Birman, *Braids, Links, and Mapping Class Groups* (1974), Annals of Mathematics Studies 82,
  Chapters 1 and 3, ISBN 0-691-08149-2.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Chapters 1, 6, and 8, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), De Gruyter Studies in Mathematics 5, Chapters 3 and 8,
  ISBN 3-11-017005-1.
* J. C. Rosales and P. A. García-Sánchez, *Numerical Semigroups* (2009), Developments in Mathematics
  20, Chapters 1–2, doi:10.1007/978-1-4419-0160-6, ISBN 978-1-4419-0159-0.

## Tags

torus knot, torus-knot group, numerical semigroup, Alexander polynomial, Burau representation,
Conway polynomial, Seifert genus
-/

public section

open scoped Polynomial PowerSeries

open KnotTheory PaperLib.KnotTheory.Genus TauCeti TauCeti.KnotTheory

namespace PaperLib.KnotTheory.TorusKnot

/-! ### Part 1: Torus-Knot Group, Center, Free-Product Quotient, and Schreier Classification -/

/-- The subgroup generated by the central element `x^p = y^q` in `TorusKnotGroup p q` is normal. -/
scoped instance instNormalZPowersXPow (p q : ℕ) :
    (Subgroup.zpowers (TorusKnotGroup.x p q ^ p)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (TorusKnotGroup.x_pow_mem_center p q))

private def zmodPowHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  let base : ℤ →+ Additive G :=
    { toFun := fun k ↦ Additive.ofMul (g ^ k), map_zero' := by simp
      map_add' := fun a b ↦ by
        change Additive.ofMul (g ^ (a + b)) = Additive.ofMul (g ^ a * g ^ b); rw [zpow_add] }
  let f : ZMod n →+ Additive G := ZMod.lift n ⟨base, by
    change Additive.ofMul (g ^ (n : ℤ)) = Additive.ofMul 1; rw [zpow_natCast, hg]⟩
  { toFun := fun k ↦ Additive.toMul (f (Multiplicative.toAdd k)), map_one' := by simp
    map_mul' := fun a b ↦ by
      change Additive.toMul (f (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
      rw [map_add]; rfl }

private theorem zmodPowHom_ofAdd_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    zmodPowHom n g hg (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  dsimp only [zmodPowHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd, show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm, ZMod.lift_coe]
  simp

private theorem zmodHom_ext {G : Type*} [Group G] (n : ℕ) {f h : Multiplicative (ZMod n) →* G}
    (h1 : f (Multiplicative.ofAdd (1 : ZMod n)) = h (Multiplicative.ofAdd (1 : ZMod n))) :
    f = h := by
  refine DFunLike.ext f h fun x ↦ ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  rw [show x = (Multiplicative.ofAdd (1 : ZMod n)) ^ k from
    Multiplicative.toAdd.injective (by simp [← ofAdd_zsmul, hk]), map_zpow, map_zpow, h1]

private theorem pow_ofAdd_one_zmod (n : ℕ) : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 :=
  Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])

/-- Explicit isomorphism `G_{p,q} / ⟨x^p⟩ ≃* (ℤ/pℤ) ∗ (ℤ/qℤ)`. -/
def torusKnotQuotientEquivCoprod (p q : ℕ) :
    TorusKnotGroup p q ⧸ Subgroup.zpowers (TorusKnotGroup.x p q ^ p) ≃*
      Monoid.Coprod (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
  let N := Subgroup.zpowers (TorusKnotGroup.x p q ^ p)
  let inl1 : Monoid.Coprod (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p))
  let inr1 : Monoid.Coprod (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q))
  let hrel : inl1 ^ p = inr1 ^ q := by
    simp only [inl1, inr1, ← map_pow, pow_ofAdd_one_zmod, map_one]
  let φ : TorusKnotGroup p q →*
      Monoid.Coprod (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
    TorusKnotGroup.lift inl1 inr1 hrel
  let hker : N ≤ φ.ker := Subgroup.zpowers_le.mpr <| by
    rw [MonoidHom.mem_ker, map_pow]; simp [φ, inl1, ← map_pow, pow_ofAdd_one_zmod]
  let toFun := QuotientGroup.lift N φ hker
  let xBar : TorusKnotGroup p q ⧸ N := QuotientGroup.mk (TorusKnotGroup.x p q)
  let yBar : TorusKnotGroup p q ⧸ N := QuotientGroup.mk (TorusKnotGroup.y p q)
  let hxBar : xBar ^ p = 1 := by
    change QuotientGroup.mk (TorusKnotGroup.x p q ^ p) = (1 : TorusKnotGroup p q ⧸ N)
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let hyBar : yBar ^ q = 1 := by
    change QuotientGroup.mk (TorusKnotGroup.y p q ^ q) = (1 : TorusKnotGroup p q ⧸ N)
    rw [← TorusKnotGroup.x_pow_eq_y_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let invFun := Monoid.Coprod.lift (zmodPowHom p xBar hxBar) (zmodPowHom q yBar hyBar)
  MonoidHom.toMulEquiv toFun invFun
    (QuotientGroup.monoidHom_ext _ <| TorusKnotGroup.hom_ext
      (by change invFun (toFun (QuotientGroup.mk (TorusKnotGroup.x p q))) = xBar
          simp [toFun, invFun, φ, inl1, zmodPowHom_ofAdd_one])
      (by change invFun (toFun (QuotientGroup.mk (TorusKnotGroup.y p q))) = yBar
          simp [toFun, invFun, φ, inr1, zmodPowHom_ofAdd_one]))
    (Monoid.Coprod.hom_ext
      (zmodHom_ext p (by simp [toFun, invFun, φ, inl1, zmodPowHom_ofAdd_one, xBar]))
      (zmodHom_ext q (by simp [toFun, invFun, φ, inr1, zmodPowHom_ofAdd_one, yBar])))

/-- Image of the coset `[x]` under `torusKnotQuotientEquivCoprod`. -/
@[simp] theorem torusKnotQuotientEquivCoprod_mk_x (p q : ℕ) :
    torusKnotQuotientEquivCoprod p q (QuotientGroup.mk (TorusKnotGroup.x p q)) =
      Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p)) := by
  simp [torusKnotQuotientEquivCoprod]

/-- Image of the coset `[y]` under `torusKnotQuotientEquivCoprod`. -/
@[simp] theorem torusKnotQuotientEquivCoprod_mk_y (p q : ℕ) :
    torusKnotQuotientEquivCoprod p q (QuotientGroup.mk (TorusKnotGroup.y p q)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q)) := by
  simp [torusKnotQuotientEquivCoprod]

/-- Inverse image of the left generator under `torusKnotQuotientEquivCoprod`. -/
@[simp] theorem torusKnotQuotientEquivCoprod_symm_inl_one (p q : ℕ) :
    (torusKnotQuotientEquivCoprod p q).symm
        (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p))) =
      QuotientGroup.mk (TorusKnotGroup.x p q) := by
  simp [torusKnotQuotientEquivCoprod, zmodPowHom_ofAdd_one]

/-- Inverse image of the right generator under `torusKnotQuotientEquivCoprod`. -/
@[simp] theorem torusKnotQuotientEquivCoprod_symm_inr_one (p q : ℕ) :
    (torusKnotQuotientEquivCoprod p q).symm
        (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q))) =
      QuotientGroup.mk (TorusKnotGroup.y p q) := by
  simp [torusKnotQuotientEquivCoprod, zmodPowHom_ofAdd_one]

/-- The quotient `G_{p,q} / ⟨x^p⟩` is nonabelian whenever `p, q ≥ 2`. -/
theorem quotient_not_commute_of_ge_two {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Commute (QuotientGroup.mk (TorusKnotGroup.x p q) :
        TorusKnotGroup p q ⧸ Subgroup.zpowers (TorusKnotGroup.x p q ^ p))
      (QuotientGroup.mk (TorusKnotGroup.y p q)) := by
  intro hcomm
  have h1 := hcomm.map (torusKnotQuotientEquivCoprod p q).toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, torusKnotQuotientEquivCoprod_mk_x,
    torusKnotQuotientEquivCoprod_mk_y, Monoid.Coprod.commute_inl_inr_iff] at h1
  have hp1 : Fact (1 < p) := ⟨by omega⟩; have hq1 : Fact (1 < q) := ⟨by omega⟩
  rcases h1 with h | h
  · exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg Multiplicative.toAdd h)
  · exact (one_ne_zero : (1 : ZMod q) ≠ 0) (by simpa using congrArg Multiplicative.toAdd h)

/-- For `p, q ≥ 2`, the center of `TorusKnotGroup p q` is generated by `x^p = y^q`. -/
theorem center_torusKnotGroup {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (TorusKnotGroup.x p q ^ p) :=
  ConcordanceTorusVassiliev.center_torusKnotGroup_eq_zpowers hp hq

private def torusKnotToInt (p q : ℕ) : TorusKnotGroup p q →* Multiplicative ℤ :=
  TorusKnotGroup.lift (Multiplicative.ofAdd (q : ℤ)) (Multiplicative.ofAdd (p : ℤ))
    (Multiplicative.toAdd.injective (by simp [← ofAdd_nsmul, mul_comm]))

/-- For `p, q ≥ 1`, the central element `x^p = y^q` in `TorusKnotGroup p q` has infinite order. -/
theorem orderOf_x_pow_eq_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    orderOf (TorusKnotGroup.x p q ^ p) = 0 := by
  rw [orderOf_eq_zero_iff]; intro hfin
  obtain ⟨n, hn_pos, hn⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp ((torusKnotToInt p q).isOfFinOrder hfin)
  have h0 : (n : ℤ) * ((p : ℤ) * q) = 0 := by
    simpa [torusKnotToInt, ← ofAdd_nsmul, nsmul_eq_mul] using congrArg Multiplicative.toAdd hn
  have hpq : (1 : ℤ) ≤ (p : ℤ) * q := by nlinarith
  rcases mul_eq_zero.mp h0 with h | h <;> omega

/-- For `p, q ≥ 1`, the center subgroup `⟨x^p⟩` is isomorphic to `Multiplicative ℤ`. -/
noncomputable def zpowersXPowEquivInt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Subgroup.zpowers (TorusKnotGroup.x p q ^ p) ≃* Multiplicative ℤ :=
  let φ : Multiplicative ℤ →* Subgroup.zpowers (TorusKnotGroup.x p q ^ p) :=
    (zpowersHom _ (TorusKnotGroup.x p q ^ p)).codRestrict _ fun k ↦
      ⟨Multiplicative.toAdd k, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ Multiplicative.toAdd.injective ?_,
      fun ⟨_, k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩⟩
    have h : Multiplicative.toAdd (torusKnotToInt p q ((TorusKnotGroup.x p q ^ p) ^
        Multiplicative.toAdd a)) = Multiplicative.toAdd (torusKnotToInt p q
        ((TorusKnotGroup.x p q ^ p) ^ Multiplicative.toAdd b)) :=
      congrArg (fun u : Subgroup.zpowers (TorusKnotGroup.x p q ^ p) ↦
        Multiplicative.toAdd (torusKnotToInt p q u.1)) hab
    simp only [map_zpow, map_pow, torusKnotToInt, TorusKnotGroup.lift_x, toAdd_zpow, toAdd_pow,
      toAdd_ofAdd, smul_eq_mul, nsmul_eq_mul] at h
    exact mul_right_cancel₀ (by nlinarith : ((p : ℤ) * q) ≠ 0) h
  let e := MulEquiv.ofBijective φ hbij
  MonoidHom.toMulEquiv e.symm.toMonoidHom φ
    (MonoidHom.ext fun x ↦ e.apply_symm_apply x)
    (MonoidHom.ext fun x ↦ e.symm_apply_apply x)

/-- Inverse evaluation of `zpowersXPowEquivInt` on `Multiplicative.ofAdd k`. -/
@[simp]
theorem zpowersXPowEquivInt_symm_ofAdd {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℤ) :
    ((zpowersXPowEquivInt hp hq).symm (Multiplicative.ofAdd k) : TorusKnotGroup p q) =
      (TorusKnotGroup.x p q ^ p) ^ k :=
  (rfl)

/-- Forward evaluation of `zpowersXPowEquivInt` on `(x ^ p) ^ k`. -/
@[simp]
theorem zpowersXPowEquivInt_apply_zpow {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℤ) :
    zpowersXPowEquivInt hp hq ⟨(TorusKnotGroup.x p q ^ p) ^ k, k, rfl⟩ =
      Multiplicative.ofAdd k :=
  (zpowersXPowEquivInt hp hq).apply_symm_apply (Multiplicative.ofAdd k)

/-- **Schreier's classification of torus-knot groups**: for `p₁, q₁, p₂, q₂ ≥ 2`,
`G_{p₁,q₁} ≃* G_{p₂,q₂}` iff `{p₁, q₁} = {p₂, q₂}`. -/
theorem nonempty_torusKnotGroup_mulEquiv_iff {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 2 ≤ p₁) (hq₁ : 2 ≤ q₁) (hp₂ : 2 ≤ p₂) (hq₂ : 2 ≤ q₂) :
    Nonempty (TorusKnotGroup p₁ q₁ ≃* TorusKnotGroup p₂ q₂) ↔
      (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂) := by
  rw [ConcordanceTorusVassiliev.torusKnotGroup_iso_iff_pair_eq hp₁ hq₁ hp₂ hq₂, Finset.ext_iff]
  constructor
  · intro h
    have h1 := (h p₁).mp (by simp); have h2 := (h q₁).mp (by simp)
    have h3 := (h p₂).mpr (by simp); have h4 := (h q₂).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4; tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [or_comm]

/-- Non-isomorphism witness: the `(2, 3)` and `(2, 5)` torus-knot groups are not isomorphic. -/
theorem not_nonempty_torusKnotGroup_two_three_equiv_two_five :
    ¬ Nonempty (TorusKnotGroup 2 3 ≃* TorusKnotGroup 2 5) := by
  rw [nonempty_torusKnotGroup_mulEquiv_iff (by omega) (by omega) (by omega) (by omega)]
  omega

/-- Isomorphism witness: the `(2, 3)` and `(3, 2)` torus-knot groups are isomorphic. -/
theorem nonempty_torusKnotGroup_two_three_equiv_three_two :
    Nonempty (TorusKnotGroup 2 3 ≃* TorusKnotGroup 3 2) :=
  ⟨ConcordanceTorusVassiliev.torusKnotGroupSymm 2 3⟩

/-- **Center, Free-Product Quotient, and Schreier Classification of Torus-Knot Groups**. -/
theorem torusKnotGroup_centerQuotient_classification {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 2 ≤ p₁) (hq₁ : 2 ≤ q₁) (hp₂ : 2 ≤ p₂) (hq₂ : 2 ≤ q₂) :
    Subgroup.center (TorusKnotGroup p₁ q₁) = Subgroup.zpowers (TorusKnotGroup.x p₁ q₁ ^ p₁) ∧
      orderOf (TorusKnotGroup.x p₁ q₁ ^ p₁) = 0 ∧
      Nonempty (TorusKnotGroup p₁ q₁ ⧸ Subgroup.zpowers (TorusKnotGroup.x p₁ q₁ ^ p₁) ≃*
        Monoid.Coprod (Multiplicative (ZMod p₁)) (Multiplicative (ZMod q₁))) ∧
      (Nonempty (TorusKnotGroup p₁ q₁ ≃* TorusKnotGroup p₂ q₂) ↔
        (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂)) ∧
      ¬ Nonempty (TorusKnotGroup 2 3 ≃* TorusKnotGroup 2 5) ∧
      Nonempty (TorusKnotGroup 2 3 ≃* TorusKnotGroup 3 2) :=
  ⟨center_torusKnotGroup hp₁ hq₁, orderOf_x_pow_eq_zero (by omega) (by omega),
    ⟨torusKnotQuotientEquivCoprod p₁ q₁⟩,
    nonempty_torusKnotGroup_mulEquiv_iff hp₁ hq₁ hp₂ hq₂,
    not_nonempty_torusKnotGroup_two_three_equiv_two_five,
    nonempty_torusKnotGroup_two_three_equiv_three_two⟩

/-! ### Part 2: Numerical Semigroup `⟨p, q⟩` and Exact Alexander Polynomial -/

private theorem frobenius_add_one_eq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (p * q - p - q) + 1 = (p - 1) * (q - 1) := by
  have hle : p + q ≤ p * q := by nlinarith
  have h1 : p ≤ p * q := by omega
  have h2 : q ≤ p * q - p := by omega
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, h1, h2]; ring

/-- **Sylvester's pairing** for the two-generator numerical semigroup `S = ⟨p, q⟩`: for coprime
`p, q ≥ 2` and every `n ≤ p * q - p - q`, `n ∈ S` if and only if `p * q - p - q - n ∉ S`. -/
theorem mem_closure_pair_iff_not_mem_frobenius_sub {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hn : n ≤ p * q - p - q) :
    n ∈ AddSubmonoid.closure ({p, q} : Set ℕ) ↔
      p * q - p - q - n ∉ AddSubmonoid.closure ({p, q} : Set ℕ) := by
  have hFrob := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))
  constructor
  · -- Step 1: If `n ∈ S`, then `F - n ∉ S`, else `F = n + (F - n) ∈ S`.
    intro hmem hsub
    have hadd := add_mem hmem hsub
    rw [Nat.add_sub_of_le hn] at hadd
    exact hFrob.1 hadd
  · -- Step 2: If `F - n ∉ S`, reduce Bezout's representation modulo `p` to exhibit `n ∈ S`.
    intro hnot; by_contra hmem
    have hbez : ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one, Nat.cast_one] at hg; linarith
    let m : ℤ := (p * q - p - q - n : ℕ)
    let x := m * Nat.gcdA p q + (m * Nat.gcdB p q / p) * q
    let y := m * Nat.gcdB p q % p
    have hp0 : (0 : ℤ) < p := by omega
    have hy0 : 0 ≤ y := Int.emod_nonneg _ hp0.ne'
    have hylt : y < p := Int.emod_lt_of_pos _ hp0
    have hxy : x * p + y * q = m := by
      have hdiv : (p : ℤ) * (m * Nat.gcdB p q / p) + y = m * Nat.gcdB p q :=
        Int.mul_ediv_add_emod _ p
      calc x * p + y * q = (m * Nat.gcdA p q) * p + ((p : ℤ) * (m * Nat.gcdB p q / p) + y) * q :=
          by ring
        _ = m * ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by rw [hdiv]; ring
        _ = m := by rw [hbez, mul_one]
    by_cases hx : 0 ≤ x
    · apply hnot
      rw [AddSubmonoid.mem_closure_pair]
      refine ⟨x.toNat, y.toNat, ?_⟩
      simp only [smul_eq_mul]
      zify; rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy0]; exact hxy
    · apply hmem
      rw [AddSubmonoid.mem_closure_pair]
      refine ⟨(-1 - x).toNat, ((p : ℤ) - 1 - y).toNat, ?_⟩
      simp only [smul_eq_mul]
      zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      have hmn : (m : ℤ) + n = (p : ℤ) * q - p - q := by
        have h1 : p + q ≤ p * q := by nlinarith
        have h2 : (p * q - p - q - n : ℕ) + n = p * q - p - q := Nat.sub_add_cancel hn
        have h3 : ((p * q - p - q : ℕ) : ℤ) = (p : ℤ) * q - p - q := by omega
        dsimp only [m]; omega
      linarith

/-- For coprime `p, q ≥ 2`, the conductor of `⟨p, q⟩` is `(p - 1) * (q - 1)`. -/
theorem numericalConductor_closure_pair {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalConductor = (p - 1) * (q - 1) := by
  have hadd := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure ({p, q} : Set ℕ))
  rw [AddSubmonoid.numericalFrobenius_closure_pair hcop (by omega) (by omega)] at hadd
  have hmul : (((p - 1) * (q - 1) : ℕ) : ℤ) = (p : ℤ) * q - p - q + 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]; ring
  exact Int.ofNat.inj (hadd.symm.trans hmul.symm)

/-- For coprime `p, q ≥ 2`, the numerical semigroup genus of `⟨p, q⟩` is `(p - 1) * (q - 1) / 2`. -/
theorem numericalGenus_closure_pair {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalGenus = (p - 1) * (q - 1) / 2 := by
  classical
  let S := AddSubmonoid.closure ({p, q} : Set ℕ)
  have hS := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff p q).mpr hcop
  have hcond := numericalConductor_closure_pair hp hq hcop
  have hF1 := frobenius_add_one_eq hp hq
  let A := (Finset.range ((p - 1) * (q - 1))).filter (· ∈ S)
  let B := (Finset.range ((p - 1) * (q - 1))).filter (· ∉ S)
  have hAB : A.card + B.card = (p - 1) * (q - 1) := by
    simpa [A, B, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range ((p - 1) * (q - 1))) (p := (· ∈ S))
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun n _ ↦ p * q - p - q - n) ?_ ?_ ?_
    · intro n hn; simp only [A, B, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨by omega, (mem_closure_pair_iff_not_mem_frobenius_sub hp hq hcop (by omega)).mp hn.2⟩
    · intro a ha b hb hab; simp only [A, Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro n hn; simp only [A, B, Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨p * q - p - q - n, ⟨by omega, ?_⟩, by omega⟩
      have hiff := mem_closure_pair_iff_not_mem_frobenius_sub hp hq hcop
        (n := p * q - p - q - n) (by omega)
      rw [show p * q - p - q - (p * q - p - q - n) = n by omega] at hiff
      exact hiff.mpr hn.2
  have hB_eq : (B : Set ℕ) = S.numericalGaps := by
    ext n; simp only [B, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      AddSubmonoid.mem_numericalGaps]
    refine ⟨And.right, fun hnot ↦ ⟨?_, hnot⟩⟩
    by_contra hge; exact hnot (AddSubmonoid.mem_of_numericalConductor_le hS (by rw [hcond]; omega))
  have hgen : S.numericalGenus = B.card := by
    rw [AddSubmonoid.numericalGenus_def, ← hB_eq, Set.ncard_coe_finset]
  dsimp only [S] at hgen; rw [hgen]; omega

private theorem one_sub_X_pow_mul_semigroupGapPoly {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (1 - Polynomial.X ^ p) * (1 - Polynomial.X ^ q) *
        (1 - (1 - Polynomial.X) * (AddSubmonoid.closure ({p, q} : Set ℕ)).gapPolynomial ℤ) =
      (1 - Polynomial.X ^ (p * q)) * (1 - Polynomial.X) := by
  let S := AddSubmonoid.closure ({p, q} : Set ℕ)
  have h1 := AddSubmonoid.one_sub_X_mul_hilbertNumerator S ![p, q]
  have h2 := AddSubmonoid.hilbertNumerator_closure_pair (by omega : 0 < p) (by omega : 0 < q) hcop
  have h3 : AddSubmonoid.hilbertDenominator ℤ ![p, q] =
      (1 - Polynomial.X ^ p) * (1 - Polynomial.X ^ q) := by
    rw [AddSubmonoid.hilbertDenominator_def, Fin.prod_univ_two]; rfl
  rw [← h3, ← h1, h2, mul_comm]

private theorem closure_zero_one_eq_top : AddSubmonoid.closure ({0, 1} : Set ℕ) = ⊤ :=
  eq_top_iff.mpr fun n _ ↦ by
    have h := nsmul_mem (AddSubmonoid.subset_closure (by simp : (1 : ℕ) ∈ ({0, 1} : Set ℕ))) n
    rwa [smul_eq_mul, mul_one] at h

/-- For coprime `p, q : ℕ`, `ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q` equals the
numerical-semigroup gap polynomial formula `1 - (1 - X) Φ_{⟨p,q⟩}(X)`. -/
theorem torusKnotAlexanderPoly_eq_one_sub_mul_gapPolynomial {p q : ℕ} (hcop : Nat.Coprime p q) :
    ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q =
      1 - (1 - Polynomial.X) * (AddSubmonoid.closure ({p, q} : Set ℕ)).gapPolynomial ℤ := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by simpa [Nat.Coprime, Nat.gcd_zero_left] using hcop
    subst hq1
    rw [ConcordanceTorusVassiliev.torusKnotAlexanderPoly_def, closure_zero_one_eq_top,
      AddSubmonoid.gapPolynomial_top]
    simp
  · by_cases hq0 : q = 0
    · subst hq0
      have hp1 : p = 1 := by simpa [Nat.Coprime, Nat.gcd_zero_right] using hcop
      subst hp1
      rw [ConcordanceTorusVassiliev.torusKnotAlexanderPoly_def, Set.pair_comm 1 0,
        closure_zero_one_eq_top, AddSubmonoid.gapPolynomial_top]
      simp
    · have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hMp : (Polynomial.X ^ p - 1 : ℤ[X]).Monic := by
        simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hp0
      have hMq : (Polynomial.X ^ q - 1 : ℤ[X]).Monic := by
        simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hq0
      apply mul_left_cancel₀ (mul_ne_zero hMp.ne_zero hMq.ne_zero)
      rw [ConcordanceTorusVassiliev.torusKnotAlexanderPoly_mul_eq hq hcop,
        show (Polynomial.X ^ p - 1 : ℤ[X]) * (Polynomial.X ^ q - 1) =
          (1 - Polynomial.X ^ p) * (1 - Polynomial.X ^ q) by ring,
        one_sub_X_pow_mul_semigroupGapPoly hp hq hcop]
      ring

/-- All coefficients of `ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q` lie in
`{-1, 0, 1}`. -/
theorem coeff_torusKnotAlexanderPoly_mem {p q : ℕ} (hcop : Nat.Coprime p q) (n : ℕ) :
    (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).coeff n ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  let S := AddSubmonoid.closure ({p, q} : Set ℕ)
  have hS := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff p q).mpr hcop
  have hexp : ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q =
      1 - S.gapPolynomial ℤ + Polynomial.X * S.gapPolynomial ℤ := by
    rw [torusKnotAlexanderPoly_eq_one_sub_mul_gapPolynomial hcop]; ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one]
  cases n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Polynomial.coeff_X_mul_zero,
      AddSubmonoid.coeff_gapPolynomial_of_mem hS (zero_mem S)]; simp
  | succ k =>
    rw [ite_eq_right_iff.mpr (by omega), Polynomial.coeff_X_mul,
      AddSubmonoid.coeff_gapPolynomial hS (k + 1), AddSubmonoid.coeff_gapPolynomial hS k]
    split_ifs <;> simp

/-- Power-series identity `(1 - X) H_{⟨p,q⟩}(X) = Δ_{p,q}(X)` in `ℤ⟦X⟧`. -/
theorem one_sub_X_mul_hilbertSeries_eq_torusKnotAlexanderPoly {p q : ℕ}
    (hcop : Nat.Coprime p q) :
    (1 - PowerSeries.X) * (AddSubmonoid.closure ({p, q} : Set ℕ)).hilbertSeries ℤ =
      (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q : ℤ⟦X⟧) := by
  have hS := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff p q).mpr hcop
  rw [AddSubmonoid.one_sub_X_mul_hilbertSeries hS,
    torusKnotAlexanderPoly_eq_one_sub_mul_gapPolynomial hcop]
  simp

/-! ### Part 2B: Torus Braid, Reduced Burau Companion Matrix, and Conway/Alexander Bridge -/

/-- The single-twist `p`-strand torus braid `σ₀ σ₁ ⋯ σ_{p-2}` in `BraidGroup p`. -/
def torusBraid (p : ℕ) : BraidGroup p := ((List.finRange (p - 1)).map BraidGroup.sigma).prod

/-- Defining formula for `torusBraid p`. -/
theorem torusBraid_def (p : ℕ) :
    torusBraid p = ((List.finRange (p - 1)).map BraidGroup.sigma).prod :=
  (rfl)

/-- On `0` strands, `torusBraid 0` is `1`. -/
@[simp] theorem torusBraid_zero : torusBraid 0 = 1 := by
  simp [torusBraid_def]

/-- On `1` strand, `torusBraid 1` is `1`. -/
@[simp] theorem torusBraid_one : torusBraid 1 = 1 := by
  simp [torusBraid_def]

/-- On `2` strands, `torusBraid 2` is `BraidGroup.sigma 0`. -/
@[simp] theorem torusBraid_two : torusBraid 2 = BraidGroup.sigma 0 := by
  simp [torusBraid_def, List.finRange_succ]

/-- The positive braid word `((0, 1), ..., (p - 2, 1))^q` representing the `(p, q)` torus braid. -/
def torusBraidWord (p q : ℕ) : BraidWord p :=
  (List.replicate q ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ)))).flatten

/-- Defining formula for `torusBraidWord p q`. -/
theorem torusBraidWord_def (p q : ℕ) :
    torusBraidWord p q =
      (List.replicate q ((List.finRange (p - 1)).map fun i ↦ (i, (1 : ℤˣ)))).flatten :=
  (rfl)

/-- On `0` twists, `torusBraidWord p 0` is the empty braid word. -/
@[simp] theorem torusBraidWord_zero (p : ℕ) : torusBraidWord p 0 = [] := by
  simp [torusBraidWord_def]

/-- Every letter in `torusBraidWord p q` has positive sign `1`. -/
theorem snd_eq_one_of_mem_torusBraidWord {p q : ℕ} {x : Fin (p - 1) × ℤˣ}
    (hx : x ∈ torusBraidWord p q) : x.2 = 1 := by
  rw [torusBraidWord_def, List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
  rcases List.mem_map.mp hxl with ⟨_, _, rfl⟩
  rfl

/-- The Markov braid `⟨p - 1, (σ₀ ⋯ σ_{p-2})^q⟩` closing to the `(p, q)` torus link. -/
@[expose] def torusBraidMarkov (p q : ℕ) : MarkovBraid := ⟨p - 1, torusBraid (p - 1 + 1) ^ q⟩

/-- Defining formula for `torusBraidMarkov p q`. -/
theorem torusBraidMarkov_def (p q : ℕ) :
    torusBraidMarkov p q = ⟨p - 1, torusBraid (p - 1 + 1) ^ q⟩ :=
  (rfl)

/-- The `predStrands` field of `torusBraidMarkov p q` is `p - 1`. -/
@[simp] theorem torusBraidMarkov_predStrands (p q : ℕ) :
    (torusBraidMarkov p q).predStrands = p - 1 :=
  rfl

/-- The `braid` field of `torusBraidMarkov p q` is `torusBraid (p - 1 + 1) ^ q`. -/
@[simp] theorem torusBraidMarkov_braid (p q : ℕ) :
    (torusBraidMarkov p q).braid = torusBraid (p - 1 + 1) ^ q :=
  rfl

private theorem toBraid_map_pos {p : ℕ} (l : List (Fin (p - 1))) :
    BraidWord.toBraid (l.map fun i ↦ (i, (1 : ℤˣ))) = (l.map BraidGroup.sigma).prod := by
  induction l with
  | nil => simp [BraidWord.toBraid_nil]
  | cons a t ih => simp [BraidWord.toBraid_cons, ih]

/-- The braid represented by `torusBraidWord p q` is `torusBraid p ^ q`. -/
theorem toBraid_torusBraidWord (p q : ℕ) : (torusBraidWord p q).toBraid = torusBraid p ^ q := by
  rw [torusBraidWord_def, torusBraid_def]
  induction q with
  | zero => simp [BraidWord.toBraid_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, BraidWord.toBraid_append, ih, toBraid_map_pos,
      pow_succ']

/-- The length of `torusBraidWord p q` is `q * (p - 1)`. -/
theorem length_torusBraidWord (p q : ℕ) : (torusBraidWord p q).length = q * (p - 1) := by
  rw [torusBraidWord_def, List.length_flatten, List.map_replicate, List.sum_replicate,
    List.length_map, List.length_finRange, smul_eq_mul]

/-- Every level `i : Fin (p - 1)` appears in `torusBraidWord p q` whenever `q ≥ 1`. -/
theorem exists_mem_torusBraidWord_fst {p q : ℕ} (hq : 1 ≤ q) (i : Fin (p - 1)) :
    ∃ x ∈ torusBraidWord p q, x.1 = i :=
  ⟨(i, 1), List.mem_flatten.mpr ⟨_, List.mem_replicate.mpr ⟨by omega, rfl⟩,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩, rfl⟩

/-- The exponent sum of `torusBraid p ^ q` is `q * (p - 1)`. -/
theorem exponentSum_torusBraid_pow (p q : ℕ) :
    ArtinGroup.exponentSum _ (torusBraid p ^ q) =
      Multiplicative.ofAdd ((q * (p - 1) : ℕ) : ℤ) := by
  rw [← toBraid_torusBraidWord, BraidWord.exponentSum_toBraid]; congr 1
  have h1 : ((torusBraidWord p q).map fun x ↦ (x.2 : ℤ)) =
      List.replicate (torusBraidWord p q).length (1 : ℤ) := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy ↦ ?_⟩
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [snd_eq_one_of_mem_torusBraidWord hx, Units.val_one]
  rw [h1, List.sum_replicate, length_torusBraidWord]; simp

private theorem permHom_torusBraid_prefix (m k : ℕ) (hk : k ≤ m) (x : Fin (m + 1)) :
    ((((List.finRange m).take k).map
        (BraidGroup.transposition (n := m + 1))).prod x : ℕ) =
      if (x : ℕ) < k then (x : ℕ) + 1 else if (x : ℕ) = k then 0 else (x : ℕ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Equiv.Perm.mul_apply]
    have htr : (BraidGroup.transposition (n := m + 1) ⟨k, hk⟩ x : ℕ) =
        if (x : ℕ) = k then k + 1 else if (x : ℕ) = k + 1 then k else (x : ℕ) :=
      BraidGroup.val_transposition_apply (n := m + 1) ⟨k, hk⟩ x
    rw [ih (by omega), htr]; split_ifs <;> omega

private theorem permHom_torusBraid (m : ℕ) :
    BraidGroup.permHom (m + 1) (torusBraid (m + 1)) = finRotate (m + 1) := by
  ext x
  change (BraidGroup.permHom (m + 1)
    ((List.finRange m).map (fun i : Fin m ↦ BraidGroup.sigma (n := m + 1) i)).prod x : ℕ) = _
  rw [map_list_prod, List.map_map,
    show (BraidGroup.permHom (m + 1) ∘ fun i : Fin m ↦ BraidGroup.sigma (n := m + 1) i) =
      fun i : Fin m ↦ BraidGroup.transposition (n := m + 1) i from
      funext fun i ↦ BraidGroup.permHom_sigma (n := m + 1) i]
  have h := permHom_torusBraid_prefix m m le_rfl x
  rw [show (List.finRange m).take m = List.finRange m by simp] at h
  rw [h, coe_finRotate]; have hx := x.isLt
  by_cases hxm : (x : ℕ) = m
  · have hlast : x = Fin.last m := Fin.ext hxm; simp [hlast]
  · have hne : x ≠ Fin.last m := fun heq ↦ hxm (congrArg Fin.val heq)
    simp [show (x : ℕ) < m by omega, hne]

/-- For coprime `p, q` with `p ≥ 2`, the `(p, q)` torus braid closes to a single-component knot. -/
theorem componentCount_torusBraidMarkov {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) :
    (torusBraidMarkov p q).componentCount = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
  rw [torusBraidMarkov_def, Nat.add_sub_cancel]
  change orbitCount (BraidGroup.permHom (m + 1) (torusBraid (m + 1) ^ q)) = 1
  rw [map_pow, permHom_torusBraid, Equiv.Perm.orbitCount_eq_card_parts_partition,
    parts_partition_finRotate_pow (Nat.succ_ne_zero m) hcop.symm, Multiset.card_singleton]

/-- The `m × m` companion matrix representing the reduced Burau action of `torusBraid (m + 1)`. -/
def torusBurauMatrix (m : ℕ) {R : Type*} [Ring R] (t : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a b ↦
    if (b : ℕ) + 1 = m then -t ^ (m - (a : ℕ)) else if (b : ℕ) + 1 = (a : ℕ) then 1 else 0

/-- Entry formula for the torus Burau companion matrix `torusBurauMatrix m t`. -/
theorem torusBurauMatrix_apply (m : ℕ) {R : Type*} [Ring R] (t : R) (a b : Fin m) :
    torusBurauMatrix m t a b =
      if (b : ℕ) + 1 = m then -t ^ (m - (a : ℕ))
      else if (b : ℕ) + 1 = (a : ℕ) then 1 else 0 :=
  (rfl)

private abbrev redBurauElem (m : ℕ) {R : Type*} [CommRing R] (t : R) (i : Fin m) :
    Matrix (Fin m) (Fin m) R :=
  reducedBurauColMatrix (n := m + 1) t i

private theorem matrix_mul_redBurauElem_apply {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (t : R) (k a b : Fin m) :
    (A * redBurauElem m t k) a b =
      (if b = k then 0 else A a b) + A a k * redBurauElem m t k k b := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hsum : ∑ c ∈ Finset.univ.erase k, A a c * redBurauElem m t k c b =
      if b = k then 0 else A a b := by
    have hterm : ∀ c ∈ Finset.univ.erase k,
        A a c * redBurauElem m t k c b = if c = b then A a c else 0 := fun c hc ↦ by
      change A a c * reducedBurauColMatrix (n := m + 1) t k c b = _
      rw [reducedBurauColMatrix_apply_of_ne (n := m + 1) t (Finset.ne_of_mem_erase hc) b]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hbk : b = k
    · subst hbk; simp
    · simp [hbk]
  rw [hsum, add_comm]

private theorem redBurauElem_diag_row {m : ℕ} {R : Type*} [CommRing R] (t : R) (k b : Fin m) :
    redBurauElem m t k k b =
      if (b : ℕ) + 1 = (k : ℕ) then 1 else if (b : ℕ) = (k : ℕ) then -t
      else if (b : ℕ) = (k : ℕ) + 1 then t else 0 := by
  rw [redBurauElem]
  by_cases h1 : (b : ℕ) + 1 = (k : ℕ)
  · rw [reducedBurauColMatrix_apply_of_succ_rev (n := m + 1) t h1]; simp [h1]
  · by_cases h2 : (b : ℕ) = (k : ℕ)
    · have hb : b = k := Fin.ext h2; subst hb
      rw [reducedBurauColMatrix_apply_self (n := m + 1) t]; simp
    · by_cases h3 : (b : ℕ) = (k : ℕ) + 1
      · rw [reducedBurauColMatrix_apply_of_succ (n := m + 1) t h3.symm]
        simp [h3, show (k : ℕ) + 1 + 1 ≠ (k : ℕ) by omega]
      · rw [reducedBurauColMatrix_apply_of_not_adjacent (n := m + 1) t (by omega)]
        simp [h1, h2, h3]

private theorem reducedBurauColMatrix_list_prod_prefix (m : ℕ) {R : Type*} [CommRing R]
    (t : R) (k : ℕ) (hk : k ≤ m) :
    (((List.finRange m).take k).map (redBurauElem m t)).prod =
      Matrix.of fun a b : Fin m ↦
        if k ≤ (a : ℕ) then (if a = b then 1 else 0)
        else if (b : ℕ) + 1 = (a : ℕ) then 1
        else if (b : ℕ) + 1 = k then -t ^ (k - (a : ℕ))
        else if (b : ℕ) = k then t ^ (k - (a : ℕ)) else 0 := by
  induction k with
  | zero => ext a b; simp [Matrix.one_apply]
  | succ k ih =>
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ih (by omega)]
    ext a b; rw [matrix_mul_redBurauElem_apply, redBurauElem_diag_row]; simp only [Matrix.of_apply]
    by_cases hak : k + 1 ≤ (a : ℕ)
    · have hne : a ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      by_cases hbk : b = ⟨k, hk⟩
      · subst hbk; simp [hak, show k ≤ (a : ℕ) by omega, hne]
      · simp [hak, show k ≤ (a : ℕ) by omega, hne, hbk]
    · by_cases haeq : (a : ℕ) = k
      · have ha : a = ⟨k, hk⟩ := Fin.ext haeq; subst ha
        have h0 : (if b = ⟨k, hk⟩ then (0 : R) else if (⟨k, hk⟩ : Fin m) = b then 1 else 0) = 0 :=
          by by_cases h : b = ⟨k, hk⟩ <;> simp [h, Ne.symm]
        simp only [hak, show k ≤ k from le_rfl, ↓reduceIte, h0, zero_add, one_mul]
        by_cases h1 : (b : ℕ) + 1 = k
        · simp [h1]
        · by_cases h2 : (b : ℕ) = k
          · simp [h2, show k + 1 - k = 1 by omega]
          · by_cases h3 : (b : ℕ) = k + 1
            · simp [h3, show k + 1 + 1 ≠ k by omega, show k + 1 - k = 1 by omega]
            · simp [h1, h2, h3]
      · have hakt : ¬ k ≤ (a : ℕ) := by omega
        simp only [hak, hakt, ↓reduceIte, show k + 1 ≠ (a : ℕ) by omega, show k + 1 ≠ k by omega]
        have hpow : t ^ (k - (a : ℕ)) * t = t ^ (k + 1 - (a : ℕ)) := by
          rw [show k + 1 - (a : ℕ) = (k - (a : ℕ)) + 1 by omega, pow_succ]
        by_cases h1 : (b : ℕ) + 1 = k
        · have hbk : b ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [hbk, h1, show k ≠ (a : ℕ) by omega, show (b : ℕ) ≠ k + 1 by omega]
        · by_cases h2 : (b : ℕ) = k
          · have hbk : b = ⟨k, hk⟩ := Fin.ext h2; subst hbk
            simp [show k + 1 ≠ (a : ℕ) by omega, mul_neg, hpow]
          · have hbk : b ≠ ⟨k, hk⟩ := fun h ↦ h2 (congrArg Fin.val h)
            by_cases h3 : (b : ℕ) = k + 1
            · simp [hbk, h3, show k + 1 + 1 ≠ (a : ℕ) by omega,
                show k + 1 + 1 ≠ k by omega, hpow]
            · simp [hbk, h1, h2, h3]

/-- Companion-matrix formula for the reduced Burau action of `torusBraid (m + 1)`. -/
theorem coe_reducedBurauCol_torusBraid (m : ℕ) {R : Type*} [CommRing R] (t : Rˣ) :
    ((reducedBurauCol (m + 1) t (torusBraid (m + 1))).val : Matrix (Fin m) (Fin m) R) =
      torusBurauMatrix m (t : R) := by
  have hcoe : ((reducedBurauCol (m + 1) t (torusBraid (m + 1))).val : Matrix (Fin m) (Fin m) R) =
      ((List.finRange m).map (redBurauElem m (t : R))).prod := by
    change (Units.coeHom (Matrix (Fin m) (Fin m) R)) (reducedBurauCol (m + 1) t
      (((List.finRange m).map (fun i : Fin m ↦ BraidGroup.sigma (n := m + 1) i)).prod)) = _
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦
      coe_reducedBurauCol_sigma (n := m + 1) t i)
  rw [hcoe]
  have h := reducedBurauColMatrix_list_prod_prefix m (t : R) m le_rfl
  rw [show (List.finRange m).take m = List.finRange m by simp] at h
  rw [h]; ext a b; have ha := a.isLt; have hb := b.isLt
  simp only [Matrix.of_apply, torusBurauMatrix_apply, show ¬ m ≤ (a : ℕ) by omega,
    show ¬ (b : ℕ) = m by omega, ↓reduceIte]
  by_cases hbm : (b : ℕ) + 1 = m <;> simp [hbm, show m ≠ (a : ℕ) by omega]

private theorem torusBurauMatrix_vandermonde_mul {m : ℕ} (hm : 1 ≤ m) (t : ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
    let ζ : Fin m → ℂ := fun i ↦ ω ^ ((i : ℕ) + 1)
    Matrix.vandermonde (fun i ↦ t * ζ i) * torusBurauMatrix m t =
      Matrix.diagonal (fun i ↦ t * ζ i) * Matrix.vandermonde (fun i ↦ t * ζ i) := by
  intro ω ζ
  have hω : IsPrimitiveRoot ω (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  ext i b; rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.vandermonde_apply, torusBurauMatrix_apply]
  by_cases hbm : (b : ℕ) + 1 = m
  · -- Step 1: On the final column `b = m - 1`, use `1 + ζ + ⋯ + ζ^m = 0` to match `(t ζ)^m`.
    simp only [hbm, ↓reduceIte]
    have hζ_pow : ζ i ^ (m + 1) = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hζ_ne : ζ i ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one ((i : ℕ) + 1) h1); omega
    have hgeom : ∑ a : Fin m, ζ i ^ (a : ℕ) = -ζ i ^ m := by
      have h0 : (∑ a ∈ Finset.range (m + 1), ζ i ^ a) * (ζ i - 1) = 0 := by
        rw [geom_sum_mul, hζ_pow, sub_self]
      have hsum0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hζ_ne)
      rw [Finset.sum_range_succ] at hsum0; rw [Fin.sum_univ_eq_sum_range]; linear_combination hsum0
    have hterm : ∀ a : Fin m, (t * ζ i) ^ (a : ℕ) * -t ^ (m - (a : ℕ)) =
        -t ^ m * ζ i ^ (a : ℕ) := fun a ↦ by
      have hpa : t ^ (a : ℕ) * t ^ (m - (a : ℕ)) = t ^ m := by
        rw [← pow_add, Nat.add_sub_of_le a.isLt.le]
      rw [mul_pow]; linear_combination -(ζ i ^ (a : ℕ)) * hpa
    rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), ← Finset.mul_sum, hgeom,
      show (b : ℕ) = m - 1 by omega, ← pow_succ', Nat.sub_add_cancel hm, mul_pow]; ring
  · -- Step 2: On columns `b < m - 1`, only `a = b + 1` contributes.
    simp only [hbm, ↓reduceIte]; let b' : Fin m := ⟨(b : ℕ) + 1, by omega⟩
    have hterm : ∀ a : Fin m, (t * ζ i) ^ (a : ℕ) *
        (if (b : ℕ) + 1 = (a : ℕ) then (1 : ℂ) else 0) =
          if a = b' then (t * ζ i) ^ (b' : ℕ) else 0 := fun a ↦ by
      by_cases hab : a = b'
      · subst hab; simp [b']
      · simp [hab, show ¬ (b : ℕ) + 1 = (a : ℕ) from fun h ↦ hab (Fin.ext h.symm)]
    rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), Finset.sum_ite_eq']; simp [b', pow_succ']

private theorem prod_sub_one_roots_complex {m : ℕ} {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
    ∏ i : Fin m, (x * ω ^ ((i : ℕ) + 1) - 1) =
      (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1), x ^ j := by
  intro ω
  have hω : IsPrimitiveRoot ω (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  have hroots : (Finset.range (m + 1)).image (fun k ↦ ω ^ k) =
      Polynomial.nthRootsFinset (m + 1) (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_
      (by rw [Finset.card_image_of_injOn hω.injOn_pow, Finset.card_range, hω.card_nthRootsFinset])
    rintro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Polynomial.mem_nthRootsFinset (Nat.succ_pos m), ← pow_mul, mul_comm, pow_mul,
      hω.pow_eq_one, one_pow]
  have hpoly : ∀ y : ℂ, ∏ k ∈ Finset.range (m + 1), (y - ω ^ k) = y ^ (m + 1) - 1 := fun y ↦ by
    have hev := congrArg (Polynomial.eval y) (Polynomial.X_pow_sub_one_eq_prod (Nat.succ_pos m) hω)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    rw [hev, ← hroots, Finset.prod_image hω.injOn_pow]
  have h1 : (1 - x) * ∏ i : Fin m, (1 - x * ω ^ ((i : ℕ) + 1)) = 1 - x ^ (m + 1) := by
    rw [show (1 - x) * ∏ i : Fin m, (1 - x * ω ^ ((i : ℕ) + 1)) =
        ∏ k ∈ Finset.range (m + 1), (1 - x * ω ^ k) by
      rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm,
        Fin.prod_univ_eq_prod_range (fun k ↦ 1 - x * ω ^ (k + 1))],
      Finset.prod_congr rfl (fun k _ ↦ show 1 - x * ω ^ k = x * (x⁻¹ - ω ^ k) by field_simp),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hpoly x⁻¹, mul_sub, mul_one,
      ← mul_pow, mul_inv_cancel₀ hx0, one_pow]
  have hcancel : ∏ i : Fin m, (1 - x * ω ^ ((i : ℕ) + 1)) = ∑ j ∈ Finset.range (m + 1), x ^ j :=
    mul_left_cancel₀ (sub_ne_zero.mpr hx1.symm)
      (h1.trans (by linear_combination geom_sum_mul x (m + 1)))
  rw [Finset.prod_congr rfl (fun _ _ ↦ show x * ω ^ (_ + 1) - 1 = (-1 : ℂ) * (1 - x * ω ^ (_ + 1))
      by ring), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hcancel]

private theorem det_torusBurauMatrix_pow_sub_one_complex {m q : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime (m + 1) q) {t : ℂ} (ht0 : t ≠ 0) (htq : t ^ q ≠ 1) :
    ((torusBurauMatrix m t) ^ q - 1).det =
      (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1), (t ^ q) ^ j := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
  let ζ : Fin m → ℂ := fun i ↦ ω ^ ((i : ℕ) + 1)
  have hω : IsPrimitiveRoot ω (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  let V := Matrix.vandermonde (fun i : Fin m ↦ t * ζ i)
  let D := Matrix.diagonal (fun i : Fin m ↦ t * ζ i)
  -- Step 1: Conjugate `torusBurauMatrix m t` to diagonal `D` by the nonsingular Vandermonde `V`.
  have hVM : V * torusBurauMatrix m t = D * V := torusBurauMatrix_vandermonde_mul hm t
  have hVMq : ∀ k : ℕ, V * (torusBurauMatrix m t) ^ k = D ^ k * V := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hVM, ← Matrix.mul_assoc, ← pow_succ]
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]; intro i j hij
    have := hω.injOn_pow (Finset.mem_range.mpr (by omega : (i : ℕ) + 1 < m + 1))
      (Finset.mem_range.mpr (by omega : (j : ℕ) + 1 < m + 1)) (mul_left_cancel₀ ht0 hij)
    exact Fin.ext (by omega)
  have hdet_eq : ((torusBurauMatrix m t) ^ q - 1).det = (D ^ q - 1).det := by
    have h := congrArg Matrix.det (show V * ((torusBurauMatrix m t) ^ q - 1) = (D ^ q - 1) * V by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hVMq q])
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (D ^ q - 1).det V.det] at h
    exact mul_left_cancel₀ hVdet h
  -- Step 2: Permute `ζ i ^ q` using `Nat.Coprime (m + 1) q` and evaluate the cyclotomic product.
  have hDdet : (D ^ q - 1).det = ∏ i : Fin m, (t ^ q * ζ i ^ q - 1) := by
    rw [show D ^ q - 1 = Matrix.diagonal (fun i : Fin m ↦ t ^ q * ζ i ^ q - 1) by
      ext i j; simp only [D, Matrix.sub_apply, Matrix.diagonal_pow, Matrix.diagonal_apply,
        Matrix.one_apply, Pi.pow_apply, mul_pow]; split_ifs <;> simp, Matrix.det_diagonal]
  have hperm : ∏ i : Fin m, (t ^ q * ζ i ^ q - 1) = ∏ i : Fin m, (t ^ q * ζ i - 1) := by
    have hnz : ∀ i : Fin m, ((i : ℕ) + 1) * q % (m + 1) ≠ 0 := fun i h0 ↦
      absurd (Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_right
        (Nat.dvd_of_mod_eq_zero h0))) (by omega)
    let f : Fin m → Fin m := fun i ↦ ⟨((i : ℕ) + 1) * q % (m + 1) - 1, by
      have hlt : ((i : ℕ) + 1) * q % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
      have := hnz i; omega⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have ha := hnz a; have hb := hnz b; have hval := congrArg Fin.val hab; dsimp [f] at hval
      have hmod : ((a : ℕ) + 1) * q ≡ ((b : ℕ) + 1) * q [MOD (m + 1)] := by rw [Nat.ModEq]; omega
      have h' := Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      exact Fin.ext (by omega)
    refine Fintype.prod_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
      _ _ fun i ↦ ?_
    have hpow : ζ i ^ q = ζ (f i) := by
      dsimp only [ζ, f]; rw [← pow_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero (hnz i))]
      conv_lhs => rw [← Nat.div_add_mod (((i : ℕ) + 1) * q) (m + 1)]
      rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    simp [hpow]
  rw [hdet_eq, hDdet, hperm]; exact prod_sub_one_roots_complex (pow_ne_zero q ht0) htq

private theorem det_torusBurauMatrix_pow_sub_one_poly (m q : ℕ) (hq : 1 ≤ q)
    (hcop : Nat.Coprime (m + 1) q) :
    ((torusBurauMatrix m (Polynomial.X : ℤ[X])) ^ q - 1).det =
      (-1 : ℤ[X]) ^ m * ∑ j ∈ Finset.range (m + 1), (Polynomial.X ^ q) ^ j := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm : 1 ≤ m := by omega
  let L : ℤ[X] := ((torusBurauMatrix m (Polynomial.X : ℤ[X])) ^ q - 1).det
  let R : ℤ[X] := (-1 : ℤ[X]) ^ m * ∑ j ∈ Finset.range (m + 1), (Polynomial.X ^ q) ^ j
  have hzero_map : (L - R).map (Int.castRingHom ℂ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ))) ?_
      (Set.infinite_range_of_injective fun a b hab ↦ by
        have : a + 2 = b + 2 := Nat.cast_injective hab; omega)
    rintro _ ⟨n, rfl⟩
    let z : ℂ := ((n + 2 : ℕ) : ℂ)
    let φ : ℤ[X] →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
    have hM : φ.mapMatrix (torusBurauMatrix m (Polynomial.X : ℤ[X])) = torusBurauMatrix m z := by
      ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, torusBurauMatrix_apply]
      split_ifs <;> simp [φ]
    have hzq : z ^ q ≠ 1 := fun h1 ↦ by
      have hnat : (n + 2) ^ q = 1 :=
        Nat.cast_injective (by simpa [z] using h1 : (((n + 2) ^ q : ℕ) : ℂ) = (1 : ℕ))
      have hge : 2 ≤ (n + 2) ^ q := by
        calc 2 ≤ n + 2 := by omega
          _ = (n + 2) ^ 1 := (pow_one _).symm
          _ ≤ (n + 2) ^ q := Nat.pow_le_pow_right (by omega) hq
      omega
    change Polynomial.eval z ((L - R).map (Int.castRingHom ℂ)) = 0
    rw [Polynomial.eval_map]; change φ (L - R) = 0
    rw [map_sub, show φ L = ((torusBurauMatrix m z) ^ q - 1).det by
        dsimp only [L]; rw [RingHom.map_det, map_sub, map_pow, map_one, hM],
      show φ R = (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1), (z ^ q) ^ j by
        simp [R, φ, map_mul, map_pow, map_sum], sub_eq_zero]
    exact det_torusBurauMatrix_pow_sub_one_complex hm hcop (Nat.cast_ne_zero.mpr (by omega)) hzq
  exact sub_eq_zero.mp (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    (by rw [Polynomial.map_zero]; exact hzero_map))

/-- Exact reduced Burau determinant of `torusBraid (m + 1) ^ q` over any commutative ring `R`. -/
theorem det_reducedBurauCol_torusBraid_pow_sub_one {m q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime (m + 1) q) {R : Type*} [CommRing R] (t : Rˣ) :
    (((reducedBurauCol (m + 1) t (torusBraid (m + 1) ^ q)).val :
        Matrix (Fin m) (Fin m) R) - 1).det =
      (-1 : R) ^ m * ∑ j ∈ Finset.range (m + 1), ((t : R) ^ q) ^ j := by
  rw [show ((reducedBurauCol (m + 1) t (torusBraid (m + 1) ^ q)).val : Matrix (Fin m) (Fin m) R) =
      (torusBurauMatrix m (t : R)) ^ q by
    rw [map_pow, Units.val_pow_eq_pow_val, coe_reducedBurauCol_torusBraid]]
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) (t : R)
  have hpoly := congrArg φ (det_torusBurauMatrix_pow_sub_one_poly m q hq hcop)
  have hM :
      φ.mapMatrix (torusBurauMatrix m (Polynomial.X : ℤ[X])) = torusBurauMatrix m (t : R) := by
    ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, torusBurauMatrix_apply]
    split_ifs <;> simp [φ]
  rw [RingHom.map_det, map_sub, map_pow, map_one, hM] at hpoly
  simpa [φ, map_mul, map_pow, map_sum] using hpoly

/-- Companion-form reduced Burau determinant `det (1 - M^q) = ∑_{j=0}^m (t^q)^j`. -/
theorem det_one_sub_reducedBurauCol_torusBraid_pow {m q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime (m + 1) q) {R : Type*} [CommRing R] (t : Rˣ) :
    (1 - ((reducedBurauCol (m + 1) t (torusBraid (m + 1) ^ q)).val :
        Matrix (Fin m) (Fin m) R)).det =
      ∑ j ∈ Finset.range (m + 1), ((t : R) ^ q) ^ j := by
  let M : Matrix (Fin m) (Fin m) R := (reducedBurauCol (m + 1) t (torusBraid (m + 1) ^ q)).val
  change (1 - M).det = _
  rw [show (1 : Matrix (Fin m) (Fin m) R) - M =
    (-1 : R) • (M - 1) by ext a b; simp [sub_eq_add_neg],
    Matrix.det_smul, Fintype.card_fin, det_reducedBurauCol_torusBraid_pow_sub_one hq hcop t,
    ← mul_assoc, ← mul_pow]; simp

private theorem burauAlexander_torusBraidMarkov_laurent {m q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime (m + 1) q) :
    let u := LaurentPolynomial.genericUnit ℤ
    (torusBraidMarkov (m + 1) q).burauAlexander (u ^ 2) =
      (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T ((m : ℕ) * 2) *
        Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2)
          (ConcordanceTorusVassiliev.torusKnotAlexanderPoly (m + 1) q) := by
  intro u
  let t : (LaurentPolynomial ℤ)ˣ := u ^ 2
  have ht : (t : LaurentPolynomial ℤ) = LaurentPolynomial.T 2 := by
    simp [t, u, LaurentPolynomial.genericUnit_val]
  have heq : (∑ i : Fin (m + 1), (t : LaurentPolynomial ℤ) ^ (i : ℕ)) *
      ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ m *
      (torusBraidMarkov (m + 1) q).burauAlexander t =
      (-1 : LaurentPolynomial ℤ) ^ m *
        ∑ j ∈ Finset.range (m + 1), ((t : LaurentPolynomial ℤ) ^ q) ^ j :=
    (by simpa [torusBraidMarkov_def] using
      det_reducedBurauCol_sub_one (torusBraid (m + 1) ^ q) t : _ = _).symm.trans
      (det_reducedBurauCol_torusBraid_pow_sub_one (m := m) (q := q) hq hcop t)
  have h1t : (1 - (t : LaurentPolynomial ℤ)) *
      (∑ i : Fin (m + 1), (t : LaurentPolynomial ℤ) ^ (i : ℕ)) =
      1 - (t : LaurentPolynomial ℤ) ^ (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    linear_combination -(geom_sum_mul (t : LaurentPolynomial ℤ) (m + 1))
  have h1tq : (1 - (t : LaurentPolynomial ℤ) ^ q) *
      (∑ j ∈ Finset.range (m + 1), ((t : LaurentPolynomial ℤ) ^ q) ^ j) =
      1 - (t : LaurentPolynomial ℤ) ^ ((m + 1) * q) := by
    rw [mul_comm (m + 1) q, pow_mul]
    linear_combination -(geom_sum_mul ((t : LaurentPolynomial ℤ) ^ q) (m + 1))
  have hΔ := congrArg (Polynomial.eval₂RingHom LaurentPolynomial.C (t : LaurentPolynomial ℤ))
    (ConcordanceTorusVassiliev.torusKnotAlexanderPoly_mul_eq hq hcop)
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] at hΔ
  have hmul_eq : (1 - (t : LaurentPolynomial ℤ) ^ (m + 1)) * (1 - (t : LaurentPolynomial ℤ) ^ q) *
      (((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ m *
        (torusBraidMarkov (m + 1) q).burauAlexander t) =
      (1 - (t : LaurentPolynomial ℤ) ^ (m + 1)) * (1 - (t : LaurentPolynomial ℤ) ^ q) *
        ((-1 : LaurentPolynomial ℤ) ^ m *
          Polynomial.eval₂ LaurentPolynomial.C (t : LaurentPolynomial ℤ)
            (ConcordanceTorusVassiliev.torusKnotAlexanderPoly (m + 1) q)) := by
    calc _ = (1 - (t : LaurentPolynomial ℤ)) * (1 - (t : LaurentPolynomial ℤ) ^ q) *
            ((∑ i : Fin (m + 1), (t : LaurentPolynomial ℤ) ^ (i : ℕ)) *
              ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ m *
              (torusBraidMarkov (m + 1) q).burauAlexander t) := by rw [← h1t]; ring
      _ = (1 - (t : LaurentPolynomial ℤ)) * (1 - (t : LaurentPolynomial ℤ) ^ q) *
            ((-1 : LaurentPolynomial ℤ) ^ m *
              ∑ j ∈ Finset.range (m + 1), ((t : LaurentPolynomial ℤ) ^ q) ^ j) := by rw [heq]
      _ = (-1 : LaurentPolynomial ℤ) ^ m *
            ((1 - (t : LaurentPolynomial ℤ) ^ ((m + 1) * q)) *
              (1 - (t : LaurentPolynomial ℤ))) := by rw [← h1tq]; ring
      _ = _ := by
          rw [show (1 - (t : LaurentPolynomial ℤ) ^ ((m + 1) * q)) *
                (1 - (t : LaurentPolynomial ℤ)) =
              ((t : LaurentPolynomial ℤ) ^ ((m + 1) * q) - 1) *
                ((t : LaurentPolynomial ℤ) - 1) by ring, ← hΔ]; ring
  have hnz : ∀ k ≠ 0, (1 - (t : LaurentPolynomial ℤ) ^ k) ≠ 0 := fun k hk ↦ by
    rw [ht, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero]
    exact LaurentPolynomial.T_sub_T_ne_zero (by positivity)
  have hmul := congrArg (fun x ↦ (t : LaurentPolynomial ℤ) ^ m * x)
    (mul_left_cancel₀ (mul_ne_zero (hnz (m + 1) (by omega)) (hnz q (by omega))) hmul_eq)
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at hmul
  rw [hmul, ht, LaurentPolynomial.T_pow]; ring

private theorem eval₂_conwayPolynomial_torusBraidMarkov_laurent {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1)
        (torusBraidMarkov p q).conwayPolynomial =
      LaurentPolynomial.T (-(((p - 1) * (q - 1) : ℕ) : ℤ)) *
        Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2)
          (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  let u := LaurentPolynomial.genericUnit ℤ
  have hburau := burauAlexander_torusBraidMarkov_laurent hq hcop
  have hnorm := MarkovBraid.normalizedBurauAlexander_eq_eval₂_conwayPolynomial
    (torusBraidMarkov (m + 1) q) u
  rw [MarkovBraid.normalizedBurauAlexander_def,
    show Int.castRingHom (LaurentPolynomial ℤ) = LaurentPolynomial.C by ext; simp,
    LaurentPolynomial.genericUnit_inv, LaurentPolynomial.genericUnit_val] at hnorm
  rw [← hnorm, show ArtinGroup.exponentSum _ (torusBraidMarkov (m + 1) q).braid =
      Multiplicative.ofAdd ((q * m : ℕ) : ℤ) from exponentSum_torusBraid_pow (m + 1) q,
    torusBraidMarkov_predStrands, Nat.add_sub_cancel, toAdd_ofAdd, hburau,
    LaurentPolynomial.genericUnit_zpow_val]
  have hneg1 : (-1 : LaurentPolynomial ℤ) ^ m * (-1 : LaurentPolynomial ℤ) ^ m = 1 := by
    rw [← mul_pow]; simp
  have hexp : -(((q * m : ℕ) : ℤ) + (m : ℤ)) + ((m : ℕ) * 2 : ℤ) =
      -(((m * (q - 1) : ℕ) : ℤ)) := by zify [hq]; ring
  rw [show (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T (-(((q * m : ℕ) : ℤ) + m)) *
      ((-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T ((m : ℕ) * 2) *
        Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2)
          (ConcordanceTorusVassiliev.torusKnotAlexanderPoly (m + 1) q)) =
      ((-1 : LaurentPolynomial ℤ) ^ m * (-1 : LaurentPolynomial ℤ) ^ m) *
        (LaurentPolynomial.T (-(((q * m : ℕ) : ℤ) + m)) * LaurentPolynomial.T ((m : ℕ) * 2)) *
        Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2)
          (ConcordanceTorusVassiliev.torusKnotAlexanderPoly (m + 1) q) by ring,
    hneg1, one_mul, ← LaurentPolynomial.T_add, hexp]

/-- Exact normalized Burau Alexander invariant of the `(p, q)` torus braid over any commutative
ring `R` at any unit `s : Rˣ`. -/
theorem normalizedBurauAlexander_torusBraidMarkov {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    {R : Type*} [CommRing R] (s : Rˣ) :
    (torusBraidMarkov p q).normalizedBurauAlexander s =
      ((s ^ (-((p - 1) * (q - 1) : ℤ)) : Rˣ) : R) *
        Polynomial.eval₂ (Int.castRingHom R) ((s ^ 2 : Rˣ) : R)
          (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q) := by
  rw [MarkovBraid.normalizedBurauAlexander_eq_eval₂_conwayPolynomial]
  let f : LaurentPolynomial ℤ →+* R := (laurentEval (R := ℤ) s).toRingHom
  have h := congrArg f (eval₂_conwayPolynomial_torusBraidMarkov_laurent hp hq hcop)
  have hfT : ∀ n : ℤ, f (LaurentPolynomial.T n) = ((s ^ n : Rˣ) : R) := fun n ↦ laurentEval_T s n
  have hcomp : f.comp LaurentPolynomial.C = Int.castRingHom R := by ext; simp [f]
  rw [Polynomial.hom_eval₂, map_sub, hfT, hfT, zpow_neg_one, zpow_one, hcomp,
    map_mul, hfT, Polynomial.hom_eval₂, hfT, hcomp] at h
  have hexp : (-(((p - 1) * (q - 1) : ℕ) : ℤ)) = -((p - 1) * (q - 1) : ℤ) := by zify [hp, hq]
  have hs2 : ((s ^ (2 : ℤ) : Rˣ) : R) = ((s ^ 2 : Rˣ) : R) := by simp
  rw [h, hexp, hs2]

private theorem coeff_laurent_sum {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℤ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [AddMonoidAlgebra.coeff_sum]; exact map_sum (Finsupp.applyAddHom k) _ s

private theorem coeff_T_eq (n k : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ).coeff k = if k = n then 1 else 0 := by
  rw [← mul_one (LaurentPolynomial.T n), LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_one]
  split_ifs <;> omega

private theorem coeff_eval₂_T_neg_sub_T_of_gt (f : ℤ[X]) {k : ℤ} (hk : (f.natDegree : ℤ) < k) :
    (Polynomial.eval₂ LaurentPolynomial.C
      (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1) f).coeff k = 0 := by
  have hpow : ∀ n : ℕ, ∀ m : ℤ, (n : ℤ) < m →
      ((LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ n).coeff m =
        0 := by
    intro n; induction n with
    | zero =>
      intro m hm; rw [pow_zero, LaurentPolynomial.coeff_one]; exact ite_eq_right_iff.mpr (by omega)
    | succ n ih =>
      intro m hm; rw [pow_succ, mul_sub]
      change (((_ : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1)).coeff m -
        ((_ : LaurentPolynomial ℤ) * LaurentPolynomial.T 1).coeff m) = 0
      rw [mul_comm _ (LaurentPolynomial.T (-1)), mul_comm _ (LaurentPolynomial.T 1),
        LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul,
        ih (m - (-1)) (by omega), ih (m - 1) (by omega), sub_zero]
  rw [Polynomial.eval₂_eq_sum_range, coeff_laurent_sum]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [LaurentPolynomial.coeff_C_mul,
      hpow n k (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn); omega), mul_zero]

private theorem coeff_eval₂_T_neg_sub_T_natDegree (f : ℤ[X]) :
    (Polynomial.eval₂ LaurentPolynomial.C
      (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1) f).coeff (f.natDegree : ℤ) =
      (-1 : ℤ) ^ f.natDegree * f.leadingCoeff := by
  have heq : Polynomial.eval₂ LaurentPolynomial.C
        (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1) f =
      Polynomial.eval₂ LaurentPolynomial.C
        (LaurentPolynomial.T 1 + LaurentPolynomial.C (-1 : ℤ) * LaurentPolynomial.T (-1) +
          LaurentPolynomial.C 0) (f.comp (-Polynomial.X)) := by
    rw [Polynomial.eval₂_comp]; simp [sub_eq_add_neg]
  have hdeg : (f.comp (-Polynomial.X)).natDegree = f.natDegree := by
    simp [Polynomial.natDegree_comp]
  have hlc : (f.comp (-Polynomial.X)).leadingCoeff = (-1 : ℤ) ^ f.natDegree * f.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_X, mul_comm]
  rw [heq, ← hdeg, LaurentPolynomial.coeff_eval₂_T_add_C_mul_T_neg_add_C, hlc, hdeg]

/-- The Conway polynomial of the `(p, q)` torus braid has exact degree `(p - 1) * (q - 1)`. -/
theorem natDegree_conwayPolynomial_torusBraidMarkov {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (torusBraidMarkov p q).conwayPolynomial.natDegree = (p - 1) * (q - 1) := by
  have h := eval₂_conwayPolynomial_torusBraidMarkov_laurent hp hq hcop
  set d := (p - 1) * (q - 1)
  have hΔdeg := ConcordanceTorusVassiliev.torusKnotAlexanderPoly_natDegree hp hq hcop
  have hsum : ∀ k : ℤ, ∀ m : ℕ, (∀ i < m, (2 * i : ℤ) < k + d) →
      ∑ i ∈ Finset.range m,
        (LaurentPolynomial.C ((ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).coeff i) *
          (LaurentPolynomial.T 2) ^ i).coeff (k - -(d : ℤ)) = 0 := fun k m hm ↦
    Finset.sum_eq_zero fun i hi ↦ by
      have := hm i (Finset.mem_range.mp hi)
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.coeff_C_mul, coeff_T_eq,
        ite_eq_right_iff.mpr (by omega), mul_zero]
  -- Step 1: Verify the coefficient at degree `d = (p - 1) * (q - 1)` is `1`.
  have hcoeff_d : (Polynomial.eval₂ LaurentPolynomial.C
      (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1)
      (torusBraidMarkov p q).conwayPolynomial).coeff (d : ℤ) = 1 := by
    rw [h, LaurentPolynomial.coeff_T_mul, Polynomial.eval₂_eq_sum_range, coeff_laurent_sum,
      hΔdeg, Finset.sum_range_succ, hsum d d (fun i hi ↦ by omega), zero_add,
      LaurentPolynomial.T_pow, LaurentPolynomial.coeff_C_mul, coeff_T_eq,
      ite_eq_left_iff.mpr (fun h0 ↦ (h0 (by ring)).elim), mul_one, ← hΔdeg]
    exact (ConcordanceTorusVassiliev.torusKnotAlexanderPoly_monic hp hq hcop).leadingCoeff
  -- Step 2: Deduce `d ≤ natDegree` and `natDegree ≤ d` from top Laurent coefficients.
  have hle : d ≤ (torusBraidMarkov p q).conwayPolynomial.natDegree := by
    by_contra hlt
    have := coeff_eval₂_T_neg_sub_T_of_gt (torusBraidMarkov p q).conwayPolynomial (k := d)
      (by omega)
    omega
  have hge : (torusBraidMarkov p q).conwayPolynomial.natDegree ≤ d := by
    by_contra hlt
    have h0 : (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1) -
      LaurentPolynomial.T 1)
        (torusBraidMarkov p q).conwayPolynomial).coeff
        ((torusBraidMarkov p q).conwayPolynomial.natDegree : ℤ) = 0 := by
      rw [h, LaurentPolynomial.coeff_T_mul, Polynomial.eval₂_eq_sum_range, coeff_laurent_sum, hΔdeg]
      exact hsum _ (d + 1) (fun i hi ↦ by omega)
    rw [coeff_eval₂_T_neg_sub_T_natDegree] at h0
    have hne : (torusBraidMarkov p q).conwayPolynomial ≠ 0 := fun hz ↦ by
      rw [hz, Polynomial.eval₂_zero] at hcoeff_d; simp at hcoeff_d
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.mpr hne) h0
  omega

/-- **Torus-Knot Alexander Cyclotomic Quotient & Burau/Conway Identification**: for coprime
`p, q ≥ 2`, `ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q` satisfies
`(X^p - 1)(X^q - 1) Δ_{p,q}(X) = (X^{pq} - 1)(X - 1)`, is monic of degree `(p - 1)(q - 1)` and
palindromic with coefficients in `{-1, 0, 1}`, and agrees with the normalized reduced Burau
invariant and Conway polynomial degree of `torusBraidMarkov p q`. -/
theorem torusKnot_alexanderCyclotomic_quotient_eq {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1) *
        ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q =
        (Polynomial.X ^ (p * q) - 1) * (Polynomial.X - 1) ∧
      (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).Monic ∧
      (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).natDegree = (p - 1) * (q - 1) ∧
      (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).reverse =
        ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q ∧
      (∀ n, (ConcordanceTorusVassiliev.torusKnotAlexanderPoly p q).coeff n ∈
        ({-1, 0, 1} : Set ℤ)) ∧
      (torusBraidMarkov p q).componentCount = 1 ∧
      (torusBraidMarkov p q).conwayPolynomial.natDegree = (p - 1) * (q - 1) :=
  ⟨ConcordanceTorusVassiliev.torusKnotAlexanderPoly_mul_eq (by omega) hcop,
    ConcordanceTorusVassiliev.torusKnotAlexanderPoly_monic (by omega) (by omega) hcop,
    ConcordanceTorusVassiliev.torusKnotAlexanderPoly_natDegree (by omega) (by omega) hcop,
    ConcordanceTorusVassiliev.torusKnotAlexanderPoly_reverse (by omega) (by omega) hcop,
    coeff_torusKnotAlexanderPoly_mem hcop, componentCount_torusBraidMarkov hp hcop,
    natDegree_conwayPolynomial_torusBraidMarkov (by omega) (by omega) hcop⟩

/-! ### Part 3: Numerical Semigroup Genus, Algebraic Genus, Braid-Seifert Genus & Smooth Bridges -/

/-- For coprime `p, q ≥ 1`, the algebraic genus of the `(p, q)` torus braid is
`(p - 1)(q - 1)/2`. -/
theorem algebraicGenus_torusBraidMarkov {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    algebraicGenus (torusBraidMarkov p q) = (p - 1) * (q - 1) / 2 := by
  rw [algebraicGenus_def, natDegree_conwayPolynomial_torusBraidMarkov hp hq hcop]

/-- For coprime `p, q ≥ 2`, the braid-Seifert genus of the `(p, q)` torus braid equals
`(p - 1)(q - 1)/2`. -/
theorem braidSeifertGenus_torusBraidMarkov {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    braidSeifertGenus (torusBraidMarkov p q) = (p - 1) * (q - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
  have hhom : IsHomogeneousWord (torusBraidWord (m + 1) q) :=
    isHomogeneousWord_of_all_pos fun _ hx ↦ snd_eq_one_of_mem_torusBraidWord hx
  have hknot : IsKnotMarkov ⟨m, (torusBraidWord (m + 1) q).toBraid⟩ := by
    rw [toBraid_torusBraidWord, isKnotMarkov_def]
    exact componentCount_torusBraidMarkov hp hcop
  have hcm := (two_mul_braidSeifertGenus_of_isHomogeneousWord hknot hhom).1
  rw [toBraid_torusBraidWord] at hcm
  change 2 * braidSeifertGenus (torusBraidMarkov (m + 1) q) = _ at hcm
  rw [length_torusBraidWord] at hcm
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  have hmul : (q' + 1) * (m + 1 - 1) - m = (m + 1 - 1) * (q' + 1 - 1) := by
    simp only [Nat.add_sub_cancel]
    rw [show (q' + 1) * m = q' * m + m by ring, Nat.add_sub_cancel, mul_comm]
  rw [hmul] at hcm
  omega

/-- **Numerical Semigroup Frobenius/Genus = Algebraic Genus = Braid-Seifert Genus**: for coprime
`p, q ≥ 2`, the numerical semigroup `⟨p, q⟩` has conductor `(p - 1)(q - 1)`, Frobenius number
`p * q - p - q`, and semigroup genus `(p - 1)(q - 1)/2`, which coincides with both `algebraicGenus`
and `braidSeifertGenus` of `torusBraidMarkov p q`, alongside the smooth `TauCeti.torusKnot`
trefoil bridge. -/
theorem torusKnot_numericalSemigroup_frobeniusGenus {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalConductor = (p - 1) * (q - 1) ∧
      (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalFrobenius = (p : ℤ) * q - p - q ∧
      (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalGenus = (p - 1) * (q - 1) / 2 ∧
      algebraicGenus (torusBraidMarkov p q) = (p - 1) * (q - 1) / 2 ∧
      braidSeifertGenus (torusBraidMarkov p q) = (p - 1) * (q - 1) / 2 ∧
      (AddSubmonoid.closure ({p, q} : Set ℕ)).numericalGenus =
        algebraicGenus (torusBraidMarkov p q) ∧
      algebraicGenus (torusBraidMarkov p q) =
        braidSeifertGenus (torusBraidMarkov p q) ∧
      TauCeti.rightHandedTrefoil =
        TauCeti.torusKnot 2 3 (Int.isCoprime_iff_gcd_eq_one.2 rfl) :=
  let h3 := numericalGenus_closure_pair hp hq hcop
  let h4 := algebraicGenus_torusBraidMarkov (by omega) (by omega) hcop
  let h5 := braidSeifertGenus_torusBraidMarkov hp hq hcop
  ⟨numericalConductor_closure_pair hp hq hcop,
    AddSubmonoid.numericalFrobenius_closure_pair hcop (by omega) (by omega),
    h3, h4, h5, h3.trans h4.symm, h4.trans h5.symm, TauCeti.rightHandedTrefoil_eq_torusKnot⟩

end PaperLib.KnotTheory.TorusKnot
