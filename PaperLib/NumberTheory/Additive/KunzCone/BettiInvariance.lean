/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.Additive.KunzCone.ChangeOfRings
public import PaperLib.NumberTheory.Additive.KunzCone.PolyhedralCone
public import PaperLib.RingTheory.GradedResolution.TotalBetti
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Apéry Quotients and Total Betti Number Invariance on Faces of the Kunz Cone

This module connects the defining toric ideal `I_{S, h}` of a numerical semigroup `S` to its
Apéry quotient `k[S] / (t^m)` (`m = m(S) ≥ 2`), proves isomorphism of Apéry quotients along any
face of the Kunz cone `C_m`, and deduces Theorem 2.7 of Braun–Gomes–Miller–O'Neill–Sobieska
(2025): any two numerical semigroups of multiplicity `m ≥ 2` whose Apéry coordinate vectors lie in
the relative interior of the same face of `C_m` have the same embedding dimension and the same
ungraded total Betti numbers `β_i(k[S])` over every field `k`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumericalSemigroup.orderedMinGenEquiv`: canonical bijection
  `Fin S.embeddingDimension ≃ S.minimalGenerators`.
- `PaperLib.NumericalSemigroup.toricParamHom`,
  `PaperLib.NumericalSemigroup.toricIdeal`,
  `PaperLib.NumericalSemigroup.quotientToricIdealEquiv`: toric presentation of the semigroup
  algebra `S.semigroupSubalgebra k`.
- `PaperLib.NumericalSemigroup.semigroupTotalBetti`: total Betti numbers `β_i(k[S])` via `Ext`.
- `PaperLib.NumericalSemigroup.aperyQuotientRing`,
  `PaperLib.NumericalSemigroup.aperyQuotientModule`,
  `PaperLib.NumericalSemigroup.aperyQuotientAlgEquiv`,
  `PaperLib.NumericalSemigroup.aperyQuotientModuleIso`: the Apéry quotient `k[S] / (t^m)` and its
  isomorphism along a face of `C_m`.

## Main results

- `PaperLib.NumericalSemigroup.mvPolyTotalBetti_toricIdeal_eq`: invariance of total Betti numbers
  under arbitrary reindexing of minimal generators.
- `PaperLib.NumericalSemigroup.mvPolyQuotientModVarIsoAperyQuotient`: isomorphism between
  `(k[x_v] / I_S) / x_0 (k[x_v] / I_S)` and the Apéry quotient module `k[S] / (t^m)`.
- `PaperLib.NumericalSemigroup.embeddingDimension_and_totalBetti_eq_of_same_kunzCone_face`:
  Theorem 2.7 of Braun–Gomes–Miller–O'Neill–Sobieska (2025), invariance of embedding dimension
  and total Betti numbers on relative interiors of faces of `C_m`.

## References

- B. Braun, T. Gomes, E. Miller, C. O'Neill, and A. Sobieska, *Minimal free resolutions of
  numerical semigroup algebras via Apéry specialization*, Pacific J. Math. 334 (2025), no. 2,
  211–231, doi:10.2140/pjm.2025.334.211.

## Tags

numerical semigroup, Kunz cone, toric ideal, Apéry quotient, total Betti numbers
-/

public section

namespace PaperLib.NumericalSemigroup

open AddSubmonoid CategoryTheory CategoryTheory.Abelian Polynomial

/-! ### 1. Defining toric ideal and total Betti numbers of `k[S]` -/

section ToricIdealAndBetti

universe uk uV uW

/-- Canonical bijection between `Fin S.embeddingDimension` and `S.minimalGenerators` given by
`AddSubmonoid.orderedMinGen`. -/
@[expose]
noncomputable def orderedMinGenEquiv (S : AddSubmonoid ℕ) :
    Fin S.embeddingDimension ≃ S.minimalGenerators :=
  Equiv.ofBijective
    (fun i ↦ ⟨S.orderedMinGen i, S.orderedMinGen_mem_minimalGenerators i⟩)
    ⟨fun _ _ hij ↦ S.orderedMinGen_injective (Subtype.mk.inj hij),
      fun ⟨g, hg⟩ ↦ by
        have hg' : g ∈ Set.range S.orderedMinGen := by
          rw [S.range_orderedMinGen]
          exact hg
        obtain ⟨i, hi⟩ := hg'
        exact ⟨i, Subtype.ext hi⟩⟩

/-- Evaluation of `orderedMinGenEquiv S` returns `⟨S.orderedMinGen i, _⟩`. -/
@[simp]
theorem orderedMinGenEquiv_apply (S : AddSubmonoid ℕ) (i : Fin S.embeddingDimension) :
    (orderedMinGenEquiv S i).val = S.orderedMinGen i := rfl

/-- Given a bijection `h : V ≃ S.minimalGenerators`, the parametrization `k`-algebra homomorphism
`MvPolynomial V k →ₐ[k] S.semigroupSubalgebra k` sending `X v ↦ t^{h(v)}`. -/
@[expose]
noncomputable def toricParamHom (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) :
    MvPolynomial V k →ₐ[k] S.semigroupSubalgebra k :=
  MvPolynomial.aeval fun v : V ↦
    semigroupMonomial k (h v).val (minimalGenerators_subset S (h v).prop)

/-- Value of `toricParamHom` on a polynomial variable `X v`. -/
@[simp]
theorem toricParamHom_X (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) (v : V) :
    toricParamHom k S h (MvPolynomial.X v) =
      semigroupMonomial k (h v).val (minimalGenerators_subset S (h v).prop) :=
  MvPolynomial.aeval_X _ v

/-- Every element `p` of `S.semigroupSubalgebra k` equals the `k`-linear combination of
`semigroupMonomial k n _` over `n ∈ (p : k[X]).support`. -/
theorem semigroupSubalgebra_eq_sum_monomial (k : Type uk) [CommRing k] {S : AddSubmonoid ℕ}
    (p : S.semigroupSubalgebra k) :
    p = ∑ n ∈ (p : k[X]).support.attach,
      (p : k[X]).coeff n.val •
        semigroupMonomial k n.val (mem_semigroupSubalgebra_iff.mp p.prop n.val n.prop) := by
  apply Subtype.ext
  change (p : k[X]) =
    ((semigroupSubalgebra k S).val
      (∑ n ∈ (p : k[X]).support.attach,
        (p : k[X]).coeff n.val •
          semigroupMonomial k n.val (mem_semigroupSubalgebra_iff.mp p.prop n.val n.prop)))
  rw [map_sum]
  simp only [Subalgebra.coe_val, SetLike.val_smul, coe_semigroupMonomial]
  rw [Finset.sum_attach (p : k[X]).support fun n ↦ (p : k[X]).coeff n • X ^ n]
  exact (p : k[X]).as_sum_support_C_mul_X_pow.trans (by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Algebra.smul_def, algebraMap_eq])

/-- `toricParamHom k S h` is surjective onto `S.semigroupSubalgebra k`. -/
theorem toricParamHom_surjective (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) :
    Function.Surjective (toricParamHom k S h) := by
  have hrange : (toricParamHom k S h).range = ⊤ := by
    refine top_unique fun p _ ↦ ?_
    have hmem : ∀ (s : ℕ) (hs : s ∈ S),
        semigroupMonomial k s hs ∈ (toricParamHom k S h).range := by
      intro s hs
      have hs' : s ∈ AddSubmonoid.closure S.minimalGenerators := by
        rw [S.closure_minimalGenerators]; exact hs
      refine AddSubmonoid.closure_induction (motive := fun x hx ↦
        semigroupMonomial k x (S.closure_minimalGenerators ▸ hx) ∈
          (toricParamHom k S h).range) ?_ ?_ ?_ hs'
      · intro g hg
        obtain ⟨v, hv⟩ := h.surjective ⟨g, hg⟩
        refine ⟨MvPolynomial.X v, ?_⟩
        apply Subtype.ext
        have hgv : (h v).val = g := congrArg Subtype.val hv
        change ((toricParamHom k S h (MvPolynomial.X v) : S.semigroupSubalgebra k) : k[X]) =
          (semigroupMonomial k g (S.closure_minimalGenerators ▸ subset_closure hg) : k[X])
        rw [toricParamHom_X, coe_semigroupMonomial, coe_semigroupMonomial, hgv]
      · refine ⟨1, Subtype.ext ?_⟩
        rw [map_one, OneMemClass.coe_one, coe_semigroupMonomial, pow_zero]
      · intro x y hx hy hx_mem hy_mem
        have hmul :
            semigroupMonomial k (x + y) (S.closure_minimalGenerators ▸ add_mem hx hy) =
              semigroupMonomial k x (S.closure_minimalGenerators ▸ hx) *
                semigroupMonomial k y (S.closure_minimalGenerators ▸ hy) := by
          apply Subtype.ext
          rw [coe_semigroupMonomial, MulMemClass.coe_mul, coe_semigroupMonomial,
            coe_semigroupMonomial, pow_add]
        rw [hmul]
        exact (toricParamHom k S h).range.mul_mem hx_mem hy_mem
    rw [semigroupSubalgebra_eq_sum_monomial k p]
    exact Subalgebra.sum_mem _ fun n _ ↦
      Subalgebra.smul_mem _ (hmem n.val (mem_semigroupSubalgebra_iff.mp p.prop n.val n.prop)) _
  intro p
  have hp : p ∈ (toricParamHom k S h).range := by rw [hrange]; trivial
  exact hp

/-- The defining toric ideal `I_{S, h} = ker(toricParamHom k S h) ≤ MvPolynomial V k`. -/
@[expose]
noncomputable def toricIdeal (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) : Ideal (MvPolynomial V k) :=
  RingHom.ker (toricParamHom k S h).toRingHom

/-- Membership in `toricIdeal k S h` is vanishing under `toricParamHom k S h`. -/
theorem mem_toricIdeal_iff (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) (p : MvPolynomial V k) :
    p ∈ toricIdeal k S h ↔ toricParamHom k S h p = 0 := Iff.rfl

/-- Agreement of `PaperLib.NumericalSemigroup.toricIdeal k S h` with `TauCeti.toricIdeal`. -/
theorem toricIdeal_eq_tauCeti (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) :
    toricIdeal k S h = TauCeti.toricIdeal k (fun v ↦ (h v).val) := by
  have hcomp :
      (semigroupSubalgebra k S).val.comp (toricParamHom k S h) =
        MvPolynomial.aeval fun v : V ↦ AddMonoidAlgebra.single (h v).val (1 : k) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rw [AlgHom.comp_apply, toricParamHom_X, Subalgebra.coe_val, coe_semigroupMonomial,
      MvPolynomial.aeval_X, Polynomial.X_pow_eq_monomial]
    rfl
  ext p
  rw [mem_toricIdeal_iff, TauCeti.mem_toricIdeal_iff, ← hcomp, AlgHom.comp_apply,
    Subalgebra.coe_val, Subtype.ext_iff, Subalgebra.coe_zero]

/-- Canonical `k`-algebra isomorphism `MvPolynomial V k ⧸ toricIdeal k S h ≃ₐ[k] k[S]`. -/
@[expose]
noncomputable def quotientToricIdealEquiv (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) :
    (MvPolynomial V k ⧸ toricIdeal k S h) ≃ₐ[k] S.semigroupSubalgebra k :=
  (Ideal.quotientKerEquivRange (toricParamHom k S h)).trans
    ((Subalgebra.equivOfEq _ ⊤ (by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ toricParamHom_surjective k S h x⟩)).trans
      Subalgebra.topEquiv)

/-- Action of `quotientToricIdealEquiv k S h` on quotient residue classes. -/
@[simp]
theorem quotientToricIdealEquiv_mk (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators) (p : MvPolynomial V k) :
    quotientToricIdealEquiv k S h (Ideal.Quotient.mk (toricIdeal k S h) p) =
      toricParamHom k S h p := rfl

/-- The `i`-th ungraded total Betti number `β_i(k[S])` of the semigroup algebra `k[S]` over a
field `k`, defined via `MvPolynomial (Fin S.embeddingDimension) k ⧸ I_{S, g_ord}`. -/
@[expose]
noncomputable def semigroupTotalBetti (k : Type uk) [Field k] (S : AddSubmonoid ℕ) (i : ℕ) : ℕ :=
  TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule (toricIdeal k S (orderedMinGenEquiv S))) i

/-- Definitional unfolding of `semigroupTotalBetti`. -/
theorem semigroupTotalBetti_def (k : Type uk) [Field k] (S : AddSubmonoid ℕ) (i : ℕ) :
    semigroupTotalBetti k S i =
      TauCeti.mvPolyTotalBetti
        (TauCeti.mvPolyQuotientModule (toricIdeal k S (orderedMinGenEquiv S))) i := rfl

/-- Variable-reindexing invariance of total Betti numbers (`lem:kunz-cone-betti-rename`): any two
minimal-generator bijections `h : V ≃ S.minimalGenerators` and `g : W ≃ S.minimalGenerators`
give the same total Betti numbers. -/
theorem mvPolyTotalBetti_toricIdeal_eq (k : Type uk) [Field k] (S : AddSubmonoid ℕ)
    {V : Type uV} (h : V ≃ S.minimalGenerators)
    {W : Type uW} (g : W ≃ S.minimalGenerators) (i : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule (toricIdeal k S h)) i =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule (toricIdeal k S g)) i := by
  let σ : V ≃ W := h.trans g.symm
  have hcomp : (toricParamHom k S g).comp (MvPolynomial.renameEquiv k σ).toAlgHom =
      toricParamHom k S h := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    change toricParamHom k S g (MvPolynomial.rename σ (MvPolynomial.X v)) =
      toricParamHom k S h (MvPolynomial.X v)
    simp only [MvPolynomial.rename_X, toricParamHom_X, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hid : Ideal.map (MvPolynomial.rename σ).toRingHom (toricIdeal k S h) =
      toricIdeal k S g := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, mem_toricIdeal_iff]
      change toricParamHom k S g ((MvPolynomial.renameEquiv k σ).toAlgHom p) = 0
      rw [← AlgHom.comp_apply (toricParamHom k S g) (MvPolynomial.renameEquiv k σ).toAlgHom p,
        hcomp]
      exact hp
    · intro q hq
      obtain ⟨p, hp⟩ := (MvPolynomial.renameEquiv k σ).surjective q
      rw [← hp]
      apply Ideal.mem_map_of_mem
      rw [mem_toricIdeal_iff, ← hcomp, AlgHom.comp_apply]
      change toricParamHom k S g (MvPolynomial.renameEquiv k σ p) = 0
      rw [hp]
      exact hq
  rw [← hid]
  exact (TauCeti.mvPolyTotalBetti_quotient_renameEquiv σ (toricIdeal k S h) i).symm

/-- For any minimal-generator bijection `h : V ≃ S.minimalGenerators`, the total Betti number
of `MvPolynomial V k ⧸ toricIdeal k S h` equals `semigroupTotalBetti k S i`. -/
theorem mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti (k : Type uk) [Field k]
    (S : AddSubmonoid ℕ) {V : Type uV} (h : V ≃ S.minimalGenerators) (i : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule (toricIdeal k S h)) i =
      semigroupTotalBetti k S i :=
  mvPolyTotalBetti_toricIdeal_eq k S h (orderedMinGenEquiv S) i

end ToricIdealAndBetti

/-! ### 2. Apéry quotients and isomorphism along a face of `C_m` -/

section AperyQuotientIso

universe uk uR

/-- The Apéry quotient ring `k[S] / (t^m)` of a numerical semigroup `S` modulo `t^m` (`m ∈ S`). -/
noncomputable abbrev aperyQuotientRing (k : Type uk) [CommRing k] (S : AddSubmonoid ℕ)
    (m : ℕ) (hmS : m ∈ S) : Type uk :=
  S.semigroupSubalgebra k ⧸
    Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k))

private lemma mul_mem_of_mem {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S) (q : ℕ) : q * m ∈ S := by
  induction q with
  | zero => simp
  | succ k ih => simpa [Nat.succ_mul] using add_mem ih hm

/-- Support characterization of `(t^m) ≤ k[S]`: `f ∈ Ideal.span {t^m}` iff every exponent in the
support of `f` has the form `v + m` with `v ∈ S`. -/
theorem mem_ideal_span_semigroupMonomial_iff (k : Type uk) [CommRing k] {S : AddSubmonoid ℕ}
    {m : ℕ} (hmS : m ∈ S) (f : S.semigroupSubalgebra k) :
    f ∈ Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k)) ↔
      ∀ n ∈ (f : k[X]).support, ∃ v ∈ S, n = v + m := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ n hn
    rw [MulMemClass.coe_mul, coe_semigroupMonomial, Polynomial.mem_support_iff, mul_comm,
      Polynomial.coeff_mul_X_pow'] at hn
    split_ifs at hn with hm_le
    · refine ⟨n - m, ?_, (Nat.sub_add_cancel hm_le).symm⟩
      exact mem_semigroupSubalgebra_iff.mp g.prop (n - m) (Polynomial.mem_support_iff.mpr hn)
    · exact False.elim (hn rfl)
  · intro hsupp
    classical
    let g_poly : k[X] := ∑ n ∈ (f : k[X]).support,
      Polynomial.C ((f : k[X]).coeff n) * X ^ (n - m)
    have hg_mem : g_poly ∈ S.semigroupSubalgebra k := by
      refine Subalgebra.sum_mem _ fun n hn ↦ ?_
      rcases hsupp n hn with ⟨v, hv, hnv⟩
      rw [hnv, Nat.add_sub_cancel]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin ⟨v, hv, rfl⟩)
    refine ⟨⟨g_poly, hg_mem⟩, Subtype.ext ?_⟩
    change (f : k[X]) = X ^ m * g_poly
    rw [Finset.mul_sum]
    conv_lhs => rw [(f : k[X]).as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases hsupp n hn with ⟨v, _, hnv⟩
    subst hnv
    rw [Nat.add_sub_cancel, mul_left_comm, ← pow_add, add_comm]

private lemma aperyMin_not_exists_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 0 < m) (r : Fin m) : ¬ ∃ v ∈ S, S.aperyMin m r.val = v + m := by
  rintro ⟨v, hv, heq⟩
  have hmod : v + m ≡ S.aperyMin m r.val [MOD m] := by rw [heq]
  have hvm : v ≡ v + m [MOD m] := by rw [Nat.ModEq, Nat.add_mod_right]
  have hle : S.aperyMin m r.val ≤ v :=
    S.aperyMin_le hv ((hvm.trans hmod).trans (S.aperyMin_modEq hS hm r.val))
  omega

/-- Every residue class `mk f` in `aperyQuotientRing k S m hmS` equals the Apéry-basis sum
`∑ r : Fin m, (f.coeff (S.aperyMin m r.val)) • mk (t^{a_r(S)})`. -/
theorem aperyQuotient_mk_eq_sum (k : Type uk) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hmS : m ∈ S) (hm : 0 < m)
    (f : S.semigroupSubalgebra k) :
    Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k)))
        f =
      ∑ r : Fin m, (f : k[X]).coeff (S.aperyMin m r.val) •
        Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k)))
          (semigroupMonomial k (S.aperyMin m r.val) (aperyMin_mem hS hm r.val)) := by
  let I : Ideal (S.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k m hmS}
  rw [← Ideal.Quotient.mkₐ_eq_mk k I]
  simp_rw [← map_smul (Ideal.Quotient.mkₐ k I)]
  rw [← map_sum, ← sub_eq_zero, Ideal.Quotient.mkₐ_eq_mk, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    mem_ideal_span_semigroupMonomial_iff k hmS]
  intro n hn
  have hn_mem : n ∈ S := mem_semigroupSubalgebra_iff.mp (f - ∑ r : Fin m,
    (f : k[X]).coeff (S.aperyMin m r.val) •
      semigroupMonomial k (S.aperyMin m r.val) (aperyMin_mem hS hm r.val)).prop n hn
  obtain ⟨⟨q, r⟩, ⟨hr, hnr⟩, _⟩ := existsUnique_aperySet_decomp_aperyMin hS hmS hm hn_mem
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [zero_mul, zero_add] at hnr
    rw [Polynomial.mem_support_iff] at hn
    exfalso
    apply hn
    change ((f : k[X]) - (S.semigroupSubalgebra k).val (∑ j : Fin m,
      (f : k[X]).coeff (S.aperyMin m j.val) •
        semigroupMonomial k (S.aperyMin m j.val) (aperyMin_mem hS hm j.val))).coeff n = 0
    rw [map_sum, Polynomial.coeff_sub]
    simp only [Subalgebra.coe_val, SetLike.val_smul, coe_semigroupMonomial]
    have hcoeff :
        (∑ j : Fin m, ((f : k[X]).coeff (S.aperyMin m j.val) •
            (X ^ S.aperyMin m j.val : k[X]))).coeff n = (f : k[X]).coeff n := by
      have hcoeff_sum : (∑ j : Fin m, ((f : k[X]).coeff (S.aperyMin m j.val) •
          (X ^ S.aperyMin m j.val : k[X]))).coeff n =
          ∑ j : Fin m, (((f : k[X]).coeff (S.aperyMin m j.val) •
            (X ^ S.aperyMin m j.val : k[X]))).coeff n := by
        simp
      rw [hcoeff_sum, Finset.sum_eq_single ⟨r, hr⟩]
      · simp [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnr]
      · intro j _ hj
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : S.aperyMin m j.val ≠ n := by
          intro heq
          apply hj; apply Fin.ext
          rw [hnr] at heq
          exact injOn_aperyMin_range hS hm (Finset.mem_range.mpr j.isLt)
            (Finset.mem_range.mpr hr) heq
        simp [hne.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hcoeff, sub_self]
  · refine ⟨(q - 1) * m + S.aperyMin m r, add_mem
      (mul_mem_of_mem hmS (q - 1)) (aperyMin_mem hS hm r), ?_⟩
    rw [hnr]
    have hq1 : q = q - 1 + 1 := (Nat.sub_add_cancel hq).symm
    conv_lhs => rw [hq1]
    ring

/-- Linear independence of `{mk (t^{a_r(S)}) : r < m}` over `k` in `k[S] / (t^m)`. -/
theorem sum_smul_mk_aperyMin_eq_zero_iff (k : Type uk) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hmS : m ∈ S) (hm : 0 < m) (c : Fin m → k) :
    (∑ r : Fin m, c r •
      Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k)))
        (semigroupMonomial k (S.aperyMin m r.val) (aperyMin_mem hS hm r.val))) = 0 ↔
      ∀ r : Fin m, c r = 0 := by
  let I : Ideal (S.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k m hmS}
  constructor
  · intro hsum r
    rw [← Ideal.Quotient.mkₐ_eq_mk k I] at hsum
    have hmem :
        (∑ j : Fin m, c j • semigroupMonomial k (S.aperyMin m j.val)
          (aperyMin_mem hS hm j.val)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k I, map_sum]
      simp_rw [map_smul (Ideal.Quotient.mkₐ k I)]
      exact hsum
    rw [mem_ideal_span_semigroupMonomial_iff k hmS] at hmem
    by_contra hc
    have hcoeff : ((∑ j : Fin m, c j • semigroupMonomial k (S.aperyMin m j.val)
        (aperyMin_mem hS hm j.val) : S.semigroupSubalgebra k) : k[X]).coeff
          (S.aperyMin m r.val) = c r := by
      change ((S.semigroupSubalgebra k).val (∑ j : Fin m, c j •
        semigroupMonomial k (S.aperyMin m j.val) (aperyMin_mem hS hm j.val))).coeff
          (S.aperyMin m r.val) = c r
      rw [map_sum]
      have hcoeff_sum : (∑ j : Fin m, (S.semigroupSubalgebra k).val
          (c j • semigroupMonomial k (S.aperyMin m j.val)
            (aperyMin_mem hS hm j.val))).coeff (S.aperyMin m r.val) =
          ∑ j : Fin m, ((S.semigroupSubalgebra k).val
            (c j • semigroupMonomial k (S.aperyMin m j.val)
              (aperyMin_mem hS hm j.val))).coeff (S.aperyMin m r.val) := by
        simp
      rw [hcoeff_sum, Finset.sum_eq_single r]
      · simp [Subalgebra.coe_val, coe_semigroupMonomial,
          Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hj
        rw [Subalgebra.coe_val, SetLike.val_smul, coe_semigroupMonomial, Polynomial.smul_eq_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : S.aperyMin m j.val ≠ S.aperyMin m r.val := fun heq ↦
          hj (Fin.ext (injOn_aperyMin_range hS hm (Finset.mem_range.mpr j.isLt)
            (Finset.mem_range.mpr r.isLt) heq))
        simp [hne.symm]
      · intro hnin; exact False.elim (hnin (Finset.mem_univ _))
    have hsupp : S.aperyMin m r.val ∈ ((∑ j : Fin m, c j • semigroupMonomial k
        (S.aperyMin m j.val) (aperyMin_mem hS hm j.val) :
        S.semigroupSubalgebra k) : k[X]).support := by
      rw [Polynomial.mem_support_iff, hcoeff]; exact hc
    exact aperyMin_not_exists_add hS hm r (hmem _ hsupp)
  · intro hc
    simp only [hc, zero_smul, Finset.sum_const_zero]

private noncomputable def aperyQuotientAlgHom (k : Type uk) [CommRing k]
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m)) :
    aperyQuotientRing k S₁ m (hm₁ ▸ S₁.numericalMultiplicity_mem hS₁) →ₐ[k]
      aperyQuotientRing k S₂ m (hm₂ ▸ S₂.numericalMultiplicity_mem hS₂) :=
  let hm1S : m ∈ S₁ := hm₁ ▸ S₁.numericalMultiplicity_mem hS₁
  let hm2S : m ∈ S₂ := hm₂ ▸ S₂.numericalMultiplicity_mem hS₂
  let hmpos : 0 < m := by omega
  let I₁ : Ideal (S₁.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k m hm1S}
  let I₂ : Ideal (S₂.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k m hm2S}
  let e₂ (r : Fin m) : aperyQuotientRing k S₂ m hm2S :=
    Ideal.Quotient.mk I₂ (semigroupMonomial k (S₂.aperyMin m r.val)
      (aperyMin_mem hS₂ hmpos r.val))
  have hzero1 : S₁.aperyMin m 0 = 0 :=
    le_antisymm (S₁.aperyMin_le S₁.zero_mem (by rw [Nat.ModEq])) (Nat.zero_le _)
  have hzero2 : S₂.aperyMin m 0 = 0 :=
    le_antisymm (S₂.aperyMin_le S₂.zero_mem (by rw [Nat.ModEq])) (Nat.zero_le _)
  have he0 : e₂ ⟨0, hmpos⟩ = 1 := by
    have h1 : semigroupMonomial k (S₂.aperyMin m 0) (aperyMin_mem hS₂ hmpos 0) = 1 :=
      Subtype.ext (by rw [coe_semigroupMonomial, hzero2, pow_zero]; rfl)
    dsimp [e₂]
    rw [h1, map_one]
  have hap1_gt : ∀ r : Fin m, 0 < r.val → m < S₁.aperyMin m r.val := fun r hr ↦ by
    have h := numericalMultiplicity_lt_aperyMin hS₁ (hm₁ ▸ hm) hr (hm₁ ▸ r.isLt)
    rwa [hm₁] at h
  have hap2_gt : ∀ r : Fin m, 0 < r.val → m < S₂.aperyMin m r.val := fun r hr ↦ by
    have h := numericalMultiplicity_lt_aperyMin hS₂ (hm₂ ▸ hm) hr (hm₂ ▸ r.isLt)
    rwa [hm₂] at h
  have hmon_mul : ∀ (s s' : ℕ) (hs : s ∈ S₁) (hs' : s' ∈ S₁),
      (∑ r : Fin m, ((semigroupMonomial k (s + s') (add_mem hs hs') : S₁.semigroupSubalgebra k) :
          k[X]).coeff (S₁.aperyMin m r.val) • e₂ r) =
        (∑ r : Fin m, ((semigroupMonomial k s hs : S₁.semigroupSubalgebra k) : k[X]).coeff
            (S₁.aperyMin m r.val) • e₂ r) *
          (∑ r : Fin m, ((semigroupMonomial k s' hs' : S₁.semigroupSubalgebra k) : k[X]).coeff
            (S₁.aperyMin m r.val) • e₂ r) := by
    intro s s' hs hs'
    have hcoeff_single : ∀ (u : ℕ) (hu : u ∈ S₁),
        (∑ r : Fin m, ((semigroupMonomial k u hu : S₁.semigroupSubalgebra k) : k[X]).coeff
            (S₁.aperyMin m r.val) • e₂ r) =
          if u = S₁.aperyMin m (u % m) then e₂ ⟨u % m, Nat.mod_lt u hmpos⟩ else 0 := by
      intro u hu
      have hu_lt : u % m < m := Nat.mod_lt u hmpos
      split_ifs with huq
      · rw [Finset.sum_eq_single ⟨u % m, hu_lt⟩]
        · rw [coe_semigroupMonomial, Polynomial.coeff_X_pow]
          simp [huq.symm]
        · intro r _ hr
          rw [coe_semigroupMonomial, Polynomial.coeff_X_pow]
          have hne : S₁.aperyMin m r.val ≠ u := by
            intro heq
            apply hr; apply Fin.ext
            exact injOn_aperyMin_range hS₁ hmpos (Finset.mem_range.mpr r.isLt)
              (Finset.mem_range.mpr hu_lt) (heq.trans huq)
          simp [hne]
        · intro hnin; exact False.elim (hnin (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        intro r _
        rw [coe_semigroupMonomial, Polynomial.coeff_X_pow]
        have hne : S₁.aperyMin m r.val ≠ u := by
          intro heq
          apply huq
          have hcon : S₁.aperyMin m r.val % m = u % m := by
            have := S₁.aperyMin_mod hS₁ r.isLt
            rw [heq] at this
            rw [S₁.aperyMin_mod hS₁ r.isLt, this]
          have hrm : r.val = u % m := by
            rwa [S₁.aperyMin_mod hS₁ r.isLt] at hcon
          rw [← hrm, heq]
        simp [hne]
    rw [hcoeff_single _ (add_mem hs hs'), hcoeff_single _ hs, hcoeff_single _ hs']
    by_cases hs_ap : s = S₁.aperyMin m (s % m)
    · by_cases hs'_ap : s' = S₁.aperyMin m (s' % m)
      · rw [ite_eq_left hs_ap, ite_eq_left hs'_ap]
        rcases Nat.eq_zero_or_pos (s % m) with hi0 | hi_pos
        · have hs0 : s = 0 := by rw [hs_ap, hi0, hzero1]
          have hmod_eq : (s + s') % m = s' % m := by rw [hs0, zero_add]
          have hap : s + s' = S₁.aperyMin m ((s + s') % m) := by
            rw [hs0, zero_add]; exact hs'_ap
          rw [ite_eq_left hap]
          rw [show (⟨s % m, Nat.mod_lt s hmpos⟩ : Fin m) = ⟨0, hmpos⟩ from Fin.ext hi0,
            he0, one_mul]
          congr 1; exact Fin.ext hmod_eq
        · rcases Nat.eq_zero_or_pos (s' % m) with hj0 | hj_pos
          · have hs'0 : s' = 0 := by rw [hs'_ap, hj0, hzero1]
            have hmod_eq : (s + s') % m = s % m := by rw [hs'0, add_zero]
            have hap : s + s' = S₁.aperyMin m ((s + s') % m) := by
              rw [hs'0, add_zero]; exact hs_ap
            rw [ite_eq_left hap]
            rw [show (⟨s' % m, Nat.mod_lt s' hmpos⟩ : Fin m) = ⟨0, hmpos⟩ from Fin.ext hj0,
              he0, mul_one]
            congr 1; exact Fin.ext hmod_eq
          · have hi : s % m < m := Nat.mod_lt s hmpos
            have hj : s' % m < m := Nat.mod_lt s' hmpos
            have he_mul : e₂ ⟨s % m, hi⟩ * e₂ ⟨s' % m, hj⟩ =
                Ideal.Quotient.mk I₂ (semigroupMonomial k
                  (S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m))
                  (add_mem (aperyMin_mem hS₂ hmpos (s % m))
                    (aperyMin_mem hS₂ hmpos (s' % m)))) := by
              change Ideal.Quotient.mk I₂ _ * Ideal.Quotient.mk I₂ _ = Ideal.Quotient.mk I₂ _
              rw [← map_mul]; congr 1; apply Subtype.ext
              rw [MulMemClass.coe_mul, coe_semigroupMonomial, coe_semigroupMonomial,
                coe_semigroupMonomial, pow_add]
            rw [he_mul]
            let iF : Fin (m - 1) := ⟨s % m - 1, by omega⟩
            let jF : Fin (m - 1) := ⟨s' % m - 1, by omega⟩
            have hiF : iF.val + 1 = s % m := by simp [iF]; omega
            have hjF : jF.val + 1 = s' % m := by simp [jF]; omega
            by_cases hij0 : (s % m + s' % m) % m = 0
            · have hsum1 : s + s' ≠ S₁.aperyMin m ((s + s') % m) := by
                have hmod0 : (s + s') % m = 0 := by rw [Nat.add_mod, hij0]
                rw [hmod0, hzero1]
                have hgt := hap1_gt ⟨s % m, hi⟩ hi_pos
                rw [← hs_ap] at hgt
                omega
              rw [ite_eq_right hsum1]
              symm
              rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_semigroupMonomial_iff k hm2S]
              intro n hn
              rw [coe_semigroupMonomial, Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hn
              split_ifs at hn with hne
              · subst hne
                have hai2 := hap2_gt ⟨s % m, hi⟩ hi_pos
                have haj2 := hap2_gt ⟨s' % m, hj⟩ hj_pos
                dsimp only at hai2 haj2
                have hmod2 : (S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m)) % m = 0 := by
                  rw [Nat.add_mod, S₂.aperyMin_mod hS₂ hi, S₂.aperyMin_mod hS₂ hj, hij0]
                obtain ⟨k0, hk0⟩ := Nat.dvd_of_mod_eq_zero hmod2
                have hk0_pos : 1 ≤ k0 := by
                  by_contra hk; have hk' : k0 = 0 := by omega
                  rw [hk', mul_zero] at hk0; omega
                refine ⟨(k0 - 1) * m, mul_mem_of_mem hm2S (k0 - 1), ?_⟩
                calc S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) = m * k0 := hk0
                  _ = m * ((k0 - 1) + 1) := by congr 1; omega
                  _ = (k0 - 1) * m + m := by ring
              · exact False.elim (hn rfl)
            · have hijF : (iF.val + 1 + (jF.val + 1)) % m ≠ 0 := by
                rw [hiF, hjF]; exact hij0
              have hr_eq : (s % m + s' % m) % m - 1 + 1 = (s % m + s' % m) % m := by
                have := Nat.pos_of_ne_zero hij0; omega
              have hcongrZ : S₁.aperyMin m (s % m) + S₁.aperyMin m (s' % m) =
                  S₁.aperyMin m ((s % m + s' % m) % m) ↔
                  S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) =
                  S₂.aperyMin m ((s % m + s' % m) % m) := by
                have h1 := congrArg (KunzConstraintIndex.triangle iF jF hijF ∈ ·) hZ
                have hmem1 : KunzConstraintIndex.triangle iF jF hijF ∈
                    activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) ↔
                    S₁.aperyMin m (s % m) + S₁.aperyMin m (s' % m) =
                      S₁.aperyMin m ((s % m + s' % m) % m) := by
                  simp only [mem_activeConstraintSet_iff, kunzFunctional_triangle,
                    aperyVector_apply, hiF, hjF, hr_eq, sub_eq_zero]
                  constructor <;> intro h <;> exact_mod_cast h
                have hmem2 : KunzConstraintIndex.triangle iF jF hijF ∈
                    activeConstraintSet (kunzFunctional m) (aperyVector S₂ m) ↔
                    S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) =
                      S₂.aperyMin m ((s % m + s' % m) % m) := by
                  simp only [mem_activeConstraintSet_iff, kunzFunctional_triangle,
                    aperyVector_apply, hiF, hjF, hr_eq, sub_eq_zero]
                  constructor <;> intro h <;> exact_mod_cast h
                exact hmem1.symm.trans ((eq_iff_iff.mp h1).trans hmem2)
              have hs_mod : (s + s') % m = (s % m + s' % m) % m := Nat.add_mod s s' m
              by_cases heq1 : S₁.aperyMin m (s % m) + S₁.aperyMin m (s' % m) =
                  S₁.aperyMin m ((s % m + s' % m) % m)
              · have heq2 := hcongrZ.mp heq1
                have hap1 : s + s' = S₁.aperyMin m ((s + s') % m) := by
                  calc s + s' = S₁.aperyMin m (s % m) + S₁.aperyMin m (s' % m) := by
                        rw [← hs_ap, ← hs'_ap]
                    _ = S₁.aperyMin m ((s % m + s' % m) % m) := heq1
                    _ = S₁.aperyMin m ((s + s') % m) := by rw [hs_mod]
                rw [ite_eq_left hap1]
                symm
                dsimp [e₂]
                congr 1; apply Subtype.ext
                rw [coe_semigroupMonomial, coe_semigroupMonomial, heq2, hs_mod]
              · have hne2 : S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) ≠
                    S₂.aperyMin m ((s % m + s' % m) % m) :=
                  fun h2 ↦ heq1 (hcongrZ.mpr h2)
                have hne1 : s + s' ≠ S₁.aperyMin m ((s + s') % m) := by
                  intro hbad
                  apply heq1
                  calc S₁.aperyMin m (s % m) + S₁.aperyMin m (s' % m)
                      = s + s' := by rw [← hs_ap, ← hs'_ap]
                    _ = S₁.aperyMin m ((s + s') % m) := hbad
                    _ = S₁.aperyMin m ((s % m + s' % m) % m) := by rw [hs_mod]
                rw [ite_eq_right hne1]
                symm
                rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_semigroupMonomial_iff k hm2S]
                intro n hn
                rw [coe_semigroupMonomial, Polynomial.mem_support_iff,
                  Polynomial.coeff_X_pow] at hn
                split_ifs at hn with hne
                · subst hne
                  have hsum2_mem : S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) ∈ S₂ :=
                    add_mem (aperyMin_mem hS₂ hmpos (s % m)) (aperyMin_mem hS₂ hmpos (s' % m))
                  obtain ⟨⟨q₂, r₂⟩, ⟨hr₂, hq₂⟩, _⟩ :=
                    existsUnique_aperySet_decomp_aperyMin hS₂ hm2S hmpos hsum2_mem
                  have hr2_eq : r₂ = (s % m + s' % m) % m := by
                    have hmod_sum : S₂.aperyMin m (s % m) + S₂.aperyMin m (s' % m) ≡
                        (s % m + s' % m) % m [MOD m] := by
                      have h1 := S₂.aperyMin_modEq hS₂ hmpos (s % m)
                      have h2 := S₂.aperyMin_modEq hS₂ hmpos (s' % m)
                      exact (h1.add h2).trans (Nat.mod_modEq (s % m + s' % m) m).symm
                    have hmod_r2 : q₂ * m + S₂.aperyMin m r₂ ≡ r₂ [MOD m] := by
                      have hr2_m := S₂.aperyMin_modEq hS₂ hmpos r₂
                      exact (Nat.ModEq.add_left (q₂ * m) hr2_m).trans (by
                        rw [Nat.ModEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂])
                    have := (hq₂ ▸ hmod_r2).symm.trans hmod_sum
                    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₂, Nat.mod_mod] at this
                    exact this
                  have hq2_pos : 1 ≤ q₂ := by
                    by_contra hq0
                    have hq0' : q₂ = 0 := by omega
                    rw [hq0', zero_mul, zero_add, hr2_eq] at hq₂
                    exact hne2 hq₂
                  refine ⟨(q₂ - 1) * m + S₂.aperyMin m r₂, add_mem
                    (mul_mem_of_mem hm2S (q₂ - 1)) (aperyMin_mem hS₂ hmpos r₂), ?_⟩
                  rw [hq₂]
                  have hq2_1 : q₂ = q₂ - 1 + 1 := (Nat.sub_add_cancel hq2_pos).symm
                  conv_lhs => rw [hq2_1]
                  ring
                · exact False.elim (hn rfl)
      · rw [ite_eq_left hs_ap, ite_eq_right hs'_ap,
          mul_zero]
        have hs'_decomp : ∃ v ∈ S₁, s' = v + m := by
          obtain ⟨⟨q', r'⟩, ⟨hr', hqr'⟩, _⟩ :=
            existsUnique_aperySet_decomp_aperyMin hS₁ hm1S hmpos hs'
          have hq'_pos : 1 ≤ q' := by
            by_contra hq0; have hq0' : q' = 0 := by omega
            rw [hq0', zero_mul, zero_add] at hqr'
            apply hs'_ap
            have hr'_eq : r' = s' % m := by
              have hmod := S₁.aperyMin_mod hS₁ hr'
              rw [← hqr'] at hmod
              exact hmod.symm
            rw [hr'_eq] at hqr'; exact hqr'
          refine ⟨(q' - 1) * m + S₁.aperyMin m r', add_mem
            (mul_mem_of_mem hm1S (q' - 1)) (aperyMin_mem hS₁ hmpos r'), ?_⟩
          rw [hqr']; have hq'1 : q' = q' - 1 + 1 := (Nat.sub_add_cancel hq'_pos).symm
          conv_lhs => rw [hq'1]
          ring
        rcases hs'_decomp with ⟨v, hv, rfl⟩
        have hbad_ne : s + (v + m) ≠ S₁.aperyMin m ((s + (v + m)) % m) := fun hbad ↦
          aperyMin_not_exists_add hS₁ hmpos ⟨(s + (v + m)) % m, Nat.mod_lt _ hmpos⟩
            ⟨s + v, add_mem hs hv, by rw [← hbad]; ring⟩
        rw [ite_eq_right hbad_ne]
    · rw [ite_eq_right hs_ap, zero_mul]
      have hs_decomp : ∃ v ∈ S₁, s = v + m := by
        obtain ⟨⟨q, r⟩, ⟨hr, hqr⟩, _⟩ :=
          existsUnique_aperySet_decomp_aperyMin hS₁ hm1S hmpos hs
        have hq_pos : 1 ≤ q := by
          by_contra hq0; have hq0' : q = 0 := by omega
          rw [hq0', zero_mul, zero_add] at hqr
          apply hs_ap
          have hr_eq : r = s % m := by
            have hmod := S₁.aperyMin_mod hS₁ hr
            rw [← hqr] at hmod
            exact hmod.symm
          rw [hr_eq] at hqr; exact hqr
        refine ⟨(q - 1) * m + S₁.aperyMin m r, add_mem
          (mul_mem_of_mem hm1S (q - 1)) (aperyMin_mem hS₁ hmpos r), ?_⟩
        rw [hqr]; have hq1 : q = q - 1 + 1 := (Nat.sub_add_cancel hq_pos).symm
        conv_lhs => rw [hq1]
        ring
      rcases hs_decomp with ⟨v, hv, rfl⟩
      have hbad_ne : v + m + s' ≠ S₁.aperyMin m ((v + m + s') % m) := fun hbad ↦
        aperyMin_not_exists_add hS₁ hmpos ⟨(v + m + s') % m, Nat.mod_lt _ hmpos⟩
          ⟨v + s', add_mem hv hs', by rw [← hbad]; ring⟩
      rw [ite_eq_right hbad_ne]
  let Φ_lin : S₁.semigroupSubalgebra k →ₗ[k] aperyQuotientRing k S₂ m hm2S :=
    { toFun := fun f ↦ ∑ r : Fin m, (f : k[X]).coeff (S₁.aperyMin m r.val) • e₂ r
      map_add' := fun f g ↦ by
        simp only [AddMemClass.coe_add, Polynomial.coeff_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        dsimp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ← smul_eq_mul,
          smul_smul]
        rfl }
  let Φ_raw : S₁.semigroupSubalgebra k →ₐ[k] aperyQuotientRing k S₂ m hm2S :=
    { toFun := Φ_lin
      map_one' := by
        change ∑ r : Fin m, ((1 : S₁.semigroupSubalgebra k) : k[X]).coeff (S₁.aperyMin m r.val) •
          e₂ r = 1
        rw [Finset.sum_eq_single ⟨0, hmpos⟩]
        · have h1 : ((1 : S₁.semigroupSubalgebra k) : k[X]) = 1 := rfl
          rw [h1, hzero1]
          simp [he0]
        · intro r _ hr
          have h1 : ((1 : S₁.semigroupSubalgebra k) : k[X]) = 1 := rfl
          rw [h1, Polynomial.coeff_one]
          have hne : S₁.aperyMin m r.val ≠ 0 := by
            have := hap1_gt r (Nat.pos_of_ne_zero (fun h0 ↦ hr (Fin.ext h0)))
            omega
          simp [hne]
        · intro hnin; exact False.elim (hnin (Finset.mem_univ _))
      map_mul' := fun f g ↦ by
        have hfg : f * g = ∑ n ∈ (f : k[X]).support.attach, ∑ m' ∈ (g : k[X]).support.attach,
            ((f : k[X]).coeff n.val * (g : k[X]).coeff m'.val) •
              semigroupMonomial k (n.val + m'.val)
                (add_mem (mem_semigroupSubalgebra_iff.mp f.prop n.val n.prop)
                  (mem_semigroupSubalgebra_iff.mp g.prop m'.val m'.prop)) := by
          conv_lhs =>
            rw [semigroupSubalgebra_eq_sum_monomial k f, semigroupSubalgebra_eq_sum_monomial k g]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          apply Subtype.ext
          rw [MulMemClass.coe_mul, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul,
            coe_semigroupMonomial, coe_semigroupMonomial, coe_semigroupMonomial,
            Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
            map_mul, pow_add]
          ring
        have h_lhs : Φ_lin (f * g) =
            ∑ n ∈ (f : k[X]).support.attach, ∑ m' ∈ (g : k[X]).support.attach,
              ((f : k[X]).coeff n.val * (g : k[X]).coeff m'.val) •
                Φ_lin (semigroupMonomial k (n.val + m'.val)
                  (add_mem (mem_semigroupSubalgebra_iff.mp f.prop n.val n.prop)
                    (mem_semigroupSubalgebra_iff.mp g.prop m'.val m'.prop))) := by
          rw [hfg, map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun m' _ ↦ Φ_lin.map_smul _ _
        have h_rhs : Φ_lin f * Φ_lin g =
            ∑ n ∈ (f : k[X]).support.attach, ∑ m' ∈ (g : k[X]).support.attach,
              ((f : k[X]).coeff n.val * (g : k[X]).coeff m'.val) •
                (Φ_lin (semigroupMonomial k n.val
                    (mem_semigroupSubalgebra_iff.mp f.prop n.val n.prop)) *
                  Φ_lin (semigroupMonomial k m'.val
                    (mem_semigroupSubalgebra_iff.mp g.prop m'.val m'.prop))) := by
          conv_lhs =>
            rw [semigroupSubalgebra_eq_sum_monomial k f, semigroupSubalgebra_eq_sum_monomial k g]
          simp only [map_sum, LinearMap.map_smul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        rw [h_lhs, h_rhs]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
        congr 1
        exact hmon_mul n.val m'.val _ _
      map_zero' := Φ_lin.map_zero
      map_add' := Φ_lin.map_add
      commutes' := fun c ↦ by
        change ∑ r : Fin m, ((algebraMap k (S₁.semigroupSubalgebra k) c :
            S₁.semigroupSubalgebra k) : k[X]).coeff (S₁.aperyMin m r.val) • e₂ r =
          algebraMap k (aperyQuotientRing k S₂ m hm2S) c
        rw [Finset.sum_eq_single ⟨0, hmpos⟩]
        · have hc : ((algebraMap k (S₁.semigroupSubalgebra k) c : S₁.semigroupSubalgebra k) :
              k[X]) = Polynomial.C c := rfl
          rw [hc, hzero1, Polynomial.coeff_C_zero, he0, Algebra.smul_def, mul_one]
        · intro r _ hr
          have hc : ((algebraMap k (S₁.semigroupSubalgebra k) c : S₁.semigroupSubalgebra k) :
              k[X]) = Polynomial.C c := rfl
          rw [hc, Polynomial.coeff_C]
          have hne : S₁.aperyMin m r.val ≠ 0 := by
            have := hap1_gt r (Nat.pos_of_ne_zero (fun h0 ↦ hr (Fin.ext h0)))
            omega
          simp [hne]
        · intro hnin; exact False.elim (hnin (Finset.mem_univ _)) }
  Ideal.Quotient.liftₐ I₁ Φ_raw fun a ha ↦ by
    rw [mem_ideal_span_semigroupMonomial_iff k hm1S] at ha
    change ∑ r : Fin m, (a : k[X]).coeff (S₁.aperyMin m r.val) • e₂ r = 0
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hcoeff0 : (a : k[X]).coeff (S₁.aperyMin m r.val) = 0 := by
      by_contra hne
      exact aperyMin_not_exists_add hS₁ hmpos r (ha _ (Polynomial.mem_support_iff.mpr hne))
    rw [hcoeff0, zero_smul]

private lemma aperyQuotientAlgHom_mk_aperyMin (k : Type uk) [CommRing k]
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m))
    (r : Fin m) :
    aperyQuotientAlgHom k hS₁ hS₂ hm hm₁ hm₂ hZ
        (Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m (hm₁ ▸
            S₁.numericalMultiplicity_mem hS₁)} : Set (S₁.semigroupSubalgebra k)))
          (semigroupMonomial k (S₁.aperyMin m r.val)
            (aperyMin_mem hS₁ (by omega) r.val))) =
      Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m (hm₂ ▸
          S₂.numericalMultiplicity_mem hS₂)} : Set (S₂.semigroupSubalgebra k)))
        (semigroupMonomial k (S₂.aperyMin m r.val)
          (aperyMin_mem hS₂ (by omega) r.val)) := by
  have hmpos : 0 < m := by omega
  change ∑ j : Fin m, ((semigroupMonomial k (S₁.aperyMin m r.val)
      (aperyMin_mem hS₁ hmpos r.val) : S₁.semigroupSubalgebra k) : k[X]).coeff
        (S₁.aperyMin m j.val) • _ = _
  rw [Finset.sum_eq_single r]
  · simp [coe_semigroupMonomial, Polynomial.coeff_X_pow]
  · intro j _ hj
    rw [coe_semigroupMonomial, Polynomial.coeff_X_pow]
    have hne : S₁.aperyMin m j.val ≠ S₁.aperyMin m r.val := fun heq ↦
      hj (Fin.ext (injOn_aperyMin_range hS₁ hmpos (Finset.mem_range.mpr j.isLt)
        (Finset.mem_range.mpr r.isLt) heq))
    simp [hne]
  · intro hnin; exact False.elim (hnin (Finset.mem_univ _))

/-- `k`-algebra isomorphism `k[S₁] / (t^m) ≃ₐ[k] k[S₂] / (t^m)` along a face of the Kunz cone
(`prop:kunz-cone-apery-quotient-iso` (a)). -/
noncomputable def aperyQuotientAlgEquiv (k : Type uk) [CommRing k]
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m)) :
    aperyQuotientRing k S₁ m (hm₁ ▸ S₁.numericalMultiplicity_mem hS₁) ≃ₐ[k]
      aperyQuotientRing k S₂ m (hm₂ ▸ S₂.numericalMultiplicity_mem hS₂) :=
  let fwd := aperyQuotientAlgHom k hS₁ hS₂ hm hm₁ hm₂ hZ
  let bwd := aperyQuotientAlgHom k hS₂ hS₁ hm hm₂ hm₁ hZ.symm
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun q ↦ by
      induction q using Quotient.inductionOn with | _ f => ?_
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change fwd (bwd (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ f
      rw [aperyQuotient_mk_eq_sum k hS₂ _ (by omega) f, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, map_smul, aperyQuotientAlgHom_mk_aperyMin, aperyQuotientAlgHom_mk_aperyMin])
    (AlgHom.ext fun q ↦ by
      induction q using Quotient.inductionOn with | _ f => ?_
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change bwd (fwd (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ f
      rw [aperyQuotient_mk_eq_sum k hS₁ _ (by omega) f, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, map_smul, aperyQuotientAlgHom_mk_aperyMin, aperyQuotientAlgHom_mk_aperyMin])

/-- Action of `aperyQuotientAlgEquiv` on the Apéry basis classes `mk (t^{a_r(S₁)})`. -/
@[simp]
theorem aperyQuotientAlgEquiv_mk_aperyMin (k : Type uk) [CommRing k]
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m))
    (r : Fin m) :
    aperyQuotientAlgEquiv k hS₁ hS₂ hm hm₁ hm₂ hZ
        (Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m (hm₁ ▸
            S₁.numericalMultiplicity_mem hS₁)} : Set (S₁.semigroupSubalgebra k)))
          (semigroupMonomial k (S₁.aperyMin m r.val)
            (aperyMin_mem hS₁ (by omega) r.val))) =
      Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m (hm₂ ▸
          S₂.numericalMultiplicity_mem hS₂)} : Set (S₂.semigroupSubalgebra k)))
        (semigroupMonomial k (S₂.aperyMin m r.val)
          (aperyMin_mem hS₂ (by omega) r.val)) :=
  aperyQuotientAlgHom_mk_aperyMin k hS₁ hS₂ hm hm₁ hm₂ hZ r

/-- The Apéry quotient `k[S] / (t^m)` viewed as a `k[x_r : r ∈ R]`-module via
`x_r ↦ mk (t^{a_r(S)})` for an arbitrary index map `res : R → Fin (m - 1)`. -/
@[expose]
noncomputable def aperyQuotientModule (k : Type uk) [CommRing k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : 2 ≤ m)
    (hmS : m ∈ S) {R : Type uR} (res : R → Fin (m - 1)) :
    ModuleCat.{max uk uR} (MvPolynomial R k) :=
  let φ : MvPolynomial R k →ₐ[k] aperyQuotientRing k S m hmS :=
    MvPolynomial.aeval fun r : R ↦
      Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} : Set (S.semigroupSubalgebra k)))
        (semigroupMonomial k (S.aperyMin m ((res r).val + 1))
          (aperyMin_mem hS (by omega) ((res r).val + 1)))
  let _ : Algebra (MvPolynomial R k) (aperyQuotientRing k S m hmS) := φ.toRingHom.toAlgebra
  let _ : Module (MvPolynomial R k) (aperyQuotientRing k S m hmS) :=
    Algebra.toModule
  ModuleCat.of (MvPolynomial R k) (ULift.{uR} (aperyQuotientRing k S m hmS))

/-- `MvPolynomial R k`-module isomorphism `k[S₁] / (t^m) ≅ k[S₂] / (t^m)` along a face of `C_m`
(`prop:kunz-cone-apery-quotient-iso` (b)). -/
noncomputable def aperyQuotientModuleIso (k : Type uk) [CommRing k]
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m))
    {R : Type uR} (res : R → Fin (m - 1)) :
    aperyQuotientModule k hS₁ hm (hm₁ ▸ S₁.numericalMultiplicity_mem hS₁) res ≅
      aperyQuotientModule k hS₂ hm (hm₂ ▸ S₂.numericalMultiplicity_mem hS₂) res :=
  let hm1S : m ∈ S₁ := hm₁ ▸ S₁.numericalMultiplicity_mem hS₁
  let hm2S : m ∈ S₂ := hm₂ ▸ S₂.numericalMultiplicity_mem hS₂
  let hmpos : 0 < m := by omega
  let Φ := aperyQuotientAlgEquiv k hS₁ hS₂ hm hm₁ hm₂ hZ
  let φ₁ : MvPolynomial R k →ₐ[k] aperyQuotientRing k S₁ m hm1S :=
    MvPolynomial.aeval fun r : R ↦
      Ideal.Quotient.mk _ (semigroupMonomial k (S₁.aperyMin m ((res r).val + 1))
        (aperyMin_mem hS₁ hmpos ((res r).val + 1)))
  let φ₂ : MvPolynomial R k →ₐ[k] aperyQuotientRing k S₂ m hm2S :=
    MvPolynomial.aeval fun r : R ↦
      Ideal.Quotient.mk _ (semigroupMonomial k (S₂.aperyMin m ((res r).val + 1))
        (aperyMin_mem hS₂ hmpos ((res r).val + 1)))
  have hcomp : Φ.toAlgHom.comp φ₁ = φ₂ := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact aperyQuotientAlgEquiv_mk_aperyMin k hS₁ hS₂ hm hm₁ hm₂ hZ
      ⟨(res r).val + 1, by omega⟩
  ({ toFun := fun z ↦ ⟨Φ z.down⟩
     invFun := fun w ↦ ⟨Φ.symm w.down⟩
     left_inv := fun ⟨z⟩ ↦ congrArg ULift.up (Φ.symm_apply_apply z)
     right_inv := fun ⟨w⟩ ↦ congrArg ULift.up (Φ.apply_symm_apply w)
     map_add' := fun ⟨z₁⟩ ⟨z₂⟩ ↦ congrArg ULift.up (Φ.map_add z₁ z₂)
     map_smul' := fun p ⟨z⟩ ↦ by
       apply congrArg ULift.up
       change Φ (φ₁ p * z) = φ₂ p * Φ z
       rw [map_mul, ← hcomp]
       rfl } :
    aperyQuotientModule k hS₁ hm hm1S res ≃ₗ[MvPolynomial R k]
      aperyQuotientModule k hS₂ hm hm2S res).toModuleIso

end AperyQuotientIso

/-! ### 3. Total Betti number invariance on faces of `C_m` -/

section BettiInvariance

universe uk uR

private lemma mvPolyModVarEquiv_symm_eq {R : Type uR} {k : Type uk} [CommRing k]
    (p : MvPolynomial R k) :
    (mvPolyModVarEquiv R k).symm p =
      Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X (none : Option R)} :
        Set (MvPolynomial (Option R) k))) (MvPolynomial.rename Option.some p) := by
  apply (mvPolyModVarEquiv R k).injective
  rw [AlgEquiv.apply_symm_apply]
  symm
  have hfun :
      (MvPolynomial.aeval (Option.elim' (0 : MvPolynomial R k) MvPolynomial.X)).comp
          (MvPolynomial.rename Option.some) =
        AlgHom.id k (MvPolynomial R k) :=
    MvPolynomial.algHom_ext fun r ↦ by simp
  change ((MvPolynomial.aeval (Option.elim' (0 : MvPolynomial R k) MvPolynomial.X)).comp
    (MvPolynomial.rename Option.some)) p = p
  rw [hfun, AlgHom.id_apply]

/-- Canonical `MvPolynomial R k`-linear isomorphism `(k[x_v] / I_S) / x_none(k[x_v] / I_S) ≅
k[S] / (t^m)` when `h none = m` and `h (some r) = a_{res r + 1}(S)`. -/
noncomputable def mvPolyQuotientModVarIsoAperyQuotient
    (k : Type uk) [CommRing k] {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hmS : m ∈ S) {R : Type uR} (res : R → Fin (m - 1))
    (h : Option R ≃ S.minimalGenerators) (hnone : (h none).val = m)
    (hsome : ∀ r : R, (h (some r)).val = S.aperyMin m ((res r).val + 1)) :
    mvPolyQuotientModVar (toricIdeal k S h) ≅ aperyQuotientModule k hS hm hmS res :=
  let P := MvPolynomial (Option R) k
  let Pbar := MvPolynomial R k
  let x₀ : P := MvPolynomial.X (none : Option R)
  let I := toricIdeal k S h
  let IS : Ideal (S.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k m hmS}
  let subM : Submodule P (P ⧸ I) := LinearMap.range (LinearMap.lsmul P (P ⧸ I) x₀)
  let eS : (P ⧸ I) ≃ₐ[k] S.semigroupSubalgebra k := quotientToricIdealEquiv k S h
  let ψ : (P ⧸ I) →ₐ[k] aperyQuotientRing k S m hmS :=
    (Ideal.Quotient.mkₐ k IS).comp eS.toAlgHom
  have hm_eq : eS (Ideal.Quotient.mk I x₀) = semigroupMonomial k m hmS := by
    apply Subtype.ext
    change ((quotientToricIdealEquiv k S h (Ideal.Quotient.mk I x₀) : S.semigroupSubalgebra k) :
        k[X]) = _
    rw [quotientToricIdealEquiv_mk, toricParamHom_X, coe_semigroupMonomial, coe_semigroupMonomial,
      hnone]
  have hker_le : subM.restrictScalars k ≤ LinearMap.ker ψ.toLinearMap := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    change ψ (Ideal.Quotient.mk I x₀ * q) = 0
    rw [map_mul]
    have hx0_zero : ψ (Ideal.Quotient.mk I x₀) = 0 := by
      change Ideal.Quotient.mk IS (eS (Ideal.Quotient.mk I x₀)) = 0
      rw [hm_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hx0_zero, zero_mul]
  let fwdLin : ((P ⧸ I) ⧸ subM) →ₗ[k] aperyQuotientRing k S m hmS :=
    Submodule.liftQ (subM.restrictScalars k) ψ.toLinearMap hker_le
  have hkillIS : ∀ a ∈ IS, subM.mkQ (eS.symm a) = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨b, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨eS.symm b, ?_⟩
    change Ideal.Quotient.mk I x₀ * eS.symm b = eS.symm (semigroupMonomial k m hmS * b)
    apply eS.injective
    rw [map_mul, hm_eq, eS.apply_symm_apply, eS.apply_symm_apply]
  let bwdFun : aperyQuotientRing k S m hmS → ((P ⧸ I) ⧸ subM) :=
    Quotient.lift (fun a ↦ subM.mkQ (eS.symm a)) fun a b hab ↦ by
      have hmk : Ideal.Quotient.mk IS a = Ideal.Quotient.mk IS b := Quotient.sound hab
      have hmem : a - b ∈ IS := Ideal.Quotient.eq.mp hmk
      have h0 := hkillIS (a - b) hmem
      rwa [map_sub, map_sub, sub_eq_zero] at h0
  let φ : Pbar →ₐ[k] aperyQuotientRing k S m hmS :=
    MvPolynomial.aeval fun r : R ↦
      Ideal.Quotient.mk IS (semigroupMonomial k (S.aperyMin m ((res r).val + 1))
        (aperyMin_mem hS (by omega) ((res r).val + 1)))
  have hcomp_mv : ∀ p : Pbar,
      ψ (Ideal.Quotient.mk I (MvPolynomial.rename Option.some p)) = φ p := by
    let g : Pbar →ₐ[k] aperyQuotientRing k S m hmS :=
      (ψ.comp (Ideal.Quotient.mkₐ k I)).comp (MvPolynomial.rename Option.some)
    have hgf : g = φ := MvPolynomial.algHom_ext fun r ↦ by
      simp only [g, φ, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.rename_X,
        Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
      change Ideal.Quotient.mk IS (eS (Ideal.Quotient.mk I (MvPolynomial.X (some r)))) = _
      rw [quotientToricIdealEquiv_mk, toricParamHom_X]
      congr 1; apply Subtype.ext
      rw [coe_semigroupMonomial, coe_semigroupMonomial, hsome r]
    exact fun p ↦ congrArg (· p) hgf
  ({ toFun := fun z ↦ ⟨fwdLin z⟩
     invFun := fun ⟨w⟩ ↦ bwdFun w
     left_inv := fun z ↦ by
       let zq : (P ⧸ I) ⧸ subM := z
       change bwdFun (fwdLin zq) = zq
       induction zq using Quotient.inductionOn with | _ q => ?_
       have h1 : fwdLin (subM.mkQ q) = Ideal.Quotient.mk IS (eS q) := rfl
       change bwdFun (fwdLin (subM.mkQ q)) = subM.mkQ q
       rw [h1]
       change subM.mkQ (eS.symm (eS q)) = subM.mkQ q
       rw [eS.symm_apply_apply]
     right_inv := fun ⟨w⟩ ↦ by
       apply congrArg ULift.up
       induction w using Quotient.inductionOn with | _ a => ?_
       change fwdLin (subM.mkQ (eS.symm a)) = Ideal.Quotient.mk IS a
       change Ideal.Quotient.mk IS (eS (eS.symm a)) = Ideal.Quotient.mk IS a
       rw [eS.apply_symm_apply]
     map_add' := fun z₁ z₂ ↦ congrArg ULift.up (fwdLin.map_add z₁ z₂)
     map_smul' := fun p z ↦ by
       apply congrArg ULift.up
       let zA : quotientSMulModuleCat x₀ (P ⧸ I) := z
       have hz_eq : (p • z : mvPolyQuotientModVar (toricIdeal k S h)) =
           (Ideal.Quotient.mk (Ideal.span {x₀}) (MvPolynomial.rename Option.some p)) • zA := by
         change (mvPolyModVarEquiv R k).symm p • zA = _
         rw [mvPolyModVarEquiv_symm_eq p]
       let zq : (P ⧸ I) ⧸ subM := zA
       have hz_sm :
           ((Ideal.Quotient.mk (Ideal.span {x₀}) (MvPolynomial.rename Option.some p)) • zA :
             (P ⧸ I) ⧸ subM) = (MvPolynomial.rename Option.some p : P) • zq := rfl
       change fwdLin (p • z) = φ p * fwdLin zq
       rw [hz_eq, hz_sm]
       induction zq using Quotient.inductionOn with | _ q => ?_
       change ψ (Ideal.Quotient.mk I (MvPolynomial.rename Option.some p) * q) = φ p * ψ q
       rw [map_mul, hcomp_mv p] } :
    mvPolyQuotientModVar (toricIdeal k S h) ≃ₗ[Pbar]
      aperyQuotientModule k hS hm hmS res).toModuleIso

/-- For any bijection `h : Option R ≃ S.minimalGenerators`, `MvPolynomial.X none` is a
nonzerodivisor on `MvPolynomial (Option R) k ⧸ toricIdeal k S h`. -/
theorem isSMulRegular_X_none_quotientToricIdeal (k : Type uk) [Field k] (S : AddSubmonoid ℕ)
    {R : Type uR} (h : Option R ≃ S.minimalGenerators) :
    IsSMulRegular (MvPolynomial (Option R) k ⧸ toricIdeal k S h)
      (MvPolynomial.X (none : Option R) : MvPolynomial (Option R) k) := by
  intro q₁ q₂ heq
  apply (quotientToricIdealEquiv k S h).injective
  have heq' := congrArg (quotientToricIdealEquiv k S h) heq
  let x0 : MvPolynomial (Option R) k := MvPolynomial.X none
  have hmul : ∀ q : MvPolynomial (Option R) k ⧸ toricIdeal k S h,
      quotientToricIdealEquiv k S h (x0 • q) =
      semigroupMonomial k (h none).val (minimalGenerators_subset S (h none).prop) *
        quotientToricIdealEquiv k S h q := fun q ↦ by
    have hsm : x0 • q = Ideal.Quotient.mk (toricIdeal k S h) x0 * q := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [hsm, map_mul, quotientToricIdealEquiv_mk, toricParamHom_X]
  change quotientToricIdealEquiv k S h (x0 • q₁) = quotientToricIdealEquiv k S h (x0 • q₂) at heq'
  rw [hmul q₁, hmul q₂, Subtype.ext_iff, MulMemClass.coe_mul, MulMemClass.coe_mul,
    coe_semigroupMonomial] at heq'
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) heq')

private lemma exists_minGenerators_equiv_option {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hmS : S.numericalMultiplicity = m)
    {R_set : Set (Fin (m - 1))} (hR : minGenResidues S m = R_set) :
    ∃ h : Option ↥R_set ≃ S.minimalGenerators,
      (h none).val = m ∧ ∀ r : ↥R_set, (h (some r)).val = S.aperyMin m (r.val.val + 1) := by
  have hmpos : 0 < m := by omega
  have hmg := minimalGenerators_eq_insert_image_minGenResidues hS (hmS ▸ hm)
  rw [hmS, hR] at hmg
  have hmem_m : m ∈ S.minimalGenerators := by rw [hmg.left]; exact Set.mem_insert _ _
  have hmem_r : ∀ r : ↥R_set, S.aperyMin m (r.val.val + 1) ∈ S.minimalGenerators := fun r ↦ by
    rw [hmg.left]; exact Set.mem_insert_of_mem _ ⟨r.val, r.prop, rfl⟩
  let f : Option ↥R_set → S.minimalGenerators
    | none => ⟨m, hmem_m⟩
    | some r => ⟨S.aperyMin m (r.val.val + 1), hmem_r r⟩
  have hfb : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have hab' := congrArg Subtype.val hab
      rcases a with _ | r₁ <;> rcases b with _ | r₂
      · rfl
      · exfalso; exact hmg.right.left ⟨r₂.val, r₂.prop, hab'.symm⟩
      · exfalso; exact hmg.right.left ⟨r₁.val, r₁.prop, hab'⟩
      · congr 1; apply Subtype.ext; apply Fin.ext
        have := injOn_aperyMin_range hS hmpos
          (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hab'
        omega
    · rw [hmg.left] at hg
      rcases Set.mem_insert_iff.mp hg with rfl | ⟨j, hj, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨j, hj⟩, rfl⟩
  exact ⟨Equiv.ofBijective f hfb, rfl, fun _ ↦ rfl⟩

/-- **Theorem 2.7 of Braun–Gomes–Miller–O'Neill–Sobieska (2025)**
(`thm:kunz-cone-betti-invariance`): any two numerical semigroups `S₁, S₂ ≤ ℕ` of multiplicity
`m ≥ 2` whose Apéry coordinate vectors `a(S₁)` and `a(S₂)` lie in the relative interior of the same
face of `C_m` have the same embedding dimension and, over every field `k`, the same ungraded total
Betti numbers `β_i(k[S₁]) = β_i(k[S₂])` for all `i : ℕ`. -/
theorem embeddingDimension_and_totalBetti_eq_of_same_kunzCone_face
    {S₁ S₂ : AddSubmonoid ℕ} (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hface : ∃ F : Set (Fin (m - 1) → ℝ),
      Convex.IsFace (kunzCone m) F ∧
        aperyVector S₁ m ∈ intrinsicInterior ℝ F ∧
        aperyVector S₂ m ∈ intrinsicInterior ℝ F) :
    S₁.embeddingDimension = S₂.embeddingDimension ∧
      ∀ (k : Type uk) [Field k] (i : ℕ),
        semigroupTotalBetti k S₁ i = semigroupTotalBetti k S₂ i := by
  have ha₁ : aperyVector S₁ m ∈ kunzCone m := hm₁ ▸ aperyVector_mem_kunzCone hS₁
  have ha₂ : aperyVector S₂ m ∈ kunzCone m := hm₂ ▸ aperyVector_mem_kunzCone hS₂
  have hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m) :=
    (exists_isFace_mem_intrinsicInterior_iff_activeConstraintSet_eq ha₁ ha₂).mp hface
  have hR_emb := minGenResidues_eq_of_activeConstraintSet_eq hS₁ hS₂ hm hm₁ hm₂ hZ
  refine ⟨hR_emb.right, ?_⟩
  intro k _ i
  let R := ↥(minGenResidues S₁ m)
  let res : R → Fin (m - 1) := Subtype.val
  have hm1S : m ∈ S₁ := hm₁ ▸ S₁.numericalMultiplicity_mem hS₁
  have hm2S : m ∈ S₂ := hm₂ ▸ S₂.numericalMultiplicity_mem hS₂
  obtain ⟨h₁, h1none, h1some⟩ := exists_minGenerators_equiv_option hS₁ hm hm₁ rfl
  obtain ⟨h₂, h2none, h2some⟩ := exists_minGenerators_equiv_option hS₂ hm hm₂ hR_emb.left.symm
  rw [← mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti k S₁ h₁ i,
    ← mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti k S₂ h₂ i,
    mvPolyTotalBetti_quotient_mod_var (toricIdeal k S₁ h₁)
      (isSMulRegular_X_none_quotientToricIdeal k S₁ h₁) i,
    mvPolyTotalBetti_quotient_mod_var (toricIdeal k S₂ h₂)
      (isSMulRegular_X_none_quotientToricIdeal k S₂ h₂) i]
  have e₁ := TauCeti.mvPolyTotalBetti_of_iso
    (mvPolyQuotientModVarIsoAperyQuotient k hS₁ hm hm1S res h₁ h1none h1some) i
  have e₂ := TauCeti.mvPolyTotalBetti_of_iso
    (mvPolyQuotientModVarIsoAperyQuotient k hS₂ hm hm2S res h₂ h2none h2some) i
  have e₁₂ := TauCeti.mvPolyTotalBetti_of_iso
    (aperyQuotientModuleIso k hS₁ hS₂ hm hm₁ hm₂ hZ res) i
  exact e₁.trans (e₁₂.trans e₂.symm)

end BettiInvariance

end PaperLib.NumericalSemigroup
