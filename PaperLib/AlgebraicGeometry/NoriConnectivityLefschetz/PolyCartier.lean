/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DeRhamComplex
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Data.Finset.Sort
public import TauCeti.Order.Hom.PowersetCard

/-!
# Polynomial Split Cartier Homotopy Equivalence

This module constructs an explicit `PolyTwist k d p`-linear split chain homotopy equivalence
`(polyCartier, polyCartierProj, polyCartierHomotopy)` between the zero-differential complex on
`Ω^•_{P'/k}` and the de Rham complex `(Ω^•_{P/k}, d)` for `P = MvPolynomial (Fin d) k` over a
field `k` of characteristic `p`, via weight-preserving `d` and interior contraction
`ι_{t_i ∂/∂t_i}`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 2. Polynomial Split Chain Homotopy Equivalence -/

section PolyCartier

/-- Zero-overhead ring wrapper around `MvPolynomial (Fin d) k` acting on `MvPolynomial (Fin d) k`
via `MvPolynomial.expand p`. -/
structure PolyTwist (k : Type u) [CommSemiring k] (d p : ℕ) where
  /-- Wrap a multivariate polynomial into `PolyTwist k d p`. -/
  ofPoly ::
  /-- Unwrap a `PolyTwist k d p` element into a multivariate polynomial. -/
  toPoly : MvPolynomial (Fin d) k

/-- Underlying equivalence `PolyTwist k d p ≃ MvPolynomial (Fin d) k`. -/
def PolyTwist.equiv (k : Type u) [CommSemiring k] (d p : ℕ) :
    PolyTwist k d p ≃ MvPolynomial (Fin d) k where
  toFun := PolyTwist.toPoly
  invFun := PolyTwist.ofPoly
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instCommRingPolyTwist (k : Type u) [CommRing k] (d p : ℕ) :
    CommRing (PolyTwist k d p) :=
  (PolyTwist.equiv k d p).commRing

noncomputable instance instAlgebraKPolyTwist (k : Type u) [CommRing k] (d p : ℕ) :
    Algebra k (PolyTwist k d p) :=
  (PolyTwist.equiv k d p).algebra k

/-- Canonical `k`-algebra equivalence `MvPolynomial (Fin d) k ≃ₐ[k] PolyTwist k d p`. -/
noncomputable def toPolyTwist (k : Type u) [CommRing k] (d p : ℕ) :
    MvPolynomial (Fin d) k ≃ₐ[k] PolyTwist k d p where
  toFun := PolyTwist.ofPoly
  invFun := PolyTwist.toPoly
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section InsertSign

variable {I : Type*} [LinearOrder I]

/-- Sign `(-1) ^ #{x ∈ s | x < i}` arising when inserting `i` into a sorted finset `s`. -/
def insertSignZ (i : I) (s : Finset I) : ℤ :=
  (-1 : ℤ) ^ (s.filter (· < i)).card

lemma insertSignZ_mul_self (i : I) (s : Finset I) :
    insertSignZ i s * insertSignZ i s = 1 := by
  simp only [insertSignZ, ← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma insertSignZ_erase_self (i : I) (s : Finset I) :
    insertSignZ i (s.erase i) = insertSignZ i s := by
  unfold insertSignZ
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩,
    fun ⟨hx, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

lemma insertSignZ_anticomm {i j : I} {s : Finset I} (hi : i ∈ s) (hj : j ∉ s) :
    insertSignZ j s * insertSignZ i (insert j (s.erase i)) =
      -(insertSignZ i (s.erase i) * insertSignZ j (s.erase i)) := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  unfold insertSignZ
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : s.filter (· < j) = insert i ((s.erase i).filter (· < j)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hlt]
      · simp [hxi]
    have h2 : (insert j (s.erase i)).filter (· < i) = (s.erase i).filter (· < i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxlt⟩
        · exact absurd (lt_trans hlt hxlt) (lt_irrefl _)
        · exact ⟨hx, hxlt⟩
      · rintro ⟨hx, hxlt⟩; exact ⟨Or.inr hx, hxlt⟩
    rw [h1, h2, Finset.card_insert_of_notMem (by simp)]
    have hexp : ((s.erase i).filter (· < j)).card + 1 + ((s.erase i).filter (· < i)).card =
        ((s.erase i).filter (· < i)).card + ((s.erase i).filter (· < j)).card + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one]
  · have h1 : s.filter (· < j) = (s.erase i).filter (· < j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxlt⟩
        exact ⟨⟨ne_of_lt (lt_trans hxlt hgt), hx⟩, hxlt⟩
      · rintro ⟨⟨_, hx⟩, hxlt⟩; exact ⟨hx, hxlt⟩
    have h2 : (insert j (s.erase i)).filter (· < i) = insert j ((s.erase i).filter (· < i)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hxj : x = j
      · subst hxj; simp [hgt]
      · simp [hxj]
    rw [h1, h2, Finset.card_insert_of_notMem (by simp [hj])]
    have hexp : ((s.erase i).filter (· < j)).card + (((s.erase i).filter (· < i)).card + 1) =
        ((s.erase i).filter (· < i)).card + ((s.erase i).filter (· < j)).card + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one]

lemma orderIsoOfFin_symm_val_eq_card_filter {a : ℕ} {s : Finset I} (hs : s.card = a + 1)
    {i : I} (hi : i ∈ s) :
    (((s.orderIsoOfFin hs).symm ⟨i, hi⟩ : Fin (a + 1)) : ℕ) = (s.filter (· < i)).card := by
  let e := s.orderIsoOfFin hs
  let k : Fin (a + 1) := e.symm ⟨i, hi⟩
  have hek : (e k : I) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  rw [← Fin.card_Iio k]
  refine Finset.card_bij (fun (j : Fin (a + 1)) _ ↦ (e j : I)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Iio] at hj
    rw [Finset.mem_filter]
    refine ⟨(e j).2, ?_⟩
    rw [← hek]
    exact e.strictMono hj
  · intro j₁ _ j₂ _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨e.symm ⟨x, hx.1⟩, ?_, by simp⟩
    rw [Finset.mem_Iio]
    have hlt : e (e.symm ⟨x, hx.1⟩) < e k := by
      rw [e.apply_symm_apply, show e k = ⟨i, hi⟩ from Subtype.ext hek]
      exact hx.2
    exact e.strictMono.lt_iff_lt.mp hlt

lemma ι_mul_ιMulti_family_of_notMem {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {a : ℕ} (v : I → M) (s : Set.powersetCard I a) {i : I} (hi : i ∉ s.1) :
    ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ιMulti_family R a v s =
      insertSignZ i s.1 • ExteriorAlgebra.ιMulti_family R (a + 1) v
        ⟨insert i s.1, Set.powersetCard.mem_iff.mpr
          (by rw [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq s])⟩ := by
  have hs : s.1.card = a := Set.powersetCard.card_eq s
  let s' : Finset I := insert i s.1
  have hs' : s'.card = a + 1 := by rw [Finset.card_insert_of_notMem hi, hs]
  have his' : i ∈ s' := Finset.mem_insert_self i s.1
  have herase : s'.erase i = s.1 := Finset.erase_insert hi
  let e : Fin (a + 1) ↪o I := s'.orderEmbOfFin hs'
  let k : Fin (a + 1) := (s'.orderIsoOfFin hs').symm ⟨i, his'⟩
  have hek : e k = i := congrArg Subtype.val ((s'.orderIsoOfFin hs').apply_symm_apply ⟨i, his'⟩)
  have hrem : k.removeNth (fun j ↦ e j) = s.1.orderEmbOfFin hs := by
    refine Finset.orderEmbOfFin_unique hs (fun j ↦ ?_) ?_
    · have hmem : e (k.succAbove j) ∈ s' := Finset.orderEmbOfFin_mem s' hs' _
      have hne : e (k.succAbove j) ≠ i := by
        rw [← hek]; exact e.injective.ne (Fin.succAbove_ne k j)
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    · exact e.strictMono.comp (Fin.strictMono_succAbove k)
  have hcons : (Fin.cons (v i) (v ∘ s.1.orderEmbOfFin hs) : Fin (a + 1) → M) =
      (v ∘ e) ∘ (k.cycleRange.symm : Fin (a + 1) → Fin (a + 1)) := by
    funext j
    have h0 := congrFun (Fin.cons_removeNth_eq_comp_cycleRange_symm (fun q ↦ v (e q)) k) j
    change (Fin.cons (v i) (v ∘ s.1.orderEmbOfFin hs) : Fin (a + 1) → M) j =
      ((fun q ↦ v (e q)) ∘ k.cycleRange.symm) j
    rw [← h0, hek]
    cases j using Fin.cases with
    | zero => rfl
    | succ q =>
      simp only [Fin.cons_succ, Function.comp_apply, Fin.removeNth]
      have hq := congrFun hrem q
      simp only [Fin.removeNth] at hq
      rw [hq]
  have h1 : ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ιMulti_family R a v s =
      ExteriorAlgebra.ιMulti R (a + 1) (Fin.cons (v i) (v ∘ s.1.orderEmbOfFin hs)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  rw [h1, hcons, AlternatingMap.map_perm, show k.cycleRange.symm = k.cycleRange⁻¹ from rfl,
    Equiv.Perm.sign_inv, Fin.sign_cycleRange]
  have hkval : (k : ℕ) = (s.1.filter (· < i)).card := by
    rw [orderIsoOfFin_symm_val_eq_card_filter hs' his']
    have hfilt : s'.filter (· < i) = s.1.filter (· < i) := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · simp [s', hxi]
    rw [hfilt]
  rw [hkval]
  have hz : ((((-1 : ℤˣ) ^ (s.1.filter (· < i)).card : ℤˣ) : ℤ)) = insertSignZ i s.1 := by
    simp [insertSignZ]
  rw [Units.smul_def, hz]
  rfl

lemma ι_mul_ιMulti_family_of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a : ℕ} (v : I → M) (s : Set.powersetCard I a) {i : I} (hi : i ∈ s.1) :
    ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ιMulti_family R a v s = 0 := by
  have hs : s.1.card = a := Set.powersetCard.card_eq s
  have h1 : ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ιMulti_family R a v s =
      ExteriorAlgebra.ιMulti R (a + 1) (Fin.cons (v i) (v ∘ s.1.orderEmbOfFin hs)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
  rw [h1]
  obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
  refine AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := j.succ) ?_ (Fin.succ_ne_zero j).symm
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  exact congrArg v hj.symm

end InsertSign

variable (k : Type u) [Field k] (d : ℕ)

/-- Shorthand for `MvPolynomial (Fin d) k`. -/
abbrev Poly (k : Type u) [CommSemiring k] (d : ℕ) := MvPolynomial (Fin d) k

/-- The `P`-basis of `⋀[P]^a Ω[P⁄k]` induced by `{d X_0, ..., d X_{d-1}}`. -/
noncomputable def polyExtBasis (a : ℕ) :
    Module.Basis (Set.powersetCard (Fin d) a) (Poly k d) (⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
  (KaehlerDifferential.mvPolynomialBasis k (Fin d)).exteriorPower a

/-- The `k`-linear coordinate representation of `⋀[P]^a Ω[P⁄k]` on monomials times `e_s`. -/
noncomputable def polyFormRepr (a : ℕ) :
    (⋀[Poly k d]^a Ω[Poly k d⁄k]) ≃ₗ[k]
      (((Fin d →₀ ℕ) × Set.powersetCard (Fin d) a) →₀ k) where
  toFun x :=
    ∑ s : Set.powersetCard (Fin d) a,
      Finsupp.mapDomain (fun e ↦ (e, s)) (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s))
  map_add' x y := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.mapDomain_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : (polyExtBasis k d a).repr (c • x) s =
        c • (polyExtBasis k d a).repr x s := by
      rw [← algebraMap_smul (Poly k d) c x, map_smul, Finsupp.smul_apply, algebraMap_smul]
    rw [h1, AddMonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
  invFun f := f.sum fun es c ↦ (MvPolynomial.monomial es.1 c) • polyExtBasis k d a es.2
  left_inv x := by
    dsimp only
    have hsum : ∀ s : Set.powersetCard (Fin d) a,
        (Finsupp.mapDomain (fun e ↦ (e, s))
          (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s))).sum
          (fun es c ↦ MvPolynomial.monomial es.1 c • polyExtBasis k d a es.2) =
        (polyExtBasis k d a).repr x s • polyExtBasis k d a s := by
      intro s
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_smul])]
      have hpoly : (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s)).sum
          (fun e c ↦ MvPolynomial.monomial e c • polyExtBasis k d a s) =
          ((AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s)).sum
            fun e c ↦ MvPolynomial.monomial e c) • polyExtBasis k d a s := by
        rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      rw [hpoly]
      congr 1
      exact (MvPolynomial.as_sum ((polyExtBasis k d a).repr x s)).symm
    have hlin : ∀ T : Finset (Set.powersetCard (Fin d) a),
        (∑ s ∈ T, Finsupp.mapDomain (fun e ↦ (e, s))
          (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s))).sum
          (fun es c ↦ MvPolynomial.monomial es.1 c • polyExtBasis k d a es.2) =
        ∑ s ∈ T,
          (Finsupp.mapDomain (fun e ↦ (e, s))
            (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr x s))).sum
            (fun es c ↦ MvPolynomial.monomial es.1 c • polyExtBasis k d a es.2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert s T hs ih =>
        rw [Finset.sum_insert hs, Finset.sum_insert hs,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_smul]), ih]
    rw [hlin Finset.univ]
    simp_rw [hsum]
    exact (polyExtBasis k d a).sum_repr x
  right_inv f := by
    dsimp only
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add g h hg hh =>
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_smul])]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.mapDomain_add, Finset.sum_add_distrib, hg, hh]
    | single es c =>
      rcases es with ⟨e, s⟩
      rw [Finsupp.sum_single_index (by simp)]
      have hterm : ∀ t : Set.powersetCard (Fin d) a,
          Finsupp.mapDomain (fun e' ↦ (e', t))
            (AddMonoidAlgebra.coeff ((polyExtBasis k d a).repr
              (MvPolynomial.monomial e c • polyExtBasis k d a s) t)) =
          if t = s then Finsupp.single (e, s) c else 0 := by
        intro t
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hts : t = s
        · subst hts
          simp only [↓reduceIte, smul_eq_mul, mul_one]
          change Finsupp.mapDomain (fun e' ↦ (e', t)) (Finsupp.single e c) =
            Finsupp.single (e, t) c
          exact Finsupp.mapDomain_single
        · simp [hts, Ne.symm hts]
      simp_rw [hterm]
      simp

/-- The `k`-basis of `⋀[P]^a Ω[P⁄k]` given by `monomial e 1 • e_s`. -/
noncomputable def polyFormBasis (a : ℕ) :
    Module.Basis ((Fin d →₀ ℕ) × Set.powersetCard (Fin d) a) k
      (⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
  Module.Basis.ofRepr (polyFormRepr k d a)

@[simp]
lemma polyFormBasis_apply (a : ℕ) (e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a) :
    polyFormBasis k d a (e, s) = MvPolynomial.monomial e (1 : k) • polyExtBasis k d a s := by
  change (Finsupp.single (e, s) (1 : k)).sum
    (fun es c ↦ MvPolynomial.monomial es.1 c • polyExtBasis k d a es.2) = _
  rw [Finsupp.sum_single_index (by simp)]

lemma deRhamDiff_polyExtBasis (a : ℕ) (s : Set.powersetCard (Fin d) a) :
    deRhamDiff k (Poly k d) a (polyExtBasis k d a s) = 0 := by
  apply Subtype.ext
  rw [coe_deRhamDiff, Submodule.coe_zero, polyExtBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe]
  generalize (Set.powersetCard.ofFinEmbEquiv.symm s : Fin a → Fin d) = f
  clear s
  induction a with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap (Poly k d) _),
      deRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ a ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamAlgDiff_mul, Function.comp_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, deRhamAlgDiff_ι_D, zero_mul, zero_add]
    have htail : deRhamAlgDiff k (Poly k d) (ExteriorAlgebra.ιMulti (Poly k d) a
        (Matrix.vecTail (KaehlerDifferential.mvPolynomialBasis k (Fin d) ∘ f))) = 0 :=
      ih (Fin.tail f)
    rw [htail, mul_zero]

lemma deRhamDiff_polyFormBasis (a : ℕ) (e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a) :
    deRhamDiff k (Poly k d) a (polyFormBasis k d a (e, s)) =
      ∑ i : Fin d, if hi : i ∈ s.1 then 0 else
        ((e i : k) * (insertSignZ i s.1 : k)) •
          polyFormBasis k d (a + 1)
            (e - Finsupp.single i 1,
              ⟨insert i s.1, Set.powersetCard.mem_iff.mpr
                (by rw [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq s])⟩) := by
  apply Subtype.ext
  rw [polyFormBasis_apply, deRhamDiff_smul, deRhamDiff_polyExtBasis, Submodule.coe_zero,
    smul_zero, add_zero]
  have hD : KaehlerDifferential.D k (Poly k d) (MvPolynomial.monomial e (1 : k)) =
      ∑ i : Fin d, (MvPolynomial.pderiv i (MvPolynomial.monomial e (1 : k))) •
        KaehlerDifferential.mvPolynomialBasis k (Fin d) i := by
    have := (KaehlerDifferential.mvPolynomialBasis k (Fin d)).sum_repr
      (KaehlerDifferential.D k (Poly k d) (MvPolynomial.monomial e (1 : k)))
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [KaehlerDifferential.mvPolynomialBasis_repr_apply]
  have hcoe_sum : ∀ f : Fin d → ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k],
      ((∑ i : Fin d, f i : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
        ExteriorAlgebra (Poly k d) Ω[Poly k d⁄k]) =
      ∑ i : Fin d, (f i : ExteriorAlgebra (Poly k d) Ω[Poly k d⁄k]) := fun f ↦
    map_sum (Submodule.subtype _) f Finset.univ
  rw [hD, map_sum, Finset.sum_mul, hcoe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe_fam : ∀ (n : ℕ) (t : Set.powersetCard (Fin d) n),
      ((exteriorPower.ιMulti_family (Poly k d) n
          (KaehlerDifferential.mvPolynomialBasis k (Fin d)) t :
          ⋀[Poly k d]^n Ω[Poly k d⁄k]) : ExteriorAlgebra (Poly k d) Ω[Poly k d⁄k]) =
        ExteriorAlgebra.ιMulti_family (Poly k d) n
          (KaehlerDifferential.mvPolynomialBasis k (Fin d)) t := fun n t ↦
    (congrFun (exteriorPower.ιMulti_family_eq_coe_comp (Poly k d) n
      (KaehlerDifferential.mvPolynomialBasis k (Fin d))) t).symm
  rw [map_smul, smul_mul_assoc, polyExtBasis, exteriorPower.basis_apply, hcoe_fam]
  by_cases hi : i ∈ s.1
  · rw [dite_eq_left hi, ι_mul_ιMulti_family_of_mem _ _ hi, smul_zero, Submodule.coe_zero]
  · rw [dite_eq_right hi, ι_mul_ιMulti_family_of_notMem _ _ hi, MvPolynomial.pderiv_monomial,
      one_mul]
    rw [polyFormBasis_apply, polyExtBasis, exteriorPower.basis_apply,
      Submodule.coe_smul_of_tower, SetLike.val_smul, hcoe_fam]
    have hm : MvPolynomial.monomial (e - Finsupp.single i 1) (e i : k) =
        (e i : k) • MvPolynomial.monomial (e - Finsupp.single i 1) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, smul_assoc, ← Int.cast_smul_eq_zsmul k,
      smul_comm (MvPolynomial.monomial (e - Finsupp.single i 1) (1 : k)) (insertSignZ i s.1 : k),
      ← smul_assoc, smul_eq_mul]

/-- Multidegree weight `w(e, s)_i = e_i + [i ∈ s]` preserved by `deRhamDiff`. -/
def formWeight {d a : ℕ} (e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a)
    (i : Fin d) : ℕ :=
  e i + if i ∈ s.1 then 1 else 0

/-- Canonical first coordinate `i : Fin d` whose weight is not divisible by `p`. -/
def firstNonDiv {d : ℕ} (p : ℕ) (w : Fin d → ℕ) : Option (Fin d) :=
  (List.finRange d).find? fun i ↦ decide (¬ p ∣ w i)

lemma firstNonDiv_eq_some {d p : ℕ} {w : Fin d → ℕ} {i₀ : Fin d}
    (h : firstNonDiv p w = some i₀) : ¬ p ∣ w i₀ := by
  have := List.find?_some h
  simpa using this

lemma firstNonDiv_eq_none {d p : ℕ} {w : Fin d → ℕ}
    (h : firstNonDiv p w = none) (i : Fin d) : p ∣ w i := by
  have := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using this

lemma formWeight_shift {d a p : ℕ} (r e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a)
    (i : Fin d) :
    formWeight (p • r + e) s i = p * r i + formWeight e s i := by
  simp [formWeight, add_assoc]

lemma firstNonDiv_shift {d a p : ℕ} (r e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a) :
    firstNonDiv p (formWeight (p • r + e) s) = firstNonDiv p (formWeight e s) := by
  unfold firstNonDiv
  congr 1
  funext i
  simp [formWeight_shift, Nat.dvd_add_right (dvd_mul_right p (r i))]

/-- Interior contraction `ι_{t_i ∂/∂t_i}` on polynomial differential forms. -/
noncomputable def polyContr (i : Fin d) (a : ℕ) :
    ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k] →ₗ[k] ⋀[Poly k d]^a Ω[Poly k d⁄k] :=
  (polyFormBasis k d (a + 1)).constr k fun es ↦
    if hi : i ∈ es.2.1 then
      (insertSignZ i (es.2.1.erase i) : k) •
        polyFormBasis k d a (es.1 + Finsupp.single i 1,
          ⟨es.2.1.erase i, Set.powersetCard.mem_iff.mpr
            (by rw [Finset.card_erase_of_mem hi, Set.powersetCard.card_eq es.2]; omega)⟩)
    else 0

lemma polyContr_basis_of_mem (i : Fin d) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) (hi : i ∈ s.1) :
    polyContr k d i a (polyFormBasis k d (a + 1) (e, s)) =
      (insertSignZ i (s.1.erase i) : k) •
        polyFormBasis k d a (e + Finsupp.single i 1,
          ⟨s.1.erase i, Set.powersetCard.mem_iff.mpr
            (by rw [Finset.card_erase_of_mem hi, Set.powersetCard.card_eq s]; omega)⟩) := by
  rw [polyContr, Module.Basis.constr_basis, dite_eq_left hi]

lemma polyContr_basis_of_notMem (i : Fin d) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) (hi : i ∉ s.1) :
    polyContr k d i a (polyFormBasis k d (a + 1) (e, s)) = 0 := by
  rw [polyContr, Module.Basis.constr_basis, dite_eq_right hi]

lemma cartan_zero (i : Fin d) (e : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) 0) :
    polyContr k d i 0 (deRhamDiff k (Poly k d) 0 (polyFormBasis k d 0 (e, s))) =
      (formWeight e s i : k) • polyFormBasis k d 0 (e, s) := by
  have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq s)
  have hi : i ∉ s.1 := by rw [hs0]; simp
  rw [deRhamDiff_polyFormBasis, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [dite_eq_right hi, map_smul,
      polyContr_basis_of_mem k d i 0 _ _ (Finset.mem_insert_self i s.1)]
    rw [smul_smul]
    by_cases hei : e i = 0
    · simp [formWeight, hi, hei]
    · have hesub : e - Finsupp.single i 1 + Finsupp.single i 1 = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      have hset : (⟨(insert i s.1).erase i, Set.powersetCard.mem_iff.mpr (by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self i s.1),
            Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq s])⟩ :
          Set.powersetCard (Fin d) 0) = s := by
        apply Subtype.ext; exact Finset.erase_insert hi
      have hsign : (insertSignZ i s.1 : k) * (insertSignZ i ((insert i s.1).erase i) : k) = 1 := by
        rw [Finset.erase_insert hi, ← Int.cast_mul, insertSignZ_mul_self, Int.cast_one]
      rw [hesub, hset, mul_assoc, hsign, mul_one]
      simp [formWeight, hi]
  · intro j _ hji
    by_cases hj : j ∈ s.1
    · rw [dite_eq_left hj, map_zero]
    · rw [dite_eq_right hj, map_smul, polyContr_basis_of_notMem k d i 0 _ _
        (by simp [hi, Ne.symm hji]), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma cartan_succ_of_mem (i : Fin d) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) (hi : i ∈ s.1) :
    deRhamDiff k (Poly k d) a (polyContr k d i a (polyFormBasis k d (a + 1) (e, s))) +
      polyContr k d i (a + 1)
        (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      (formWeight e s i : k) • polyFormBasis k d (a + 1) (e, s) := by
  let s₀ : Set.powersetCard (Fin d) a :=
    ⟨s.1.erase i, Set.powersetCard.mem_iff.mpr
      (by rw [Finset.card_erase_of_mem hi, Set.powersetCard.card_eq s]; omega)⟩
  have hi0 : i ∉ s₀.1 := Finset.notMem_erase i s.1
  rw [polyContr_basis_of_mem k d i a e s hi, map_smul, deRhamDiff_polyFormBasis,
    Finset.smul_sum, deRhamDiff_polyFormBasis, map_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [dite_eq_right hi0, dite_eq_left hi, map_zero, add_zero, smul_smul]
    have hesub : e + Finsupp.single i (1 : ℕ) - Finsupp.single i 1 = e := by
      ext j; simp
    have hset : (⟨insert i s₀.1, Set.powersetCard.mem_iff.mpr
        (by rw [Finset.card_insert_of_notMem hi0, Set.powersetCard.card_eq s₀])⟩ :
        Set.powersetCard (Fin d) (a + 1)) = s := Subtype.ext (Finset.insert_erase hi)
    have hsign : (insertSignZ i s₀.1 : k) *
        (((e + Finsupp.single i (1 : ℕ)) i : k) * (insertSignZ i s₀.1 : k)) =
        (formWeight e s i : k) := by
      have hsq : (insertSignZ i s₀.1 : k) * (insertSignZ i s₀.1 : k) = 1 := by
        rw [← Int.cast_mul, insertSignZ_mul_self, Int.cast_one]
      calc (insertSignZ i s₀.1 : k) *
            (((e + Finsupp.single i (1 : ℕ)) i : k) * (insertSignZ i s₀.1 : k))
          = ((e + Finsupp.single i (1 : ℕ)) i : k) *
              ((insertSignZ i s₀.1 : k) * (insertSignZ i s₀.1 : k)) := by ring
        _ = (formWeight e s i : k) := by simp [hsq, formWeight, hi]
    rw [hesub, hset, hsign]
  · intro j _ hji
    by_cases hj : j ∈ s.1
    · have hj0 : j ∈ s₀.1 := Finset.mem_erase.mpr ⟨hji, hj⟩
      rw [dite_eq_left hj0, dite_eq_left hj, smul_zero, map_zero, add_zero]
    · have hj0 : j ∉ s₀.1 := fun h ↦ hj (Finset.mem_of_mem_erase h)
      rw [dite_eq_right hj0, dite_eq_right hj, map_smul,
        polyContr_basis_of_mem k d i (a + 1) (e - Finsupp.single j 1) _
          (Finset.mem_insert_of_mem hi),
        smul_smul, smul_smul]
      by_cases hej : e j = 0
      · have hej' : (e + Finsupp.single i (1 : ℕ)) j = 0 := by
          simp [hej, Finsupp.single_eq_of_ne hji]
        simp [hej, hej']
      · have heeq : e + Finsupp.single i (1 : ℕ) - Finsupp.single j 1 =
            e - Finsupp.single j 1 + Finsupp.single i 1 := by
          ext l
          by_cases hli : l = i
          · subst hli; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
          · by_cases hlj : l = j
            · subst hlj
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_of_ne hji, Finsupp.single_eq_same, add_zero]
            · simp [Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj]
        have hset : (⟨(insert j s.1).erase i, Set.powersetCard.mem_iff.mpr (by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
              Finset.card_insert_of_notMem hj, Set.powersetCard.card_eq s]; omega)⟩ :
            Set.powersetCard (Fin d) (a + 1)) =
          ⟨insert j s₀.1, Set.powersetCard.mem_iff.mpr
            (by rw [Finset.card_insert_of_notMem hj0, Set.powersetCard.card_eq s₀])⟩ := by
          apply Subtype.ext; exact Finset.erase_insert_of_ne hji
        rw [heeq, hset, ← add_smul]
        have hcoeff : (e + Finsupp.single i (1 : ℕ)) j = e j := by
          simp [Finsupp.single_eq_of_ne hji]
        have hanti : (insertSignZ j s.1 : k) *
            (insertSignZ i ((insert j s.1).erase i) : k) =
            -((insertSignZ i s₀.1 : k) * (insertSignZ j s₀.1 : k)) := by
          rw [Finset.erase_insert_of_ne hji, ← Int.cast_mul,
            insertSignZ_anticomm hi hj, Int.cast_neg, Int.cast_mul]
        rw [hcoeff]
        have hzero : (insertSignZ i s₀.1 : k) * ((e j : k) * (insertSignZ j s₀.1 : k)) +
            (e j : k) * (insertSignZ j s.1 : k) *
              (insertSignZ i ((insert j s.1).erase i) : k) = 0 := by
          calc _ = (e j : k) * ((insertSignZ i s₀.1 : k) * (insertSignZ j s₀.1 : k) +
                (insertSignZ j s.1 : k) * (insertSignZ i ((insert j s.1).erase i) : k)) := by
                  ring
            _ = 0 := by rw [hanti, add_neg_cancel, mul_zero]
        rw [hzero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma cartan_succ_of_notMem (i : Fin d) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) (hi : i ∉ s.1) :
    deRhamDiff k (Poly k d) a (polyContr k d i a (polyFormBasis k d (a + 1) (e, s))) +
      polyContr k d i (a + 1)
        (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      (formWeight e s i : k) • polyFormBasis k d (a + 1) (e, s) := by
  rw [polyContr_basis_of_notMem k d i a e s hi, map_zero, zero_add,
    deRhamDiff_polyFormBasis, map_sum, Finset.sum_eq_single i]
  · rw [dite_eq_right hi, map_smul,
      polyContr_basis_of_mem k d i (a + 1) (e - Finsupp.single i 1) _
        (Finset.mem_insert_self i s.1), smul_smul]
    by_cases hei : e i = 0
    · simp [formWeight, hi, hei]
    · have hesub : e - Finsupp.single i (1 : ℕ) + Finsupp.single i 1 = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hji]
      have hset : (⟨(insert i s.1).erase i, Set.powersetCard.mem_iff.mpr (by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self i s.1),
            Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq s]; omega)⟩ :
          Set.powersetCard (Fin d) (a + 1)) = s := Subtype.ext (Finset.erase_insert hi)
      have hsign : (insertSignZ i s.1 : k) *
          (insertSignZ i ((insert i s.1).erase i) : k) = 1 := by
        rw [Finset.erase_insert hi, ← Int.cast_mul, insertSignZ_mul_self, Int.cast_one]
      rw [hesub, hset, mul_assoc, hsign, mul_one]
      simp [formWeight, hi]
  · intro j _ hji
    by_cases hj : j ∈ s.1
    · rw [dite_eq_left hj, map_zero]
    · rw [dite_eq_right hj, map_smul,
        polyContr_basis_of_notMem k d i (a + 1) (e - Finsupp.single j 1) _
          (by simp [hi, Ne.symm hji]), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma cartan_succ (i : Fin d) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) :
    deRhamDiff k (Poly k d) a (polyContr k d i a (polyFormBasis k d (a + 1) (e, s))) +
      polyContr k d i (a + 1)
        (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      (formWeight e s i : k) • polyFormBasis k d (a + 1) (e, s) := by
  by_cases hi : i ∈ s.1
  · exact cartan_succ_of_mem k d i a e s hi
  · exact cartan_succ_of_notMem k d i a e s hi

variable (p : ℕ) [hp : Fact p.Prime]

/-- The polynomial inverse Cartier map `C⁻¹_P : Ω^a_{P'} →ₗ[k] Ω^a_P`, sending
`monomial q 1 • e_s ↦ (expand p (monomial q 1) * ∏_{i ∈ s} X_i^{p-1}) • e_s`. -/
noncomputable def polyCartierK (a : ℕ) :
    ⋀[Poly k d]^a Ω[Poly k d⁄k] →ₗ[k] ⋀[Poly k d]^a Ω[Poly k d⁄k] :=
  (polyFormBasis k d a).constr k fun qs ↦
    polyFormBasis k d a (p • qs.1 + (p - 1) • ∑ i ∈ qs.2.1, Finsupp.single i 1, qs.2)

/-- The polynomial Cartier projection `π_P : Ω^a_P →ₗ[k] Ω^a_{P'}` splitting `C⁻¹_P`. -/
noncomputable def polyCartierProjK (a : ℕ) :
    ⋀[Poly k d]^a Ω[Poly k d⁄k] →ₗ[k] ⋀[Poly k d]^a Ω[Poly k d⁄k] :=
  (polyFormBasis k d a).constr k fun es ↦
    match firstNonDiv p (formWeight es.1 es.2) with
    | none =>
      polyFormBasis k d a
        (Finsupp.equivFunOnFinite.symm
          (fun i ↦ formWeight es.1 es.2 i / p - if i ∈ es.2.1 then 1 else 0), es.2)
    | some _ => 0

/-- The polynomial contracting homotopy `H_P : Ω^{a+1}_P →ₗ[k] Ω^a_P`. -/
noncomputable def polyCartierHomotopyK (a : ℕ) :
    ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k] →ₗ[k] ⋀[Poly k d]^a Ω[Poly k d⁄k] :=
  (polyFormBasis k d (a + 1)).constr k fun es ↦
    match firstNonDiv p (formWeight es.1 es.2) with
    | none => 0
    | some i₀ =>
      (formWeight es.1 es.2 i₀ : k)⁻¹ •
        polyContr k d i₀ a (polyFormBasis k d (a + 1) es)

omit hp in
lemma polyCartierK_basis (a : ℕ) (q : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) a) :
    polyCartierK k d p a (polyFormBasis k d a (q, s)) =
      polyFormBasis k d a (p • q + (p - 1) • ∑ i ∈ s.1, Finsupp.single i 1, s) := by
  rw [polyCartierK, Module.Basis.constr_basis]

lemma natCast_eq_zero_iff_dvd (hk : (p : k) = 0) (n : ℕ) : (n : k) = 0 ↔ p ∣ n := by
  let _ : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hk
  exact CharP.cast_eq_zero_iff k p n

omit hp in
lemma polyCartierK_smul_monomial (a : ℕ) (r : Fin d →₀ ℕ) (c : k)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierK k d p a (MvPolynomial.monomial r c • x) =
      MvPolynomial.expand p (MvPolynomial.monomial r c) • polyCartierK k d p a x := by
  have hlin : (polyCartierK k d p a).comp
      ((Algebra.lsmul k (Poly k d) _ (MvPolynomial.monomial r c)).restrictScalars k) =
      ((Algebra.lsmul k (Poly k d) _
        (MvPolynomial.expand p (MvPolynomial.monomial r c))).restrictScalars k).comp
        (polyCartierK k d p a) := by
    apply (polyFormBasis k d a).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.lsmul_coe,
      polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.expand_monomial]
    have hc1 : MvPolynomial.monomial (r + e) c = c • MvPolynomial.monomial (r + e) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hc2 : MvPolynomial.monomial (p • r) c =
        c • MvPolynomial.monomial (p • r) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc1, hc2, smul_assoc, smul_assoc, map_smul, ← polyFormBasis_apply,
      ← polyFormBasis_apply, polyCartierK_basis, polyCartierK_basis, polyFormBasis_apply,
      polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial, one_mul,
      smul_add, add_assoc]
  exact LinearMap.congr_fun hlin x

omit hp in
lemma polyCartierK_smul (a : ℕ) (f : Poly k d) (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierK k d p a (f • x) = MvPolynomial.expand p f • polyCartierK k d p a x := by
  induction f using MvPolynomial.induction_on' with
  | monomial r c => exact polyCartierK_smul_monomial k d p a r c x
  | add f g hf hg => simp only [add_smul, map_add, hf, hg]

lemma polyCartierProjK_smul_monomial (a : ℕ) (r : Fin d →₀ ℕ) (c : k)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierProjK k d p a (MvPolynomial.expand p (MvPolynomial.monomial r c) • x) =
      MvPolynomial.monomial r c • polyCartierProjK k d p a x := by
  have hlin : (polyCartierProjK k d p a).comp
      ((Algebra.lsmul k (Poly k d) _
        (MvPolynomial.expand p (MvPolynomial.monomial r c))).restrictScalars k) =
      ((Algebra.lsmul k (Poly k d) _ (MvPolynomial.monomial r c)).restrictScalars k).comp
        (polyCartierProjK k d p a) := by
    apply (polyFormBasis k d a).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.lsmul_coe,
      MvPolynomial.expand_monomial, polyFormBasis_apply, smul_smul,
      MvPolynomial.monomial_mul_monomial, mul_one]
    have hc1 : MvPolynomial.monomial (p • r + e) c =
        c • MvPolynomial.monomial (p • r + e) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hc2 : MvPolynomial.monomial r c = c • MvPolynomial.monomial r (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc1, hc2, smul_assoc, smul_assoc, map_smul, ← polyFormBasis_apply,
      ← polyFormBasis_apply, polyCartierProjK]
    simp only [Module.Basis.constr_basis, firstNonDiv_shift]
    cases hnd : firstNonDiv p (formWeight e s) with
    | some i₀ => simp
    | none =>
      simp only [polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 3
      congr 1
      ext i
      simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_add, Pi.add_apply,
        formWeight_shift]
      have hp0 : 0 < p := hp.out.pos
      have hdvd : p ∣ formWeight e s i := firstNonDiv_eq_none hnd i
      rw [Nat.mul_add_div hp0]
      by_cases hi : i ∈ s.1
      · simp only [hi, ↓reduceIte]
        have hpos : 1 ≤ formWeight e s i / p := by
          have hwpos : 1 ≤ formWeight e s i := by simp [formWeight, hi]
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Nat.mul_div_cancel_left _ hp0]
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp at hq; omega
          · exact hqpos
        omega
      · simp [hi]
  exact LinearMap.congr_fun hlin x

lemma polyCartierProjK_smul (a : ℕ) (f : Poly k d) (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierProjK k d p a (MvPolynomial.expand p f • x) =
      f • polyCartierProjK k d p a x := by
  induction f using MvPolynomial.induction_on' with
  | monomial r c => exact polyCartierProjK_smul_monomial k d p a r c x
  | add f g hf hg => simp only [map_add, add_smul, hf, hg]

lemma polyContr_smul_monomial (i : Fin d) (a : ℕ) (r : Fin d →₀ ℕ) (c : k)
    (x : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
    polyContr k d i a (MvPolynomial.monomial r c • x) =
      MvPolynomial.monomial r c • polyContr k d i a x := by
  have hlin : (polyContr k d i a).comp
      ((Algebra.lsmul k (Poly k d) _ (MvPolynomial.monomial r c)).restrictScalars k) =
      ((Algebra.lsmul k (Poly k d) _ (MvPolynomial.monomial r c)).restrictScalars k).comp
        (polyContr k d i a) := by
    apply (polyFormBasis k d (a + 1)).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.lsmul_coe,
      polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one]
    have hc1 : MvPolynomial.monomial (r + e) c = c • MvPolynomial.monomial (r + e) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hc2 : MvPolynomial.monomial r c = c • MvPolynomial.monomial r (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc1, hc2, smul_assoc, smul_assoc, map_smul, ← polyFormBasis_apply,
      ← polyFormBasis_apply]
    by_cases hi : i ∈ s.1
    · rw [polyContr_basis_of_mem k d i a _ s hi, polyContr_basis_of_mem k d i a _ s hi]
      rw [smul_comm (MvPolynomial.monomial r (1 : k)) (insertSignZ i (s.1.erase i) : k),
        smul_comm c (insertSignZ i (s.1.erase i) : k)]
      simp only [polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial, one_mul,
        add_assoc, mul_comm]
    · rw [polyContr_basis_of_notMem k d i a _ s hi, polyContr_basis_of_notMem k d i a _ s hi,
        smul_zero, smul_zero, smul_zero]
  exact LinearMap.congr_fun hlin x

omit hp in
lemma polyCartierHomotopyK_smul_monomial (hk : (p : k) = 0) (a : ℕ) (r : Fin d →₀ ℕ) (c : k)
    (x : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
    polyCartierHomotopyK k d p a (MvPolynomial.expand p (MvPolynomial.monomial r c) • x) =
      MvPolynomial.expand p (MvPolynomial.monomial r c) • polyCartierHomotopyK k d p a x := by
  have hlin : (polyCartierHomotopyK k d p a).comp
      ((Algebra.lsmul k (Poly k d) _
        (MvPolynomial.expand p (MvPolynomial.monomial r c))).restrictScalars k) =
      ((Algebra.lsmul k (Poly k d) _
        (MvPolynomial.expand p (MvPolynomial.monomial r c))).restrictScalars k).comp
        (polyCartierHomotopyK k d p a) := by
    apply (polyFormBasis k d (a + 1)).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.lsmul_coe,
      MvPolynomial.expand_monomial, polyFormBasis_apply, smul_smul,
      MvPolynomial.monomial_mul_monomial, mul_one]
    have hc1 : MvPolynomial.monomial (p • r + e) c =
        c • MvPolynomial.monomial (p • r + e) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hc2 : MvPolynomial.monomial (p • r) c =
        c • MvPolynomial.monomial (p • r) (1 : k) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc1, hc2, smul_assoc, smul_assoc, map_smul, ← polyFormBasis_apply,
      ← polyFormBasis_apply, polyCartierHomotopyK]
    simp only [Module.Basis.constr_basis, firstNonDiv_shift]
    cases hnd : firstNonDiv p (formWeight e s) with
    | none => simp
    | some i₀ =>
      dsimp only
      have hw : (formWeight (p • r + e) s i₀ : k) = (formWeight e s i₀ : k) := by
        rw [formWeight_shift, Nat.cast_add, Nat.cast_mul, hk, zero_mul, zero_add]
      rw [hw]
      have hbas : polyFormBasis k d (a + 1) (p • r + e, s) =
          MvPolynomial.monomial (p • r) (1 : k) • polyFormBasis k d (a + 1) (e, s) := by
        simp [polyFormBasis_apply, smul_smul, MvPolynomial.monomial_mul_monomial]
      rw [hbas, polyContr_smul_monomial,
        smul_comm (MvPolynomial.monomial (p • r) (1 : k)) ((formWeight e s i₀ : k)⁻¹)]
  exact LinearMap.congr_fun hlin x

omit hp in
lemma polyCartierHomotopyK_smul (hk : (p : k) = 0) (a : ℕ) (f : Poly k d)
    (x : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
    polyCartierHomotopyK k d p a (MvPolynomial.expand p f • x) =
      MvPolynomial.expand p f • polyCartierHomotopyK k d p a x := by
  induction f using MvPolynomial.induction_on' with
  | monomial r c => exact polyCartierHomotopyK_smul_monomial k d p hk a r c x
  | add f g hf hg => simp only [map_add, add_smul, hf, hg]

omit hp in
lemma D_expand_eq_zero (hk : (p : k) = 0) (f : Poly k d) :
    KaehlerDifferential.D k (Poly k d) (MvPolynomial.expand p f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.expand_X, Derivation.leibniz, hf, smul_zero, add_zero,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Poly k d),
      ← MvPolynomial.C_eq_natCast, hk, map_zero, zero_smul, smul_zero]

omit hp in
lemma deRhamDiff_poly_smul_expand (hk : (p : k) = 0) (a : ℕ) (f : Poly k d)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    deRhamDiff k (Poly k d) a (MvPolynomial.expand p f • x) =
      MvPolynomial.expand p f • deRhamDiff k (Poly k d) a x :=
  deRhamDiff_smul_of_D_eq_zero k (Poly k d) a (D_expand_eq_zero k d p hk f) x

lemma finset_sum_single_apply (s : Finset (Fin d)) (i : Fin d) :
    (∑ j ∈ s, (Finsupp.single j (1 : ℕ) : Fin d →₀ ℕ)) i =
      if i ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Finsupp.single_eq_of_ne hij, hij]

lemma polyCartierProjK_comp_polyCartierK (a : ℕ) (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierProjK k d p a (polyCartierK k d p a x) = x := by
  have hlin : (polyCartierProjK k d p a).comp (polyCartierK k d p a) = LinearMap.id := by
    apply (polyFormBasis k d a).ext
    rintro ⟨q, s⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, polyCartierK_basis, polyCartierProjK,
      Module.Basis.constr_basis]
    let e' : Fin d →₀ ℕ := p • q + (p - 1) • ∑ i ∈ s.1, Finsupp.single i 1
    have hw : ∀ i : Fin d, formWeight e' s i = p * (q i + if i ∈ s.1 then 1 else 0) := by
      intro i
      have hp1 : 1 ≤ p := hp.out.one_le
      have hsum : (∑ j ∈ s.1, (Finsupp.single j (1 : ℕ) : Fin d →₀ ℕ)) i =
          if i ∈ s.1 then 1 else 0 := finset_sum_single_apply d s.1 i
      simp only [formWeight, e', Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hsum]
      by_cases hi : i ∈ s.1
      · simp only [hi, ↓reduceIte, mul_one, mul_add]
        omega
      · simp [hi]
    have hnd : firstNonDiv p (formWeight e' s) = none := by
      unfold firstNonDiv
      rw [List.find?_eq_none]
      intro i _
      simp [hw i]
    rw [hnd]
    dsimp only
    congr 1
    refine Prod.ext ?_ rfl
    ext i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    change formWeight e' s i / p - (if i ∈ s.1 then 1 else 0) = q i
    rw [hw i, Nat.mul_div_cancel_left _ hp.out.pos]
    omega
  exact LinearMap.congr_fun hlin x

omit hp in
lemma deRhamDiff_comp_polyCartierK (hk : (p : k) = 0) (a : ℕ)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    deRhamDiff k (Poly k d) a (polyCartierK k d p a x) = 0 := by
  have hlin : (deRhamDiff k (Poly k d) a).comp (polyCartierK k d p a) = 0 := by
    apply (polyFormBasis k d a).ext
    rintro ⟨q, s⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, polyCartierK_basis,
      deRhamDiff_polyFormBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ s.1
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      have hsum : (∑ j ∈ s.1, (Finsupp.single j (1 : ℕ) : Fin d →₀ ℕ)) i = 0 := by
        simp [finset_sum_single_apply, hi]
      have hval : (p • q + (p - 1) •
          ∑ j ∈ s.1, (Finsupp.single j (1 : ℕ) : Fin d →₀ ℕ)) i = p * q i := by
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hsum, mul_zero, add_zero]
      rw [hval, Nat.cast_mul, hk, zero_mul, zero_mul, zero_smul]
  exact LinearMap.congr_fun hlin x

lemma formWeight_deRham_term {a : ℕ} {e : Fin d →₀ ℕ} {s : Set.powersetCard (Fin d) a}
    {i : Fin d} (hi : i ∉ s.1) (hei : e i ≠ 0) :
    formWeight (e - Finsupp.single i 1)
      (⟨insert i s.1, Set.powersetCard.mem_iff.mpr
        (by rw [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq s])⟩ :
        Set.powersetCard (Fin d) (a + 1)) =
      formWeight e s := by
  funext j
  simp only [formWeight, Finsupp.coe_tsub, Pi.sub_apply]
  by_cases hji : j = i
  · subst hji; simp [hi]; omega
  · simp [Finsupp.single_eq_of_ne hji, hji]

lemma polyCartierProjK_comp_deRhamDiff (hk : (p : k) = 0) (a : ℕ)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierProjK k d p (a + 1) (deRhamDiff k (Poly k d) a x) = 0 := by
  have hlin : (polyCartierProjK k d p (a + 1)).comp (deRhamDiff k (Poly k d) a) = 0 := by
    apply (polyFormBasis k d a).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, deRhamDiff_polyFormBasis, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ s.1
    · rw [dite_eq_left hi, map_zero]
    · rw [dite_eq_right hi, map_smul]
      by_cases hei : e i = 0
      · simp [hei]
      · rw [polyCartierProjK, Module.Basis.constr_basis, formWeight_deRham_term d hi hei]
        cases hnd : firstNonDiv p (formWeight e s) with
        | some i₀ => simp
        | none =>
          have hdvd : p ∣ e i := by
            have := firstNonDiv_eq_none hnd i
            simpa [formWeight, hi] using this
          have h0 : (e i : k) = 0 := (natCast_eq_zero_iff_dvd k p hk (e i)).mpr hdvd
          simp [h0]
  exact LinearMap.congr_fun hlin x

lemma polyCartier_homotopy_zero (hk : (p : k) = 0) (x : ⋀[Poly k d]^0 Ω[Poly k d⁄k]) :
    polyCartierK k d p 0 (polyCartierProjK k d p 0 x) +
      polyCartierHomotopyK k d p 0 (deRhamDiff k (Poly k d) 0 x) = x := by
  have hlin : (polyCartierK k d p 0).comp (polyCartierProjK k d p 0) +
      (polyCartierHomotopyK k d p 0).comp (deRhamDiff k (Poly k d) 0) = LinearMap.id := by
    apply (polyFormBasis k d 0).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    cases hnd : firstNonDiv p (formWeight e s) with
    | none =>
      have hd0 : deRhamDiff k (Poly k d) 0 (polyFormBasis k d 0 (e, s)) = 0 := by
        rw [deRhamDiff_polyFormBasis]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ s.1
        · rw [dite_eq_left hi]
        · rw [dite_eq_right hi]
          have hdvd : p ∣ e i := by simpa [formWeight, hi] using firstNonDiv_eq_none hnd i
          rw [(natCast_eq_zero_iff_dvd k p hk (e i)).mpr hdvd, zero_mul, zero_smul]
      rw [hd0, map_zero, add_zero, polyCartierProjK, Module.Basis.constr_basis, hnd,
        polyCartierK_basis]
      congr 1
      refine Prod.ext ?_ rfl
      ext i
      have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq s)
      have hdvd : p ∣ e i := by simpa [formWeight, hs0] using firstNonDiv_eq_none hnd i
      simp [hs0, formWeight, Nat.mul_div_cancel' hdvd]
    | some i₀ =>
      have hproj : polyCartierProjK k d p 0 (polyFormBasis k d 0 (e, s)) = 0 := by
        rw [polyCartierProjK, Module.Basis.constr_basis, hnd]
      rw [hproj, map_zero, zero_add]
      have hH : polyCartierHomotopyK k d p 0 (deRhamDiff k (Poly k d) 0
          (polyFormBasis k d 0 (e, s))) =
          (formWeight e s i₀ : k)⁻¹ •
            polyContr k d i₀ 0 (deRhamDiff k (Poly k d) 0 (polyFormBasis k d 0 (e, s))) := by
        rw [deRhamDiff_polyFormBasis, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ s.1
        · rw [dite_eq_left hi, map_zero, map_zero, smul_zero]
        · rw [dite_eq_right hi, map_smul, map_smul]
          by_cases hei : e i = 0
          · simp [hei]
          · rw [polyCartierHomotopyK, Module.Basis.constr_basis, formWeight_deRham_term d hi hei,
              hnd, smul_comm]
      rw [hH, cartan_zero, smul_smul]
      have hne : (formWeight e s i₀ : k) ≠ 0 :=
        mt (natCast_eq_zero_iff_dvd k p hk _).mp (firstNonDiv_eq_some hnd)
      rw [inv_mul_cancel₀ hne, one_smul]
  exact LinearMap.congr_fun hlin x

lemma polyCartier_homotopy_succ_of_none (hk : (p : k) = 0) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) (hnd : firstNonDiv p (formWeight e s) = none) :
    polyCartierK k d p (a + 1) (polyCartierProjK k d p (a + 1) (polyFormBasis k d (a + 1) (e, s))) +
      deRhamDiff k (Poly k d) a (polyCartierHomotopyK k d p a (polyFormBasis k d (a + 1) (e, s))) +
      polyCartierHomotopyK k d p (a + 1)
        (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      polyFormBasis k d (a + 1) (e, s) := by
  have hd0 : deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s)) = 0 := by
    rw [deRhamDiff_polyFormBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ s.1
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      have hdvd : p ∣ e i := by simpa [formWeight, hi] using firstNonDiv_eq_none hnd i
      rw [(natCast_eq_zero_iff_dvd k p hk (e i)).mpr hdvd, zero_mul, zero_smul]
  have hH0 : polyCartierHomotopyK k d p a (polyFormBasis k d (a + 1) (e, s)) = 0 := by
    rw [polyCartierHomotopyK, Module.Basis.constr_basis, hnd]
  rw [hd0, hH0, map_zero, map_zero, add_zero, add_zero, polyCartierProjK,
    Module.Basis.constr_basis, hnd, polyCartierK_basis]
  congr 1
  refine Prod.ext ?_ rfl
  ext i
  have hdvd : p ∣ formWeight e s i := firstNonDiv_eq_none hnd i
  have hsum : (∑ j ∈ s.1, (Finsupp.single j (1 : ℕ) : Fin d →₀ ℕ)) i =
      if i ∈ s.1 then 1 else 0 := finset_sum_single_apply d s.1 i
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_equivFunOnFinite_symm, hsum]
  by_cases hi : i ∈ s.1
  · simp only [hi, ↓reduceIte, mul_one]
    have hpos : 1 ≤ formWeight e s i / p := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.mul_div_cancel_left _ hp.out.pos]
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simp [formWeight, hi] at hq
      · exact hqpos
    have hmul : p * (formWeight e s i / p) = e i + 1 := by
      simpa [formWeight, hi] using Nat.mul_div_cancel' hdvd
    have hp1 : 1 ≤ p := hp.out.one_le
    have hsub : p * (formWeight e s i / p - 1) + p = p * (formWeight e s i / p) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right p hpos
    omega
  · simp only [hi, ↓reduceIte, mul_zero, add_zero]
    simpa [formWeight, hi] using Nat.mul_div_cancel' hdvd

lemma polyCartier_homotopy_succ_of_some (hk : (p : k) = 0) (a : ℕ) (e : Fin d →₀ ℕ)
    (s : Set.powersetCard (Fin d) (a + 1)) {i₀ : Fin d}
    (hnd : firstNonDiv p (formWeight e s) = some i₀) :
    polyCartierK k d p (a + 1) (polyCartierProjK k d p (a + 1) (polyFormBasis k d (a + 1) (e, s))) +
      deRhamDiff k (Poly k d) a (polyCartierHomotopyK k d p a (polyFormBasis k d (a + 1) (e, s))) +
      polyCartierHomotopyK k d p (a + 1)
        (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      polyFormBasis k d (a + 1) (e, s) := by
  have hproj : polyCartierProjK k d p (a + 1) (polyFormBasis k d (a + 1) (e, s)) = 0 := by
    rw [polyCartierProjK, Module.Basis.constr_basis, hnd]
  have hH1 : polyCartierHomotopyK k d p a (polyFormBasis k d (a + 1) (e, s)) =
      (formWeight e s i₀ : k)⁻¹ •
        polyContr k d i₀ a (polyFormBasis k d (a + 1) (e, s)) := by
    rw [polyCartierHomotopyK, Module.Basis.constr_basis, hnd]
  have hH2 : polyCartierHomotopyK k d p (a + 1)
      (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) =
      (formWeight e s i₀ : k)⁻¹ •
        polyContr k d i₀ (a + 1)
          (deRhamDiff k (Poly k d) (a + 1) (polyFormBasis k d (a + 1) (e, s))) := by
    rw [deRhamDiff_polyFormBasis, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s.1
    · rw [dite_eq_left hi, map_zero, map_zero, smul_zero]
    · rw [dite_eq_right hi, map_smul, map_smul]
      by_cases hei : e i = 0
      · simp [hei]
      · rw [polyCartierHomotopyK, Module.Basis.constr_basis, formWeight_deRham_term d hi hei,
          hnd, smul_comm]
  rw [hproj, map_zero, zero_add, hH1, map_smul, hH2, ← smul_add, cartan_succ, smul_smul]
  have hne : (formWeight e s i₀ : k) ≠ 0 :=
    mt (natCast_eq_zero_iff_dvd k p hk _).mp (firstNonDiv_eq_some hnd)
  rw [inv_mul_cancel₀ hne, one_smul]

lemma polyCartier_homotopy_succ (hk : (p : k) = 0) (a : ℕ)
    (x : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
    polyCartierK k d p (a + 1) (polyCartierProjK k d p (a + 1) x) +
      deRhamDiff k (Poly k d) a (polyCartierHomotopyK k d p a x) +
      polyCartierHomotopyK k d p (a + 1) (deRhamDiff k (Poly k d) (a + 1) x) = x := by
  have hlin : (polyCartierK k d p (a + 1)).comp (polyCartierProjK k d p (a + 1)) +
      (deRhamDiff k (Poly k d) a).comp (polyCartierHomotopyK k d p a) +
      (polyCartierHomotopyK k d p (a + 1)).comp (deRhamDiff k (Poly k d) (a + 1)) =
      LinearMap.id := by
    apply (polyFormBasis k d (a + 1)).ext
    rintro ⟨e, s⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    cases hnd : firstNonDiv p (formWeight e s) with
    | none => exact polyCartier_homotopy_succ_of_none k d p hk a e s hnd
    | some i₀ => exact polyCartier_homotopy_succ_of_some k d p hk a e s hnd
  exact LinearMap.congr_fun hlin x

/-- Transport of Kähler differentials along `toPolyTwist : Poly k d ≃ₐ[k] PolyTwist k d p`. -/
noncomputable def toPolyTwistOmega :
    Ω[Poly k d⁄k] →ₗ[k] Ω[PolyTwist k d p⁄k] := by
  let _ : Module (Poly k d) Ω[PolyTwist k d p⁄k] :=
    Module.compHom _ (toPolyTwist k d p).toRingHom
  let _ : IsScalarTower k (Poly k d) Ω[PolyTwist k d p⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c ω ↦ by
      change (toPolyTwist k d p (algebraMap k (Poly k d) c)) • ω = c • ω
      rw [(toPolyTwist k d p).commutes, algebraMap_smul]
  let d : Derivation k (Poly k d) Ω[PolyTwist k d p⁄k] :=
    { toFun := fun f ↦ KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p f)
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun f g ↦ by
        change KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p (f * g)) =
          toPolyTwist k d p f • KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p g) +
          toPolyTwist k d p g • KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p f)
        rw [map_mul, Derivation.leibniz] }
  exact d.liftKaehlerDifferential.restrictScalars k

/-- Inverse transport of Kähler differentials from `PolyTwist k d p` to `Poly k d`. -/
noncomputable def fromPolyTwistOmega :
    Ω[PolyTwist k d p⁄k] →ₗ[k] Ω[Poly k d⁄k] := by
  let _ : Module (PolyTwist k d p) Ω[Poly k d⁄k] :=
    Module.compHom _ (toPolyTwist k d p).symm.toRingHom
  let _ : IsScalarTower k (PolyTwist k d p) Ω[Poly k d⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c ω ↦ by
      change ((toPolyTwist k d p).symm (algebraMap k (PolyTwist k d p) c)) • ω = c • ω
      rw [(toPolyTwist k d p).symm.commutes, algebraMap_smul]
  let d : Derivation k (PolyTwist k d p) Ω[Poly k d⁄k] :=
    { toFun := fun f ↦ KaehlerDifferential.D k (Poly k d) ((toPolyTwist k d p).symm f)
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun f g ↦ by
        change KaehlerDifferential.D k (Poly k d) ((toPolyTwist k d p).symm (f * g)) =
          (toPolyTwist k d p).symm f •
            KaehlerDifferential.D k (Poly k d) ((toPolyTwist k d p).symm g) +
          (toPolyTwist k d p).symm g •
            KaehlerDifferential.D k (Poly k d) ((toPolyTwist k d p).symm f)
        rw [map_mul, Derivation.leibniz] }
  exact d.liftKaehlerDifferential.restrictScalars k

omit hp in
lemma toPolyTwistOmega_D (f : Poly k d) :
    toPolyTwistOmega k d p (KaehlerDifferential.D k (Poly k d) f) =
      KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p f) := by
  let _ : Module (Poly k d) Ω[PolyTwist k d p⁄k] :=
    Module.compHom _ (toPolyTwist k d p).toRingHom
  let _ : IsScalarTower k (Poly k d) Ω[PolyTwist k d p⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c ω ↦ by
      change (toPolyTwist k d p (algebraMap k (Poly k d) c)) • ω = c • ω
      rw [(toPolyTwist k d p).commutes, algebraMap_smul]
  exact Derivation.liftKaehlerDifferential_comp_D _ f

omit hp in
lemma fromPolyTwistOmega_D (f : PolyTwist k d p) :
    fromPolyTwistOmega k d p (KaehlerDifferential.D k (PolyTwist k d p) f) =
      KaehlerDifferential.D k (Poly k d) ((toPolyTwist k d p).symm f) := by
  let _ : Module (PolyTwist k d p) Ω[Poly k d⁄k] :=
    Module.compHom _ (toPolyTwist k d p).symm.toRingHom
  let _ : IsScalarTower k (PolyTwist k d p) Ω[Poly k d⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c ω ↦ by
      change ((toPolyTwist k d p).symm (algebraMap k (PolyTwist k d p) c)) • ω = c • ω
      rw [(toPolyTwist k d p).symm.commutes, algebraMap_smul]
  exact Derivation.liftKaehlerDifferential_comp_D _ f

omit hp in
lemma toPolyTwistOmega_smul (f : Poly k d) (ω : Ω[Poly k d⁄k]) :
    toPolyTwistOmega k d p (f • ω) = toPolyTwist k d p f • toPolyTwistOmega k d p ω := by
  let _ : Module (Poly k d) Ω[PolyTwist k d p⁄k] :=
    Module.compHom _ (toPolyTwist k d p).toRingHom
  let _ : IsScalarTower k (Poly k d) Ω[PolyTwist k d p⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c η ↦ by
      change (toPolyTwist k d p (algebraMap k (Poly k d) c)) • η = c • η
      rw [(toPolyTwist k d p).commutes, algebraMap_smul]
  exact map_smul (Derivation.liftKaehlerDifferential _) f ω

omit hp in
lemma fromPolyTwistOmega_smul (f : PolyTwist k d p) (ω : Ω[PolyTwist k d p⁄k]) :
    fromPolyTwistOmega k d p (f • ω) =
      (toPolyTwist k d p).symm f • fromPolyTwistOmega k d p ω := by
  let _ : Module (PolyTwist k d p) Ω[Poly k d⁄k] :=
    Module.compHom _ (toPolyTwist k d p).symm.toRingHom
  let _ : IsScalarTower k (PolyTwist k d p) Ω[Poly k d⁄k] :=
    IsScalarTower.of_algebraMap_smul fun c η ↦ by
      change ((toPolyTwist k d p).symm (algebraMap k (PolyTwist k d p) c)) • η = c • η
      rw [(toPolyTwist k d p).symm.commutes, algebraMap_smul]
  exact map_smul (Derivation.liftKaehlerDifferential _) f ω

omit hp in
lemma fromPolyTwistOmega_toPolyTwistOmega (ω : Ω[Poly k d⁄k]) :
    fromPolyTwistOmega k d p (toPolyTwistOmega k d p ω) = ω := by
  have hω : ω ∈ Submodule.span (Poly k d) (Set.range (KaehlerDifferential.D k (Poly k d))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [toPolyTwistOmega_D, fromPolyTwistOmega_D, AlgEquiv.symm_apply_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul f x _ hx =>
    rw [toPolyTwistOmega_smul, fromPolyTwistOmega_smul, AlgEquiv.symm_apply_apply, hx]

omit hp in
lemma toPolyTwistOmega_fromPolyTwistOmega (ω : Ω[PolyTwist k d p⁄k]) :
    toPolyTwistOmega k d p (fromPolyTwistOmega k d p ω) = ω := by
  have hω : ω ∈ Submodule.span (PolyTwist k d p)
      (Set.range (KaehlerDifferential.D k (PolyTwist k d p))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [fromPolyTwistOmega_D, toPolyTwistOmega_D, AlgEquiv.apply_symm_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul f x _ hx =>
    rw [fromPolyTwistOmega_smul, toPolyTwistOmega_smul, AlgEquiv.apply_symm_apply, hx]

/-- The canonical `PolyTwist k d p`-basis `{D (toPolyTwist (X j))}` of `Ω[PolyTwist k d p⁄k]`. -/
noncomputable def polyTwistKaehlerBasis :
    Module.Basis (Fin d) (PolyTwist k d p) Ω[PolyTwist k d p⁄k] :=
  Module.Basis.ofRepr
    { toFun := fun ω ↦
        ((KaehlerDifferential.mvPolynomialBasis k (Fin d)).repr
          (fromPolyTwistOmega k d p ω)).mapRange (toPolyTwist k d p) (map_zero _)
      map_add' := fun x y ↦ by
        ext j; simp [Finsupp.mapRange_apply, map_add]
      map_smul' := fun f x ↦ by
        ext j
        simp only [Finsupp.mapRange_apply, fromPolyTwistOmega_smul, map_smul, Finsupp.smul_apply,
          smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply, RingHom.id_apply]
      invFun := fun v ↦
        toPolyTwistOmega k d p
          ((KaehlerDifferential.mvPolynomialBasis k (Fin d)).repr.symm
            (v.mapRange (toPolyTwist k d p).symm (map_zero _)))
      left_inv := fun ω ↦ by
        dsimp only
        have h1 : (((KaehlerDifferential.mvPolynomialBasis k (Fin d)).repr
            (fromPolyTwistOmega k d p ω)).mapRange (toPolyTwist k d p) (map_zero _)).mapRange
            (toPolyTwist k d p).symm (map_zero _) =
            (KaehlerDifferential.mvPolynomialBasis k (Fin d)).repr
              (fromPolyTwistOmega k d p ω) := by
          ext j; simp
        rw [h1, LinearEquiv.symm_apply_apply, toPolyTwistOmega_fromPolyTwistOmega]
      right_inv := fun v ↦ by
        dsimp only
        ext j
        simp [fromPolyTwistOmega_toPolyTwistOmega] }

omit hp in
@[simp]
lemma polyTwistKaehlerBasis_apply (j : Fin d) :
    polyTwistKaehlerBasis k d p j =
      KaehlerDifferential.D k (PolyTwist k d p) (toPolyTwist k d p (MvPolynomial.X j)) := by
  change toPolyTwistOmega k d p ((KaehlerDifferential.mvPolynomialBasis k (Fin d)).repr.symm
    ((Finsupp.single j (1 : PolyTwist k d p)).mapRange (toPolyTwist k d p).symm (map_zero _))) = _
  rw [Finsupp.mapRange_single, map_one]
  change toPolyTwistOmega k d p (KaehlerDifferential.mvPolynomialBasis k (Fin d) j) = _
  rw [KaehlerDifferential.mvPolynomialBasis_apply, toPolyTwistOmega_D]

/-- The `PolyTwist k d p`-basis of `⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]`. -/
noncomputable def polyTwistExtBasis (a : ℕ) :
    Module.Basis (Set.powersetCard (Fin d) a) (PolyTwist k d p)
      (⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]) :=
  (polyTwistKaehlerBasis k d p).exteriorPower a

/-- Transport equivalence on `a`-forms from `Poly` to `PolyTwist`. -/
noncomputable def polyTwistFormEquiv (a : ℕ) :
    ⋀[Poly k d]^a Ω[Poly k d⁄k] ≃ₗ[k] ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k] where
  toFun x :=
    ∑ s : Set.powersetCard (Fin d) a,
      toPolyTwist k d p ((polyExtBasis k d a).repr x s) • polyTwistExtBasis k d p a s
  map_add' x y := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← algebraMap_smul (Poly k d) c x, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      (toPolyTwist k d p).commutes, ← algebraMap_smul (PolyTwist k d p) c, smul_smul]
  invFun y :=
    ∑ s : Set.powersetCard (Fin d) a,
      (toPolyTwist k d p).symm ((polyTwistExtBasis k d p a).repr y s) • polyExtBasis k d a s
  left_inv x := by
    have hcoeff : ∀ s : Set.powersetCard (Fin d) a,
        (polyTwistExtBasis k d p a).repr
          (∑ t : Set.powersetCard (Fin d) a,
            toPolyTwist k d p ((polyExtBasis k d a).repr x t) • polyTwistExtBasis k d p a t) s =
          toPolyTwist k d p ((polyExtBasis k d a).repr x s) := by
      intro s
      simp [map_sum, Finsupp.single_apply]
    simp_rw [hcoeff, AlgEquiv.symm_apply_apply]
    exact (polyExtBasis k d a).sum_repr x
  right_inv y := by
    have hcoeff : ∀ s : Set.powersetCard (Fin d) a,
        (polyExtBasis k d a).repr
          (∑ t : Set.powersetCard (Fin d) a,
            (toPolyTwist k d p).symm ((polyTwistExtBasis k d p a).repr y t) •
              polyExtBasis k d a t) s =
          (toPolyTwist k d p).symm ((polyTwistExtBasis k d p a).repr y s) := by
      intro s
      simp [map_sum, Finsupp.single_apply]
    simp_rw [hcoeff, AlgEquiv.apply_symm_apply]
    exact (polyTwistExtBasis k d p a).sum_repr y

omit hp in
lemma polyTwistFormEquiv_smul (a : ℕ) (f : Poly k d) (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyTwistFormEquiv k d p a (f • x) =
      toPolyTwist k d p f • polyTwistFormEquiv k d p a x := by
  simp only [polyTwistFormEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

omit hp in
lemma polyTwistFormEquiv_symm_smul (a : ℕ) (f : PolyTwist k d p)
    (y : ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]) :
    (polyTwistFormEquiv k d p a).symm (f • y) =
      (toPolyTwist k d p).symm f • (polyTwistFormEquiv k d p a).symm y := by
  simp only [polyTwistFormEquiv, LinearEquiv.coe_symm_mk, map_smul, Finsupp.smul_apply,
    smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

omit hp in
@[simp]
lemma polyTwistFormEquiv_symm_extBasis (a : ℕ) (s : Set.powersetCard (Fin d) a) :
    (polyTwistFormEquiv k d p a).symm (polyTwistExtBasis k d p a s) = polyExtBasis k d a s := by
  apply (polyTwistFormEquiv k d p a).injective
  rw [LinearEquiv.apply_symm_apply]
  simp [polyTwistFormEquiv, Finsupp.single_apply]

omit hp in
theorem polyTwistExtBasis_apply (a : ℕ) (s : Set.powersetCard (Fin d) a) :
    polyTwistExtBasis k d p a s = (polyTwistKaehlerBasis k d p).exteriorPower a s := by
  unfold polyTwistExtBasis; rfl

end PolyCartier

/-- `PolyTwist k d p` acts on `MvPolynomial (Fin d) k` via `MvPolynomial.expand p`. -/
noncomputable instance instAlgebraPolyTwistMvPoly (k : Type u) [CommRing k] (d p : ℕ) :
    Algebra (PolyTwist k d p) (MvPolynomial (Fin d) k) :=
  ((MvPolynomial.expand p).comp (toPolyTwist k d p).symm.toAlgHom).toRingHom.toAlgebra

instance instIsScalarTowerPolyTwist (k : Type u) [CommRing k] (d p : ℕ) :
    IsScalarTower k (PolyTwist k d p) (MvPolynomial (Fin d) k) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change MvPolynomial.C c = MvPolynomial.expand p (MvPolynomial.C c)
    rw [MvPolynomial.expand_C]

lemma algebraMap_polyTwist_apply (k : Type u) [CommRing k] (d p : ℕ) (f : PolyTwist k d p) :
    algebraMap (PolyTwist k d p) (MvPolynomial (Fin d) k) f =
      MvPolynomial.expand p ((toPolyTwist k d p).symm f) := rfl

section PolyCartierTwist

variable (k : Type u) [Field k] (d p : ℕ) [hp : Fact p.Prime]

/-- `PolyTwist k d p`-module structure on `⋀[P]^a Ω[P⁄k]` via `expand p`. -/
noncomputable instance instModulePolyTwistForm (a : ℕ) :
    Module (PolyTwist k d p) (⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
  Module.compHom _ (algebraMap (PolyTwist k d p) (Poly k d))

instance instIsScalarTowerPolyTwistForm (a : ℕ) :
    IsScalarTower (PolyTwist k d p) (Poly k d) (⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

instance instIsScalarTowerKPolyTwistForm (a : ℕ) :
    IsScalarTower k (PolyTwist k d p) (⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change MvPolynomial.expand p (MvPolynomial.C c : Poly k d) • x = c • x
    rw [MvPolynomial.expand_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]

/-- `PolyTwist`-linear polynomial inverse Cartier map. -/
noncomputable def polyCartier (a : ℕ) :
    ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k] →ₗ[PolyTwist k d p]
      ⋀[Poly k d]^a Ω[Poly k d⁄k] where
  toFun y := polyCartierK k d p a ((polyTwistFormEquiv k d p a).symm y)
  map_add' x y := by rw [map_add, map_add]
  map_smul' f y := by
    rw [polyTwistFormEquiv_symm_smul, polyCartierK_smul]
    rfl

/-- `PolyTwist`-linear polynomial Cartier projection. -/
noncomputable def polyCartierProj (a : ℕ) :
    ⋀[Poly k d]^a Ω[Poly k d⁄k] →ₗ[PolyTwist k d p]
      ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k] where
  toFun x := polyTwistFormEquiv k d p a (polyCartierProjK k d p a x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' f x := by
    change polyTwistFormEquiv k d p a
      (polyCartierProjK k d p a (MvPolynomial.expand p ((toPolyTwist k d p).symm f) • x)) = _
    rw [polyCartierProjK_smul, polyTwistFormEquiv_smul, AlgEquiv.apply_symm_apply]
    rfl

/-- `PolyTwist`-linear polynomial contracting homotopy. -/
noncomputable def polyCartierHomotopy (hk : (p : k) = 0) (a : ℕ) :
    ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k] →ₗ[PolyTwist k d p]
      ⋀[Poly k d]^a Ω[Poly k d⁄k] where
  toFun x := polyCartierHomotopyK k d p a x
  map_add' x y := map_add (polyCartierHomotopyK k d p a) x y
  map_smul' f x := polyCartierHomotopyK_smul k d p hk a ((toPolyTwist k d p).symm f) x

/-- `PolyTwist`-linear polynomial de Rham differential. -/
noncomputable def polyDeRhamDiff (hk : (p : k) = 0) (a : ℕ) :
    ⋀[Poly k d]^a Ω[Poly k d⁄k] →ₗ[PolyTwist k d p]
      ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k] where
  toFun x := deRhamDiff k (Poly k d) a x
  map_add' x y := map_add (deRhamDiff k (Poly k d) a) x y
  map_smul' f x := deRhamDiff_poly_smul_expand k d p hk a ((toPolyTwist k d p).symm f) x

lemma polyCartierProj_comp_polyCartier (a : ℕ)
    (y : ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]) :
    polyCartierProj k d p a (polyCartier k d p a y) = y := by
  change polyTwistFormEquiv k d p a
    (polyCartierProjK k d p a (polyCartierK k d p a ((polyTwistFormEquiv k d p a).symm y))) = y
  rw [polyCartierProjK_comp_polyCartierK, LinearEquiv.apply_symm_apply]

omit hp in
lemma polyDeRhamDiff_comp_polyCartier (hk : (p : k) = 0) (a : ℕ)
    (y : ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]) :
    polyDeRhamDiff k d p hk a (polyCartier k d p a y) = 0 :=
  deRhamDiff_comp_polyCartierK k d p hk a ((polyTwistFormEquiv k d p a).symm y)

lemma polyCartierProj_comp_polyDeRhamDiff (hk : (p : k) = 0) (a : ℕ)
    (x : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    polyCartierProj k d p (a + 1) (polyDeRhamDiff k d p hk a x) = 0 := by
  change polyTwistFormEquiv k d p (a + 1)
    (polyCartierProjK k d p (a + 1) (deRhamDiff k (Poly k d) a x)) = 0
  rw [polyCartierProjK_comp_deRhamDiff k d p hk a x, map_zero]

lemma polyCartier_homotopy_zero' (hk : (p : k) = 0) (x : ⋀[Poly k d]^0 Ω[Poly k d⁄k]) :
    polyCartier k d p 0 (polyCartierProj k d p 0 x) +
      polyCartierHomotopy k d p hk 0 (polyDeRhamDiff k d p hk 0 x) = x := by
  change polyCartierK k d p 0 ((polyTwistFormEquiv k d p 0).symm
    (polyTwistFormEquiv k d p 0 (polyCartierProjK k d p 0 x))) +
      polyCartierHomotopyK k d p 0 (deRhamDiff k (Poly k d) 0 x) = x
  rw [LinearEquiv.symm_apply_apply]
  exact polyCartier_homotopy_zero k d p hk x

lemma polyCartier_homotopy_succ' (hk : (p : k) = 0) (a : ℕ)
    (x : ⋀[Poly k d]^(a + 1) Ω[Poly k d⁄k]) :
    polyCartier k d p (a + 1) (polyCartierProj k d p (a + 1) x) +
      polyDeRhamDiff k d p hk a (polyCartierHomotopy k d p hk a x) +
      polyCartierHomotopy k d p hk (a + 1) (polyDeRhamDiff k d p hk (a + 1) x) = x := by
  change polyCartierK k d p (a + 1) ((polyTwistFormEquiv k d p (a + 1)).symm
    (polyTwistFormEquiv k d p (a + 1) (polyCartierProjK k d p (a + 1) x))) +
      deRhamDiff k (Poly k d) a (polyCartierHomotopyK k d p a x) +
      polyCartierHomotopyK k d p (a + 1) (deRhamDiff k (Poly k d) (a + 1) x) = x
  rw [LinearEquiv.symm_apply_apply]
  exact polyCartier_homotopy_succ k d p hk a x

omit hp in
lemma polyCartier_extBasis (a : ℕ) (s : Set.powersetCard (Fin d) a) :
    polyCartier k d p a (polyTwistExtBasis k d p a s) =
      exteriorPower.ιMulti (Poly k d) a (fun j ↦
        (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j) : Poly k d) ^ (p - 1) •
          KaehlerDifferential.D k (Poly k d)
            (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
  have h1 : polyExtBasis k d a s = polyFormBasis k d a (0, s) := by
    simp [polyFormBasis_apply]
  change polyCartierK k d p a ((polyTwistFormEquiv k d p a).symm (polyTwistExtBasis k d p a s)) = _
  rw [polyTwistFormEquiv_symm_extBasis, h1, polyCartierK_basis, polyFormBasis_apply, smul_zero,
    zero_add]
  have hprod : MvPolynomial.monomial ((p - 1) • ∑ i ∈ s.1, Finsupp.single i 1) (1 : k) =
      ∏ j : Fin a, (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j) : Poly k d) ^
        (p - 1) := by
    rw [Set.powersetCard.prod_comp_ofFinEmbEquiv_symm
      (f := fun i ↦ (MvPolynomial.X i : Poly k d) ^ (p - 1))]
    have hpow : ∀ i : Fin d, (MvPolynomial.X i : Poly k d) ^ (p - 1) =
        MvPolynomial.monomial ((p - 1) • Finsupp.single i 1) (1 : k) := by
      intro i
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
    simp_rw [hpow]
    have hprod_mon : ∀ T : Finset (Fin d),
        ∏ i ∈ T, (MvPolynomial.monomial ((p - 1) • Finsupp.single i 1) (1 : k) : Poly k d) =
          MvPolynomial.monomial ((p - 1) • ∑ i ∈ T, Finsupp.single i 1) (1 : k) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert i T hi ih =>
        rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul_monomial, one_mul,
          Finset.sum_insert hi, smul_add]
    exact (hprod_mon s.1).symm
  rw [hprod, polyExtBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  simpa [Function.comp_def] using
    ((exteriorPower.ιMulti (Poly k d) a).map_smul_univ
      (fun j ↦ (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j) : Poly k d) ^ (p - 1))
      (fun j ↦ KaehlerDifferential.D k (Poly k d)
        (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j)))).symm

end PolyCartierTwist

end AlgebraicGeometry.NoriConnectivityLefschetz
