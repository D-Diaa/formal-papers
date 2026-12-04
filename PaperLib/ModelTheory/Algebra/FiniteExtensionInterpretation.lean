/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.ArtinSchreier.GaloisTraceInterop.AdditiveHilbert90Classification
import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.FieldTheory.Separable.RootCriteria
import PaperLib.RingTheory.Henselian.Comparability
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Uniform Interpretation of Finite Field Extensions and Parameter Elimination for Valuations

This module implements Chatzidakis's uniform first-order $\mathcal{L}_{\mathrm{ring}}$
interpretation of simple algebraic extensions `AdjoinRoot (monicGenPoly a)` of fixed degree `n ≥ 1`
over a field `K`, together with:

1. A characteristic-independent closed $\mathcal{L}_{\mathrm{ring}}$-sentence
   `PaperLib.FirstOrder.Ring.hasDegreePGaloisExtSentence p` characterizing
   `ValuationSubring.HasDegreePGaloisExt F p` in every field `F`; and
2. The unconditional parameter-elimination theorem
   `PaperLib.ValuationSubring.isZeroDefinable_of_finiteExt_coarsening`, eliminating extension
   parameters directly via Hensel–Rychlík Artin–Schreier / Kummer lifting and weak approximation.

## Main definitions

- `PaperLib.FirstOrder.Ring.monicGenPoly`, `PaperLib.FirstOrder.Ring.tupleEquiv`.
- `PaperLib.FirstOrder.Ring.relFormula`,
  `PaperLib.FirstOrder.Ring.hasDegreePGaloisExtSentence`.

## Main results

- `PaperLib.FirstOrder.Ring.monic_monicGenPoly`, `PaperLib.FirstOrder.Ring.natDegree_monicGenPoly`,
  `PaperLib.FirstOrder.Ring.realize_relFormula`.
- `PaperLib.FirstOrder.Ring.realize_hasDegreePGaloisExtSentence_iff`.
- `PaperLib.ValuationSubring.isZeroDefinable_of_finiteExt_coarsening`.

## References

- Z. Chatzidakis, *Model theory of finite fields and pseudo-finite fields*, Ann. Pure Appl. Logic
  **88** (1997), no. 2–3, 95–108.
-/

public section

noncomputable section

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Polynomial

namespace PaperLib.FirstOrder.Ring

open _root_.FirstOrder.Ring

/-! ### 1. Monic Degree-`n` Generator Polynomials and Coordinate Bijection -/

/-- The monic polynomial `X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)` parametrized by `a`. -/
def monicGenPoly {R : Type*} [_root_.CommRing R] {n : ℕ} (a : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- The polynomial `∑ i : Fin n, C (x i) * X ^ (i : ℕ)` of degree `< n` representing `x`. -/
def tuplePoly {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (x i) * X ^ (i : ℕ)

lemma degree_tuplePoly_lt {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) :
    (tuplePoly x).degree < (n : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le (Finset.univ : Finset (Fin n)) _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < (n : WithBot ℕ) := WithBot.bot_lt_coe n
  refine (Finset.sup_lt_iff hbot).mpr fun i _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (x i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

/-- `monicGenPoly a` is monic for every `a : Fin n → R`. -/
theorem monic_monicGenPoly {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a : Fin n → R) : (monicGenPoly a).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · let _ := hsub
    rw [Subsingleton.elim (monicGenPoly a) (1 : R[X])]
    exact monic_one
  · refine (monic_X_pow n).add_of_left ?_
    rw [degree_X_pow]
    exact degree_tuplePoly_lt a

/-- Over any nontrivial commutative ring, `monicGenPoly a` has `natDegree = n`. -/
theorem natDegree_monicGenPoly {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : (monicGenPoly a).natDegree = n := by
  dsimp [monicGenPoly]
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_tuplePoly_lt a

private lemma degree_monicGenPoly {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) :
    (monicGenPoly a).degree = (n : WithBot ℕ) :=
  (degree_eq_natDegree (monic_monicGenPoly a).ne_zero).trans
    (congrArg WithBot.some (natDegree_monicGenPoly a))

@[simp]
lemma map_monicGenPoly {R S : Type*} [_root_.CommRing R] [_root_.CommRing S] (f : R →+* S)
    {n : ℕ} (a : Fin n → R) :
    (monicGenPoly a).map f = monicGenPoly (f ∘ a) := by
  simp [monicGenPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum]

@[simp]
lemma map_tuplePoly {R S : Type*} [_root_.CommRing R] [_root_.CommRing S] (f : R →+* S)
    {n : ℕ} (x : Fin n → R) :
    (tuplePoly x).map f = tuplePoly (f ∘ x) := by
  simp [tuplePoly, Polynomial.map_sum, Polynomial.map_pow]

lemma coeff_tuplePoly {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) (j : ℕ) :
    (tuplePoly x).coeff j = if hj : j < n then x ⟨j, hj⟩ else 0 := by
  rw [tuplePoly, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    · intro b _ hb
      split_ifs with heq
      · exact False.elim (hb (Fin.ext heq.symm))
      · rfl
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with heq
    · exact False.elim (hj (heq ▸ b.isLt))
    · rfl

/-- Any monic polynomial of degree `m` equals `monicGenPoly` of its lower `m` coefficients. -/
lemma monicGenPoly_coeff_eq {R : Type*} [_root_.CommRing R] {m : ℕ} {g : R[X]}
    (hg : g.Monic) (hdeg : g.natDegree = m) :
    monicGenPoly (fun i : Fin m ↦ g.coeff (i : ℕ)) = g := by
  ext k
  change (X ^ m + tuplePoly (fun i : Fin m ↦ g.coeff (i : ℕ))).coeff k = g.coeff k
  rw [coeff_add, coeff_X_pow, coeff_tuplePoly]
  by_cases hkm : k = m
  · subst hkm
    have hnot : ¬ k < k := lt_irrefl k
    simp only [↓reduceIte, hnot, ↓reduceDIte, add_zero]
    rw [← hdeg, hg.coeff_natDegree]
  · by_cases hlt : k < m
    · simp only [hkm, ↓reduceIte, hlt, ↓reduceDIte, zero_add]
    · simp only [hkm, ↓reduceIte, hlt, ↓reduceDIte, zero_add]
      exact (coeff_eq_zero_of_natDegree_lt
        (hdeg ▸ lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkm))).symm

lemma tuplePoly_eq_of_degree_lt {R : Type*} [_root_.CommRing R] {n : ℕ} {p : R[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    tuplePoly (fun i : Fin n ↦ p.coeff (i : ℕ)) = p := by
  ext j
  rw [coeff_tuplePoly]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hp.trans_le (WithBot.coe_le_coe.mpr (not_lt.mp hj)))).symm

private lemma mk_modByMonic {R : Type*} [_root_.CommRing R] (g q : R[X]) :
    AdjoinRoot.mk g (q %ₘ g) = AdjoinRoot.mk g q := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div q g]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- Canonical `R`-linear coordinate bijection `(Fin n → R) ≃ₗ[R] AdjoinRoot (monicGenPoly a)` over
a nontrivial commutative ring `R`. -/
def tupleEquiv {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : (Fin n → R) ≃ₗ[R] AdjoinRoot (monicGenPoly a) where
  toFun x := AdjoinRoot.mk (monicGenPoly a) (tuplePoly x)
  map_add' x y := by
    have hp : tuplePoly (x + y) = tuplePoly x + tuplePoly y := by
      simp [tuplePoly, add_mul, Finset.sum_add_distrib]
    rw [hp, map_add]
  map_smul' r x := by
    have hp : tuplePoly (r • x) = C r * tuplePoly x := by
      simp [tuplePoly, Finset.mul_sum, mul_assoc]
    dsimp only [RingHom.id_apply]
    rw [hp, map_mul, Algebra.smul_def]
    rfl
  invFun z i := (AdjoinRoot.modByMonicHom (monic_monicGenPoly a) z).coeff (i : ℕ)
  left_inv x := by
    ext i
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk]
    have hmod : tuplePoly x %ₘ monicGenPoly a = tuplePoly x :=
      (modByMonic_eq_self_iff (monic_monicGenPoly a)).mpr
        ((degree_tuplePoly_lt x).trans_eq (degree_monicGenPoly a).symm)
    rw [hmod, coeff_tuplePoly]
    split_ifs with hi
    · rfl
    · exact False.elim (hi i.isLt)
  right_inv z := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk]
    have hdeg : (q %ₘ monicGenPoly a).degree < (n : WithBot ℕ) :=
      (degree_modByMonic_lt q (monic_monicGenPoly a)).trans_eq (degree_monicGenPoly a)
    rw [tuplePoly_eq_of_degree_lt hdeg, mk_modByMonic (monicGenPoly a)]

/-- Under `tupleEquiv a`, `(c, 0, ..., 0)` maps to `algebraMap R _ c`. -/
lemma tupleEquiv_const {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (a : Fin n → R) (c : R) :
    tupleEquiv a (fun i : Fin n ↦ if (i : ℕ) = 0 then c else 0) =
      algebraMap R (AdjoinRoot (monicGenPoly a)) c := by
  have hp : tuplePoly (fun i : Fin n ↦ if (i : ℕ) = 0 then c else 0) = C c := by
    ext j
    rw [coeff_tuplePoly, coeff_C]
    by_cases hj : j < n
    · by_cases hj0 : j = 0
      · subst hj0
        simp [hj]
      · simp [hj, hj0]
    · have hj0 : j ≠ 0 := fun h0 ↦ hj (h0 ▸ NeZero.pos n)
      simp [hj, hj0]
  dsimp [tupleEquiv]
  rw [hp]
  rfl

private lemma tupleEquiv_one {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    tupleEquiv a (fun i : Fin n ↦ if (i : ℕ) = 0 then 1 else 0) = 1 := by
  rw [tupleEquiv_const, map_one]

private lemma tupleEquiv_mul {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a x y : Fin n → R) :
    tupleEquiv a
        (fun i : Fin n ↦ ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).coeff (i : ℕ)) =
      tupleEquiv a x * tupleEquiv a y := by
  have hdeg : ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).degree < (n : WithBot ℕ) :=
    (degree_modByMonic_lt _ (monic_monicGenPoly a)).trans_eq (degree_monicGenPoly a)
  dsimp [tupleEquiv]
  rw [tuplePoly_eq_of_degree_lt hdeg, mk_modByMonic (monicGenPoly a), map_mul]

/-! ### 2. Term/Formula Helpers and Chatzidakis Relativizer -/

private def substTerm {L : Language} {α β : Type*} (s : α → L.Term β) : L.Term α → L.Term β
  | .var a => s a
  | .func f ts => .func f (fun i ↦ substTerm s (ts i))

private lemma realize_substTerm {L : Language} {M : Type*} [L.Structure M] {α β : Type*}
    (s : α → L.Term β) (v : β → M) (t : L.Term α) :
    (substTerm s t).realize v = t.realize (fun a ↦ (s a).realize v) := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    dsimp only [substTerm, Term.realize]
    congr 1
    funext i
    exact ih i

private lemma fin_snoc_append {α : Type*} {n m : ℕ} (xs : Fin n → α) (ys : Fin m → α) (a : α) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := by ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · have hcast : (Fin.castAdd m j₁).castSucc = Fin.castAdd (m + 1) j₁ := by ext; simp
      rw [Fin.append_left, hcast, Fin.append_left]
    · have hnat : (Fin.natAdd n j₂).castSucc = Fin.natAdd n j₂.castSucc := by ext; simp
      rw [Fin.append_right, hnat, Fin.append_right, Fin.snoc_castSucc]

private def substBoundedFormula {α γ : Type*} {m : ℕ}
    (s : α → Language.ring.Term (γ ⊕ Fin m)) :
    ∀ {k : ℕ}, Language.ring.BoundedFormula α k → Language.ring.BoundedFormula γ (m + k)
  | _, .falsum => .falsum
  | k, .equal t₁ t₂ =>
    let liftVar : α ⊕ Fin k → Language.ring.Term (γ ⊕ Fin (m + k)) :=
      Sum.elim (fun a ↦ (s a).relabel (Sum.map id (Fin.castAdd k)))
        (fun j ↦ .var (Sum.inr (Fin.natAdd m j)))
    BoundedFormula.equal (substTerm liftVar t₁) (substTerm liftVar t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => (substBoundedFormula s φ₁) ⟹ (substBoundedFormula s φ₂)
  | _, .all φ => (substBoundedFormula s φ).all

private lemma realize_substBoundedFormula {R : Type*} [_root_.CommRing R] {α γ : Type*} {m : ℕ}
    (s : α → Language.ring.Term (γ ⊕ Fin m)) :
    ∀ {k : ℕ} (φ : Language.ring.BoundedFormula α k) (v : γ → R) (xs : Fin m → R) (ys : Fin k → R),
      @BoundedFormula.Realize _ R (compatibleRingOfRing R).toStructure _ _
          (substBoundedFormula s φ) v (Fin.append xs ys) ↔
        @BoundedFormula.Realize _ R (compatibleRingOfRing R).toStructure _ _
          φ (fun a ↦ @Term.realize _ R (compatibleRingOfRing R).toStructure _
            (Sum.elim v xs) (s a)) ys
  | _, .falsum, _, _, _ => Iff.rfl
  | k, .equal t₁ t₂, v, xs, ys => by
    let _ := compatibleRingOfRing R
    dsimp only [substBoundedFormula, BoundedFormula.Realize]
    have hfun : (fun z : α ⊕ Fin k ↦
        (Sum.elim (fun a ↦ (s a).relabel (Sum.map id (Fin.castAdd k)))
          (fun j ↦ Term.var (Sum.inr (Fin.natAdd m j))) z).realize
          (Sum.elim v (Fin.append xs ys))) =
        Sum.elim (fun a ↦ (s a).realize (Sum.elim v xs)) ys := by
      ext z
      cases z with
      | inl a =>
        simp only [Sum.elim_inl, Term.realize_relabel]
        congr 1
        ext w
        cases w with
        | inl c => rfl
        | inr j => simp [Fin.append_left]
      | inr j => simp [Fin.append_right]
    rw [realize_substTerm, realize_substTerm, hfun]
  | _, .rel r _, _, _, _ => Empty.elim r
  | _, .imp φ₁ φ₂, v, xs, ys => by
    let _ := compatibleRingOfRing R
    simp only [substBoundedFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_substBoundedFormula s φ₁ v xs ys)
      (realize_substBoundedFormula s φ₂ v xs ys)
  | k, .all φ, v, xs, ys => by
    let _ := compatibleRingOfRing R
    simp only [substBoundedFormula, BoundedFormula.realize_all]
    refine forall_congr' fun r ↦ ?_
    rw [fin_snoc_append]
    exact realize_substBoundedFormula s φ v xs (Fin.snoc ys r)

private lemma fin_append_zero {α : Type*} {m : ℕ} (xs : Fin m → α) (ys : Fin 0 → α) :
    Fin.append xs ys = xs := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ j.elim0) i
  rw [Fin.append_left]
  rfl

private lemma realize_substFormula {R : Type*} [_root_.CommRing R] {α γ : Type*} {m : ℕ}
    (s : α → Language.ring.Term (γ ⊕ Fin m)) (φ : Language.ring.Formula α)
    (v : γ → R) (xs : Fin m → R) :
    @BoundedFormula.Realize _ R (compatibleRingOfRing R).toStructure _ _
        (substBoundedFormula s φ) v xs ↔
      @Formula.Realize _ R (compatibleRingOfRing R).toStructure _
        φ (fun a ↦ @Term.realize _ R (compatibleRingOfRing R).toStructure _
          (Sum.elim v xs) (s a)) := by
  let _ := compatibleRingOfRing R
  have h := realize_substBoundedFormula s φ v xs Fin.elim0
  rw [fin_append_zero] at h
  exact h.trans (Formula.boundedFormula_realize_eq_realize φ _ _)

private def allsLast {L : Language} {α : Type*} :
    ∀ {k m : ℕ}, L.BoundedFormula α (m + k) → L.BoundedFormula α m
  | 0, _, φ => φ
  | _ + 1, _, φ => allsLast φ.all

private lemma realize_allsLast {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {k m : ℕ} (φ : L.BoundedFormula α (m + k)) (v : α → M) (xs : Fin m → M),
      (allsLast φ).Realize v xs ↔ ∀ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, m, φ, v, xs => by
    dsimp only [allsLast]
    constructor
    · intro h ys
      rwa [fin_append_zero]
    · intro h
      have h0 := h Fin.elim0
      rwa [fin_append_zero] at h0
  | k + 1, m, φ, v, xs => by
    dsimp only [allsLast]
    rw [realize_allsLast φ.all v xs]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h ys
      have hys : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) := (Fin.snoc_init_self ys).symm
      rw [hys, ← fin_snoc_append]
      exact h (Fin.init ys) (ys (Fin.last k))
    · intro h ys y
      rw [fin_snoc_append]
      exact h (Fin.snoc ys y)

private def mulCoordTerm (n : ℕ) (i : Fin n) :
    Language.ring.Term (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  let U := FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))
  let aVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inl k)
  let xVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inr (Sum.inl k))
  let yVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inr (Sum.inr k))
  termOfFreeCommRing (((tuplePoly xVar * tuplePoly yVar) %ₘ monicGenPoly aVar).coeff (i : ℕ))

private lemma realize_mulCoordTerm {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a x y : Fin n → R) (i : Fin n) :
    @Term.realize _ R (compatibleRingOfRing R).toStructure _
        (Sum.elim a (Sum.elim x y)) (mulCoordTerm n i) =
      ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).coeff (i : ℕ) := by
  let _ := compatibleRingOfRing R
  dsimp only [mulCoordTerm]
  rw [realize_termOfFreeCommRing]
  let φ : FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n)) →+* R :=
    FreeCommRing.lift (Sum.elim a (Sum.elim x y))
  change φ _ = _
  rw [← Polynomial.coeff_map,
    Polynomial.map_modByMonic φ (monic_monicGenPoly _),
    Polynomial.map_mul, map_tuplePoly, map_tuplePoly, map_monicGenPoly]
  have ha : (φ ∘ fun k ↦ FreeCommRing.of (Sum.inl k)) = a := by ext k; simp [φ]
  have hx : (φ ∘ fun k ↦ FreeCommRing.of (Sum.inr (Sum.inl k))) = x := by ext k; simp [φ]
  have hy : (φ ∘ fun k ↦ FreeCommRing.of (Sum.inr (Sum.inr k))) = y := by ext k; simp [φ]
  rw [ha, hx, hy]

private def varIdx (n : ℕ) : ∀ {m : ℕ}, Fin m → Fin n → Fin (n * m)
  | 0, j, _ => j.elim0
  | m + 1, j, i =>
    Fin.lastCases (Fin.natAdd (n * m) i) (fun j' ↦ Fin.castAdd n (varIdx n j' i)) j

private def packBound (n : ℕ) {K : Type*} : ∀ {m : ℕ}, (Fin m → Fin n → K) → (Fin (n * m) → K)
  | 0, _ => Fin.elim0
  | m + 1, xs => Fin.append (packBound n (Fin.init xs)) (xs (Fin.last m))

private lemma packBound_varIdx {K : Type*} (n : ℕ) :
    ∀ {m : ℕ} (xs : Fin m → Fin n → K) (j : Fin m) (i : Fin n),
      packBound n xs (varIdx n j i) = xs j i
  | 0, _, j, _ => j.elim0
  | m + 1, xs, j, i => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · dsimp [varIdx, packBound]
      rw [Fin.lastCases_last, Fin.append_right]
    · dsimp [varIdx, packBound]
      rw [Fin.lastCases_castSucc, Fin.append_left, packBound_varIdx]
      rfl

private lemma packBound_snoc {K : Type*} (n : ℕ) {m : ℕ} (xs : Fin m → Fin n → K)
    (y : Fin n → K) :
    packBound n (Fin.snoc xs y) = Fin.append (packBound n xs) y := by
  dsimp [packBound]
  rw [Fin.init_snoc, Fin.snoc_last]

/-- Coordinate translation of an $\mathcal{L}_{\mathrm{ring}}$-term over
`AdjoinRoot (monicGenPoly a)` into an `n`-tuple of $\mathcal{L}_{\mathrm{ring}}$-terms over `K`. -/
def relTerm (n : ℕ) {β : Type*} {m : ℕ} :
    Language.ring.Term (β ⊕ Fin m) →
      Fin n → Language.ring.Term ((Fin n ⊕ (β × Fin n)) ⊕ Fin (n * m))
  | .var (Sum.inl b) => fun i ↦ .var (Sum.inl (Sum.inr (b, i)))
  | .var (Sum.inr j) => fun i ↦ .var (Sum.inr (varIdx n j i))
  | .func .zero _ => fun _ ↦ 0
  | .func .one _ => fun i ↦ if (i : ℕ) = 0 then 1 else 0
  | .func .add ts => fun i ↦ relTerm n (ts 0) i + relTerm n (ts 1) i
  | .func .neg ts => fun i ↦ -relTerm n (ts 0) i
  | .func .mul ts => fun i ↦
    substTerm
      (Sum.elim (fun k ↦ .var (Sum.inl (Sum.inl k)))
        (Sum.elim (relTerm n (ts 0)) (relTerm n (ts 1))))
      (mulCoordTerm n i)

private lemma realize_relTerm {R : Type*} [_root_.CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    {β : Type*} {m : ℕ} (a : Fin n → R) (v : β → Fin n → R) (xs : Fin m → Fin n → R)
    (t : Language.ring.Term (β ⊕ Fin m)) :
    tupleEquiv a (fun i ↦ @Term.realize _ R (compatibleRingOfRing R).toStructure _
        (Sum.elim (Sum.elim a (fun p ↦ v p.1 p.2)) (packBound n xs)) (relTerm n t i)) =
      @Term.realize _ (AdjoinRoot (monicGenPoly a))
        (compatibleRingOfRing (AdjoinRoot (monicGenPoly a))).toStructure _
        (Sum.elim (fun b ↦ tupleEquiv a (v b)) (fun j ↦ tupleEquiv a (xs j))) t := by
  let _ := compatibleRingOfRing R
  let _ := compatibleRingOfRing (AdjoinRoot (monicGenPoly a))
  induction t with
  | var z =>
    cases z with
    | inl b => rfl
    | inr j =>
      dsimp only [relTerm, Term.realize, Sum.elim_inr]
      congr 1
      ext i
      exact packBound_varIdx n xs j i
  | func g ts ih =>
    conv_rhs => rw [Term.realize_func]
    cases g with
    | zero =>
      dsimp only [relTerm]
      have h0 : (fun _ : Fin n ↦
          (0 : Language.ring.Term _).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) = 0 := by
        ext i
        rw [realize_zero]
        rfl
      rw [h0, map_zero, CompatibleRing.funMap_zero]
    | one =>
      have h1 : (fun i : Fin n ↦
          (if (i : ℕ) = 0 then (1 : Language.ring.Term _) else 0).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) =
          (fun i : Fin n ↦ if (i : ℕ) = 0 then (1 : R) else 0) := by
        ext i
        split_ifs with hi
        · rw [realize_one]
        · rw [realize_zero]
      dsimp only [relTerm]
      rw [h1, tupleEquiv_one, CompatibleRing.funMap_one]
    | add =>
      dsimp only [relTerm]
      have hadd : (fun i : Fin n ↦
          (relTerm n (ts 0) i + relTerm n (ts 1) i).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) =
          (fun i ↦ (relTerm n (ts 0) i).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) +
          (fun i ↦ (relTerm n (ts 1) i).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) := by
        ext i
        rw [realize_add]
        rfl
      rw [hadd, map_add, ih 0, ih 1, CompatibleRing.funMap_add]
    | neg =>
      dsimp only [relTerm]
      have hneg : (fun i : Fin n ↦
          (-relTerm n (ts 0) i).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) =
          -(fun i ↦ (relTerm n (ts 0) i).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) := by
        ext i
        rw [realize_neg]
        rfl
      rw [hneg, map_neg, ih 0, CompatibleRing.funMap_neg]
    | mul =>
      dsimp only [relTerm]
      have hmul : (fun i : Fin n ↦
          (substTerm
            (Sum.elim (fun k ↦ Term.var (Sum.inl (Sum.inl k)))
              (Sum.elim (relTerm n (ts 0)) (relTerm n (ts 1))))
            (mulCoordTerm n i)).realize
            (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) =
          (fun i : Fin n ↦ ((tuplePoly (fun k ↦ (relTerm n (ts 0) k).realize
              (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) *
            tuplePoly (fun k ↦ (relTerm n (ts 1) k).realize
              (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs)))) %ₘ
            monicGenPoly a).coeff (i : ℕ)) := by
        ext i
        rw [realize_substTerm]
        have harg : (fun z : Fin n ⊕ (Fin n ⊕ Fin n) ↦
            (Sum.elim (fun k ↦ Term.var (Sum.inl (Sum.inl k)))
              (Sum.elim (relTerm n (ts 0)) (relTerm n (ts 1))) z).realize
              (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs))) =
            Sum.elim a (Sum.elim
              (fun k ↦ (relTerm n (ts 0) k).realize
                (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs)))
              (fun k ↦ (relTerm n (ts 1) k).realize
                (Sum.elim (Sum.elim a (fun p : β × Fin n ↦ v p.1 p.2)) (packBound n xs)))) := by
          ext z
          rcases z with k | (k | k) <;> rfl
        rw [harg, realize_mulCoordTerm]
      rw [hmul, tupleEquiv_mul, ih 0, ih 1, CompatibleRing.funMap_mul]

/-- Chatzidakis relativization of an $\mathcal{L}_{\mathrm{ring}}$-bounded formula over
`AdjoinRoot (monicGenPoly a)` to an $\mathcal{L}_{\mathrm{ring}}$-bounded formula over `K`. -/
def relBoundedFormula (n : ℕ) {β : Type*} :
    ∀ {m : ℕ}, Language.ring.BoundedFormula β m →
      Language.ring.BoundedFormula (Fin n ⊕ (β × Fin n)) (n * m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.iInf fun i : Fin n ↦ (relTerm n t₁ i) =' (relTerm n t₂ i)
  | _, .rel r _ => Empty.elim r
  | _, .imp θ₁ θ₂ => (relBoundedFormula n θ₁) ⟹ (relBoundedFormula n θ₂)
  | _, .all θ => allsLast (relBoundedFormula n θ)

private lemma realize_relBoundedFormula {R : Type*} [_root_.CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] {β : Type*} (a : Fin n → R) (v : β → Fin n → R) :
    ∀ {m : ℕ} (θ : Language.ring.BoundedFormula β m) (xs : Fin m → Fin n → R),
      @BoundedFormula.Realize _ R (compatibleRingOfRing R).toStructure _ _
          (relBoundedFormula n θ) (Sum.elim a (fun p ↦ v p.1 p.2)) (packBound n xs) ↔
        @BoundedFormula.Realize _ (AdjoinRoot (monicGenPoly a))
          (compatibleRingOfRing (AdjoinRoot (monicGenPoly a))).toStructure _ _
          θ (fun b ↦ tupleEquiv a (v b)) (fun j ↦ tupleEquiv a (xs j))
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    let _ := compatibleRingOfRing R
    let _ := compatibleRingOfRing (AdjoinRoot (monicGenPoly a))
    simp only [relBoundedFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_bdEqual]
    rw [← funext_iff, ← (tupleEquiv a).injective.eq_iff, realize_relTerm, realize_relTerm]
    rfl
  | _, .rel r _, _ => Empty.elim r
  | _, .imp θ₁ θ₂, xs => by
    let _ := compatibleRingOfRing R
    let _ := compatibleRingOfRing (AdjoinRoot (monicGenPoly a))
    simp only [relBoundedFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_relBoundedFormula n a v θ₁ xs)
      (realize_relBoundedFormula n a v θ₂ xs)
  | m, .all θ, xs => by
    let _ := compatibleRingOfRing R
    let _ := compatibleRingOfRing (AdjoinRoot (monicGenPoly a))
    dsimp only [relBoundedFormula]
    rw [realize_allsLast, BoundedFormula.realize_all]
    constructor
    · intro h z
      let y : Fin n → R := (tupleEquiv a).symm z
      have hy : tupleEquiv a y = z := (tupleEquiv a).apply_symm_apply z
      have hsnoc : (fun j : Fin (m + 1) ↦
          tupleEquiv a (Fin.snoc (α := fun _ ↦ Fin n → R) xs y j)) =
          Fin.snoc (fun j ↦ tupleEquiv a (xs j)) z := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [hy]
      rw [← hsnoc, ← realize_relBoundedFormula n a v θ (Fin.snoc xs y), packBound_snoc]
      exact h y
    · intro h y
      rw [← packBound_snoc, realize_relBoundedFormula n a v θ (Fin.snoc xs y)]
      have hsnoc : (fun j : Fin (m + 1) ↦
          tupleEquiv a (Fin.snoc (α := fun _ ↦ Fin n → R) xs y j)) =
          Fin.snoc (fun j ↦ tupleEquiv a (xs j)) (tupleEquiv a y) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp
      rw [hsnoc]
      exact h (tupleEquiv a y)

/-- Uniform $\mathcal{L}_{\mathrm{ring}}$-relativization of a formula `θ : Language.ring.Formula β`
over `AdjoinRoot (monicGenPoly a)` to a formula over `K` in variables `Fin n ⊕ (β × Fin n)`. -/
def relFormula (n : ℕ) {β : Type*} (θ : Language.ring.Formula β) :
    Language.ring.Formula (Fin n ⊕ (β × Fin n)) :=
  relBoundedFormula n θ

/-- Semantic correctness of `relFormula`: `K` realizes `relFormula n θ` on `(a, v)` if and only if
`AdjoinRoot (monicGenPoly a)` realizes `θ` on `b ↦ tupleEquiv a (v b)`. -/
theorem realize_relFormula {R : Type*} [_root_.CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    {β : Type*} (θ : Language.ring.Formula β) (a : Fin n → R) (v : β → Fin n → R) :
    @Formula.Realize Language.ring R (compatibleRingOfRing R).toStructure _ (relFormula n θ)
        (Sum.elim a (fun p ↦ v p.1 p.2)) ↔
      @Formula.Realize Language.ring (AdjoinRoot (monicGenPoly a))
        (compatibleRingOfRing (AdjoinRoot (monicGenPoly a))).toStructure _ θ
        (fun b ↦ tupleEquiv a (v b)) := by
  let _ := compatibleRingOfRing R
  let _ := compatibleRingOfRing (AdjoinRoot (monicGenPoly a))
  have h := realize_relBoundedFormula n a v θ Fin.elim0
  exact (Formula.boundedFormula_realize_eq_realize (relFormula n θ) _ _).symm.trans
    (h.trans (Formula.boundedFormula_realize_eq_realize θ _ _))

/-! ### 3. Characteristic-Independent Sentence for `HasDegreePGaloisExt F p` -/

private def ringPowTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | k + 1 => ringPowTerm t k * t

private lemma realize_ringPowTerm {R : Type*} [_root_.CommRing R] {α : Type*}
    (t : Language.ring.Term α) (k : ℕ) (v : α → R) :
    @Term.realize _ R (compatibleRingOfRing R).toStructure _ v (ringPowTerm t k) =
      (@Term.realize _ R (compatibleRingOfRing R).toStructure _ v t) ^ k := by
  let _ := compatibleRingOfRing R
  induction k with
  | zero =>
    dsimp [ringPowTerm]
    rw [realize_one, pow_zero]
  | succ k ih =>
    dsimp [ringPowTerm]
    rw [realize_mul, ih, pow_succ]

private def ringFinSumTerm {α : Type*} :
    ∀ {m : ℕ}, (Fin m → Language.ring.Term α) → Language.ring.Term α
  | 0, _ => 0
  | m + 1, f => ringFinSumTerm (Fin.init f) + f (Fin.last m)

private lemma realize_ringFinSumTerm {R : Type*} [_root_.CommRing R] {α : Type*} :
    ∀ {m : ℕ} (f : Fin m → Language.ring.Term α) (v : α → R),
      @Term.realize _ R (compatibleRingOfRing R).toStructure _ v (ringFinSumTerm f) =
        ∑ i : Fin m, @Term.realize _ R (compatibleRingOfRing R).toStructure _ v (f i)
  | 0, _, _ => by
    let _ := compatibleRingOfRing R
    dsimp [ringFinSumTerm]
    rw [realize_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, f, v => by
    let _ := compatibleRingOfRing R
    dsimp only [ringFinSumTerm]
    rw [realize_add, Fin.sum_univ_castSucc, realize_ringFinSumTerm (Fin.init f) v]
    rfl

private lemma realize_relabel_empty {R : Type*} [_root_.CommRing R] {α : Type*}
    (σ : Language.ring.Sentence) (v : α → R) :
    @Formula.Realize _ R (compatibleRingOfRing R).toStructure _ (Formula.relabel Empty.elim σ) v ↔
      @Sentence.Realize _ R (compatibleRingOfRing R).toStructure σ := by
  let _ := compatibleRingOfRing R
  rw [Formula.realize_relabel, Sentence.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Closed $\mathcal{L}_{\mathrm{ring}}$-sentence satisfied by a commutative ring iff it is a
field. -/
def isFieldSentence : Language.ring.Sentence :=
  ∼((1 : Language.ring.Term (Empty ⊕ Fin 0)) =' 0) ⊓
    ∀' (∼((&0 : Language.ring.Term (Empty ⊕ Fin 1)) =' 0) ⟹
      ∃' (((&0 : Language.ring.Term (Empty ⊕ Fin 2)) * &1) =' 1))

lemma realize_isFieldSentence_iff {R : Type*} [_root_.CommRing R] :
    @Sentence.Realize Language.ring R (compatibleRingOfRing R).toStructure isFieldSentence ↔
      ((1 : R) ≠ 0 ∧ ∀ z : R, z ≠ 0 → ∃ w : R, z * w = 1) := by
  let _ := compatibleRingOfRing R
  simp only [isFieldSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_one,
    realize_zero, realize_mul]
  refine and_congr Iff.rfl (forall_congr' fun z ↦ ?_)
  have hz : (@Term.realize Language.ring R (compatibleRingOfRing R).toStructure _
      (Sum.elim (default : Empty → R) (Fin.snoc (default : Fin 0 → R) z))
      (&0 : Language.ring.Term _)) = z := by simp [Fin.snoc]
  rw [hz]
  refine imp_congr Iff.rfl (exists_congr fun w ↦ ?_)
  simp [Fin.snoc]

private def galoisFiberFormula (p : ℕ) : Language.ring.Formula (Fin p) :=
  let fieldF : Language.ring.Formula (Fin p) := Formula.relabel Empty.elim isFieldSentence
  let rootF : Language.ring.BoundedFormula (Fin p) p :=
    (BoundedFormula.iInf fun i : Fin p ↦
      (ringPowTerm (&i) p +
        ringFinSumTerm fun j : Fin p ↦
          (.var (Sum.inl j)) * ringPowTerm (&i) (j : ℕ)) =' 0) ⊓
    (BoundedFormula.iInf fun q : Fin p × Fin p ↦
      if q.1 = q.2 then ⊤ else ∼((&q.1) =' (&q.2)))
  fieldF ⊓ rootF.exs

/-- Characteristic-independent $\mathcal{L}_{\mathrm{ring}}$-sentence expressing
`ValuationSubring.HasDegreePGaloisExt F p` (`F` admits a degree-`p` Galois field extension). -/
def hasDegreePGaloisExtSentence (p : ℕ) : Language.ring.Sentence :=
  let s : Fin p ⊕ (Fin p × Fin p) → Language.ring.Term (Empty ⊕ Fin p) :=
    Sum.elim (fun i ↦ &i) (fun jk ↦ if (jk.2 : ℕ) = 0 then &jk.1 else 0)
  (substBoundedFormula s (relFormula p (galoisFiberFormula p))).exs

/-- In any field `F`, `hasDegreePGaloisExtSentence p` holds if and only if `F` admits a Galois
field extension of prime degree `p` (`ValuationSubring.HasDegreePGaloisExt F p`). -/
theorem realize_hasDegreePGaloisExtSentence_iff {F : Type u} [_root_.Field F]
    (p : ℕ) [Fact p.Prime] :
    @Sentence.Realize Language.ring F (compatibleRingOfRing F).toStructure
        (hasDegreePGaloisExtSentence p) ↔
      ValuationSubring.HasDegreePGaloisExt F p := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := compatibleRingOfRing F
  dsimp only [hasDegreePGaloisExtSentence]
  rw [Sentence.Realize, BoundedFormula.realize_exs]
  constructor
  · rintro ⟨e, he⟩
    have hdef : (default : Empty → F) = Empty.elim := Subsingleton.elim _ _
    rw [hdef, realize_substFormula] at he
    have hsub : (fun z : Fin p ⊕ (Fin p × Fin p) ↦
        (Sum.elim (fun i : Fin p ↦ (&i : Language.ring.Term (Empty ⊕ Fin p)))
          (fun jk : Fin p × Fin p ↦ if (jk.2 : ℕ) = 0 then &jk.1 else 0) z).realize
          (Sum.elim Empty.elim e)) =
        Sum.elim e (fun jk : Fin p × Fin p ↦ if (jk.2 : ℕ) = 0 then e jk.1 else 0) := by
      ext z
      rcases z with i | ⟨j, k⟩
      · simp
      · dsimp only [Sum.elim_inr]
        split_ifs with hk
        · simp
        · simp [realize_zero]
    rw [hsub, realize_relFormula p (galoisFiberFormula p) e
      (fun j k ↦ if (k : ℕ) = 0 then e j else 0)] at he
    let M : Type u := AdjoinRoot (monicGenPoly e)
    let _ := compatibleRingOfRing M
    have hconst : (fun j : Fin p ↦ tupleEquiv e (fun k : Fin p ↦ if (k : ℕ) = 0 then e j else 0)) =
        fun j : Fin p ↦ algebraMap F M (e j) := by
      ext j
      exact tupleEquiv_const e (e j)
    rw [hconst] at he
    dsimp only [galoisFiberFormula] at he
    rw [Formula.Realize, BoundedFormula.realize_inf] at he
    rcases he with ⟨hfield, hroots⟩
    have hfield' : (1 : M) ≠ 0 ∧ ∀ z : M, z ≠ 0 → ∃ w : M, z * w = 1 := by
      rw [← realize_isFieldSentence_iff (R := M), ← realize_relabel_empty isFieldSentence
        (fun j : Fin p ↦ algebraMap F M (e j))]
      exact hfield
    let _ : Nontrivial M := ⟨1, 0, hfield'.1⟩
    let fM : _root_.Field M := Field.ofIsUnitOrEqZero fun z ↦ by
      by_cases hz : z = 0
      · exact Or.inr hz
      · obtain ⟨w, hzw⟩ := hfield'.2 z hz
        exact Or.inl ⟨⟨z, w, hzw, mul_comm z w ▸ hzw⟩, rfl⟩
    let _ : _root_.Field M := fM
    have hAM := AdjoinRoot.isAdjoinRootMonic (monicGenPoly e) (monic_monicGenPoly e)
    let _ : FiniteDimensional F M := hAM.finite
    have hfinrank : Module.finrank F M = p :=
      hAM.finrank.trans (natDegree_monicGenPoly e)
    rw [Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_exs] at hroots
    obtain ⟨r, hr⟩ := hroots
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, BoundedFormula.realize_iInf] at hr
    rcases hr with ⟨hreq, hrinj⟩
    have hr_root : ∀ i : Fin p, r i ∈ (monicGenPoly e).rootSet M := fun i ↦ by
      rw [mem_rootSet_of_ne (monic_monicGenPoly e).ne_zero]
      change aeval (r i) (X ^ p + ∑ j : Fin p, C (e j) * X ^ (j : ℕ)) = 0
      simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
      have hi := hreq i
      simpa [M, BoundedFormula.realize_bdEqual, realize_add,
        realize_mul, realize_zero, realize_ringPowTerm,
        realize_ringFinSumTerm] using hi
    have hr_inj : Function.Injective r := by
      intro i j hij
      by_contra hne
      have hne_ij := hrinj (i, j)
      simp only [hne, ↓reduceIte, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual] at hne_ij
      exact hne_ij (by simpa using hij)
    let emb : Fin p ↪ (monicGenPoly e).rootSet M :=
      ⟨fun i ↦ ⟨r i, hr_root i⟩, fun i j h ↦ hr_inj (congrArg Subtype.val h)⟩
    have hcard_ge : p ≤ Fintype.card ((monicGenPoly e).rootSet M) := by
      simpa using Fintype.card_le_of_injective emb emb.injective
    have hcard_le : Fintype.card ((monicGenPoly e).rootSet M) ≤ p := by
      let sRoots : Finset M := ((monicGenPoly e).map (algebraMap F M)).roots.toFinset
      have hset : (monicGenPoly e).rootSet M = (sRoots : Set M) := Polynomial.rootSet_def _ _
      let eqvSet : (monicGenPoly e).rootSet M ≃ sRoots :=
        { toFun := fun x ↦ ⟨x.1, Eq.mp (congrArg (fun S : Set M ↦ x.1 ∈ S) hset) x.2⟩
          invFun := fun x ↦ ⟨x.1, Eq.mp (congrArg (fun S : Set M ↦ x.1 ∈ S) hset.symm) x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_s : Fintype.card ((monicGenPoly e).rootSet M) = sRoots.card :=
        (Fintype.card_congr eqvSet).trans (Fintype.card_coe sRoots)
      rw [hcard_s]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans
          (((monic_monicGenPoly e).natDegree_map (algebraMap F M)).trans
            (natDegree_monicGenPoly e)).le)
    have hcard_eq :
        Fintype.card ((monicGenPoly e).rootSet M) = (monicGenPoly e).natDegree :=
      (le_antisymm hcard_le hcard_ge).trans (natDegree_monicGenPoly e).symm
    obtain ⟨hSplits, hSep⟩ :=
      (Polynomial.card_rootSet_eq_natDegree_iff (monic_monicGenPoly e).ne_zero).mp hcard_eq
    have hRootMem : AdjoinRoot.root (monicGenPoly e) ∈ (monicGenPoly e).rootSet M :=
      (mem_rootSet_of_ne (monic_monicGenPoly e).ne_zero).mpr
        ((AdjoinRoot.aeval_eq (monicGenPoly e)).trans AdjoinRoot.mk_self)
    let _ : Polynomial.IsSplittingField F M (monicGenPoly e) :=
      { splits' := hSplits
        adjoin_rootSet' := eq_top_iff.mpr <|
          (AdjoinRoot.isAdjoinRoot (monicGenPoly e)).adjoin_root_eq_top ▸
            Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hRootMem) }
    let _ : IsGalois F M := IsGalois.of_separable_splitting_field hSep
    exact ⟨M, fM, inferInstance, inferInstance, inferInstance, hfinrank⟩
  · rintro ⟨L, _, _, _, _, hfin⟩
    let _ : Algebra.IsSeparable F L := IsGalois.to_isSeparable
    have hNorm : Normal F L := IsGalois.to_normal
    obtain ⟨θ, hPrim⟩ := Field.exists_primitive_element F L
    have hInt : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
    let h : F[X] := minpoly F θ
    have hh_mon : h.Monic := minpoly.monic hInt
    have hh_deg : h.natDegree = p := by
      have hf := IntermediateField.adjoin.finrank hInt
      rw [hPrim] at hf
      exact hf.symm.trans (IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans hfin)
    let e : Fin p → F := fun j ↦ h.coeff (j : ℕ)
    have heq : monicGenPoly e = h := monicGenPoly_coeff_eq hh_mon hh_deg
    let hAM : IsAdjoinRootMonic L (monicGenPoly e) :=
      heq.symm ▸ IsAdjoinRootMonic.mkOfPrimitiveElement hInt hPrim
    let iso : AdjoinRoot (monicGenPoly e) ≃ₐ[F] L := hAM.toIsAdjoinRoot.adjoinRootAlgEquiv
    let M := AdjoinRoot (monicGenPoly e)
    let _ := compatibleRingOfRing M
    have hSplitsL : ((monicGenPoly e).map (algebraMap F L)).Splits :=
      heq.symm ▸ hNorm.splits θ
    have hSep : (monicGenPoly e).Separable :=
      heq.symm ▸ Algebra.IsSeparable.isSeparable F θ
    have hcardL : Fintype.card ((monicGenPoly e).rootSet L) = p :=
      (Polynomial.card_rootSet_eq_natDegree hSep hSplitsL).trans (natDegree_monicGenPoly e)
    let eqvRoots : Fin p ≃ (monicGenPoly e).rootSet L := (Fintype.equivFinOfCardEq hcardL).symm
    let r : Fin p → M := fun i ↦ iso.symm (eqvRoots i : L)
    refine ⟨e, ?_⟩
    have hdef : (default : Empty → F) = Empty.elim := Subsingleton.elim _ _
    rw [hdef, realize_substFormula]
    have hsub : (fun z : Fin p ⊕ (Fin p × Fin p) ↦
        (Sum.elim (fun i : Fin p ↦ (&i : Language.ring.Term (Empty ⊕ Fin p)))
          (fun jk : Fin p × Fin p ↦ if (jk.2 : ℕ) = 0 then &jk.1 else 0) z).realize
          (Sum.elim Empty.elim e)) =
        Sum.elim e (fun jk : Fin p × Fin p ↦ if (jk.2 : ℕ) = 0 then e jk.1 else 0) := by
      ext z
      rcases z with i | ⟨j, k⟩
      · simp
      · dsimp only [Sum.elim_inr]
        split_ifs with hk
        · simp
        · simp [realize_zero]
    rw [hsub, realize_relFormula p (galoisFiberFormula p) e
      (fun j k ↦ if (k : ℕ) = 0 then e j else 0)]
    have hconst : (fun j : Fin p ↦ tupleEquiv e (fun k : Fin p ↦ if (k : ℕ) = 0 then e j else 0)) =
        fun j : Fin p ↦ algebraMap F M (e j) := by
      ext j
      exact tupleEquiv_const e (e j)
    rw [hconst]
    dsimp only [galoisFiberFormula]
    rw [Formula.Realize, BoundedFormula.realize_inf]
    refine ⟨?_, ?_⟩
    · have hfieldM : (1 : M) ≠ 0 ∧ ∀ z : M, z ≠ 0 → ∃ w : M, z * w = 1 := by
        refine ⟨fun h10 ↦ one_ne_zero (α := L) (by simpa using congrArg iso h10), fun z hz ↦ ?_⟩
        have hiz : iso z ≠ 0 := fun h0 ↦ hz (iso.injective (h0.trans (map_zero iso).symm))
        refine ⟨iso.symm (iso z)⁻¹, iso.injective ?_⟩
        rw [map_mul, iso.apply_symm_apply, mul_inv_cancel₀ hiz, map_one]
      exact (realize_relabel_empty isFieldSentence _).mpr
        ((realize_isFieldSentence_iff (R := M)).mpr hfieldM)
    · rw [Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_exs]
      refine ⟨r, ?_⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, BoundedFormula.realize_iInf]
      refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
      · have hmemL := (eqvRoots i).2
        rw [mem_rootSet_of_ne (monic_monicGenPoly e).ne_zero] at hmemL
        have haevM : aeval (r i) (X ^ p + ∑ j : Fin p, C (e j) * X ^ (j : ℕ)) = 0 := by
          have hcomp : iso.toAlgHom.comp (aeval (r i)) = aeval (iso (r i)) :=
            Polynomial.algHom_ext (by simp)
          have happ : iso (aeval (r i) (monicGenPoly e)) = aeval (iso (r i)) (monicGenPoly e) :=
            AlgHom.congr_fun hcomp (monicGenPoly e)
          have hmemL' : aeval (iso (r i)) (monicGenPoly e) = 0 := by simpa [r] using hmemL
          exact iso.injective (happ.trans (hmemL'.trans (map_zero iso).symm))
        simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at haevM
        simpa [BoundedFormula.realize_bdEqual, realize_add,
          realize_mul, realize_zero,
          realize_ringPowTerm, realize_ringFinSumTerm] using haevM
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
          intro heqr
          have heqr' : r i = r j := by simpa using heqr
          have hiso : (eqvRoots i : L) = (eqvRoots j : L) := by
            simpa [r] using congrArg iso heqr'
          exact hij (eqvRoots.injective (Subtype.ext hiso))

end PaperLib.FirstOrder.Ring

/-! ### 4. Unconditional Parameter Elimination Along Finite Extensions -/

namespace PaperLib.ValuationSubring

open PaperLib.FirstOrder.Ring
open _root_.FirstOrder.Ring _root_.ValuationSubring
open scoped IntermediateField

private lemma bv1 {α M : Type*} [Language.ring.Structure M] (v : α → M) (u : M) :
    (&0 : Language.ring.Term (α ⊕ Fin 1)).realize (Sum.elim v (Fin.snoc default u)) = u := by
  simp [Fin.snoc]

private lemma bv20 {α M : Type*} [Language.ring.Structure M] (v : α → M) (u w : M) :
    (&0 : Language.ring.Term (α ⊕ Fin 2)).realize
      (Sum.elim v (Fin.snoc (Fin.snoc default u) w)) = u := by simp [Fin.snoc]

private lemma bv21 {α M : Type*} [Language.ring.Structure M] (v : α → M) (u w : M) :
    (&1 : Language.ring.Term (α ⊕ Fin 2)).realize
      (Sum.elim v (Fin.snoc (Fin.snoc default u) w)) = w := by simp [Fin.snoc]

private def ringTermPow {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | k + 1 => ringTermPow t k * t

private lemma realize_ringTermPow {R : Type*} [_root_.CommRing R] {α : Type*}
    (t : Language.ring.Term α) (k : ℕ) (v : α → R) :
    @Term.realize _ R (compatibleRingOfRing R).toStructure _ v (ringTermPow t k) =
      (@Term.realize _ R (compatibleRingOfRing R).toStructure _ v t) ^ k := by
  let _ := compatibleRingOfRing R
  induction k with
  | zero => dsimp [ringTermPow]; rw [realize_one, pow_zero]
  | succ k ih => dsimp [ringTermPow]; rw [realize_mul, ih, pow_succ]

private def ringTermNat {α : Type*} : ℕ → Language.ring.Term α
  | 0 => 0
  | m + 1 => ringTermNat m + 1

private lemma realize_ringTermNat {R : Type*} [_root_.CommRing R] {α : Type*}
    (m : ℕ) (v : α → R) :
    @Term.realize _ R (compatibleRingOfRing R).toStructure _ v (ringTermNat m) = (m : R) := by
  let _ := compatibleRingOfRing R
  induction m with
  | zero => dsimp [ringTermNat]; rw [realize_zero, Nat.cast_zero]
  | succ m ih =>
    dsimp only [ringTermNat]; rw [realize_add, ih, realize_one,
      Nat.cast_succ]

private def evalPhiAt {k : ℕ} (φ : Language.ring.Formula (Fin 1 ⊕ Fin k))
    {m : ℕ} (t : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin m)) :
    Language.ring.BoundedFormula (Fin 1 ⊕ Fin k) m :=
  substBoundedFormula
    (Sum.elim (fun _ ↦ t) (fun j ↦ .var (Sum.inl (Sum.inr j))))
    φ

private lemma realize_evalPhiAt {R : Type*} [_root_.CommRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin k)) {m : ℕ}
    (t : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin m))
    (x₀ : R) (d : Fin k → R) (ys : Fin m → R) :
    @BoundedFormula.Realize _ R (compatibleRingOfRing R).toStructure _ _
        (evalPhiAt φ t) (Sum.elim ![x₀] d) ys ↔
      @Formula.Realize _ R (compatibleRingOfRing R).toStructure _
        φ (Sum.elim ![@Term.realize _ R (compatibleRingOfRing R).toStructure _
          (Sum.elim (Sum.elim ![x₀] d) ys) t] d) := by
  let _ := compatibleRingOfRing R
  dsimp only [evalPhiAt]
  rw [realize_substFormula]
  refine iff_of_eq (congrArg _ ?_)
  ext z
  cases z with
  | inl i => fin_cases i; rfl
  | inr j => rfl

private def fiberFormula (p : ℕ) {k : ℕ} (isKummer : Bool)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin k)) : Language.ring.Formula (Fin 1 ⊕ Fin k) :=
  let fRoots : Language.ring.Formula (Fin 1 ⊕ Fin k) := if isKummer then Formula.relabel Empty.elim
    (∃' ((ringTermPow (&0 : Language.ring.Term (Empty ⊕ Fin 1)) p =' 1) ⊓ ∼((&0) =' 1))) else ⊤
  let hEx : Language.ring.BoundedFormula (Fin 1 ⊕ Fin k) 1 := if isKummer then
    ∃' ((ringTermPow (&1 : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin 2)) p) ='
      (1 + ringTermNat (p ^ 2) * (&0)))
  else ∃' ((ringTermPow (&1 : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin 2)) p +
      -(&1 : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin 2))) =' (&0))
  Formula.relabel Empty.elim isFieldSentence ⊓
    Formula.relabel Empty.elim (hasDegreePGaloisExtSentence p) ⊓ fRoots ⊓
    evalPhiAt φ 0 ⊓ evalPhiAt φ 1 ⊓
    (∀' ∀' ((evalPhiAt φ (&0) ⊓ evalPhiAt φ (&1)) ⟹ evalPhiAt φ ((&0) + (&1)))) ⊓
    (∀' (evalPhiAt φ (&0) ⟹ evalPhiAt φ (-(&0)))) ⊓
    (∀' ∀' ((evalPhiAt φ (&0) ⊓ evalPhiAt φ (&1)) ⟹ evalPhiAt φ ((&0) * (&1)))) ⊓
    (∀' (∼((&0) =' 0) ⟹ (evalPhiAt φ (&0) ⊔ ∀' ((((&0) * (&1)) =' 1) ⟹ evalPhiAt φ (&1))))) ⊓
    (∃' (∼(evalPhiAt φ (&0)))) ⊓
    (∀' ((∼((&0 : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin 1)) =' 0) ⊓
      ∀' ((((&0 : Language.ring.Term ((Fin 1 ⊕ Fin k) ⊕ Fin 2)) * &1) =' 1) ⟹
        ∼(evalPhiAt φ (&1)))) ⟹ hEx)) ⊓
    evalPhiAt φ (.var (Sum.inl (Sum.inl 0)))

private def fiberCarrier {R : Type u} [_root_.CommRing R] {k : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin k)) (dF : Fin k → R) : Set R :=
  {y | @Formula.Realize _ R (compatibleRingOfRing R).toStructure _ φ (Sum.elim ![y] dF)}

private lemma realize_fiberFormula_iff {R : Type u} [_root_.CommRing R] (p : ℕ) {k : ℕ}
    (isKummer : Bool) (φ : Language.ring.Formula (Fin 1 ⊕ Fin k)) (x₀ : R) (dF : Fin k → R) :
    @Formula.Realize _ R (compatibleRingOfRing R).toStructure _
        (fiberFormula p isKummer φ) (Sum.elim ![x₀] dF) ↔
      ((1 : R) ≠ 0 ∧ ∀ z : R, z ≠ 0 → ∃ w : R, z * w = 1) ∧
      @Sentence.Realize _ R (compatibleRingOfRing R).toStructure
        (hasDegreePGaloisExtSentence p) ∧
      (isKummer = true → ∃ ζ : R, ζ ^ p = 1 ∧ ζ ≠ 1) ∧
      (0 : R) ∈ fiberCarrier φ dF ∧ (1 : R) ∈ fiberCarrier φ dF ∧
      (∀ u w : R, u ∈ fiberCarrier φ dF ∧ w ∈ fiberCarrier φ dF → u + w ∈ fiberCarrier φ dF) ∧
      (∀ u : R, u ∈ fiberCarrier φ dF → -u ∈ fiberCarrier φ dF) ∧
      (∀ u w : R, u ∈ fiberCarrier φ dF ∧ w ∈ fiberCarrier φ dF → u * w ∈ fiberCarrier φ dF) ∧
      (∀ u : R, u ≠ 0 → u ∈ fiberCarrier φ dF ∨ ∀ w : R, u * w = 1 → w ∈ fiberCarrier φ dF) ∧
      (∃ u : R, u ∉ fiberCarrier φ dF) ∧
      (∀ y : R, (y ≠ 0 ∧ ∀ w : R, y * w = 1 → w ∉ fiberCarrier φ dF) →
        if isKummer = true then ∃ r : R, r ^ p = 1 + (p : R) ^ 2 * y
        else ∃ r : R, r ^ p - r = y) ∧
      x₀ ∈ fiberCarrier φ dF := by
  let _ := compatibleRingOfRing R
  have hRel (σ : Language.ring.Sentence) (v : Fin 1 ⊕ Fin k → R) :
      @Formula.Realize _ R (compatibleRingOfRing R).toStructure _ (Formula.relabel Empty.elim σ)
          v ↔ @Sentence.Realize _ R (compatibleRingOfRing R).toStructure σ := by
    rw [Formula.realize_relabel, Sentence.Realize]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  dsimp only [fiberFormula]
  conv_lhs => simp only [Formula.Realize, BoundedFormula.realize_inf, and_assoc]
  refine and_congr ((hRel isFieldSentence _).trans realize_isFieldSentence_iff)
    (and_congr (hRel (hasDegreePGaloisExtSentence p) _)
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))))))
  · cases isKummer
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ h ↦ False.elim h, fun _ ↦ BoundedFormula.realize_top.mpr trivial⟩
    · simp only [↓reduceIte]; refine (hRel _ _).trans ?_
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, BoundedFormula.realize_not,
        realize_ringTermPow, realize_one, bv1]
      exact ⟨fun h _ ↦ h, fun h ↦ h trivial⟩
  · rw [realize_evalPhiAt, realize_zero]; rfl
  · rw [realize_evalPhiAt, realize_one]; rfl
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_evalPhiAt, realize_add]; rfl
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_evalPhiAt,
      realize_neg]; rfl
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_evalPhiAt, realize_mul]; rfl
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_sup, realize_zero,
      realize_mul, realize_one, realize_evalPhiAt]; rfl
  · simp only [BoundedFormula.realize_ex, BoundedFormula.realize_not, realize_evalPhiAt]; rfl
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_zero,
      realize_mul, realize_one, realize_evalPhiAt, bv1, bv20, bv21]
    refine forall_congr' fun y ↦ imp_congr Iff.rfl ?_
    cases isKummer
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_ex,
        BoundedFormula.realize_bdEqual, realize_add, realize_neg,
        realize_ringTermPow, bv21, sub_eq_add_neg]; rfl
    · simp only [↓reduceIte, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        realize_ringTermPow, realize_add, realize_one,
        realize_mul, realize_ringTermNat, bv21, Nat.cast_pow]; rfl
  · rw [realize_evalPhiAt]; rfl

private lemma exists_artinSchreier_root_of_henselian {F : Type u} [_root_.Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p] (W : ValuationSubring F) [HenselianLocalRing W]
    {y : F} (hy_lt : W.valuation y < 1) : ∃ r : F, r ^ p - r = y := by
  have hp : p.Prime := Fact.out
  let f : W[X] := X ^ p - X - C ⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩
  have hpW : (p : W) = 0 :=
    Subtype.ext (by rw [← W.subtype_apply, map_natCast]; exact CharP.cast_eq_zero F p)
  have hf_deriv : f.derivative = -1 := by
    dsimp [f]; rw [Polynomial.derivative_sub, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      hpW, map_zero, zero_mul, zero_sub]
  have hf_eval0 : ((f.eval 0 : W) : F) = -y := by
    have h0 : f.eval 0 = -⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩ := by
      dsimp [f]; simp [zero_pow hp.ne_zero]
    rw [h0]; rfl
  have hf_deriv0 : ((f.derivative.eval 0 : W) : F) = -1 := by
    rw [hf_deriv, Polynomial.eval_neg, Polynomial.eval_one]; rfl
  have hlt : W.valuation (f.eval 0 : W) < W.valuation (f.derivative.eval 0 : W) ^ 2 := by
    rw [hf_eval0, hf_deriv0, Valuation.map_neg, Valuation.map_neg, map_one, one_pow]; exact hy_lt
  obtain ⟨rW, ⟨hrW, _⟩, _⟩ := W.existsUnique_isRoot_valuation_sub_lt f 0 hlt
  refine ⟨(rW : F), sub_eq_zero.mp ?_⟩
  have hev : rW ^ p - rW - ⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩ = 0 := by
    rw [Polynomial.IsRoot.def] at hrW; dsimp [f] at hrW
    rwa [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hrW
  have hF := congrArg W.subtype hev
  rw [map_sub, map_sub, map_pow, W.subtype_apply, map_zero] at hF
  exact hF

private lemma exists_kummer_root_of_henselian {F : Type u} [_root_.Field F] {p : ℕ}
    (hpF : (p : F) ≠ 0) (W : ValuationSubring F) [HenselianLocalRing W]
    {y : F} (hy_lt : W.valuation y < 1) : ∃ r : F, r ^ p = 1 + (p : F) ^ 2 * y := by
  let f : W[X] := X ^ p - C (1 + (p : W) ^ 2 * ⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩)
  have hf_eval1 : ((f.eval 1 : W) : F) = -((p : F) ^ 2 * y) := by
    have h1 : f.eval 1 = -((p : W) ^ 2 * ⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩) := by
      dsimp [f]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow, sub_add_cancel_left]
    rw [h1, ← W.subtype_apply, map_neg, map_mul, map_pow, map_natCast]; rfl
  have hf_deriv1 : ((f.derivative.eval 1 : W) : F) = (p : F) := by
    have h1 : f.derivative.eval 1 = (p : W) := by
      dsimp [f]; rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rw [h1, ← W.subtype_apply, map_natCast]
  have hlt : W.valuation (f.eval 1 : W) < W.valuation (f.derivative.eval 1 : W) ^ 2 := by
    rw [hf_eval1, hf_deriv1, Valuation.map_neg, map_mul, map_pow]
    exact mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.mpr
      (W.valuation.ne_zero_iff.mpr hpF)) 2) hy_lt
  obtain ⟨rW, ⟨hrW, _⟩, _⟩ := W.existsUnique_isRoot_valuation_sub_lt f 1 hlt
  refine ⟨(rW : F), sub_eq_zero.mp ?_⟩
  have hev : rW ^ p - (1 + (p : W) ^ 2 * ⟨y, (W.valuation_le_one_iff y).mp hy_lt.le⟩) = 0 := by
    rw [Polynomial.IsRoot.def] at hrW; dsimp [f] at hrW
    rwa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hrW
  have hF := congrArg W.subtype hev
  rw [map_sub, map_pow, map_add, map_one, map_mul, map_pow, map_natCast, W.subtype_apply,
    map_zero] at hF
  exact hF

private lemma le_of_artinSchreier_henselian {F : Type u} [_root_.Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (hGalF : HasDegreePGaloisExt F p)
    {B UF : ValuationSubring F} [HenselianLocalRing UF]
    (hB_ne : B ≠ ⊤) (hUF_rank : UF.HasRankOne)
    (hBpHens : ∀ y : F, (y ≠ 0 ∧ ∀ w : F, y * w = 1 → w ∉ B) → ∃ r : F, r ^ p - r = y) :
    B ≤ UF := by
  have hp : p.Prime := Fact.out
  have hUF_ne : UF ≠ ⊤ := ((UF.hasRankOne_iff_ne_top_and_mulArchimedean).mp hUF_rank).1
  by_cases hsup : B ⊔ UF = ⊤
  · exfalso
    obtain ⟨L, _, _, _, _, hfinL⟩ := hGalF
    obtain ⟨a, _, _, _, _, hirr⟩ :=
      PaperLib.FieldTheory.ArtinSchreierInterop.exists_artinSchreier_gen_of_finrank_eq_prime
        F L p hfinL
    have ha_not : ∀ r : F, r ^ p - r ≠ a := (Polynomial.irreducible_artinSchreier_iff p a).mp hirr
    have ha0 : a ≠ 0 := fun h0 ↦ ha_not 0 (by rw [zero_pow hp.ne_zero, sub_self, h0])
    obtain ⟨t, _, htB, htUF⟩ := exists_approx_one_zero_of_sup_eq_top
      hB_ne hUF_ne hsup (inv_ne_zero ha0) (inv_ne_zero ha0)
    have hBat : B.valuation (a * t) < 1 := by
      have hmul := mul_lt_mul_of_pos_left htB (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr ha0))
      rwa [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one] at hmul
    have hUFat : UF.valuation (a * (1 - t)) < 1 := by
      have hmul := mul_lt_mul_of_pos_left htUF (zero_lt_iff.mpr (UF.valuation.ne_zero_iff.mpr ha0))
      rwa [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one] at hmul
    have hr1 : ∃ r₁ : F, r₁ ^ p - r₁ = a * t := by
      by_cases hat0 : a * t = 0
      · exact ⟨0, by rw [zero_pow hp.ne_zero, sub_self, hat0]⟩
      · refine hBpHens (a * t) ⟨hat0, fun w hw hwB ↦ ?_⟩
        exact not_lt_of_ge ((B.valuation_le_one_iff _).mpr
          ((mul_left_cancel₀ hat0 ((mul_inv_cancel₀ hat0).trans hw.symm)) ▸ hwB))
          ((B.valuation.val_lt_one_iff hat0).mp hBat)
    obtain ⟨r₁, hr₁⟩ := hr1
    obtain ⟨r₂, hr₂⟩ := exists_artinSchreier_root_of_henselian UF hUFat
    exact ha_not (r₁ + r₂) (by
      rw [add_pow_char, show r₁ ^ p + r₂ ^ p - (r₁ + r₂) = (r₁ ^ p - r₁) + (r₂ ^ p - r₂) by ring,
        hr₁, hr₂]; ring)
  · exact (UF.eq_of_le_of_ne_top_of_hasRankOne hUF_rank le_sup_right hsup) ▸
      (le_sup_left : B ≤ B ⊔ UF)

private lemma le_of_kummer_henselian {F : Type u} [_root_.Field F] {p : ℕ} [Fact p.Prime]
    (hpF : (p : F) ≠ 0) (hGalF : HasDegreePGaloisExt F p)
    (hPrimζ : ∃ ζ : F, ζ ^ p = 1 ∧ ζ ≠ 1) {B UF : ValuationSubring F} [HenselianLocalRing UF]
    (hB_ne : B ≠ ⊤) (hUF_rank : UF.HasRankOne)
    (hBpHens : ∀ y : F, (y ≠ 0 ∧ ∀ w : F, y * w = 1 → w ∉ B) →
      ∃ r : F, r ^ p = 1 + (p : F) ^ 2 * y) : B ≤ UF := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hUF_ne : UF ≠ ⊤ := ((UF.hasRankOne_iff_ne_top_and_mulArchimedean).mp hUF_rank).1
  by_cases hsup : B ⊔ UF = ⊤
  · exfalso
    obtain ⟨ζ, hζpow, hζne⟩ := hPrimζ
    have hζ : IsPrimitiveRoot ζ p := (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hζpow, fun l hl ↦
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hζpow)).elim
        (fun h1 ↦ False.elim (hζne (orderOf_eq_one_iff.mp h1)))
        (fun hord ↦ hord ▸ orderOf_dvd_of_pow_eq_one hl)⟩
    obtain ⟨L, _, _, _, _, hfinL⟩ := hGalF
    have hcyc : IsCyclic Gal(L/F) :=
      isCyclic_of_prime_card (p := p) (by rw [IsGalois.card_aut_eq_finrank, hfinL])
    obtain ⟨aU, α, hαpow, hαgen⟩ :=
      (PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_pow_eq
        (L := L) ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩).mp
        ⟨inferInstance, inferInstance, hcyc, hfinL ▸ dvd_rfl⟩
    let a : F := (aU : F)
    have ha0 : a ≠ 0 := aU.ne_zero
    have ha_not_pow : ∀ r : F, r ^ p ≠ a := fun r hr ↦ by
      have hmem : α ∈ nthRoots p (algebraMap F L a) := (mem_nthRoots hp.pos).mpr hαpow
      rw [(hζ.map_of_injective (algebraMap F L).injective).nthRoots_eq
        (by rw [← map_pow (algebraMap F L), hr])] at hmem
      simp only [Multiset.mem_map, Multiset.mem_range] at hmem
      obtain ⟨i, -, hi⟩ := hmem
      have hα_mem : α ∈ (⊥ : IntermediateField F L) := by
        rw [← hi, ← map_pow, ← map_mul]; exact IntermediateField.algebraMap_mem _ (ζ ^ i * r)
      have htop : (⊤ : IntermediateField F L) = ⊥ :=
        le_antisymm (hαgen ▸ IntermediateField.adjoin_le_iff.mpr fun _ h ↦ h ▸ hα_mem) bot_le
      have h1 : Module.finrank F L = 1 := by
        rw [← (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv.finrank_eq, htop,
          (IntermediateField.botEquiv F L).toLinearEquiv.finrank_eq, Module.finrank_self]
      exact hp.ne_one (hfinL.symm.trans h1)
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_not_pow 1 (by simp [h])
    let m : F := (p : F) ^ 2
    have hm0 : m ≠ 0 := pow_ne_zero 2 hpF
    let b₀ : F := if UF.valuation m ≤ 1 then a * m * (a - 1)⁻¹ else a * (a - 1)⁻¹
    have hb₀ : b₀ ≠ 0 := by
      dsimp only [b₀]; split_ifs
      · exact mul_ne_zero (mul_ne_zero ha0 hm0) (inv_ne_zero ha1)
      · exact mul_ne_zero ha0 (inv_ne_zero ha1)
    obtain ⟨t, _, htB, htUF⟩ := exists_approx_one_zero_of_sup_eq_top hB_ne hUF_ne
      hsup (mul_ne_zero hm0 (inv_ne_zero ha1)) hb₀
    let b : F := 1 + (a - 1) * t
    have hy1_lt : B.valuation ((b - 1) / m) < 1 := by
      have hmul := mul_lt_mul_of_pos_left htB
        (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (mul_ne_zero ha1 (inv_ne_zero hm0))))
      have heq : (a - 1) * m⁻¹ * (m * (a - 1)⁻¹) = 1 := by
        rw [mul_assoc, ← mul_assoc m⁻¹, inv_mul_cancel₀ hm0, one_mul, mul_inv_cancel₀ ha1]
      rw [show (b - 1) / m = (a - 1) * m⁻¹ * t by dsimp only [b]; ring]
      rwa [← map_mul, ← map_mul, heq, map_one] at hmul
    have hr1 : ∃ r₁ : F, r₁ ^ p = b := by
      let y₁ : F := (b - 1) / m
      by_cases hy₁0 : y₁ = 0
      · exact ⟨1, by rw [one_pow]; exact (sub_eq_zero.mp (by
          have h := congrArg (· * m) hy₁0
          dsimp only [y₁] at h
          rwa [div_mul_cancel₀ _ hm0, zero_mul] at h)).symm⟩
      · refine (hBpHens y₁ ⟨hy₁0, fun w hw hwB ↦ not_lt_of_ge ((B.valuation_le_one_iff _).mpr
          ((mul_left_cancel₀ hy₁0 ((mul_inv_cancel₀ hy₁0).trans hw.symm)) ▸ hwB))
          ((B.valuation.val_lt_one_iff hy₁0).mp hy1_lt)⟩).imp fun r₁ hr₁ ↦ hr₁.trans ?_
        change 1 + m * ((b - 1) / m) = b; rw [mul_div_cancel₀ _ hm0, add_sub_cancel]
    have hb₀_min : UF.valuation b₀ ≤ UF.valuation (a * m * (a - 1)⁻¹) ∧
        UF.valuation b₀ ≤ UF.valuation (a * (a - 1)⁻¹) := by
      dsimp only [b₀]; split_ifs with hle
      · refine ⟨le_rfl, ?_⟩
        rw [map_mul, map_mul, map_mul]
        have h1 := mul_le_mul_right hle (UF.valuation a)
        rw [mul_one] at h1; exact mul_le_mul_left h1 _
      · refine ⟨?_, le_rfl⟩
        rw [map_mul, map_mul, map_mul]
        have h1 := mul_le_mul_right (not_le.mp hle).le (UF.valuation a)
        rw [mul_one] at h1; exact mul_le_mul_left h1 _
    have hlt_of {c : F} (hc : UF.valuation b₀ ≤ UF.valuation (c * (a - 1)⁻¹)) :
        UF.valuation (a - b) < UF.valuation c := by
      have h1 := mul_lt_mul_of_pos_left (htUF.trans_le hc)
        (zero_lt_iff.mpr (UF.valuation.ne_zero_iff.mpr ha1))
      rwa [← map_mul, ← show a - b = (a - 1) * (1 - t) by dsimp only [b]; ring, ← map_mul,
        mul_comm (a - 1), mul_assoc c, inv_mul_cancel₀ ha1, mul_one] at h1
    have hvb_eq : UF.valuation b = UF.valuation a := UF.valuation.map_eq_of_sub_lt
      (by rw [UF.valuation.map_sub_swap]; exact hlt_of hb₀_min.2)
    have hb0 : b ≠ 0 := UF.valuation.ne_zero_iff.mp (hvb_eq ▸ UF.valuation.ne_zero_iff.mpr ha0)
    have hy2_lt : UF.valuation ((a / b - 1) / m) < 1 := by
      have hsub : a / b - 1 = (a - b) / b := by
        rw [eq_div_iff hb0, sub_mul, div_mul_cancel₀ _ hb0, one_mul]
      rw [hsub, div_div, map_div₀, map_mul, hvb_eq, ← map_mul]
      exact (div_lt_one₀ (zero_lt_iff.mpr (UF.valuation.ne_zero_iff.mpr
        (mul_ne_zero ha0 hm0)))).mpr (hlt_of hb₀_min.1)
    obtain ⟨r₁, hr₁⟩ := hr1
    obtain ⟨r₂, hr₂⟩ := exists_kummer_root_of_henselian (p := p) hpF UF hy2_lt
    have hr₂_eq : r₂ ^ p = a / b := hr₂.trans <| by
      change 1 + m * ((a / b - 1) / m) = a / b; rw [mul_div_cancel₀ _ hm0, add_sub_cancel]
    exact ha_not_pow (r₁ * r₂) (by rw [mul_pow, hr₁, hr₂_eq, mul_div_cancel₀ _ hb0])
  · exact (UF.eq_of_le_of_ne_top_of_hasRankOne hUF_rank le_sup_right hsup) ▸
      (le_sup_left : B ≤ B ⊔ UF)

private lemma natCast_prime_ne_zero_of_isPrimitiveRoot {F : Type*} [_root_.Field F]
    {p : ℕ} [Fact p.Prime] {ζ : F} (hζ : IsPrimitiveRoot ζ p) : (p : F) ≠ 0 := by
  intro hp0
  have hp : p.Prime := Fact.out
  have _ : CharP F p := (ringChar.eq_iff (R := F)).mp <|
    ((Nat.dvd_prime hp).mp (ringChar.dvd hp0)).resolve_left CharP.ringChar_ne_one
  have hsub : (ζ - 1) ^ p = 0 := by
    rw [sub_pow_char, hζ.pow_eq_one, one_pow, sub_self]
  exact hζ.ne_one hp.one_lt (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))

private theorem isZeroDefinable_of_finiteExt_aux
    {p k : ℕ} [Fact p.Prime] {K K' : Type u} [_root_.Field K] [_root_.Field K'] [Algebra K K']
    [FiniteDimensional K K'] (A : ValuationSubring K) [HenselianLocalRing A]
    (hRank : A.HasRankOne) (isKummer : Bool)
    (hcp : isKummer = false → CharP K p) (hpK : isKummer = true → (p : K) ≠ 0)
    (hRootsK' : isKummer = true → ∃ ζ : K', IsPrimitiveRoot ζ p)
    {α : K'} (hPrimK' : IntermediateField.adjoin K ({α} : Set K') = ⊤)
    (hGalK' : HasDegreePGaloisExt K' p)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin k)) (c' : Fin k → K')
    (W' : ValuationSubring K') (hA'W' : A.algebraicExtension K' ≤ W') (hW'_ne : W' ≠ ⊤)
    (hφW' : ∀ y : K', y ∈ W' ↔
      @Formula.Realize Language.ring K' (compatibleRingOfRing K').toStructure _ φ
        (Sum.elim ![y] c')) : A.IsZeroDefinable := by
  let _ := compatibleRingOfRing K; let _ := compatibleRingOfRing K'
  have hIntα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let g₀ : K[X] := minpoly K α
  have hg₀_mon : g₀.Monic := minpoly.monic hIntα
  let n : ℕ := g₀.natDegree
  let _ : NeZero n := ⟨(minpoly.irreducible hIntα).natDegree_pos.ne'⟩
  let fiberF := relFormula n (fiberFormula p isKummer φ)
  let tf : Fin n ⊕ ((Fin 1 ⊕ Fin k) × Fin n) →
      Language.ring.Term (Fin 1 ⊕ (Fin n ⊕ (Fin k × Fin n))) :=
    Sum.elim (fun i ↦ .var (Sum.inr (Sum.inl i))) fun q ↦ match q.1 with
      | Sum.inl _ => if (q.2 : ℕ) = 0 then .var (Sum.inl 0) else 0
      | Sum.inr j => .var (Sum.inr (Sum.inr (j, q.2)))
  let χ : Language.ring.Formula (Fin 1) :=
    Formula.iExs (Fin n ⊕ (Fin k × Fin n)) (fiberF.subst tf)
  refine ⟨χ, fun x ↦ ?_⟩
  have hRealizeχ :
      @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ χ ![x] ↔
        ∃ (a : Fin n → K) (d : Fin k → Fin n → K),
          @Formula.Realize Language.ring (AdjoinRoot (monicGenPoly a))
            (compatibleRingOfRing (AdjoinRoot (monicGenPoly a))).toStructure _
            (fiberFormula p isKummer φ)
            (Sum.elim ![algebraMap K (AdjoinRoot (monicGenPoly a)) x]
              (fun j ↦ tupleEquiv a (d j))) := by
    let vEnv (d : Fin k → Fin n → K) : (Fin 1 ⊕ Fin k) → Fin n → K := fun b i ↦ match b with
      | Sum.inl _ => if (i : ℕ) = 0 then x else 0
      | Sum.inr j => d j i
    have hstep (a : Fin n → K) (d : Fin k → Fin n → K) :
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
          (fiberF.subst tf) (Sum.elim ![x] (Sum.elim a fun q ↦ d q.1 q.2)) ↔
        @Formula.Realize Language.ring (AdjoinRoot (monicGenPoly a))
          (compatibleRingOfRing (AdjoinRoot (monicGenPoly a))).toStructure _
          (fiberFormula p isKummer φ)
          (Sum.elim ![algebraMap K (AdjoinRoot (monicGenPoly a)) x]
            (fun j ↦ tupleEquiv a (d j))) := by
      have htf : (fun z ↦ (tf z).realize (Sum.elim ![x] (Sum.elim a fun q ↦ d q.1 q.2))) =
          Sum.elim a fun q ↦ (vEnv d) q.1 q.2 := by
        ext z; rcases z with i | ⟨u, i⟩
        · rfl
        · cases u with
          | inl idx =>
            fin_cases idx; dsimp only [tf, Sum.elim_inr, vEnv]
            split_ifs
            · rfl
            · rw [realize_zero]
          | inr j => rfl
      have henv : (fun b ↦ tupleEquiv a (vEnv d b)) =
          Sum.elim ![algebraMap K (AdjoinRoot (monicGenPoly a)) x]
            (fun j ↦ tupleEquiv a (d j)) := by
        ext b; cases b with | inl idx => fin_cases idx; exact tupleEquiv_const a x | inr j => rfl
      rw [Formula.Realize, BoundedFormula.realize_subst]
      change @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ fiberF _ ↔ _
      dsimp only [fiberF]; rw [htf, realize_relFormula n (fiberFormula p isKummer φ) a (vEnv d),
        henv]
    dsimp only [χ]; rw [Formula.realize_iExs]
    refine ⟨fun ⟨ad, had⟩ ↦ ?_, fun ⟨a, d, hd⟩ ↦ ⟨_, (hstep a d).mpr hd⟩⟩
    have had_eq : ad = Sum.elim (fun i ↦ ad (.inl i)) (fun q ↦ ad (.inr (q.1, q.2))) := by
      ext z; cases z <;> rfl
    exact ⟨fun i ↦ ad (.inl i), fun j i ↦ ad (.inr (j, i)),
      (hstep (fun i ↦ ad (.inl i)) (fun j i ↦ ad (.inr (j, i)))).mp (had_eq ▸ had)⟩
  rw [hRealizeχ]; constructor
  · intro hxA
    let a₀ : Fin n → K := fun i ↦ g₀.coeff (i : ℕ)
    have ha₀_eq : monicGenPoly a₀ = g₀ := monicGenPoly_coeff_eq hg₀_mon rfl
    let hAM₀ : IsAdjoinRootMonic K' (monicGenPoly a₀) :=
      ha₀_eq.symm ▸ IsAdjoinRootMonic.mkOfPrimitiveElement hIntα hPrimK'
    let iso : AdjoinRoot (monicGenPoly a₀) ≃ₐ[K] K' := hAM₀.toIsAdjoinRoot.adjoinRootAlgEquiv
    let R₀ := AdjoinRoot (monicGenPoly a₀); let _ := compatibleRingOfRing R₀
    let d₀ : Fin k → Fin n → K := fun j ↦ (tupleEquiv a₀).symm (iso.symm (c' j))
    have hd₀ : (fun j : Fin k ↦ tupleEquiv a₀ (d₀ j)) = fun j ↦ iso.symm (c' j) := by
      ext j; exact (tupleEquiv a₀).apply_symm_apply _
    refine ⟨a₀, d₀, ?_⟩; rw [hd₀]
    let eL : R₀ ≃[Language.ring] K' := languageEquivEquivRingEquiv.symm iso.toRingEquiv
    have hmap_env : eL ∘ Sum.elim ![algebraMap K R₀ x] (fun j ↦ iso.symm (c' j)) =
        Sum.elim ![algebraMap K K' x] c' := by
      ext z; cases z with
      | inl idx => fin_cases idx; exact iso.commutes x
      | inr j => exact iso.apply_symm_apply (c' j)
    have hIsoRealize :
        @Formula.Realize Language.ring R₀ (compatibleRingOfRing R₀).toStructure _
          (fiberFormula p isKummer φ)
          (Sum.elim ![algebraMap K R₀ x] (fun j ↦ iso.symm (c' j))) ↔
        @Formula.Realize Language.ring K' (compatibleRingOfRing K').toStructure _
          (fiberFormula p isKummer φ) (Sum.elim ![algebraMap K K' x] c') := by
      rw [← hmap_env]
      exact (StrongHomClass.realize_formula (g := eL) (fiberFormula p isKummer φ)).symm
    rw [hIsoRealize, realize_fiberFormula_iff]
    let A' := A.algebraicExtension K'
    have hW'_eq : W' = A' :=
      A'.eq_of_le_of_ne_top_of_hasRankOne (A.hasRankOne_algebraicExtension hRank) hA'W' hW'_ne
    let _ : HenselianLocalRing W' := hW'_eq ▸ A.henselianLocalRing_algebraicExtension
    have hex_out : ∃ u : K', u ∉ fiberCarrier φ c' := by
      by_contra hall; push Not at hall
      exact hW'_ne (_root_.ValuationSubring.ext W' ⊤ fun u ↦
        ⟨fun _ ↦ mem_top u, fun _ ↦ (hφW' u).mpr (hall u)⟩)
    refine ⟨⟨one_ne_zero, fun z hz ↦ ⟨z⁻¹, mul_inv_cancel₀ hz⟩⟩,
      (realize_hasDegreePGaloisExtSentence_iff (F := K') p).mpr hGalK',
      fun h ↦ let ⟨ζ, hζ⟩ := hRootsK' h; ⟨ζ, hζ.pow_eq_one, hζ.ne_one (Fact.out : p.Prime).one_lt⟩,
      (hφW' 0).mp W'.zero_mem, (hφW' 1).mp W'.one_mem,
      fun u w ⟨hu, hw⟩ ↦
        (hφW' (u + w)).mp (W'.toSubring.add_mem ((hφW' u).mpr hu) ((hφW' w).mpr hw)),
      fun u hu ↦ (hφW' (-u)).mp (W'.toSubring.neg_mem ((hφW' u).mpr hu)),
      fun u w ⟨hu, hw⟩ ↦
        (hφW' (u * w)).mp (W'.toSubring.mul_mem ((hφW' u).mpr hu) ((hφW' w).mpr hw)),
      fun u hu0 ↦ (W'.mem_or_inv_mem u).imp (hφW' u).mp (fun hinv w huw ↦
        (mul_left_cancel₀ hu0 ((mul_inv_cancel₀ hu0).trans huw.symm)) ▸ (hφW' u⁻¹).mp hinv),
      hex_out, fun y ⟨hy0, hyinv⟩ ↦ ?_,
      (hφW' (algebraMap K K' x)).mp
        (hA'W' (by rwa [← A.comap_algebraicExtension (L := K')] at hxA))⟩
    have hy_lt : W'.valuation y < 1 :=
      W'.mem_nonunits_iff.mp (W'.mem_nonunits_iff_or.mpr
        (Or.inr fun h ↦ hyinv y⁻¹ (mul_inv_cancel₀ hy0) ((hφW' y⁻¹).mp h)))
    cases isKummer
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have _ : CharP K p := hcp rfl
      have _ : CharP K' p := charP_of_injective_ringHom (algebraMap K K').injective p
      exact exists_artinSchreier_root_of_henselian W' hy_lt
    · simp only [↓reduceIte]
      have hpK' : (p : K') ≠ 0 := fun h ↦
        hpK rfl ((algebraMap K K').injective (by rw [map_natCast, h, map_zero]))
      exact exists_kummer_root_of_henselian hpK' W' hy_lt
  · rintro ⟨a, d, hF⟩
    let F : Type u := AdjoinRoot (monicGenPoly a); let _ := compatibleRingOfRing F
    let dF : Fin k → F := fun j ↦ tupleEquiv a (d j)
    rw [realize_fiberFormula_iff] at hF
    rcases hF with
      ⟨hfieldF, hfGal, hfRoots, hB0, hB1, hBadd, hBneg, hBmul, hBval, ⟨uOut, huOut⟩, hBpHens, hxB⟩
    let _ : Nontrivial F := ⟨1, 0, hfieldF.1⟩
    let fF : _root_.Field F := Field.ofIsUnitOrEqZero fun z ↦ by
      by_cases hz : z = 0
      · exact Or.inr hz
      · obtain ⟨w, hzw⟩ := hfieldF.2 z hz; exact Or.inl ⟨⟨z, w, hzw, mul_comm z w ▸ hzw⟩, rfl⟩
    let _ : _root_.Field F := fF
    let _ : FiniteDimensional K F :=
      (AdjoinRoot.isAdjoinRootMonic (monicGenPoly a) (monic_monicGenPoly a)).finite
    have hGalF : HasDegreePGaloisExt F p :=
      (realize_hasDegreePGaloisExtSentence_iff (F := F) p).mp hfGal
    let B : ValuationSubring F :=
      { carrier := {y : F | @Formula.Realize _ F (compatibleRingOfRing F).toStructure _ φ
          (Sum.elim ![y] dF)}
        zero_mem' := hB0, one_mem' := hB1, add_mem' := fun hu hw ↦ hBadd _ _ ⟨hu, hw⟩
        neg_mem' := fun hu ↦ hBneg _ hu, mul_mem' := fun hu hw ↦ hBmul _ _ ⟨hu, hw⟩
        mem_or_inv_mem' := fun u ↦ if hu0 : u = 0 then Or.inl (hu0 ▸ hB0)
          else (hBval u hu0).imp id (fun hinv ↦ hinv u⁻¹ (mul_inv_cancel₀ hu0)) }
    have hB_ne : B ≠ ⊤ := fun htop ↦ huOut (show uOut ∈ B from htop ▸ mem_top uOut)
    let UF : ValuationSubring F := A.algebraicExtension F
    have hUF_rank : UF.HasRankOne := A.hasRankOne_algebraicExtension hRank
    let _ : HenselianLocalRing UF := A.henselianLocalRing_algebraicExtension
    have hB_le_UF : B ≤ UF := by
      cases isKummer
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBpHens
        have _ : CharP K p := hcp rfl
        have _ : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
        exact le_of_artinSchreier_henselian hGalF hB_ne hUF_rank hBpHens
      · simp only [↓reduceIte] at hBpHens
        have hpF : (p : F) ≠ 0 := fun h ↦
          hpK rfl ((algebraMap K F).injective (by rw [map_natCast, h, map_zero]))
        exact le_of_kummer_henselian hpF hGalF (hfRoots rfl) hB_ne hUF_rank hBpHens
    rw [← A.comap_algebraicExtension (L := F)]
    exact hB_le_UF hxB

/-- **Parameter Elimination via Finite-Extension Interpretation**:
if a rank-one Henselian valuation subring `A` of `K` admits a finite simple extension
`K' = K(α)` with `HasDegreePGaloisExt K' p` such that either `CharP K p` or `K'` contains a
primitive `p`-th root of unity (which automatically forces `char(K) ≠ p`), and
`A.algebraicExtension K'` admits a proper nontrivial $\mathcal{L}_{\mathrm{ring}}$-definable
coarsening `W'` over `K'` (with an arbitrary finite tuple of parameters), then `A` is
$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$ (`A.IsZeroDefinable`). -/
theorem isZeroDefinable_of_finiteExt_coarsening
    {p : ℕ} [Fact p.Prime] {K K' : Type u} [_root_.Field K] [_root_.Field K'] [Algebra K K']
    [FiniteDimensional K K'] (A : ValuationSubring K) [HenselianLocalRing A]
    (hRank : A.HasRankOne)
    {α : K'} (hPrimK' : IntermediateField.adjoin K ({α} : Set K') = ⊤)
    (hGalK' : HasDegreePGaloisExt K' p)
    (hCharOrRoots : CharP K p ∨ ∃ ζ : K', IsPrimitiveRoot ζ p)
    (W' : ValuationSubring K') (hA'W' : A.algebraicExtension K' ≤ W') (hW'_ne : W' ≠ ⊤)
    (hW'_def : W'.IsRingDefinable) :
    A.IsZeroDefinable := by
  obtain ⟨_, φ, c', hφW'⟩ := hW'_def
  rcases hCharOrRoots with hcp | ⟨ζ, hζ⟩
  · exact isZeroDefinable_of_finiteExt_aux A hRank false (fun _ ↦ hcp)
      (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
      hPrimK' hGalK' φ c' W' hA'W' hW'_ne hφW'
  · have hpK' : (p : K') ≠ 0 := natCast_prime_ne_zero_of_isPrimitiveRoot hζ
    have hpK : (p : K) ≠ 0 := fun h ↦ hpK' (by rw [← map_natCast (algebraMap K K'), h, map_zero])
    exact isZeroDefinable_of_finiteExt_aux A hRank true (fun h ↦ Bool.noConfusion h)
      (fun _ ↦ hpK) (fun _ ↦ ⟨ζ, hζ⟩)
      hPrimK' hGalK' φ c' W' hA'W' hW'_ne hφW'

end PaperLib.ValuationSubring
