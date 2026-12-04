module

public import PaperLib.LinearAlgebra.Charpoly.Cyclic

import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PrimaryCentralizer
import Mathlib.Algebra.Module.PID

/-!
# Frobenius Normal Form, Polynomial Invariant Factors, and Reciprocal Inversion

This module develops polynomial invariant-factor chains, Chinese Remainder and Bézout cyclic
recombination for finitely generated torsion polynomial modules, the Frobenius (rational canonical)
normal form of endomorphisms and matrices over fields, reciprocal invariant factors for $A^{-1}$,
and concrete separation witnesses over $\mathbb{Q}$.

## Main declarations

- `Polynomial.IsPolyInvariantFactorChain`, `Polynomial.quotientSpanMulEquivProdOfCoprime`,
  `Polynomial.quotientSpanProdEquivOfCoprimeQuot`, `Polynomial.quotientSpanProdEquivGcdLcm`
- `Module.End.exists_invariantFactors_module_equiv`, `Module.End.linearEquivPiOfAEvalEquiv`,
  `Module.End.exists_invariantFactors_linearEquiv`, `Module.End.existsUnique_invariantFactors`,
  `Module.End.polyInvariantFactors`, `Module.End.exists_conj_eq_iff_polyInvariantFactors_eq`
- `Matrix.blockDiagCompanionEquiv`, `Matrix.blockDiagCompanion`, `Matrix.blockDiagCompanionFin`,
  `Matrix.det_blockDiagCompanion`, `Matrix.det_blockDiagCompanionFin`,
  `Matrix.charpoly_blockDiagCompanion`, `Matrix.charpoly_blockDiagCompanionFin`,
  `Matrix.exists_frobeniusNormalForm`
- `Polynomial.monicReverse`, `Matrix.exists_conj_companion_inv_eq_companion_monicReverse`,
  `Matrix.exists_inv_frobeniusNormalForm_of_frobeniusNormalForm`,
  `Matrix.exists_inv_frobeniusNormalForm`
- Witnesses: `Polynomial.isPolyInvariantFactorChain_X_sub_one_two_rat`,
  `Polynomial.not_isPolyInvariantFactorChain_X_sq_X_sub_one_rat`,
  `Matrix.blockDiagCompanionFin_X_sub_one_two_eq_one_rat`,
  `Matrix.not_isCyclicEnd_toLin'_one_fin_two_rat`,
  `Matrix.not_exists_conj_one_eq_companion_fin_two_rat`,
  `Matrix.blockDiagCompanionFin_X_sq_sub_two_eq_companion_rat`,
  `Matrix.isCyclicEnd_toLin'_companion_X_sq_sub_two_rat`,
  `Polynomial.monicReverse_X_sq_sub_two_rat`,
  `Matrix.exists_conj_companion_inv_X_sq_sub_two_rat`,
  `Matrix.exists_conj_blockDiagCompanionFin_inv_witness_rat`
-/

public section

open Polynomial PaperLib.Matrix

/-! ### 1. Polynomial invariant-factor chains and CRT / Bézout cyclic recombination -/

namespace Polynomial

section InvariantFactorChain

variable {R : Type*} [Semiring R]

/-- A list `p` in `R[X]` is an invariant-factor chain if every `q ∈ p` is monic with
`1 ≤ q.natDegree` and `p.IsChain (· ∣ ·)`. -/
@[expose] def IsPolyInvariantFactorChain (p : List R[X]) : Prop :=
  (∀ q ∈ p, q.Monic ∧ 1 ≤ q.natDegree) ∧ p.IsChain (· ∣ ·)

/-- Definitional unfolding of `Polynomial.IsPolyInvariantFactorChain`. -/
theorem isPolyInvariantFactorChain_def (p : List R[X]) : IsPolyInvariantFactorChain p =
    ((∀ q ∈ p, q.Monic ∧ 1 ≤ q.natDegree) ∧ p.IsChain (· ∣ ·)) := rfl

/-- Characterization of `Polynomial.IsPolyInvariantFactorChain`. -/
theorem isPolyInvariantFactorChain_iff {p : List R[X]} : IsPolyInvariantFactorChain p ↔
    (∀ q ∈ p, q.Monic ∧ 1 ≤ q.natDegree) ∧ p.IsChain (· ∣ ·) := Iff.rfl

/-- The empty list is vacuously a polynomial invariant-factor chain. -/
@[simp] theorem isPolyInvariantFactorChain_nil : IsPolyInvariantFactorChain ([] : List R[X]) :=
  ⟨by simp, .nil⟩

/-- A singleton `[q]` is a polynomial invariant-factor chain iff `q.Monic ∧ 1 ≤ q.natDegree`. -/
@[simp] theorem isPolyInvariantFactorChain_singleton_iff {q : R[X]} :
    IsPolyInvariantFactorChain [q] ↔ q.Monic ∧ 1 ≤ q.natDegree := by
  simp [isPolyInvariantFactorChain_iff]

/-- Recursive characterization of a polynomial invariant-factor chain of length at least `2`. -/
theorem isPolyInvariantFactorChain_cons_cons_iff {a b : R[X]} {l : List R[X]} :
    IsPolyInvariantFactorChain (a :: b :: l) ↔
      a.Monic ∧ 1 ≤ a.natDegree ∧ a ∣ b ∧ IsPolyInvariantFactorChain (b :: l) := by
  simp only [isPolyInvariantFactorChain_iff, List.mem_cons, forall_eq_or_imp,
    List.isChain_cons_cons]; tauto

/-- Every entry of a polynomial invariant-factor chain is monic. -/
theorem IsPolyInvariantFactorChain.monic {p : List R[X]} (hp : IsPolyInvariantFactorChain p)
    {q : R[X]} (hq : q ∈ p) : q.Monic := (hp.1 q hq).1

/-- Every entry of a polynomial invariant-factor chain has `natDegree ≥ 1`. -/
theorem IsPolyInvariantFactorChain.one_le_natDegree {p : List R[X]}
    (hp : IsPolyInvariantFactorChain p) {q : R[X]} (hq : q ∈ p) : 1 ≤ q.natDegree := (hp.1 q hq).2

/-- Every entry of a polynomial invariant-factor chain has positive `natDegree`. -/
theorem IsPolyInvariantFactorChain.natDegree_pos {p : List R[X]}
    (hp : IsPolyInvariantFactorChain p) {q : R[X]} (hq : q ∈ p) : 0 < q.natDegree :=
  Nat.zero_lt_of_lt (hp.one_le_natDegree hq)

/-- Every entry of a polynomial invariant-factor chain over a nontrivial semiring is nonzero. -/
theorem IsPolyInvariantFactorChain.ne_zero [Nontrivial R] {p : List R[X]}
    (hp : IsPolyInvariantFactorChain p) {q : R[X]} (hq : q ∈ p) : q ≠ 0 := (hp.monic hq).ne_zero

/-- Dropping the last entry preserves `IsPolyInvariantFactorChain`. -/
theorem IsPolyInvariantFactorChain.dropLast {p : List R[X]} (hp : IsPolyInvariantFactorChain p) :
    IsPolyInvariantFactorChain p.dropLast :=
  ⟨fun q hq ↦ hp.1 q (List.dropLast_subset p hq), hp.2.dropLast⟩

/-- Taking the tail preserves `IsPolyInvariantFactorChain`. -/
theorem IsPolyInvariantFactorChain.tail {p : List R[X]} (hp : IsPolyInvariantFactorChain p) :
    IsPolyInvariantFactorChain p.tail := ⟨fun q hq ↦ hp.1 q (List.mem_of_mem_tail hq), hp.2.tail⟩

/-- In a polynomial invariant-factor chain `p`, `i ≤ j` implies `p[i] ∣ p[j]`. -/
theorem IsPolyInvariantFactorChain.dvd_of_le {p : List R[X]} (hp : IsPolyInvariantFactorChain p)
    {i j : Fin p.length} (hij : i ≤ j) : p[i] ∣ p[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_rfl
  have : IsTrans R[X] (· ∣ ·) := ⟨fun _ _ _ ↦ dvd_trans⟩
  exact List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hp.2) i.1 j.1 i.2 j.2 hlt

/-- Consecutive entries of a polynomial invariant-factor chain satisfy `p[i] ∣ p[i + 1]`. -/
theorem IsPolyInvariantFactorChain.dvd_succ {p : List R[X]} (hp : IsPolyInvariantFactorChain p)
    {i : ℕ} (hi : i + 1 < p.length) : p[i] ∣ p[i + 1] :=
  hp.dvd_of_le (i := ⟨i, Nat.lt_of_succ_lt hi⟩)
    (j := ⟨i + 1, hi⟩) (Fin.mk_le_mk.mpr (Nat.le_succ i))

/-- Every entry of a nonempty polynomial invariant-factor chain divides its last entry. -/
theorem IsPolyInvariantFactorChain.dvd_getLast {p : List R[X]} (hp : IsPolyInvariantFactorChain p)
    (hne : p ≠ []) {q : R[X]} (hq : q ∈ p) : q ∣ p.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq; rw [List.getLast_eq_getElem hne]
  exact hp.dvd_of_le (i := ⟨i, hi⟩)
    (j := ⟨p.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩)
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- The product of a polynomial invariant-factor chain is monic. -/
theorem IsPolyInvariantFactorChain.monic_prod {p : List R[X]} (hp : IsPolyInvariantFactorChain p) :
    p.prod.Monic := by
  induction p with
  | nil => simp
  | cons q qs ih => rw [List.prod_cons]; exact (hp.monic List.mem_cons_self).mul (ih hp.tail)

/-- Over a nontrivial semiring, `(p.prod).natDegree = (p.map natDegree).sum`. -/
theorem IsPolyInvariantFactorChain.natDegree_prod [Nontrivial R] {p : List R[X]}
    (hp : IsPolyInvariantFactorChain p) : p.prod.natDegree = (p.map Polynomial.natDegree).sum := by
  induction p with
  | nil => simp
  | cons q qs ih =>
    have hq := hp.monic List.mem_cons_self; have hqs : IsPolyInvariantFactorChain qs := hp.tail
    rw [List.prod_cons, hq.natDegree_mul' hqs.monic_prod.ne_zero, List.map_cons,
      List.sum_cons, ih hqs]

end InvariantFactorChain

section CRT

variable {R : Type*} [CommRing R]

private lemma smul_mk_ideal {a : R[X]} (c q : R[X]) :
    c • Ideal.Quotient.mk (Ideal.span {a}) q = Ideal.Quotient.mk (Ideal.span {a}) (c * q) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

private noncomputable def qMulHom {a b : R[X]} (c : R[X]) (h : b ∣ c * a) :
    (R[X] ⧸ Ideal.span {a}) →ₗ[R[X]] (R[X] ⧸ Ideal.span {b}) :=
  Submodule.liftQ (Ideal.span {a}) (c • (Ideal.Quotient.mkₐ R[X] (Ideal.span {b})).toLinearMap)
    fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx; obtain ⟨s, hs⟩ := h
      change c • Ideal.Quotient.mk (Ideal.span {b}) (a * r) = 0
      rw [smul_mk_ideal, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨s * r, by rw [← mul_assoc, hs, mul_assoc]⟩

private lemma qMulHom_mk {a b : R[X]} (c : R[X]) (h : b ∣ c * a) (q : R[X]) :
    qMulHom c h (Ideal.Quotient.mk (Ideal.span {a}) q) =
      Ideal.Quotient.mk (Ideal.span {b}) (c * q) := smul_mk_ideal c q

/-- CRT isomorphism `R[X] ⧸ (a * b) ≃ₗ[R[X]] (R[X] ⧸ (a)) × (R[X] ⧸ (b))` for coprime `a, b`. -/
noncomputable def quotientSpanMulEquivProdOfCoprime {a b : R[X]} (hab : IsCoprime a b) :
    (R[X] ⧸ Ideal.span {a * b}) ≃ₗ[R[X]] (R[X] ⧸ Ideal.span {a}) × (R[X] ⧸ Ideal.span {b}) :=
  let e := (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm).trans
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b})
      ((Ideal.isCoprime_span_singleton_iff a b).mpr hab))
  { __ := e
    map_smul' r x := by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change e (r • Ideal.Quotient.mk (Ideal.span {a * b}) q) =
        r • e (Ideal.Quotient.mk (Ideal.span {a * b}) q)
      rw [smul_mk_ideal, show Ideal.Quotient.mk (Ideal.span {a * b}) (r * q) =
        Ideal.Quotient.mk (Ideal.span {a * b}) r * Ideal.Quotient.mk (Ideal.span {a * b}) q
        from map_mul _ r q, map_mul]
      ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd] <;>
        exact (smul_mk_ideal r q).symm }

/-- Evaluation of `Polynomial.quotientSpanMulEquivProdOfCoprime hab` on a coset `mk (a * b) q`. -/
@[simp, grind =] theorem quotientSpanMulEquivProdOfCoprime_mk {a b : R[X]} (hab : IsCoprime a b)
    (q : R[X]) :
    quotientSpanMulEquivProdOfCoprime hab (Ideal.Quotient.mk (Ideal.span {a * b}) q) =
      (Ideal.Quotient.mk (Ideal.span {a}) q, Ideal.Quotient.mk (Ideal.span {b}) q) := by
  ext <;> rfl

/-- Explicit Bézout recombination
`R[X] ⧸ (g * a') × R[X] ⧸ (g * b') ≃ₗ[R[X]] R[X] ⧸ (g) × R[X] ⧸ (g * a' * b')`
for any `g, a', b' : R[X]` with `IsCoprime a' b'`. -/
noncomputable def quotientSpanProdEquivOfCoprimeQuot {g a' b' : R[X]} (hab : IsCoprime a' b') :
    ((R[X] ⧸ Ideal.span {g * a'}) × (R[X] ⧸ Ideal.span {g * b'})) ≃ₗ[R[X]]
      ((R[X] ⧸ Ideal.span {g}) × (R[X] ⧸ Ideal.span {g * a' * b'})) :=
  let u := hab.choose; let v := hab.choose_spec.choose
  have huv : u * a' + v * b' = 1 := hab.choose_spec.choose_spec
  let α : R[X] := u * a'; let β : R[X] := v * b'
  let f₁ := qMulHom (a := g * a') (b := g) 1 ⟨a', by ring⟩
  let f₂ := qMulHom (a := g * b') (b := g) (-1) ⟨-b', by ring⟩
  let f₃ := qMulHom (a := g * a') (b := g * a' * b') β ⟨v, by dsimp [β]; ring⟩
  let f₄ := qMulHom (a := g * b') (b := g * a' * b') α ⟨u, by dsimp [α]; ring⟩
  let g₁ := qMulHom (a := g) (b := g * a') α ⟨u, by dsimp [α]; ring⟩
  let g₂ := qMulHom (a := g * a' * b') (b := g * a') 1 ⟨b', by ring⟩
  let g₃ := qMulHom (a := g) (b := g * b') (-β) ⟨-v, by dsimp [β]; ring⟩
  let g₄ := qMulHom (a := g * a' * b') (b := g * b') 1 ⟨a', by ring⟩
  { toFun := fun p ↦ (f₁ p.1 + f₂ p.2, f₃ p.1 + f₄ p.2)
    invFun := fun q ↦ (g₁ q.1 + g₂ q.2, g₃ q.1 + g₄ q.2)
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (by dsimp; rw [map_add, map_add, add_add_add_comm])
      (by dsimp; rw [map_add, map_add, add_add_add_comm])
    map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext (by dsimp; rw [map_smul, map_smul, smul_add])
      (by dsimp; rw [map_smul, map_smul, smul_add])
    left_inv := fun ⟨x, y⟩ ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine Prod.ext ?_ ?_
      · dsimp only [f₁, f₂, f₃, f₄, g₁, g₂, g₃, g₄]; simp only [qMulHom_mk, ← map_add]
        exact congrArg (Ideal.Quotient.mk _) (by linear_combination x * huv)
      · dsimp only [f₁, f₂, f₃, f₄, g₁, g₂, g₃, g₄]; simp only [qMulHom_mk, ← map_add]
        exact congrArg (Ideal.Quotient.mk _) (by linear_combination y * huv)
    right_inv := fun ⟨w, z⟩ ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine Prod.ext ?_ ?_
      · dsimp only [f₁, f₂, f₃, f₄, g₁, g₂, g₃, g₄]; simp only [qMulHom_mk, ← map_add]
        exact congrArg (Ideal.Quotient.mk _) (by linear_combination w * huv)
      · dsimp only [f₁, f₂, f₃, f₄, g₁, g₂, g₃, g₄]; simp only [qMulHom_mk, ← map_add]
        exact congrArg (Ideal.Quotient.mk _) (by linear_combination z * huv) }

end CRT

section FieldGCDLCM

private lemma exists_monic_gcd_lcm_factors {F : Type*} [Field F] {a b : F[X]}
    (ha : a.Monic) (hb : b.Monic) :
    ∃ g l a' b' : F[X], g.Monic ∧ l.Monic ∧ a'.Monic ∧ b'.Monic ∧ a = g * a' ∧ b = g * b' ∧
      l = g * a' * b' ∧ IsCoprime a' b' ∧ (∀ k : F[X], k ∣ a → k ∣ b → k ∣ g) ∧
      g ∣ a ∧ g ∣ b ∧ a ∣ l ∧ b ∣ l := by
  classical
  let g₀ := EuclideanDomain.gcd a b; have hg₀_ne : g₀ ≠ 0 :=
    fun h0 ↦ ha.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a b))
  let g := normalize g₀; have hg_mon : g.Monic := monic_normalize hg₀_ne
  have hg_assoc := associated_normalize g₀
  have hga := hg_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left a b)
  have hgb := hg_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨a', ha'⟩ := id hga; obtain ⟨b', hb'⟩ := id hgb
  have ha'_mon := hg_mon.of_mul_monic_left (ha' ▸ ha)
  have hb'_mon := hg_mon.of_mul_monic_left (hb' ▸ hb)
  obtain ⟨u, hu⟩ : IsUnit (EuclideanDomain.gcd a' b') := by
    have hgd_g : g * EuclideanDomain.gcd a' b' ∣ g := (EuclideanDomain.dvd_gcd
      (ha'.symm ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left a' b'))
      (hb'.symm ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right a' b'))).trans hg_assoc.dvd
    rcases hgd_g with ⟨q, hq⟩
    exact isUnit_iff_exists_inv.mpr ⟨q, mul_left_cancel₀ hg_mon.ne_zero (by linear_combination -hq)⟩
  have hcop : IsCoprime a' b' := by
    refine ⟨EuclideanDomain.gcdA a' b' * (↑u⁻¹ : F[X]),
      EuclideanDomain.gcdB a' b' * (↑u⁻¹ : F[X]), ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab a' b'; rw [← hu] at hab
    calc (EuclideanDomain.gcdA a' b' * (↑u⁻¹ : F[X])) * a' +
          (EuclideanDomain.gcdB a' b' * (↑u⁻¹ : F[X])) * b'
        = (a' * EuclideanDomain.gcdA a' b' + b' * EuclideanDomain.gcdB a' b') *
            (↑u⁻¹ : F[X]) := by ring
      _ = 1 := by rw [← hab]; exact Units.mul_inv u
  refine ⟨g, g * a' * b', a', b', hg_mon, (hg_mon.mul ha'_mon).mul hb'_mon, ha'_mon, hb'_mon,
    ha', hb', rfl, hcop, fun k hka hkb ↦ (EuclideanDomain.dvd_gcd hka hkb).trans hg_assoc.dvd,
    hga, hgb, ⟨b', by rw [ha']⟩, ⟨a', by rw [hb']; ring⟩⟩

/-- Over a field `F`, any two monic polynomials `a, b : F[X]` admit monic `gcd`/`lcm` factors
`g` and `l` with `g * l = a * b` and an `F[X]`-linear equivalence
`(F[X] ⧸ Ideal.span {a}) × (F[X] ⧸ Ideal.span {b}) ≃ₗ[F[X]]
  (F[X] ⧸ Ideal.span {g}) × (F[X] ⧸ Ideal.span {l})`. -/
theorem quotientSpanProdEquivGcdLcm {F : Type*} [Field F] {a b : F[X]}
    (ha : a.Monic) (hb : b.Monic) :
    ∃ g l : F[X], g.Monic ∧ l.Monic ∧ g ∣ a ∧ g ∣ b ∧ a ∣ l ∧ b ∣ l ∧
      (∀ k : F[X], k ∣ a → k ∣ b → k ∣ g) ∧ g * l = a * b ∧
      Nonempty (((F[X] ⧸ Ideal.span {a}) × (F[X] ⧸ Ideal.span {b})) ≃ₗ[F[X]]
        ((F[X] ⧸ Ideal.span {g}) × (F[X] ⧸ Ideal.span {l}))) := by
  obtain ⟨g, l, a', b', hg, hl, _, _, ha', hb', hl_eq, hcop, hmax, hga, hgb, hal, hbl⟩ :=
    exists_monic_gcd_lcm_factors ha hb
  refine ⟨g, l, hg, hl, hga, hgb, hal, hbl, hmax, ?_, ⟨?_⟩⟩
  · rw [ha', hb', hl_eq]; ring
  · rw [ha', hb', hl_eq]; exact quotientSpanProdEquivOfCoprimeQuot hcop

end FieldGCDLCM

end Polynomial

/-! ### 2. Invariant-factor decomposition and uniqueness for `Module.AEval' u` -/

namespace Module.End

section InvariantFactorDecomp

private def piConsLinearEquiv (R : Type*) [CommRing R] (a : R[X]) (l : List R[X]) :
    (∀ i : Fin (a :: l).length, R[X] ⧸ Ideal.span {(a :: l)[i]}) ≃ₗ[R[X]]
      (R[X] ⧸ Ideal.span {a}) × ∀ i : Fin l.length, R[X] ⧸ Ideal.span {l[i]} where
  toFun f := (f ⟨0, by simp⟩, fun i ↦ f i.succ); invFun p := Fin.cases p.1 p.2
  left_inv f := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by rcases p with ⟨_, _⟩; ext1 <;> rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem exists_monic_gcd_sweep {F : Type*} [Field F] (a : F[X]) (l : List F[X])
    (ha : a.Monic) (hl : ∀ q ∈ l, q.Monic) :
    ∃ (c : F[X]) (l' : List F[X]), l'.length = l.length ∧ c.Monic ∧ (∀ q ∈ l', q.Monic) ∧
      c ∣ a ∧ (∀ q ∈ l', c ∣ q) ∧
      (∀ k : F[X], k ∣ a → (∀ q ∈ l, k ∣ q) → k ∣ c ∧ ∀ q ∈ l', k ∣ q) ∧
      Nonempty (((F[X] ⧸ Ideal.span {a}) × ∀ i : Fin l.length, F[X] ⧸ Ideal.span {l[i]}) ≃ₗ[F[X]]
        ((F[X] ⧸ Ideal.span {c}) × ∀ i : Fin l'.length, F[X] ⧸ Ideal.span {l'[i]})) := by
  induction l generalizing a with
  | nil => exact ⟨a, [], rfl, ha, by simp, dvd_rfl, by simp, fun _ h _ ↦ ⟨h, by simp⟩, ⟨.refl _ _⟩⟩
  | cons b rest ih =>
    rcases List.forall_mem_cons.mp hl with ⟨hb, hrest⟩
    obtain ⟨g, ℓ, hg, hℓ, hga, hgb, hal, hbl, hg_max, _, ⟨e_pair⟩⟩ :=
      Polynomial.quotientSpanProdEquivGcdLcm ha hb
    obtain ⟨c, rest', hlen, hc, hrest', hc_dvd_g, hc_dvd_rest', hk_prop, ⟨e_rest⟩⟩ := ih g hg hrest
    refine ⟨c, ℓ :: rest', by simp [hlen], hc, List.forall_mem_cons.mpr ⟨hℓ, hrest'⟩,
      dvd_trans hc_dvd_g hga, List.forall_mem_cons.mpr
        ⟨dvd_trans hc_dvd_g (dvd_trans hgb hbl), hc_dvd_rest'⟩, fun k hka hk_all ↦ ?_, ⟨?_⟩⟩
    · rcases List.forall_mem_cons.mp hk_all with ⟨hkb, hk_rest⟩
      obtain ⟨hkc, hk_rest'⟩ := hk_prop k (hg_max k hka hkb) hk_rest
      exact ⟨hkc, List.forall_mem_cons.mpr ⟨dvd_trans hka hal, hk_rest'⟩⟩
    · exact ((LinearEquiv.refl F[X] _).prodCongr (piConsLinearEquiv F b rest)).trans <|
        (LinearEquiv.prodAssoc F[X] _ _ _).symm.trans <| (e_pair.prodCongr (.refl _ _)).trans <|
        (LinearEquiv.prodAssoc F[X] _ _ _).trans <|
        ((LinearEquiv.refl F[X] _).prodCongr (LinearEquiv.prodComm F[X] _ _)).trans <|
        (LinearEquiv.prodAssoc F[X] _ _ _).symm.trans <| (e_rest.prodCongr (.refl _ _)).trans <|
        (LinearEquiv.prodAssoc F[X] _ _ _).trans <|
        ((LinearEquiv.refl F[X] _).prodCongr (LinearEquiv.prodComm F[X] _ _)).trans <|
        (LinearEquiv.refl F[X] _).prodCongr (piConsLinearEquiv F ℓ rest').symm

private theorem exists_monic_divisibility_chain {F : Type*} [Field F] (m : ℕ) :
    ∀ (l : List F[X]), l.length = m → (∀ q ∈ l, q.Monic) →
      ∃ c : List F[X], (∀ q ∈ c, q.Monic) ∧ c.IsChain (· ∣ ·) ∧
        (∀ k : F[X], (∀ q ∈ l, k ∣ q) → ∀ y ∈ c, k ∣ y) ∧
        Nonempty ((∀ i : Fin l.length, F[X] ⧸ Ideal.span {l[i]}) ≃ₗ[F[X]]
          ∀ i : Fin c.length, F[X] ⧸ Ideal.span {c[i]}) := by
  induction m with
  | zero =>
    rintro l hlen _; obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], by simp, .nil, fun _ _ ↦ by simp, ⟨.refl _ _⟩⟩
  | succ m ih =>
    rintro (_ | ⟨a, rest⟩) hlen hl_mon
    · simp at hlen
    rcases List.forall_mem_cons.mp hl_mon with ⟨ha, hrest_mon⟩
    obtain ⟨c₁, l', hl'_len, hc₁, hl'_mon, _, hc₁_dvd_l', hk_sweep, ⟨e_sweep⟩⟩ :=
      exists_monic_gcd_sweep a rest ha hrest_mon
    obtain ⟨ctail, hctail_mon, hctail_chain, hk_tail, ⟨e_tail⟩⟩ :=
      ih l' (hl'_len.trans (Nat.succ.inj hlen)) hl'_mon
    refine ⟨c₁ :: ctail, List.forall_mem_cons.mpr ⟨hc₁, hctail_mon⟩,
      hctail_chain.cons fun y hy ↦ hk_tail c₁ hc₁_dvd_l' y (List.mem_of_mem_head? hy),
      fun k hk_all ↦ ?_, ⟨(piConsLinearEquiv F a rest).trans <| e_sweep.trans <|
        ((LinearEquiv.refl F[X] _).prodCongr e_tail).trans (piConsLinearEquiv F c₁ ctail).symm⟩⟩
    rcases List.forall_mem_cons.mp hk_all with ⟨hka, hk_rest⟩
    obtain ⟨hkc₁, hk_l'⟩ := hk_sweep k hka hk_rest
    exact List.forall_mem_cons.mpr ⟨hkc₁, hk_tail k hk_l'⟩

private theorem drop_ones_poly_chain {F : Type*} [Field F] (c : List F[X])
    (hc_mon : ∀ q ∈ c, q.Monic) (hc_chain : c.IsChain (· ∣ ·)) :
    ∃ p : List F[X], IsPolyInvariantFactorChain p ∧
      Nonempty ((∀ i : Fin c.length, F[X] ⧸ Ideal.span {c[i]}) ≃ₗ[F[X]]
        ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}) := by
  induction c with
  | nil => exact ⟨[], isPolyInvariantFactorChain_nil, ⟨.refl _ _⟩⟩
  | cons x cs ih =>
    rcases List.forall_mem_cons.mp hc_mon with ⟨hx_mon, hcs_mon⟩
    by_cases hx0 : x.natDegree = 0
    · have hx1 := Polynomial.eq_one_of_monic_natDegree_zero hx_mon hx0
      obtain ⟨p, hp, ⟨e_cs⟩⟩ := ih hcs_mon hc_chain.tail
      let _ : Unique (F[X] ⧸ Ideal.span {x}) := ⟨⟨0⟩, fun z ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hx1, Ideal.span_singleton_one]; trivial)⟩
      exact ⟨p, hp, ⟨(piConsLinearEquiv F x cs).trans (LinearEquiv.uniqueProd.trans e_cs)⟩⟩
    · have hx_ge : 1 ≤ x.natDegree := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
      have : IsTrans F[X] (· ∣ ·) := ⟨fun _ _ _ ↦ dvd_trans⟩
      refine ⟨x :: cs, ⟨List.forall_mem_cons.mpr ⟨⟨hx_mon, hx_ge⟩, fun y hy ↦ ⟨hcs_mon y hy,
        hx_ge.trans (natDegree_le_of_dvd (hc_chain.rel_cons hy) (hcs_mon y hy).ne_zero)⟩⟩,
        hc_chain⟩, ⟨.refl _ _⟩⟩

private lemma quotEquivOfEq_pi_apply {R α : Type*} [CommRing R] (I : α → Ideal R)
    (f : ∀ a, R ⧸ I a) {a b : α} (h : a = b) {J : Ideal R} (hm : I a = J) (hm' : J = I b) :
    (Submodule.quotEquivOfEq J (I b) hm') ((Submodule.quotEquivOfEq (I a) J hm) (f a)) = f b := by
  subst h; subst hm; rcases Ideal.Quotient.mk_surjective (f a) with ⟨q, hq⟩; rw [← hq]; rfl

/-- `Module.AEval' u` for a finite-dimensional endomorphism `u : Module.End F V` admits an
invariant-factor chain `p` with `(p.map natDegree).sum = finrank F V`, `p.prod = u.charpoly`,
and `Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}`. -/
theorem exists_invariantFactors_module_equiv {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (u : End F V) :
    ∃ p : List F[X], Polynomial.IsPolyInvariantFactorChain p ∧
      (p.map Polynomial.natDegree).sum = Module.finrank F V ∧ p.prod = u.charpoly ∧
      Nonempty (Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}) := by
  classical
  have hTors : Module.IsTorsion F[X] (Module.AEval' u) := fun m ↦ by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of u).surjective m
    refine ⟨⟨u.charpoly, mem_nonZeroDivisors_of_ne_zero (LinearMap.charpoly_monic u).ne_zero⟩, ?_⟩
    change u.charpoly • Module.AEval'.of u v = 0
    have hch : Polynomial.aeval u u.charpoly • v = 0 := by
      change (Polynomial.aeval u u.charpoly) v = 0
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    rw [← Module.AEval.of_aeval_smul, hch, map_zero]
  obtain ⟨ι, hFin, p₀, hp₀, exp, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion (R := F[X]) hTors
  let _ : Fintype ι := hFin; let σ := Fintype.equivFin ι
  let m : ι → F[X] := fun i ↦ normalize (p₀ i ^ exp i)
  have hm_mon : ∀ i, (m i).Monic := fun i ↦ monic_normalize (pow_ne_zero (exp i) (hp₀ i).ne_zero)
  have hm_span : ∀ i, (F[X] ∙ p₀ i ^ exp i) = Ideal.span {m i} := fun i ↦ by
    rw [Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton]
    exact associated_normalize _
  let l := List.ofFn fun j : Fin (Fintype.card ι) ↦ m (σ.symm j)
  have hl_mon : ∀ q ∈ l, q.Monic := fun q hq ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq; exact hm_mon (σ.symm j)
  have hget (j : Fin l.length) : (F[X] ∙ p₀ (σ.symm (Fin.cast List.length_ofFn j)) ^
      exp (σ.symm (Fin.cast List.length_ofFn j))) = Ideal.span {l[j]} := by
    rw [hm_span]; congr 2; simp only [l, List.getElem_ofFn, Fin.getElem_fin]; rfl
  have hput (i : ι) : Ideal.span {l[Fin.cast List.length_ofFn.symm (σ i)]} =
      (F[X] ∙ p₀ i ^ exp i) := by rw [hm_span]; congr 2; simp [l]
  let e1 : Module.AEval' u ≃ₗ[F[X]] ∀ j : Fin l.length, F[X] ⧸ Ideal.span {l[j]} :=
    eDS.trans <| (DirectSum.linearEquivFunOnFintype F[X] ι _).trans <|
      { toFun := fun f j ↦
          Submodule.quotEquivOfEq _ _ (hget j) (f (σ.symm (Fin.cast List.length_ofFn j)))
        invFun := fun g i ↦
          Submodule.quotEquivOfEq _ _ (hput i) (g (Fin.cast List.length_ofFn.symm (σ i)))
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, map_smul]; rfl
        left_inv := fun f ↦ funext fun i ↦ quotEquivOfEq_pi_apply _ f (σ.symm_apply_apply i) _ _
        right_inv := fun g ↦ funext fun j ↦ quotEquivOfEq_pi_apply
          (fun k : Fin l.length ↦ Ideal.span {l[k]}) g (Fin.ext (by simp)) _ _ }
  obtain ⟨c, hc_mon, hc_chain, _, ⟨e2⟩⟩ := exists_monic_divisibility_chain l.length l rfl hl_mon
  obtain ⟨p, hp, ⟨e3⟩⟩ := drop_ones_poly_chain c hc_mon hc_chain
  let eMod := e1.trans (e2.trans e3); let eV := (Module.AEval'.of u).trans (eMod.restrictScalars F)
  have hfd : ∀ i : Fin p.length, FiniteDimensional F (F[X] ⧸ Ideal.span {p[i]}) := fun i ↦
    (hp.monic (List.getElem_mem i.2)).finite_quotient
  have hfin : (p.map Polynomial.natDegree).sum = Module.finrank F V := by
    rw [eV.finrank_eq, Module.finrank_pi_fintype, ← Fin.sum_univ_fun_getElem p Polynomial.natDegree]
    exact Finset.sum_congr rfl fun i _ ↦ (finrank_quotient_span_eq_natDegree).symm
  have hconj : eV.conj u =
      LinearMap.piMap fun i : Fin p.length ↦ PaperLib.Polynomial.mulXLinearMap p[i] :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      change eMod (Module.AEval'.of u (u ((Module.AEval'.of u).symm (eMod.symm x)))) i =
        PaperLib.Polynomial.mulXLinearMap p[i] (x i)
      rw [← Module.AEval'.of_symm_X_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
        eMod.apply_symm_apply, Pi.smul_apply]; rfl
  have hprod : p.prod = u.charpoly := by
    rw [← eV.charpoly_conj u, hconj, LinearMap.charpoly_piMap, ← Fin.prod_univ_getElem p]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hqi_mon : p[i].Monic := hp.monic (List.getElem_mem i.2)
    rw [← (PaperLib.Polynomial.quotientSpanEquivFin hqi_mon).charpoly_conj,
      PaperLib.Polynomial.conj_quotientSpanEquivFin_mulXLinearMap hqi_mon,
      Matrix.charpoly_mulVecLin,
      PaperLib.Matrix.charpoly_companion hqi_mon
        (Polynomial.degree_eq_natDegree hqi_mon.ne_zero)]; rfl
  exact ⟨p, hp, hfin, hprod, ⟨eMod⟩⟩

/-- Canonical equivalence `V ≃ₗ[F] ∀ i, F[X] ⧸ Ideal.span {p[i]}` from an `AEval'` equiv. -/
noncomputable def linearEquivPiOfAEvalEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u : End F V} {p : List F[X]}
    (e : Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}) :
    V ≃ₗ[F] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]} :=
  (Module.AEval'.of u).trans (e.restrictScalars F)

/-- `linearEquivPiOfAEvalEquiv e` intertwines `u` with coordinatewise `X`-multiplication. -/
@[simp, grind =] theorem linearEquivPiOfAEvalEquiv_apply_endo {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u : End F V} {p : List F[X]}
    (e : Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]})
    (v : V) (i : Fin p.length) : linearEquivPiOfAEvalEquiv e (u v) i =
      Ideal.Quotient.mk (Ideal.span {p[i]}) (X : F[X]) * linearEquivPiOfAEvalEquiv e v i := by
  change e (Module.AEval'.of u (u v)) i =
    Ideal.Quotient.mk (Ideal.span {p[i]}) (X : F[X]) * e (Module.AEval'.of u v) i
  rw [← Module.AEval'.X_smul_of, LinearEquiv.map_smul, Pi.smul_apply, Algebra.smul_def]; rfl

/-- Existence of an invariant-factor chain `p` and `F`-linear equivalence intertwining `u` with
`(X : F[X])`-multiplication. -/
theorem exists_invariantFactors_linearEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) :
    ∃ (p : List F[X]) (e : V ≃ₗ[F] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}),
      Polynomial.IsPolyInvariantFactorChain p ∧
      (p.map Polynomial.natDegree).sum = Module.finrank F V ∧ p.prod = u.charpoly ∧
      ∀ (v : V) (i : Fin p.length), e (u v) i = (X : F[X]) • e v i := by
  obtain ⟨p, hp, hdeg, hprod, ⟨e⟩⟩ := exists_invariantFactors_module_equiv u
  refine ⟨p, linearEquivPiOfAEvalEquiv e, hp, hdeg, hprod, fun v i ↦ ?_⟩
  rw [linearEquivPiOfAEvalEquiv_apply_endo e v i, Algebra.smul_def]; rfl

private noncomputable def monicGcd {F : Type*} [Field F] [DecidableEq F] (a b : F[X]) : F[X] :=
  normalize (EuclideanDomain.gcd a b)

private lemma monicGcd_spec {F : Type*} [Field F] [DecidableEq F] {m d : F[X]}
    (hm : m.Monic) (hd : d.Monic) : (monicGcd m d).Monic ∧ monicGcd m d ∣ m ∧
      monicGcd m d ∣ d ∧ (∀ k : F[X], k ∣ m → k ∣ d → k ∣ monicGcd m d) := by
  obtain ⟨g, _, _, _, hg_mon, _, _, _, _, _, _, _, hg_max, hgm, hgd, _, _⟩ :=
    Polynomial.exists_monic_gcd_lcm_factors hm hd
  have hne : EuclideanDomain.gcd m d ≠ 0 :=
    fun h0 ↦ hm.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left m d))
  have heq : monicGcd m d = g := eq_of_monic_of_associated (monic_normalize hne) hg_mon
    ((associated_normalize _).symm.trans (associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hgm hgd)
      (hg_max _ (EuclideanDomain.gcd_dvd_left m d) (EuclideanDomain.gcd_dvd_right m d))).symm)
  rw [heq]; exact ⟨hg_mon, hgm, hgd, hg_max⟩

private lemma finrank_ker_aeval_mulX_eq_natDegree_monicGcd {F : Type*} [Field F] [DecidableEq F]
    {m d : F[X]} (hm : m.Monic) (hd : d.Monic) :
    Module.finrank F (LinearMap.ker (aeval (PaperLib.Polynomial.mulXLinearMap d) m)) =
      (monicGcd m d).natDegree := by
  obtain ⟨g, _, m', d', hg_mon, _, _, hd'_mon, hm', hd', _, hcop, hg_max, hgm, hgd, _, _⟩ :=
    Polynomial.exists_monic_gcd_lcm_factors hm hd
  have hs := monicGcd_spec hm hd
  rw [eq_of_monic_of_associated hs.1 hg_mon
    (associated_of_dvd_dvd (hg_max _ hs.2.1 hs.2.2.1) (hs.2.2.2 _ hgm hgd))]
  have := hd.finite_quotient; have := hg_mon.finite_quotient
  let toKer : F[X] →ₗ[F] LinearMap.ker (aeval (PaperLib.Polynomial.mulXLinearMap d) m) :=
    { toFun := fun r ↦ ⟨Ideal.Quotient.mk (Ideal.span {d}) (d' * r), by
        rw [LinearMap.mem_ker, PaperLib.Polynomial.aeval_mulXLinearMap_apply, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton.mpr ⟨m' * r, by rw [hd', hm']; ring⟩⟩
      map_add' := fun r s ↦ Subtype.ext (congrArg (Ideal.Quotient.mk _) (mul_add d' r s))
      map_smul' := fun c r ↦ Subtype.ext (by
        change Ideal.Quotient.mk _ (d' * (c • r)) = c • Ideal.Quotient.mk _ (d' * r)
        rw [Polynomial.smul_eq_C_mul, show d' * (C c * r) = c • (d' * r) by
          rw [Polynomial.smul_eq_C_mul]; ring]
        exact Submodule.Quotient.mk_smul (Ideal.span {d}) c (d' * r)) }
  let Φ : (F[X] ⧸ Ideal.span {g}) →ₗ[F]
      LinearMap.ker (aeval (PaperLib.Polynomial.mulXLinearMap d) m) :=
    (Submodule.liftQ ((Ideal.span {g}).restrictScalars F) toKer fun r hr ↦ by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨s, by rw [hd']; ring⟩))).comp
      (Submodule.Quotient.restrictScalarsEquiv F (Ideal.span {g})).symm.toLinearMap
  have hbij : Function.Bijective Φ := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ ?_), fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker, Subtype.ext_iff] at hx
      change Ideal.Quotient.mk (Ideal.span {d}) (d' * r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hd'] at hx
      obtain ⟨s, hs⟩ := hx; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨s, mul_left_cancel₀ hd'_mon.ne_zero (by linear_combination hs)⟩)
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker, PaperLib.Polynomial.aeval_mulXLinearMap_apply, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, hd', hm'] at hy
      obtain ⟨s, hs⟩ := hy
      obtain ⟨r, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨s, mul_left_cancel₀ hg_mon.ne_zero
        (calc g * (m' * q) = g * m' * q := (mul_assoc g m' q).symm
          _ = g * d' * s := hs
          _ = g * (d' * s) := mul_assoc g d' s)⟩
      refine ⟨Ideal.Quotient.mk (Ideal.span ({g} : Set F[X])) r, Subtype.ext ?_⟩
      change Ideal.Quotient.mk (Ideal.span {d}) (d' * r) = _; rfl
  rw [← (LinearEquiv.ofBijective Φ hbij).finrank_eq, finrank_quotient_span_eq_natDegree]

private theorem sum_natDegree_monicGcd_eq_finrank_ker {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {u : End F V} {p : List F[X]}
    (hp : Polynomial.IsPolyInvariantFactorChain p)
    (e : Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]})
    {m : F[X]} (hm : m.Monic) : (∑ i : Fin p.length, (monicGcd m p[i]).natDegree) =
      Module.finrank F (LinearMap.ker (aeval u m)) := by
  let eV := linearEquivPiOfAEvalEquiv e
  let kerEquiv : LinearMap.ker (aeval u m) ≃ₗ[F]
      ∀ i : Fin p.length, LinearMap.ker (aeval (PaperLib.Polynomial.mulXLinearMap p[i]) m) :=
    { toFun := fun ⟨v, hv⟩ i ↦ ⟨eV v i, by
        rw [LinearMap.mem_ker, PaperLib.Polynomial.aeval_mulXLinearMap_apply]
        have hvm := congrArg (fun x : V ↦ eV x i) (LinearMap.mem_ker.mp hv)
        have h1 : eV (aeval u m v) i = m • eV v i := by
          change e (Module.AEval'.of u (aeval u m • v)) i = m • e (Module.AEval'.of u v) i
          rw [Module.AEval.of_aeval_smul, LinearEquiv.map_smul, Pi.smul_apply]
        rwa [h1, map_zero, Pi.zero_apply] at hvm⟩
      invFun := fun w ↦ ⟨eV.symm fun i ↦ (w i).1, by
        rw [LinearMap.mem_ker]; apply eV.injective; ext i
        have h1 : eV (aeval u m (eV.symm fun j ↦ (w j).1)) i = m • (w i).1 := by
          change e (Module.AEval'.of u (aeval u m • _)) i = _
          rw [Module.AEval.of_aeval_smul, LinearEquiv.map_smul, Pi.smul_apply]
          change m • eV (eV.symm fun j ↦ (w j).1) i = _; rw [eV.apply_symm_apply]
        rw [h1, map_zero, Pi.zero_apply]
        exact (LinearMap.mem_ker.mp (w i).2).symm ▸
          (PaperLib.Polynomial.aeval_mulXLinearMap_apply p[i] m (w i).1).symm⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eV.symm_apply_apply v)
      right_inv := fun w ↦ funext fun i ↦ Subtype.ext (by
        change eV (eV.symm fun j ↦ (w j).1) i = (w i).1; rw [eV.apply_symm_apply]) }
  have : ∀ i : Fin p.length,
      FiniteDimensional F (LinearMap.ker (aeval (PaperLib.Polynomial.mulXLinearMap p[i]) m)) :=
    fun i ↦ by
    have := (hp.monic (List.getElem_mem i.2)).finite_quotient; infer_instance
  rw [kerEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦
    (finrank_ker_aeval_mulX_eq_natDegree_monicGcd hm (hp.monic (List.getElem_mem i.2))).symm

private lemma list_sum_natDegree_monicGcd_eq_self {F : Type*} [Field F] [DecidableEq F]
    {p : List F[X]} (hp : Polynomial.IsPolyInvariantFactorChain p) {m : F[X]} (hm : m.Monic)
    (hdvd : ∀ q ∈ p, q ∣ m) :
    (∑ i : Fin p.length, (monicGcd m p[i]).natDegree) = (p.map Polynomial.natDegree).sum := by
  rw [← Fin.sum_univ_fun_getElem p Polynomial.natDegree]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := monicGcd_spec hm (hp.monic (List.getElem_mem i.2))
  have heq := eq_of_monic_of_associated hs.1 (hp.monic (List.getElem_mem i.2))
    (associated_of_dvd_dvd hs.2.2.1 (hs.2.2.2 _ (hdvd _ (List.getElem_mem i.2)) dvd_rfl))
  simp only [Fin.getElem_fin]; rw [heq]

private lemma last_dvd_of_sum_natDegree_monicGcd_step {F : Type*} [Field F] [DecidableEq F]
    {lx ly : List F[X]} {x y : F[X]} (hlx : Polynomial.IsPolyInvariantFactorChain (lx ++ [x]))
    (hly : Polynomial.IsPolyInvariantFactorChain (ly ++ [y])) (hx_dvd : ∀ q ∈ lx ++ [x], q ∣ x)
    (hy_dvd : ∀ q ∈ ly ++ [y], q ∣ y)
    (hsum : ∀ m : F[X], m.Monic →
      (∑ i : Fin (lx ++ [x]).length, (monicGcd m (lx ++ [x])[i]).natDegree) =
        ∑ j : Fin (ly ++ [y]).length, (monicGcd m (ly ++ [y])[j]).natDegree) : y ∣ x := by
  have hx_mon := hlx.monic (List.mem_append_right lx (List.mem_singleton_self x))
  have hy_mon := hly.monic (List.mem_append_right ly (List.mem_singleton_self y))
  have htot : ((lx ++ [x]).map Polynomial.natDegree).sum =
      ((ly ++ [y]).map Polynomial.natDegree).sum := by
    have h := hsum (x * y) (hx_mon.mul hy_mon)
    rwa [list_sum_natDegree_monicGcd_eq_self hlx (hx_mon.mul hy_mon)
        fun q hq ↦ dvd_mul_of_dvd_left (hx_dvd q hq) y,
      list_sum_natDegree_monicGcd_eq_self hly (hx_mon.mul hy_mon)
        fun q hq ↦ dvd_mul_of_dvd_right (hy_dvd q hq) x] at h
  have ha := hsum x hx_mon
  rw [list_sum_natDegree_monicGcd_eq_self hlx hx_mon hx_dvd, htot,
    ← Fin.sum_univ_fun_getElem (ly ++ [y]) Polynomial.natDegree] at ha
  have hle : ∀ j : Fin (ly ++ [y]).length,
      (monicGcd x (ly ++ [y])[j]).natDegree ≤ (ly ++ [y])[j].natDegree := fun j ↦
    natDegree_le_of_dvd (monicGcd_spec hx_mon (hly.monic (List.getElem_mem j.2))).2.2.1
      (hly.ne_zero (List.getElem_mem j.2))
  let jlast : Fin (ly ++ [y]).length := ⟨ly.length, by simp⟩
  have hy_le : y.natDegree ≤ (monicGcd x y).natDegree := by
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (ly ++ [y]).length ↦ (monicGcd x (ly ++ [y])[j]).natDegree)
      (Finset.mem_univ jlast)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin (ly ++ [y]).length ↦ (ly ++ [y])[j].natDegree) (Finset.mem_univ jlast)
    have hrest := Finset.sum_le_sum (s := Finset.univ.erase jlast) fun j _ ↦ hle j
    rw [show (ly ++ [y])[jlast] = y by simp [jlast]] at hsplit1 hsplit2
    simp only [Fin.getElem_fin] at ha hsplit1 hsplit2 hrest; omega
  have hs := monicGcd_spec hx_mon hy_mon
  exact (eq_of_monic_of_dvd_of_natDegree_le hs.1 hy_mon hs.2.2.1 hy_le) ▸ hs.2.1

private theorem eq_of_forall_sum_natDegree_monicGcd_eq {F : Type*} [Field F] [DecidableEq F] :
    ∀ {l₁ l₂ : List F[X]}, Polynomial.IsPolyInvariantFactorChain l₁ →
      Polynomial.IsPolyInvariantFactorChain l₂ →
      (∀ m : F[X], m.Monic → (∑ i : Fin l₁.length, (monicGcd m l₁[i]).natDegree) =
          ∑ j : Fin l₂.length, (monicGcd m l₂[j]).natDegree) → l₁ = l₂ := by
  intro l₁; induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ _ hl₂ hsum; have h1 := hsum l₂.prod hl₂.monic_prod
    have hl2s := list_sum_natDegree_monicGcd_eq_self hl₂ hl₂.monic_prod fun q hq ↦ List.dvd_prod hq
    have h0 : (∑ i : Fin ([] : List F[X]).length, (monicGcd l₂.prod [][i]).natDegree) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    rw [h0, hl2s] at h1
    cases l₂ with
    | nil => rfl
    | cons b bs => have hb := hl₂.one_le_natDegree List.mem_cons_self; simp at h1; omega
  | append_singleton init a ih =>
    intro l₂ hl₁ hl₂ hsum
    have hne₁ : init ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil a [])
    have hdvd₁ : ∀ q ∈ init ++ [a], q ∣ a := fun q hq ↦ by simpa using hl₁.dvd_getLast hne₁ hq
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨init₂, b, rfl⟩
    · have h1 := hsum (init ++ [a]).prod hl₁.monic_prod
      have hl1s :=
        list_sum_natDegree_monicGcd_eq_self hl₁ hl₁.monic_prod fun q hq ↦ List.dvd_prod hq
      have h0 : (∑ j : Fin ([] : List F[X]).length,
          (monicGcd (init ++ [a]).prod [][j]).natDegree) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
      rw [hl1s, h0, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h1
      have := hl₁.one_le_natDegree (List.mem_append_right init (List.mem_singleton_self a)); omega
    · rw [List.concat_eq_append] at hl₂ hsum ⊢
      have hne₂ : init₂ ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])
      have hdvd₂ : ∀ q ∈ init₂ ++ [b], q ∣ b := fun q hq ↦ by simpa using hl₂.dvd_getLast hne₂ hq
      have hba := last_dvd_of_sum_natDegree_monicGcd_step hl₁ hl₂ hdvd₁ hdvd₂ hsum
      have hab := last_dvd_of_sum_natDegree_monicGcd_step hl₂ hl₁ hdvd₂ hdvd₁
        fun m hm ↦ (hsum m hm).symm
      obtain rfl : a = b := eq_of_monic_of_associated
        (hl₁.monic (List.mem_append_right init (List.mem_singleton_self a)))
        (hl₂.monic (List.mem_append_right init₂ (List.mem_singleton_self b)))
        (associated_of_dvd_dvd hab hba)
      refine congrArg (· ++ [a]) (ih (by simpa using hl₁.dropLast) (by simpa using hl₂.dropLast)
        fun m hm ↦ ?_)
      have hm_eq := hsum m hm
      have hsplit : ∀ lx : List F[X],
          (∑ i : Fin (lx ++ [a]).length, (monicGcd m (lx ++ [a])[i]).natDegree) =
            (∑ i : Fin lx.length, (monicGcd m lx[i]).natDegree) + (monicGcd m a).natDegree :=
        fun lx ↦ by
          simp only [Fin.getElem_fin,
            Fin.sum_univ_fun_getElem (lx ++ [a]) (fun q ↦ (monicGcd m q).natDegree),
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            ← Fin.sum_univ_fun_getElem lx (fun q ↦ (monicGcd m q).natDegree)]
      rw [hsplit init, hsplit init₂] at hm_eq; omega

/-- **Existence and uniqueness of canonical polynomial invariant factors**: every endomorphism
`u : Module.End F V` admits a unique invariant-factor chain `p` with `Module.AEval' u`
`F[X]`-linearly equivalent to `∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}`. -/
theorem existsUnique_invariantFactors {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) :
    ∃! p : List F[X], Polynomial.IsPolyInvariantFactorChain p ∧
      Nonempty (Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}) := by
  classical
  obtain ⟨p, hp, _, _, ⟨e⟩⟩ := exists_invariantFactors_module_equiv u
  refine ⟨p, ⟨hp, ⟨e⟩⟩, fun p' ⟨hp', ⟨e'⟩⟩ ↦ eq_of_forall_sum_natDegree_monicGcd_eq hp' hp
    fun m hm ↦ ?_⟩
  rw [sum_natDegree_monicGcd_eq_finrank_ker hp' e' hm,
    sum_natDegree_monicGcd_eq_finrank_ker hp e hm]

/-- The canonical polynomial invariant-factor chain of `u : Module.End F V`. -/
@[expose] noncomputable def polyInvariantFactors {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (u : End F V) : List F[X] :=
  (existsUnique_invariantFactors u).choose

/-- Definitional unfolding of `Module.End.polyInvariantFactors`. -/
theorem polyInvariantFactors_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) :
    polyInvariantFactors u = (existsUnique_invariantFactors u).choose := rfl

/-- `Module.End.polyInvariantFactors u` is a polynomial invariant-factor chain. -/
theorem isPolyInvariantFactorChain_invariantFactors {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (u : End F V) :
    Polynomial.IsPolyInvariantFactorChain (polyInvariantFactors u) :=
  (existsUnique_invariantFactors u).choose_spec.1.1

/-- `Module.AEval' u` is equivalent to the product of cyclic quotients for
`polyInvariantFactors u`. -/
theorem nonempty_aevalEquiv_invariantFactors {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) : Nonempty (Module.AEval' u ≃ₗ[F[X]]
      ∀ i : Fin (polyInvariantFactors u).length, F[X] ⧸ Ideal.span {(polyInvariantFactors u)[i]}) :=
  (existsUnique_invariantFactors u).choose_spec.1.2

/-- Characterization of `Module.End.polyInvariantFactors u`. -/
theorem polyInvariantFactors_eq_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {u : End F V} {p : List F[X]} : polyInvariantFactors u = p ↔
      Polynomial.IsPolyInvariantFactorChain p ∧
        Nonempty (Module.AEval' u ≃ₗ[F[X]] ∀ i : Fin p.length, F[X] ⧸ Ideal.span {p[i]}) :=
  ⟨fun h ↦ h ▸ ⟨isPolyInvariantFactorChain_invariantFactors u,
      nonempty_aevalEquiv_invariantFactors u⟩,
    fun h ↦ ((existsUnique_invariantFactors u).choose_spec.2 p h).symm⟩

/-- The product of the invariant factors of `u` equals `u.charpoly`. -/
@[simp] theorem prod_invariantFactors {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) : (polyInvariantFactors u).prod = u.charpoly := by
  obtain ⟨p, hp, _, hprod, ⟨e⟩⟩ := exists_invariantFactors_module_equiv u
  rw [polyInvariantFactors_eq_iff.mpr ⟨hp, ⟨e⟩⟩, hprod]

/-- The sum of the degrees of the invariant factors of `u` equals `Module.finrank F V`. -/
theorem sum_natDegree_invariantFactors {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (u : End F V) :
    ((polyInvariantFactors u).map Polynomial.natDegree).sum = Module.finrank F V := by
  obtain ⟨p, hp, hdeg, _, ⟨e⟩⟩ := exists_invariantFactors_module_equiv u
  rw [polyInvariantFactors_eq_iff.mpr ⟨hp, ⟨e⟩⟩, hdeg]

/-- Conjugating an endomorphism preserves `Module.End.polyInvariantFactors`. -/
theorem polyInvariantFactors_conj {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (e : V ≃ₗ[F] W) (u : End F V) : polyInvariantFactors (e.conj u) = polyInvariantFactors u := by
  obtain ⟨eu⟩ := nonempty_aevalEquiv_invariantFactors u
  have hAE := LinearEquiv.ofAEval (e.conj u) (e.symm.trans (Module.AEval'.of u)) fun w ↦ by
    change Module.AEval'.of u (e.symm (e.conj u w)) = (X : F[X]) • Module.AEval'.of u (e.symm w)
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.symm_apply_apply, Module.AEval'.X_smul_of]; rfl
  exact polyInvariantFactors_eq_iff.mpr
    ⟨isPolyInvariantFactorChain_invariantFactors u, ⟨hAE.trans eu⟩⟩

/-- **Invariant-factor conjugacy theorem**: endomorphisms are conjugate iff their
`polyInvariantFactors` agree. -/
theorem exists_conj_eq_iff_polyInvariantFactors_eq {F V₁ V₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] {u₁ : End F V₁} {u₂ : End F V₂} :
    (∃ e : V₁ ≃ₗ[F] V₂, e.conj u₁ = u₂) ↔ polyInvariantFactors u₁ = polyInvariantFactors u₂ := by
  refine ⟨fun ⟨e, he⟩ ↦ by rw [← he, polyInvariantFactors_conj], fun h ↦ ?_⟩
  obtain ⟨e₁⟩ := nonempty_aevalEquiv_invariantFactors u₁
  obtain ⟨e₂⟩ := (polyInvariantFactors_eq_iff (u := u₂)).mp h.symm |>.2
  let eV₁ := linearEquivPiOfAEvalEquiv e₁; let eV₂ := linearEquivPiOfAEvalEquiv e₂
  refine ⟨eV₁.trans eV₂.symm, LinearMap.ext fun w ↦ eV₂.injective <| funext fun i ↦ ?_⟩
  change eV₂ (eV₂.symm (eV₁ (u₁ (eV₁.symm (eV₂ w))))) i = eV₂ (u₂ w) i
  rw [eV₂.apply_symm_apply, linearEquivPiOfAEvalEquiv_apply_endo, eV₁.apply_symm_apply,
    linearEquivPiOfAEvalEquiv_apply_endo]

end InvariantFactorDecomp

end Module.End

/-! ### 3. Block-diagonal companion matrices and Frobenius normal form for matrices -/

namespace Matrix

section BlockDiagCompanion

/-- Reindexing equivalence between `Σ i : Fin p.length, Fin (p[i].natDegree)` and `Fin n`. -/
@[expose] def blockDiagCompanionEquiv {R : Type*} [Semiring R] (p : List R[X]) {n : ℕ}
    (h : (p.map Polynomial.natDegree).sum = n) :
    (Σ i : Fin p.length, Fin (p[i].natDegree)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr ((Fin.sum_univ_fun_getElem p Polynomial.natDegree).trans h))

/-- Dependent block-diagonal companion matrix of `p : List R[X]`. -/
@[expose] def blockDiagCompanion {R : Type*} [Ring R] (p : List R[X]) :
    Matrix (Σ i : Fin p.length, Fin (p[i].natDegree))
      (Σ i : Fin p.length, Fin (p[i].natDegree)) R :=
  Matrix.blockDiagonal' fun i : Fin p.length ↦ PaperLib.Matrix.companion (p[i].natDegree) p[i]

/-- Definitional unfolding of `Matrix.blockDiagCompanion`. -/
theorem blockDiagCompanion_def {R : Type*} [Ring R] (p : List R[X]) : blockDiagCompanion p =
    Matrix.blockDiagonal' fun i : Fin p.length ↦
      PaperLib.Matrix.companion (p[i].natDegree) p[i] := rfl

/-- Diagonal block entry evaluation of `Matrix.blockDiagCompanion`. -/
@[simp, grind =] theorem blockDiagCompanion_apply_eq {R : Type*} [Ring R] (p : List R[X])
    (i : Fin p.length) (r s : Fin (p[i].natDegree)) :
    blockDiagCompanion p ⟨i, r⟩ ⟨i, s⟩ = PaperLib.Matrix.companion (p[i].natDegree) p[i] r s :=
  Matrix.blockDiagonal'_apply_eq
    (fun k : Fin p.length ↦ PaperLib.Matrix.companion (p[k].natDegree) p[k])
    i r s

/-- Off-diagonal block entry evaluation of `Matrix.blockDiagCompanion`. -/
@[simp, grind =] theorem blockDiagCompanion_apply_ne {R : Type*} [Ring R] (p : List R[X])
    {i j : Fin p.length} (hij : i ≠ j) (r : Fin (p[i].natDegree)) (s : Fin (p[j].natDegree)) :
    blockDiagCompanion p ⟨i, r⟩ ⟨j, s⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne
    (fun k : Fin p.length ↦ PaperLib.Matrix.companion (p[k].natDegree) p[k])
    r s hij

/-- `Fin n`-indexed block-diagonal companion matrix of `p : List R[X]`. -/
@[expose] def blockDiagCompanionFin {R : Type*} [Ring R] (p : List R[X]) {n : ℕ}
    (h : (p.map Polynomial.natDegree).sum = n) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex (blockDiagCompanionEquiv p h) (blockDiagCompanionEquiv p h) (blockDiagCompanion p)

/-- Definitional unfolding of `Matrix.blockDiagCompanionFin`. -/
theorem blockDiagCompanionFin_def {R : Type*} [Ring R] (p : List R[X]) {n : ℕ}
    (h : (p.map Polynomial.natDegree).sum = n) : blockDiagCompanionFin p h =
    Matrix.reindex (blockDiagCompanionEquiv p h) (blockDiagCompanionEquiv p h)
      (blockDiagCompanion p) := rfl

/-- Entry evaluation of `Matrix.blockDiagCompanionFin` via `Matrix.blockDiagCompanionEquiv`. -/
@[simp, grind =] theorem blockDiagCompanionFin_apply_equiv {R : Type*} [Ring R] (p : List R[X])
    {n : ℕ} (h : (p.map Polynomial.natDegree).sum = n)
    (x y : Σ i : Fin p.length, Fin (p[i].natDegree)) :
    blockDiagCompanionFin p h (blockDiagCompanionEquiv p h x) (blockDiagCompanionEquiv p h y) =
      blockDiagCompanion p x y := by simp [blockDiagCompanionFin]

/-- For a singleton `[q]` with `q.natDegree = n`, `blockDiagCompanionFin [q] h = companion n q`. -/
theorem blockDiagCompanionFin_singleton {R : Type*} [Ring R] (q : R[X]) {n : ℕ}
    (h : ([q].map Polynomial.natDegree).sum = n) :
    blockDiagCompanionFin [q] h = PaperLib.Matrix.companion n q := by
  have hdeg : q.natDegree = n := by simpa using h
  subst hdeg; ext i j
  have h_eq : ∀ k : Fin q.natDegree,
      blockDiagCompanionEquiv [q] h ⟨(0 : Fin ([q] : List R[X]).length), k⟩ = k := fun k ↦ by
    ext; simp only [blockDiagCompanionEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply, Fin.val_zero]
    rw [Finset.sum_eq_zero (fun x _ ↦ Fin.elim0 x), zero_add]
  have h1 := blockDiagCompanion_apply_eq [q] 0 i j
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_singleton] at h1
  conv_lhs => rw [← h_eq i, ← h_eq j, blockDiagCompanionFin_apply_equiv]
  exact h1

private lemma reindex_companion {R : Type*} [Ring R] {m k : ℕ} (h : m = k) (q : R[X]) :
    Matrix.reindex (finCongr h) (finCongr h) (PaperLib.Matrix.companion m q) =
      PaperLib.Matrix.companion k q := by
  subst h; ext a b; simp [PaperLib.Matrix.companion_apply]

/-- Determinant of `Matrix.blockDiagCompanion p` as the product of block determinants. -/
theorem det_blockDiagCompanion {R : Type*} [CommRing R] (p : List R[X]) :
    (blockDiagCompanion p).det =
      ∏ i : Fin p.length, (PaperLib.Matrix.companion (p[i].natDegree) p[i]).det := by
  rw [blockDiagCompanion_def, Matrix.det_blockDiagonal']

/-- Determinant of `Matrix.blockDiagCompanion p` when every `q ∈ p` satisfies `1 ≤ q.natDegree`. -/
theorem det_blockDiagCompanion_of_one_le_natDegree {R : Type*} [CommRing R] (p : List R[X])
    (hp : ∀ q ∈ p, 1 ≤ q.natDegree) :
    (blockDiagCompanion p).det = (-1) ^ (p.map Polynomial.natDegree).sum * p.prod.coeff 0 := by
  rw [det_blockDiagCompanion]
  have hprod : (∏ i : Fin p.length, (PaperLib.Matrix.companion (p[i].natDegree) p[i]).det) =
      ∏ i : Fin p.length, (-1 : R) ^ (p[i].natDegree) * p[i].coeff 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (hp p[i] (List.getElem_mem i.2))
    rw [← Matrix.det_reindex_self (finCongr hd), reindex_companion hd,
      PaperLib.Matrix.det_companion, hd]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [Fin.getElem_fin, Fin.sum_univ_fun_getElem]; congr 1
  change (∏ i : Fin p.length, (Polynomial.constantCoeff : R[X] →+* R) p[i.1]) =
    (Polynomial.constantCoeff : R[X] →+* R) p.prod
  rw [← map_prod]; exact congrArg Polynomial.constantCoeff (Fin.prod_univ_getElem p)

/-- Determinant formula for `Matrix.blockDiagCompanionFin p h`. -/
theorem det_blockDiagCompanionFin {R : Type*} [CommRing R] (p : List R[X]) {n : ℕ}
    (h : (p.map Polynomial.natDegree).sum = n) (hp : ∀ q ∈ p, 1 ≤ q.natDegree) :
    (blockDiagCompanionFin p h).det = (-1) ^ n * p.prod.coeff 0 := by
  rw [blockDiagCompanionFin_def, Matrix.det_reindex_self,
    det_blockDiagCompanion_of_one_le_natDegree p hp, h]

/-- Characteristic polynomial of `Matrix.blockDiagCompanion p` when all entries are monic. -/
theorem charpoly_blockDiagCompanion {R : Type*} [CommRing R] (p : List R[X])
    (hp : ∀ q ∈ p, q.Monic) : (blockDiagCompanion p).charpoly = p.prod := by
  rw [blockDiagCompanion_def, Matrix.charpoly_blockDiagonal', ← Fin.prod_univ_getElem p]
  refine Finset.prod_congr rfl fun i _ ↦ PaperLib.Matrix.charpoly_companion_of_coeff
    (by rw [Polynomial.coeff_natDegree, (hp p[i] (List.getElem_mem i.2)).leadingCoeff])
    Polynomial.degree_le_natDegree

/-- Characteristic polynomial of `Matrix.blockDiagCompanionFin p h` when all entries are monic. -/
theorem charpoly_blockDiagCompanionFin {R : Type*} [CommRing R] (p : List R[X]) {n : ℕ}
    (h : (p.map Polynomial.natDegree).sum = n) (hp : ∀ q ∈ p, q.Monic) :
    (blockDiagCompanionFin p h).charpoly = p.prod := by
  rw [blockDiagCompanionFin_def, Matrix.charpoly_reindex, charpoly_blockDiagCompanion p hp]

end BlockDiagCompanion

section MatrixFrobeniusNormalForm

private lemma gl_conj_of_linearEquiv_conj {F : Type*} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (he : e.conj (Matrix.toLin' A) = Matrix.toLin' B) : ∃ P : GL (Fin n) F,
      (P : Matrix (Fin n) (Fin n) F) * A * (P⁻¹ : Matrix (Fin n) (Fin n) F) = B := by
  let Pmat := LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F))
  let Pinv := LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F))
  have hid (f g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (h : ∀ v, f (g v) = v) :
      LinearMap.toMatrix' (f : (Fin n → F) →ₗ[F] (Fin n → F)) *
        LinearMap.toMatrix' (g : (Fin n → F) →ₗ[F] (Fin n → F)) = 1 := by
    rw [← LinearMap.toMatrix'_comp, show (f : (Fin n → F) →ₗ[F] _).comp
      (g : (Fin n → F) →ₗ[F] _) = LinearMap.id from LinearMap.ext h, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Pinv, hid e e.symm e.apply_symm_apply, hid e.symm e e.symm_apply_apply⟩, ?_⟩
  have hconj_mat := congrArg LinearMap.toMatrix' he
  rw [LinearMap.toMatrix'_toLin'] at hconj_mat
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← hconj_mat]
  change Pmat * A * Pinv = LinearMap.toMatrix' ((e : (Fin n → F) →ₗ[F] _).comp
    ((Matrix.toLin' A).comp (e.symm : (Fin n → F) →ₗ[F] _)))
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    Matrix.mul_assoc]

private def piCurryLinearEquiv (F : Type*) [Field F] {ι : Type*} (m : ι → ℕ) :
    (∀ i : ι, Fin (m i) → F) ≃ₗ[F] ((Σ i : ι, Fin (m i)) → F) where
  toFun f x := f x.1 x.2; invFun g i j := g ⟨i, j⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private lemma piCurryLinearEquiv_conj_blockDiag {F : Type*} [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m : ι → ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F) :
    (piCurryLinearEquiv F m).conj (LinearMap.piMap fun i ↦ Matrix.toLin' (M i)) =
      Matrix.toLin' (Matrix.blockDiagonal' M) := by
  refine LinearMap.ext fun g ↦ funext fun ⟨i, r⟩ ↦ ?_
  change (M i *ᵥ (fun j ↦ g ⟨i, j⟩)) r = (Matrix.blockDiagonal' M *ᵥ g) ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro j hj; exact Finset.sum_eq_zero fun s _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M r s hj.symm, zero_mul]

private lemma funCongrLeft_conj_toLin' {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (σ : α ≃ β) (M : Matrix α α F) :
    (LinearEquiv.funCongrLeft F F σ.symm).conj (Matrix.toLin' M) =
      Matrix.toLin' (Matrix.reindex σ σ M) := by
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  change (M *ᵥ (v ∘ σ)) (σ.symm k) = (Matrix.reindex σ σ M *ᵥ v) k
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact (Fintype.sum_equiv σ.symm (fun j ↦ M (σ.symm k) (σ.symm j) * v j)
    (fun x ↦ M (σ.symm k) x * v (σ x)) fun j ↦ by simp).symm

/-- **Frobenius Normal Form (Rational Canonical Form) for matrices**: every square matrix `A`
over a field `F` is similar to `Matrix.blockDiagCompanionFin p hn` for an invariant-factor chain
`p : List F[X]` with `(p.map Polynomial.natDegree).sum = n` and `p.prod = A.charpoly`. -/
theorem exists_frobeniusNormalForm {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃ (p : List F[X]) (hn : (p.map Polynomial.natDegree).sum = n) (P : GL (Fin n) F),
      Polynomial.IsPolyInvariantFactorChain p ∧ (P : Matrix (Fin n) (Fin n) F) * A *
        (P⁻¹ : Matrix (Fin n) (Fin n) F) = blockDiagCompanionFin p hn ∧ p.prod = A.charpoly := by
  let u := Matrix.toLin' A
  obtain ⟨p, hp, hdeg, hprod, ⟨eMod⟩⟩ := Module.End.exists_invariantFactors_module_equiv u
  have hn : (p.map Polynomial.natDegree).sum = n := by simpa [Module.finrank_fin_fun] using hdeg
  have hchar : p.prod = A.charpoly := by simpa [u, Matrix.charpoly_toLin'] using hprod
  let e₁ := Module.End.linearEquivPiOfAEvalEquiv eMod
  let e₂ := LinearEquiv.piCongrRight fun i : Fin p.length ↦
    PaperLib.Polynomial.quotientSpanEquivFin (hp.monic (List.getElem_mem i.2))
  let e₃ := piCurryLinearEquiv F (fun i : Fin p.length ↦ p[i].natDegree)
  let σ := blockDiagCompanionEquiv p hn
  let e := e₁.trans (e₂.trans (e₃.trans (LinearEquiv.funCongrLeft F F σ.symm)))
  have he₁ : e₁.conj u =
      LinearMap.piMap fun i : Fin p.length ↦ PaperLib.Polynomial.mulXLinearMap p[i] :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      change e₁ (u (e₁.symm x)) i = (X : F[X]) • x i
      rw [Module.End.linearEquivPiOfAEvalEquiv_apply_endo, e₁.apply_symm_apply, Algebra.smul_def]
      rfl
  have he₂ : e₂.conj (LinearMap.piMap fun i : Fin p.length ↦
        PaperLib.Polynomial.mulXLinearMap p[i]) =
      LinearMap.piMap fun i : Fin p.length ↦
        Matrix.toLin' (PaperLib.Matrix.companion p[i].natDegree p[i]) :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      have hi : p[i].Monic := hp.monic (List.getElem_mem i.2)
      change (PaperLib.Polynomial.quotientSpanEquivFin hi).conj
          (PaperLib.Polynomial.mulXLinearMap p[i]) (x i) =
        Matrix.mulVecLin (PaperLib.Matrix.companion p[i].natDegree p[i]) (x i)
      rw [PaperLib.Polynomial.conj_quotientSpanEquivFin_mulXLinearMap hi]
  have he₃ : e₃.conj (LinearMap.piMap fun i : Fin p.length ↦
        Matrix.toLin' (PaperLib.Matrix.companion p[i].natDegree p[i])) =
      Matrix.toLin' (blockDiagCompanion p) := piCurryLinearEquiv_conj_blockDiag _
  have hconj_lin : e.conj u = Matrix.toLin' (blockDiagCompanionFin p hn) := by
    change (LinearEquiv.funCongrLeft F F σ.symm).conj (e₃.conj (e₂.conj (e₁.conj u))) = _
    rw [he₁, he₂, he₃, funCongrLeft_conj_toLin' σ (blockDiagCompanion p)]; rfl
  obtain ⟨P, hP⟩ := gl_conj_of_linearEquiv_conj e hconj_lin; exact ⟨p, hn, P, hp, hP, hchar⟩

end MatrixFrobeniusNormalForm

end Matrix

/-! ### 4. Reciprocal polynomials and invariant factors for `A⁻¹` -/

namespace Polynomial

section MonicReverse

variable {F : Type*} [Field F]

/-- The monic reciprocal polynomial `C (p.coeff 0)⁻¹ * p.reverse` associated to `p : F[X]`. -/
@[expose] noncomputable def monicReverse (p : F[X]) : F[X] := C (p.coeff 0)⁻¹ * p.reverse

/-- Definitional unfolding of `Polynomial.monicReverse`. -/
theorem monicReverse_def (p : F[X]) : monicReverse p = C (p.coeff 0)⁻¹ * p.reverse := rfl

/-- `Polynomial.monicReverse` maps `0` to `0`. -/
@[simp] theorem monicReverse_zero : monicReverse (0 : F[X]) = 0 := by simp [monicReverse]

/-- `Polynomial.monicReverse` fixes `1`. -/
@[simp] theorem monicReverse_one : monicReverse (1 : F[X]) = 1 := by simp [monicReverse, reverse]

/-- When `p.coeff 0 = 0`, `Polynomial.monicReverse p = 0`. -/
theorem monicReverse_eq_zero_of_coeff_zero_eq_zero {p : F[X]} (hp0 : p.coeff 0 = 0) :
    monicReverse p = 0 := by simp [monicReverse, hp0]

private lemma natTrailingDegree_eq_zero_of_coeff_zero_ne_zero {p : F[X]} (hp0 : p.coeff 0 ≠ 0) :
    p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp0)

/-- When `p.coeff 0 ≠ 0`, `Polynomial.monicReverse p` is monic. -/
theorem monic_monicReverse {p : F[X]} (hp0 : p.coeff 0 ≠ 0) : (monicReverse p).Monic := by
  rw [monicReverse_def, Monic, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff, natTrailingDegree_eq_zero_of_coeff_zero_ne_zero hp0, inv_mul_cancel₀ hp0]

/-- When `p.coeff 0 ≠ 0`, `Polynomial.monicReverse` preserves `natDegree`. -/
theorem natDegree_monicReverse {p : F[X]} (hp0 : p.coeff 0 ≠ 0) :
    (monicReverse p).natDegree = p.natDegree := by
  rw [monicReverse_def, natDegree_C_mul (inv_ne_zero hp0), reverse_natDegree,
    natTrailingDegree_eq_zero_of_coeff_zero_ne_zero hp0, Nat.sub_zero]

/-- When `p` is monic and `p.coeff 0 ≠ 0`, `(monicReverse p).coeff 0 = (p.coeff 0)⁻¹`. -/
theorem coeff_zero_monicReverse_of_monic {p : F[X]} (hp : p.Monic) (_hp0 : p.coeff 0 ≠ 0) :
    (monicReverse p).coeff 0 = (p.coeff 0)⁻¹ := by
  rw [monicReverse_def, coeff_C_mul, coeff_zero_reverse, hp.leadingCoeff, mul_one]

/-- When `p` is monic and `p.coeff 0 ≠ 0`, `Polynomial.monicReverse` is an involution. -/
theorem monicReverse_monicReverse {p : F[X]} (hp : p.Monic) (hp0 : p.coeff 0 ≠ 0) :
    monicReverse (monicReverse p) = p := by
  rw [monicReverse_def, coeff_zero_monicReverse_of_monic hp hp0, inv_inv, reverse,
    natDegree_monicReverse hp0, monicReverse_def, reverse, reflect_C_mul, reflect_reflect,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp0, map_one, one_mul]

/-- `Polynomial.monicReverse` is multiplicative on `F[X]`. -/
theorem monicReverse_mul (p q : F[X]) : monicReverse (p * q) = monicReverse p * monicReverse q := by
  by_cases hp0 : p.coeff 0 = 0
  · rw [monicReverse_eq_zero_of_coeff_zero_eq_zero hp0,
      monicReverse_eq_zero_of_coeff_zero_eq_zero (by rw [mul_coeff_zero, hp0, zero_mul]), zero_mul]
  by_cases hq0 : q.coeff 0 = 0
  · rw [monicReverse_eq_zero_of_coeff_zero_eq_zero hq0,
      monicReverse_eq_zero_of_coeff_zero_eq_zero (by rw [mul_coeff_zero, hq0, mul_zero]), mul_zero]
  rw [monicReverse_def, monicReverse_def, monicReverse_def, mul_coeff_zero, mul_inv,
    map_mul, reverse_mul_of_domain]; ring

/-- `Polynomial.monicReverse` preserves divisibility over a field `F`. -/
theorem monicReverse_dvd_monicReverse {p₁ p₂ : F[X]} (h : p₁ ∣ p₂) :
    monicReverse p₁ ∣ monicReverse p₂ := by rcases h with ⟨q, rfl⟩; exact ⟨_, monicReverse_mul p₁ q⟩

/-- `Polynomial.monicReverse` commutes with `List.prod`. -/
theorem monicReverse_list_prod (p : List F[X]) :
    (p.map monicReverse).prod = monicReverse p.prod := by
  induction p with
  | nil => simp
  | cons q qs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, monicReverse_mul]

/-- Mapping `monicReverse` across a chain with nonzero constant terms preserves the chain. -/
theorem IsPolyInvariantFactorChain.map_monicReverse {p : List F[X]}
    (hp : IsPolyInvariantFactorChain p) (hp0 : ∀ q ∈ p, q.coeff 0 ≠ 0) :
    IsPolyInvariantFactorChain (p.map monicReverse) := by
  rw [isPolyInvariantFactorChain_iff]
  refine ⟨fun q hq ↦ ?_,
    List.isChain_map_of_isChain _ (fun _ _ h ↦ monicReverse_dvd_monicReverse h) hp.2⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact ⟨monic_monicReverse (hp0 r hr),
    (natDegree_monicReverse (hp0 r hr)).symm ▸ hp.one_le_natDegree hr⟩

end MonicReverse

end Polynomial

namespace Matrix

section ReciprocalFrobenius

/-- Over a field `F`, for a monic polynomial `p` of `natDegree` `d + 1` with `p.coeff 0 ≠ 0`, the
inverse `(PaperLib.Matrix.companion (d + 1) p)⁻¹` is similar to
`PaperLib.Matrix.companion (d + 1) p.monicReverse` via the reversed standard basis. -/
theorem exists_conj_companion_inv_eq_companion_monicReverse {F : Type*} [Field F] {d : ℕ}
    {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1) (hp0 : p.coeff 0 ≠ 0) :
    ∃ P : GL (Fin (d + 1)) F, (P : Matrix (Fin (d + 1)) (Fin (d + 1)) F) *
      (companion (d + 1) p)⁻¹ * (P⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) =
      companion (d + 1) p.monicReverse := by
  let u := (isUnit_iff_ne_zero.mpr hp0).unit
  have hu : p.coeff 0 = (u : F) := (isUnit_iff_ne_zero.mpr hp0).unit_spec.symm
  have hinv_eq : (companion (d + 1) p)⁻¹ = companionInv d p u :=
    Matrix.inv_eq_right_inv (companion_mul_companionInv hu)
  have hunit : IsUnit (companion (d + 1) p) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_companion]
    exact (isUnit_neg_one.pow (d + 1)).mul (isUnit_iff_ne_zero.mpr hp0)
  have hchar_inv : (companion (d + 1) p)⁻¹.charpoly = p.monicReverse := by
    rw [Matrix.charpoly_inv _ hunit, Fintype.card_fin, ← Matrix.reverse_charpoly,
      PaperLib.Matrix.charpoly_companion hp
        (by rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]),
      det_companion, Ring.inverse_eq_inv, mul_inv, map_mul, ← mul_assoc]
    have hsign : (-1 : F[X]) ^ (d + 1) * C (((-1 : F) ^ (d + 1))⁻¹) = 1 := by
      rw [← C_1, ← C_neg, ← map_pow, ← map_mul,
        mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), map_one]
    rw [hsign, one_mul]; rfl
  let std := Pi.basisFun F (Fin (d + 1)); let b := std.reindex Fin.revPerm
  let L := Matrix.toLin' (companion (d + 1) p)⁻¹
  have hshift : ∀ j : Fin d, L (b j.castSucc) = b j.succ := fun j ↦ by
    let k : Fin d := Fin.rev j
    have hk_s : (k.succ : Fin (d + 1)) = Fin.rev j.castSucc := by
      ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc, k]; omega
    have hk_c : (k.castSucc : Fin (d + 1)) = Fin.rev j.succ := by
      ext; simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ, k]; omega
    simp only [L, b, std, Module.Basis.reindex_apply, Matrix.toLin'_apply', Pi.basisFun_apply]
    change (companion (d + 1) p)⁻¹ *ᵥ Pi.single (Fin.rev j.castSucc) 1 =
      Pi.single (Fin.rev j.succ) 1
    rw [hinv_eq, ← hk_s, ← hk_c, companionInv_mulVec_single_succ]
  have hp_ann : Polynomial.aeval L p.monicReverse (b 0) = 0 := by
    have haev : Polynomial.aeval L p.monicReverse =
        Matrix.toLin' (Polynomial.aeval (companion (d + 1) p)⁻¹ p.monicReverse) := by
      change Polynomial.aeval (Matrix.toLinAlgEquiv' _) _ = Matrix.toLinAlgEquiv' _
      rw [Polynomial.aeval_algHom_apply]
    rw [haev, show Polynomial.aeval (companion (d + 1) p)⁻¹ p.monicReverse = 0 from
      hchar_inv ▸ Matrix.aeval_self_charpoly _, map_zero, LinearMap.zero_apply]
  have hmat_b := LinearMap.toMatrix_eq_companion_of_krylov b L (Polynomial.monic_monicReverse hp0)
    ((Polynomial.natDegree_monicReverse hp0).trans hdeg) hshift hp_ann
  refine ⟨⟨b.toMatrix std, std.toMatrix b, b.toMatrix_mul_toMatrix_flip std,
      std.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  rw [← Matrix.GeneralLinearGroup.coe_inv]
  change b.toMatrix std * (companion (d + 1) p)⁻¹ * std.toMatrix b =
    companion (d + 1) p.monicReverse
  rw [show (companion (d + 1) p)⁻¹ = LinearMap.toMatrix std std L from by ext i j; simp [L, std],
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, hmat_b]

private lemma gl_conj_inv_of_gl_conj {F : Type*} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det) (P : GL (Fin n) F)
    (hconj : (P : Matrix (Fin n) (Fin n) F) * A * (P⁻¹ : Matrix (Fin n) (Fin n) F) = B) :
    (P : Matrix (Fin n) (Fin n) F) * A⁻¹ * (P⁻¹ : Matrix (Fin n) (Fin n) F) = B⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm; rw [← hconj, ← Matrix.GeneralLinearGroup.coe_inv]
  calc (P : Matrix (Fin n) (Fin n) F) * A⁻¹ * (↑(P⁻¹) : Matrix (Fin n) (Fin n) F) *
        ((P : Matrix (Fin n) (Fin n) F) * A * (↑(P⁻¹) : Matrix (Fin n) (Fin n) F))
      = (P : Matrix (Fin n) (Fin n) F) * (A⁻¹ *
          (((↑(P⁻¹) : Matrix (Fin n) (Fin n) F) * (P : Matrix (Fin n) (Fin n) F)) * A)) *
          (↑(P⁻¹) : Matrix (Fin n) (Fin n) F) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.nonsing_inv_mul A hA, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]

private lemma reindex_mul {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (σ : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex σ σ A * Matrix.reindex σ σ B = Matrix.reindex σ σ (A * B) := by
  change A.submatrix σ.symm σ.symm * B.submatrix σ.symm σ.symm = (A * B).submatrix σ.symm σ.symm
  exact Matrix.submatrix_mul_equiv A B σ.symm σ.symm σ.symm

private lemma reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (σ : α ≃ β) : Matrix.reindex σ σ (1 : Matrix α α R) = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma gl_mul_conj_inv_assoc {F : Type*} [Field F] {n : ℕ}
    (X Y : GL (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    ((X * Y : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * M *
        ((X * Y : GL (Fin n) F)⁻¹ : Matrix (Fin n) (Fin n) F) = (X : Matrix (Fin n) (Fin n) F) *
      ((Y : Matrix (Fin n) (Fin n) F) * M * (Y⁻¹ : Matrix (Fin n) (Fin n) F)) *
      (X⁻¹ : Matrix (Fin n) (Fin n) F) := by
  have hXY : (((X * Y : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))⁻¹ =
      (Y⁻¹ : Matrix (Fin n) (Fin n) F) * (X⁻¹ : Matrix (Fin n) (Fin n) F) := by
    have hinv : (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := _root_.mul_inv_rev X Y
    rw [← Matrix.GeneralLinearGroup.coe_inv (X * Y), hinv, Units.val_mul,
      Matrix.GeneralLinearGroup.coe_inv, Matrix.GeneralLinearGroup.coe_inv]
  rw [hXY, Units.val_mul]; simp only [Matrix.mul_assoc]

private lemma companion_inv_conj_monicReverse_block {F : Type*} [Field F] {q : F[X]}
    (hq : q.Monic) (hdeg : 1 ≤ q.natDegree) (hq0 : q.coeff 0 ≠ 0) :
    ∃ Q : GL (Fin q.natDegree) F, (Q : Matrix (Fin q.natDegree) (Fin q.natDegree) F) *
        (PaperLib.Matrix.companion q.natDegree q)⁻¹ *
          (Q⁻¹ : Matrix (Fin q.natDegree) (Fin q.natDegree) F) =
      PaperLib.Matrix.companion q.natDegree q.monicReverse := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hdeg
  obtain ⟨Q', hQ'⟩ := exists_conj_companion_inv_eq_companion_monicReverse hq hd hq0
  let reind := Matrix.reindexRingEquiv F (finCongr hd.symm)
  have hcomp_eq : ∀ r : F[X],
      reind (PaperLib.Matrix.companion (d + 1) r) = PaperLib.Matrix.companion q.natDegree r :=
    fun r ↦ reindex_companion hd.symm r
  have hcomp_inv : reind (PaperLib.Matrix.companion (d + 1) q)⁻¹ =
      (PaperLib.Matrix.companion q.natDegree q)⁻¹ := by
    have hdet_d : IsUnit (PaperLib.Matrix.companion (d + 1) q).det := by
      rw [PaperLib.Matrix.det_companion]
      exact (isUnit_neg_one.pow (d + 1)).mul (isUnit_iff_ne_zero.mpr hq0)
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← hcomp_eq q, ← map_mul, Matrix.mul_nonsing_inv _ hdet_d, map_one]
  refine ⟨Units.map reind.toMonoidHom Q', ?_⟩; rw [← Matrix.GeneralLinearGroup.coe_inv]
  change reind (Q' : Matrix _ _ _) * (PaperLib.Matrix.companion q.natDegree q)⁻¹ *
      reind (↑(Q'⁻¹) : Matrix _ _ _) = PaperLib.Matrix.companion q.natDegree q.monicReverse
  rw [← hcomp_inv, ← map_mul, ← map_mul, Matrix.GeneralLinearGroup.coe_inv, hQ', hcomp_eq]

private lemma exists_conj_blockDiagCompanionFin_inv {F : Type*} [Field F] {n : ℕ}
    {p : List F[X]} (hp : Polynomial.IsPolyInvariantFactorChain p) (hp0 : ∀ q ∈ p, q.coeff 0 ≠ 0)
    (hn : (p.map Polynomial.natDegree).sum = n)
    (hn' : ((p.map Polynomial.monicReverse).map Polynomial.natDegree).sum = n) :
    ∃ Q : GL (Fin n) F, (Q : Matrix (Fin n) (Fin n) F) * (blockDiagCompanionFin p hn)⁻¹ *
        (Q⁻¹ : Matrix (Fin n) (Fin n) F) =
      blockDiagCompanionFin (p.map Polynomial.monicReverse) hn' := by
  have hblock_each : ∀ i : Fin p.length, ∃ Qᵢ : GL (Fin p[i].natDegree) F,
      (Qᵢ : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F) *
          (PaperLib.Matrix.companion p[i].natDegree p[i])⁻¹ *
          (Qᵢ⁻¹ : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F) =
        PaperLib.Matrix.companion p[i].natDegree (p[i].monicReverse) := fun i ↦
    companion_inv_conj_monicReverse_block (hp.monic (List.getElem_mem i.2))
      (hp.one_le_natDegree (List.getElem_mem i.2)) (hp0 p[i] (List.getElem_mem i.2))
  let Qᵢ := fun i ↦ (hblock_each i).choose
  let σ := blockDiagCompanionEquiv p hn; let σ' := blockDiagCompanionEquiv _ hn'
  let τ₁ : (Σ i : Fin p.length, Fin p[i].natDegree) ≃
      (Σ i : Fin (p.map Polynomial.monicReverse).length,
        Fin ((p.map Polynomial.monicReverse)[i].natDegree)) :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨i.cast (List.length_map _).symm, j.cast (by
        simpa using (Polynomial.natDegree_monicReverse (hp0 p[i] (List.getElem_mem i.2))).symm)⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨i.cast (List.length_map _), j.cast (by
        simpa [Fin.getElem_fin] using Polynomial.natDegree_monicReverse
          (hp0 p[i.1] (List.getElem_mem (i.cast (List.length_map _)).2)))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let Qdiag := Matrix.blockDiagonal' fun i : Fin p.length ↦
    (Qᵢ i : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F)
  let QdiagInv := Matrix.blockDiagonal' fun i : Fin p.length ↦
    (↑(Qᵢ i)⁻¹ : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F)
  let Qblock : GL (Fin n) F := ⟨Matrix.reindex σ σ Qdiag, Matrix.reindex σ σ QdiagInv,
    by rw [reindex_mul σ, ← Matrix.blockDiagonal'_mul, show (fun i : Fin p.length ↦
        (Qᵢ i : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F) * ↑(Qᵢ i)⁻¹) = 1 from
        funext fun i ↦ by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl,
        Matrix.blockDiagonal'_one, reindex_one],
    by rw [reindex_mul σ, ← Matrix.blockDiagonal'_mul, show (fun i : Fin p.length ↦
        (↑(Qᵢ i)⁻¹ : Matrix (Fin p[i].natDegree) (Fin p[i].natDegree) F) * Qᵢ i) = 1 from
        funext fun i ↦ by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl,
        Matrix.blockDiagonal'_one, reindex_one]⟩
  have hinv_block : (blockDiagCompanionFin p hn)⁻¹ = Matrix.reindex σ σ
      (Matrix.blockDiagonal' fun i ↦ (PaperLib.Matrix.companion p[i].natDegree p[i])⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet_i : ∀ i : Fin p.length,
        IsUnit (PaperLib.Matrix.companion p[i].natDegree p[i]).det := fun i ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (hp.one_le_natDegree (List.getElem_mem i.2))
      simp only [Fin.getElem_fin] at hd ⊢
      rw [← Matrix.det_reindex_self (finCongr hd), reindex_companion hd,
        PaperLib.Matrix.det_companion]
      exact (isUnit_neg_one.pow (d + 1)).mul
        (isUnit_iff_ne_zero.mpr (hp0 p[i.1] (List.getElem_mem i.2)))
    rw [blockDiagCompanionFin_def, reindex_mul σ, blockDiagCompanion_def,
      ← Matrix.blockDiagonal'_mul, show (fun i : Fin p.length ↦
        PaperLib.Matrix.companion p[i].natDegree p[i] *
          (PaperLib.Matrix.companion p[i].natDegree p[i])⁻¹) = 1 from
      funext fun i ↦ Matrix.mul_nonsing_inv _ (hdet_i i), Matrix.blockDiagonal'_one, reindex_one]
  let Brev := Matrix.blockDiagonal' fun i : Fin p.length ↦
    PaperLib.Matrix.companion p[i].natDegree (p[i].monicReverse)
  have hQblock_conj : (Qblock : Matrix (Fin n) (Fin n) F) * (blockDiagCompanionFin p hn)⁻¹ *
      (Qblock⁻¹ : Matrix (Fin n) (Fin n) F) = Matrix.reindex σ σ Brev := by
    rw [hinv_block, ← Matrix.GeneralLinearGroup.coe_inv]
    change Matrix.reindex σ σ Qdiag * Matrix.reindex σ σ _ * Matrix.reindex σ σ QdiagInv = _
    rw [reindex_mul σ, reindex_mul σ]; congr 1
    dsimp only [Qdiag, QdiagInv]; rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    refine congrArg Matrix.blockDiagonal' (funext fun i ↦ ?_)
    rw [Matrix.GeneralLinearGroup.coe_inv]; exact (hblock_each i).choose_spec
  let τ := σ.symm.trans (τ₁.trans σ')
  have hreind_τ : Matrix.reindex τ τ (Matrix.reindex σ σ Brev) =
      blockDiagCompanionFin (p.map Polynomial.monicReverse) hn' := by
    ext a b; obtain ⟨x, rfl⟩ := σ'.surjective a; obtain ⟨y, rfl⟩ := σ'.surjective b
    have hxy : ∀ z, σ.symm (τ.symm (σ' z)) = τ₁.symm z := fun z ↦ by
      simp only [τ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [blockDiagCompanionFin_apply_equiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, hxy x, hxy y]
    rcases x with ⟨i, r⟩; rcases y with ⟨j, s⟩
    by_cases hij : i = j
    · subst hij; simp only [τ₁, Equiv.coe_fn_symm_mk, Brev, Matrix.blockDiagonal'_apply_eq,
        blockDiagCompanion_apply_eq]
      have hdeg_i : (p.map Polynomial.monicReverse)[i].natDegree =
          p[i.cast (List.length_map _)].natDegree := by
        simp [Polynomial.natDegree_monicReverse (hp0 _ (List.getElem_mem _))]
      have hcoeff_i : ∀ k : ℕ, (p.map Polynomial.monicReverse)[i].coeff k =
          p[i.cast (List.length_map _)].monicReverse.coeff k := fun k ↦ by simp
      rw [PaperLib.Matrix.companion_apply, PaperLib.Matrix.companion_apply]
      simp only [Fin.val_cast]
      have hr := r.isLt; have hs := s.isLt
      split_ifs <;> first | rfl | exact congrArg Neg.neg (hcoeff_i _).symm | omega
    · have hij' : i.cast (List.length_map _) ≠ j.cast (List.length_map _) :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [τ₁, hij, hij', Brev, Matrix.blockDiagonal'_apply_ne]
  obtain ⟨Pτ, hPτ⟩ := gl_conj_of_linearEquiv_conj (LinearEquiv.funCongrLeft F F τ.symm)
    (funCongrLeft_conj_toLin' τ (Matrix.reindex σ σ Brev))
  rw [hreind_τ] at hPτ; exact ⟨Pτ * Qblock, by rw [gl_mul_conj_inv_assoc, hQblock_conj, hPτ]⟩

/-- Given an invertible matrix `A` and an invariant-factor decomposition `(p, hn, P)` of `A`,
`p.map Polynomial.monicReverse` is an invariant-factor chain of degree sum `n`, and `A⁻¹` is
similar to `Matrix.blockDiagCompanionFin (p.map Polynomial.monicReverse) hn'`. -/
theorem exists_inv_frobeniusNormalForm_of_frobeniusNormalForm {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) {p : List F[X]}
    (hp : Polynomial.IsPolyInvariantFactorChain p) (hn : (p.map Polynomial.natDegree).sum = n)
    {P : GL (Fin n) F} (hconj : (P : Matrix (Fin n) (Fin n) F) * A *
      (P⁻¹ : Matrix (Fin n) (Fin n) F) = blockDiagCompanionFin p hn) :
    Polynomial.IsPolyInvariantFactorChain (p.map Polynomial.monicReverse) ∧
      ∃ (hn' : ((p.map Polynomial.monicReverse).map Polynomial.natDegree).sum = n)
        (Q : GL (Fin n) F),
        (Q : Matrix (Fin n) (Fin n) F) * A⁻¹ * (Q⁻¹ : Matrix (Fin n) (Fin n) F) =
          blockDiagCompanionFin (p.map Polynomial.monicReverse) hn' ∧
        (p.map Polynomial.monicReverse).prod = A⁻¹.charpoly := by
  have hdet_block : IsUnit (blockDiagCompanionFin p hn).det := by
    rw [← hconj, ← Matrix.GeneralLinearGroup.coe_inv, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.GeneralLinearGroup.det P).isUnit.mul hdet).mul
      (Matrix.GeneralLinearGroup.det P⁻¹).isUnit
  rw [det_blockDiagCompanionFin p hn (fun q hq ↦ hp.one_le_natDegree hq)] at hdet_block
  have hprod0 : p.prod.coeff 0 ≠ 0 := fun h0 ↦ not_isUnit_zero (by rwa [h0, mul_zero] at hdet_block)
  have hp0 : ∀ q ∈ p, q.coeff 0 ≠ 0 := fun q hq hq0 ↦ by
    obtain ⟨r, hr⟩ := List.dvd_prod hq
    have hc0 := congrArg (fun f : F[X] ↦ f.coeff 0) hr; rw [mul_coeff_zero, hq0, zero_mul] at hc0
    exact hprod0 hc0
  have hp_rev := hp.map_monicReverse hp0
  have hn' : ((p.map Polynomial.monicReverse).map Polynomial.natDegree).sum = n := by
    have hmap : (p.map Polynomial.monicReverse).map Polynomial.natDegree =
        p.map Polynomial.natDegree := by
      rw [List.map_map]
      exact List.map_congr_left fun q hq ↦ Polynomial.natDegree_monicReverse (hp0 q hq)
    rwa [hmap]
  obtain ⟨Qblock, hQblock⟩ := exists_conj_blockDiagCompanionFin_inv hp hp0 hn hn'
  have hQinv : ((Qblock * P : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * A⁻¹ *
      (((Qblock * P : GL (Fin n) F)⁻¹ : Matrix (Fin n) (Fin n) F)) =
      blockDiagCompanionFin (p.map Polynomial.monicReverse) hn' := by
    rw [gl_mul_conj_inv_assoc, gl_conj_inv_of_gl_conj hdet P hconj, hQblock]
  refine ⟨hp_rev, hn', Qblock * P, hQinv, ?_⟩
  rw [← charpoly_blockDiagCompanionFin _ hn' (fun q hq ↦ hp_rev.monic hq), ← hQinv]
  exact Matrix.charpoly_units_conj (Qblock * P) A⁻¹

/-- For any invertible matrix `A`, `exists_frobeniusNormalForm` yields a chain `p` whose
`Polynomial.monicReverse` image gives a Frobenius normal form for `A⁻¹`. -/
theorem exists_inv_frobeniusNormalForm {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) :
    ∃ (p : List F[X]) (hn : ((p.map Polynomial.monicReverse).map Polynomial.natDegree).sum = n)
      (Q : GL (Fin n) F), Polynomial.IsPolyInvariantFactorChain p ∧
        Polynomial.IsPolyInvariantFactorChain (p.map Polynomial.monicReverse) ∧ p.prod = A.charpoly
        ∧ (Q : Matrix (Fin n) (Fin n) F) * A⁻¹ * (Q⁻¹ : Matrix (Fin n) (Fin n) F) =
          blockDiagCompanionFin (p.map Polynomial.monicReverse) hn ∧
        (p.map Polynomial.monicReverse).prod = A⁻¹.charpoly := by
  obtain ⟨p, hn, P, hp, hconj, hchar⟩ := exists_frobeniusNormalForm A
  obtain ⟨hp_rev, hn', Q, hconj_inv, hchar_inv⟩ :=
    exists_inv_frobeniusNormalForm_of_frobeniusNormalForm hdet hp hn hconj
  exact ⟨p, hn', Q, hp, hp_rev, hchar, hconj_inv, hchar_inv⟩

end ReciprocalFrobenius

end Matrix

/-! ### 5. Concrete separation and reciprocal witnesses over `ℚ` -/

namespace Polynomial

/-- Positive invariant-factor chain witness over `ℚ`: `[X - 1, X - 1]`. -/
theorem isPolyInvariantFactorChain_X_sub_one_two_rat :
    IsPolyInvariantFactorChain ([X - 1, X - 1] : List ℚ[X]) := by
  rw [isPolyInvariantFactorChain_cons_cons_iff, isPolyInvariantFactorChain_singleton_iff,
    show (X - 1 : ℚ[X]) = X - C 1 by simp only [map_one]]
  exact ⟨monic_X_sub_C 1, by rw [natDegree_X_sub_C], dvd_rfl, monic_X_sub_C 1,
    by rw [natDegree_X_sub_C]⟩

/-- Negative invariant-factor chain witness over `ℚ`: `[X ^ 2, X - 1]` is not a chain. -/
theorem not_isPolyInvariantFactorChain_X_sq_X_sub_one_rat :
    ¬ IsPolyInvariantFactorChain ([X ^ 2, X - 1] : List ℚ[X]) := by
  rw [isPolyInvariantFactorChain_cons_cons_iff]; rintro ⟨-, -, hdvd, -⟩
  have hle := natDegree_le_of_dvd hdvd (by simpa only [map_one] using X_sub_C_ne_zero (1 : ℚ))
  rw [natDegree_X_pow, show (X - 1 : ℚ[X]) = X - C 1 by simp only [map_one],
    natDegree_X_sub_C] at hle; omega

/-- Reciprocal polynomial evaluation: `monicReverse (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C (1 / 2)`. -/
@[simp] theorem monicReverse_X_sq_sub_two_rat :
    monicReverse (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C (1 / 2 : ℚ) := by
  have hp : (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C 2 := by rw [map_ofNat]
  rw [monicReverse_def, show (X ^ 2 - 2 : ℚ[X]).coeff 0 = -2 by simp, reverse, hp,
    natDegree_X_pow_sub_C, reflect_sub, reflect_monomial, reflect_C, revAt_le (by decide : 2 ≤ 2),
    Nat.sub_self, pow_zero, mul_sub, mul_one, ← mul_assoc,
    show (C ((-2 : ℚ)⁻¹) : ℚ[X]) * C 2 = -1 by rw [← C_mul]; norm_num,
    show (-2 : ℚ)⁻¹ = -(1 / 2 : ℚ) by norm_num, map_neg]; ring

end Polynomial

namespace Matrix

/-- `blockDiagCompanionFin [X - 1, X - 1] _ = 1` over `ℚ`. -/
theorem blockDiagCompanionFin_X_sub_one_two_eq_one_rat :
    blockDiagCompanionFin ([X - 1, X - 1] : List ℚ[X])
        (by simp [show (X - 1 : ℚ[X]) = X - C 1 by simp only [map_one]]) =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  let p : List ℚ[X] := [X - 1, X - 1]
  have h1 : (X - 1 : ℚ[X]) = X - C 1 := by simp only [map_one]
  have hsum : (p.map Polynomial.natDegree).sum = 2 := by simp [p, h1]
  have hdeg0 : p[0].natDegree = 1 := by simp [p, h1]
  have hdeg1 : p[1].natDegree = 1 := by simp [p, h1]
  have ha : blockDiagCompanionEquiv p hsum ⟨0, Fin.cast hdeg0.symm 0⟩ = 0 := by
    ext; simp [blockDiagCompanionEquiv, finSigmaFinEquiv_apply]
  have hb : blockDiagCompanionEquiv p hsum ⟨1, Fin.cast hdeg1.symm 0⟩ = 1 := by
    ext; simp only [blockDiagCompanionEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply]
    have hlen : p.length = 2 := rfl
    change (∑ x : Fin 1, p[Fin.castLE (by omega) x].natDegree) + 0 = 1
    rw [Fin.sum_univ_one, add_zero]; exact hdeg0
  change blockDiagCompanionFin p hsum = 1; ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · rw [← ha, blockDiagCompanionFin_apply_equiv, blockDiagCompanion_apply_eq]
    simp [p, h1, PaperLib.Matrix.companion_apply]
  · rw [← ha, ← hb, blockDiagCompanionFin_apply_equiv, blockDiagCompanion_apply_ne _ (by decide)]
    simp
  · rw [← ha, ← hb, blockDiagCompanionFin_apply_equiv, blockDiagCompanion_apply_ne _ (by decide)]
    simp
  · rw [← hb, blockDiagCompanionFin_apply_equiv, blockDiagCompanion_apply_eq]
    simp [p, h1, PaperLib.Matrix.companion_apply]

/-- The `2 × 2` identity endomorphism on `Fin 2 → ℚ` is not cyclic. -/
theorem not_isCyclicEnd_toLin'_one_fin_two_rat :
    ¬ Module.End.IsCyclicEnd (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  rw [Module.End.isCyclicEnd_iff]; rintro ⟨v, hv⟩
  have heq : Module.End.krylovSubmodule (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℚ)) v = ℚ ∙ v :=
    by rw [Matrix.toLin'_one]; exact Module.End.krylovSubmodule_one v
  rw [hv.krylovSubmodule_eq_top] at heq
  have htop : Module.finrank ℚ (ℚ ∙ v) = 2 := by
    have h := congrArg (fun S : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ S) heq.symm
    rwa [finrank_top, Module.finrank_fin_fun] at h
  have hsp : Module.finrank ℚ (ℚ ∙ v) ≤ 1 := by
    by_cases hv0 : v = 0
    · rw [hv0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hv0).le
  omega

/-- No `2 × 2` matrix over `ℚ` similar to `1` is a single `2 × 2` companion matrix. -/
theorem not_exists_conj_one_eq_companion_fin_two_rat :
    ¬ ∃ (P : GL (Fin 2) ℚ) (q : ℚ[X]),
      (P : Matrix (Fin 2) (Fin 2) ℚ) * 1 * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = companion 2 q := by
  rintro ⟨P, q, hq⟩
  rw [Matrix.mul_one, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul, mul_inv_cancel,
    Units.val_one] at hq
  have h10 := congrFun (congrFun hq 1) 0; simp [companion_apply] at h10

/-- `blockDiagCompanionFin [X ^ 2 - 2] _ = companion 2 (X ^ 2 - 2)` over `ℚ`. -/
theorem blockDiagCompanionFin_X_sq_sub_two_eq_companion_rat :
    blockDiagCompanionFin ([X ^ 2 - 2] : List ℚ[X])
        (by simp [show (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C 2 by rw [map_ofNat]]) =
      companion 2 (X ^ 2 - 2 : ℚ[X]) := blockDiagCompanionFin_singleton _ _

/-- `Matrix.toLin' (PaperLib.Matrix.companion 2 (X ^ 2 - 2 : ℚ[X]))` is cyclic on `Fin 2 → ℚ`. -/
theorem isCyclicEnd_toLin'_companion_X_sq_sub_two_rat :
    Module.End.IsCyclicEnd (Matrix.toLin' (companion 2 (X ^ 2 - 2 : ℚ[X]))) :=
  (Module.End.isCyclicVector_toLin'_companion 1 (X ^ 2 - 2 : ℚ[X])).isCyclicEnd

/-- `(companion 2 (X ^ 2 - 2 : ℚ[X]))⁻¹` is similar to `companion 2 (X ^ 2 - C (1 / 2))`. -/
theorem exists_conj_companion_inv_X_sq_sub_two_rat :
    ∃ P : GL (Fin 2) ℚ, (P : Matrix (Fin 2) (Fin 2) ℚ) * (companion 2 (X ^ 2 - 2 : ℚ[X]))⁻¹ *
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = companion 2 (X ^ 2 - C (1 / 2 : ℚ)) := by
  have hp : (X ^ 2 - 2 : ℚ[X]).Monic := by
    simpa only [map_ofNat] using monic_X_pow_sub_C (2 : ℚ) (by decide : 2 ≠ 0)
  have hdeg : (X ^ 2 - 2 : ℚ[X]).natDegree = 1 + 1 := by
    rw [show (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C 2 by rw [map_ofNat], natDegree_X_pow_sub_C]
  simpa only [Polynomial.monicReverse_X_sq_sub_two_rat] using
    exists_conj_companion_inv_eq_companion_monicReverse hp hdeg (by norm_num)

/-- Multi-block reciprocal witness over `ℚ` for `p₀ = [X - 2, (X - 2) * (X - 3)]`. -/
theorem exists_conj_blockDiagCompanionFin_inv_witness_rat :
    let p₀ : List ℚ[X] := [X - 2, (X - 2) * (X - 3)]
    have hn : (p₀.map Polynomial.natDegree).sum = 3 := by
      have h2 : (X - 2 : ℚ[X]) = X - C 2 := by rw [map_ofNat]
      have h3 : (X - 3 : ℚ[X]) = X - C 3 := by rw [map_ofNat]
      dsimp [p₀]; rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, h2, h3,
        (monic_X_sub_C (2 : ℚ)).natDegree_mul' (X_sub_C_ne_zero (3 : ℚ)), natDegree_X_sub_C,
        natDegree_X_sub_C]
    IsPolyInvariantFactorChain p₀ ∧ IsPolyInvariantFactorChain (p₀.map Polynomial.monicReverse) ∧
      ∃ (hn' : ((p₀.map Polynomial.monicReverse).map Polynomial.natDegree).sum = 3)
        (Q : GL (Fin 3) ℚ), (Q : Matrix (Fin 3) (Fin 3) ℚ) * (blockDiagCompanionFin p₀ hn)⁻¹ *
            (Q⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) =
          blockDiagCompanionFin (p₀.map Polynomial.monicReverse) hn' := by
  intro p₀ hn
  have h2 : (X - 2 : ℚ[X]) = X - C 2 := by rw [map_ofNat]
  have h3 : (X - 3 : ℚ[X]) = X - C 3 := by rw [map_ofNat]
  have hp₀ : IsPolyInvariantFactorChain p₀ := by
    rw [isPolyInvariantFactorChain_cons_cons_iff, isPolyInvariantFactorChain_singleton_iff, h2, h3]
    refine ⟨monic_X_sub_C 2, by rw [natDegree_X_sub_C], dvd_mul_right _ _,
      (monic_X_sub_C 2).mul (monic_X_sub_C 3), ?_⟩
    rw [(monic_X_sub_C (2 : ℚ)).natDegree_mul' (X_sub_C_ne_zero 3),
      natDegree_X_sub_C, natDegree_X_sub_C]; omega
  have hdet : IsUnit (blockDiagCompanionFin p₀ hn).det := by
    rw [det_blockDiagCompanionFin p₀ hn (fun q hq ↦ hp₀.one_le_natDegree hq),
      show p₀.prod.coeff 0 = -12 by simp [p₀]; norm_num]
    norm_num
  obtain ⟨hp_rev, hn', Q, hconj, -⟩ :=
    exists_inv_frobeniusNormalForm_of_frobeniusNormalForm hdet hp₀ hn (P := 1) (by simp)
  exact ⟨hp₀, hp_rev, hn', Q, hconj⟩

end Matrix

end
