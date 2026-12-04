module

public import PaperLib.Order.PartialOrder.GradedPoset.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Data.Pi.Interval
import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import PaperLib.Order.MobiusInversion.Inversion

/-!
# Rank and Characteristic Generating Functions of Graded Posets

This module develops rank polynomials and characteristic polynomials for finite graded posets,
rank and characteristic formal power series for finite-type $\mathbb{N}$-graded posets, the
filter-homogeneity reciprocal identity, and the atom-join cutoff vanishing theorem:

1. **Finite graded poset polynomials (`PaperLib.Order.rankPoly`, `PaperLib.Order.charPoly`)**:
   definitions over any semiring/ring, coefficient formulas, `OrderIso` invariance, Boolean cube
   evaluations `(1 + X)^n` and `(1 - X)^n`, height-two modular lattice formulas `ModularM (Fin n)`,
   and `PaperLib.Order.constantCoeff_charPoly`.
2. **Infinite graded power series (`PaperLib.Order.rankCount`, `PaperLib.Order.rankSeries`,
   `PaperLib.Order.charSeries`)**: rank-layer counts and Möbius-weighted formal power series on
   `PaperLib.Order.IsFiniteTypeNatGraded`, `OrderIso` invariance, unit invertibility, and closed
   evaluations `(1 - X)^{-n}` and `(1 - X)^n` on `Fin n → ℕ` (`[NeZero n]`).
3. **Filter-homogeneity reciprocal identity**: if every principal upper filter `Set.Ici p` is
   order-isomorphic to `P`, then `charSeries R P * rankSeries R P = 1` (and over a field `K`,
   `rankSeries K P = (charSeries K P)⁻¹`).
4. **Atom-join cutoff vanishing theorem**: in any finite-type $\mathbb{N}$-graded lattice `P`,
   with `s = (atomsFinset P).sup id` the join of all atoms, `IncidenceAlgebra.mu R ⊥ p = 0` for
   all `¬ p ≤ s` (via `IncidenceAlgebra.eulerChar_eq_zero_of_not_complementedLattice` on
   `Set.Icc ⊥ p`), so `charSeries R P = ((charPoly R (Set.Iic s) : Polynomial R) : PowerSeries R)`.

## Main definitions

- `PaperLib.Order.rankPoly`, `PaperLib.Order.charPoly`: rank and characteristic polynomials of a
  finite catenary partial order with bottom.
- `PaperLib.Order.rankCount`, `PaperLib.Order.rankSeries`, `PaperLib.Order.charSeries`: rank-layer
  counts and rank/characteristic formal power series of a finite-type $\mathbb{N}$-graded poset.
- `PaperLib.Order.atomsFinset`: finite set of all atoms of a finite-type $\mathbb{N}$-graded poset.

## Main results

- Polynomial API and evaluations (`PaperLib.Order.rankPoly_def`, `PaperLib.Order.coeff_rankPoly`,
  `PaperLib.Order.charPoly_def`, `PaperLib.Order.coeff_charPoly`,
  `PaperLib.OrderIso.rankPoly_eq`, `PaperLib.OrderIso.charPoly_eq`,
  `PaperLib.Order.constantCoeff_charPoly`, `PaperLib.Order.rankPoly_finset`,
  `PaperLib.Order.charPoly_finset`, `PaperLib.Order.rankPoly_modularM`,
  `PaperLib.Order.charPoly_modularM`).
- Power series API (`PaperLib.Order.rankCount_def`, `PaperLib.Order.rankCount_zero`,
  `PaperLib.OrderIso.rankCount_eq`, `PaperLib.Order.coeff_rankSeries`,
  `PaperLib.Order.constantCoeff_rankSeries`, `PaperLib.Order.isUnit_rankSeries`,
  `PaperLib.Order.coeff_charSeries`, `PaperLib.Order.constantCoeff_charSeries`,
  `PaperLib.Order.isUnit_charSeries`, `PaperLib.OrderIso.rankSeries_eq`,
  `PaperLib.OrderIso.charSeries_eq`).
- Reciprocity and coordinate lattices
  (`PaperLib.Order.charSeries_mul_rankSeries_of_filterHomogeneous`,
  `PaperLib.Order.rankSeries_eq_inv_charSeries_of_filterHomogeneous`,
  `PaperLib.Order.rankSeries_finFun_eq_mk_one_pow`, `PaperLib.Order.rankSeries_finFun`,
  `PaperLib.Order.rankSeries_finFun_field`, `PaperLib.Order.charSeries_finFun`).
- Atom-join cutoff vanishing (`PaperLib.Order.atomsFinset_def`, `PaperLib.Order.mem_atomsFinset`,
  `PaperLib.Order.mu_bot_eq_zero_of_not_le_sup_atoms`,
  `PaperLib.Order.charSeries_eq_charPoly_Iic_sup_atoms`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verw. Gebiete 2 (1964), 340–368,
  doi:10.1007/BF00531932.
-/

public section

open TauCeti.Order

open scoped Finset PaperLib.Order.GradedPoset

namespace PaperLib

namespace Order

private lemma mu_congr_inst {R P : Type*} [AddCommGroup R] [One R] [Preorder P]
    (l₁ l₂ : LocallyFiniteOrder P) (d₁ d₂ : DecidableEq P) (a b : P) :
    @IncidenceAlgebra.mu R P _ _ _ l₁ d₁ a b = @IncidenceAlgebra.mu R P _ _ _ l₂ d₂ a b := by
  obtain rfl := Subsingleton.elim l₁ l₂
  obtain rfl := Subsingleton.elim d₁ d₂
  rfl

/-! ### 1. Rank and Characteristic Polynomials of Finite Graded Posets -/

section FinitePolynomials

/-- The rank polynomial $\sum_{p \in P} X^{\rho(p)} \in R[X]$ of a finite catenary partial order
with least element `⊥`. -/
@[expose]
noncomputable def rankPoly (R : Type*) [Semiring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Finite P] : Polynomial R :=
  let _ : Fintype P := Fintype.ofFinite P
  ∑ p : P, Polynomial.X ^ gradedRank p

/-- Sum expansion of `PaperLib.Order.rankPoly` for an explicit `[Fintype P]`. -/
theorem rankPoly_def (R : Type*) [Semiring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Fintype P] :
    rankPoly R P = ∑ p : P, Polynomial.X ^ gradedRank p := by
  unfold rankPoly
  exact congrArg (fun inst : Fintype P ↦ @Finset.sum P _ _ (@Finset.univ P inst)
    fun p ↦ Polynomial.X ^ gradedRank p) (Subsingleton.elim _ _)

/-- The `n`-th coefficient of `PaperLib.Order.rankPoly R P` counts elements of rank `n`. -/
theorem coeff_rankPoly (R : Type*) [Semiring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Fintype P] (n : ℕ) :
    (rankPoly R P).coeff n = (#(Finset.univ.filter fun p : P ↦ gradedRank p = n) : R) := by
  rw [rankPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext p
  simp [eq_comm]

/-- The characteristic polynomial $\sum_{p \in P} \mu(\bot, p)\, X^{\rho(p)} \in R[X]$ of a
finite catenary partial order with least element `⊥`. -/
@[expose]
noncomputable def charPoly (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Finite P] : Polynomial R :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableEq P := Classical.decEq P
  let _ : DecidableLE P := Classical.decRel _
  let _ : DecidableLT P := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  ∑ p : P, Polynomial.C (IncidenceAlgebra.mu R ⊥ p) * Polynomial.X ^ gradedRank p

/-- Sum expansion of `PaperLib.Order.charPoly` for explicit
`[Fintype P] [LocallyFiniteOrder P] [DecidableEq P]`. -/
theorem charPoly_def (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] :
    charPoly R P =
      ∑ p : P, Polynomial.C (IncidenceAlgebra.mu R ⊥ p) * Polynomial.X ^ gradedRank p := by
  unfold charPoly
  dsimp only
  have huniv : @Finset.univ P (Fintype.ofFinite P) = Finset.univ :=
    congrArg (fun inst : Fintype P ↦ @Finset.univ P inst) (Subsingleton.elim _ _)
  rw [huniv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mu_congr_inst _ _ (Classical.decEq P) _]

/-- The `n`-th coefficient of `PaperLib.Order.charPoly R P` is the sum of `μ(⊥, p)` over elements
`p` of rank `n`. -/
theorem coeff_charPoly (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] (n : ℕ) :
    (charPoly R P).coeff n =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ gradedRank p = n), IncidenceAlgebra.mu R ⊥ p := by
  rw [charPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : gradedRank p = n
  · simp [h]
  · simp [h, Ne.symm]

/-- The constant coefficient of `PaperLib.Order.charPoly R P` is `1`. -/
@[simp]
theorem constantCoeff_charPoly (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsCatenary P] [Finite P] :
    (charPoly R P).coeff 0 = 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  rw [coeff_charPoly]
  have hfilt : Finset.univ.filter (fun p : P ↦ gradedRank p = 0) = {(⊥ : P)} := by
    ext p; simp
  rw [hfilt, Finset.sum_singleton, IncidenceAlgebra.mu_self]

end FinitePolynomials

end Order

namespace OrderIso

/-- Order isomorphisms preserve `PaperLib.Order.rankPoly`. -/
theorem rankPoly_eq {R P Q : Type*} [Semiring R] [PartialOrder P] [OrderBot P] [IsCatenary P]
    [Finite P] [PartialOrder Q] [OrderBot Q] [IsCatenary Q] [Finite Q] (e : P ≃o Q) :
    Order.rankPoly R P = Order.rankPoly R Q := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Order.rankPoly_def, Order.rankPoly_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun p ↦ ?_
  simp [PaperLib.OrderIso.map_gradedRank e p]

/-- Order isomorphisms preserve `PaperLib.Order.charPoly`. -/
theorem charPoly_eq {R P Q : Type*} [Ring R] [PartialOrder P] [OrderBot P] [IsCatenary P]
    [Finite P] [PartialOrder Q] [OrderBot Q] [IsCatenary Q] [Finite Q] (e : P ≃o Q) :
    Order.charPoly R P = Order.charPoly R Q := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableLE P := Classical.decRel _
  let _ : DecidableLT P := Classical.decRel _
  let _ : DecidableLE Q := Classical.decRel _
  let _ : DecidableLT Q := Classical.decRel _
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  let _ : LocallyFiniteOrder Q := Fintype.toLocallyFiniteOrder
  rw [Order.charPoly_def, Order.charPoly_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun p ↦ ?_
  have hbot : (⊥ : Q) = e ⊥ := e.map_bot.symm
  simp only [RelIso.coe_fn_toEquiv, PaperLib.OrderIso.map_gradedRank e p]
  rw [hbot, e.mu_map (⊥ : P) p]

end OrderIso

namespace Order

section ConcretePolynomials

private lemma sum_finset_pow_card_eq_one_add_pow {R : Type*} [Semiring R] (n : ℕ)
    (p : Polynomial R) (hp : Commute 1 p) :
    ∑ s : Finset (Fin n), p ^ #s = (1 + p) ^ n := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin n)))) (t := Finset.range (n + 1))
    (g := fun s ↦ #s) (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ s))) (fun s ↦ p ^ #s)
  rw [← hfib, add_comm 1 p, hp.symm.add_pow n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ #s = k), p ^ #s =
      ∑ _ ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ #s = k), p ^ k :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  have h2 : Finset.univ.filter (fun s : Finset (Fin n) ↦ #s = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s; simp [Finset.mem_powersetCard]
  rw [h1, h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]

/-- The rank polynomial of the finite Boolean cube `Finset (Fin n)` is `(1 + X) ^ n`. -/
theorem rankPoly_finset (R : Type*) [Semiring R] (n : ℕ) :
    rankPoly R (Finset (Fin n)) = (1 + Polynomial.X) ^ n := by
  rw [rankPoly_def]
  simp_rw [gradedRank_finset]
  exact sum_finset_pow_card_eq_one_add_pow n Polynomial.X (Commute.one_left _)

/-- The characteristic polynomial of the finite Boolean cube `Finset (Fin n)` is `(1 - X) ^ n`. -/
theorem charPoly_finset (R : Type*) [Ring R] (n : ℕ) :
    charPoly R (Finset (Fin n)) = (1 - Polynomial.X) ^ n := by
  rw [charPoly_def]
  simp_rw [gradedRank_finset]
  have hneg : ∀ s : Finset (Fin n),
      Polynomial.C (IncidenceAlgebra.mu R (⊥ : Finset (Fin n)) s) * Polynomial.X ^ #s =
        (-Polynomial.X) ^ #s := fun s ↦ by
    change Polynomial.C (IncidenceAlgebra.mu R ∅ s) * Polynomial.X ^ #s = _
    rw [IncidenceAlgebra.mu_finset_of_subset (Finset.empty_subset s), Finset.card_empty,
      Nat.sub_zero, map_pow, map_neg, map_one, ← neg_pow]
  simp_rw [hneg, sub_eq_add_neg]
  exact sum_finset_pow_card_eq_one_add_pow n (-Polynomial.X) (Commute.one_left _)

/-- The rank polynomial of the height-two modular lattice `_root_.ModularM (Fin n)` (`n ≠ 0`) is
`1 + n * X + X ^ 2`. -/
theorem rankPoly_modularM (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    rankPoly R (_root_.ModularM (Fin n)) =
      1 + (n : Polynomial R) * Polynomial.X + Polynomial.X ^ 2 := by
  rw [rankPoly_def]
  have huniv : (Finset.univ : Finset (_root_.ModularM (Fin n))) =
      insert .bot (insert .top (Finset.univ.image _root_.ModularM.atom)) :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ by cases x <;> simp
  have hsum : ∑ p : _root_.ModularM (Fin n), (Polynomial.X : Polynomial R) ^ gradedRank p =
      ((Polynomial.X : Polynomial R) ^
          gradedRank (_root_.ModularM.bot : _root_.ModularM (Fin n))) +
        ((Polynomial.X : Polynomial R) ^
            gradedRank (_root_.ModularM.top : _root_.ModularM (Fin n)) +
          ∑ i : Fin n,
            (Polynomial.X : Polynomial R) ^
              gradedRank (_root_.ModularM.atom i : _root_.ModularM (Fin n))) := by
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_image (f := fun p : _root_.ModularM (Fin n) ↦
        (Polynomial.X : Polynomial R) ^ gradedRank p)
        fun a _ b _ hab ↦ _root_.ModularM.atom.inj hab]
  obtain ⟨hbot, hatom, htop⟩ := gradedRank_modularM (I := Fin n)
  rw [hsum, hbot, htop]
  simp only [hatom, pow_zero, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  abel

/-- The characteristic polynomial of the height-two modular lattice `_root_.ModularM (Fin n)`
(`n ≠ 0`) is `1 - n * X + (n - 1) * X ^ 2`. -/
theorem charPoly_modularM (R : Type*) [Ring R] (n : ℕ) [NeZero n] :
    charPoly R (_root_.ModularM (Fin n)) =
      1 - (n : Polynomial R) * Polynomial.X + ((n : Polynomial R) - 1) * Polynomial.X ^ 2 := by
  classical
  let _ : DecidableLE (_root_.ModularM (Fin n)) := Classical.decRel _
  let _ : DecidableLT (_root_.ModularM (Fin n)) := Classical.decRel _
  let _ : LocallyFiniteOrder (_root_.ModularM (Fin n)) := Fintype.toLocallyFiniteOrder
  rw [charPoly_def]
  have huniv : (Finset.univ : Finset (_root_.ModularM (Fin n))) =
      insert .bot (insert .top (Finset.univ.image _root_.ModularM.atom)) :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ by cases x <;> simp
  have hsum : ∑ p : _root_.ModularM (Fin n),
        Polynomial.C (IncidenceAlgebra.mu R ⊥ p) * Polynomial.X ^ gradedRank p =
      Polynomial.C (IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) .bot) *
          Polynomial.X ^ gradedRank (_root_.ModularM.bot : _root_.ModularM (Fin n)) +
        (Polynomial.C (IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) .top) *
            Polynomial.X ^ gradedRank (_root_.ModularM.top : _root_.ModularM (Fin n)) +
          ∑ i : Fin n,
            Polynomial.C (IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) (.atom i)) *
              Polynomial.X ^ gradedRank (_root_.ModularM.atom i : _root_.ModularM (Fin n))) := by
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_image (f := fun p : _root_.ModularM (Fin n) ↦
        Polynomial.C (IncidenceAlgebra.mu R ⊥ p) * Polynomial.X ^ gradedRank p)
        fun a _ b _ hab ↦ _root_.ModularM.atom.inj hab]
  obtain ⟨hbot, hatom, htop⟩ := gradedRank_modularM (I := Fin n)
  have hmu_atom : ∀ i : Fin n, IncidenceAlgebra.mu R _root_.ModularM.bot (.atom i) = -1 :=
    fun i ↦ by
      change IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) (.atom i) = -1
      rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by simp)]
      have hIco : Finset.Ico (⊥ : _root_.ModularM (Fin n)) (.atom i) = {⊥} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]
        cases x with
        | bot => simp [lt_iff_le_not_ge, _root_.ModularM.le_def]
        | atom j =>
          simp only [_root_.ModularM.bot_eq, true_and, lt_iff_le_not_ge, _root_.ModularM.le_def,
            reduceCtorEq, false_or, or_false]
          exact ⟨fun ⟨h, hne⟩ ↦ (hne h.symm).elim, fun h ↦ by cases h⟩
        | top => simp [lt_iff_le_not_ge, _root_.ModularM.le_def]
      rw [hIco, Finset.sum_singleton, IncidenceAlgebra.mu_self]
  have hmu_top :
      IncidenceAlgebra.mu R (_root_.ModularM.bot : _root_.ModularM (Fin n)) .top = (n : R) - 1 := by
    change IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) .top = (n : R) - 1
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by simp)]
    have hIco : Finset.Ico (⊥ : _root_.ModularM (Fin n)) .top =
        insert .bot (Finset.univ.image _root_.ModularM.atom) := by
      ext x; cases x <;> simp [lt_iff_le_not_ge, _root_.ModularM.le_def]
    rw [hIco, Finset.sum_insert (by simp),
      Finset.sum_image (f := fun x : _root_.ModularM (Fin n) ↦ IncidenceAlgebra.mu R ⊥ x)
        fun a _ b _ hab ↦ _root_.ModularM.atom.inj hab]
    simp only [_root_.ModularM.bot_eq, IncidenceAlgebra.mu_self]
    simp_rw [hmu_atom]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_neg_one, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm]
  rw [hsum, hbot, htop]
  change Polynomial.C (IncidenceAlgebra.mu R (⊥ : _root_.ModularM (Fin n)) ⊥) * Polynomial.X ^ 0 +
      (Polynomial.C (IncidenceAlgebra.mu R _root_.ModularM.bot .top) * Polynomial.X ^ 2 +
        ∑ i : Fin n, Polynomial.C (IncidenceAlgebra.mu R _root_.ModularM.bot (.atom i)) *
          Polynomial.X ^ gradedRank (_root_.ModularM.atom i : _root_.ModularM (Fin n))) = _
  rw [IncidenceAlgebra.mu_self, hmu_top]
  simp only [hatom, hmu_atom, pow_zero, pow_one, mul_one, map_one, map_neg, map_sub,
    map_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [neg_one_mul, mul_neg, ← add_assoc, add_right_comm 1, ← sub_eq_add_neg]

end ConcretePolynomials

/-! ### 2. Rank and Characteristic Power Series of Finite-Type $\mathbb{N}$-Graded Posets -/

section Series

/-- The number of elements of rank `n` in a finite-type $\mathbb{N}$-graded poset `P`. -/
@[expose]
noncomputable def rankCount (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P]
    (n : ℕ) : ℕ :=
  #(rankFinset P n)

/-- Definitional unfolding of `PaperLib.Order.rankCount`. -/
theorem rankCount_def (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P] (n : ℕ) :
    rankCount P n = #(rankFinset P n) := rfl

/-- At rank `0`, `PaperLib.Order.rankCount P 0 = 1`. -/
@[simp]
theorem rankCount_zero (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P] :
    rankCount P 0 = 1 := by
  rw [rankCount_def, rankFinset_zero, Finset.card_singleton]

/-- The rank formal power series $\sum_{n \ge 0} |P_n| X^n \in R\llbracket X \rrbracket$ of a
finite-type $\mathbb{N}$-graded poset. -/
@[expose]
noncomputable def rankSeries (R : Type*) [Semiring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (rankCount P n : R)

/-- The `n`-th coefficient of `PaperLib.Order.rankSeries R P` is `(rankCount P n : R)`. -/
@[simp]
theorem coeff_rankSeries (R : Type*) [Semiring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] (n : ℕ) :
    PowerSeries.coeff n (rankSeries R P) = (rankCount P n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `PaperLib.Order.rankSeries R P` is `1`. -/
@[simp]
theorem constantCoeff_rankSeries (R : Type*) [Semiring R] (P : Type*) [PartialOrder P]
    [OrderBot P] [IsFiniteTypeNatGraded P] :
    PowerSeries.constantCoeff (rankSeries R P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rankSeries, rankCount_zero,
    Nat.cast_one]

/-- `PaperLib.Order.rankSeries R P` is a unit in `R⟦X⟧`. -/
theorem isUnit_rankSeries (R : Type*) [CommRing R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] :
    IsUnit (rankSeries R P) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_rankSeries]; exact isUnit_one)

/-- The characteristic formal power series $\sum_{n \ge 0} (\sum_{p \in P_n} \mu(\bot, p)) X^n
\in R\llbracket X \rrbracket$ of a finite-type $\mathbb{N}$-graded poset. -/
@[expose]
noncomputable def charSeries (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] : PowerSeries R :=
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeNatGraded P
  let _ : DecidableEq P := Classical.decEq P
  PowerSeries.mk fun n ↦ ∑ p ∈ rankFinset P n, IncidenceAlgebra.mu R ⊥ p

/-- The `n`-th coefficient of `PaperLib.Order.charSeries R P` for any `[LocallyFiniteOrder P]` and
`[DecidableEq P]`. -/
theorem coeff_charSeries (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] [LocallyFiniteOrder P] [DecidableEq P] (n : ℕ) :
    PowerSeries.coeff n (charSeries R P) =
      ∑ p ∈ rankFinset P n, IncidenceAlgebra.mu R ⊥ p := by
  unfold charSeries
  rw [PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact mu_congr_inst (locallyFiniteOrderOfFiniteTypeNatGraded P) _ (Classical.decEq P) _ _ _

/-- The constant coefficient of `PaperLib.Order.charSeries R P` is `1`. -/
@[simp]
theorem constantCoeff_charSeries (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] :
    PowerSeries.constantCoeff (charSeries R P) = 1 := by
  classical
  let _ := locallyFiniteOrderOfFiniteTypeNatGraded P
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_charSeries, rankFinset_zero,
    Finset.sum_singleton, IncidenceAlgebra.mu_self]

/-- `PaperLib.Order.charSeries R P` is a unit in `R⟦X⟧`. -/
theorem isUnit_charSeries (R : Type*) [CommRing R] (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] :
    IsUnit (charSeries R P) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_charSeries]; exact isUnit_one)

end Series

end Order

namespace OrderIso

/-- Order isomorphisms preserve `PaperLib.Order.rankCount`. -/
theorem rankCount_eq {P Q : Type*} [PartialOrder P] [OrderBot P] [Order.IsFiniteTypeNatGraded P]
    [PartialOrder Q] [OrderBot Q] [Order.IsFiniteTypeNatGraded Q] (e : P ≃o Q) (n : ℕ) :
    Order.rankCount P n = Order.rankCount Q n := by
  rw [Order.rankCount_def, Order.rankCount_def, ← PaperLib.OrderIso.map_rankFinset e n,
    Finset.card_map]

/-- Order isomorphisms preserve `PaperLib.Order.rankSeries`. -/
theorem rankSeries_eq {R P Q : Type*} [Semiring R] [PartialOrder P] [OrderBot P]
    [Order.IsFiniteTypeNatGraded P] [PartialOrder Q] [OrderBot Q]
    [Order.IsFiniteTypeNatGraded Q] (e : P ≃o Q) :
    Order.rankSeries R P = Order.rankSeries R Q := by
  ext n
  simp [rankCount_eq e n]

/-- Order isomorphisms preserve `PaperLib.Order.charSeries`. -/
theorem charSeries_eq {R P Q : Type*} [Ring R] [PartialOrder P] [OrderBot P]
    [Order.IsFiniteTypeNatGraded P] [PartialOrder Q] [OrderBot Q]
    [Order.IsFiniteTypeNatGraded Q] (e : P ≃o Q) :
    Order.charSeries R P = Order.charSeries R Q := by
  classical
  let _ := Order.locallyFiniteOrderOfFiniteTypeNatGraded P
  let _ := Order.locallyFiniteOrderOfFiniteTypeNatGraded Q
  ext n
  rw [Order.coeff_charSeries, Order.coeff_charSeries, ← PaperLib.OrderIso.map_rankFinset e n,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change IncidenceAlgebra.mu R ⊥ p = IncidenceAlgebra.mu R (⊥ : Q) (e p)
  rw [← e.map_bot, e.mu_map]

end OrderIso

namespace Order

/-! ### 3. Filter-Homogeneity Reciprocal Identity and `Fin n → ℕ` Series -/

section FilterHomogeneity

/-- **Filter-homogeneity reciprocal identity**: in any finite-type $\mathbb{N}$-graded poset
where every principal upper filter `Set.Ici p` is order-isomorphic to `P`,
`charSeries R P * rankSeries R P = 1`. -/
theorem charSeries_mul_rankSeries_of_filterHomogeneous (R : Type*) [Ring R] (P : Type*)
    [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P]
    (hHom : ∀ p : P, Nonempty (Set.Ici p ≃o P)) :
    charSeries R P * rankSeries R P = 1 := by
  classical
  let _ := locallyFiniteOrderOfFiniteTypeNatGraded P
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp_rw [coeff_charSeries, coeff_rankSeries]
  have hfib : ∀ k : ℕ, ∀ p ∈ rankFinset P k, k ≤ n →
      (rankCount P (n - k) : R) =
        ∑ q ∈ rankFinset P n, if p ≤ q then (1 : R) else 0 := fun k p hp hkn ↦ by
    obtain ⟨e⟩ := hHom p
    have hcard : rankCount P (n - k) = #(rankFinset (Set.Ici p) (n - k)) := by
      rw [rankCount_def, ← PaperLib.OrderIso.map_rankFinset e.symm (n - k), Finset.card_map]
    have hbij : #(rankFinset (Set.Ici p) (n - k)) =
        #((rankFinset P n).filter fun q ↦ p ≤ q) := by
      refine Finset.card_nbij' (fun q ↦ q.1)
        (fun q ↦ if h : q ∈ Set.Ici p then ⟨q, h⟩ else ⊥) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, mem_rankFinset] at hq
        rw [Finset.mem_coe, Finset.mem_filter, mem_rankFinset]
        have hrk : gradedRank p = k := mem_rankFinset.mp hp
        refine ⟨?_, q.2⟩
        dsimp only
        rw [gradedRank_coe_Ici p q, hrk, hq]
        omega
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter, mem_rankFinset] at hq
        rw [Finset.mem_coe, mem_rankFinset]
        have hqp : q ∈ Set.Ici p := hq.2
        dsimp only
        rw [dite_eq_left hqp, gradedRank_Ici p ⟨q, hqp⟩, hq.1, mem_rankFinset.mp hp]
      · intro q _
        have hq : q.1 ∈ Set.Ici p := q.2
        exact Subtype.ext (by dsimp only; rw [dite_eq_left hq])
      · intro q hq
        have hqp : q ∈ Set.Ici p := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        dsimp only
        rw [dite_eq_left hqp]
    rw [hcard, hbij, Finset.sum_boole]
  have hdiag :
      ∑ x ∈ Finset.antidiagonal n,
        (∑ p ∈ rankFinset P x.1, IncidenceAlgebra.mu R ⊥ p) * (rankCount P x.2 : R) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ rankFinset P k, IncidenceAlgebra.mu R ⊥ p) * (rankCount P (n - k) : R) := by
    refine Finset.sum_nbij' (fun x ↦ x.1) (fun k ↦ (k, n - k))
      (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_antidiagonal.mp hx ▸
        Nat.le_add_right x.1 x.2)))
      (fun k hk ↦ Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel'
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
      (fun x hx ↦ Prod.ext rfl (by
        have h := Finset.mem_antidiagonal.mp hx
        omega))
      (fun k _ ↦ rfl)
      (fun x hx ↦ by
        have h := Finset.mem_antidiagonal.mp hx
        rw [show x.2 = n - x.1 by omega])
  rw [hdiag]
  have hswap :
      (∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ rankFinset P k, IncidenceAlgebra.mu R ⊥ p) * (rankCount P (n - k) : R)) =
      ∑ q ∈ rankFinset P n,
        ∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ rankFinset P k, if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0 := by
    calc ∑ k ∈ Finset.range (n + 1),
          (∑ p ∈ rankFinset P k, IncidenceAlgebra.mu R ⊥ p) * (rankCount P (n - k) : R)
        = ∑ k ∈ Finset.range (n + 1), ∑ p ∈ rankFinset P k,
            IncidenceAlgebra.mu R ⊥ p * (rankCount P (n - k) : R) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ k ∈ Finset.range (n + 1), ∑ p ∈ rankFinset P k,
            ∑ q ∈ rankFinset P n, if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0 :=
          Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ by
            rw [hfib k p hp (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ k ∈ Finset.range (n + 1), ∑ q ∈ rankFinset P n, ∑ p ∈ rankFinset P k,
            if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q ∈ rankFinset P n, ∑ k ∈ Finset.range (n + 1), ∑ p ∈ rankFinset P k,
            if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0 := Finset.sum_comm
  rw [hswap]
  have hinner : ∀ q ∈ rankFinset P n,
      (∑ k ∈ Finset.range (n + 1), ∑ p ∈ rankFinset P k,
        if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0) = if (⊥ : P) = q then 1 else 0 := by
    intro q hq
    have hq_rank : gradedRank q = n := mem_rankFinset.mp hq
    have hparts : (Finset.range (n + 1)).biUnion (rankFinset P) ∩ Finset.Iic q =
        Finset.Icc (⊥ : P) q := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range, mem_rankFinset,
        Finset.mem_Iic, Finset.mem_Icc]
      refine ⟨fun ⟨_, hpq⟩ ↦ ⟨bot_le, hpq⟩, fun ⟨_, hpq⟩ ↦ ⟨⟨gradedRank p, ?_, rfl⟩, hpq⟩⟩
      exact Nat.lt_succ_of_le ((gradedRank_mono hpq).trans_eq hq_rank)
    have hdisj : ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint (rankFinset P) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hij ((mem_rankFinset.mp hp1).symm.trans (mem_rankFinset.mp hp2))
    have hbiUnion :
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ rankFinset P k,
          (if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0) =
        ∑ p ∈ (Finset.range (n + 1)).biUnion (rankFinset P),
          if p ≤ q then IncidenceAlgebra.mu R ⊥ p else 0 :=
      (Finset.sum_biUnion hdisj).symm
    rw [hbiUnion, ← Finset.sum_filter,
      show ((Finset.range (n + 1)).biUnion (rankFinset P)).filter (fun p ↦ p ≤ q) =
        Finset.Icc (⊥ : P) q by
        rw [← hparts]; ext p; simp [Finset.mem_inter, Finset.mem_filter]]
    exact IncidenceAlgebra.sum_Icc_mu_right ⊥ q
  rw [Finset.sum_congr rfl hinner]
  rcases n with _ | n
  · simp
  · have hbot_not : (⊥ : P) ∉ rankFinset P (n + 1) := by simp [mem_rankFinset]
    rw [Finset.sum_eq_zero fun q hq ↦ ite_eq_right fun heq ↦ hbot_not (by rwa [heq])]
    simp

/-- Over a field `K`, every filter-homogeneous finite-type $\mathbb{N}$-graded poset satisfies
`rankSeries K P = (charSeries K P)⁻¹`. -/
theorem rankSeries_eq_inv_charSeries_of_filterHomogeneous (K : Type*) [Field K] (P : Type*)
    [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P]
    (hHom : ∀ p : P, Nonempty (Set.Ici p ≃o P)) :
    rankSeries K P = (charSeries K P)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact charSeries_mul_rankSeries_of_filterHomogeneous K P hHom

private lemma rankSeries_finFun_succ (R : Type*) [CommSemiring R] (d : ℕ) :
    rankSeries R (Fin (d + 1) → ℕ) = (PowerSeries.mk 1 : PowerSeries R) ^ (d + 1) := by
  induction d with
  | zero =>
    ext k
    rw [pow_one, coeff_rankSeries, PowerSeries.coeff_mk, Pi.one_apply, rankCount_def]
    have hcard : rankFinset (Fin 1 → ℕ) k = {fun _ ↦ k} := by
      ext x
      simp only [mem_rankFinset, Finset.mem_singleton, gradedRank_finFun, Fin.sum_univ_one]
      exact ⟨fun hk ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ hk, fun h ↦ by simp [h]⟩
    rw [hcard, Finset.card_singleton, Nat.cast_one]
  | succ d ih =>
    ext k
    rw [pow_succ', ← ih, coeff_rankSeries, PowerSeries.coeff_mul, rankCount_def]
    have hsum_card : #(rankFinset (Fin (d + 2) → ℕ) k) =
        ∑ p ∈ Finset.antidiagonal k, #(rankFinset (Fin (d + 1) → ℕ) p.2) := by
      have hcard_sigma :
          (∑ p ∈ Finset.antidiagonal k, #(rankFinset (Fin (d + 1) → ℕ) p.2)) =
            #(Finset.antidiagonal k |>.sigma fun p ↦ rankFinset (Fin (d + 1) → ℕ) p.2) :=
        (Finset.card_sigma (s := Finset.antidiagonal k)
          (t := fun p ↦ rankFinset (Fin (d + 1) → ℕ) p.2)).symm
      rw [hcard_sigma]
      refine Finset.card_nbij' (fun x ↦ ⟨(x 0, k - x 0), Fin.tail x⟩)
        (fun s ↦ Fin.cons s.1.1 s.2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, mem_rankFinset, gradedRank_finFun, Fin.sum_univ_succ] at hx
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, mem_rankFinset,
          gradedRank_finFun]
        have hsum : x 0 + ∑ i : Fin (d + 1), x i.succ = k := hx
        exact ⟨Nat.add_sub_of_le (hsum ▸ Nat.le_add_right _ _), by
          change ∑ i : Fin (d + 1), x i.succ = k - x 0
          omega⟩
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, mem_rankFinset,
          gradedRank_finFun] at hs
        rw [Finset.mem_coe, mem_rankFinset, gradedRank_finFun, Fin.sum_univ_succ]
        change s.1.1 + ∑ i, s.2 i = k
        rw [hs.2, hs.1]
      · intro x _
        ext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        have htail : k - s.1.1 = s.1.2 := by omega
        have h0 : (Fin.cons s.1.1 s.2 : Fin (d + 2) → ℕ) 0 = s.1.1 := rfl
        apply Sigma.ext
        · apply Prod.ext
          · exact h0
          · simpa [h0] using htail
        · exact heq_of_eq rfl
    rw [hsum_card, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_mk, Pi.one_apply, one_mul, coeff_rankSeries, rankCount_def]

/-- Over any commutative semiring `R`, `rankSeries R (Fin n → ℕ) = (PowerSeries.mk 1) ^ n`
whenever `n ≠ 0`. -/
theorem rankSeries_finFun_eq_mk_one_pow (R : Type*) [CommSemiring R] (n : ℕ) [NeZero n] :
    rankSeries R (Fin n → ℕ) = (PowerSeries.mk 1 : PowerSeries R) ^ n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hd
  exact rankSeries_finFun_succ R d

/-- Over any commutative ring `R`, `rankSeries R (Fin n → ℕ)` equals
`(PowerSeries.invOneSubPow R n).val`. -/
theorem rankSeries_finFun (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    rankSeries R (Fin n → ℕ) = (PowerSeries.invOneSubPow R n).val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hd
  rw [rankSeries_finFun_eq_mk_one_pow, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.mk_one_pow_eq_mk_choose_add]

/-- Over any field `K`, `rankSeries K (Fin n → ℕ) = ((1 - PowerSeries.X) ^ n)⁻¹`. -/
theorem rankSeries_finFun_field (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    rankSeries K (Fin n → ℕ) = ((1 - PowerSeries.X : PowerSeries K) ^ n)⁻¹ := by
  rw [rankSeries_finFun]
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · simp [map_pow, map_sub]
  · rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow K n]
    exact (PowerSeries.invOneSubPow K n).val_inv

/-- Over any commutative ring `R`, `charSeries R (Fin n → ℕ) = (1 - PowerSeries.X) ^ n` whenever
`n ≠ 0`. -/
theorem charSeries_finFun (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    charSeries R (Fin n → ℕ) = (1 - PowerSeries.X) ^ n := by
  have hhom : ∀ p : Fin n → ℕ, Nonempty (Set.Ici p ≃o (Fin n → ℕ)) := fun p ↦
    ⟨{ toFun := fun q i ↦ q.1 i - p i
       invFun := fun x ↦ ⟨fun i ↦ p i + x i, Set.mem_Ici.mpr fun i ↦ Nat.le_add_right _ _⟩
       left_inv := fun q ↦ Subtype.ext (funext fun i ↦ Nat.add_sub_cancel' (q.2 i))
       right_inv := fun x ↦ funext fun i ↦ Nat.add_sub_cancel_left (p i) (x i)
       map_rel_iff' := @fun q₁ q₂ ↦ by
         change (∀ i, q₁.1 i - p i ≤ q₂.1 i - p i) ↔ q₁ ≤ q₂
         rw [← Subtype.coe_le_coe, Pi.le_def]
         refine ⟨fun h i ↦ ?_, fun h i ↦ Nat.sub_le_sub_right (h i) (p i)⟩
         have h1 : p i ≤ (q₁ : Fin n → ℕ) i := q₁.2 i
         have h2 : p i ≤ (q₂ : Fin n → ℕ) i := q₂.2 i
         have hi : (q₁ : Fin n → ℕ) i - p i ≤ (q₂ : Fin n → ℕ) i - p i := h i
         omega }⟩
  have hmul := charSeries_mul_rankSeries_of_filterHomogeneous R (Fin n → ℕ) hhom
  rw [rankSeries_finFun] at hmul
  calc charSeries R (Fin n → ℕ)
      = charSeries R (Fin n → ℕ) * ((PowerSeries.invOneSubPow R n).val *
          (1 - PowerSeries.X : PowerSeries R) ^ n) := by
        rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow R n,
          (PowerSeries.invOneSubPow R n).val_inv, mul_one]
    _ = (charSeries R (Fin n → ℕ) * (PowerSeries.invOneSubPow R n).val) *
          (1 - PowerSeries.X) ^ n := (mul_assoc _ _ _).symm
    _ = (1 - PowerSeries.X) ^ n := by rw [hmul, one_mul]

end FilterHomogeneity

/-! ### 4. Atom-Join Cutoff Vanishing Theorem -/

section Cutoff

/-- The finite set of all atoms in a finite-type $\mathbb{N}$-graded poset `P`, coinciding with
`PaperLib.Order.rankFinset P 1`. -/
@[expose]
noncomputable def atomsFinset (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P] :
    Finset P :=
  rankFinset P 1

/-- Definitional unfolding of `PaperLib.Order.atomsFinset`. -/
theorem atomsFinset_def (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P] :
    atomsFinset P = rankFinset P 1 := rfl

/-- Membership in `PaperLib.Order.atomsFinset P` characterizes atoms of `P`. -/
@[simp, grind =]
theorem mem_atomsFinset {P : Type*} [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P]
    {a : P} : a ∈ atomsFinset P ↔ IsAtom a := by
  rw [atomsFinset_def, mem_rankFinset, gradedRank_eq_one_iff_isAtom]

/-- **Core cutoff vanishing theorem**: in a finite-type $\mathbb{N}$-graded lattice `P`, let
`s = (atomsFinset P).sup id` be the join of all atoms. Then `IncidenceAlgebra.mu R ⊥ p = 0` for
every element `p : P` with `¬ p ≤ s`. -/
theorem mu_bot_eq_zero_of_not_le_sup_atoms {R P : Type*} [Ring R] [Lattice P] [OrderBot P]
    [IsFiniteTypeNatGraded P] [LocallyFiniteOrder P] [DecidableEq P] {p : P}
    (hp : ¬ p ≤ (atomsFinset P).sup id) :
    IncidenceAlgebra.mu R (⊥ : P) p = 0 := by
  classical
  let s : P := (atomsFinset P).sup id
  let _ : Fact ((⊥ : P) ≤ p) := ⟨bot_le⟩
  have hnot : ¬ ComplementedLattice (Set.Icc (⊥ : P) p) := by
    intro hcomp
    let t : Set.Icc (⊥ : P) p := ⟨s ⊓ p, ⟨bot_le, inf_le_right⟩⟩
    obtain ⟨x, hx⟩ := hcomp.exists_isCompl t
    have hx_compl : x.1 ⊓ (s ⊓ p) = ⊥ ∧ x.1 ⊔ (s ⊓ p) = p :=
      (Set.Icc.isCompl_iff (a := (⊥ : P)) (b := p)).mp hx.symm
    have hx_ne : x.1 ≠ ⊥ := fun hbot ↦ by
      apply hp
      rw [← hx_compl.2, hbot, bot_sup_eq]
      exact inf_le_left
    have hbot_lt : (⊥ : P) < x.1 := bot_lt_iff_ne_bot.mpr hx_ne
    obtain ⟨a, ha_cov, ha_le⟩ := exists_covBy_le_of_lt_of_isCatenary hbot_lt
    have ha_atom : IsAtom a := bot_covBy_iff.mp ha_cov
    have ha_le_s : a ≤ s := Finset.le_sup (f := id) (mem_atomsFinset.mpr ha_atom)
    have ha_le_sp : a ≤ s ⊓ p := le_inf ha_le_s (ha_le.trans x.2.2)
    have ha_le_bot : a ≤ ⊥ := hx_compl.1 ▸ le_inf ha_le ha_le_sp
    exact ha_atom.ne_bot (le_bot_iff.mp ha_le_bot)
  have heuler := IncidenceAlgebra.eulerChar_eq_zero_of_not_complementedLattice (𝕜 := R) hnot
  have hmu :
      IncidenceAlgebra.eulerChar R (Set.Icc (⊥ : P) p) = IncidenceAlgebra.mu R (⊥ : P) p := by
    change IncidenceAlgebra.mu R (⊥ : Set.Icc (⊥ : P) p) (⊤ : Set.Icc (⊥ : P) p) = _
    exact IncidenceAlgebra.mu_subtype_Icc (𝕜 := R)
      (⊥ : Set.Icc (⊥ : P) p) (⊤ : Set.Icc (⊥ : P) p)
  rw [← hmu, heuler]

/-- **Cutoff polynomial theorem**: in any finite-type $\mathbb{N}$-graded lattice `P`, with
`s = (atomsFinset P).sup id` the join of all atoms, `PaperLib.Order.charSeries R P` is the
polynomial `PaperLib.Order.charPoly R (Set.Iic s)`. -/
theorem charSeries_eq_charPoly_Iic_sup_atoms (R : Type*) [Ring R] (P : Type*) [Lattice P]
    [OrderBot P] [IsFiniteTypeNatGraded P] :
    charSeries R P =
      ((charPoly R (Set.Iic ((atomsFinset P).sup id)) : Polynomial R) : PowerSeries R) := by
  classical
  set s : P := (atomsFinset P).sup id
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeNatGraded P
  let _ : Fintype (Set.Iic s) := Fintype.ofFinite (Set.Iic s)
  ext n
  rw [coeff_charSeries, Polynomial.coeff_coe, coeff_charPoly]
  rw [← Finset.sum_filter_add_sum_filter_not (rankFinset P n) (fun p ↦ p ≤ s)]
  have hzero : ∑ p ∈ (rankFinset P n).filter (fun p ↦ ¬ p ≤ s), IncidenceAlgebra.mu R ⊥ p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ mu_bot_eq_zero_of_not_le_sup_atoms (Finset.mem_filter.mp hp).2
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun p ↦ if h : p ∈ Set.Iic s then ⟨p, h⟩ else ⊥)
    (fun q : Set.Iic s ↦ q.1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hps : p ∈ Set.Iic s := hmem.2
    have hpr : gradedRank p = n := mem_rankFinset.mp hmem.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [dite_eq_left hps]
    simpa [gradedRank_Iic] using hpr
  · intro q hq
    have hqr := (Finset.mem_filter.mp hq).2
    rw [Finset.mem_filter, mem_rankFinset]
    exact ⟨by simpa [gradedRank_Iic] using hqr, q.2⟩
  · intro p hp
    have hps : p ∈ Set.Iic s := (Finset.mem_filter.mp hp).2
    rw [dite_eq_left hps]
  · intro q _
    have hq : q.1 ∈ Set.Iic s := q.2
    rw [dite_eq_left hq]
  · intro p hp
    have hps : p ∈ Set.Iic s := (Finset.mem_filter.mp hp).2
    rw [dite_eq_left hps]
    exact (IncidenceAlgebra.mu_subtype_Iic (𝕜 := R) (⊥ : Set.Iic s) ⟨p, hps⟩).symm

end Cutoff

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem graded_generating_function_witnesses :
    rankPoly ℤ (_root_.ModularM (Fin 3)) = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 ∧
      charPoly ℤ (_root_.ModularM (Fin 3)) = 1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2 ∧
      charPoly ℤ (Finset (Fin 3)) = (1 - Polynomial.X) ^ 3 ∧
      charSeries ℤ (Fin 2 → ℕ) = (1 - PowerSeries.X) ^ 2 ∧
      rankSeries ℤ (Fin 2 → ℕ) = (PowerSeries.invOneSubPow ℤ 2).val ∧
      charSeries ℤ (Fin 2 → ℕ) * rankSeries ℤ (Fin 2 → ℕ) = 1 ∧
      IncidenceAlgebra.mu ℤ (0 : Fin 2 → ℕ) ![2, 0] = 0 := by
  have hrankM :
      rankPoly ℤ (_root_.ModularM (Fin 3)) = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
    simpa using rankPoly_modularM ℤ 3
  have hcharM : charPoly ℤ (_root_.ModularM (Fin 3)) =
      1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    have h := charPoly_modularM ℤ 3
    norm_num at h ⊢
    exact h
  have hcharB : charPoly ℤ (Finset (Fin 3)) = (1 - Polynomial.X) ^ 3 :=
    charPoly_finset ℤ 3
  have hcharF : charSeries ℤ (Fin 2 → ℕ) = (1 - PowerSeries.X) ^ 2 :=
    charSeries_finFun ℤ 2
  have hrankF : rankSeries ℤ (Fin 2 → ℕ) = (PowerSeries.invOneSubPow ℤ 2).val :=
    rankSeries_finFun ℤ 2
  have hprod : charSeries ℤ (Fin 2 → ℕ) * rankSeries ℤ (Fin 2 → ℕ) = 1 := by
    rw [hcharF, hrankF, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ 2]
    exact (PowerSeries.invOneSubPow ℤ 2).inv_val
  have hcut : IncidenceAlgebra.mu ℤ (0 : Fin 2 → ℕ) ![2, 0] = 0 := by
    refine mu_bot_eq_zero_of_not_le_sup_atoms ?_
    intro hle
    have hle0 := hle 0
    have hs0 : ((atomsFinset (Fin 2 → ℕ)).sup id) 0 ≤ 1 := by
      have hsup : (Finset.sup (atomsFinset (Fin 2 → ℕ)) id) ≤ fun _ ↦ 1 :=
        Finset.sup_le fun a ha ↦ fun i ↦ by
          have ha1 := (mem_rankFinset.mp ha : gradedRank a = 1)
          rw [gradedRank_finFun] at ha1
          have hi := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [ha1] at hi
          exact hi
      exact hsup 0
    have h2 : (2 : ℕ) ≤ 1 := hle0.trans hs0
    omega
  exact ⟨hrankM, hcharM, hcharB, hcharF, hrankF, hprod, hcut⟩

end Witnesses

end Order

end PaperLib
