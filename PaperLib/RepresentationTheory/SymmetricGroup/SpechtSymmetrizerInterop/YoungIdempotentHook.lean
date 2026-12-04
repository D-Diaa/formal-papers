/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import PaperLib.RepresentationTheory.SymmetricGroup.ExcedanceCommutation
public import PaperLib.RepresentationTheory.SymmetricGroup.Giambelli
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Young Symmetrizer Idempotents, Dominance Annihilation, Hook Cases, and Excedance Traces

This module develops Young symmetrizer orthogonality and dominance annihilation, quasi-idempotency
and normalized idempotents, primitive central projections in characteristic zero, cyclic polytabloid
generation, explicit trivial/sign/standard/hook Specht module identifications, and
excedance–antiexcedance group-algebra traces for the symmetric group
$\mathfrak{S}_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.normalizedYoungIdempotent`: the normalized Young
  idempotent $e_\mu = \frac{\dim_{\mathbb{Q}} S^\mu}{n!}\, c_\mu \in k[\mathfrak{S}_n]$ over any
  commutative $\mathbb{Q}$-algebra $k$.

## Main results

Inside `PaperLib.RepresentationTheory.SymmetricGroup`:

* `dominance_rowColSymmetrizer_annihilation`, `youngSymmetrizer_mul_of_ne`: von Neumann's dominance
  annihilation theorem ($b_t x a_{s'} = 0$, $a_{s'} x b_t = 0$, and $c_t x c_{s'} = 0$ when
  $\mathrm{shape}(D_1)$ does not dominate $\mathrm{shape}(D_2)$) together with full
  distinct-partition orthogonality $c_\mu x c_\nu = 0$ for $\mu \ne \nu$ over any commutative
  $\mathbb{Q}$-algebra $k$.
* `youngSymmetrizer_quasiIdempotent_scalar`, `normalizedYoungIdempotent_def`,
  `normalizedYoungIdempotent_eq_inv_prod_hookLength_smul`,
  `isIdempotentElem_normalizedYoungIdempotent`, `normalizedYoungIdempotent_mul_self`,
  `normalizedYoungIdempotent_mul_mul_of_ne`, `normalizedYoungIdempotent_mul_of_ne`,
  `normalizedYoungIdempotent_coeff_one`, `coeff_normalizedYoungIdempotent`,
  `map_normalizedYoungIdempotent`, `normalizedYoungIdempotent_ne_zero`,
  `spechtCentralIdempotent_eq_conj_sum_youngSymmetrizer`,
  `spechtCentralIdempotent_mul_youngSymmetrizer`,
  `spechtCentralIdempotent_mul_normalizedYoungIdempotent`:
  quasi-idempotency scalar unification ($n! / \dim_{\mathbb{Q}} S^\mu = n! / f^\mu =
  \prod_{c \in D} h_D(c)$), idempotence, orthogonality, base-change, and central-projection
  identities linking `TauCeti.spechtCentralIdempotent` $z_\mu$ to $c_\mu$ and $e_\mu$.
* `polytabloid_cyclic_generates_spechtModule`: cyclic generation of Specht modules by a single
  polytabloid over arbitrary commutative rings and its rational comparison isomorphism with the
  left ideal $\mathbb{Q}[\mathfrak{S}_n] c_t$.
* `spechtModule_trivial_sign_hookCases`: explicit trivial $(n)$, sign $(1^n)$, standard
  $(n + 1, 1)$, and general hook $(n - i, 1^i)$ identifications, hook-length products, Frobenius
  coordinates, and specialization of the Giambelli derangement character bound.
* `mem_derangements_iff_excedance_add_deficiency_eq`,
  `single_revPerm_mul_excedanceDeficiencySum_mul_single_revPerm`,
  `excedanceElement_spechtAction_bridge`: derangement characterization via excedances and
  deficiencies, order-reversal conjugation symmetry over arbitrary commutative rings $R$, traces and
  scalar actions of $\mathbf{X}_{a,b}$ on Specht modules, commutation with
  `TauCeti.spechtCentralIdempotent` and conditional commutation on $S^\mu$, and derangement trace
  bounds when $a + b = n$.

## References

* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry* (1997),
  London Mathematical Society Student Texts 35, Section 7.2, ISBN 978-0-521-56724-4.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions* (2001), Graduate Texts in Mathematics 203, Chapters 2–3 (§§2.2–2.6, §3.10), ISBN
  978-0-387-95067-9.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Graduate
  Texts in Mathematics 129, Lecture 4 (§§4.1–4.2, Lemma 4.26), ISBN 978-0-387-97495-8.

## Tags

symmetric group, Young symmetrizer, Specht module, dominance order, hook partition,
central idempotent, excedance
-/

public section

namespace PaperLib.RepresentationTheory.SymmetricGroup

open Module TauCeti TauCeti.YoungTableau YoungDiagram

section DominanceAnnihilation

private theorem domCongr_swap {m n : ℕ} (h : m = n) (x y : Fin m) :
    (finCongr h).permCongrHom (Equiv.swap x y) =
      Equiv.swap (finCongr h x) (finCongr h y) := by
  ext z
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, finCongr_symm, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]

private theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℚ M] {z : M}
    (h : z = -z) : z = 0 := by
  have h2 : (2 : ℚ) • z = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem mul_mul_eq_zero_of_mul_single_mul_eq_zero {k G : Type*} [CommRing k] [Group G]
    (a b x : MonoidAlgebra k G) (h : ∀ σ : G, a * MonoidAlgebra.single σ (1 : k) * b = 0) :
    a * x * b = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [mul_add, add_mul, hy, hz, add_zero]
  | single σ r =>
    rw [show MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : k) by simp,
      mul_smul_comm, smul_mul_assoc, h σ, smul_zero]

private theorem exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates_diagram
    {D₁ D₂ : YoungDiagram} (hcard : D₁.card = D₂.card)
    (hdom : ¬ (shapePartition D₁).Dominates
      (Equiv.cast (congrArg Nat.Partition hcard.symm) (shapePartition D₂)))
    (t : YoungTableau D₁) (s : YoungTableau D₂) (τ : Equiv.Perm (Fin D₁.card)) :
    ∃ x y : Fin D₂.card, x ≠ y ∧ rowIndex s x = rowIndex s y ∧
      colIndex t (τ (finCongr hcard.symm x)) = colIndex t (τ (finCongr hcard.symm y)) := by
  by_contra hcon
  push Not at hcon
  refine hdom (Nat.Partition.dominates_iff.mpr fun k ↦ ?_)
  rw [parts_equivCast hcard.symm, shapePartition_parts_sort, shapePartition_parts_sort]
  exact sum_take_rowLens_le_of_injective t s ((finCongr hcard.symm).trans τ)
    (fun x y hr hc ↦ by by_contra hxy; exact hcon x y hxy hr hc) k

private theorem columnAntisymmetrizer_mul_single_mul_transported_rowSymmetrizer_eq_zero
    {D₁ D₂ : YoungDiagram} (hcard : D₁.card = D₂.card)
    (hdom : ¬ (shapePartition D₁).Dominates
      (Equiv.cast (congrArg Nat.Partition hcard.symm) (shapePartition D₂)))
    (t : YoungTableau D₁) (s : YoungTableau D₂) (σ : Equiv.Perm (Fin D₁.card)) :
    columnAntisymmetrizer (R := ℚ) t * MonoidAlgebra.single σ (1 : ℚ) *
      MonoidAlgebra.domCongr ℚ ℚ (finCongr hcard.symm).permCongrHom
        (rowSymmetrizer (R := ℚ) s) = 0 := by
  let e := (finCongr hcard.symm).permCongrHom
  let a' := MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s)
  obtain ⟨x, y, hxy, hrow, hcol⟩ :=
    exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates_diagram hcard hdom t s σ
  let u := σ (finCongr hcard.symm x)
  let v := σ (finCongr hcard.symm y)
  have huv : u ≠ v := fun h ↦ hxy ((finCongr hcard.symm).injective (σ.injective h))
  have habs_col : columnAntisymmetrizer (R := ℚ) t * MonoidAlgebra.single (Equiv.swap u v) 1 =
      -(columnAntisymmetrizer (R := ℚ) t) := by
    have h := mul_columnAntisymmetrizer_right (R := ℚ) t
      ⟨Equiv.swap u v, swap_mem_colSubgroup hcol⟩
    rw [Equiv.Perm.sign_swap huv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul] at h
    exact h
  have habs_row : MonoidAlgebra.single (Equiv.swap (finCongr hcard.symm x)
      (finCongr hcard.symm y)) (1 : ℚ) * a' = a' := by
    have h := congrArg (MonoidAlgebra.domCongr ℚ ℚ e)
      (mul_rowSymmetrizer_left (R := ℚ) s ⟨Equiv.swap x y, swap_mem_rowSubgroup hrow⟩)
    rw [map_mul, MonoidAlgebra.domCongr_single, domCongr_swap hcard.symm x y] at h
    exact h
  have hswap_rel : MonoidAlgebra.single (Equiv.swap u v) (1 : ℚ) * MonoidAlgebra.single σ 1 =
      MonoidAlgebra.single σ (1 : ℚ) *
        MonoidAlgebra.single (Equiv.swap (finCongr hcard.symm x) (finCongr hcard.symm y)) 1 := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      Equiv.mul_swap_eq_swap_mul]
  refine eq_zero_of_eq_neg ?_
  calc columnAntisymmetrizer (R := ℚ) t * MonoidAlgebra.single σ 1 * a'
      = columnAntisymmetrizer (R := ℚ) t * (MonoidAlgebra.single σ 1 *
          MonoidAlgebra.single (Equiv.swap (finCongr hcard.symm x) (finCongr hcard.symm y)) 1) *
          a' := by nth_rewrite 1 [← habs_row]; simp only [mul_assoc]
    _ = (columnAntisymmetrizer (R := ℚ) t * MonoidAlgebra.single (Equiv.swap u v) 1) *
          MonoidAlgebra.single σ 1 * a' := by rw [← hswap_rel]; simp only [mul_assoc]
    _ = -(columnAntisymmetrizer (R := ℚ) t * MonoidAlgebra.single σ 1 * a') := by
        rw [habs_col, neg_mul, neg_mul]

private theorem rowSymmetrizer_mul_single_mul_transported_columnAntisymmetrizer_eq_zero
    {D₁ D₂ : YoungDiagram} (hcard : D₁.card = D₂.card)
    (hdom : ¬ (shapePartition D₁).Dominates
      (Equiv.cast (congrArg Nat.Partition hcard.symm) (shapePartition D₂)))
    (t : YoungTableau D₁) (s : YoungTableau D₂) (σ : Equiv.Perm (Fin D₁.card)) :
    MonoidAlgebra.domCongr ℚ ℚ (finCongr hcard.symm).permCongrHom
        (rowSymmetrizer (R := ℚ) s) * MonoidAlgebra.single σ (1 : ℚ) *
      columnAntisymmetrizer (R := ℚ) t = 0 := by
  let e := (finCongr hcard.symm).permCongrHom
  let a' := MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s)
  obtain ⟨x, y, hxy, hrow, hcol⟩ :=
    exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates_diagram hcard hdom t s σ⁻¹
  let u := finCongr hcard.symm x
  let v := finCongr hcard.symm y
  have huv : u ≠ v := (finCongr hcard.symm).injective.ne hxy
  have hu'v' : σ⁻¹ u ≠ σ⁻¹ v := σ⁻¹.injective.ne huv
  have habs_row : a' * MonoidAlgebra.single (Equiv.swap u v) (1 : ℚ) = a' := by
    have h := congrArg (MonoidAlgebra.domCongr ℚ ℚ e)
      (mul_rowSymmetrizer_right (R := ℚ) s ⟨Equiv.swap x y, swap_mem_rowSubgroup hrow⟩)
    rw [map_mul, MonoidAlgebra.domCongr_single, domCongr_swap hcard.symm x y] at h
    exact h
  have habs_col : MonoidAlgebra.single (Equiv.swap (σ⁻¹ u) (σ⁻¹ v)) (1 : ℚ) *
      columnAntisymmetrizer (R := ℚ) t = -(columnAntisymmetrizer (R := ℚ) t) := by
    have h := mul_columnAntisymmetrizer_left (R := ℚ) t
      ⟨Equiv.swap (σ⁻¹ u) (σ⁻¹ v), swap_mem_colSubgroup hcol⟩
    rw [Equiv.Perm.sign_swap hu'v', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul] at h
    exact h
  have hswap_rel : MonoidAlgebra.single (Equiv.swap u v) (1 : ℚ) * MonoidAlgebra.single σ 1 =
      MonoidAlgebra.single σ (1 : ℚ) * MonoidAlgebra.single (Equiv.swap (σ⁻¹ u) (σ⁻¹ v)) 1 := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      Equiv.swap_mul_eq_mul_swap]
  refine eq_zero_of_eq_neg ?_
  calc a' * MonoidAlgebra.single σ 1 * columnAntisymmetrizer (R := ℚ) t
      = a' * (MonoidAlgebra.single (Equiv.swap u v) 1 * MonoidAlgebra.single σ 1) *
          columnAntisymmetrizer (R := ℚ) t := by nth_rewrite 1 [← habs_row]; simp only [mul_assoc]
    _ = a' * MonoidAlgebra.single σ 1 *
          (MonoidAlgebra.single (Equiv.swap (σ⁻¹ u) (σ⁻¹ v)) 1 *
            columnAntisymmetrizer (R := ℚ) t) := by rw [hswap_rel]; simp only [mul_assoc]
    _ = -(a' * MonoidAlgebra.single σ 1 * columnAntisymmetrizer (R := ℚ) t) := by
        rw [habs_col, mul_neg]

/-- **von Neumann's dominance annihilation theorem**: if $D_1, D_2$ are Young diagrams of equal size
such that $\mathrm{shape}(D_1)$ does not dominate $\mathrm{shape}(D_2)$ (transported along
`hcard.symm`), then for every tableau $t$ of shape $D_1$, every tableau $s$ of shape $D_2$, and
every element $x \in \mathbb{Q}[\mathfrak{S}_{|D_1|}]$,
$$b_t x a_{s'} = 0, \qquad a_{s'} x b_t = 0, \qquad\text{and}\qquad c_t x c_{s'} = 0,$$
where $a_{s'}, b_{s'}, c_{s'}$ denote the symmetrizers of $s$ transported along
`finCongr hcard.symm`. -/
theorem dominance_rowColSymmetrizer_annihilation {D₁ D₂ : YoungDiagram}
    (hcard : D₁.card = D₂.card)
    (hdom : ¬ (shapePartition D₁).Dominates
      (Equiv.cast (congrArg Nat.Partition hcard.symm) (shapePartition D₂)))
    (t : YoungTableau D₁) (s : YoungTableau D₂)
    (x : MonoidAlgebra ℚ (Equiv.Perm (Fin D₁.card))) :
    let e := (finCongr hcard.symm).permCongrHom
    columnAntisymmetrizer (R := ℚ) t * x *
        MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s) = 0 ∧
      MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s) * x *
        columnAntisymmetrizer (R := ℚ) t = 0 ∧
      youngSymmetrizer (R := ℚ) t * x *
        MonoidAlgebra.domCongr ℚ ℚ e (youngSymmetrizer (R := ℚ) s) = 0 := by
  intro e
  have h1 : columnAntisymmetrizer (R := ℚ) t * x *
      MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s) = 0 :=
    mul_mul_eq_zero_of_mul_single_mul_eq_zero _ _ x
      (columnAntisymmetrizer_mul_single_mul_transported_rowSymmetrizer_eq_zero hcard hdom t s)
  have h2 : MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s) * x *
      columnAntisymmetrizer (R := ℚ) t = 0 :=
    mul_mul_eq_zero_of_mul_single_mul_eq_zero _ _ x
      (rowSymmetrizer_mul_single_mul_transported_columnAntisymmetrizer_eq_zero hcard hdom t s)
  refine ⟨h1, h2, ?_⟩
  rw [youngSymmetrizer_def t, youngSymmetrizer_def s, map_mul]
  have hassoc : rowSymmetrizer (R := ℚ) t * columnAntisymmetrizer (R := ℚ) t * x *
      (MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s) *
        MonoidAlgebra.domCongr ℚ ℚ e (columnAntisymmetrizer (R := ℚ) s)) =
      rowSymmetrizer (R := ℚ) t *
        (columnAntisymmetrizer (R := ℚ) t * x *
          MonoidAlgebra.domCongr ℚ ℚ e (rowSymmetrizer (R := ℚ) s)) *
        MonoidAlgebra.domCongr ℚ ℚ e (columnAntisymmetrizer (R := ℚ) s) := by
    simp only [mul_assoc]
  rw [hassoc, h1, mul_zero, zero_mul]

private theorem youngSymmetrizer_eq_domCongr_rowSuperstandard_rat {n : ℕ} (μ : n.Partition) :
    μ.youngSymmetrizer ℚ =
      MonoidAlgebra.domCongr ℚ ℚ (finCongr (card_ofPartition μ)).permCongrHom
        (youngSymmetrizer (R := ℚ)
          (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau) := by
  rw [Nat.Partition.youngSymmetrizer_def]
  ext σ
  rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_domCongr, youngSymmetrizerOver_coeff]
  rfl

private theorem mapAlgHom_youngSymmetrizer {k l : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing l] [Algebra ℚ l] (f : k →ₐ[ℚ] l) {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) f (μ.youngSymmetrizer k) =
      μ.youngSymmetrizer l := by
  ext σ
  rw [MonoidAlgebra.coeff_mapAlgHom, Nat.Partition.youngSymmetrizer_def,
    Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr,
    MonoidAlgebra.coeff_domCongr, youngSymmetrizerOver_coeff, youngSymmetrizerOver_coeff,
    AlgHom.commutes]

private theorem spechtIdealRep_comp_equiv {n : ℕ} (μ : n.Partition) :
    Nonempty (Representation.Equiv (spechtModule (R := ℚ) μ).ρ
      ((spechtIdealRep
        (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau).ρ.comp
        (finCongr (card_ofPartition μ)).permCongrHom.symm.toMonoidHom)) := by
  let t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  let eμ := (finCongr (card_ofPartition μ)).permCongrHom
  let ψμ : Representation.Equiv
      ((spechtSubrepresentation (R := ℚ) (ofPartition μ)).toRepresentation.comp
        eμ.symm.toMonoidHom)
      (spechtModule (R := ℚ) μ).ρ :=
    { toLinearEquiv := LinearEquiv.refl ℚ _
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        change ((spechtSubrepresentation (R := ℚ) (ofPartition μ)).toRepresentation (eμ.symm g)) x =
          ((spechtSubrepresentation (R := ℚ) (ofPartition μ)).toRepresentation
            ((finCongr (card_ofPartition μ).symm).permCongrHom g)) x
        rfl }
  exact ⟨ψμ.symm.trans ((spechtIdealEquivSpechtSubrepresentation t).symm.res eμ.symm.toMonoidHom)⟩

private theorem youngSymmetrizer_rat_mul_of_ne_via_schur {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν)
    (y' : MonoidAlgebra ℚ (Equiv.Perm (Fin (ofPartition μ).card))) :
    let t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
    let s := (StandardYoungTableau.rowSuperstandard (ofPartition ν)).toTableau
    let e := (finCongr ((card_ofPartition μ).trans (card_ofPartition ν).symm).symm).permCongrHom
    youngSymmetrizer (R := ℚ) t * y' *
      MonoidAlgebra.domCongr ℚ ℚ e (youngSymmetrizer (R := ℚ) s) = 0 := by
  intro t s e
  let eμ := (finCongr (card_ofPartition μ)).permCongrHom
  let eν := (finCongr (card_ofPartition ν)).permCongrHom
  let A := MonoidAlgebra ℚ (Equiv.Perm (Fin (ofPartition μ).card))
  let c₁ : A := youngSymmetrizer (R := ℚ) t
  by_contra hne
  let ρ₁ : Representation ℚ (Equiv.Perm (Fin (ofPartition μ).card)) (spechtIdeal t) :=
    (spechtIdealRep t).ρ
  let ρ₂ : Representation ℚ (Equiv.Perm (Fin (ofPartition μ).card)) (spechtIdeal s) :=
    (spechtIdealRep s).ρ.comp e.symm.toMonoidHom
  have _ : ρ₁.IsIrreducible := isIrreducible_spechtIdealRep t
  have _ : ρ₂.IsIrreducible :=
    (MulEquiv.isIrreducible_comp_equiv_iff e.symm _).mpr (isIrreducible_spechtIdealRep s)
  have hnot_equiv : ¬ Nonempty (ρ₁.Equiv ρ₂) := by
    rintro ⟨ψ⟩
    obtain ⟨φ₁⟩ := spechtIdealRep_comp_equiv μ
    obtain ⟨φ₂⟩ := spechtIdealRep_comp_equiv ν
    have hcomp_eq : ρ₂.comp eμ.symm.toMonoidHom =
        (spechtIdealRep s).ρ.comp eν.symm.toMonoidHom := by
      ext g x; rfl
    rw [← hcomp_eq] at φ₂
    have hmod : Nonempty (spechtModule (R := ℚ) μ ≅ spechtModule (R := ℚ) ν) :=
      ⟨(CategoryTheory.forget₂ (FDRep ℚ (Equiv.Perm (Fin n)))
          (Rep ℚ (Equiv.Perm (Fin n)))).preimageIso
        (Rep.mkIso (φ₁.trans ((ψ.res eμ.symm.toMonoidHom).trans φ₂.symm)))⟩
    exact hμν ((spechtModule_iso_iff μ ν).mp hmod)
  let T : Representation.IntertwiningMap ρ₁ ρ₂ :=
    { toLinearMap :=
        { toFun := fun x ↦
            ⟨MonoidAlgebra.domCongr ℚ ℚ e.symm ((x : A) * y') * youngSymmetrizer (R := ℚ) s,
              (mem_spechtIdeal_iff s _).mpr ⟨_, rfl⟩⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [add_mul, map_add])
          map_smul' := fun r x₁ ↦ Subtype.ext (by simp [map_smul]) }
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        change MonoidAlgebra.domCongr ℚ ℚ e.symm (((spechtIdealRep t).ρ g x : A) * y') *
            youngSymmetrizer (R := ℚ) s =
          ((spechtIdealRep s).ρ (e.symm g)
            ⟨MonoidAlgebra.domCongr ℚ ℚ e.symm ((x : A) * y') * youngSymmetrizer (R := ℚ) s,
              (mem_spechtIdeal_iff s _).mpr ⟨_, rfl⟩⟩ :
              MonoidAlgebra ℚ (Equiv.Perm (Fin (ofPartition ν).card)))
        rw [spechtIdealRep_ρ_apply_coe, spechtIdealRep_ρ_apply_coe, map_mul, map_mul,
          MonoidAlgebra.domCongr_single, map_mul]
        simp only [mul_assoc] }
  have hT_zero : T = 0 :=
    (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_left fun hbij ↦
      hnot_equiv ⟨T.ofBijective hbij⟩
  have hTc₁ := congrArg Subtype.val
    (DFunLike.congr_fun hT_zero ⟨c₁, youngSymmetrizer_mem_spechtIdeal t⟩)
  change MonoidAlgebra.domCongr ℚ ℚ e.symm (c₁ * y') * youngSymmetrizer (R := ℚ) s = 0 at hTc₁
  have hTc₁' := congrArg (MonoidAlgebra.domCongr ℚ ℚ e) hTc₁
  rw [map_mul, ← MonoidAlgebra.domCongr_symm e, AlgEquiv.apply_symm_apply, map_zero] at hTc₁'
  exact hne hTc₁'

private theorem youngSymmetrizer_rat_mul_of_ne {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν)
    (y : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
    μ.youngSymmetrizer ℚ * y * ν.youngSymmetrizer ℚ = 0 := by
  let t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  let s := (StandardYoungTableau.rowSuperstandard (ofPartition ν)).toTableau
  let eμ := (finCongr (card_ofPartition μ)).permCongrHom
  have hcard : (ofPartition μ).card = (ofPartition ν).card :=
    (card_ofPartition μ).trans (card_ofPartition ν).symm
  let e := (finCongr hcard.symm).permCongrHom
  have he_eq : e.trans eμ = (finCongr (card_ofPartition ν)).permCongrHom := by
    ext σ i
    simp [eμ, e, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  have hcν' : ν.youngSymmetrizer ℚ =
      MonoidAlgebra.domCongr ℚ ℚ eμ
        (MonoidAlgebra.domCongr ℚ ℚ e (youngSymmetrizer (R := ℚ) s)) := by
    rw [youngSymmetrizer_eq_domCongr_rowSuperstandard_rat ν, ← he_eq]
    ext σ
    simp only [MonoidAlgebra.coeff_domCongr]
    rfl
  let y' : MonoidAlgebra ℚ (Equiv.Perm (Fin (ofPartition μ).card)) :=
    MonoidAlgebra.domCongr ℚ ℚ eμ.symm y
  have hy : y = MonoidAlgebra.domCongr ℚ ℚ eμ y' :=
    ((MonoidAlgebra.domCongr ℚ ℚ eμ).apply_symm_apply y).symm
  rw [youngSymmetrizer_eq_domCongr_rowSuperstandard_rat μ, hcν', hy, ← map_mul, ← map_mul]
  by_cases hdom : μ.Dominates ν
  · rw [youngSymmetrizer_rat_mul_of_ne_via_schur hμν y', map_zero]
  · have hdom' : ¬ (shapePartition (ofPartition μ)).Dominates
        (Equiv.cast (congrArg Nat.Partition hcard.symm) (shapePartition (ofPartition ν))) := by
      rw [Nat.Partition.dominates_iff] at hdom ⊢
      simpa only [parts_equivCast hcard.symm, shapePartition_parts_sort,
        rowLens_ofPartition_eq_sort_parts] using hdom
    rw [(dominance_rowColSymmetrizer_annihilation hcard hdom' t s y').2.2, map_zero]

/-- Distinct-partition Young symmetrizer orthogonality: for any distinct partitions
$\mu \ne \nu \vdash n$, any commutative $\mathbb{Q}$-algebra $k$, and any
$x \in k[\mathfrak{S}_n]$, we have $c_\mu x c_\nu = 0$. -/
theorem youngSymmetrizer_mul_of_ne (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν)
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    μ.youngSymmetrizer k * x * ν.youngSymmetrizer k = 0 := by
  refine mul_mul_eq_zero_of_mul_single_mul_eq_zero _ _ x fun σ ↦ ?_
  rw [← mapAlgHom_youngSymmetrizer (Algebra.ofId ℚ k) μ,
    ← mapAlgHom_youngSymmetrizer (Algebra.ofId ℚ k) ν,
    show MonoidAlgebra.single σ (1 : k) =
      MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ k)
        (MonoidAlgebra.single σ (1 : ℚ)) by simp,
    ← map_mul, ← map_mul, youngSymmetrizer_rat_mul_of_ne hμν, map_zero]

end DominanceAnnihilation

section YoungIdempotentsAndCentralProjections

/-- **Quasi-idempotency of Young symmetrizers and unification of the three canonical scalars**:
for any diagram $D$, any tableau $t$ of shape $D$, and any partition $\mu \vdash n$:
1. $c_t^2 = \kappa_t c_t$ in $\mathbb{Q}[\mathfrak{S}_{|D|}]$ where the three scalar expressions
agree:
   $$\kappa_t = \frac{|D|!}{\dim_{\mathbb{Q}} S^{\mathrm{shape}(D)}} = \frac{|D|!}{f^D}
   = \prod_{c \in D} h_D(c);$$
2. For any commutative $\mathbb{Q}$-algebra $k$,
   $$c_\mu^2 = \Bigl(\frac{n!}{\dim_{\mathbb{Q}} S^\mu}\Bigr) c_\mu =
   \Bigl(\prod_{c \in D(\mu)} h_{D(\mu)}(c)\Bigr) c_\mu$$
   in $k[\mathfrak{S}_n]$. -/
theorem youngSymmetrizer_quasiIdempotent_scalar {D : YoungDiagram} (t : YoungTableau D)
    (k : Type*) [CommRing k] [Algebra ℚ k] {n : ℕ} (μ : n.Partition) :
    ((D.card.factorial : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition D)) : ℚ) =
      (D.card.factorial : ℚ) / (standardCount D : ℚ) ∧
    (D.card.factorial : ℚ) / (standardCount D : ℚ) =
      ∏ c ∈ D.cells, (D.hookLength c : ℚ) ∧
    youngSymmetrizer (R := ℚ) t * youngSymmetrizer (R := ℚ) t =
      (∏ c ∈ D.cells, (D.hookLength c : ℚ)) • youngSymmetrizer (R := ℚ) t) ∧
    (μ.youngSymmetrizer k * μ.youngSymmetrizer k =
      algebraMap ℚ k ((n.factorial : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ)) • μ.youngSymmetrizer k ∧
    μ.youngSymmetrizer k * μ.youngSymmetrizer k =
      ((∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : ℕ) : ℕ) : k) •
        μ.youngSymmetrizer k) := by
  have hfin_D : Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition D)) = standardCount D := by
    rw [TauCeti.finrank_spechtModule, ofPartition_shapePartition]
  have hsq_μ := Nat.Partition.youngSymmetrizer_mul_self μ k
  have hhook_μ : algebraMap ℚ k ((n.factorial : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ)) =
      ((∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : ℕ) : ℕ) : k) := by
    have hcast_μ := cast_factorial_div_standardCount_eq_prod_hookLength (K := ℚ) (ofPartition μ)
    rw [card_ofPartition μ] at hcast_μ
    rw [TauCeti.finrank_spechtModule μ, hcast_μ]
    simp
  refine ⟨⟨by rw [hfin_D], cast_factorial_div_standardCount_eq_prod_hookLength D,
      youngSymmetrizer_sq_eq_prod_hookLength t⟩, hsq_μ, ?_⟩
  rw [hsq_μ, hhook_μ]

/-- **Normalized Young idempotent**
$$e_\mu = \frac{\dim_{\mathbb{Q}} S^\mu}{n!} \, c_\mu \in k[\mathfrak{S}_n]$$
associated to a partition $\mu \vdash n$ over a commutative $\mathbb{Q}$-algebra $k$. -/
noncomputable def normalizedYoungIdempotent (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  algebraMap ℚ k
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) •
    μ.youngSymmetrizer k

/-- Definitional unfolding of
`PaperLib.RepresentationTheory.SymmetricGroup.normalizedYoungIdempotent`. -/
theorem normalizedYoungIdempotent_def (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) :
    normalizedYoungIdempotent k μ =
      algebraMap ℚ k
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) •
        μ.youngSymmetrizer k := (rfl)

/-- The normalized Young idempotent equals `(∏ hookLength)⁻¹ • μ.youngSymmetrizer k`. -/
theorem normalizedYoungIdempotent_eq_inv_prod_hookLength_smul
    (k : Type*) [CommRing k] [Algebra ℚ k] {n : ℕ} (μ : n.Partition) :
    normalizedYoungIdempotent k μ =
      algebraMap ℚ k (∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : ℚ))⁻¹ •
        μ.youngSymmetrizer k := by
  rw [normalizedYoungIdempotent_def]
  congr 1
  have hhook := cast_factorial_div_standardCount_eq_prod_hookLength (K := ℚ) (ofPartition μ)
  rw [card_ofPartition μ] at hhook
  rw [TauCeti.finrank_spechtModule μ, ← one_div, ← hhook, one_div_div]

/-- `normalizedYoungIdempotent k μ` is an idempotent element of $k[\mathfrak{S}_n]$. -/
theorem isIdempotentElem_normalizedYoungIdempotent (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) :
    IsIdempotentElem (normalizedYoungIdempotent k μ) := by
  rw [IsIdempotentElem, normalizedYoungIdempotent_def, smul_mul_smul_comm,
    Nat.Partition.youngSymmetrizer_mul_self, smul_smul, ← map_mul, ← map_mul]
  have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have h1 : ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) *
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) *
      ((n.factorial : ℚ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ)) =
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ) := by
    field_simp
  rw [h1]

/-- Squaring `normalizedYoungIdempotent k μ` yields `normalizedYoungIdempotent k μ`. -/
@[simp]
theorem normalizedYoungIdempotent_mul_self (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) :
    normalizedYoungIdempotent k μ * normalizedYoungIdempotent k μ =
      normalizedYoungIdempotent k μ :=
  isIdempotentElem_normalizedYoungIdempotent k μ

/-- Distinct-partition orthogonality for normalized Young idempotents:
$e_\mu x e_\nu = 0$ for $\mu \ne \nu$ and any $x \in k[\mathfrak{S}_n]$. -/
theorem normalizedYoungIdempotent_mul_mul_of_ne (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν)
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    normalizedYoungIdempotent k μ * x * normalizedYoungIdempotent k ν = 0 := by
  rw [normalizedYoungIdempotent_def, normalizedYoungIdempotent_def,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, youngSymmetrizer_mul_of_ne k hμν,
    smul_zero, smul_zero]

/-- Product orthogonality for normalized Young idempotents: $e_\mu e_\nu = 0$ for $\mu \ne \nu$. -/
theorem normalizedYoungIdempotent_mul_of_ne (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν) :
    normalizedYoungIdempotent k μ * normalizedYoungIdempotent k ν = 0 := by
  simpa only [mul_one] using normalizedYoungIdempotent_mul_mul_of_ne k hμν 1

/-- The coefficient of the identity permutation in `normalizedYoungIdempotent k μ` is
$\dim_{\mathbb{Q}} S^\mu / n!$. -/
@[simp]
theorem normalizedYoungIdempotent_coeff_one (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) :
    (normalizedYoungIdempotent k μ).coeff 1 =
      algebraMap ℚ k
        ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) := by
  rw [normalizedYoungIdempotent_def, MonoidAlgebra.coeff_smul_apply,
    Nat.Partition.youngSymmetrizer_coeff_one, smul_eq_mul, mul_one]

/-- Coefficient evaluation for `normalizedYoungIdempotent k μ` at a permutation $\sigma$. -/
theorem coeff_normalizedYoungIdempotent (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (normalizedYoungIdempotent k μ).coeff σ =
      algebraMap ℚ k ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) *
        (μ.youngSymmetrizer k).coeff σ := by
  rw [normalizedYoungIdempotent_def, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- Base change of `normalizedYoungIdempotent` along a $\mathbb{Q}$-algebra homomorphism. -/
theorem map_normalizedYoungIdempotent {k l : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing l] [Algebra ℚ l] (f : k →ₐ[ℚ] l) {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) f (normalizedYoungIdempotent k μ) =
      normalizedYoungIdempotent l μ := by
  ext σ
  rw [MonoidAlgebra.coeff_mapAlgHom, coeff_normalizedYoungIdempotent,
    coeff_normalizedYoungIdempotent, map_mul, AlgHom.commutes,
    ← MonoidAlgebra.coeff_mapAlgHom (f := f), mapAlgHom_youngSymmetrizer]

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra $k$, `normalizedYoungIdempotent k μ` is
nonzero. -/
theorem normalizedYoungIdempotent_ne_zero (k : Type*) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    {n : ℕ} (μ : n.Partition) :
    normalizedYoungIdempotent k μ ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ x.coeff 1) h
  rw [normalizedYoungIdempotent_coeff_one, MonoidAlgebra.coeff_zero] at h1
  have hpos : (0 : ℚ) <
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ) := by
    have hf : 0 < Module.finrank ℚ (spechtModule (R := ℚ) μ) := finrank_spechtModule_pos μ
    have hn : 0 < n.factorial := Nat.factorial_pos n
    positivity
  exact (IsUnit.mk0 _ hpos.ne').map (algebraMap ℚ k) |>.ne_zero h1

/-- **Conjugate-sum identity for the central Specht idempotent**:
$$z_\mu = \Bigl(\frac{\dim_{\mathbb{Q}} S^\mu}{n!}\Bigr)^2
  \sum_{\sigma \in \mathfrak{S}_n} \sigma \, c_\mu \, \sigma^{-1}.$$ -/
theorem spechtCentralIdempotent_eq_conj_sum_youngSymmetrizer
    (k : Type*) [CommRing k] [Algebra ℚ k] {n : ℕ} (μ : n.Partition) :
    TauCeti.spechtCentralIdempotent k μ =
      algebraMap ℚ k
          (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) ^ 2) •
        ∑ σ : Equiv.Perm (Fin n),
          MonoidAlgebra.single σ 1 * μ.youngSymmetrizer k * MonoidAlgebra.single σ⁻¹ 1 := by
  -- Step 1: verify the identity over ℚ by comparing group-algebra coefficients
  have hQ : TauCeti.spechtCentralIdempotent ℚ μ =
      (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) ^ 2) •
        ∑ σ : Equiv.Perm (Fin n),
          MonoidAlgebra.single σ 1 * μ.youngSymmetrizer ℚ * MonoidAlgebra.single σ⁻¹ 1 := by
    let e := (finCongr (card_ofPartition μ)).permCongrHom
    let t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
    have hfin : Module.finrank ℚ (spechtSubrepresentation (R := ℚ) (ofPartition μ)).toSubmodule =
        Module.finrank ℚ (spechtModule (R := ℚ) μ) := rfl
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
    ext g
    rw [TauCeti.spechtCentralIdempotent_coeff, Algebra.algebraMap_self, RingHom.id_apply,
      MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    simp_rw [MonoidAlgebra.coeff_single_mul_mul_single_inv,
      youngSymmetrizer_eq_domCongr_rowSuperstandard_rat μ, MonoidAlgebra.coeff_domCongr]
    have hchar_eq : (spechtChar μ g : ℚ) =
        (spechtSubrepresentation (R := ℚ) (ofPartition μ)).toRepresentation.character
          (e.symm g) := by
      rw [spechtChar_cast, character_spechtModule_apply]
      rfl
    have hsum_rel : ∑ σ : Equiv.Perm (Fin n),
        (youngSymmetrizer (R := ℚ) t).coeff (e.symm (σ⁻¹ * g * σ)) =
        ∑ τ : Equiv.Perm (Fin (ofPartition μ).card),
          (youngSymmetrizer (R := ℚ) t).coeff (τ * e.symm g * τ⁻¹) :=
      (Fintype.sum_equiv (e.toEquiv.trans (Equiv.inv (Equiv.Perm (Fin n))))
        _ _ fun τ ↦ congrArg (youngSymmetrizer (R := ℚ) t).coeff (by
          simp [mul_assoc])).symm
    rw [hsum_rel]
    have hfact := factorial_mul_char_spechtSubrepresentation t (e.symm g)
    have hcard_fac : ((ofPartition μ).card.factorial : ℚ) = (n.factorial : ℚ) := by
      rw [card_ofPartition μ]
    rw [hcard_fac, hfin, ← hchar_eq] at hfact
    have hsum_val : ∑ τ : Equiv.Perm (Fin (ofPartition μ).card),
        (youngSymmetrizer (R := ℚ) t).coeff (τ * e.symm g * τ⁻¹) =
        (n.factorial : ℚ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) *
          (spechtChar μ g : ℚ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hf, mul_comm]
      exact hfact.symm
    rw [hsum_val]
    field_simp
  -- Step 2: push forward along ℚ → k
  have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ k)) hQ
  rw [TauCeti.map_spechtCentralIdempotent, map_smul, map_sum] at hmap
  refine hmap.trans ?_
  rw [← algebraMap_smul k]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [map_mul, map_mul, MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.mapAlgHom_single, map_one,
    mapAlgHom_youngSymmetrizer]

private theorem conj_sum_youngSymmetrizer_mul_of_ne (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν) :
    TauCeti.spechtCentralIdempotent k μ * ν.youngSymmetrizer k = 0 := by
  rw [spechtCentralIdempotent_eq_conj_sum_youngSymmetrizer k μ, smul_mul_assoc, Finset.sum_mul]
  have h0 : ∀ σ : Equiv.Perm (Fin n),
      MonoidAlgebra.single σ (1 : k) * μ.youngSymmetrizer k * MonoidAlgebra.single σ⁻¹ 1 *
        ν.youngSymmetrizer k = 0 := fun σ ↦ by
    have hassoc : MonoidAlgebra.single σ (1 : k) * μ.youngSymmetrizer k *
          MonoidAlgebra.single σ⁻¹ 1 * ν.youngSymmetrizer k =
        MonoidAlgebra.single σ 1 *
          (μ.youngSymmetrizer k * MonoidAlgebra.single σ⁻¹ 1 * ν.youngSymmetrizer k) := by
      simp only [mul_assoc]
    rw [hassoc, youngSymmetrizer_mul_of_ne k hμν, mul_zero]
  simp [h0]

/-- Absorption and orthogonality of central Specht idempotents against Young symmetrizers:
$z_\mu c_\nu = c_\nu$ if $\mu = \nu$, and $0$ otherwise. -/
@[simp]
theorem spechtCentralIdempotent_mul_youngSymmetrizer (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ ν : n.Partition) :
    TauCeti.spechtCentralIdempotent k μ * ν.youngSymmetrizer k =
      if μ = ν then ν.youngSymmetrizer k else 0 := by
  split_ifs with hμν
  · subst hμν
    have hsum : (∑ ξ : n.Partition, TauCeti.spechtCentralIdempotent k ξ) * μ.youngSymmetrizer k =
        μ.youngSymmetrizer k := by rw [TauCeti.sum_spechtCentralIdempotent, one_mul]
    rw [Finset.sum_mul] at hsum
    have hsingle : ∑ ξ : n.Partition,
          TauCeti.spechtCentralIdempotent k ξ * μ.youngSymmetrizer k =
        TauCeti.spechtCentralIdempotent k μ * μ.youngSymmetrizer k :=
      Finset.sum_eq_single μ
        (fun ξ _ hne ↦ conj_sum_youngSymmetrizer_mul_of_ne k hne)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ μ)))
    exact hsingle.symm.trans hsum
  · exact conj_sum_youngSymmetrizer_mul_of_ne k hμν

/-- Absorption and orthogonality of central Specht idempotents against normalized Young idempotents:
$z_\mu e_\nu = e_\nu$ if $\mu = \nu$, and $0$ otherwise. -/
@[simp]
theorem spechtCentralIdempotent_mul_normalizedYoungIdempotent (k : Type*) [CommRing k] [Algebra ℚ k]
    {n : ℕ} (μ ν : n.Partition) :
    TauCeti.spechtCentralIdempotent k μ * normalizedYoungIdempotent k ν =
      if μ = ν then normalizedYoungIdempotent k ν else 0 := by
  rw [normalizedYoungIdempotent_def, mul_smul_comm, spechtCentralIdempotent_mul_youngSymmetrizer]
  split_ifs <;> simp

end YoungIdempotentsAndCentralProjections

section PolytabloidCyclicGeneration

/-- **Cyclic generation of Specht modules by a single polytabloid**:
for any commutative ring $R$, any Young diagram $\mu$, and any tableau $t$ of shape $\mu$:
1. Over $R$, the $\mathfrak{S}_{|\mu|}$-orbit of $e_t$ spans `spechtSubrepresentation (R := R) μ`.
2. Over $R$, the group-algebra action map $a \mapsto a \cdot e_t$ has image equal to `⊤` in
   `spechtSubrepresentation (R := R) μ`, and similarly for
   `spechtModule (R := R) (shapePartition μ)`.
3. Over $\mathbb{Q}$, the comparison isomorphism
   `spechtIdealEquivSpechtSubrepresentation t` identifies the left ideal
   $\mathbb{Q}[\mathfrak{S}_{|\mu|}] c_t$ with `spechtSubrepresentation (R := ℚ) μ` via
   $x \mapsto x \cdot \{t\}$ inside the permutation module. -/
theorem polytabloid_cyclic_generates_spechtModule
    {R : Type*} [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ) :
    (Submodule.span R (Set.range fun σ : Equiv.Perm (Fin μ.card) ↦
        (spechtSubrepresentation (R := R) μ).toRepresentation σ
          ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) = ⊤) ∧
    (LinearMap.range
        ((LinearMap.applyₗ
            ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩).comp
          (spechtSubrepresentation (R := R) μ).toRepresentation.asAlgebraHom.toLinearMap) = ⊤) ∧
    (Submodule.span R (Set.range fun σ : Equiv.Perm (Fin μ.card) ↦
        (spechtModule (R := R) (shapePartition μ)).ρ σ
          (spechtSubrepresentationCongr (R := R) (ofPartition_shapePartition μ).symm
            rfl (card_ofPartition (shapePartition μ)).symm
            ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩)) = ⊤) ∧
    (∀ x : TauCeti.YoungTableau.spechtIdeal t,
      ((TauCeti.YoungTableau.spechtIdealEquivSpechtSubrepresentation t x :
          (spechtSubrepresentation (R := ℚ) μ).toSubmodule) :
          (permutationModule (R := ℚ) (shapePartition μ)).V) =
        (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom (x :
          MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card)))
          (MonoidAlgebra.single (tabloid t) (1 : ℚ))) := by
  have hspan : Submodule.span R (Set.range fun σ : Equiv.Perm (Fin μ.card) ↦
      (spechtSubrepresentation (R := R) μ).toRepresentation σ
        ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) = ⊤ :=
    spechtSubrepresentation_span_orbit_polytabloid_eq_top t
  refine ⟨hspan, ?_, ?_,
    fun x ↦ TauCeti.YoungTableau.coe_spechtIdealEquivSpechtSubrepresentation_apply t x⟩
  · refine top_unique ?_
    rw [← hspan, Submodule.span_le]
    rintro v ⟨σ, rfl⟩
    refine ⟨MonoidAlgebra.single σ (1 : R), ?_⟩
    simp
  · refine top_unique ?_
    let eCongr := spechtSubrepresentationCongr (R := R) (ofPartition_shapePartition μ).symm
      rfl (card_ofPartition (shapePartition μ)).symm
    let v₀ : (spechtSubrepresentation (R := R) μ).toSubmodule :=
      ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩
    have hmap_top : Submodule.map eCongr.toLinearEquiv.toLinearMap ⊤ = ⊤ :=
      (Submodule.map_top _).trans eCongr.toLinearEquiv.range
    rw [← hmap_top, ← hspan, Submodule.map_le_iff_le_comap, Submodule.span_le,
      Set.range_subset_iff]
    intro σ
    have hint : ((spechtSubrepresentation (R := R)
        (ofPartition (shapePartition μ))).toRepresentation
        ((finCongr (card_ofPartition (shapePartition μ)).symm).permCongrHom σ)) (eCongr v₀) =
        eCongr ((spechtSubrepresentation (R := R) μ).toRepresentation σ v₀) :=
      (DFunLike.congr_fun (eCongr.isIntertwining' σ) v₀).symm
    exact Submodule.subset_span ⟨σ, hint⟩

end PolytabloidCyclicGeneration

section ExplicitSpechtCasesAndHooks

private theorem durfee_ofPartition_hookPartition {n i : ℕ} (hi : i < n) :
    (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).durfee = 1 := by
  let D := ofPartition (PaperLib.Nat.Partition.hookPartition n i)
  have hle : D.durfee ≤ 1 := by
    by_contra! hgt
    have hcrit : 1 < D.frobeniusCritIdx 0 := by rw [frobeniusCritIdx_zero]; exact hgt
    have hlt : 1 < D.rowLen 1 :=
      mem_iff_lt_rowLen.mp ((lt_frobeniusCritIdx_iff (μ := D) (s := 0) (i := 1)).mp hcrit)
    rw [PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi le_rfl] at hlt
    split_ifs at hlt <;> omega
  have hge : 1 ≤ D.durfee := by
    have hmem : (0, 0) ∈ D := by
      rw [mem_iff_lt_rowLen, PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_zero hi]
      exact Nat.sub_pos_of_lt hi
    have hcrit : 0 < D.frobeniusCritIdx 0 :=
      (lt_frobeniusCritIdx_iff (μ := D) (s := 0) (i := 0)).mpr hmem
    rw [frobeniusCritIdx_zero] at hcrit
    exact hcrit
  exact le_antisymm hle hge

private theorem prod_hookLength_ofPartition_hookPartition {n i : ℕ} (hi : i < n) :
    ∏ c ∈ (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).cells,
      (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).hookLength c =
      n * (n - 1 - i).factorial * i.factorial := by
  have hcast := cast_factorial_div_standardCount_eq_prod_hookLength (K := ℚ)
    (ofPartition (PaperLib.Nat.Partition.hookPartition n i))
  have hchoose := PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition hi
  rw [card_ofPartition (PaperLib.Nat.Partition.hookPartition n i),
    ← TauCeti.finrank_spechtModule (PaperLib.Nat.Partition.hookPartition n i), hchoose] at hcast
  have hpos_rhs : (0 : ℚ) < ((n - 1).choose i : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq : ((∏ c ∈ (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).cells,
      (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).hookLength c : ℕ) : ℚ) =
      ((n * (n - 1 - i).factorial * i.factorial : ℕ) : ℚ) := by
    rw [Nat.cast_prod, ← hcast]
    have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.factorial_succ]; push_cast; ring
    have hchoose_mul := congrArg (Nat.cast : ℕ → ℚ)
      (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n - 1))
    push_cast at hchoose_mul ⊢
    rw [hfac_n, ← hchoose_mul]
    have hi_pos : ((i.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
    have hni_pos : (((n - 1 - i).factorial : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - 1 - i)).ne'
    field_simp
  exact Nat.cast_injective hq

private theorem abs_spechtChar_hookPartition_derangement_le {n i : ℕ} (hi : i < n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(spechtChar (PaperLib.Nat.Partition.hookPartition n i) σ : ℝ)| ≤
      Real.sqrt ((n - 1).choose i : ℝ) * YoungDiagram.hookDerangementPrefactor i := by
  have hgb := YoungDiagram.abs_spechtChar_derangement_le_giambelli
    (PaperLib.Nat.Partition.hookPartition n i) hσ
  dsimp only at hgb
  rw [durfee_ofPartition_hookPartition hi] at hgb
  have hperm1 : (∑ w : Equiv.Perm (Fin 1), Real.sqrt (∏ j : Fin 1,
      ∏ m ∈ Finset.univ.erase (w j),
        ((ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusArm (j : ℕ) +
         (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg (m : ℕ) +
           1 : ℝ))) = 1 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext w; simp [Subsingleton.elim w 1]
    rw [huniv, Finset.sum_singleton]
    have herase : Finset.univ.erase ((1 : Equiv.Perm (Fin 1)) 0) = ∅ := by
      ext m; simp [Subsingleton.elim m 0]
    rw [Finset.prod_eq_single (0 : Fin 1)
      (fun b _ hb ↦ False.elim (hb (Subsingleton.elim b 0)))
      (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0))), herase, Finset.prod_empty, Real.sqrt_one]
  have hgb' : |(spechtChar (PaperLib.Nat.Partition.hookPartition n i) σ : ℝ)| *
      Real.sqrt (∏ j ∈ Finset.range 1, ∏ m ∈ Finset.Ico (j + 1) 1,
        (((ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusArm j -
          (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusArm m : ℕ) *
         ((ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg j -
          (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg m : ℕ) : ℝ)) ≤
      (Real.sqrt (spechtChar (PaperLib.Nat.Partition.hookPartition n i) 1 : ℝ) *
        ∏ j ∈ Finset.range 1, YoungDiagram.hookDerangementPrefactor
          ((ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg j)) *
      ∑ w : Equiv.Perm (Fin 1), Real.sqrt (∏ j : Fin 1,
        ∏ m ∈ Finset.univ.erase (w j),
          ((ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusArm (j : ℕ) +
           (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg (m : ℕ) +
             1 : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_sub, Nat.cast_add, Nat.cast_one] using hgb
  simp only [Finset.range_one, Finset.prod_singleton, Finset.Ico_self, Finset.prod_empty,
    Real.sqrt_one, mul_one] at hgb'
  rw [hperm1, mul_one, frobeniusLeg_eq_colLen_sub,
    PaperLib.Nat.Partition.colLen_zero_ofPartition_hookPartition hi,
    show i + 1 - 1 - 0 = i by omega, spechtChar_one,
    PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition hi] at hgb'
  exact hgb'

/-- **Explicit trivial, sign, standard, and general hook Specht module identifications**:
1. **Trivial partition `(n)`**: $\dim_{\mathbb{Q}} S^{(n)} = 1$, trivial action,
   $\chi^{(n)}(\sigma) = 1$, and $z_{(n)} = \frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} \sigma$.
2. **Sign partition `(1^n)`**: $\dim_{\mathbb{Q}} S^{(1^n)} = 1$, sign action,
   $\chi^{(1^n)}(\sigma) = \mathrm{sgn}(\sigma)$, and
   $z_{(1^n)} = \frac{1}{n!} \sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)\,\sigma$.
3. **Standard partition `(n + 1, 1)`**: $\dim_{\mathbb{Q}} S^{(n+1,1)} = n + 1$ and
   $S^{(n+1,1)}$ is equivalent to `standardRepresentation ℚ (Fin (n + 2))`.
4. **General hook partition `(n - i, 1^i)` for `i < n`**:
   $\dim_{\mathbb{Q}} S^{(n-i,1^i)} = \binom{n-1}{i}$, hook-length product equals
   $n (n - 1 - i)! \, i!$, Durfee rank equals $1$ with Frobenius coordinates
   $a_0 = n - 1 - i$ and $b_0 = i$, and for every derangement $\sigma \in \mathcal{D}_n$,
   $$|\chi^{(n-i, 1^i)}(\sigma)| \le \sqrt{\binom{n-1}{i}} \, \mathrm{hookPrefactor}(i).$$ -/
theorem spechtModule_trivial_sign_hookCases (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)) = 1 ∧
      (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)).ρ =
        Representation.trivial ℚ (Equiv.Perm (Fin n))
          (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)) ∧
      (∀ σ : Equiv.Perm (Fin n), spechtChar (Nat.Partition.indiscrete n) σ = 1) ∧
      TauCeti.spechtCentralIdempotent k (Nat.Partition.indiscrete n) =
        algebraMap ℚ k (1 / (n.factorial : ℚ)) •
          ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ 1) ∧
    (Module.finrank ℚ (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)) = 1 ∧
      (∀ (σ : Equiv.Perm (Fin n))
          (x : spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)),
        (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)).ρ σ x =
          ((Equiv.Perm.sign σ : ℤ) : ℚ) • x) ∧
      (∀ σ : Equiv.Perm (Fin n),
        spechtChar (TauCeti.Nat.Partition.ones n) σ = (Equiv.Perm.sign σ : ℤ)) ∧
      TauCeti.spechtCentralIdempotent k (TauCeti.Nat.Partition.ones n) =
        algebraMap ℚ k (1 / (n.factorial : ℚ)) •
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : k) • MonoidAlgebra.single σ 1) ∧
    (Module.finrank ℚ (spechtModule (R := ℚ) (TauCeti.Nat.Partition.singletonSecondRow n)) =
        n + 1 ∧
      Nonempty ((standardRepresentation ℚ (Fin (n + 2))).Equiv
        (spechtModule (R := ℚ) (TauCeti.Nat.Partition.singletonSecondRow n)).ρ)) ∧
    (∀ {i : ℕ}, i < n →
      Module.finrank ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition n i)) =
        (n - 1).choose i ∧
      ∏ c ∈ (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).cells,
          (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).hookLength c =
        n * (n - 1 - i).factorial * i.factorial ∧
      (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).durfee = 1 ∧
      (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusArm 0 = n - 1 - i ∧
      (ofPartition (PaperLib.Nat.Partition.hookPartition n i)).frobeniusLeg 0 = i ∧
      ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ derangements (Fin n) →
        |(spechtChar (PaperLib.Nat.Partition.hookPartition n i) σ : ℝ)| ≤
          Real.sqrt ((n - 1).choose i : ℝ) * YoungDiagram.hookDerangementPrefactor i) := by
  refine ⟨⟨finrank_spechtModule_indiscrete n, spechtModule_indiscrete_ρ_eq_trivial n,
      spechtChar_indiscrete n, ?_⟩,
    ⟨finrank_spechtModule_ones n, spechtModule_ones_ρ_apply n, spechtChar_ones n, ?_⟩,
    ⟨finrank_spechtModule_singletonSecondRow n,
      ⟨standardRepresentationEquivSpechtModuleSingletonSecondRow n⟩⟩,
    fun {i} hi ↦ ?_⟩
  · rw [TauCeti.spechtCentralIdempotent_def, finrank_spechtModule_indiscrete]
    simp [spechtChar_indiscrete]
  · rw [TauCeti.spechtCentralIdempotent_def, finrank_spechtModule_ones]
    simp [spechtChar_ones]
  · refine ⟨PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition hi,
      prod_hookLength_ofPartition_hookPartition hi,
      durfee_ofPartition_hookPartition hi, ?_, ?_, fun {σ} hσ ↦ ?_⟩
    · rw [frobeniusArm_eq_rowLen_sub,
        PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_zero hi]
      omega
    · rw [frobeniusLeg_eq_colLen_sub,
        PaperLib.Nat.Partition.colLen_zero_ofPartition_hookPartition hi]
      omega
    · exact abs_spechtChar_hookPartition_derangement_le hi hσ

end ExplicitSpechtCasesAndHooks

section ExcedanceBridgeAndWitnesses

/-- A permutation $w \in \mathfrak{S}_n$ is a derangement if and only if
$\mathrm{exc}(w) + \mathrm{def}(w) = n$. -/
theorem mem_derangements_iff_excedance_add_deficiency_eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    w ∈ derangements (Fin n) ↔ w.excedanceCount + w.deficiencyCount = n := by
  rw [Equiv.Perm.excedanceCount_def, Equiv.Perm.deficiencyCount_def]
  have hdisj : Disjoint w.excedanceSet w.deficiencySet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Equiv.Perm.mem_excedanceSet_iff] at hi1
    rw [Equiv.Perm.mem_deficiencySet_iff] at hi2
    exact lt_asymm hi1 hi2
  have hunion : w.excedanceSet ∪ w.deficiencySet =
      Finset.univ.filter (fun i : Fin n ↦ w i ≠ i) := by
    ext i
    simp only [Finset.mem_union, Equiv.Perm.mem_excedanceSet_iff,
      Equiv.Perm.mem_deficiencySet_iff, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    exact lt_or_lt_iff_ne
  rw [← Finset.card_union_of_disjoint hdisj, hunion, mem_derangements_iff_fixedPoints_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  have hcf := Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ w i ≠ i)
  rw [Finset.card_fin n] at hcf
  rw [hcf]
  simp only [Finset.mem_univ, forall_true_left, Function.mem_fixedPoints_iff]

/-- Conjugation by the order-reversing involution `Fin.revPerm` swaps
$\mathbf{X}_{a,b}$ and $\mathbf{X}_{b,a}$ in $R[\mathfrak{S}_n]$ over any commutative ring $R$. -/
theorem single_revPerm_mul_excedanceDeficiencySum_mul_single_revPerm
    (R : Type*) [CommRing R] (n a b : ℕ) :
    MonoidAlgebra.single (Fin.revPerm (n := n)) (1 : R) *
        Equiv.Perm.excedanceDeficiencySum R n a b *
        MonoidAlgebra.single (Fin.revPerm (n := n)) (1 : R) =
      Equiv.Perm.excedanceDeficiencySum R n b a := by
  have hrev_sq : (Fin.revPerm (n := n)) * (Fin.revPerm (n := n)) = 1 := by
    ext i; simp [Fin.revPerm]
  rw [Equiv.Perm.excedanceDeficiencySum_def, Equiv.Perm.excedanceDeficiencySum_def,
    Finset.mul_sum, Finset.sum_mul]
  have hconj_single : ∀ w : Equiv.Perm (Fin n),
      MonoidAlgebra.single (Fin.revPerm (n := n)) (1 : R) * MonoidAlgebra.single w 1 *
          MonoidAlgebra.single (Fin.revPerm (n := n)) 1 =
        MonoidAlgebra.single (Fin.revPerm * w * Fin.revPerm) (1 : R) := fun w ↦ by
    simp [MonoidAlgebra.single_mul_single]
  simp_rw [hconj_single]
  refine Finset.sum_bij (fun w _ ↦ Fin.revPerm * w * Fin.revPerm)
    (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [Equiv.Perm.excedanceCount_revPerm_conj, Equiv.Perm.deficiencyCount_revPerm_conj]
    exact ⟨hw.2, hw.1⟩
  · have h1 := congrArg (fun x ↦ Fin.revPerm * x * Fin.revPerm) h
    simp only [mul_assoc, hrev_sq, mul_one] at h1
    simpa only [← mul_assoc, hrev_sq, one_mul] using h1
  · refine ⟨Fin.revPerm * u * Fin.revPerm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [Equiv.Perm.excedanceCount_revPerm_conj, Equiv.Perm.deficiencyCount_revPerm_conj]
      exact ⟨hu.2, hu.1⟩
    · simp only [mul_assoc, hrev_sq, mul_one]; simp only [← mul_assoc, hrev_sq, one_mul]

/-- **Bridge between excedance–antiexcedance group-algebra elements and Specht modules**:
for any $n, a, b \in \mathbb{N}$ and partition $\mu \vdash n$:
1. The trace of $\mathbf{X}_{a,b}$ on $S^\mu$ equals
   $\sum_{w \in \mathfrak{S}_n : \mathrm{exc}(w)=a,\, \mathrm{def}(w)=b} \chi^\mu(w)$.
2. On the trivial Specht module $S^{(n)}$, $\mathbf{X}_{a,b}$ acts as scalar multiplication by
   $\#\{w \in \mathfrak{S}_n : \mathrm{exc}(w) = a \text{ and } \mathrm{def}(w) = b\}$.
3. On the sign Specht module $S^{(1^n)}$, $\mathbf{X}_{a,b}$ acts as scalar multiplication by
   $\sum_{w : \mathrm{exc}(w)=a,\, \mathrm{def}(w)=b} \mathrm{sgn}(w)$.
4. Conjugation by the order-reversing involution `Fin.revPerm` swaps $\mathbf{X}_{a,b}$ and
   $\mathbf{X}_{b,a}$ in $R[\mathfrak{S}_n]$ for every commutative ring $R$ and conjugates their
   actions on $S^\mu$, giving equal traces.
5. For any commutative $\mathbb{Q}$-algebra $k$, $z_\mu$ commutes with $\mathbf{X}_{a,b}$; moreover,
   whenever `Equiv.Perm.ExcedanceDeficiencySumCommConjecture n` holds, $\mathbf{X}_{a,b}$ and
   $\mathbf{X}_{c,d}$ commute on $S^\mu$.
6. Whenever $a + b = n$, every term in $\mathbf{X}_{a,b}$ is a derangement, so the Giambelli bound
   controls the trace on every $S^\mu$ and in particular on hook modules $S^{(n-i, 1^i)}$. -/
theorem excedanceElement_spechtAction_bridge
    (k : Type*) [CommRing k] [Algebra ℚ k] {n a b : ℕ} (μ : n.Partition) :
    (LinearMap.trace ℚ (spechtModule (R := ℚ) μ)
        (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n a b)) =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          w.excedanceCount = a ∧ w.deficiencyCount = b),
        (spechtChar μ w : ℚ)) ∧
    (Representation.asAlgebraHom (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)).ρ
        (Equiv.Perm.excedanceDeficiencySum ℚ n a b) =
      ((Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          w.excedanceCount = a ∧ w.deficiencyCount = b)).card : ℚ) • LinearMap.id) ∧
    (Representation.asAlgebraHom (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)).ρ
        (Equiv.Perm.excedanceDeficiencySum ℚ n a b) =
      (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          w.excedanceCount = a ∧ w.deficiencyCount = b),
        ((Equiv.Perm.sign w : ℤ) : ℚ)) • LinearMap.id) ∧
    (∀ (R : Type _) [CommRing R],
      MonoidAlgebra.single (Fin.revPerm (n := n)) (1 : R) *
          Equiv.Perm.excedanceDeficiencySum R n a b *
          MonoidAlgebra.single (Fin.revPerm (n := n)) (1 : R) =
        Equiv.Perm.excedanceDeficiencySum R n b a) ∧
    (LinearMap.trace ℚ (spechtModule (R := ℚ) μ)
        (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n a b)) =
      LinearMap.trace ℚ (spechtModule (R := ℚ) μ)
        (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n b a))) ∧
    Commute (TauCeti.spechtCentralIdempotent k μ)
      (Equiv.Perm.excedanceDeficiencySum k n a b) ∧
    (Equiv.Perm.ExcedanceDeficiencySumCommConjecture n → ∀ c d : ℕ,
      Commute
        (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n a b))
        (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n c d))) ∧
    (a + b = n →
      |(LinearMap.trace ℚ (spechtModule (R := ℚ) μ)
          (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
            (Equiv.Perm.excedanceDeficiencySum ℚ n a b)) : ℝ)| ≤
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
            w.excedanceCount = a ∧ w.deficiencyCount = b),
          |(spechtChar μ w : ℝ)|) ∧
    (∀ {i : ℕ}, i < n → a + b = n →
      |(LinearMap.trace ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition n i))
          (Representation.asAlgebraHom
            (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition n i)).ρ
            (Equiv.Perm.excedanceDeficiencySum ℚ n a b)) : ℝ)| ≤
        ((Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
            w.excedanceCount = a ∧ w.deficiencyCount = b)).card : ℝ) *
          Real.sqrt ((n - 1).choose i : ℝ) * YoungDiagram.hookDerangementPrefactor i) := by
  let S := Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
    w.excedanceCount = a ∧ w.deficiencyCount = b)
  have htr : ∀ ν : n.Partition,
      LinearMap.trace ℚ (spechtModule (R := ℚ) ν)
        (Representation.asAlgebraHom (spechtModule (R := ℚ) ν).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ n a b)) =
      ∑ w ∈ S, (spechtChar ν w : ℚ) := fun ν ↦ by
    rw [Equiv.Perm.excedanceDeficiencySum_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Representation.asAlgebraHom_single_one]; exact (spechtChar_cast ν w).symm
  have hrev_sq : (Fin.revPerm (n := n)) * (Fin.revPerm (n := n)) = 1 := by
    ext i; simp [Fin.revPerm]
  refine ⟨htr μ, ?_, ?_,
    fun R _ ↦ single_revPerm_mul_excedanceDeficiencySum_mul_single_revPerm R n a b, ?_,
    (Subalgebra.mem_center_iff.mp (TauCeti.spechtCentralIdempotent_mem_center k μ) _).symm,
    fun hcomm c d ↦ ?_, fun hab ↦ ?_, fun {i} hi hab ↦ ?_⟩
  · -- Step 1: scalar action on the trivial Specht module S^{(n)}
    rw [Equiv.Perm.excedanceDeficiencySum_def, map_sum]
    have htriv : ∀ w : Equiv.Perm (Fin n),
        Representation.asAlgebraHom (spechtModule (R := ℚ) (Nat.Partition.indiscrete n)).ρ
          (MonoidAlgebra.single w (1 : ℚ)) = LinearMap.id := fun w ↦ by
      ext x; rw [Representation.asAlgebraHom_single_one, spechtModule_indiscrete_ρ_apply]; rfl
    simp_rw [htriv, Finset.sum_const, nsmul_eq_mul]; rfl
  · -- Step 2: scalar action on the sign Specht module S^{(1^n)}
    rw [Equiv.Perm.excedanceDeficiencySum_def, map_sum]
    have hone : ∀ w : Equiv.Perm (Fin n),
        (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)).ρ w =
          ((Equiv.Perm.sign w : ℤ) : ℚ) • LinearMap.id := fun w ↦
      LinearMap.ext fun x ↦ spechtModule_ones_ρ_apply n w x
    simp_rw [Representation.asAlgebraHom_single_one, hone, ← Finset.sum_smul]
  · -- Step 3: trace equality via Fin.revPerm conjugation
    have hρ_sq : ((spechtModule (R := ℚ) μ).ρ (Fin.revPerm (n := n)) :
        Module.End ℚ (spechtModule (R := ℚ) μ)) *
        (spechtModule (R := ℚ) μ).ρ (Fin.revPerm (n := n)) = 1 := by
      rw [← map_mul, hrev_sq, map_one]
    let F := Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
    have hconj_eq := congrArg F
      (single_revPerm_mul_excedanceDeficiencySum_mul_single_revPerm ℚ n a b)
    rw [map_mul, map_mul, Representation.asAlgebraHom_single_one] at hconj_eq
    change ((spechtModule (R := ℚ) μ).ρ (Fin.revPerm (n := n)) :
        Module.End ℚ (spechtModule (R := ℚ) μ)) *
        F (Equiv.Perm.excedanceDeficiencySum ℚ n a b) *
        (spechtModule (R := ℚ) μ).ρ (Fin.revPerm (n := n)) =
      F (Equiv.Perm.excedanceDeficiencySum ℚ n b a) at hconj_eq
    rw [← hconj_eq, LinearMap.trace_mul_comm, ← mul_assoc, hρ_sq, one_mul]
  · -- Step 4: conditional pairwise commutation on S^μ
    have hQ := (Equiv.Perm.excedanceDeficiencySumCommConjectureFor_iff ℚ n).mp
      (hcomm.for_semiring ℚ) a b c d
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hQ]
  · -- Step 5: triangle-inequality bound on the trace
    rw [htr μ]; push_cast; exact Finset.abs_sum_le_sum_abs _ _
  · -- Step 6: hook specialization of the Giambelli derangement trace bound
    rw [htr (PaperLib.Nat.Partition.hookPartition n i)]; push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ w ∈ S,
        |(spechtChar (PaperLib.Nat.Partition.hookPartition n i) w : ℝ)| ≤
          Real.sqrt ((n - 1).choose i : ℝ) * YoungDiagram.hookDerangementPrefactor i :=
      fun w hw ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact abs_spechtChar_hookPartition_derangement_le hi
          ((mem_derangements_iff_excedance_add_deficiency_eq w).mpr (by omega))
    calc ∑ w ∈ S, |(spechtChar (PaperLib.Nat.Partition.hookPartition n i) w : ℝ)|
        ≤ ∑ _w ∈ S, Real.sqrt ((n - 1).choose i : ℝ) * YoungDiagram.hookDerangementPrefactor i :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.sqrt ((n - 1).choose i : ℝ) *
            YoungDiagram.hookDerangementPrefactor i := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/- Concrete non-vacuity and interoperability verification for n = 3:
exhibits hook dimensions (1, 2, 1), dominance annihilation for (1^3) against (3),
pairwise orthogonality z_{(3)} z_{(1^3)} = 0 with z_{(3)} ≠ 0, and the derangement trace bound
on X_{1,2} for S^{(2,1)}. -/
private theorem youngIdempotentHookBridge_witness_three :
    Module.finrank ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 3 0)) = 1 ∧
    Module.finrank ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 3 1)) = 2 ∧
    Module.finrank ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 3 2)) = 1 ∧
    TauCeti.spechtCentralIdempotent ℚ (Nat.Partition.indiscrete 3) *
      TauCeti.spechtCentralIdempotent ℚ (TauCeti.Nat.Partition.ones 3) = 0 ∧
    TauCeti.spechtCentralIdempotent ℚ (Nat.Partition.indiscrete 3) ≠ 0 ∧
    ¬ (TauCeti.Nat.Partition.ones 3).Dominates (Nat.Partition.indiscrete 3) ∧
    |(LinearMap.trace ℚ (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 3 1))
        (Representation.asAlgebraHom
          (spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 3 1)).ρ
          (Equiv.Perm.excedanceDeficiencySum ℚ 3 1 2)) : ℝ)| ≤
      ((Finset.univ.filter (fun w : Equiv.Perm (Fin 3) ↦
          w.excedanceCount = 1 ∧ w.deficiencyCount = 2)).card : ℝ) *
        Real.sqrt ((3 - 1).choose 1 : ℝ) * YoungDiagram.hookDerangementPrefactor 1 := by
  have hne : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := by
    intro h
    have hparts := congrArg Nat.Partition.parts h
    rw [Nat.Partition.indiscrete_parts (by omega), TauCeti.Nat.Partition.ones_parts] at hparts
    have hcard := congrArg Multiset.card hparts
    simp at hcard
  have hmul : TauCeti.spechtCentralIdempotent ℚ (Nat.Partition.indiscrete 3) *
      TauCeti.spechtCentralIdempotent ℚ (TauCeti.Nat.Partition.ones 3) = 0 := by
    rw [TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hdom : ¬ (TauCeti.Nat.Partition.ones 3).Dominates (Nat.Partition.indiscrete 3) := by
    rw [Nat.Partition.dominates_indiscrete_iff]; exact hne.symm
  exact ⟨PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition (by decide),
    PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition (by decide),
    PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition (by decide),
    hmul, TauCeti.spechtCentralIdempotent_ne_zero ℚ (Nat.Partition.indiscrete 3), hdom,
    (excedanceElement_spechtAction_bridge.{0, 0} ℚ (n := 3) (a := 1) (b := 2)
      (PaperLib.Nat.Partition.hookPartition 3 1)).2.2.2.2.2.2.2.2 (by decide) (by decide)⟩

end ExcedanceBridgeAndWitnesses

end PaperLib.RepresentationTheory.SymmetricGroup
