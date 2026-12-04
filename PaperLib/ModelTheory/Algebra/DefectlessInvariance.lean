module

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.RingTheory.Valuation.Defectless
public import Mathlib.RingTheory.AdjoinRoot

import PaperLib.RingTheory.Valuation.Ramification.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.PowerBasis

/-!
# First-Order Axiomatizability and Elementary Invariance of Defectlessness

This module proves that defectlessness of perfect Henselian valued fields is first-order
axiomatizable in the valued-ring language $\mathcal{L}_{\mathrm{val}}$ (`Language.valuedRing`),
and consequently invariant under $\mathcal{L}_{\mathrm{val}}$-elementary equivalence
(`FirstOrder.ValuedField.ValElemEquiv`).

Over a Henselian valued field $(K, A)$, the unique valuation extension to a simple algebraic
extension $L = K[X]/(p)$ of degree $n$ is controlled uniformly in the coefficients of $p$ by the
field norm $\mathrm{N}_{L/K}$: an element $x \in L$ lies in the extension valuation ring $B$ if
and only if $\mathrm{N}_{L/K}(x) \in A$, is a valuation unit if and only if
$v_A(\mathrm{N}_{L/K}(x)) = 1$, and lies in the maximal ideal of $B$ if and only if
$v_A(\mathrm{N}_{L/K}(x)) < 1$. Expressing the norm as the determinant of the universal
left-multiplication matrix yields, for each degree $n > 0$, a closed
$\mathcal{L}_{\mathrm{val}}$-sentence `defectlessSimpleSentence n` asserting that every monic
irreducible degree-$n$ polynomial $p \in K[X]$ satisfies
$e(B/A) \cdot f(B/A) = n$. When $K$ is perfect, every finite extension of $K$ is simple by the
primitive element theorem, so `A.IsDefectless` is equivalent to realizing
`defectlessSimpleSentence n` for all $n > 0$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.ValuedField.defectlessSimpleSentence`: the closed
  $\mathcal{L}_{\mathrm{val}}$-sentence expressing $e \cdot f = n$ for all monic irreducible
  degree-$n$ simple extensions.

## Main results

- `PaperLib.FirstOrder.ValuedField.realize_defectlessSimpleSentence_iff`: semantic characterization
  of `defectlessSimpleSentence n` over any Henselian valued field $(K, A)$.
- `PaperLib.FirstOrder.ValuedField.isDefectless_iff_forall_defectlessSimpleSentence`: first-order
  axiomatization of `ValuationSubring.IsDefectless` for perfect Henselian valued fields.
- `PaperLib.FirstOrder.ValuedField.isDefectless_of_valElemEquiv` and
  `PaperLib.FirstOrder.ValuedField.isDefectless_iff_of_valElemEquiv`: elementary invariance of
  defectlessness under `ValElemEquiv` for perfect Henselian valued fields.

## References

- F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, J. Reine Angew. Math.
  **719** (2016), 1–43, Lemma 4.4.
-/

public section

noncomputable section

universe u v

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.ValuedField
  Polynomial IsLocalRing

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Monic Polynomial Coordinates, Multiplication, and Universal Norm Terms -/

private def monicGenPoly {R : Type*} [_root_.CommRing R] {n : ℕ} (a : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

private def tuplePoly {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (x i) * X ^ (i : ℕ)

private lemma degree_tuplePoly_lt {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) :
    (tuplePoly x).degree < (n : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le (Finset.univ : Finset (Fin n)) _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < (n : WithBot ℕ) := WithBot.bot_lt_coe n
  refine (Finset.sup_lt_iff hbot).mpr fun i _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (x i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma monic_monicGenPoly {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a : Fin n → R) : (monicGenPoly a).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · let _ := hsub
    rw [Subsingleton.elim (monicGenPoly a) (1 : R[X])]
    exact monic_one
  · refine (monic_X_pow n).add_of_left ?_
    rw [degree_X_pow]
    exact degree_tuplePoly_lt a

private lemma natDegree_monicGenPoly {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : (monicGenPoly a).natDegree = n := by
  dsimp [monicGenPoly]
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_tuplePoly_lt a

private lemma degree_monicGenPoly {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : (monicGenPoly a).degree = (n : WithBot ℕ) :=
  (degree_eq_natDegree (monic_monicGenPoly a).ne_zero).trans
    (congrArg WithBot.some (natDegree_monicGenPoly a))

private lemma map_monicGenPoly {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {n : ℕ} (a : Fin n → R) :
    (monicGenPoly a).map f = monicGenPoly (f ∘ a) := by
  simp [monicGenPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum]

private lemma map_tuplePoly {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {n : ℕ} (x : Fin n → R) :
    (tuplePoly x).map f = tuplePoly (f ∘ x) := by
  simp [tuplePoly, Polynomial.map_sum, Polynomial.map_pow]

private lemma sum_coeff {R ι : Type*} [_root_.Semiring R] (s : Finset ι) (f : ι → R[X])
    (j : ℕ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha _ ↦ by simp [Finset.sum_insert ha]

private lemma coeff_tuplePoly {R : Type*} [_root_.CommRing R] {n : ℕ} (x : Fin n → R) (j : ℕ) :
    (tuplePoly x).coeff j = if hj : j < n then x ⟨j, hj⟩ else 0 := by
  rw [tuplePoly, sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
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

private lemma monicGenPoly_coeff_eq {R : Type*} [_root_.CommRing R] {m : ℕ} {g : R[X]}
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

private lemma tuplePoly_eq_of_degree_lt {R : Type*} [_root_.CommRing R] {n : ℕ} {p : R[X]}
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

private def tupleEquiv {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : (Fin n → R) ≃ AdjoinRoot (monicGenPoly a) where
  toFun x := AdjoinRoot.mk (monicGenPoly a) (tuplePoly x)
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

private lemma tupleEquiv_zero {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) : tupleEquiv a 0 = 0 := by
  dsimp [tupleEquiv, tuplePoly]
  simp

private lemma tupleEquiv_eq_zero_iff {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a x : Fin n → R) : tupleEquiv a x = 0 ↔ ∀ i : Fin n, x i = 0 := by
  rw [← tupleEquiv_zero a, (tupleEquiv a).injective.eq_iff, funext_iff]
  rfl

private lemma tupleEquiv_const {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (a : Fin n → R) (c : R) :
    tupleEquiv a (fun i : Fin n ↦ if (i : ℕ) = 0 then c else 0) =
      algebraMap R (AdjoinRoot (monicGenPoly a)) c := by
  have hp : tuplePoly (fun i : Fin n ↦ if (i : ℕ) = 0 then c else 0) = C c := by
    ext j
    rw [coeff_tuplePoly, coeff_C]
    by_cases hj : j < n
    · by_cases hj0 : j = 0
      · subst hj0; simp [hj]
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

private lemma tupleEquiv_smul {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) (c : R) (x : Fin n → R) :
    tupleEquiv a (fun i : Fin n ↦ c * x i) =
      algebraMap R (AdjoinRoot (monicGenPoly a)) c * tupleEquiv a x := by
  have hp : tuplePoly (fun i : Fin n ↦ c * x i) = C c * tuplePoly x := by
    simp only [tuplePoly, map_mul, mul_assoc, Finset.mul_sum]
  dsimp [tupleEquiv]
  rw [hp, map_mul]
  rfl

private lemma tupleEquiv_sum {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) {ι : Type*} (s : Finset ι) (f : ι → Fin n → R) :
    tupleEquiv a (fun k : Fin n ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, tupleEquiv a (f i) := by
  have hp : tuplePoly (fun k : Fin n ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, tuplePoly (f i) := by
    simp only [tuplePoly, map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  dsimp [tupleEquiv]
  rw [hp, map_sum]

private lemma tupleEquiv_mul {R : Type*} [_root_.CommRing R] [Nontrivial R] {n : ℕ}
    (a x y : Fin n → R) :
    tupleEquiv a
        (fun i : Fin n ↦ ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).coeff (i : ℕ)) =
      tupleEquiv a x * tupleEquiv a y := by
  have hdeg : ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).degree < (n : WithBot ℕ) :=
    (degree_modByMonic_lt _ (monic_monicGenPoly a)).trans_eq (degree_monicGenPoly a)
  dsimp [tupleEquiv]
  rw [tuplePoly_eq_of_degree_lt hdeg, mk_modByMonic (monicGenPoly a), map_mul]

private def mulCoordTerm (n : ℕ) (i : Fin n) :
    Language.ring.Term (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  let U := FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))
  let aVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inl k)
  let xVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inr (Sum.inl k))
  let yVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inr (Sum.inr k))
  FirstOrder.Ring.termOfFreeCommRing
    (((tuplePoly xVar * tuplePoly yVar) %ₘ monicGenPoly aVar).coeff (i : ℕ))

private lemma realize_mulCoordTerm {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a x y : Fin n → R) (i : Fin n) :
    @Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _
        (Sum.elim a (Sum.elim x y)) (mulCoordTerm n i) =
      ((tuplePoly x * tuplePoly y) %ₘ monicGenPoly a).coeff (i : ℕ) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  dsimp only [mulCoordTerm]
  rw [FirstOrder.Ring.realize_termOfFreeCommRing]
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

private def normMatrixUniv (n : ℕ) :
    Matrix (Fin n) (Fin n) (FreeCommRing (Fin n ⊕ Fin n)) :=
  let U := FreeCommRing (Fin n ⊕ Fin n)
  let aVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inl k)
  let xVar : Fin n → U := fun k ↦ FreeCommRing.of (Sum.inr k)
  Matrix.of fun i j ↦ ((tuplePoly xVar * X ^ (j : ℕ)) %ₘ monicGenPoly aVar).coeff (i : ℕ)

private def normTerm (n : ℕ) : Language.ring.Term (Fin n ⊕ Fin n) :=
  FirstOrder.Ring.termOfFreeCommRing (normMatrixUniv n).det

private lemma realize_normTerm {K : Type u} [_root_.Field K] {n : ℕ} (a x : Fin n → K) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim a x) (normTerm n) =
      Algebra.norm K (tupleEquiv a x) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  dsimp only [normTerm]
  rw [FirstOrder.Ring.realize_termOfFreeCommRing]
  let φ : FreeCommRing (Fin n ⊕ Fin n) →+* K := FreeCommRing.lift (Sum.elim a x)
  change φ (normMatrixUniv n).det = Algebra.norm K (tupleEquiv a x)
  rw [RingHom.map_det]
  let pb := AdjoinRoot.powerBasis' (monic_monicGenPoly a)
  have hdim : pb.dim = n := natDegree_monicGenPoly a
  rw [Algebra.norm_eq_matrix_det pb.basis (tupleEquiv a x)]
  rw [← Matrix.det_reindex_self (finCongr hdim)]
  congr 1
  ext i j
  simp only [normMatrixUniv, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
    finCongr_apply]
  change φ (((tuplePoly (fun k ↦ FreeCommRing.of (Sum.inr k)) * X ^ (j : ℕ)) %ₘ
    monicGenPoly (fun k ↦ FreeCommRing.of (Sum.inl k))).coeff (i : ℕ)) = _
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ (monic_monicGenPoly _),
    Polynomial.map_mul, map_tuplePoly, Polynomial.map_pow, Polynomial.map_X, map_monicGenPoly]
  have ha : (φ ∘ fun k ↦ FreeCommRing.of (Sum.inl k)) = a := by ext k; simp [φ]
  have hx : (φ ∘ fun k ↦ FreeCommRing.of (Sum.inr k)) = x := by ext k; simp [φ]
  rw [ha, hx]
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change ((tuplePoly x * X ^ (j : ℕ)) %ₘ monicGenPoly a).coeff (i : ℕ) =
    (AdjoinRoot.powerBasisAux' (monic_monicGenPoly a)).repr
      (tupleEquiv a x * pb.basis (j.cast hdim.symm)) (i.cast hdim.symm)
  rw [pb.basis_eq_pow, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hgen : pb.gen ^ (j : ℕ) = AdjoinRoot.mk (monicGenPoly a) (X ^ (j : ℕ)) := by
    change (AdjoinRoot.root (monicGenPoly a)) ^ (j : ℕ) = _
    rw [map_pow, AdjoinRoot.mk_X]
  have hmul : tupleEquiv a x * pb.gen ^ ((j.cast hdim.symm : Fin pb.dim) : ℕ) =
      AdjoinRoot.mk (monicGenPoly a) (tuplePoly x * X ^ (j : ℕ)) := by
    simp only [Fin.val_cast]
    rw [hgen]
    exact (map_mul (AdjoinRoot.mk (monicGenPoly a)) _ _).symm
  rw [hmul, AdjoinRoot.modByMonicHom_mk]
  rfl

/-! ### 2. Formula-Level Combinators in `Language.valuedRing` -/

private def ringFinSumTerm {α : Type*} :
    ∀ {m : ℕ}, (Fin m → Language.ring.Term α) → Language.ring.Term α
  | 0, _ => 0
  | m + 1, f => ringFinSumTerm (Fin.init f) + f (Fin.last m)

private lemma realize_ringFinSumTerm {R : Type*} [_root_.CommRing R] {α : Type*} :
    ∀ {m : ℕ} (f : Fin m → Language.ring.Term α) (v : α → R),
      @Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ v
          (ringFinSumTerm f) =
        ∑ i : Fin m, @Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _
          v (f i)
  | 0, _, _ => by
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    dsimp [ringFinSumTerm]
    rw [FirstOrder.Ring.realize_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, f, v => by
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    dsimp only [ringFinSumTerm]
    rw [FirstOrder.Ring.realize_add, Fin.sum_univ_castSucc, realize_ringFinSumTerm (Fin.init f) v]
    rfl

private def valMemF {α : Type*} (t : Language.ring.Term α) : Language.valuedRing.Formula α :=
  valPred (ringTerm (t.relabel Sum.inl))

private def valUnitF {α : Type*} (t : Language.ring.Term α) : Language.valuedRing.Formula α :=
  valMemF t ⊓ isValUnit (t.relabel Sum.inl)

private def valMaxF {α : Type*} (t : Language.ring.Term α) : Language.valuedRing.Formula α :=
  valMemF t ⊓ isValMaximal (t.relabel Sum.inl)

private def eqRingF {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.valuedRing.Formula α :=
  Term.equal (ringTerm t₁) (ringTerm t₂)

private lemma realize_relabel_inl {K : Type u} [_root_.Field K] {α : Type*}
    (t : Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim v (default : Fin 0 → K)) (t.relabel Sum.inl) =
      @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  rw [Term.realize_relabel]
  rfl

private lemma realize_valMemF {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (t : Language.ring.Term α) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (valMemF t) v ↔
      @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t ∈ A := by
  let _ := valStructure A
  rw [Formula.Realize, valMemF, realize_valPred, realize_relabel_inl]

private lemma valuation_eq_one_iff_mem_and_exists_inv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (r : K) :
    A.valuation r = 1 ↔ r ∈ A ∧ ∃ y : K, y ∈ A ∧ r * y = 1 := by
  constructor
  · intro h
    have hr : r ∈ A := (A.valuation_le_one_iff r).mp (le_of_eq h)
    refine ⟨hr, (isUnit_iff_exists_inv_mem A ⟨r, hr⟩).mp ?_⟩
    rw [← notMem_maximalIdeal]
    intro hmax
    exact ((A.valuation_lt_one_iff ⟨r, hr⟩).mp hmax).ne h
  · rintro ⟨hr, hy⟩
    have hu : IsUnit (⟨r, hr⟩ : A) := (isUnit_iff_exists_inv_mem A ⟨r, hr⟩).mpr hy
    have hnotlt : ¬ A.valuation r < 1 := by
      intro hlt
      exact (notMem_maximalIdeal.mpr hu) ((A.valuation_lt_one_iff ⟨r, hr⟩).mpr hlt)
    exact le_antisymm ((A.valuation_le_one_iff r).mpr hr) (not_lt.mp hnotlt)

private lemma valuation_lt_one_iff_mem_and_not_exists_inv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (r : K) :
    A.valuation r < 1 ↔ r ∈ A ∧ ¬ ∃ y : K, y ∈ A ∧ r * y = 1 := by
  constructor
  · intro h
    have hr : r ∈ A := (A.valuation_le_one_iff r).mp (le_of_lt h)
    exact ⟨hr, (mem_maximalIdeal_iff_not_exists_inv A ⟨r, hr⟩).mp
      ((A.valuation_lt_one_iff ⟨r, hr⟩).mpr h)⟩
  · rintro ⟨hr, hnot⟩
    exact (A.valuation_lt_one_iff ⟨r, hr⟩).mp
      ((mem_maximalIdeal_iff_not_exists_inv A ⟨r, hr⟩).mpr hnot)

private lemma realize_valUnitF {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (t : Language.ring.Term α) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (valUnitF t) v ↔
      A.valuation (@Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t) =
        1 := by
  let _ := valStructure A
  rw [valUnitF, Formula.Realize, BoundedFormula.realize_inf, ← Formula.Realize, realize_valMemF,
    realize_isValUnit, realize_relabel_inl, valuation_eq_one_iff_mem_and_exists_inv]

private lemma realize_valMaxF {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (t : Language.ring.Term α) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (valMaxF t) v ↔
      A.valuation (@Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t) <
        1 := by
  let _ := valStructure A
  rw [valMaxF, Formula.Realize, BoundedFormula.realize_inf, ← Formula.Realize, realize_valMemF,
    realize_isValMaximal, realize_relabel_inl, valuation_lt_one_iff_mem_and_not_exists_inv]

private lemma realize_eqRingF {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (t₁ t₂ : Language.ring.Term α) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (eqRingF t₁ t₂) v ↔
      @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t₁ =
        @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t₂ := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  simp only [eqRingF, Formula.realize_equal, LHom.realize_onTerm]

private def applyMulCoord {α : Type*} (n : ℕ)
    (a x y : Fin n → Language.ring.Term α) (k : Fin n) : Language.ring.Term α :=
  (mulCoordTerm n k).subst (Sum.elim a (Sum.elim x y))

private lemma realize_applyMulCoord {K : Type u} [_root_.Field K] {α : Type*} {n : ℕ}
    (a x y : Fin n → Language.ring.Term α) (k : Fin n) (v : α → K) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v
        (applyMulCoord n a x y k) =
      ((tuplePoly (fun i ↦ @Term.realize _ K
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (x i)) *
        tuplePoly (fun i ↦ @Term.realize _ K
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (y i))) %ₘ
        monicGenPoly (fun i ↦ @Term.realize _ K
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (a i))).coeff (k : ℕ) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  dsimp only [applyMulCoord]
  rw [Term.realize_subst]
  have hfun : (fun z : Fin n ⊕ (Fin n ⊕ Fin n) ↦ Term.realize v (Sum.elim a (Sum.elim x y) z)) =
      Sum.elim (fun i ↦ Term.realize v (a i))
        (Sum.elim (fun i ↦ Term.realize v (x i)) (fun i ↦ Term.realize v (y i))) := by
    ext z
    rcases z with i | (i | i) <;> rfl
  rw [hfun]
  exact realize_mulCoordTerm _ _ _ k

private def applyNorm {α : Type*} (n : ℕ)
    (a x : Fin n → Language.ring.Term α) : Language.ring.Term α :=
  (normTerm n).subst (Sum.elim a x)

private lemma realize_applyNorm {K : Type u} [_root_.Field K] {α : Type*} {n : ℕ}
    (a x : Fin n → Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (applyNorm n a x) =
      Algebra.norm K (tupleEquiv
        (fun i ↦ @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (a i))
        (fun i ↦ @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (x i)))
          := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  dsimp only [applyNorm]
  rw [Term.realize_subst]
  have hfun : (fun z : Fin n ⊕ Fin n ↦ Term.realize v (Sum.elim a x z)) =
      Sum.elim (fun i ↦ Term.realize v (a i)) (fun i ↦ Term.realize v (x i)) := by
    ext z
    rcases z with i | i <;> rfl
  rw [hfun]
  exact realize_normTerm _ _

private lemma realize_applyNorm_eq {K : Type u} [_root_.Field K] {α : Type*} {n : ℕ}
    (a x : Fin n → Language.ring.Term α) (v : α → K) (a' x' : Fin n → K)
    (ha : ∀ i, @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (a i) =
      a' i)
    (hx : ∀ i, @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (x i) =
      x' i) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (applyNorm n a x) =
      Algebra.norm K (tupleEquiv a' x') := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  dsimp only [applyNorm]
  rw [Term.realize_subst]
  have hfun : (fun z : Fin n ⊕ Fin n ↦ Term.realize v (Sum.elim a x z)) = Sum.elim a' x' := by
    ext z
    rcases z with i | i
    · exact ha i
    · exact hx i
  rw [hfun]
  exact realize_normTerm a' x'

/-! ### 3. Formulas for Irreducibility, Ramification Index, and Residue Degree -/

private def isFieldValFormula (n : ℕ) : Language.valuedRing.Formula (Fin n) :=
  Formula.iAlls (Fin n) <|
    let x : Fin n → Language.ring.Term (Fin n ⊕ Fin n) := fun k ↦ .var (Sum.inr k)
    let xZero : Language.valuedRing.Formula (Fin n ⊕ Fin n) :=
      Formula.iInf fun k : Fin n ↦ eqRingF (x k) 0
    let invExists : Language.valuedRing.Formula (Fin n ⊕ Fin n) :=
      Formula.iExs (Fin n) <|
        let a' : Fin n → Language.ring.Term ((Fin n ⊕ Fin n) ⊕ Fin n) :=
          fun k ↦ .var (Sum.inl (Sum.inl k))
        let x' : Fin n → Language.ring.Term ((Fin n ⊕ Fin n) ⊕ Fin n) :=
          fun k ↦ .var (Sum.inl (Sum.inr k))
        let y' : Fin n → Language.ring.Term ((Fin n ⊕ Fin n) ⊕ Fin n) :=
          fun k ↦ .var (Sum.inr k)
        Formula.iInf fun k : Fin n ↦
          eqRingF (applyMulCoord n a' x' y' k) (if (k : ℕ) = 0 then 1 else 0)
    (∼xZero) ⟹ invExists

private lemma realize_isFieldValFormula_iff {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {n : ℕ} (hn : 0 < n) (a : Fin n → K) :
    @Formula.Realize _ K (valStructure A) _ (isFieldValFormula n) a ↔
      Irreducible (monicGenPoly a) := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  let _ : NeZero n := ⟨hn.ne'⟩
  dsimp only [isFieldValFormula]
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
    Formula.realize_iExs, realize_eqRingF, realize_applyMulCoord, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, FirstOrder.Ring.realize_zero]
  have hone : ∀ (k : Fin n) (v : ((Fin n ⊕ Fin n) ⊕ Fin n) → K),
      @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v
          (if (k : ℕ) = 0 then (1 : Language.ring.Term _) else 0) =
        if (k : ℕ) = 0 then (1 : K) else 0 := fun k v ↦ by
    split_ifs <;> simp [FirstOrder.Ring.realize_one, FirstOrder.Ring.realize_zero]
  simp_rw [hone]
  constructor
  · intro h
    have hunit : ∀ z : AdjoinRoot (monicGenPoly a), z ≠ 0 → IsUnit z := by
      intro z hz
      set x : Fin n → K := (tupleEquiv a).symm z
      have hxne : ¬ ∀ k : Fin n, x k = 0 := by
        intro hx0
        apply hz
        rw [← (tupleEquiv a).apply_symm_apply z]
        exact (tupleEquiv_eq_zero_iff a x).mpr hx0
      obtain ⟨y, hy⟩ := h x hxne
      have hmul : z * tupleEquiv a y = 1 := by
        rw [← (tupleEquiv a).apply_symm_apply z, ← tupleEquiv_mul a x y, ← tupleEquiv_one a]
        exact congrArg (tupleEquiv a) (funext hy)
      exact ⟨⟨z, tupleEquiv a y, hmul, mul_comm z _ ▸ hmul⟩, rfl⟩
    have hnt : Nontrivial (AdjoinRoot (monicGenPoly a)) := by
      refine ⟨1, 0, ?_⟩
      rw [← tupleEquiv_one a, ← tupleEquiv_zero a]
      intro heq
      have h0 := congrFun ((tupleEquiv a).injective heq) ⟨0, hn⟩
      simp at h0
    let fL : _root_.Field (AdjoinRoot (monicGenPoly a)) :=
      Field.ofIsUnitOrEqZero fun z ↦ by
        by_cases hz : z = 0
        · exact Or.inr hz
        · exact Or.inl (hunit z hz)
    have hisField : IsField (K[X] ⧸ Ideal.span ({monicGenPoly a} : Set K[X])) :=
      @Field.toIsField (AdjoinRoot (monicGenPoly a)) fL
    have hmax : (Ideal.span ({monicGenPoly a} : Set K[X])).IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hisField
    have hprime : Prime (monicGenPoly a) :=
      (Ideal.span_singleton_prime (monic_monicGenPoly a).ne_zero).mp hmax.isPrime
    exact hprime.irreducible
  · intro hirr x hxne
    let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
    have hzne : tupleEquiv a x ≠ 0 := by
      rwa [ne_eq, tupleEquiv_eq_zero_iff]
    refine ⟨(tupleEquiv a).symm (tupleEquiv a x)⁻¹, fun k ↦ ?_⟩
    have hmul : tupleEquiv a
        (fun i ↦ ((tuplePoly x * tuplePoly ((tupleEquiv a).symm (tupleEquiv a x)⁻¹)) %ₘ
          monicGenPoly a).coeff (i : ℕ)) =
        tupleEquiv a (fun i ↦ if (i : ℕ) = 0 then (1 : K) else 0) := by
      rw [tupleEquiv_mul, (tupleEquiv a).apply_symm_apply, mul_inv_cancel₀ hzne, tupleEquiv_one]
    exact congrFun ((tupleEquiv a).injective hmul) k

private def hasRamificationGeFormula (n e : ℕ) : Language.valuedRing.Formula (Fin n) :=
  Formula.iExs (Fin e × Fin n) <|
    let π : Fin e → Fin n → Language.ring.Term (Fin n ⊕ (Fin e × Fin n)) :=
      fun i k ↦ .var (Sum.inr (i, k))
    let allNonzero : Language.valuedRing.Formula (Fin n ⊕ (Fin e × Fin n)) :=
      Formula.iInf fun i : Fin e ↦ ∼(Formula.iInf fun k : Fin n ↦ eqRingF (π i k) 0)
    let distinctCosets : Language.valuedRing.Formula (Fin n ⊕ (Fin e × Fin n)) :=
      Formula.iInf fun p : Fin e × Fin e ↦
        if p.1 = p.2 then ⊤
        else
          Formula.iAlls (Fin 1) <|
            let c : Language.ring.Term ((Fin n ⊕ (Fin e × Fin n)) ⊕ Fin 1) :=
              .var (Sum.inr 0)
            (∼(eqRingF c 0)) ⟹
              ∼(Formula.iExs (Fin n) <|
                let a' : Fin n →
                    Language.ring.Term (((Fin n ⊕ (Fin e × Fin n)) ⊕ Fin 1) ⊕ Fin n) :=
                  fun k ↦ .var (Sum.inl (Sum.inl (Sum.inl k)))
                let π' : Fin e → Fin n →
                    Language.ring.Term (((Fin n ⊕ (Fin e × Fin n)) ⊕ Fin 1) ⊕ Fin n) :=
                  fun i k ↦ .var (Sum.inl (Sum.inl (Sum.inr (i, k))))
                let c' : Language.ring.Term (((Fin n ⊕ (Fin e × Fin n)) ⊕ Fin 1) ⊕ Fin n) :=
                  .var (Sum.inl (Sum.inr 0))
                let w' : Fin n →
                    Language.ring.Term (((Fin n ⊕ (Fin e × Fin n)) ⊕ Fin 1) ⊕ Fin n) :=
                  fun k ↦ .var (Sum.inr k)
                valUnitF (applyNorm n a' w') ⊓
                  Formula.iInf fun k : Fin n ↦
                    eqRingF (applyMulCoord n a' w' (π' p.2) k) (c' * π' p.1 k))
    allNonzero ⊓ distinctCosets

private lemma same_valueGroup_coset_iff {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    QuotientGroup.mk (s := (ValuationSubring.mapValueGroupUnits hAB).range)
        (Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx)) =
      QuotientGroup.mk (s := (ValuationSubring.mapValueGroupUnits hAB).range)
        (Units.mk0 (B.valuation y) (B.valuation.ne_zero_iff.mpr hy)) ↔
      ∃ c : K, c ≠ 0 ∧ ∃ w : L, B.valuation w = 1 ∧ w * y = algebraMap K L c * x := by
  rw [QuotientGroup.eq, ValuationSubring.mem_range_mapValueGroupUnits_iff hAB]
  have hvx : B.valuation x ≠ 0 := B.valuation.ne_zero_iff.mpr hx
  have hvy : B.valuation y ≠ 0 := B.valuation.ne_zero_iff.mpr hy
  constructor
  · rintro ⟨c, hc0, hcval⟩
    have hcval' : B.valuation (algebraMap K L c) = (B.valuation x)⁻¹ * B.valuation y := by
      simpa [Units.val_mul] using hcval
    refine ⟨c, hc0, algebraMap K L c * x * y⁻¹, ?_,
      by rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]⟩
    rw [map_mul, map_mul, map_inv₀, hcval', mul_assoc,
      mul_comm (B.valuation x) (B.valuation y)⁻¹, ← mul_assoc, mul_assoc (B.valuation x)⁻¹,
      mul_inv_cancel₀ hvy, mul_one, inv_mul_cancel₀ hvx]
  · rintro ⟨c, hc0, w, hw, heq⟩
    refine ⟨c, hc0, ?_⟩
    have hval : B.valuation y = B.valuation (algebraMap K L c) * B.valuation x := by
      simpa [map_mul, hw] using congrArg B.valuation heq
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [hval, mul_comm (B.valuation (algebraMap K L c)), ← mul_assoc, inv_mul_cancel₀ hvx, one_mul]

private lemma realize_hasRamificationGeFormula_iff {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {n e : ℕ} (a : Fin n → K)
    (hirr : Irreducible (monicGenPoly a)) :
    let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
    let _ : Module.Finite K (AdjoinRoot (monicGenPoly a)) :=
      (monic_monicGenPoly a).finite_adjoinRoot
    let _ : Algebra.IsAlgebraic K (AdjoinRoot (monicGenPoly a)) :=
      Algebra.IsAlgebraic.of_finite K (AdjoinRoot (monicGenPoly a))
    @Formula.Realize _ K (valStructure A) _ (hasRamificationGeFormula n e) a ↔
      e ≤ A.ramificationIndex (A.algebraicExtension (AdjoinRoot (monicGenPoly a))) := by
  let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
  let L : Type u := AdjoinRoot (monicGenPoly a)
  let _ : FiniteDimensional K L := (monic_monicGenPoly a).finite_adjoinRoot
  let _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let B : ValuationSubring L := A.algebraicExtension L
  have hAB : B.comap (algebraMap K L) = A := A.comap_algebraicExtension
  have _ : A.valuation.HasExtension B.valuation :=
    (A.hasExtension_valuation_iff B).mpr ((ValuationSubring.mem_extensions_iff).mpr hAB)
  let Q := (B.ValueGroup)ˣ ⧸ (ValuationSubring.mapValueGroupUnits hAB).range
  have _ : Finite Q := ValuationSubring.finite_valueGroup_quotient hAB
  have hcard : A.ramificationIndex B = Nat.card Q := by
    rw [← ValuationSubring.extRamificationIndex_eq_ramificationIndex hAB,
      ValuationSubring.extRamificationIndex_def, Subgroup.index_eq_card]
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  dsimp only [hasRamificationGeFormula]
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    realize_eqRingF, Term.realize_var, Sum.elim_inr, FirstOrder.Ring.realize_zero]
  rw [hcard]
  constructor
  · rintro ⟨π_flat, hnz, hdist⟩
    let π : Fin e → L := fun i ↦ tupleEquiv a (fun k ↦ π_flat (i, k))
    have hπnz : ∀ i : Fin e, π i ≠ 0 := fun i ↦ by
      rw [ne_eq, tupleEquiv_eq_zero_iff]
      exact hnz i
    let f : Fin e → Q := fun i ↦
      QuotientGroup.mk (Units.mk0 (B.valuation (π i)) (B.valuation.ne_zero_iff.mpr (hπnz i)))
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hcos := (same_valueGroup_coset_iff hAB (hπnz i) (hπnz j)).mp hij
      rcases hcos with ⟨c, hc0, w, hw, heq⟩
      have hd := hdist (i, j)
      simp only [hne, ↓reduceIte, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
        Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, realize_eqRingF,
        realize_valUnitF, realize_applyMulCoord, FirstOrder.Ring.realize_mul,
        FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at hd
      refine hd (fun _ ↦ c) hc0 ⟨(tupleEquiv a).symm w, ?_, ?_⟩
      · rw [realize_applyNorm_eq (a' := a) (x' := (tupleEquiv a).symm w)
          (ha := fun _ ↦ rfl) (hx := fun _ ↦ rfl), (tupleEquiv a).apply_symm_apply]
        exact (A.valuation_algebraicExtension_eq_one_iff_norm (L := L)).mp hw
      · intro k
        have hmul : tupleEquiv a
            (fun r ↦ ((tuplePoly ((tupleEquiv a).symm w) *
              tuplePoly (fun s ↦ π_flat (j, s))) %ₘ monicGenPoly a).coeff (r : ℕ)) =
            tupleEquiv a (fun r ↦ c * π_flat (i, r)) := by
          rw [tupleEquiv_mul, (tupleEquiv a).apply_symm_apply, tupleEquiv_smul]
          exact heq
        exact congrFun ((tupleEquiv a).injective hmul) k
    let _ := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj
  · intro hle
    let _ := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card] at hle
    let emb : Fin e ↪ Q := (Fin.castLEEmb hle).trans (Fintype.equivFin Q).symm.toEmbedding
    have hex : ∀ i : Fin e, ∃ (x : L) (hx : x ≠ 0),
        QuotientGroup.mk (s := (ValuationSubring.mapValueGroupUnits hAB).range)
          (Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx)) = emb i := by
      intro i
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (emb i)
      obtain ⟨x, hx⟩ := B.valuation_surjective (γ : B.ValueGroup)
      have hx0 : x ≠ 0 := by
        intro h0; subst h0; simp at hx
        exact γ.ne_zero hx.symm
      refine ⟨x, hx0, ?_⟩
      have hγ' : Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx0) = γ :=
        Units.ext hx
      rw [hγ', hγ]
    choose π hπ0 hπcos using hex
    refine ⟨fun ik ↦ (tupleEquiv a).symm (π ik.1) ik.2, ?_, ?_⟩
    · intro i hzero
      apply hπ0 i
      rw [← (tupleEquiv a).apply_symm_apply (π i)]
      exact (tupleEquiv_eq_zero_iff a _).mpr hzero
    · rintro ⟨i, j⟩
      dsimp only
      split_ifs with hij
      · exact Formula.realize_top.mpr trivial
      · simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
          Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, realize_eqRingF,
          realize_valUnitF, realize_applyMulCoord, FirstOrder.Ring.realize_mul,
          FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
        rintro c hc0 ⟨w_vec, hw_norm, hmul_k⟩
        rw [realize_applyNorm_eq (a' := a) (x' := w_vec)
          (ha := fun _ ↦ rfl) (hx := fun _ ↦ rfl)] at hw_norm
        apply hij
        apply emb.injective
        rw [← hπcos i, ← hπcos j]
        refine (same_valueGroup_coset_iff hAB (hπ0 i) (hπ0 j)).mpr ⟨c 0, hc0, tupleEquiv a w_vec,
          (A.valuation_algebraicExtension_eq_one_iff_norm (L := L)).mpr hw_norm, ?_⟩
        have heq := congrArg (tupleEquiv a) (funext hmul_k)
        rw [tupleEquiv_mul, tupleEquiv_smul] at heq
        simpa only [(tupleEquiv a).apply_symm_apply] using heq

private def hasResidueDegGeFormula (n f : ℕ) : Language.valuedRing.Formula (Fin n) :=
  Formula.iExs (Fin f × Fin n) <|
    let a : Fin n → Language.ring.Term (Fin n ⊕ (Fin f × Fin n)) := fun k ↦ .var (Sum.inl k)
    let u : Fin f → Fin n → Language.ring.Term (Fin n ⊕ (Fin f × Fin n)) :=
      fun i k ↦ .var (Sum.inr (i, k))
    let allMem : Language.valuedRing.Formula (Fin n ⊕ (Fin f × Fin n)) :=
      Formula.iInf fun i : Fin f ↦ valMemF (applyNorm n a (u i))
    let linIndep : Language.valuedRing.Formula (Fin n ⊕ (Fin f × Fin n)) :=
      Formula.iAlls (Fin f) <|
        let a' : Fin n → Language.ring.Term ((Fin n ⊕ (Fin f × Fin n)) ⊕ Fin f) :=
          fun k ↦ .var (Sum.inl (Sum.inl k))
        let u' : Fin f → Fin n → Language.ring.Term ((Fin n ⊕ (Fin f × Fin n)) ⊕ Fin f) :=
          fun i k ↦ .var (Sum.inl (Sum.inr (i, k)))
        let c : Fin f → Language.ring.Term ((Fin n ⊕ (Fin f × Fin n)) ⊕ Fin f) :=
          fun i ↦ .var (Sum.inr i)
        let linComb : Fin n → Language.ring.Term ((Fin n ⊕ (Fin f × Fin n)) ⊕ Fin f) :=
          fun k ↦ ringFinSumTerm fun i : Fin f ↦ c i * u' i k
        ((Formula.iInf fun i : Fin f ↦ valMemF (c i)) ⊓ valMaxF (applyNorm n a' linComb)) ⟹
          Formula.iInf fun i : Fin f ↦ valMaxF (c i)
    allMem ⊓ linIndep

private lemma residue_linear_comb_eq {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L} [A.valuation.HasExtension B.valuation]
    (hAB : B.comap (algebraMap K L) = A) {f : ℕ} (c : Fin f → A) (u : Fin f → B) :
    ∑ i : Fin f, residue A (c i) • residue B (u i) =
      residue B (∑ i : Fin f,
        (⟨algebraMap K L (c i : K), ValuationSubring.mem_comap.mp (hAB.symm ▸ (c i).2)⟩ : B) *
          u i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul]
  congr 1

private lemma realize_hasResidueDegGeFormula_iff {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {n f : ℕ} (a : Fin n → K)
    (hirr : Irreducible (monicGenPoly a)) :
    let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
    let _ : Module.Finite K (AdjoinRoot (monicGenPoly a)) :=
      (monic_monicGenPoly a).finite_adjoinRoot
    let _ : Algebra.IsAlgebraic K (AdjoinRoot (monicGenPoly a)) :=
      Algebra.IsAlgebraic.of_finite K (AdjoinRoot (monicGenPoly a))
    @Formula.Realize _ K (valStructure A) _ (hasResidueDegGeFormula n f) a ↔
      f ≤ A.residueDegree (A.algebraicExtension (AdjoinRoot (monicGenPoly a))) := by
  let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
  let L : Type u := AdjoinRoot (monicGenPoly a)
  let _ : FiniteDimensional K L := (monic_monicGenPoly a).finite_adjoinRoot
  let _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let B : ValuationSubring L := A.algebraicExtension L
  have hAB : B.comap (algebraMap K L) = A := A.comap_algebraicExtension
  have _ : A.valuation.HasExtension B.valuation :=
    (A.hasExtension_valuation_iff B).mpr ((ValuationSubring.mem_extensions_iff).mpr hAB)
  have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
    ValuationSubring.finiteDimensional_residueField A B
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  dsimp only [hasResidueDegGeFormula]
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iAlls,
    Formula.realize_imp, realize_valMemF, realize_valMaxF, Term.realize_var, Sum.elim_inr]
  rw [ValuationSubring.residueDegree_def]
  constructor
  · rintro ⟨u_flat, hu_norm, hlin⟩
    have hu_mem : ∀ i : Fin f, tupleEquiv a (fun k ↦ u_flat (i, k)) ∈ B := fun i ↦ by
      have hi := hu_norm i
      rw [realize_applyNorm_eq (a' := a) (x' := fun k ↦ u_flat (i, k))
        (ha := fun _ ↦ rfl) (hx := fun _ ↦ rfl)] at hi
      exact (A.mem_algebraicExtension_iff_norm_mem (L := L)).mpr hi
    let uB : Fin f → B := fun i ↦ ⟨tupleEquiv a (fun k ↦ u_flat (i, k)), hu_mem i⟩
    have hli : LinearIndependent (ResidueField A) (fun i : Fin f ↦ residue B (uB i)) := by
      rw [Fintype.linearIndependent_iff]
      intro r hr i
      choose cA hcA using fun j : Fin f ↦ residue_surjective (r j)
      let sumB : B := ∑ j : Fin f,
        (⟨algebraMap K L (cA j : K),
          ValuationSubring.mem_comap.mp (hAB.symm ▸ (cA j).2)⟩ : B) * uB j
      have hcomb_eq : (sumB : L) =
          tupleEquiv a (fun k ↦ ∑ j : Fin f, (cA j : K) * u_flat (j, k)) := by
        change B.subtype sumB = _
        rw [map_sum, tupleEquiv_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [tupleEquiv_smul]
        rfl
      have hres0 : residue B sumB = 0 := by
        change residue B (∑ j : Fin f, _) = 0
        rw [← residue_linear_comb_eq hAB cA uB]
        simpa only [hcA] using hr
      have hval_lt : B.valuation
          (tupleEquiv a (fun k ↦ ∑ j : Fin f, (cA j : K) * u_flat (j, k))) < 1 := by
        rw [← hcomb_eq]
        exact (B.valuation_lt_one_iff sumB).mp ((residue_eq_zero_iff sumB).mp hres0)
      have hnorm_lt : A.valuation
          (Algebra.norm K (tupleEquiv a (fun k ↦ ∑ j : Fin f, (cA j : K) * u_flat (j, k)))) < 1 :=
        (A.valuation_algebraicExtension_lt_one_iff_norm (L := L)).mp hval_lt
      have hci_lt : A.valuation (cA i : K) < 1 := by
        refine hlin (fun j ↦ (cA j : K)) ⟨fun j ↦ (cA j).2, ?_⟩ i
        rw [realize_applyNorm_eq (a' := a)
          (x' := fun k ↦ ∑ j : Fin f, (cA j : K) * u_flat (j, k))
          (ha := fun _ ↦ rfl)
          (hx := fun k ↦ by simp [realize_ringFinSumTerm, FirstOrder.Ring.realize_mul])]
        exact hnorm_lt
      rw [← hcA i, residue_eq_zero_iff]
      exact (A.valuation_lt_one_iff (cA i)).mpr hci_lt
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  · intro hle
    let b := Module.finBasis (ResidueField A) (ResidueField B)
    choose uB huB using fun i : Fin f ↦ residue_surjective (b (Fin.castLE hle i))
    have hli : LinearIndependent (ResidueField A) (fun i : Fin f ↦ residue B (uB i)) := by
      have hcomp : (fun i : Fin f ↦ residue B (uB i)) = b ∘ Fin.castLE hle := funext huB
      rw [hcomp]
      exact b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    refine ⟨fun ik ↦ (tupleEquiv a).symm (uB ik.1 : L) ik.2, ?_, ?_⟩
    · intro i
      rw [realize_applyNorm_eq (a' := a) (x' := (tupleEquiv a).symm (uB i : L))
        (ha := fun _ ↦ rfl) (hx := fun _ ↦ rfl), (tupleEquiv a).apply_symm_apply]
      exact (A.mem_algebraicExtension_iff_norm_mem (L := L)).mp (uB i).2
    · rintro c ⟨hcA, hnorm_lt⟩ i
      rw [realize_applyNorm_eq (a' := a)
        (x' := fun k ↦ ∑ j : Fin f, c j * (tupleEquiv a).symm (uB j : L) k)
        (ha := fun _ ↦ rfl)
        (hx := fun k ↦ by simp [realize_ringFinSumTerm, FirstOrder.Ring.realize_mul])] at hnorm_lt
      let cA : Fin f → A := fun j ↦ ⟨c j, hcA j⟩
      let sumB : B := ∑ j : Fin f,
        (⟨algebraMap K L (cA j : K),
          ValuationSubring.mem_comap.mp (hAB.symm ▸ (cA j).2)⟩ : B) * uB j
      have hcomb_eq : (sumB : L) =
          tupleEquiv a (fun k ↦ ∑ j : Fin f, c j * (tupleEquiv a).symm (uB j : L) k) := by
        change B.subtype sumB = _
        rw [map_sum, tupleEquiv_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [tupleEquiv_smul, (tupleEquiv a).apply_symm_apply]
        rfl
      have hval_lt : B.valuation (sumB : L) < 1 := by
        rw [hcomb_eq]
        exact (A.valuation_algebraicExtension_lt_one_iff_norm (L := L)).mpr hnorm_lt
      have hres0 : ∑ j : Fin f, residue A (cA j) • residue B (uB j) = 0 := by
        rw [residue_linear_comb_eq hAB cA uB, residue_eq_zero_iff]
        exact (B.valuation_lt_one_iff sumB).mpr hval_lt
      have hci0 : residue A (cA i) = 0 := (Fintype.linearIndependent_iff.mp hli) _ hres0 i
      exact (A.valuation_lt_one_iff (cA i)).mp ((residue_eq_zero_iff (cA i)).mp hci0)

/-! ### 4. First-Order Axiomatization and Elementary Invariance of Defectlessness -/

/-- Closed $\mathcal{L}_{\mathrm{val}}$-sentence expressing that every monic irreducible polynomial
of degree `n` defines a simple extension satisfying the defectless equality `e * f = n`. -/
def defectlessSimpleSentence (n : ℕ) : Language.valuedRing.Sentence :=
  Formula.iAlls (Fin n) <|
    Formula.relabel Sum.inr <|
      isFieldValFormula n ⟹
        Formula.iSup fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1.1 * p.2.1 = n} ↦
          hasRamificationGeFormula n p.1.1.1 ⊓ hasResidueDegGeFormula n p.1.2.1

private lemma ramification_mul_residue_congr {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {p q : K[X]} (h : q = p)
    (hq_mon : q.Monic) (hp_mon : p.Monic) (hq_irr : Irreducible q) (hp_irr : Irreducible p) :
    (let _ : Fact (Irreducible q) := ⟨hq_irr⟩
     let _ : Module.Finite K (AdjoinRoot q) := hq_mon.finite_adjoinRoot
     let _ : Algebra.IsAlgebraic K (AdjoinRoot q) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot q)
     A.ramificationIndex (A.algebraicExtension (AdjoinRoot q)) *
       A.residueDegree (A.algebraicExtension (AdjoinRoot q))) =
    (let _ : Fact (Irreducible p) := ⟨hp_irr⟩
     let _ : Module.Finite K (AdjoinRoot p) := hp_mon.finite_adjoinRoot
     let _ : Algebra.IsAlgebraic K (AdjoinRoot p) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot p)
     A.ramificationIndex (A.algebraicExtension (AdjoinRoot p)) *
       A.residueDegree (A.algebraicExtension (AdjoinRoot p))) := by
  subst h
  rfl

/-- Semantic characterization of `defectlessSimpleSentence n` over a Henselian valued field `(K, A)`
for every positive degree `n > 0`. -/
theorem realize_defectlessSimpleSentence_iff {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {n : ℕ} (hn : 0 < n) :
    @Language.Sentence.Realize _ K (valStructure A) (defectlessSimpleSentence n) ↔
      ∀ (p : Polynomial K) (hp_mon : p.Monic), p.natDegree = n → (hp : Irreducible p) →
        let _ : Fact (Irreducible p) := ⟨hp⟩
        let _ : Module.Finite K (AdjoinRoot p) := hp_mon.finite_adjoinRoot
        let _ : Algebra.IsAlgebraic K (AdjoinRoot p) :=
          Algebra.IsAlgebraic.of_finite K (AdjoinRoot p)
        A.ramificationIndex (A.algebraicExtension (AdjoinRoot p)) *
          A.residueDegree (A.algebraicExtension (AdjoinRoot p)) = n := by
  let _ : Language.valuedRing.Structure K := valStructure A
  dsimp only [defectlessSimpleSentence]
  rw [Sentence.Realize, Formula.realize_iAlls]
  have hstep : ∀ a : Fin n → K,
      (Formula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)
        (isFieldValFormula n ⟹
          Formula.iSup fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1.1 * p.2.1 = n} ↦
            hasRamificationGeFormula n p.1.1.1 ⊓ hasResidueDegGeFormula n p.1.2.1)).Realize
          (Sum.elim default a) ↔
      (∀ hirr : Irreducible (monicGenPoly a),
        let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
        let _ : Module.Finite K (AdjoinRoot (monicGenPoly a)) :=
          (monic_monicGenPoly a).finite_adjoinRoot
        let _ : Algebra.IsAlgebraic K (AdjoinRoot (monicGenPoly a)) :=
          Algebra.IsAlgebraic.of_finite K (AdjoinRoot (monicGenPoly a))
        A.ramificationIndex (A.algebraicExtension (AdjoinRoot (monicGenPoly a))) *
          A.residueDegree (A.algebraicExtension (AdjoinRoot (monicGenPoly a))) = n) := by
    intro a
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim (default : Empty → K) a ∘ Sum.inr = a := by ext k; rfl
    rw [hcomp, Formula.realize_imp, realize_isFieldValFormula_iff A hn a]
    refine forall_congr' fun hirr ↦ ?_
    let _ : Fact (Irreducible (monicGenPoly a)) := ⟨hirr⟩
    let L : Type u := AdjoinRoot (monicGenPoly a)
    let _ : FiniteDimensional K L := (monic_monicGenPoly a).finite_adjoinRoot
    let _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hfin : Module.finrank K L = n := by
      rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        natDegree_monicGenPoly a]
    have hle : A.ramificationIndex (A.algebraicExtension L) *
        A.residueDegree (A.algebraicExtension L) ≤ n :=
      (ValuationSubring.ramificationIndex_mul_residueDegree_le_finrank A
        (A.algebraicExtension L)).trans_eq hfin
    rw [Formula.realize_iSup]
    simp only [Formula.realize_inf, realize_hasRamificationGeFormula_iff A a hirr,
      realize_hasResidueDegGeFormula_iff A a hirr]
    constructor
    · rintro ⟨⟨⟨⟨e, _⟩, ⟨f, _⟩⟩, hef⟩, he, hf⟩
      exact le_antisymm hle (hef.symm.le.trans (Nat.mul_le_mul he hf))
    · intro heq
      set E := A.ramificationIndex (A.algebraicExtension L)
      set F := A.residueDegree (A.algebraicExtension L)
      have hEpos : 0 < E := by
        by_contra h0
        have hE0 : E = 0 := Nat.eq_zero_of_not_pos h0
        rw [hE0, zero_mul] at heq
        exact hn.ne heq
      have hFpos : 0 < F := by
        by_contra h0
        have hF0 : F = 0 := Nat.eq_zero_of_not_pos h0
        rw [hF0, mul_zero] at heq
        exact hn.ne heq
      have hElt : E < n + 1 := Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right E hFpos).trans_eq heq)
      have hFlt : F < n + 1 := Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left F hEpos).trans_eq heq)
      exact ⟨⟨(⟨E, hElt⟩, ⟨F, hFlt⟩), heq⟩, le_rfl, le_rfl⟩
  simp_rw [hstep]
  constructor
  · intro h p hp_mon hp_deg hp_irr
    have hpeq : monicGenPoly (fun i : Fin n ↦ p.coeff (i : ℕ)) = p :=
      monicGenPoly_coeff_eq hp_mon hp_deg
    have hq_irr : Irreducible (monicGenPoly (fun i : Fin n ↦ p.coeff (i : ℕ))) :=
      hpeq.symm ▸ hp_irr
    have hinst := h (fun i : Fin n ↦ p.coeff (i : ℕ)) hq_irr
    exact (ramification_mul_residue_congr A hpeq (monic_monicGenPoly _) hp_mon
      hq_irr hp_irr).symm.trans hinst
  · intro h a hirr
    exact h (monicGenPoly a) (monic_monicGenPoly a) (natDegree_monicGenPoly a) hirr

/-- Over a perfect Henselian valued field `(K, A)`, defectlessness is equivalent to satisfying the
first-order scheme `defectlessSimpleSentence n` for all `n > 0`. -/
theorem isDefectless_iff_forall_defectlessSimpleSentence {K : Type u} [_root_.Field K]
    [PerfectField K] (A : ValuationSubring K) [HenselianLocalRing A] :
    A.IsDefectless ↔
      ∀ n : ℕ, 0 < n →
        @Language.Sentence.Realize _ K (valStructure A) (defectlessSimpleSentence n) := by
  constructor
  · intro hA n hn
    rw [realize_defectlessSimpleSentence_iff A hn]
    intro p hp_mon hp_deg hp_irr
    let _ : Fact (Irreducible p) := ⟨hp_irr⟩
    let _ : FiniteDimensional K (AdjoinRoot p) := hp_mon.finite_adjoinRoot
    let _ : Algebra.IsAlgebraic K (AdjoinRoot p) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot p)
    have hfin : Module.finrank K (AdjoinRoot p) = n := by
      rw [(AdjoinRoot.powerBasis hp_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hp_deg]
    rw [← hfin]
    exact (ValuationSubring.isDefectless_iff_ramificationIndex_mul_residueDegree_eq A).mp hA
      (AdjoinRoot p)
  · intro h
    rw [ValuationSubring.isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
    intro L _ _ _
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have _ : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K L
    have hθ_int : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
    set p : K[X] := minpoly K θ
    have hp_mon : p.Monic := minpoly.monic hθ_int
    have hp_irr : Irreducible p := minpoly.irreducible hθ_int
    have hn : 0 < p.natDegree := minpoly.natDegree_pos hθ_int
    let _ : Fact (Irreducible p) := ⟨hp_irr⟩
    let _ : FiniteDimensional K (AdjoinRoot p) := hp_mon.finite_adjoinRoot
    let _ : Algebra.IsAlgebraic K (AdjoinRoot p) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot p)
    let e : AdjoinRoot p ≃ₐ[K] L :=
      (IntermediateField.adjoinRootEquivAdjoin K hθ_int).trans
        ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
    have hcomap_e : (A.algebraicExtension L).comap e.toRingHom =
        A.algebraicExtension (AdjoinRoot p) := by
      rw [A.eq_algebraicExtension_iff]
      rw [ValuationSubring.comap_comap]
      have hcomp : e.toRingHom.comp (algebraMap K (AdjoinRoot p)) = algebraMap K L :=
        e.toAlgHom.comp_algebraMap
      rw [hcomp]
      exact A.comap_algebraicExtension
    have hram : A.ramificationIndex (A.algebraicExtension (AdjoinRoot p)) =
        A.ramificationIndex (A.algebraicExtension L) := by
      rw [← ValuationSubring.extRamificationIndex_eq_ramificationIndex
          (A.comap_algebraicExtension (L := AdjoinRoot p)),
        ← ValuationSubring.extRamificationIndex_eq_ramificationIndex
          (A.comap_algebraicExtension (L := L))]
      exact ValuationSubring.extRamificationIndex_eq_of_algEquiv
        (A.comap_algebraicExtension (L := AdjoinRoot p))
        (A.comap_algebraicExtension (L := L)) e hcomap_e
    have hres : A.residueDegree (A.algebraicExtension (AdjoinRoot p)) =
        A.residueDegree (A.algebraicExtension L) := by
      rw [← ValuationSubring.inertiaDegree_eq_residueDegree
          (A.comap_algebraicExtension (L := AdjoinRoot p)),
        ← ValuationSubring.inertiaDegree_eq_residueDegree
          (A.comap_algebraicExtension (L := L))]
      exact ValuationSubring.inertiaDegree_eq_of_algEquiv
        (A.comap_algebraicExtension (L := AdjoinRoot p))
        (A.comap_algebraicExtension (L := L)) e hcomap_e
    have hfin : Module.finrank K L = p.natDegree := by
      rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp_irr.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim]
    rw [← hram, ← hres, hfin]
    exact (realize_defectlessSimpleSentence_iff A hn).mp (h p.natDegree hn) p hp_mon rfl hp_irr

/-- Defectlessness of perfect Henselian valued fields is preserved under
$\mathcal{L}_{\mathrm{val}}$-elementary equivalence. -/
theorem isDefectless_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [PerfectField K]
    (h : ValElemEquiv A B) (hA : A.IsDefectless) : B.IsDefectless := by
  have _ : HenselianLocalRing B := henselianLocalRing_of_valElemEquiv h inferInstance
  have _ : PerfectField L := h.ringElemEquiv.perfectField_iff.mp inferInstance
  rw [isDefectless_iff_forall_defectlessSimpleSentence] at hA ⊢
  exact fun n hn ↦ (valElemEquiv_iff.mp h (defectlessSimpleSentence n)).mp (hA n hn)

/-- Defectlessness is invariant under $\mathcal{L}_{\mathrm{val}}$-elementary equivalence for
perfect Henselian valued fields. -/
theorem isDefectless_iff_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [PerfectField K] (h : ValElemEquiv A B) :
    A.IsDefectless ↔ B.IsDefectless := by
  have _ : HenselianLocalRing B := henselianLocalRing_of_valElemEquiv h inferInstance
  have _ : PerfectField L := h.ringElemEquiv.perfectField_iff.mp inferInstance
  exact ⟨isDefectless_of_valElemEquiv h, isDefectless_of_valElemEquiv h.symm⟩

/- Concrete non-vacuity witness: the trivially valued rational field $(\mathbb{Q}, \mathbb{Q})$
satisfies `defectlessSimpleSentence n` for every `n > 0`. -/
example (n : ℕ) (hn : 0 < n) :
    @Language.Sentence.Realize _ ℚ (valStructure (⊤ : ValuationSubring ℚ))
      (defectlessSimpleSentence n) := by
  have hHens : HenselianLocalRing (⊤ : ValuationSubring ℚ) :=
    { is_henselian := fun f _ a₀ h₁ _ ↦ by
        refine ⟨a₀, ?_, sub_self a₀ ▸ zero_mem _⟩
        set v : (⊤ : ValuationSubring ℚ) := f.eval a₀
        change v = 0
        by_contra hne
        have hu : IsUnit v :=
          (isUnit_iff_exists_inv_mem (⊤ : ValuationSubring ℚ) v).mpr
            ⟨(v : ℚ)⁻¹, ValuationSubring.mem_top _,
              mul_inv_cancel₀ fun h0 ↦ hne (Subtype.ext h0)⟩
        exact notMem_maximalIdeal.mpr hu h₁ }
  let _ := hHens
  exact (isDefectless_iff_forall_defectlessSimpleSentence (⊤ : ValuationSubring ℚ)).mp
    ValuationSubring.isDefectless_top_rat n hn

end PaperLib.FirstOrder.ValuedField
