module

public import PaperLib.Algebra.PolynomialIdentity.CharZeroMultilinear
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Mal'tsev's Theorem for Upper Triangular Matrix Algebras $UT_n(F)$

This module formalizes Mal'tsev's theorem characterizing the polynomial identities of upper
triangular matrix algebras over fields of characteristic zero:

- The commutator-product polynomial $u_n = [x_0, x_1]\cdots[x_{2n-2}, x_{2n-1}]$
  (`FreeAlgebra.commutatorProdPoly`), together with multilinearity on `Finset.range (2 * n)` and
  evaluation lemmas.
- Universal satisfaction of $u_n$ by $UT_n(R)$ over any commutative ring `R`
  (`Algebra.satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra`).
- Mal'tsev's theorem (`Algebra.tIdeal_blockTriangularSubalgebra`): over any field `F` of
  characteristic zero, $\mathrm{Id}_{\mathbb{N}}(UT_n(F)) = \langle u_n \rangle_T$.
- Base cases (`n = 0`, `n = 1`) and exact sharpness for every `k < n` over any nontrivial
  commutative ring (`Algebra.not_satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra_of_lt`).

## Main declarations

- `FreeAlgebra.commutatorProdPoly`, `FreeAlgebra.commutatorProdPoly_zero`,
  `FreeAlgebra.commutatorProdPoly_succ`, `FreeAlgebra.lift_commutatorProdPoly`,
  `FreeAlgebra.isMultilinearOn_commutatorProdPoly`, `FreeAlgebra.isMultilinear_commutatorProdPoly`.
- `Algebra.satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra`,
  `Algebra.tIdeal_blockTriangularSubalgebra`, `Algebra.tIdeal_blockTriangularSubalgebra_zero`,
  `Algebra.tIdeal_blockTriangularSubalgebra_one`,
  `Algebra.not_satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra_of_lt`,
  `Algebra.commutatorProdPoly_one_not_mem_tIdeal_blockTriangular_two_rat`.
-/

public section

/-! ### 1. The Commutator Product Polynomial $u_n$ and $UT_n(R)$ -/

namespace FreeAlgebra

section CommutatorProdPoly

variable (R : Type*) [CommRing R]

/-- The product of `n` commutators in disjoint pairs of variables,
$u_n = [x_0, x_1][x_2, x_3]\cdots[x_{2n-2}, x_{2n-1}] \in R\langle x_0, x_1, \dots \rangle$. -/
@[expose] def commutatorProdPoly (n : ℕ) : FreeAlgebra R ℕ :=
  (List.ofFn fun k : Fin n ↦
    ι R (2 * k.1) * ι R (2 * k.1 + 1) - ι R (2 * k.1 + 1) * ι R (2 * k.1)).prod

/-- Definitional expansion of `FreeAlgebra.commutatorProdPoly`. -/
theorem commutatorProdPoly_def (n : ℕ) :
    commutatorProdPoly R n =
      (List.ofFn fun k : Fin n ↦
        ι R (2 * k.1) * ι R (2 * k.1 + 1) - ι R (2 * k.1 + 1) * ι R (2 * k.1)).prod := rfl

@[simp, grind =] theorem commutatorProdPoly_zero : commutatorProdPoly R 0 = 1 := rfl

@[simp, grind =] theorem commutatorProdPoly_succ (n : ℕ) :
    commutatorProdPoly R (n + 1) =
      commutatorProdPoly R n *
        (ι R (2 * n) * ι R (2 * n + 1) - ι R (2 * n + 1) * ι R (2 * n)) := by
  rw [commutatorProdPoly, List.ofFn_succ', List.prod_concat]; rfl

@[simp, grind =] theorem lift_commutatorProdPoly {A : Type*} [Ring A] [Algebra R A]
    (v : ℕ → A) (n : ℕ) :
    FreeAlgebra.lift R v (commutatorProdPoly R n) =
      (List.ofFn fun k : Fin n ↦
        v (2 * k.1) * v (2 * k.1 + 1) - v (2 * k.1 + 1) * v (2 * k.1)).prod := by
  simp only [commutatorProdPoly, map_list_prod, List.map_ofFn]; congr 1; ext k; simp

private lemma isMultilinearOn_mul_disjoint {S T : Finset ℕ} (hdisj : Disjoint S T)
    {f g : FreeAlgebra R ℕ} (hf : IsMultilinearOn S f) (hg : IsMultilinearOn T g) :
    IsMultilinearOn (S ∪ T) (f * g) := by
  classical
  intro w hw
  rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid f g, MonoidAlgebra.coeff_mul,
    Finsupp.sum] at hw
  obtain ⟨u, hu, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  dsimp only [Finsupp.sum] at hsum
  obtain ⟨v, hv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have huv : u * v = w := by by_contra hne; simp [hne] at hterm
  obtain ⟨hu_n, huS⟩ := hf u (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hu)
  obtain ⟨hv_n, hvT⟩ := hg v (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hv)
  rw [show w.toList = u.toList ++ v.toList by rw [← huv, FreeMonoid.toList_mul]]
  exact ⟨List.nodup_append.mpr ⟨hu_n, hv_n, fun a ha b hb hab ↦
      Finset.disjoint_left.mp hdisj ((huS a).mp ha) ((hvT a).mp (hab ▸ hb))⟩,
    fun z ↦ by simp [List.mem_append, huS z, hvT z]⟩

/-- `FreeAlgebra.commutatorProdPoly R n` is multilinear on `Finset.range (2 * n)`. -/
theorem isMultilinearOn_commutatorProdPoly (n : ℕ) :
    IsMultilinearOn (Finset.range (2 * n)) (commutatorProdPoly R n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [commutatorProdPoly_succ]
    have hp : Disjoint ({2 * n} : Finset ℕ) {2 * n + 1} := by simp
    have hmul : ∀ {a b : ℕ}, Disjoint ({a} : Finset ℕ) {b} →
        IsMultilinearOn ({a, b} : Finset ℕ) (ι R a * ι R b) := fun {a b} h ↦
      (show ({a} : Finset ℕ) ∪ {b} = {a, b} by ext; simp) ▸
        isMultilinearOn_mul_disjoint R h (isMultilinearOn_ι_singleton _)
          (isMultilinearOn_ι_singleton _)
    exact (show Finset.range (2 * n) ∪ {2 * n, 2 * n + 1} = Finset.range (2 * (n + 1)) by
        ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega) ▸
      isMultilinearOn_mul_disjoint R (Finset.disjoint_right.mpr fun a ha hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ha hm; omega) ih
        ((hmul hp).sub ((Finset.pair_comm (2 * n + 1) (2 * n)) ▸ hmul hp.symm))

/-- `FreeAlgebra.commutatorProdPoly R n` is multilinear. -/
theorem isMultilinear_commutatorProdPoly (n : ℕ) : IsMultilinear (commutatorProdPoly R n) :=
  ⟨Finset.range (2 * n), isMultilinearOn_commutatorProdPoly R n⟩

end CommutatorProdPoly
end FreeAlgebra

namespace Algebra
section UpperTriangularSatisfies

private lemma isStrictlyUpperTriangular_commutator {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B - B * A).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
  refine ⟨(hA.mul hB).sub (hB.mul hA), fun i ↦ ?_⟩
  rw [Matrix.sub_apply, Matrix.mul_apply_diag_of_isUpperTriangular hA hB i,
    Matrix.mul_apply_diag_of_isUpperTriangular hB hA i, mul_comm, sub_self]

private lemma list_prod_apply_eq_zero_of_isStrictlyUpperTriangular {R : Type*} [Semiring R]
    {n : ℕ} (L : List (Matrix (Fin n) (Fin n) R)) (hL : ∀ M ∈ L, M.IsStrictlyUpperTriangular) :
    ∀ i j : Fin n, j.1 < i.1 + L.length → L.prod i j = 0 := by
  induction L with
  | nil => exact fun i j hlt ↦ Matrix.one_apply_ne fun h ↦ by simp [h] at hlt
  | cons M Ms ih =>
    intro i j hlt; rw [List.prod_cons, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l.1 ≤ i.1
    · rw [(Matrix.isStrictlyUpperTriangular_iff_le.mp (hL M List.mem_cons_self)) hli, zero_mul]
    · rw [ih (fun N hN ↦ hL N (List.mem_cons_of_mem M hN)) l j (by simp at hlt; omega), mul_zero]

/-- Over any commutative ring `R`, the upper triangular matrix algebra
`Matrix.blockTriangularSubalgebra R R (_root_.id : Fin n → Fin n)` satisfies the commutator-product
identity `FreeAlgebra.commutatorProdPoly R n`. -/
theorem satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra
    (R : Type*) [CommRing R] (n : ℕ) :
    SatisfiesPoly R (Matrix.blockTriangularSubalgebra R R (_root_.id : Fin n → Fin n))
      (FreeAlgebra.commutatorProdPoly R n) := by
  intro v; apply Subtype.ext
  rw [FreeAlgebra.lift_commutatorProdPoly, ZeroMemClass.coe_zero, SubmonoidClass.coe_list_prod,
    List.map_ofFn]
  ext i j; rw [Matrix.zero_apply]
  refine list_prod_apply_eq_zero_of_isStrictlyUpperTriangular _ (fun M hM ↦ ?_) i j (by simp; omega)
  rcases List.mem_ofFn.mp hM with ⟨k, rfl⟩
  exact isStrictlyUpperTriangular_commutator
    (Matrix.mem_blockTriangularSubalgebra.mp (v (2 * k.1)).2)
    (Matrix.mem_blockTriangularSubalgebra.mp (v (2 * k.1 + 1)).2)

end UpperTriangularSatisfies

/-! ### 2. Mal'tsev's Theorem for $UT_n(F)$ -/

section MalcevProof

private def faComm {R : Type*} [CommRing R] (a b : FreeAlgebra R ℕ) : FreeAlgebra R ℕ :=
  a * b - b * a

private def faLeftComm {R : Type*} [CommRing R] :
    FreeAlgebra R ℕ → List (FreeAlgebra R ℕ) → FreeAlgebra R ℕ
  | a, [] => a
  | a, b :: bs => faLeftComm (faComm a b) bs

private lemma faLeftComm_append {R : Type*} [CommRing R] (a : FreeAlgebra R ℕ)
    (l₁ l₂ : List (FreeAlgebra R ℕ)) :
    faLeftComm a (l₁ ++ l₂) = faLeftComm (faLeftComm a l₁) l₂ := by
  induction l₁ generalizing a with | nil => rfl | cons b bs ih => exact ih (faComm a b)

private lemma faLeftComm_add {R : Type*} [CommRing R] (a b : FreeAlgebra R ℕ)
    (ls : List (FreeAlgebra R ℕ)) : faLeftComm (a + b) ls = faLeftComm a ls + faLeftComm b ls := by
  induction ls generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    simpa [faLeftComm, show faComm (a + b) c = faComm a c + faComm b c by
      simp only [faComm, add_mul, mul_add]; abel] using ih _ _

private lemma faLeftComm_neg {R : Type*} [CommRing R] (a : FreeAlgebra R ℕ)
    (ls : List (FreeAlgebra R ℕ)) : faLeftComm (-a) ls = -faLeftComm a ls := by
  induction ls generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simpa [faLeftComm, show faComm (-a) c = -faComm a c by
      simp only [faComm, neg_mul, mul_neg]; abel] using ih _

private lemma faLeftComm_sub {R : Type*} [CommRing R] (a b : FreeAlgebra R ℕ)
    (ls : List (FreeAlgebra R ℕ)) : faLeftComm (a - b) ls = faLeftComm a ls - faLeftComm b ls := by
  rw [sub_eq_add_neg, faLeftComm_add, faLeftComm_neg, ← sub_eq_add_neg]

private lemma faComm_jacobi {R : Type*} [CommRing R] (a b c : FreeAlgebra R ℕ) :
    faComm (faComm a b) c = faComm (faComm a c) b - faComm (faComm b c) a := by
  simp only [faComm, sub_mul, mul_sub, mul_assoc]; abel

private lemma faComm_swap_tail {R : Type*} [CommRing R] (u a b : FreeAlgebra R ℕ) :
    faComm (faComm u a) b - faComm (faComm u b) a = u * faComm a b - faComm a b * u := by
  simp only [faComm, sub_mul, mul_sub, mul_assoc]; abel

private lemma faComm_mul_left {R : Type*} [CommRing R] (p q z : FreeAlgebra R ℕ) :
    faComm (p * q) z = p * faComm q z + faComm p z * q := by
  simp only [faComm, mul_sub, sub_mul, mul_assoc]; abel

private structure RawComm where
  a : ℕ
  b : ℕ
  tail : List ℕ
  deriving DecidableEq

private def RawComm.varList (c : RawComm) : List ℕ := c.a :: c.b :: c.tail

private def RawComm.snoc (c : RawComm) (x : ℕ) : RawComm := ⟨c.a, c.b, c.tail ++ [x]⟩

private def RawComm.toPoly (F : Type*) [Field F] (c : RawComm) : FreeAlgebra F ℕ :=
  faLeftComm (faComm (FreeAlgebra.ι F c.a) (FreeAlgebra.ι F c.b)) (c.tail.map (FreeAlgebra.ι F))

private lemma RawComm.toPoly_snoc {F : Type*} [Field F] (c : RawComm) (x : ℕ) :
    (c.snoc x).toPoly F = faComm (c.toPoly F) (FreeAlgebra.ι F x) := by
  simp [RawComm.toPoly, RawComm.snoc, faLeftComm_append, faLeftComm]

private lemma RawComm.exists_faComm {F : Type*} [Field F] (c : RawComm) :
    ∃ p q : FreeAlgebra F ℕ, c.toPoly F = faComm p q := by
  cases h : c.tail.reverse with
  | nil =>
    exact ⟨FreeAlgebra.ι F c.a, FreeAlgebra.ι F c.b,
      by simp [RawComm.toPoly, List.reverse_eq_nil_iff.mp h, faLeftComm]⟩
  | cons z zs =>
    have ht : c.tail = zs.reverse ++ [z] := by rw [← List.reverse_reverse c.tail, h]; simp
    exact ⟨faLeftComm (faComm (FreeAlgebra.ι F c.a) (FreeAlgebra.ι F c.b))
      (zs.reverse.map (FreeAlgebra.ι F)), FreeAlgebra.ι F z,
      by simp [RawComm.toPoly, ht, faLeftComm_append, faLeftComm]⟩

private structure CommBlock where
  head : ℕ
  minVar : ℕ
  tail : List ℕ
  min_lt_head : minVar < head
  tail_sorted : tail.Pairwise (· < ·)
  min_lt_tail : ∀ z ∈ tail, minVar < z
  head_not_mem_tail : head ∉ tail
  deriving DecidableEq

private def CommBlock.toRaw (b : CommBlock) : RawComm := ⟨b.head, b.minVar, b.tail⟩

private def CommBlock.varList (b : CommBlock) : List ℕ := b.head :: b.minVar :: b.tail

private def CommBlock.toPoly (F : Type*) [Field F] (b : CommBlock) : FreeAlgebra F ℕ :=
  b.toRaw.toPoly F

private structure CanonTerm (S : Finset ℕ) (n : ℕ) where
  singles : List ℕ
  blocks : List CommBlock
  singles_sorted : singles.Pairwise (· < ·)
  blocks_len_lt : blocks.length < n
  vars_nodup : (singles ++ blocks.flatMap CommBlock.varList).Nodup
  vars_eq : (singles ++ blocks.flatMap CommBlock.varList).toFinset = S
  deriving DecidableEq

private def CanonTerm.toPoly {S : Finset ℕ} {n : ℕ} (F : Type*) [Field F]
    (t : CanonTerm S n) : FreeAlgebra F ℕ :=
  (t.singles.map (FreeAlgebra.ι F)).prod * (t.blocks.map (CommBlock.toPoly F)).prod

private def termPoly (F : Type*) [Field F] (xs : List ℕ) (bs : List RawComm) : FreeAlgebra F ℕ :=
  (xs.map (FreeAlgebra.ι F)).prod * (bs.map (RawComm.toPoly F)).prod

private def canonSub (F : Type*) [Field F] (S : Finset ℕ) (n : ℕ) :
    Submodule F (FreeAlgebra F ℕ) :=
  Submodule.span F (Set.range (CanonTerm.toPoly (S := S) (n := n) F)) ⊔
    (FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F n}).asIdeal.restrictScalars F

private lemma mem_canonSub_iff_exists_finsupp {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    {f : FreeAlgebra F ℕ} :
    f ∈ canonSub F S n ↔ ∃ c : CanonTerm S n →₀ F,
      f - Finsupp.linearCombination F (CanonTerm.toPoly F) c ∈
        FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F n} := by
  rw [canonSub, Submodule.mem_sup]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨_,
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, Finsupp.linearCombination_apply _ _⟩,
    _, TwoSidedIdeal.mem_asIdeal.mpr hc, add_sub_cancel _ _⟩⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  exact ⟨c, by simpa [← hab, Finsupp.linearCombination_apply] using TwoSidedIdeal.mem_asIdeal.mp hb⟩

private lemma rawComm_list_mem_tIdealSpan {F : Type*} [Field F] {n : ℕ}
    (p : FreeAlgebra F ℕ) (bs : List RawComm) (hge : n ≤ bs.length) :
    p * (bs.map (RawComm.toPoly F)).prod ∈
      FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F n} := by
  classical
  let bs₂ := bs.drop (bs.length - n); have hlen : bs₂.length = n := by simp [bs₂]; omega
  choose u v huv using fun k : Fin n ↦ (bs₂[k.1]'(hlen.symm ▸ k.2)).exists_faComm (F := F)
  let θ : FreeAlgebra F ℕ →ₐ[F] FreeAlgebra F ℕ := FreeAlgebra.lift F fun m ↦
    if hm : m / 2 < n then if m % 2 = 0 then u ⟨m / 2, hm⟩ else v ⟨m / 2, hm⟩ else 0
  have hθ : θ (FreeAlgebra.commutatorProdPoly F n) = (bs₂.map (RawComm.toPoly F)).prod := by
    rw [FreeAlgebra.commutatorProdPoly_def, map_list_prod, List.map_ofFn]
    congr 1; refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
    have hin : i < n := by simpa [hlen] using hi₂
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, map_sub, map_mul, θ,
      FreeAlgebra.lift_ι_apply, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      hin, ↓reduceDIte, show 2 * i % 2 = 0 by omega, ↓reduceIte, show (2 * i + 1) % 2 ≠ 0 by omega]
    exact (huv ⟨i, hin⟩).symm
  rw [← List.take_append_drop (bs.length - n) bs, List.map_append, List.prod_append, ← mul_assoc,
    ← hθ]
  exact (FreeAlgebra.tIdealSpan F _).mul_mem_left _ _
    (FreeAlgebra.apply_mem_tIdealSpan (Set.mem_singleton _) θ)

private lemma perm_toFinset_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.toFinset = l₂.toFinset :=
  Finset.ext fun _ ↦ by simp [h.mem_iff]

private lemma list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have ha := List.pairwise_cons.mp h₁; have hb := List.pairwise_cons.mp h₂
      have heq : a = b := le_antisymm
        ((List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).elim (le_of_eq ∘ Eq.symm)
          fun h ↦ le_of_lt (ha.1 b h))
        ((List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).elim (le_of_eq ∘ Eq.symm)
          fun h ↦ le_of_lt (hb.1 a h))
      subst heq; congr 1; refine ih ha.2 hb.2 fun x ↦ ?_
      have hx := hmem x; simp only [List.mem_cons] at hx
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (ne_of_gt (ha.1 x h)),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (ne_of_gt (hb.1 x h))⟩

private lemma finset_sort_pairwise_lt (T : Finset ℕ) : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
    fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private lemma perm_finset_sort {l : List ℕ} (hnod : l.Nodup) : l.Perm (l.toFinset.sort (· ≤ ·)) :=
  (List.perm_ext_iff_of_nodup hnod (Finset.sort_nodup _ _)).mpr fun _ ↦ by simp

private lemma iff_of_perm_of_swap_diff {F : Type*} [Field F] {M : Submodule F (FreeAlgebra F ℕ)}
    {Q : List ℕ → Prop} (f : List ℕ → FreeAlgebra F ℕ) (hQ : ∀ {u v}, u.Perm v → (Q u ↔ Q v))
    (hdiff : ∀ l₁ x y l₂, Q (l₁ ++ x :: y :: l₂) →
      f (l₁ ++ x :: y :: l₂) - f (l₁ ++ y :: x :: l₂) ∈ M)
    {u₁ u₂ : List ℕ} (hp : u₁.Perm u₂) (h1 : Q u₁) : f u₁ ∈ M ↔ f u₂ ∈ M := by
  have hrec : ∀ {v₁ v₂ : List ℕ}, v₁.Perm v₂ → ∀ l₁, (Q (l₁ ++ v₁) → f (l₁ ++ v₁) ∈ M) ↔
      (Q (l₁ ++ v₂) → f (l₁ ++ v₂) ∈ M) := fun hp' ↦ by
    induction hp' with
    | nil => exact fun _ ↦ Iff.rfl
    | cons z _ ih => exact fun l₁ ↦ by simpa [List.append_assoc] using ih (l₁ ++ [z])
    | swap x y l =>
      intro l₁; have hqi := hQ ((List.Perm.swap x y l).append_left l₁)
      exact ⟨fun h1 h2 ↦ by simpa using sub_mem (h1 (hqi.mpr h2)) (hdiff l₁ y x l (hqi.mpr h2)),
        fun h2 h1 ↦ by simpa using add_mem (hdiff l₁ y x l h1) (h2 (hqi.mp h1))⟩
    | trans _ _ ih₁ ih₂ => exact fun l₁ ↦ (ih₁ l₁).trans (ih₂ l₁)
  have h0 := hrec hp List.nil; simp only [List.nil_append] at h0
  exact ⟨fun h ↦ h0.mp (fun _ ↦ h) ((hQ hp).mp h1), fun h ↦ h0.mpr (fun _ ↦ h) h1⟩

private lemma rawComm_mul_singles_mem_canonSub {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    (pre : List ℕ) (c : RawComm) (xs : List ℕ) (bs : List RawComm)
    (hstep : ∀ (xs' : List ℕ) (c' : RawComm), (xs' ++ c'.varList).Perm (c.varList ++ xs) →
      termPoly F (pre ++ xs') (c' :: bs) ∈ canonSub F S n) :
    (pre.map (FreeAlgebra.ι F)).prod * c.toPoly F * (xs.map (FreeAlgebra.ι F)).prod *
      (bs.map (RawComm.toPoly F)).prod ∈ canonSub F S n := by
  induction xs generalizing pre c with
  | nil => simpa [termPoly, mul_assoc] using hstep List.nil c (by simp)
  | cons x xs ih =>
    rw [show (pre.map (FreeAlgebra.ι F)).prod * c.toPoly F *
        ((x :: xs).map (FreeAlgebra.ι F)).prod * (bs.map (RawComm.toPoly F)).prod =
        ((pre ++ [x]).map (FreeAlgebra.ι F)).prod * c.toPoly F *
          (xs.map (FreeAlgebra.ι F)).prod * (bs.map (RawComm.toPoly F)).prod +
        (pre.map (FreeAlgebra.ι F)).prod * (c.snoc x).toPoly F *
          (xs.map (FreeAlgebra.ι F)).prod * (bs.map (RawComm.toPoly F)).prod by
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, RawComm.toPoly_snoc, faComm, mul_one, mul_sub, sub_mul, mul_assoc]; abel]
    refine add_mem (ih (pre ++ [x]) c fun xs' c' hp ↦ ?_) (ih pre (c.snoc x) fun xs' c' hp ↦ ?_)
    · simpa [List.append_assoc] using hstep (x :: xs') c'
        ((hp.cons x).trans (by simpa [List.append_assoc] using List.perm_middle.symm))
    · exact hstep xs' c' (hp.trans (by simp [RawComm.varList, RawComm.snoc, List.append_assoc]))

private lemma faLeftComm_mul_two_comms {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    (xs : List ℕ) (bsL : List RawComm) (p q : RawComm) (suf : List ℕ) (bsR : List RawComm)
    (hstep : ∀ p' q' : RawComm, (p'.varList ++ q'.varList).Perm (p.varList ++ q.varList ++ suf) →
      termPoly F xs (bsL ++ [p', q'] ++ bsR) ∈ canonSub F S n) :
    (xs.map (FreeAlgebra.ι F)).prod * ((bsL.map (RawComm.toPoly F)).prod *
      faLeftComm (p.toPoly F * q.toPoly F) (suf.map (FreeAlgebra.ι F)) *
      (bsR.map (RawComm.toPoly F)).prod) ∈ canonSub F S n := by
  induction suf generalizing p q with
  | nil => simpa [termPoly, faLeftComm, mul_assoc] using hstep p q (by simp)
  | cons z zs ih =>
    simp only [List.map_cons, faLeftComm, faComm_mul_left, faLeftComm_add, mul_add, add_mul]
    rw [← RawComm.toPoly_snoc q z, ← RawComm.toPoly_snoc p z]
    refine add_mem (ih p (q.snoc z) fun p' q' hp ↦ hstep p' q' (hp.trans ?_))
      (ih (p.snoc z) q fun p' q' hp ↦ hstep p' q' (hp.trans ?_))
    · simp [RawComm.varList, RawComm.snoc, List.append_assoc]
    · simp only [RawComm.varList, RawComm.snoc, List.append_assoc, List.cons_append,
        List.nil_append]
      exact ((((by simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [z])
        (l₂ := q.a :: q.b :: q.tail)).append_right zs :
        (z :: q.a :: q.b :: (q.tail ++ zs)).Perm (q.a :: q.b :: (q.tail ++ z :: zs))).append_left
        p.tail).cons p.b).cons p.a)

private lemma canonicalize_blocks_mem_canonSub {F : Type*} [Field F] {S : Finset ℕ} {n r : ℕ}
    (hlt : r < n) (allV : List ℕ) (hnod : allV.Nodup) (heq : allV.toFinset = S)
    (ih_gt : ∀ (xs' : List ℕ) (bs' : List RawComm), r < bs'.length →
      (xs' ++ bs'.flatMap RawComm.varList).Perm allV → termPoly F xs' bs' ∈ canonSub F S n)
    (xs' : List ℕ) (hxs' : xs'.Pairwise (· < ·)) (bsL : List CommBlock) (bsR : List RawComm)
    (hlen : bsL.length + bsR.length = r)
    (hp : (xs' ++ bsL.flatMap CommBlock.varList ++ bsR.flatMap RawComm.varList).Perm allV) :
    termPoly F xs' (bsL.map CommBlock.toRaw ++ bsR) ∈ canonSub F S n := by
  induction bsR generalizing bsL with
  | nil =>
    have hp' : (xs' ++ bsL.flatMap CommBlock.varList).Perm allV := by simpa using hp
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨xs', bsL, hxs',
      (show bsL.length = r by simpa using hlen) ▸ hlt, hp'.nodup_iff.mpr hnod,
      (perm_toFinset_eq hp').trans heq⟩, by
      simp only [CanonTerm.toPoly, termPoly, List.append_nil, List.map_map]; rfl⟩)
  | cons c cs ihR =>
    set pre := bsL.map CommBlock.toRaw
    let wrap : FreeAlgebra F ℕ → FreeAlgebra F ℕ := fun x ↦ (xs'.map (FreeAlgebra.ι F)).prod *
      ((pre.map (RawComm.toPoly F)).prod * x * (cs.map (RawComm.toPoly F)).prod)
    have hwrap : ∀ b : RawComm, termPoly F xs' (pre ++ b :: cs) = wrap (b.toPoly F) := fun _ ↦ by
      simp only [wrap, termPoly, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        mul_assoc]
    have hwrap_sub : ∀ x y, wrap (x - y) = wrap x - wrap y := fun _ _ ↦ by
      simp [wrap, mul_sub, sub_mul]
    have hwrap_neg : ∀ x, wrap (-x) = -wrap x := fun _ ↦ by simp only [wrap, neg_mul, mul_neg]
    have hpre_v : pre.flatMap RawComm.varList = bsL.flatMap CommBlock.varList := by
      simp only [pre, List.flatMap_map, CommBlock.toRaw, RawComm.varList]; rfl
    have hnod_cv : c.varList.Nodup := by
      have hna := hp.nodup_iff.mpr hnod
      simp only [List.flatMap_cons, List.nodup_append] at hna; exact hna.2.1.1
    have hperm_mid : ∀ {v : List ℕ}, v.Perm c.varList →
        (xs' ++ bsL.flatMap CommBlock.varList ++ (v ++ cs.flatMap RawComm.varList)).Perm allV :=
      fun hvc ↦ by
        simpa [List.flatMap_cons, List.append_assoc] using
          (((hvc.append_right (cs.flatMap RawComm.varList)).append_left
            (bsL.flatMap CommBlock.varList)).append_left xs').trans
          (by simpa [List.flatMap_cons, List.append_assoc] using hp)
    have hswap_diff : ∀ (a b u v : ℕ) (l₁ l₂ : List ℕ),
        (a :: b :: (l₁ ++ u :: v :: l₂)).Perm c.varList →
        termPoly F xs' (pre ++ ⟨a, b, l₁ ++ u :: v :: l₂⟩ :: cs) -
        termPoly F xs' (pre ++ ⟨a, b, l₁ ++ v :: u :: l₂⟩ :: cs) ∈ canonSub F S n :=
      fun a b u v l₁ l₂ hpu ↦ by
        let p : RawComm := ⟨a, b, l₁⟩; let q : RawComm := ⟨u, v, []⟩
        rw [hwrap, hwrap, ← hwrap_sub, show (⟨a, b, l₁ ++ u :: v :: l₂⟩ : RawComm).toPoly F -
            (⟨a, b, l₁ ++ v :: u :: l₂⟩ : RawComm).toPoly F =
            faLeftComm (p.toPoly F * q.toPoly F) (l₂.map (FreeAlgebra.ι F)) -
            faLeftComm (q.toPoly F * p.toPoly F) (l₂.map (FreeAlgebra.ι F)) by
          simp only [RawComm.toPoly, List.map_append, List.map_cons, faLeftComm_append, faLeftComm,
            ← faLeftComm_sub, faComm_swap_tail, p, q]; simp [faLeftComm], hwrap_sub]
        have hstep : ∀ p' q' : RawComm, (p'.varList ++ q'.varList).Perm c.varList →
            termPoly F xs' (pre ++ [p', q'] ++ cs) ∈ canonSub F S n := fun p' q' hpq ↦
          ih_gt xs' (pre ++ [p', q'] ++ cs) (by simp [pre] at hlen ⊢; omega) (by
            simpa [List.flatMap_append, List.flatMap_cons, hpre_v, List.append_assoc] using
              hperm_mid hpq)
        have hpq_v : (p.varList ++ q.varList ++ l₂).Perm c.varList := by
          simpa [p, q, RawComm.varList, List.append_assoc] using hpu
        exact sub_mem
          (faLeftComm_mul_two_comms xs' pre p q l₂ cs fun p' q' h ↦ hstep p' q' (h.trans hpq_v))
          (faLeftComm_mul_two_comms xs' pre q p l₂ cs fun p' q' h ↦ hstep p' q'
            (h.trans ((List.perm_append_comm.append_right l₂).trans hpq_v)))
    have htail_perm : ∀ (a b : ℕ) {t₁ t₂ : List ℕ}, t₁.Perm t₂ → (a :: b :: t₁).Perm c.varList →
        (termPoly F xs' (pre ++ ⟨a, b, t₁⟩ :: cs) ∈ canonSub F S n ↔
          termPoly F xs' (pre ++ ⟨a, b, t₂⟩ :: cs) ∈ canonSub F S n) := fun a b t₁ t₂ htp hpc ↦
      iff_of_perm_of_swap_diff (Q := fun u ↦ (a :: b :: u).Perm c.varList)
        (fun u ↦ termPoly F xs' (pre ++ ⟨a, b, u⟩ :: cs))
        (fun h ↦ ⟨((h.symm.cons b).cons a).trans, ((h.cons b).cons a).trans⟩)
        (fun l₁ x y l₂ ↦ hswap_diff a b x y l₁ l₂) htp hpc
    let Sc := c.varList.toFinset
    have hSc_ne : Sc.Nonempty := ⟨c.a, List.mem_toFinset.mpr (by simp [RawComm.varList])⟩
    let m := Sc.min' hSc_ne
    have hm_lt : ∀ z ∈ c.varList, z ≠ m → m < z := fun z hz hne ↦
      lt_of_le_of_ne (Finset.min'_le Sc z (List.mem_toFinset.mpr hz)) hne.symm
    have hmake : ∀ (h : ℕ) (t : List ℕ), (h :: m :: t).Perm c.varList →
        termPoly F xs' (pre ++ ⟨h, m, t⟩ :: cs) ∈ canonSub F S n := fun h t hpt ↦ by
      obtain ⟨h_not, hm_not, ht_nod⟩ := by simpa [List.nodup_cons] using hpt.nodup_iff.mpr hnod_cv
      let ts := t.toFinset.sort (· ≤ ·); have hts_perm : t.Perm ts := perm_finset_sort ht_nod
      have hts_mem : ∀ z, z ∈ ts ↔ z ∈ t := fun z ↦ by simp [ts]
      let b : CommBlock := ⟨h, m, ts, hm_lt h (hpt.subset List.mem_cons_self) h_not.1,
        finset_sort_pairwise_lt _, fun z hz ↦ hm_lt z (hpt.subset (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ ((hts_mem z).mp hz))))
          (fun hzm ↦ hm_not (hzm ▸ (hts_mem z).mp hz)), fun hz ↦ h_not.2 ((hts_mem h).mp hz)⟩
      exact (htail_perm h m hts_perm hpt).mpr <| (show (bsL ++ [b]).map CommBlock.toRaw ++ cs =
        pre ++ ⟨h, m, ts⟩ :: cs by simp [pre, b, CommBlock.toRaw]) ▸
        ihR (bsL ++ [b]) (by simp at hlen ⊢; omega) (by
          simpa [b, CommBlock.varList, List.flatMap_append, List.flatMap_cons, List.append_assoc]
            using hperm_mid (((hts_perm.symm.cons m).cons h).trans hpt))
    obtain hm | hm | hm_tail : m = c.a ∨ m = c.b ∨ m ∈ c.tail := by
      simpa [RawComm.varList] using List.mem_toFinset.mp (Finset.min'_mem Sc hSc_ne)
    · rw [hwrap, show c.toPoly F = -(⟨c.b, c.a, c.tail⟩ : RawComm).toPoly F by
          simp only [RawComm.toPoly, ← faLeftComm_neg]; congr 1; simp only [faComm]; abel,
        hwrap_neg, ← hwrap, ← hm]
      exact neg_mem (hmake c.b c.tail (by rw [hm]; exact List.Perm.swap c.a c.b c.tail))
    · rw [show c = ⟨c.a, m, c.tail⟩ by cases c; simp_all]
      exact hmake c.a c.tail (by rw [hm]; exact List.Perm.refl _)
    · let t' := c.tail.erase m; have htp : c.tail.Perm (m :: t') := List.perm_cons_erase hm_tail
      rw [htail_perm c.a c.b htp (List.Perm.refl _), hwrap,
        show (⟨c.a, c.b, m :: t'⟩ : RawComm).toPoly F =
            (⟨c.a, m, c.b :: t'⟩ : RawComm).toPoly F - (⟨c.b, m, c.a :: t'⟩ : RawComm).toPoly F by
          rw [RawComm.toPoly, RawComm.toPoly, RawComm.toPoly, List.map_cons, List.map_cons,
            List.map_cons, faLeftComm, faLeftComm, faLeftComm, faComm_jacobi, faLeftComm_sub],
        hwrap_sub, ← hwrap, ← hwrap]
      exact sub_mem (hmake c.a (c.b :: t') (((List.Perm.swap c.b m t').cons c.a).trans
          ((htp.symm.cons c.b).cons c.a)))
        (hmake c.b (c.a :: t') (((List.Perm.swap c.a m t').cons c.b).trans
          ((List.Perm.swap c.a c.b (m :: t')).trans ((htp.symm.cons c.b).cons c.a))))

private lemma separated_mem_canonSub {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    (allV : List ℕ) (hnod : allV.Nodup) (heq : allV.toFinset = S) :
    ∀ (k : ℕ) (xs : List ℕ) (bs : List RawComm), n - bs.length ≤ k →
      (xs ++ bs.flatMap RawComm.varList).Perm allV → termPoly F xs bs ∈ canonSub F S n := by
  intro k; induction k with
  | zero =>
    exact fun _ bs hk _ ↦ Submodule.mem_sup_right
      (TwoSidedIdeal.mem_asIdeal.mpr (rawComm_list_mem_tIdealSpan _ bs (by omega)))
  | succ k ih =>
    intro xs bs hk hp
    by_cases hge : n ≤ bs.length
    · exact Submodule.mem_sup_right
        (TwoSidedIdeal.mem_asIdeal.mpr (rawComm_list_mem_tIdealSpan _ bs hge))
    · have ih_gt : ∀ (xs' : List ℕ) (bs' : List RawComm), bs.length < bs'.length →
          (xs' ++ bs'.flatMap RawComm.varList).Perm allV → termPoly F xs' bs' ∈ canonSub F S n :=
        fun xs' bs' hgt hp' ↦ ih xs' bs' (by omega) hp'
      have hps := perm_finset_sort (List.nodup_append.mp (hp.nodup_iff.mpr hnod)).1
      rw [iff_of_perm_of_swap_diff (Q := fun u ↦ (u ++ bs.flatMap RawComm.varList).Perm allV)
        (fun u ↦ termPoly F u bs)
        (fun h ↦ ⟨(h.symm.append_right _).trans, (h.append_right _).trans⟩)
        (fun l₁ x y l₂ hpx ↦ by
          let c : RawComm := ⟨x, y, []⟩
          rw [show termPoly F (l₁ ++ x :: y :: l₂) bs - termPoly F (l₁ ++ y :: x :: l₂) bs =
              (l₁.map (FreeAlgebra.ι F)).prod * c.toPoly F * (l₂.map (FreeAlgebra.ι F)).prod *
                (bs.map (RawComm.toPoly F)).prod by
            simp only [termPoly, c, RawComm.toPoly, faLeftComm, faComm, List.map_append,
              List.map_cons, List.map_nil, List.prod_append, List.prod_cons, mul_sub, sub_mul,
              mul_assoc]]
          refine rawComm_mul_singles_mem_canonSub l₁ c l₂ bs fun xs' c' hpc' ↦
            ih_gt (l₁ ++ xs') (c' :: bs) (by simp) (List.Perm.trans ?_ hpx)
          simp only [List.flatMap_cons]
          simpa [c, RawComm.varList, List.append_assoc] using
            (hpc'.append_left l₁).append_right (bs.flatMap RawComm.varList)) hps hp]
      simpa using canonicalize_blocks_mem_canonSub (Nat.lt_of_not_le hge) allV hnod heq ih_gt
        (xs.toFinset.sort (· ≤ ·)) (finset_sort_pairwise_lt _) List.nil bs (by simp)
        (by simpa using (hps.symm.append_right _).trans hp)

private lemma multilinearOn_mem_canonSub {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    {f : FreeAlgebra F ℕ} (hf : FreeAlgebra.IsMultilinearOn S f) : f ∈ canonSub F S n := by
  classical
  rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
  refine sum_mem fun w hw ↦ (canonSub F S n).smul_mem _ ?_
  obtain ⟨hnod, hmem⟩ := hf w (Finsupp.mem_support_iff.mp hw)
  simpa [termPoly] using separated_mem_canonSub w.toList hnod
    (Finset.ext fun x ↦ by simpa using hmem x) n w.toList List.nil (by simp) (by simp)

private abbrev UT (R : Type*) [CommRing R] (n : ℕ) :=
  Matrix.blockTriangularSubalgebra R R (_root_.id : Fin n → Fin n)

private def matEk (R : Type*) [CommRing R] {n : ℕ} (k : ℕ) (hk : k + 1 < n) : UT R n :=
  ⟨Matrix.single ⟨k, by omega⟩ ⟨k + 1, hk⟩ (1 : R),
    Matrix.mem_blockTriangularSubalgebra.mpr fun _ _ hab ↦ by
      rw [Matrix.single_apply]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; simp [Fin.lt_def] at hab
      · rfl⟩

private def matD (R : Type*) [CommRing R] {n : ℕ} (c : ℕ) : UT R n :=
  ⟨Matrix.diagonal fun i : Fin n ↦ if c ≤ i.1 then (1 : R) else 0,
    Matrix.mem_blockTriangularSubalgebra.mpr fun _ _ hab ↦
      Matrix.diagonal_apply_ne _ (ne_of_gt hab)⟩

private def matE' (R : Type*) [CommRing R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  if h : k + 1 < n then Matrix.single ⟨k, by omega⟩ ⟨k + 1, h⟩ 1 else 0

private lemma matEk_val {R : Type*} [CommRing R] {n k : ℕ} (hk : k + 1 < n) :
    (matEk R k hk).1 = matE' R n k := by simp [matEk, matE', hk]

private lemma matD_comm_matD {R : Type*} [CommRing R] {n : ℕ} (a b : ℕ) :
    matD R (n := n) a * matD R b - matD R b * matD R a = 0 := by
  apply Subtype.ext; ext i j; simp [matD, Matrix.diagonal_mul_diagonal, mul_comm]

private lemma matEk_comm_matD {R : Type*} [CommRing R] {n k : ℕ} (hk : k + 1 < n) (m : ℕ) :
    matEk R k hk * matD R (m + 1) - matD R (m + 1) * matEk R k hk =
      if m = k then matEk R k hk else 0 := by
  apply Subtype.ext; ext i j
  by_cases h : (⟨k, by omega⟩ : Fin n) = i ∧ (⟨k + 1, hk⟩ : Fin n) = j
  · rcases h with ⟨rfl, rfl⟩
    simp only [matEk, matD, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, and_self, ↓reduceIte,
      one_mul, mul_one]; split_ifs <;> simp_all <;> omega
  · simp only [matEk, matD, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, h, ↓reduceIte, zero_mul,
      mul_zero, sub_self]; split_ifs <;> simp [h]

private lemma matD_inj_of_lt {R : Type*} [CommRing R] [Nontrivial R] {n a b : ℕ}
    (ha : a < n) (hb : b < n) (heq : matD R (n := n) (a + 1) = matD R (b + 1)) : a = b := by
  have hlt : ∀ {x y : ℕ}, x < y → y < n → matD R (n := n) (x + 1) = matD R (y + 1) → False :=
    fun {x y} hxy hy h ↦ by
      have hd := congrArg (fun M ↦ M.1 ⟨y, hy⟩ ⟨y, hy⟩) h
      simp only [matD, Matrix.diagonal_apply_eq] at hd
      simp [show x + 1 ≤ y by omega, show ¬(y + 1 ≤ y) by omega] at hd
  rcases lt_trichotomy a b with h | rfl | h
  · exact (hlt h hb heq).elim
  · rfl
  · exact (hlt h ha heq.symm).elim

private lemma matE'_list_prod_eq {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (a : ℕ) (ks : List ℕ), ((a :: ks).map (matE' R n)).prod =
      if h : (a :: ks).IsChain (fun x y ↦ y = x + 1) ∧ a + ks.length + 1 < n then
        Matrix.single ⟨a, by omega⟩ ⟨a + ks.length + 1, h.2⟩ 1
      else 0 := by
  intro a ks; induction ks generalizing a with
  | nil => simp [matE']
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, ih b]
    by_cases htail : (b :: bs).IsChain (fun x y ↦ y = x + 1) ∧ b + bs.length + 1 < n
    · rw [dite_eq_left htail]; by_cases hba : b = a + 1
      · have ha1 : a + 1 < n := by omega
        have hall : (a :: b :: bs).IsChain (fun x y ↦ y = x + 1) ∧ a + (b :: bs).length + 1 < n :=
          ⟨List.isChain_cons_cons.mpr ⟨hba, htail.1⟩, by simp; omega⟩
        rw [dite_eq_left hall, matE', dite_eq_left ha1,
          show (⟨a + 1, ha1⟩ : Fin n) = ⟨b, by omega⟩ from Fin.ext hba.symm,
          Matrix.single_mul_single_same, one_mul,
          show (⟨b + bs.length + 1, htail.2⟩ : Fin n) = ⟨a + (b :: bs).length + 1, hall.2⟩ from
            Fin.ext (by simp; omega)]
      · have hall : ¬((a :: b :: bs).IsChain (fun x y ↦ y = x + 1) ∧
            a + (b :: bs).length + 1 < n) := fun h ↦ hba (List.isChain_cons_cons.mp h.1).1
        rw [dite_eq_right hall, matE']; split_ifs with ha1
        · rw [Matrix.single_mul_single_of_ne]; exact fun h ↦ hba (congrArg Fin.val h).symm
        · exact zero_mul _
    · have hall : ¬((a :: b :: bs).IsChain (fun x y ↦ y = x + 1) ∧
          a + (b :: bs).length + 1 < n) := fun h ↦ htail ⟨(List.isChain_cons_cons.mp h.1).2,
        by have := (List.isChain_cons_cons.mp h.1).1; simp at h; omega⟩
      rw [dite_eq_right htail, mul_zero, dite_eq_right hall]

private lemma matE'_range_prod_apply {R : Type*} [CommRing R] {n r : ℕ} (hr : r < n) :
    ((List.range r).map (matE' R n)).prod ⟨0, by omega⟩ ⟨r, hr⟩ = 1 := by
  cases r with
  | zero => simp
  | succ r =>
    have hrng : List.range (r + 1) = 0 :: (List.range r).map (· + 1) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp
    have hcond : (0 :: (List.range r).map (· + 1)).IsChain (fun x y ↦ y = x + 1) ∧
        0 + ((List.range r).map (· + 1)).length + 1 < n :=
      ⟨by rw [← hrng, List.isChain_iff_getElem]; intro i _; simp, by simpa using hr⟩
    rw [hrng, matE'_list_prod_eq, dite_eq_left hcond, Matrix.single_apply,
      show (⟨0 + ((List.range r).map (· + 1)).length + 1, hcond.2⟩ : Fin n) = ⟨r + 1, hr⟩ from
        Fin.ext (by simp)]; simp

private lemma CommBlock.minVar_le_of_mem (b : CommBlock) {z : ℕ} (hz : z ∈ b.varList) :
    b.minVar ≤ z := by
  rcases show z = b.head ∨ z = b.minVar ∨ z ∈ b.tail by simpa [CommBlock.varList] using hz with
    rfl | rfl | h
  · exact le_of_lt b.min_lt_head
  · exact le_rfl
  · exact le_of_lt (b.min_lt_tail z h)

private lemma CommBlock.eq_of_vars_eq_of_head_eq {b₁ b₂ : CommBlock}
    (hvars : b₁.varList.toFinset = b₂.varList.toFinset) (hhead : b₁.head = b₂.head) : b₁ = b₂ := by
  have hmem : ∀ z, z ∈ b₁.varList ↔ z ∈ b₂.varList := fun z ↦ by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hvars z
  have hmin : b₁.minVar = b₂.minVar := le_antisymm
    (b₁.minVar_le_of_mem ((hmem _).mpr (by simp [CommBlock.varList])))
    (b₂.minVar_le_of_mem ((hmem _).mp (by simp [CommBlock.varList])))
  have htail : b₁.tail = b₂.tail := list_eq_of_pairwise_lt_of_mem_iff b₁.tail_sorted b₂.tail_sorted
    fun z ↦ by
      have hz := hmem z; simp only [CommBlock.varList, List.mem_cons] at hz
      exact ⟨fun h ↦ ((hz.mp (Or.inr (Or.inr h))).resolve_left fun hzh ↦
          b₁.head_not_mem_tail (by rw [hhead, ← hzh]; exact h)).resolve_left
          (ne_of_gt (hmin ▸ b₁.min_lt_tail z h)),
        fun h ↦ ((hz.mpr (Or.inr (Or.inr h))).resolve_left fun hzh ↦
          b₂.head_not_mem_tail (by rw [← hhead, ← hzh]; exact h)).resolve_left
          (ne_of_gt (hmin.symm ▸ b₂.min_lt_tail z h))⟩
  cases b₁; cases b₂; simp_all

private lemma lift_faLeftComm_zero {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (v : ℕ → A) (a : FreeAlgebra F ℕ) (ls : List ℕ) (ha : FreeAlgebra.lift F v a = 0) :
    FreeAlgebra.lift F v (faLeftComm a (ls.map (FreeAlgebra.ι F))) = 0 := by
  induction ls generalizing a with
  | nil => exact ha | cons x xs ih => exact ih (faComm a (FreeAlgebra.ι F x)) (by simp [faComm, ha])

private lemma lift_block_eq_zero_of_one {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (v : ℕ → A) (b : CommBlock) {x : ℕ} (hx : x ∈ b.varList) (hvx : v x = 1) :
    FreeAlgebra.lift F v (b.toPoly F) = 0 := by
  rw [CommBlock.toPoly, RawComm.toPoly, CommBlock.toRaw]
  rcases show x = b.head ∨ x = b.minVar ∨ x ∈ b.tail by simpa [CommBlock.varList] using hx with
    rfl | rfl | hxt
  · exact lift_faLeftComm_zero v _ _ (by simp [faComm, hvx])
  · exact lift_faLeftComm_zero v _ _ (by simp [faComm, hvx])
  · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hxt
    rw [hl, List.map_append, List.map_cons, faLeftComm_append, faLeftComm]
    exact lift_faLeftComm_zero v _ _ (by simp [faComm, hvx])

private lemma lift_block_eq_zero_of_all_matD {F : Type*} [Field F] {n : ℕ}
    (v : ℕ → UT F n) (b : CommBlock) (hall : ∀ x ∈ b.varList, ∃ m, v x = matD F m) :
    FreeAlgebra.lift F v (b.toPoly F) = 0 := by
  obtain ⟨m₁, hm₁⟩ := hall b.head (by simp [CommBlock.varList])
  obtain ⟨m₂, hm₂⟩ := hall b.minVar (by simp [CommBlock.varList])
  exact lift_faLeftComm_zero v _ _ (by simp [CommBlock.toRaw, faComm, hm₁, hm₂, matD_comm_matD])

private lemma lift_faLeftComm_matEk_matD {F : Type*} [Field F] {n k : ℕ} (hk : k + 1 < n)
    (v : ℕ → UT F n) (a : FreeAlgebra F ℕ) (s : F) (ha : FreeAlgebra.lift F v a = s • matEk F k hk)
    (ls : List ℕ) (hall : ∀ z ∈ ls, v z = matD F (k + 1)) :
    FreeAlgebra.lift F v (faLeftComm a (ls.map (FreeAlgebra.ι F))) = s • matEk F k hk := by
  induction ls generalizing a with
  | nil => exact ha
  | cons z zs ih =>
    refine ih _ ?_ fun w hw ↦ hall w (List.mem_cons_of_mem _ hw)
    simp only [faComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, ha, hall z List.mem_cons_self,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, matEk_comm_matD hk k, ↓reduceIte]

private lemma lift_block_eq_matEk {F : Type*} [Field F] {n k : ℕ} (hk : k + 1 < n)
    (v : ℕ → UT F n) (b : CommBlock) (hvh : v b.head = matEk F k hk)
    (hvrest : ∀ z ∈ b.varList, z ≠ b.head → v z = matD F (k + 1)) :
    FreeAlgebra.lift F v (b.toPoly F) = matEk F k hk := by
  simpa [CommBlock.toPoly, RawComm.toPoly, CommBlock.toRaw] using
    lift_faLeftComm_matEk_matD hk v _ 1 (by
      simp only [faComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, hvh,
        hvrest b.minVar (by simp [CommBlock.varList]) (ne_of_lt b.min_lt_head),
        matEk_comm_matD hk k, ↓reduceIte, one_smul]) b.tail fun z hz ↦
      hvrest z (by simp [CommBlock.varList, hz]) fun hzh ↦ b.head_not_mem_tail (hzh ▸ hz)

private lemma lift_faLeftComm_matEk_matD_ne_zero {F : Type*} [Field F] {n k : ℕ} (hk : k + 1 < n)
    (v : ℕ → UT F n) (a : FreeAlgebra F ℕ) (s : F) (ha : FreeAlgebra.lift F v a = s • matEk F k hk)
    (ls : List ℕ) (hls : ∀ z ∈ ls, ∃ m, v z = matD F (m + 1))
    (hne : FreeAlgebra.lift F v (faLeftComm a (ls.map (FreeAlgebra.ι F))) ≠ 0) :
    ∀ z ∈ ls, v z = matD F (k + 1) := by
  induction ls generalizing a with
  | nil => intro _ hz; simp at hz
  | cons z zs ih =>
    obtain ⟨m, hm⟩ := hls z List.mem_cons_self
    have hstep : FreeAlgebra.lift F v (faComm a (FreeAlgebra.ι F z)) =
        if m = k then s • matEk F k hk else 0 := by
      simp only [faComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, ha, hm,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, matEk_comm_matD hk m]
      split_ifs <;> simp
    by_cases hmk : m = k
    · rw [ite_eq_left hmk] at hstep; intro w hw
      exact (List.mem_cons.mp hw).elim (· ▸ hmk ▸ hm)
        (ih _ hstep (fun u hu ↦ hls u (List.mem_cons_of_mem _ hu)) hne w)
    · rw [ite_eq_right hmk] at hstep; exact absurd (lift_faLeftComm_zero v _ zs hstep) hne

private lemma lift_block_unique_matEk_ne_zero {F : Type*} [Field F] {n k : ℕ} (hk : k + 1 < n)
    (v : ℕ → UT F n) (b : CommBlock) {h : ℕ} (hvh : v h = matEk F k hk)
    (hrest : ∀ z ∈ b.varList, z ≠ h → ∃ m, v z = matD F (m + 1))
    (hne : FreeAlgebra.lift F v (b.toPoly F) ≠ 0) :
    (h = b.head ∨ h = b.minVar) ∧ ∀ z ∈ b.varList, z ≠ h → v z = matD F (k + 1) := by
  rw [CommBlock.toPoly, RawComm.toPoly, CommBlock.toRaw] at hne
  have hfin : ∀ {x : ℕ} (s : F) (m : ℕ), v x = matD F (m + 1) → (∀ z ∈ b.tail, z ≠ h) →
      FreeAlgebra.lift F v (faComm (FreeAlgebra.ι F b.head) (FreeAlgebra.ι F b.minVar)) =
        (if m = k then s • matEk F k hk else 0) →
      (∀ z ∈ b.varList, z = h ∨ z = x ∨ z ∈ b.tail) →
      ∀ z ∈ b.varList, z ≠ h → v z = matD F (k + 1) := fun {x} s m hxm htn hbase hcov ↦ by
    by_cases hmk : m = k
    · rw [ite_eq_left hmk] at hbase
      have ht := lift_faLeftComm_matEk_matD_ne_zero hk v _ s hbase b.tail
        (fun z hz ↦ hrest z (by simp [CommBlock.varList, hz]) (htn z hz)) hne
      intro z hz hzh
      exact (hcov z hz).elim (fun h1 ↦ absurd h1 hzh) fun h2 ↦ h2.elim (· ▸ hmk ▸ hxm) (ht z)
    · rw [ite_eq_right hmk] at hbase; exact absurd (lift_faLeftComm_zero v _ b.tail hbase) hne
  have h_ne_hm : b.head ≠ b.minVar := ne_of_gt b.min_lt_head
  by_cases h1 : h = b.head
  · subst h1; obtain ⟨m, hm⟩ := hrest b.minVar (by simp [CommBlock.varList]) h_ne_hm.symm
    exact ⟨Or.inl rfl, hfin 1 m hm (fun z hz hzh ↦ b.head_not_mem_tail (hzh ▸ hz))
      (by simp [faComm, hvh, hm, matEk_comm_matD hk m])
      (fun z hz ↦ by simpa [CommBlock.varList] using hz)⟩
  · by_cases h2 : h = b.minVar
    · subst h2; obtain ⟨m, hm⟩ := hrest b.head (by simp [CommBlock.varList]) h_ne_hm
      refine ⟨Or.inr rfl, hfin (-1) m hm (fun z hz ↦ ne_of_gt (b.min_lt_tail z hz)) ?_
        (fun z hz ↦ by simp only [CommBlock.varList, List.mem_cons] at hz; tauto)⟩
      have hnc : matD F (m + 1) * matEk F k hk - matEk F k hk * matD F (m + 1) =
          -(matEk F k hk * matD F (m + 1) - matD F (m + 1) * matEk F k hk) := by abel
      simp only [faComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, hvh, hm, hnc,
        matEk_comm_matD hk m, neg_one_smul]; split_ifs <;> simp
    · obtain ⟨m₁, hm₁⟩ := hrest b.head (by simp [CommBlock.varList]) (Ne.symm h1)
      obtain ⟨m₂, hm₂⟩ := hrest b.minVar (by simp [CommBlock.varList]) (Ne.symm h2)
      exact absurd
        (lift_faLeftComm_zero v _ b.tail (by simp [faComm, hm₁, hm₂, matD_comm_matD])) hne

private lemma list_flatMap_disjoint_of_nodup {α β : Type*} {L : List α} {f : α → List β}
    (hnod : (L.flatMap f).Nodup) {i j : Fin L.length} (hij : i ≠ j) {x : β}
    (hi : x ∈ f L[i.1]) (hj : x ∈ f L[j.1]) : False := by
  have hlt : ∀ (M : List α), (M.flatMap f).Nodup → ∀ {a b : ℕ} (ha : a < M.length)
      (hb : b < M.length), a < b → x ∈ f M[a] → x ∈ f M[b] → False := fun M ↦ by
    induction M with
    | nil => intro _ _ _ ha; simp at ha
    | cons u us ih =>
      intro hn a b ha hb hab hxa hxb; simp only [List.flatMap_cons, List.nodup_append] at hn
      match a, b with
      | 0, b' + 1 =>
        exact hn.2.2 x hxa x (List.mem_flatMap.mpr
          ⟨us[b']'(by simp at hb; omega), List.getElem_mem _, hxb⟩) rfl
      | a' + 1, b' + 1 =>
        exact ih hn.2.1 (by simp at ha; omega) (by simp at hb; omega) (by omega) hxa hxb
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
    (fun h ↦ hlt L hnod i.2 j.2 h hi hj) (fun h ↦ hlt L hnod j.2 i.2 h hj hi)

private lemma chain_perm_range_eq {r : ℕ} (f : Fin r → Fin r) (hbij : Function.Bijective f)
    (hch : (List.ofFn fun j : Fin r ↦ (f j).1).IsChain (fun x y ↦ y = x + 1)) :
    ∀ j : Fin r, f j = j := by
  cases r with
  | zero => exact fun j ↦ Fin.elim0 j
  | succ r' =>
    have hstep : ∀ (i : ℕ) (hi : i < r' + 1), (f ⟨i, hi⟩).1 = (f ⟨0, by omega⟩).1 + i := fun i ↦ by
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi; have hp := List.isChain_iff_getElem.mp hch i (by simp; omega)
        simp only [List.getElem_ofFn] at hp; have := ih (by omega); omega
    obtain ⟨j₀, hj₀⟩ := hbij.2 ⟨0, by omega⟩
    have hf0 : (f ⟨0, by omega⟩).1 = 0 := by
      have h1 := hstep j₀.1 j₀.2; simp only [Fin.eta] at h1
      have h2 : (f j₀).1 = 0 := congrArg Fin.val hj₀; omega
    exact fun j ↦ Fin.ext (by rw [hstep j.1 j.2, hf0, zero_add])

private lemma lift_singles_eq_one {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (v : ℕ → A) (xs : List ℕ) (h : ∀ x ∈ xs, v x = 1) :
    FreeAlgebra.lift F v (xs.map (FreeAlgebra.ι F)).prod = 1 := by
  rw [map_list_prod, List.map_map]
  exact List.prod_eq_one fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; simp [h x hx]

private lemma canonTerm_eq_of_eval_ne_zero {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    (P₀ Q : CanonTerm S n) (hmax : Q.singles.length ≤ P₀.singles.length)
    (hmin : Q.singles.length = P₀.singles.length → P₀.blocks.length ≤ Q.blocks.length)
    (v : ℕ → UT F n) (hv_sing : ∀ x ∈ P₀.singles, v x = 1)
    (hv_head : ∀ (k : Fin P₀.blocks.length),
      v P₀.blocks[k.1].head = matEk F k.1 (by have := P₀.blocks_len_lt; omega))
    (hv_rest : ∀ (k : Fin P₀.blocks.length), ∀ z ∈ P₀.blocks[k.1].varList,
      z ≠ P₀.blocks[k.1].head → v z = matD F (k.1 + 1))
    (hQne : FreeAlgebra.lift F v (Q.toPoly F) ≠ 0) : Q = P₀ := by
  set r := P₀.blocks.length; have hr : r < n := P₀.blocks_len_lt
  have hQ_blk_ne : ∀ b ∈ Q.blocks, FreeAlgebra.lift F v (b.toPoly F) ≠ 0 := fun b hb h0 ↦ hQne <| by
    simp only [CanonTerm.toPoly, map_mul, map_list_prod, List.map_map]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, h0⟩), mul_zero]
  have hvars_iff : ∀ x, x ∈ Q.singles ++ Q.blocks.flatMap CommBlock.varList ↔
      x ∈ P₀.singles ++ P₀.blocks.flatMap CommBlock.varList := fun x ↦ by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp (Q.vars_eq.trans P₀.vars_eq.symm) x
  have hsing_eq : Q.singles = P₀.singles := by
    have hft : P₀.singles.toFinset = Q.singles.toFinset := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ List.mem_toFinset.mpr <| (List.mem_append.mp ((hvars_iff x).mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hx)))).resolve_right fun h ↦ by
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp h
          exact hQ_blk_ne b hb (lift_block_eq_zero_of_one v b hxb
            (hv_sing x (List.mem_toFinset.mp hx)))) <| by
        rw [List.toFinset_card_of_nodup (List.nodup_append.mp P₀.vars_nodup).1,
          List.toFinset_card_of_nodup (List.nodup_append.mp Q.vars_nodup).1]; exact hmax
    exact list_eq_of_pairwise_lt_of_mem_iff Q.singles_sorted P₀.singles_sorted fun x ↦ by
      simpa only [List.mem_toFinset] using (Finset.ext_iff.mp hft x).symm
  have hblk_iff : ∀ x, x ∈ Q.blocks.flatMap CommBlock.varList ↔
      x ∈ P₀.blocks.flatMap CommBlock.varList := fun x ↦ by
    have h := hvars_iff x; simp only [List.mem_append, hsing_eq] at h
    exact ⟨fun hx ↦ (h.mp (Or.inr hx)).resolve_left fun hs ↦
        (List.nodup_append.mp Q.vars_nodup).2.2 x (hsing_eq ▸ hs) x hx rfl,
      fun hx ↦ (h.mpr (Or.inr hx)).resolve_left fun hs ↦
        (List.nodup_append.mp P₀.vars_nodup).2.2 x hs x hx rfl⟩
  have hmem_Pblk : ∀ x ∈ Q.blocks.flatMap CommBlock.varList,
      ∃ k : Fin r, x ∈ P₀.blocks[k.1].varList := fun x hx ↦ by
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp ((hblk_iff x).mp hx)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb; exact ⟨⟨k, hk⟩, hxb⟩
  choose f hf using show ∀ j : Fin Q.blocks.length,
      ∃ k : Fin r, P₀.blocks[k.1].head ∈ Q.blocks[j.1].varList from fun j ↦ by
    by_contra hno; push Not at hno
    refine hQ_blk_ne Q.blocks[j.1] (List.getElem_mem j.2)
      (lift_block_eq_zero_of_all_matD v Q.blocks[j.1] fun x hx ↦ ?_)
    obtain ⟨k, hxk⟩ := hmem_Pblk x (List.mem_flatMap.mpr ⟨Q.blocks[j.1], List.getElem_mem j.2, hx⟩)
    exact ⟨k.1 + 1, hv_rest k x hxk fun hxh ↦ hno k (hxh ▸ hx)⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne; exact list_flatMap_disjoint_of_nodup (List.nodup_append.mp Q.vars_nodup).2.1 hne
      (hf j₁) (heq ▸ hf j₂)
  have hQlen : Q.blocks.length = r :=
    le_antisymm (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj)
      (hmin (congrArg List.length hsing_eq))
  let Qb (j : Fin r) : CommBlock := Q.blocks[j.1]'(hQlen.symm ▸ j.2)
  let Pb (k : Fin r) : CommBlock := P₀.blocks[k.1]
  let f' : Fin r → Fin r := fun j ↦ f ⟨j.1, hQlen.symm ▸ j.2⟩
  have hf' : ∀ j : Fin r, (Pb (f' j)).head ∈ (Qb j).varList := fun j ↦ hf ⟨j.1, hQlen.symm ▸ j.2⟩
  have hf'_bij : Function.Bijective f' := Finite.injective_iff_bijective.mp fun _ _ h ↦
    Fin.ext (by injection hf_inj h)
  have hno_other : ∀ (j k : Fin r), (Pb k).head ∈ (Qb j).varList → k = f' j := fun j k hmem ↦ by
    obtain ⟨j', hj'⟩ := hf'_bij.2 k
    have : j' = j := by
      by_contra hne; exact list_flatMap_disjoint_of_nodup (List.nodup_append.mp Q.vars_nodup).2.1
        (i := ⟨j'.1, hQlen.symm ▸ j'.2⟩) (j := ⟨j.1, hQlen.symm ▸ j.2⟩)
        (fun h ↦ hne (Fin.ext (by injection h))) (hj' ▸ hf' j') hmem
    rw [← hj', this]
  have hQ_info : ∀ j : Fin r, ((Pb (f' j)).head = (Qb j).head ∨ (Pb (f' j)).head = (Qb j).minVar) ∧
      ∀ z ∈ (Qb j).varList, z ∈ (Pb (f' j)).varList := fun j ↦ by
    have hres := lift_block_unique_matEk_ne_zero (by omega) v (Qb j) (hv_head (f' j))
      (fun z hz hzh ↦ by
        obtain ⟨k, hzk⟩ := hmem_Pblk z (List.mem_flatMap.mpr ⟨Qb j, List.getElem_mem _, hz⟩)
        exact ⟨k.1, hv_rest k z hzk fun hzeq ↦ hzh (by rw [hzeq, hno_other j k (hzeq ▸ hz)])⟩)
      (hQ_blk_ne _ (List.getElem_mem _))
    refine ⟨hres.1, fun z hz ↦ ?_⟩; by_cases hzh : z = (Pb (f' j)).head
    · exact hzh ▸ by simp [CommBlock.varList]
    · obtain ⟨k, hzk⟩ := hmem_Pblk z (List.mem_flatMap.mpr ⟨Qb j, List.getElem_mem _, hz⟩)
      exact (Fin.ext <| matD_inj_of_lt (by omega) (by omega)
        ((hv_rest k z hzk fun hzeq ↦ hzh (by rw [hzeq, hno_other j k (hzeq ▸ hz)])).symm.trans
          (hres.2 z hz hzh))) ▸ hzk
  have hQ_blk_eq : ∀ j : Fin r, Qb j = Pb (f' j) := fun j ↦ by
    have hvars_j : (Qb j).varList.toFinset = (Pb (f' j)).varList.toFinset := Finset.ext fun z ↦ by
      simp only [List.mem_toFinset]; refine ⟨(hQ_info j).2 z, fun hz ↦ ?_⟩
      obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp ((hblk_iff z).mpr
        (List.mem_flatMap.mpr ⟨Pb (f' j), List.getElem_mem _, hz⟩))
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hb
      have hff : f' ⟨j', hQlen ▸ hj'⟩ = f' j := by
        by_contra hne; exact list_flatMap_disjoint_of_nodup (List.nodup_append.mp P₀.vars_nodup).2.1
          hne ((hQ_info ⟨j', hQlen ▸ hj'⟩).2 z hzb) hz
      have hjj : j' = j.1 := congrArg Fin.val (hf'_bij.1 hff); simpa [Qb, hjj] using hzb
    exact CommBlock.eq_of_vars_eq_of_head_eq hvars_j ((hQ_info j).1.resolve_right <| ne_of_gt <|
      lt_of_le_of_lt ((Qb j).minVar_le_of_mem (List.mem_toFinset.mp
        (hvars_j.symm ▸ List.mem_toFinset.mpr (by simp [CommBlock.varList]))))
        (Pb (f' j)).min_lt_head).symm
  have hblks_eq : Q.blocks = P₀.blocks := by
    cases hr0 : r with
    | zero =>
      exact (List.length_eq_zero_iff.mp (hr0 ▸ hQlen)).trans (List.length_eq_zero_iff.mp hr0).symm
    | succ r' =>
      have hprod_ne : (((List.ofFn fun j : Fin r ↦ (f' j).1).map (matE' F n)).prod) ≠ 0 := by
        intro h0; apply hQne; apply Subtype.ext
        rw [CanonTerm.toPoly, map_mul,
          lift_singles_eq_one v Q.singles (fun x hx ↦ hv_sing x (hsing_eq ▸ hx)), one_mul,
          map_list_prod, ZeroMemClass.coe_zero, SubmonoidClass.coe_list_prod, List.map_map,
          List.map_map, show Q.blocks.map ((Subtype.val ∘ ⇑(FreeAlgebra.lift F v)) ∘
            CommBlock.toPoly F) = (List.ofFn fun j : Fin r ↦ (f' j).1).map (matE' F n) from
          List.ext_getElem (by simp [hQlen]) fun i hi₁ _ ↦ by
            have hi : i < Q.blocks.length := by simpa using hi₁
            simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
            change ((FreeAlgebra.lift F v) ((Qb ⟨i, hQlen ▸ hi⟩).toPoly F)).1 = _
            rw [hQ_blk_eq ⟨i, hQlen ▸ hi⟩, lift_block_eq_matEk (by omega) v _ (hv_head _)
              (hv_rest _), matEk_val], h0]
      have hofFn_cons : List.ofFn (fun j : Fin r ↦ (f' j).1) =
          (f' ⟨0, by omega⟩).1 :: (List.ofFn fun j : Fin r' ↦ (f' ⟨j.1 + 1, by omega⟩).1) :=
        List.ext_getElem (by simp [hr0]) fun i _ _ ↦ by cases i <;> simp
      rw [hofFn_cons, matE'_list_prod_eq] at hprod_ne
      have hch : (List.ofFn fun j : Fin r ↦ (f' j).1).IsChain (fun x y ↦ y = x + 1) := by
        rw [hofFn_cons]; by_contra hnc; simp [hnc] at hprod_ne
      exact List.ext_getElem hQlen fun i _ hi₂ ↦ by
        simpa [chain_perm_range_eq f' hf'_bij hch ⟨i, hi₂⟩] using hQ_blk_eq ⟨i, hi₂⟩
  cases P₀; cases Q; simp_all

private lemma canonSum_eq_zero_of_satisfiesPoly {F : Type*} [Field F] {S : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (c : CanonTerm S n →₀ F)
    (hsat : SatisfiesPoly F (UT F n) (Finsupp.linearCombination F (CanonTerm.toPoly F) c)) :
    c = 0 := by
  classical
  by_contra hne
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (c.support.image fun t ↦ t.singles.length).exists_max_image
    _root_.id ((Finsupp.support_nonempty_iff.mpr hne).image _)
  obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := (c.support.filter fun t ↦ t.singles.length = s₀).exists_min_image
    (fun t ↦ t.blocks.length) <| by
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs₀_mem; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩⟩
  obtain ⟨hP₀_supp, hP₀_s⟩ := Finset.mem_filter.mp hP₀_mem
  set r := P₀.blocks.length; have hr : r < n := P₀.blocks_len_lt
  let v : ℕ → UT F n := fun x ↦
    if x ∈ P₀.singles then 1
    else if hk : ∃ k : Fin r, x ∈ P₀.blocks[k.1].varList then
      let k := Classical.choose hk
      if x = P₀.blocks[k.1].head then matEk F k.1 (by omega) else matD F (k.1 + 1)
    else 0
  have hv_sing : ∀ x ∈ P₀.singles, v x = 1 := fun x hx ↦ by simp [v, hx]
  have hv_blk : ∀ (k : Fin r) (z : ℕ), z ∈ P₀.blocks[k.1].varList →
      v z = if z = P₀.blocks[k.1].head then matEk F k.1 (by omega) else matD F (k.1 + 1) :=
    fun k z hz ↦ by
      have hnot : z ∉ P₀.singles := fun hs ↦ (List.nodup_append.mp P₀.vars_nodup).2.2 z hs z
        (List.mem_flatMap.mpr ⟨P₀.blocks[k.1], List.getElem_mem k.2, hz⟩) rfl
      have hex : ∃ k' : Fin r, z ∈ P₀.blocks[k'.1].varList := ⟨k, hz⟩
      have huniq : Classical.choose hex = k := by
        by_contra hne'; exact list_flatMap_disjoint_of_nodup
          (List.nodup_append.mp P₀.vars_nodup).2.1 hne' (Classical.choose_spec hex) hz
      simp only [v, hnot, ↓reduceIte, hex, ↓reduceDIte, huniq]
  have hv_head : ∀ k : Fin r, v P₀.blocks[k.1].head = matEk F k.1 (by omega) := fun k ↦ by
    simpa using hv_blk k P₀.blocks[k.1].head (by simp [CommBlock.varList])
  have hv_rest : ∀ (k : Fin r), ∀ z ∈ P₀.blocks[k.1].varList, z ≠ P₀.blocks[k.1].head →
      v z = matD F (k.1 + 1) := fun k z hz hzh ↦ by simpa [hzh] using hv_blk k z hz
  have hP₀_eval : (FreeAlgebra.lift F v (P₀.toPoly F)).1 ⟨0, hn⟩ ⟨r, hr⟩ = 1 := by
    rw [CanonTerm.toPoly, map_mul, lift_singles_eq_one v P₀.singles hv_sing, one_mul,
      map_list_prod, SubmonoidClass.coe_list_prod, List.map_map, List.map_map,
      show P₀.blocks.map ((Subtype.val ∘ ⇑(FreeAlgebra.lift F v)) ∘ CommBlock.toPoly F) =
        (List.range r).map (matE' F n) from List.ext_getElem (by simp [r]) fun i hi₁ _ ↦ by
          have hi : i < r := by simpa [r] using hi₁
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          rw [lift_block_eq_matEk (by omega) v _ (hv_head ⟨i, hi⟩) (hv_rest ⟨i, hi⟩), matEk_val]]
    exact matE'_range_prod_apply hr
  have hval := congrArg (fun M ↦ M.1 ⟨0, hn⟩ ⟨r, hr⟩) (hsat v)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at hval
  change (Subalgebra.val (UT F n)
    (∑ x ∈ c.support, FreeAlgebra.lift F v (c x • x.toPoly F))) ⟨0, hn⟩ ⟨r, hr⟩ = 0 at hval
  rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single P₀] at hval
  · simp only [Subalgebra.coe_val, map_smul, Matrix.smul_apply, smul_eq_mul, hP₀_eval,
      mul_one] at hval; exact Finsupp.mem_support_iff.mp hP₀_supp hval
  · intro Q hQ hneQ
    simp [show FreeAlgebra.lift F v (Q.toPoly F) = 0 by
      by_contra hQne; exact hneQ (canonTerm_eq_of_eval_ne_zero P₀ Q
        (hP₀_s ▸ hs₀_max Q.singles.length (Finset.mem_image_of_mem _ hQ))
        (fun hlen ↦ hP₀_min Q (Finset.mem_filter.mpr ⟨hQ, hlen.trans hP₀_s⟩))
        v hv_sing hv_head hv_rest hQne)]
  · exact fun h ↦ absurd hP₀_supp h

/-- **Mal'tsev's theorem for $UT_n(F)$**: over any field `F` of characteristic zero, the verbal
$T$-ideal `Algebra.tIdeal F ℕ (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin n → Fin n))`
of the algebra of `n × n` upper triangular matrices over `F` is generated as a $T$-ideal by the
commutator-product polynomial `FreeAlgebra.commutatorProdPoly F n`. -/
theorem tIdeal_blockTriangularSubalgebra (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    tIdeal F ℕ (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin n → Fin n)) =
      FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F n} := by
  have hge : FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F n} ≤
      tIdeal F ℕ (UT F n) := (FreeAlgebra.tIdealSpan_le_iff isTIdeal_tIdeal).mpr fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg, SetLike.mem_coe, mem_tIdeal_iff]
    exact satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra F n
  refine le_antisymm ?_ hge
  cases n with
  | zero =>
    intro f _
    simpa using (FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F 0}).mul_mem_left
      f (FreeAlgebra.commutatorProdPoly F 0) (FreeAlgebra.subset_tIdealSpan (Set.mem_singleton _))
  | succ n' =>
    rw [tIdeal_eq_tIdealSpan_multilinear,
      FreeAlgebra.tIdealSpan_le_iff (FreeAlgebra.isTIdeal_tIdealSpan _)]
    rintro f ⟨hf_mem, S, hf_ml⟩
    obtain ⟨c, hc⟩ := mem_canonSub_iff_exists_finsupp.mp
      (multilinearOn_mem_canonSub (n := n' + 1) hf_ml)
    have hsub_sat : SatisfiesPoly F (UT F (n' + 1))
        (Finsupp.linearCombination F (CanonTerm.toPoly F) c) := fun v ↦ by
      have h2 := mem_tIdeal_iff.mp (hge hc) v
      rw [map_sub, mem_tIdeal_iff.mp hf_mem v, zero_sub, neg_eq_zero] at h2; exact h2
    simpa [canonSum_eq_zero_of_satisfiesPoly (Nat.succ_pos n') c hsub_sat] using hc

end MalcevProof

/-! ### 3. Base Cases and Sharpness Witnesses -/

section Sharpness

/-- Base case `n = 0`: the verbal $T$-ideal of `UT_0(F)` is the full algebra `⊤`. -/
theorem tIdeal_blockTriangularSubalgebra_zero (F : Type*) [Field F] [CharZero F] :
    tIdeal F ℕ (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 0 → Fin 0)) = ⊤ := by
  rw [tIdeal_blockTriangularSubalgebra]; refine le_antisymm le_top fun {f} _ ↦ ?_
  simpa using (FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorProdPoly F 0}).mul_mem_left
    f (FreeAlgebra.commutatorProdPoly F 0) (FreeAlgebra.subset_tIdealSpan (Set.mem_singleton _))

/-- Base case `n = 1`: the verbal $T$-ideal of `UT_1(F) ≃ F` is generated as a $T$-ideal by the
single commutator `FreeAlgebra.commutatorPolyNat F`. -/
theorem tIdeal_blockTriangularSubalgebra_one (F : Type*) [Field F] [CharZero F] :
    tIdeal F ℕ (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 1 → Fin 1)) =
      FreeAlgebra.tIdealSpan F {FreeAlgebra.commutatorPolyNat F} := by
  rw [tIdeal_blockTriangularSubalgebra, show FreeAlgebra.commutatorProdPoly F 1 =
    FreeAlgebra.commutatorPolyNat F by
      rw [FreeAlgebra.commutatorPolyNat_def, FreeAlgebra.commutatorPoly_def]
      simp [FreeAlgebra.commutatorProdPoly_succ]]

/-- **Sharpness of Mal'tsev's theorem**: over any nontrivial commutative ring `R`, the upper
triangular matrix algebra $UT_n(R)$ does not satisfy `FreeAlgebra.commutatorProdPoly R k` for any
`k < n`. -/
theorem not_satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra_of_lt
    (R : Type*) [CommRing R] [Nontrivial R] {k n : ℕ} (hkn : k < n) :
    ¬ SatisfiesPoly R (Matrix.blockTriangularSubalgebra R R (_root_.id : Fin n → Fin n))
        (FreeAlgebra.commutatorProdPoly R k) := by
  intro hsat
  let v : ℕ → UT R n := fun m ↦
    if hm : m / 2 < k then
      if m % 2 = 0 then matEk R (m / 2) (by omega) else matD R (m / 2 + 1)
    else 0
  have hval := congrArg (fun M ↦ M.1 ⟨0, by omega⟩ ⟨k, hkn⟩) (hsat v)
  rw [FreeAlgebra.lift_commutatorProdPoly, ZeroMemClass.coe_zero, Matrix.zero_apply,
    SubmonoidClass.coe_list_prod, List.map_ofFn,
    show (List.ofFn (Subtype.val ∘ fun j : Fin k ↦
        v (2 * j.1) * v (2 * j.1 + 1) - v (2 * j.1 + 1) * v (2 * j.1))) =
      (List.range k).map (matE' R n) from List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        have hik : i < k := by simpa using hi₁
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_apply, v,
          show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, hik, ↓reduceDIte,
          show 2 * i % 2 = 0 by omega, ↓reduceIte, show (2 * i + 1) % 2 ≠ 0 by omega]
        rw [matEk_comm_matD (by omega) i, ite_eq_left rfl, matEk_val],
    matE'_range_prod_apply hkn] at hval
  exact one_ne_zero hval

/-- Concrete separating witness for `n = 2` over `ℚ`: the commutator `[x₀, x₁]` is not a
polynomial identity of $UT_2(\mathbb{Q})$. -/
theorem commutatorProdPoly_one_not_mem_tIdeal_blockTriangular_two_rat :
    FreeAlgebra.commutatorProdPoly ℚ 1 ∉
      tIdeal ℚ ℕ (Matrix.blockTriangularSubalgebra ℚ ℚ (_root_.id : Fin 2 → Fin 2)) :=
  mem_tIdeal_iff.not.mpr (not_satisfiesPoly_commutatorProdPoly_blockTriangularSubalgebra_of_lt ℚ
    (by omega))

end Sharpness
end Algebra
