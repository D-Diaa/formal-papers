module

public import PaperLib.AlgebraicTopology.DyerLashof.MayHopf
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Nonnegative-Excess Kudo–Araki Subalgebras and Madsen's Skew-Primitives

Following May and Madsen, this module proves that in any commutative Dyer–Lashof algebra over
$\mathbb{Z}/2\mathbb{Z}$, the subset of elements satisfying nonnegative excess vanishing ($a < b$)
and Kudo–Araki Adem relations ($r > 2 s$) forms a $\mathbb{Z}/2\mathbb{Z}$-subalgebra, deduces an
algebra-generator criterion for unstable graded Kudo–Araki Dyer–Lashof algebras, and constructs
the group-like powers $G_k = (Q^0)^k \in \mathcal{R}[k]$ together with Madsen's linearly
independent family of $k$ $(G_k, G_k)$-skew-primitive elements $Q^{M_{k, j}} \in \mathcal{R}[k]$.

## Main declarations

- `kudoArakiExcessSubalgebra`, `mem_kudoArakiExcessSubalgebra_iff`,
  `isKudoArakiAlgebra_of_adjoin_eq_top`: multiplicative closure of nonnegative excess vanishing
  and Kudo–Araki Adem relations, and algebra-generation criterion for `IsKudoArakiAlgebra`.
- `zeroAllowableBasisIndex`, `mayGroupLike`, `mayGroupLike_eq_mayWord_replicate`,
  `mayGroupLike_mem_mayLengthSubcoalgebra`, `comul_mayGroupLike`, `counit_mayGroupLike`,
  `isGroupLikeElem_mayGroupLike`: group-like powers $G_k = (Q^0)^k \in \mathcal{R}[k]$.
- `madsenCoreWord`, `madsenPrimitiveWord`, `madsenPrimitiveIndex`, `mayMadsenPrimitive`,
  `length_madsenPrimitiveIndex`, `multiIndexDegree_madsenPrimitiveIndex`,
  `mayMadsenPrimitive_mem_mayLengthSubcoalgebra`, `comul_mayMadsenPrimitive`,
  `counit_mayMadsenPrimitive`, `isSkewPrimitiveElem_mayMadsenPrimitive`,
  `linearIndependent_mayMadsenPrimitive`, `mayMadsenPrimitive_ne_zero`: Madsen's $k$ linearly
  independent non-vanishing $(G_k, G_k)$-skew-primitive elements in $\mathcal{R}[k]$ (in
  `namespace AlgebraicTopology`).
-/

@[expose] public section

open scoped TensorProduct

namespace AlgebraicTopology
section KudoArakiExcessSubalgebra

private def IsKudoArakiExcessElem {A : Type*} [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A]
    (x : A) : Prop :=
  (∀ a b : ℕ, a < b → DyerLashofOps.dyerLashof a (DyerLashofOps.dyerLashof b x) = 0) ∧
  (∀ {r s : ℕ}, 2 * s < r →
    DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s x) =
      ∑ j ∈ Finset.range (r + s + 1),
        kudoArakiCoeff r s j •
          DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j x))

private noncomputable def evalLenLeTwo {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (x : A) : DyerLashofAlgebra →ₗ[ZMod 2] A :=
  mayAlgebraBasis.constr (ZMod 2) fun I ↦
    if I.1.length ≤ 2 then dyerLashofWord I.1 x else 0

private lemma evalLenLeTwo_mayQ_mul_mayQ {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] {x : A} (hx : IsKudoArakiExcessElem x) (a b : ℕ) :
    evalLenLeTwo x (mayQ a * mayQ b) =
      DyerLashofOps.dyerLashof a (DyerLashofOps.dyerLashof b x) := by
  have hw : mayQ a * mayQ b = mayWord [a, b] := by simp
  by_cases hba : b ≤ a
  · by_cases ha2b : a ≤ 2 * b
    · let I₀ : AllowableBasisIndex := ⟨[a, b],
        (isAllowableMultiIndex_cons_cons_iff 2 a b []).mpr
          ⟨by rw [isAllowableStep_iff]; exact ha2b, isAllowableMultiIndex_singleton 2 b⟩,
        by simp [hba]⟩
      rw [hw, ← mayAlgebraBasis_apply I₀, evalLenLeTwo, Module.Basis.constr_basis,
        ite_eq_left (by simp [I₀])]; simp [I₀]
    · rw [mayQ_mul_mayQ_of_lt (by omega : 2 * b < a), map_sum, hx.2 (by omega : 2 * b < a)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff a b j = 0
      · simp [hj0]
      · rw [map_smul]; congr 1
        have hall_step := isAllowableStep_of_kudoArakiCoeff_ne_zero hj0
        by_cases hex : j ≤ a + b - j
        · let Ij : AllowableBasisIndex := ⟨[a + b - j, j],
            (isAllowableMultiIndex_cons_cons_iff 2 _ j []).mpr
              ⟨hall_step, isAllowableMultiIndex_singleton 2 j⟩, by simp [hex]⟩
          have hbIj : mayQ (a + b - j) * mayQ j = mayAlgebraBasis Ij := by
            rw [mayAlgebraBasis_apply]; simp [Ij]
          rw [hbIj, evalLenLeTwo, Module.Basis.constr_basis, ite_eq_left (by simp [Ij])]; simp [Ij]
        · have hw0 : mayQ (a + b - j) * mayQ j = 0 := by
            rw [← mayWord_singleton j, ← mayWord_cons]
            exact mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega)
          rw [hw0, map_zero, hx.1 _ _ (by omega)]
  · rw [hw, mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega), map_zero,
      hx.1 a b (by omega)]

private lemma pairEvalLenLeTwo_comul_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] {x y : A} (hx : IsKudoArakiExcessElem x) (hy : IsKudoArakiExcessElem y)
    (a b : ℕ) :
    TensorProduct.lift ((LinearMap.mul (ZMod 2) A).compl₁₂ (evalLenLeTwo x) (evalLenLeTwo y))
        (Coalgebra.comul (R := ZMod 2) (mayQ a * mayQ b)) =
      DyerLashofOps.dyerLashof a (DyerLashofOps.dyerLashof b (x * y)) := by
  rw [Bialgebra.comul_mul, comul_mayQ, comul_mayQ, Finset.sum_mul, map_sum,
    DyerLashofOps.dyerLashof_mul, map_sum]
  simp_rw [Finset.mul_sum, map_sum, DyerLashofOps.dyerLashof_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rw [evalLenLeTwo_mayQ_mul_mayQ hx, evalLenLeTwo_mayQ_mul_mayQ hy]

private lemma isKudoArakiExcessElem_one {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] : IsKudoArakiExcessElem (1 : A) := by
  refine ⟨fun a b hab ↦ ?_, fun {r s} hrs ↦ ?_⟩
  · rw [DyerLashofOps.dyerLashof_pos_one (by omega : 1 ≤ b), map_zero]
  · rcases s with _ | s
    · rw [DyerLashofOps.dyerLashof_zero_one, DyerLashofOps.dyerLashof_pos_one (by omega : 1 ≤ r)]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r 0 j = 0
      · simp [hj0]
      · rw [DyerLashofOps.dyerLashof_pos_one (succ_le_of_kudoArakiCoeff_ne_zero hj0),
          map_zero, smul_zero]
    · rw [DyerLashofOps.dyerLashof_pos_one (by omega : 1 ≤ s + 1), map_zero]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r (s + 1) j = 0
      · simp [hj0]
      · have := succ_le_of_kudoArakiCoeff_ne_zero hj0
        rw [DyerLashofOps.dyerLashof_pos_one (by omega : 1 ≤ j), map_zero, smul_zero]

private lemma isKudoArakiExcessElem_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] {x y : A} (hx : IsKudoArakiExcessElem x) (hy : IsKudoArakiExcessElem y) :
    IsKudoArakiExcessElem (x * y) := by
  refine ⟨fun a b hab ↦ ?_, fun {r s} hrs ↦ ?_⟩
  · rw [← pairEvalLenLeTwo_comul_mul hx hy a b, ← mayWord_singleton b, ← mayWord_cons,
      mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp [hab]), map_zero, map_zero]
  · rw [← pairEvalLenLeTwo_comul_mul hx hy r s, mayQ_mul_mayQ_of_lt hrs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, pairEvalLenLeTwo_comul_mul hx hy]

private lemma isKudoArakiExcessElem_add {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] {x y : A} (hx : IsKudoArakiExcessElem x) (hy : IsKudoArakiExcessElem y) :
    IsKudoArakiExcessElem (x + y) :=
  ⟨fun a b hab ↦ by rw [map_add, map_add, hx.1 a b hab, hy.1 a b hab, add_zero],
    fun {_ _} hrs ↦ by
      simp only [map_add, hx.2 hrs, hy.2 hrs, smul_add, Finset.sum_add_distrib]⟩

private lemma isKudoArakiExcessElem_algebraMap {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (c : ZMod 2) : IsKudoArakiExcessElem (algebraMap (ZMod 2) A c) := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · rw [map_zero]; exact ⟨fun _ _ _ ↦ by simp, fun {_ _} _ ↦ by simp⟩
  · rw [map_one]; exact isKudoArakiExcessElem_one

/-- The $\mathbb{Z}/2\mathbb{Z}$-subalgebra of a commutative Dyer–Lashof algebra $A$ consisting of
elements $x \in A$ satisfying both nonnegative excess vanishing ($Q^a(Q^b(x)) = 0$ for $a < b$) and
all Kudo–Araki Adem relations ($r > 2 s$). -/
def kudoArakiExcessSubalgebra (A : Type*) [CommRing A] [Algebra (ZMod 2) A] [DyerLashofOps A] :
    Subalgebra (ZMod 2) A where
  carrier := {x : A |
    (∀ a b : ℕ, a < b → DyerLashofOps.dyerLashof a (DyerLashofOps.dyerLashof b x) = 0) ∧
    (∀ {r s : ℕ}, 2 * s < r →
      DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s x) =
        ∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j •
            DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j x))}
  mul_mem' hx hy := by exact isKudoArakiExcessElem_mul hx hy
  one_mem' := by exact isKudoArakiExcessElem_one
  add_mem' hx hy := by exact isKudoArakiExcessElem_add hx hy
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun {_ _} _ ↦ by simp⟩
  algebraMap_mem' c := by exact isKudoArakiExcessElem_algebraMap c

/-- Characterization of membership in `kudoArakiExcessSubalgebra A` by nonnegative excess
vanishing and Kudo–Araki Adem relations. -/
@[grind =] theorem mem_kudoArakiExcessSubalgebra_iff {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] (x : A) :
    x ∈ kudoArakiExcessSubalgebra A ↔
      (∀ a b : ℕ, a < b → DyerLashofOps.dyerLashof a (DyerLashofOps.dyerLashof b x) = 0) ∧
      (∀ {r s : ℕ}, 2 * s < r →
        DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s x) =
          ∑ j ∈ Finset.range (r + s + 1),
            kudoArakiCoeff r s j •
              DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j x)) := Iff.rfl

/-- If an unstable graded Dyer–Lashof algebra $A$ is generated as a $\mathbb{Z}/2\mathbb{Z}$-algebra
by a set $G$ of homogeneous elements satisfying all Kudo–Araki Adem relations, then $A$ is a
Kudo–Araki Dyer–Lashof algebra. -/
theorem isKudoArakiAlgebra_of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A] {G : Set A}
    (hG_hom : ∀ g ∈ G, ∃ d : ℕ, g ∈ dlHomogeneous d)
    (hG_adem : ∀ g ∈ G, ∀ {r s : ℕ}, 2 * s < r →
      DyerLashofOps.dyerLashof r (DyerLashofOps.dyerLashof s g) =
        ∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j •
            DyerLashofOps.dyerLashof (r + s - j) (DyerLashofOps.dyerLashof j g))
    (hadj : Algebra.adjoin (ZMod 2) G = ⊤) : IsKudoArakiAlgebra A where
  dyerLashof_adem {_ _} hrs x := by
    have htop : kudoArakiExcessSubalgebra A = ⊤ :=
      eq_top_iff.mpr <| hadj ▸ Algebra.adjoin_le fun g hg ↦ by
        obtain ⟨d, hd⟩ := hG_hom g hg
        exact ⟨fun a b hab ↦ IsUnstableDyerLashofAlgebra.dyerLashof_eq_zero_of_lt
          (by omega : a < d + b) (IsUnstableDyerLashofAlgebra.dyerLashof_mem_dlHomogeneous b hd),
          hG_adem g hg⟩
    have hx : x ∈ kudoArakiExcessSubalgebra A := htop.symm ▸ Algebra.mem_top
    exact (mem_kudoArakiExcessSubalgebra_iff x).mp hx |>.2 hrs

end KudoArakiExcessSubalgebra
section GroupLikeAndMadsenPrimitives

private lemma isAllowableMultiIndex_replicate_zero :
    ∀ k : ℕ, IsAllowableMultiIndex 2 (List.replicate k 0)
  | 0 => isAllowableMultiIndex_nil 2
  | 1 => isAllowableMultiIndex_singleton 2 0
  | k + 2 => (isAllowableMultiIndex_cons_cons_iff 2 0 0 (List.replicate k 0)).mpr
      ⟨by simp, isAllowableMultiIndex_replicate_zero (k + 1)⟩

private lemma multiIndexDegree_replicate_zero :
    ∀ k : ℕ, multiIndexDegree (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, multiIndexDegree_replicate_zero k]

/-- The length-$k$ all-zero basis multi-index $0_k = [0, \dots, 0] \in
\mathcal{B}_{\mathcal{R}}$. -/
def zeroAllowableBasisIndex (k : ℕ) : AllowableBasisIndex :=
  ⟨List.replicate k 0, by exact isAllowableMultiIndex_replicate_zero k, by
    cases k <;> [trivial; simp [List.replicate_succ, multiIndexDegree_replicate_zero]]⟩

/-- The underlying list of `zeroAllowableBasisIndex k` is `List.replicate k 0`. -/
@[simp, grind =] theorem zeroAllowableBasisIndex_coe (k : ℕ) :
    (zeroAllowableBasisIndex k).1 = List.replicate k 0 := rfl

/-- The $k$-th group-like power $G_k = (Q^0)^k \in \mathcal{R}$. -/
def mayGroupLike (k : ℕ) : DyerLashofAlgebra := mayQ 0 ^ k

/-- Definitional unfolding of `mayGroupLike k` as `mayQ 0 ^ k`. -/
lemma mayGroupLike_def (k : ℕ) : mayGroupLike k = mayQ 0 ^ k := rfl

/-- The zeroth group-like power `mayGroupLike 0` equals $1$. -/
@[simp, grind =] theorem mayGroupLike_zero : mayGroupLike 0 = 1 := pow_zero (mayQ 0)

/-- Successor recurrence `mayGroupLike (k + 1) = mayQ 0 * mayGroupLike k`. -/
@[simp, grind =] theorem mayGroupLike_succ (k : ℕ) :
    mayGroupLike (k + 1) = mayQ 0 * mayGroupLike k := pow_succ' (mayQ 0) k

/-- The group-like power `mayGroupLike k` agrees with `mayWord (List.replicate k 0)`. -/
theorem mayGroupLike_eq_mayWord_replicate :
    ∀ k : ℕ, mayGroupLike k = mayWord (List.replicate k 0)
  | 0 => by simp
  | k + 1 => by rw [mayGroupLike_succ, List.replicate_succ, mayWord_cons,
      mayGroupLike_eq_mayWord_replicate k]

/-- `mayGroupLike k` belongs to the length-$k$ submodule `mayLengthSubmodule k`. -/
theorem mayGroupLike_mem_mayLengthSubmodule (k : ℕ) : mayGroupLike k ∈ mayLengthSubmodule k := by
  rw [mayGroupLike_eq_mayWord_replicate]
  simpa using mayWord_mem_mayLengthSubmodule (List.replicate k 0)

/-- `mayGroupLike k` belongs to the length-$k$ subcoalgebra `mayLengthSubcoalgebra k`. -/
theorem mayGroupLike_mem_mayLengthSubcoalgebra (k : ℕ) :
    mayGroupLike k ∈ mayLengthSubcoalgebra k :=
  mayGroupLike_mem_mayLengthSubmodule k

/-- Comultiplication of `mayGroupLike k`: $\Delta(G_k) = G_k \otimes G_k$. -/
@[simp, grind =] theorem comul_mayGroupLike (k : ℕ) :
    Coalgebra.comul (mayGroupLike k) = mayGroupLike k ⊗ₜ[ZMod 2] mayGroupLike k := by
  induction k with
  | zero => simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [mayGroupLike_succ, Bialgebra.comul_mul, comul_mayQ, Finset.sum_range_one, tsub_zero, ih,
      Algebra.TensorProduct.tmul_mul_tmul, ← mayGroupLike_succ]

/-- Counit of `mayGroupLike k`: $\varepsilon(G_k) = 1$. -/
@[simp, grind =] theorem counit_mayGroupLike (k : ℕ) :
    Coalgebra.counit (R := ZMod 2) (mayGroupLike k) = 1 := by
  rw [mayGroupLike_def, Bialgebra.counit_pow, counit_mayQ_zero, one_pow]

/-- Every power `mayGroupLike k` is a group-like element of May's Dyer–Lashof bialgebra. -/
theorem isGroupLikeElem_mayGroupLike (k : ℕ) : IsGroupLikeElem (ZMod 2) (mayGroupLike k) :=
  ⟨counit_mayGroupLike k, comul_mayGroupLike k⟩

/-- Madsen's geometric core multi-index $W_j = [2^{j-1}, 2^{j-2}, \dots, 1] \in
\mathrm{List}(\mathbb{N})$. -/
def madsenCoreWord : ℕ → List ℕ
  | 0 => []
  | j + 1 => 2 ^ j :: madsenCoreWord j

/-- The zeroth Madsen core word `madsenCoreWord 0` is the empty list `[]`. -/
@[simp, grind =] lemma madsenCoreWord_zero : madsenCoreWord 0 = [] := rfl

/-- Successor recurrence `madsenCoreWord (j + 1) = 2 ^ j :: madsenCoreWord j`. -/
@[simp, grind =] lemma madsenCoreWord_succ (j : ℕ) :
    madsenCoreWord (j + 1) = 2 ^ j :: madsenCoreWord j := rfl

/-- `madsenCoreWord j` has length $j$. -/
@[simp, grind =] theorem length_madsenCoreWord : ∀ j : ℕ, (madsenCoreWord j).length = j
  | 0 => rfl
  | j + 1 => by simp [length_madsenCoreWord j]

/-- `madsenCoreWord j` has total degree $2^j - 1$. -/
@[simp, grind =] theorem multiIndexDegree_madsenCoreWord :
    ∀ j : ℕ, multiIndexDegree (madsenCoreWord j) = 2 ^ j - 1
  | 0 => rfl
  | j + 1 => by
    rw [madsenCoreWord_succ, multiIndexDegree_cons, multiIndexDegree_madsenCoreWord j, pow_succ]
    have := Nat.two_pow_pos j; omega

private lemma isAllowableMultiIndex_madsenCoreWord :
    ∀ j : ℕ, IsAllowableMultiIndex 2 (madsenCoreWord j)
  | 0 => isAllowableMultiIndex_nil 2
  | 1 => isAllowableMultiIndex_singleton 2 1
  | j + 2 => (isAllowableMultiIndex_cons_cons_iff 2 (2 ^ (j + 1)) (2 ^ j) (madsenCoreWord j)).mpr
      ⟨by rw [isAllowableStep_iff, pow_succ'],
        isAllowableMultiIndex_madsenCoreWord (j + 1)⟩

private lemma hasAllowableExcessGt_zero_madsenCoreWord :
    ∀ j : ℕ, HasAllowableExcessGt 0 (madsenCoreWord j)
  | 0 => trivial
  | j + 1 => by
    rw [madsenCoreWord_succ, hasAllowableExcessGt_cons, multiIndexDegree_madsenCoreWord]
    have := Nat.two_pow_pos j; omega

/-- Madsen's primitive multi-index $M_{k, j} = D_{k - j}(2^j - 1) \mathbin{+\!\!+} W_j$. -/
def madsenPrimitiveWord (k j : ℕ) : List ℕ :=
  doublingPrefix (2 ^ j - 1) (k - j) ++ madsenCoreWord j

/-- Definitional unfolding of `madsenPrimitiveWord k j` as a doubling prefix appended to
`madsenCoreWord j`. -/
lemma madsenPrimitiveWord_def (k j : ℕ) :
    madsenPrimitiveWord k j = doublingPrefix (2 ^ j - 1) (k - j) ++ madsenCoreWord j := rfl

/-- For $j \le k$, `madsenPrimitiveWord k j` has length $k$. -/
theorem length_madsenPrimitiveWord {k j : ℕ} (hjk : j ≤ k) :
    (madsenPrimitiveWord k j).length = k := by
  rw [madsenPrimitiveWord_def, List.length_append, length_doublingPrefix, length_madsenCoreWord]
  omega

/-- For $j \le k$, `madsenPrimitiveWord k j` has total degree $2^k - 2^{k - j}$. -/
theorem multiIndexDegree_madsenPrimitiveWord {k j : ℕ} (hjk : j ≤ k) :
    multiIndexDegree (madsenPrimitiveWord k j) = 2 ^ k - 2 ^ (k - j) := by
  rw [madsenPrimitiveWord_def, multiIndexDegree_append, multiIndexDegree_doublingPrefix,
    multiIndexDegree_madsenCoreWord]
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
  have hpow : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
  have hcalc : (2 ^ (k - j) - 1) * (2 ^ j - 1) + (2 ^ j - 1) + 2 ^ (k - j) = 2 ^ k := by
    calc (2 ^ (k - j) - 1) * (2 ^ j - 1) + (2 ^ j - 1) + 2 ^ (k - j)
        = ((2 ^ (k - j) - 1) + 1) * (2 ^ j - 1) + 2 ^ (k - j) := by ring
      _ = 2 ^ (k - j) * (2 ^ j - 1) + 2 ^ (k - j) := by rw [Nat.sub_add_cancel h2]
      _ = 2 ^ (k - j) * ((2 ^ j - 1) + 1) := by ring
      _ = 2 ^ (k - j) * 2 ^ j := by rw [Nat.sub_add_cancel h1]
      _ = 2 ^ k := hpow
  omega

private lemma isAllowableBasis_madsenPrimitiveWord (k j : ℕ) :
    IsAllowableMultiIndex 2 (madsenPrimitiveWord k (j + 1)) ∧
    HasAllowableExcessGe 0 (madsenPrimitiveWord k (j + 1)) := by
  have hd : multiIndexDegree (madsenCoreWord (j + 1)) = 2 ^ (j + 1) - 1 :=
    multiIndexDegree_madsenCoreWord (j + 1)
  rw [madsenPrimitiveWord_def, ← hd]
  exact ⟨isAllowableMultiIndex_doublingPrefix_append (isAllowableMultiIndex_madsenCoreWord (j + 1))
    (hasAllowableExcessGt_zero_madsenCoreWord (j + 1)) (k - (j + 1)),
    hasAllowableExcessGe_doublingPrefix_append
      (hasAllowableExcessGt_zero_madsenCoreWord (j + 1)) (k - (j + 1))⟩

/-- Bundled Madsen basis index $M_{k, j+1} \in \mathcal{B}_{\mathcal{R}}$ for $j \in
\mathrm{Fin}\,k$. -/
def madsenPrimitiveIndex (k : ℕ) (j : Fin k) : AllowableBasisIndex :=
  ⟨madsenPrimitiveWord k (j.1 + 1), (by exact (isAllowableBasis_madsenPrimitiveWord k j.1).1),
    (by exact (isAllowableBasis_madsenPrimitiveWord k j.1).2)⟩

/-- The underlying list of `madsenPrimitiveIndex k j` is `madsenPrimitiveWord k (j.1 + 1)`. -/
@[simp, grind =] theorem madsenPrimitiveIndex_coe (k : ℕ) (j : Fin k) :
    (madsenPrimitiveIndex k j).1 = madsenPrimitiveWord k (j.1 + 1) := rfl

/-- `madsenPrimitiveIndex k j` has length $k$. -/
@[grind =] theorem length_madsenPrimitiveIndex (k : ℕ) (j : Fin k) :
    (madsenPrimitiveIndex k j).1.length = k :=
  length_madsenPrimitiveWord (Nat.succ_le_of_lt j.2)

/-- `madsenPrimitiveIndex k j` has degree $2^k - 2^{k - (j + 1)}$. -/
@[grind =] theorem multiIndexDegree_madsenPrimitiveIndex (k : ℕ) (j : Fin k) :
    multiIndexDegree (madsenPrimitiveIndex k j).1 = 2 ^ k - 2 ^ (k - (j.1 + 1)) :=
  multiIndexDegree_madsenPrimitiveWord (Nat.succ_le_of_lt j.2)

/-- Madsen's skew-primitive element $Q^{M_{k, j+1}} \in \mathcal{R}$ for $j \in \mathrm{Fin}\,k$. -/
def mayMadsenPrimitive (k : ℕ) (j : Fin k) : DyerLashofAlgebra :=
  mayWord (madsenPrimitiveIndex k j).1

/-- Definitional unfolding of `mayMadsenPrimitive k j` as
`mayWord (madsenPrimitiveIndex k j).1`. -/
lemma mayMadsenPrimitive_def (k : ℕ) (j : Fin k) :
    mayMadsenPrimitive k j = mayWord (madsenPrimitiveIndex k j).1 := rfl

/-- `mayMadsenPrimitive k j` belongs to `mayLengthSubmodule k`. -/
theorem mayMadsenPrimitive_mem_mayLengthSubmodule (k : ℕ) (j : Fin k) :
    mayMadsenPrimitive k j ∈ mayLengthSubmodule k := by
  have hmem := mayWord_mem_mayLengthSubmodule (madsenPrimitiveIndex k j).1
  rwa [length_madsenPrimitiveIndex] at hmem

/-- `mayMadsenPrimitive k j` belongs to the length-$k$ subcoalgebra `mayLengthSubcoalgebra k`. -/
theorem mayMadsenPrimitive_mem_mayLengthSubcoalgebra (k : ℕ) (j : Fin k) :
    mayMadsenPrimitive k j ∈ mayLengthSubcoalgebra k :=
  mayMadsenPrimitive_mem_mayLengthSubmodule k j

private lemma mayQ_one_mul_mayGroupLike_succ (j : ℕ) :
    mayQ 1 * mayGroupLike (j + 1) = 0 := by
  rw [mayGroupLike_succ, ← mul_assoc,
    (by simpa using mayQ_two_mul_add_one_mul_mayQ 0 : mayQ 1 * mayQ 0 = 0), zero_mul]

private lemma comul_mayWord_madsenCoreWord :
    ∀ j : ℕ, Coalgebra.comul (mayWord (madsenCoreWord (j + 1))) =
      mayWord (madsenCoreWord (j + 1)) ⊗ₜ[ZMod 2] mayGroupLike (j + 1) +
        mayGroupLike (j + 1) ⊗ₜ[ZMod 2] mayWord (madsenCoreWord (j + 1))
  | 0 => by
    simp only [madsenCoreWord_succ, madsenCoreWord_zero, pow_zero, mayWord_singleton, comul_mayQ,
      mayGroupLike_succ, mayGroupLike_zero, mul_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]
  | j + 1 => by
    have ih := comul_mayWord_madsenCoreWord j
    let W := madsenCoreWord (j + 1)
    have hdegW : multiIndexDegree W = 2 ^ (j + 1) - 1 := multiIndexDegree_madsenCoreWord (j + 1)
    have hpos : 2 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    rw [madsenCoreWord_succ, mayWord_cons, Bialgebra.comul_mul, comul_mayQ, ih, mul_add,
      Finset.sum_mul, Finset.sum_mul]
    have hleft : (∑ a ∈ Finset.range (2 ^ (j + 1) + 1),
        (mayQ a ⊗ₜ[ZMod 2] mayQ (2 ^ (j + 1) - a)) * (mayWord W ⊗ₜ[ZMod 2] mayGroupLike (j + 1))) =
        mayWord (2 ^ (j + 1) :: W) ⊗ₜ[ZMod 2] mayGroupLike (j + 2) := by
      rw [Finset.sum_eq_single (2 ^ (j + 1)) (fun a ha hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim)]
      · rw [tsub_self, Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayGroupLike_succ]
      · rw [Finset.mem_range] at ha; rw [Algebra.TensorProduct.tmul_mul_tmul]
        by_cases ha1 : a = 2 ^ (j + 1) - 1
        · rw [(by omega : 2 ^ (j + 1) - a = 1), mayQ_one_mul_mayGroupLike_succ,
            TensorProduct.tmul_zero]
        · rw [← mayWord_cons, mayWord_eq_zero_of_not_hasAllowableExcessGe
            (by rw [hasAllowableExcessGe_cons, hdegW]; omega), TensorProduct.zero_tmul]
    have hright : (∑ a ∈ Finset.range (2 ^ (j + 1) + 1),
        (mayQ a ⊗ₜ[ZMod 2] mayQ (2 ^ (j + 1) - a)) * (mayGroupLike (j + 1) ⊗ₜ[ZMod 2] mayWord W)) =
        mayGroupLike (j + 2) ⊗ₜ[ZMod 2] mayWord (2 ^ (j + 1) :: W) := by
      rw [Finset.sum_eq_single 0 (fun a ha hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim)]
      · rw [tsub_zero, Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayGroupLike_succ]
      · rw [Finset.mem_range] at ha; rw [Algebra.TensorProduct.tmul_mul_tmul]
        by_cases ha1 : a = 1
        · rw [ha1, mayQ_one_mul_mayGroupLike_succ, TensorProduct.zero_tmul]
        · rw [← mayWord_cons, mayWord_eq_zero_of_not_hasAllowableExcessGe
            (I := (2 ^ (j + 1) - a) :: W) (by rw [hasAllowableExcessGe_cons, hdegW]; omega),
            TensorProduct.tmul_zero]
    rw [hleft, hright, mayWord_cons]

private lemma comul_cons_self_degree {W : List ℕ}
    (hW : Coalgebra.comul (mayWord W) =
      mayWord W ⊗ₜ[ZMod 2] mayGroupLike W.length + mayGroupLike W.length ⊗ₜ[ZMod 2] mayWord W) :
    Coalgebra.comul (mayWord (multiIndexDegree W :: W)) =
      mayWord (multiIndexDegree W :: W) ⊗ₜ[ZMod 2] mayGroupLike (W.length + 1) +
        mayGroupLike (W.length + 1) ⊗ₜ[ZMod 2] mayWord (multiIndexDegree W :: W) := by
  let d := multiIndexDegree W
  rw [mayWord_cons, Bialgebra.comul_mul, comul_mayQ, hW, mul_add, Finset.sum_mul, Finset.sum_mul]
  have hleft : (∑ a ∈ Finset.range (d + 1),
      (mayQ a ⊗ₜ[ZMod 2] mayQ (d - a)) * (mayWord W ⊗ₜ[ZMod 2] mayGroupLike W.length)) =
      mayWord (d :: W) ⊗ₜ[ZMod 2] mayGroupLike (W.length + 1) := by
    rw [Finset.sum_eq_single d (fun a ha hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim)]
    · rw [tsub_self, Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayGroupLike_succ]
    · rw [Finset.mem_range] at ha
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons,
        mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega), TensorProduct.zero_tmul]
  have hright : (∑ a ∈ Finset.range (d + 1),
      (mayQ a ⊗ₜ[ZMod 2] mayQ (d - a)) * (mayGroupLike W.length ⊗ₜ[ZMod 2] mayWord W)) =
      mayGroupLike (W.length + 1) ⊗ₜ[ZMod 2] mayWord (d :: W) := by
    rw [Finset.sum_eq_single 0 (fun a ha hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim)]
    · rw [tsub_zero, Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayGroupLike_succ]
    · rw [Finset.mem_range] at ha
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons,
        mayWord_eq_zero_of_not_hasAllowableExcessGe (I := (d - a) :: W) (by simp; omega),
        TensorProduct.tmul_zero]
  rw [hleft, hright, mayWord_cons]

private lemma comul_doublingPrefix_append {W : List ℕ}
    (hW : Coalgebra.comul (mayWord W) =
      mayWord W ⊗ₜ[ZMod 2] mayGroupLike W.length + mayGroupLike W.length ⊗ₜ[ZMod 2] mayWord W) :
    ∀ m : ℕ, Coalgebra.comul (mayWord (doublingPrefix (multiIndexDegree W) m ++ W)) =
      mayWord (doublingPrefix (multiIndexDegree W) m ++ W) ⊗ₜ[ZMod 2] mayGroupLike (m + W.length) +
        mayGroupLike (m + W.length) ⊗ₜ[ZMod 2]
          mayWord (doublingPrefix (multiIndexDegree W) m ++ W)
  | 0 => by simpa using hW
  | m + 1 => by
    have ih := comul_doublingPrefix_append hW m
    let U := doublingPrefix (multiIndexDegree W) m ++ W
    have hlenU : U.length = m + W.length := by simp [U, length_doublingPrefix]
    have hdegU : multiIndexDegree U = 2 ^ m * multiIndexDegree W := by
      simp only [U, multiIndexDegree_append, multiIndexDegree_doublingPrefix]
      have := Nat.one_le_two_pow (n := m)
      calc (2 ^ m - 1) * multiIndexDegree W + multiIndexDegree W
          = ((2 ^ m - 1) + 1) * multiIndexDegree W := by ring
        _ = 2 ^ m * multiIndexDegree W := by congr 1; omega
    have hstep := comul_cons_self_degree (hlenU.symm ▸ ih)
    rw [hlenU, hdegU, (by omega : m + W.length + 1 = m + 1 + W.length)] at hstep
    rwa [doublingPrefix_succ, List.cons_append]

/-- Comultiplication of Madsen's primitive element:
$\Delta(Q^{M_{k, j}}) = Q^{M_{k, j}} \otimes G_k + G_k \otimes Q^{M_{k, j}}$. -/
@[simp, grind =] theorem comul_mayMadsenPrimitive (k : ℕ) (j : Fin k) :
    Coalgebra.comul (mayMadsenPrimitive k j) =
      mayMadsenPrimitive k j ⊗ₜ[ZMod 2] mayGroupLike k +
        mayGroupLike k ⊗ₜ[ZMod 2] mayMadsenPrimitive k j := by
  have hd : multiIndexDegree (madsenCoreWord (j.1 + 1)) = 2 ^ (j.1 + 1) - 1 :=
    multiIndexDegree_madsenCoreWord (j.1 + 1)
  have hc : Coalgebra.comul (mayWord (madsenCoreWord (j.1 + 1))) =
      mayWord (madsenCoreWord (j.1 + 1)) ⊗ₜ[ZMod 2]
          mayGroupLike (madsenCoreWord (j.1 + 1)).length +
        mayGroupLike (madsenCoreWord (j.1 + 1)).length ⊗ₜ[ZMod 2]
          mayWord (madsenCoreWord (j.1 + 1)) := by
    rw [length_madsenCoreWord]; exact comul_mayWord_madsenCoreWord j.1
  have hmain := comul_doublingPrefix_append hc (k - (j.1 + 1))
  rw [hd, length_madsenCoreWord, Nat.sub_add_cancel (Nat.succ_le_of_lt j.2)] at hmain
  exact hmain

/-- Counit of Madsen's primitive element: $\varepsilon(Q^{M_{k, j}}) = 0$. -/
@[simp, grind =] theorem counit_mayMadsenPrimitive (k : ℕ) (j : Fin k) :
    Coalgebra.counit (R := ZMod 2) (mayMadsenPrimitive k j) = 0 := by
  have h1 := congrArg (TensorProduct.lid (ZMod 2) DyerLashofAlgebra)
    (Coalgebra.rTensor_counit_comul (R := ZMod 2) (mayMadsenPrimitive k j))
  rw [comul_mayMadsenPrimitive, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    counit_mayGroupLike, map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h1
  have hsub : Coalgebra.counit (R := ZMod 2) (mayMadsenPrimitive k j) • mayGroupLike k = 0 := by
    have h2 := congrArg (· - mayMadsenPrimitive k j) h1
    rwa [add_sub_cancel_right, sub_self] at h2
  have heps := congrArg (Coalgebra.counit (R := ZMod 2)) hsub
  rwa [map_smul, counit_mayGroupLike, smul_eq_mul, mul_one, map_zero] at heps

/-- Every Madsen element `mayMadsenPrimitive k j` is $(G_k, G_k)$-skew-primitive in
$\mathcal{R}$. -/
theorem isSkewPrimitiveElem_mayMadsenPrimitive (k : ℕ) (j : Fin k) :
    Coalgebra.IsSkewPrimitiveElem (ZMod 2) (mayGroupLike k) (mayGroupLike k)
      (mayMadsenPrimitive k j) :=
  ⟨counit_mayMadsenPrimitive k j, (comul_mayMadsenPrimitive k j).trans (add_comm _ _)⟩

/-- For every $k \in \mathbb{N}$, Madsen's $k$ skew-primitive elements
$\{Q^{M_{k, j+1}} \mid j \in \mathrm{Fin}\,k\}$ are
$\mathbb{Z}/2\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_mayMadsenPrimitive (k : ℕ) :
    LinearIndependent (ZMod 2) (mayMadsenPrimitive k) := by
  have hinj : Function.Injective (madsenPrimitiveIndex k) := fun j₁ j₂ h ↦ by
    have hdeg := congrArg (fun I : AllowableBasisIndex ↦ multiIndexDegree I.1) h
    rw [multiIndexDegree_madsenPrimitiveIndex, multiIndexDegree_madsenPrimitiveIndex] at hdeg
    have hle₁ : 2 ^ (k - (j₁.1 + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hle₂ : 2 ^ (k - (j₂.1 + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (k - (j₁.1 + 1)) = 2 ^ (k - (j₂.1 + 1)) := by omega
    have hexp := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    exact Fin.ext (by omega)
  exact linearIndependent_mayWord_allowableBasisIndex.comp (madsenPrimitiveIndex k) hinj

/-- Every Madsen skew-primitive element `mayMadsenPrimitive k j` is nonzero in $\mathcal{R}$. -/
theorem mayMadsenPrimitive_ne_zero (k : ℕ) (j : Fin k) : mayMadsenPrimitive k j ≠ 0 :=
  (linearIndependent_mayMadsenPrimitive k).ne_zero j

end GroupLikeAndMadsenPrimitives
end AlgebraicTopology
