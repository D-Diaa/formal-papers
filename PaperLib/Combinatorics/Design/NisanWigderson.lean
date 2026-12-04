module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Nisan–Wigderson Designs, Polynomial-Graph Constructions, and Hybrid Restrictions

This module develops combinatorial `(k, r)`-Nisan–Wigderson designs over arbitrary index and ground
types, universal binomial packing bounds, univariate Reed–Solomon polynomial-graph designs over
commutative integral domains, explicit prime-power, Galois-field, and Bertrand prime-field designs,
canonical order-preserving multivariate block substitution (`nwPolyVec`, `nwEvalVec`, `nwSubst`),
and off-block variable specialization (`nwFixOffBlock`, `nwPatchAssign`, `nwInterIndices`) under
standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.IsNWDesign`: combinatorial `(k, r)`-Nisan–Wigderson design predicate.
- `PaperLib.Combinatorics.polyOfTuple`, `PaperLib.Combinatorics.polyGraphBlock`: univariate
  polynomial of a `Fin r → R` tuple and its graph block in `α × R`.
- `PaperLib.Combinatorics.nwDesignGaloisField`, `PaperLib.Combinatorics.nwDesignPrimePow`,
  `PaperLib.Combinatorics.nwDesignPowTwo`: explicit Galois-field and prime-power designs.
- `PaperLib.Combinatorics.nwPolyVec`, `PaperLib.Combinatorics.nwEvalVec`,
  `PaperLib.Combinatorics.nwSubst`: canonical multivariate block renaming and substitution.
- `PaperLib.Combinatorics.nwPatchAssign`, `PaperLib.Combinatorics.nwInterIndices`,
  `PaperLib.Combinatorics.nwFixOffBlock`: off-block specialization for hybrid arguments.

## Main results

- `PaperLib.Combinatorics.IsNWDesign.card_mul_choose_le_choose`: universal `r`-subset packing upper
  bound `Fintype.card ι * k.choose r ≤ (Fintype.card α).choose r`.
- `PaperLib.Combinatorics.isNWDesign_polyGraphBlock`: Reed–Solomon polynomial-graph design theorem.
- `PaperLib.Combinatorics.exists_isNWDesign_galoisField_of_le`,
  `PaperLib.Combinatorics.exists_isNWDesign_bertrand`,
  `PaperLib.Combinatorics.exists_isNWDesign_prime_pow`,
  `PaperLib.Combinatorics.exists_isNWDesign_pow_two`: explicit finite-field design constructions.
- `PaperLib.Combinatorics.eval_nwSubst`, `PaperLib.Combinatorics.totalDegree_nwSubst_le`: evaluation
  semantics and multiplicative total-degree bound for composite block substitution.
- `PaperLib.Combinatorics.nwFixOffBlock_nwPolyVec_self`,
  `PaperLib.Combinatorics.IsNWDesign.card_vars_nwFixOffBlock_nwPolyVec_lt`,
  `PaperLib.Combinatorics.degreeOf_nwFixOffBlock_nwPolyVec_lt_of_lt`: self-block recovery,
  `< r`-variable active support, and individual-degree preservation under off-block fixing.

## References

* N. Nisan, *Pseudorandom bits for constant depth circuits*, Combinatorica 11(1):63–70, 1991,
  `doi:10.1007/BF01375474`.
* N. Nisan, A. Wigderson, *Hardness vs randomness*, J. Comput. System Sci. 49(2):149–167, 1994,
  `doi:10.1016/S0022-0000(05)80043-1`.
* V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit lower
  bounds*, Comput. Complexity 13(1–2):1–46, 2004, `doi:10.1007/s00037-004-0182-6`.
-/

public section

open Function

namespace PaperLib.Combinatorics

/-! ### 1. Combinatorial Nisan–Wigderson designs and packing bounds -/

section NWDesign

variable {α β ι ι' : Type*}

/-- An indexed family `S : ι → Finset α` of finite subsets is a `(k, r)`-Nisan–Wigderson design if
every block `S i` has cardinality `k` and any two blocks at distinct indices intersect in strictly
fewer than `r` elements. -/
@[expose]
def IsNWDesign (S : ι → Finset α) (k r : ℕ) : Prop :=
  (∀ i, (S i).card = k) ∧ ∀ ⦃i j⦄, i ≠ j → (by classical exact (S i ∩ S j).card) < r

/-- Characterization of `IsNWDesign` using an explicit `[DecidableEq α]` instance. -/
@[grind =]
theorem isNWDesign_iff [DecidableEq α] {S : ι → Finset α} {k r : ℕ} :
    IsNWDesign S k r ↔ (∀ i, (S i).card = k) ∧ ∀ ⦃i j⦄, i ≠ j → (S i ∩ S j).card < r := by
  unfold IsNWDesign; congr!

/-- Every block of a `(k, r)`-Nisan–Wigderson design has cardinality `k`. -/
theorem IsNWDesign.card_eq {S : ι → Finset α} {k r : ℕ} (h : IsNWDesign S k r) (i : ι) :
    (S i).card = k := h.1 i

/-- Distinct blocks of a `(k, r)`-Nisan–Wigderson design intersect in fewer than `r` elements. -/
theorem IsNWDesign.card_inter_lt [DecidableEq α] {S : ι → Finset α} {k r : ℕ}
    (h : IsNWDesign S k r) {i j : ι} (hij : i ≠ j) :
    (S i ∩ S j).card < r := (isNWDesign_iff.mp h).2 hij

/-- Relaxing the pairwise intersection bound from `r` to `r' ≥ r` preserves `IsNWDesign`. -/
theorem IsNWDesign.mono_right {S : ι → Finset α} {k r r' : ℕ} (h : IsNWDesign S k r)
    (hr : r ≤ r') : IsNWDesign S k r' := by
  classical
  rw [isNWDesign_iff] at h ⊢
  exact ⟨h.1, fun i j hij ↦ (h.2 hij).trans_le hr⟩

/-- Any `(k, 0)`-Nisan–Wigderson design has at most one index. -/
theorem IsNWDesign.subsingleton_of_zero {S : ι → Finset α} {k : ℕ} (h : IsNWDesign S k 0) :
    Subsingleton ι := by
  classical
  refine ⟨fun i j ↦ by_contra fun hij ↦ ?_⟩
  exact Nat.not_lt_zero _ (h.card_inter_lt hij)

/-- Over a subsingleton index type, any family of `k`-element blocks is a `(k, r)`-design. -/
theorem isNWDesign_of_subsingleton [Subsingleton ι] {S : ι → Finset α} {k r : ℕ}
    (hcard : ∀ i, (S i).card = k) : IsNWDesign S k r :=
  ⟨hcard, fun _ _ hij ↦ False.elim (hij (Subsingleton.elim _ _))⟩

/-- The empty family `Fin 0 → Finset α` is vacuously a `(k, r)`-Nisan–Wigderson design. -/
@[simp]
theorem isNWDesign_fin_zero (S : Fin 0 → Finset α) (k r : ℕ) : IsNWDesign S k r :=
  isNWDesign_of_subsingleton fun i ↦ Fin.elim0 i

/-- When `r ≤ k`, the blocks of a `(k, r)`-Nisan–Wigderson design are pairwise distinct. -/
theorem IsNWDesign.injective {S : ι → Finset α} {k r : ℕ} (h : IsNWDesign S k r) (hrk : r ≤ k) :
    Injective S := by
  classical
  intro i j hEq
  by_contra hij
  have hinter : (S i ∩ S j).card = k := by rw [← hEq, Finset.inter_self, h.card_eq i]
  exact absurd (h.card_inter_lt hij) (by omega)

/-- Over a nonempty index type and finite ground type, the block size of a `(k, r)`-design is at
most the ground cardinality. -/
theorem IsNWDesign.le_card_univ [Fintype α] [Nonempty ι] {S : ι → Finset α} {k r : ℕ}
    (h : IsNWDesign S k r) : k ≤ Fintype.card α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← h.card_eq i]
  exact Finset.card_le_univ (S i)

/-- Precomposing a `(k, r)`-Nisan–Wigderson design with an injective index map preserves the
design property. -/
theorem IsNWDesign.comp_injective {S : ι → Finset α} {k r : ℕ} {f : ι' → ι} (hf : Injective f)
    (h : IsNWDesign S k r) : IsNWDesign (S ∘ f) k r := by
  classical
  rw [isNWDesign_iff] at h ⊢
  exact ⟨fun i ↦ h.1 (f i), fun i j hij ↦ h.2 (hf.ne hij)⟩

/-- Precomposing a `(k, r)`-Nisan–Wigderson design with an index embedding preserves the design
property. -/
theorem IsNWDesign.comp_embedding {S : ι → Finset α} {k r : ℕ} (f : ι' ↪ ι)
    (h : IsNWDesign S k r) : IsNWDesign (S ∘ f) k r :=
  h.comp_injective f.injective

/-- Reindexing along an equivalence `ι' ≃ ι` preserves `IsNWDesign` in both directions. -/
@[simp]
theorem isNWDesign_comp_equiv_iff {S : ι → Finset α} {k r : ℕ} (e : ι' ≃ ι) :
    IsNWDesign (S ∘ e) k r ↔ IsNWDesign S k r :=
  ⟨fun h ↦ by
    have h' := h.comp_injective e.symm.injective
    rwa [show (S ∘ e) ∘ e.symm = S by ext x; simp] at h',
    fun h ↦ h.comp_injective e.injective⟩

/-- Restricting a `Fin m'`-indexed `(k, r)`-design to its first `m ≤ m'` blocks via `Fin.castLE`
yields a `(k, r)`-design. -/
theorem IsNWDesign.comp_castLE {m m' k r : ℕ} {S : Fin m' → Finset α} (hm : m ≤ m')
    (h : IsNWDesign S k r) : IsNWDesign (fun i : Fin m ↦ S (Fin.castLE hm i)) k r :=
  h.comp_embedding (Fin.castLEEmb hm)

/-- Mapping every block along an embedding `e : α ↪ β` preserves `IsNWDesign` in both directions. -/
@[simp]
theorem isNWDesign_map_embedding_iff {S : ι → Finset α} {k r : ℕ} (e : α ↪ β) :
    IsNWDesign (fun i ↦ (S i).map e) k r ↔ IsNWDesign S k r := by
  classical
  simp only [isNWDesign_iff, Finset.card_map, ← Finset.map_inter]

/-- Pushing a `(k, r)`-Nisan–Wigderson design forward along `e : α ↪ β` yields a `(k, r)`-design. -/
theorem IsNWDesign.map_embedding {S : ι → Finset α} {k r : ℕ} (e : α ↪ β)
    (h : IsNWDesign S k r) : IsNWDesign (fun i ↦ (S i).map e) k r :=
  (isNWDesign_map_embedding_iff e).mpr h

/-- In a `(k, r)`-Nisan–Wigderson design, the families `(S i).powersetCard r` of `r`-element
subsets of distinct blocks are pairwise disjoint. -/
theorem IsNWDesign.pairwise_disjoint_powersetCard {S : ι → Finset α} {k r : ℕ}
    (h : IsNWDesign S k r) : Pairwise (Disjoint on fun i ↦ (S i).powersetCard r) := by
  classical
  intro i j hij
  rw [Function.onFun, Finset.disjoint_left]
  intro T hTi hTj
  rw [Finset.mem_powersetCard] at hTi hTj
  have hsub : T ⊆ S i ∩ S j := Finset.subset_inter hTi.1 hTj.1
  have hle : r ≤ (S i ∩ S j).card := hTi.2 ▸ Finset.card_le_card hsub
  exact absurd (h.card_inter_lt hij) (not_lt_of_ge hle)

/-- **Universal `r`-subset packing bound**: for any `(k, r)`-Nisan–Wigderson design
`S : ι → Finset α` over finite index and ground types,
`Fintype.card ι * k.choose r ≤ (Fintype.card α).choose r`. -/
theorem IsNWDesign.card_mul_choose_le_choose [Fintype α] [Fintype ι] {S : ι → Finset α} {k r : ℕ}
    (h : IsNWDesign S k r) : Fintype.card ι * k.choose r ≤ (Fintype.card α).choose r := by
  classical
  have hdisj :
      Set.PairwiseDisjoint ↑(Finset.univ : Finset ι) fun i ↦ (S i).powersetCard r :=
    fun i _ j _ hij ↦ h.pairwise_disjoint_powersetCard hij
  have hsub :
      (Finset.univ.biUnion fun i ↦ (S i).powersetCard r) ⊆
        (Finset.univ : Finset α).powersetCard r := by
    intro T hT
    rcases Finset.mem_biUnion.mp hT with ⟨i, -, hTi⟩
    rw [Finset.mem_powersetCard] at hTi ⊢
    exact ⟨Finset.subset_univ T, hTi.2⟩
  calc
    Fintype.card ι * k.choose r
      = ∑ i : ι, ((S i).powersetCard r).card := by
          simp [Finset.card_powersetCard, h.card_eq]
    _ = (Finset.univ.biUnion fun i ↦ (S i).powersetCard r).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset α).powersetCard r).card := Finset.card_le_card hsub
    _ = (Fintype.card α).choose r := by simp [Finset.card_powersetCard]

private def nwPairBlocksFin4 : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {1, 2}
  | 4 => {1, 3}
  | 5 => {2, 3}

private theorem isNWDesign_nwPairBlocksFin4 : IsNWDesign nwPairBlocksFin4 2 2 := by
  rw [isNWDesign_iff]; decide

private theorem not_isNWDesign_nwPairBlocksFin4_one : ¬ IsNWDesign nwPairBlocksFin4 2 1 := by
  rw [isNWDesign_iff]; decide

end NWDesign

/-! ### 2. Polynomial-graph (Reed–Solomon) designs and Galois-field constructions -/

section PolyTupleSemiring

variable {α R : Type*} [CommSemiring R]

/-- The univariate polynomial `∑ d : Fin r, C (coeff d) * X ^ (d : ℕ)` attached to a coefficient
tuple `coeff : Fin r → R`. -/
noncomputable def polyOfTuple {r : ℕ} (coeff : Fin r → R) : Polynomial R :=
  ∑ d : Fin r, Polynomial.C (coeff d) * Polynomial.X ^ (d : ℕ)

@[simp, grind =]
theorem coeff_polyOfTuple_val {r : ℕ} (coeff : Fin r → R) (d : Fin r) :
    (polyOfTuple coeff).coeff (d : ℕ) = coeff d := by
  simp [polyOfTuple, Fin.val_inj]

/-- Every coefficient of `polyOfTuple coeff` of degree `n ≥ r` vanishes. -/
theorem coeff_polyOfTuple_of_ge {r n : ℕ} {coeff : Fin r → R} (hn : r ≤ n) :
    (polyOfTuple coeff).coeff n = 0 := by
  unfold polyOfTuple
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The coefficient-tuple polynomial map `polyOfTuple` is injective. -/
theorem polyOfTuple_injective (r : ℕ) :
    Injective (polyOfTuple : (Fin r → R) → Polynomial R) := by
  intro coeff₁ coeff₂ hEq
  ext d
  simpa using congrArg (fun p ↦ p.coeff (d : ℕ)) hEq

@[simp, grind =]
theorem polyOfTuple_inj {r : ℕ} {coeff₁ coeff₂ : Fin r → R} :
    polyOfTuple coeff₁ = polyOfTuple coeff₂ ↔ coeff₁ = coeff₂ :=
  (polyOfTuple_injective r).eq_iff

/-- Distinct coefficient tuples determine distinct univariate polynomials. -/
theorem polyOfTuple_ne_of_ne {r : ℕ} {coeff₁ coeff₂ : Fin r → R} (h : coeff₁ ≠ coeff₂) :
    polyOfTuple coeff₁ ≠ polyOfTuple coeff₂ :=
  (polyOfTuple_injective r).ne h

/-- The polynomial-graph block `{(a, (polyOfTuple coeff).eval (emb a)) | a : α} ⊆ α × R` attached
to an evaluation domain embedding `emb : α ↪ R` and a coefficient tuple `coeff : Fin r → R`. -/
noncomputable def polyGraphBlock [Fintype α] (emb : α ↪ R) {r : ℕ} (coeff : Fin r → R) :
    Finset (α × R) :=
  Finset.univ.map ⟨fun a ↦ (a, (polyOfTuple coeff).eval (emb a)), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[simp, grind =]
theorem card_polyGraphBlock [Fintype α] (emb : α ↪ R) {r : ℕ} (coeff : Fin r → R) :
    (polyGraphBlock emb coeff).card = Fintype.card α := by simp [polyGraphBlock]

@[simp, grind =]
theorem mem_polyGraphBlock [Fintype α] {emb : α ↪ R} {r : ℕ} {coeff : Fin r → R} {x : α × R} :
    x ∈ polyGraphBlock emb coeff ↔ (polyOfTuple coeff).eval (emb x.1) = x.2 := by
  rcases x with ⟨a, y⟩
  unfold polyGraphBlock
  rw [Finset.mem_map]
  exact ⟨fun ⟨a', _, h⟩ ↦ by cases h; rfl, fun h ↦ ⟨a, Finset.mem_univ a, Prod.ext rfl h⟩⟩

end PolyTupleSemiring

section PolyTupleRing

variable {R : Type*} [CommRing R]

/-- For distinct coefficient tuples, the difference `polyOfTuple coeff₁ - polyOfTuple coeff₂` is
nonzero. -/
theorem sub_polyOfTuple_ne_zero {r : ℕ} {coeff₁ coeff₂ : Fin r → R} (h : coeff₁ ≠ coeff₂) :
    polyOfTuple coeff₁ - polyOfTuple coeff₂ ≠ 0 :=
  sub_ne_zero.mpr (polyOfTuple_ne_of_ne h)

/-- For distinct coefficient tuples `coeff₁ ≠ coeff₂`, the difference polynomial
`polyOfTuple coeff₁ - polyOfTuple coeff₂` has `natDegree` strictly less than `r`. -/
theorem natDegree_sub_polyOfTuple_lt {r : ℕ} {coeff₁ coeff₂ : Fin r → R} (h : coeff₁ ≠ coeff₂) :
    (polyOfTuple coeff₁ - polyOfTuple coeff₂).natDegree < r := by
  set p := polyOfTuple coeff₁ - polyOfTuple coeff₂
  have hp : p ≠ 0 := sub_polyOfTuple_ne_zero h
  by_contra! hge
  have hlead : p.coeff p.natDegree = 0 := by
    rw [Polynomial.coeff_sub, coeff_polyOfTuple_of_ge hge, coeff_polyOfTuple_of_ge hge, sub_self]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hlead

end PolyTupleRing

section PolyGraphDomain

variable {α R : Type*} [CommRing R] [IsDomain R]

/-- **Reed–Solomon polynomial-graph design theorem**: over any commutative integral domain `R`,
for any finite evaluation set `α` embedded via `emb : α ↪ R` and any `r : ℕ`, the family of
polynomial graphs `polyGraphBlock emb : (Fin r → R) → Finset (α × R)` is a
`(Fintype.card α, r)`-Nisan–Wigderson design. -/
theorem isNWDesign_polyGraphBlock [Fintype α] (emb : α ↪ R) (r : ℕ) :
    IsNWDesign (polyGraphBlock emb : (Fin r → R) → Finset (α × R)) (Fintype.card α) r := by
  classical
  rw [isNWDesign_iff]
  refine ⟨card_polyGraphBlock emb, fun coeff₁ coeff₂ hne ↦ ?_⟩
  set p : Polynomial R := polyOfTuple coeff₁ - polyOfTuple coeff₂
  have hp : p ≠ 0 := sub_polyOfTuple_ne_zero hne
  have hdeg : p.natDegree < r := natDegree_sub_polyOfTuple_lt hne
  set inter := polyGraphBlock emb coeff₁ ∩ polyGraphBlock emb coeff₂
  have hinj : Set.InjOn (fun x : α × R ↦ emb x.1) inter := by
    intro x₁ hx₁ x₂ hx₂ heq
    have ha : x₁.1 = x₂.1 := emb.injective heq
    have hy₁ : (polyOfTuple coeff₁).eval (emb x₁.1) = x₁.2 :=
      mem_polyGraphBlock.mp (Finset.mem_inter.mp hx₁).1
    have hy₂ : (polyOfTuple coeff₁).eval (emb x₂.1) = x₂.2 :=
      mem_polyGraphBlock.mp (Finset.mem_inter.mp hx₂).1
    exact Prod.ext ha (by rw [← hy₁, ← hy₂, ha])
  have hsub : inter.image (fun x : α × R ↦ emb x.1) ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rw [mem_polyGraphBlock] at hx₁ hx₂
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hx₁, hx₂, sub_self]
  calc
    inter.card
      = (inter.image fun x : α × R ↦ emb x.1).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ < r := hdeg

end PolyGraphDomain

section GaloisFieldDesigns

/-- Canonical `(k, r)`-Nisan–Wigderson design of `m` blocks inside `Fin (k * p ^ b)` constructed
via polynomial graphs over `GaloisField p b` whenever `b ≥ 1`, `k ≤ p ^ b`, and `m ≤ (p ^ b) ^ r`.
-/
noncomputable def nwDesignGaloisField {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b)
    {k : ℕ} (hk : k ≤ p ^ b) (r : ℕ) {m : ℕ} (hm : m ≤ (p ^ b) ^ r) :
    Fin m → Finset (Fin (k * p ^ b)) :=
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p b
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p b (by omega)]
  have hk_le : k ≤ Fintype.card F := hcardF ▸ hk
  let emb : Fin k ↪ F :=
    (Fin.castLEEmb hk_le).trans (Fintype.equivFin F).symm.toEmbedding
  have hcardU : Fintype.card (Fin k × F) = k * p ^ b := by
    rw [Fintype.card_prod, Fintype.card_fin, hcardF]
  let eU : Fin k × F ≃ Fin (k * p ^ b) := Fintype.equivFinOfCardEq hcardU
  have hcardIdx : Fintype.card (Fin r → F) = (p ^ b) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardF]
  let fIdx : Fin m ↪ (Fin r → F) :=
    (Fin.castLEEmb (hm.trans_eq hcardIdx.symm)).trans
      (Fintype.equivFin (Fin r → F)).symm.toEmbedding
  fun i ↦ (polyGraphBlock emb (fIdx i)).map eU.toEmbedding

/-- `nwDesignGaloisField` is a `(k, r)`-Nisan–Wigderson design on `Fin (k * p ^ b)`. -/
@[simp]
theorem isNWDesign_nwDesignGaloisField {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b)
    {k : ℕ} (hk : k ≤ p ^ b) (r : ℕ) {m : ℕ} (hm : m ≤ (p ^ b) ^ r) :
    IsNWDesign (nwDesignGaloisField hp hb hk r hm) k r := by
  dsimp only [nwDesignGaloisField]
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p b
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p b (by omega)]
  have hk_le : k ≤ Fintype.card F := hcardF ▸ hk
  have hbase := isNWDesign_polyGraphBlock
    ((Fin.castLEEmb hk_le).trans (Fintype.equivFin F).symm.toEmbedding) r
  rw [Fintype.card_fin] at hbase
  exact (hbase.map_embedding _).comp_embedding _

/-- **Galois-field Nisan–Wigderson design existence**: for any prime `p`, `b ≥ 1`, `k ≤ p ^ b`,
`r : ℕ`, `m ≤ (p ^ b) ^ r`, and `k * p ^ b ≤ ℓ`, there exists a `(k, r)`-Nisan–Wigderson design
`Fin m → Finset (Fin ℓ)`. -/
theorem exists_isNWDesign_galoisField_of_le {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b)
    {k r m ℓ : ℕ} (hk : k ≤ p ^ b) (hm : m ≤ (p ^ b) ^ r) (hℓ : k * p ^ b ≤ ℓ) :
    ∃ S : Fin m → Finset (Fin ℓ), IsNWDesign S k r :=
  ⟨fun i ↦ (nwDesignGaloisField hp hb hk r hm i).map (Fin.castLEEmb hℓ),
    (isNWDesign_nwDesignGaloisField hp hb hk r hm).map_embedding (Fin.castLEEmb hℓ)⟩

/-- **Bertrand prime-field Nisan–Wigderson design existence**: for any `q₀ ≥ 1`, `k ≤ q₀`, `r : ℕ`,
`m ≤ q₀ ^ r`, and `2 * k * q₀ ≤ ℓ`, choosing a prime `p ∈ (q₀, 2 * q₀]` via Bertrand's postulate
yields a `(k, r)`-Nisan–Wigderson design `Fin m → Finset (Fin ℓ)`. -/
theorem exists_isNWDesign_bertrand {q₀ k r m ℓ : ℕ} (hq₀ : 1 ≤ q₀) (hk : k ≤ q₀)
    (hm : m ≤ q₀ ^ r) (hℓ : 2 * k * q₀ ≤ ℓ) :
    ∃ S : Fin m → Finset (Fin ℓ), IsNWDesign S k r := by
  obtain ⟨p, hp, hqlt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul q₀ (by omega)
  refine exists_isNWDesign_galoisField_of_le hp le_rfl (b := 1) ?_ ?_ ?_
  · simpa using hk.trans hqlt.le
  · simpa using hm.trans (Nat.pow_le_pow_left hqlt.le r)
  · calc
      k * p ^ 1 = k * p := by simp
      _ ≤ k * (2 * q₀) := Nat.mul_le_mul_left k hple
      _ = 2 * k * q₀ := by ring
      _ ≤ ℓ := hℓ

/-- Canonical `(p ^ a, r)`-Nisan–Wigderson design of `m` blocks inside `Fin ((p ^ a) ^ c)` for any
prime `p`, `a : ℕ`, `c ≥ 2`, `r : ℕ`, and `m ≤ (p ^ a) ^ ((c - 1) * r)`, constructed via polynomial
graphs over `GaloisField p (a * (c - 1))` when `a ≥ 1` and the singleton block when `a = 0`. -/
noncomputable def nwDesignPrimePow {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ)
    {m : ℕ} (hm : m ≤ (p ^ a) ^ ((c - 1) * r)) : Fin m → Finset (Fin ((p ^ a) ^ c)) :=
  if ha : a = 0 then
    fun _ ↦ Finset.univ
  else
    have hb : 1 ≤ a * (c - 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha) (by omega)
    have hk : p ^ a ≤ p ^ (a * (c - 1)) :=
      Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_right a (by omega))
    have hm' : m ≤ (p ^ (a * (c - 1))) ^ r := by
      calc
        m ≤ (p ^ a) ^ ((c - 1) * r) := hm
        _ = (p ^ (a * (c - 1))) ^ r := by rw [← pow_mul, ← pow_mul, mul_assoc]
    have hEq : p ^ a * p ^ (a * (c - 1)) = (p ^ a) ^ c := by
      rw [pow_mul p a (c - 1), ← pow_succ', show c - 1 + 1 = c by omega]
    fun i ↦ (nwDesignGaloisField hp hb hk r hm' i).map (finCongr hEq).toEmbedding

/-- `nwDesignPrimePow` is a `(p ^ a, r)`-Nisan–Wigderson design on `Fin ((p ^ a) ^ c)`. -/
@[simp]
theorem isNWDesign_nwDesignPrimePow {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ)
    {m : ℕ} (hm : m ≤ (p ^ a) ^ ((c - 1) * r)) :
    IsNWDesign (nwDesignPrimePow hp a hc r hm) (p ^ a) r := by
  unfold nwDesignPrimePow
  split_ifs with ha
  · subst ha
    have hm1 : m ≤ 1 := by simpa using hm
    have : Subsingleton (Fin m) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    exact isNWDesign_of_subsingleton fun _ ↦ by rw [Finset.card_univ, Fintype.card_fin]; simp
  · exact (isNWDesign_nwDesignGaloisField hp _ _ r _).map_embedding _

/-- **Prime-power Nisan–Wigderson design existence**: for any prime `p`, `a : ℕ`, `c ≥ 2`, `r : ℕ`,
and `m ≤ (p ^ a) ^ ((c - 1) * r)`, there exists a `(p ^ a, r)`-Nisan–Wigderson design of `m` blocks
in `Fin ((p ^ a) ^ c)`. -/
theorem exists_isNWDesign_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ)
    {m : ℕ} (hm : m ≤ (p ^ a) ^ ((c - 1) * r)) :
    ∃ S : Fin m → Finset (Fin ((p ^ a) ^ c)), IsNWDesign S (p ^ a) r :=
  ⟨nwDesignPrimePow hp a hc r hm, isNWDesign_nwDesignPrimePow hp a hc r hm⟩

/-- **Prime-power Nisan–Wigderson design existence in any ambient universe `ℓ ≥ (p ^ a) ^ c`**. -/
theorem exists_isNWDesign_prime_pow_of_le {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : 2 ≤ c)
    (r : ℕ) {m ℓ : ℕ} (hm : m ≤ (p ^ a) ^ ((c - 1) * r)) (hℓ : (p ^ a) ^ c ≤ ℓ) :
    ∃ S : Fin m → Finset (Fin ℓ), IsNWDesign S (p ^ a) r :=
  ⟨fun i ↦ (nwDesignPrimePow hp a hc r hm i).map (Fin.castLEEmb hℓ),
    (isNWDesign_nwDesignPrimePow hp a hc r hm).map_embedding (Fin.castLEEmb hℓ)⟩

/-- Canonical power-of-two `(2 ^ a, r)`-Nisan–Wigderson design of `m` blocks inside
`Fin ((2 ^ a) ^ c)` for `c ≥ 2` and `m ≤ (2 ^ a) ^ ((c - 1) * r)`. -/
noncomputable def nwDesignPowTwo (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ) {m : ℕ}
    (hm : m ≤ (2 ^ a) ^ ((c - 1) * r)) : Fin m → Finset (Fin ((2 ^ a) ^ c)) :=
  nwDesignPrimePow Nat.prime_two a hc r hm

/-- `nwDesignPowTwo` is a `(2 ^ a, r)`-Nisan–Wigderson design on `Fin ((2 ^ a) ^ c)`. -/
@[simp]
theorem isNWDesign_nwDesignPowTwo (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ) {m : ℕ}
    (hm : m ≤ (2 ^ a) ^ ((c - 1) * r)) :
    IsNWDesign (nwDesignPowTwo a hc r hm) (2 ^ a) r :=
  isNWDesign_nwDesignPrimePow Nat.prime_two a hc r hm

/-- **Power-of-two Nisan–Wigderson design existence**: for any `a : ℕ`, `c ≥ 2`, `r : ℕ`, and
`m ≤ (2 ^ a) ^ ((c - 1) * r)`, there exists a `(2 ^ a, r)`-Nisan–Wigderson design of `m` blocks in
`Fin ((2 ^ a) ^ c)`. -/
theorem exists_isNWDesign_pow_two (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ) {m : ℕ}
    (hm : m ≤ (2 ^ a) ^ ((c - 1) * r)) :
    ∃ S : Fin m → Finset (Fin ((2 ^ a) ^ c)), IsNWDesign S (2 ^ a) r :=
  ⟨nwDesignPowTwo a hc r hm, isNWDesign_nwDesignPowTwo a hc r hm⟩

/-- **Power-of-two Nisan–Wigderson design existence in any ambient universe `ℓ ≥ (2 ^ a) ^ c`**. -/
theorem exists_isNWDesign_pow_two_of_le (a : ℕ) {c : ℕ} (hc : 2 ≤ c) (r : ℕ) {m ℓ : ℕ}
    (hm : m ≤ (2 ^ a) ^ ((c - 1) * r)) (hℓ : (2 ^ a) ^ c ≤ ℓ) :
    ∃ S : Fin m → Finset (Fin ℓ), IsNWDesign S (2 ^ a) r :=
  exists_isNWDesign_prime_pow_of_le Nat.prime_two a hc r hm hℓ

end GaloisFieldDesigns

/-! ### 3. Multivariate block substitution, evaluation, and total degree -/

section NWSubstitution

variable {R : Type*} [CommSemiring R] {m ℓ k : ℕ}

/-- Vector of `m` multivariate polynomials in `Fin ℓ` variables obtained by renaming the `k`
variables of `Q : MvPolynomial (Fin k) R` into each block `S i` along its canonical strictly
order-preserving bijection `(S i).orderEmbOfFin (hS i)`. -/
@[expose]
noncomputable def nwPolyVec (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) : Fin m → MvPolynomial (Fin ℓ) R :=
  fun i ↦ MvPolynomial.rename ((S i).orderEmbOfFin (hS i)) Q

/-- Componentwise formula for `nwPolyVec` at block index `i`. -/
theorem nwPolyVec_apply (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (i : Fin m) :
    nwPolyVec S hS Q i = MvPolynomial.rename ((S i).orderEmbOfFin (hS i)) Q := by rfl

/-- Vector in `Fin m → R` obtained by evaluating `Q` on the `k`-tuple of coordinates of
`a : Fin ℓ → R` selected in increasing order by each block `S i`. -/
@[expose]
noncomputable def nwEvalVec (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (a : Fin ℓ → R) : Fin m → R :=
  fun i ↦ MvPolynomial.eval (fun j ↦ a ((S i).orderEmbOfFin (hS i) j)) Q

/-- Coordinatewise formula for `nwEvalVec` at block index `i`. -/
theorem nwEvalVec_apply (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (a : Fin ℓ → R) (i : Fin m) :
    nwEvalVec S hS Q a i = MvPolynomial.eval (fun j ↦ a ((S i).orderEmbOfFin (hS i) j)) Q := by rfl

/-- Nisan–Wigderson composite polynomial substitution `P(Q|_{S 0}, …, Q|_{S (m - 1)})` in `Fin ℓ`
variables obtained by substituting `nwPolyVec S hS Q` into `P : MvPolynomial (Fin m) R`. -/
@[expose]
noncomputable def nwSubst (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin ℓ) R :=
  MvPolynomial.aeval (nwPolyVec S hS Q) P

@[simp, grind =]
theorem nwSubst_X (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (i : Fin m) :
    nwSubst S hS Q (MvPolynomial.X i) = nwPolyVec S hS Q i :=
  MvPolynomial.aeval_X (nwPolyVec S hS Q) i

@[simp, grind =]
theorem nwSubst_C (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (r : R) :
    nwSubst S hS Q (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C (nwPolyVec S hS Q) r

@[simp, grind =]
theorem eval_nwPolyVec (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (a : Fin ℓ → R) (i : Fin m) :
    MvPolynomial.eval a (nwPolyVec S hS Q i) =
      MvPolynomial.eval (fun j ↦ a ((S i).orderEmbOfFin (hS i) j)) Q := by
  rw [nwPolyVec_apply, MvPolynomial.eval_rename]; rfl

/-- Evaluating the `i`-th block-renamed polynomial at `a` equals `nwEvalVec S hS Q a i`. -/
theorem eval_nwPolyVec_eq_nwEvalVec (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (a : Fin ℓ → R) (i : Fin m) :
    MvPolynomial.eval a (nwPolyVec S hS Q i) = nwEvalVec S hS Q a i :=
  eval_nwPolyVec S hS Q a i

/-- Evaluating the Nisan–Wigderson composite substitution `nwSubst S hS Q P` at `a : Fin ℓ → R`
equals evaluating `P` at the block evaluation vector `nwEvalVec S hS Q a`. -/
@[simp, grind =]
theorem eval_nwSubst (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (P : MvPolynomial (Fin m) R) (a : Fin ℓ → R) :
    MvPolynomial.eval a (nwSubst S hS Q P) = MvPolynomial.eval (nwEvalVec S hS Q a) P := by
  unfold nwSubst
  rw [MvPolynomial.aeval_eq_bind₁]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.bind₁_X_right, eval_nwPolyVec, MvPolynomial.eval_X,
        nwEvalVec_apply]

/-- Each block-renamed polynomial `nwPolyVec S hS Q i` has the exact same total degree as `Q`. -/
@[simp, grind =]
theorem totalDegree_nwPolyVec (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (i : Fin m) :
    (nwPolyVec S hS Q i).totalDegree = Q.totalDegree := by
  let e := (S i).orderEmbOfFin (hS i)
  apply le_antisymm (MvPolynomial.totalDegree_rename_le e Q)
  simp_rw [MvPolynomial.totalDegree]
  rw [MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_le fun s hs ↦ ?_
  have hsum : ((s.mapDomain e).sum fun _ n ↦ n) = (s.sum fun _ n ↦ n) :=
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [← hsum]
  exact Finset.le_sup (f := (fun t : Fin ℓ →₀ ℕ ↦ t.sum fun _ n ↦ n) ∘ Finsupp.mapDomain e) hs

/-- The total degree of the Nisan–Wigderson composite polynomial `nwSubst S hS Q P` is at most
`P.totalDegree * Q.totalDegree`. -/
theorem totalDegree_nwSubst_le (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (Q : MvPolynomial (Fin k) R) (P : MvPolynomial (Fin m) R) :
    (nwSubst S hS Q P).totalDegree ≤ P.totalDegree * Q.totalDegree := by
  unfold nwSubst
  rw [MvPolynomial.aeval_eq_bind₁]
  exact MvPolynomial.totalDegree_bind₁_le (fun i ↦ (totalDegree_nwPolyVec S hS Q i).le) P

end NWSubstitution

/-! ### 4. Off-block variable fixing and hybrid degree bounds -/

section NWPatchAndInter

variable {α : Type*} {m ℓ k : ℕ}

/-- Assignment in `Fin ℓ → α` patching an in-block assignment `x : Fin k → α` on `S t` with an
off-block assignment `c : Fin ℓ → α` outside `S t`. -/
def nwPatchAssign (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k) (t : Fin m)
    (c : Fin ℓ → α) (x : Fin k → α) : Fin ℓ → α :=
  fun u ↦ if hu : u ∈ S t then x (((S t).orderIsoOfFin (hS t)).symm ⟨u, hu⟩) else c u

@[simp, grind =]
theorem nwPatchAssign_orderEmbOfFin (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → α) (x : Fin k → α) (j : Fin k) :
    nwPatchAssign S hS t c x ((S t).orderEmbOfFin (hS t) j) = x j := by
  have hu : (S t).orderEmbOfFin (hS t) j ∈ S t := (S t).orderEmbOfFin_mem (hS t) j
  unfold nwPatchAssign
  simp only [hu, ↓reduceDIte]
  congr 1
  exact ((S t).orderIsoOfFin (hS t)).symm_apply_apply j

@[simp, grind =]
theorem nwPatchAssign_of_notMem (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → α) (x : Fin k → α) {u : Fin ℓ} (hu : u ∉ S t) :
    nwPatchAssign S hS t c x u = c u := by
  unfold nwPatchAssign
  simp only [hu, ↓reduceDIte]

/-- Subset of variable indices `j : Fin k` whose image `(S t).orderEmbOfFin (hS t) j` in block
`S t` also belongs to block `S i`. -/
def nwInterIndices (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k) (i t : Fin m) :
    Finset (Fin k) :=
  Finset.univ.filter fun j ↦ (S t).orderEmbOfFin (hS t) j ∈ S i

@[simp, grind =]
theorem mem_nwInterIndices {S : Fin m → Finset (Fin ℓ)} {hS : ∀ i, (S i).card = k}
    {i t : Fin m} {j : Fin k} :
    j ∈ nwInterIndices S hS i t ↔ (S t).orderEmbOfFin (hS t) j ∈ S i := by simp [nwInterIndices]

/-- The cardinality of `nwInterIndices S hS i t` equals `(S i ∩ S t).card`. -/
@[simp, grind =]
theorem card_nwInterIndices (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (i t : Fin m) :
    (nwInterIndices S hS i t).card = (S i ∩ S t).card := by
  let e := ((S t).orderEmbOfFin (hS t)).toEmbedding
  have hmap : (nwInterIndices S hS i t).map e = S i ∩ S t := by
    ext u
    simp only [Finset.mem_map, mem_nwInterIndices, Finset.mem_inter]
    refine ⟨fun ⟨j, hj, hju⟩ ↦ hju ▸ ⟨hj, (S t).orderEmbOfFin_mem (hS t) j⟩, fun ⟨hui, hut⟩ ↦ ?_⟩
    have hrange : u ∈ Set.range ((S t).orderEmbOfFin (hS t)) := by rwa [Finset.range_orderEmbOfFin]
    rcases hrange with ⟨j, rfl⟩
    exact ⟨j, hui, rfl⟩
  rw [← hmap, Finset.card_map]

/-- For a `(k, r)`-Nisan–Wigderson design and `i ≠ t`, `nwInterIndices S hS i t` has cardinality
strictly less than `r`. -/
theorem IsNWDesign.card_nwInterIndices_lt {S : Fin m → Finset (Fin ℓ)} {r : ℕ}
    (hNW : IsNWDesign S k r) (hS : ∀ i, (S i).card = k) {i t : Fin m} (hit : i ≠ t) :
    (nwInterIndices S hS i t).card < r := by
  rw [card_nwInterIndices]; exact hNW.card_inter_lt hit

end NWPatchAndInter

section NWHybridFix

variable {R : Type*} [CommSemiring R] {m ℓ k : ℕ}

/-- Specialization `R`-algebra homomorphism fixing every coordinate outside block `S t` to the
constant `c u` while mapping the `j`-th ordered coordinate of `S t` to `MvPolynomial.X j`. -/
noncomputable def nwFixOffBlock (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) : MvPolynomial (Fin ℓ) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval fun u ↦
    if hu : u ∈ S t then
      MvPolynomial.X (((S t).orderIsoOfFin (hS t)).symm ⟨u, hu⟩)
    else
      MvPolynomial.C (c u)

@[simp, grind =]
theorem nwFixOffBlock_X_orderEmbOfFin (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (j : Fin k) :
    nwFixOffBlock S hS t c (MvPolynomial.X ((S t).orderEmbOfFin (hS t) j)) = MvPolynomial.X j := by
  have hu : (S t).orderEmbOfFin (hS t) j ∈ S t := (S t).orderEmbOfFin_mem (hS t) j
  unfold nwFixOffBlock
  rw [MvPolynomial.aeval_X]
  simp only [hu, ↓reduceDIte]
  congr 1
  exact ((S t).orderIsoOfFin (hS t)).symm_apply_apply j

/-- Action of `nwFixOffBlock` on a variable `MvPolynomial.X u` belonging to block `S t`. -/
theorem nwFixOffBlock_X_of_mem (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) {u : Fin ℓ} (hu : u ∈ S t) :
    nwFixOffBlock S hS t c (MvPolynomial.X u) =
      MvPolynomial.X (((S t).orderIsoOfFin (hS t)).symm ⟨u, hu⟩) := by
  unfold nwFixOffBlock
  rw [MvPolynomial.aeval_X]
  simp only [hu, ↓reduceDIte]

@[simp, grind =]
theorem nwFixOffBlock_X_of_notMem (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) {u : Fin ℓ} (hu : u ∉ S t) :
    nwFixOffBlock S hS t c (MvPolynomial.X u) = MvPolynomial.C (c u) := by
  unfold nwFixOffBlock
  rw [MvPolynomial.aeval_X]
  simp only [hu, ↓reduceDIte]

/-- Evaluating `nwFixOffBlock S hS t c F` at `x : Fin k → R` coincides with evaluating `F` at the
patched assignment `nwPatchAssign S hS t c x`. -/
@[simp, grind =]
theorem eval_nwFixOffBlock (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (F : MvPolynomial (Fin ℓ) R) (x : Fin k → R) :
    MvPolynomial.eval x (nwFixOffBlock S hS t c F) =
      MvPolynomial.eval (nwPatchAssign S hS t c x) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | mul_X p u hp =>
      simp only [map_mul, hp, MvPolynomial.eval_X]
      congr 1
      by_cases hu : u ∈ S t
      · rw [nwFixOffBlock_X_of_mem S hS t c hu, MvPolynomial.eval_X]
        unfold nwPatchAssign
        simp only [hu, ↓reduceDIte]
      · rw [nwFixOffBlock_X_of_notMem S hS t c hu, MvPolynomial.eval_C,
          nwPatchAssign_of_notMem S hS t c x hu]

/-- **Self-block recovery**: specializing `nwPolyVec S hS Q t` via `nwFixOffBlock S hS t c`
recovers `Q` identically. -/
@[simp, grind =]
theorem nwFixOffBlock_nwPolyVec_self (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R) :
    nwFixOffBlock S hS t c (nwPolyVec S hS Q t) = Q := by
  have hcomp :
      (nwFixOffBlock S hS t c).comp (MvPolynomial.rename ((S t).orderEmbOfFin (hS t))) =
        AlgHom.id R (MvPolynomial (Fin k) R) := by
    ext j; simp
  exact DFunLike.congr_fun hcomp Q

/-- Evaluating the `i`-th coordinate of `nwEvalVec` on a patched assignment equals evaluating the
specialized `i`-th block polynomial at `x`. -/
theorem nwEvalVec_nwPatchAssign_eq (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R) (x : Fin k → R) (i : Fin m) :
    nwEvalVec S hS Q (nwPatchAssign S hS t c x) i =
      MvPolynomial.eval x (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)) := by
  rw [eval_nwFixOffBlock, eval_nwPolyVec_eq_nwEvalVec]

/-- On the target block `t`, `nwEvalVec` at the patched assignment evaluates `Q` at `x`. -/
theorem nwEvalVec_nwPatchAssign_self (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R) (x : Fin k → R) :
    nwEvalVec S hS Q (nwPatchAssign S hS t c x) t = MvPolynomial.eval x Q := by
  rw [nwEvalVec_nwPatchAssign_eq, nwFixOffBlock_nwPolyVec_self]

/-- Off-block specialization of `nwSubst S hS Q P` substitutes the specialized block polynomials
into the outer polynomial `P`. -/
theorem nwFixOffBlock_nwSubst (S : Fin m → Finset (Fin ℓ)) (hS : ∀ i, (S i).card = k)
    (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R) (P : MvPolynomial (Fin m) R) :
    nwFixOffBlock S hS t c (nwSubst S hS Q P) =
      MvPolynomial.aeval (fun i ↦ nwFixOffBlock S hS t c (nwPolyVec S hS Q i)) P := by
  unfold nwFixOffBlock nwSubst
  simp_rw [MvPolynomial.aeval_eq_bind₁]
  exact MvPolynomial.bind₁_bind₁ _ _ P

private lemma mem_vars_X_eq {σ : Type*} {x y : σ}
    (h : x ∈ (MvPolynomial.X y : MvPolynomial σ R).vars) : x = y := by
  classical
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset] at h
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (MvPolynomial.degrees_X' y) h)

/-- Every variable occurring in `nwFixOffBlock S hS t c (nwPolyVec S hS Q i)` belongs to the
intersection index set `nwInterIndices S hS i t`. -/
theorem vars_nwFixOffBlock_nwPolyVec_subset (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).vars ⊆ nwInterIndices S hS i t := by
  intro j hj
  unfold nwFixOffBlock at hj
  rw [nwPolyVec_apply, MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_bind₁] at hj
  rcases MvPolynomial.mem_vars_bind₁ _ Q hj with ⟨j', -, hj'⟩
  dsimp only [Function.comp_apply] at hj'
  set u := (S i).orderEmbOfFin (hS i) j'
  have hui : u ∈ S i := (S i).orderEmbOfFin_mem (hS i) j'
  by_cases hut : u ∈ S t
  · simp only [hut, ↓reduceDIte] at hj'
    have hjeq : j = ((S t).orderIsoOfFin (hS t)).symm ⟨u, hut⟩ := mem_vars_X_eq hj'
    rw [mem_nwInterIndices, hjeq]
    have happly :
        (S t).orderEmbOfFin (hS t) (((S t).orderIsoOfFin (hS t)).symm ⟨u, hut⟩) = u :=
      congrArg Subtype.val (((S t).orderIsoOfFin (hS t)).apply_symm_apply ⟨u, hut⟩)
    rwa [happly]
  · simp only [hut, ↓reduceDIte, MvPolynomial.vars_C] at hj'
    exact absurd hj' (Finset.notMem_empty j)

/-- `nwFixOffBlock S hS t c (nwPolyVec S hS Q i)` lies in the range of variable renaming from the
subtype `nwInterIndices S hS i t`. -/
theorem exists_rename_nwInterIndices_eq (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) :
    ∃ R₀ : MvPolynomial (nwInterIndices S hS i t) R,
      MvPolynomial.rename (↑) R₀ = nwFixOffBlock S hS t c (nwPolyVec S hS Q i) := by
  have hsub :
      ((nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).vars : Set (Fin k)) ⊆
        (nwInterIndices S hS i t : Set (Fin k)) := by
    exact_mod_cast vars_nwFixOffBlock_nwPolyVec_subset S hS t c Q i
  exact MvPolynomial.coe_vars_subset_iff.mp hsub

/-- For a `(k, r)`-Nisan–Wigderson design and `i ≠ t`, the specialized block polynomial
`nwFixOffBlock S hS t c (nwPolyVec S hS Q i)` depends on strictly fewer than `r` variables. -/
theorem IsNWDesign.card_vars_nwFixOffBlock_nwPolyVec_lt {S : Fin m → Finset (Fin ℓ)} {r : ℕ}
    (hNW : IsNWDesign S k r) (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R)
    (Q : MvPolynomial (Fin k) R) {i : Fin m} (hit : i ≠ t) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).vars.card < r :=
  (Finset.card_le_card (vars_nwFixOffBlock_nwPolyVec_subset S hS t c Q i)).trans_lt
    (hNW.card_nwInterIndices_lt hS hit)

private lemma totalDegree_X_le_one {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

/-- Off-block specialization does not increase the total degree of any block polynomial. -/
theorem totalDegree_nwFixOffBlock_nwPolyVec_le (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).totalDegree ≤ Q.totalDegree := by
  unfold nwFixOffBlock
  rw [nwPolyVec_apply, MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_bind₁]
  simpa using MvPolynomial.totalDegree_bind₁_le (D := 1) (fun j' ↦ by
    dsimp only [Function.comp_apply]
    split_ifs
    · exact totalDegree_X_le_one _
    · simp) Q

private lemma degreeOf_X_le_one {σ : Type*} (x y : σ) :
    (MvPolynomial.X y : MvPolynomial σ R).degreeOf x ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_def]
  exact (Multiset.count_le_of_le x (MvPolynomial.degrees_X' y)).trans
    (by by_cases h : x = y <;> simp [h])

/-- **Hybrid individual degree bound**: for every variable `j : Fin k`, the degree of
`nwFixOffBlock S hS t c (nwPolyVec S hS Q i)` in `X j` is at most the maximum individual degree of
`Q` across `Fin k`. -/
theorem degreeOf_nwFixOffBlock_nwPolyVec_le (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) (j : Fin k) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).degreeOf j ≤
      Finset.univ.sup fun j' : Fin k ↦ Q.degreeOf j' := by
  let g : Fin ℓ → MvPolynomial (Fin k) R := fun u ↦
    if hu : u ∈ S t then
      MvPolynomial.X (((S t).orderIsoOfFin (hS t)).symm ⟨u, hu⟩)
    else
      MvPolynomial.C (c u)
  let ei := (S i).orderEmbOfFin (hS i)
  let et := (S t).orderEmbOfFin (hS t)
  have hrew :
      nwFixOffBlock S hS t c (nwPolyVec S hS Q i) = MvPolynomial.bind₁ (g ∘ ei) Q := by
    unfold nwFixOffBlock
    rw [nwPolyVec_apply, MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_bind₁]
  rw [hrew]
  conv_lhs => rw [Q.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le j Q.support _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le j d.support _).trans ?_
  dsimp only [Function.comp_apply]
  have hterm_zero : ∀ j' : Fin k, ei j' ≠ et j → (g (ei j') ^ d j').degreeOf j = 0 := by
    intro j' hne
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pow_le j _ _).trans ?_)
    suffices h0 : (g (ei j')).degreeOf j = 0 by simp [h0]
    dsimp only [g]
    split_ifs with hut
    · refine MvPolynomial.degreeOf_X_of_ne fun hjeq ↦ hne ?_
      rw [hjeq]
      exact (congrArg Subtype.val (((S t).orderIsoOfFin (hS t)).apply_symm_apply ⟨ei j', hut⟩)).symm
    · exact MvPolynomial.degreeOf_C _ j
  by_cases hex : ∃ j' ∈ d.support, ei j' = et j
  · rcases hex with ⟨j'₀, hj'₀, heq₀⟩
    rw [Finset.sum_eq_single j'₀
      (fun j' _ hj'ne ↦ hterm_zero j' fun h ↦ hj'ne (ei.injective (h.trans heq₀.symm)))
      (fun habs ↦ False.elim (habs hj'₀))]
    calc
      (g (ei j'₀) ^ d j'₀).degreeOf j
        ≤ d j'₀ * (g (ei j'₀)).degreeOf j := MvPolynomial.degreeOf_pow_le j _ _
      _ ≤ d j'₀ * 1 := by
          refine Nat.mul_le_mul_left _ ?_
          dsimp only [g]
          split_ifs with hut
          · exact degreeOf_X_le_one j _
          · simp
      _ = d j'₀ := Nat.mul_one _
      _ ≤ Q.degreeOf j'₀ := MvPolynomial.le_degreeOf_of_mem_support j'₀ hd
      _ ≤ Finset.univ.sup fun j' : Fin k ↦ Q.degreeOf j' :=
          Finset.le_sup (f := fun j' : Fin k ↦ Q.degreeOf j') (Finset.mem_univ j'₀)
  · push Not at hex
    rw [Finset.sum_eq_zero fun j' hj' ↦ hterm_zero j' (hex j' hj')]
    exact Nat.zero_le _

/-- Uniform non-strict individual degree preservation under off-block specialization: if every
individual degree of `Q` is at most `d`, then so is every individual degree of
`nwFixOffBlock S hS t c (nwPolyVec S hS Q i)`. -/
theorem degreeOf_nwFixOffBlock_nwPolyVec_le_of_le (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) {d : ℕ} (hd : ∀ j' : Fin k, Q.degreeOf j' ≤ d) (j : Fin k) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).degreeOf j ≤ d :=
  (degreeOf_nwFixOffBlock_nwPolyVec_le S hS t c Q i j).trans (Finset.sup_le fun j' _ ↦ hd j')

/-- Uniform strict individual degree preservation under off-block specialization: if `0 < d` and
every individual degree of `Q` is strictly less than `d`, then so is every individual degree of
`nwFixOffBlock S hS t c (nwPolyVec S hS Q i)`. -/
theorem degreeOf_nwFixOffBlock_nwPolyVec_lt_of_lt (S : Fin m → Finset (Fin ℓ))
    (hS : ∀ i, (S i).card = k) (t : Fin m) (c : Fin ℓ → R) (Q : MvPolynomial (Fin k) R)
    (i : Fin m) {d : ℕ} (hd_pos : 0 < d) (hd : ∀ j' : Fin k, Q.degreeOf j' < d) (j : Fin k) :
    (nwFixOffBlock S hS t c (nwPolyVec S hS Q i)).degreeOf j < d :=
  (degreeOf_nwFixOffBlock_nwPolyVec_le S hS t c Q i j).trans_lt
    ((Finset.sup_lt_iff hd_pos).mpr fun j' _ ↦ hd j')

end NWHybridFix

end PaperLib.Combinatorics
