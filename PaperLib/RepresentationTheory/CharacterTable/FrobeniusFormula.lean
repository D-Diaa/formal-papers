module

public import TauCeti.RepresentationTheory.CharacterTable.ProductOne

/-!
# The General $r$-Tuple Frobenius Character Formula

Let $G$ be a finite group, $r \in \mathbb{N}$, and $C_0, \dots, C_{r-1} \in \mathrm{Cl}(G)$ a
tuple of conjugacy classes of $G$. For any $g \in G$, the set of **product-$g$ tuples**
(`TauCeti.productEqTuples`) consists of all $r$-tuples $(x_0, \dots, x_{r-1}) \in G^r$ with
$x_i \in C_i$ for every $i$ and ordered product $x_0 x_1 \cdots x_{r-1} = g$; taking $g = 1$ gives
the **product-one tuples** (`TauCeti.productOneTuples`), generalizing `TauCeti.productOneTriples`
from $r = 3$ to arbitrary tuple length $r$.

Simultaneous conjugation shows that the cardinality of `TauCeti.productEqTuples C g` depends only on
the conjugacy class $K = [g] \in \mathrm{Cl}(G)$, defining the **class-tuple count**
$N(C_0, \dots, C_{r-1}; K)$ (`TauCeti.classTupleCount`). As $r$ grows via `Fin.snoc`, these counts
satisfy the class-algebra convolution recurrence
\[
  N(C_0, \dots, C_{r-1}, C'; K)
    = \sum_{D \in \mathrm{Cl}(G)} N(C_0, \dots, C_{r-1}; D) \, a_{D, C', K},
\]
where $a_{D, C', K}$ is the structure constant `TauCeti.structureConstant D C' K`. Over an
algebraically closed field $k$ with $|G| \cdot 1_k$ invertible, evaluating against each row of the
central character table $\Omega_{k, G}$ (`TauCeti.centralCharacterTable`) converts the recurrence
into the multiplicative identity
\[
  \sum_{K \in \mathrm{Cl}(G)} N(C_0, \dots, C_{r-1}; K) \, \omega_\chi(K)
    = \prod_{i=0}^{r-1} \omega_\chi(C_i).
\]
In characteristic zero, inverting this relation via second (column) orthogonality of the ordinary
character table $X_{k, G}$ (`TauCeti.characterTable`) yields the general $r$-tuple Frobenius
formulas:
\[
  N(C_0, \dots, C_{r-1}; K)
    = \frac{\prod_{i=0}^{r-1} |C_i|}{|G|}
      \sum_{\chi \in \mathrm{Irr}_k(G)}
        \chi(K^{-1}) \Bigl(\prod_{i=0}^{r-1} \chi(C_i)\Bigr) \chi(1)^{1 - r},
\]
and at $K = [1]$ (where $\chi([1]^{-1}) = \chi(1)$),
\[
  \bigl|\{(x_0, \dots, x_{r-1}) \in C_0 \times \cdots \times C_{r-1} \mid
    x_0 \cdots x_{r-1} = 1\}\bigr|
    = \frac{\prod_{i=0}^{r-1} |C_i|}{|G|}
      \sum_{\chi \in \mathrm{Irr}_k(G)}
        \Bigl(\prod_{i=0}^{r-1} \chi(C_i)\Bigr) \chi(1)^{2 - r},
\]
together with the natural-power division forms for $r \ge 1$ and $r \ge 2$, the $r = 2$ and $r = 3$
specializations bridging to `TauCeti.productOneTriples`, and concrete nonzero and vanishing
$4$-tuple witnesses on the symmetric group $S_3$.

## Main declarations

* `TauCeti.productEqTuples` and `TauCeti.productOneTuples`: the finite sets of $r$-tuples in
  prescribed conjugacy classes with prescribed ordered product $g$ (resp. $1$), with
  `TauCeti.productEqTuples_def`, `TauCeti.mem_productEqTuples`, `TauCeti.productOneTuples_def`, and
  `TauCeti.mem_productOneTuples`.
* `TauCeti.classTupleCount`: the class-invariant count of product-$g$ tuples for any $g \in K$,
  with `TauCeti.classTupleCount_mk`, `TauCeti.card_productEqTuples_eq_classTupleCount`, and
  `TauCeti.card_productOneTuples_eq_classTupleCount`.
* `TauCeti.classTupleCount_zero`, `TauCeti.classTupleCount_one`, `TauCeti.classTupleCount_two`,
  `TauCeti.classTupleCount_snoc`, `TauCeti.card_productOneTuples_two`,
  `TauCeti.card_productOneTuples_snoc`, `TauCeti.card_productOneTuples_three`, and
  `TauCeti.card_productOneTuples_three_rev`: small-length evaluations, the `Fin.snoc` recurrence,
  and the $r = 3$ bridge to `TauCeti.productOneTriples`.
* `TauCeti.sum_classTupleCount_mul_centralCharacterTable`: central character evaluation of the
  class-tuple counts.
* `TauCeti.classTupleCount_eq_sum_characterTable`,
  `TauCeti.classTupleCount_eq_sum_characterTable_of_one_le`,
  `TauCeti.card_productOneTuples_eq_sum_characterTable_zpow`, and
  `TauCeti.card_productOneTuples_eq_sum_characterTable`: the general $r$-tuple Frobenius character
  formulas.
* `TauCeti.card_productOneTuples_perm_three_swap_four` and
  `TauCeti.card_productOneTuples_perm_three_swap_three_one`: concrete nonzero ($27$) and vanishing
  ($0$) $4$-tuple witnesses on $S_3$.
-/

public section

namespace TauCeti

universe u v

/-! ### Product-$g$ tuples, class-tuple counts, and recurrences -/

section Helpers

variable {G : Type v} [Group G]

/-- Simultaneous conjugation of an $r$-tuple conjugates its ordered product. -/
private lemma prod_ofFn_conj {r : ℕ} (s : G) (t : Fin r → G) :
    (List.ofFn fun i ↦ s * t i * s⁻¹).prod = s * (List.ofFn t).prod * s⁻¹ := by
  have hmap : (List.ofFn fun i ↦ s * t i * s⁻¹) = (List.ofFn t).map (MulAut.conj s) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, ← map_list_prod (MulAut.conj s) (List.ofFn t), MulAut.conj_apply]

/-- The ordered product of a `Fin.snoc` tuple factors as the product of the initial entries times
the final entry. -/
private lemma prod_ofFn_snoc {r : ℕ} (t : Fin r → G) (y : G) :
    (List.ofFn (Fin.snoc t y)).prod = (List.ofFn t).prod * y := by
  rw [List.ofFn_succ', Fin.snoc_last, List.prod_concat]
  simp [Fin.snoc_castSucc]

end Helpers

section Count

variable {G : Type v} [Group G] [Fintype G] [DecidableEq G]

/-- The finite set of $r$-tuples $t : \mathrm{Fin}\, r \to G$ whose entries lie in the prescribed
conjugacy classes $C_i$ and whose ordered product $t(0) t(1) \cdots t(r - 1)$ equals $g$. -/
def productEqTuples {r : ℕ} (C : Fin r → ConjClasses G) (g : G) : Finset (Fin r → G) :=
  {t ∈ (Finset.univ : Finset (Fin r → G)) |
    (∀ i, ConjClasses.mk (t i) = C i) ∧ (List.ofFn t).prod = g}

/-- Defining formula for `TauCeti.productEqTuples`. -/
theorem productEqTuples_def {r : ℕ} (C : Fin r → ConjClasses G) (g : G) :
    productEqTuples C g =
      {t ∈ (Finset.univ : Finset (Fin r → G)) |
        (∀ i, ConjClasses.mk (t i) = C i) ∧ (List.ofFn t).prod = g} :=
  (rfl)

/-- Membership criterion for `TauCeti.productEqTuples`. -/
@[simp, grind =]
theorem mem_productEqTuples {r : ℕ} {C : Fin r → ConjClasses G} {g : G} {t : Fin r → G} :
    t ∈ productEqTuples C g ↔ (∀ i, ConjClasses.mk (t i) = C i) ∧ (List.ofFn t).prod = g := by
  simp [productEqTuples]

/-- The finite set of **product-one $r$-tuples** with entries in the conjugacy classes $C_i$, i.e.
tuples $t : \mathrm{Fin}\, r \to G$ satisfying $t(i) \in C_i$ and
$t(0) t(1) \cdots t(r - 1) = 1$. -/
def productOneTuples {r : ℕ} (C : Fin r → ConjClasses G) : Finset (Fin r → G) :=
  productEqTuples C 1

/-- Defining formula for `TauCeti.productOneTuples`. -/
theorem productOneTuples_def {r : ℕ} (C : Fin r → ConjClasses G) :
    productOneTuples C = productEqTuples C 1 :=
  (rfl)

/-- Membership criterion for `TauCeti.productOneTuples`. -/
@[simp, grind =]
theorem mem_productOneTuples {r : ℕ} {C : Fin r → ConjClasses G} {t : Fin r → G} :
    t ∈ productOneTuples C ↔ (∀ i, ConjClasses.mk (t i) = C i) ∧ (List.ofFn t).prod = 1 := by
  simp [productOneTuples]

/-- Conjugating a group element preserves the cardinality of `TauCeti.productEqTuples`. -/
private lemma card_productEqTuples_eq_of_isConj {r : ℕ} (C : Fin r → ConjClasses G) {g h : G}
    (hgh : IsConj g h) :
    (productEqTuples C g).card = (productEqTuples C h).card := by
  obtain ⟨s, hs⟩ := isConj_iff.mp hgh
  refine Finset.card_bij (fun t _ i ↦ s * t i * s⁻¹) ?_ ?_ ?_
  · intro t ht
    rw [mem_productEqTuples] at ht ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [← ht.1 i, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_iff.mpr ⟨s⁻¹, by simp [mul_assoc]⟩
    · rw [prod_ofFn_conj, ht.2, hs]
  · intro t₁ _ t₂ _ heq
    ext i
    have hi := congrFun heq i
    have h1 := congrArg (fun x ↦ s⁻¹ * x * s) hi
    simpa [mul_assoc] using h1
  · intro t ht
    rw [mem_productEqTuples] at ht
    refine ⟨fun i ↦ s⁻¹ * t i * s, ?_, ?_⟩
    · rw [mem_productEqTuples]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [← ht.1 i, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_iff.mpr ⟨s, by simp [mul_assoc]⟩
      · have hprod := prod_ofFn_conj s⁻¹ t
        simp only [inv_inv] at hprod
        rw [hprod, ht.2, ← hs]
        simp [mul_assoc]
    · ext i
      simp [mul_assoc]

/-- The **class-tuple count** $N(C_0, \dots, C_{r-1}; K)$: the number of $r$-tuples
$(x_0, \dots, x_{r-1}) \in C_0 \times \cdots \times C_{r-1}$ whose ordered product equals a fixed
representative $g \in K$. Simultaneous conjugation makes this count independent of the choice of
representative $g$. -/
def classTupleCount {r : ℕ} (C : Fin r → ConjClasses G) (K : ConjClasses G) : ℕ :=
  Quotient.liftOn K (fun g ↦ (productEqTuples C g).card)
    (fun _ _ h ↦ card_productEqTuples_eq_of_isConj C h)

/-- Evaluation of `TauCeti.classTupleCount` at the conjugacy class of `g`. -/
@[simp, grind =]
theorem classTupleCount_mk {r : ℕ} (C : Fin r → ConjClasses G) (g : G) :
    classTupleCount C (ConjClasses.mk g) = (productEqTuples C g).card :=
  (rfl)

/-- For any representative `g` of `K`, the cardinality of `TauCeti.productEqTuples C g` equals
`TauCeti.classTupleCount C K`. -/
theorem card_productEqTuples_eq_classTupleCount {r : ℕ} {C : Fin r → ConjClasses G} {g : G}
    {K : ConjClasses G} (hg : ConjClasses.mk g = K) :
    (productEqTuples C g).card = classTupleCount C K := by
  rw [← hg, classTupleCount_mk]

/-- The number of product-one tuples equals the class-tuple count at the identity class `1`. -/
theorem card_productOneTuples_eq_classTupleCount {r : ℕ} (C : Fin r → ConjClasses G) :
    (productOneTuples C).card = classTupleCount C 1 := by
  rw [productOneTuples_def, ConjClasses.one_eq_mk_one, classTupleCount_mk]

/-- Base case $r = 0$: the empty product equals $1$, so the class-tuple count is $1$ at the
identity class and $0$ elsewhere. -/
theorem classTupleCount_zero (C : Fin 0 → ConjClasses G) (K : ConjClasses G) :
    classTupleCount C K = if K = 1 then 1 else 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
  rw [classTupleCount_mk, ConjClasses.one_eq_mk_one]
  by_cases hg : ConjClasses.mk g = ConjClasses.mk 1
  · have hg1 : g = 1 := by
      simpa [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] using hg
    subst hg1
    rw [ite_eq_left rfl]
    have hset : productEqTuples C (1 : G) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro t
      simp
    rw [hset, Finset.card_univ, Fintype.card_unique]
  · rw [ite_eq_right hg]
    have hg1 : g ≠ 1 := fun h ↦ hg (by rw [h])
    have hset : productEqTuples C g = ∅ := by
      ext t
      simp [eq_comm, hg1]
    rw [hset, Finset.card_empty]

/-- Length $r = 1$: a $1$-tuple $(x)$ has product $x = g$ and class $C_0$ precisely when
$[g] = C_0$, in which case $x = g$ is unique. -/
theorem classTupleCount_one (C : Fin 1 → ConjClasses G) (K : ConjClasses G) :
    classTupleCount C K = if K = C 0 then 1 else 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
  rw [classTupleCount_mk]
  by_cases hg : ConjClasses.mk g = C 0
  · rw [ite_eq_left hg]
    have hset : productEqTuples C g = {fun _ : Fin 1 ↦ g} := by
      ext t
      simp only [mem_productEqTuples, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h0⟩
        ext i
        rw [Fin.eq_zero i, h0]
      · rintro rfl
        exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hg, rfl⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hg]
    have hset : productEqTuples C g = ∅ := by
      ext t
      simp only [mem_productEqTuples, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Finset.notMem_empty, iff_false, not_and]
      intro hcl h0
      exact hg (h0 ▸ hcl 0)
    rw [hset, Finset.card_empty]

/-- Length $r = 2$: the class-tuple count coincides with the class-algebra structure constant
`TauCeti.structureConstant`. -/
theorem classTupleCount_two (C : Fin 2 → ConjClasses G) (K : ConjClasses G) :
    classTupleCount C K = structureConstant (C 0) (C 1) K := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
  rw [classTupleCount_mk, structureConstant_mk_eq_card_filter]
  refine Finset.card_bij (fun t _ ↦ (t 0, t 1)) ?_ ?_ ?_
  · intro t ht
    rw [mem_productEqTuples] at ht
    have hprod : t 0 * t 1 = g := by
      simpa [List.ofFn_succ] using ht.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1 0, ht.1 1, hprod⟩
  · intro t₁ _ t₂ _ heq
    rw [Prod.mk.injEq] at heq
    ext i
    fin_cases i
    · exact heq.1
    · exact heq.2
  · rintro ⟨x, y⟩ hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, hx, hy, hxy⟩ := hq
    refine ⟨![x, y], ?_, rfl⟩
    rw [mem_productEqTuples]
    refine ⟨fun i ↦ ?_, by simpa [List.ofFn_succ] using hxy⟩
    fin_cases i
    · exact hx
    · exact hy

/-- **Recurrence for class-tuple counts under `Fin.snoc`**: appending a conjugacy class $C'$
convolves the length-$r$ class-tuple counts with the class-algebra structure constants. -/
theorem classTupleCount_snoc {r : ℕ} (C : Fin r → ConjClasses G) (C' : ConjClasses G)
    (K : ConjClasses G) :
    classTupleCount (Fin.snoc C C') K =
      ∑ D : ConjClasses G, classTupleCount C D * structureConstant D C' K := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
  rw [classTupleCount_mk]
  let f : (Fin (r + 1) → G) → ConjClasses G := fun t ↦ ConjClasses.mk (List.ofFn (Fin.init t)).prod
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  let pairs : Finset (G × G) :=
    {q ∈ (Finset.univ : Finset (G × G)) |
      ConjClasses.mk q.1 = D ∧ ConjClasses.mk q.2 = C' ∧ q.1 * q.2 = g}
  let pmap : (Fin (r + 1) → G) → G × G :=
    fun t ↦ ((List.ofFn (Fin.init t)).prod, t (Fin.last r))
  have hmem : ∀ t ∈ {t ∈ productEqTuples (Fin.snoc C C') g | f t = D}, pmap t ∈ pairs := by
    intro t ht
    rw [Finset.mem_filter, mem_productEqTuples] at ht
    obtain ⟨⟨hcl, hprod⟩, hD⟩ := ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, ?_, ?_⟩
    · simpa [Fin.snoc_last] using hcl (Fin.last r)
    · have hts : Fin.snoc (Fin.init t) (t (Fin.last r)) = t := Fin.snoc_init_self t
      have hprod' : (List.ofFn (Fin.init t)).prod * t (Fin.last r) = g := by
        rw [← prod_ofFn_snoc, hts, hprod]
      exact hprod'
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  have hfib : ∀ q ∈ pairs,
      {t ∈ {t ∈ productEqTuples (Fin.snoc C C') g | f t = D} | pmap t = q}.card =
        classTupleCount C D := by
    rintro ⟨x, y⟩ hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, hxD, hyC', hxy⟩ := hq
    rw [← card_productEqTuples_eq_classTupleCount hxD]
    refine Finset.card_bij (fun t _ ↦ Fin.init t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_filter, mem_productEqTuples] at ht
      obtain ⟨⟨⟨hcl, -⟩, -⟩, hpq⟩ := ht
      rw [Prod.mk.injEq] at hpq
      rw [mem_productEqTuples]
      refine ⟨fun i ↦ ?_, hpq.1⟩
      simpa [Fin.init, Fin.snoc_castSucc] using hcl i.castSucc
    · intro t₁ ht₁ t₂ ht₂ hinit
      rw [Finset.mem_filter] at ht₁ ht₂
      have hlast : t₁ (Fin.last r) = t₂ (Fin.last r) := by
        have h1 := congrArg Prod.snd ht₁.2
        have h2 := congrArg Prod.snd ht₂.2
        exact h1.trans h2.symm
      rw [← Fin.snoc_init_self t₁, ← Fin.snoc_init_self t₂, hinit, hlast]
    · intro t₀ ht₀
      rw [mem_productEqTuples] at ht₀
      refine ⟨Fin.snoc t₀ y, ?_, by simp⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_productEqTuples]
      refine ⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hyC'
        · simpa [Fin.snoc_castSucc] using ht₀.1 j
      · rw [prod_ofFn_snoc, ht₀.2, hxy]
      · simp [f, ht₀.2, hxD]
      · simp [pmap, Fin.snoc_last, ht₀.2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
    structureConstant_mk_eq_card_filter]

/-- Specialization to $r = 2$: the number of product-one pairs $(x, y) \in C_0 \times C_1$ is
$|C_0|$ if $C_1 = C_0^{-1}$ and $0$ otherwise. -/
theorem card_productOneTuples_two (C : Fin 2 → ConjClasses G) :
    (productOneTuples C).card = if C 1 = (C 0)⁻¹ then Nat.card (C 0).carrier else 0 := by
  classical
  by_cases hinv : C 1 = (C 0)⁻¹
  · rw [ite_eq_left hinv, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun t ht ↦ (⟨t 0, ConjClasses.mem_carrier_iff_mk_eq.mpr
        ((mem_productOneTuples.mp ht).1 0)⟩ : (C 0).carrier))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [mem_productOneTuples] at ht₁ ht₂
      have h0 : t₁ 0 = t₂ 0 := congrArg Subtype.val heq
      have hp1 : t₁ 0 * t₁ 1 = 1 := by simpa [List.ofFn_succ] using ht₁.2
      have hp2 : t₂ 0 * t₂ 1 = 1 := by simpa [List.ofFn_succ] using ht₂.2
      have h1 : t₁ 1 = t₂ 1 := by
        rw [eq_inv_of_mul_eq_one_right hp1, eq_inv_of_mul_eq_one_right hp2, h0]
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · rintro ⟨x, hx⟩ _
      have hx' : ConjClasses.mk x = C 0 := ConjClasses.mem_carrier_iff_mk_eq.mp hx
      refine ⟨![x, x⁻¹], ?_, ?_⟩
      · rw [mem_productOneTuples]
        refine ⟨fun i ↦ ?_, by simp [List.ofFn_succ]⟩
        fin_cases i
        · exact hx'
        · simp [← ConjClasses.inv_mk, hx', hinv]
      · exact Subtype.ext rfl
  · rw [ite_eq_right hinv]
    have hempty : productOneTuples C = ∅ := by
      ext t
      simp only [mem_productOneTuples, Finset.notMem_empty, iff_false, not_and]
      intro hcl hprod
      have hp : t 0 * t 1 = 1 := by simpa [List.ofFn_succ] using hprod
      have h1 : t 1 = (t 0)⁻¹ := eq_inv_of_mul_eq_one_right hp
      apply hinv
      rw [← hcl 1, h1, ← ConjClasses.inv_mk, hcl 0]
    rw [hempty, Finset.card_empty]

/-- Structure constant at the identity class `1`: $a_{D, C', [1]} = |D|$ if $C' = D^{-1}$ and $0$
otherwise. -/
private lemma structureConstant_one (D C' : ConjClasses G) :
    structureConstant D C' 1 = if C' = D⁻¹ then Nat.card D.carrier else 0 := by
  have h1 := card_productOneTuples_two ![D, C']
  rw [card_productOneTuples_eq_classTupleCount, classTupleCount_two] at h1
  simpa using h1

/-- **Product-one tuples fibre over their last entry**: generalizing
`TauCeti.card_productOneTriples` from $r = 3$ to arbitrary $r$, appending a conjugacy class $C'$
yields $|C'|$ times the class-tuple count at $C'^{-1}$. -/
theorem card_productOneTuples_snoc {r : ℕ} (C : Fin r → ConjClasses G) (C' : ConjClasses G) :
    (productOneTuples (Fin.snoc C C')).card = Nat.card C'.carrier * classTupleCount C C'⁻¹ := by
  rw [card_productOneTuples_eq_classTupleCount, classTupleCount_snoc]
  rw [Finset.sum_eq_single_of_mem C'⁻¹ (Finset.mem_univ _)]
  · rw [structureConstant_one, inv_inv, ite_eq_left rfl, ConjClasses.card_carrier_inv, mul_comm]
  · intro D _ hD
    rw [structureConstant_one, ite_eq_right (fun h ↦ hD (by rw [h, inv_inv])), mul_zero]

/-- Bridge to `TauCeti.productOneTriples` in standard class order: although `productOneTriples` uses
the reversed multiplication order $z y x = 1$, commutativity of the class algebra gives the exact
same cardinality as `productOneTuples ![C0, C1, Cinf]`. -/
theorem card_productOneTuples_three (C0 C1 Cinf : ConjClasses G) :
    (productOneTuples ![C0, C1, Cinf]).card = (productOneTriples C0 C1 Cinf).card := by
  have hsnoc : Fin.snoc ![C0, C1] Cinf = ![C0, C1, Cinf] := by
    ext i
    fin_cases i <;> rfl
  rw [← hsnoc, card_productOneTuples_snoc, classTupleCount_two, card_productOneTriples]
  simp [structureConstant_comm]

/-- Bridge to `TauCeti.productOneTriples` in reversed class order: reversing a triple $(x, y, z)$
with $z y x = 1$ gives a direct bijection onto `productOneTuples ![Cinf, C1, C0]`. -/
theorem card_productOneTuples_three_rev (C0 C1 Cinf : ConjClasses G) :
    (productOneTuples ![Cinf, C1, C0]).card = (productOneTriples C0 C1 Cinf).card := by
  refine Finset.card_bij (fun t _ ↦ (t 2, t 1, t 0)) ?_ ?_ ?_
  · intro t ht
    rw [mem_productOneTuples] at ht
    rw [mem_productOneTriples]
    have hprod : t 0 * t 1 * t 2 = 1 := by
      simpa [List.ofFn_succ, mul_assoc] using ht.2
    exact ⟨by simpa using ht.1 2, by simpa using ht.1 1, by simpa using ht.1 0, hprod⟩
  · intro t₁ _ t₂ _ heq
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    funext i
    fin_cases i
    · exact heq.2.2
    · exact heq.2.1
    · exact heq.1
  · rintro ⟨x, y, z⟩ hp
    rw [mem_productOneTriples] at hp
    refine ⟨![z, y, x], ?_, rfl⟩
    rw [mem_productOneTuples]
    refine ⟨fun i ↦ ?_, by simpa [List.ofFn_succ, mul_assoc] using hp.2.2.2⟩
    fin_cases i
    · exact hp.2.2.1
    · exact hp.2.1
    · exact hp.1

end Count

/-! ### Central character evaluation -/

section CentralEvaluation

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G] [DecidableEq G]
  [Invertible (Nat.card G : k)]

/-- **Central character evaluation of class-tuple counts**: contracting `TauCeti.classTupleCount`
against any row of the central character table `TauCeti.centralCharacterTable` yields the product
of the central character values on the input classes. -/
theorem sum_classTupleCount_mul_centralCharacterTable {r : ℕ} (C : Fin r → ConjClasses G)
    (l : Fin (Nat.card (ConjClasses G))) :
    ∑ K : ConjClasses G, (classTupleCount C K : k) * centralCharacterTable k G l K =
      ∏ i : Fin r, centralCharacterTable k G l (C i) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero, Finset.sum_eq_single_of_mem (1 : ConjClasses G) (Finset.mem_univ _)]
    · rw [classTupleCount_zero, ite_eq_left rfl, Nat.cast_one, one_mul, ConjClasses.one_eq_mk_one,
        centralCharacterTable_mk_one]
    · intro K _ hK
      rw [classTupleCount_zero, ite_eq_right hK, Nat.cast_zero, zero_mul]
  | succ r ih =>
    have hsnoc : C = Fin.snoc (Fin.init C) (C (Fin.last r)) := (Fin.snoc_init_self C).symm
    conv_lhs => rw [hsnoc]
    simp_rw [classTupleCount_snoc, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ D : ConjClasses G,
        ∑ K : ConjClasses G,
            (classTupleCount (Fin.init C) D : k) * (structureConstant D (C (Fin.last r)) K : k) *
              centralCharacterTable k G l K =
          (classTupleCount (Fin.init C) D : k) * centralCharacterTable k G l D *
            centralCharacterTable k G l (C (Fin.last r)) := by
      intro D
      have heig :
          ∑ K : ConjClasses G,
              (structureConstant D (C (Fin.last r)) K : k) * centralCharacterTable k G l K =
            centralCharacterTable k G l D * centralCharacterTable k G l (C (Fin.last r)) :=
        (isClassEigenrow_iff _).mp (isClassEigenrow_centralCharacterTable l) D (C (Fin.last r))
      calc
        ∑ K : ConjClasses G,
            (classTupleCount (Fin.init C) D : k) * (structureConstant D (C (Fin.last r)) K : k) *
              centralCharacterTable k G l K
          = (classTupleCount (Fin.init C) D : k) *
              ∑ K : ConjClasses G,
                (structureConstant D (C (Fin.last r)) K : k) *
                  centralCharacterTable k G l K := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ ↦ mul_assoc _ _ _
        _ = (classTupleCount (Fin.init C) D : k) *
              (centralCharacterTable k G l D *
                centralCharacterTable k G l (C (Fin.last r))) := by rw [heig]
        _ = (classTupleCount (Fin.init C) D : k) * centralCharacterTable k G l D *
              centralCharacterTable k G l (C (Fin.last r)) := (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun D _ ↦ hinner D, ← Finset.sum_mul, ih (Fin.init C),
      Fin.prod_univ_castSucc]
    rfl

end CentralEvaluation

/-! ### General $r$-tuple Frobenius character formulas -/

section Frobenius

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  [DecidableEq G] [Invertible (Nat.card G : k)]

/-- **General $r$-tuple Frobenius formula for class-tuple counts** (integer-exponent form valid for
all $r \in \mathbb{N}$):
\[
  N(C_0, \dots, C_{r-1}; K)
    = \frac{\prod_{i=0}^{r-1} |C_i|}{|G|}
      \sum_{\chi \in \mathrm{Irr}_k(G)}
        \chi(K^{-1}) \Bigl(\prod_{i=0}^{r-1} \chi(C_i)\Bigr) \chi(1)^{1 - r}.
\] -/
theorem classTupleCount_eq_sum_characterTable {r : ℕ} (C : Fin r → ConjClasses G)
    (K : ConjClasses G) :
    (classTupleCount C K : k) =
      (∏ i : Fin r, (Nat.card (C i).carrier : k)) / (Nat.card G : k) *
        ∑ l, characterTable k G l K⁻¹ * (∏ i : Fin r, characterTable k G l (C i)) *
          (characterDegree k l : k) ^ (1 - (r : ℤ)) := by
  have hdeg : ∀ l : Fin (Nat.card (ConjClasses G)), (characterDegree k l : k) ≠ 0 := fun l ↦
    Nat.cast_ne_zero.mpr (characterDegree_pos k l).ne'
  have hG : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
  set S : k := ∑ l : Fin (Nat.card (ConjClasses G)),
    (characterDegree k l : k) * characterTable k G l K⁻¹ *
      ∏ i : Fin r, centralCharacterTable k G l (C i) with hS
  have hS₁ : S = (∏ i : Fin r, (Nat.card (C i).carrier : k)) *
      ∑ l, characterTable k G l K⁻¹ * (∏ i : Fin r, characterTable k G l (C i)) *
        (characterDegree k l : k) ^ (1 - (r : ℤ)) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hd := hdeg l
    have hprod : ∏ i : Fin r, centralCharacterTable k G l (C i) =
        (∏ i : Fin r, (Nat.card (C i).carrier : k)) *
          (∏ i : Fin r, characterTable k G l (C i)) *
          ((characterDegree k l : k) ^ r)⁻¹ := by
      calc
        ∏ i : Fin r, centralCharacterTable k G l (C i)
          = ∏ i : Fin r,
              (Nat.card (C i).carrier : k) * characterTable k G l (C i) /
                (characterDegree k l : k) :=
            Finset.prod_congr rfl fun i _ ↦ centralCharacterTable_eq_div l hd (C i)
        _ = (∏ i : Fin r, (Nat.card (C i).carrier : k) * characterTable k G l (C i)) /
              ∏ _i : Fin r, (characterDegree k l : k) := by rw [Finset.prod_div_distrib]
        _ = (∏ i : Fin r, (Nat.card (C i).carrier : k)) *
              (∏ i : Fin r, characterTable k G l (C i)) *
              ((characterDegree k l : k) ^ r)⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              div_eq_mul_inv]
    have hzpow : (characterDegree k l : k) * ((characterDegree k l : k) ^ r)⁻¹ =
        (characterDegree k l : k) ^ (1 - (r : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hd, zpow_one, zpow_neg, zpow_natCast]
    rw [hprod]
    calc
      (characterDegree k l : k) * characterTable k G l K⁻¹ *
          ((∏ i : Fin r, (Nat.card (C i).carrier : k)) *
            (∏ i : Fin r, characterTable k G l (C i)) *
            ((characterDegree k l : k) ^ r)⁻¹)
        = (∏ i : Fin r, (Nat.card (C i).carrier : k)) *
            (characterTable k G l K⁻¹ * (∏ i : Fin r, characterTable k G l (C i)) *
              ((characterDegree k l : k) * ((characterDegree k l : k) ^ r)⁻¹)) := by ring
      _ = (∏ i : Fin r, (Nat.card (C i).carrier : k)) *
            (characterTable k G l K⁻¹ * (∏ i : Fin r, characterTable k G l (C i)) *
              (characterDegree k l : k) ^ (1 - (r : ℤ))) := by rw [hzpow]
  have hS₂ : S = (Nat.card G : k) * (classTupleCount C K : k) := by
    have hterm : ∀ l : Fin (Nat.card (ConjClasses G)),
        (characterDegree k l : k) * characterTable k G l K⁻¹ *
            (∏ i : Fin r, centralCharacterTable k G l (C i)) =
          ∑ D : ConjClasses G, (classTupleCount C D : k) * (Nat.card D.carrier : k) *
            (characterTable k G l D * characterTable k G l K⁻¹) := by
      intro l
      rw [← sum_classTupleCount_mul_centralCharacterTable (k := k) C l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      have hconv := centralCharacterTable_mul_characterDegree (k := k) l D
      calc
        (characterDegree k l : k) * characterTable k G l K⁻¹ *
            ((classTupleCount C D : k) * centralCharacterTable k G l D)
          = (classTupleCount C D : k) *
              (centralCharacterTable k G l D * (characterDegree k l : k)) *
              characterTable k G l K⁻¹ := by ring
        _ = (classTupleCount C D : k) *
              ((Nat.card D.carrier : k) * characterTable k G l D) *
              characterTable k G l K⁻¹ := by rw [hconv]
        _ = (classTupleCount C D : k) * (Nat.card D.carrier : k) *
              (characterTable k G l D * characterTable k G l K⁻¹) := by ring
    have hswap : S = ∑ D : ConjClasses G, (classTupleCount C D : k) *
        ((Nat.card D.carrier : k) *
          ∑ l, characterTable k G l D * characterTable k G l K⁻¹) := by
      rw [hS, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
    rw [hswap, Finset.sum_eq_single_of_mem K (Finset.mem_univ _)
      (fun D _ hD ↦ by
        rw [sum_characterTable_mul_characterTable_inv_of_ne hD, mul_zero, mul_zero]),
      card_carrier_mul_sum_characterTable_mul_characterTable_inv, mul_comm]
  rw [div_mul_eq_mul_div, eq_div_iff hG, ← hS₁, hS₂, mul_comm]

/-- **General $r$-tuple Frobenius formula for class-tuple counts** (natural-power division form
for $r \ge 1$). -/
theorem classTupleCount_eq_sum_characterTable_of_one_le {r : ℕ} (hr : 1 ≤ r)
    (C : Fin r → ConjClasses G) (K : ConjClasses G) :
    (classTupleCount C K : k) =
      (∏ i : Fin r, (Nat.card (C i).carrier : k)) / (Nat.card G : k) *
        ∑ l, characterTable k G l K⁻¹ * (∏ i : Fin r, characterTable k G l (C i)) /
          (characterDegree k l : k) ^ (r - 1) := by
  rw [classTupleCount_eq_sum_characterTable (k := k) C K]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp : (1 : ℤ) - (r : ℤ) = -((r - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **General $r$-tuple Frobenius formula for product-one tuples** (integer-exponent form valid for
all $r \in \mathbb{N}$):
\[
  |\mathrm{productOneTuples}(C)|
    = \frac{\prod_{i=0}^{r-1} |C_i|}{|G|}
      \sum_{\chi \in \mathrm{Irr}_k(G)}
        \Bigl(\prod_{i=0}^{r-1} \chi(C_i)\Bigr) \chi(1)^{2 - r}.
\] -/
theorem card_productOneTuples_eq_sum_characterTable_zpow {r : ℕ} (C : Fin r → ConjClasses G) :
    ((productOneTuples C).card : k) =
      (∏ i : Fin r, (Nat.card (C i).carrier : k)) / (Nat.card G : k) *
        ∑ l, (∏ i : Fin r, characterTable k G l (C i)) *
          (characterDegree k l : k) ^ (2 - (r : ℤ)) := by
  rw [card_productOneTuples_eq_classTupleCount, classTupleCount_eq_sum_characterTable (k := k) C 1]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd : (characterDegree k l : k) ≠ 0 := Nat.cast_ne_zero.mpr (characterDegree_pos k l).ne'
  have h1 : characterTable k G l (1 : ConjClasses G)⁻¹ = (characterDegree k l : k) := by
    rw [ConjClasses.one_eq_mk_one, ConjClasses.inv_mk, _root_.inv_one, characterTable_one]
  rw [h1]
  calc
    (characterDegree k l : k) * (∏ i : Fin r, characterTable k G l (C i)) *
        (characterDegree k l : k) ^ (1 - (r : ℤ))
      = (∏ i : Fin r, characterTable k G l (C i)) *
          ((characterDegree k l : k) ^ (1 : ℤ) *
            (characterDegree k l : k) ^ (1 - (r : ℤ))) := by
        rw [zpow_one]
        ring
    _ = (∏ i : Fin r, characterTable k G l (C i)) *
          (characterDegree k l : k) ^ (2 - (r : ℤ)) := by
        rw [← zpow_add₀ hd]
        congr 2
        omega

/-- **General $r$-tuple Frobenius formula for product-one tuples** (classical division form for
$r \ge 2$):
\[
  |\mathrm{productOneTuples}(C)|
    = \frac{\prod_{i=0}^{r-1} |C_i|}{|G|}
      \sum_{\chi \in \mathrm{Irr}_k(G)}
        \frac{\prod_{i=0}^{r-1} \chi(C_i)}{\chi(1)^{r - 2}}.
\] -/
theorem card_productOneTuples_eq_sum_characterTable {r : ℕ} (hr : 2 ≤ r)
    (C : Fin r → ConjClasses G) :
    ((productOneTuples C).card : k) =
      (∏ i : Fin r, (Nat.card (C i).carrier : k)) / (Nat.card G : k) *
        ∑ l, (∏ i : Fin r, characterTable k G l (C i)) /
          (characterDegree k l : k) ^ (r - 2) := by
  rw [card_productOneTuples_eq_sum_characterTable_zpow (k := k) C]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp : (2 : ℤ) - (r : ℤ) = -((r - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]

end Frobenius

/-! ### Concrete $4$-tuple witnesses on $S_3$ -/

section Witnesses

/-- In $S_3$, a permutation belongs to the transposition conjugacy class of `(0 1)` if and only if
it is an odd permutation. -/
private lemma mk_eq_mk_swap_zero_one_iff (σ : Equiv.Perm (Fin 3)) :
    ConjClasses.mk σ = ConjClasses.mk (Equiv.swap (0 : Fin 3) 1) ↔ Equiv.Perm.sign σ = -1 := by
  rw [ConjClasses.mk_eq_mk_iff_isConj]
  revert σ
  decide

/-- Positive $4$-tuple witness on $S_3$: there are exactly $27$ quadruples of transpositions in
$S_3$ whose product is the identity (matching $(3^4 / 6) (1^4/1^2 + (-1)^4/1^2 + 0^4/2^2) = 27$). -/
theorem card_productOneTuples_perm_three_swap_four :
    (productOneTuples (fun _ : Fin 4 ↦ ConjClasses.mk (Equiv.swap (0 : Fin 3) 1))).card = 27 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let S : Finset (Equiv.Perm (Fin 3)) :=
    Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = -1
  have hS : S.card = 3 := by decide
  have hbij : (productOneTuples (fun _ : Fin 4 ↦ ConjClasses.mk τ)).card =
      (S ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_bij (fun t _ ↦ (t 0, (t 1, t 2))) ?_ ?_ ?_
    · intro t ht
      rw [mem_productOneTuples] at ht
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mk_eq_mk_swap_zero_one_iff (t 0)).mp (ht.1 0)⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mk_eq_mk_swap_zero_one_iff (t 1)).mp (ht.1 1)⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mk_eq_mk_swap_zero_one_iff (t 2)).mp (ht.1 2)⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Prod.mk.injEq, Prod.mk.injEq] at heq
      obtain ⟨h0, h1, h2⟩ := heq
      rw [mem_productOneTuples] at ht₁ ht₂
      have hp1 : t₁ 0 * t₁ 1 * t₁ 2 * t₁ 3 = 1 := by
        simpa [List.ofFn_succ, mul_assoc] using ht₁.2
      have hp2 : t₂ 0 * t₂ 1 * t₂ 2 * t₂ 3 = 1 := by
        simpa [List.ofFn_succ, mul_assoc] using ht₂.2
      have h3 : t₁ 3 = t₂ 3 := by
        rw [eq_inv_of_mul_eq_one_right hp1, eq_inv_of_mul_eq_one_right hp2, h0, h1, h2]
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · rintro ⟨a, b, c⟩ habc
      rw [Finset.mem_product, Finset.mem_product] at habc
      obtain ⟨ha, hb, hc⟩ := habc
      have hsa : Equiv.Perm.sign a = -1 := (Finset.mem_filter.mp ha).2
      have hsb : Equiv.Perm.sign b = -1 := (Finset.mem_filter.mp hb).2
      have hsc : Equiv.Perm.sign c = -1 := (Finset.mem_filter.mp hc).2
      refine ⟨![a, b, c, (a * b * c)⁻¹], ?_, rfl⟩
      rw [mem_productOneTuples]
      refine ⟨fun i ↦ ?_, by simp [List.ofFn_succ, mul_assoc]⟩
      fin_cases i
      · exact (mk_eq_mk_swap_zero_one_iff a).mpr hsa
      · exact (mk_eq_mk_swap_zero_one_iff b).mpr hsb
      · exact (mk_eq_mk_swap_zero_one_iff c).mpr hsc
      · refine (mk_eq_mk_swap_zero_one_iff (a * b * c)⁻¹).mpr ?_
        simp [map_inv, map_mul, hsa, hsb, hsc]
  rw [hbij, Finset.card_product, Finset.card_product, hS]

/-- Vanishing $4$-tuple witness on $S_3$: no quadruple consisting of three transpositions and the
identity has product $1$, since the product of three odd permutations and $1$ is odd. -/
theorem card_productOneTuples_perm_three_swap_three_one :
    (productOneTuples
      ![ConjClasses.mk (Equiv.swap (0 : Fin 3) 1),
        ConjClasses.mk (Equiv.swap (0 : Fin 3) 1),
        ConjClasses.mk (Equiv.swap (0 : Fin 3) 1),
        1]).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_productOneTuples] at ht
  have h0 : Equiv.Perm.sign (t 0) = -1 := (mk_eq_mk_swap_zero_one_iff (t 0)).mp (ht.1 0)
  have h1 : Equiv.Perm.sign (t 1) = -1 := (mk_eq_mk_swap_zero_one_iff (t 1)).mp (ht.1 1)
  have h2 : Equiv.Perm.sign (t 2) = -1 := (mk_eq_mk_swap_zero_one_iff (t 2)).mp (ht.1 2)
  have h3eq : t 3 = 1 := by
    have h3 := ht.1 3
    simpa [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] using h3
  have hprod : t 0 * t 1 * t 2 * t 3 = 1 := by
    simpa [List.ofFn_succ, mul_assoc] using ht.2
  have hs := congrArg Equiv.Perm.sign hprod
  simp [map_mul, h0, h1, h2, h3eq] at hs

end Witnesses

end TauCeti
