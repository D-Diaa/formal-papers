module

public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Type A Negative Roots, Inversion Sets, and Product Root Restrictions

This module develops Type A negative and inversion root sets together with their product and
tensor-product weight-restriction combinatorics for $G = \mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$
inside $\hat{G} = \mathrm{GL}_{n_1 n_2}$.

## Main declarations

* `Equiv.Perm.negRootA`, `Equiv.Perm.permActRoot`, `Equiv.Perm.inversionRootSet`,
  `Equiv.Perm.coxeterLength`, `Equiv.Perm.permLeftDual`: Type A negative roots, permutation root
  action, inversion root sets, Coxeter length, and left-multiplication reversal duality.
* `Equiv.Perm.prodNegRoots`, `Equiv.Perm.prodInversionRootSet`, `Equiv.Perm.prodCoxeterLength`,
  `Equiv.Perm.stdBasisDiff`, `Equiv.Perm.prodRootToWeight`, `Equiv.Perm.rootRestriction`: product
  roots for $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$, standard root weight differences, and
  tensor-product root restriction from $\mathrm{GL}_{n_1 n_2}$.
-/

@[expose] public section

namespace Equiv.Perm

section TypeARoots

/-- The finite set $\Phi_n^- = \{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n \mid j < i\}$
of standard negative roots of $\mathrm{GL}_n$. -/
def negRootA (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun r : Fin n × Fin n ↦ r.2 < r.1)

/-- Definitional unfolding of `Equiv.Perm.negRootA`. -/
theorem negRootA_def (n : ℕ) :
    negRootA n = Finset.univ.filter (fun r : Fin n × Fin n ↦ r.2 < r.1) :=
  rfl

/-- Membership characterization for `Equiv.Perm.negRootA`: `r ∈ negRootA n ↔ r.2 < r.1`. -/
@[simp, grind =]
theorem mem_negRootA {n : ℕ} {r : Fin n × Fin n} :
    r ∈ negRootA n ↔ r.2 < r.1 := by
  simp [negRootA_def]

/-- Diagonal action of a permutation $w \in \mathfrak{S}_n$ on an index pair
$r = (i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n$, sending $(i, j) \mapsto (w(i), w(j))$. -/
def permActRoot {n : ℕ} (w : Equiv.Perm (Fin n)) (r : Fin n × Fin n) : Fin n × Fin n :=
  (w r.1, w r.2)

/-- Definitional unfolding of `Equiv.Perm.permActRoot`. -/
theorem permActRoot_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permActRoot w = fun r ↦ (w r.1, w r.2) :=
  rfl

/-- Evaluation of `Equiv.Perm.permActRoot` on an explicit pair `(i, j)`. -/
@[simp, grind =]
theorem permActRoot_mk {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    permActRoot w (i, j) = (w i, w j) :=
  rfl

/-- First coordinate of `Equiv.Perm.permActRoot w r`. -/
@[simp, grind =]
theorem permActRoot_fst {n : ℕ} (w : Equiv.Perm (Fin n)) (r : Fin n × Fin n) :
    (permActRoot w r).1 = w r.1 :=
  rfl

/-- Second coordinate of `Equiv.Perm.permActRoot w r`. -/
@[simp, grind =]
theorem permActRoot_snd {n : ℕ} (w : Equiv.Perm (Fin n)) (r : Fin n × Fin n) :
    (permActRoot w r).2 = w r.2 :=
  rfl

/-- The identity permutation acts trivially under `Equiv.Perm.permActRoot`. -/
@[simp, grind =]
theorem permActRoot_one {n : ℕ} (r : Fin n × Fin n) :
    permActRoot (1 : Equiv.Perm (Fin n)) r = r := by
  cases r
  rfl

/-- Compatibility of `Equiv.Perm.permActRoot` with permutation multiplication. -/
@[simp, grind =]
theorem permActRoot_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) (r : Fin n × Fin n) :
    permActRoot (u * v) r = permActRoot u (permActRoot v r) := by
  cases r
  rfl

/-- For every permutation $w \in \mathfrak{S}_n$, the root-pair action `permActRoot w` is
injective. -/
theorem permActRoot_injective {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Function.Injective (permActRoot w) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  rw [permActRoot_mk, permActRoot_mk, Prod.mk.injEq] at h
  exact Prod.ext (w.injective h.1) (w.injective h.2)

/-- The finite set $\Phi(w) = \{(i, j) \mid j < i \text{ and } w(i) < w(j)\}$ of negative Type A
roots sent to positive roots by $w \in \mathfrak{S}_n$. -/
def inversionRootSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun r : Fin n × Fin n ↦ r.2 < r.1 ∧ w r.1 < w r.2)

/-- Definitional unfolding of `Equiv.Perm.inversionRootSet`. -/
theorem inversionRootSet_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversionRootSet w =
      Finset.univ.filter (fun r : Fin n × Fin n ↦ r.2 < r.1 ∧ w r.1 < w r.2) :=
  rfl

/-- Membership characterization for `Equiv.Perm.inversionRootSet`. -/
@[simp, grind =]
theorem mem_inversionRootSet {n : ℕ} {w : Equiv.Perm (Fin n)} {r : Fin n × Fin n} :
    r ∈ inversionRootSet w ↔ r.2 < r.1 ∧ w r.1 < w r.2 := by
  simp [inversionRootSet_def]

/-- Every inversion root in `inversionRootSet w` belongs to `negRootA n`. -/
theorem inversionRootSet_subset_negRoots {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversionRootSet w ⊆ negRootA n := fun _ hr ↦
  mem_negRootA.mpr (mem_inversionRootSet.mp hr).1

/-- The inversion root set of the identity permutation is empty. -/
@[simp, grind =]
theorem inversionRootSet_one {n : ℕ} :
    inversionRootSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_inversionRootSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false,
    not_and]
  exact fun hij hji ↦ lt_asymm hij hji

/-- The inversion root set of the simple transposition `Equiv.swap (0 : Fin 2) 1` in rank $2$ is the
singleton `{(1, 0)}`. -/
@[simp, grind =]
theorem inversionRootSet_swap_zero_one :
    inversionRootSet (Equiv.swap (0 : Fin 2) 1) = {(1, 0)} := by
  decide

/-- The Type A Coxeter length $\ell(w)$ of a permutation $w \in \mathfrak{S}_n$, defined via
`TauCeti.permCoxeterSystem`. -/
noncomputable def coxeterLength {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (TauCeti.permCoxeterSystem n).length w

/-- Definitional unfolding of `Equiv.Perm.coxeterLength`. -/
theorem coxeterLength_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLength w = (TauCeti.permCoxeterSystem n).length w :=
  rfl

/-- The identity permutation has Coxeter length `0`. -/
@[simp, grind =]
theorem coxeterLength_one {n : ℕ} :
    coxeterLength (1 : Equiv.Perm (Fin n)) = 0 :=
  (TauCeti.permCoxeterSystem n).length_one

/-- Taking the inverse permutation preserves `Equiv.Perm.coxeterLength`. -/
@[simp, grind =]
theorem coxeterLength_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLength w⁻¹ = coxeterLength w :=
  (TauCeti.permCoxeterSystem n).length_inv w

/-- A permutation has Coxeter length `0` if and only if it is the identity. -/
@[simp, grind =]
theorem coxeterLength_eq_zero_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    coxeterLength w = 0 ↔ w = 1 :=
  (TauCeti.permCoxeterSystem n).length_eq_zero_iff

/-- A permutation $w \in \mathfrak{S}_n$ of Coxeter length $0$ equals the identity permutation. -/
theorem eq_one_of_coxeterLength_eq_zero {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h : coxeterLength w = 0) : w = 1 :=
  coxeterLength_eq_zero_iff.mp h

/-- The cardinality of `inversionRootSet w⁻¹` equals the Type A Coxeter length `coxeterLength w`. -/
@[grind =]
theorem card_inversionRootSet_inv_eq_coxeterLength {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (inversionRootSet w⁻¹).card = coxeterLength w := by
  rw [coxeterLength_def, TauCeti.permCoxeterSystem_length_eq_card_inversion]
  refine Finset.card_bij (fun r _ ↦ (w.symm r.1, w.symm r.2))
    (fun ⟨a, b⟩ hr ↦ ?_) (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ ?_)
    (fun ⟨x, y⟩ hxy ↦ ⟨(w x, w y), ?_, ?_⟩)
  · rcases mem_inversionRootSet.mp hr with ⟨hba, hwab⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwab, by simpa using hba⟩
  · rw [Prod.mk.injEq] at h
    exact Prod.ext (w.symm.injective h.1) (w.symm.injective h.2)
  · rcases Finset.mem_filter.mp hxy with ⟨_, hxy_lt, hwyx⟩
    exact mem_inversionRootSet.mpr ⟨hwyx, by simpa using hxy_lt⟩
  · simp

/-- The cardinality of `inversionRootSet w` equals the Type A Coxeter length `coxeterLength w`. -/
@[simp, grind =]
theorem card_inversionRootSet_eq_coxeterLength {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (inversionRootSet w).card = coxeterLength w := by
  have h := card_inversionRootSet_inv_eq_coxeterLength w⁻¹
  rwa [inv_inv, coxeterLength_inv] at h

/-- Constructive decidability of `coxeterLength w = k` via finite inversion-root counting. -/
instance instDecidableEqCoxeterLength {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    Decidable (coxeterLength w = k) :=
  decidable_of_iff ((inversionRootSet w).card = k) (by rw [card_inversionRootSet_eq_coxeterLength])

/-- Left-multiplication longest-element dual $w^\vee = w_0 w$ of $w \in \mathfrak{S}_n$, where
$w_0 = \mathrm{Fin.revPerm}$ reverses `Fin n`. -/
def permLeftDual {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w

/-- Definitional unfolding of `Equiv.Perm.permLeftDual`. -/
theorem permLeftDual_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permLeftDual w = Fin.revPerm * w :=
  rfl

/-- Pointwise evaluation of `Equiv.Perm.permLeftDual`. -/
@[simp, grind =]
theorem permLeftDual_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    permLeftDual w i = Fin.revPerm (w i) :=
  rfl

/-- The left dual of the longest element `Fin.revPerm` is the identity permutation. -/
@[simp, grind =]
theorem permLeftDual_revPerm {n : ℕ} :
    permLeftDual (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  ext i
  simp

/-- `Equiv.Perm.permLeftDual` is an involution. -/
@[simp, grind =]
theorem permLeftDual_permLeftDual {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permLeftDual (permLeftDual w) = w := by
  ext i
  simp

/-- The left dual of `w` is the identity if and only if `w = Fin.revPerm`. -/
@[simp, grind =]
theorem permLeftDual_eq_one_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    permLeftDual w = 1 ↔ w = Fin.revPerm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ permLeftDual_revPerm⟩
  have h' := congrArg permLeftDual h
  rwa [permLeftDual_permLeftDual] at h'

end TypeARoots

section ProductRoots

/-- The finite set $\Phi_G^- = \Phi_{n_1}^- \sqcup \Phi_{n_2}^-$ of standard negative roots of the
product group $G = \mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$. -/
def prodNegRoots (n₁ n₂ : ℕ) : Finset ((Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) :=
  (negRootA n₁).disjSum (negRootA n₂)

/-- Definitional unfolding of `Equiv.Perm.prodNegRoots`. -/
theorem prodNegRoots_def (n₁ n₂ : ℕ) :
    prodNegRoots n₁ n₂ = (negRootA n₁).disjSum (negRootA n₂) :=
  rfl

/-- Membership characterization for `Equiv.Perm.prodNegRoots`. -/
@[simp, grind =]
theorem mem_prodNegRoots {n₁ n₂ : ℕ} {r : (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)} :
    r ∈ prodNegRoots n₁ n₂ ↔
      Sum.elim (fun r₁ ↦ r₁ ∈ negRootA n₁) (fun r₂ ↦ r₂ ∈ negRootA n₂) r := by
  cases r <;> simp [prodNegRoots_def]

/-- The inversion root set $\Phi_G(v) = \Phi(v_1) \sqcup \Phi(v_2)$ of a product Weyl group element
$v = (v_1, v_2) \in \mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2}$. -/
def prodInversionRootSet {n₁ n₂ : ℕ} (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    Finset ((Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) :=
  (inversionRootSet v.1).disjSum (inversionRootSet v.2)

/-- Definitional unfolding of `Equiv.Perm.prodInversionRootSet`. -/
theorem prodInversionRootSet_def {n₁ n₂ : ℕ} (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    prodInversionRootSet v = (inversionRootSet v.1).disjSum (inversionRootSet v.2) :=
  rfl

/-- Membership characterization for `Equiv.Perm.prodInversionRootSet`. -/
@[simp, grind =]
theorem mem_prodInversionRootSet {n₁ n₂ : ℕ} {v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)}
    {r : (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)} :
    r ∈ prodInversionRootSet v ↔
      Sum.elim (fun r₁ ↦ r₁ ∈ inversionRootSet v.1) (fun r₂ ↦ r₂ ∈ inversionRootSet v.2) r := by
  cases r <;> simp [prodInversionRootSet_def]

/-- The product inversion root set of the identity pair is empty. -/
@[simp, grind =]
theorem prodInversionRootSet_one {n₁ n₂ : ℕ} :
    prodInversionRootSet (1 : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) = ∅ := by
  ext r
  cases r <;> simp

/-- Every product inversion root in `prodInversionRootSet v` lies in `prodNegRoots n₁ n₂`. -/
theorem prodInversionRootSet_subset_prodNegRoots {n₁ n₂ : ℕ}
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    prodInversionRootSet v ⊆ prodNegRoots n₁ n₂ := by
  rintro (r₁ | r₂) hr
  · exact mem_prodNegRoots.mpr
      (inversionRootSet_subset_negRoots v.1 (mem_prodInversionRootSet.mp hr))
  · exact mem_prodNegRoots.mpr
      (inversionRootSet_subset_negRoots v.2 (mem_prodInversionRootSet.mp hr))

/-- The Coxeter length $\ell_G(v) = \ell(v_1) + \ell(v_2)$ of a product Weyl group element
$v = (v_1, v_2) \in \mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2}$. -/
noncomputable def prodCoxeterLength {n₁ n₂ : ℕ}
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) : ℕ :=
  coxeterLength v.1 + coxeterLength v.2

/-- Definitional unfolding of `Equiv.Perm.prodCoxeterLength`. -/
theorem prodCoxeterLength_def {n₁ n₂ : ℕ}
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    prodCoxeterLength v = coxeterLength v.1 + coxeterLength v.2 :=
  rfl

/-- Evaluation of `Equiv.Perm.prodCoxeterLength` on an explicit pair `(v₁, v₂)`. -/
@[simp, grind =]
theorem prodCoxeterLength_mk {n₁ n₂ : ℕ}
    (v₁ : Equiv.Perm (Fin n₁)) (v₂ : Equiv.Perm (Fin n₂)) :
    prodCoxeterLength (v₁, v₂) = coxeterLength v₁ + coxeterLength v₂ :=
  rfl

/-- The identity pair has product Coxeter length `0`. -/
@[simp, grind =]
theorem prodCoxeterLength_one {n₁ n₂ : ℕ} :
    prodCoxeterLength (1 : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) = 0 := by
  simp [prodCoxeterLength_def]

/-- The cardinality of `prodInversionRootSet v⁻¹` equals `prodCoxeterLength v`. -/
@[grind =]
theorem card_prodInversionRootSet_inv_eq_prodCoxeterLength {n₁ n₂ : ℕ}
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    (prodInversionRootSet v⁻¹).card = prodCoxeterLength v := by
  rw [prodInversionRootSet_def, Finset.card_disjSum, Prod.fst_inv, Prod.snd_inv,
    card_inversionRootSet_inv_eq_coxeterLength, card_inversionRootSet_inv_eq_coxeterLength,
    prodCoxeterLength_def]

/-- The cardinality of `prodInversionRootSet v` equals `prodCoxeterLength v`. -/
@[simp, grind =]
theorem card_prodInversionRootSet_eq_prodCoxeterLength {n₁ n₂ : ℕ}
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    (prodInversionRootSet v).card = prodCoxeterLength v := by
  rw [prodInversionRootSet_def, Finset.card_disjSum, card_inversionRootSet_eq_coxeterLength,
    card_inversionRootSet_eq_coxeterLength, prodCoxeterLength_def]

/-- Constructive decidability of `coxeterLength w = prodCoxeterLength v` via finite inversion-root
counting. -/
instance instDecidableEqCoxeterLengthProd {n n₁ n₂ : ℕ} (w : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    Decidable (coxeterLength w = prodCoxeterLength v) :=
  decidable_of_iff ((inversionRootSet w).card = (prodInversionRootSet v).card)
    (by rw [card_inversionRootSet_eq_coxeterLength, card_prodInversionRootSet_eq_prodCoxeterLength])

/-- The standard root weight difference
$\varepsilon_i - \varepsilon_j : \mathrm{Fin}\, n \to \mathbb{Z}$
in the character lattice of the diagonal torus of $\mathrm{GL}_n$. -/
def stdBasisDiff {n : ℕ} (i j : Fin n) : Fin n → ℤ :=
  Pi.single i 1 - Pi.single j 1

/-- Definitional unfolding of `Equiv.Perm.stdBasisDiff`. -/
theorem stdBasisDiff_def {n : ℕ} (i j : Fin n) :
    stdBasisDiff i j = Pi.single i 1 - Pi.single j 1 :=
  rfl

/-- Coordinate evaluation of `Equiv.Perm.stdBasisDiff`. -/
@[simp, grind =]
theorem stdBasisDiff_apply {n : ℕ} (i j k : Fin n) :
    stdBasisDiff i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [stdBasisDiff_def, Pi.single_apply]

/-- A diagonal standard basis difference `stdBasisDiff i i` is zero. -/
@[simp, grind =]
theorem stdBasisDiff_self {n : ℕ} (i : Fin n) :
    stdBasisDiff i i = 0 :=
  sub_self _

/-- The root weight difference `stdBasisDiff i j` vanishes if and only if $i = j$. -/
@[simp, grind =]
theorem stdBasisDiff_eq_zero_iff {n : ℕ} (i j : Fin n) :
    stdBasisDiff i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ stdBasisDiff_self i⟩
  by_contra hne
  have hi : stdBasisDiff i j i = 0 := congr_fun h i
  simp [hne] at hi

private theorem stdBasisDiff_eq_imp_eq {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (heq : stdBasisDiff i₁ j₁ = stdBasisDiff i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hval := congr_fun heq i₁
    simp only [stdBasisDiff_apply, ↓reduceIte, h₁, sub_zero, hne] at hval
    split_ifs at hval <;> omega
  subst hi
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hval := congr_fun heq j₁
  simp only [stdBasisDiff_apply, h₁.symm, ↓reduceIte, zero_sub, hne] at hval
  omega

/-- Embedding $\iota_G$ of a factor root pair of $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ into
the character lattice
$(\mathrm{Fin}\, n_1 \to \mathbb{Z}) \times (\mathrm{Fin}\, n_2 \to \mathbb{Z})$. -/
def prodRootToWeight {n₁ n₂ : ℕ} :
    (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂) → (Fin n₁ → ℤ) × (Fin n₂ → ℤ)
  | Sum.inl r₁ => (stdBasisDiff r₁.1 r₁.2, 0)
  | Sum.inr r₂ => (0, stdBasisDiff r₂.1 r₂.2)

/-- Evaluation of `Equiv.Perm.prodRootToWeight` on a left-factor root pair. -/
@[simp, grind =]
theorem prodRootToWeight_inl {n₁ n₂ : ℕ} (r₁ : Fin n₁ × Fin n₁) :
    prodRootToWeight (Sum.inl r₁ : (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) =
      (stdBasisDiff r₁.1 r₁.2, 0) :=
  rfl

/-- Evaluation of `Equiv.Perm.prodRootToWeight` on a right-factor root pair. -/
@[simp, grind =]
theorem prodRootToWeight_inr {n₁ n₂ : ℕ} (r₂ : Fin n₂ × Fin n₂) :
    prodRootToWeight (Sum.inr r₂ : (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) =
      (0, stdBasisDiff r₂.1 r₂.2) :=
  rfl

/-- The weight map `prodRootToWeight` is injective on `prodNegRoots n₁ n₂`. -/
theorem prodRootToWeight_injOn_prodNegRoots {n₁ n₂ : ℕ} :
    Set.InjOn (@prodRootToWeight n₁ n₂) (prodNegRoots n₁ n₂) := by
  rintro (⟨i₁, j₁⟩ | ⟨i₁, j₁⟩) h₁ (⟨i₂, j₂⟩ | ⟨i₂, j₂⟩) h₂ heq
  · have hlt₁ : j₁ < i₁ := by simpa using h₁
    rcases stdBasisDiff_eq_imp_eq hlt₁.ne' (Prod.mk.inj heq).1 with ⟨rfl, rfl⟩
    rfl
  · have hlt₁ : j₁ < i₁ := by simpa using h₁
    exact absurd ((stdBasisDiff_eq_zero_iff i₁ j₁).mp (Prod.mk.inj heq).1) hlt₁.ne'
  · have hlt₁ : j₁ < i₁ := by simpa using h₁
    exact absurd ((stdBasisDiff_eq_zero_iff i₁ j₁).mp (Prod.mk.inj heq).2) hlt₁.ne'
  · have hlt₁ : j₁ < i₁ := by simpa using h₁
    rcases stdBasisDiff_eq_imp_eq hlt₁.ne' (Prod.mk.inj heq).2 with ⟨rfl, rfl⟩
    rfl

/-- Two product inversion roots in `prodInversionRootSet v` with equal image under
`prodRootToWeight` are equal. -/
theorem prodRootToWeight_inj_of_mem_prodInversionRootSet {n₁ n₂ : ℕ}
    {v : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)}
    {α₁ α₂ : (Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)}
    (h₁ : α₁ ∈ prodInversionRootSet v) (h₂ : α₂ ∈ prodInversionRootSet v)
    (heq : prodRootToWeight α₁ = prodRootToWeight α₂) : α₁ = α₂ :=
  prodRootToWeight_injOn_prodNegRoots
    (prodInversionRootSet_subset_prodNegRoots v h₁)
    (prodInversionRootSet_subset_prodNegRoots v h₂) heq

/-- Restriction $\rho(k, l) = (\varepsilon_{i_1} - \varepsilon_{i_2},\; \eta_{j_1} - \eta_{j_2})$
of an ambient root pair $(k, l) \in \mathrm{Fin}(n_1 n_2)^2$ of $\mathrm{GL}_{n_1 n_2}$ to the
diagonal torus character lattice of $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ via
`finProdFinEquiv`. -/
def rootRestriction {n₁ n₂ : ℕ} (r : Fin (n₁ * n₂) × Fin (n₁ * n₂)) :
    (Fin n₁ → ℤ) × (Fin n₂ → ℤ) :=
  (stdBasisDiff (finProdFinEquiv.symm r.1).1 (finProdFinEquiv.symm r.2).1,
   stdBasisDiff (finProdFinEquiv.symm r.1).2 (finProdFinEquiv.symm r.2).2)

/-- Definitional unfolding of `Equiv.Perm.rootRestriction`. -/
theorem rootRestriction_def {n₁ n₂ : ℕ} (r : Fin (n₁ * n₂) × Fin (n₁ * n₂)) :
    rootRestriction r =
      (stdBasisDiff (finProdFinEquiv.symm r.1).1 (finProdFinEquiv.symm r.2).1,
       stdBasisDiff (finProdFinEquiv.symm r.1).2 (finProdFinEquiv.symm r.2).2) :=
  rfl

/-- Evaluation of `Equiv.Perm.rootRestriction` on a pair of `finProdFinEquiv` images. -/
@[simp, grind =]
theorem rootRestriction_finProdFinEquiv {n₁ n₂ : ℕ} (p₁ p₂ : Fin n₁ × Fin n₂) :
    rootRestriction (finProdFinEquiv p₁, finProdFinEquiv p₂) =
      (stdBasisDiff p₁.1 p₂.1, stdBasisDiff p₁.2 p₂.2) := by
  simp [rootRestriction_def]

/-- Non-vacuity and sharpness witness on the nontrivial product Weyl group
$\mathfrak{S}_2 \times \mathfrak{S}_2$: `(swap 0 1, 1)` has product Coxeter length `1 > 0` while
`(1, 1)` has length `0`, and `rootRestriction` is nonzero on a negative ambient root in
`negRootA (2 * 2)` while vanishing on the diagonal pair `(0, 0)`. -/
theorem exists_nontrivial_rootRestriction_two_two :
    Nontrivial (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) ∧
      prodCoxeterLength (Equiv.swap (0 : Fin 2) 1, (1 : Equiv.Perm (Fin 2))) = 1 ∧
      prodCoxeterLength (1 : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) = 0 ∧
      rootRestriction (n₁ := 2) (n₂ := 2) (finProdFinEquiv (1, 0), finProdFinEquiv (0, 0)) ≠ 0 ∧
      rootRestriction (n₁ := 2) (n₂ := 2) (0, 0) = 0 := by
  refine ⟨⟨⟨(Equiv.swap 0 1, 1), (1, 1), by decide⟩⟩, ?_, prodCoxeterLength_one, ?_, ?_⟩
  · rw [← card_prodInversionRootSet_eq_prodCoxeterLength]
    decide
  · rw [rootRestriction_finProdFinEquiv]
    intro h
    have h0 := (stdBasisDiff_eq_zero_iff (1 : Fin 2) 0).mp (Prod.mk.inj h).1
    exact absurd h0 (by decide)
  · simp [rootRestriction_def]

end ProductRoots

end Equiv.Perm
