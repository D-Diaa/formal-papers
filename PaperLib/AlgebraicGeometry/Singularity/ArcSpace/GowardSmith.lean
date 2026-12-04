/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.JetIdeal
public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.MonomialIdeal

/-!
# Squarefree Monomial Jet Ideals, the Goward–Smith Radical Theorem, and Monomial Jet Schemes

For a commutative semiring $\Bbbk$, variable index type $V$, truncation order $s \in \mathbb{N}$,
and finite subset $e \subseteq V$, each $\alpha : V \to \{0, \dots, s\}$ determines the indexed jet
monomial $m_{e, \alpha} = \prod_{x \in e} X_{(x, \alpha(x))} \in \Bbbk[\mathcal{J}_s(V)]$, indexed
jet edge $e_\alpha = \{(x, \alpha(x)) \mid x \in e\}$, and jet weight
$w_e(\alpha) = \sum_{x \in e} \alpha(x)$. Via zero-extended restrictions $\alpha|_e$,
zero-extension embeddings $\iota_e$, $e$-supported families $\mathcal{A}_s(e)$, and weight-$j$
tuple families $\mathcal{T}_s(e, j)$, we prove
$(m_e)_{[j]} = \sum_{\alpha \in \mathcal{T}_s(e, j)} m_{e, \alpha}$ and vertex splitting along any
$x \in e$.

For a family $E$ of finite subsets of $V$, the squarefree jet monomial ideal
$K_s(E) = \langle m_{e, \alpha} \mid e \in E,\, w_e(\alpha) \le s \rangle$ satisfies
$\mathcal{J}_s(I(E)) \subseteq K_s(E)$ over commutative semirings,
$K_s(E) \subseteq \sqrt{\mathcal{J}_s(I(E))}$ and $\sqrt{\mathcal{J}_s(I(E))} = \sqrt{K_s(E)}$ over
commutative rings, and $\sqrt{\mathcal{J}_s(I(E))} = K_s(E)$ over reduced commutative rings
(Goward–Smith). Passing to prime spectra gives the affine monomial jet scheme
$Z_s(E) = \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)] / K_s(E))$, its surjective closed immersion
$\nu_{s, E} : Z_s(E) \to J_s(I(E))$ and Zariski homeomorphism, universal factorization from reduced
schemes, smoothness of $Z_s(\emptyset)$ for finite $V$, and first-jet nilpotence witnesses when
$|e| > 1$.

## Main definitions

- `PaperLib.AlgebraicGeometry.jetIndexedMonomial`,
  `PaperLib.AlgebraicGeometry.jetIndexedFinset`, `PaperLib.AlgebraicGeometry.jetWeight`,
  `PaperLib.AlgebraicGeometry.jetRestrictZero`, `PaperLib.AlgebraicGeometry.jetExtendZero`,
  `PaperLib.AlgebraicGeometry.jetSupportFinset`, `PaperLib.AlgebraicGeometry.jetTupleFinset`:
  indexed jet monomials, weights, and tuple families.
- `PaperLib.AlgebraicGeometry.jetSqfreeMonomialIdeal`: squarefree $s$-jet monomial ideal $K_s(E)$.
- `PaperLib.AlgebraicGeometry.monomialJetScheme`,
  `PaperLib.AlgebraicGeometry.monomialJetSchemeOver`,
  `PaperLib.AlgebraicGeometry.monomialJetSchemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.monomialJetComparison`,
  `PaperLib.AlgebraicGeometry.monomialJetHomeomorph`,
  `PaperLib.AlgebraicGeometry.monomialJetFactorEquiv`,
  `PaperLib.AlgebraicGeometry.monomialJetSchemeEmptyIso`: affine monomial jet schemes $Z_s(E)$,
  comparison morphism $\nu_{s, E}$, Zariski homeomorphism, universal reduced factorization, and
  empty-family isomorphism.

## Main results

- `PaperLib.AlgebraicGeometry.jetCoeff_X_mul`,
  `PaperLib.AlgebraicGeometry.jetCoeff_sqfreeMonomial`,
  `PaperLib.AlgebraicGeometry.jetCoeff_sqfreeMonomial_eq_sum_pi`,
  `PaperLib.AlgebraicGeometry.jetCoeff_sqfreeMonomial_split_vertex`: jet-coefficient expansions and
  vertex splitting on squarefree monomials.
- `PaperLib.AlgebraicGeometry.jetIdeal_sqfreeMonomialIdeal_le`,
  `PaperLib.AlgebraicGeometry.jetSqfreeMonomialIdeal_le_radical_jetIdeal`,
  `PaperLib.AlgebraicGeometry.radical_jetIdeal_sqfreeMonomialIdeal`,
  `PaperLib.AlgebraicGeometry.isRadical_jetSqfreeMonomialIdeal`,
  `PaperLib.AlgebraicGeometry.radical_jetIdeal_sqfreeMonomialIdeal_eq`: Goward–Smith radical
  theorem identifying $\sqrt{\mathcal{J}_s(I(E))} = K_s(E)$ over reduced commutative rings.
- `PaperLib.AlgebraicGeometry.surjective_monomialJetComparison`,
  `PaperLib.AlgebraicGeometry.instIsReducedMonomialJetScheme`,
  `PaperLib.AlgebraicGeometry.existsUnique_comp_monomialJetComparison`,
  `PaperLib.AlgebraicGeometry.isIso_monomialJetComparison_iff_isReduced`,
  `PaperLib.AlgebraicGeometry.isIso_monomialJetComparison_zero`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_monomialJetSchemeOver_empty`,
  `PaperLib.AlgebraicGeometry.smooth_monomialJetSchemeOver_empty`,
  `PaperLib.AlgebraicGeometry.not_isRadical_jetIdeal_one_of_one_lt_card`,
  `PaperLib.AlgebraicGeometry.not_isReduced_jetScheme_one_of_one_lt_card`,
  `PaperLib.AlgebraicGeometry.not_isIso_monomialJetComparison_one_of_one_lt_card`: reducedness,
  universal factorization, empty-family smoothness, and first-jet nilpotence witnesses.

## References

* A. Chambert-Loir, J. Nicaise, and J. Sebag, *Motivic Integration*, Progr. Math. **325**,
  Birkhäuser, 2018, Ch. 3, DOI `10.1007/978-1-4939-7887-8`.
* R. A. Goward and K. E. Smith, *The Jet Scheme of a Monomial Scheme*, Comm. Algebra (2006),
  DOI `10.1080/00927870500454927`.

## Tags

jet scheme, arc space, squarefree monomial ideal, Goward-Smith theorem, radical ideal
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section JetIndexedMonomialAndWeight

open scoped BigOperators

/-- For $e \subseteq V$ finite and $\alpha : V \to \{0, \dots, s\}$, the indexed jet monomial
$m_{e, \alpha} = \prod_{x \in e} X_{(x, \alpha(x))} \in \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetIndexedMonomial (k : Type*) [CommSemiring k] {V : Type*} {s : ℕ}
    (e : Finset V) (α : V → Fin (s + 1)) : MvPolynomial (JetVar V s) k :=
  ∏ x ∈ e, MvPolynomial.X (x, α x)

/-- Definitional unfolding of `jetIndexedMonomial` as $\prod_{x \in e} X_{(x, \alpha(x))}$. -/
lemma jetIndexedMonomial_def (k : Type*) [CommSemiring k] {V : Type*} {s : ℕ} (e : Finset V)
    (α : V → Fin (s + 1)) : jetIndexedMonomial k e α = ∏ x ∈ e, MvPolynomial.X (x, α x) := rfl

/-- The indexed jet monomial of the empty set is $1$. -/
@[simp] lemma jetIndexedMonomial_empty {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    (α : V → Fin (s + 1)) : jetIndexedMonomial k (∅ : Finset V) α = 1 := by
  simp [jetIndexedMonomial]

/-- The indexed jet monomial of a singleton $\{x\}$ is $X_{(x, \alpha(x))}$. -/
@[simp] lemma jetIndexedMonomial_singleton {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    (x : V) (α : V → Fin (s + 1)) :
    jetIndexedMonomial k ({x} : Finset V) α = MvPolynomial.X (x, α x) := by
  simp [jetIndexedMonomial]

/-- For $x \notin e$, $m_{\mathrm{insert}(x, e), \alpha} = X_{(x, \alpha(x))} \cdot
m_{e, \alpha}$. -/
lemma jetIndexedMonomial_insert {k : Type*} [CommSemiring k] {V : Type*} [DecidableEq V] {s : ℕ}
    {x : V} {e : Finset V} (hx : x ∉ e) (α : V → Fin (s + 1)) :
    jetIndexedMonomial k (insert x e) α = MvPolynomial.X (x, α x) * jetIndexedMonomial k e α := by
  simp [jetIndexedMonomial, Finset.prod_insert hx]

/-- If $\alpha$ and $\beta$ agree on $e$, then $m_{e, \alpha} = m_{e, \beta}$. -/
lemma jetIndexedMonomial_congr {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ} {e : Finset V}
    {α β : V → Fin (s + 1)} (h : ∀ x ∈ e, α x = β x) :
    jetIndexedMonomial k e α = jetIndexedMonomial k e β :=
  Finset.prod_congr rfl fun x hx ↦ by rw [h x hx]

/-- The indexed jet edge $e_\alpha = \{(x, \alpha(x)) \mid x \in e\} \subseteq
\mathcal{J}_s(V)$. -/
@[expose] def jetIndexedFinset {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    Finset (JetVar V s) :=
  e.map ⟨fun x ↦ (x, α x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- Definitional unfolding of `jetIndexedFinset` as the image of $e$ under
$x \mapsto (x, \alpha(x))$. -/
lemma jetIndexedFinset_def {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    jetIndexedFinset e α = e.map ⟨fun x ↦ (x, α x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

/-- Membership characterization for the indexed jet edge $e_\alpha$. -/
@[simp, grind =] lemma mem_jetIndexedFinset {V : Type*} {s : ℕ} (e : Finset V)
    (α : V → Fin (s + 1)) (p : JetVar V s) :
    p ∈ jetIndexedFinset e α ↔ p.1 ∈ e ∧ p.2 = α p.1 := by
  rcases p with ⟨x, i⟩; rw [jetIndexedFinset, Finset.mem_map]
  exact ⟨fun ⟨_, hy, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact ⟨hy, rfl⟩,
    fun ⟨hx, hi⟩ ↦ ⟨x, hx, Prod.ext rfl hi.symm⟩⟩

/-- The indexed jet edge of the empty set is empty. -/
@[simp] lemma jetIndexedFinset_empty {V : Type*} {s : ℕ} (α : V → Fin (s + 1)) :
    jetIndexedFinset (∅ : Finset V) α = ∅ := by simp [jetIndexedFinset]

/-- The indexed jet edge $e_\alpha$ has the same cardinality as $e$. -/
@[simp] lemma card_jetIndexedFinset {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    (jetIndexedFinset e α).card = e.card := by simp [jetIndexedFinset]

/-- The squarefree monomial of the indexed jet edge $e_\alpha$ equals $m_{e, \alpha}$. -/
@[simp] lemma sqfreeMonomial_jetIndexedFinset {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    (e : Finset V) (α : V → Fin (s + 1)) :
    sqfreeMonomial k (jetIndexedFinset e α) = jetIndexedMonomial k e α := by
  rw [sqfreeMonomial_def, jetIndexedFinset_def, Finset.prod_map]; rfl

/-- At the zero assignment $0$, the indexed jet edge $W_0$ equals $\mathcal{J}_0(W)$. -/
@[simp] lemma jetIndexedFinset_zero {V : Type*} {s : ℕ} (W : Finset V) :
    jetIndexedFinset W (0 : V → Fin (s + 1)) = jetZeroFinset s W := by ext p; simp

/-- The squarefree monomial of the $0$-th jet finset $\mathcal{J}_0(W)$ equals $m_{W, 0}$. -/
@[simp] lemma sqfreeMonomial_jetZeroFinset {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    (W : Finset V) : sqfreeMonomial k (jetZeroFinset s W) = jetIndexedMonomial k W 0 := by
  rw [← jetIndexedFinset_zero, sqfreeMonomial_jetIndexedFinset]

/-- The jet weight $w_e(\alpha) = \sum_{x \in e} \alpha(x)$ of $(e, \alpha)$. -/
@[expose] def jetWeight {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) : ℕ :=
  ∑ x ∈ e, (α x : ℕ)

/-- Definitional unfolding of `jetWeight` as $\sum_{x \in e} \alpha(x)$. -/
lemma jetWeight_def {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    jetWeight e α = ∑ x ∈ e, (α x : ℕ) := rfl

/-- The jet weight over the empty set is $0$. -/
@[simp] lemma jetWeight_empty {V : Type*} {s : ℕ} (α : V → Fin (s + 1)) :
    jetWeight (∅ : Finset V) α = 0 := by simp [jetWeight]

/-- The jet weight of the zero assignment is $0$. -/
@[simp] lemma jetWeight_zero {V : Type*} {s : ℕ} (e : Finset V) :
    jetWeight e (0 : V → Fin (s + 1)) = 0 := by simp [jetWeight]

/-- For $x \notin e$, $w_{\mathrm{insert}(x, e)}(\alpha) = \alpha(x) + w_e(\alpha)$. -/
lemma jetWeight_insert {V : Type*} [DecidableEq V] {s : ℕ} {x : V} {e : Finset V} (hx : x ∉ e)
    (α : V → Fin (s + 1)) : jetWeight (insert x e) α = (α x : ℕ) + jetWeight e α := by
  simp [jetWeight, Finset.sum_insert hx]

/-- If $\alpha$ and $\beta$ agree on $e$, then $w_e(\alpha) = w_e(\beta)$. -/
lemma jetWeight_congr {V : Type*} {s : ℕ} {e : Finset V} {α β : V → Fin (s + 1)}
    (h : ∀ x ∈ e, α x = β x) : jetWeight e α = jetWeight e β :=
  Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

/-- Updating $\alpha$ outside $e$ leaves $w_e(\alpha)$ unchanged. -/
lemma jetWeight_update_of_notMem {V : Type*} [DecidableEq V] {s : ℕ} {e : Finset V} {x : V}
    (hx : x ∉ e) (α : V → Fin (s + 1)) (i : Fin (s + 1)) :
    jetWeight e (Function.update α x i) = jetWeight e α :=
  jetWeight_congr fun y hy ↦ by have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [hyx]

/-- For $x \in e$, $w_e(\alpha[x \mapsto i]) + \alpha(x) = i + w_e(\alpha)$. -/
lemma jetWeight_update_add {V : Type*} [DecidableEq V] {s : ℕ} {e : Finset V} {x : V}
    (hx : x ∈ e) (α : V → Fin (s + 1)) (i : Fin (s + 1)) :
    jetWeight e (Function.update α x i) + (α x : ℕ) = (i : ℕ) + jetWeight e α := by
  conv_lhs => rw [← Finset.insert_erase hx]
  conv_rhs => rw [← Finset.insert_erase hx]
  rw [jetWeight_insert (Finset.notMem_erase x e), jetWeight_insert (Finset.notMem_erase x e),
    Function.update_self, jetWeight_update_of_notMem (Finset.notMem_erase x e)]
  omega

end JetIndexedMonomialAndWeight

section JetSupportAndTupleFinset

open scoped BigOperators

/-- Restriction $\alpha|_e : V \to \{0, \dots, s\}$ of $\alpha$ to $e$, extended by $0$ outside
$e$. -/
@[expose] noncomputable def jetRestrictZero {V : Type*} {s : ℕ} (e : Finset V)
    (α : V → Fin (s + 1)) : V → Fin (s + 1) :=
  let _ := Classical.propDecidable; fun x ↦ if x ∈ e then α x else 0

/-- Definitional unfolding of `jetRestrictZero`. -/
lemma jetRestrictZero_def {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    jetRestrictZero e α = (let _ := Classical.propDecidable; fun x ↦ if x ∈ e then α x else 0) :=
  rfl

/-- On $x \in e$, the zero-extended restriction $\alpha|_e$ agrees with $\alpha$. -/
@[simp, grind =] lemma jetRestrictZero_of_mem {V : Type*} {s : ℕ} {e : Finset V}
    (α : V → Fin (s + 1)) {x : V} (hx : x ∈ e) : jetRestrictZero e α x = α x := by
  simp [jetRestrictZero, hx]

/-- Outside $e$, the zero-extended restriction $\alpha|_e$ vanishes. -/
@[simp, grind =] lemma jetRestrictZero_of_notMem {V : Type*} {s : ℕ} {e : Finset V}
    (α : V → Fin (s + 1)) {x : V} (hx : x ∉ e) : jetRestrictZero e α x = 0 := by
  simp [jetRestrictZero, hx]

/-- Restricting $\alpha$ to $e$ leaves $m_{e, \alpha}$ unchanged. -/
@[simp] lemma jetIndexedMonomial_jetRestrictZero {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    (e : Finset V) (α : V → Fin (s + 1)) :
    jetIndexedMonomial k e (jetRestrictZero e α) = jetIndexedMonomial k e α :=
  jetIndexedMonomial_congr fun _ hx ↦ jetRestrictZero_of_mem α hx

/-- Restricting $\alpha$ to $e$ leaves $w_e(\alpha)$ unchanged. -/
@[simp] lemma jetWeight_jetRestrictZero {V : Type*} {s : ℕ} (e : Finset V) (α : V → Fin (s + 1)) :
    jetWeight e (jetRestrictZero e α) = jetWeight e α :=
  jetWeight_congr fun _ hx ↦ jetRestrictZero_of_mem α hx

/-- The zero-extension embedding $\iota_e : (e \to \{0, \dots, s\}) \hookrightarrow
(V \to \{0, \dots, s\})$ extending $f$ by $0$ outside $e$. -/
@[expose] noncomputable def jetExtendZero {V : Type*} (s : ℕ) (e : Finset V) :
    (e → Fin (s + 1)) ↪ (V → Fin (s + 1)) where
  toFun f x := let _ := Classical.propDecidable; if hx : x ∈ e then f ⟨x, hx⟩ else 0
  inj' _ _ h := funext fun ⟨x, hx⟩ ↦ by
    have hx' := congr_fun h x; dsimp only at hx'; simpa [hx] using hx'

/-- Definitional unfolding of `jetExtendZero`. -/
lemma jetExtendZero_def {V : Type*} (s : ℕ) (e : Finset V) :
    jetExtendZero s e =
      { toFun := fun f x ↦ let _ := Classical.propDecidable; if hx : x ∈ e then f ⟨x, hx⟩ else 0
        inj' := (jetExtendZero s e).inj' } := rfl

/-- On $x \in e$, the zero-extension $\iota_e(f)$ evaluates to $f(x)$. -/
@[simp, grind =] lemma jetExtendZero_of_mem {V : Type*} {s : ℕ} {e : Finset V}
    (f : e → Fin (s + 1)) {x : V} (hx : x ∈ e) : jetExtendZero s e f x = f ⟨x, hx⟩ := by
  change (let _ := Classical.propDecidable; if hx' : x ∈ e then f ⟨x, hx'⟩ else 0) = _; simp [hx]

/-- Outside $e$, the zero-extension $\iota_e(f)$ vanishes. -/
@[simp, grind =] lemma jetExtendZero_of_notMem {V : Type*} {s : ℕ} {e : Finset V}
    (f : e → Fin (s + 1)) {x : V} (hx : x ∉ e) : jetExtendZero s e f x = 0 := by
  change (let _ := Classical.propDecidable; if hx' : x ∈ e then f ⟨x, hx'⟩ else 0) = _; simp [hx]

/-- Evaluating $m_{e, \iota_e(f)}$ yields $\prod_{x \in e} X_{(x, f(x))}$. -/
lemma jetIndexedMonomial_jetExtendZero {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    (e : Finset V) (f : e → Fin (s + 1)) :
    jetIndexedMonomial k e (jetExtendZero s e f) = ∏ x : e, MvPolynomial.X (x.1, f x) := by
  rw [jetIndexedMonomial_def, ← Finset.prod_attach]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [jetExtendZero_of_mem f x.2]

/-- Evaluating $w_e(\iota_e(f))$ yields $\sum_{x \in e} f(x)$. -/
lemma jetWeight_jetExtendZero {V : Type*} {s : ℕ} (e : Finset V) (f : e → Fin (s + 1)) :
    jetWeight e (jetExtendZero s e f) = ∑ x : e, (f x : ℕ) := by
  rw [jetWeight_def, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [jetExtendZero_of_mem f x.2]

/-- The finite family $\mathcal{A}_s(e)$ of assignments $V \to \{0, \dots, s\}$ supported in
$e$, defined as the image of $e \to \{0, \dots, s\}$ under `jetExtendZero`. -/
@[expose] noncomputable def jetSupportFinset {V : Type*} (s : ℕ) (e : Finset V) :
    Finset (V → Fin (s + 1)) :=
  (@Finset.univ (e → Fin (s + 1)) (let _ := Classical.decEq V; inferInstance)).map
    (jetExtendZero s e)

/-- Definitional unfolding of `jetSupportFinset` as the image of `Finset.univ` under
`jetExtendZero`. -/
lemma jetSupportFinset_def {V : Type*} (s : ℕ) (e : Finset V) :
    jetSupportFinset s e =
      (@Finset.univ (e → Fin (s + 1)) (let _ := Classical.decEq V; inferInstance)).map
        (jetExtendZero s e) := rfl

/-- An assignment $\alpha$ lies in $\mathcal{A}_s(e)$ if and only if $\alpha(x) = 0$ for all
$x \notin e$. -/
@[grind =] lemma mem_jetSupportFinset {V : Type*} {s : ℕ} {e : Finset V}
    {α : V → Fin (s + 1)} : α ∈ jetSupportFinset s e ↔ ∀ x ∉ e, α x = 0 := by
  rw [jetSupportFinset_def, Finset.mem_map]
  refine ⟨fun ⟨f, _, hf⟩ x hx ↦ hf ▸ jetExtendZero_of_notMem f hx, fun h ↦
    ⟨fun x ↦ α x.1, @Finset.mem_univ _ (let _ := Classical.decEq V; inferInstance) _,
      funext fun x ↦ ?_⟩⟩
  by_cases hx : x ∈ e
  · exact jetExtendZero_of_mem _ hx
  · exact (jetExtendZero_of_notMem _ hx).trans (h x hx).symm

/-- For every $\alpha : V \to \{0, \dots, s\}$, $\alpha|_e \in \mathcal{A}_s(e)$. -/
lemma jetRestrictZero_mem_jetSupportFinset {V : Type*} {s : ℕ} (e : Finset V)
    (α : V → Fin (s + 1)) : jetRestrictZero e α ∈ jetSupportFinset s e :=
  mem_jetSupportFinset.mpr fun _ hx ↦ jetRestrictZero_of_notMem α hx

/-- If $\alpha \in \mathcal{A}_s(e_1)$, $e_1 \setminus \{x\} \subseteq e_2$, and
$x \notin e_2 \implies i = 0$, then $\alpha[x \mapsto i] \in \mathcal{A}_s(e_2)$. -/
lemma update_mem_jetSupportFinset {V : Type*} [DecidableEq V] {s : ℕ} {e₁ e₂ : Finset V}
    {α : V → Fin (s + 1)} {x : V} {i : Fin (s + 1)} (hα : α ∈ jetSupportFinset s e₁)
    (he : e₁.erase x ⊆ e₂) (hi : x ∉ e₂ → i = 0) :
    Function.update α x i ∈ jetSupportFinset s e₂ := by
  rw [mem_jetSupportFinset] at hα ⊢; intro y hy
  by_cases hyx : y = x
  · subst hyx; simp [hi hy]
  · rw [Function.update_of_ne hyx]; exact hα y fun hy₁ ↦ hy (he (Finset.mem_erase.mpr ⟨hyx, hy₁⟩))

/-- The only assignment supported in $\emptyset$ is the zero assignment. -/
@[simp] lemma jetSupportFinset_empty {V : Type*} (s : ℕ) :
    jetSupportFinset s (∅ : Finset V) = {0} := by
  ext α; simp [mem_jetSupportFinset, funext_iff]

/-- The finite family $\mathcal{T}_s(e, j) = \{\alpha \in \mathcal{A}_s(e) \mid w_e(\alpha) = j\}$
of $e$-supported jet assignments of weight $j$. -/
@[expose] noncomputable def jetTupleFinset {V : Type*} (s : ℕ) (e : Finset V) (j : ℕ) :
    Finset (V → Fin (s + 1)) :=
  (jetSupportFinset s e).filter fun α ↦ jetWeight e α = j

/-- Definitional unfolding of `jetTupleFinset` as the weight-$j$ filter of `jetSupportFinset`. -/
lemma jetTupleFinset_def {V : Type*} (s : ℕ) (e : Finset V) (j : ℕ) :
    jetTupleFinset s e j = (jetSupportFinset s e).filter fun α ↦ jetWeight e α = j := rfl

/-- An assignment $\alpha$ lies in $\mathcal{T}_s(e, j)$ if and only if it is supported in $e$ and
has jet weight $j$. -/
@[grind =] lemma mem_jetTupleFinset {V : Type*} {s : ℕ} {e : Finset V} {j : ℕ}
    {α : V → Fin (s + 1)} :
    α ∈ jetTupleFinset s e j ↔ (∀ x ∉ e, α x = 0) ∧ jetWeight e α = j := by
  simp [jetTupleFinset, mem_jetSupportFinset]

/-- For every $\alpha : V \to \{0, \dots, s\}$, $\alpha|_e \in \mathcal{T}_s(e, w_e(\alpha))$. -/
lemma jetRestrictZero_mem_jetTupleFinset {V : Type*} {s : ℕ} (e : Finset V)
    (α : V → Fin (s + 1)) : jetRestrictZero e α ∈ jetTupleFinset s e (jetWeight e α) :=
  mem_jetTupleFinset.mpr ⟨fun _ hx ↦ jetRestrictZero_of_notMem α hx, jetWeight_jetRestrictZero e α⟩

/-- At $e = \emptyset$, $\mathcal{T}_s(\emptyset, j)$ equals $\{0\}$ if $j = 0$ and $\emptyset$
otherwise. -/
lemma jetTupleFinset_empty {V : Type*} (s j : ℕ) :
    jetTupleFinset s (∅ : Finset V) j = if j = 0 then {0} else ∅ := by
  ext α; by_cases hj : j = 0 <;> simp [mem_jetTupleFinset, hj, funext_iff, eq_comm]

/-- At $e = \emptyset$ and $j = 0$, $\mathcal{T}_s(\emptyset, 0) = \{0\}$. -/
lemma jetTupleFinset_empty_zero {V : Type*} (s : ℕ) :
    jetTupleFinset s (∅ : Finset V) 0 = {0} := by simp [jetTupleFinset_empty]

/-- For $j > 0$, $\mathcal{T}_s(\emptyset, j) = \emptyset$. -/
lemma jetTupleFinset_empty_of_pos {V : Type*} (s : ℕ) {j : ℕ} (hj : 0 < j) :
    jetTupleFinset s (∅ : Finset V) j = ∅ := by simp [jetTupleFinset_empty, hj.ne']

/-- The only $e$-supported assignment of jet weight $0$ is the zero assignment. -/
@[simp] lemma jetTupleFinset_zero_right {V : Type*} (s : ℕ) (e : Finset V) :
    jetTupleFinset s e 0 = {0} := by
  ext α; rw [mem_jetTupleFinset, jetWeight_def, Finset.sum_eq_zero_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hout, hin⟩ ↦ funext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  by_cases hx : x ∈ e
  · exact Fin.ext (hin x hx)
  · exact hout x hx

end JetSupportAndTupleFinset

section JetCoeffSqfreeMonomial

open scoped BigOperators

variable {V : Type*} {k : Type*} [CommSemiring k]

/-- For any $x \in V$ and $f \in \Bbbk[V]$, $(X_x \cdot f)_{[j]} =
\sum_{i \in \{0, \dots, s\},\, i \le j} X_{(x, i)} \cdot f_{[j - i]}$. -/
theorem jetCoeff_X_mul (s : ℕ) (x : V) (f : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (MvPolynomial.X x * f) j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ j),
        MvPolynomial.X (x, i) * jetCoeff s f (j - (i : ℕ)) := by
  rw [jetCoeff_mul_eq_sum_range]
  have hfilter : ∑ a ∈ Finset.range (j + 1), jetCoeff s (MvPolynomial.X x) a *
        jetCoeff s f (j - a) =
      ∑ a ∈ (Finset.range (j + 1)).filter (· < s + 1),
        jetCoeff s (MvPolynomial.X x) a * jetCoeff s f (j - a) := by
    refine (Finset.sum_filter_of_ne fun a _ hne ↦ ?_).symm
    by_contra hlt; exact hne (by simp [jetCoeff_X, hlt])
  rw [hfilter]
  refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
    (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congr_arg Fin.val h) (fun i hi ↦ ?_) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  · have hij : (i : ℕ) ≤ j := (Finset.mem_filter.mp hi).2
    exact ⟨(i : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hij), i.isLt⟩,
      Fin.eta i i.isLt⟩
  · have hlt : a < s + 1 := (Finset.mem_filter.mp ha).2; simp [jetCoeff_X, hlt]

/-- Explicit expansion of the $j$-th jet coefficient of $m_e$ over $\mathcal{T}_s(e, j)$:
$(m_e)_{[j]} = \sum_{\alpha \in \mathcal{T}_s(e, j)} m_{e, \alpha}$. -/
theorem jetCoeff_sqfreeMonomial (s : ℕ) (e : Finset V) (j : ℕ) :
    jetCoeff s (sqfreeMonomial k e) j =
      ∑ α ∈ jetTupleFinset s e j, jetIndexedMonomial k e α := by
  classical
  induction e using Finset.induction_on generalizing j with
  | empty => rw [sqfreeMonomial_empty, jetCoeff_one, jetTupleFinset_empty]; split_ifs <;> simp
  | insert x e hx ih =>
    rw [sqfreeMonomial_insert hx, jetCoeff_X_mul]
    simp_rw [ih, Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.2 x p.1)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun p _ ↦ ?_)
    · rcases p with ⟨i, β⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_jetTupleFinset] at hp ⊢
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · rw [Finset.mem_insert, not_or] at hy; rw [Function.update_of_ne hy.1]; exact hp.2.1 y hy.2
      · rw [jetWeight_insert hx, Function.update_self, jetWeight_update_of_notMem hx, hp.2.2]; omega
    · rcases p₁ with ⟨i₁, β₁⟩; rcases p₂ with ⟨i₂, β₂⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_jetTupleFinset] at hp₁ hp₂
      have hi : i₁ = i₂ := by simpa using congr_fun heq x
      subst hi; refine Sigma.ext rfl (heq_of_eq (funext fun y ↦ ?_))
      by_cases hyx : y = x
      · subst hyx; exact (hp₁.2.1 y hx).trans (hp₂.2.1 y hx).symm
      · have hy := congr_fun heq y; rwa [Function.update_of_ne hyx, Function.update_of_ne hyx] at hy
    · rw [mem_jetTupleFinset] at hα
      have hw : jetWeight (insert x e) α = (α x : ℕ) + jetWeight e α := jetWeight_insert hx α
      refine ⟨⟨α x, Function.update α x 0⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_jetTupleFinset]
        refine ⟨by omega, ⟨fun y hy ↦ ?_, by rw [jetWeight_update_of_notMem hx]; omega⟩⟩
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [Function.update_of_ne hyx]; exact hα.1 y (by simp [hyx, hy])
      · ext y; by_cases hyx : y = x <;> [subst hyx; skip] <;> simp [*]
    · rcases p with ⟨i, β⟩; rw [jetIndexedMonomial_insert hx, Function.update_self]; congr 1
      refine (jetIndexedMonomial_congr fun y hy ↦ ?_).symm
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [hyx]

/-- Reindexed expansion of $(m_e)_{[j]}$ over assignments $f : e \to \{0, \dots, s\}$ of total
weight $j$. -/
theorem jetCoeff_sqfreeMonomial_eq_sum_pi [DecidableEq V] (s : ℕ) (e : Finset V) (j : ℕ) :
    jetCoeff s (sqfreeMonomial k e) j =
      ∑ f ∈ Finset.univ.filter (fun f : e → Fin (s + 1) ↦ ∑ x, (f x : ℕ) = j),
        ∏ x : e, MvPolynomial.X (x.1, f x) := by
  rw [jetCoeff_sqfreeMonomial]
  have hmap : jetTupleFinset s e j =
      (Finset.univ.filter (fun f : e → Fin (s + 1) ↦ ∑ x, (f x : ℕ) = j)).map
        (jetExtendZero s e) := by
    ext α
    simp only [mem_jetTupleFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hα ↦ ⟨fun x ↦ α x.1,
      (Finset.sum_coe_sort e (fun x ↦ (α x : ℕ))).trans ((jetWeight_def e α).symm.trans hα.2),
      funext fun x ↦ ?_⟩, fun ⟨f, hf, hEq⟩ ↦ hEq ▸
        ⟨fun _ hx ↦ jetExtendZero_of_notMem f hx, (jetWeight_jetExtendZero e f).trans hf⟩⟩
    by_cases hx : x ∈ e
    · exact jetExtendZero_of_mem _ hx
    · exact (jetExtendZero_of_notMem _ hx).trans (hα.1 x hx).symm
  rw [hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun f _ ↦ jetIndexedMonomial_jetExtendZero e f

/-- The $0$-th jet coefficient of $m_e$ equals $m_{e, 0} = \prod_{x \in e} X_{(x, 0)}$. -/
@[simp] theorem jetCoeff_sqfreeMonomial_zero (s : ℕ) (e : Finset V) :
    jetCoeff s (sqfreeMonomial k e) 0 = jetIndexedMonomial k e 0 := by
  rw [jetCoeff_sqfreeMonomial, jetTupleFinset_zero_right, Finset.sum_singleton]

/-- Vertex-splitting expansion of $(m_e)_{[j]}$ along $x \in e$ for $j \le s$:
$(m_e)_{[j]} = X_{(x, j)} \cdot m_{e \setminus \{x\}, 0} +
\sum_{i = 0}^{j - 1} X_{(x, i)} \cdot (m_{e \setminus \{x\}})_{[j - i]}$. -/
theorem jetCoeff_sqfreeMonomial_split_vertex [DecidableEq V] {s : ℕ} {e : Finset V} {x : V}
    (hx : x ∈ e) {j : ℕ} (hj : j ≤ s) :
    jetCoeff s (sqfreeMonomial k e) j =
      MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) * jetIndexedMonomial k (e.erase x) 0 +
        ∑ i : Fin j, MvPolynomial.X (x, ⟨i.1, by omega⟩) *
          jetCoeff s (sqfreeMonomial k (e.erase x)) (j - i.1) := by
  conv_lhs => rw [← Finset.insert_erase hx, sqfreeMonomial_insert (Finset.notMem_erase x e)]
  rw [jetCoeff_X_mul]
  let jFin : Fin (s + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hjmem : jFin ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ j) := by simp [jFin]
  rw [← Finset.add_sum_erase _ _ hjmem]; congr 1
  · simp [jFin]
  · refine (Finset.sum_bij (fun (i : Fin j) _ ↦ (⟨i.1, by omega⟩ : Fin (s + 1)))
      (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ i.2.ne (by simpa [jFin] using h), i.2.le⟩
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, Nat.lt_of_le_of_ne hi.2 fun h ↦ hi.1 (Fin.ext h)⟩, Finset.mem_univ _,
        Fin.eta i i.isLt⟩

end JetCoeffSqfreeMonomial

section GowardSmithRadical

open scoped BigOperators

/-- The squarefree jet monomial ideal $K_s(E) = \langle m_{e, \alpha} \mid e \in E,\,
w_e(\alpha) \le s \rangle \subseteq \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetSqfreeMonomialIdeal (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (E : Set (Finset V)) : Ideal (MvPolynomial (JetVar V s) k) :=
  Ideal.span { g | ∃ e ∈ E, ∃ α : V → Fin (s + 1),
    jetWeight e α ≤ s ∧ g = jetIndexedMonomial k e α }

/-- Definitional unfolding of `jetSqfreeMonomialIdeal` as an ideal span. -/
lemma jetSqfreeMonomialIdeal_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (E : Set (Finset V)) : jetSqfreeMonomialIdeal k s E = Ideal.span
      { g | ∃ e ∈ E, ∃ α : V → Fin (s + 1), jetWeight e α ≤ s ∧ g = jetIndexedMonomial k e α } :=
  rfl

/-- If $e \in E$ and $w_e(\alpha) \le s$, then $m_{e, \alpha} \in K_s(E)$. -/
lemma jetIndexedMonomial_mem_jetSqfreeMonomialIdeal {k : Type*} [CommSemiring k] {V : Type*}
    {s : ℕ} {E : Set (Finset V)} {e : Finset V} (he : e ∈ E) {α : V → Fin (s + 1)}
    (hw : jetWeight e α ≤ s) : jetIndexedMonomial k e α ∈ jetSqfreeMonomialIdeal k s E :=
  Ideal.subset_span ⟨e, he, α, hw, rfl⟩

/-- The squarefree jet monomial ideal of the empty family is $\bot$. -/
@[simp] theorem jetSqfreeMonomialIdeal_empty (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    jetSqfreeMonomialIdeal k s (∅ : Set (Finset V)) = ⊥ := by simp [jetSqfreeMonomialIdeal]

/-- The squarefree jet monomial ideal of a singleton family $\{e\}$ is spanned by $m_{e, \alpha}$
with $w_e(\alpha) \le s$. -/
@[grind =] theorem jetSqfreeMonomialIdeal_singleton (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (e : Finset V) : jetSqfreeMonomialIdeal k s ({e} : Set (Finset V)) =
      Ideal.span { g | ∃ α : V → Fin (s + 1), jetWeight e α ≤ s ∧ g = jetIndexedMonomial k e α } :=
  by simp [jetSqfreeMonomialIdeal]

/-- Monotonicity of $E \mapsto K_s(E)$ under inclusion of edge families. -/
theorem jetSqfreeMonomialIdeal_mono {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    {E₁ E₂ : Set (Finset V)} (h : E₁ ⊆ E₂) :
    jetSqfreeMonomialIdeal k s E₁ ≤ jetSqfreeMonomialIdeal k s E₂ :=
  Ideal.span_mono fun _ ⟨e, he, α, hw, hg⟩ ↦ ⟨e, h he, α, hw, hg⟩

/-- Additivity of $K_s$ across unions: $K_s(E_1 \cup E_2) = K_s(E_1) \sqcup K_s(E_2)$. -/
theorem jetSqfreeMonomialIdeal_union (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (E₁ E₂ : Set (Finset V)) : jetSqfreeMonomialIdeal k s (E₁ ∪ E₂) =
      jetSqfreeMonomialIdeal k s E₁ ⊔ jetSqfreeMonomialIdeal k s E₂ := by
  rw [jetSqfreeMonomialIdeal_def, jetSqfreeMonomialIdeal_def, jetSqfreeMonomialIdeal_def,
    ← Ideal.span_union]
  congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨e, he, α, hw, hg⟩ ↦ he.elim (fun h₁ ↦ Or.inl ⟨e, h₁, α, hw, hg⟩)
    (fun h₂ ↦ Or.inr ⟨e, h₂, α, hw, hg⟩),
    fun h ↦ h.elim (fun ⟨e, h₁, α, hw, hg⟩ ↦ ⟨e, Or.inl h₁, α, hw, hg⟩)
      (fun ⟨e, h₂, α, hw, hg⟩ ↦ ⟨e, Or.inr h₂, α, hw, hg⟩)⟩

/-- Realization of $K_s(E)$ as the squarefree monomial ideal $I(\{e_\alpha \mid e \in E,\,
w_e(\alpha) \le s\})$ in $\Bbbk[\mathcal{J}_s(V)]$. -/
theorem jetSqfreeMonomialIdeal_eq_sqfreeMonomialIdeal (k : Type*) [CommSemiring k] {V : Type*}
    (s : ℕ) (E : Set (Finset V)) : jetSqfreeMonomialIdeal k s E =
      sqfreeMonomialIdeal k { d | ∃ e ∈ E, ∃ α : V → Fin (s + 1),
        jetWeight e α ≤ s ∧ d = jetIndexedFinset e α } := by
  rw [jetSqfreeMonomialIdeal_def, sqfreeMonomialIdeal_def]
  congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨e, he, α, hw, hg⟩ ↦
    ⟨jetIndexedFinset e α, ⟨e, he, α, hw, rfl⟩, by rw [sqfreeMonomial_jetIndexedFinset, hg]⟩, ?_⟩
  rintro ⟨_, ⟨e, he, α, hw, rfl⟩, rfl⟩
  exact ⟨e, he, α, hw, sqfreeMonomial_jetIndexedFinset (k := k) e α⟩

/-- If $\alpha, \beta \in \mathcal{T}_s(e, j)$ satisfy $\beta \neq \alpha$, then
$\beta(x) < \alpha(x)$ for some $x \in e$. -/
lemma exists_lt_of_ne_of_mem_jetTupleFinset {V : Type*} {s : ℕ} {e : Finset V} {j : ℕ}
    {α β : V → Fin (s + 1)} (hα : α ∈ jetTupleFinset s e j) (hβ : β ∈ jetTupleFinset s e j)
    (hne : β ≠ α) : ∃ x ∈ e, β x < α x := by
  rw [mem_jetTupleFinset] at hα hβ; by_contra! hge
  have hge' : ∀ x ∈ e, (α x : ℕ) ≤ (β x : ℕ) := fun x hx ↦ hge x hx
  have hsum : ∑ x ∈ e, (α x : ℕ) = ∑ x ∈ e, (β x : ℕ) := by
    rw [← jetWeight_def, ← jetWeight_def, hα.2, hβ.2]
  have heq_on : ∀ x ∈ e, (α x : ℕ) = (β x : ℕ) := (Finset.sum_eq_sum_iff_of_le hge').mp hsum
  refine hne (funext fun x ↦ ?_)
  by_cases hx : x ∈ e
  · exact Fin.ext (heq_on x hx).symm
  · exact (hβ.1 x hx).trans (hα.1 x hx).symm

/-- Combinatorial exchange factorization: for $x \in e$,
$m_{e, \alpha} \cdot m_{e, \beta} = m_{e, \alpha[x \mapsto \beta(x)]} \cdot
(X_{(x, \alpha(x))} \cdot m_{e \setminus \{x\}, \beta})$. -/
lemma jetIndexedMonomial_mul_exchange {k : Type*} [CommSemiring k] {V : Type*} [DecidableEq V]
    {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) (α β : V → Fin (s + 1)) :
    jetIndexedMonomial k e α * jetIndexedMonomial k e β =
      jetIndexedMonomial k e (Function.update α x (β x)) *
        (MvPolynomial.X (x, α x) * jetIndexedMonomial k (e.erase x) β) := by
  have hins (γ : V → Fin (s + 1)) : jetIndexedMonomial k e γ =
      MvPolynomial.X (x, γ x) * jetIndexedMonomial k (e.erase x) γ := by
    conv_lhs => rw [← Finset.insert_erase hx]
    exact jetIndexedMonomial_insert (Finset.notMem_erase x e) γ
  rw [hins α, hins β, hins (Function.update α x (β x)), Function.update_self,
    jetIndexedMonomial_congr (e := e.erase x) fun y hy ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hy) (β x) α]
  ring

/-- Over any commutative semiring $\Bbbk$, $\mathcal{J}_s(I(E)) \subseteq K_s(E)$. -/
theorem jetIdeal_sqfreeMonomialIdeal_le {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    (E : Set (Finset V)) :
    jetIdeal s (sqfreeMonomialIdeal k E) ≤ jetSqfreeMonomialIdeal k s E := by
  rw [sqfreeMonomialIdeal_def, jetIdeal_span, Ideal.span_le]
  rintro _ ⟨_, ⟨e, he, rfl⟩, j, hj, rfl⟩; rw [jetCoeff_sqfreeMonomial]
  exact Submodule.sum_mem _ fun α hα ↦
    jetIndexedMonomial_mem_jetSqfreeMonomialIdeal he ((mem_jetTupleFinset.mp hα).2 ▸ hj)

/-- Over any commutative ring $\Bbbk$, $K_s(E) \subseteq \sqrt{\mathcal{J}_s(I(E))}$. -/
theorem jetSqfreeMonomialIdeal_le_radical_jetIdeal {k : Type*} [CommRing k] {V : Type*} (s : ℕ)
    (E : Set (Finset V)) :
    jetSqfreeMonomialIdeal k s E ≤ (jetIdeal s (sqfreeMonomialIdeal k E)).radical := by
  classical
  rw [jetSqfreeMonomialIdeal_def, Ideal.span_le]; rintro _ ⟨e, he, α, hw, rfl⟩
  suffices h : ∀ j ≤ s, ∀ β : V → Fin (s + 1), jetWeight e β = j →
      jetIndexedMonomial k e β ∈ (jetIdeal s (sqfreeMonomialIdeal k E)).radical from
    h (jetWeight e α) hw α rfl
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj β hβw
    let J := (jetIdeal s (sqfreeMonomialIdeal k E)).radical
    let α₀ := jetRestrictZero e β
    rw [← jetIndexedMonomial_jetRestrictZero e β]
    have hα₀_mem : α₀ ∈ jetTupleFinset s e j := by
      simpa [α₀, hβw] using jetRestrictZero_mem_jetTupleFinset e β
    refine Ideal.radical_isRadical _ ⟨2, ?_⟩
    have hcoeff_mem : jetCoeff s (sqfreeMonomial k e) j ∈ J :=
      Ideal.le_radical (jetCoeff_mem_jetIdeal_of_mem s
        (sqfreeMonomial_mem_sqfreeMonomialIdeal he) hj)
    have hsum : jetCoeff s (sqfreeMonomial k e) j = jetIndexedMonomial k e α₀ +
        ∑ γ ∈ (jetTupleFinset s e j).erase α₀, jetIndexedMonomial k e γ := by
      rw [jetCoeff_sqfreeMonomial, ← Finset.add_sum_erase _ _ hα₀_mem]
    have hsq : jetIndexedMonomial k e α₀ ^ 2 =
        jetIndexedMonomial k e α₀ * jetCoeff s (sqfreeMonomial k e) j -
          ∑ γ ∈ (jetTupleFinset s e j).erase α₀,
            jetIndexedMonomial k e α₀ * jetIndexedMonomial k e γ := by
      rw [hsum, mul_add, Finset.mul_sum, sq, add_sub_cancel_right]
    rw [hsq]
    refine J.sub_mem (Ideal.mul_mem_left J _ hcoeff_mem) (Submodule.sum_mem J fun γ hγ ↦ ?_)
    obtain ⟨x, hxe, hlt⟩ := exists_lt_of_ne_of_mem_jetTupleFinset hα₀_mem
      (Finset.mem_erase.mp hγ).2 (Finset.mem_erase.mp hγ).1
    rw [jetIndexedMonomial_mul_exchange hxe α₀ γ]
    have hw_add := jetWeight_update_add hxe α₀ (γ x)
    have hα₀w : jetWeight e α₀ = j := (mem_jetTupleFinset.mp hα₀_mem).2
    have hw_lt : jetWeight e (Function.update α₀ x (γ x)) < j := by omega
    exact Ideal.mul_mem_right _ J
      (ih _ hw_lt (hw_lt.le.trans hj) (Function.update α₀ x (γ x)) rfl)

/-- Over any commutative ring $\Bbbk$, $\sqrt{\mathcal{J}_s(I(E))} = \sqrt{K_s(E)}$. -/
theorem radical_jetIdeal_sqfreeMonomialIdeal {k : Type*} [CommRing k] {V : Type*} (s : ℕ)
    (E : Set (Finset V)) :
    (jetIdeal s (sqfreeMonomialIdeal k E)).radical = (jetSqfreeMonomialIdeal k s E).radical :=
  le_antisymm (Ideal.radical_mono (jetIdeal_sqfreeMonomialIdeal_le s E))
    (Ideal.radical_le_radical_iff.mpr (jetSqfreeMonomialIdeal_le_radical_jetIdeal s E))

/-- Over a reduced commutative ring $\Bbbk$, the squarefree jet monomial ideal $K_s(E)$ is
radical. -/
theorem isRadical_jetSqfreeMonomialIdeal {k : Type*} [CommRing k] [_root_.IsReduced k]
    {V : Type*} (s : ℕ) (E : Set (Finset V)) : (jetSqfreeMonomialIdeal k s E).IsRadical := by
  rw [jetSqfreeMonomialIdeal_eq_sqfreeMonomialIdeal]; exact isRadical_sqfreeMonomialIdeal _

/-- Over a reduced commutative ring $\Bbbk$, $\sqrt{K_s(E)} = K_s(E)$. -/
@[simp] lemma radical_jetSqfreeMonomialIdeal {k : Type*} [CommRing k] [_root_.IsReduced k]
    {V : Type*} (s : ℕ) (E : Set (Finset V)) :
    (jetSqfreeMonomialIdeal k s E).radical = jetSqfreeMonomialIdeal k s E :=
  (isRadical_jetSqfreeMonomialIdeal s E).radical

/-- Goward–Smith radical theorem: over any reduced commutative ring $\Bbbk$,
$\sqrt{\mathcal{J}_s(I(E))} = K_s(E)$. -/
@[simp] theorem radical_jetIdeal_sqfreeMonomialIdeal_eq {k : Type*} [CommRing k]
    [_root_.IsReduced k] {V : Type*} (s : ℕ) (E : Set (Finset V)) :
    (jetIdeal s (sqfreeMonomialIdeal k E)).radical = jetSqfreeMonomialIdeal k s E := by
  rw [radical_jetIdeal_sqfreeMonomialIdeal, radical_jetSqfreeMonomialIdeal]

end GowardSmithRadical

section MonomialJetScheme

open CategoryTheory Opposite
open scoped BigOperators

universe u

/-- The Goward–Smith affine monomial jet scheme
$Z_s(E) = \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)] / K_s(E))$ of order $s$. -/
@[expose] noncomputable def monomialJetScheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : Scheme.{u} :=
  Spec (.of (MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s E))

/-- Definitional unfolding of `monomialJetScheme` as a prime spectrum. -/
lemma monomialJetScheme_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) (E : Set (Finset V)) :
    monomialJetScheme k V s E =
      Spec (.of (MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s E)) := rfl

/-- Structure morphism $Z_s(E) \longrightarrow \mathrm{Spec}(\Bbbk)$ of `monomialJetScheme`. -/
@[expose] noncomputable def monomialJetSchemeOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : monomialJetScheme k V s E ⟶ Spec (.of k) :=
  Spec.algebraMap k (MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s E)

/-- Definitional unfolding of `monomialJetSchemeOver` as `Spec.algebraMap`. -/
lemma monomialJetSchemeOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : monomialJetSchemeOver k V s E =
      Spec.algebraMap k (MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s E) := rfl

/-- Canonical closed immersion $Z_s(E) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ cut
out by $K_s(E)$. -/
@[expose] noncomputable def monomialJetSchemeClosedImmersion (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (E : Set (Finset V)) :
    monomialJetScheme k V s E ⟶ Spec (.of (MvPolynomial (JetVar V s) k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetSqfreeMonomialIdeal k s E)))

/-- Definitional unfolding of `monomialJetSchemeClosedImmersion` via `Ideal.Quotient.mk`. -/
lemma monomialJetSchemeClosedImmersion_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : monomialJetSchemeClosedImmersion k V s E =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetSqfreeMonomialIdeal k s E))) := rfl

/-- `monomialJetSchemeClosedImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionMonomialJetScheme (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (E : Set (Finset V)) : IsClosedImmersion (monomialJetSchemeClosedImmersion k V s E) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed immersion $Z_s(E) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ commutes
with the structure morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)] lemma monomialJetSchemeClosedImmersion_comp_over (k : Type u) [CommRing k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) :
    monomialJetSchemeClosedImmersion k V s E ≫ Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      monomialJetSchemeOver k V s E := by
  dsimp only [monomialJetScheme, monomialJetSchemeClosedImmersion, monomialJetSchemeOver,
    Spec.algebraMap]
  rw [← Spec.map_comp]; rfl

/-- Canonical comparison morphism $\nu_{s, E} : Z_s(E) \longrightarrow J_s(I(E))$ induced by
$\mathcal{J}_s(I(E)) \subseteq K_s(E)$. -/
@[expose] noncomputable def monomialJetComparison (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) :
    monomialJetScheme k V s E ⟶ jetScheme k V s (sqfreeMonomialIdeal k E) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_le s E)))

/-- Definitional unfolding of `monomialJetComparison` via `Ideal.Quotient.factor`. -/
lemma monomialJetComparison_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : monomialJetComparison k V s E =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_le s E))) :=
  rfl

/-- `monomialJetComparison` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionMonomialJetComparison (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (E : Set (Finset V)) : IsClosedImmersion (monomialJetComparison k V s E) :=
  IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (jetIdeal_sqfreeMonomialIdeal_le s E))

/-- The comparison morphism $\nu_{s, E} : Z_s(E) \to J_s(I(E))$ is compatible with the ambient
closed immersions into $\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[reassoc (attr := simp)] lemma monomialJetComparison_comp_closedImmersion (k : Type u) [CommRing k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) :
    monomialJetComparison k V s E ≫ jetSchemeClosedImmersion k V s (sqfreeMonomialIdeal k E) =
      monomialJetSchemeClosedImmersion k V s E := by
  rw [monomialJetComparison_def, jetSchemeClosedImmersion_def, monomialJetSchemeClosedImmersion_def]
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]

/-- The comparison morphism $\nu_{s, E} : Z_s(E) \to J_s(I(E))$ commutes with the structure
morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)] lemma monomialJetComparison_comp_over (k : Type u) [CommRing k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) :
    monomialJetComparison k V s E ≫ jetSchemeOver k V s (sqfreeMonomialIdeal k E) =
      monomialJetSchemeOver k V s E := by
  rw [← jetSchemeClosedImmersion_comp_over, ← Category.assoc,
    monomialJetComparison_comp_closedImmersion, monomialJetSchemeClosedImmersion_comp_over]

/-- Canonical Zariski homeomorphism $Z_s(E) \simeq_{\mathrm{top}} J_s(I(E))$ induced by
`monomialJetComparison`. -/
@[expose] noncomputable def monomialJetHomeomorph (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) :
    monomialJetScheme k V s E ≃ₜ jetScheme k V s (sqfreeMonomialIdeal k E) :=
  let π := Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_le (k := k) s E)
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (jetIdeal_sqfreeMonomialIdeal_le s E)
  have hker : ∀ p : PrimeSpectrum (JetQuotAlg k V s (sqfreeMonomialIdeal k E)),
      RingHom.ker π ≤ p.asIdeal := fun p z hz ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    obtain ⟨n, hn⟩ := jetSqfreeMonomialIdeal_le_radical_jetIdeal s E hz
    refine p.isPrime.mem_of_pow_mem n ?_
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]; exact p.asIdeal.zero_mem
  have hprime : ∀ p : PrimeSpectrum (JetQuotAlg k V s (sqfreeMonomialIdeal k E)),
      (p.asIdeal.map π).IsPrime := fun p ↦ by
    have : p.asIdeal.IsPrime := p.isPrime
    exact Ideal.map_isPrime_of_surjective hsurj (hker p)
  Equiv.toHomeomorphOfIsInducing
    { toFun := monomialJetComparison k V s E
      invFun := fun p ↦ ⟨p.asIdeal.map π, hprime p⟩
      left_inv := fun q ↦ by
        have hq : monomialJetComparison k V s E q = PrimeSpectrum.comap π q :=
          Spec.map_apply (CommRingCat.ofHom π) q
        rw [hq]; exact PrimeSpectrum.ext (q.asIdeal.map_comap_of_surjective π hsurj)
      right_inv := fun p ↦ by
        let q : monomialJetScheme k V s E := ⟨p.asIdeal.map π, hprime p⟩
        have hq : monomialJetComparison k V s E q = PrimeSpectrum.comap π q :=
          Spec.map_apply (CommRingCat.ofHom π) q
        change monomialJetComparison k V s E q = p; rw [hq]
        exact PrimeSpectrum.ext
          ((p.asIdeal.comap_map_of_surjective π hsurj).trans (sup_eq_left.mpr (hker p))) }
    (monomialJetComparison k V s E).isClosedEmbedding.isInducing

/-- The forward map of `monomialJetHomeomorph` agrees with `monomialJetComparison`. -/
@[simp, grind =] lemma monomialJetHomeomorph_apply (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) (x : monomialJetScheme k V s E) :
    monomialJetHomeomorph k V s E x = monomialJetComparison k V s E x := rfl

/-- The inverse map of `monomialJetHomeomorph` pushes prime ideals forward along the quotient
factor map. -/
@[simp, grind =] lemma monomialJetHomeomorph_symm_apply (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (E : Set (Finset V)) (p : jetScheme k V s (sqfreeMonomialIdeal k E)) :
    ((monomialJetHomeomorph k V s E).symm p).asIdeal =
      p.asIdeal.map (Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_le s E)) := rfl

/-- The comparison closed immersion $\nu_{s, E} : Z_s(E) \to J_s(I(E))$ is surjective on underlying
topological spaces. -/
theorem surjective_monomialJetComparison (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) : Surjective (monomialJetComparison k V s E) :=
  ⟨(monomialJetHomeomorph k V s E).surjective⟩

attribute [instance] surjective_monomialJetComparison

/-- Over a reduced commutative ring $\Bbbk$, `monomialJetScheme` is a reduced scheme. -/
@[expose] instance instIsReducedMonomialJetScheme (k : Type u) [CommRing k] [_root_.IsReduced k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) : IsReduced (monomialJetScheme k V s E) :=
  (affine_isReduced_iff _).mpr ((Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_jetSqfreeMonomialIdeal s E))

/-- Universal reduced-scheme factorization: for any reduced scheme $Y$, post-composition with
`monomialJetComparison` defines a bijection $(Y \longrightarrow Z_s(E)) \simeq
(Y \longrightarrow J_s(I(E)))$. -/
@[expose] noncomputable def monomialJetFactorEquiv (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) (Y : Scheme.{u}) [IsReduced Y] :
    (Y ⟶ monomialJetScheme k V s E) ≃ (Y ⟶ jetScheme k V s (sqfreeMonomialIdeal k E)) :=
  let A := JetQuotAlg k V s (sqfreeMonomialIdeal k E)
  let B := MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s E
  let S := (Scheme.Γ.rightOp.obj Y).unop
  have : _root_.IsReduced S := inferInstanceAs (_root_.IsReduced Γ(Y, ⊤))
  let π := Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_le (k := k) s E)
  let adjA := ΓSpec.adjunction.homEquiv Y (op (CommRingCat.of A))
  let adjB := ΓSpec.adjunction.homEquiv Y (op (CommRingCat.of B))
  let liftHom (f : Y ⟶ jetScheme k V s (sqfreeMonomialIdeal k E)) : B →+* S :=
    Ideal.Quotient.lift (jetSqfreeMonomialIdeal k s E)
      (((adjA.symm f).unop.hom).comp (Ideal.Quotient.mk (jetIdeal s (sqfreeMonomialIdeal k E))))
      fun r hr ↦ by
        obtain ⟨n, hn⟩ := jetSqfreeMonomialIdeal_le_radical_jetIdeal s E hr
        refine isNilpotent_iff_eq_zero.mp ⟨n, ?_⟩
        rw [RingHom.comp_apply, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn,
          map_zero]
  { toFun := fun g ↦ g ≫ monomialJetComparison k V s E
    invFun := fun f ↦ adjB (op (CommRingCat.ofHom (liftHom f)))
    left_inv := fun g ↦ by
      apply adjB.symm.injective; apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext
      rw [Equiv.symm_apply_apply]
      have hnat := congrArg (fun h ↦ h.unop.hom)
        (ΓSpec.adjunction.homEquiv_naturality_right_symm
          (g : Y ⟶ Scheme.Spec.obj (op (CommRingCat.of B))) (CommRingCat.ofHom π).op)
      refine RingHom.ext fun z ↦ ?_; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change liftHom (g ≫ monomialJetComparison k V s E) (Ideal.Quotient.mk _ r) = _
      dsimp only [liftHom]; rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
      exact RingHom.congr_fun hnat (Ideal.Quotient.mk _ r)
    right_inv := fun f ↦ by
      apply adjA.symm.injective; apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext
      have hnat := congrArg (fun h ↦ h.unop.hom)
        (ΓSpec.adjunction.homEquiv_naturality_right_symm
          (adjB (op (CommRingCat.ofHom (liftHom f)))) (CommRingCat.ofHom π).op)
      change (adjA.symm (adjB (op (CommRingCat.ofHom (liftHom f))) ≫
        Scheme.Spec.map (CommRingCat.ofHom π).op)).unop.hom = (adjA.symm f).unop.hom
      rw [hnat]
      have hB : (adjB.symm (adjB (op (CommRingCat.ofHom (liftHom f))))).unop.hom = liftHom f :=
        congrArg (fun h ↦ h.unop.hom) (adjB.left_inv (op (CommRingCat.ofHom (liftHom f))))
      refine RingHom.ext fun z ↦ ?_; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change ((CommRingCat.ofHom π ≫
          (adjB.symm (adjB (op (CommRingCat.ofHom (liftHom f))))).unop).hom)
        (Ideal.Quotient.mk _ r) = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, hB]; rfl }

/-- The forward map of `monomialJetFactorEquiv` post-composes with `monomialJetComparison`. -/
@[simp, grind =] lemma monomialJetFactorEquiv_apply (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) (Y : Scheme.{u}) [IsReduced Y] (g : Y ⟶ monomialJetScheme k V s E) :
    monomialJetFactorEquiv k V s E Y g = g ≫ monomialJetComparison k V s E := rfl

/-- Post-composing the reduced-scheme factorization with `monomialJetComparison` recovers the
original morphism. -/
@[reassoc (attr := simp)] lemma monomialJetFactorEquiv_symm_comp (k : Type u) [CommRing k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) (Y : Scheme.{u}) [IsReduced Y]
    (f : Y ⟶ jetScheme k V s (sqfreeMonomialIdeal k E)) :
    (monomialJetFactorEquiv k V s E Y).symm f ≫ monomialJetComparison k V s E = f :=
  (monomialJetFactorEquiv k V s E Y).right_inv f

/-- Every morphism from a reduced scheme $Y$ into $J_s(I(E))$ factors uniquely through
`monomialJetComparison`. -/
theorem existsUnique_comp_monomialJetComparison (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (E : Set (Finset V)) {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ jetScheme k V s (sqfreeMonomialIdeal k E)) :
    ∃! g : Y ⟶ monomialJetScheme k V s E, g ≫ monomialJetComparison k V s E = f :=
  (monomialJetFactorEquiv k V s E Y).bijective.existsUnique f

/-- Over a reduced commutative ring $\Bbbk$, `monomialJetComparison` is an isomorphism of schemes
if and only if $J_s(I(E))$ is reduced. -/
theorem isIso_monomialJetComparison_iff_isReduced (k : Type u) [CommRing k] [_root_.IsReduced k]
    (V : Type u) (s : ℕ) (E : Set (Finset V)) :
    IsIso (monomialJetComparison k V s E) ↔
      IsReduced (jetScheme k V s (sqfreeMonomialIdeal k E)) :=
  ⟨fun _ ↦ isReduced_of_isOpenImmersion (inv (monomialJetComparison k V s E)),
    fun _ ↦ isIso_of_isClosedImmersion_of_surjective (monomialJetComparison k V s E)⟩

/-- Over a reduced commutative ring $\Bbbk$, the $0$-th order comparison morphism
$\nu_{0, E} : Z_0(E) \to J_0(I(E))$ is an isomorphism of schemes. -/
theorem isIso_monomialJetComparison_zero (k : Type u) [CommRing k] [_root_.IsReduced k]
    (V : Type u) (E : Set (Finset V)) : IsIso (monomialJetComparison k V 0 E) := by
  rw [isIso_monomialJetComparison_iff_isReduced]
  have hiso : jetScheme k V 0 (sqfreeMonomialIdeal k E) ≅ monomialSubscheme k V E :=
    monomialSubscheme_def k V E ▸ jetSchemeZeroIso k V (sqfreeMonomialIdeal k E)
  exact isReduced_of_isOpenImmersion hiso.hom

/-- Canonical isomorphism of schemes $Z_s(\emptyset) \cong
\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[expose] noncomputable def monomialJetSchemeEmptyIso (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) : monomialJetScheme k V s ∅ ≅ Spec (.of (MvPolynomial (JetVar V s) k)) :=
  let e : (MvPolynomial (JetVar V s) k ⧸ jetSqfreeMonomialIdeal k s (∅ : Set (Finset V))) ≃ₐ[k]
      MvPolynomial (JetVar V s) k :=
    (Ideal.quotientEquivAlgOfEq k (jetSqfreeMonomialIdeal_empty k (V := V) s)).trans
      (AlgEquiv.quotientBot k (MvPolynomial (JetVar V s) k))
  { hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.toRingHom)
    hom_inv_id := by
      dsimp only [monomialJetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm_apply_apply x))
    inv_hom_id := by
      dsimp only [monomialJetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.apply_symm_apply x)) }

/-- The empty-family isomorphism $Z_s(\emptyset) \cong \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$
commutes with the structure morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)] lemma monomialJetSchemeEmptyIso_hom_comp_over (k : Type u) [CommRing k]
    (V : Type u) (s : ℕ) :
    (monomialJetSchemeEmptyIso k V s).hom ≫ Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      monomialJetSchemeOver k V s ∅ := by
  dsimp only [monomialJetScheme, monomialJetSchemeEmptyIso, monomialJetSchemeOver, Spec.algebraMap]
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
    (((Ideal.quotientEquivAlgOfEq k (jetSqfreeMonomialIdeal_empty k (V := V) s)).trans
      (AlgEquiv.quotientBot k (MvPolynomial (JetVar V s) k))).symm).commutes c))

/-- Over any commutative ring $\Bbbk$ and finite variable index type $V$,
$Z_s(\emptyset) \longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth of relative dimension
$|V|(s + 1)$. -/
theorem smoothOfRelativeDimension_monomialJetSchemeOver_empty (k : Type u) [CommRing k]
    (V : Type u) [Finite V] (s : ℕ) :
    SmoothOfRelativeDimension (Nat.card V * (s + 1)) (monomialJetSchemeOver k V s ∅) := by
  rw [← monomialJetSchemeEmptyIso_hom_comp_over k V s]
  have hcard : Nat.card V * (s + 1) = 0 + Nat.card (V × Fin (s + 1)) := by simp [Nat.card_prod]
  rw [hcard]; infer_instance

/-- Over any commutative ring $\Bbbk$ and finite variable index type $V$,
$Z_s(\emptyset) \longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth. -/
theorem smooth_monomialJetSchemeOver_empty (k : Type u) [CommRing k] (V : Type u) [Finite V]
    (s : ℕ) : Smooth (monomialJetSchemeOver k V s ∅) :=
  have := smoothOfRelativeDimension_monomialJetSchemeOver_empty k V s
  SmoothOfRelativeDimension.smooth (Nat.card V * (s + 1)) _

/-- Over any nontrivial commutative ring $\Bbbk$, if $e \subseteq V$ is a finite subset with
$|e| > 1$, then the first-jet ideal $\mathcal{J}_1(\langle m_e \rangle)$ is not radical. -/
theorem not_isRadical_jetIdeal_one_of_one_lt_card {k : Type*} [CommRing k] [Nontrivial k]
    {V : Type*} {e : Finset V} (he : 1 < e.card) :
    ¬ (jetIdeal 1 (Ideal.span {sqfreeMonomial k e})).IsRadical := by
  classical
  intro hrad; obtain ⟨x, hxe, y, hye, hxy⟩ := Finset.one_lt_card.mp he
  let α : V → Fin 2 := fun v ↦ if v = y then 1 else 0
  have hw : jetWeight e α ≤ 1 := by
    rw [jetWeight_def]
    have hsum : (∑ v ∈ e, (if v = y then (1 : Fin 2) else 0 : Fin 2).val) = 1 := by
      rw [← Finset.add_sum_erase _ _ hye]
      have hzero : ∑ v ∈ e.erase y, (if v = y then (1 : Fin 2) else 0 : Fin 2).val = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
      simp [hzero]
    exact hsum.le
  have hmem : jetIndexedMonomial k e α ∈ jetIdeal 1 (Ideal.span {sqfreeMonomial k e}) := by
    rw [← hrad.radical, ← sqfreeMonomialIdeal_singleton]
    exact jetSqfreeMonomialIdeal_le_radical_jetIdeal 1 {e}
      (jetIndexedMonomial_mem_jetSqfreeMonomialIdeal (Set.mem_singleton e) hw)
  let I₂ : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
  let tbar : JetTruncAlg k 1 := Ideal.Quotient.mk I₂ Polynomial.X
  have ht_sq : tbar * tbar = 0 := by
    change Ideal.Quotient.mk I₂ (Polynomial.X * Polynomial.X) = 0
    rw [← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have ht_ne : tbar ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 : jetTruncAlgCoeff k (le_rfl : 1 ≤ 1) tbar = 1 := by simp [tbar, I₂]
    rw [h0, map_zero] at h1; exact h1.symm)
  let evalFun : JetVar V 1 → JetTruncAlg k 1 := fun p ↦
    if p.1 = x then (if p.2 = 0 then tbar else -1)
    else if p.1 = y then (if p.2 = 0 then tbar else 1)
    else (if p.2 = 0 then 1 else 0)
  let ψ : MvPolynomial (JetVar V 1) k →ₐ[k] JetTruncAlg k 1 := MvPolynomial.aeval evalFun
  let e' : Finset V := (e.erase x).erase y
  have hmon_eq : sqfreeMonomial k e =
      (MvPolynomial.X x * MvPolynomial.X y) * sqfreeMonomial k e' := by
    have hy_mem_ex : y ∈ e.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hye⟩
    have hx_not_e' : x ∉ insert y e' := by simp [e', hxy]
    have hy_not_e' : y ∉ e' := Finset.notMem_erase y (e.erase x)
    have he_eq : e = insert x (insert y e') := by
      rw [Finset.insert_erase hy_mem_ex, Finset.insert_erase hxe]
    rw [he_eq, sqfreeMonomial_insert hx_not_e', sqfreeMonomial_insert hy_not_e', mul_assoc]
  have hxy0 : ψ (jetCoeff 1 (MvPolynomial.X x * MvPolynomial.X y) 0) = 0 := by
    rw [jetCoeff_mul_zero, jetCoeff_X_of_le 1 x (Nat.zero_le 1),
      jetCoeff_X_of_le 1 y (Nat.zero_le 1), map_mul]
    have hx0 : ψ (MvPolynomial.X (x, ⟨0, by omega⟩)) = tbar := by simp [ψ, evalFun]
    have hy0 : ψ (MvPolynomial.X (y, ⟨0, by omega⟩)) = tbar := by simp [ψ, evalFun, hxy.symm]
    rw [hx0, hy0, ht_sq]
  have hxy1 : ψ (jetCoeff 1 (MvPolynomial.X x * MvPolynomial.X y) 1) = 0 := by
    rw [jetCoeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self]
    rw [jetCoeff_X_of_le 1 x (Nat.zero_le 1), jetCoeff_X_of_le 1 y le_rfl,
      jetCoeff_X_of_le 1 x le_rfl, jetCoeff_X_of_le 1 y (Nat.zero_le 1), map_add, map_mul, map_mul]
    have hx0 : ψ (MvPolynomial.X (x, ⟨0, by omega⟩)) = tbar := by simp [ψ, evalFun]
    have hy1 : ψ (MvPolynomial.X (y, ⟨1, by omega⟩)) = 1 := by simp [ψ, evalFun, hxy.symm]
    have hx1 : ψ (MvPolynomial.X (x, ⟨1, by omega⟩)) = -1 := by simp [ψ, evalFun]
    have hy0 : ψ (MvPolynomial.X (y, ⟨0, by omega⟩)) = tbar := by simp [ψ, evalFun, hxy.symm]
    rw [hx0, hy1, hx1, hy0]; ring
  have hkill : ∀ g ∈ jetIdeal 1 (Ideal.span {sqfreeMonomial k e}), ψ g = 0 := fun g hg ↦ by
    rw [jetIdeal_span] at hg
    refine Submodule.span_induction ?_ (map_zero ψ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hg
    rintro _ ⟨_, rfl, j, hj, rfl⟩; rw [hmon_eq]
    interval_cases j
    · rw [jetCoeff_mul_zero, map_mul, hxy0, zero_mul]
    · rw [jetCoeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, map_add, map_mul, hxy0, hxy1, zero_mul, add_zero]
  have hval : ψ (jetIndexedMonomial k e α) = tbar := by
    rw [jetIndexedMonomial_def, map_prod, ← Finset.mul_prod_erase _ _ hxe]
    have hxval : ψ (MvPolynomial.X (x, α x)) = tbar := by simp [ψ, evalFun, α, hxy]
    have hrest : ∏ v ∈ e.erase x, ψ (MvPolynomial.X (v, α v)) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        have hvx : v ≠ x := Finset.ne_of_mem_erase hv
        by_cases hvy : v = y <;> [subst hvy; skip] <;> simp [ψ, evalFun, α, *]
    rw [hxval, hrest, mul_one]
  exact ht_ne (hval.symm.trans (hkill _ hmem))

/-- Over any nontrivial commutative ring $\Bbbk$, if $e \subseteq V$ is a finite subset with
$|e| > 1$, then the first-jet scheme $J_1(\langle m_e \rangle)$ is not reduced. -/
theorem not_isReduced_jetScheme_one_of_one_lt_card (k : Type u) [CommRing k] [Nontrivial k]
    (V : Type u) {e : Finset V} (he : 1 < e.card) :
    ¬ IsReduced (jetScheme k V 1 (Ideal.span {sqfreeMonomial k e})) := by
  rw [jetScheme_def, affine_isReduced_iff, ← Ideal.isRadical_iff_quotient_reduced]
  exact not_isRadical_jetIdeal_one_of_one_lt_card he

/-- Over any nontrivial reduced commutative ring $\Bbbk$, if $e \subseteq V$ is a finite subset
with $|e| > 1$, then the comparison morphism $\nu_{1, \{e\}} : Z_1(\{e\}) \to J_1(I(\{e\}))$ is
not an isomorphism of schemes. -/
theorem not_isIso_monomialJetComparison_one_of_one_lt_card (k : Type u) [CommRing k]
    [_root_.IsReduced k] [Nontrivial k] (V : Type u) {e : Finset V} (he : 1 < e.card) :
    ¬ IsIso (monomialJetComparison k V 1 {e}) := by
  rw [isIso_monomialJetComparison_iff_isReduced, sqfreeMonomialIdeal_singleton]
  exact not_isReduced_jetScheme_one_of_one_lt_card k V he

end MonomialJetScheme

end PaperLib.AlgebraicGeometry
