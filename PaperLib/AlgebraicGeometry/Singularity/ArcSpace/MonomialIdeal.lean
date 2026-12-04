/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Squarefree Monomial Ideals, Coordinate Linear Ideals, and Affine Monomial Subschemes

For a commutative semiring $\Bbbk$ and variable index type $V$, each finite subset $e \subseteq V$
determines the squarefree monomial $m_e = \prod_{x \in e} X_x \in \Bbbk[V]$, and each family $E$ of
finite subsets of $V$ determines the squarefree monomial ideal $I(E) = \langle m_e \mid e \in E
\rangle \subseteq \Bbbk[V]$ and clutter predicate
`PaperLib.AlgebraicGeometry.IsSquarefreeSystem`. Via the variable-restriction endomorphism
$\rho_S : \Bbbk[V] \toₐ[\Bbbk] \Bbbk[V]$, $I(E)$ is radical over any reduced commutative ring
$\Bbbk$.

For any index type $\sigma$ and finite subset $W \subseteq \sigma$, we define the coordinate
variable ideal $I_{\mathrm{coord}}(W) = \langle X_p \mid p \in W \rangle \subseteq \Bbbk[\sigma]$
and construct $\Bbbk[\sigma] / I_{\mathrm{coord}}(W) \simeqₐ[\Bbbk] \Bbbk[\sigma \setminus W]$
from explicit forward and inverse $\Bbbk$-algebra homomorphisms, deducing primality over integral
domains, radicality over reduced rings, and non-membership of disjoint squarefree monomials. Over a
commutative ring $\Bbbk$, passing to prime spectra yields the affine squarefree monomial subscheme
$X(E) = \mathrm{Spec}(\Bbbk[V] / I(E))$ and affine coordinate linear subscheme
$L_{\mathrm{coord}}(W) = \mathrm{Spec}(\Bbbk[\sigma] / I_{\mathrm{coord}}(W))$, their closed
immersions, contravariant functoriality, complementary polynomial spectrum isomorphism,
reducedness, smoothness for finite index types, and ideal-containment factorization criterion.

## Main definitions

- `PaperLib.AlgebraicGeometry.IsSquarefreeSystem`, `PaperLib.AlgebraicGeometry.sqfreeMonomial`,
  `PaperLib.AlgebraicGeometry.sqfreeMonomialIdeal`, `PaperLib.AlgebraicGeometry.killComplHom`:
  clutters, squarefree monomials, squarefree monomial ideals, and variable-restriction
  endomorphisms.
- `PaperLib.AlgebraicGeometry.coordIdeal`, `PaperLib.AlgebraicGeometry.coordEvalCompl`,
  `PaperLib.AlgebraicGeometry.coordToComplAlgHom`,
  `PaperLib.AlgebraicGeometry.coordFromComplAlgHom`,
  `PaperLib.AlgebraicGeometry.coordQuotAlgEquiv`: coordinate variable ideals and complementary
  polynomial quotient isomorphism.
- `PaperLib.AlgebraicGeometry.monomialSubscheme`,
  `PaperLib.AlgebraicGeometry.monomialSubschemeOver`,
  `PaperLib.AlgebraicGeometry.monomialSubschemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.monomialSubschemeEmptyIso`: affine squarefree monomial subschemes
  $X(E)$ over $\mathrm{Spec}(\Bbbk)$, closed immersions, and empty-family isomorphism.
- `PaperLib.AlgebraicGeometry.coordSubscheme`, `PaperLib.AlgebraicGeometry.coordSubschemeOver`,
  `PaperLib.AlgebraicGeometry.coordSubschemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.coordSubschemeMapOfSubset`,
  `PaperLib.AlgebraicGeometry.coordSubschemeComplIso`: affine coordinate linear subschemes
  $L_{\mathrm{coord}}(W)$, contravariant morphisms, and complementary spectrum isomorphism.

## Main results

- `PaperLib.AlgebraicGeometry.isRadical_sqfreeMonomialIdeal`,
  `PaperLib.AlgebraicGeometry.radical_sqfreeMonomialIdeal`: radicality of squarefree monomial
  ideals over reduced commutative rings.
- `PaperLib.AlgebraicGeometry.isPrime_coordIdeal`,
  `PaperLib.AlgebraicGeometry.isRadical_coordIdeal`,
  `PaperLib.AlgebraicGeometry.sqfreeMonomial_notMem_coordIdeal`: primality over integral domains,
  radicality over reduced rings, and disjoint squarefree monomial non-membership.
- `PaperLib.AlgebraicGeometry.instIsClosedImmersionMonomialSubscheme`,
  `PaperLib.AlgebraicGeometry.instIsReducedMonomialSubscheme`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_monomialSubschemeOver_empty`,
  `PaperLib.AlgebraicGeometry.smooth_monomialSubschemeOver_empty`: closed immersions, reducedness,
  and empty-family smoothness for $X(E)$.
- `PaperLib.AlgebraicGeometry.instIsClosedImmersionCoordSubscheme`,
  `PaperLib.AlgebraicGeometry.instIsClosedImmersionCoordSubschemeMapOfSubset`,
  `PaperLib.AlgebraicGeometry.instIsReducedCoordSubscheme`,
  `PaperLib.AlgebraicGeometry.instSmoothOfRelativeDimensionCoordSubschemeOver`,
  `PaperLib.AlgebraicGeometry.instSmoothCoordSubschemeOver`,
  `PaperLib.AlgebraicGeometry.le_coordIdeal_of_comp_closedImmersion`: closed immersions,
  reducedness, smoothness, and quotient closed-immersion factorization criterion for
  $L_{\mathrm{coord}}(W)$.

## References

* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Springer, 2005, Ch. 1,
  DOI `10.1007/b138602`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Springer, 2010, Ch. 1 (esp. Corollary 1.2.5),
  DOI `10.1007/978-0-85729-106-6`.
* R. A. Goward and K. E. Smith, *The Jet Scheme of a Monomial Scheme*, Comm. Algebra (2006),
  DOI `10.1080/00927870500454927`.

## Tags

squarefree monomial ideal, clutter, coordinate linear subscheme, closed immersion, radical ideal
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section Clutter

variable {V : Type*}

/-- A family $E$ of finite subsets of $V$ is a clutter if every $e \in E$ is nonempty and $E$ is an
antichain under inclusion. -/
@[expose] def IsSquarefreeSystem (E : Set (Finset V)) : Prop :=
  (∀ e ∈ E, e.Nonempty) ∧ IsAntichain (· ⊆ ·) E

/-- Unfolding equivalence for `IsSquarefreeSystem`. -/
@[grind =]
lemma isSquarefreeSystem_iff (E : Set (Finset V)) :
    IsSquarefreeSystem E ↔ (∀ e ∈ E, e.Nonempty) ∧ IsAntichain (· ⊆ ·) E := Iff.rfl

/-- Over any nontrivial vertex type $V$, there exists a nonempty clutter satisfying
`IsSquarefreeSystem`. -/
lemma exists_isSquarefreeSystem [Nontrivial V] :
    ∃ E : { E : Set (Finset V) // E.Nonempty }, IsSquarefreeSystem E.1 := by
  classical
  obtain ⟨x, y, _⟩ := exists_pair_ne V
  refine ⟨⟨{{x, y}}, Set.singleton_nonempty _⟩, ?_⟩
  rw [isSquarefreeSystem_iff]
  exact ⟨fun _ h ↦ h ▸ ⟨x, by simp⟩, Set.subsingleton_singleton.isAntichain _⟩

/-- Over any nontrivial vertex type $V$, there exists a nonempty family of finite subsets failing
`IsSquarefreeSystem`. -/
lemma exists_not_isSquarefreeSystem [Nontrivial V] :
    ∃ E : { E : Set (Finset V) // E.Nonempty }, ¬ IsSquarefreeSystem E.1 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  refine ⟨⟨{{x}, {x, y}}, ⟨{x}, by simp⟩⟩, ?_⟩
  rw [isSquarefreeSystem_iff]
  rintro ⟨_, hanti⟩
  have hne : ({x} : Finset V) ≠ {x, y} := fun h ↦
    hxy (Finset.mem_singleton.mp (h ▸ by simp : y ∈ ({x} : Finset V))).symm
  exact hanti (by simp) (by simp) hne (fun _ hz ↦ by simp [Finset.mem_singleton.mp hz])

end Clutter

section SqfreeMonomialSemiring

open scoped BigOperators

variable {V : Type*} {k : Type*} [CommSemiring k]

variable (k) in
/-- For $e \subseteq V$ finite, `sqfreeMonomial` is $m_e = \prod_{x \in e} X_x \in \Bbbk[V]$. -/
@[expose] noncomputable def sqfreeMonomial (e : Finset V) : MvPolynomial V k :=
  ∏ x ∈ e, MvPolynomial.X x

variable (k) in
/-- Definitional unfolding of `sqfreeMonomial`. -/
lemma sqfreeMonomial_def (e : Finset V) : sqfreeMonomial k e = ∏ x ∈ e, MvPolynomial.X x := rfl

/-- The squarefree monomial of the empty set is $1$. -/
@[simp]
lemma sqfreeMonomial_empty : sqfreeMonomial k (∅ : Finset V) = 1 := by simp [sqfreeMonomial]

/-- The squarefree monomial of a singleton $\{x\}$ is $X_x$. -/
@[simp]
lemma sqfreeMonomial_singleton (x : V) :
    sqfreeMonomial k ({x} : Finset V) = MvPolynomial.X x := by simp [sqfreeMonomial]

/-- For $x \notin e$, $m_{\mathrm{insert}(x, e)} = X_x \cdot m_e$. -/
lemma sqfreeMonomial_insert [DecidableEq V] {x : V} {e : Finset V} (hx : x ∉ e) :
    sqfreeMonomial k (insert x e) = MvPolynomial.X x * sqfreeMonomial k e := by
  simp [sqfreeMonomial, Finset.prod_insert hx]

/-- For disjoint finite subsets $e_1, e_2 \subseteq V$, $m_{e_1} \cdot m_{e_2} = m_{e_1 \cup
e_2}$. -/
lemma sqfreeMonomial_mul_of_disjoint [DecidableEq V] {e₁ e₂ : Finset V} (h : Disjoint e₁ e₂) :
    sqfreeMonomial k e₁ * sqfreeMonomial k e₂ = sqfreeMonomial k (e₁ ∪ e₂) :=
  (Finset.prod_union h).symm

/-- If $e_1 \subseteq e_2$, then $m_{e_1}$ divides $m_{e_2}$ in $\Bbbk[V]$. -/
lemma sqfreeMonomial_dvd_of_subset {e₁ e₂ : Finset V} (h : e₁ ⊆ e₂) :
    sqfreeMonomial k e₁ ∣ sqfreeMonomial k e₂ := by
  classical exact Finset.prod_dvd_prod_of_subset e₁ e₂ MvPolynomial.X h

variable (k) in
/-- The squarefree monomial ideal $I(E) = \langle m_e \mid e \in E \rangle \subseteq \Bbbk[V]$. -/
@[expose] noncomputable def sqfreeMonomialIdeal (E : Set (Finset V)) : Ideal (MvPolynomial V k) :=
  Ideal.span (sqfreeMonomial k '' E)

variable (k) in
/-- Definitional unfolding of `sqfreeMonomialIdeal`. -/
lemma sqfreeMonomialIdeal_def (E : Set (Finset V)) :
    sqfreeMonomialIdeal k E = Ideal.span (sqfreeMonomial k '' E) := rfl

/-- For every $e \in E$, $m_e \in I(E)$. -/
lemma sqfreeMonomial_mem_sqfreeMonomialIdeal {E : Set (Finset V)} {e : Finset V} (he : e ∈ E) :
    sqfreeMonomial k e ∈ sqfreeMonomialIdeal k E := Ideal.subset_span ⟨e, he, rfl⟩

/-- The squarefree monomial ideal of the empty family is the zero ideal $\bot$. -/
@[simp]
theorem sqfreeMonomialIdeal_empty : sqfreeMonomialIdeal k (∅ : Set (Finset V)) = ⊥ := by
  simp [sqfreeMonomialIdeal]

/-- The squarefree monomial ideal of a singleton family $\{e\}$ is the principal ideal
$\langle m_e \rangle$. -/
@[simp]
theorem sqfreeMonomialIdeal_singleton (e : Finset V) :
    sqfreeMonomialIdeal k ({e} : Set (Finset V)) = Ideal.span {sqfreeMonomial k e} := by
  simp [sqfreeMonomialIdeal]

/-- The squarefree monomial ideal of $E_1 \cup E_2$ is $I(E_1) \sqcup I(E_2)$. -/
theorem sqfreeMonomialIdeal_union (E₁ E₂ : Set (Finset V)) :
    sqfreeMonomialIdeal k (E₁ ∪ E₂) = sqfreeMonomialIdeal k E₁ ⊔ sqfreeMonomialIdeal k E₂ := by
  rw [sqfreeMonomialIdeal, sqfreeMonomialIdeal, sqfreeMonomialIdeal, Set.image_union,
    Ideal.span_union]

/-- Monotonicity of $E \mapsto I(E)$ under inclusion of edge families. -/
theorem sqfreeMonomialIdeal_mono {E₁ E₂ : Set (Finset V)} (h : E₁ ⊆ E₂) :
    sqfreeMonomialIdeal k E₁ ≤ sqfreeMonomialIdeal k E₂ := Ideal.span_mono (Set.image_mono h)

variable (k) in
/-- Variable-restriction endomorphism $\Bbbk[V] \toₐ[\Bbbk] \Bbbk[V]$ fixing $X_x$ for $x \in S$
and killing $X_x$ for $x \notin S$. -/
@[expose] noncomputable def killComplHom (S : Finset V) :
    MvPolynomial V k →ₐ[k] MvPolynomial V k :=
  let _ := Classical.propDecidable;
  MvPolynomial.aeval fun x ↦ if x ∈ S then MvPolynomial.X x else 0

variable (k) in
/-- Definitional unfolding of `killComplHom`. -/
lemma killComplHom_def (S : Finset V) :
    killComplHom k S = (let _ := Classical.propDecidable;
      MvPolynomial.aeval fun x ↦ if x ∈ S then MvPolynomial.X x else 0) := rfl

/-- `killComplHom` fixes $X_x$ when $x \in S$. -/
@[simp, grind =]
lemma killComplHom_X_of_mem {S : Finset V} {x : V} (hx : x ∈ S) :
    killComplHom k S (MvPolynomial.X x) = MvPolynomial.X x := by simp [killComplHom, hx]

/-- `killComplHom` maps $X_x$ to $0$ when $x \notin S$. -/
@[simp, grind =]
lemma killComplHom_X_of_notMem {S : Finset V} {x : V} (hx : x ∉ S) :
    killComplHom k S (MvPolynomial.X x) = 0 := by simp [killComplHom, hx]

/-- Evaluating `killComplHom` on $\mathrm{monomial}(m, c)$ yields $\mathrm{monomial}(m, c)$ if
$\mathrm{supp}(m) \subseteq S$ and $0$ otherwise. -/
lemma killComplHom_monomial (S : Finset V) (m : V →₀ ℕ) [Decidable (m.support ⊆ S)] (c : k) :
    killComplHom k S (MvPolynomial.monomial m c) =
      if m.support ⊆ S then MvPolynomial.monomial m c else 0 := by
  classical
  simp only [killComplHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  split_ifs with h
  · rw [MvPolynomial.monomial_eq]
    exact congr_arg _ (Finset.prod_congr rfl fun x hx ↦ by simp [h hx])
  · obtain ⟨x, hx, hxS⟩ := Finset.not_subset.mp h
    rw [Finsupp.prod, Finset.prod_eq_zero hx
      (by simp [hxS, zero_pow (Finsupp.mem_support_iff.mp hx)])]
    simp

/-- Restricting $f \in \Bbbk[V]$ to $\mathrm{supp}(m)$ preserves the $m$-th coefficient of $f$. -/
lemma coeff_killComplHom_self (f : MvPolynomial V k) (m : V →₀ ℕ) :
    (killComplHom k m.support f).coeff m = f.coeff m := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f, map_sum]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · rw [killComplHom_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd Finset.Subset.rfl h)]
    simp [MvPolynomial.coeff_monomial]
  · intro b _ hbm
    rw [killComplHom_monomial]
    split_ifs <;> simp [MvPolynomial.coeff_monomial, hbm]
  · exact fun hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm]

/-- If $e \not\subseteq S$, then `killComplHom` annihilates $m_e$. -/
lemma killComplHom_sqfreeMonomial_eq_zero_of_not_subset {e S : Finset V}
    (h : ¬ e ⊆ S) : killComplHom k S (sqfreeMonomial k e) = 0 := by
  classical
  obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp h
  rw [sqfreeMonomial, map_prod]
  exact Finset.prod_eq_zero hxe (by simp [killComplHom, hxS])

/-- For every $m : V \to_0 \mathbb{N}$ and $c \in \Bbbk$, $m_{\mathrm{supp}(m)}$ divides
$\mathrm{monomial}(m, c)$. -/
lemma sqfreeMonomial_support_dvd_monomial (m : V →₀ ℕ) (c : k) :
    sqfreeMonomial k m.support ∣ MvPolynomial.monomial m c := by
  rw [MvPolynomial.monomial_eq, sqfreeMonomial, Finsupp.prod]
  exact dvd_mul_of_dvd_right
    (Finset.prod_dvd_prod_of_dvd _ _ fun x hx ↦ dvd_pow_self _ (Finsupp.mem_support_iff.mp hx)) _

end SqfreeMonomialSemiring

section SqfreeMonomialRadical

variable {V : Type*} {k : Type*} [CommRing k] [_root_.IsReduced k]

/-- Over a reduced commutative ring $\Bbbk$, every squarefree monomial ideal $I(E) \subseteq
\Bbbk[V]$ is radical. -/
theorem isRadical_sqfreeMonomialIdeal (E : Set (Finset V)) :
    (sqfreeMonomialIdeal k E).IsRadical := by
  classical
  intro f ⟨n, hfn⟩
  rw [← MvPolynomial.support_sum_monomial_coeff f]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hex : ∃ e ∈ E, e ⊆ m.support := by
    by_contra! hnot
    have hkill : ∀ g ∈ sqfreeMonomialIdeal k E, killComplHom k m.support g = 0 := fun g hg ↦
      Submodule.span_induction
        (fun _ ⟨e, he, hge⟩ ↦ hge ▸ killComplHom_sqfreeMonomial_eq_zero_of_not_subset (hnot e he))
        (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
        (fun _ _ _ hx ↦ by simp [smul_eq_mul, hx]) hg
    have hpow : (killComplHom k m.support f) ^ n = 0 := by rw [← map_pow]; exact hkill _ hfn
    have hzero : killComplHom k m.support f = 0 := isNilpotent_iff_eq_zero.mp ⟨n, hpow⟩
    exact MvPolynomial.mem_support_iff.mp hm (by simp [← coeff_killComplHom_self f m, hzero])
  rcases hex with ⟨e, he, hem⟩
  exact Ideal.mem_of_dvd (sqfreeMonomialIdeal k E)
    ((sqfreeMonomial_dvd_of_subset hem).trans (sqfreeMonomial_support_dvd_monomial m (f.coeff m)))
    (sqfreeMonomial_mem_sqfreeMonomialIdeal he)

/-- Over a reduced commutative ring $\Bbbk$, the radical of `sqfreeMonomialIdeal` equals itself. -/
@[simp]
lemma radical_sqfreeMonomialIdeal (E : Set (Finset V)) :
    (sqfreeMonomialIdeal k E).radical = sqfreeMonomialIdeal k E :=
  (isRadical_sqfreeMonomialIdeal E).radical

end SqfreeMonomialRadical

section CoordIdealSemiring

open scoped BigOperators

variable {σ : Type*}

/-- The coordinate variable ideal $I_{\mathrm{coord}}(W) = \langle X_p \mid p \in W \rangle
\subseteq \Bbbk[\sigma]$. -/
@[expose] noncomputable def coordIdeal (k : Type*) [CommSemiring k] (W : Finset σ) :
    Ideal (MvPolynomial σ k) := Ideal.span (MvPolynomial.X '' (W : Set σ))

/-- Definitional unfolding of `coordIdeal`. -/
lemma coordIdeal_def (k : Type*) [CommSemiring k] (W : Finset σ) :
    coordIdeal k W = Ideal.span (MvPolynomial.X '' (W : Set σ)) := rfl

/-- Every coordinate variable $X_p$ with $p \in W$ belongs to `coordIdeal`. -/
lemma X_mem_coordIdeal {k : Type*} [CommSemiring k] {W : Finset σ} {p : σ} (hp : p ∈ W) :
    MvPolynomial.X p ∈ coordIdeal k W := Ideal.subset_span ⟨p, hp, rfl⟩

/-- The coordinate variable ideal of the empty set is the zero ideal $\bot$. -/
@[simp, grind =]
theorem coordIdeal_empty (k : Type*) [CommSemiring k] : coordIdeal k (∅ : Finset σ) = ⊥ := by
  simp [coordIdeal]

/-- Monotonicity of $W \mapsto I_{\mathrm{coord}}(W)$ under inclusion. -/
theorem coordIdeal_mono (k : Type*) [CommSemiring k] {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) :
    coordIdeal k W₁ ≤ coordIdeal k W₂ := Ideal.span_mono (Set.image_mono h)

/-- The coordinate variable ideal of $W_1 \cup W_2$ is $I_{\mathrm{coord}}(W_1) \sqcup
I_{\mathrm{coord}}(W_2)$. -/
theorem coordIdeal_union [DecidableEq σ] (k : Type*) [CommSemiring k] (W₁ W₂ : Finset σ) :
    coordIdeal k (W₁ ∪ W₂) = coordIdeal k W₁ ⊔ coordIdeal k W₂ := by
  rw [coordIdeal, coordIdeal, coordIdeal, Finset.coe_union, Set.image_union, Ideal.span_union]

/-- Evaluation $\Bbbk$-algebra homomorphism sending $X_p \mapsto 0$ for $p \in W$ and $X_p \mapsto
X_{\langle p, hp \rangle}$ for $p \notin W$. -/
@[expose] noncomputable def coordEvalCompl (k : Type*) [CommSemiring k] (W : Finset σ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial { p : σ // p ∉ W } k :=
  let _ := Classical.propDecidable;
  MvPolynomial.aeval fun p : σ ↦ if hp : p ∈ W then 0 else MvPolynomial.X ⟨p, hp⟩

/-- Definitional unfolding of `coordEvalCompl`. -/
lemma coordEvalCompl_def (k : Type*) [CommSemiring k] (W : Finset σ) :
    coordEvalCompl k W = (let _ := Classical.propDecidable;
      MvPolynomial.aeval fun p : σ ↦ if hp : p ∈ W then 0 else MvPolynomial.X ⟨p, hp⟩) := rfl

/-- `coordEvalCompl` maps $X_p$ to $0$ when $p \in W$. -/
@[simp, grind =]
lemma coordEvalCompl_X_of_mem {k : Type*} [CommSemiring k] {W : Finset σ} {p : σ} (hp : p ∈ W) :
    coordEvalCompl k W (MvPolynomial.X p) = 0 := by simp [coordEvalCompl, hp]

/-- `coordEvalCompl` maps $X_p$ to $X_{\langle p, hp \rangle}$ when $p \notin W$. -/
@[simp, grind =]
lemma coordEvalCompl_X_of_notMem {k : Type*} [CommSemiring k] {W : Finset σ} {p : σ}
    (hp : p ∉ W) : coordEvalCompl k W (MvPolynomial.X p) = MvPolynomial.X ⟨p, hp⟩ := by
  simp [coordEvalCompl, hp]

/-- Over a nontrivial commutative semiring $\Bbbk$, if $d \subseteq \sigma$ is disjoint from $W$,
then $m_d \notin I_{\mathrm{coord}}(W)$. -/
lemma sqfreeMonomial_notMem_coordIdeal {k : Type*} [CommSemiring k] [Nontrivial k]
    {d W : Finset σ} (hdisj : ∀ p ∈ d, p ∉ W) : sqfreeMonomial k d ∉ coordIdeal k W := by
  classical
  intro hmem
  let φ : MvPolynomial σ k →+* k :=
    MvPolynomial.eval₂Hom (RingHom.id k) (fun p ↦ if p ∈ W then 0 else 1)
  have hker : ∀ g ∈ coordIdeal k W, φ g = 0 := fun g hg ↦
    Submodule.span_induction
      (fun _ ⟨p, hp, hxp⟩ ↦ by subst hxp; have hpW : p ∈ W := hp; simp [φ, hpW])
      (map_zero φ) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hg
  have h1 : φ (sqfreeMonomial k d) = 1 := by
    rw [sqfreeMonomial_def, map_prod]
    exact Finset.prod_eq_one fun p hp ↦ by have hpW := hdisj p hp; simp [φ, hpW]
  exact one_ne_zero (h1.symm.trans (hker _ hmem))

end CoordIdealSemiring

section CoordIdealRing

variable {σ : Type*}

/-- Every element of `coordIdeal` lies in the kernel of `coordEvalCompl`. -/
lemma coordIdeal_le_ker_coordEvalCompl (k : Type*) [CommRing k] (W : Finset σ) :
    coordIdeal k W ≤ RingHom.ker (coordEvalCompl k W).toRingHom := by
  rw [coordIdeal_def, Ideal.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact coordEvalCompl_X_of_mem hp

/-- Quotient $\Bbbk$-algebra homomorphism $\Bbbk[\sigma] / I_{\mathrm{coord}}(W) \to_{\Bbbk}
\Bbbk[\{p \in \sigma \mid p \notin W\}]$. -/
@[expose] noncomputable def coordToComplAlgHom (k : Type*) [CommRing k] (W : Finset σ) :
    (MvPolynomial σ k ⧸ coordIdeal k W) →ₐ[k] MvPolynomial { p : σ // p ∉ W } k :=
  Ideal.Quotient.liftₐ (coordIdeal k W) (coordEvalCompl k W)
    (fun _ hg ↦ coordIdeal_le_ker_coordEvalCompl k W hg)

/-- Definitional unfolding of `coordToComplAlgHom`. -/
lemma coordToComplAlgHom_def (k : Type*) [CommRing k] (W : Finset σ) :
    coordToComplAlgHom k W = Ideal.Quotient.liftₐ (coordIdeal k W) (coordEvalCompl k W)
      (fun _ hg ↦ coordIdeal_le_ker_coordEvalCompl k W hg) := rfl

/-- Evaluating `coordToComplAlgHom` on a quotient residue class agrees with `coordEvalCompl`. -/
@[simp, grind =]
lemma coordToComplAlgHom_mk (k : Type*) [CommRing k] (W : Finset σ) (f : MvPolynomial σ k) :
    coordToComplAlgHom k W (Ideal.Quotient.mk (coordIdeal k W) f) = coordEvalCompl k W f := rfl

/-- Inclusion $\Bbbk$-algebra homomorphism $\Bbbk[\{p \in \sigma \mid p \notin W\}] \to_{\Bbbk}
\Bbbk[\sigma] / I_{\mathrm{coord}}(W)$. -/
@[expose] noncomputable def coordFromComplAlgHom (k : Type*) [CommRing k] (W : Finset σ) :
    MvPolynomial { p : σ // p ∉ W } k →ₐ[k] (MvPolynomial σ k ⧸ coordIdeal k W) :=
  (Ideal.Quotient.mkₐ k (coordIdeal k W)).comp (MvPolynomial.rename Subtype.val)

/-- Definitional unfolding of `coordFromComplAlgHom`. -/
lemma coordFromComplAlgHom_def (k : Type*) [CommRing k] (W : Finset σ) :
    coordFromComplAlgHom k W =
      (Ideal.Quotient.mkₐ k (coordIdeal k W)).comp (MvPolynomial.rename Subtype.val) := rfl

/-- `coordFromComplAlgHom` sends $X_q$ to the residue class of $X_{q.1}$ modulo
$I_{\mathrm{coord}}(W)$. -/
@[simp, grind =]
lemma coordFromComplAlgHom_X (k : Type*) [CommRing k] (W : Finset σ) (q : { p : σ // p ∉ W }) :
    coordFromComplAlgHom k W (MvPolynomial.X q) =
      Ideal.Quotient.mk (coordIdeal k W) (MvPolynomial.X q.1) := by simp [coordFromComplAlgHom]

/-- `coordToComplAlgHom` is a left inverse to `coordFromComplAlgHom`. -/
lemma coordToCompl_comp_fromCompl (k : Type*) [CommRing k] (W : Finset σ) :
    (coordToComplAlgHom k W).comp (coordFromComplAlgHom k W) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨p, hp⟩
  rw [AlgHom.comp_apply, AlgHom.id_apply, coordFromComplAlgHom_X, coordToComplAlgHom_mk,
    coordEvalCompl_X_of_notMem hp]

/-- `coordFromComplAlgHom` is a left inverse to `coordToComplAlgHom`. -/
lemma coordFromCompl_comp_toCompl (k : Type*) [CommRing k] (W : Finset σ) :
    (coordFromComplAlgHom k W).comp (coordToComplAlgHom k W) = AlgHom.id k _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
  by_cases hp : p ∈ W
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_coordIdeal hp), map_zero, map_zero]
  · rw [coordToComplAlgHom_mk, coordEvalCompl_X_of_notMem hp, coordFromComplAlgHom_X]

/-- Canonical $\Bbbk$-algebra isomorphism $\Bbbk[\sigma] / I_{\mathrm{coord}}(W) \simeq_{\Bbbk}
\Bbbk[\{p \in \sigma \mid p \notin W\}]$. -/
@[expose] noncomputable def coordQuotAlgEquiv (k : Type*) [CommRing k] (W : Finset σ) :
    (MvPolynomial σ k ⧸ coordIdeal k W) ≃ₐ[k] MvPolynomial { p : σ // p ∉ W } k :=
  AlgEquiv.ofAlgHom (coordToComplAlgHom k W) (coordFromComplAlgHom k W)
    (coordToCompl_comp_fromCompl k W) (coordFromCompl_comp_toCompl k W)

/-- Definitional unfolding of `coordQuotAlgEquiv`. -/
lemma coordQuotAlgEquiv_def (k : Type*) [CommRing k] (W : Finset σ) :
    coordQuotAlgEquiv k W = AlgEquiv.ofAlgHom (coordToComplAlgHom k W) (coordFromComplAlgHom k W)
      (coordToCompl_comp_fromCompl k W) (coordFromCompl_comp_toCompl k W) := rfl

/-- Under `coordQuotAlgEquiv`, the residue class of $X_p$ vanishes for $p \in W$. -/
lemma coordQuotAlgEquiv_mk_X_of_mem {k : Type*} [CommRing k] {W : Finset σ} {p : σ}
    (hp : p ∈ W) :
    coordQuotAlgEquiv k W (Ideal.Quotient.mk (coordIdeal k W) (MvPolynomial.X p)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_coordIdeal hp), map_zero]

/-- Under `coordQuotAlgEquiv`, the residue class of $X_p$ ($p \notin W$) maps to
$X_{\langle p, hp \rangle}$. -/
lemma coordQuotAlgEquiv_mk_X_of_notMem {k : Type*} [CommRing k] {W : Finset σ} {p : σ}
    (hp : p ∉ W) :
    coordQuotAlgEquiv k W (Ideal.Quotient.mk (coordIdeal k W) (MvPolynomial.X p)) =
      MvPolynomial.X ⟨p, hp⟩ := by
  rw [coordQuotAlgEquiv_def, AlgEquiv.ofAlgHom_apply, coordToComplAlgHom_mk,
    coordEvalCompl_X_of_notMem hp]

/-- The inverse of `coordQuotAlgEquiv` sends $X_q$ to the residue class of $X_{q.1}$ modulo
$I_{\mathrm{coord}}(W)$. -/
@[simp, grind =]
lemma coordQuotAlgEquiv_symm_X {k : Type*} [CommRing k] {W : Finset σ}
    (q : { p : σ // p ∉ W }) :
    (coordQuotAlgEquiv k W).symm (MvPolynomial.X q) =
      Ideal.Quotient.mk (coordIdeal k W) (MvPolynomial.X q.1) := by
  rw [coordQuotAlgEquiv_def, AlgEquiv.ofAlgHom_symm_apply, coordFromComplAlgHom_X]

/-- Over an integral domain $\Bbbk$, `coordIdeal` is a prime ideal of $\Bbbk[\sigma]$. -/
theorem isPrime_coordIdeal {k : Type*} [CommRing k] [IsDomain k] (W : Finset σ) :
    (coordIdeal k W).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (coordQuotAlgEquiv k W).toMulEquiv.isDomain _

attribute [instance] isPrime_coordIdeal

/-- Over a reduced commutative ring $\Bbbk$, `coordIdeal` is a radical ideal of $\Bbbk[\sigma]$. -/
theorem isRadical_coordIdeal {k : Type*} [CommRing k] [_root_.IsReduced k] (W : Finset σ) :
    (coordIdeal k W).IsRadical := by
  intro f ⟨n, hfn⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply (coordQuotAlgEquiv k W).injective
  rw [map_zero]
  refine isNilpotent_iff_eq_zero.mp ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hfn, map_zero]

end CoordIdealRing

section AffineSubschemes

open CategoryTheory

universe u

private lemma smoothOfRelativeDimension_specAlgebraMap_mvPolynomial (k : Type u) [CommRing k]
    (ι : Type u) [Finite ι] :
    SmoothOfRelativeDimension (Nat.card ι) (Spec.algebraMap k (MvPolynomial ι k)) := by
  change SmoothOfRelativeDimension (Nat.card ι)
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial ι k))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card ι))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (Nat.card ι)).mpr
      (Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k ι))

private lemma le_of_comp_specMap_quotientMk {R : Type u} [CommRing R] {I J : Ideal R}
    (f : Spec (.of (R ⧸ J)) ⟶ Spec (.of (R ⧸ I)))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) : I ≤ J := by
  intro r hr
  have hnatI := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hnatJ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have happ :
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop).hom r =
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop).hom r := by rw [hf]
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← hnatI, Category.assoc, ← hnatJ] at happ
  have hzeroI : (CommRingCat.ofHom (Ideal.Quotient.mk I)).hom r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hr
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, hzeroI, map_zero] at happ
  have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (R ⧸ J))).inv).1
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj (happ.symm.trans (map_zero _).symm))

/-- The affine squarefree monomial scheme $X(E) = \mathrm{Spec}(\Bbbk[V] / I(E))$. -/
@[expose] noncomputable def monomialSubscheme (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) : Scheme.{u} := Spec (.of (MvPolynomial V k ⧸ sqfreeMonomialIdeal k E))

/-- Definitional unfolding of `monomialSubscheme`. -/
lemma monomialSubscheme_def (k : Type u) [CommRing k] (V : Type u) (E : Set (Finset V)) :
    monomialSubscheme k V E = Spec (.of (MvPolynomial V k ⧸ sqfreeMonomialIdeal k E)) := rfl

/-- Structure morphism $X(E) \longrightarrow \mathrm{Spec}(\Bbbk)$ of `monomialSubscheme`. -/
@[expose] noncomputable def monomialSubschemeOver (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) : monomialSubscheme k V E ⟶ Spec (.of k) :=
  Spec.algebraMap k (MvPolynomial V k ⧸ sqfreeMonomialIdeal k E)

/-- Definitional unfolding of `monomialSubschemeOver`. -/
lemma monomialSubschemeOver_def (k : Type u) [CommRing k] (V : Type u) (E : Set (Finset V)) :
    monomialSubschemeOver k V E =
      Spec.algebraMap k (MvPolynomial V k ⧸ sqfreeMonomialIdeal k E) := rfl

/-- Canonical closed immersion $X(E) \hookrightarrow \mathrm{Spec}(\Bbbk[V])$ cut out by $I(E)$. -/
@[expose] noncomputable def monomialSubschemeClosedImmersion (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) : monomialSubscheme k V E ⟶ Spec (.of (MvPolynomial V k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (sqfreeMonomialIdeal k E)))

/-- Definitional unfolding of `monomialSubschemeClosedImmersion`. -/
lemma monomialSubschemeClosedImmersion_def (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) :
    monomialSubschemeClosedImmersion k V E =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (sqfreeMonomialIdeal k E))) := rfl

/-- `monomialSubschemeClosedImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionMonomialSubscheme (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) : IsClosedImmersion (monomialSubschemeClosedImmersion k V E) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed immersion $X(E) \hookrightarrow \mathrm{Spec}(\Bbbk[V])$ is a morphism over
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma monomialSubschemeClosedImmersion_comp_over (k : Type u) [CommRing k] (V : Type u)
    (E : Set (Finset V)) :
    monomialSubschemeClosedImmersion k V E ≫ Spec.algebraMap k (MvPolynomial V k) =
      monomialSubschemeOver k V E := by
  dsimp only [monomialSubscheme, monomialSubschemeClosedImmersion, monomialSubschemeOver,
    Spec.algebraMap]
  rw [← Spec.map_comp]
  rfl

/-- Over a reduced commutative ring $\Bbbk$, `monomialSubscheme` is a reduced scheme. -/
@[expose] instance instIsReducedMonomialSubscheme (k : Type u) [CommRing k] [_root_.IsReduced k]
    (V : Type u) (E : Set (Finset V)) : IsReduced (monomialSubscheme k V E) :=
  (affine_isReduced_iff _).mpr ((Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_sqfreeMonomialIdeal E))

/-- Canonical isomorphism of schemes $X(\emptyset) \cong \mathrm{Spec}(\Bbbk[V])$. -/
@[expose] noncomputable def monomialSubschemeEmptyIso (k : Type u) [CommRing k] (V : Type u) :
    monomialSubscheme k V ∅ ≅ Spec (.of (MvPolynomial V k)) :=
  let e : (MvPolynomial V k ⧸ sqfreeMonomialIdeal k (∅ : Set (Finset V))) ≃ₐ[k]
      MvPolynomial V k :=
    (Ideal.quotientEquivAlgOfEq k (sqfreeMonomialIdeal_empty (V := V) (k := k))).trans
      (AlgEquiv.quotientBot k (MvPolynomial V k))
  { hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.toRingHom)
    hom_inv_id := by
      dsimp only [monomialSubscheme]
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm_apply_apply x))
    inv_hom_id := by
      dsimp only [monomialSubscheme]
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.apply_symm_apply x)) }

/-- The isomorphism $X(\emptyset) \cong \mathrm{Spec}(\Bbbk[V])$ commutes with the structure
morphisms to $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma monomialSubschemeEmptyIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u) :
    (monomialSubschemeEmptyIso k V).hom ≫ Spec.algebraMap k (MvPolynomial V k) =
      monomialSubschemeOver k V ∅ := by
  dsimp only [monomialSubscheme, monomialSubschemeEmptyIso, monomialSubschemeOver, Spec.algebraMap]
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
    (((Ideal.quotientEquivAlgOfEq k (sqfreeMonomialIdeal_empty (V := V) (k := k))).trans
      (AlgEquiv.quotientBot k (MvPolynomial V k))).symm).commutes c))

/-- Over any commutative ring $\Bbbk$ and finite variable index type $V$, $X(\emptyset)
\longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth of relative dimension $|V|$. -/
theorem smoothOfRelativeDimension_monomialSubschemeOver_empty (k : Type u) [CommRing k]
    (V : Type u) [Finite V] :
    SmoothOfRelativeDimension (Nat.card V) (monomialSubschemeOver k V ∅) := by
  rw [← monomialSubschemeEmptyIso_hom_comp_over k V]
  have := smoothOfRelativeDimension_specAlgebraMap_mvPolynomial k V
  have hcard : Nat.card V = 0 + Nat.card V := (Nat.zero_add _).symm
  rw [hcard]; infer_instance

/-- Over any commutative ring $\Bbbk$ and finite variable index type $V$, $X(\emptyset)
\longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth. -/
theorem smooth_monomialSubschemeOver_empty (k : Type u) [CommRing k] (V : Type u) [Finite V] :
    Smooth (monomialSubschemeOver k V ∅) :=
  have := smoothOfRelativeDimension_monomialSubschemeOver_empty k V
  SmoothOfRelativeDimension.smooth (Nat.card V) _

/-- The affine coordinate linear subscheme $L_{\mathrm{coord}}(W) =
\mathrm{Spec}(\Bbbk[\sigma] / I_{\mathrm{coord}}(W))$. -/
@[expose] noncomputable def coordSubscheme (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) : Scheme.{u} := Spec (.of (MvPolynomial σ k ⧸ coordIdeal k W))

/-- Definitional unfolding of `coordSubscheme`. -/
lemma coordSubscheme_def (k : Type u) [CommRing k] (σ : Type u) (W : Finset σ) :
    coordSubscheme k σ W = Spec (.of (MvPolynomial σ k ⧸ coordIdeal k W)) := rfl

/-- Structure morphism $L_{\mathrm{coord}}(W) \longrightarrow \mathrm{Spec}(\Bbbk)$ of
`coordSubscheme`. -/
@[expose] noncomputable def coordSubschemeOver (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) : coordSubscheme k σ W ⟶ Spec (.of k) :=
  Spec.algebraMap k (MvPolynomial σ k ⧸ coordIdeal k W)

/-- Definitional unfolding of `coordSubschemeOver`. -/
lemma coordSubschemeOver_def (k : Type u) [CommRing k] (σ : Type u) (W : Finset σ) :
    coordSubschemeOver k σ W = Spec.algebraMap k (MvPolynomial σ k ⧸ coordIdeal k W) := rfl

/-- Canonical closed immersion $L_{\mathrm{coord}}(W) \hookrightarrow \mathrm{Spec}(\Bbbk[\sigma])$
cut out by `coordIdeal`. -/
@[expose] noncomputable def coordSubschemeClosedImmersion (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) : coordSubscheme k σ W ⟶ Spec (.of (MvPolynomial σ k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordIdeal k W)))

/-- Definitional unfolding of `coordSubschemeClosedImmersion`. -/
lemma coordSubschemeClosedImmersion_def (k : Type u) [CommRing k] (σ : Type u) (W : Finset σ) :
    coordSubschemeClosedImmersion k σ W =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordIdeal k W))) := rfl

/-- `coordSubschemeClosedImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionCoordSubscheme (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) : IsClosedImmersion (coordSubschemeClosedImmersion k σ W) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed immersion $L_{\mathrm{coord}}(W) \hookrightarrow \mathrm{Spec}(\Bbbk[\sigma])$
is a morphism over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma coordSubschemeClosedImmersion_comp_over (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) :
    coordSubschemeClosedImmersion k σ W ≫ Spec.algebraMap k (MvPolynomial σ k) =
      coordSubschemeOver k σ W := by
  dsimp only [coordSubscheme, coordSubschemeClosedImmersion, coordSubschemeOver, Spec.algebraMap]
  rw [← Spec.map_comp]
  rfl

/-- Contravariant closed immersion $L_{\mathrm{coord}}(W_2) \hookrightarrow
L_{\mathrm{coord}}(W_1)$ induced by $W_1 \subseteq W_2$. -/
@[expose] noncomputable def coordSubschemeMapOfSubset (k : Type u) [CommRing k] {σ : Type u}
    {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) : coordSubscheme k σ W₂ ⟶ coordSubscheme k σ W₁ :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (coordIdeal_mono k h)))

/-- Definitional unfolding of `coordSubschemeMapOfSubset`. -/
lemma coordSubschemeMapOfSubset_def (k : Type u) [CommRing k] {σ : Type u}
    {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) :
    coordSubschemeMapOfSubset k h =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (coordIdeal_mono k h))) := rfl

/-- For $W_1 \subseteq W_2$, `coordSubschemeMapOfSubset` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionCoordSubschemeMapOfSubset (k : Type u) [CommRing k]
    {σ : Type u} {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) :
    IsClosedImmersion (coordSubschemeMapOfSubset k h) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (coordIdeal_mono k h))

/-- `coordSubschemeMapOfSubset` commutes with the closed immersions into
$\mathrm{Spec}(\Bbbk[\sigma])$. -/
@[reassoc (attr := simp)]
lemma coordSubschemeMapOfSubset_comp_closedImmersion (k : Type u) [CommRing k] {σ : Type u}
    {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) :
    coordSubschemeMapOfSubset k h ≫ coordSubschemeClosedImmersion k σ W₁ =
      coordSubschemeClosedImmersion k σ W₂ := by
  dsimp only [coordSubscheme, coordSubschemeMapOfSubset, coordSubschemeClosedImmersion]
  rw [← Spec.map_comp]
  rfl

/-- `coordSubschemeMapOfSubset` commutes with the structure morphisms to
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma coordSubschemeMapOfSubset_comp_over (k : Type u) [CommRing k] {σ : Type u}
    {W₁ W₂ : Finset σ} (h : W₁ ⊆ W₂) :
    coordSubschemeMapOfSubset k h ≫ coordSubschemeOver k σ W₁ = coordSubschemeOver k σ W₂ := by
  rw [← coordSubschemeClosedImmersion_comp_over, ← Category.assoc,
    coordSubschemeMapOfSubset_comp_closedImmersion, coordSubschemeClosedImmersion_comp_over]

/-- Canonical isomorphism of schemes $L_{\mathrm{coord}}(W) \cong
\mathrm{Spec}(\Bbbk[\{p \in \sigma \mid p \notin W\}])$. -/
@[expose] noncomputable def coordSubschemeComplIso (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) :
    coordSubscheme k σ W ≅ Spec (.of (MvPolynomial { p : σ // p ∉ W } k)) where
  hom := Spec.map (CommRingCat.ofHom (coordQuotAlgEquiv k W).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (coordQuotAlgEquiv k W).toRingHom)
  hom_inv_id := by
    dsimp only [coordSubscheme]
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun z ↦ (coordQuotAlgEquiv k W).symm_apply_apply z))
  inv_hom_id := by
    dsimp only [coordSubscheme]
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun z ↦ (coordQuotAlgEquiv k W).apply_symm_apply z))

/-- The isomorphism $L_{\mathrm{coord}}(W) \cong
\mathrm{Spec}(\Bbbk[\{p \in \sigma \mid p \notin W\}])$ commutes with the structure morphisms to
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma coordSubschemeComplIso_hom_comp_over (k : Type u) [CommRing k] (σ : Type u)
    (W : Finset σ) :
    (coordSubschemeComplIso k σ W).hom ≫
        Spec.algebraMap k (MvPolynomial { p : σ // p ∉ W } k) =
      coordSubschemeOver k σ W := by
  dsimp only [coordSubscheme, coordSubschemeComplIso, coordSubschemeOver, Spec.algebraMap]
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (coordQuotAlgEquiv (σ := σ) k W).symm.commutes c))

/-- Over a reduced commutative ring $\Bbbk$, `coordSubscheme` is a reduced scheme. -/
@[expose] instance instIsReducedCoordSubscheme (k : Type u) [CommRing k] [_root_.IsReduced k]
    (σ : Type u) (W : Finset σ) : IsReduced (coordSubscheme k σ W) :=
  (affine_isReduced_iff _).mpr ((Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_coordIdeal W))

/-- Over any commutative ring $\Bbbk$ and finite variable index type $\sigma$,
$L_{\mathrm{coord}}(W) \longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth of relative dimension
$|\{p \in \sigma \mid p \notin W\}|$. -/
@[expose] instance instSmoothOfRelativeDimensionCoordSubschemeOver (k : Type u) [CommRing k]
    (σ : Type u) [Finite σ] (W : Finset σ) :
    SmoothOfRelativeDimension (Nat.card { p : σ // p ∉ W }) (coordSubschemeOver k σ W) := by
  rw [← coordSubschemeComplIso_hom_comp_over k σ W]
  have := smoothOfRelativeDimension_specAlgebraMap_mvPolynomial k { p : σ // p ∉ W }
  have hcard : Nat.card { p : σ // p ∉ W } = 0 + Nat.card { p : σ // p ∉ W } :=
    (Nat.zero_add _).symm
  rw [hcard]; infer_instance

/-- Over any commutative ring $\Bbbk$ and finite variable index type $\sigma$,
$L_{\mathrm{coord}}(W) \longrightarrow \mathrm{Spec}(\Bbbk)$ is smooth. -/
@[expose] instance instSmoothCoordSubschemeOver (k : Type u) [CommRing k] (σ : Type u) [Finite σ]
    (W : Finset σ) : Smooth (coordSubschemeOver k σ W) :=
  SmoothOfRelativeDimension.smooth (Nat.card { p : σ // p ∉ W }) _

/-- If `coordSubschemeClosedImmersion` factors through $\mathrm{Spec}(\Bbbk[\sigma] / I)
\hookrightarrow \mathrm{Spec}(\Bbbk[\sigma])$, then $I \le I_{\mathrm{coord}}(W)$. -/
theorem le_coordIdeal_of_comp_closedImmersion {k σ : Type u} [CommRing k] {W : Finset σ}
    {I : Ideal (MvPolynomial σ k)}
    (f : coordSubscheme k σ W ⟶ Spec (.of (MvPolynomial σ k ⧸ I)))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      coordSubschemeClosedImmersion k σ W) :
    I ≤ coordIdeal k W :=
  le_of_comp_specMap_quotientMk f hf

end AffineSubschemes

end PaperLib.AlgebraicGeometry
