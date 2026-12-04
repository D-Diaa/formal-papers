/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.SingleEdgeCover

/-!
# Vertex Fiber Primes, Primary Components, and Generic Integrality on $D(u_x)$

At each full vertex fiber prime $\mathfrak{p}_x = I_s(\mathcal{J}_s(\{x\}))$ ($x \in e$) of a
single squarefree monomial $m_e = \prod_{y \in e} X_y$, triangular elimination of $X_{(x, j)}$
modulo lower-order jet variables shows that $u_x^{i+1} X_{(x, i)} \in \mathcal{J}_s(\langle m_e
\rangle)$ for $u_x = m_{e \setminus \{x\}, 0} \notin \mathfrak{p}_x$, so the
$\mathfrak{p}_x$-primary component of $\mathcal{J}_s(\langle m_e \rangle)$ equals $\mathfrak{p}_x$
itself and the localized chart $J_s(I(\{e\}))_B$ away from $u_x$ is isomorphic over
$\mathrm{Spec}(B)$ to $(F_{s, x})_B$ and integral over any integral domain $\Bbbk$.

All results below are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.jetSingleVertexPrime`,
  `PaperLib.AlgebraicGeometry.jetPartialVertexIdeal`: single-vertex jet fiber prime
  $\mathfrak{p}_x = I_s(\mathcal{J}_s(\{x\}))$ and partial vertex fiber ideals
  $\mathfrak{p}_{x, < j}$.
- `PaperLib.AlgebraicGeometry.jetVertexFiberScheme`,
  `PaperLib.AlgebraicGeometry.jetVertexFiberSchemeOver`,
  `PaperLib.AlgebraicGeometry.jetVertexFiberToJetScheme`: affine vertex-fiber subscheme
  $F_{s, x}$, its structure morphism over $\mathrm{Spec}(\Bbbk)$, and its closed immersion
  $j_{s, e, x} : F_{s, x} \hookrightarrow J_s(I(\{e\}))$.
- `PaperLib.AlgebraicGeometry.jetLocalizedSingleChart`,
  `PaperLib.AlgebraicGeometry.jetLocalizedSingleChartOver`,
  `PaperLib.AlgebraicGeometry.jetVertexFiberLocalizedChart`,
  `PaperLib.AlgebraicGeometry.jetVertexFiberLocalizedChartOver`,
  `PaperLib.AlgebraicGeometry.jetLocalizedSingleChartIso`: localized single-monomial and
  vertex-fiber charts over $\mathrm{Spec}(B)$ and the principal-open chart isomorphism away from
  $u_x$.

## Main results

- `PaperLib.AlgebraicGeometry.jetSingleVertexPrime_eq_span`,
  `PaperLib.AlgebraicGeometry.jetPartialVertexIdeal_succ_self`,
  `PaperLib.AlgebraicGeometry.isPrime_jetSingleVertexPrime`: span presentation, threshold
  stabilization, and primality of $\mathfrak{p}_x$ over integral domains.
- `PaperLib.AlgebraicGeometry.jetCoeff_sqfreeMonomial_sub_mem_partial`,
  `PaperLib.AlgebraicGeometry.mul_X_mem_of_mem_partial`,
  `PaperLib.AlgebraicGeometry.jetSingleVertexPrime_le_of_saturated`,
  `PaperLib.AlgebraicGeometry.pow_mul_X_mem_jetIdeal_singleton`,
  `PaperLib.AlgebraicGeometry.mul_X_mem_radical_jetIdeal_singleton`: triangular elimination modulo
  $\mathfrak{p}_{x, < j}$, $u_x$-saturation absorption, and power elimination
  $u_x^{i+1} X_{(x, i)} \in \mathcal{J}_s(\langle m_e \rangle)$.
- `PaperLib.AlgebraicGeometry.map_jetIdeal_eq_map_jetSingleVertexPrime_of_isUnit`,
  `PaperLib.AlgebraicGeometry.isPrime_map_jetIdeal_localization_away`,
  `PaperLib.AlgebraicGeometry.comap_map_jetIdeal_localization_atPrime`: equality
  $\mathcal{J}_s(\langle m_e \rangle) B = \mathfrak{p}_x B$, primality in localizations away from
  $u_x$, and the $\mathfrak{p}_x$-primary contraction identity.
- `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_jetVertexFiberSchemeOver`,
  `PaperLib.AlgebraicGeometry.smooth_jetVertexFiberSchemeOver`,
  `PaperLib.AlgebraicGeometry.nontrivial_jetVertexFiberScheme`,
  `PaperLib.AlgebraicGeometry.jetVertexFiberToJetScheme_eq_comp`,
  `PaperLib.AlgebraicGeometry.jetLocalizedSingleChartIso_hom_comp_over`,
  `PaperLib.AlgebraicGeometry.isIntegral_jetLocalizedSingleChart`,
  `PaperLib.AlgebraicGeometry.isReduced_jetLocalizedSingleChart`: relative smoothness and
  nontriviality of $F_{s, x}$, factorization of $j_{s, e, x}$, chart compatibility over
  $\mathrm{Spec}(B)$, and generic integrality/reducedness of $J_s(I(\{e\}))_B$ on $D(u_x)$.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont., Ch. 3 & Ch. 4,
  MR242802.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, Ch. 2 & Ch. 3, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. II, Sections 2–4 & Section 10, ISBN 0-387-90244-9,
  MR463157.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Ch. 26 & Ch. 29,
  https://stacks.math.columbia.edu.

## Tags

jet scheme, arc space, squarefree monomial ideal, primary component, localization, vertex fiber
-/

public section

open AlgebraicGeometry CategoryTheory

namespace PaperLib.AlgebraicGeometry

section SingleVertexPrimeAndPrimary

open scoped BigOperators

/-- The single-vertex jet fiber ideal $\mathfrak{p}_x = I_s(\mathcal{J}_s(\{x\})) \subseteq
\Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetSingleVertexPrime (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (x : V) : Ideal (MvPolynomial (JetVar V s) k) :=
  jetVertexIdeal k s (jetFinset s {x})

/-- Definitional unfolding of `jetSingleVertexPrime` as `jetVertexIdeal k s (jetFinset s {x})`. -/
lemma jetSingleVertexPrime_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (x : V) :
    jetSingleVertexPrime k s x = jetVertexIdeal k s (jetFinset s {x}) := rfl

/-- The partial vertex fiber ideal $\mathfrak{p}_{x, < j} = \langle X_{(x, i)} \mid 0 \le i \le s,\,
i < j \rangle \subseteq \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetPartialVertexIdeal (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (x : V) (j : ℕ) : Ideal (MvPolynomial (JetVar V s) k) :=
  Ideal.span { g | ∃ i : Fin (s + 1), (i : ℕ) < j ∧ g = MvPolynomial.X (x, i) }

/-- Definitional unfolding of `jetPartialVertexIdeal` as the ideal spanned by $X_{(x, i)}$ with
$i < j$. -/
lemma jetPartialVertexIdeal_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (x : V)
    (j : ℕ) :
    jetPartialVertexIdeal k s x j =
      Ideal.span { g | ∃ i : Fin (s + 1), (i : ℕ) < j ∧ g = MvPolynomial.X (x, i) } := rfl

/-- Explicit span presentation $\mathfrak{p}_x = \langle X_{(x, i)} \mid 0 \le i \le s \rangle$. -/
lemma jetSingleVertexPrime_eq_span (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (x : V) :
    jetSingleVertexPrime k s x =
      Ideal.span { g | ∃ i : Fin (s + 1), g = MvPolynomial.X (x, i) } := by
  rw [jetSingleVertexPrime_def, jetVertexIdeal_def, coordIdeal_def]
  congr 1; ext g
  simp only [Set.mem_image, Finset.mem_coe, mem_jetFinset, Finset.mem_singleton, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨y, i⟩, hy, hg⟩ ↦ ⟨i, hy ▸ hg.symm⟩, fun ⟨i, hg⟩ ↦ ⟨(x, i), rfl, hg.symm⟩⟩

/-- For $i < j$, $X_{(x, i)}$ belongs to `jetPartialVertexIdeal`. -/
lemma X_mem_jetPartialVertexIdeal {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ} {x : V}
    {j : ℕ} {i : Fin (s + 1)} (hi : (i : ℕ) < j) :
    MvPolynomial.X (x, i) ∈ jetPartialVertexIdeal k s x j :=
  Ideal.subset_span ⟨i, hi, rfl⟩

/-- The $0$-th partial vertex fiber ideal $\mathfrak{p}_{x, < 0}$ is $\bot$. -/
@[simp]
lemma jetPartialVertexIdeal_zero (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (x : V) :
    jetPartialVertexIdeal k s x 0 = ⊥ := by
  rw [jetPartialVertexIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨i, hi, _⟩
  exact absurd hi (Nat.not_lt_zero _)

/-- Monotonicity of $j \mapsto \mathfrak{p}_{x, < j}$. -/
@[gcongr]
lemma jetPartialVertexIdeal_mono (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (x : V)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    jetPartialVertexIdeal k s x j₁ ≤ jetPartialVertexIdeal k s x j₂ :=
  Ideal.span_mono fun _ ⟨i, hi, hg⟩ ↦ ⟨i, hi.trans_le h, hg⟩

/-- Every partial vertex fiber ideal $\mathfrak{p}_{x, < j}$ is contained in $\mathfrak{p}_x$. -/
lemma jetPartialVertexIdeal_le_jetSingleVertexPrime (k : Type*) [CommSemiring k] {V : Type*}
    (s : ℕ) (x : V) (j : ℕ) :
    jetPartialVertexIdeal k s x j ≤ jetSingleVertexPrime k s x := by
  rw [jetPartialVertexIdeal_def, jetSingleVertexPrime_eq_span]
  exact Ideal.span_mono fun _ ⟨i, _, hg⟩ ↦ ⟨i, hg⟩

/-- At threshold $s + 1$, the partial vertex fiber ideal $\mathfrak{p}_{x, < s + 1}$ equals
$\mathfrak{p}_x$. -/
@[simp]
lemma jetPartialVertexIdeal_succ_self (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (x : V) :
    jetPartialVertexIdeal k s x (s + 1) = jetSingleVertexPrime k s x := by
  rw [jetPartialVertexIdeal_def, jetSingleVertexPrime_eq_span]
  congr 1; ext g
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, _, hg⟩ ↦ ⟨i, hg⟩, fun ⟨i, hg⟩ ↦ ⟨i, i.isLt, hg⟩⟩

/-- Over an integral domain $\Bbbk$, `jetSingleVertexPrime` is a prime ideal of
$\Bbbk[\mathcal{J}_s(V)]$. -/
theorem isPrime_jetSingleVertexPrime {k : Type*} [CommRing k] [IsDomain k] {V : Type*} (s : ℕ)
    (x : V) : (jetSingleVertexPrime k s x).IsPrime :=
  isPrime_jetVertexIdeal s (jetFinset s {x})

attribute [instance] isPrime_jetSingleVertexPrime

/-- Triangular difference identity: for $x \in e$ and $j \le s$,
$(m_e)_{[j]} - u_x \cdot X_{(x, j)} \in \mathfrak{p}_{x, < j}$, where
$u_x = m_{e \setminus \{x\}, 0}$. -/
theorem jetCoeff_sqfreeMonomial_sub_mem_partial {k : Type*} [CommRing k] {V : Type*}
    [DecidableEq V] {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) {j : ℕ} (hj : j ≤ s) :
    jetCoeff s (sqfreeMonomial k e) j -
        jetIndexedMonomial k (e.erase x) 0 * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) ∈
      jetPartialVertexIdeal k s x j := by
  rw [jetCoeff_sqfreeMonomial_split_vertex hx hj, mul_comm (jetIndexedMonomial k (e.erase x) 0),
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ ↦
    Ideal.mul_mem_right _ _ (X_mem_jetPartialVertexIdeal i.2)

/-- If an ideal $J$ contains $(m_e)_{[j]}$ and $\mathfrak{p}_{x, < j}$, then $J$ contains
$u_x \cdot X_{(x, j)}$. -/
theorem mul_X_mem_of_mem_partial {k : Type*} [CommRing k] {V : Type*} [DecidableEq V] {s : ℕ}
    {e : Finset V} {x : V} (hx : x ∈ e) {j : ℕ} (hj : j ≤ s)
    {J : Ideal (MvPolynomial (JetVar V s) k)} (hcoeff : jetCoeff s (sqfreeMonomial k e) j ∈ J)
    (hpart : jetPartialVertexIdeal k s x j ≤ J) :
    jetIndexedMonomial k (e.erase x) 0 * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) ∈ J := by
  have hdiff := hpart (jetCoeff_sqfreeMonomial_sub_mem_partial hx hj)
  have hEq : jetIndexedMonomial k (e.erase x) 0 * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) =
      jetCoeff s (sqfreeMonomial k e) j -
        (jetCoeff s (sqfreeMonomial k e) j -
          jetIndexedMonomial k (e.erase x) 0 * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    ring
  rw [hEq]
  exact J.sub_mem hcoeff hdiff

/-- If $\mathcal{J}_s(\langle m_e \rangle) \subseteq J$ and $J$ is $u_x$-saturated, then
$\mathfrak{p}_x \subseteq J$. -/
theorem jetSingleVertexPrime_le_of_saturated {k : Type*} [CommRing k] {V : Type*} [DecidableEq V]
    {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) {J : Ideal (MvPolynomial (JetVar V s) k)}
    (hle : jetIdeal s (Ideal.span {sqfreeMonomial k e}) ≤ J)
    (hsat : ∀ f, jetIndexedMonomial k (e.erase x) 0 * f ∈ J → f ∈ J) :
    jetSingleVertexPrime k s x ≤ J := by
  rw [← jetPartialVertexIdeal_succ_self k s x]
  suffices h : ∀ j ≤ s + 1, jetPartialVertexIdeal k s x j ≤ J from h (s + 1) le_rfl
  intro j
  induction j with
  | zero =>
    intro _hj
    rw [jetPartialVertexIdeal_zero]
    exact bot_le
  | succ j ih =>
    intro hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp hj
    have ihj : jetPartialVertexIdeal k s x j ≤ J := ih (Nat.le_of_succ_le hj)
    rw [jetPartialVertexIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ihj (X_mem_jetPartialVertexIdeal hlt)
    · have hi_eq : i = ⟨j, Nat.lt_succ_of_le hjs⟩ := Fin.ext heq
      rw [hi_eq]
      have hcoeff : jetCoeff s (sqfreeMonomial k e) j ∈ J :=
        hle (jetCoeff_mem_jetIdeal_of_mem s (Ideal.subset_span (Set.mem_singleton _)) hjs)
      exact hsat _ (mul_X_mem_of_mem_partial hx hjs hcoeff ihj)

/-- Over any commutative semiring $\Bbbk$, if $x \in e$, then
$\mathcal{J}_s(\langle m_e \rangle) \subseteq \mathfrak{p}_x$. -/
theorem jetIdeal_singleton_le_jetSingleVertexPrime {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    {e : Finset V} {x : V} (hx : x ∈ e) :
    jetIdeal s (Ideal.span {sqfreeMonomial k e}) ≤ jetSingleVertexPrime k s x := by
  rw [← sqfreeMonomialIdeal_singleton, jetSingleVertexPrime_def]
  exact (jetIdeal_sqfreeMonomialIdeal_le s {e}).trans
    (jetSqfreeMonomialIdeal_singleton_le_of_cover
      (isSingleEdgeJetCover_jetFinset_singleton s hx))

/-- Over any nontrivial commutative semiring $\Bbbk$, $u_x = m_{e \setminus \{x\}, 0}$ does not
belong to $\mathfrak{p}_x$. -/
theorem compl_monomial_notMem_jetSingleVertexPrime {k : Type*} [CommSemiring k] [Nontrivial k]
    {V : Type*} [DecidableEq V] {s : ℕ} (e : Finset V) (x : V) :
    jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1)) ∉ jetSingleVertexPrime k s x := by
  rw [jetSingleVertexPrime_def]
  refine jetIndexedMonomial_notMem_jetVertexIdeal fun y hy ↦ ?_
  rw [mem_jetFinset, Finset.mem_singleton]
  exact Finset.ne_of_mem_erase hy

/-- Triangular power elimination: for $x \in e$ and $i \in \{0, \dots, s\}$,
$u_x^{i + 1} X_{(x, i)} \in \mathcal{J}_s(\langle m_e \rangle)$. -/
theorem pow_mul_X_mem_jetIdeal_singleton {k : Type*} [CommRing k] {V : Type*} [DecidableEq V]
    {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) (i : Fin (s + 1)) :
    (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) ^ ((i : ℕ) + 1) *
        MvPolynomial.X (x, i) ∈
      jetIdeal s (Ideal.span {sqfreeMonomial k e}) := by
  suffices h : ∀ (j : ℕ) (hj : j ≤ s),
      (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) ^ (j + 1) *
        MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) ∈
        jetIdeal s (Ideal.span {sqfreeMonomial k e}) from
    h (i : ℕ) (Nat.le_of_lt_succ i.isLt)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    let ux := jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))
    let J := jetIdeal s (Ideal.span {sqfreeMonomial k e})
    have hsplit := jetCoeff_sqfreeMonomial_split_vertex (k := k) (s := s) hx hj
    have hcoeff : jetCoeff s (sqfreeMonomial k e) j ∈ J :=
      jetCoeff_mem_jetIdeal_of_mem s (Ideal.subset_span (Set.mem_singleton _)) hj
    have hid : ux ^ (j + 1) * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) =
        ux ^ j * jetCoeff s (sqfreeMonomial k e) j -
          ∑ a : Fin j,
            (ux ^ (a.1 + 1) * MvPolynomial.X (x, ⟨a.1, by omega⟩)) *
              (ux ^ (j - 1 - a.1) * jetCoeff s (sqfreeMonomial k (e.erase x)) (j - a.1)) := by
      rw [hsplit, mul_add, Finset.mul_sum]
      have hfirst : ux ^ (j + 1) * MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) =
          ux ^ j * (MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) * ux) := by
        rw [pow_succ]; ring
      have hsum_eq :
          ∑ a : Fin j, ux ^ j * (MvPolynomial.X (x, ⟨a.1, by omega⟩) *
              jetCoeff s (sqfreeMonomial k (e.erase x)) (j - a.1)) =
            ∑ a : Fin j, (ux ^ (a.1 + 1) * MvPolynomial.X (x, ⟨a.1, by omega⟩)) *
              (ux ^ (j - 1 - a.1) * jetCoeff s (sqfreeMonomial k (e.erase x)) (j - a.1)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha_lt : a.1 < s + 1 := Nat.lt_succ_of_le (a.2.le.trans hj)
        let xa : MvPolynomial (JetVar V s) k := MvPolynomial.X (x, ⟨a.1, ha_lt⟩)
        let ca := jetCoeff s (sqfreeMonomial k (e.erase x)) (j - a.1)
        have hpow_eq : ux ^ j = ux ^ (a.1 + 1) * ux ^ (j - 1 - a.1) := by
          rw [← pow_add]
          exact congr_arg (ux ^ ·) (by have := a.2; omega)
        change ux ^ j * (xa * ca) = (ux ^ (a.1 + 1) * xa) * (ux ^ (j - 1 - a.1) * ca)
        rw [hpow_eq]
        ring
      rw [← hfirst, hsum_eq, add_sub_cancel_right]
    rw [hid]
    refine J.sub_mem (Ideal.mul_mem_left J _ hcoeff) (Submodule.sum_mem J fun a _ ↦ ?_)
    exact Ideal.mul_mem_right _ J (ih a.1 a.2 (a.2.le.trans hj))

/-- For $x \in e$ and $i \in \{0, \dots, s\}$, $u_x X_{(x, i)}$ belongs to
$\sqrt{\mathcal{J}_s(\langle m_e \rangle)}$. -/
theorem mul_X_mem_radical_jetIdeal_singleton {k : Type*} [CommRing k] {V : Type*} [DecidableEq V]
    {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) (i : Fin (s + 1)) :
    jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1)) * MvPolynomial.X (x, i) ∈
      (jetIdeal s (Ideal.span {sqfreeMonomial k e})).radical := by
  refine ⟨(i : ℕ) + 1, ?_⟩
  rw [mul_pow]
  have hEq : jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1)) ^ ((i : ℕ) + 1) *
        MvPolynomial.X (x, i) ^ ((i : ℕ) + 1) =
      (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1)) ^ ((i : ℕ) + 1) *
        MvPolynomial.X (x, i)) * MvPolynomial.X (x, i) ^ (i : ℕ) := by
    rw [pow_succ]; ring
  rw [hEq]
  exact Ideal.mul_mem_right _ _ (pow_mul_X_mem_jetIdeal_singleton hx i)

/-- In any commutative $\Bbbk[\mathcal{J}_s(V)]$-algebra $B$ in which the image of $u_x$ is a unit,
$\mathcal{J}_s(\langle m_e \rangle) B = \mathfrak{p}_x B$. -/
theorem map_jetIdeal_eq_map_jetSingleVertexPrime_of_isUnit {k : Type*} [CommRing k] {V : Type*}
    [DecidableEq V] {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e)
    (B : Type*) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B]
    (hunit : IsUnit (algebraMap (MvPolynomial (JetVar V s) k) B
      (jetIndexedMonomial k (e.erase x) 0))) :
    (jetIdeal s (Ideal.span {sqfreeMonomial k e})).map
        (algebraMap (MvPolynomial (JetVar V s) k) B) =
      (jetSingleVertexPrime k s x).map (algebraMap (MvPolynomial (JetVar V s) k) B) := by
  refine le_antisymm (Ideal.map_mono (jetIdeal_singleton_le_jetSingleVertexPrime hx)) ?_
  rw [Ideal.map_le_iff_le_comap, jetSingleVertexPrime_eq_span, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  have hupow : IsUnit (algebraMap (MvPolynomial (JetVar V s) k) B
      (jetIndexedMonomial k (e.erase x) 0) ^ ((i : ℕ) + 1)) := hunit.pow _
  obtain ⟨v, hv⟩ := hupow.exists_left_inv
  have hmem := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (JetVar V s) k) B)
    (pow_mul_X_mem_jetIdeal_singleton hx i)
  rw [map_mul, map_pow] at hmem
  have hvmem := Ideal.mul_mem_left _ v hmem
  rwa [← mul_assoc, hv, one_mul] at hvmem

/-- Over an integral domain $\Bbbk$, in any localization $B$ of $\Bbbk[\mathcal{J}_s(V)]$ away from
$u_x$, the extended ideal $\mathcal{J}_s(\langle m_e \rangle) B$ is prime. -/
theorem isPrime_map_jetIdeal_localization_away {k : Type*} [CommRing k] [IsDomain k] {V : Type*}
    [DecidableEq V] {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e)
    (B : Type*) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    ((jetIdeal s (Ideal.span {sqfreeMonomial k e})).map
      (algebraMap (MvPolynomial (JetVar V s) k) B)).IsPrime := by
  have hunit : IsUnit (algebraMap (MvPolynomial (JetVar V s) k) B
      (jetIndexedMonomial k (e.erase x) 0)) :=
    IsLocalization.Away.algebraMap_isUnit (jetIndexedMonomial k (e.erase x) 0)
  rw [map_jetIdeal_eq_map_jetSingleVertexPrime_of_isUnit hx B hunit]
  refine IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1)))) B
    (jetSingleVertexPrime k s x) (isPrime_jetSingleVertexPrime s x) ?_
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ hmem
  exact compl_monomial_notMem_jetSingleVertexPrime e x
    ((isPrime_jetSingleVertexPrime s x).mem_of_pow_mem n hmem)

/-- Primary-component contraction identity: when $\Bbbk$ is nontrivial, $\mathfrak{p}_x$ is prime,
and $B$ is a localization of $\Bbbk[\mathcal{J}_s(V)]$ at $\mathfrak{p}_x$, the contraction of
$\mathcal{J}_s(\langle m_e \rangle) B$ back to $\Bbbk[\mathcal{J}_s(V)]$ equals $\mathfrak{p}_x$. -/
theorem comap_map_jetIdeal_localization_atPrime {k : Type*} [CommRing k] [Nontrivial k]
    {V : Type*} {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e)
    [hP : (jetSingleVertexPrime k s x).IsPrime]
    (B : Type*) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.AtPrime B (jetSingleVertexPrime k s x)] :
    ((jetIdeal s (Ideal.span {sqfreeMonomial k e})).map
      (algebraMap (MvPolynomial (JetVar V s) k) B)).comap
      (algebraMap (MvPolynomial (JetVar V s) k) B) = jetSingleVertexPrime k s x := by
  classical
  have hle : ((jetIdeal s (Ideal.span {sqfreeMonomial k e})).map
      (algebraMap (MvPolynomial (JetVar V s) k) B)).comap
      (algebraMap (MvPolynomial (JetVar V s) k) B) ≤ jetSingleVertexPrime k s x := by
    calc ((jetIdeal s (Ideal.span {sqfreeMonomial k e})).map
          (algebraMap (MvPolynomial (JetVar V s) k) B)).comap
          (algebraMap (MvPolynomial (JetVar V s) k) B)
        ≤ ((jetSingleVertexPrime k s x).map
            (algebraMap (MvPolynomial (JetVar V s) k) B)).comap
            (algebraMap (MvPolynomial (JetVar V s) k) B) :=
          Ideal.comap_mono (Ideal.map_mono (jetIdeal_singleton_le_jetSingleVertexPrime hx))
      _ = jetSingleVertexPrime k s x :=
          IsLocalization.under_map_of_isPrime_disjoint (jetSingleVertexPrime k s x).primeCompl B
            hP disjoint_compl_left
  refine le_antisymm hle (jetSingleVertexPrime_le_of_saturated hx Ideal.le_comap_map fun f hf ↦ ?_)
  rw [Ideal.mem_comap, map_mul] at hf
  have hunit : IsUnit (algebraMap (MvPolynomial (JetVar V s) k) B
      (jetIndexedMonomial k (e.erase x) 0)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff B (jetSingleVertexPrime k s x) _).mpr
      (compl_monomial_notMem_jetSingleVertexPrime e x)
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have hvmem := Ideal.mul_mem_left _ v hf
  rwa [← mul_assoc, hv, one_mul] at hvmem

end SingleVertexPrimeAndPrimary

section VertexFiberSchemeAndAwayChart

universe u

/-- The affine vertex-fiber subscheme $F_{s, x} = L_s(\mathcal{J}_s(\{x\})) =
\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)] / \mathfrak{p}_x)$. -/
@[expose] noncomputable def jetVertexFiberScheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (x : V) : Scheme.{u} :=
  jetVertexSubscheme k V s (jetFinset s {x})

/-- Definitional unfolding of `jetVertexFiberScheme` as
`jetVertexSubscheme k V s (jetFinset s {x})`. -/
lemma jetVertexFiberScheme_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) (x : V) :
    jetVertexFiberScheme k V s x = jetVertexSubscheme k V s (jetFinset s {x}) := rfl

/-- Structure morphism $F_{s, x} \longrightarrow \mathrm{Spec}(\Bbbk)$ of `jetVertexFiberScheme`. -/
noncomputable def jetVertexFiberSchemeOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (x : V) : jetVertexFiberScheme k V s x ⟶ Spec (.of k) :=
  jetVertexSubschemeOver k V s (jetFinset s {x})

/-- Definitional unfolding of `jetVertexFiberSchemeOver` as
`jetVertexSubschemeOver k V s (jetFinset s {x})`. -/
lemma jetVertexFiberSchemeOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) (x : V) :
    jetVertexFiberSchemeOver k V s x = jetVertexSubschemeOver k V s (jetFinset s {x}) := by rfl

/-- Over any commutative ring $\Bbbk$ and finite $V$, $F_{s, x} \to \mathrm{Spec}(\Bbbk)$ is smooth
of relative dimension $|\mathcal{J}_s(V) \setminus \mathcal{J}_s(\{x\})|$. -/
theorem smoothOfRelativeDimension_jetVertexFiberSchemeOver (k : Type u) [CommRing k]
    (V : Type u) [Finite V] (s : ℕ) (x : V) :
    SmoothOfRelativeDimension (Nat.card { p : JetVar V s // p ∉ jetFinset s {x} })
      (jetVertexFiberSchemeOver k V s x) :=
  inferInstanceAs (SmoothOfRelativeDimension
    (Nat.card { p : JetVar V s // p ∉ jetFinset s {x} })
    (jetVertexSubschemeOver k V s (jetFinset s {x})))

/-- Over any commutative ring $\Bbbk$ and finite $V$,
$F_{s, x} \to \mathrm{Spec}(\Bbbk)$ is smooth. -/
theorem smooth_jetVertexFiberSchemeOver (k : Type u) [CommRing k] (V : Type u) [Finite V]
    (s : ℕ) (x : V) : Smooth (jetVertexFiberSchemeOver k V s x) :=
  inferInstanceAs (Smooth (jetVertexSubschemeOver k V s (jetFinset s {x})))

/-- Over any nontrivial commutative ring $\Bbbk$ and nontrivial vertex type $V$, $F_{s, x}$ has at
least two distinct scheme points. -/
theorem nontrivial_jetVertexFiberScheme (k : Type u) [CommRing k] [Nontrivial k]
    (V : Type u) [Nontrivial V] (s : ℕ) (x : V) :
    Nontrivial (jetVertexFiberScheme k V s x) := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal k
  let Q := k ⧸ q
  have : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime q).mpr hq.isPrime
  obtain ⟨y, hyx⟩ := exists_ne x
  have hy_notMem : ((y, 0) : JetVar V s) ∉ jetFinset s {x} := by
    simp only [mem_jetFinset, Finset.mem_singleton]
    exact hyx
  let W := jetFinset s ({x} : Finset V)
  let φ₀ : (MvPolynomial (JetVar V s) k ⧸ coordIdeal k W) →ₐ[k] Q :=
    (MvPolynomial.aeval (fun _ : { p : JetVar V s // p ∉ W } ↦ (0 : Q))).comp
      (coordQuotAlgEquiv k W).toAlgHom
  let φ₁ : (MvPolynomial (JetVar V s) k ⧸ coordIdeal k W) →ₐ[k] Q :=
    (MvPolynomial.aeval (fun _ : { p : JetVar V s // p ∉ W } ↦ (1 : Q))).comp
      (coordQuotAlgEquiv k W).toAlgHom
  let p₀ : PrimeSpectrum (MvPolynomial (JetVar V s) k ⧸ coordIdeal k W) :=
    ⟨RingHom.ker φ₀.toRingHom, RingHom.ker_isPrime _⟩
  let p₁ : PrimeSpectrum (MvPolynomial (JetVar V s) k ⧸ coordIdeal k W) :=
    ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  rw [jetVertexFiberScheme_def, jetVertexSubscheme_def, coordSubscheme_def]
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  let z : MvPolynomial (JetVar V s) k ⧸ coordIdeal k W :=
    (coordQuotAlgEquiv k W).symm (MvPolynomial.X ⟨(y, 0), hy_notMem⟩)
  have hz : coordQuotAlgEquiv k W z = MvPolynomial.X ⟨(y, 0), hy_notMem⟩ :=
    (coordQuotAlgEquiv k W).apply_symm_apply _
  have hz₀ : z ∈ p₀.asIdeal := by
    change (MvPolynomial.aeval (fun _ : { p : JetVar V s // p ∉ W } ↦ (0 : Q)))
      (coordQuotAlgEquiv k W z) = 0
    rw [hz, MvPolynomial.aeval_X]
  have hz₁ : z ∉ p₁.asIdeal := by
    change (MvPolynomial.aeval (fun _ : { p : JetVar V s // p ∉ W } ↦ (1 : Q)))
      (coordQuotAlgEquiv k W z) ≠ 0
    rw [hz, MvPolynomial.aeval_X]
    exact one_ne_zero
  exact hz₁ (congr_arg PrimeSpectrum.asIdeal h ▸ hz₀)

/-- Inclusion $\mathcal{J}_s(I(\{e\})) \subseteq I_{\mathrm{coord}}(\mathcal{J}_s(\{x\}))$ for
$x \in e$. -/
lemma jetIdeal_sqfreeMonomialIdeal_singleton_le_coordIdeal {k : Type*} [CommSemiring k]
    {V : Type*} {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e) :
    jetIdeal s (sqfreeMonomialIdeal k {e}) ≤ coordIdeal k (jetFinset s {x}) := by
  rw [sqfreeMonomialIdeal_singleton]
  exact jetIdeal_singleton_le_jetSingleVertexPrime hx

/-- Canonical closed immersion $j_{s, e, x} : F_{s, x} \longrightarrow J_s(I(\{e\}))$ induced by
$\mathcal{J}_s(I(\{e\})) \subseteq \mathfrak{p}_x$ when $x \in e$. -/
noncomputable def jetVertexFiberToJetScheme (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {e : Finset V} {x : V} (hx : x ∈ e) :
    jetVertexFiberScheme k V s x ⟶ jetScheme k V s (sqfreeMonomialIdeal k {e}) :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_singleton_le_coordIdeal hx)))

/-- Definitional unfolding of `jetVertexFiberToJetScheme` via `Ideal.Quotient.factor`. -/
lemma jetVertexFiberToJetScheme_def (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {e : Finset V} {x : V} (hx : x ∈ e) :
    jetVertexFiberToJetScheme k s hx =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (jetIdeal_sqfreeMonomialIdeal_singleton_le_coordIdeal hx))) := by
  rfl

/-- When $x \in e$, `jetVertexFiberToJetScheme` is a closed immersion of schemes. -/
instance instIsClosedImmersionJetVertexFiberToJetScheme (k : Type u) [CommRing k] {V : Type u}
    (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) :
    IsClosedImmersion (jetVertexFiberToJetScheme k s hx) :=
  IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (jetIdeal_sqfreeMonomialIdeal_singleton_le_coordIdeal hx))

/-- Factorization $j_{s, e, x} = \iota_{s, e, \mathcal{J}_s(\{x\})} \gg \nu_{s, \{e\}}$. -/
theorem jetVertexFiberToJetScheme_eq_comp (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {e : Finset V} {x : V} (hx : x ∈ e) :
    jetVertexFiberToJetScheme k s hx =
      jetVertexToMonomialJet k (isSingleEdgeJetCover_jetFinset_singleton s hx) ≫
        monomialJetComparison k V s {e} := by
  rw [jetVertexFiberToJetScheme_def, jetVertexToMonomialJet_def, monomialJetComparison_def]
  refine Eq.trans ?_ (Spec.map_comp _ _)
  rw [← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom) (Ideal.Quotient.factor_comp _ _).symm

/-- The closed immersion $j_{s, e, x} : F_{s, x} \to J_s(I(\{e\}))$ commutes with the structure
morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetVertexFiberToJetScheme_comp_over (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {e : Finset V} {x : V} (hx : x ∈ e) :
    jetVertexFiberToJetScheme k s hx ≫ jetSchemeOver k V s (sqfreeMonomialIdeal k {e}) =
      jetVertexFiberSchemeOver k V s x := by
  have hcomp :
      (jetVertexToMonomialJet k (isSingleEdgeJetCover_jetFinset_singleton s hx) ≫
          monomialJetComparison k V s {e}) ≫
        jetSchemeOver k V s (sqfreeMonomialIdeal k {e}) =
      jetVertexSubschemeOver k V s (jetFinset s {x}) := by
    rw [Category.assoc, monomialJetComparison_comp_over, jetVertexToMonomialJet_comp_over]
  exact congr_arg (· ≫ jetSchemeOver k V s (sqfreeMonomialIdeal k {e}))
    (jetVertexFiberToJetScheme_eq_comp k s hx) |>.trans hcomp

/-- Localized single-monomial jet chart
$J_s(I(\{e\}))_B = \mathrm{Spec}(B / \mathcal{J}_s(I(\{e\})) B)$ over a commutative
$\Bbbk[\mathcal{J}_s(V)]$-algebra $B$. -/
@[expose] noncomputable def jetLocalizedSingleChart (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (e : Finset V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    Scheme.{u} :=
  Spec (.of (B ⧸ (jetIdeal s (sqfreeMonomialIdeal k {e})).map
    (algebraMap (MvPolynomial (JetVar V s) k) B)))

/-- Definitional unfolding of `jetLocalizedSingleChart` as the spectrum of the quotient of $B$ by
$\mathcal{J}_s(I(\{e\})) B$. -/
lemma jetLocalizedSingleChart_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) (e : Finset V)
    (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetLocalizedSingleChart k V s e B =
      Spec (.of (B ⧸ (jetIdeal s (sqfreeMonomialIdeal k {e})).map
        (algebraMap (MvPolynomial (JetVar V s) k) B))) := rfl

/-- Structure morphism $J_s(I(\{e\}))_B \longrightarrow \mathrm{Spec}(B)$ of
`jetLocalizedSingleChart`. -/
noncomputable def jetLocalizedSingleChartOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (e : Finset V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetLocalizedSingleChart k V s e B ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    ((jetIdeal s (sqfreeMonomialIdeal k {e})).map (algebraMap (MvPolynomial (JetVar V s) k) B))))

/-- Definitional unfolding of `jetLocalizedSingleChartOver` via `Ideal.Quotient.mk`. -/
lemma jetLocalizedSingleChartOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (e : Finset V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetLocalizedSingleChartOver k V s e B =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((jetIdeal s (sqfreeMonomialIdeal k {e})).map
          (algebraMap (MvPolynomial (JetVar V s) k) B)))) := by rfl

/-- Localized vertex-fiber chart $(F_{s, x})_B = \mathrm{Spec}(B / \mathfrak{p}_x B)$ over a
commutative $\Bbbk[\mathcal{J}_s(V)]$-algebra $B$. -/
@[expose] noncomputable def jetVertexFiberLocalizedChart (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (x : V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    Scheme.{u} :=
  Spec (.of (B ⧸ (jetSingleVertexPrime k s x).map
    (algebraMap (MvPolynomial (JetVar V s) k) B)))

/-- Definitional unfolding of `jetVertexFiberLocalizedChart` as the spectrum of the quotient
$B / \mathfrak{p}_x B$. -/
lemma jetVertexFiberLocalizedChart_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) (x : V)
    (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetVertexFiberLocalizedChart k V s x B =
      Spec (.of (B ⧸ (jetSingleVertexPrime k s x).map
        (algebraMap (MvPolynomial (JetVar V s) k) B))) := rfl

/-- Structure morphism $(F_{s, x})_B \longrightarrow \mathrm{Spec}(B)$ of
`jetVertexFiberLocalizedChart`. -/
noncomputable def jetVertexFiberLocalizedChartOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (x : V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetVertexFiberLocalizedChart k V s x B ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    ((jetSingleVertexPrime k s x).map (algebraMap (MvPolynomial (JetVar V s) k) B))))

/-- Definitional unfolding of `jetVertexFiberLocalizedChartOver` via `Ideal.Quotient.mk`. -/
lemma jetVertexFiberLocalizedChartOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (x : V) (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B] :
    jetVertexFiberLocalizedChartOver k V s x B =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((jetSingleVertexPrime k s x).map (algebraMap (MvPolynomial (JetVar V s) k) B)))) := by rfl

/-- Equality $\mathcal{J}_s(I(\{e\})) B = \mathfrak{p}_x B$ in any localization $B$ away from
$u_x = m_{e \setminus \{x\}, 0}$. -/
lemma map_jetIdeal_sqfreeMonomialIdeal_singleton_eq_away {k : Type u} [CommRing k]
    {V : Type u} [DecidableEq V] {s : ℕ} {e : Finset V} {x : V} (hx : x ∈ e)
    (B : Type u) [CommRing B] [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    (jetIdeal s (sqfreeMonomialIdeal k {e})).map (algebraMap (MvPolynomial (JetVar V s) k) B) =
      (jetSingleVertexPrime k s x).map (algebraMap (MvPolynomial (JetVar V s) k) B) := by
  rw [sqfreeMonomialIdeal_singleton]
  exact map_jetIdeal_eq_map_jetSingleVertexPrime_of_isUnit hx B
    (IsLocalization.Away.algebraMap_isUnit (jetIndexedMonomial k (e.erase x) 0))

/-- Principal-open chart isomorphism $J_s(I(\{e\}))_B \cong (F_{s, x})_B$ over $\mathrm{Spec}(B)$
for any localization $B$ of $\Bbbk[\mathcal{J}_s(V)]$ away from $u_x = m_{e \setminus \{x\}, 0}$. -/
noncomputable def jetLocalizedSingleChartIso (k : Type u) [CommRing k] (V : Type u)
    [DecidableEq V] (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) (B : Type u) [CommRing B]
    [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    jetLocalizedSingleChart k V s e B ≅ jetVertexFiberLocalizedChart k V s x B :=
  let eqI := map_jetIdeal_sqfreeMonomialIdeal_singleton_eq_away (k := k) (s := s) hx B
  let eAlg := Ideal.quotientEquivAlgOfEq B eqI
  { hom := Spec.map (CommRingCat.ofHom eAlg.symm.toRingHom)
    inv := Spec.map (CommRingCat.ofHom eAlg.toRingHom)
    hom_inv_id := by
      change Spec.map (CommRingCat.ofHom eAlg.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom eAlg.toRingHom) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun z ↦ eAlg.symm_apply_apply z))
    inv_hom_id := by
      change Spec.map (CommRingCat.ofHom eAlg.toRingHom) ≫
          Spec.map (CommRingCat.ofHom eAlg.symm.toRingHom) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun z ↦ eAlg.apply_symm_apply z)) }

/-- The forward morphism of `jetLocalizedSingleChartIso` commutes with the structure morphisms
over $\mathrm{Spec}(B)$. -/
@[reassoc (attr := simp)]
lemma jetLocalizedSingleChartIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u)
    [DecidableEq V] (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) (B : Type u) [CommRing B]
    [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    (jetLocalizedSingleChartIso k V s hx B).hom ≫ jetVertexFiberLocalizedChartOver k V s x B =
      jetLocalizedSingleChartOver k V s e B := by
  let eAlg := Ideal.quotientEquivAlgOfEq B
    (map_jetIdeal_sqfreeMonomialIdeal_singleton_eq_away (k := k) (s := s) hx B)
  change Spec.map (CommRingCat.ofHom eAlg.symm.toRingHom) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b ↦ eAlg.symm.commutes b))

/-- The inverse morphism of `jetLocalizedSingleChartIso` commutes with the structure morphisms
over $\mathrm{Spec}(B)$. -/
@[reassoc (attr := simp)]
lemma jetLocalizedSingleChartIso_inv_comp_over (k : Type u) [CommRing k] (V : Type u)
    [DecidableEq V] (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) (B : Type u) [CommRing B]
    [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    (jetLocalizedSingleChartIso k V s hx B).inv ≫ jetLocalizedSingleChartOver k V s e B =
      jetVertexFiberLocalizedChartOver k V s x B := by
  rw [Iso.inv_comp_eq, jetLocalizedSingleChartIso_hom_comp_over]

/-- Over an integral domain $\Bbbk$, for $x \in e$ and any localization $B$ away from
$u_x = m_{e \setminus \{x\}, 0}$, the localized jet chart $J_s(I(\{e\}))_B$ is an integral
scheme. -/
theorem isIntegral_jetLocalizedSingleChart (k : Type u) [CommRing k] [IsDomain k] (V : Type u)
    [DecidableEq V] (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) (B : Type u) [CommRing B]
    [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    IsIntegral (jetLocalizedSingleChart k V s e B) := by
  rw [jetLocalizedSingleChart_def, affine_isIntegral_iff]
  change IsDomain (B ⧸ (jetIdeal s (sqfreeMonomialIdeal k {e})).map
    (algebraMap (MvPolynomial (JetVar V s) k) B))
  rw [Ideal.Quotient.isDomain_iff_prime, sqfreeMonomialIdeal_singleton]
  exact isPrime_map_jetIdeal_localization_away hx B

/-- Over an integral domain $\Bbbk$, for $x \in e$ and any localization $B$ away from
$u_x = m_{e \setminus \{x\}, 0}$, the localized jet chart $J_s(I(\{e\}))_B$ is a reduced scheme. -/
theorem isReduced_jetLocalizedSingleChart (k : Type u) [CommRing k] [IsDomain k] (V : Type u)
    [DecidableEq V] (s : ℕ) {e : Finset V} {x : V} (hx : x ∈ e) (B : Type u) [CommRing B]
    [Algebra (MvPolynomial (JetVar V s) k) B]
    [IsLocalization.Away (jetIndexedMonomial k (e.erase x) (0 : V → Fin (s + 1))) B] :
    IsReduced (jetLocalizedSingleChart k V s e B) :=
  have := isIntegral_jetLocalizedSingleChart k V s hx B
  inferInstance

end VertexFiberSchemeAndAwayChart

end PaperLib.AlgebraicGeometry
