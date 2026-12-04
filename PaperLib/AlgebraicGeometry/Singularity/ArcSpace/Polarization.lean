/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.JetIdeal
public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.MonomialIdeal

/-!
# Polarization and Depolarization on Jet Polynomial Rings and Affine Monomial Schemes

Viewing $\mathcal{J}_s(V) = V \times \{0, \dots, s\}$ as $s + 1$ polarized copies of each base
variable $x \in V$, projection $(x, i) \mapsto x$ induces the depolarization $\Bbbk$-algebra
homomorphism $\delta_s : \Bbbk[\mathcal{J}_s(V)] \toₐ[\Bbbk] \Bbbk[V]$ and exponent pushforward
$\delta_s : (\mathcal{J}_s(V) \to_0 \mathbb{N}) \to (V \to_0 \mathbb{N})$. Sending $a : V \to_0
\mathbb{N}$ to $\mathcal{P}_s(a) = \{(x, i) \in \mathcal{J}_s(V) \mid i < a(x)\}$ and $W \subseteq
\mathcal{J}_s(V)$ to $\nu_s(W)(x) = |\{i \le s \mid (x, i) \in W\}|$ yields mutually inverse
bijections between $(s + 1)$-bounded exponents on $V$ and downward jet-closed finite subsets of
$\mathcal{J}_s(V)$ compatible with squarefree monomials under $\delta_s$.

Over a commutative ring $\Bbbk$, passing to prime spectra yields the diagonal jet closed immersion
$\Delta_s : \mathrm{Spec}(\Bbbk[V]) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$, its
retraction $\pi_{s, 0}$, the affine monomial scheme $X_{\mathrm{mon}}(M) = \mathrm{Spec}(\Bbbk[V] /
I_{\mathrm{mon}}(M))$, and, when every $a \in M$ is $(s + 1)$-bounded, a Cartesian pullback square
realizing $X_{\mathrm{mon}}(M)$ as the pullback of $X(\mathcal{P}_s(M))$ along $\Delta_s$. Over a
nontrivial reduced commutative ring $\Bbbk$, polarizing $2\,\mathbf{1}_x$ at order $s = 1$ resolves
the non-reduced scheme $X_{\mathrm{mon}}(\{2\,\mathbf{1}_x\})$ via the reduced scheme
$X(\mathcal{P}_1(\{2\,\mathbf{1}_x\}))$.

## Main definitions

- `PaperLib.AlgebraicGeometry.depolarizationHom`, `PaperLib.AlgebraicGeometry.depolarizeExp`,
  `PaperLib.AlgebraicGeometry.IsJetDownwardClosed`, `PaperLib.AlgebraicGeometry.IsExpBounded`:
  depolarization $\Bbbk$-algebra homomorphism $\delta_s$, exponent pushforward, downward jet-closed
  subsets, and bounded exponents.
- `PaperLib.AlgebraicGeometry.depolarizeSupport`, `PaperLib.AlgebraicGeometry.fiberCardExp`,
  `PaperLib.AlgebraicGeometry.polarizeFinset`, `PaperLib.AlgebraicGeometry.polarizeMonomial`,
  `PaperLib.AlgebraicGeometry.polarizeDownwardClosedEquiv`: support projection, fiber-cardinality
  exponents $\nu_s(W)$, polarization subsets $\mathcal{P}_s(a)$ and monomials
  $M_s^{\mathrm{pol}}(a)$, and bijection with downward jet-closed subsets.
- `PaperLib.AlgebraicGeometry.jetZeroAlgHom`, `PaperLib.AlgebraicGeometry.expMonomialIdeal`,
  `PaperLib.AlgebraicGeometry.polarizeSet`: $0$-th jet inclusion $\iota_s$, monomial ideals
  $I_{\mathrm{mon}}(M)$, and polarized families $\mathcal{P}_s(M)$.
- `PaperLib.AlgebraicGeometry.jetDiagonalImmersion`, `PaperLib.AlgebraicGeometry.jetZeroProj`,
  `PaperLib.AlgebraicGeometry.expMonomialScheme`,
  `PaperLib.AlgebraicGeometry.expMonomialSchemeOver`,
  `PaperLib.AlgebraicGeometry.expMonomialSchemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.polarizationPullbackHom`,
  `PaperLib.AlgebraicGeometry.expMonomialSchemeEmptyIso`: diagonal jet closed immersion
  $\Delta_s$, retraction $\pi_{s, 0}$, affine monomial scheme $X_{\mathrm{mon}}(M)$, diagonal
  polarization morphism $\Delta_{s, M}$, and empty-family isomorphism.

## Main results

- `PaperLib.AlgebraicGeometry.depolarizationHom_sqfreeMonomial`,
  `PaperLib.AlgebraicGeometry.fiberCardExp_polarizeFinset`,
  `PaperLib.AlgebraicGeometry.depolarizationHom_polarizeMonomial`,
  `PaperLib.AlgebraicGeometry.polarizeFinset_fiberCardExp_iff`: monomial compatibility and
  polarization–depolarization bijection.
- `PaperLib.AlgebraicGeometry.depolarizationHom_surjective`,
  `PaperLib.AlgebraicGeometry.map_depolarizationHom_sqfreeMonomialIdeal_polarizeSet`:
  surjectivity of $\delta_s$ and ideal surjection $\delta_s(I(\mathcal{P}_s(M))) =
  I_{\mathrm{mon}}(M)$.
- `PaperLib.AlgebraicGeometry.isPullback_polarizationPullbackHom`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_expMonomialSchemeOver_empty`,
  `PaperLib.AlgebraicGeometry.smooth_expMonomialSchemeOver_empty`,
  `PaperLib.AlgebraicGeometry.not_isRadical_expMonomialIdeal_two_single`,
  `PaperLib.AlgebraicGeometry.not_isReduced_expMonomialScheme_two_single`,
  `PaperLib.AlgebraicGeometry.isReduced_monomialSubscheme_polarizeSet_two_single`,
  `PaperLib.AlgebraicGeometry.isPullback_polarizationPullbackHom_two_single`: Cartesian pullback
  square, empty-family smoothness, and single-square polarization resolution.

## References

* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Springer, 2005, Ch. 3,
  DOI `10.1007/b138602`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Springer, 2010, Section 1.6,
  DOI `10.1007/978-0-85729-106-6`.
* S. Faridi, *Monomial ideals via square-free monomial ideals*, Commutative Algebra,
  Chapman and Hall/CRC, 2005, DOI `10.1201/9781420028324.ch8`.
* E. Sbarra, *Upper bounds for local cohomology for rings with given Hilbert function*,
  Comm. Algebra (2001), DOI `10.1081/agb-100107934`.

## Tags

polarization, depolarization, jet variable, monomial ideal, affine monomial scheme,
closed immersion, pullback
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section DepolarizationAndDownwardClosed

open scoped BigOperators

/-- The depolarization $\Bbbk$-algebra homomorphism $\delta_s : \Bbbk[\mathcal{J}_s(V)] \toₐ[\Bbbk]
\Bbbk[V]$ fixing $\Bbbk$ and sending each jet variable $X_{(x, i)}$ to $X_x$. -/
@[expose] noncomputable def depolarizationHom (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    MvPolynomial (JetVar V s) k →ₐ[k] MvPolynomial V k := MvPolynomial.rename Prod.fst

/-- Definitional unfolding of `depolarizationHom`. -/
lemma depolarizationHom_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    depolarizationHom k (V := V) s = MvPolynomial.rename Prod.fst := rfl

/-- `depolarizationHom` sends each jet variable $X_{(x, i)}$ to $X_x$. -/
@[simp, grind =]
lemma depolarizationHom_X {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ) (p : JetVar V s) :
    depolarizationHom k s (MvPolynomial.X p) = MvPolynomial.X p.1 := by simp [depolarizationHom]

/-- `depolarizationHom` fixes scalar polynomials `MvPolynomial.C c`. -/
@[grind =]
lemma depolarizationHom_C {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ) (c : k) :
    depolarizationHom k (V := V) s (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [depolarizationHom]

/-- Depolarized exponent pushforward $\delta_s(A) : V \to_0 \mathbb{N}$ of $A : \mathcal{J}_s(V)
\to_0 \mathbb{N}$ along $(x, i) \mapsto x$. -/
@[expose] noncomputable def depolarizeExp {V : Type*} (s : ℕ) (A : JetVar V s →₀ ℕ) : V →₀ ℕ :=
  A.mapDomain Prod.fst

/-- Definitional unfolding of `depolarizeExp`. -/
lemma depolarizeExp_def {V : Type*} (s : ℕ) (A : JetVar V s →₀ ℕ) :
    depolarizeExp s A = A.mapDomain Prod.fst := rfl

/-- `depolarizeExp` sends the zero exponent to $0$. -/
@[simp] lemma depolarizeExp_zero {V : Type*} (s : ℕ) : depolarizeExp (V := V) s 0 = 0 := by
  simp [depolarizeExp]

/-- `depolarizeExp` pushes a single jet-variable exponent along $(x, i) \mapsto x$. -/
@[simp] lemma depolarizeExp_single {V : Type*} (s : ℕ) (p : JetVar V s) (n : ℕ) :
    depolarizeExp s (Finsupp.single p n) = Finsupp.single p.1 n := by simp [depolarizeExp]

/-- `depolarizeExp` preserves addition of exponent functions. -/
@[simp] lemma depolarizeExp_add {V : Type*} (s : ℕ) (A B : JetVar V s →₀ ℕ) :
    depolarizeExp s (A + B) = depolarizeExp s A + depolarizeExp s B := by
  simp [depolarizeExp, Finsupp.mapDomain_add]

/-- At each variable $x \in V$, $\delta_s(A)(x) = \sum_{i=0}^s A(x, i)$. -/
@[simp, grind =]
lemma depolarizeExp_apply {V : Type*} (s : ℕ) (A : JetVar V s →₀ ℕ) (x : V) :
    depolarizeExp s A x = ∑ i : Fin (s + 1), A (x, i) := by
  classical
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, Finset.sum_add_distrib]
  | single p n =>
    rcases p with ⟨y, j⟩; rw [depolarizeExp_single]; dsimp only
    by_cases hxy : y = x
    · subst hxy; rw [Finsupp.single_eq_same, Finset.sum_eq_single j]
      · simp
      · exact fun i _ hij ↦ Finsupp.single_eq_of_ne (fun h ↦ hij (Prod.ext_iff.mp h).2)
      · exact fun habs ↦ absurd (Finset.mem_univ j) habs
    · rw [Finsupp.single_eq_of_ne (Ne.symm hxy), Finset.sum_eq_zero]
      exact fun i _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hxy (Prod.ext_iff.mp h).1.symm)

/-- `depolarizationHom` sends every monomial $c X^A \in \Bbbk[\mathcal{J}_s(V)]$ to
$c X^{\delta_s(A)} \in \Bbbk[V]$. -/
@[simp, grind =]
lemma depolarizationHom_monomial {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    (A : JetVar V s →₀ ℕ) (c : k) :
    depolarizationHom k s (MvPolynomial.monomial A c) =
      MvPolynomial.monomial (depolarizeExp s A) c := by
  simp [depolarizationHom, depolarizeExp, MvPolynomial.rename_monomial]

/-- A finite subset $W \subseteq \mathcal{J}_s(V)$ is downward jet-closed if $(x, i) \in W$ and
$j \le i$ imply $(x, j) \in W$ for all $x \in V$ and $i, j \in \{0, \dots, s\}$. -/
@[expose] def IsJetDownwardClosed {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) : Prop :=
  ∀ ⦃x : V⦄ ⦃i j : Fin (s + 1)⦄, (x, i) ∈ W → j ≤ i → (x, j) ∈ W

/-- Characterization of `IsJetDownwardClosed` by downward closure along jet orders. -/
@[grind =]
lemma isJetDownwardClosed_iff {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    IsJetDownwardClosed W ↔
      ∀ ⦃x : V⦄ ⦃i j : Fin (s + 1)⦄, (x, i) ∈ W → j ≤ i → (x, j) ∈ W := Iff.rfl

/-- The empty subset of $\mathcal{J}_s(V)$ is downward jet-closed. -/
lemma isJetDownwardClosed_empty {V : Type*} {s : ℕ} :
    IsJetDownwardClosed (∅ : Finset (JetVar V s)) :=
  fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)

/-- Every full jet lift $\mathcal{J}_s(U) = U \times \{0, \dots, s\}$ is downward jet-closed. -/
lemma isJetDownwardClosed_jetFinset {V : Type*} (s : ℕ) (U : Finset V) :
    IsJetDownwardClosed (jetFinset s U) :=
  fun x i j h _ ↦ (mem_jetFinset s U (x, j)).mpr ((mem_jetFinset s U (x, i)).mp h)

/-- Downward jet-closed finite subsets of $\mathcal{J}_s(V)$ are closed under intersection. -/
lemma IsJetDownwardClosed.inter {V : Type*} {s : ℕ} [DecidableEq (JetVar V s)]
    {W₁ W₂ : Finset (JetVar V s)} (h₁ : IsJetDownwardClosed W₁) (h₂ : IsJetDownwardClosed W₂) :
    IsJetDownwardClosed (W₁ ∩ W₂) := fun _ _ _ h hji ↦ by
  rcases Finset.mem_inter.mp h with ⟨hw₁, hw₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ hw₁ hji, h₂ hw₂ hji⟩

/-- Downward jet-closed finite subsets of $\mathcal{J}_s(V)$ are closed under union. -/
lemma IsJetDownwardClosed.union {V : Type*} {s : ℕ} [DecidableEq (JetVar V s)]
    {W₁ W₂ : Finset (JetVar V s)} (h₁ : IsJetDownwardClosed W₁) (h₂ : IsJetDownwardClosed W₂) :
    IsJetDownwardClosed (W₁ ∪ W₂) := fun _ _ _ h hji ↦ by
  rcases Finset.mem_union.mp h with hw₁ | hw₂
  · exact Finset.mem_union_left _ (h₁ hw₁ hji)
  · exact Finset.mem_union_right _ (h₂ hw₂ hji)

/-- A finitely supported exponent $a : V \to_0 \mathbb{N}$ is $B$-bounded if $\forall x,\,
a(x) \le B$. -/
@[expose] def IsExpBounded {V : Type*} (B : ℕ) (a : V →₀ ℕ) : Prop := ∀ x : V, a x ≤ B

/-- Characterization of `IsExpBounded` as a pointwise upper bound on exponents. -/
@[grind =]
lemma isExpBounded_iff {V : Type*} (B : ℕ) (a : V →₀ ℕ) :
    IsExpBounded B a ↔ ∀ x : V, a x ≤ B := Iff.rfl

/-- The zero exponent function $0 : V \to_0 \mathbb{N}$ is $B$-bounded for every $B$. -/
lemma isExpBounded_zero {V : Type*} (B : ℕ) : IsExpBounded B (0 : V →₀ ℕ) := fun _ ↦ Nat.zero_le B

/-- Monotonicity of `IsExpBounded` in the upper bound $B$. -/
lemma IsExpBounded.mono {V : Type*} {B₁ B₂ : ℕ} {a : V →₀ ℕ} (hB : B₁ ≤ B₂)
    (ha : IsExpBounded B₁ a) : IsExpBounded B₂ a := fun x ↦ (ha x).trans hB

/-- Over any nontrivial $V$, there exists a nonempty downward jet-closed finite subset of
$\mathcal{J}_s(V)$. -/
lemma exists_nonempty_isJetDownwardClosed {V : Type*} [Nontrivial V] (s : ℕ) :
    ∃ W : Finset (JetVar V s), W.Nonempty ∧ IsJetDownwardClosed W := by
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  exact ⟨jetFinset s {x}, ⟨(x, 0), by simp⟩, isJetDownwardClosed_jetFinset s {x}⟩

/-- Over any nontrivial $V$, there exists a finite subset of $\mathcal{J}_{s+1}(V)$ that is not
downward jet-closed. -/
lemma exists_not_isJetDownwardClosed {V : Type*} [Nontrivial V] (s : ℕ) :
    ∃ W : Finset (JetVar V (s + 1)), ¬ IsJetDownwardClosed W := by
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  refine ⟨{(x, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ s)⟩)}, fun h ↦ ?_⟩
  have hmem := h (j := (0 : Fin (s + 2))) (Finset.mem_singleton_self _) (Fin.zero_le _)
  exact Nat.zero_ne_one (congr_arg Fin.val (Prod.ext_iff.mp (Finset.mem_singleton.mp hmem)).2)

/-- Over any nontrivial $V$, there exists a nonzero $(s + 1)$-bounded exponent on $V$. -/
lemma exists_ne_zero_isExpBounded {V : Type*} [Nontrivial V] (s : ℕ) :
    ∃ a : V →₀ ℕ, a ≠ 0 ∧ IsExpBounded (s + 1) a := by
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  refine ⟨Finsupp.single x (s + 1), Finsupp.single_ne_zero.mpr (Nat.succ_ne_zero s), fun y ↦ ?_⟩
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hxy)]; exact Nat.zero_le _

/-- Over any nontrivial $V$, there exists a finitely supported exponent on $V$ failing
`IsExpBounded B`. -/
lemma exists_not_isExpBounded {V : Type*} [Nontrivial V] (B : ℕ) :
    ∃ a : V →₀ ℕ, ¬ IsExpBounded B a := by
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  refine ⟨Finsupp.single x (B + 1), fun h ↦ ?_⟩
  have hx := h x; rw [Finsupp.single_eq_same] at hx; exact Nat.not_succ_le_self B hx

end DepolarizationAndDownwardClosed

section PolarizationBijection

open scoped BigOperators

/-- The depolarized vertex support $\delta_s(W) = \{x \in V \mid \exists i \le s,\, (x, i) \in W\}$
of a finite jet subset $W \subseteq \mathcal{J}_s(V)$. -/
@[expose] noncomputable def depolarizeSupport {V : Type*} {s : ℕ}
    (W : Finset (JetVar V s)) : Finset V :=
  let _ := Classical.decEq V; W.image Prod.fst

/-- Definitional unfolding of `depolarizeSupport`. -/
lemma depolarizeSupport_def {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    depolarizeSupport W = (let _ := Classical.decEq V; W.image Prod.fst) := rfl

/-- Membership criterion for the depolarized vertex support `depolarizeSupport`. -/
@[grind =]
lemma mem_depolarizeSupport {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V) :
    x ∈ depolarizeSupport W ↔ ∃ i : Fin (s + 1), (x, i) ∈ W := by
  classical
  simp only [depolarizeSupport, Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]

/-- The depolarized support of the empty jet subset is empty. -/
@[simp] lemma depolarizeSupport_empty {V : Type*} {s : ℕ} :
    depolarizeSupport (∅ : Finset (JetVar V s)) = ∅ := by ext x; simp [mem_depolarizeSupport]

/-- Monotonicity of $W \mapsto \delta_s(W)$ under inclusion of finite jet subsets. -/
lemma depolarizeSupport_mono {V : Type*} {s : ℕ} {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    depolarizeSupport W₁ ⊆ depolarizeSupport W₂ := fun x hx ↦ by
  rcases (mem_depolarizeSupport W₁ x).mp hx with ⟨i, hi⟩
  exact (mem_depolarizeSupport W₂ x).mpr ⟨i, h hi⟩

/-- The fiber-cardinality exponent $\nu_s(W) : V \to_0 \mathbb{N}$ of a finite jet subset
$W \subseteq \mathcal{J}_s(V)$, counting the jet coordinates above each vertex $x \in V$. -/
@[expose] noncomputable def fiberCardExp {V : Type*} {s : ℕ}
    (W : Finset (JetVar V s)) : V →₀ ℕ :=
  ∑ p ∈ W, Finsupp.single p.1 1

/-- Definitional unfolding of `fiberCardExp`. -/
lemma fiberCardExp_def {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    fiberCardExp W = ∑ p ∈ W, Finsupp.single p.1 1 := rfl

/-- Pointwise evaluation of `fiberCardExp` as $|\{p \in W \mid \pi_1(p) = x\}|$. -/
lemma fiberCardExp_apply_eq_card_filter {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V)
    [DecidablePred fun p : JetVar V s ↦ p.1 = x] :
    fiberCardExp W x = (W.filter fun p ↦ p.1 = x).card := by
  classical
  have hsum : (∑ p ∈ W, Finsupp.single p.1 1 : V →₀ ℕ) x =
      ∑ p ∈ W, (Finsupp.single p.1 1 : V →₀ ℕ) x := by
    induction W using Finset.induction_on with
    | empty => simp
    | insert a S ha _ => simp [Finset.sum_insert ha]
  have hfilt : W.filter (p := fun p ↦ p.1 = x) = W.filter (fun p ↦ p.1 = x) := by
    ext p; simp [Finset.mem_filter]
  rw [fiberCardExp, hsum, hfilt, Finset.card_filter]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).symm
  by_cases hpx : p.1 = x <;> simp [hpx]

/-- Pointwise evaluation of `fiberCardExp` as $|\{i \le s \mid (x, i) \in W\}|$. -/
@[simp, grind =]
lemma fiberCardExp_apply {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V)
    [DecidablePred fun i : Fin (s + 1) ↦ (x, i) ∈ W] :
    fiberCardExp W x = (Finset.univ.filter fun i : Fin (s + 1) ↦ (x, i) ∈ W).card := by
  let _ := Classical.decEq V
  rw [fiberCardExp_apply_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro ⟨y, i⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hW, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hW⟩
  · intro ⟨y₁, i₁⟩ hp₁ ⟨y₂, i₂⟩ hp₂ hEq
    exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      (Fin.ext (congr_arg Fin.val hEq))
  · exact fun i hi ↦ ⟨(x, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩

/-- Every fiber-cardinality exponent $\nu_s(W)$ on $\mathcal{J}_s(V)$ is $(s + 1)$-bounded. -/
lemma isExpBounded_fiberCardExp {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    IsExpBounded (s + 1) (fiberCardExp W) := by
  classical
  intro x; rw [fiberCardExp_apply]; exact (Finset.card_le_univ _).trans (by simp)

/-- The fiber-cardinality exponent of the empty jet subset is $0$. -/
@[simp] lemma fiberCardExp_empty {V : Type*} {s : ℕ} :
    fiberCardExp (∅ : Finset (JetVar V s)) = 0 := by simp [fiberCardExp]

/-- Inserting $p \notin W$ increments $\nu_s(W)$ by $\mathbf{1}_{p.1}$. -/
lemma fiberCardExp_insert_of_notMem {V : Type*} {s : ℕ} [DecidableEq (JetVar V s)]
    {p : JetVar V s} {W : Finset (JetVar V s)} (hp : p ∉ W) :
    fiberCardExp (insert p W) = Finsupp.single p.1 1 + fiberCardExp W := by
  rw [fiberCardExp, fiberCardExp, Finset.sum_insert hp]

/-- The support of `fiberCardExp` coincides with `depolarizeSupport`. -/
@[simp] lemma support_fiberCardExp {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    (fiberCardExp W).support = depolarizeSupport W := by
  classical ext x; simp [mem_depolarizeSupport]

/-- `depolarizationHom` sends every squarefree jet monomial $m_W \in \Bbbk[\mathcal{J}_s(V)]$ to
$X^{\nu_s(W)} \in \Bbbk[V]$. -/
@[simp, grind =]
theorem depolarizationHom_sqfreeMonomial {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) :
    depolarizationHom k s (sqfreeMonomial k W) = MvPolynomial.monomial (fiberCardExp W) 1 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert p S hp ih =>
    rw [sqfreeMonomial_insert hp, map_mul, depolarizationHom_X, ih,
      fiberCardExp_insert_of_notMem hp, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul]

/-- The polarization finite subset $\mathcal{P}_s(a) = \{(x, i) \in \mathcal{J}_s(V) \mid
i < a(x)\}$ associated to $a : V \to_0 \mathbb{N}$. -/
@[expose] def polarizeFinset {V : Type*} (s : ℕ) (a : V →₀ ℕ) : Finset (JetVar V s) :=
  (jetFinset s a.support).filter fun p ↦ (p.2 : ℕ) < a p.1

/-- Definitional unfolding of `polarizeFinset`. -/
lemma polarizeFinset_def {V : Type*} (s : ℕ) (a : V →₀ ℕ) :
    polarizeFinset s a = (jetFinset s a.support).filter fun p ↦ (p.2 : ℕ) < a p.1 := rfl

/-- The squarefree polarization monomial $M_s^{\mathrm{pol}}(a) = m_{\mathcal{P}_s(a)} \in
\Bbbk[\mathcal{J}_s(V)]$ of $a : V \to_0 \mathbb{N}$. -/
@[expose] noncomputable def polarizeMonomial (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (a : V →₀ ℕ) : MvPolynomial (JetVar V s) k := sqfreeMonomial k (polarizeFinset s a)

/-- Definitional unfolding of `polarizeMonomial`. -/
lemma polarizeMonomial_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) (a : V →₀ ℕ) :
    polarizeMonomial k s a = sqfreeMonomial k (polarizeFinset s a) := rfl

/-- Membership criterion for the polarization subset `polarizeFinset`. -/
@[simp, grind =]
lemma mem_polarizeFinset {V : Type*} {s : ℕ} {a : V →₀ ℕ} {p : JetVar V s} :
    p ∈ polarizeFinset s a ↔ (p.2 : ℕ) < a p.1 := by
  simp only [polarizeFinset, Finset.mem_filter, mem_jetFinset, Finsupp.mem_support_iff,
    and_iff_right_iff_imp]
  omega

/-- The polarization subset of the zero exponent is empty. -/
@[simp] lemma polarizeFinset_zero {V : Type*} (s : ℕ) : polarizeFinset s (0 : V →₀ ℕ) = ∅ := by
  ext p; simp

/-- The polarization monomial of the zero exponent is $1$. -/
@[simp] lemma polarizeMonomial_zero {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ) :
    polarizeMonomial k s (0 : V →₀ ℕ) = 1 := by simp [polarizeMonomial]

/-- The depolarized support of $\mathcal{P}_s(a)$ is the support of $a$. -/
@[simp] lemma depolarizeSupport_polarizeFinset {V : Type*} (s : ℕ) (a : V →₀ ℕ) :
    depolarizeSupport (polarizeFinset s a) = a.support := by
  ext x; simp only [mem_depolarizeSupport, mem_polarizeFinset, Finsupp.mem_support_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun hx ↦ ⟨0, Nat.pos_of_ne_zero hx⟩⟩

/-- Every polarization subset $\mathcal{P}_s(a) \subseteq \mathcal{J}_s(V)$ is downward
jet-closed. -/
lemma isJetDownwardClosed_polarizeFinset {V : Type*} (s : ℕ) (a : V →₀ ℕ) :
    IsJetDownwardClosed (polarizeFinset s a) := fun _ _ _ hi hji ↦
  mem_polarizeFinset.mpr (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hji)
    (mem_polarizeFinset.mp hi))

/-- If $a : V \to_0 \mathbb{N}$ is $(s + 1)$-bounded, then $\nu_s(\mathcal{P}_s(a)) = a$. -/
theorem fiberCardExp_polarizeFinset {V : Type*} {s : ℕ} {a : V →₀ ℕ}
    (ha : IsExpBounded (s + 1) a) : fiberCardExp (polarizeFinset s a) = a := by
  classical
  ext x; rw [fiberCardExp_apply, ← Finset.card_range (a x)]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
  · exact fun i hi ↦ Finset.mem_range.mpr (mem_polarizeFinset.mp (Finset.mem_filter.mp hi).2)
  · exact fun _ _ _ _ hEq ↦ Fin.ext hEq
  · intro m hm
    have hma : m < a x := Finset.mem_range.mp hm
    exact ⟨⟨m, Nat.lt_of_lt_of_le hma (ha x)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_polarizeFinset.mpr hma⟩, rfl⟩

/-- If $a : V \to_0 \mathbb{N}$ is $(s + 1)$-bounded, then `depolarizationHom` sends
$M_s^{\mathrm{pol}}(a)$ to $X^a \in \Bbbk[V]$. -/
theorem depolarizationHom_polarizeMonomial {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    {a : V →₀ ℕ} (ha : IsExpBounded (s + 1) a) :
    depolarizationHom k s (polarizeMonomial k s a) = MvPolynomial.monomial a 1 := by
  rw [polarizeMonomial_def, depolarizationHom_sqfreeMonomial, fiberCardExp_polarizeFinset ha]

/-- For $W \subseteq \mathcal{J}_s(V)$ finite, $\mathcal{P}_s(\nu_s(W)) = W$ iff $W$ is downward
jet-closed. -/
theorem polarizeFinset_fiberCardExp_iff {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) :
    polarizeFinset s (fiberCardExp W) = W ↔ IsJetDownwardClosed W := by
  refine ⟨fun h ↦ h ▸ isJetDownwardClosed_polarizeFinset s (fiberCardExp W), fun hW ↦ ?_⟩
  classical
  ext ⟨x, i⟩; rw [mem_polarizeFinset, fiberCardExp_apply]; dsimp only
  constructor
  · intro hlt; by_contra hxW
    have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ (x, j) ∈ W) ⊆ Finset.Iio i :=
      fun j hj ↦ Finset.mem_Iio.mpr
        (lt_of_not_ge fun hij ↦ hxW (hW (Finset.mem_filter.mp hj).2 hij))
    exact Nat.not_lt_of_ge (by simpa [Fin.card_Iio] using Finset.card_le_card hsub) hlt
  · intro hxW
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin (s + 1) ↦ (x, j) ∈ W) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hW hxW (Finset.mem_Iic.mp hj)⟩
    exact Nat.lt_of_succ_le (by simpa [Fin.card_Iic] using Finset.card_le_card hsub)

/-- Canonical equivalence between $(s + 1)$-bounded finitely supported exponent functions on $V$
and downward jet-closed finite subsets of $\mathcal{J}_s(V)$. -/
@[expose] noncomputable def polarizeDownwardClosedEquiv (V : Type*) (s : ℕ) :
    { a : V →₀ ℕ // IsExpBounded (s + 1) a } ≃
      { W : Finset (JetVar V s) // IsJetDownwardClosed W } where
  toFun a := ⟨polarizeFinset s a.1, isJetDownwardClosed_polarizeFinset s a.1⟩
  invFun W := ⟨fiberCardExp W.1, isExpBounded_fiberCardExp W.1⟩
  left_inv a := Subtype.ext (fiberCardExp_polarizeFinset a.2)
  right_inv W := Subtype.ext ((polarizeFinset_fiberCardExp_iff W.1).mpr W.2)

/-- Forward action of `polarizeDownwardClosedEquiv` via `polarizeFinset`. -/
@[simp, grind =]
lemma polarizeDownwardClosedEquiv_apply (V : Type*) (s : ℕ)
    (a : { a : V →₀ ℕ // IsExpBounded (s + 1) a }) :
    polarizeDownwardClosedEquiv V s a =
      ⟨polarizeFinset s a.1, isJetDownwardClosed_polarizeFinset s a.1⟩ := rfl

/-- Inverse action of `polarizeDownwardClosedEquiv` via `fiberCardExp`. -/
@[simp, grind =]
lemma polarizeDownwardClosedEquiv_symm_apply (V : Type*) (s : ℕ)
    (W : { W : Finset (JetVar V s) // IsJetDownwardClosed W }) :
    (polarizeDownwardClosedEquiv V s).symm W =
      ⟨fiberCardExp W.1, isExpBounded_fiberCardExp W.1⟩ := rfl

end PolarizationBijection

section DiagonalAndExpMonomialIdeal

/-- The $0$-th jet coordinate $\Bbbk$-algebra inclusion $\iota_s : \Bbbk[V] \toₐ[\Bbbk]
\Bbbk[\mathcal{J}_s(V)]$ sending each $X_x$ to $X_{(x, 0)}$. -/
@[expose] noncomputable def jetZeroAlgHom (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    MvPolynomial V k →ₐ[k] MvPolynomial (JetVar V s) k := MvPolynomial.rename fun x ↦ (x, 0)

/-- Definitional unfolding of `jetZeroAlgHom`. -/
lemma jetZeroAlgHom_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    jetZeroAlgHom k (V := V) s = MvPolynomial.rename fun x ↦ (x, 0) := rfl

/-- `jetZeroAlgHom` sends each base variable $X_x$ to the $0$-th jet variable $X_{(x, 0)}$. -/
@[simp, grind =]
lemma jetZeroAlgHom_X {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ) (x : V) :
    jetZeroAlgHom k s (MvPolynomial.X x) = MvPolynomial.X (x, 0) := by simp [jetZeroAlgHom]

/-- `jetZeroAlgHom` fixes scalar polynomials `MvPolynomial.C c`. -/
@[grind =]
lemma jetZeroAlgHom_C {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ) (c : k) :
    jetZeroAlgHom k (V := V) s (MvPolynomial.C c) = MvPolynomial.C c := by simp [jetZeroAlgHom]

/-- `depolarizationHom` is a left inverse to `jetZeroAlgHom`: $\delta_s \circ \iota_s =
\mathrm{id}_{\Bbbk[V]}$. -/
@[simp]
theorem depolarizationHom_comp_jetZeroAlgHom (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    (depolarizationHom k (V := V) s).comp (jetZeroAlgHom k s) = AlgHom.id k (MvPolynomial V k) := by
  apply MvPolynomial.algHom_ext; intro x; simp

/-- Pointwise left-inverse identity $\delta_s(\iota_s(f)) = f$. -/
@[simp]
lemma depolarizationHom_jetZeroAlgHom {k : Type*} [CommSemiring k] {V : Type*} (s : ℕ)
    (f : MvPolynomial V k) : depolarizationHom k s (jetZeroAlgHom k s f) = f :=
  AlgHom.congr_fun (depolarizationHom_comp_jetZeroAlgHom k s) f

/-- `depolarizationHom` is surjective over every commutative semiring $\Bbbk$. -/
theorem depolarizationHom_surjective (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    Function.Surjective (depolarizationHom k (V := V) s) :=
  fun f ↦ ⟨jetZeroAlgHom k s f, depolarizationHom_jetZeroAlgHom s f⟩

/-- At jet order $s = 0$, $\iota_0 \circ \delta_0 = \mathrm{id}_{\Bbbk[\mathcal{J}_0(V)]}$. -/
@[simp]
theorem jetZeroAlgHom_zero_comp_depolarizationHom (k : Type*) [CommSemiring k] {V : Type*} :
    (jetZeroAlgHom k (V := V) 0).comp (depolarizationHom k 0) =
      AlgHom.id k (MvPolynomial (JetVar V 0) k) := by
  apply MvPolynomial.algHom_ext; rintro ⟨x, i⟩; rw [Fin.eq_zero i]; simp

/-- The monomial ideal $I_{\mathrm{mon}}(M) = \langle X^a \mid a \in M \rangle \subseteq \Bbbk[V]$
generated by a family $M$ of finitely supported exponents on $V$. -/
@[expose] noncomputable def expMonomialIdeal (k : Type*) [CommSemiring k] {V : Type*}
    (M : Set (V →₀ ℕ)) : Ideal (MvPolynomial V k) :=
  Ideal.span ((fun a ↦ MvPolynomial.monomial a (1 : k)) '' M)

/-- Definitional unfolding of `expMonomialIdeal`. -/
lemma expMonomialIdeal_def (k : Type*) [CommSemiring k] {V : Type*} (M : Set (V →₀ ℕ)) :
    expMonomialIdeal k M = Ideal.span ((fun a ↦ MvPolynomial.monomial a (1 : k)) '' M) := rfl

/-- Every generator $X^a$ with $a \in M$ belongs to `expMonomialIdeal`. -/
lemma monomial_mem_expMonomialIdeal {k : Type*} [CommSemiring k] {V : Type*} {M : Set (V →₀ ℕ)}
    {a : V →₀ ℕ} (ha : a ∈ M) : MvPolynomial.monomial a (1 : k) ∈ expMonomialIdeal k M :=
  Ideal.subset_span ⟨a, ha, rfl⟩

/-- The monomial ideal generated by the empty exponent family is $\bot$. -/
@[simp] theorem expMonomialIdeal_empty (k : Type*) [CommSemiring k] {V : Type*} :
    expMonomialIdeal k (∅ : Set (V →₀ ℕ)) = ⊥ := by simp [expMonomialIdeal]

/-- The monomial ideal generated by $\{a\}$ is the principal ideal $\langle X^a \rangle$. -/
@[simp] theorem expMonomialIdeal_singleton (k : Type*) [CommSemiring k] {V : Type*} (a : V →₀ ℕ) :
    expMonomialIdeal k ({a} : Set (V →₀ ℕ)) = Ideal.span {MvPolynomial.monomial a (1 : k)} := by
  simp [expMonomialIdeal]

/-- `expMonomialIdeal` carries unions of exponent families to suprema of ideals. -/
theorem expMonomialIdeal_union (k : Type*) [CommSemiring k] {V : Type*}
    (M₁ M₂ : Set (V →₀ ℕ)) :
    expMonomialIdeal k (M₁ ∪ M₂) = expMonomialIdeal k M₁ ⊔ expMonomialIdeal k M₂ := by
  rw [expMonomialIdeal, expMonomialIdeal, expMonomialIdeal, Set.image_union, Ideal.span_union]

/-- Monotonicity of $M \mapsto I_{\mathrm{mon}}(M)$ under inclusion of exponent families. -/
theorem expMonomialIdeal_mono {k : Type*} [CommSemiring k] {V : Type*} {M₁ M₂ : Set (V →₀ ℕ)}
    (h : M₁ ⊆ M₂) : expMonomialIdeal k M₁ ≤ expMonomialIdeal k M₂ :=
  Ideal.span_mono (Set.image_mono h)

/-- The polarized generator family $\mathcal{P}_s(M) = \{\mathcal{P}_s(a) \mid a \in M\}$. -/
@[expose] def polarizeSet {V : Type*} (s : ℕ) (M : Set (V →₀ ℕ)) : Set (Finset (JetVar V s)) :=
  polarizeFinset s '' M

/-- Definitional unfolding of `polarizeSet`. -/
lemma polarizeSet_def {V : Type*} (s : ℕ) (M : Set (V →₀ ℕ)) :
    polarizeSet s M = polarizeFinset s '' M := rfl

/-- Membership criterion for the polarized family `polarizeSet`. -/
@[grind =]
lemma mem_polarizeSet_iff {V : Type*} {s : ℕ} {M : Set (V →₀ ℕ)} {W : Finset (JetVar V s)} :
    W ∈ polarizeSet s M ↔ ∃ a ∈ M, polarizeFinset s a = W := Iff.rfl

/-- For every $a \in M$, $\mathcal{P}_s(a)$ belongs to $\mathcal{P}_s(M)$. -/
lemma polarizeFinset_mem_polarizeSet {V : Type*} (s : ℕ) {M : Set (V →₀ ℕ)} {a : V →₀ ℕ}
    (ha : a ∈ M) : polarizeFinset s a ∈ polarizeSet s M := ⟨a, ha, rfl⟩

/-- Polarizing the empty exponent family yields the empty set. -/
@[simp] lemma polarizeSet_empty {V : Type*} (s : ℕ) :
    polarizeSet s (∅ : Set (V →₀ ℕ)) = ∅ := by simp [polarizeSet]

/-- Polarizing a singleton exponent family $\{a\}$ yields $\{\mathcal{P}_s(a)\}$. -/
@[simp] lemma polarizeSet_singleton {V : Type*} (s : ℕ) (a : V →₀ ℕ) :
    polarizeSet s ({a} : Set (V →₀ ℕ)) = {polarizeFinset s a} := by simp [polarizeSet]

/-- Monotonicity of $M \mapsto \mathcal{P}_s(M)$ under inclusion of exponent families. -/
lemma polarizeSet_mono {V : Type*} (s : ℕ) {M₁ M₂ : Set (V →₀ ℕ)} (h : M₁ ⊆ M₂) :
    polarizeSet s M₁ ⊆ polarizeSet s M₂ := Set.image_mono h

/-- When every $a \in M$ is $(s + 1)$-bounded, `depolarizationHom` maps $I(\mathcal{P}_s(M))$ onto
$I_{\mathrm{mon}}(M)$. -/
theorem map_depolarizationHom_sqfreeMonomialIdeal_polarizeSet (k : Type*) [CommSemiring k]
    {V : Type*} (s : ℕ) {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    (sqfreeMonomialIdeal k (polarizeSet s M)).map (depolarizationHom k s).toRingHom =
      expMonomialIdeal k M := by
  rw [sqfreeMonomialIdeal_def, Ideal.map_span, polarizeSet_def, expMonomialIdeal_def,
    ← Set.image_comp, ← Set.image_comp]
  refine congr_arg Ideal.span (Set.image_congr fun a ha ↦ ?_)
  change depolarizationHom k s (polarizeMonomial k s a) = MvPolynomial.monomial a 1
  exact depolarizationHom_polarizeMonomial (hM a ha)

/-- For every $x \in V$, $2\,\mathbf{1}_x : V \to_0 \mathbb{N}$ is $(1 + 1)$-bounded. -/
lemma isExpBounded_two_single {V : Type*} (x : V) : IsExpBounded 2 (Finsupp.single x 2) := by
  classical
  intro y; by_cases hxy : x = y
  · subst hxy; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hxy)]; exact Nat.zero_le 2

/-- Over any nontrivial commutative semiring $\Bbbk$ and $x \in V$, the ideal
$I_{\mathrm{mon}}(\{2\,\mathbf{1}_x\}) = \langle X_x^2 \rangle \subseteq \Bbbk[V]$ is not
radical. -/
theorem not_isRadical_expMonomialIdeal_two_single (k : Type*) [CommSemiring k] [Nontrivial k]
    {V : Type*} (x : V) :
    ¬ (expMonomialIdeal k ({Finsupp.single x 2} : Set (V →₀ ℕ))).IsRadical := by
  classical
  intro hrad
  have hx2 : (MvPolynomial.X x : MvPolynomial V k) ^ 2 ∈
      expMonomialIdeal k ({Finsupp.single x 2} : Set (V →₀ ℕ)) := by
    have hpow : (MvPolynomial.X x : MvPolynomial V k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single x 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add, one_mul]
    rw [hpow]; exact monomial_mem_expMonomialIdeal (Set.mem_singleton _)
  have hx1 := hrad ⟨2, hx2⟩
  have hkill : ∀ f ∈ expMonomialIdeal k ({Finsupp.single x 2} : Set (V →₀ ℕ)),
      ∀ m : V →₀ ℕ, m x < 2 → f.coeff m = 0 := by
    intro f hf; refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, rfl⟩ m hm
      rw [Set.mem_singleton_iff.mp ha, MvPolynomial.coeff_monomial]
      split_ifs with hma
      · subst hma; simp at hm
      · rfl
    · intro m _; simp
    · intro _ _ _ _ ih₁ ih₂ m hm; simp [ih₁ m hm, ih₂ m hm]
    · intro g f _ ih m hm
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum : p.1 x + p.2 x = m x := by
        simpa using congr_arg (fun d : V →₀ ℕ ↦ d x) (Finset.mem_antidiagonal.mp hp)
      rw [ih p.2 (by omega), mul_zero]
  have h10 := hkill _ hx1 (Finsupp.single x 1) (by simp)
  simp only [MvPolynomial.coeff_X] at h10; exact one_ne_zero h10

end DiagonalAndExpMonomialIdeal

section PolarizationSchemePullback

open CategoryTheory CategoryTheory.Limits

universe u

private lemma isPushout_quotient_of_map_eq {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (I : Ideal A) (J : Ideal B) (hIJ : I.map φ = J) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Ideal.quotientMap J φ (hIJ ▸ Ideal.le_comap_map)))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  have hw : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
      CommRingCat.ofHom (Ideal.quotientMap J φ (hIJ ▸ Ideal.le_comap_map)) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) := by ext x; rfl
  refine ⟨⟨hw⟩, ⟨PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩⟩
  have hcond : ∀ x : A, s.inl.hom (Ideal.Quotient.mk I x) = s.inr.hom (φ x) := fun x ↦
    congr_arg (fun f : CommRingCat.of A ⟶ s.pt ↦ f.hom x) s.condition
  have hker : J ≤ RingHom.ker s.inr.hom := by
    rw [← hIJ, Ideal.map_le_iff_le_comap]; intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← hcond x, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift J s.inr.hom (fun b hb ↦ hker hb)), ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x; exact (hcond x).symm
  · apply CommRingCat.hom_ext; ext b; rfl
  · intro m _ hm₂; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext b
    exact congr_arg (fun f : CommRingCat.of B ⟶ s.pt ↦ f.hom b) hm₂

private lemma not_isIso_specMap_of_not_injective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : ¬ Function.Injective φ) :
    ¬ IsIso (Spec.map (CommRingCat.ofHom φ)) := by
  intro hiso; apply hφ
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom φ).op) := hiso
  have : IsIso (CommRingCat.ofHom φ).op :=
    isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom φ).op
  have : IsIso (CommRingCat.ofHom φ) := isIso_of_op (CommRingCat.ofHom φ)
  exact (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom φ)).1

/-- The diagonal jet closed immersion $\Delta_s : \mathrm{Spec}(\Bbbk[V]) \hookrightarrow
\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ induced by `depolarizationHom`. -/
@[expose] noncomputable def jetDiagonalImmersion (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    Spec (.of (MvPolynomial V k)) ⟶ Spec (.of (MvPolynomial (JetVar V s) k)) :=
  Spec.map (CommRingCat.ofHom (depolarizationHom k s).toRingHom)

/-- Definitional unfolding of `jetDiagonalImmersion`. -/
lemma jetDiagonalImmersion_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetDiagonalImmersion k V s =
      Spec.map (CommRingCat.ofHom (depolarizationHom k s).toRingHom) := rfl

/-- The $0$-th jet coordinate projection $\pi_{s, 0} : \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)]) \to
\mathrm{Spec}(\Bbbk[V])$ induced by `jetZeroAlgHom`. -/
@[expose] noncomputable def jetZeroProj (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    Spec (.of (MvPolynomial (JetVar V s) k)) ⟶ Spec (.of (MvPolynomial V k)) :=
  Spec.map (CommRingCat.ofHom (jetZeroAlgHom k s).toRingHom)

/-- Definitional unfolding of `jetZeroProj`. -/
lemma jetZeroProj_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetZeroProj k V s = Spec.map (CommRingCat.ofHom (jetZeroAlgHom k s).toRingHom) := rfl

/-- `jetDiagonalImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionJetDiagonal (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) : IsClosedImmersion (jetDiagonalImmersion k V s) :=
  IsClosedImmersion.spec_of_surjective _ (depolarizationHom_surjective k s)

/-- The diagonal jet closed immersion $\Delta_s$ is a morphism over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetDiagonalImmersion_comp_over (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetDiagonalImmersion k V s ≫ Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      Spec.algebraMap k (MvPolynomial V k) := by
  dsimp only [jetDiagonalImmersion, Spec.algebraMap]; rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (depolarizationHom k (V := V) s).commutes c))

/-- The $0$-th jet coordinate projection $\pi_{s, 0}$ is a morphism over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetZeroProj_comp_over (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetZeroProj k V s ≫ Spec.algebraMap k (MvPolynomial V k) =
      Spec.algebraMap k (MvPolynomial (JetVar V s) k) := by
  dsimp only [jetZeroProj, Spec.algebraMap]; rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (jetZeroAlgHom k (V := V) s).commutes c))

/-- `jetZeroProj` retracts `jetDiagonalImmersion`: $\Delta_s \gg \pi_{s, 0} =
\mathbb{1}_{\mathrm{Spec}(\Bbbk[V])}$. -/
@[reassoc (attr := simp)]
lemma jetDiagonalImmersion_comp_jetZeroProj (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetDiagonalImmersion k V s ≫ jetZeroProj k V s = 𝟙 (Spec (.of (MvPolynomial V k))) := by
  dsimp only [jetDiagonalImmersion, jetZeroProj]; rw [← Spec.map_comp, ← Spec.map_id]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun f ↦ depolarizationHom_jetZeroAlgHom s f))

/-- The $0$-th jet coordinate projection $\pi_{s, 0}$ is a surjective morphism of schemes. -/
theorem surjective_jetZeroProj (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    Surjective (jetZeroProj k V s) := by
  have : Surjective (jetDiagonalImmersion k V s ≫ jetZeroProj k V s) := by
    rw [jetDiagonalImmersion_comp_jetZeroProj]; infer_instance
  exact Surjective.of_comp (jetDiagonalImmersion k V s) (jetZeroProj k V s)

attribute [instance] surjective_jetZeroProj

/-- At jet order $s = 0$, the diagonal jet immersion $\Delta_0$ is an isomorphism of schemes. -/
theorem isIso_jetDiagonalImmersion_zero (k : Type u) [CommRing k] (V : Type u) :
    IsIso (jetDiagonalImmersion k V 0) := by
  refine ⟨⟨jetZeroProj k V 0, jetDiagonalImmersion_comp_jetZeroProj k V 0, ?_⟩⟩
  dsimp only [jetDiagonalImmersion, jetZeroProj]; rw [← Spec.map_comp, ← Spec.map_id]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun f ↦ AlgHom.congr_fun (jetZeroAlgHom_zero_comp_depolarizationHom k) f))

/-- Over any nontrivial commutative ring $\Bbbk$ and nonempty $V$, $\Delta_{s + 1}$ is not an
isomorphism of schemes. -/
theorem not_isIso_jetDiagonalImmersion_succ (k : Type u) [CommRing k] [Nontrivial k]
    (V : Type u) [Nonempty V] (s : ℕ) :
    ¬ IsIso (jetDiagonalImmersion k V (s + 1)) := by
  apply not_isIso_specMap_of_not_injective; intro hinj; classical
  obtain ⟨x⟩ := ‹Nonempty V›
  let p₀ : JetVar V (s + 1) := (x, 0)
  let p₁ : JetVar V (s + 1) := (x, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ s)⟩)
  have hEq : MvPolynomial.X p₀ = (MvPolynomial.X p₁ : MvPolynomial (JetVar V (s + 1)) k) :=
    hinj (by
      change depolarizationHom k (s + 1) (MvPolynomial.X p₀) =
        depolarizationHom k (s + 1) (MvPolynomial.X p₁); simp [p₀, p₁])
  have hp : p₁ ≠ p₀ := fun h ↦
    Nat.zero_ne_one (congr_arg Fin.val (Prod.ext_iff.mp h).2).symm
  have hc := congr_arg (MvPolynomial.eval fun q ↦ if q = p₀ then (1 : k) else 0) hEq
  simp only [MvPolynomial.eval_X, ↓reduceIte, hp] at hc; exact one_ne_zero hc

/-- The affine monomial scheme $X_{\mathrm{mon}}(M) =
\mathrm{Spec}(\Bbbk[V] / I_{\mathrm{mon}}(M))$. -/
@[expose] noncomputable def expMonomialScheme (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) : Scheme.{u} := Spec (.of (MvPolynomial V k ⧸ expMonomialIdeal k M))

/-- Definitional unfolding of `expMonomialScheme`. -/
lemma expMonomialScheme_def (k : Type u) [CommRing k] (V : Type u) (M : Set (V →₀ ℕ)) :
    expMonomialScheme k V M = Spec (.of (MvPolynomial V k ⧸ expMonomialIdeal k M)) := rfl

/-- Structure morphism $X_{\mathrm{mon}}(M) \to \mathrm{Spec}(\Bbbk)$ of `expMonomialScheme`. -/
@[expose] noncomputable def expMonomialSchemeOver (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) : expMonomialScheme k V M ⟶ Spec (.of k) :=
  Spec.algebraMap k (MvPolynomial V k ⧸ expMonomialIdeal k M)

/-- Definitional unfolding of `expMonomialSchemeOver`. -/
lemma expMonomialSchemeOver_def (k : Type u) [CommRing k] (V : Type u) (M : Set (V →₀ ℕ)) :
    expMonomialSchemeOver k V M =
      Spec.algebraMap k (MvPolynomial V k ⧸ expMonomialIdeal k M) := rfl

/-- Canonical closed immersion $X_{\mathrm{mon}}(M) \hookrightarrow \mathrm{Spec}(\Bbbk[V])$ cut
out by `expMonomialIdeal`. -/
@[expose] noncomputable def expMonomialSchemeClosedImmersion (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) : expMonomialScheme k V M ⟶ Spec (.of (MvPolynomial V k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (expMonomialIdeal k M)))

/-- Definitional unfolding of `expMonomialSchemeClosedImmersion`. -/
lemma expMonomialSchemeClosedImmersion_def (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) : expMonomialSchemeClosedImmersion k V M =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (expMonomialIdeal k M))) := rfl

/-- `expMonomialSchemeClosedImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionExpMonomialScheme (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) : IsClosedImmersion (expMonomialSchemeClosedImmersion k V M) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed immersion $X_{\mathrm{mon}}(M) \hookrightarrow \mathrm{Spec}(\Bbbk[V])$ is a
morphism over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma expMonomialSchemeClosedImmersion_comp_over (k : Type u) [CommRing k] (V : Type u)
    (M : Set (V →₀ ℕ)) :
    expMonomialSchemeClosedImmersion k V M ≫ Spec.algebraMap k (MvPolynomial V k) =
      expMonomialSchemeOver k V M := by
  dsimp only [expMonomialScheme, expMonomialSchemeClosedImmersion, expMonomialSchemeOver,
    Spec.algebraMap]
  rw [← Spec.map_comp]; rfl

/-- When every $a \in M$ is $(s + 1)$-bounded, `polarizationPullbackHom` is the diagonal
polarization morphism $\Delta_{s, M} : X_{\mathrm{mon}}(M) \to X(\mathcal{P}_s(M))$ induced on
quotient algebras by `depolarizationHom`. -/
@[expose] noncomputable def polarizationPullbackHom (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    expMonomialScheme k V M ⟶ monomialSubscheme k (JetVar V s) (polarizeSet s M) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (expMonomialIdeal k M)
    (depolarizationHom k s).toRingHom
    (map_depolarizationHom_sqfreeMonomialIdeal_polarizeSet k s hM ▸ Ideal.le_comap_map)))

/-- Definitional unfolding of `polarizationPullbackHom`. -/
lemma polarizationPullbackHom_def (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    polarizationPullbackHom k s hM =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (expMonomialIdeal k M)
        (depolarizationHom k s).toRingHom
        (map_depolarizationHom_sqfreeMonomialIdeal_polarizeSet k s hM ▸ Ideal.le_comap_map))) := rfl

/-- `polarizationPullbackHom` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionPolarizationPullbackHom (k : Type u) [CommRing k]
    {V : Type u} (s : ℕ) {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    IsClosedImmersion (polarizationPullbackHom k s hM) := by
  refine IsClosedImmersion.spec_of_surjective _ fun q ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨g, rfl⟩ := depolarizationHom_surjective k s f
  exact ⟨Ideal.Quotient.mk _ g, rfl⟩

/-- Cartesian polarization pullback theorem: whenever every $a \in M$ is $(s + 1)$-bounded,
$X_{\mathrm{mon}}(M)$ is the schematic pullback of $X(\mathcal{P}_s(M))$ along $\Delta_s$. -/
theorem isPullback_polarizationPullbackHom (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    IsPullback (polarizationPullbackHom k s hM)
      (expMonomialSchemeClosedImmersion k V M)
      (monomialSubschemeClosedImmersion k (JetVar V s) (polarizeSet s M))
      (jetDiagonalImmersion k V s) := by
  rw [polarizationPullbackHom_def, expMonomialSchemeClosedImmersion_def,
    monomialSubschemeClosedImmersion_def, jetDiagonalImmersion_def]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_quotient_of_map_eq (depolarizationHom k s).toRingHom
      (sqfreeMonomialIdeal k (polarizeSet s M)) (expMonomialIdeal k M)
      (map_depolarizationHom_sqfreeMonomialIdeal_polarizeSet k s hM))

/-- Commutativity of the polarization pullback square relating $\Delta_{s, M}$ and $\Delta_s$. -/
@[reassoc (attr := simp)]
lemma polarizationPullbackHom_comp_closedImmersion (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    polarizationPullbackHom k s hM ≫
        monomialSubschemeClosedImmersion k (JetVar V s) (polarizeSet s M) =
      expMonomialSchemeClosedImmersion k V M ≫ jetDiagonalImmersion k V s :=
  (isPullback_polarizationPullbackHom k s hM).w

/-- The polarization morphism $\Delta_{s, M}$ is a morphism over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma polarizationPullbackHom_comp_over (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {M : Set (V →₀ ℕ)} (hM : ∀ a ∈ M, IsExpBounded (s + 1) a) :
    polarizationPullbackHom k s hM ≫
        monomialSubschemeOver k (JetVar V s) (polarizeSet s M) =
      expMonomialSchemeOver k V M := by
  rw [← monomialSubschemeClosedImmersion_comp_over, ← Category.assoc,
    polarizationPullbackHom_comp_closedImmersion, Category.assoc,
    jetDiagonalImmersion_comp_over, expMonomialSchemeClosedImmersion_comp_over]

/-- Canonical isomorphism of schemes $X_{\mathrm{mon}}(\emptyset) \cong \mathrm{Spec}(\Bbbk[V])$. -/
@[expose] noncomputable def expMonomialSchemeEmptyIso (k : Type u) [CommRing k] (V : Type u) :
    expMonomialScheme k V ∅ ≅ Spec (.of (MvPolynomial V k)) :=
  let e : (MvPolynomial V k ⧸ expMonomialIdeal k (∅ : Set (V →₀ ℕ))) ≃ₐ[k] MvPolynomial V k :=
    (Ideal.quotientEquivAlgOfEq k (expMonomialIdeal_empty k (V := V))).trans
      (AlgEquiv.quotientBot k (MvPolynomial V k))
  { hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.toRingHom)
    hom_inv_id := by
      dsimp only [expMonomialScheme]; rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm_apply_apply x))
    inv_hom_id := by
      dsimp only [expMonomialScheme]; rw [← Spec.map_comp, ← Spec.map_id]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.apply_symm_apply x)) }

/-- The isomorphism $X_{\mathrm{mon}}(\emptyset) \cong \mathrm{Spec}(\Bbbk[V])$ commutes with
the structure morphisms to $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma expMonomialSchemeEmptyIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u) :
    (expMonomialSchemeEmptyIso k V).hom ≫ Spec.algebraMap k (MvPolynomial V k) =
      expMonomialSchemeOver k V ∅ := by
  dsimp only [expMonomialScheme, expMonomialSchemeEmptyIso, expMonomialSchemeOver, Spec.algebraMap]
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
    (((Ideal.quotientEquivAlgOfEq k (expMonomialIdeal_empty k (V := V))).trans
      (AlgEquiv.quotientBot k (MvPolynomial V k))).symm).commutes c))

/-- Over any commutative ring $\Bbbk$ and finite $V$, $X_{\mathrm{mon}}(\emptyset) \to
\mathrm{Spec}(\Bbbk)$ is smooth of relative dimension $|V|$. -/
theorem smoothOfRelativeDimension_expMonomialSchemeOver_empty (k : Type u) [CommRing k]
    (V : Type u) [Finite V] :
    SmoothOfRelativeDimension (Nat.card V) (expMonomialSchemeOver k V ∅) := by
  rw [← expMonomialSchemeEmptyIso_hom_comp_over k V]
  have hcard : Nat.card V = 0 + Nat.card V := (Nat.zero_add _).symm
  rw [hcard]; infer_instance

/-- Over any commutative ring $\Bbbk$ and finite $V$, $X_{\mathrm{mon}}(\emptyset) \to
\mathrm{Spec}(\Bbbk)$ is smooth. -/
theorem smooth_expMonomialSchemeOver_empty (k : Type u) [CommRing k] (V : Type u) [Finite V] :
    Smooth (expMonomialSchemeOver k V ∅) :=
  have := smoothOfRelativeDimension_expMonomialSchemeOver_empty k V
  SmoothOfRelativeDimension.smooth (Nat.card V) _

/-- Over any nontrivial commutative ring $\Bbbk$ and $x \in V$,
$X_{\mathrm{mon}}(\{2\,\mathbf{1}_x\})$ is not reduced. -/
theorem not_isReduced_expMonomialScheme_two_single (k : Type u) [CommRing k] [Nontrivial k]
    {V : Type u} (x : V) :
    ¬ IsReduced (expMonomialScheme k V {Finsupp.single x 2}) := by
  intro hred; rw [expMonomialScheme_def, affine_isReduced_iff] at hred
  refine not_isRadical_expMonomialIdeal_two_single k x fun f ⟨n, hfn⟩ ↦ ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact isNilpotent_iff_eq_zero.mp ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hfn]⟩

/-- Over any reduced commutative ring $\Bbbk$ and $x \in V$, the $1$-jet polarized partner
$X(\mathcal{P}_1(\{2\,\mathbf{1}_x\}))$ is a reduced scheme. -/
theorem isReduced_monomialSubscheme_polarizeSet_two_single (k : Type u) [CommRing k]
    [_root_.IsReduced k] {V : Type u} (x : V) :
    IsReduced (monomialSubscheme k (JetVar V 1) (polarizeSet 1 {Finsupp.single x 2})) :=
  instIsReducedMonomialSubscheme k (JetVar V 1) (polarizeSet 1 {Finsupp.single x 2})

/-- For every $x \in V$, $X_{\mathrm{mon}}(\{2\,\mathbf{1}_x\})$ is the Cartesian pullback of the
squarefree polarized scheme $X(\mathcal{P}_1(\{2\,\mathbf{1}_x\}))$ along $\Delta_1$. -/
theorem isPullback_polarizationPullbackHom_two_single (k : Type u) [CommRing k]
    {V : Type u} (x : V) :
    IsPullback
      (polarizationPullbackHom k 1 (Set.forall_mem_singleton.mpr (isExpBounded_two_single x)))
      (expMonomialSchemeClosedImmersion k V {Finsupp.single x 2})
      (monomialSubschemeClosedImmersion k (JetVar V 1) (polarizeSet 1 {Finsupp.single x 2}))
      (jetDiagonalImmersion k V 1) :=
  isPullback_polarizationPullbackHom k 1
    (Set.forall_mem_singleton.mpr (isExpBounded_two_single x))

end PolarizationSchemePullback

end PaperLib.AlgebraicGeometry
