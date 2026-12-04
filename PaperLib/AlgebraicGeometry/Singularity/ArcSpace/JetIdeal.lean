/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Jet Variables, Ideals of $s$-Jets, and Affine $s$-Jet Schemes

This module formalizes the $s$-jet variable space $\mathcal{J}_s(V) = V \times \{0, \dots, s\}$,
subset and finset lifts $\mathcal{J}_s(W)$, the $0$-th jet embedding $\mathcal{J}_0(W)$, the formal
Taylor shift $\Phi_s : \Bbbk[V] \toₐ[\Bbbk] (\Bbbk[\mathcal{J}_s(V)])[t]$, the $j$-th jet
coefficient operators $f_{[j]} = \mathrm{coeff}_j(\Phi_s(f))$ and Leibniz Cauchy product law, the
ideal of $s$-jets $\mathcal{J}_s(I) \subseteq \Bbbk[\mathcal{J}_s(V)]$ and generator reduction
$\mathcal{J}_s(\langle G \rangle)$, the truncated $s$-jet homomorphism
$\phi_s : \Bbbk[V] \toₐ[\Bbbk] (\Bbbk[\mathcal{J}_s(V)])[t] / \langle t^{s+1} \rangle$, and the
affine $s$-jet scheme $J_s(I) = \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)] / \mathcal{J}_s(I))$ over
$\mathrm{Spec}(\Bbbk)$ with its closed immersions, truncation tower, universal arc-jet adjunction,
and smoothness, nontriviality, and empty-scheme boundary properties.

## Main definitions

- `PaperLib.AlgebraicGeometry.JetVar`, `PaperLib.AlgebraicGeometry.jetSet`,
  `PaperLib.AlgebraicGeometry.jetFinset`, `PaperLib.AlgebraicGeometry.jetZeroFinset`:
  $s$-jet variables, subset/finset lifts, and $0$-th embedding
- `PaperLib.AlgebraicGeometry.jetPolyHom`, `PaperLib.AlgebraicGeometry.jetCoeff`,
  `PaperLib.AlgebraicGeometry.jetCoeffLinearMap`: polynomial lift $\Phi_s$, jet coefficients
  $f_{[j]}$, and bundled $\Bbbk$-linear map
- `PaperLib.AlgebraicGeometry.jetIdeal`, `PaperLib.AlgebraicGeometry.jetCastLEAlgHom`,
  `PaperLib.AlgebraicGeometry.jetTruncIdeal`, `PaperLib.AlgebraicGeometry.jetTruncHom`:
  ideal of $s$-jets $\mathcal{J}_s(I)$, level cast, truncation ideal $\langle t^{s+1} \rangle$,
  and $\phi_s$
- `PaperLib.AlgebraicGeometry.JetTruncAlg`, `PaperLib.AlgebraicGeometry.jetTruncAlgCoeff`,
  `PaperLib.AlgebraicGeometry.JetQuotAlg`, `PaperLib.AlgebraicGeometry.jetQuotAlgCastLE`,
  `PaperLib.AlgebraicGeometry.jetAlgHomEquiv`: truncated arc algebra, coefficient functionals,
  coordinate algebra, and universal $\Bbbk$-algebra arc-jet bijection
- `PaperLib.AlgebraicGeometry.jetScheme`, `PaperLib.AlgebraicGeometry.jetSchemeOver`,
  `PaperLib.AlgebraicGeometry.jetSchemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.jetSchemeMapOfLe`, `PaperLib.AlgebraicGeometry.jetSchemeProj`,
  `PaperLib.AlgebraicGeometry.jetSchemeArcEquiv`,
  `PaperLib.AlgebraicGeometry.jetSchemeZeroIso`,
  `PaperLib.AlgebraicGeometry.jetSchemeBotIso`: affine $s$-jet scheme, closed immersions,
  truncation tower, functor-of-points bijection, and $0$-th jet / $\bot$ isomorphisms

## Main results

- `PaperLib.AlgebraicGeometry.jetCoeff_mul`: Leibniz Cauchy product formula
- `PaperLib.AlgebraicGeometry.jetIdeal_top`, `PaperLib.AlgebraicGeometry.jetIdeal_sup`,
  `PaperLib.AlgebraicGeometry.jetIdeal_span`: ideal of $s$-jets $\mathcal{J}_s(I)$ and
  generator reduction
- `PaperLib.AlgebraicGeometry.monomial_mem_X_pow_succ_of_gt`,
  `PaperLib.AlgebraicGeometry.mem_span_X_pow_succ_iff`,
  `PaperLib.AlgebraicGeometry.jetTruncHom_eq_sum`,
  `PaperLib.AlgebraicGeometry.jetTruncHom_eq_zero_iff`,
  `PaperLib.AlgebraicGeometry.jetIdeal_eq_bot_iff`: truncation characterization and kernel of
  $\phi_s$
- `PaperLib.AlgebraicGeometry.instSmoothOfRelativeDimensionSpecMvPolynomial`,
  `PaperLib.AlgebraicGeometry.instSmoothSpecMvPolynomial`: relative smoothness of
  $\mathrm{Spec}(\Bbbk[\sigma]) \to \mathrm{Spec}(\Bbbk)$ for finite $\sigma$
- `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_jetSchemeOver_bot`,
  `PaperLib.AlgebraicGeometry.smooth_jetSchemeOver_bot`,
  `PaperLib.AlgebraicGeometry.nontrivial_jetScheme_bot`,
  `PaperLib.AlgebraicGeometry.isEmpty_jetScheme_top`: smoothness and nontriviality of
  $J_s(\bot)$, and emptiness of $J_s(\top)$

## References

* M. J. Greenberg, *Schemata Over Local Rings*, Ann. of Math. (2) **73** (1961), 624–648,
  DOI `10.2307/1970321`.
* M. Mustață, *Jet schemes of locally complete intersection canonical singularities*,
  Invent. Math. **145** (2001), no. 3, 397–424, DOI `10.1007/s002220100152`.
* A. Chambert-Loir, J. Nicaise, and J. Sebag, *Motivic Integration*, Progr. Math. **325**,
  Birkhäuser, 2018, Ch. 3, DOI `10.1007/978-1-4939-7887-8`.

## Tags

jet scheme, arc space, jet ideal, Taylor shift, closed immersion, smooth morphism
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section JetVarAndSubsets

/-- The type $\mathcal{J}_s(V) = V \times \{0, \dots, s\}$ of $s$-jet variables over $V$. -/
abbrev JetVar (V : Type*) (s : ℕ) : Type _ := V × Fin (s + 1)

variable {V : Type*}

/-- The $s$-jet subset $\mathcal{J}_s(W) = W \times \{0, \dots, s\} \subseteq \mathcal{J}_s(V)$. -/
@[expose] def jetSet (s : ℕ) (W : Set V) : Set (JetVar V s) := W ×ˢ Set.univ

/-- Definitional unfolding of `jetSet` as the product $W \times \{0, \dots, s\}$. -/
lemma jetSet_def (s : ℕ) (W : Set V) : jetSet s W = W ×ˢ Set.univ := rfl

/-- Membership in $\mathcal{J}_s(W)$ depends only on the base variable coordinate. -/
@[simp, grind =]
lemma mem_jetSet (s : ℕ) (W : Set V) (p : JetVar V s) : p ∈ jetSet s W ↔ p.1 ∈ W := by simp [jetSet]

/-- The $s$-jet subset of the empty set is empty. -/
@[simp] lemma jetSet_empty (s : ℕ) : jetSet s (∅ : Set V) = ∅ := by simp [jetSet]

/-- The $s$-jet subset of the whole variable set is the whole $s$-jet variable set. -/
@[simp] lemma jetSet_univ (s : ℕ) : jetSet s (Set.univ : Set V) = Set.univ := by simp [jetSet]

/-- Monotonicity of $W \mapsto \mathcal{J}_s(W)$ on subsets of $V$. -/
lemma jetSet_mono (s : ℕ) {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) : jetSet s W₁ ⊆ jetSet s W₂ :=
  Set.prod_mono h Set.Subset.rfl

/-- Injectivity of $W \mapsto \mathcal{J}_s(W)$ on subsets of $V$. -/
lemma jetSet_injective (s : ℕ) : Function.Injective (jetSet s : Set V → Set (JetVar V s)) :=
  fun _ _ h ↦ Set.ext fun x ↦ by simpa [jetSet] using Set.ext_iff.mp h (x, 0)

/-- The finite $s$-jet subset $\mathcal{J}_s(W) = W \times \{0, \dots, s\}$. -/
@[expose] def jetFinset (s : ℕ) (W : Finset V) : Finset (JetVar V s) := W ×ˢ Finset.univ

/-- Definitional unfolding of `jetFinset` as the finite product $W \times \{0, \dots, s\}$. -/
lemma jetFinset_def (s : ℕ) (W : Finset V) : jetFinset s W = W ×ˢ Finset.univ := rfl

/-- Membership in the finite $s$-jet set $\mathcal{J}_s(W)$ depends only on the base coordinate. -/
@[simp, grind =]
lemma mem_jetFinset (s : ℕ) (W : Finset V) (p : JetVar V s) : p ∈ jetFinset s W ↔ p.1 ∈ W := by
  simp [jetFinset]

/-- Coercing `jetFinset s W` to a set yields `jetSet s ↑W`. -/
@[simp] lemma coe_jetFinset (s : ℕ) (W : Finset V) :
    (jetFinset s W : Set (JetVar V s)) = jetSet s ↑W := by ext p; simp

/-- The cardinality of $\mathcal{J}_s(W)$ is $|W| \cdot (s + 1)$. -/
@[simp] lemma card_jetFinset (s : ℕ) (W : Finset V) : (jetFinset s W).card = W.card * (s + 1) := by
  simp [jetFinset]

/-- The finite $s$-jet set of the empty finset is empty. -/
@[simp] lemma jetFinset_empty (s : ℕ) : jetFinset s (∅ : Finset V) = ∅ := by simp [jetFinset]

/-- Monotonicity of $W \mapsto \mathcal{J}_s(W)$ on finite subsets of $V$. -/
lemma jetFinset_mono (s : ℕ) {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) : jetFinset s W₁ ⊆ jetFinset s W₂ :=
  Finset.product_subset_product_left h

/-- Injectivity of $W \mapsto \mathcal{J}_s(W)$ on finite subsets of $V$. -/
lemma jetFinset_injective (s : ℕ) :
    Function.Injective (jetFinset s : Finset V → Finset (JetVar V s)) :=
  fun _ _ h ↦ Finset.ext fun x ↦ by simpa [jetFinset] using Finset.ext_iff.mp h (x, 0)

/-- The $0$-th jet embedding $\mathcal{J}_0(W) = \{(x, 0) \mid x \in W\} \subseteq
\mathcal{J}_s(V)$. -/
@[expose] def jetZeroFinset (s : ℕ) (W : Finset V) : Finset (JetVar V s) :=
  W.map ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- Definitional unfolding of `jetZeroFinset` as the image of $x \mapsto (x, 0)$. -/
lemma jetZeroFinset_def (s : ℕ) (W : Finset V) :
    jetZeroFinset s W = W.map ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

/-- A jet variable lies in $\mathcal{J}_0(W)$ iff its base variable lies in $W$ and its jet
order is $0$. -/
@[simp, grind =]
lemma mem_jetZeroFinset (s : ℕ) (W : Finset V) (p : JetVar V s) :
    p ∈ jetZeroFinset s W ↔ p.1 ∈ W ∧ p.2 = 0 := by
  rcases p with ⟨x, i⟩; rw [jetZeroFinset, Finset.mem_map]
  exact ⟨fun ⟨_, hy, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact ⟨hy, rfl⟩,
    fun ⟨hx, hi⟩ ↦ ⟨x, hx, Prod.ext rfl hi.symm⟩⟩

/-- The cardinality of the $0$-th jet embedding $\mathcal{J}_0(W)$ equals $|W|$. -/
@[simp] lemma card_jetZeroFinset (s : ℕ) (W : Finset V) : (jetZeroFinset s W).card = W.card := by
  simp [jetZeroFinset]

/-- The $0$-th jet embedding of the empty finset is empty. -/
@[simp] lemma jetZeroFinset_empty (s : ℕ) : jetZeroFinset s (∅ : Finset V) = ∅ := by
  simp [jetZeroFinset]

/-- Every $0$-th jet embedding $\mathcal{J}_0(W)$ is contained in $\mathcal{J}_s(W)$. -/
lemma jetZeroFinset_subset_jetFinset (s : ℕ) (W : Finset V) :
    jetZeroFinset s W ⊆ jetFinset s W := fun _ hp ↦
  (mem_jetFinset s W _).mpr ((mem_jetZeroFinset s W _).mp hp).1

end JetVarAndSubsets

section JetPolyAndCoeff

open scoped BigOperators

variable {V : Type*} {k : Type*} [CommSemiring k]

variable (k) in
/-- The $s$-jet polynomial lift $\Phi_s : \Bbbk[V] \toₐ[\Bbbk] (\Bbbk[\mathcal{J}_s(V)])[t]$ sending
each $X_x$ ($x \in V$) to $\sum_{i=0}^{s} X_{(x, i)} t^i$. -/
@[expose] noncomputable def jetPolyHom (s : ℕ) :
    MvPolynomial V k →ₐ[k] Polynomial (MvPolynomial (JetVar V s) k) :=
  MvPolynomial.aeval fun x ↦ ∑ i : Fin (s + 1), Polynomial.monomial (i : ℕ) (MvPolynomial.X (x, i))

variable (k) in
/-- Definitional unfolding of `jetPolyHom` via `MvPolynomial.aeval`. -/
lemma jetPolyHom_def (s : ℕ) : jetPolyHom k (V := V) s =
    MvPolynomial.aeval fun x ↦ ∑ i : Fin (s + 1),
      Polynomial.monomial (i : ℕ) (MvPolynomial.X (x, i)) := rfl

/-- $\Phi_s$ maps $C(c) \in \Bbbk[V]$ to $C(C(c)) \in (\Bbbk[\mathcal{J}_s(V)])[t]$. -/
lemma jetPolyHom_C (s : ℕ) (c : k) :
    jetPolyHom k (V := V) s (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [Polynomial.algebraMap_apply]

/-- Evaluation of $\Phi_s$ on an indeterminate $X_x$ gives $\sum_{i=0}^s X_{(x, i)} t^i$. -/
@[simp, grind =]
lemma jetPolyHom_X (s : ℕ) (x : V) : jetPolyHom k s (MvPolynomial.X x) =
    ∑ i : Fin (s + 1), Polynomial.monomial (i : ℕ) (MvPolynomial.X (x, i)) := by simp [jetPolyHom]

/-- The $j$-th $s$-jet coefficient polynomial $f_{[j]} = \mathrm{coeff}_j(\Phi_s(f)) \in
\Bbbk[\mathcal{J}_s(V)]$. -/
@[expose]
noncomputable def jetCoeff (s : ℕ) (f : MvPolynomial V k) (j : ℕ) : MvPolynomial (JetVar V s) k :=
  (jetPolyHom k s f).coeff j

/-- Definitional unfolding of `jetCoeff` as the $j$-th $t$-coefficient of $\Phi_s(f)$. -/
lemma jetCoeff_def (s : ℕ) (f : MvPolynomial V k) (j : ℕ) :
    jetCoeff s f j = (jetPolyHom k s f).coeff j := rfl

/-- Every $s$-jet coefficient of $0$ is $0$. -/
@[simp] lemma jetCoeff_zero (s : ℕ) (j : ℕ) : jetCoeff s (0 : MvPolynomial V k) j = 0 := by
  simp [jetCoeff]

/-- The $j$-th jet coefficient of $1$ is $1$ for $j = 0$ and $0$ otherwise. -/
@[simp] lemma jetCoeff_one (s : ℕ) (j : ℕ) :
    jetCoeff s (1 : MvPolynomial V k) j = if j = 0 then 1 else 0 := by
  simp [jetCoeff, Polynomial.coeff_one]

/-- The $j$-th jet coefficient of $C(c)$ equals $C(c)$ at $j = 0$ and $0$ for $j > 0$. -/
@[simp]
theorem jetCoeff_C (s : ℕ) (c : k) (j : ℕ) :
    jetCoeff (V := V) s (MvPolynomial.C c) j = if j = 0 then MvPolynomial.C c else 0 := by
  simp [jetCoeff, Polynomial.coeff_C]

/-- The $j$-th jet coefficient of $X_x$ equals $X_{(x, \langle j, hj\rangle)}$ if $j < s + 1$ and
$0$ otherwise. -/
@[simp]
theorem jetCoeff_X (s : ℕ) (x : V) (j : ℕ) :
    jetCoeff s (MvPolynomial.X x : MvPolynomial V k) j =
      if hj : j < s + 1 then MvPolynomial.X (x, ⟨j, hj⟩) else 0 := by
  simp only [jetCoeff, jetPolyHom, MvPolynomial.aeval_X, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb; have hne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h); simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (b : ℕ) ≠ j := by omega
    simp [hne]

/-- For $j \le s$, $(X_x)_{[j]} = X_{(x, \langle j, \dots\rangle)}$. -/
lemma jetCoeff_X_of_le (s : ℕ) (x : V) {j : ℕ} (hj : j ≤ s) :
    jetCoeff s (MvPolynomial.X x : MvPolynomial V k) j =
      MvPolynomial.X (x, ⟨j, Nat.lt_succ_of_le hj⟩) := by simp [Nat.lt_succ_of_le hj]

/-- For $j > s$, $(X_x)_{[j]} = 0$. -/
lemma jetCoeff_X_of_gt (s : ℕ) (x : V) {j : ℕ} (hj : s < j) :
    jetCoeff s (MvPolynomial.X x : MvPolynomial V k) j = 0 := by
  have hj' : ¬ j < s + 1 := by omega
  simp [hj']

/-- For $i \in \{0, \dots, s\}$, $(X_x)_{[i]} = X_{(x, i)}$. -/
lemma jetCoeff_X_fin (s : ℕ) (x : V) (i : Fin (s + 1)) :
    jetCoeff s (MvPolynomial.X x : MvPolynomial V k) (i : ℕ) = MvPolynomial.X (x, i) := by
  simp [i.isLt]

/-- Jet coefficients are additive: $(f + g)_{[j]} = f_{[j]} + g_{[j]}$. -/
@[simp] theorem jetCoeff_add (s : ℕ) (f g : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (f + g) j = jetCoeff s f j + jetCoeff s g j := by simp [jetCoeff]

/-- Jet coefficients commute with finite sums:
$(\sum_{i \in S} f_i)_{[j]} = \sum_{i \in S} (f_i)_{[j]}$. -/
@[simp] lemma jetCoeff_sum {ι : Type*} (s : ℕ) (S : Finset ι) (f : ι → MvPolynomial V k) (j : ℕ) :
    jetCoeff s (∑ i ∈ S, f i) j = ∑ i ∈ S, jetCoeff s (f i) j := by
  simp [jetCoeff]

/-- Jet coefficients are homogeneous with respect to constant polynomial multiplication. -/
@[simp] lemma jetCoeff_C_mul (s : ℕ) (c : k) (f : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (MvPolynomial.C c * f) j = MvPolynomial.C c * jetCoeff s f j := by
  simp [jetCoeff, map_mul]

/-- Jet coefficients are $\Bbbk$-homogeneous: $(c \cdot f)_{[j]} = c \cdot f_{[j]}$. -/
@[simp] lemma jetCoeff_smul (s : ℕ) (c : k) (f : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (c • f) j = c • jetCoeff s f j := by
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

variable (k) in
/-- The $j$-th $s$-jet coefficient operator bundled as a $\Bbbk$-linear map
$\Bbbk[V] \toₗ[\Bbbk] \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetCoeffLinearMap (s j : ℕ) :
    MvPolynomial V k →ₗ[k] MvPolynomial (JetVar V s) k where
  toFun f := jetCoeff s f j
  map_add' f g := jetCoeff_add s f g j
  map_smul' c f := jetCoeff_smul s c f j

variable (k) in
/-- Definitional unfolding of `jetCoeffLinearMap` as a bundled $\Bbbk$-linear map. -/
lemma jetCoeffLinearMap_def (s j : ℕ) : jetCoeffLinearMap k (V := V) s j =
    { toFun := fun f ↦ jetCoeff s f j, map_add' := fun f g ↦ jetCoeff_add s f g j,
      map_smul' := fun c f ↦ jetCoeff_smul s c f j } := rfl

/-- Applying `jetCoeffLinearMap k s j` to $f$ yields `jetCoeff s f j`. -/
@[simp, grind =]
lemma jetCoeffLinearMap_apply (s j : ℕ) (f : MvPolynomial V k) :
    jetCoeffLinearMap k s j f = jetCoeff s f j := rfl

/-- Leibniz Cauchy product formula: $(f \cdot g)_{[j]} = \sum_{(a, b) \in \mathrm{antidiagonal}(j)}
f_{[a]} \cdot g_{[b]}$. -/
theorem jetCoeff_mul (s : ℕ) (f g : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (f * g) j = ∑ p ∈ Finset.antidiagonal j, jetCoeff s f p.1 * jetCoeff s g p.2 := by
  simp [jetCoeff, map_mul, Polynomial.coeff_mul]

/-- Range-sum form of the Leibniz Cauchy product formula:
$(f \cdot g)_{[j]} = \sum_{a = 0}^j f_{[a]} \cdot g_{[j - a]}$. -/
lemma jetCoeff_mul_eq_sum_range (s : ℕ) (f g : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (f * g) j = ∑ a ∈ Finset.range (j + 1), jetCoeff s f a * jetCoeff s g (j - a) := by
  rw [jetCoeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    jetCoeff s f a * jetCoeff s g b)]

/-- The $0$-th jet coefficient is multiplicative: $(f \cdot g)_{[0]} = f_{[0]} \cdot g_{[0]}$. -/
@[simp] lemma jetCoeff_mul_zero (s : ℕ) (f g : MvPolynomial V k) :
    jetCoeff s (f * g) 0 = jetCoeff s f 0 * jetCoeff s g 0 := by simp [jetCoeff_mul]

/-- The $0$-th jet coefficient commutes with powers: $(f^n)_{[0]} = (f_{[0]})^n$. -/
@[simp]
lemma jetCoeff_pow_zero (s : ℕ) (f : MvPolynomial V k) (n : ℕ) :
    jetCoeff s (f ^ n) 0 = (jetCoeff s f 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, jetCoeff_mul_zero, ih, pow_succ]

/-- The $0$-th jet coefficient commutes with finite products. -/
@[simp]
lemma jetCoeff_prod_zero {ι : Type*} (s : ℕ) (S : Finset ι) (f : ι → MvPolynomial V k) :
    jetCoeff s (∏ i ∈ S, f i) 0 = ∏ i ∈ S, jetCoeff s (f i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, jetCoeff_mul_zero, ih, Finset.prod_insert ha]

/-- The ideal of $s$-jets $\mathcal{J}_s(I) = \langle f_{[j]} \mid f \in I,\, 0 \le j \le s \rangle
\subseteq \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetIdeal (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    Ideal (MvPolynomial (JetVar V s) k) :=
  Ideal.span { g | ∃ f ∈ I, ∃ j ≤ s, g = jetCoeff s f j }

/-- Definitional unfolding of `jetIdeal` as the ideal generated by $f_{[j]}$ for $f \in I$ and
$j \le s$. -/
lemma jetIdeal_def (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    jetIdeal s I = Ideal.span { g | ∃ f ∈ I, ∃ j ≤ s, g = jetCoeff s f j } := rfl

/-- For every $f \in I$ and $j \le s$, $f_{[j]} \in \mathcal{J}_s(I)$. -/
lemma jetCoeff_mem_jetIdeal_of_mem (s : ℕ) {I : Ideal (MvPolynomial V k)}
    {f : MvPolynomial V k} (hf : f ∈ I) {j : ℕ} (hj : j ≤ s) : jetCoeff s f j ∈ jetIdeal s I :=
  Ideal.subset_span ⟨f, hf, j, hj, rfl⟩

/-- The ideal of $s$-jets of the zero ideal $\bot$ is $\bot$. -/
@[simp] lemma jetIdeal_bot (s : ℕ) : jetIdeal s (⊥ : Ideal (MvPolynomial V k)) = ⊥ := by
  rw [jetIdeal, Ideal.span_eq_bot]; rintro g ⟨f, hf, j, _, rfl⟩
  rw [Ideal.mem_bot.mp hf, jetCoeff_zero]

/-- The ideal of $s$-jets of the unit ideal $\top$ is $\top$. -/
@[simp]
theorem jetIdeal_top (s : ℕ) : jetIdeal s (⊤ : Ideal (MvPolynomial V k)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa using jetCoeff_mem_jetIdeal_of_mem s (Submodule.mem_top : (1 : MvPolynomial V k) ∈ ⊤)
    (Nat.zero_le s)

/-- Monotonicity of $I \mapsto \mathcal{J}_s(I)$. -/
lemma jetIdeal_mono (s : ℕ) {I J : Ideal (MvPolynomial V k)} (h : I ≤ J) :
    jetIdeal s I ≤ jetIdeal s J :=
  Ideal.span_mono fun _ ⟨f, hf, j, hj, hg⟩ ↦ ⟨f, h hf, j, hj, hg⟩

/-- $\mathcal{J}_s(I \sqcup J) = \mathcal{J}_s(I) \sqcup \mathcal{J}_s(J)$. -/
theorem jetIdeal_sup (s : ℕ) (I J : Ideal (MvPolynomial V k)) :
    jetIdeal s (I ⊔ J) = jetIdeal s I ⊔ jetIdeal s J := by
  refine le_antisymm ?_ (sup_le (jetIdeal_mono s le_sup_left) (jetIdeal_mono s le_sup_right))
  rw [jetIdeal, Ideal.span_le]; rintro _ ⟨f, hf, j, hj, rfl⟩
  rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩; rw [jetCoeff_add]
  exact Submodule.add_mem_sup (jetCoeff_mem_jetIdeal_of_mem s hf₁ hj)
    (jetCoeff_mem_jetIdeal_of_mem s hf₂ hj)

/-- Generator reduction: $\mathcal{J}_s(\langle G \rangle)$ is generated by $f_{[j]}$ for $f \in G$
and $0 \le j \le s$. -/
theorem jetIdeal_span (s : ℕ) (G : Set (MvPolynomial V k)) :
    jetIdeal s (Ideal.span G) = Ideal.span { g | ∃ f ∈ G, ∃ j ≤ s, g = jetCoeff s f j } := by
  refine le_antisymm ?_ (Ideal.span_mono fun _ ⟨f, hfG, j, hj, hg⟩ ↦
    ⟨f, Ideal.subset_span hfG, j, hj, hg⟩)
  rw [jetIdeal, Ideal.span_le]; rintro _ ⟨f, hf, j, hj, rfl⟩; revert j
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · exact fun f hfG j hj ↦ Ideal.subset_span ⟨f, hfG, j, hj, rfl⟩
  · intro j _; simp [jetCoeff_zero]
  · intro f₁ f₂ _ _ ih₁ ih₂ j hj; rw [jetCoeff_add]; exact Ideal.add_mem _ (ih₁ j hj) (ih₂ j hj)
  · intro h f _ ih j hj; rw [smul_eq_mul, jetCoeff_mul]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hp2 : p.2 ≤ s := by have := Finset.mem_antidiagonal.mp hp; omega
    exact Ideal.mul_mem_left _ _ (ih p.2 hp2)

variable (k) in
/-- Variable-inclusion $\Bbbk$-algebra homomorphism $\Bbbk[\mathcal{J}_{s_1}(V)] \toₐ[\Bbbk]
\Bbbk[\mathcal{J}_{s_2}(V)]$ for $s_1 \le s_2$. -/
@[expose] noncomputable def jetCastLEAlgHom {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    MvPolynomial (JetVar V s₁) k →ₐ[k] MvPolynomial (JetVar V s₂) k :=
  MvPolynomial.rename fun xi : JetVar V s₁ ↦ (xi.1, Fin.castLE (Nat.succ_le_succ h) xi.2)

variable (k) in
/-- Definitional unfolding of `jetCastLEAlgHom` via `MvPolynomial.rename`. -/
lemma jetCastLEAlgHom_def {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : jetCastLEAlgHom k (V := V) h =
    MvPolynomial.rename fun xi : JetVar V s₁ ↦ (xi.1, Fin.castLE (Nat.succ_le_succ h) xi.2) := rfl

/-- Action of `jetCastLEAlgHom` on a jet indeterminate $X_{(x, i)}$. -/
@[simp, grind =]
lemma jetCastLEAlgHom_X {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (x : V) (i : Fin (s₁ + 1)) :
    jetCastLEAlgHom k h (MvPolynomial.X (x, i)) =
      MvPolynomial.X (x, Fin.castLE (Nat.succ_le_succ h) i) := by simp [jetCastLEAlgHom]

/-- For $s_1 \le s_2$ and $j \le s_1$, `jetCastLEAlgHom` maps the $j$-th $s_1$-jet coefficient of
$f$ to the $j$-th $s_2$-jet coefficient of $f$. -/
theorem jetCastLEAlgHom_jetCoeff {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (f : MvPolynomial V k) :
    ∀ {j : ℕ}, j ≤ s₁ → jetCastLEAlgHom k h (jetCoeff s₁ f j) = jetCoeff s₂ f j := by
  induction f using MvPolynomial.induction_on with
  | C c => intro j _; rw [jetCoeff_C, jetCoeff_C]; split_ifs <;> simp
  | add f₁ f₂ ih₁ ih₂ => intro j hj; rw [jetCoeff_add, map_add, ih₁ hj, ih₂ hj, jetCoeff_add]
  | mul_X f x ih =>
    intro j hj; rw [jetCoeff_mul, map_sum, jetCoeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ s₁ := by omega
    have hp2 : p.2 ≤ s₁ := by omega
    rw [map_mul, ih hp1, jetCoeff_X_of_le s₁ x hp2, jetCoeff_X_of_le s₂ x (hp2.trans h),
      jetCastLEAlgHom_X]
    rfl

/-- For $s_1 \le s_2$, $\mathcal{J}_{s_1}(I)$ maps into $\mathcal{J}_{s_2}(I)$ under
`jetCastLEAlgHom`. -/
lemma jetIdeal_le_comap_jetCastLEAlgHom {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (I : Ideal (MvPolynomial V k)) :
    jetIdeal s₁ I ≤ (jetIdeal s₂ I).comap (jetCastLEAlgHom k h) := by
  rw [jetIdeal, Ideal.span_le]; rintro _ ⟨f, hf, j, hj, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  change jetCastLEAlgHom k h (jetCoeff s₁ f j) ∈ jetIdeal s₂ I
  rw [jetCastLEAlgHom_jetCoeff h f hj]; exact jetCoeff_mem_jetIdeal_of_mem s₂ hf (hj.trans h)

variable (k) in
/-- The truncation ideal $\langle t^{s+1} \rangle \subseteq (\Bbbk[\mathcal{J}_s(V)])[t]$. -/
@[expose]
noncomputable def jetTruncIdeal (s : ℕ) : Ideal (Polynomial (MvPolynomial (JetVar V s) k)) :=
  Ideal.span {Polynomial.X ^ (s + 1)}

variable (k) in
/-- Definitional unfolding of `jetTruncIdeal` as the principal ideal $\langle t^{s+1} \rangle$. -/
lemma jetTruncIdeal_def (s : ℕ) : jetTruncIdeal k (V := V) s =
    Ideal.span {(Polynomial.X : Polynomial (MvPolynomial (JetVar V s) k)) ^ (s + 1)} := rfl

end JetPolyAndCoeff

section JetTruncHom

open scoped BigOperators

/-- Over a commutative ring $A$, every monomial $a t^j \in A[t]$ with $j > s$ lies in
$\langle t^{s+1} \rangle$. -/
lemma monomial_mem_X_pow_succ_of_gt {A : Type*} [CommRing A] (s j : ℕ) (hj : s < j) (a : A) :
    Polynomial.monomial j a ∈ Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)} := by
  rw [Ideal.mem_span_singleton]; refine ⟨Polynomial.monomial (j - (s + 1)) a, ?_⟩
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]

/-- Over a commutative ring $A$, $P \in \langle t^{s+1} \rangle \iff \forall j \le s,\,
P.\mathrm{coeff}\ j = 0$. -/
lemma mem_span_X_pow_succ_iff {A : Type*} [CommRing A] (s : ℕ) (P : Polynomial A) :
    P ∈ Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)} ↔ ∀ j ≤ s, P.coeff j = 0 := by
  constructor
  · intro hP j hj; rcases Ideal.mem_span_singleton.mp hP with ⟨Q, rfl⟩
    rw [Polynomial.coeff_X_pow_mul']; split_ifs with h <;> [omega; rfl]
  · intro hP
    have hEq : P = ∑ j ∈ Finset.Ico (s + 1) (P.natDegree + s + 2),
        Polynomial.monomial j (P.coeff j) := by
      ext n
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_Ico]
      split_ifs with h
      · rfl
      · exact if hn : n ≤ s then hP n hn else Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hEq]; exact Submodule.sum_mem _ fun j hj ↦
      monomial_mem_X_pow_succ_of_gt s j (by have := Finset.mem_Ico.mp hj; omega) _

variable {V : Type*} {k : Type*} [CommRing k]

variable (k) in
/-- The truncated $s$-jet $\Bbbk$-algebra homomorphism
$\phi_s : \Bbbk[V] \toₐ[\Bbbk] (\Bbbk[\mathcal{J}_s(V)])[t] / \langle t^{s+1} \rangle$. -/
@[expose] noncomputable def jetTruncHom (s : ℕ) :
    MvPolynomial V k →ₐ[k] (Polynomial (MvPolynomial (JetVar V s) k) ⧸ jetTruncIdeal k s) :=
  (Ideal.Quotient.mkₐ k (jetTruncIdeal k s)).comp (jetPolyHom k s)

variable (k) in
/-- Definitional unfolding of `jetTruncHom` as the composition of quotient projection with
`jetPolyHom`. -/
lemma jetTruncHom_def (s : ℕ) : jetTruncHom k (V := V) s =
    (Ideal.Quotient.mkₐ k (jetTruncIdeal k s)).comp (jetPolyHom k s) := rfl

/-- Evaluation of `jetTruncHom k s` on $f$ as the quotient class of $\Phi_s(f)$. -/
@[simp, grind =]
lemma jetTruncHom_apply (s : ℕ) (f : MvPolynomial V k) :
    jetTruncHom k s f = Ideal.Quotient.mk (jetTruncIdeal k s) (jetPolyHom k s f) := rfl

/-- Every monomial $g t^j \in (\Bbbk[\mathcal{J}_s(V)])[t]$ with $j > s$ lies in
`jetTruncIdeal`. -/
lemma monomial_mem_jetTruncIdeal_of_gt (s j : ℕ) (hj : s < j) (g : MvPolynomial (JetVar V s) k) :
    Polynomial.monomial j g ∈ jetTruncIdeal k s :=
  monomial_mem_X_pow_succ_of_gt s j hj g

/-- A polynomial $P \in (\Bbbk[\mathcal{J}_s(V)])[t]$ lies in `jetTruncIdeal k s` iff all its
coefficients of degree $j \le s$ vanish. -/
@[grind =]
lemma mem_jetTruncIdeal_iff (s : ℕ) (P : Polynomial (MvPolynomial (JetVar V s) k)) :
    P ∈ jetTruncIdeal k s ↔ ∀ j ≤ s, P.coeff j = 0 :=
  mem_span_X_pow_succ_iff s P

/-- Quotient expansion $\phi_s(f) = \sum_{j=0}^s \pi(f_{[j]} t^j)$ in
$(\Bbbk[\mathcal{J}_s(V)])[t] / \langle t^{s+1} \rangle$. -/
theorem jetTruncHom_eq_sum (s : ℕ) (f : MvPolynomial V k) :
    jetTruncHom k s f = ∑ j ∈ Finset.range (s + 1),
      Ideal.Quotient.mk (jetTruncIdeal k s) (Polynomial.monomial j (jetCoeff s f j)) := by
  dsimp [jetTruncHom, jetCoeff]; rw [← map_sum, Ideal.Quotient.eq, mem_jetTruncIdeal_iff]
  intro j hj
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  have hj' : j < s + 1 := by omega
  simp [hj']

/-- Kernel criterion: $\phi_s(f) = 0 \iff \forall j \le s,\, f_{[j]} = 0$. -/
@[grind =]
theorem jetTruncHom_eq_zero_iff (s : ℕ) (f : MvPolynomial V k) :
    jetTruncHom k s f = 0 ↔ ∀ j ≤ s, jetCoeff s f j = 0 := by
  simp [jetTruncHom, Ideal.Quotient.eq_zero_iff_mem, mem_jetTruncIdeal_iff, jetCoeff]

/-- Vanishing criterion: $\mathcal{J}_s(I) = \bot \iff \forall f \in I,\, \phi_s(f) = 0$. -/
@[grind =]
theorem jetIdeal_eq_bot_iff (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    jetIdeal s I = ⊥ ↔ ∀ f ∈ I, jetTruncHom k s f = 0 := by
  rw [jetIdeal, Ideal.span_eq_bot]
  refine ⟨fun h f hf ↦ (jetTruncHom_eq_zero_iff s f).mpr fun j hj ↦
    h (jetCoeff s f j) ⟨f, hf, j, hj, rfl⟩, ?_⟩
  rintro h g ⟨f, hf, j, hj, rfl⟩; exact (jetTruncHom_eq_zero_iff s f).mp (h f hf) j hj

/-- Jet coefficients preserve negation: $(-f)_{[j]} = -f_{[j]}$. -/
@[simp] lemma jetCoeff_neg (s : ℕ) (f : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (-f) j = -jetCoeff s f j := by simp [jetCoeff]

/-- Jet coefficients preserve subtraction: $(f - g)_{[j]} = f_{[j]} - g_{[j]}$. -/
@[simp] lemma jetCoeff_sub (s : ℕ) (f g : MvPolynomial V k) (j : ℕ) :
    jetCoeff s (f - g) j = jetCoeff s f j - jetCoeff s g j := by simp [jetCoeff]

end JetTruncHom

section JetQuotAlgAndArcAdjunction

open scoped BigOperators

/-- The truncated polynomial algebra $A[t] / \langle t^{s+1} \rangle$ of order $s$ over $A$. -/
abbrev JetTruncAlg (A : Type*) [CommRing A] (s : ℕ) : Type _ :=
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)}

/-- The $j$-th coefficient $A$-linear functional $[t^j] : A[t] / \langle t^{s+1} \rangle \toₗ[A] A$
for $j \le s$. -/
@[expose] noncomputable def jetTruncAlgCoeff (A : Type*) [CommRing A] {s j : ℕ} (hj : j ≤ s) :
    JetTruncAlg A s →ₗ[A] A :=
  Submodule.liftQ ((Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)}).restrictScalars A)
    (Polynomial.lcoeff A j)
    (fun P hP ↦ LinearMap.mem_ker.mpr ((mem_span_X_pow_succ_iff s P).mp hP j hj))

/-- Definitional unfolding of `jetTruncAlgCoeff` via `Submodule.liftQ`. -/
lemma jetTruncAlgCoeff_def (A : Type*) [CommRing A] {s j : ℕ} (hj : j ≤ s) :
    jetTruncAlgCoeff A hj =
      Submodule.liftQ ((Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)}).restrictScalars A)
        (Polynomial.lcoeff A j)
        (fun P hP ↦ LinearMap.mem_ker.mpr ((mem_span_X_pow_succ_iff s P).mp hP j hj)) := rfl

/-- Evaluating `jetTruncAlgCoeff` on the quotient class of $P$ extracts `P.coeff j`. -/
@[simp, grind =]
lemma jetTruncAlgCoeff_mk (A : Type*) [CommRing A] {s j : ℕ} (hj : j ≤ s) (P : Polynomial A) :
    jetTruncAlgCoeff A hj (Ideal.Quotient.mk _ P) = P.coeff j := Submodule.liftQ_apply _ _ _

/-- Two elements of `JetTruncAlg A s` are equal if their coefficients of degree $j \le s$ agree. -/
lemma jetTruncAlg_ext {A : Type*} [CommRing A] {s : ℕ} {x y : JetTruncAlg A s}
    (h : ∀ (j : ℕ) (hj : j ≤ s), jetTruncAlgCoeff A hj x = jetTruncAlgCoeff A hj y) : x = y := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, mem_span_X_pow_succ_iff]
  intro j hj; rw [Polynomial.coeff_sub, sub_eq_zero]; simpa only [jetTruncAlgCoeff_mk] using h j hj

/-- The $s$-jet coordinate $\Bbbk$-algebra $\Bbbk[\mathcal{J}_s(V)] / \mathcal{J}_s(I)$. -/
abbrev JetQuotAlg (k : Type*) [CommRing k] (V : Type*) (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    Type _ := MvPolynomial (JetVar V s) k ⧸ jetIdeal s I

/-- Transition $\Bbbk$-algebra homomorphism $R_{s_1}(I) \toₐ[\Bbbk] R_{s_2}(I)$ ($s_1 \le s_2$). -/
@[expose] noncomputable def jetQuotAlgCastLE (k : Type*) [CommRing k] {V : Type*} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) :
    JetQuotAlg k V s₁ I →ₐ[k] JetQuotAlg k V s₂ I :=
  Ideal.quotientMapₐ (jetIdeal s₂ I) (jetCastLEAlgHom k h) (jetIdeal_le_comap_jetCastLEAlgHom h I)

/-- Definitional unfolding of `jetQuotAlgCastLE` via `Ideal.quotientMapₐ`. -/
lemma jetQuotAlgCastLE_def (k : Type*) [CommRing k] {V : Type*} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) : jetQuotAlgCastLE k h I =
    Ideal.quotientMapₐ (jetIdeal s₂ I) (jetCastLEAlgHom k h)
      (jetIdeal_le_comap_jetCastLEAlgHom h I) := rfl

/-- Action of `jetQuotAlgCastLE` on a quotient class in $R_{s_1}(I)$. -/
@[simp, grind =]
lemma jetQuotAlgCastLE_mk (k : Type*) [CommRing k] {V : Type*} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) (g : MvPolynomial (JetVar V s₁) k) :
    jetQuotAlgCastLE k h I (Ideal.Quotient.mk (jetIdeal s₁ I) g) =
      Ideal.Quotient.mk (jetIdeal s₂ I) (jetCastLEAlgHom k h g) := rfl

/-- Forward map of the universal $s$-jet $\Bbbk$-algebra adjunction, sending
$\psi : R_s(I) \toₐ[\Bbbk] A$ to $\Bbbk[V] / I \toₐ[\Bbbk] A[t] / \langle t^{s+1} \rangle$. -/
@[expose] noncomputable def jetAlgHomToArc {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (ψ : JetQuotAlg k V s I →ₐ[k] A) :
    (MvPolynomial V k ⧸ I) →ₐ[k] JetTruncAlg A s :=
  Ideal.Quotient.liftₐ I
    (((Ideal.Quotient.mkₐ k (Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)})).comp
      (Polynomial.mapAlgHom (ψ.comp (Ideal.Quotient.mkₐ k (jetIdeal s I))))).comp
      (jetPolyHom k s))
    (fun f hf ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_succ_iff]; intro j hj
      rw [Polynomial.coeff_mapAlgHom_apply, ← jetCoeff_def]
      have hmem : jetCoeff s f j ∈ jetIdeal s I := jetCoeff_mem_jetIdeal_of_mem s hf hj
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero])

/-- Evaluation of `jetAlgHomToArc s I ψ` on a quotient class $\overline{f} \in \Bbbk[V] / I$. -/
@[simp, grind =]
lemma jetAlgHomToArc_mk {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (ψ : JetQuotAlg k V s I →ₐ[k] A)
    (f : MvPolynomial V k) :
    jetAlgHomToArc s I ψ (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)})
        (Polynomial.mapAlgHom (ψ.comp (Ideal.Quotient.mkₐ k (jetIdeal s I))) (jetPolyHom k s f)) :=
  rfl

/-- Inverse map of the universal $s$-jet $\Bbbk$-algebra adjunction, sending
$\theta : \Bbbk[V] / I \toₐ[\Bbbk] A[t] / \langle t^{s+1} \rangle$ to the unique
$R_s(I) \toₐ[\Bbbk] A$ mapping $\overline{X_{(x, i)}}$ to $[t^i]\,\theta(\overline{X_x})$. -/
@[expose] noncomputable def jetAlgHomOfArc {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (θ : (MvPolynomial V k ⧸ I) →ₐ[k] JetTruncAlg A s) :
    JetQuotAlg k V s I →ₐ[k] A :=
  let α : MvPolynomial (JetVar V s) k →ₐ[k] A :=
    MvPolynomial.aeval fun xi : JetVar V s ↦
      jetTruncAlgCoeff A (Nat.le_of_lt_succ xi.2.isLt)
        (θ (Ideal.Quotient.mk I (MvPolynomial.X xi.1)))
  Ideal.Quotient.liftₐ (jetIdeal s I) α (fun g hg ↦ by
    have hcomm :
        ((Ideal.Quotient.mkₐ k (Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)})).comp
          (Polynomial.mapAlgHom α)).comp (jetPolyHom k s) = θ.comp (Ideal.Quotient.mkₐ k I) := by
      refine MvPolynomial.algHom_ext fun x ↦ jetTruncAlg_ext fun j hj ↦ ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, jetPolyHom_X, map_sum,
        Polynomial.mapAlgHom_monomial, jetTruncAlgCoeff_mk, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
      · simp [α]
      · intro b _ hb; have hne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h); simp [hne]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    have hle : jetIdeal s I ≤ RingHom.ker α.toRingHom := by
      rw [jetIdeal, Ideal.span_le]; rintro _ ⟨f, hf, j, hj, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hfx := AlgHom.congr_fun hcomm f
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero] at hfx
      simpa only [jetTruncAlgCoeff_mk, Polynomial.coeff_mapAlgHom_apply, map_zero, ← jetCoeff_def]
        using congr_arg (jetTruncAlgCoeff A hj) hfx
    exact hle hg)

/-- Action of `jetAlgHomOfArc s I θ` on the generator class $\overline{X_{(x, i)}}$. -/
@[simp, grind =]
lemma jetAlgHomOfArc_mk_X {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (θ : (MvPolynomial V k ⧸ I) →ₐ[k] JetTruncAlg A s)
    (x : V) (i : Fin (s + 1)) :
    jetAlgHomOfArc s I θ (Ideal.Quotient.mk (jetIdeal s I) (MvPolynomial.X (x, i))) =
      jetTruncAlgCoeff A (Nat.le_of_lt_succ i.isLt)
        (θ (Ideal.Quotient.mk I (MvPolynomial.X x))) := by
  change MvPolynomial.aeval _ (MvPolynomial.X (x, i)) = _; simp

/-- Canonical bijection between $\Bbbk$-algebra homomorphisms $R_s(I) \toₐ[\Bbbk] A$ and $s$-arc
$\Bbbk$-algebra homomorphisms $\Bbbk[V] / I \toₐ[\Bbbk] A[t] / \langle t^{s+1} \rangle$. -/
@[expose] noncomputable def jetAlgHomEquiv {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    (JetQuotAlg k V s I →ₐ[k] A) ≃ ((MvPolynomial V k ⧸ I) →ₐ[k] JetTruncAlg A s) where
  toFun := jetAlgHomToArc s I
  invFun := jetAlgHomOfArc s I
  left_inv ψ := by
    apply Ideal.Quotient.algHom_ext; refine MvPolynomial.algHom_ext fun ⟨x, i⟩ ↦ ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, jetAlgHomOfArc_mk_X,
      jetAlgHomToArc_mk, jetPolyHom_X, map_sum, Polynomial.mapAlgHom_monomial,
      jetTruncAlgCoeff_mk, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; have hne : (b : ℕ) ≠ (i : ℕ) := fun h ↦ hb (Fin.ext h); simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  right_inv θ := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro x
    refine jetTruncAlg_ext fun j hj ↦ ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, jetAlgHomToArc_mk,
      jetPolyHom_X, map_sum, Polynomial.mapAlgHom_monomial, jetTruncAlgCoeff_mk,
      Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
    · simp
    · intro b _ hb; have hne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h); simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Applying `jetAlgHomEquiv s I` evaluates to `jetAlgHomToArc s I`. -/
@[simp, grind =]
lemma jetAlgHomEquiv_apply {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (ψ : JetQuotAlg k V s I →ₐ[k] A) :
    jetAlgHomEquiv s I ψ = jetAlgHomToArc s I ψ := rfl

/-- Applying `(jetAlgHomEquiv s I).symm` evaluates to `jetAlgHomOfArc s I`. -/
@[simp, grind =]
lemma jetAlgHomEquiv_symm_apply {k V A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) (θ : (MvPolynomial V k ⧸ I) →ₐ[k] JetTruncAlg A s) :
    (jetAlgHomEquiv s I).symm θ = jetAlgHomOfArc s I θ := rfl

/-- Canonical $\Bbbk$-algebra isomorphism $\Bbbk[\mathcal{J}_0(V)] \simeqₐ[\Bbbk] \Bbbk[V]$. -/
@[expose] noncomputable def jetZeroAlgEquiv (k : Type*) [CommRing k] (V : Type*) :
    MvPolynomial (JetVar V 0) k ≃ₐ[k] MvPolynomial V k :=
  MvPolynomial.renameEquiv k (Equiv.prodUnique V (Fin 1))

/-- `jetZeroAlgEquiv` sends each $0$-jet indeterminate $X_{(x, i)}$ to $X_x$. -/
@[simp, grind =]
lemma jetZeroAlgEquiv_X (k : Type*) [CommRing k] (V : Type*) (x : V) (i : Fin 1) :
    jetZeroAlgEquiv k V (MvPolynomial.X (x, i)) = MvPolynomial.X x := by simp [jetZeroAlgEquiv]

/-- The inverse of `jetZeroAlgEquiv` sends each indeterminate $X_x$ to $X_{(x, 0)}$. -/
@[simp, grind =]
lemma jetZeroAlgEquiv_symm_X (k : Type*) [CommRing k] (V : Type*) (x : V) :
    (jetZeroAlgEquiv k V).symm (MvPolynomial.X x) = MvPolynomial.X (x, 0) := by
  simp [jetZeroAlgEquiv]

/-- At $s = 0$, `jetZeroAlgEquiv` maps $f_{[0]}$ back to $f$ for every $f \in \Bbbk[V]$. -/
lemma jetZeroAlgEquiv_jetCoeff_zero {k V : Type*} [CommRing k] (f : MvPolynomial V k) :
    jetZeroAlgEquiv k V (jetCoeff 0 f 0) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [jetZeroAlgEquiv]
  | add f₁ f₂ ih₁ ih₂ => rw [jetCoeff_add, map_add, ih₁, ih₂]
  | mul_X f x ih =>
    rw [jetCoeff_mul_zero, map_mul, ih, jetCoeff_X_of_le 0 x le_rfl, jetZeroAlgEquiv_X]

/-- Under `jetZeroAlgEquiv`, $\mathcal{J}_0(I)$ maps onto $I$. -/
lemma map_jetZeroAlgEquiv_jetIdeal {k V : Type*} [CommRing k] (I : Ideal (MvPolynomial V k)) :
    (jetIdeal 0 I).map (jetZeroAlgEquiv k V) = I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, jetIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, j, hj, rfl⟩; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change jetZeroAlgEquiv k V (jetCoeff 0 f 0) ∈ I; rwa [jetZeroAlgEquiv_jetCoeff_zero]
  · intro f hf; rw [← jetZeroAlgEquiv_jetCoeff_zero (k := k) f]
    exact Ideal.mem_map_of_mem _ (jetCoeff_mem_jetIdeal_of_mem 0 hf le_rfl)

/-- Canonical $\Bbbk$-algebra isomorphism $R_0(I) \simeqₐ[\Bbbk] \Bbbk[V] / I$. -/
@[expose] noncomputable def jetQuotAlgZeroEquiv (k : Type*) [CommRing k] (V : Type*)
    (I : Ideal (MvPolynomial V k)) : JetQuotAlg k V 0 I ≃ₐ[k] (MvPolynomial V k ⧸ I) :=
  Ideal.quotientEquivAlg (jetIdeal 0 I) I (jetZeroAlgEquiv k V)
    (map_jetZeroAlgEquiv_jetIdeal I).symm

/-- Canonical $\Bbbk$-algebra isomorphism $R_s(\bot) \simeqₐ[\Bbbk] \Bbbk[\mathcal{J}_s(V)]$. -/
@[expose] noncomputable def jetQuotAlgBotEquiv (k : Type*) [CommRing k] (V : Type*) (s : ℕ) :
    JetQuotAlg k V s ⊥ ≃ₐ[k] MvPolynomial (JetVar V s) k :=
  (Ideal.quotientEquivAlgOfEq k (jetIdeal_bot (V := V) (k := k) s)).trans
    (AlgEquiv.quotientBot k (MvPolynomial (JetVar V s) k))

end JetQuotAlgAndArcAdjunction

section AffineJetScheme

open CategoryTheory

universe u

/-- Over any commutative ring $\Bbbk$ and finite $\sigma$, $\mathrm{Spec}(\Bbbk[\sigma]) \to
\mathrm{Spec}(\Bbbk)$ is smooth of relative dimension $|\sigma|$. -/
@[expose] scoped instance instSmoothOfRelativeDimensionSpecMvPolynomial (k : Type u) [CommRing k]
    (σ : Type u) [Finite σ] :
    SmoothOfRelativeDimension (Nat.card σ) (Spec.algebraMap k (MvPolynomial σ k)) := by
  change SmoothOfRelativeDimension (Nat.card σ)
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card σ))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (Nat.card σ)).mpr
      (Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k σ))

/-- Over any commutative ring $\Bbbk$ and finite $\sigma$, $\mathrm{Spec}(\Bbbk[\sigma]) \to
\mathrm{Spec}(\Bbbk)$ is smooth. -/
@[expose] scoped instance instSmoothSpecMvPolynomial (k : Type u) [CommRing k] (σ : Type u)
    [Finite σ] :
    Smooth (Spec.algebraMap k (MvPolynomial σ k)) :=
  SmoothOfRelativeDimension.smooth (Nat.card σ) _

/-- The affine $s$-jet scheme $J_s(I) = \mathrm{Spec}(R_s(I))$. -/
@[expose] noncomputable def jetScheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) : Scheme.{u} := Spec (.of (JetQuotAlg k V s I))

/-- Definitional unfolding of `jetScheme` as $\mathrm{Spec}(R_s(I))$. -/
lemma jetScheme_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) : jetScheme k V s I = Spec (.of (JetQuotAlg k V s I)) := rfl

/-- The canonical structure morphism $J_s(I) \longrightarrow \mathrm{Spec}(\Bbbk)$. -/
@[expose] noncomputable def jetSchemeOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) : jetScheme k V s I ⟶ Spec (.of k) :=
  Spec.algebraMap k (JetQuotAlg k V s I)

/-- Definitional unfolding of `jetSchemeOver` as `Spec.algebraMap k (JetQuotAlg k V s I)`. -/
lemma jetSchemeOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) :
    jetSchemeOver k V s I = Spec.algebraMap k (JetQuotAlg k V s I) := rfl

/-- Canonical closed immersion $J_s(I) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[expose] noncomputable def jetSchemeClosedImmersion (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) :
    jetScheme k V s I ⟶ Spec (.of (MvPolynomial (JetVar V s) k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdeal s I)))

/-- Definitional unfolding of `jetSchemeClosedImmersion` via `Spec.map` of the quotient map. -/
lemma jetSchemeClosedImmersion_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) : jetSchemeClosedImmersion k V s I =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdeal s I))) := rfl

/-- `jetSchemeClosedImmersion` is a closed immersion of schemes. -/
@[expose] instance instIsClosedImmersionJetScheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) : IsClosedImmersion (jetSchemeClosedImmersion k V s I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed immersion $J_s(I) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ commutes
with the structure morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetSchemeClosedImmersion_comp_over (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) :
    jetSchemeClosedImmersion k V s I ≫ Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      jetSchemeOver k V s I := by
  dsimp only [jetSchemeClosedImmersion, jetSchemeOver, Spec.algebraMap, jetScheme]
  rw [← Spec.map_comp]; rfl

/-- Functorial closed immersion $J_s(J) \hookrightarrow J_s(I)$ for $I \le J$. -/
@[expose] noncomputable def jetSchemeMapOfLe (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {I J : Ideal (MvPolynomial V k)} (h : I ≤ J) : jetScheme k V s J ⟶ jetScheme k V s I :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (jetIdeal_mono s h)))

/-- Definitional unfolding of `jetSchemeMapOfLe` via `Spec.map` of `Ideal.Quotient.factor`. -/
lemma jetSchemeMapOfLe_def (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {I J : Ideal (MvPolynomial V k)} (h : I ≤ J) : jetSchemeMapOfLe k s h =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (jetIdeal_mono s h))) := rfl

/-- For $I \le J$, `jetSchemeMapOfLe` is a closed immersion of schemes. -/
@[expose]
instance instIsClosedImmersionJetSchemeMapOfLe (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {I J : Ideal (MvPolynomial V k)} (h : I ≤ J) : IsClosedImmersion (jetSchemeMapOfLe k s h) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (jetIdeal_mono s h))

/-- For $I \le J$, `jetSchemeMapOfLe` commutes with the structure morphisms over
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetSchemeMapOfLe_comp_over (k : Type u) [CommRing k] {V : Type u} (s : ℕ)
    {I J : Ideal (MvPolynomial V k)} (h : I ≤ J) :
    jetSchemeMapOfLe k s h ≫ jetSchemeOver k V s I = jetSchemeOver k V s J := by
  dsimp only [jetSchemeMapOfLe, jetSchemeOver, Spec.algebraMap, jetScheme]
  rw [← Spec.map_comp]; rfl

/-- Canonical jet truncation projection $\pi_{s_2, s_1} : J_{s_2}(I) \longrightarrow J_{s_1}(I)$
for $s_1 \le s_2$. -/
@[expose] noncomputable def jetSchemeProj (k : Type u) [CommRing k] {V : Type u} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) : jetScheme k V s₂ I ⟶ jetScheme k V s₁ I :=
  Spec.map (CommRingCat.ofHom (jetQuotAlgCastLE k h I).toRingHom)

/-- Definitional unfolding of `jetSchemeProj` via `Spec.map` of `jetQuotAlgCastLE`. -/
lemma jetSchemeProj_def (k : Type u) [CommRing k] {V : Type u} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) :
    jetSchemeProj k h I = Spec.map (CommRingCat.ofHom (jetQuotAlgCastLE k h I).toRingHom) := rfl

/-- The truncation projection $\pi_{s, s} : J_s(I) \longrightarrow J_s(I)$ is the identity
morphism. -/
@[simp]
lemma jetSchemeProj_refl (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (I : Ideal (MvPolynomial V k)) :
    jetSchemeProj k (le_rfl : s ≤ s) I = 𝟙 (jetScheme k V s I) := by
  dsimp only [jetSchemeProj, jetScheme]; rw [← Spec.map_id]
  refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_))
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hid : jetCastLEAlgHom k (V := V) (le_rfl : s ≤ s) = AlgHom.id k _ := by ext ⟨x, i⟩; simp
  exact congr_arg (Ideal.Quotient.mk (jetIdeal s I)) (AlgHom.congr_fun hid g)

/-- Compatibility of jet truncation projections: $\pi_{s_3, s_2} \gg \pi_{s_2, s_1} =
\pi_{s_3, s_1}$ for $s_1 \le s_2 \le s_3$. -/
@[reassoc (attr := simp)]
lemma jetSchemeProj_trans (k : Type u) [CommRing k] {V : Type u} {s₁ s₂ s₃ : ℕ}
    (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃) (I : Ideal (MvPolynomial V k)) :
    jetSchemeProj k h₂₃ I ≫ jetSchemeProj k h₁₂ I = jetSchemeProj k (h₁₂.trans h₂₃) I := by
  dsimp only [jetSchemeProj, jetScheme]; rw [← Spec.map_comp]
  refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_))
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hcomp : (jetCastLEAlgHom k (V := V) h₂₃).comp (jetCastLEAlgHom k h₁₂) =
      jetCastLEAlgHom k (h₁₂.trans h₂₃) := by ext ⟨x, i⟩; simp
  exact congr_arg (Ideal.Quotient.mk (jetIdeal s₃ I)) (AlgHom.congr_fun hcomp g)

/-- For $s_1 \le s_2$, the truncation projection $\pi_{s_2, s_1}$ commutes with the structure
morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetSchemeProj_comp_over (k : Type u) [CommRing k] {V : Type u} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (I : Ideal (MvPolynomial V k)) :
    jetSchemeProj k h I ≫ jetSchemeOver k V s₁ I = jetSchemeOver k V s₂ I := by
  dsimp only [jetSchemeProj, jetSchemeOver, Spec.algebraMap, jetScheme]; rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (jetQuotAlgCastLE k h I).commutes c))

/-- Universal functor-of-points bijection between $\mathrm{Spec}(\Bbbk)$-morphisms
$\mathrm{Spec}(A) \to J_s(I)$ and $\mathrm{Spec}(\Bbbk)$-morphisms
$\mathrm{Spec}(A[t] / \langle t^{s+1} \rangle) \to \mathrm{Spec}(\Bbbk[V] / I)$. -/
@[expose]
noncomputable def jetSchemeArcEquiv {k V A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k)) :
    {f : Spec (.of A) ⟶ jetScheme k V s I // f ≫ jetSchemeOver k V s I = Spec.algebraMap k A} ≃
      {g : Spec (.of (JetTruncAlg A s)) ⟶ Spec (.of (MvPolynomial V k ⧸ I)) //
        g ≫ Spec.algebraMap k (MvPolynomial V k ⧸ I) = Spec.algebraMap k (JetTruncAlg A s)} :=
  Spec.homEquivAlgHom.trans ((jetAlgHomEquiv s I).trans Spec.homEquivAlgHom.symm)

/-- Explicit formula for the forward map of `jetSchemeArcEquiv` via `Spec.homEquivAlgHom`. -/
@[simp, grind =]
lemma jetSchemeArcEquiv_apply {k V A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k))
    (f : {f : Spec (.of A) ⟶ jetScheme k V s I //
      f ≫ jetSchemeOver k V s I = Spec.algebraMap k A}) :
    jetSchemeArcEquiv s I f =
      Spec.homEquivAlgHom.symm (jetAlgHomEquiv s I (Spec.homEquivAlgHom f)) := rfl

/-- Explicit formula for the inverse map of `jetSchemeArcEquiv` via `Spec.homEquivAlgHom`. -/
@[simp, grind =]
lemma jetSchemeArcEquiv_symm_apply {k V A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (s : ℕ) (I : Ideal (MvPolynomial V k))
    (g : {g : Spec (.of (JetTruncAlg A s)) ⟶ Spec (.of (MvPolynomial V k ⧸ I)) //
      g ≫ Spec.algebraMap k (MvPolynomial V k ⧸ I) = Spec.algebraMap k (JetTruncAlg A s)}) :
    (jetSchemeArcEquiv s I).symm g =
      Spec.homEquivAlgHom.symm ((jetAlgHomEquiv s I).symm (Spec.homEquivAlgHom g)) := rfl

/-- Canonical isomorphism of schemes $J_0(I) \cong \mathrm{Spec}(\Bbbk[V] / I)$. -/
@[expose] noncomputable def jetSchemeZeroIso (k : Type u) [CommRing k] (V : Type u)
    (I : Ideal (MvPolynomial V k)) : jetScheme k V 0 I ≅ Spec (.of (MvPolynomial V k ⧸ I)) where
  hom := Spec.map (CommRingCat.ofHom (jetQuotAlgZeroEquiv k V I).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (jetQuotAlgZeroEquiv k V I).toRingHom)
  hom_inv_id := by
    dsimp only [jetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ (jetQuotAlgZeroEquiv k V I).symm_apply_apply x))
  inv_hom_id := by
    dsimp only [jetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ (jetQuotAlgZeroEquiv k V I).apply_symm_apply x))

/-- The isomorphism $J_0(I) \cong \mathrm{Spec}(\Bbbk[V] / I)$ commutes with the structure
morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetSchemeZeroIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u)
    (I : Ideal (MvPolynomial V k)) :
    (jetSchemeZeroIso k V I).hom ≫ Spec.algebraMap k (MvPolynomial V k ⧸ I) =
      jetSchemeOver k V 0 I := by
  dsimp only [jetSchemeZeroIso, jetSchemeOver, Spec.algebraMap, jetScheme]; rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (jetQuotAlgZeroEquiv k V I).symm.commutes c))

/-- Canonical isomorphism of schemes $J_s(\bot) \cong \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[expose] noncomputable def jetSchemeBotIso (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    jetScheme k V s ⊥ ≅ Spec (.of (MvPolynomial (JetVar V s) k)) where
  hom := Spec.map (CommRingCat.ofHom (jetQuotAlgBotEquiv k V s).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (jetQuotAlgBotEquiv k V s).toRingHom)
  hom_inv_id := by
    dsimp only [jetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ (jetQuotAlgBotEquiv k V s).symm_apply_apply x))
  inv_hom_id := by
    dsimp only [jetScheme]; rw [← Spec.map_comp, ← Spec.map_id]
    exact congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ (jetQuotAlgBotEquiv k V s).apply_symm_apply x))

/-- The isomorphism $J_s(\bot) \cong \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ commutes with the
structure morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetSchemeBotIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    (jetSchemeBotIso k V s).hom ≫ Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      jetSchemeOver k V s ⊥ := by
  dsimp only [jetSchemeBotIso, jetSchemeOver, Spec.algebraMap, jetScheme]; rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (jetQuotAlgBotEquiv k V s).symm.commutes c))

/-- Over any commutative ring $\Bbbk$ and finite $V$, $J_s(\bot) \to \mathrm{Spec}(\Bbbk)$ is
smooth of relative dimension $|V|(s + 1)$. -/
theorem smoothOfRelativeDimension_jetSchemeOver_bot (k : Type u) [CommRing k]
    (V : Type u) [Finite V] (s : ℕ) :
    SmoothOfRelativeDimension (Nat.card V * (s + 1)) (jetSchemeOver k V s ⊥) := by
  rw [← jetSchemeBotIso_hom_comp_over k V s]
  have hcard : Nat.card V * (s + 1) = 0 + Nat.card (JetVar V s) := by simp [JetVar, Nat.card_prod]
  rw [hcard]; infer_instance

/-- Over any commutative ring $\Bbbk$ and finite $V$, $J_s(\bot) \to \mathrm{Spec}(\Bbbk)$ is
smooth. -/
theorem smooth_jetSchemeOver_bot (k : Type u) [CommRing k] (V : Type u) [Finite V] (s : ℕ) :
    Smooth (jetSchemeOver k V s ⊥) :=
  have := smoothOfRelativeDimension_jetSchemeOver_bot k V s
  SmoothOfRelativeDimension.smooth (Nat.card V * (s + 1)) _

/-- Over any nontrivial commutative ring $\Bbbk$ and nonempty $V$, $J_s(\bot)$ has at least two
distinct scheme points. -/
theorem nontrivial_jetScheme_bot (k : Type u) [CommRing k] [Nontrivial k]
    (V : Type u) [Nonempty V] (s : ℕ) : Nontrivial (jetScheme k V s ⊥) := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal k
  let Q := k ⧸ q
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hq.ne_top
  have : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime q).mpr hq.isPrime
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let φ₀ : JetQuotAlg k V s ⊥ →ₐ[k] Q :=
    (MvPolynomial.aeval (fun _ : JetVar V s ↦ (0 : Q))).comp (jetQuotAlgBotEquiv k V s).toAlgHom
  let φ₁ : JetQuotAlg k V s ⊥ →ₐ[k] Q :=
    (MvPolynomial.aeval (fun _ : JetVar V s ↦ (1 : Q))).comp (jetQuotAlgBotEquiv k V s).toAlgHom
  let p₀ : PrimeSpectrum (JetQuotAlg k V s ⊥) := ⟨RingHom.ker φ₀.toRingHom, RingHom.ker_isPrime _⟩
  let p₁ : PrimeSpectrum (JetQuotAlg k V s ⊥) := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  let z : JetQuotAlg k V s ⊥ := (jetQuotAlgBotEquiv k V s).symm (MvPolynomial.X (x₀, 0))
  have hz₀ : z ∈ p₀.asIdeal := by simp [p₀, z, φ₀]
  have hz₁ : z ∉ p₁.asIdeal := by simp [p₁, z, φ₁]
  exact hz₁ (congr_arg PrimeSpectrum.asIdeal h ▸ hz₀)

/-- For the unit ideal $\top \subseteq \Bbbk[V]$, the affine $s$-jet scheme $J_s(\top)$ is empty. -/
theorem isEmpty_jetScheme_top (k : Type u) [CommRing k] (V : Type u) (s : ℕ) :
    IsEmpty (jetScheme k V s ⊤) := by
  have : Subsingleton (JetQuotAlg k V s ⊤) := Ideal.Quotient.subsingleton_iff.mpr (jetIdeal_top s)
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (JetQuotAlg k V s ⊤)))

end AffineJetScheme

end PaperLib.AlgebraicGeometry
