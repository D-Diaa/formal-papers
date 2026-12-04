/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Circle-Bundle Gysin Low-Degree Cohomology, Mod-2 Cup-Square Persistence, and Cutoff Transfer

This module develops, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), algebraic topology infrastructure for classifying-space circle-bundle Gysin
computations, mod-$2$ cup-square persistence under pullbacks, equivariant complement / Lefschetz
connectivity cutoff propagation, and concrete polynomial models of
$H^*(B\mathrm{SO}(4); \mathbb{Z})$ and $H^*(B\mathrm{SO}(4); \mathbb{Z}/2\mathbb{Z})$:

1. **Abstract Circle-Bundle Gysin Low-Degree Cohomology**: for exact sequences of additive abelian
   groups modeling the Gysin sequence
   $\cdots \to H^i(B; \mathbb{Z}) \xrightarrow{\pi^*} H^i(E; \mathbb{Z})
   \xrightarrow{\pi_*} H^{i-1}(B; \mathbb{Z}) \xrightarrow{\delta} H^{i+1}(B; \mathbb{Z}) \to
   \cdots$ of an $S^1$- or $\mathbb{C}^*$-bundle $\pi \colon E \to B$ (such as
   $B\mathrm{SO}(2k) \to B\mathrm{GO}(2k)^\circ$), vanishing of $H^1(E)$ and $H^2(E)$ together with
   $H^0(B) \simeq_+ \mathbb{Z}$ and torsion $H^3(E)$ yields $H^1(B) = 0$
   (`AlgebraicTopology.subsingleton_of_exact_subsingleton`), $H^0(B) \simeq_+ H^2(B) \simeq_+
   \mathbb{Z}$ (`AlgebraicTopology.gysinDegreeTwoAddEquiv`,
   `AlgebraicTopology.gysinDegreeTwoIntEquiv`), vanishing of $\pi_{*,3} \colon H^3(E) \to H^2(B)$
   (`AlgebraicTopology.addMonoidHom_eq_zero_of_isTorsion`), and $H^3(B) \simeq_+ H^3(E)$
   (`AlgebraicTopology.gysinDegreeThreeAddEquiv`, `AlgebraicTopology.gysinDegreeThreeZModEquiv`).
2. **Mod-$2$ Cup-Square Persistence**: if a cohomology class pulls back under a ring homomorphism
   $\pi^*$ to a class with nonzero mod-$2$ cup square, then its own mod-$2$ cup square is nonzero
   (`AlgebraicTopology.modTwo_sq_ne_zero_of_pullback`), and any further pullback $f^*$ whose
   mod-$2$ counterpart is injective on the degree-$6$ slice preserves nonvanishing of the mod-$2$
   cup square (`AlgebraicTopology.modTwo_sq_ne_zero_of_injOn`,
   `AlgebraicTopology.modTwo_cupSquare_transfer`).
3. **Connectivity Cutoff Propagation and Similitude Cutoffs**: for $\mathbb{N}$-graded families of
   additive homomorphisms satisfying isomorphism below degree $N$ and injectivity at degree $N$
   (`AlgebraicTopology.IsIsoBelowInjAt`), we establish downward monotonicity
   (`AlgebraicTopology.IsIsoBelowInjAt.mono`), composition with cutoff $\min(N_1, N_2)$
   (`AlgebraicTopology.IsIsoBelowInjAt.comp`, `AlgebraicTopology.IsIsoBelowInjAt.comp_three`), and
   sharp arithmetic characterizations of the complement/Lefschetz cutoff
   $N(r, n, c) = \min\bigl(2(n - r + 2) - 1,\, rn - \tfrac{1}{2}r(r - 1) - 1 - c\bigr)$
   (`AlgebraicTopology.similitudeConnectivityCutoff`), including the exact $r = 4$ equivalences
   $3 < N(4, n, c) \iff 5 \le n \land c \le 4n - 11$ and
   $6 \le N(4, n, c) \iff 6 \le n \land c \le 4n - 13$.
4. **Concrete `[Nontrivial]` Models of $H^*(B\mathrm{SO}(4))$ and Sharpness**: we construct
   $\mathbb{Z}[\nu, e, p]/(2\nu)$ (`AlgebraicTopology.bso4IntIdeal`, `AlgebraicTopology.bso4Nu`,
   `AlgebraicTopology.bso4Euler`, `AlgebraicTopology.bso4Pontryagin`) and its mod-$2$ reduction to
   $(\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$ (`AlgebraicTopology.bso4ModTwoReduction`) sending
   $\nu \mapsto w_3$, $e \mapsto w_4$, $p \mapsto w_2^2$, proving $2\nu = 0$, $\nu \ne 0$, and
   $\bar\nu^2 = w_3^2 \ne 0$, alongside negative counterexamples for $2$-divisible classes and
   degree-cutoff sharpness.

## Main definitions

* `AlgebraicTopology.gysinDegreeTwoAddEquiv`, `AlgebraicTopology.gysinDegreeTwoIntEquiv`,
  `AlgebraicTopology.gysinDegreeThreeAddEquiv`, `AlgebraicTopology.gysinDegreeThreeZModEquiv`:
  explicit degree-$2$ and degree-$3$ additive equivalences extracted from exact sequences modeling
  circle-bundle Gysin sequences.
* `AlgebraicTopology.IsIsoBelowInjAt`, `AlgebraicTopology.IsIsoBelowInjAt.addEquiv`: graded cutoff
  isomorphism/injectivity predicate and extracted degreewise equivalences.
* `AlgebraicTopology.similitudeComplementCutoff`, `AlgebraicTopology.similitudeLocusDim`,
  `AlgebraicTopology.similitudeConnectivityCutoff`: equivariant-complement and Lefschetz
  connectivity cutoff arithmetic functions.
* `AlgebraicTopology.bso4IntIdeal`, `AlgebraicTopology.bso4Nu`, `AlgebraicTopology.bso4Euler`,
  `AlgebraicTopology.bso4Pontryagin`, `AlgebraicTopology.bso4W2`, `AlgebraicTopology.bso4W3`,
  `AlgebraicTopology.bso4W4`, `AlgebraicTopology.bso4ModTwoLift`,
  `AlgebraicTopology.bso4ModTwoReduction`: polynomial ring models for
  $H^*(B\mathrm{SO}(4); \mathbb{Z})$ and $H^*(B\mathrm{SO}(4); \mathbb{Z}/2\mathbb{Z})$ and the
  canonical mod-$2$ reduction homomorphism.

## Main results

* `AlgebraicTopology.subsingleton_of_exact_subsingleton`,
  `AlgebraicTopology.gysinDegreeTwo_bijective`,
  `AlgebraicTopology.addMonoidHom_eq_zero_of_isTorsion`,
  `AlgebraicTopology.gysinDegreeThree_bijective`,
  `AlgebraicTopology.circleGysin_lowDegree`,
  `AlgebraicTopology.eq_symm_one_of_addEquiv_zmodTwo`: low-degree circle-bundle Gysin bijectivity,
  torsion-vanishing, and generator recovery theorems.
* `AlgebraicTopology.modTwo_pullback_ne_zero_of_comm`,
  `AlgebraicTopology.modTwo_pushforward_ne_zero_of_injOn`,
  `AlgebraicTopology.modTwo_sq_ne_zero_of_pullback`,
  `AlgebraicTopology.modTwo_sq_ne_zero_of_injOn`,
  `AlgebraicTopology.modTwo_cupSquare_transfer`: mod-$2$ cup-square persistence under pullbacks
  and degree-sliced injective transfers.
* `AlgebraicTopology.IsIsoBelowInjAt.mono`, `AlgebraicTopology.IsIsoBelowInjAt.comp`,
  `AlgebraicTopology.IsIsoBelowInjAt.comp_three`,
  `AlgebraicTopology.three_lt_similitudeConnectivityCutoff_four_iff`,
  `AlgebraicTopology.six_le_similitudeConnectivityCutoff_four_iff`,
  `AlgebraicTopology.similitudeComplementCutoff_lt_two_mul_sub_one`: cutoff propagation and exact
  $r = 4$ connectivity thresholds.
* `AlgebraicTopology.two_mul_bso4Nu`, `AlgebraicTopology.bso4Nu_ne_zero`,
  `AlgebraicTopology.bso4Nu_sq_ne_zero`,
  `AlgebraicTopology.bso4ModTwoReduction_bso4Nu_sq_ne_zero`,
  `AlgebraicTopology.nontrivial_bso4IntRing`,
  `AlgebraicTopology.bso4ModTwoReduction_two_mul_euler_sq_eq_zero`,
  `AlgebraicTopology.cutoffSharpness_exists_not_injective_six`: nontriviality, nonvanishing of
  $\bar\nu^2 = w_3^2$, and sharpness counterexamples.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 3, §3.2; Ch. 4, §4.D, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. I, §2;
  Ch. II, §§1–2; Ch. III, §1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton University Press, 1974, Ch. 7, Ch. 12, and §14.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  **82**, Springer-Verlag, New York, 1982, doi:10.1007/978-1-4757-3951-0.
* A. Borel, *Sur la cohomologie des espaces fibrés principaux et des espaces homogènes de groupes
  de Lie compacts*, Ann. of Math. (2) **57** (1953), no. 1, 115–207, doi:10.2307/1969728.
* M. Goresky and R. MacPherson, *Stratified Morse Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **14**, Springer-Verlag, Berlin, 1988, Part II.

## Tags

Gysin sequence, characteristic classes, Stiefel-Whitney classes, cup square, connectivity cutoff,
similitude group
-/

public section

namespace AlgebraicTopology

/-! ### 1. Abstract circle-bundle Gysin low-degree integral cohomology -/

section CircleGysin

/-- If `A →[f] B →[g] C` is exact between additive commutative groups and both `A` and `C` are
subsingletons, then `B` is a subsingleton. -/
theorem subsingleton_of_exact_subsingleton {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hexact : Function.Exact f g)
    [Subsingleton A] [Subsingleton C] : Subsingleton B := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, ha⟩ := (hexact x).mp (Subsingleton.elim (g x) 0)
  rw [← ha, Subsingleton.elim a 0, map_zero]

/-- In an exact sequence `E₁ → B₀ → B₂ → E₂` with `E₁` and `E₂` trivial,
the connecting homomorphism `δ₀` is bijective. -/
theorem gysinDegreeTwo_bijective {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] : Function.Bijective δ₀ := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨e, he⟩ := (h1 x).mp hx
    rw [← he, Subsingleton.elim e 0, map_zero]
  · intro y
    exact (h2 y).mp (Subsingleton.elim (p₂ y) 0)

/-- Explicit additive equivalence `B₀ ≃+ B₂` induced by an exact sequence
`E₁ → B₀ → B₂ → E₂` with `Subsingleton E₁` and `Subsingleton E₂`. -/
@[expose]
noncomputable def gysinDegreeTwoAddEquiv {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] : B₀ ≃+ B₂ :=
  AddEquiv.ofBijective δ₀ (gysinDegreeTwo_bijective q₁ δ₀ p₂ h1 h2)

/-- Definitional unfolding of `gysinDegreeTwoAddEquiv`. -/
theorem gysinDegreeTwoAddEquiv_def {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] :
    gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2 =
      AddEquiv.ofBijective δ₀ (gysinDegreeTwo_bijective q₁ δ₀ p₂ h1 h2) := rfl

/-- Evaluation of `gysinDegreeTwoAddEquiv` agrees with `δ₀`. -/
@[simp, grind =]
theorem gysinDegreeTwoAddEquiv_apply {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] (x : B₀) :
    gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2 x = δ₀ x := rfl

/-- Composing `gysinDegreeTwoAddEquiv` with an identification `α₀ : B₀ ≃+ ℤ` yields
`B₂ ≃+ ℤ`. -/
@[expose]
noncomputable def gysinDegreeTwoIntEquiv {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] (α₀ : B₀ ≃+ ℤ) : B₂ ≃+ ℤ :=
  (gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2).symm.trans α₀

/-- Definitional unfolding of `gysinDegreeTwoIntEquiv`. -/
theorem gysinDegreeTwoIntEquiv_def {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] (α₀ : B₀ ≃+ ℤ) :
    gysinDegreeTwoIntEquiv q₁ δ₀ p₂ h1 h2 α₀ =
      (gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2).symm.trans α₀ := rfl

/-- Evaluation of `gysinDegreeTwoIntEquiv` on an image `δ₀ x` yields `α₀ x`. -/
@[simp, grind =]
theorem gysinDegreeTwoIntEquiv_apply_map {E₁ B₀ B₂ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup B₀] [AddCommGroup B₂] [AddCommGroup E₂]
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h1 : Function.Exact q₁ δ₀) (h2 : Function.Exact δ₀ p₂)
    [Subsingleton E₁] [Subsingleton E₂] (α₀ : B₀ ≃+ ℤ) (x : B₀) :
    gysinDegreeTwoIntEquiv q₁ δ₀ p₂ h1 h2 α₀ (δ₀ x) = α₀ x := by
  change α₀ ((gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2).symm
    (gysinDegreeTwoAddEquiv q₁ δ₀ p₂ h1 h2 x)) = α₀ x
  rw [AddEquiv.symm_apply_apply]

/-- Every additive homomorphism from an additive torsion group into a torsion-free additive
commutative group vanishes identically. -/
theorem addMonoidHom_eq_zero_of_isTorsion {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree B]
    (htor : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) (f : A →+ B) (x : A) :
    f x = 0 := by
  obtain ⟨n, hn, hnx⟩ := htor x
  have hfn : n • f x = 0 := by
    rw [← map_nsmul, hnx, map_zero]
  exact (nsmul_eq_zero_iff_right hn.ne').mp hfn

private lemma isAddTorsionFree_of_addEquiv_int {B : Type*} [AddCommGroup B] (e : B ≃+ ℤ) :
    IsAddTorsionFree B := by
  refine ⟨fun n hn x y _ hnsmul ↦ e.injective ?_⟩
  have h : n • e x = n • e y := by
    rw [← map_nsmul, ← map_nsmul, hnsmul]
  exact nsmul_right_injective hn h

private lemma isTorsion_of_addEquiv_zmod {A : Type*} [AddCommGroup A] {m : ℕ} (hm : 0 < m)
    (e : A ≃+ ZMod m) (x : A) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  refine ⟨m, hm, e.injective ?_⟩
  rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- In an exact sequence `B₁ → B₃ → E₃ → B₂` with `Subsingleton B₁`, torsion
`E₃`, and torsion-free `B₂`, the pullback `p₃ : B₃ →+ E₃` is bijective. -/
theorem gysinDegreeThree_bijective {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] [IsAddTorsionFree B₂]
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (htor : ∀ x : E₃, ∃ n : ℕ, 0 < n ∧ n • x = 0) : Function.Bijective p₃ := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, hb⟩ := (h1 x).mp hx
    rw [← hb, Subsingleton.elim b 0, map_zero]
  · intro y
    exact (h2 y).mp (addMonoidHom_eq_zero_of_isTorsion htor q₃ y)

/-- Explicit additive equivalence `B₃ ≃+ E₃` induced by the degree-$3$ Gysin sequence
`B₁ → B₃ → E₃ → B₂` when `B₁` is trivial, `E₃` is torsion, and `B₂` is
torsion-free. -/
@[expose]
noncomputable def gysinDegreeThreeAddEquiv {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] [IsAddTorsionFree B₂]
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (htor : ∀ x : E₃, ∃ n : ℕ, 0 < n ∧ n • x = 0) : B₃ ≃+ E₃ :=
  AddEquiv.ofBijective p₃ (gysinDegreeThree_bijective δ₁ p₃ q₃ h1 h2 htor)

/-- Definitional unfolding of `gysinDegreeThreeAddEquiv`. -/
theorem gysinDegreeThreeAddEquiv_def {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] [IsAddTorsionFree B₂]
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (htor : ∀ x : E₃, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    gysinDegreeThreeAddEquiv δ₁ p₃ q₃ h1 h2 htor =
      AddEquiv.ofBijective p₃ (gysinDegreeThree_bijective δ₁ p₃ q₃ h1 h2 htor) := rfl

/-- Evaluation of `gysinDegreeThreeAddEquiv` agrees with `p₃`. -/
@[simp, grind =]
theorem gysinDegreeThreeAddEquiv_apply {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] [IsAddTorsionFree B₂]
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (htor : ∀ x : E₃, ∃ n : ℕ, 0 < n ∧ n • x = 0) (x : B₃) :
    gysinDegreeThreeAddEquiv δ₁ p₃ q₃ h1 h2 htor x = p₃ x := rfl

/-- Explicit additive equivalence `B₃ ≃+ ZMod m` (`0 < m`) from the degree-$3$ Gysin
sequence `B₁ → B₃ → E₃ → B₂` given `e₃ : E₃ ≃+ ZMod m` and
`e₂ : B₂ ≃+ ℤ`. -/
@[expose]
noncomputable def gysinDegreeThreeZModEquiv {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] {m : ℕ} (hm : 0 < m)
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (e₃ : E₃ ≃+ ZMod m) (e₂ : B₂ ≃+ ℤ) : B₃ ≃+ ZMod m :=
  have : IsAddTorsionFree B₂ :=
    ⟨fun n hn x y _ hnsmul ↦ e₂.injective <| by
      have hns : n • e₂ x = n • e₂ y := by rw [← map_nsmul, ← map_nsmul, hnsmul]
      exact nsmul_right_injective hn hns⟩
  (gysinDegreeThreeAddEquiv δ₁ p₃ q₃ h1 h2
    (fun x ↦ ⟨m, hm, e₃.injective (by
      rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩)).trans e₃

/-- Evaluation of `gysinDegreeThreeZModEquiv` on `x : B₃` equals `e₃ (p₃ x)`. -/
@[simp, grind =]
theorem gysinDegreeThreeZModEquiv_apply {B₁ B₃ E₃ B₂ : Type*}
    [AddCommGroup B₁] [AddCommGroup B₃] [AddCommGroup E₃] [AddCommGroup B₂]
    [Subsingleton B₁] {m : ℕ} (hm : 0 < m)
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h1 : Function.Exact δ₁ p₃) (h2 : Function.Exact p₃ q₃)
    (e₃ : E₃ ≃+ ZMod m) (e₂ : B₂ ≃+ ℤ) (x : B₃) :
    gysinDegreeThreeZModEquiv hm δ₁ p₃ q₃ h1 h2 e₃ e₂ x = e₃ (p₃ x) := rfl

/-- Combined low-degree circle-bundle Gysin computation: if $H^1(E) = 0$, $H^2(E) = 0$,
$H^0(B) \simeq_+ \mathbb{Z}$, and $H^3(E) \simeq_+ \mathbb{Z}/m\mathbb{Z}$ ($0 < m$), then
$H^1(B) = 0$, $H^2(B) \simeq_+ \mathbb{Z}$, and $\pi^*_3 \colon H^3(B) \to H^3(E)$ is bijective
(hence $H^3(B) \simeq_+ \mathbb{Z}/m\mathbb{Z}$). -/
theorem circleGysin_lowDegree {B₀ B₁ B₂ B₃ E₁ E₂ E₃ : Type*}
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [AddCommGroup E₁] [AddCommGroup E₂] [AddCommGroup E₃]
    [Subsingleton E₁] [Subsingleton E₂] {m : ℕ} (hm : 0 < m)
    (p₁ : B₁ →+ E₁) (hp₁ : Function.Injective p₁)
    (q₁ : E₁ →+ B₀) (δ₀ : B₀ →+ B₂) (p₂ : B₂ →+ E₂)
    (h_q₁δ₀ : Function.Exact q₁ δ₀) (h_δ₀p₂ : Function.Exact δ₀ p₂)
    (δ₁ : B₁ →+ B₃) (p₃ : B₃ →+ E₃) (q₃ : E₃ →+ B₂)
    (h_δ₁p₃ : Function.Exact δ₁ p₃) (h_p₃q₃ : Function.Exact p₃ q₃)
    (α₀ : B₀ ≃+ ℤ) (e₃ : E₃ ≃+ ZMod m) :
    Subsingleton B₁ ∧ Nonempty (B₂ ≃+ ℤ) ∧ Function.Bijective p₃ ∧
      Nonempty (B₃ ≃+ ZMod m) := by
  have : Subsingleton B₁ := hp₁.subsingleton
  let e₂ : B₂ ≃+ ℤ := gysinDegreeTwoIntEquiv q₁ δ₀ p₂ h_q₁δ₀ h_δ₀p₂ α₀
  have : IsAddTorsionFree B₂ := isAddTorsionFree_of_addEquiv_int e₂
  have hp₃ : Function.Bijective p₃ :=
    gysinDegreeThree_bijective δ₁ p₃ q₃ h_δ₁p₃ h_p₃q₃
      (isTorsion_of_addEquiv_zmod hm e₃)
  exact ⟨inferInstance, ⟨e₂⟩, hp₃,
    ⟨gysinDegreeThreeZModEquiv hm δ₁ p₃ q₃ h_δ₁p₃ h_p₃q₃ e₃ e₂⟩⟩

private lemma zmodTwo_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- Any nonzero element of an additive group isomorphic to `ZMod 2` equals the unique generator
`e.symm 1`. -/
theorem eq_symm_one_of_addEquiv_zmodTwo {A : Type*} [AddCommGroup A]
    (e : A ≃+ ZMod 2) {x : A} (hx : x ≠ 0) : x = e.symm 1 := by
  apply e.injective
  rw [AddEquiv.apply_symm_apply]
  exact zmodTwo_eq_one_of_ne_zero (fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm)))

end CircleGysin

/-! ### 2. Mod-$2$ cup-square persistence under pullbacks and degree-sliced injections -/

section ModTwoCupSquare

/-- Degreewise pullback persistence: if `π₂ (rA y) = rB (π y)` and `rB (π y) ≠ 0`, then
`rA y ≠ 0`. -/
theorem modTwo_pullback_ne_zero_of_comm {A B A₂ B₂ : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid A₂] [AddCommMonoid B₂]
    (π : A →+ B) (rA : A →+ A₂) (rB : B →+ B₂) (π₂ : A₂ →+ B₂)
    (hcomm : ∀ x : A, π₂ (rA x) = rB (π x)) {y : A} (hy : rB (π y) ≠ 0) :
    rA y ≠ 0 := by
  intro h0
  apply hy
  rw [← hcomm y, h0, map_zero]

/-- Degreewise pushforward persistence: if `f₂ (rA y) = rD (f y)`, `f₂` is injective on a slice
`S ⊆ A₂` containing `0` and `rA y`, and `rA y ≠ 0`, then `rD (f y) ≠ 0`. -/
theorem modTwo_pushforward_ne_zero_of_injOn {A D A₂ D₂ : Type*}
    [AddCommMonoid A] [AddCommMonoid D] [AddCommMonoid A₂] [AddCommMonoid D₂]
    (f : A →+ D) (rA : A →+ A₂) (rD : D →+ D₂) (f₂ : A₂ →+ D₂)
    (hcomm : ∀ x : A, f₂ (rA x) = rD (f x))
    {S : Set A₂} (h0S : (0 : A₂) ∈ S) (hinj : Set.InjOn f₂ S)
    {y : A} (hyS : rA y ∈ S) (hy : rA y ≠ 0) :
    rD (f y) ≠ 0 := by
  intro h0
  apply hy
  exact hinj hyS h0S ((hcomm y).trans (h0.trans (map_zero f₂).symm))

/-- Ring-homomorphism pullback persistence of a nonzero mod-$2$ cup square: if
`π₂ (rA x) = rB (π x)` for all `x` and `rB (π γ) ^ 2 ≠ 0`, then `rA γ ^ 2 ≠ 0` and
`rA (γ ^ 2) ≠ 0`. -/
theorem modTwo_sq_ne_zero_of_pullback {A B A₂ B₂ : Type*}
    [Semiring A] [Semiring B] [Semiring A₂] [Semiring B₂]
    (π : A →+* B) (rA : A →+* A₂) (rB : B →+* B₂) (π₂ : A₂ →+* B₂)
    (hcomm : ∀ x : A, π₂ (rA x) = rB (π x)) {γ : A} (hγ : rB (π γ) ^ 2 ≠ 0) :
    rA γ ^ 2 ≠ 0 ∧ rA (γ ^ 2) ≠ 0 := by
  have h1 : rA (γ ^ 2) ≠ 0 := by
    intro h0
    apply hγ
    rw [← map_pow, ← map_pow, ← hcomm (γ ^ 2), h0, map_zero]
  exact ⟨by rwa [← map_pow], h1⟩

/-- Ring-homomorphism pushforward persistence of a nonzero mod-$2$ cup square when `f₂` is
injective on a slice `S` (such as a single homogeneous degree piece) containing `0` and
`rA (γ ^ 2)`. -/
theorem modTwo_sq_ne_zero_of_injOn {A D A₂ D₂ : Type*}
    [Semiring A] [Semiring D] [Semiring A₂] [Semiring D₂]
    (f : A →+* D) (rA : A →+* A₂) (rD : D →+* D₂) (f₂ : A₂ →+* D₂)
    (hcomm : ∀ x : A, f₂ (rA x) = rD (f x))
    {S : Set A₂} (h0S : (0 : A₂) ∈ S) (hinj : Set.InjOn f₂ S)
    {γ : A} (hγS : rA (γ ^ 2) ∈ S) (hγ : rA (γ ^ 2) ≠ 0) :
    rD (f γ) ^ 2 ≠ 0 ∧ rD (f γ ^ 2) ≠ 0 := by
  have h1 : rD (f (γ ^ 2)) ≠ 0 :=
    modTwo_pushforward_ne_zero_of_injOn f.toAddMonoidHom rA.toAddMonoidHom rD.toAddMonoidHom
      f₂.toAddMonoidHom hcomm h0S hinj hγS hγ
  rw [map_pow] at h1
  exact ⟨by rwa [← map_pow], h1⟩

/-- Two-step mod-$2$ cup-square transfer across `B ←[π] A →[f] D`: if `rB (π γ) ^ 2 ≠ 0`
and `f₂` is injective on a slice `S` containing `0` and `rA (γ ^ 2)`, then both
`rA γ ^ 2 ≠ 0` and `rD (f γ) ^ 2 ≠ 0`. -/
theorem modTwo_cupSquare_transfer {A B D A₂ B₂ D₂ : Type*}
    [Semiring A] [Semiring B] [Semiring D] [Semiring A₂] [Semiring B₂] [Semiring D₂]
    (π : A →+* B) (f : A →+* D)
    (rA : A →+* A₂) (rB : B →+* B₂) (rD : D →+* D₂)
    (π₂ : A₂ →+* B₂) (f₂ : A₂ →+* D₂)
    (hπ : ∀ x : A, π₂ (rA x) = rB (π x))
    (hf : ∀ x : A, f₂ (rA x) = rD (f x))
    {S : Set A₂} (h0S : (0 : A₂) ∈ S) (hinj : Set.InjOn f₂ S)
    {γ : A} (hγS : rA (γ ^ 2) ∈ S) (hγ : rB (π γ) ^ 2 ≠ 0) :
    rA γ ^ 2 ≠ 0 ∧ rD (f γ) ^ 2 ≠ 0 := by
  have hA := modTwo_sq_ne_zero_of_pullback π rA rB π₂ hπ hγ
  have hD := modTwo_sq_ne_zero_of_injOn f rA rD f₂ hf h0S hinj hγS hA.2
  exact ⟨hA.1, hD.1⟩

end ModTwoCupSquare

/-! ### 3. Connectivity cutoff propagation and similitude/Lefschetz arithmetic cutoffs -/

section ConnectivityCutoff

/-- A graded family of additive homomorphisms `f : ∀ i, A i →+ B i` is an isomorphism strictly
below degree `N` and injective in degree `N`. -/
@[expose]
def IsIsoBelowInjAt {A B : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    (f : ∀ i, A i →+ B i) (N : ℕ) : Prop :=
  (∀ i < N, Function.Bijective (f i)) ∧ Function.Injective (f N)

/-- Definitional expansion of `IsIsoBelowInjAt`. -/
theorem isIsoBelowInjAt_def {A B : ℕ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    (f : ∀ i, A i →+ B i) (N : ℕ) :
    IsIsoBelowInjAt f N = ((∀ i < N, Function.Bijective (f i)) ∧ Function.Injective (f N)) :=
  rfl

/-- Characterization of `IsIsoBelowInjAt`. -/
@[simp, grind =]
theorem isIsoBelowInjAt_iff {A B : ℕ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    (f : ∀ i, A i →+ B i) (N : ℕ) :
    IsIsoBelowInjAt f N ↔ (∀ i < N, Function.Bijective (f i)) ∧ Function.Injective (f N) :=
  Iff.rfl

namespace IsIsoBelowInjAt

variable {A B C D : ℕ → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
  [∀ i, AddCommMonoid (C i)] [∀ i, AddCommMonoid (D i)]

/-- Injective in every degree `i ≤ N`. -/
theorem injective_of_le {f : ∀ i, A i →+ B i} {N i : ℕ}
    (hf : IsIsoBelowInjAt f N) (hi : i ≤ N) : Function.Injective (f i) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact hf.2
  · exact (hf.1 i hlt).1

/-- Bijective in every degree `i < N`. -/
theorem bijective_of_lt {f : ∀ i, A i →+ B i} {N i : ℕ}
    (hf : IsIsoBelowInjAt f N) (hi : i < N) : Function.Bijective (f i) :=
  hf.1 i hi

/-- Explicit additive equivalence `A i ≃+ B i` for `i < N`. -/
@[expose]
noncomputable def addEquiv {f : ∀ i, A i →+ B i} {N i : ℕ}
    (hf : IsIsoBelowInjAt f N) (hi : i < N) : A i ≃+ B i :=
  AddEquiv.ofBijective (f i) (hf.1 i hi)

/-- Definitional expansion of `IsIsoBelowInjAt.addEquiv`. -/
theorem addEquiv_def {f : ∀ i, A i →+ B i} {N i : ℕ}
    (hf : IsIsoBelowInjAt f N) (hi : i < N) :
    hf.addEquiv hi = AddEquiv.ofBijective (f i) (hf.1 i hi) := rfl

/-- Evaluation of `IsIsoBelowInjAt.addEquiv` agrees with `f i`. -/
@[simp, grind =]
theorem addEquiv_apply {f : ∀ i, A i →+ B i} {N i : ℕ}
    (hf : IsIsoBelowInjAt f N) (hi : i < N) (x : A i) :
    hf.addEquiv hi x = f i x := rfl

/-- Downward monotonicity of the cutoff degree `N`: if `M ≤ N` and `IsIsoBelowInjAt f N`, then
`IsIsoBelowInjAt f M`. -/
theorem mono {f : ∀ i, A i →+ B i} {M N : ℕ}
    (hf : IsIsoBelowInjAt f N) (hMN : M ≤ N) : IsIsoBelowInjAt f M :=
  ⟨fun i hi ↦ hf.1 i (lt_of_lt_of_le hi hMN), hf.injective_of_le hMN⟩

/-- Any degreewise family of additive equivalences satisfies `IsIsoBelowInjAt` at every degree `N`.
-/
theorem of_addEquiv (e : ∀ i, A i ≃+ B i) (N : ℕ) :
    IsIsoBelowInjAt (fun i ↦ (e i).toAddMonoidHom) N :=
  ⟨fun i _ ↦ (e i).bijective, (e N).injective⟩

/-- Two-step composition of cutoff-isomorphism families attains cutoff `min N₁ N₂`. -/
theorem comp {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i} {N₁ N₂ : ℕ}
    (hf : IsIsoBelowInjAt f N₁) (hg : IsIsoBelowInjAt g N₂) :
    IsIsoBelowInjAt (fun i ↦ (g i).comp (f i)) (min N₁ N₂) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have h1 : i < N₁ := lt_of_lt_of_le hi (min_le_left N₁ N₂)
    have h2 : i < N₂ := lt_of_lt_of_le hi (min_le_right N₁ N₂)
    exact (hg.1 i h2).comp (hf.1 i h1)
  · exact (hg.injective_of_le (min_le_right N₁ N₂)).comp
      (hf.injective_of_le (min_le_left N₁ N₂))

/-- Three-step composition `A →[f] B →[g] C →[h] D` where `g` is a degreewise additive
equivalence attains cutoff `min N₁ N₂`. -/
theorem comp_three {f : ∀ i, A i →+ B i} (e : ∀ i, B i ≃+ C i) {h : ∀ i, C i →+ D i}
    {N₁ N₂ : ℕ} (hf : IsIsoBelowInjAt f N₁) (hh : IsIsoBelowInjAt h N₂) :
    IsIsoBelowInjAt (fun i ↦ (h i).comp ((e i).toAddMonoidHom.comp (f i))) (min N₁ N₂) := by
  have h1 : IsIsoBelowInjAt (fun i ↦ (e i).toAddMonoidHom.comp (f i)) N₁ := by
    have hcomp := hf.comp (of_addEquiv e N₁)
    rwa [min_self] at hcomp
  exact h1.comp hh

end IsIsoBelowInjAt

/-- Equivariant complement connectivity cutoff $2(n - r + 2) - 1$ for removing the codimension
$n - r + 2$ locus $\tau^{-1}(CZ_{r-2, n})$ from $\mathrm{Hom}(V, S)$ ($r \le n + 2$). -/
@[expose]
def similitudeComplementCutoff (r n : ℕ) : ℕ :=
  2 * (n - r + 2) - 1

/-- Definitional unfolding of `similitudeComplementCutoff`. -/
theorem similitudeComplementCutoff_def (r n : ℕ) :
    similitudeComplementCutoff r n = 2 * (n - r + 2) - 1 := rfl

/-- Dimension formula $rn - \frac{1}{2}r(r - 1) - 1$ for the rank-$r$ symmetric determinantal
locus $Z_{r, n}$ and its double cover $W_{r, n}$ ($1 \le r \le n$). -/
@[expose]
def similitudeLocusDim (r n : ℕ) : ℕ :=
  r * n - r * (r - 1) / 2 - 1

/-- Definitional unfolding of `similitudeLocusDim`. -/
theorem similitudeLocusDim_def (r n : ℕ) :
    similitudeLocusDim r n = r * n - r * (r - 1) / 2 - 1 := rfl

/-- Combined equivariant-complement and Goresky--MacPherson Lefschetz connectivity cutoff
$N(r, n, c) = \min\bigl(2(n - r + 2) - 1,\, rn - \tfrac{1}{2}r(r - 1) - 1 - c\bigr)$. -/
@[expose]
def similitudeConnectivityCutoff (r n c : ℕ) : ℕ :=
  min (similitudeComplementCutoff r n) (similitudeLocusDim r n - c)

/-- Definitional unfolding of `similitudeConnectivityCutoff`. -/
theorem similitudeConnectivityCutoff_def (r n c : ℕ) :
    similitudeConnectivityCutoff r n c =
      min (similitudeComplementCutoff r n) (similitudeLocusDim r n - c) := rfl

/-- Closed expression for `similitudeComplementCutoff` whenever `r ≤ n`:
`similitudeComplementCutoff r n = 2 * n + 3 - 2 * r`. -/
theorem similitudeComplementCutoff_eq {r n : ℕ} (hrn : r ≤ n) :
    similitudeComplementCutoff r n = 2 * n + 3 - 2 * r := by
  rw [similitudeComplementCutoff_def]
  omega

/-- Cast to `ℤ`: for `r ≤ n`, `(similitudeComplementCutoff r n : ℤ) = 2 * n - 2 * r + 3`. -/
theorem similitudeComplementCutoff_intCast {r n : ℕ} (hrn : r ≤ n) :
    (similitudeComplementCutoff r n : ℤ) = 2 * (n : ℤ) - 2 * (r : ℤ) + 3 := by
  rw [similitudeComplementCutoff_def]
  omega

/-- For `r = 4` and `4 ≤ n`, `similitudeComplementCutoff 4 n = 2 * n - 5`. -/
theorem similitudeComplementCutoff_four {n : ℕ} (hn : 4 ≤ n) :
    similitudeComplementCutoff 4 n = 2 * n - 5 := by
  rw [similitudeComplementCutoff_def]
  omega

/-- For `r = 4`, `similitudeLocusDim 4 n = 4 * n - 7`. -/
@[simp, grind =]
theorem similitudeLocusDim_four (n : ℕ) :
    similitudeLocusDim 4 n = 4 * n - 7 := by
  rw [similitudeLocusDim_def]
  have h : 4 * (4 - 1) / 2 = 6 := by decide
  rw [h]
  omega

/-- For `r = 4` and `4 ≤ n`,
`similitudeConnectivityCutoff 4 n c = min (2 * n - 5) (4 * n - 7 - c)`. -/
theorem similitudeConnectivityCutoff_four {n : ℕ} (hn : 4 ≤ n) (c : ℕ) :
    similitudeConnectivityCutoff 4 n c = min (2 * n - 5) (4 * n - 7 - c) := by
  rw [similitudeConnectivityCutoff_def, similitudeComplementCutoff_four hn, similitudeLocusDim_four]

/-- Exact degree-$3$ isomorphism threshold at `r = 4` (`4 ≤ n`):
`3 < similitudeConnectivityCutoff 4 n c` holds if and only if `5 ≤ n` and `c ≤ 4 * n - 11`. -/
theorem three_lt_similitudeConnectivityCutoff_four_iff {n : ℕ} (hn : 4 ≤ n) (c : ℕ) :
    3 < similitudeConnectivityCutoff 4 n c ↔ 5 ≤ n ∧ c ≤ 4 * n - 11 := by
  rw [similitudeConnectivityCutoff_four hn c]
  omega

/-- Exact degree-$6$ injectivity threshold at `r = 4` (`4 ≤ n`):
`6 ≤ similitudeConnectivityCutoff 4 n c` holds if and only if `6 ≤ n` and `c ≤ 4 * n - 13`. -/
theorem six_le_similitudeConnectivityCutoff_four_iff {n : ℕ} (hn : 4 ≤ n) (c : ℕ) :
    6 ≤ similitudeConnectivityCutoff 4 n c ↔ 6 ≤ n ∧ c ≤ 4 * n - 13 := by
  rw [similitudeConnectivityCutoff_four hn c]
  omega

/-- Fano linear-section specialization (`c = 2 * n - 1`) in degree `≤ 3`: for `5 ≤ n`,
`3 < similitudeConnectivityCutoff 4 n (2 * n - 1)`. -/
theorem three_lt_similitudeConnectivityCutoff_four_fano {n : ℕ} (hn : 5 ≤ n) :
    3 < similitudeConnectivityCutoff 4 n (2 * n - 1) :=
  (three_lt_similitudeConnectivityCutoff_four_iff (by omega) (2 * n - 1)).mpr ⟨hn, by omega⟩

/-- Fano linear-section specialization (`c = 2 * n - 1`) in degree `6`: for `6 ≤ n`,
`6 ≤ similitudeConnectivityCutoff 4 n (2 * n - 1)`. -/
theorem six_le_similitudeConnectivityCutoff_four_fano {n : ℕ} (hn : 6 ≤ n) :
    6 ≤ similitudeConnectivityCutoff 4 n (2 * n - 1) :=
  (six_le_similitudeConnectivityCutoff_four_iff (by omega) (2 * n - 1)).mpr ⟨hn, by omega⟩

/-- Whenever `3 ≤ r ≤ n`, the true complement cutoff `2(n - r + 2) - 1` is strictly smaller
than `2n - 1` (equality holds only at `r = 2`). -/
theorem similitudeComplementCutoff_lt_two_mul_sub_one {r n : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) :
    similitudeComplementCutoff r n < 2 * n - 1 := by
  rw [similitudeComplementCutoff_def]
  omega

/-- Boundary sharpness at `r = 4, n = 4, c = 5 = 4n - 11`: the cutoff equals `3`, so `n ≥ 5`
cannot be dropped for degree-$3$ isomorphism. -/
theorem similitudeConnectivityCutoff_four_four_five :
    similitudeConnectivityCutoff 4 4 5 = 3 := by
  rw [similitudeConnectivityCutoff_four (by omega) 5]
  omega

/-- Boundary sharpness at `r = 4, n = 5, c = 7 = 4n - 13`: the cutoff equals `5 < 6`, so `n ≥ 6`
cannot be dropped for degree-$6$ injectivity. -/
theorem similitudeConnectivityCutoff_four_five_seven :
    similitudeConnectivityCutoff 4 5 7 = 5 := by
  rw [similitudeConnectivityCutoff_four (by omega) 7]
  omega

end ConnectivityCutoff

/-! ### 4. Concrete `[Nontrivial]` polynomial $H^*(B\mathrm{SO}(4))$ models and sharpness -/

section BSO4Witnesses

/-- The ideal `(2ν) ⊆ ℤ[ν, e, p]` presenting the integral cohomology ring
$H^*(B\mathrm{SO}(4); \mathbb{Z}) \cong \mathbb{Z}[\nu, e, p]/(2\nu)$, where `X 0 = ν`
(degree $3$), `X 1 = e` (degree $4$), and `X 2 = p` (degree $4$). -/
@[expose]
noncomputable def bso4IntIdeal : Ideal (MvPolynomial (Fin 3) ℤ) :=
  Ideal.span {(2 : MvPolynomial (Fin 3) ℤ) * MvPolynomial.X 0}

/-- Definitional unfolding of `bso4IntIdeal`. -/
theorem bso4IntIdeal_def :
    bso4IntIdeal = Ideal.span {(2 : MvPolynomial (Fin 3) ℤ) * MvPolynomial.X 0} := rfl

private lemma mem_bso4IntIdeal_map_eq_zero {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) ℤ →+* R) (h2ν : (2 : R) * φ (MvPolynomial.X 0) = 0) :
    ∀ p ∈ bso4IntIdeal, φ p = 0 := by
  intro p hp
  rw [bso4IntIdeal_def, Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [map_mul, map_mul, map_ofNat, h2ν, zero_mul]

/-- The degree-$3$ integral $2$-torsion class $\nu \in \mathbb{Z}[\nu, e, p]/(2\nu)$. -/
@[expose]
noncomputable def bso4Nu : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal :=
  Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 0)

/-- Definitional unfolding of `bso4Nu`. -/
theorem bso4Nu_def : bso4Nu = Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 0) := rfl

/-- The degree-$4$ integral Euler class $e \in \mathbb{Z}[\nu, e, p]/(2\nu)$. -/
@[expose]
noncomputable def bso4Euler : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal :=
  Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 1)

/-- Definitional unfolding of `bso4Euler`. -/
theorem bso4Euler_def : bso4Euler = Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 1) := rfl

/-- The degree-$4$ integral Pontryagin class $p \in \mathbb{Z}[\nu, e, p]/(2\nu)$. -/
@[expose]
noncomputable def bso4Pontryagin : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal :=
  Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 2)

/-- Definitional unfolding of `bso4Pontryagin`. -/
theorem bso4Pontryagin_def :
    bso4Pontryagin = Ideal.Quotient.mk bso4IntIdeal (MvPolynomial.X 2) := rfl

/-- The Stiefel--Whitney class $w_2 \in (\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$. -/
@[expose]
noncomputable def bso4W2 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 0

/-- Definitional unfolding of `bso4W2`. -/
theorem bso4W2_def : bso4W2 = MvPolynomial.X 0 := rfl

/-- The Stiefel--Whitney class $w_3 \in (\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$. -/
@[expose]
noncomputable def bso4W3 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 1

/-- Definitional unfolding of `bso4W3`. -/
theorem bso4W3_def : bso4W3 = MvPolynomial.X 1 := rfl

/-- The Stiefel--Whitney class $w_4 \in (\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$. -/
@[expose]
noncomputable def bso4W4 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 2

/-- Definitional unfolding of `bso4W4`. -/
theorem bso4W4_def : bso4W4 = MvPolynomial.X 2 := rfl

/-- Polynomial-ring lift $\mathbb{Z}[\nu, e, p] \to (\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$
sending $\nu \mapsto w_3$, $e \mapsto w_4$, and $p \mapsto w_2^2$. -/
@[expose]
noncomputable def bso4ModTwoLift :
    MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (ZMod 2)))
    (fun i ↦ match i with
      | ⟨0, _⟩ => bso4W3
      | ⟨1, _⟩ => bso4W4
      | ⟨2, _⟩ => bso4W2 ^ 2)

/-- Definitional unfolding of `bso4ModTwoLift`. -/
theorem bso4ModTwoLift_def :
    bso4ModTwoLift =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (ZMod 2)))
        (fun i ↦ match i with
          | ⟨0, _⟩ => bso4W3
          | ⟨1, _⟩ => bso4W4
          | ⟨2, _⟩ => bso4W2 ^ 2) := rfl

private lemma bso4ModTwo_two_eq_zero :
    (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
  have h20 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (MvPolynomial.C (σ := Fin 3) (R := ZMod 2)) 2, h20, map_zero]

/-- Kernel vanishing of `bso4ModTwoLift` on the relation ideal `bso4IntIdeal = (2ν)`. -/
lemma bso4ModTwoLift_ker :
    ∀ p ∈ bso4IntIdeal, bso4ModTwoLift p = 0 :=
  mem_bso4IntIdeal_map_eq_zero bso4ModTwoLift (by rw [bso4ModTwo_two_eq_zero, zero_mul])

/-- The canonical mod-$2$ reduction ring homomorphism
$\mathbb{Z}[\nu, e, p]/(2\nu) \to (\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$ sending
$\nu \mapsto w_3$, $e \mapsto w_4$, and $p \mapsto w_2^2$. -/
@[expose]
noncomputable def bso4ModTwoReduction :
    (MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) →+* MvPolynomial (Fin 3) (ZMod 2) :=
  Ideal.Quotient.lift bso4IntIdeal bso4ModTwoLift bso4ModTwoLift_ker

/-- Definitional unfolding of `bso4ModTwoReduction`. -/
theorem bso4ModTwoReduction_def :
    bso4ModTwoReduction = Ideal.Quotient.lift bso4IntIdeal bso4ModTwoLift bso4ModTwoLift_ker := rfl

/-- Mod-$2$ reduction sends $\nu$ to $w_3$. -/
@[simp, grind =]
theorem bso4ModTwoReduction_bso4Nu : bso4ModTwoReduction bso4Nu = bso4W3 := by
  change bso4ModTwoLift (MvPolynomial.X 0) = bso4W3
  rw [bso4ModTwoLift_def, MvPolynomial.eval₂Hom_X']

/-- Mod-$2$ reduction sends the Euler class $e$ to $w_4$. -/
@[simp, grind =]
theorem bso4ModTwoReduction_bso4Euler : bso4ModTwoReduction bso4Euler = bso4W4 := by
  change bso4ModTwoLift (MvPolynomial.X 1) = bso4W4
  rw [bso4ModTwoLift_def, MvPolynomial.eval₂Hom_X']

/-- Mod-$2$ reduction sends the Pontryagin class $p$ to $w_2^2$. -/
@[simp, grind =]
theorem bso4ModTwoReduction_bso4Pontryagin : bso4ModTwoReduction bso4Pontryagin = bso4W2 ^ 2 := by
  change bso4ModTwoLift (MvPolynomial.X 2) = bso4W2 ^ 2
  rw [bso4ModTwoLift_def, MvPolynomial.eval₂Hom_X']

/-- The integral class $\nu$ is $2$-torsion: $2 \nu = 0$ in $\mathbb{Z}[\nu, e, p]/(2\nu)$. -/
@[simp, grind =]
theorem two_mul_bso4Nu : (2 : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) * bso4Nu = 0 := by
  change Ideal.Quotient.mk bso4IntIdeal ((2 : MvPolynomial (Fin 3) ℤ) * MvPolynomial.X 0) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, bso4IntIdeal_def]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- In $(\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$, $w_3 \ne 0$. -/
theorem bso4W3_ne_zero : bso4W3 ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 2) ↦
    p.coeff (Finsupp.single (1 : Fin 3) 1)) h0
  simp only [bso4W3_def, MvPolynomial.coeff_X, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
  exact one_ne_zero hc

/-- In $(\mathbb{Z}/2\mathbb{Z})[w_2, w_3, w_4]$, the cup square $w_3^2$ is nonzero. -/
theorem bso4W3_sq_ne_zero : bso4W3 ^ 2 ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 2) ↦
    p.coeff (Finsupp.single (1 : Fin 3) 2)) h0
  simp only [bso4W3_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero] at hc
  exact one_ne_zero hc

/-- The mod-$2$ reduction of $\nu^2$ is $w_3^2 \ne 0$. -/
theorem bso4ModTwoReduction_bso4Nu_sq_ne_zero :
    bso4ModTwoReduction (bso4Nu ^ 2) ≠ 0 := by
  rw [map_pow, bso4ModTwoReduction_bso4Nu]
  exact bso4W3_sq_ne_zero

/-- The integral class $\nu$ is nonzero in $\mathbb{Z}[\nu, e, p]/(2\nu)$. -/
theorem bso4Nu_ne_zero : bso4Nu ≠ 0 := by
  intro h0
  apply bso4W3_ne_zero
  rw [← bso4ModTwoReduction_bso4Nu, h0, map_zero]

/-- The integral cup square $\nu^2$ is nonzero in $\mathbb{Z}[\nu, e, p]/(2\nu)$. -/
theorem bso4Nu_sq_ne_zero : bso4Nu ^ 2 ≠ 0 := by
  intro h0
  apply bso4ModTwoReduction_bso4Nu_sq_ne_zero
  rw [h0, map_zero]

/-- The quotient ring $\mathbb{Z}[\nu, e, p]/(2\nu)$ is nontrivial. -/
theorem nontrivial_bso4IntRing : Nontrivial (MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) :=
  ⟨⟨bso4Nu, 0, bso4Nu_ne_zero⟩⟩

/-- Negative witness: the $2$-divisible integral class $2 e \in \mathbb{Z}[\nu, e, p]/(2\nu)$ is
nonzero yet has vanishing mod-$2$ cup square. -/
theorem bso4ModTwoReduction_two_mul_euler_sq_eq_zero :
    Nontrivial (MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) ∧
      (2 : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) * bso4Euler ≠ 0 ∧
      bso4ModTwoReduction
        (((2 : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) * bso4Euler) ^ 2) = 0 := by
  refine ⟨nontrivial_bso4IntRing, ?_, ?_⟩
  · let ev : MvPolynomial (Fin 3) ℤ →+* ℤ :=
      MvPolynomial.eval₂Hom (RingHom.id ℤ)
        (fun i ↦ match i with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => 0)
    have hker : ∀ p ∈ bso4IntIdeal, ev p = 0 :=
      mem_bso4IntIdeal_map_eq_zero ev (by simp only [ev, MvPolynomial.eval₂Hom_X', mul_zero])
    let evQ : (MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) →+* ℤ :=
      Ideal.Quotient.lift bso4IntIdeal ev hker
    intro h0
    have hval := congrArg evQ h0
    have hlhs : evQ ((2 : MvPolynomial (Fin 3) ℤ ⧸ bso4IntIdeal) * bso4Euler) = 2 := by
      change ev ((2 : MvPolynomial (Fin 3) ℤ) * MvPolynomial.X 1) = 2
      simp only [ev, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X', mul_one]
    rw [hlhs, map_zero] at hval
    norm_num at hval
  · rw [map_pow, map_mul, map_ofNat, bso4ModTwo_two_eq_zero, zero_mul, zero_pow (by decide)]

/-- Cutoff-sharpness negative witness: there exists an $\mathbb{N}$-graded family of additive
homomorphisms on nontrivial `ZMod 2` groups satisfying `IsIsoBelowInjAt f 5` for which `f 6` fails
to be injective (showing `6 ≤ N` cannot be weakened to `5 ≤ N`). -/
theorem cutoffSharpness_exists_not_injective_six :
    ∃ f : ∀ _ : ℕ, ZMod 2 →+ ZMod 2,
      Nontrivial (ZMod 2) ∧ IsIsoBelowInjAt f 5 ∧ ¬ Function.Injective (f 6) := by
  let f : ∀ _ : ℕ, ZMod 2 →+ ZMod 2 :=
    fun i ↦ if i ≤ 5 then AddMonoidHom.id (ZMod 2) else 0
  refine ⟨f, inferInstance, ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
  · have hle : i ≤ 5 := le_of_lt hi
    simp only [f, hle, ↓reduceIte]
    exact Function.bijective_id
  · simp only [f, le_rfl, ↓reduceIte]
    exact Function.injective_id
  · have h65 : ¬ ((6 : ℕ) ≤ 5) := by omega
    simp only [f, h65, ↓reduceIte]
    intro hinj
    have h01 : (0 : ZMod 2) = 1 := hinj rfl
    exact zero_ne_one h01

/-- Concrete `[Nontrivial]` witness instantiating all exactness hypotheses of
`gysinDegreeTwoIntEquiv`, `gysinDegreeThreeZModEquiv`, and `circleGysin_lowDegree` at `m = 2`,
confirming nontrivial action on nonzero generators `1 : ℤ` and `1 : ZMod 2`. -/
theorem circleGysin_nontrivial_witness :
    ∃ (p₁ : Unit →+ Unit)
      (q₁ : Unit →+ ℤ) (δ₀ : ℤ →+ ℤ) (p₂ : ℤ →+ Unit)
      (h_q₁δ₀ : Function.Exact q₁ δ₀) (h_δ₀p₂ : Function.Exact δ₀ p₂)
      (δ₁ : Unit →+ ZMod 2) (p₃ : ZMod 2 →+ ZMod 2) (q₃ : ZMod 2 →+ ℤ)
      (h_δ₁p₃ : Function.Exact δ₁ p₃) (h_p₃q₃ : Function.Exact p₃ q₃),
      Nontrivial (ZMod 2) ∧
      Function.Injective p₁ ∧
      gysinDegreeTwoIntEquiv q₁ δ₀ p₂ h_q₁δ₀ h_δ₀p₂ (AddEquiv.refl ℤ) 1 = 1 ∧
      gysinDegreeThreeZModEquiv (m := 2) (by decide) δ₁ p₃ q₃ h_δ₁p₃ h_p₃q₃
        (AddEquiv.refl (ZMod 2))
        (gysinDegreeTwoIntEquiv q₁ δ₀ p₂ h_q₁δ₀ h_δ₀p₂ (AddEquiv.refl ℤ)) 1 =
        1 ∧
      (Subsingleton Unit ∧ Nonempty (ℤ ≃+ ℤ) ∧ Function.Bijective p₃ ∧
        Nonempty (ZMod 2 ≃+ ZMod 2)) := by
  have h_q₁δ₀ : Function.Exact (0 : Unit →+ ℤ) (AddMonoidHom.id ℤ) :=
    fun x ↦ ⟨fun hx ↦ ⟨(), hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  have h_δ₀p₂ : Function.Exact (AddMonoidHom.id ℤ) (0 : ℤ →+ Unit) :=
    fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  have h_δ₁p₃ : Function.Exact (0 : Unit →+ ZMod 2) (AddMonoidHom.id (ZMod 2)) :=
    fun x ↦ ⟨fun hx ↦ ⟨(), hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  have h_p₃q₃ : Function.Exact (AddMonoidHom.id (ZMod 2)) (0 : ZMod 2 →+ ℤ) :=
    fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  refine ⟨AddMonoidHom.id Unit, 0, AddMonoidHom.id ℤ, 0,
    h_q₁δ₀, h_δ₀p₂, 0, AddMonoidHom.id (ZMod 2), 0, h_δ₁p₃, h_p₃q₃,
    inferInstance, Function.injective_id, ?_, rfl, ?_⟩
  · exact gysinDegreeTwoIntEquiv_apply_map 0 (AddMonoidHom.id ℤ) 0 h_q₁δ₀ h_δ₀p₂
      (AddEquiv.refl ℤ) 1
  · exact circleGysin_lowDegree (by decide) (AddMonoidHom.id Unit) Function.injective_id
      0 (AddMonoidHom.id ℤ) 0 h_q₁δ₀ h_δ₀p₂
      0 (AddMonoidHom.id (ZMod 2)) 0 h_δ₁p₃ h_p₃q₃
      (AddEquiv.refl ℤ) (AddEquiv.refl (ZMod 2))

end BSO4Witnesses

end AlgebraicTopology
