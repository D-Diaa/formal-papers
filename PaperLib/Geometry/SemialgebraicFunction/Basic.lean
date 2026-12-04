module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Algebras of Semialgebraic Functions and Intermediate Semialgebraic Algebras

This module develops basic semialgebraic function operations, the $\mathbb{R}$-algebras
$\mathcal{S}(X)$ and $\mathcal{S}^*(X)$ of continuous and bounded continuous semialgebraic
functions on a semialgebraic set $X \subseteq \mathbb{R}^\sigma$, and intermediate
$\mathbb{R}$-algebras $\mathcal{S}^*(X) \subseteq A \subseteq \mathcal{S}(X)$:

1. **Semialgebraic function operations (`TauCeti`)**: closure of `TauCeti.IsSemialgebraicOn`
   under pointwise `abs`, `sup`, `inf`, `sqrt`, `inv`, and zero-extended division `div₀`.
2. **Semialgebraic algebras and intermediate algebras**: `TauCeti.semialgebraicSubalgebra`,
   `TauCeti.boundedSemialgebraicSubalgebra`, polynomial and rational bounded generators, and the
   typeclass `TauCeti.IsIntermediateSemialgebraicAlgebra`.
3. **Absolute convexity, lattice order, prime chains, and Gelfand property**: absolute convexity
   and $\sqrt{\cdot}$-closure of intermediate algebras, canonical `DistribLattice` and
   `IsOrderedAddMonoid` instances, factorization $|f| \le |g| \implies f^2 = u g$ in
   $\mathcal{S}^*(X)$, absolute convexity of radical and prime ideals, prime-extension chains,
   and `Ring.IsGelfandRing` / `T2Space (MaximalSpectrum A)`.
4. **Archimedean residue fields, unit ball homeomorphism, compactness, and fixed ideals**:
   the residue isomorphism $\mathcal{S}^*(X)/\mathfrak{m} \simeq_{\mathbb{R}} \mathbb{R}$,
   semialgebraic unit-ball homeomorphism, the compactness criterion
   $\mathcal{S}^*(X) = \mathcal{S}(X) \iff \mathrm{IsCompact}(X)$, and fixed maximal ideals.

## Main declarations

- `TauCeti.IsSemialgebraicOn.abs`, `TauCeti.IsSemialgebraicOn.sup`,
  `TauCeti.IsSemialgebraicOn.inf`, `TauCeti.IsSemialgebraicOn.sqrt`,
  `TauCeti.IsSemialgebraicOn.inv`, `TauCeti.IsSemialgebraicOn.div₀`.
- `Semialgebraic.semialgebraicSubalgebra`, `Semialgebraic.boundedSemialgebraicSubalgebra`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.boundedInclusion`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.semialgebraicInclusion`.
- `Semialgebraic.IsIntermediateSemialgebraicAlgebra.mem_of_forall_abs_le`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.instDistribLattice`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.instIsOrderedAddMonoid`,
  `Semialgebraic.exists_mul_eq_sq_of_forall_abs_le`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.isAbsolutelyConvex_of_isRadical`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.isAbsolutelyConvex_of_isPrime`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.prime_chain_of_le`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.instIsGelfandRing`,
  `Semialgebraic.IsIntermediateSemialgebraicAlgebra.instT2SpaceMaximalSpectrum`.
- `Semialgebraic.surjective_algebraMap_quotient_boundedSemialgebraicSubalgebra`,
  `Semialgebraic.boundedResidueEquivReal`, `Semialgebraic.boundedResidueEval`,
  `Semialgebraic.unitBallHomeomorph`, `Semialgebraic.semialgebraicEquivOfUnitBall`,
  `Semialgebraic.boundedSemialgebraicEquivOfUnitBall`,
  `Semialgebraic.boundedSemialgebraicSubalgebra_eq_semialgebraicSubalgebra_iff_isCompact`,
  `Semialgebraic.fixedMaximalIdeal`, `Semialgebraic.IsFixedSemialgIdeal`.
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti Topology

namespace TauCeti.IsSemialgebraicOn

/-! ### 1. Piecewise and semialgebraic function helpers -/

section SemialgebraicFunctionHelpers

private theorem isSemialgebraicMap_abs_scalar :
    IsSemialgebraicMap (fun (t : Unit → ℝ) (_ : Unit) ↦ |t ()|) := by
  rw [isSemialgebraicMap_def]
  have h1 := (isSemialgebraic_eval_nonneg (X (.inl ()) : MvPolynomial (Unit ⊕ Unit) ℝ)).inter
    (isSemialgebraic_eval_eq (X (.inl ())) (X (.inr ())))
  have h2 := (isSemialgebraic_eval_neg (X (.inl ()) : MvPolynomial (Unit ⊕ Unit) ℝ)).inter
    (isSemialgebraic_eval_eq (-X (.inl ())) (X (.inr ())))
  convert h1.union h2 using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [mem_univ, true_and, mem_union, mem_inter_iff, mem_ofPred_eq, eval_X, map_neg,
    Function.comp_apply]
  rcases le_or_gt 0 (z (.inl ())) with h | h
  · simp [abs_of_nonneg h, h, h.not_gt]
  · simp [abs_of_neg h, h, h.not_ge]

/-- The pointwise absolute value of a semialgebraic function with finitely many output coordinates
is semialgebraic. -/
theorem abs {σ τ : Type*} [Finite τ] {f : (σ → ℝ) → (τ → ℝ)}
    {s : Set (σ → ℝ)} (hf : IsSemialgebraicOn f s) : IsSemialgebraicOn (|f|) s := by
  refine isSemialgebraicOn_pi_iff.2 ⟨hf.isSemialgebraic, fun i ↦ ?_⟩
  simpa [Function.comp_def] using
    (isSemialgebraicMap_abs_scalar.isSemialgebraicOn isSemialgebraic_univ).comp
      ((isSemialgebraicOn_pi_iff.1 hf).2 i) (mapsTo_univ _ _)

/-- The pointwise supremum of two semialgebraic functions with finitely many output coordinates is
semialgebraic. -/
theorem sup {σ τ : Type*} [Finite τ] {f g : (σ → ℝ) → (τ → ℝ)}
    {s : Set (σ → ℝ)} (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (f ⊔ g) s := by
  have hcomb := (isSemialgebraicOn_const (fun _ : τ ↦ (1 / 2 : ℝ)) hf.isSemialgebraic).mul
    ((hf.add hg).add (hf.sub hg).abs)
  refine hcomb.congr fun x _ ↦ funext fun i ↦ ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.abs_apply, Pi.sub_apply, Pi.sup_apply]
  rcases le_total (f x i) (g x i) with h | h
  · rw [sup_eq_right.2 h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [sup_eq_left.2 h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- The pointwise infimum of two semialgebraic functions with finitely many output coordinates is
semialgebraic. -/
theorem inf {σ τ : Type*} [Finite τ] {f g : (σ → ℝ) → (τ → ℝ)}
    {s : Set (σ → ℝ)} (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (f ⊓ g) s :=
  (hf.neg.sup hg.neg).neg.congr fun _ _ ↦ funext fun _ ↦ by simp [neg_sup]

/-- The pointwise square root of a nonnegative scalar semialgebraic function on `s` is
semialgebraic on `s`. -/
theorem sqrt {σ : Type*} {f : (σ → ℝ) → (Unit → ℝ)} {s : Set (σ → ℝ)}
    (hf : IsSemialgebraicOn f s) (hnonneg : ∀ x ∈ s, 0 ≤ f x ()) :
    IsSemialgebraicOn (fun x (_ : Unit) ↦ Real.sqrt (f x ())) s := by
  let t : Set (Unit → ℝ) := {y | 0 ≤ y ()}
  have ht : IsSemialgebraic t := by simpa [t] using isSemialgebraic_eval_nonneg (X ())
  have hsqrt : IsSemialgebraicOn (fun (y : Unit → ℝ) (_ : Unit) ↦ Real.sqrt (y ())) t := by
    refine isSemialgebraicOn_def.2 ⟨ht, ?_⟩
    convert (isSemialgebraic_eval_nonneg (X (.inl ()) : MvPolynomial (Unit ⊕ Unit) ℝ)).inter
      ((isSemialgebraic_eval_nonneg (X (.inr ()))).inter
        (isSemialgebraic_eval_eq (X (.inr ()) ^ 2) (X (.inl ())))) using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [t, mem_ofPred_eq, Function.comp_apply, mem_inter_iff, eval_X, map_pow]
    exact ⟨fun ⟨h0, hsq⟩ ↦ ⟨h0, hsq ▸ Real.sqrt_nonneg _, by rw [← hsq, Real.sq_sqrt h0]⟩,
      fun ⟨h0, h1, hsq⟩ ↦ ⟨h0, (Real.sqrt_eq_iff_eq_sq h0 h1).2 hsq.symm⟩⟩
  exact hsqrt.comp hf fun x hx ↦ hnonneg x hx

/-- The pointwise reciprocal of a nowhere-vanishing scalar semialgebraic function on `s` is
semialgebraic on `s`. -/
theorem inv {σ : Type*} {f : (σ → ℝ) → (Unit → ℝ)} {s : Set (σ → ℝ)}
    (hf : IsSemialgebraicOn f s) (hne : ∀ x ∈ s, f x () ≠ 0) :
    IsSemialgebraicOn (fun x (_ : Unit) ↦ (f x ())⁻¹) s := by
  let t : Set (Unit → ℝ) := {y | y () ≠ 0}
  have ht : IsSemialgebraic t := by simpa [t] using isSemialgebraic_eval_ne_zero (X ())
  have hinv : IsSemialgebraicOn (fun (y : Unit → ℝ) (_ : Unit) ↦ (y ())⁻¹) t := by
    refine isSemialgebraicOn_def.2 ⟨ht, ?_⟩
    convert (isSemialgebraic_eval_ne_zero (X (.inl ()) : MvPolynomial (Unit ⊕ Unit) ℝ)).inter
      (isSemialgebraic_eval_eq (X (.inl ()) * X (.inr ())) 1) using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [t, mem_ofPred_eq, Function.comp_apply, mem_inter_iff, eval_X, map_mul, map_one]
    exact ⟨fun ⟨h0, hinv⟩ ↦ ⟨h0, by rw [← hinv, mul_inv_cancel₀ h0]⟩,
      fun ⟨h0, hmul⟩ ↦ ⟨h0, (eq_inv_of_mul_eq_one_right hmul).symm⟩⟩
  exact hinv.comp hf fun x hx ↦ hne x hx

/-- Zero-extended quotient of two scalar semialgebraic functions on `s` is semialgebraic on `s`. -/
theorem div₀ {σ : Type*} {f g : (σ → ℝ) → (Unit → ℝ)} {s : Set (σ → ℝ)}
    (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (fun x (_ : Unit) ↦ if g x () = 0 then 0 else f x () / g x ()) s := by
  let t : Set (σ → ℝ) := {x | g x () ≠ 0}
  have hst : IsSemialgebraic (s ∩ t) := by
    convert hg.isSemialgebraic_inter_preimage (by simpa using isSemialgebraic_eval_ne_zero (X ()))
      using 1
    ext x; simp [t]
  have hs_diff : IsSemialgebraic (s \ t) := by
    convert hg.isSemialgebraic_inter_preimage (by simpa using isSemialgebraic_eval_eq_zero (X ()))
      using 1
    ext x; simp [t]
  have hdiv : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x () / g x ()) (s ∩ t) := by
    have hmul := (hf.mono hst inter_subset_left).mul
      ((hg.mono hst inter_subset_left).inv fun _ hx ↦ hx.2)
    exact (isSemialgebraicOn_iff_graph.2 hmul.graph).congr fun _ _ ↦ funext fun _ ↦ by
      simp [div_eq_mul_inv]
  exact hdiv.glue (isSemialgebraicOn_const (fun _ ↦ (0 : ℝ)) hs_diff)
    (fun x hx ↦ funext fun _ ↦ by simp [show g x () ≠ 0 from hx.2])
    (fun x hx ↦ funext fun _ ↦ by have hgx : g x () = 0 := not_ne_iff.1 hx.2; simp [hgx])

end SemialgebraicFunctionHelpers

end TauCeti.IsSemialgebraicOn

namespace Semialgebraic

/-! ### 2. Semialgebraic algebras `𝒮(X)` and `𝒮*(X)` and intermediate algebras -/

section Algebras

variable {σ : Type*}

/-- The $\mathbb{R}$-subalgebra $\mathcal{S}(X) \le C(X, \mathbb{R})$ of continuous
semialgebraic real-valued functions on a semialgebraic set $X \subseteq \mathbb{R}^\sigma$. -/
noncomputable def semialgebraicSubalgebra (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Subalgebra ℝ C(↥X, ℝ) where
  carrier :=
    {f : C(↥X, ℝ) | IsSemialgebraicOn (fun x (_ : Unit) ↦
      @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) fun _ ↦ 0) X}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun _ hx ↦ funext fun _ ↦ by simp [hx]
  add_mem' {f g} hf hg := (hf.add hg).congr fun _ hx ↦ funext fun _ ↦ by simp [hx]
  algebraMap_mem' r :=
    (isSemialgebraicOn_const (fun _ ↦ r) hX).congr fun _ hx ↦ funext fun _ ↦ by simp [hx]

/-- Definitional unfolding of `TauCeti.semialgebraicSubalgebra`. -/
lemma semialgebraicSubalgebra_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    (semialgebraicSubalgebra X hX : Set C(↥X, ℝ)) =
      {f : C(↥X, ℝ) | IsSemialgebraicOn (fun x (_ : Unit) ↦
        @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) fun _ ↦ 0) X} := rfl

/-- Membership characterization for `TauCeti.semialgebraicSubalgebra`. -/
@[simp, grind =]
theorem mem_semialgebraicSubalgebra_iff {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {f : C(↥X, ℝ)} :
    f ∈ semialgebraicSubalgebra X hX ↔
      IsSemialgebraicOn (fun x (_ : Unit) ↦
        @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) fun _ ↦ 0) X := Iff.rfl

/-- A continuous map `f : C(↥X, ℝ)` belongs to `semialgebraicSubalgebra X hX` iff it agrees on `X`
with some scalar function semialgebraic on `X`. -/
theorem mem_semialgebraicSubalgebra_iff_exists {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {f : C(↥X, ℝ)} :
    f ∈ semialgebraicSubalgebra X hX ↔
      ∃ F : (σ → ℝ) → (Unit → ℝ), IsSemialgebraicOn F X ∧ ∀ x (hx : x ∈ X), F x () = f ⟨x, hx⟩ :=
  ⟨fun hf ↦ ⟨_, mem_semialgebraicSubalgebra_iff.mp hf, fun x hx ↦ by simp [hx]⟩,
    fun ⟨_, hF, hFeq⟩ ↦ mem_semialgebraicSubalgebra_iff.mpr
      (hF.congr fun x hx ↦ funext fun _ ↦ by simp [hx, hFeq x hx])⟩

/-- Any continuous function `f : C(↥X, ℝ)` whose extension agrees on `X` with a semialgebraic
function `F` belongs to `semialgebraicSubalgebra X hX`. -/
theorem continuousMap_mem_semialgebraicSubalgebra {X : Set (σ → ℝ)}
    {hX : IsSemialgebraic X} {F : (σ → ℝ) → (Unit → ℝ)} (hF : IsSemialgebraicOn F X)
    {f : C(↥X, ℝ)} (hf : ∀ x (hx : x ∈ X), F x () = f ⟨x, hx⟩) :
    f ∈ semialgebraicSubalgebra X hX :=
  mem_semialgebraicSubalgebra_iff_exists.mpr ⟨F, hF, hf⟩

/-- The $\mathbb{R}$-subalgebra $\mathcal{S}^*(X) \le C(X, \mathbb{R})$ of bounded continuous
semialgebraic real-valued functions on a semialgebraic set $X \subseteq \mathbb{R}^\sigma$. -/
noncomputable def boundedSemialgebraicSubalgebra (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    Subalgebra ℝ C(↥X, ℝ) where
  carrier := {f : C(↥X, ℝ) | f ∈ semialgebraicSubalgebra X hX ∧ Bornology.IsBounded (Set.range f)}
  mul_mem' hf hg := ⟨(semialgebraicSubalgebra X hX).mul_mem hf.1 hg.1,
    ContinuousMap.mem_boundedSubring_iff_isBounded_range.1 <|
      (ContinuousMap.boundedSubring ↥X).mul_mem
        (ContinuousMap.mem_boundedSubring_iff_isBounded_range.2 hf.2)
        (ContinuousMap.mem_boundedSubring_iff_isBounded_range.2 hg.2)⟩
  add_mem' hf hg := ⟨(semialgebraicSubalgebra X hX).add_mem hf.1 hg.1,
    ContinuousMap.mem_boundedSubring_iff_isBounded_range.1 <|
      (ContinuousMap.boundedSubring ↥X).add_mem
        (ContinuousMap.mem_boundedSubring_iff_isBounded_range.2 hf.2)
        (ContinuousMap.mem_boundedSubring_iff_isBounded_range.2 hg.2)⟩
  algebraMap_mem' r := ⟨(semialgebraicSubalgebra X hX).algebraMap_mem r,
    ContinuousMap.mem_boundedSubring_iff_isBounded_range.1
      (ContinuousMap.const_mem_boundedSubring r)⟩

/-- Definitional unfolding of `Semialgebraic.boundedSemialgebraicSubalgebra`. -/
lemma boundedSemialgebraicSubalgebra_def (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    (boundedSemialgebraicSubalgebra X hX : Set C(↥X, ℝ)) =
      {f : C(↥X, ℝ) | f ∈ semialgebraicSubalgebra X hX ∧ Bornology.IsBounded (Set.range f)} := rfl

/-- Membership characterization for `Semialgebraic.boundedSemialgebraicSubalgebra`. -/
@[simp, grind =]
theorem mem_boundedSemialgebraicSubalgebra_iff {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {f : C(↥X, ℝ)} :
    f ∈ boundedSemialgebraicSubalgebra X hX ↔
      f ∈ semialgebraicSubalgebra X hX ∧ Bornology.IsBounded (Set.range f) := Iff.rfl

/-- Characterization of `boundedSemialgebraicSubalgebra` via an explicit uniform bound
`∃ C : ℝ, ∀ x : X, |f x| ≤ C`. -/
theorem mem_boundedSemialgebraicSubalgebra_iff_bdd {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {f : C(↥X, ℝ)} :
    f ∈ boundedSemialgebraicSubalgebra X hX ↔
      f ∈ semialgebraicSubalgebra X hX ∧ ∃ C : ℝ, ∀ x : ↥X, |f x| ≤ C := by
  rw [mem_boundedSemialgebraicSubalgebra_iff,
    ← ContinuousMap.mem_boundedSubring_iff_isBounded_range, ContinuousMap.mem_boundedSubring_iff]

/-- Every bounded semialgebraic function is semialgebraic:
`boundedSemialgebraicSubalgebra X hX ≤ semialgebraicSubalgebra X hX`. -/
theorem boundedSemialgebraicSubalgebra_le (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    boundedSemialgebraicSubalgebra X hX ≤ semialgebraicSubalgebra X hX := fun _ hf ↦ hf.1

/-- Restriction of a multivariate polynomial `p : MvPolynomial σ ℝ` to `X` belongs to
`semialgebraicSubalgebra X hX`. -/
theorem eval_mem_semialgebraicSubalgebra {X : Set (σ → ℝ)} (hX : IsSemialgebraic X)
    (p : MvPolynomial σ ℝ) :
    (⟨fun x : ↥X ↦ eval x.1 p, p.continuous_eval.comp continuous_subtype_val⟩ : C(↥X, ℝ)) ∈
      semialgebraicSubalgebra X hX :=
  continuousMap_mem_semialgebraicSubalgebra (isSemialgebraicOn_eval (fun _ : Unit ↦ p) hX)
    fun _ _ ↦ rfl

/-- The squared Euclidean norm `x ↦ ∑ i, (x i) ^ 2` belongs to `semialgebraicSubalgebra X hX`. -/
theorem normSq_mem_semialgebraicSubalgebra [Fintype σ] {X : Set (σ → ℝ)} (hX : IsSemialgebraic X) :
    (⟨fun x : ↥X ↦ ∑ i : σ, x.1 i ^ 2, by
        have hc : Continuous fun x : ↥X ↦
            eval x.1 (∑ i : σ, MvPolynomial.X i ^ 2 : MvPolynomial σ ℝ) :=
          (MvPolynomial.continuous_eval _).comp continuous_subtype_val
        simpa [map_sum, map_pow, eval_X] using hc⟩ : C(↥X, ℝ)) ∈
      semialgebraicSubalgebra X hX := by
  convert eval_mem_semialgebraicSubalgebra hX (∑ i : σ, MvPolynomial.X i ^ 2) using 1
  ext x; simp

/-- For every `f ∈ semialgebraicSubalgebra X hX`, `(1 + f^2)⁻¹` belongs to
`boundedSemialgebraicSubalgebra X hX`. -/
theorem inv_one_add_sq_mem_boundedSemialgebraicSubalgebra {X : Set (σ → ℝ)}
    {hX : IsSemialgebraic X} {f : C(↥X, ℝ)} (hf : f ∈ semialgebraicSubalgebra X hX) :
    (⟨fun x ↦ (1 + f x ^ 2)⁻¹,
      (continuous_const.add (f.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + f x ^ 2).ne'⟩ : C(↥X, ℝ)) ∈
      boundedSemialgebraicSubalgebra X hX := by
  refine mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨?_, 1, fun x ↦ ?_⟩
  · obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp hf
    have hden : IsSemialgebraicOn (fun x (_ : Unit) ↦ 1 + F x () ^ 2) X :=
      (isSemialgebraicOn_const (fun _ ↦ (1 : ℝ)) hX).add
        ((hF.mul hF).congr fun _ _ ↦ funext fun _ ↦ by simp [sq])
    exact continuousMap_mem_semialgebraicSubalgebra (hden.inv fun _ _ ↦ by positivity)
      fun x hx ↦ by simp [hFeq x hx]
  · have hpos : (1 : ℝ) ≤ 1 + f x ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    rw [ContinuousMap.coe_mk, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hpos))]
    exact inv_le_one_of_one_le₀ hpos

/-- For every `f ∈ semialgebraicSubalgebra X hX`, `f / (1 + f^2)` belongs to
`boundedSemialgebraicSubalgebra X hX`. -/
theorem mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra {X : Set (σ → ℝ)}
    {hX : IsSemialgebraic X} {f : C(↥X, ℝ)} (hf : f ∈ semialgebraicSubalgebra X hX) :
    (⟨fun x ↦ f x / (1 + f x ^ 2),
      f.continuous.div (continuous_const.add (f.continuous.pow 2))
        fun x ↦ (by positivity : (0 : ℝ) < 1 + f x ^ 2).ne'⟩ : C(↥X, ℝ)) ∈
      boundedSemialgebraicSubalgebra X hX := by
  have hinv := inv_one_add_sq_mem_boundedSemialgebraicSubalgebra hf
  have hcont : Continuous fun x ↦ f x / (1 + f x ^ 2) :=
    f.continuous.div (continuous_const.add (f.continuous.pow 2))
      fun x ↦ (by positivity : (0 : ℝ) < 1 + f x ^ 2).ne'
  have hsemi : (⟨fun x ↦ f x / (1 + f x ^ 2), hcont⟩ : C(↥X, ℝ)) ∈
      semialgebraicSubalgebra X hX := by
    have heq : (⟨fun x ↦ f x / (1 + f x ^ 2), hcont⟩ : C(↥X, ℝ)) = f * ⟨fun x ↦ (1 + f x ^ 2)⁻¹,
        (continuous_const.add (f.continuous.pow 2)).inv₀
          fun x ↦ (by positivity : (0 : ℝ) < 1 + f x ^ 2).ne'⟩ := by ext x; simp [div_eq_mul_inv]
    exact heq ▸ (semialgebraicSubalgebra X hX).mul_mem hf hinv.1
  refine mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨hsemi, 1, fun x ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + f x ^ 2 := by positivity
  rw [ContinuousMap.coe_mk, abs_div, abs_of_pos hpos, div_le_one hpos]
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]

/-- Separating bounded semialgebraic function `z ↦ ‖z - p‖₂² / (1 + ‖z - p‖₂²)` in
`boundedSemialgebraicSubalgebra X hX`, vanishing at `z` iff `z.1 = p`. -/
theorem distSq_div_one_add_mem_boundedSemialgebraicSubalgebra [Fintype σ] {X : Set (σ → ℝ)}
    (hX : IsSemialgebraic X) (p : σ → ℝ) :
    ∃ f ∈ boundedSemialgebraicSubalgebra X hX,
      (∀ z : ↥X, f z = ‖WithLp.toLp 2 (z.1 - p)‖ ^ 2 / (1 + ‖WithLp.toLp 2 (z.1 - p)‖ ^ 2)) ∧
      (∀ z : ↥X, f z = 0 ↔ z.1 = p) := by
  let gFun : ↥X → ℝ := fun z ↦ ∑ i : σ, (z.1 i - p i) ^ 2
  have hg_cont : Continuous gFun := by
    have hc : Continuous fun z : ↥X ↦
        eval z.1 (∑ i : σ, (MvPolynomial.X i - MvPolynomial.C (p i)) ^ 2) :=
      (MvPolynomial.continuous_eval _).comp continuous_subtype_val
    simpa [gFun, map_sum, map_pow, map_sub, eval_X, eval_C] using hc
  let g : C(↥X, ℝ) := ⟨gFun, hg_cont⟩
  have hg : g ∈ semialgebraicSubalgebra X hX := by
    convert eval_mem_semialgebraicSubalgebra hX
      (∑ i : σ, (MvPolynomial.X i - MvPolynomial.C (p i)) ^ 2) using 1
    ext z; simp [g, gFun]
  obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp hg
  let f : C(↥X, ℝ) := ⟨fun z : ↥X ↦ g z / (1 + g z), g.continuous.div
    (continuous_const.add g.continuous) fun z ↦ by
      have : 0 ≤ g z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith⟩
  have hf_semi : f ∈ semialgebraicSubalgebra X hX := by
    have hden : IsSemialgebraicOn (fun x (_ : Unit) ↦ 1 + G x ()) X :=
      (isSemialgebraicOn_const (fun _ ↦ (1 : ℝ)) hX).add hG
    refine continuousMap_mem_semialgebraicSubalgebra (hG.div₀ hden) fun x hx ↦ ?_
    have hnn : 0 ≤ G x () := hGeq x hx ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hne : 1 + G x () ≠ 0 := by linarith
    split_ifs with h0
    · exact absurd h0 hne
    · rw [hGeq x hx]; rfl
  have hf_bdd : ∃ C : ℝ, ∀ z : ↥X, |f z| ≤ C := ⟨1, fun z ↦ by
    have hnn : 0 ≤ g z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos : 0 < 1 + g z := by linarith
    rw [show f z = g z / (1 + g z) from rfl, abs_div, abs_of_nonneg hnn, abs_of_pos hpos,
      div_le_one hpos]; linarith⟩
  have hnorm : ∀ z : ↥X, ‖WithLp.toLp 2 (z.1 - p)‖ ^ 2 = g z := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [g, gFun, Real.norm_eq_abs, sq_abs]
  refine ⟨f, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨hf_semi, hf_bdd⟩,
    fun z ↦ by rw [hnorm z]; rfl, fun z ↦ ?_⟩
  have hnn : 0 ≤ g z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [f, ContinuousMap.coe_mk, div_eq_zero_iff, show 1 + g z ≠ 0 by linarith, or_false]
  rw [← hnorm z, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hi := congrArg (fun v : EuclideanSpace ℝ σ ↦ v i) h
  simpa [sub_eq_zero] using hi

/-- An intermediate semialgebraic $\mathbb{R}$-algebra on a semialgebraic set $X$ is a
subalgebra $A \le C(X, \mathbb{R})$ satisfying
$\mathcal{S}^*(X) \le A \le \mathcal{S}(X)$. -/
class IsIntermediateSemialgebraicAlgebra {X : Set (σ → ℝ)} (hX : outParam (IsSemialgebraic X))
    (A : Subalgebra ℝ C(↥X, ℝ)) : Prop where
  /-- Every bounded continuous semialgebraic function belongs to $A$. -/
  bounded_le : boundedSemialgebraicSubalgebra X hX ≤ A
  /-- Every element of $A$ is semialgebraic. -/
  le_semialgebraic : A ≤ semialgebraicSubalgebra X hX

/-- Equivalence characterization of `Semialgebraic.IsIntermediateSemialgebraicAlgebra`. -/
@[simp, grind =]
theorem isIntermediateSemialgebraicAlgebra_iff {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    {A : Subalgebra ℝ C(↥X, ℝ)} :
    IsIntermediateSemialgebraicAlgebra hX A ↔
      boundedSemialgebraicSubalgebra X hX ≤ A ∧ A ≤ semialgebraicSubalgebra X hX :=
  ⟨fun h ↦ ⟨h.bounded_le, h.le_semialgebraic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsIntermediateSemialgebraicAlgebra

/-- `boundedSemialgebraicSubalgebra X hX` is an intermediate semialgebraic algebra. -/
instance instBoundedSemialgebraicSubalgebra (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    IsIntermediateSemialgebraicAlgebra hX (boundedSemialgebraicSubalgebra X hX) where
  bounded_le := le_rfl; le_semialgebraic := boundedSemialgebraicSubalgebra_le X hX

/-- `semialgebraicSubalgebra X hX` is an intermediate semialgebraic algebra. -/
instance instSemialgebraicSubalgebra (X : Set (σ → ℝ)) (hX : IsSemialgebraic X) :
    IsIntermediateSemialgebraicAlgebra hX (semialgebraicSubalgebra X hX) where
  bounded_le := boundedSemialgebraicSubalgebra_le X hX; le_semialgebraic := le_rfl

/-- Canonical $\mathbb{R}$-algebra inclusion `boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] A`. -/
noncomputable def boundedInclusion {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [hA : IsIntermediateSemialgebraicAlgebra hX A] :
    boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] A := Subalgebra.inclusion hA.bounded_le

/-- Definitional unfolding of
`Semialgebraic.IsIntermediateSemialgebraicAlgebra.boundedInclusion`. -/
lemma boundedInclusion_def {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [hA : IsIntermediateSemialgebraicAlgebra hX A] :
    boundedInclusion A = Subalgebra.inclusion hA.bounded_le := rfl

/-- Coercion of `boundedInclusion A f` to `C(↥X, ℝ)`. -/
@[simp, grind =]
theorem coe_boundedInclusion {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [IsIntermediateSemialgebraicAlgebra hX A]
    (f : boundedSemialgebraicSubalgebra X hX) :
    ((boundedInclusion A f : A) : C(↥X, ℝ)) = (f : C(↥X, ℝ)) := rfl

/-- Canonical $\mathbb{R}$-algebra inclusion `A →ₐ[ℝ] semialgebraicSubalgebra X hX`. -/
noncomputable def semialgebraicInclusion {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [hA : IsIntermediateSemialgebraicAlgebra hX A] :
    A →ₐ[ℝ] semialgebraicSubalgebra X hX := Subalgebra.inclusion hA.le_semialgebraic

/-- Definitional unfolding of
`Semialgebraic.IsIntermediateSemialgebraicAlgebra.semialgebraicInclusion`. -/
lemma semialgebraicInclusion_def {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [hA : IsIntermediateSemialgebraicAlgebra hX A] :
    semialgebraicInclusion A = Subalgebra.inclusion hA.le_semialgebraic := rfl

/-- Coercion of `semialgebraicInclusion A f` to `C(↥X, ℝ)`. -/
@[simp, grind =]
theorem coe_semialgebraicInclusion {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}
    (A : Subalgebra ℝ C(↥X, ℝ)) [IsIntermediateSemialgebraicAlgebra hX A] (f : A) :
    ((semialgebraicInclusion A f : semialgebraicSubalgebra X hX) : C(↥X, ℝ)) =
      (f : C(↥X, ℝ)) := rfl

end IsIntermediateSemialgebraicAlgebra

end Algebras

/-! ### 3. Absolute convexity, lattice order, prime chains, and Gelfand property -/

section LatticeAndGelfand

variable {σ : Type*} {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}

/-- Closure of `semialgebraicSubalgebra X hX` under reciprocals of nowhere-vanishing functions. -/
theorem inv_mem_semialgebraicSubalgebra {f : C(↥X, ℝ)} (hf : f ∈ semialgebraicSubalgebra X hX)
    (hne : ∀ x : ↥X, f x ≠ 0) :
    (⟨fun x ↦ (f x)⁻¹, f.continuous.inv₀ hne⟩ : C(↥X, ℝ)) ∈ semialgebraicSubalgebra X hX := by
  obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp hf
  exact continuousMap_mem_semialgebraicSubalgebra (hF.inv fun x hx ↦ hFeq x hx ▸ hne ⟨x, hx⟩)
    fun x hx ↦ by simp [hFeq x hx]

namespace IsIntermediateSemialgebraicAlgebra

section LatticeStructure

variable {A : Subalgebra ℝ C(↥X, ℝ)}

/-- **Absolute convexity of intermediate semialgebraic algebras**: if `f ∈ 𝒮(X)`, `g ∈ A`, and
`|f x| ≤ |g x|` for all `x ∈ X`, then `f ∈ A`. -/
theorem mem_of_forall_abs_le {hX : IsSemialgebraic X} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {f g : C(↥X, ℝ)} (hf : f ∈ semialgebraicSubalgebra X hX) (hg : g ∈ A)
    (hfg : ∀ x : ↥X, |f x| ≤ |g x|) : f ∈ A := by
  have hd_mem := inv_one_add_sq_mem_boundedSemialgebraicSubalgebra (hA.le_semialgebraic hg)
  let d : C(↥X, ℝ) := ⟨fun x ↦ (1 + g x ^ 2)⁻¹,
    (continuous_const.add (g.continuous.pow 2)).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + g x ^ 2).ne'⟩
  have hhA : f * d ∈ A := hA.bounded_le <| mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
    ⟨(semialgebraicSubalgebra X hX).mul_mem hf hd_mem.1, 1, fun x ↦ by
      have hpos : (0 : ℝ) < 1 + g x ^ 2 := by positivity
      change |f x * (1 + g x ^ 2)⁻¹| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos hpos, ← div_eq_mul_inv, div_le_one hpos]
      exact (hfg x).trans (by nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)])⟩
  have heq : f = (f * d) * ((1 : C(↥X, ℝ)) + g ^ 2) := by
    ext x; simp [d, mul_assoc, inv_mul_cancel₀ (by positivity : (1 : ℝ) + g x ^ 2 ≠ 0)]
  exact heq ▸ A.mul_mem hhA (A.add_mem A.one_mem (A.pow_mem hg 2))

/-- Order-theoretic form of absolute convexity: if `f ∈ 𝒮(X)`, `g ∈ A`, and `|f| ≤ |g|`, then
`f ∈ A`. -/
theorem mem_of_abs_le {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A]
    {f g : C(↥X, ℝ)} (hf : f ∈ semialgebraicSubalgebra X hX)
    (hg : g ∈ A) (hfg : |f| ≤ |g|) : f ∈ A :=
  mem_of_forall_abs_le hf hg fun x ↦ by simpa using hfg x

/-- Every intermediate semialgebraic algebra is closed under pointwise absolute value. -/
theorem abs_mem {hX : IsSemialgebraic X} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {f : C(↥X, ℝ)} (hf : f ∈ A) : |f| ∈ A := by
  obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp (hA.le_semialgebraic hf)
  exact mem_of_forall_abs_le
    (continuousMap_mem_semialgebraicSubalgebra hF.abs fun x hx ↦ by simp [hFeq x hx])
    hf fun x ↦ by simp

/-- Every intermediate semialgebraic algebra is closed under pointwise binary suprema. -/
theorem sup_mem {hX : IsSemialgebraic X} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {f g : C(↥X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A := by
  obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp (hA.le_semialgebraic hf)
  obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp (hA.le_semialgebraic hg)
  refine mem_of_forall_abs_le (continuousMap_mem_semialgebraicSubalgebra (hF.sup hG)
    fun x hx ↦ by simp [hFeq x hx, hGeq x hx]) (A.add_mem (abs_mem hf) (abs_mem hg)) fun x ↦ ?_
  have hnn : 0 ≤ |f x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [ContinuousMap.sup_apply, ContinuousMap.add_apply, ContinuousMap.abs_apply,
    abs_of_nonneg hnn, abs_le]
  exact ⟨le_sup_of_le_left (by linarith [neg_abs_le (f x), abs_nonneg (g x)]),
    sup_le (by linarith [le_abs_self (f x), abs_nonneg (g x)])
      (by linarith [le_abs_self (g x), abs_nonneg (f x)])⟩

/-- Every intermediate semialgebraic algebra is closed under pointwise binary infima. -/
theorem inf_mem {hX : IsSemialgebraic X} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {f g : C(↥X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A := by
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by rw [neg_sup, neg_neg, neg_neg]
  exact heq ▸ A.neg_mem (sup_mem (A.neg_mem hf) (A.neg_mem hg))

/-- Every intermediate semialgebraic algebra is closed under pointwise square roots of nonnegative
functions. -/
theorem sqrt_mem {hX : IsSemialgebraic X} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {f : C(↥X, ℝ)} (hf : f ∈ A) (hnonneg : ∀ x : ↥X, 0 ≤ f x) :
    (⟨fun x ↦ Real.sqrt (f x), f.continuous.sqrt⟩ : C(↥X, ℝ)) ∈ A := by
  obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp (hA.le_semialgebraic hf)
  have hsqrt : (⟨fun x ↦ Real.sqrt (f x), f.continuous.sqrt⟩ : C(↥X, ℝ)) ∈
      semialgebraicSubalgebra X hX :=
    continuousMap_mem_semialgebraicSubalgebra (hF.sqrt fun x hx ↦ hFeq x hx ▸ hnonneg ⟨x, hx⟩)
      fun x hx ↦ by simp [hFeq x hx]
  refine mem_of_forall_abs_le hsqrt (A.add_mem A.one_mem (abs_mem hf)) fun x ↦ ?_
  have h1nn : 0 ≤ 1 + |f x| := by positivity
  simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.one_apply,
    ContinuousMap.abs_apply, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h1nn]
  exact Real.sqrt_le_iff.mpr ⟨h1nn, by nlinarith [abs_nonneg (f x), hnonneg x, le_abs_self (f x)]⟩

/-- Canonical distributive lattice structure on any intermediate semialgebraic algebra `A`. -/
instance instDistribLattice {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A] :
    DistribLattice A where
  sup f g := ⟨f.1 ⊔ g.1, sup_mem f.2 g.2⟩
  inf f g := ⟨f.1 ⊓ g.1, inf_mem f.2 g.2⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 x := sup_le (h1 x) (h2 x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 x := le_inf (h1 x) (h2 x)
  le_sup_inf f g h x := le_sup_inf (x := f.1 x) (y := g.1 x) (z := h.1 x)

/-- Canonical `IsOrderedAddMonoid` structure on any subalgebra `A ≤ C(↥X, ℝ)`. -/
instance instIsOrderedAddMonoid :
    IsOrderedAddMonoid A where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c.1 x)

/-- Coercion of a binary supremum in `A` to `C(↥X, ℝ)`. -/
@[simp, norm_cast]
theorem coe_sup {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A] (f g : A) :
    ((f ⊔ g : A) : C(↥X, ℝ)) = (f : C(↥X, ℝ)) ⊔ (g : C(↥X, ℝ)) := rfl

/-- Coercion of a binary infimum in `A` to `C(↥X, ℝ)`. -/
@[simp, norm_cast]
theorem coe_inf {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A] (f g : A) :
    ((f ⊓ g : A) : C(↥X, ℝ)) = (f : C(↥X, ℝ)) ⊓ (g : C(↥X, ℝ)) := rfl

/-- Coercion of an absolute value in `A` to `C(↥X, ℝ)`. -/
@[simp]
theorem abs_coe_eq_coe_abs {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A]
    (f : A) : ((|f| : A) : C(↥X, ℝ)) = |(f : C(↥X, ℝ))| := rfl

end LatticeStructure

end IsIntermediateSemialgebraicAlgebra

/-- Factorization in `𝒮*(X)` (`[fg3, 3.1.2]`): if `f, g ∈ 𝒮*(X)` satisfy
`∀ x, |f x| ≤ |g x|`, then `∃ u ∈ 𝒮*(X), f * f = u * g`. -/
theorem exists_mul_eq_sq_of_forall_abs_le {f g : boundedSemialgebraicSubalgebra X hX}
    (hfg : ∀ x : ↥X, |f.1 x| ≤ |g.1 x|) :
    ∃ u : boundedSemialgebraicSubalgebra X hX, f * f = u * g := by
  classical
  let uFun : ↥X → ℝ := fun x ↦ if g.1 x = 0 then 0 else f.1 x ^ 2 / g.1 x
  have hu_bound : ∀ x : ↥X, |uFun x| ≤ |g.1 x| := fun x ↦ by
    dsimp only [uFun]; split_ifs with hgx
    · simp [hgx]
    · rw [abs_div, abs_pow, div_le_iff₀ (abs_pos.mpr hgx), ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfg x) 2
  have hu_cont : Continuous uFun := continuous_iff_continuousAt.2 fun x₀ ↦ by
    by_cases hgx₀ : g.1 x₀ = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      have hgtend : Tendsto (fun x ↦ |g.1 x|) (𝓝 x₀) (𝓝 0) := by
        simpa [hgx₀] using (g.1.continuous.abs.continuousAt (x := x₀)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp hgtend ε hε] with x hx
      rw [Real.dist_eq, show uFun x₀ = 0 by simp [uFun, hgx₀], sub_zero]
      exact (hu_bound x).trans_lt (by simpa [Real.dist_eq, abs_abs] using hx)
    · refine ((f.1.continuous.pow 2).continuousAt.div g.1.continuous.continuousAt hgx₀).congr ?_
      have hopen : IsOpen {x : ↥X | g.1 x ≠ 0} := isOpen_ne.preimage g.1.continuous
      filter_upwards [hopen.mem_nhds hgx₀] with x hx
      simp [uFun, hx]
  let uC : C(↥X, ℝ) := ⟨uFun, hu_cont⟩
  have hu_semi : uC ∈ semialgebraicSubalgebra X hX := by
    obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp f.2.1
    obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp g.2.1
    refine continuousMap_mem_semialgebraicSubalgebra ((hF.mul hF).div₀ hG) fun x hx ↦ ?_
    rw [Pi.mul_apply, Pi.mul_apply, hFeq x hx, hGeq x hx]; simp [uC, uFun, sq]
  obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
  refine ⟨⟨uC, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
    ⟨hu_semi, C, fun x ↦ (hu_bound x).trans (hC x)⟩⟩,
    Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  change f.1 x * f.1 x = uFun x * g.1 x; dsimp only [uFun]
  split_ifs with hgx
  · have hfx : f.1 x = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hgx] using hfg x) (abs_nonneg _))
    simp [hfx]
  · rw [sq, div_mul_cancel₀ _ hgx]

private theorem isAbsolutelyConvex_of_isRadical_bounded
    {I : Ideal (boundedSemialgebraicSubalgebra X hX)} (hI : I.IsRadical) :
    I.IsAbsolutelyConvex := fun f g hfg hgI ↦ by
  obtain ⟨u, hu⟩ := exists_mul_eq_sq_of_forall_abs_le (f := f) (g := g)
    fun x ↦ by simpa [IsIntermediateSemialgebraicAlgebra.abs_coe_eq_coe_abs] using hfg x
  exact hI ⟨2, by rw [sq, hu]; exact I.mul_mem_left u hgI⟩

namespace IsIntermediateSemialgebraicAlgebra

variable {A : Subalgebra ℝ C(↥X, ℝ)}

/-- Every radical ideal of an intermediate semialgebraic algebra `A` is absolutely convex. -/
theorem isAbsolutelyConvex_of_isRadical {hX : IsSemialgebraic X}
    [hA : IsIntermediateSemialgebraicAlgebra hX A] {I : Ideal A} (hI : I.IsRadical) :
    I.IsAbsolutelyConvex := by
  intro f g hfg hgI
  have hfg_pt : ∀ x : ↥X, |f.1 x| ≤ |g.1 x| := fun x ↦ by simpa [abs_coe_eq_coe_abs] using hfg x
  have hd_mem := inv_one_add_sq_mem_boundedSemialgebraicSubalgebra (hA.le_semialgebraic g.2)
  let dC : C(↥X, ℝ) := ⟨fun x ↦ (1 + g.1 x ^ 2)⁻¹,
    (continuous_const.add (g.1.continuous.pow 2)).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + g.1 x ^ 2).ne'⟩
  let dA : A := boundedInclusion A ⟨dC, hd_mem⟩
  have hgd_mem : g.1 * dC ∈ boundedSemialgebraicSubalgebra X hX := by
    convert mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra (hA.le_semialgebraic g.2) using 1
    ext x; simp [dC, div_eq_mul_inv]
  have hfd_mem : f.1 * dC ∈ boundedSemialgebraicSubalgebra X hX := by
    refine mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
      ⟨(semialgebraicSubalgebra X hX).mul_mem (hA.le_semialgebraic f.2) hd_mem.1, 1, fun x ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 + g.1 x ^ 2 := by positivity
    change |f.1 x * (1 + g.1 x ^ 2)⁻¹| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hpos, ← div_eq_mul_inv, div_le_one hpos]
    exact (hfg_pt x).trans (by nlinarith [sq_nonneg (|g.1 x| - 1), sq_abs (g.1 x)])
  let f' : boundedSemialgebraicSubalgebra X hX := ⟨f.1 * dC, hfd_mem⟩
  let g' : boundedSemialgebraicSubalgebra X hX := ⟨g.1 * dC, hgd_mem⟩
  let J : Ideal (boundedSemialgebraicSubalgebra X hX) := I.comap (boundedInclusion A).toRingHom
  have hJ_rad : J.IsRadical := fun x ⟨n, hn⟩ ↦ hI ⟨n, by
    change (boundedInclusion A x) ^ n ∈ I; rwa [← map_pow]⟩
  have hJ_conv := isAbsolutelyConvex_of_isRadical_bounded hJ_rad
  have hg'J : g' ∈ J := by
    change boundedInclusion A g' ∈ I
    have heq : boundedInclusion A g' = g * dA := Subtype.ext rfl
    exact heq ▸ I.mul_mem_right dA hgI
  have hf'J : f' ∈ J := hJ_conv (fun x ↦ by
    change |f.1 x * dC x| ≤ |g.1 x * dC x|
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hfg_pt x) (abs_nonneg _)) hg'J
  have hfdI : f * dA ∈ I := (Subtype.ext rfl : boundedInclusion A f' = f * dA) ▸ hf'J
  have hrec : f = (f * dA) * (1 + g ^ 2) := by
    ext x; simp [dA, dC, mul_assoc, inv_mul_cancel₀ (by positivity : (1 : ℝ) + g.1 x ^ 2 ≠ 0)]
  exact hrec ▸ I.mul_mem_right (1 + g ^ 2) hfdI

/-- Every prime ideal of an intermediate semialgebraic algebra `A` is absolutely convex. -/
theorem isAbsolutelyConvex_of_isPrime {hX : IsSemialgebraic X}
    [IsIntermediateSemialgebraicAlgebra hX A] {P : Ideal A} (hP : P.IsPrime) :
    P.IsAbsolutelyConvex := isAbsolutelyConvex_of_isRadical hP.isRadical

/-- Prime ideals containing a prime ideal `P` of an intermediate semialgebraic algebra `A` form a
chain under inclusion (`[fg3, 3.1.4]`). -/
theorem prime_chain_of_le {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A]
    {P Q₁ Q₂ : Ideal A} (hP : P.IsPrime) (hQ₁ : Q₁.IsPrime)
    (hQ₂ : Q₂.IsPrime) (h₁ : P ≤ Q₁) (h₂ : P ≤ Q₂) : Q₁ ≤ Q₂ ∨ Q₂ ≤ Q₁ := by
  by_contra h; rw [not_or] at h; obtain ⟨h12, h21⟩ := h
  rw [IsConcreteLE.not_le_iff_exists] at h12 h21
  obtain ⟨a, ha₁, ha₂⟩ := h12; obtain ⟨b, hb₂, hb₁⟩ := h21
  have hc₁ : |a| ∈ Q₁ := (isAbsolutelyConvex_of_isPrime hQ₁).abs_mem ha₁
  have hc₂ : |b| ∈ Q₂ := (isAbsolutelyConvex_of_isPrime hQ₂).abs_mem hb₂
  let posPart : A := (|a| - |b|) ⊔ 0; let negPart : A := (|b| - |a|) ⊔ 0
  have hmul : posPart * negPart ∈ P := by
    have h0 : posPart * negPart = 0 := by
      ext x; change max (|a.1 x| - |b.1 x|) 0 * max (|b.1 x| - |a.1 x|) 0 = 0
      rcases le_total |a.1 x| |b.1 x| with hle | hle
      · rw [max_eq_right (sub_nonpos.2 hle), zero_mul]
      · rw [max_eq_right (sub_nonpos.2 hle), mul_zero]
    exact h0 ▸ P.zero_mem
  rcases hP.mem_or_mem hmul with hpos | hneg
  · exact ha₂ ((isAbsolutelyConvex_of_isPrime hQ₂).abs_mem_iff.mp <|
      (isAbsolutelyConvex_of_isPrime hQ₂).of_le_of_nonneg (abs_nonneg a) (fun x ↦ by
        change |a.1 x| ≤ |b.1 x| + max (|a.1 x| - |b.1 x|) 0
        linarith [le_max_left (|a.1 x| - |b.1 x|) 0]) (Q₂.add_mem hc₂ (h₂ hpos)))
  · exact hb₁ ((isAbsolutelyConvex_of_isPrime hQ₁).abs_mem_iff.mp <|
      (isAbsolutelyConvex_of_isPrime hQ₁).of_le_of_nonneg (abs_nonneg b) (fun x ↦ by
        change |b.1 x| ≤ |a.1 x| + max (|b.1 x| - |a.1 x|) 0
        linarith [le_max_left (|b.1 x| - |a.1 x|) 0]) (Q₁.add_mem hc₁ (h₁ hneg)))

/-- Every intermediate semialgebraic algebra `A` is a Gelfand ring. -/
instance instIsGelfandRing {hX : IsSemialgebraic X} [IsIntermediateSemialgebraicAlgebra hX A] :
    Ring.IsGelfandRing A where
  unique_maximal_of_isPrime _ M₁ M₂ hP hM₁ hM₂ h₁ h₂ := by
    rcases prime_chain_of_le hP hM₁.isPrime hM₂.isPrime h₁ h₂ with hle | hle
    · exact hM₁.eq_of_le hM₂.ne_top hle
    · exact (hM₂.eq_of_le hM₁.ne_top hle).symm

/-- The maximal spectrum `MaximalSpectrum A` of any intermediate semialgebraic algebra `A` is
Hausdorff (`T2Space`). -/
instance instT2SpaceMaximalSpectrum {hX : IsSemialgebraic X}
    [IsIntermediateSemialgebraicAlgebra hX A] : T2Space (MaximalSpectrum A) :=
  MaximalSpectrum.t2Space_of_isGelfandRing A

end IsIntermediateSemialgebraicAlgebra

end LatticeAndGelfand

/-! ### 4. Archimedean residue field, unit ball homeomorphism, compactness, and fixed ideals -/

section ResidueField

variable {σ : Type*} {X : Set (σ → ℝ)} {hX : IsSemialgebraic X}

private theorem isUnit_of_pos_le {f : boundedSemialgebraicSubalgebra X hX} {δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ x : ↥X, δ ≤ f.1 x) : IsUnit f := by
  have hne : ∀ x : ↥X, f.1 x ≠ 0 := fun x ↦ (hδ.trans_le (hge x)).ne'
  let invC : C(↥X, ℝ) := ⟨fun x ↦ (f.1 x)⁻¹, f.1.continuous.inv₀ hne⟩
  refine isUnit_iff_exists_inv.mpr ⟨⟨invC, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
    ⟨inv_mem_semialgebraicSubalgebra f.2.1 hne, δ⁻¹, fun x ↦ by
      rw [show invC x = (f.1 x)⁻¹ from rfl, abs_of_pos (inv_pos.mpr (hδ.trans_le (hge x)))]
      exact inv_anti₀ hδ (hge x)⟩⟩,
    Subtype.ext (ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hne x))⟩

/-- Every maximal ideal of `boundedSemialgebraicSubalgebra X hX` is archimedean: the canonical
map `ℝ → boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal` is surjective. -/
theorem surjective_algebraMap_quotient_boundedSemialgebraicSubalgebra
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    Function.Surjective (algebraMap ℝ (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal)) := by
  have hm_prime : m.asIdeal.IsPrime := m.isMaximal.isPrime
  have hm_conv := IsIntermediateSemialgebraicAlgebra.isAbsolutelyConvex_of_isPrime hm_prime
  intro q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  let B := boundedSemialgebraicSubalgebra X hX
  let L : Set ℝ := {r : ℝ | (algebraMap ℝ B r - f) ⊔ 0 ∈ m.asIdeal}
  obtain ⟨M₀, hM₀⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
  have hL_ne : L.Nonempty := ⟨-M₀, by
    have hz : (algebraMap ℝ B (-M₀) - f) ⊔ 0 = 0 := by
      ext x; exact max_eq_right (by change -M₀ - f.1 x ≤ 0; linarith [neg_abs_le (f.1 x), hM₀ x])
    change (algebraMap ℝ B (-M₀) - f) ⊔ 0 ∈ m.asIdeal
    rw [hz]; exact m.asIdeal.zero_mem⟩
  have hL_bdd : BddAbove L := ⟨M₀ + 1, fun r hr ↦ by_contra fun hgt ↦ by
    push Not at hgt
    exact m.isMaximal.ne_top (m.asIdeal.eq_top_of_isUnit_mem hr <|
      isUnit_of_pos_le zero_lt_one fun x ↦ le_max_of_le_left
        (by change 1 ≤ r - f.1 x; linarith [le_abs_self (f.1 x), hM₀ x]))⟩
  let r₀ : ℝ := sSup L
  let g : B := |f - algebraMap ℝ B r₀|
  have hg_mem : g ∈ m.asIdeal := by
    by_contra hg_not
    have htop : m.asIdeal ⊔ Ideal.span {g} = ⊤ := by
      by_contra hne
      have heq := (m.isMaximal.eq_of_le hne le_sup_left).symm
      exact hg_not (heq ▸ le_sup_right (a := m.asIdeal) (Ideal.subset_span rfl))
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc
    obtain ⟨M₁, hM₁⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp a.2).2
    let M : ℝ := max M₁ 1
    let ε : ℝ := 1 / (2 * M)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₁ 1)
    have hε : 0 < ε := by positivity
    obtain ⟨r₁, hr₁L, hr₁_gt⟩ := exists_lt_of_lt_csSup hL_ne (sub_lt_self r₀ hε)
    let u₁ : B := (algebraMap ℝ B (r₀ - ε) - f) ⊔ 0
    have hu₁_mem : u₁ ∈ m.asIdeal := hm_conv.of_le_of_nonneg (fun _ ↦ le_max_right _ _)
      (fun x ↦ max_le_max (by change (r₀ - ε) - f.1 x ≤ r₁ - f.1 x; linarith) le_rfl) hr₁L
    have hr₂_not : r₀ + ε ∉ L := fun hr ↦ absurd (le_csSup hL_bdd hr) (by linarith)
    let h : B := (algebraMap ℝ B (r₀ + ε) - f) ⊔ 0
    let u₂ : B := (f - algebraMap ℝ B (r₀ + ε)) ⊔ 0
    have hu₂h : u₂ * h ∈ m.asIdeal := by
      have h0 : u₂ * h = 0 := by
        ext x; change max (f.1 x - (r₀ + ε)) 0 * max ((r₀ + ε) - f.1 x) 0 = 0
        rcases le_total (f.1 x) (r₀ + ε) with hle | hle
        · rw [max_eq_right (sub_nonpos.2 hle), zero_mul]
        · rw [max_eq_right (sub_nonpos.2 hle), mul_zero]
      exact h0 ▸ m.asIdeal.zero_mem
    have hu₂_mem : u₂ ∈ m.asIdeal := (hm_prime.mem_or_mem hu₂h).resolve_right hr₂_not
    have hsup_eq : (g - algebraMap ℝ B ε) ⊔ 0 = u₁ ⊔ u₂ := by
      ext x
      change max (|f.1 x - r₀| - ε) 0 = max (max ((r₀ - ε) - f.1 x) 0) (max (f.1 x - (r₀ + ε)) 0)
      rcases le_total (f.1 x) r₀ with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub,
          max_eq_right (by linarith : f.1 x - (r₀ + ε) ≤ 0), max_eq_left (le_max_right _ _),
          sub_right_comm]
      · rw [abs_of_nonneg (sub_nonneg.2 hle),
          max_eq_right (by linarith : (r₀ - ε) - f.1 x ≤ 0), max_eq_right (le_max_right _ _),
          sub_add_eq_sub_sub]
    have hge_mem : (g - algebraMap ℝ B ε) ⊔ 0 ∈ m.asIdeal :=
      hsup_eq ▸ hm_conv.sup_mem hu₁_mem hu₂_mem
    have hg_split : g = (g ⊓ algebraMap ℝ B ε) + ((g - algebraMap ℝ B ε) ⊔ 0) := by
      ext x; change |f.1 x - r₀| = min |f.1 x - r₀| ε + max (|f.1 x - r₀| - ε) 0
      rcases le_total |f.1 x - r₀| ε with hle | hle
      · rw [min_eq_left hle, max_eq_right (sub_nonpos.2 hle), add_zero]
      · rw [min_eq_right hle, max_eq_left (sub_nonneg.2 hle), add_sub_cancel]
    have hrem : 1 - (g ⊓ algebraMap ℝ B ε) * a ∈ m.asIdeal := by
      have heq : 1 - (g ⊓ algebraMap ℝ B ε) * a = b + ((g - algebraMap ℝ B ε) ⊔ 0) * a := by
        calc 1 - (g ⊓ algebraMap ℝ B ε) * a
            = (b + g * a) - (g ⊓ algebraMap ℝ B ε) * a := by rw [hbc]
          _ = b + ((g - algebraMap ℝ B ε) ⊔ 0) * a := by nth_rw 1 [hg_split]; ring
      rw [heq]; exact m.asIdeal.add_mem hb (m.asIdeal.mul_mem_right a hge_mem)
    have hunit : IsUnit (1 - (g ⊓ algebraMap ℝ B ε) * a) :=
      isUnit_of_pos_le (by norm_num : (0 : ℝ) < 1 / 2) fun x ↦ by
        change (1 / 2 : ℝ) ≤ 1 - min |f.1 x - r₀| ε * a.1 x
        have hprod : |min |f.1 x - r₀| ε * a.1 x| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (le_min (abs_nonneg _) hε.le)]
          calc min |f.1 x - r₀| ε * |a.1 x| ≤ ε * M :=
                mul_le_mul (min_le_right _ _) ((hM₁ x).trans (le_max_left _ _))
                  (abs_nonneg _) hε.le
            _ = 1 / 2 := by simp [ε]; field_simp
        linarith [(abs_le.1 hprod).2]
    exact m.isMaximal.ne_top (m.asIdeal.eq_top_of_isUnit_mem hrem hunit)
  refine ⟨r₀, ?_⟩
  change Ideal.Quotient.mk m.asIdeal (algebraMap ℝ B r₀) = Ideal.Quotient.mk m.asIdeal f
  rw [Ideal.Quotient.eq]
  exact m.asIdeal.neg_mem_iff.mp (by simpa using hm_conv.abs_mem_iff.mp hg_mem)

/-- Canonical $\mathbb{R}$-algebra isomorphism `(boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal)
≃ₐ[ℝ] ℝ` for any maximal ideal `m` of `𝒮*(X)`. -/
noncomputable def boundedResidueEquivReal
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ :=
  have : Nontrivial (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr m.isMaximal.ne_top
  (AlgEquiv.ofBijective (Algebra.ofId ℝ (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal))
    ⟨(algebraMap ℝ _).injective,
      surjective_algebraMap_quotient_boundedSemialgebraicSubalgebra m⟩).symm

/-- Definitional unfolding of `TauCeti.boundedResidueEquivReal`. -/
lemma boundedResidueEquivReal_def
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    boundedResidueEquivReal m =
      have : Nontrivial (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr m.isMaximal.ne_top
      (AlgEquiv.ofBijective (Algebra.ofId ℝ (boundedSemialgebraicSubalgebra X hX ⧸ m.asIdeal))
        ⟨(algebraMap ℝ _).injective,
          surjective_algebraMap_quotient_boundedSemialgebraicSubalgebra m⟩).symm :=
  rfl

/-- `boundedResidueEquivReal m` sends scalar elements `algebraMap ℝ _ r` to `r`. -/
theorem boundedResidueEquivReal_algebraMap
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) (r : ℝ) :
    boundedResidueEquivReal m (algebraMap ℝ _ r) = r :=
  AlgEquiv.commutes (boundedResidueEquivReal m) r

/-- The $\mathbb{R}$-algebra character `boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] ℝ` associated
to a maximal ideal `m` of `𝒮*(X)`. -/
noncomputable def boundedResidueEval
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] ℝ :=
  (boundedResidueEquivReal m).toAlgHom.comp (Ideal.Quotient.mkₐ ℝ m.asIdeal)

/-- Definitional unfolding of `TauCeti.boundedResidueEval`. -/
lemma boundedResidueEval_def (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    boundedResidueEval m =
      (boundedResidueEquivReal m).toAlgHom.comp (Ideal.Quotient.mkₐ ℝ m.asIdeal) :=
  rfl

/-- Scalar preservation for `TauCeti.boundedResidueEval`. -/
theorem boundedResidueEval_algebraMap
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) (r : ℝ) :
    boundedResidueEval m (algebraMap ℝ _ r) = r :=
  AlgHom.commutes (boundedResidueEval m) r

/-- Membership in `m.asIdeal` is equivalent to vanishing under `boundedResidueEval m`. -/
@[simp, grind =]
theorem mem_asIdeal_iff_boundedResidueEval_eq_zero
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))
    {f : boundedSemialgebraicSubalgebra X hX} :
    f ∈ m.asIdeal ↔ boundedResidueEval m f = 0 := by
  change f ∈ m.asIdeal ↔ (boundedResidueEquivReal m) (Ideal.Quotient.mk m.asIdeal f) = 0
  rw [map_eq_zero_iff _ (boundedResidueEquivReal m).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- The ring kernel of `boundedResidueEval m` equals `m.asIdeal`. -/
theorem ker_boundedResidueEval (m : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) :
    RingHom.ker (boundedResidueEval m).toRingHom = m.asIdeal := by
  ext f; exact (mem_asIdeal_iff_boundedResidueEval_eq_zero m).symm

end ResidueField

section UnitBallAndCompactness

private lemma mem_unitBall_iff_sum_sq_lt {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) ↔
      ∑ i : Fin n, x i ^ 2 < 1 := by
  rw [mem_preimage, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simpa using (Real.sqrt_lt' zero_lt_one (x := ∑ i : Fin n, x i ^ 2)).trans (by norm_num)

/-- Semialgebraicity of the open Euclidean unit ball in `Fin n → ℝ`. -/
theorem isSemialgebraic_unitBall (n : ℕ) :
    IsSemialgebraic
      (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) :=
  isSemialgebraic_preimage_toLp_ball 0 1

/-- Semialgebraic homeomorphism between the open Euclidean unit ball in `Fin n → ℝ` and
`Fin n → ℝ`, given by `x ↦ x / √(1 - ‖x‖₂²)` with inverse `y ↦ y / √(1 + ‖y‖₂²)`. -/
noncomputable def unitBallHomeomorph (n : ℕ) :
    (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) ≃ₜ
      (Fin n → ℝ) where
  toFun x i := x.1 i / Real.sqrt (1 - ∑ j : Fin n, x.1 j ^ 2)
  invFun y :=
    ⟨fun i ↦ y i / Real.sqrt (1 + ∑ j : Fin n, y j ^ 2), by
      rw [mem_unitBall_iff_sum_sq_lt]
      let s : ℝ := ∑ j : Fin n, y j ^ 2
      have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum : ∑ i : Fin n, (y i / Real.sqrt (1 + s)) ^ 2 = s / (1 + s) := by
        simp only [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + s), ← Finset.sum_div, s]
      rw [hsum, div_lt_one (by linarith)]; linarith⟩
  left_inv x := by
    ext i; dsimp only
    let s : ℝ := ∑ j : Fin n, x.1 j ^ 2
    have h1s : 0 < 1 - s := sub_pos.2 (mem_unitBall_iff_sum_sq_lt.1 x.2)
    have hsum : ∑ j : Fin n, (x.1 j / Real.sqrt (1 - s)) ^ 2 = s / (1 - s) := by
      simp only [div_pow, Real.sq_sqrt h1s.le, ← Finset.sum_div, s]
    have h1add : 1 + s / (1 - s) = (1 - s)⁻¹ := by field_simp [h1s.ne']; ring
    change (x.1 i / Real.sqrt (1 - s)) /
        Real.sqrt (1 + ∑ j : Fin n, (x.1 j / Real.sqrt (1 - s)) ^ 2) = x.1 i
    rw [hsum, h1add, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1s).ne']
  right_inv y := by
    ext i; dsimp only
    let s : ℝ := ∑ j : Fin n, y j ^ 2
    have h1s : 0 < 1 + s := by
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j)); linarith
    have hsum : ∑ j : Fin n, (y j / Real.sqrt (1 + s)) ^ 2 = s / (1 + s) := by
      simp only [div_pow, Real.sq_sqrt h1s.le, ← Finset.sum_div, s]
    have h1sub : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp [h1s.ne']; ring
    change (y i / Real.sqrt (1 + s)) /
        Real.sqrt (1 - ∑ j : Fin n, (y j / Real.sqrt (1 + s)) ^ 2) = y i
    rw [hsum, h1sub, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1s).ne']
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    have hc : Continuous fun x : ↥(WithLp.toLp 2 ⁻¹' Metric.ball
        (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        eval x.1 (∑ j : Fin n, MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ) :=
      (MvPolynomial.continuous_eval _).comp continuous_subtype_val
    have hsum : Continuous fun x : ↥(WithLp.toLp 2 ⁻¹' Metric.ball
        (0 : EuclideanSpace ℝ (Fin n)) 1) ↦ ∑ j : Fin n, x.1 j ^ 2 := by
      simpa [map_sum, map_pow, eval_X] using hc
    exact ((continuous_apply i).comp continuous_subtype_val).div
      ((continuous_const.sub hsum).sqrt) fun x ↦
        (Real.sqrt_pos.mpr (sub_pos.2 (mem_unitBall_iff_sum_sq_lt.1 x.2))).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hc : Continuous fun y : Fin n → ℝ ↦
        eval y (∑ j : Fin n, MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ) :=
      MvPolynomial.continuous_eval _
    have hsum : Continuous fun y : Fin n → ℝ ↦ ∑ j : Fin n, y j ^ 2 := by
      simpa [map_sum, map_pow, eval_X] using hc
    exact (continuous_apply i).div ((continuous_const.add hsum).sqrt) fun y ↦
      (Real.sqrt_pos.mpr (by
        have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j)); linarith)).ne'

/-- Evaluation of `TauCeti.unitBallHomeomorph`. -/
@[simp, grind =]
theorem unitBallHomeomorph_apply (n : ℕ)
    (x : (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)))
    (i : Fin n) :
    unitBallHomeomorph n x i = x.1 i / Real.sqrt (1 - ∑ j : Fin n, x.1 j ^ 2) := rfl

/-- Evaluation of the inverse of `TauCeti.unitBallHomeomorph`. -/
@[simp, grind =]
theorem unitBallHomeomorph_symm_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    ((unitBallHomeomorph n).symm y).1 i = y i / Real.sqrt (1 + ∑ j : Fin n, y j ^ 2) := rfl

/-- Semialgebraicity of the forward map of `unitBallHomeomorph n` on the unit ball. -/
theorem isSemialgebraicOn_unitBallHomeomorph (n : ℕ) :
    IsSemialgebraicOn (fun x i ↦ x i / Real.sqrt (1 - ∑ j : Fin n, x j ^ 2))
      (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) := by
  let B : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' Metric.ball 0 1
  have hB : IsSemialgebraic B := isSemialgebraic_unitBall n
  have hden : IsSemialgebraicOn (fun x (_ : Unit) ↦ 1 - ∑ j : Fin n, x j ^ 2) B :=
    (isSemialgebraicOn_eval
        (fun _ : Unit ↦ (1 - ∑ j : Fin n, MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ))
        hB).congr fun x _ ↦ funext fun _ ↦ by simp
  have hsqrt : IsSemialgebraicOn (fun x (_ : Unit) ↦ Real.sqrt (1 - ∑ j : Fin n, x j ^ 2)) B :=
    hden.sqrt fun x hx ↦ sub_nonneg.2 (mem_unitBall_iff_sum_sq_lt.1 hx).le
  refine IsSemialgebraicOn.pi hB fun i ↦ ?_
  have hnum : IsSemialgebraicOn (fun (x : Fin n → ℝ) (_ : Unit) ↦ x i) B :=
    (isSemialgebraicOn_eval
      (fun _ : Unit ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) hB).congr
    fun _ _ ↦ funext fun _ ↦ by simp
  refine (hnum.div₀ hsqrt).congr fun x hx ↦ funext fun _ ↦ ?_
  have hpos : Real.sqrt (1 - ∑ j : Fin n, x j ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.2 (mem_unitBall_iff_sum_sq_lt.1 hx))).ne'
  simp [hpos]

/-- Global semialgebraicity of the inverse map of `unitBallHomeomorph n`. -/
theorem isSemialgebraicMap_unitBallHomeomorph_symm (n : ℕ) :
    IsSemialgebraicMap (fun y : Fin n → ℝ ↦ ((unitBallHomeomorph n).symm y : Fin n → ℝ)) := by
  rw [← isSemialgebraicOn_univ]
  have hden : IsSemialgebraicOn
      (fun (y : Fin n → ℝ) (_ : Unit) ↦ 1 + ∑ j : Fin n, y j ^ 2) Set.univ :=
    (isSemialgebraicOn_eval
        (fun _ : Unit ↦ (1 + ∑ j : Fin n, MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ))
        isSemialgebraic_univ).congr fun y _ ↦ funext fun _ ↦ by simp
  have hsqrt : IsSemialgebraicOn
      (fun (y : Fin n → ℝ) (_ : Unit) ↦ Real.sqrt (1 + ∑ j : Fin n, y j ^ 2)) Set.univ :=
    hden.sqrt fun y _ ↦ by
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j)); linarith
  refine IsSemialgebraicOn.pi isSemialgebraic_univ fun i ↦ ?_
  have hnum : IsSemialgebraicOn (fun (y : Fin n → ℝ) (_ : Unit) ↦ y i) Set.univ :=
    (isSemialgebraicOn_eval
      (fun _ : Unit ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) isSemialgebraic_univ).congr
    fun _ _ ↦ funext fun _ ↦ by simp
  refine (hnum.div₀ hsqrt).congr fun y _ ↦ funext fun _ ↦ ?_
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (y j))
  have hpos : Real.sqrt (1 + ∑ j : Fin n, y j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp [hpos]

/-- Image of `X ⊆ Fin n → ℝ` inside the open unit ball under `(unitBallHomeomorph n).symm`. -/
noncomputable def unitBallImage (n : ℕ) (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun y : Fin n → ℝ ↦ ((unitBallHomeomorph n).symm y : Fin n → ℝ)) '' X

/-- Definitional unfolding of `TauCeti.unitBallImage`. -/
lemma unitBallImage_def (n : ℕ) (X : Set (Fin n → ℝ)) :
    unitBallImage n X =
      (fun y : Fin n → ℝ ↦ ((unitBallHomeomorph n).symm y : Fin n → ℝ)) '' X := rfl

/-- `unitBallImage n X` is semialgebraic whenever `X` is semialgebraic. -/
theorem isSemialgebraic_unitBallImage {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) :
    IsSemialgebraic (unitBallImage n X) :=
  (isSemialgebraicMap_unitBallHomeomorph_symm n).isSemialgebraic_image hX

/-- `unitBallImage n X` is bounded in `Fin n → ℝ`. -/
theorem isBounded_unitBallImage (n : ℕ) (X : Set (Fin n → ℝ)) :
    Bornology.IsBounded (unitBallImage n X) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨1, fun x ⟨y, _, hyx⟩ ↦ ?_⟩
  rw [← hyx, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
    (mem_unitBall_iff_sum_sq_lt.1 ((unitBallHomeomorph n).symm y).2).le

/-- Restricted homeomorphism `unitBallImage n X ≃ₜ X` induced by `unitBallHomeomorph n`. -/
noncomputable def unitBallSetHomeomorph {n : ℕ} (X : Set (Fin n → ℝ)) :
    ↥(unitBallImage n X) ≃ₜ ↥X where
  toFun x := ⟨unitBallHomeomorph n ⟨x.1, by
    obtain ⟨y, _, hy⟩ := x.2; exact hy ▸ ((unitBallHomeomorph n).symm y).2⟩, by
    obtain ⟨y, hyX, hy⟩ := x.2
    have hxB : x.1 ∈
        (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) :=
      hy ▸ ((unitBallHomeomorph n).symm y).2
    have heq : (⟨x.1, hxB⟩ :
        ↥(WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        (unitBallHomeomorph n).symm y := Subtype.ext hy.symm
    rw [heq, (unitBallHomeomorph n).apply_symm_apply]; exact hyX⟩
  invFun y := ⟨((unitBallHomeomorph n).symm y.1 : Fin n → ℝ), ⟨y.1, y.2, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨y, _, hy⟩ := x.2
    have hxB : x.1 ∈
        (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) :=
      hy ▸ ((unitBallHomeomorph n).symm y).2
    change ((unitBallHomeomorph n).symm (unitBallHomeomorph n ⟨x.1, hxB⟩) : Fin n → ℝ) = x.1
    rw [(unitBallHomeomorph n).symm_apply_apply ⟨x.1, hxB⟩]
  right_inv y := Subtype.ext <| (unitBallHomeomorph n).apply_symm_apply y.1
  continuous_toFun := Continuous.subtype_mk
    ((unitBallHomeomorph n).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp ((unitBallHomeomorph n).symm.continuous.comp
      continuous_subtype_val)) _

/-- Algebra isomorphism `𝒮(X) ≃ₐ[ℝ] 𝒮(unitBallImage n X)` induced by `unitBallHomeomorph n`. -/
noncomputable def semialgebraicEquivOfUnitBall {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) :
    semialgebraicSubalgebra X hX ≃ₐ[ℝ]
      semialgebraicSubalgebra (unitBallImage n X) (isSemialgebraic_unitBallImage hX) where
  toFun f :=
    ⟨f.1.comp ⟨unitBallSetHomeomorph X, (unitBallSetHomeomorph X).continuous⟩, by
      obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp f.2
      have hsub : unitBallImage n X ⊆
          (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (Fin n → ℝ)) :=
        fun x ⟨y, _, hy⟩ ↦ hy ▸ ((unitBallHomeomorph n).symm y).2
      have hφ := (isSemialgebraicOn_unitBallHomeomorph n).mono
        (isSemialgebraic_unitBallImage hX) hsub
      have hcomp := hF.comp hφ fun x ⟨y, hyX, hy⟩ ↦ by
        have hst : (⟨x, hsub ⟨y, hyX, hy⟩⟩ :
            ↥(WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
            (unitBallHomeomorph n).symm y := Subtype.ext hy.symm
        have heq : (fun i ↦ x i / Real.sqrt (1 - ∑ j : Fin n, x j ^ 2)) = y := by
          change unitBallHomeomorph n ⟨x, hsub ⟨y, hyX, hy⟩⟩ = y
          rw [hst, (unitBallHomeomorph n).apply_symm_apply]
        simpa [heq] using hyX
      refine continuousMap_mem_semialgebraicSubalgebra hcomp fun x hx ↦ ?_
      change F (unitBallHomeomorph n ⟨x, hsub hx⟩) () = f.1 (unitBallSetHomeomorph X ⟨x, hx⟩)
      exact hFeq _ _⟩
  invFun g :=
    ⟨g.1.comp ⟨(unitBallSetHomeomorph X).symm, (unitBallSetHomeomorph X).symm.continuous⟩, by
      obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp g.2
      have hcomp := hG.comp ((isSemialgebraicMap_unitBallHomeomorph_symm n).isSemialgebraicOn hX)
        fun y hy ↦ ⟨y, hy, rfl⟩
      refine continuousMap_mem_semialgebraicSubalgebra hcomp fun y hy ↦ ?_
      change G ((unitBallHomeomorph n).symm y : Fin n → ℝ) () =
        g.1 ((unitBallSetHomeomorph X).symm ⟨y, hy⟩)
      exact hGeq _ _⟩
  left_inv f := Subtype.ext (ContinuousMap.ext fun y ↦
    congrArg f.1 ((unitBallSetHomeomorph X).apply_symm_apply y))
  right_inv g := Subtype.ext (ContinuousMap.ext fun x ↦
    congrArg g.1 ((unitBallSetHomeomorph X).symm_apply_apply x))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Pointwise evaluation of `TauCeti.semialgebraicEquivOfUnitBall`. -/
@[simp]
theorem semialgebraicEquivOfUnitBall_apply {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) (f : semialgebraicSubalgebra X hX)
    (y : ↥(unitBallImage n X)) :
    (semialgebraicEquivOfUnitBall hX f).1 y = f.1 (unitBallSetHomeomorph X y) := rfl

/-- Pointwise evaluation of the inverse of `TauCeti.semialgebraicEquivOfUnitBall`. -/
@[simp]
theorem semialgebraicEquivOfUnitBall_symm_apply {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X)
    (g : semialgebraicSubalgebra (unitBallImage n X) (isSemialgebraic_unitBallImage hX))
    (x : ↥X) :
    ((semialgebraicEquivOfUnitBall hX).symm g).1 x =
      g.1 ((unitBallSetHomeomorph X).symm x) := rfl

/-- Algebra isomorphism `𝒮*(X) ≃ₐ[ℝ] 𝒮*(unitBallImage n X)` induced by `unitBallHomeomorph n`. -/
noncomputable def boundedSemialgebraicEquivOfUnitBall {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) :
    boundedSemialgebraicSubalgebra X hX ≃ₐ[ℝ]
      boundedSemialgebraicSubalgebra (unitBallImage n X) (isSemialgebraic_unitBallImage hX) where
  toFun f :=
    ⟨(semialgebraicEquivOfUnitBall hX ⟨f.1, f.2.1⟩).1,
      mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
        ⟨(semialgebraicEquivOfUnitBall hX ⟨f.1, f.2.1⟩).2,
          let ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
          ⟨C, fun x ↦ by change |f.1 (unitBallSetHomeomorph X x)| ≤ C; exact hC _⟩⟩⟩
  invFun g :=
    ⟨((semialgebraicEquivOfUnitBall hX).symm ⟨g.1, g.2.1⟩).1,
      mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
        ⟨((semialgebraicEquivOfUnitBall hX).symm ⟨g.1, g.2.1⟩).2,
          let ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
          ⟨C, fun y ↦ by change |g.1 ((unitBallSetHomeomorph X).symm y)| ≤ C; exact hC _⟩⟩⟩
  left_inv f := Subtype.ext (ContinuousMap.ext fun y ↦
    congrArg f.1 ((unitBallSetHomeomorph X).apply_symm_apply y))
  right_inv g := Subtype.ext (ContinuousMap.ext fun x ↦
    congrArg g.1 ((unitBallSetHomeomorph X).symm_apply_apply x))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `TauCeti.boundedSemialgebraicEquivOfUnitBall`. -/
@[simp]
theorem boundedSemialgebraicEquivOfUnitBall_apply {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X) (f : boundedSemialgebraicSubalgebra X hX)
    (y : ↥(unitBallImage n X)) :
    (boundedSemialgebraicEquivOfUnitBall hX f).1 y = f.1 (unitBallSetHomeomorph X y) := rfl

/-- Pointwise evaluation of the inverse of `TauCeti.boundedSemialgebraicEquivOfUnitBall`. -/
@[simp]
theorem boundedSemialgebraicEquivOfUnitBall_symm_apply {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSemialgebraic X)
    (g : boundedSemialgebraicSubalgebra (unitBallImage n X) (isSemialgebraic_unitBallImage hX))
    (x : ↥X) :
    ((boundedSemialgebraicEquivOfUnitBall hX).symm g).1 x =
      g.1 ((unitBallSetHomeomorph X).symm x) := rfl

/-- **Compactness criterion (`[fg2, Cor 3.10]`)**: for a semialgebraic subset `X ⊆ σ → ℝ` on a
finite coordinate type `σ`, `boundedSemialgebraicSubalgebra X hX = semialgebraicSubalgebra X hX`
if and only if `X` is compact. -/
theorem boundedSemialgebraicSubalgebra_eq_semialgebraicSubalgebra_iff_isCompact
    {σ : Type*} [Finite σ] {X : Set (σ → ℝ)} (hX : IsSemialgebraic X) :
    boundedSemialgebraicSubalgebra X hX = semialgebraicSubalgebra X hX ↔ IsCompact X := by
  cases nonempty_fintype σ
  constructor
  · intro heq
    have hbdd : Bornology.IsBounded X := by
      have hc : Continuous fun x : ↥X ↦
          eval x.1 (∑ i : σ, MvPolynomial.X i ^ 2 : MvPolynomial σ ℝ) :=
        (MvPolynomial.continuous_eval _).comp continuous_subtype_val
      let f : C(↥X, ℝ) := ⟨fun x : ↥X ↦ ∑ i : σ, x.1 i ^ 2, by
        simpa [map_sum, map_pow, eval_X] using hc⟩
      obtain ⟨C, hC⟩ :=
        (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp
          (heq ▸ normSq_mem_semialgebraicSubalgebra hX)).2
      rw [Metric.isBounded_iff_subset_closedBall (0 : σ → ℝ)]
      refine ⟨Real.sqrt (max C 0), fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt <|
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans
          ((le_abs_self _).trans ((hC ⟨x, hx⟩).trans (le_max_left C 0)))
    have hclosed : IsClosed X := by
      rw [← closure_subset_iff_isClosed]
      intro p hp_cl; by_contra hpX
      have hc : Continuous fun z : ↥X ↦
          eval z.1 (∑ i : σ, (MvPolynomial.X i - MvPolynomial.C (p i)) ^ 2) :=
        (MvPolynomial.continuous_eval _).comp continuous_subtype_val
      let g : C(↥X, ℝ) := ⟨fun z : ↥X ↦ ∑ i : σ, (z.1 i - p i) ^ 2, by
        simpa [map_sum, map_pow, map_sub, eval_X, eval_C] using hc⟩
      have hgS : g ∈ semialgebraicSubalgebra X hX := by
        convert eval_mem_semialgebraicSubalgebra hX
          (∑ i : σ, (MvPolynomial.X i - MvPolynomial.C (p i)) ^ 2) using 1
        ext z; simp [g]
      have hg_ne : ∀ z : ↥X, g z ≠ 0 := fun z hz ↦ hpX <| by
        have hzp : z.1 = p := funext fun i ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hz i (Finset.mem_univ i)
        exact hzp ▸ z.2
      let invG : C(↥X, ℝ) := ⟨fun z ↦ (g z)⁻¹, g.continuous.inv₀ hg_ne⟩
      obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp
        (heq ▸ inv_mem_semialgebraicSubalgebra hgS hg_ne)).2
      let C₀ : ℝ := max C 1
      have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      let r : ℝ := 1 / Real.sqrt ((Fintype.card σ + 1 : ℝ) * (C₀ + 1))
      have hr : 0 < r := by positivity
      obtain ⟨y, hyX, hyd⟩ := Metric.mem_closure_iff.mp hp_cl r hr
      have hgs_lt : g ⟨y, hyX⟩ < 1 / (C₀ + 1) := by
        have hcoord : ∀ i : σ, (y i - p i) ^ 2 < r ^ 2 := fun i ↦ by
          have hi : |y i - p i| < r := by
            simpa [Real.dist_eq] using (dist_le_pi_dist y p i).trans_lt (dist_comm p y ▸ hyd)
          simpa [sq_abs] using pow_lt_pow_left₀ hi (abs_nonneg _) (by decide : 2 ≠ 0)
        have hr_sq : r ^ 2 = 1 / ((Fintype.card σ + 1 : ℝ) * (C₀ + 1)) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        calc g ⟨y, hyX⟩ ≤ ∑ _i : σ, r ^ 2 := Finset.sum_le_sum fun i _ ↦ (hcoord i).le
          _ = (Fintype.card σ : ℝ) * r ^ 2 := by simp
          _ < (Fintype.card σ + 1 : ℝ) * r ^ 2 := by nlinarith [sq_pos_of_pos hr]
          _ = 1 / (C₀ + 1) := by rw [hr_sq]; field_simp
      have hg_pos : 0 < g ⟨y, hyX⟩ := lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm (hg_ne ⟨y, hyX⟩))
      have hinv_gt : C₀ + 1 < invG ⟨y, hyX⟩ := by
        change C₀ + 1 < (g ⟨y, hyX⟩)⁻¹
        rw [inv_eq_one_div, lt_div_iff₀ hg_pos]
        calc (C₀ + 1) * g ⟨y, hyX⟩ < (C₀ + 1) * (1 / (C₀ + 1)) :=
              mul_lt_mul_of_pos_left hgs_lt (by positivity)
          _ = 1 := by field_simp
      have hle : invG ⟨y, hyX⟩ ≤ C₀ :=
        (le_abs_self _).trans ((hC ⟨y, hyX⟩).trans (le_max_left C 1))
      linarith
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  · intro hcomp
    have hcs : CompactSpace ↥X := isCompact_iff_compactSpace.mp hcomp
    refine le_antisymm (boundedSemialgebraicSubalgebra_le X hX) fun f hf ↦
      mem_boundedSemialgebraicSubalgebra_iff.mpr ⟨hf, (isCompact_range f.continuous).isBounded⟩

end UnitBallAndCompactness

section FixedIdealsAndWitnesses

variable {σ : Type*} {X : Set (σ → ℝ)}

/-- The fixed maximal ideal $M_x^A := \{f \in A \mid f(x) = 0\}$ at a point $x \in X$ of a
subalgebra $A \le C(X, \mathbb{R})$. -/
def fixedMaximalIdeal (A : Subalgebra ℝ C(↥X, ℝ)) (x : ↥X) : Ideal A :=
  RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ x).comp A.val).toRingHom

/-- Definitional unfolding of `TauCeti.fixedMaximalIdeal`. -/
lemma fixedMaximalIdeal_def (A : Subalgebra ℝ C(↥X, ℝ)) (x : ↥X) :
    fixedMaximalIdeal A x =
      RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ x).comp A.val).toRingHom := rfl

/-- Membership characterization for `TauCeti.fixedMaximalIdeal`: `f ∈ fixedMaximalIdeal A x` iff
`f.1 x = 0`. -/
@[simp, grind =]
theorem mem_fixedMaximalIdeal_iff {A : Subalgebra ℝ C(↥X, ℝ)} {x : ↥X} {f : A} :
    f ∈ fixedMaximalIdeal A x ↔ f.1 x = 0 := Iff.rfl

/-- For every point `x : ↥X` and every subalgebra `A : Subalgebra ℝ C(↥X, ℝ)`,
`fixedMaximalIdeal A x` is a maximal ideal of `A`. -/
theorem isMaximal_fixedMaximalIdeal (A : Subalgebra ℝ C(↥X, ℝ)) (x : ↥X) :
    (fixedMaximalIdeal A x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨algebraMap ℝ A r, rfl⟩

/-- An ideal `I` of a subalgebra `A ≤ C(↥X, ℝ)` is *fixed* if all functions in `I` share a
common zero in `↥X`. -/
def IsFixedSemialgIdeal {A : Subalgebra ℝ C(↥X, ℝ)} (I : Ideal A) : Prop :=
  (⋂ f ∈ I, f.1.zeroSet).Nonempty

/-- Definitional unfolding of `TauCeti.IsFixedSemialgIdeal`. -/
lemma isFixedSemialgIdeal_def {A : Subalgebra ℝ C(↥X, ℝ)} (I : Ideal A) :
    IsFixedSemialgIdeal I = (⋂ f ∈ I, f.1.zeroSet).Nonempty := rfl

/-- Equivalence characterization of `TauCeti.IsFixedSemialgIdeal`. -/
@[grind =]
theorem isFixedSemialgIdeal_iff {A : Subalgebra ℝ C(↥X, ℝ)} {I : Ideal A} :
    IsFixedSemialgIdeal I ↔ (⋂ f ∈ I, f.1.zeroSet).Nonempty := Iff.rfl

/-- Pointwise characterization of `TauCeti.IsFixedSemialgIdeal`. -/
theorem isFixedSemialgIdeal_iff_exists_forall {A : Subalgebra ℝ C(↥X, ℝ)} {I : Ideal A} :
    IsFixedSemialgIdeal I ↔ ∃ x : ↥X, ∀ f ∈ I, f.1 x = 0 := by
  simp [isFixedSemialgIdeal_iff, Set.Nonempty]

/-- For every `x : ↥X`, `fixedMaximalIdeal A x` is a fixed ideal. -/
theorem isFixedSemialgIdeal_fixedMaximalIdeal (A : Subalgebra ℝ C(↥X, ℝ)) (x : ↥X) :
    IsFixedSemialgIdeal (fixedMaximalIdeal A x) :=
  isFixedSemialgIdeal_iff_exists_forall.mpr ⟨x, fun _ hf ↦ (mem_fixedMaximalIdeal_iff).mp hf⟩

/-- Every fixed maximal ideal of a subalgebra `A ≤ C(↥X, ℝ)` has the form `fixedMaximalIdeal A x`
for some `x : ↥X`. -/
theorem eq_fixedMaximalIdeal_of_isMaximal_of_isFixedSemialgIdeal {A : Subalgebra ℝ C(↥X, ℝ)}
    {M : Ideal A} (hM : M.IsMaximal) (hfix : IsFixedSemialgIdeal M) :
    ∃ x : ↥X, M = fixedMaximalIdeal A x := by
  obtain ⟨x, hx⟩ := isFixedSemialgIdeal_iff_exists_forall.mp hfix
  exact ⟨x, hM.eq_of_le (isMaximal_fixedMaximalIdeal A x).ne_top
    fun f hf ↦ mem_fixedMaximalIdeal_iff.mpr (hx f hf)⟩

/-- On a compact semialgebraic set `X`, every maximal ideal of an intermediate semialgebraic algebra
`A` is fixed. -/
theorem isFixedSemialgIdeal_of_isCompact_of_isMaximal [Finite σ] {hX : IsSemialgebraic X}
    (hcomp : IsCompact X) {A : Subalgebra ℝ C(↥X, ℝ)} [hA : IsIntermediateSemialgebraicAlgebra hX A]
    {M : Ideal A} (hM : M.IsMaximal) : IsFixedSemialgIdeal M := by
  by_contra hfree
  rw [isFixedSemialgIdeal_iff_exists_forall] at hfree; push Not at hfree
  have hcomp_sp : CompactSpace ↥X := isCompact_iff_compactSpace.mp hcomp
  let U : M → Set ↥X := fun f ↦ {x : ↥X | f.1.1 x ≠ 0}
  obtain ⟨t, ht⟩ := (@isCompact_univ ↥X _ hcomp_sp).elim_finite_subcover U
    (fun f ↦ isOpen_ne.preimage f.1.1.continuous)
    fun x _ ↦ let ⟨f, hfM, hfx⟩ := hfree x; Set.mem_iUnion.mpr ⟨⟨f, hfM⟩, hfx⟩
  let s : A := ∑ f ∈ t, f.1 ^ 2
  have hsM : s ∈ M := M.sum_mem fun f _ ↦ by rw [sq]; exact M.mul_mem_left f.1 f.2
  have hs_ne : ∀ x : ↥X, s.1 x ≠ 0 := fun x ↦ by
    obtain ⟨f, hft, hfx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hpos : 0 < f.1.1 x ^ 2 := sq_pos_of_ne_zero hfx
    have hle : f.1.1 x ^ 2 ≤ s.1 x := by
      have heq : s.1 x = ∑ g ∈ t, g.1.1 x ^ 2 := by simp [s, ContinuousMap.coe_sum]
      rw [heq]; exact Finset.single_le_sum (fun g _ ↦ sq_nonneg (g.1.1 x)) hft
    linarith
  have heq_alg :=
    (boundedSemialgebraicSubalgebra_eq_semialgebraicSubalgebra_iff_isCompact hX).mpr hcomp
  let invC : C(↥X, ℝ) := ⟨fun x ↦ (s.1 x)⁻¹, s.1.continuous.inv₀ hs_ne⟩
  have hinv_mem : invC ∈ A :=
    hA.bounded_le (heq_alg ▸ inv_mem_semialgebraicSubalgebra (hA.le_semialgebraic s.2) hs_ne)
  have h1 : (1 : A) ∈ M :=
    (Subtype.ext (ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hs_ne x)) :
      s * ⟨invC, hinv_mem⟩ = 1) ▸ M.mul_mem_right ⟨invC, hinv_mem⟩ hsM
  exact hM.ne_top (M.eq_top_of_isUnit_mem h1 isUnit_one)

/-- The unit interval `[0, 1]` in `Fin 1 → ℝ` is semialgebraic. -/
theorem isSemialgebraic_unitIntervalFinOne :
    IsSemialgebraic ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) := by
  have h1 : IsSemialgebraic {x : Fin 1 → ℝ | 0 ≤ x 0} := by
    simpa using isSemialgebraic_eval_nonneg (X 0 : MvPolynomial (Fin 1) ℝ)
  have h2 : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ≤ 1} := by
    convert isSemialgebraic_eval_nonneg (1 - X 0 : MvPolynomial (Fin 1) ℝ) using 1
    ext x; simp [sub_nonneg]
  exact h1.inter h2

/-- The unit interval `[0, 1]` in `Fin 1 → ℝ` is compact. -/
theorem isCompact_unitIntervalFinOne :
    IsCompact ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) := by
  have h : ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) =
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def, Fin.forall_fin_one]
  rw [h]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Positive witness: on `[0, 1] ⊆ ℝ`, `boundedSemialgebraicSubalgebra` equals
`semialgebraicSubalgebra`. -/
theorem boundedSemialgebraicSubalgebra_unitIntervalFinOne_eq :
    boundedSemialgebraicSubalgebra {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
        isSemialgebraic_unitIntervalFinOne =
      semialgebraicSubalgebra {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
        isSemialgebraic_unitIntervalFinOne :=
  (boundedSemialgebraicSubalgebra_eq_semialgebraicSubalgebra_iff_isCompact
    isSemialgebraic_unitIntervalFinOne).mpr isCompact_unitIntervalFinOne

/-- Positive witness: on `[0, 1] ⊆ ℝ`, every maximal ideal of an intermediate semialgebraic algebra
`A` is fixed. -/
theorem isFixedSemialgIdeal_unitIntervalFinOne
    {A : Subalgebra ℝ C(↥({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)), ℝ)}
    [IsIntermediateSemialgebraicAlgebra isSemialgebraic_unitIntervalFinOne A]
    {M : Ideal A} (hM : M.IsMaximal) : IsFixedSemialgIdeal M :=
  isFixedSemialgIdeal_of_isCompact_of_isMaximal isCompact_unitIntervalFinOne hM

/-- Negative witness: on `ℝ = Set.univ : Set (Fin 1 → ℝ)`, `boundedSemialgebraicSubalgebra` is
strictly smaller than `semialgebraicSubalgebra`. -/
theorem boundedSemialgebraicSubalgebra_univ_finOne_ne :
    boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ ≠
      semialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ := by
  rw [ne_eq, boundedSemialgebraicSubalgebra_eq_semialgebraicSubalgebra_iff_isCompact]
  intro h
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mp h.isBounded
  have hle : ‖fun _ : Fin 1 ↦ |C| + 1‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_univ (fun _ : Fin 1 ↦ |C| + 1))
  have h0 : ‖|C| + 1‖ ≤ C := (norm_le_pi_norm (fun _ : Fin 1 ↦ |C| + 1) 0).trans hle
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |C| + 1)] at h0
  linarith [abs_nonneg C, le_abs_self C]

/-- Negative witness: on `ℝ = Set.univ : Set (Fin 1 → ℝ)`, every intermediate semialgebraic
algebra `A` admits a free (non-fixed) maximal ideal. -/
theorem exists_isMaximal_not_isFixedSemialgIdeal_univ_finOne
    {A : Subalgebra ℝ C(↥(Set.univ : Set (Fin 1 → ℝ)), ℝ)}
    [hA : IsIntermediateSemialgebraicAlgebra isSemialgebraic_univ A] :
    ∃ M : Ideal A, M.IsMaximal ∧ ¬ IsFixedSemialgIdeal M := by
  let fC : ℕ → C(↥(Set.univ : Set (Fin 1 → ℝ)), ℝ) := fun n ↦
    ⟨fun x ↦ min (max ((n : ℝ) - x.1 0) 0) 1,
      ((continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).max
        continuous_const).min continuous_const⟩
  have hf_mem : ∀ n : ℕ, fC n ∈ A := fun n ↦ by
    refine hA.bounded_le (mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨?_, 1, fun x ↦ ?_⟩)
    · have hlin : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ (n : ℝ) - x 0) Set.univ :=
        (isSemialgebraicOn_eval (fun _ : Unit ↦ MvPolynomial.C (n : ℝ) - MvPolynomial.X 0)
          isSemialgebraic_univ).congr fun _ _ ↦ funext fun _ ↦ by simp
      have hclamp := (hlin.sup (isSemialgebraicOn_const (fun _ : Unit ↦ (0 : ℝ))
        isSemialgebraic_univ)).inf (isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ))
          isSemialgebraic_univ)
      exact continuousMap_mem_semialgebraicSubalgebra hclamp fun x _ ↦ rfl
    · rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]; exact min_le_right _ _
  let f : ℕ → A := fun n ↦ ⟨fC n, hf_mem n⟩
  let I : Ideal A := Ideal.span (Set.range f)
  have hI_ne : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : A) ∈ Submodule.span A (Set.range f) := by
      change (1 : A) ∈ I; rw [htop]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    let N : ℕ := c.support.sup id + 1
    let x₀ : ↥(Set.univ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ (N : ℝ), Set.mem_univ _⟩
    have h0 : (c.sum fun n r ↦ r • f n).1 x₀ = 0 := by
      change (A.val (∑ n ∈ c.support, c n • f n)) x₀ = 0
      rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnonpos : (n : ℝ) - x₀.1 0 ≤ 0 := by
        have hle : n ≤ c.support.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hn
        have : (n : ℝ) ≤ (c.support.sup (id : ℕ → ℕ) : ℕ) := Nat.cast_le.mpr hle
        change (n : ℝ) - ((c.support.sup (id : ℕ → ℕ) + 1 : ℕ) : ℝ) ≤ 0
        push_cast; linarith
      have hfn : fC n x₀ = 0 := by
        change min (max ((n : ℝ) - x₀.1 0) 0) 1 = 0
        rw [max_eq_right hnonpos, min_eq_left zero_le_one]
      change (c n).1 x₀ * fC n x₀ = 0; rw [hfn, mul_zero]
    have h1val : (c.sum fun n r ↦ r • f n).1 x₀ = 1 := by rw [hc]; rfl
    linarith
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI_ne
  refine ⟨M, hM, fun hfix ↦ ?_⟩
  obtain ⟨x, hx⟩ := isFixedSemialgIdeal_iff_exists_forall.mp hfix
  obtain ⟨n, hn⟩ := exists_nat_gt (x.1 0)
  have hzero : fC n x = 0 := hx (f n) (hIM (Ideal.subset_span ⟨n, rfl⟩))
  have hpos : 0 < fC n x := by
    change 0 < min (max ((n : ℝ) - x.1 0) 0) 1
    exact lt_min (lt_max_of_lt_left (sub_pos.mpr hn)) zero_lt_one
  exact hpos.ne' hzero

end FixedIdealsAndWitnesses

end Semialgebraic
