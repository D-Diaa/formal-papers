/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedChain
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LowGenusPetri

/-!
# Limit Linear Series Aspects and Simultaneous Adapted Bases on Elliptic Chains

This file develops the abstract Eisenbud–Harris limit linear series machinery for a smooth curve
`F / K⸨T⸩` degenerating with `A_{e-1}` nodes to a chain of `g ≥ 1` copies of an elliptic function
field `E / K` (`K` algebraically closed) joined sequentially by identifying `q` on component `i`
with `p` on component `i + 1`:

* `AlgebraicGeometry.ChainSpecialPoint` and `AlgebraicGeometry.EllipticChainSpec`: the
  specialization interface encoding component evaluations `eval i : F →+* E⸨T⸩`, place
  specialization `spec : Place K⸨T⸩ F → ChainSpecialPoint K E g`, tropical node positions
  `nodePos`, and the smooth/node order-of-vanishing and slope-jump identities.
* `AlgebraicGeometry.EllipticChainSpec.aspectDivisor` and
  `AlgebraicGeometry.EllipticChainSpec.kappa`: the `i`-th aspect divisor `D^{(i)}` on `E` and
  cumulative tropical slope offset `κ_i(D)`.
* `AlgebraicGeometry.EllipticChainSpec.slope_lower_bound` and
  `AlgebraicGeometry.EllipticChainSpec.slope_upper_bound`: the tropical slope sandwich
  `e * (deg D - α_D(i + 1, f)) ≤ w_{i+1}(f) - w_i(f) ≤ e * β_D(i, f)` for `f ∈ L(D) \ {0}`.
* `AlgebraicGeometry.EllipticChainSpec.exists_simultaneous_adapted_basis`,
  `exists_adapted_pair_p`, `exists_adapted_pair_q`, and `exists_simultaneous_pq_basis`:
  elementary valuation-maximizing constructions of simultaneous `(i, i + 1)`-adapted bases and
  Bruhat `(p, q)`-adapted bases on `E`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- A point of the special fiber of a chain of `g` copies of the curve `E / K`: either a smooth
point `(i, P)` on component `i : Fin g`, or the `i`-th node (`i + 1 < g`) joining `q` on component
`i` to `p` on component `i + 1`. -/
inductive ChainSpecialPoint (K E : Type u) [Field K] [Field E] [Algebra K E] (g : ℕ) : Type u
  | smooth (i : Fin g) (P : Place K E) : ChainSpecialPoint K E g
  | node (i : ℕ) (hi : i + 1 < g) : ChainSpecialPoint K E g

/-- Sum of `f x` over elements `x ∈ s` satisfying a proposition `P x` without requiring a
decidability instance in the statement. -/
noncomputable def sumWhere {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (P : α → Prop) (f : α → M) : M := by
  classical
  exact ∑ x ∈ s with P x, f x

@[simp]
theorem sumWhere_eq_sum_filter {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (P : α → Prop) [DecidablePred P] (f : α → M) :
    sumWhere s P f = ∑ x ∈ s with P x, f x := by
  classical
  simp only [sumWhere]
  congr 1; ext x; simp

/-- Specialization data for a function field `F / K⸨T⸩` degenerating with `A_{e-1}` nodes to a
chain of `g ≥ 1` copies of an elliptic function field `E / K` joined at `q_i = p_{i+1}`. -/
structure EllipticChainSpec {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) (p q : Place K E) (e g : ℕ)
    [Field F] [Algebra (LaurentSeries K) F] (hF : IsFunctionField (LaurentSeries K) F) where
  he : 1 ≤ e
  hg : 1 ≤ g
  /-- Component Laurent-series specialization embeddings `F →+* E⸨T⸩`. -/
  eval : Fin g → F →+* LaurentSeries E
  eval_scalar : ∀ (i : Fin g) (c : LaurentSeries K),
    eval i (algebraMap (LaurentSeries K) F c) = laurentMap (algebraMap K E) c
  /-- Specialization map from places of `F / K⸨T⸩` to points of the special fiber chain. -/
  spec : Place (LaurentSeries K) F → ChainSpecialPoint K E g
  spec_ne_p : ∀ (Q : Place (LaurentSeries K) F) (i : Fin g) (P : Place K E),
    spec Q = .smooth i P → i.1 = 0 ∨ P ≠ p
  spec_ne_q : ∀ (Q : Place (LaurentSeries K) F) (i : Fin g) (P : Place K E),
    spec Q = .smooth i P → i.1 + 1 = g ∨ P ≠ q
  /-- Rational edge position along the `i`-th node interval `(0, e)`. -/
  nodePos : (i : ℕ) → (hi : i + 1 < g) → Place (LaurentSeries K) F → ℚ
  nodePos_pos : ∀ (i : ℕ) (hi : i + 1 < g) (Q : Place (LaurentSeries K) F),
    spec Q = .node i hi → (0 : ℚ) < nodePos i hi Q
  nodePos_lt : ∀ (i : ℕ) (hi : i + 1 < g) (Q : Place (LaurentSeries K) F),
    spec Q = .node i hi → nodePos i hi Q < (e : ℚ)
  ord_lead_smooth : ∀ (f : F) (hf : f ≠ 0) (i : Fin g) (P : Place K E),
    (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
    P.ord (eval i f).leadingCoeff =
      sumWhere (Divisor.principal hF (Units.mk0 f hf)).support
        (fun Q ↦ spec Q = .smooth i P) (fun Q ↦ Q.ord f * (Q.degree : ℤ))
  ord_lead_node : ∀ (f : F) (hf : f ≠ 0) (i : ℕ) (hi : i + 1 < g),
    q.ord (eval ⟨i, by omega⟩ f).leadingCoeff +
      p.ord (eval ⟨i + 1, hi⟩ f).leadingCoeff =
      sumWhere (Divisor.principal hF (Units.mk0 f hf)).support
        (fun Q ↦ spec Q = .node i hi) (fun Q ↦ Q.ord f * (Q.degree : ℤ))
  order_sub_order : ∀ (f : F) (hf : f ≠ 0) (i : ℕ) (hi : i + 1 < g),
    (((eval ⟨i + 1, hi⟩ f).order - (eval ⟨i, by omega⟩ f).order : ℤ) : ℚ) =
      -(e : ℚ) * (p.ord (eval ⟨i + 1, hi⟩ f).leadingCoeff : ℚ) +
        sumWhere (Divisor.principal hF (Units.mk0 f hf)).support
          (fun Q ↦ spec Q = .node i hi)
          (fun Q ↦ ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * nodePos i hi Q)

namespace EllipticChainSpec

section AspectAndSlope

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
  [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- Whether a special-fiber point lies strictly to the left of component `i`. -/
def isStrictlyLeft (x : ChainSpecialPoint K E g) (i : Fin g) : Prop :=
  match x with
  | .smooth j _ => j.1 < i.1
  | .node j _ => j < i.1

/-- Whether a special-fiber point lies strictly to the right of component `i`. -/
def isStrictlyRight (x : ChainSpecialPoint K E g) (i : Fin g) : Prop :=
  match x with
  | .smooth j _ => i.1 < j.1
  | .node j _ => i.1 ≤ j

/-- Left cumulative degree of `D` strictly to the left of component `i`. -/
noncomputable def leftDeg (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) : ℤ := by
  classical
  exact ∑ Q ∈ D.support with isStrictlyLeft (S.spec Q) i, D Q * (Q.degree : ℤ)

/-- Right cumulative degree of `D` strictly to the right of component `i`. -/
noncomputable def rightDeg (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) : ℤ := by
  classical
  exact ∑ Q ∈ D.support with isStrictlyRight (S.spec Q) i, D Q * (Q.degree : ℤ)

/-- Smooth specialization of `D` onto component `i : Fin g`. -/
noncomputable def smoothPart (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) : Divisor K E := by
  classical
  exact ∑ Q ∈ D.support,
    match S.spec Q with
    | .smooth j P => if j = i then (D Q * (Q.degree : ℤ)) • WeilDivisor.ofPoint P else 0
    | .node _ _ => 0

/-- The `i`-th aspect divisor `D^{(i)}` of `D` on the elliptic curve `E / K`. -/
noncomputable def aspectDivisor (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) : Divisor K E :=
  S.smoothPart D i + S.leftDeg D i • WeilDivisor.ofPoint p +
    S.rightDeg D i • WeilDivisor.ofPoint q

/-- Component specialization preserves non-zero elements. -/
theorem eval_ne_zero (S : EllipticChainSpec hE p q e g hF) (i : Fin g) {f : F} (hf : f ≠ 0) :
    S.eval i f ≠ 0 :=
  fun h0 ↦ hf ((S.eval i).injective (h0.trans (map_zero _).symm))

/-- Component `T`-adic order `v_i(f) = (eval i f).order`. -/
noncomputable def ordT (S : EllipticChainSpec hE p q e g hF) (i : Fin g) (f : F) : ℤ :=
  (S.eval i f).order

/-- Definitional equation for `ordT`. -/
theorem ordT_def (S : EllipticChainSpec hE p q e g hF) (i : Fin g) (f : F) :
    S.ordT i f = (S.eval i f).order := rfl

/-- Component leading coefficient `lead_i(f) = (eval i f).leadingCoeff ∈ E`. -/
noncomputable def lead (S : EllipticChainSpec hE p q e g hF) (i : Fin g) (f : F) : E :=
  (S.eval i f).leadingCoeff

/-- Definitional equation for `lead`. -/
theorem lead_def (S : EllipticChainSpec hE p q e g hF) (i : Fin g) (f : F) :
    S.lead i f = (S.eval i f).leadingCoeff := rfl

/-- The leading coefficient of `0` is `0`. -/
@[simp]
theorem lead_zero (S : EllipticChainSpec hE p q e g hF) (i : Fin g) :
    S.lead i 0 = 0 := by
  rw [lead_def, map_zero, HahnSeries.leadingCoeff_zero]

/-- Applying an injective ring homomorphism coefficientwise preserves the `T`-order. -/
theorem laurentMap_order {A B : Type*} [Field A] [Field B] {φ : A →+* B}
    (hφ : Function.Injective φ) (c : LaurentSeries A) :
    (laurentMap φ c).order = c.order := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : laurentMap φ c ≠ 0 := fun h0 ↦
      hc (laurentMap_injective hφ (h0.trans (map_zero _).symm))
    have hc0 : (laurentMap φ c).coeff c.order ≠ 0 := by
      change φ (c.coeff c.order) ≠ 0
      intro h0
      exact HahnSeries.coeff_order_eq_zero.not.mpr hc (hφ (h0.trans (map_zero _).symm))
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc0) ?_
    by_contra hlt; push Not at hlt
    have h1 : (laurentMap φ c).coeff (laurentMap φ c).order = 0 := by
      change φ (c.coeff (laurentMap φ c).order) = 0
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne h1

theorem lead_ne_zero (S : EllipticChainSpec hE p q e g hF) (i : Fin g) {f : F} (hf : f ≠ 0) :
    S.lead i f ≠ 0 :=
  HahnSeries.leadingCoeff_ne_zero.mpr (S.eval_ne_zero i hf)

theorem ordT_mul (S : EllipticChainSpec hE p q e g hF) (i : Fin g)
    {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    S.ordT i (f₁ * f₂) = S.ordT i f₁ + S.ordT i f₂ := by
  simp only [ordT, map_mul]
  exact HahnSeries.order_mul (S.eval_ne_zero i hf₁) (S.eval_ne_zero i hf₂)

theorem lead_mul (S : EllipticChainSpec hE p q e g hF) (i : Fin g)
    (f₁ f₂ : F) :
    S.lead i (f₁ * f₂) = S.lead i f₁ * S.lead i f₂ := by
  simp only [lead, map_mul]
  exact HahnSeries.leadingCoeff_mul (S.eval i f₁) (S.eval i f₂)

theorem ordT_smul (S : EllipticChainSpec hE p q e g hF) (i : Fin g)
    {c : LaurentSeries K} (hc : c ≠ 0) {f : F} (hf : f ≠ 0) :
    S.ordT i (c • f) = c.order + S.ordT i f := by
  rw [Algebra.smul_def, S.ordT_mul i (fun h0 ↦
    hc ((algebraMap (LaurentSeries K) F).injective (h0.trans (map_zero _).symm))) hf]
  congr 1
  simp only [ordT, S.eval_scalar]
  have hinj : Function.Injective (algebraMap K E) := (algebraMap K E).injective
  have hne : laurentMap (algebraMap K E) c ≠ 0 := fun h0 ↦
    hc (by
      ext n
      have := congrArg (fun x : LaurentSeries E ↦ x.coeff n) h0
      simpa [laurentMap_coeff] using hinj (this.trans (map_zero _).symm))
  refine le_antisymm ?_ ?_
  · exact HahnSeries.order_le_of_coeff_ne_zero (by
      change algebraMap K E (c.coeff c.order) ≠ 0
      exact fun h0 ↦ HahnSeries.coeff_order_eq_zero.not.mpr hc
        (hinj (h0.trans (map_zero _).symm)))
  · have hcoeff :
        (laurentMap (algebraMap K E) c).coeff (laurentMap (algebraMap K E) c).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr hne
    change algebraMap K E (c.coeff _) ≠ 0 at hcoeff
    exact HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦ hcoeff (by rw [h0, map_zero])

theorem lead_smul (S : EllipticChainSpec hE p q e g hF) (i : Fin g)
    {c : LaurentSeries K} (hc : c ≠ 0) (f : F) :
    S.lead i (c • f) = algebraMap K E c.leadingCoeff * S.lead i f := by
  rw [Algebra.smul_def, S.lead_mul i]
  congr 1
  have hord : (laurentMap (algebraMap K E) c).order = c.order := by
    have h1 := S.ordT_smul i hc one_ne_zero
    simp only [ordT, Algebra.smul_def, mul_one, S.eval_scalar, map_one, HahnSeries.order_one,
      add_zero] at h1
    exact h1
  simp only [lead, S.eval_scalar, HahnSeries.leadingCoeff_eq, hord]; rfl

omit [IsAlgClosed K] in
/-- Helper: filtering a `Finsupp.support` sum on a larger finite set `T ⊇ D.support`. -/
private theorem sum_filter_support_eq {α : Type*} (D : Divisor (LaurentSeries K) F)
    (P : Place (LaurentSeries K) F → Prop) [DecidablePred P]
    {T : Finset (Place (LaurentSeries K) F)} (hT : D.support ⊆ T)
    (φ : Place (LaurentSeries K) F → ℤ → α) [AddCommMonoid α] (hφ0 : ∀ Q, φ Q 0 = 0) :
    ∑ Q ∈ D.support with P Q, φ Q (D Q) = ∑ Q ∈ T with P Q, φ Q (D Q) := by
  refine Finset.sum_subset (Finset.filter_subset_filter _ hT) fun Q hQT hQnot ↦ ?_
  have hQ0 : D Q = 0 := by
    by_contra hne
    exact hQnot (Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp hQT).2⟩)
  rw [hQ0, hφ0]

theorem leftDeg_add (S : EllipticChainSpec hE p q e g hF)
    (D₁ D₂ : Divisor (LaurentSeries K) F) (i : Fin g) :
    S.leftDeg (D₁ + D₂) i = S.leftDeg D₁ i + S.leftDeg D₂ i := by
  classical
  let T := D₁.support ∪ D₂.support
  have h12 : (D₁ + D₂).support ⊆ T := Finsupp.support_add
  simp only [leftDeg]
  rw [sum_filter_support_eq (D₁ + D₂) _ h12 (fun Q n ↦ n * (Q.degree : ℤ)) (fun _ ↦ zero_mul _),
    sum_filter_support_eq D₁ _ Finset.subset_union_left (fun Q n ↦ n * (Q.degree : ℤ))
      (fun _ ↦ zero_mul _),
    sum_filter_support_eq D₂ _ Finset.subset_union_right (fun Q n ↦ n * (Q.degree : ℤ))
      (fun _ ↦ zero_mul _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  simp only [Finsupp.coe_add, Pi.add_apply, add_mul]

theorem rightDeg_add (S : EllipticChainSpec hE p q e g hF)
    (D₁ D₂ : Divisor (LaurentSeries K) F) (i : Fin g) :
    S.rightDeg (D₁ + D₂) i = S.rightDeg D₁ i + S.rightDeg D₂ i := by
  classical
  let T := D₁.support ∪ D₂.support
  have h12 : (D₁ + D₂).support ⊆ T := Finsupp.support_add
  simp only [rightDeg]
  rw [sum_filter_support_eq (D₁ + D₂) _ h12 (fun Q n ↦ n * (Q.degree : ℤ)) (fun _ ↦ zero_mul _),
    sum_filter_support_eq D₁ _ Finset.subset_union_left (fun Q n ↦ n * (Q.degree : ℤ))
      (fun _ ↦ zero_mul _),
    sum_filter_support_eq D₂ _ Finset.subset_union_right (fun Q n ↦ n * (Q.degree : ℤ))
      (fun _ ↦ zero_mul _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  simp only [Finsupp.coe_add, Pi.add_apply, add_mul]

theorem smoothPart_add (S : EllipticChainSpec hE p q e g hF)
    (D₁ D₂ : Divisor (LaurentSeries K) F) (i : Fin g) :
    S.smoothPart (D₁ + D₂) i = S.smoothPart D₁ i + S.smoothPart D₂ i := by
  classical
  let T := D₁.support ∪ D₂.support
  have h12 : (D₁ + D₂).support ⊆ T := Finsupp.support_add
  let ψ : Place (LaurentSeries K) F → ℤ → Divisor K E := fun Q n ↦
    match S.spec Q with
    | .smooth j P => if j = i then (n * (Q.degree : ℤ)) • WeilDivisor.ofPoint P else 0
    | .node _ _ => 0
  have hψ0 : ∀ Q, ψ Q 0 = 0 := fun Q ↦ by
    dsimp only [ψ]; cases S.spec Q <;> simp
  have hsub : ∀ (D : Divisor (LaurentSeries K) F), D.support ⊆ T →
      S.smoothPart D i = ∑ Q ∈ T, ψ Q (D Q) := fun D hD ↦ by
    simp only [smoothPart]
    exact Finset.sum_subset hD fun Q _ hQnot ↦ by
      have h0 : D Q = 0 := Finsupp.notMem_support_iff.mp hQnot
      simpa [ψ, h0] using hψ0 Q
  rw [hsub (D₁ + D₂) h12, hsub D₁ Finset.subset_union_left, hsub D₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  dsimp only [ψ]
  cases S.spec Q with
  | smooth j P =>
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, Finsupp.coe_add, Pi.add_apply, add_mul, add_zsmul]
    · simp [hji]
  | node _ _ => simp

theorem aspectDivisor_add (S : EllipticChainSpec hE p q e g hF)
    (D₁ D₂ : Divisor (LaurentSeries K) F) (i : Fin g) :
    S.aspectDivisor (D₁ + D₂) i = S.aspectDivisor D₁ i + S.aspectDivisor D₂ i := by
  simp only [aspectDivisor, S.smoothPart_add, S.leftDeg_add, S.rightDeg_add, add_zsmul]
  abel

/-- Explicit coefficient of `aspectDivisor S D i` at any place `P : Place K E`. -/
theorem aspectDivisor_apply (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) (P : Place K E) :
    S.aspectDivisor D i P =
      sumWhere D.support (fun Q ↦ S.spec Q = .smooth i P) (fun Q ↦ D Q * (Q.degree : ℤ)) +
      (by classical exact if P = p then S.leftDeg D i else 0) +
      (by classical exact if P = q then S.rightDeg D i else 0) := by
  classical
  simp only [aspectDivisor, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    sumWhere_eq_sum_filter]
  have hofp : WeilDivisor.ofPoint p P = if P = p then 1 else 0 := by
    by_cases h : P = p
    · subst h; simp only [↓reduceIte]; exact WeilDivisor.coeff_ofPoint_self P
    · simp only [h, ↓reduceIte]; exact WeilDivisor.coeff_ofPoint_of_ne h
  have hofq : WeilDivisor.ofPoint q P = if P = q then 1 else 0 := by
    by_cases h : P = q
    · subst h; simp only [↓reduceIte]; exact WeilDivisor.coeff_ofPoint_self P
    · simp only [h, ↓reduceIte]; exact WeilDivisor.coeff_ofPoint_of_ne h
  rw [hofp, hofq]
  have hsm : S.smoothPart D i P =
      ∑ Q ∈ D.support with S.spec Q = .smooth i P, D Q * (Q.degree : ℤ) := by
    simp only [smoothPart, Finsupp.finsetSum_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    cases hspec : S.spec Q with
    | smooth j P' =>
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Finsupp.smul_apply, smul_eq_mul]
        by_cases hPP : P' = P
        · subst hPP
          have h1 : WeilDivisor.ofPoint P' P' = 1 := WeilDivisor.coeff_ofPoint_self P'
          simp [h1]
        · have h1 : WeilDivisor.ofPoint P' P = 0 := WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPP)
          have hne : ¬ (ChainSpecialPoint.smooth j P' = ChainSpecialPoint.smooth j P) := fun h ↦
            hPP (ChainSpecialPoint.smooth.inj h).2
          simp [h1, hne]
      · have hne : ¬ (ChainSpecialPoint.smooth j P' = ChainSpecialPoint.smooth i P) := fun h ↦
          hji (ChainSpecialPoint.smooth.inj h).1
        simp [hji, hne]
    | node _ _ => simp
  rw [hsm]; split_ifs <;> simp

/-- Every `i`-th aspect divisor `D^{(i)}` has the same degree as `D`. -/
theorem degree_aspectDivisor (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) :
    Divisor.degree (S.aspectDivisor D i) = Divisor.degree D := by
  classical
  have hdeg1 : ∀ P : Place K E, (P.degree : ℤ) = 1 := fun P ↦ by
    exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  have hdeg_pt : ∀ (P : Place K E) (n : ℤ),
      Divisor.degree (n • WeilDivisor.ofPoint P) = n := fun P n ↦ by
    rw [map_zsmul, Divisor.degree_eq_weightedDegree, WeilDivisor.weightedDegree_ofPoint,
      hdeg1 P, smul_eq_mul, mul_one]
  simp only [aspectDivisor, map_add, hdeg_pt, smoothPart, map_sum]
  have hsm : ∑ Q ∈ D.support, Divisor.degree
      (match S.spec Q with
        | .smooth j P => if j = i then (D Q * (Q.degree : ℤ)) • WeilDivisor.ofPoint P else 0
        | .node _ _ => 0) =
      ∑ Q ∈ D.support, if (match S.spec Q with | .smooth j _ => j = i | .node _ _ => False)
        then D Q * (Q.degree : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    cases S.spec Q with
    | smooth j P =>
      by_cases hji : j = i
      · simp [hji, hdeg_pt]
      · simp [hji]
    | node _ _ => simp
  rw [hsm, leftDeg, rightDeg, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Divisor.degree_eq_sum_support]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  cases hspec : S.spec Q with
  | smooth j P =>
    simp only [isStrictlyLeft, isStrictlyRight]
    rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
    · have hne : j ≠ i := fun h ↦ by omega
      have hng : ¬ i.1 < j.1 := by omega
      simp [hne, hlt, hng]
    · have hj : j = i := Fin.ext heq
      have hnl : ¬ j.1 < i.1 := by omega
      have hng : ¬ i.1 < j.1 := by omega
      simp [hj]
    · have hne : j ≠ i := fun h ↦ by omega
      have hnl : ¬ j.1 < i.1 := by omega
      simp [hne, hnl, hgt]
  | node j hj =>
    simp only [isStrictlyLeft, isStrictlyRight]
    by_cases hlt : j < i.1
    · have hng : ¬ i.1 ≤ j := by omega
      simp [hlt, hng]
    · have hge : i.1 ≤ j := by omega
      simp [hlt, hge]

/-- The aspect divisor of a principal divisor `div(f)` equals `div(lead_i f)` on `E`. -/
theorem aspectDivisor_principal (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {f : F} (hf : f ≠ 0) (i : Fin g) :
    S.aspectDivisor (Divisor.principal hF (Units.mk0 f hf)) i =
      Divisor.principal hE (Units.mk0 (S.lead i f) (S.lead_ne_zero i hf)) := by
  classical
  let Df := Divisor.principal hF (Units.mk0 f hf)
  have hDf_coeff : ∀ Q : Place (LaurentSeries K) F, Df Q = Q.ord f := fun Q ↦
    Divisor.coeff_principal hF (Units.mk0 f hf) Q
  have hdeg1 : ∀ P : Place K E, (P.degree : ℤ) = 1 := fun P ↦ by
    exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  have hsmooth_comp : ∀ (k : ℕ) (hk : k + 1 < g),
      (∑ Q ∈ Df.support with (match S.spec Q with | .smooth j _ => j.1 = k | .node _ _ => False),
        Df Q * (Q.degree : ℤ)) =
      -(if 0 < k then p.ord (S.lead ⟨k, by omega⟩ f) else 0) -
        q.ord (S.lead ⟨k, by omega⟩ f) := by
    intro k hk
    let fk : E := S.lead ⟨k, by omega⟩ f
    have hfk : fk ≠ 0 := S.lead_ne_zero ⟨k, by omega⟩ hf
    let Dfk := Divisor.principal hE (Units.mk0 fk hfk)
    have hDfk_c : ∀ P : Place K E, Dfk P = P.ord fk := fun P ↦
      Divisor.coeff_principal hE (Units.mk0 fk hfk) P
    have hDfk_deg : ∑ P ∈ Dfk.support, P.ord fk = 0 := by
      have h0 := Divisor.degree_principal hE (Units.mk0 fk hfk)
      rw [Divisor.degree_eq_sum_support] at h0
      have h1 : ∑ P ∈ Dfk.support, Dfk P = 0 := by simpa [Dfk, hdeg1] using h0
      exact (Finset.sum_congr rfl fun P _ ↦ (hDfk_c P).symm).trans h1
    let T_Q := Df.support.filter fun Q ↦
      match S.spec Q with | .smooth j _ => j.1 = k | .node _ _ => False
    let T_P : Finset (Place K E) := Dfk.support ∪ T_Q.image fun Q ↦
      match S.spec Q with | .smooth _ P => P | .node _ _ => p
    have hpart : ∑ Q ∈ T_Q, Df Q * (Q.degree : ℤ) =
        ∑ P ∈ T_P, ∑ Q ∈ Df.support with S.spec Q = .smooth ⟨k, by omega⟩ P,
          Df Q * (Q.degree : ℤ) := by
      have hre : ∑ Q ∈ T_Q, Df Q * (Q.degree : ℤ) =
          ∑ Q ∈ Df.support, if Q ∈ T_Q then Df Q * (Q.degree : ℤ) else 0 := by
        dsimp only [T_Q]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        simp [Finset.mem_filter, hQ]
      rw [hre]
      calc ∑ Q ∈ Df.support, (if Q ∈ T_Q then Df Q * (Q.degree : ℤ) else 0)
          = ∑ Q ∈ Df.support, ∑ P ∈ T_P,
              if S.spec Q = .smooth ⟨k, by omega⟩ P then Df Q * (Q.degree : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun Q hQ ↦ ?_
            cases hsp : S.spec Q with
            | node _ _ =>
              have hnot : Q ∉ T_Q := by simp [T_Q, hsp]
              simp [hnot]
            | smooth j P₀ =>
              by_cases hjk : j.1 = k
              · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
                have hmemQ : Q ∈ T_Q := Finset.mem_filter.mpr ⟨hQ, by simp [hsp, hjk]⟩
                have hmemP : P₀ ∈ T_P := Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨Q, hmemQ, by simp [hsp]⟩)
                simp only [hmemQ, ↓reduceIte, hj_eq]
                rw [Finset.sum_eq_single P₀]
                · simp
                · intro P _ hne
                  simp [hne.symm]
                · intro h; exact absurd hmemP h
              · have hnot : Q ∉ T_Q := by simp [T_Q, hsp, hjk]
                simp only [hnot, ↓reduceIte]
                symm; refine Finset.sum_eq_zero fun P _ ↦ ?_
                have : ¬ (ChainSpecialPoint.smooth j P₀ =
                    ChainSpecialPoint.smooth ⟨k, by omega⟩ P) := fun h ↦
                  hjk (congrArg Fin.val (ChainSpecialPoint.smooth.inj h).1)
                simp [this]
        _ = ∑ P ∈ T_P, ∑ Q ∈ Df.support,
              if S.spec Q = .smooth ⟨k, by omega⟩ P then Df Q * (Q.degree : ℤ) else 0 :=
            Finset.sum_comm
        _ = ∑ P ∈ T_P, ∑ Q ∈ Df.support with S.spec Q = .smooth ⟨k, by omega⟩ P,
              Df Q * (Q.degree : ℤ) := by
            refine Finset.sum_congr rfl fun P _ ↦ (Finset.sum_filter _ _).symm
    rw [hpart]
    have hP_eval : ∀ P ∈ T_P,
        (∑ Q ∈ Df.support with S.spec Q = .smooth ⟨k, by omega⟩ P, Df Q * (Q.degree : ℤ)) =
        if P = q ∨ (0 < k ∧ P = p) then 0 else P.ord fk := by
      intro P _
      by_cases hbad : P = q ∨ (0 < k ∧ P = p)
      · simp only [hbad, ↓reduceIte]
        refine Finset.sum_eq_zero fun Q hQ ↦ ?_
        have hsp := (Finset.mem_filter.mp hQ).2
        exfalso
        rcases hbad with hPq | ⟨hkpos, hPp⟩
        · subst P
          rcases S.spec_ne_q Q ⟨k, by omega⟩ q hsp with h1 | h2
          · dsimp at h1; omega
          · exact h2 rfl
        · subst P
          rcases S.spec_ne_p Q ⟨k, by omega⟩ p hsp with h1 | h2
          · dsimp at h1; omega
          · exact h2 rfl
      · simp only [hbad, ↓reduceIte]
        have hp_ok : k = 0 ∨ P ≠ p := by
          by_cases hk0 : k = 0
          · left; exact hk0
          · right; intro hPp; exact hbad (Or.inr ⟨by omega, hPp⟩)
        have hq_ok : k + 1 = g ∨ P ≠ q := Or.inr fun hPq ↦ hbad (Or.inl hPq)
        have h1 := (S.ord_lead_smooth f hf ⟨k, by omega⟩ P hp_ok hq_ok).symm
        simp only [sumWhere_eq_sum_filter] at h1
        have h2 :
            (∑ Q ∈ Df.support with S.spec Q = .smooth ⟨k, by omega⟩ P, Df Q * (Q.degree : ℤ)) =
            ∑ Q ∈ (Divisor.principal hF (Units.mk0 f hf)).support with
              S.spec Q = .smooth ⟨k, by omega⟩ P, Q.ord f * (Q.degree : ℤ) :=
          Finset.sum_congr rfl fun Q _ ↦ by rw [hDf_coeff Q]
        rw [h2, h1]; rfl
    rw [Finset.sum_congr rfl hP_eval]
    have hsum_all : ∑ P ∈ T_P, P.ord fk = 0 := by
      rw [← hDfk_deg]
      symm
      refine Finset.sum_subset Finset.subset_union_left fun P _ hnot ↦ ?_
      rw [← hDfk_c P]; exact Finsupp.notMem_support_iff.mp hnot
    let T_P' := T_P ∪ {p, q}
    have hsum_all' : ∑ P ∈ T_P', P.ord fk = 0 := by
      rw [← hsum_all]
      symm
      refine Finset.sum_subset Finset.subset_union_left fun P _ hnot ↦ ?_
      have : P ∉ Dfk.support := fun hm ↦ hnot (Finset.mem_union_left _ hm)
      rw [← hDfk_c P]; exact Finsupp.notMem_support_iff.mp this
    have hsum_eq' : ∑ P ∈ T_P, (if P = q ∨ (0 < k ∧ P = p) then 0 else P.ord fk) =
        ∑ P ∈ T_P', (if P = q ∨ (0 < k ∧ P = p) then 0 else P.ord fk) := by
      refine Finset.sum_subset Finset.subset_union_left fun P _ hnot ↦ ?_
      split_ifs
      · rfl
      · have : P ∉ Dfk.support := fun hm ↦ hnot (Finset.mem_union_left _ hm)
        rw [← hDfk_c P]; exact Finsupp.notMem_support_iff.mp this
    rw [hsum_eq']
    have hsplit_P : ∑ P ∈ T_P', P.ord fk =
        (∑ P ∈ T_P', if P = q ∨ (0 < k ∧ P = p) then 0 else P.ord fk) +
        (∑ P ∈ T_P', if P = q ∨ (0 < k ∧ P = p) then P.ord fk else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
    have hbad_sum : (∑ P ∈ T_P', if P = q ∨ (0 < k ∧ P = p) then P.ord fk else 0) =
        (if 0 < k then p.ord fk else 0) + q.ord fk := by
      have hp_mem : p ∈ T_P' := Finset.mem_union_right _ (by simp)
      have hq_mem : q ∈ T_P' := Finset.mem_union_right _ (by simp)
      have hrewrite : ∀ P ∈ T_P',
          (if P = q ∨ (0 < k ∧ P = p) then P.ord fk else 0) =
          (if P = p then (if 0 < k then p.ord fk else 0) else 0) +
          (if P = q then q.ord fk else 0) := by
        intro P _
        by_cases hPp : P = p
        · subst hPp; simp [hpq]
        · by_cases hPq : P = q
          · subst hPq; simp [hpq.symm]
          · simp [hPp, hPq]
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib,
        Finset.sum_ite_eq' _ _ _, Finset.sum_ite_eq' _ _ _]
      simp only [hp_mem, hq_mem, ↓reduceIte]
    linarith
  have hleft_eq : ∀ (k : ℕ) (hk : k < g),
      S.leftDeg Df ⟨k, hk⟩ = if 0 < k then p.ord (S.lead ⟨k, hk⟩ f) else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [lt_self_iff_false, ↓reduceIte, leftDeg]
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      exfalso; have hlt := (Finset.mem_filter.mp hQ).2
      cases hsp : S.spec Q <;> simp [hsp, isStrictlyLeft] at hlt
    | succ k ih =>
      intro hk
      have hk_lt : k < g := by omega
      have hdiff : S.leftDeg Df ⟨k + 1, hk⟩ = S.leftDeg Df ⟨k, hk_lt⟩ +
          (∑ Q ∈ Df.support with
            (match S.spec Q with | .smooth j _ => j.1 = k | .node _ _ => False),
            Df Q * (Q.degree : ℤ)) +
          (∑ Q ∈ Df.support with S.spec Q = .node k hk, Df Q * (Q.degree : ℤ)) := by
        simp only [leftDeg, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        cases hsp : S.spec Q with
        | smooth j P =>
          simp only [isStrictlyLeft]
          by_cases h1 : j.1 < k
          · have h2 : j.1 < k + 1 := by omega
            have h3 : j.1 ≠ k := by omega
            simp [h1, h2, h3]
          · by_cases h3 : j.1 = k
            · simp [h3]
            · have hle : ¬ j.1 ≤ k := by omega
              simp [h1, hle, h3]
        | node j hj =>
          simp only [isStrictlyLeft]
          by_cases h1 : j < k
          · have h2 : j < k + 1 := by omega
            have h3 : ¬ (ChainSpecialPoint.node (K := K) (E := E) j hj =
                ChainSpecialPoint.node k hk) := fun h ↦ by
              have := (ChainSpecialPoint.node.inj h); omega
            simp [h1, h2, h3]
          · by_cases h3 : j = k
            · subst h3
              have h2 : j < j + 1 := by omega
              simp [h2]
            · have h2 : ¬ j < k + 1 := by omega
              have hne : ¬ (ChainSpecialPoint.node (K := K) (E := E) j hj =
                  ChainSpecialPoint.node k hk) := fun h ↦
                h3 (ChainSpecialPoint.node.inj h)
              simp [h1, h2, hne]
      have hnode_k : ∑ Q ∈ Df.support with S.spec Q = .node k hk, Df Q * (Q.degree : ℤ) =
          q.ord (S.lead ⟨k, hk_lt⟩ f) + p.ord (S.lead ⟨k + 1, hk⟩ f) := by
        have h1 := (S.ord_lead_node f hf k hk).symm
        simpa [sumWhere_eq_sum_filter, Df, lead, hDf_coeff] using h1
      rw [hdiff, ih hk_lt, hsmooth_comp k hk, hnode_k]
      simp only [Nat.succ_pos', ↓reduceIte]
      ring
  let fi : E := S.lead i f
  have hfi : fi ≠ 0 := S.lead_ne_zero i hf
  let Dfi := Divisor.principal hE (Units.mk0 fi hfi)
  have hDfi_c : ∀ P : Place K E, Dfi P = P.ord fi := fun P ↦
    Divisor.coeff_principal hE (Units.mk0 fi hfi) P
  have hcoeff_ne_q : ∀ P : Place K E, P ≠ q → S.aspectDivisor Df i P = Dfi P := by
    intro P hPq
    rw [S.aspectDivisor_apply Df i P, hDfi_c P]
    simp only [sumWhere_eq_sum_filter, hPq, ↓reduceIte, add_zero]
    by_cases hPp : P = p
    · subst P
      simp only [↓reduceIte, hleft_eq i.1 i.2]
      by_cases hi0 : i.1 = 0
      · have hnotpos : ¬ 0 < i.1 := by omega
        simp only [hnotpos, ↓reduceIte, add_zero]
        have h1 := (S.ord_lead_smooth f hf i p (Or.inl hi0) (Or.inr hPq)).symm
        simpa [sumWhere_eq_sum_filter, Df, lead, fi, hDf_coeff] using h1
      · have hipos : 0 < i.1 := by omega
        simp only [hipos, ↓reduceIte]
        have hsm0 : (∑ Q ∈ Df.support with S.spec Q = .smooth i p, Df Q * (Q.degree : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun Q hQ ↦ ?_
          exfalso
          rcases S.spec_ne_p Q i p (Finset.mem_filter.mp hQ).2 with h1 | h2
          · exact hi0 h1
          · exact h2 rfl
        rw [hsm0, zero_add]
    · simp only [hPp, ↓reduceIte, add_zero]
      have h1 := (S.ord_lead_smooth f hf i P (Or.inr hPp) (Or.inr hPq)).symm
      simpa [sumWhere_eq_sum_filter, Df, lead, fi, hDf_coeff] using h1
  have hcoeff_q : S.aspectDivisor Df i q = Dfi q := by
    let T := (S.aspectDivisor Df i).support ∪ Dfi.support ∪ {q}
    have hdegL : ∑ P ∈ T, S.aspectDivisor Df i P = 0 := by
      have h0 : Divisor.degree (S.aspectDivisor Df i) = 0 := by
        rw [S.degree_aspectDivisor Df i]
        exact Divisor.degree_principal hF (Units.mk0 f hf)
      rw [Divisor.degree_eq_sum_support] at h0
      have h1 : ∑ P ∈ (S.aspectDivisor Df i).support, S.aspectDivisor Df i P = 0 := by
        simpa [hdeg1] using h0
      rw [← h1]
      symm
      exact Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        fun P _ hnot ↦ Finsupp.notMem_support_iff.mp hnot
    have hdegR : ∑ P ∈ T, Dfi P = 0 := by
      have h0 := Divisor.degree_principal hE (Units.mk0 fi hfi)
      rw [Divisor.degree_eq_sum_support] at h0
      have h1 : ∑ P ∈ Dfi.support, Dfi P = 0 := by simpa [hdeg1] using h0
      rw [← h1]
      symm
      exact Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
        fun P _ hnot ↦ Finsupp.notMem_support_iff.mp hnot
    have hq_mem : q ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self q)
    rw [← Finset.add_sum_erase _ _ hq_mem] at hdegL hdegR
    have herase : ∑ P ∈ T.erase q, S.aspectDivisor Df i P = ∑ P ∈ T.erase q, Dfi P :=
      Finset.sum_congr rfl fun P hP ↦ hcoeff_ne_q P (Finset.ne_of_mem_erase hP)
    linarith
  ext P
  by_cases hPq : P = q
  · subst hPq; exact hcoeff_q
  · exact hcoeff_ne_q P hPq

/-- If `f ∈ L(D) \ {0}` on `F`, then `lead_i f ∈ L(D^{(i)})` on `E`. -/
theorem lead_mem_aspectDivisor (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {D : Divisor (LaurentSeries K) F} {f : F} (hf : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    (i : Fin g) :
    S.lead i f ∈ riemannRochSpace (S.aspectDivisor D i) := by
  classical
  rw [mem_riemannRochSpace_iff_neg_le_ord (S.lead_ne_zero i hf)]
  intro P
  have hord_f : ∀ Q : Place (LaurentSeries K) F, 0 ≤ Q.ord f + D Q := fun Q ↦ by
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf).mp hfD Q
    change -D Q ≤ Q.ord f at h1; linarith
  have hsum : (Divisor.principal hE (Units.mk0 (S.lead i f) (S.lead_ne_zero i hf)) +
      S.aspectDivisor D i) P = S.aspectDivisor (Divisor.principal hF (Units.mk0 f hf) + D) i P := by
    rw [← S.aspectDivisor_principal hpq hf i, ← S.aspectDivisor_add]
  have hnonneg : 0 ≤ S.aspectDivisor (Divisor.principal hF (Units.mk0 f hf) + D) i P := by
    rw [S.aspectDivisor_apply _ i P]
    simp only [sumWhere_eq_sum_filter]
    have hterm : ∀ Q : Place (LaurentSeries K) F,
        0 ≤ (Divisor.principal hF (Units.mk0 f hf) + D) Q * (Q.degree : ℤ) := fun Q ↦ by
      have h1 : (Divisor.principal hF (Units.mk0 f hf) + D) Q = Q.ord f + D Q := by
        change (Divisor.principal hF (Units.mk0 f hf)).coeff Q + D Q = Q.ord f + D Q
        rw [Divisor.coeff_principal hF (Units.mk0 f hf) Q]; rfl
      rw [h1]; exact mul_nonneg (hord_f Q) (Nat.cast_nonneg _)
    have h1 : 0 ≤ ∑ Q ∈ (Divisor.principal hF (Units.mk0 f hf) + D).support with
        S.spec Q = .smooth i P, (Divisor.principal hF (Units.mk0 f hf) + D) Q * (Q.degree : ℤ) :=
      Finset.sum_nonneg fun Q _ ↦ hterm Q
    have h2 : 0 ≤ if P = p then S.leftDeg (Divisor.principal hF (Units.mk0 f hf) + D) i else 0 := by
      split_ifs
      · exact Finset.sum_nonneg fun Q _ ↦ hterm Q
      · exact le_rfl
    have h3 : 0 ≤ if P = q then
        S.rightDeg (Divisor.principal hF (Units.mk0 f hf) + D) i else 0 := by
      split_ifs
      · exact Finset.sum_nonneg fun Q _ ↦ hterm Q
      · exact le_rfl
    linarith
  rw [← hsum] at hnonneg
  have hval : (Divisor.principal hE (Units.mk0 (S.lead i f) (S.lead_ne_zero i hf)) +
      S.aspectDivisor D i) P = P.ord (S.lead i f) + (S.aspectDivisor D i).coeff P := by
    change (Divisor.principal hE (Units.mk0 (S.lead i f) (S.lead_ne_zero i hf))).coeff P +
      (S.aspectDivisor D i).coeff P = _
    rw [Divisor.coeff_principal hE (Units.mk0 (S.lead i f) (S.lead_ne_zero i hf)) P]; rfl
  rw [hval] at hnonneg
  linarith

/-- Vanishing order at `p` of a section `u ∈ L(D^{(i)}) \ {0}` relative to `D^{(i)}`. -/
noncomputable def vanishP (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) (u : E) : ℤ :=
  p.ord u + S.aspectDivisor D i p

/-- Vanishing order at `q` of a section `u ∈ L(D^{(i)}) \ {0}` relative to `D^{(i)}`. -/
noncomputable def vanishQ (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) (u : E) : ℤ :=
  q.ord u + S.aspectDivisor D i q

/-- Definitional equation for `vanishP`. -/
theorem vanishP_def (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) (u : E) :
    S.vanishP D i u = p.ord u + S.aspectDivisor D i p := rfl

/-- Definitional equation for `vanishQ`. -/
theorem vanishQ_def (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) (u : E) :
    S.vanishQ D i u = q.ord u + S.aspectDivisor D i q := rfl

/-- Cumulative tropical slope offset `κ_i(D) : ℚ` along the elliptic chain (`κ_0 = 0`, and
`κ_{i+1} - κ_i = e * (deg D - leftDeg D (i+1)) + ∑_{Q ⇝ node i} D Q * Q.deg * nodePos i Q`). -/
noncomputable def kappaAux (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) : (k : ℕ) → k < g → ℚ
  | 0, _ => 0
  | k + 1, hk =>
    S.kappaAux D k (by omega) +
      (e : ℚ) * ((Divisor.degree D - S.leftDeg D ⟨k + 1, hk⟩ : ℤ) : ℚ) +
      sumWhere D.support (fun Q ↦ S.spec Q = .node k hk)
        (fun Q ↦ ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q)

/-- Cumulative tropical slope offset `κ_i(D)` indexed by `i : Fin g`. -/
noncomputable def kappa (S : EllipticChainSpec hE p q e g hF)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) : ℚ :=
  S.kappaAux D i.1 i.2

theorem kappa_zero (S : EllipticChainSpec hE p q e g hF) (D : Divisor (LaurentSeries K) F) :
    S.kappa D ⟨0, S.hg⟩ = 0 := rfl

theorem kappa_succ (S : EllipticChainSpec hE p q e g hF) (D : Divisor (LaurentSeries K) F)
    (k : ℕ) (hk : k + 1 < g) :
    S.kappa D ⟨k + 1, hk⟩ - S.kappa D ⟨k, by omega⟩ =
      (e : ℚ) * ((Divisor.degree D - S.leftDeg D ⟨k + 1, hk⟩ : ℤ) : ℚ) +
      sumWhere D.support (fun Q ↦ S.spec Q = .node k hk)
        (fun Q ↦ ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) := by
  simp only [kappa, kappaAux]; ring

theorem kappa_add (S : EllipticChainSpec hE p q e g hF)
    (D₁ D₂ : Divisor (LaurentSeries K) F) (i : Fin g) :
    S.kappa (D₁ + D₂) i = S.kappa D₁ i + S.kappa D₂ i := by
  classical
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [kappa, kappaAux]
  | succ k ih =>
    have h1 := S.kappa_succ (D₁ + D₂) k hk
    have h2 := S.kappa_succ D₁ k hk
    have h3 := S.kappa_succ D₂ k hk
    simp only [sumWhere_eq_sum_filter] at h1 h2 h3
    have hih := ih (by omega)
    let T := D₁.support ∪ D₂.support
    have hnode : (∑ Q ∈ (D₁ + D₂).support with S.spec Q = .node k hk,
          (((D₁ + D₂) Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) =
        (∑ Q ∈ D₁.support with S.spec Q = .node k hk,
          ((D₁ Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) +
        (∑ Q ∈ D₂.support with S.spec Q = .node k hk,
          ((D₂ Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) := by
      let φ : Place (LaurentSeries K) F → ℤ → ℚ := fun Q n ↦
        ((n * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q
      have hφ0 : ∀ Q, φ Q 0 = 0 := fun Q ↦ by simp [φ]
      rw [sum_filter_support_eq (D₁ + D₂) _ Finsupp.support_add φ hφ0,
        sum_filter_support_eq D₁ _ Finset.subset_union_left φ hφ0,
        sum_filter_support_eq D₂ _ Finset.subset_union_right φ hφ0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      simp only [φ, Finsupp.coe_add, Pi.add_apply]; push_cast; ring
    have hld := S.leftDeg_add D₁ D₂ ⟨k + 1, hk⟩
    have hdg : Divisor.degree (D₁ + D₂) = Divisor.degree D₁ + Divisor.degree D₂ := map_add _ _ _
    have hcast : ((Divisor.degree (D₁ + D₂) - S.leftDeg (D₁ + D₂) ⟨k + 1, hk⟩ : ℤ) : ℚ) =
        ((Divisor.degree D₁ - S.leftDeg D₁ ⟨k + 1, hk⟩ : ℤ) : ℚ) +
        ((Divisor.degree D₂ - S.leftDeg D₂ ⟨k + 1, hk⟩ : ℤ) : ℚ) := by
      rw [hdg, hld]; push_cast; ring
    have h1' : S.kappa (D₁ + D₂) ⟨k + 1, hk⟩ = S.kappa (D₁ + D₂) ⟨k, by omega⟩ +
        ((e : ℚ) * ((Divisor.degree (D₁ + D₂) - S.leftDeg (D₁ + D₂) ⟨k + 1, hk⟩ : ℤ) : ℚ) +
        ∑ Q ∈ (D₁ + D₂).support with S.spec Q = .node k hk,
          (((D₁ + D₂) Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) :=
      eq_add_of_sub_eq' h1
    have h2' : S.kappa D₁ ⟨k + 1, hk⟩ = S.kappa D₁ ⟨k, by omega⟩ +
        ((e : ℚ) * ((Divisor.degree D₁ - S.leftDeg D₁ ⟨k + 1, hk⟩ : ℤ) : ℚ) +
        ∑ Q ∈ D₁.support with S.spec Q = .node k hk,
          ((D₁ Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) :=
      eq_add_of_sub_eq' h2
    have h3' : S.kappa D₂ ⟨k + 1, hk⟩ = S.kappa D₂ ⟨k, by omega⟩ +
        ((e : ℚ) * ((Divisor.degree D₂ - S.leftDeg D₂ ⟨k + 1, hk⟩ : ℤ) : ℚ) +
        ∑ Q ∈ D₂.support with S.spec Q = .node k hk,
          ((D₂ Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) :=
      eq_add_of_sub_eq' h3
    rw [h1', h2', h3', hih, hcast, hnode]; ring

/-- **Lower tropical slope bound**: for `f ∈ L(D) \ {0}` and `k + 1 < g`,
`e * (deg D - α_D(k + 1, lead_{k+1} f)) ≤ (v_{k+1}(f) + κ_{k+1}(D)) - (v_k(f) + κ_k(D))`. -/
theorem slope_lower_bound (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {D : Divisor (LaurentSeries K) F} {f : F} (hf : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    (k : ℕ) (hk : k + 1 < g) :
    (e : ℚ) * ((Divisor.degree D - S.vanishP D ⟨k + 1, hk⟩ (S.lead ⟨k + 1, hk⟩ f) : ℤ) : ℚ) ≤
      ((S.ordT ⟨k + 1, hk⟩ f : ℚ) + S.kappa D ⟨k + 1, hk⟩) -
        ((S.ordT ⟨k, by omega⟩ f : ℚ) + S.kappa D ⟨k, by omega⟩) := by
  classical
  have hord := S.order_sub_order f hf k hk
  have hkap := S.kappa_succ D k hk
  simp only [sumWhere_eq_sum_filter] at hord hkap
  have hDp : S.aspectDivisor D ⟨k + 1, hk⟩ p = S.leftDeg D ⟨k + 1, hk⟩ := by
    rw [S.aspectDivisor_apply D ⟨k + 1, hk⟩ p]
    simp only [sumWhere_eq_sum_filter, hpq, ↓reduceIte, add_zero]
    have hsm0 : (∑ Q ∈ D.support with S.spec Q = .smooth ⟨k + 1, hk⟩ p, D Q * (Q.degree : ℤ)) =
        0 := by
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      exfalso
      rcases S.spec_ne_p Q ⟨k + 1, hk⟩ p (Finset.mem_filter.mp hQ).2 with h1 | h2
      · simp at h1
      · exact h2 rfl
    rw [hsm0, zero_add]
  let Df := Divisor.principal hF (Units.mk0 f hf)
  have hDf_c : ∀ Q : Place (LaurentSeries K) F, Df Q = Q.ord f := fun Q ↦
    Divisor.coeff_principal hF (Units.mk0 f hf) Q
  let T := Df.support ∪ D.support
  let φ : Place (LaurentSeries K) F → ℤ → ℚ := fun Q n ↦
    ((n * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q
  have hφ0 : ∀ Q, φ Q 0 = 0 := fun Q ↦ by simp [φ]
  have hsum_nonneg : 0 ≤ (∑ Q ∈ Df.support with S.spec Q = .node k hk,
      ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) +
      (∑ Q ∈ D.support with S.spec Q = .node k hk,
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) := by
    have h1 : (∑ Q ∈ Df.support with S.spec Q = .node k hk,
        ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) =
        ∑ Q ∈ T with S.spec Q = .node k hk, φ Q (Df Q) := by
      have h0 : (∑ Q ∈ Df.support with S.spec Q = .node k hk,
          ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) =
          ∑ Q ∈ Df.support with S.spec Q = .node k hk, φ Q (Df Q) :=
        Finset.sum_congr rfl fun Q _ ↦ by simp only [φ, hDf_c Q]
      rw [h0]; exact sum_filter_support_eq Df _ Finset.subset_union_left φ hφ0
    have h2 : (∑ Q ∈ D.support with S.spec Q = .node k hk,
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) =
        ∑ Q ∈ T with S.spec Q = .node k hk, φ Q (D Q) :=
      sum_filter_support_eq D _ Finset.subset_union_right φ hφ0
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun Q hQ ↦ ?_
    have hsp := (Finset.mem_filter.mp hQ).2
    have hpos : (0 : ℚ) < S.nodePos k hk Q := S.nodePos_pos k hk Q hsp
    have hord_f : 0 ≤ Q.ord f + D Q := by
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf).mp hfD Q
      change -D Q ≤ Q.ord f at h1; linarith
    have hadd : φ Q (Df Q) + φ Q (D Q) =
        (((Q.ord f + D Q) * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q := by
      dsimp only [φ]; rw [hDf_c Q]; push_cast; ring
    rw [hadd]
    exact mul_nonneg (by exact_mod_cast mul_nonneg hord_f (Nat.cast_nonneg _)) hpos.le
  dsimp only [Df] at hsum_nonneg
  simp only [vanishP, hDp, ordT, lead] at *
  push_cast at hord hsum_nonneg hkap ⊢
  linarith

/-- **Upper tropical slope bound**: for `f ∈ L(D) \ {0}` and `k + 1 < g`,
`(v_{k+1}(f) + κ_{k+1}(D)) - (v_k(f) + κ_k(D)) ≤ e * β_D(k, lead_k f)`. -/
theorem slope_upper_bound (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {D : Divisor (LaurentSeries K) F} {f : F} (hf : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    (k : ℕ) (hk : k + 1 < g) :
    ((S.ordT ⟨k + 1, hk⟩ f : ℚ) + S.kappa D ⟨k + 1, hk⟩) -
      ((S.ordT ⟨k, by omega⟩ f : ℚ) + S.kappa D ⟨k, by omega⟩) ≤
      (e : ℚ) * (S.vanishQ D ⟨k, by omega⟩ (S.lead ⟨k, by omega⟩ f) : ℚ) := by
  classical
  have hord := S.order_sub_order f hf k hk
  have hnode_ord := S.ord_lead_node f hf k hk
  have hkap := S.kappa_succ D k hk
  simp only [sumWhere_eq_sum_filter] at hord hnode_ord hkap
  have hDq : S.aspectDivisor D ⟨k, by omega⟩ q = S.rightDeg D ⟨k, by omega⟩ := by
    rw [S.aspectDivisor_apply D ⟨k, by omega⟩ q]
    simp only [sumWhere_eq_sum_filter, hpq.symm, ↓reduceIte, add_zero]
    have hsm0 : (∑ Q ∈ D.support with S.spec Q = .smooth ⟨k, by omega⟩ q, D Q * (Q.degree : ℤ)) =
        0 := by
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      exfalso
      rcases S.spec_ne_q Q ⟨k, by omega⟩ q (Finset.mem_filter.mp hQ).2 with h1 | h2
      · dsimp at h1; omega
      · exact h2 rfl
    rw [hsm0, zero_add]
  have hdeg_split : Divisor.degree D - S.leftDeg D ⟨k + 1, hk⟩ =
      S.rightDeg D ⟨k, by omega⟩ -
        ∑ Q ∈ D.support with S.spec Q = .node k hk, D Q * (Q.degree : ℤ) := by
    have hsum : S.leftDeg D ⟨k + 1, hk⟩ + S.rightDeg D ⟨k, by omega⟩ =
        Divisor.degree D + ∑ Q ∈ D.support with S.spec Q = .node k hk, D Q * (Q.degree : ℤ) := by
      rw [leftDeg, rightDeg, Divisor.degree_eq_sum_support, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      cases hsp : S.spec Q with
      | smooth j P =>
        simp only [isStrictlyLeft, isStrictlyRight]
        by_cases h1 : j.1 < k + 1
        · have h2 : ¬ k < j.1 := by omega
          simp [h1, h2]
        · have h2 : k < j.1 := by omega
          simp [h1, h2]
      | node j hj =>
        simp only [isStrictlyLeft, isStrictlyRight]
        rcases lt_trichotomy j k with hlt | heq | hgt
        · have h1 : j < k + 1 := by omega
          have h2 : ¬ k ≤ j := by omega
          have h3 : ¬ (ChainSpecialPoint.node (K := K) (E := E) j hj =
              ChainSpecialPoint.node k hk) := fun h ↦ by
            have := ChainSpecialPoint.node.inj h; omega
          simp [h1, h2, h3]
        · subst heq
          have h1 : j < j + 1 := by omega
          simp [h1]
        · have h1 : ¬ j < k + 1 := by omega
          have h2 : k ≤ j := by omega
          have h3 : ¬ (ChainSpecialPoint.node (K := K) (E := E) j hj =
              ChainSpecialPoint.node k hk) := fun h ↦ by
            have := ChainSpecialPoint.node.inj h; omega
          simp [h1, h2, h3]
    linarith
  let Df := Divisor.principal hF (Units.mk0 f hf)
  have hDf_c : ∀ Q : Place (LaurentSeries K) F, Df Q = Q.ord f := fun Q ↦
    Divisor.coeff_principal hF (Units.mk0 f hf) Q
  let T := Df.support ∪ D.support
  let ψ : Place (LaurentSeries K) F → ℤ → ℚ := fun Q n ↦
    ((n * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)
  have hψ0 : ∀ Q, ψ Q 0 = 0 := fun Q ↦ by simp [ψ]
  have hsum_nonneg : 0 ≤ (∑ Q ∈ Df.support with S.spec Q = .node k hk,
      ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) +
      (∑ Q ∈ D.support with S.spec Q = .node k hk,
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) := by
    have h1 : (∑ Q ∈ Df.support with S.spec Q = .node k hk,
        ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) =
        ∑ Q ∈ T with S.spec Q = .node k hk, ψ Q (Df Q) := by
      have h0 : (∑ Q ∈ Df.support with S.spec Q = .node k hk,
          ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) =
          ∑ Q ∈ Df.support with S.spec Q = .node k hk, ψ Q (Df Q) :=
        Finset.sum_congr rfl fun Q _ ↦ by simp only [ψ, hDf_c Q]
      rw [h0]; exact sum_filter_support_eq Df _ Finset.subset_union_left ψ hψ0
    have h2 : (∑ Q ∈ D.support with S.spec Q = .node k hk,
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) =
        ∑ Q ∈ T with S.spec Q = .node k hk, ψ Q (D Q) :=
      sum_filter_support_eq D _ Finset.subset_union_right ψ hψ0
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun Q hQ ↦ ?_
    have hsp := (Finset.mem_filter.mp hQ).2
    have hlt : S.nodePos k hk Q < (e : ℚ) := S.nodePos_lt k hk Q hsp
    have hord_f : 0 ≤ Q.ord f + D Q := by
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf).mp hfD Q
      change -D Q ≤ Q.ord f at h1; linarith
    have hadd : ψ Q (Df Q) + ψ Q (D Q) =
        (((Q.ord f + D Q) * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q) := by
      dsimp only [ψ]; rw [hDf_c Q]; push_cast; ring
    rw [hadd]
    exact mul_nonneg (by exact_mod_cast mul_nonneg hord_f (Nat.cast_nonneg _)) (by linarith)
  have hsum_f_exp : (∑ Q ∈ Df.support with S.spec Q = .node k hk,
      ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) =
      (e : ℚ) * ((q.ord (S.lead ⟨k, by omega⟩ f) + p.ord (S.lead ⟨k + 1, hk⟩ f) : ℤ) : ℚ) -
      (∑ Q ∈ Df.support with S.spec Q = .node k hk,
        ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) := by
    have h1 : ∀ Q ∈ Df.support.filter (fun Q ↦ S.spec Q = .node k hk),
        ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q) =
        (e : ℚ) * ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) -
        ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q := fun Q _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    exact_mod_cast hnode_ord.symm
  have hsum_D_exp : (∑ Q ∈ D.support with S.spec Q = .node k hk,
      ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q)) =
      (e : ℚ) *
        ((S.rightDeg D ⟨k, by omega⟩ - (Divisor.degree D - S.leftDeg D ⟨k + 1, hk⟩) : ℤ) : ℚ) -
      (∑ Q ∈ D.support with S.spec Q = .node k hk,
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q) := by
    have h1 : ∀ Q ∈ D.support.filter (fun Q ↦ S.spec Q = .node k hk),
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * ((e : ℚ) - S.nodePos k hk Q) =
        (e : ℚ) * ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) -
        ((D Q * (Q.degree : ℤ) : ℤ) : ℚ) * S.nodePos k hk Q := fun Q _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    have h2 : ∑ Q ∈ D.support with S.spec Q = .node k hk, D Q * (Q.degree : ℤ) =
        S.rightDeg D ⟨k, by omega⟩ - (Divisor.degree D - S.leftDeg D ⟨k + 1, hk⟩) := by linarith
    exact_mod_cast h2
  rw [hsum_f_exp, hsum_D_exp] at hsum_nonneg
  dsimp only [Df] at hsum_nonneg
  simp only [vanishQ, hDq, ordT, lead] at *
  push_cast at hord hsum_nonneg hkap ⊢
  linarith

/-- Immediate corollary of the slope sandwich:
`β_D(k, lead_k f) + α_D(k + 1, lead_{k+1} f) ≥ deg D`. -/
theorem vanish_node_jump (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {D : Divisor (LaurentSeries K) F} {f : F} (hf : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    (k : ℕ) (hk : k + 1 < g) :
    Divisor.degree D ≤
      S.vanishQ D ⟨k, by omega⟩ (S.lead ⟨k, by omega⟩ f) +
        S.vanishP D ⟨k + 1, hk⟩ (S.lead ⟨k + 1, hk⟩ f) := by
  have hlo := S.slope_lower_bound hpq hf hfD k hk
  have hhi := S.slope_upper_bound hpq hf hfD k hk
  have hepos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (by have := S.he; omega)
  have hq : ((Divisor.degree D : ℤ) : ℚ) ≤
      ((S.vanishQ D ⟨k, by omega⟩ (S.lead ⟨k, by omega⟩ f) +
        S.vanishP D ⟨k + 1, hk⟩ (S.lead ⟨k + 1, hk⟩ f) : ℤ) : ℚ) := by
    push_cast at hlo hhi ⊢; nlinarith
  exact_mod_cast hq

/-- Vanishing sum bound on `E`: for any nonzero `u ∈ L(D^{(i)})`, both `α_D(i, u)` and
`β_D(i, u)` are nonnegative with `α_D(i, u) + β_D(i, u) ≤ deg D`, and if equality holds then
`D^{(i)} ∼ α_D(i, u) • p + β_D(i, u) • q`. -/
theorem vanishP_add_vanishQ_le (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    (D : Divisor (LaurentSeries K) F) (i : Fin g) {u : E} (hu : u ≠ 0)
    (huD : u ∈ riemannRochSpace (S.aspectDivisor D i)) :
    0 ≤ S.vanishP D i u ∧ 0 ≤ S.vanishQ D i u ∧
      S.vanishP D i u + S.vanishQ D i u ≤ Divisor.degree D ∧
      (S.vanishP D i u + S.vanishQ D i u = Divisor.degree D →
        (Place.orderSystem hE).LinearlyEquivalent (S.aspectDivisor D i)
          (S.vanishP D i u • WeilDivisor.ofPoint p + S.vanishQ D i u • WeilDivisor.ofPoint q)) := by
  classical
  let Ediv : Divisor K E := Divisor.principal hE (Units.mk0 u hu) + S.aspectDivisor D i
  have hE_c : ∀ P : Place K E, Ediv P = P.ord u + S.aspectDivisor D i P := fun P ↦ by
    change (Divisor.principal hE (Units.mk0 u hu)).coeff P + S.aspectDivisor D i P = _
    rw [Divisor.coeff_principal hE (Units.mk0 u hu) P]; rfl
  have hE_nonneg : ∀ P : Place K E, 0 ≤ Ediv P := fun P ↦ by
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hu).mp huD P
    change -(S.aspectDivisor D i P) ≤ P.ord u at h1
    rw [hE_c P]; linarith
  have hEp : Ediv p = S.vanishP D i u := hE_c p
  have hEq : Ediv q = S.vanishQ D i u := hE_c q
  have hdeg1 : ∀ P : Place K E, (P.degree : ℤ) = 1 := fun P ↦ by
    exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  have hE_deg : Divisor.degree Ediv = Divisor.degree D := by
    simp only [Ediv, map_add, Divisor.degree_principal hE, zero_add, S.degree_aspectDivisor]
  let T := Ediv.support ∪ {p, q}
  have hsumT : ∑ P ∈ T, Ediv P = Divisor.degree D := by
    rw [← hE_deg, Divisor.degree_eq_sum_support]
    have h1 : ∑ P ∈ Ediv.support, Ediv P = ∑ P ∈ Ediv.support, Ediv P * (P.degree : ℤ) :=
      Finset.sum_congr rfl fun P _ ↦ by rw [hdeg1 P, mul_one]
    rw [← h1]
    symm
    exact Finset.sum_subset Finset.subset_union_left fun P _ hnot ↦
      Finsupp.notMem_support_iff.mp hnot
  have hpq_sub : ({p, q} : Finset (Place K E)) ⊆ T := Finset.subset_union_right
  have hpq_sum :
      ∑ P ∈ ({p, q} : Finset (Place K E)), Ediv P = S.vanishP D i u + S.vanishQ D i u := by
    rw [Finset.sum_pair hpq, hEp, hEq]
  have hle : S.vanishP D i u + S.vanishQ D i u ≤ Divisor.degree D := by
    rw [← hpq_sum, ← hsumT]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpq_sub fun P _ _ ↦ hE_nonneg P
  refine ⟨hEp ▸ hE_nonneg p, hEq ▸ hE_nonneg q, hle, fun heq ↦ ?_⟩
  have hrem0 : ∑ P ∈ T \ {p, q}, Ediv P = 0 := by
    have hsplit := Finset.sum_sdiff hpq_sub (f := fun P ↦ Ediv P)
    rw [hpq_sum, hsumT, heq] at hsplit; linarith
  have hother0 : ∀ P : Place K E, P ≠ p → P ≠ q → Ediv P = 0 := by
    intro P hPp hPq
    by_cases hPT : P ∈ T
    · have hmem : P ∈ T \ {p, q} := Finset.mem_sdiff.mpr ⟨hPT, by simp [hPp, hPq]⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun Q _ ↦ hE_nonneg Q)).mp hrem0 P hmem
    · exact Finsupp.notMem_support_iff.mp fun h ↦ hPT (Finset.mem_union_left _ h)
  have hEdiv_eq : Ediv = S.vanishP D i u • WeilDivisor.ofPoint p +
      S.vanishQ D i u • WeilDivisor.ofPoint q := by
    ext P
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    by_cases hPp : P = p
    · subst P
      have h1 : (WeilDivisor.ofPoint p).coeff p = 1 := WeilDivisor.coeff_ofPoint_self p
      have h2 : (WeilDivisor.ofPoint q).coeff p = 0 := WeilDivisor.coeff_ofPoint_of_ne hpq
      rw [h1, h2]; change Ediv p = _; rw [hEp]; ring
    · by_cases hPq : P = q
      · subst P
        have h1 : (WeilDivisor.ofPoint p).coeff q = 0 := WeilDivisor.coeff_ofPoint_of_ne hpq.symm
        have h2 : (WeilDivisor.ofPoint q).coeff q = 1 := WeilDivisor.coeff_ofPoint_self q
        rw [h1, h2]; change Ediv q = _; rw [hEq]; ring
      · have h1 : (WeilDivisor.ofPoint p).coeff P = 0 := WeilDivisor.coeff_ofPoint_of_ne hPp
        have h2 : (WeilDivisor.ofPoint q).coeff P = 0 := WeilDivisor.coeff_ofPoint_of_ne hPq
        rw [h1, h2]; change Ediv P = _; rw [hother0 P hPp hPq]; ring
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor]
  refine ⟨Additive.ofMul (Units.mk0 u⁻¹ (inv_ne_zero hu)), ?_⟩
  have hpr : (Place.orderSystem hE).principalDivisor
        (Additive.ofMul (Units.mk0 u⁻¹ (inv_ne_zero hu))) =
      -Divisor.principal hE (Units.mk0 u hu) := by
    ext P
    change ((Place.orderSystem hE).principalDivisor _).coeff P =
      -(Divisor.principal hE (Units.mk0 u hu)).coeff P
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, Place.orderSystem_ord,
      Divisor.coeff_principal]
    exact Place.ord_inv P u
  rw [hpr, ← hEdiv_eq]
  dsimp only [Ediv]; abel

end AspectAndSlope

end EllipticChainSpec

end AlgebraicGeometry
