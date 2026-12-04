module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Stratified Perversities, Complementary Duality, and Point-Closure Krull Dimension

This module develops the order-theoretic and geometric perversity calculus underlying the
Beilinson–Bernstein–Deligne–Gabber theory of perverse sheaves on topological spaces and schemes:

* **Specialization-monotone and specialization-antitone integer functions**:
  On any topological space `S`, `Topology.IsSpecializationMonotone` and
  `Topology.IsSpecializationAntitone` characterize functions `S → ℤ` that increase or decrease
  along specializations `x ⤳ y` (`y ∈ closure {x}`), with closure under pointwise addition,
  lattice `⊔` and `⊓` (`max` and `min`), constants, negation, nonnegative scalar multiples, and
  precomposition with continuous maps.
* **Dual, complementary, and middle perversities**:
  Relative to `d : S → ℤ`, `Topology.dualPerversity d p` (`s ↦ -d s - p s`) defines an involutive
  order-reversing isomorphism `Topology.dualPerversityOrderIso d : (S → ℤ) ≃o (S → ℤ)ᵒᵈ` with
  self-duality `Topology.dualPerversity d p = p ↔ ∀ s, 2 * p s = -d s`. A function `p : S → ℤ`
  satisfies `Topology.IsComplementaryPerversity d p` if and only if both `p` and `p^*` are
  specialization-monotone. We define `Topology.lowerMiddlePerversity`,
  `Topology.upperMiddlePerversity`, and `Topology.algMiddlePerversity`, prove `(p_{1/2}^-(d))^* =
  p_{1/2}^+(d)` and even self-duality, and establish complementary bounds when `d` is
  specialization-antitone.
* **Schematic point-closure Krull dimension and scheme middle perversity**:
  For a scheme `X` and `x : X`, `AlgebraicGeometry.pointClosureKrullDim X x` is the topological
  Krull dimension `topologicalKrullDim (closure ({x} : Set X))`. We establish `0 ≤ dim_X {x}⁻ ≤
  dim X`, specialization antitonicity, vanishing at closed points, equality with `dim X` at the
  generic point of an irreducible scheme, monotonicity along preimmersions, and exact invariance
  along closed immersions and along open immersions into schemes locally of finite type over a
  field (via `TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType` and
  `TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed`). When
  `topologicalKrullDim X < ⊤` (in particular for quasi-compact schemes locally of finite type over
  a field), `AlgebraicGeometry.pointClosureNatDim X hX : X → ℕ` extracts the exact finite dimension
  without totalized clamping and `AlgebraicGeometry.schemeMiddlePerversity X hX` forms a self-dual
  complementary perversity relative to `fun x ↦ 2 * (pointClosureNatDim X hX x : ℤ)`.
* **Affine-line witnesses**:
  On `𝔸¹_ℚ = Spec(ℚ[X])`, `(X)` has point-closure dimension `0` while `(0)` has point-closure
  dimension `1` and specializes to `(X)`, separating `schemeMiddlePerversity` (`-1 < 0`) from its
  non-monotone negation and witnessing odd-dimension non-self-duality of `lowerMiddlePerversity`.

## Main declarations

* `Topology.IsSpecializationMonotone`, `Topology.IsSpecializationAntitone`:
  specialization-monotone and specialization-antitone integer functions on a topological space.
* `Topology.dualPerversity`, `Topology.dualPerversityOrderIso`,
  `Topology.dualPerversity_dualPerversity`, `Topology.dualPerversity_eq_self_iff`:
  involutive order-reversing perversity duality and its self-duality characterization.
* `Topology.IsComplementaryPerversity`,
  `Topology.isComplementaryPerversity_iff_monotone_and_dual`,
  `Topology.IsComplementaryPerversity.dualPerversity`:
  complementary perversities and their monotone-dual characterization.
* `Topology.lowerMiddlePerversity`, `Topology.upperMiddlePerversity`,
  `Topology.algMiddlePerversity`, `Topology.dualPerversity_lowerMiddlePerversity`,
  `Topology.dualPerversity_lowerMiddlePerversity_eq_self_iff`,
  `Topology.IsSpecializationAntitone.isComplementaryPerversity_lowerMiddlePerversity`,
  `Topology.IsSpecializationAntitone.isComplementaryPerversity_upperMiddlePerversity`,
  `Topology.IsSpecializationAntitone.isComplementaryPerversity_algMiddlePerversity`,
  `Topology.dualPerversity_two_smul_algMiddlePerversity`:
  lower, upper, and algebraic middle perversities, duality exchange, even self-duality, and
  complementary bounds.
* `AlgebraicGeometry.pointClosureKrullDim`,
  `AlgebraicGeometry.pointClosureKrullDim_nonneg`,
  `AlgebraicGeometry.pointClosureKrullDim_le_topologicalKrullDim`,
  `AlgebraicGeometry.pointClosureKrullDim_anti_of_specializes`,
  `AlgebraicGeometry.pointClosureKrullDim_eq_zero_of_isClosed`,
  `AlgebraicGeometry.pointClosureKrullDim_genericPoint`:
  schematic point-closure Krull dimension and its basic bounds.
* `AlgebraicGeometry.pointClosureKrullDim_le_of_isPreimmersion`,
  `AlgebraicGeometry.pointClosureKrullDim_eq_of_isClosedImmersion`,
  `AlgebraicGeometry.pointClosureKrullDim_eq_of_isOpenImmersion`,
  `AlgebraicGeometry.pointClosureKrullDim_eq_of_isOpenImmersion_of_compactSpace`:
  immersion monotonicity and closed/open immersion invariance.
* `AlgebraicGeometry.pointClosureNatDim`, `AlgebraicGeometry.coe_pointClosureNatDim`,
  `AlgebraicGeometry.schemeMiddlePerversity`,
  `AlgebraicGeometry.isSpecializationAntitone_pointClosureNatDim`,
  `AlgebraicGeometry.isComplementaryPerversity_schemeMiddlePerversity`,
  `AlgebraicGeometry.dualPerversity_schemeMiddlePerversity`,
  `AlgebraicGeometry.topologicalKrullDim_lt_top_of_locallyOfFiniteType`,
  `AlgebraicGeometry.isComplementaryPerversity_schemeMiddlePerversity_of_locallyOfFiniteType`:
  finite-dimension extraction and scheme algebraic middle perversity.
* `AlgebraicGeometry.affineLineRatOrigin`,
  `AlgebraicGeometry.affineLineRatGeneric`,
  `AlgebraicGeometry.nontrivial_specRatPoly`,
  `AlgebraicGeometry.affineLineRatGeneric_specializes_origin`,
  `AlgebraicGeometry.pointClosureKrullDim_affineLineRatOrigin`,
  `AlgebraicGeometry.pointClosureKrullDim_affineLineRatGeneric`,
  `AlgebraicGeometry.schemeMiddlePerversity_affineLineRat_lt`,
  `AlgebraicGeometry.not_isSpecializationMonotone_neg_schemeMiddlePerversity_affineLineRat`,
  `AlgebraicGeometry.dualPerversity_lowerMiddlePerversity_const_one_ne`:
  concrete `𝔸¹_ℚ` point-closure and perversity sharpness witnesses.
-/

public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Order Polynomial

universe u

/-! ### Stratified perversities and complementary duality on topological spaces -/

namespace Topology

section TopologicalSpace

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A function `p : S → ℤ` on a topological space is *specialization-monotone* if `p x ≤ p y`
whenever `x` specializes to `y` (`x ⤳ y`). -/
def IsSpecializationMonotone (p : S → ℤ) : Prop :=
  ∀ ⦃x y : S⦄, x ⤳ y → p x ≤ p y

/-- Unfolded definition of `Topology.IsSpecializationMonotone`. -/
theorem isSpecializationMonotone_def (p : S → ℤ) :
    IsSpecializationMonotone p = ∀ ⦃x y : S⦄, x ⤳ y → p x ≤ p y := by
  rfl

/-- Characterization of `Topology.IsSpecializationMonotone p`: `p x ≤ p y` for every
specialization `x ⤳ y` in `S`. -/
@[grind =]
theorem isSpecializationMonotone_iff {p : S → ℤ} :
    IsSpecializationMonotone p ↔ ∀ ⦃x y : S⦄, x ⤳ y → p x ≤ p y := by
  rfl

/-- A function `q : S → ℤ` on a topological space is *specialization-antitone* if `q y ≤ q x`
whenever `x` specializes to `y` (`x ⤳ y`). -/
def IsSpecializationAntitone (q : S → ℤ) : Prop :=
  ∀ ⦃x y : S⦄, x ⤳ y → q y ≤ q x

/-- Unfolded definition of `Topology.IsSpecializationAntitone`. -/
theorem isSpecializationAntitone_def (q : S → ℤ) :
    IsSpecializationAntitone q = ∀ ⦃x y : S⦄, x ⤳ y → q y ≤ q x := by
  rfl

/-- Characterization of `Topology.IsSpecializationAntitone q`: `q y ≤ q x` for every
specialization `x ⤳ y` in `S`. -/
@[grind =]
theorem isSpecializationAntitone_iff {q : S → ℤ} :
    IsSpecializationAntitone q ↔ ∀ ⦃x y : S⦄, x ⤳ y → q y ≤ q x := by
  rfl

/-- Negation exchanges specialization-monotone and specialization-antitone functions. -/
@[simp, grind =]
theorem isSpecializationMonotone_neg_iff {q : S → ℤ} :
    IsSpecializationMonotone (-q) ↔ IsSpecializationAntitone q := by
  simp only [isSpecializationMonotone_iff, isSpecializationAntitone_iff, Pi.neg_apply,
    neg_le_neg_iff]

/-- Negation exchanges specialization-antitone and specialization-monotone functions. -/
@[simp, grind =]
theorem isSpecializationAntitone_neg_iff {p : S → ℤ} :
    IsSpecializationAntitone (-p) ↔ IsSpecializationMonotone p := by
  simp only [isSpecializationAntitone_iff, isSpecializationMonotone_iff, Pi.neg_apply,
    neg_le_neg_iff]

/-- Constant integer functions are specialization-monotone. -/
@[simp]
theorem isSpecializationMonotone_const (c : ℤ) :
    IsSpecializationMonotone (Function.const S c) :=
  fun _ _ _ ↦ le_rfl

/-- Constant integer functions are specialization-antitone. -/
@[simp]
theorem isSpecializationAntitone_const (c : ℤ) :
    IsSpecializationAntitone (Function.const S c) :=
  fun _ _ _ ↦ le_rfl

/-- Pointwise sums of specialization-monotone functions are specialization-monotone. -/
theorem IsSpecializationMonotone.add {p₁ p₂ : S → ℤ}
    (hp₁ : IsSpecializationMonotone p₁) (hp₂ : IsSpecializationMonotone p₂) :
    IsSpecializationMonotone (p₁ + p₂) :=
  fun _ _ hxy ↦ add_le_add (hp₁ hxy) (hp₂ hxy)

/-- Pointwise sums of specialization-antitone functions are specialization-antitone. -/
theorem IsSpecializationAntitone.add {q₁ q₂ : S → ℤ}
    (hq₁ : IsSpecializationAntitone q₁) (hq₂ : IsSpecializationAntitone q₂) :
    IsSpecializationAntitone (q₁ + q₂) :=
  fun _ _ hxy ↦ add_le_add (hq₁ hxy) (hq₂ hxy)

/-- Pointwise suprema (`⊔` / `max`) of specialization-monotone functions are
specialization-monotone. -/
theorem IsSpecializationMonotone.sup {p₁ p₂ : S → ℤ}
    (hp₁ : IsSpecializationMonotone p₁) (hp₂ : IsSpecializationMonotone p₂) :
    IsSpecializationMonotone (p₁ ⊔ p₂) :=
  fun _ _ hxy ↦ sup_le_sup (hp₁ hxy) (hp₂ hxy)

/-- Pointwise infima (`⊓` / `min`) of specialization-monotone functions are
specialization-monotone. -/
theorem IsSpecializationMonotone.inf {p₁ p₂ : S → ℤ}
    (hp₁ : IsSpecializationMonotone p₁) (hp₂ : IsSpecializationMonotone p₂) :
    IsSpecializationMonotone (p₁ ⊓ p₂) :=
  fun _ _ hxy ↦ inf_le_inf (hp₁ hxy) (hp₂ hxy)

/-- Pointwise `max` of specialization-monotone functions is specialization-monotone. -/
theorem IsSpecializationMonotone.max {p₁ p₂ : S → ℤ}
    (hp₁ : IsSpecializationMonotone p₁) (hp₂ : IsSpecializationMonotone p₂) :
    IsSpecializationMonotone (fun s ↦ max (p₁ s) (p₂ s)) :=
  hp₁.sup hp₂

/-- Pointwise `min` of specialization-monotone functions is specialization-monotone. -/
theorem IsSpecializationMonotone.min {p₁ p₂ : S → ℤ}
    (hp₁ : IsSpecializationMonotone p₁) (hp₂ : IsSpecializationMonotone p₂) :
    IsSpecializationMonotone (fun s ↦ min (p₁ s) (p₂ s)) :=
  hp₁.inf hp₂

/-- Pointwise suprema (`⊔` / `max`) of specialization-antitone functions are
specialization-antitone. -/
theorem IsSpecializationAntitone.sup {q₁ q₂ : S → ℤ}
    (hq₁ : IsSpecializationAntitone q₁) (hq₂ : IsSpecializationAntitone q₂) :
    IsSpecializationAntitone (q₁ ⊔ q₂) :=
  fun _ _ hxy ↦ sup_le_sup (hq₁ hxy) (hq₂ hxy)

/-- Pointwise infima (`⊓` / `min`) of specialization-antitone functions are
specialization-antitone. -/
theorem IsSpecializationAntitone.inf {q₁ q₂ : S → ℤ}
    (hq₁ : IsSpecializationAntitone q₁) (hq₂ : IsSpecializationAntitone q₂) :
    IsSpecializationAntitone (q₁ ⊓ q₂) :=
  fun _ _ hxy ↦ inf_le_inf (hq₁ hxy) (hq₂ hxy)

/-- Pointwise `max` of specialization-antitone functions is specialization-antitone. -/
theorem IsSpecializationAntitone.max {q₁ q₂ : S → ℤ}
    (hq₁ : IsSpecializationAntitone q₁) (hq₂ : IsSpecializationAntitone q₂) :
    IsSpecializationAntitone (fun s ↦ max (q₁ s) (q₂ s)) :=
  hq₁.sup hq₂

/-- Pointwise `min` of specialization-antitone functions is specialization-antitone. -/
theorem IsSpecializationAntitone.min {q₁ q₂ : S → ℤ}
    (hq₁ : IsSpecializationAntitone q₁) (hq₂ : IsSpecializationAntitone q₂) :
    IsSpecializationAntitone (fun s ↦ min (q₁ s) (q₂ s)) :=
  hq₁.inf hq₂

/-- Nonnegative integer scalar multiples preserve specialization monotonicity. -/
theorem IsSpecializationMonotone.nsmul {p : S → ℤ} (n : ℕ) (hp : IsSpecializationMonotone p) :
    IsSpecializationMonotone (n • p) :=
  fun _ _ hxy ↦ smul_le_smul_of_nonneg_left (hp hxy) n.zero_le

/-- Nonnegative integer scalar multiples preserve specialization antitonicity. -/
theorem IsSpecializationAntitone.nsmul {q : S → ℤ} (n : ℕ) (hq : IsSpecializationAntitone q) :
    IsSpecializationAntitone (n • q) :=
  fun _ _ hxy ↦ smul_le_smul_of_nonneg_left (hq hxy) n.zero_le

/-- Precomposing a specialization-monotone function with a continuous map preserves specialization
monotonicity. -/
theorem IsSpecializationMonotone.comp_continuous {p : T → ℤ} (hp : IsSpecializationMonotone p)
    {f : S → T} (hf : Continuous f) :
    IsSpecializationMonotone (p ∘ f) :=
  fun _ _ hxy ↦ hp (hxy.map hf)

/-- Precomposing a specialization-antitone function with a continuous map preserves specialization
antitonicity. -/
theorem IsSpecializationAntitone.comp_continuous {q : T → ℤ} (hq : IsSpecializationAntitone q)
    {f : S → T} (hf : Continuous f) :
    IsSpecializationAntitone (q ∘ f) :=
  fun _ _ hxy ↦ hq (hxy.map hf)

end TopologicalSpace

section DualAndMiddlePerversity

variable {S : Type*}

/-- The *dual perversity* `p^*` of `p : S → ℤ` relative to a dimension function `d : S → ℤ`,
given pointwise by `p^*(s) = -d(s) - p(s)`. -/
def dualPerversity (d p : S → ℤ) : S → ℤ :=
  fun s ↦ -d s - p s

/-- Unfolded definition of `Topology.dualPerversity`. -/
theorem dualPerversity_def (d p : S → ℤ) :
    dualPerversity d p = fun s ↦ -d s - p s := by
  rfl

/-- Pointwise evaluation of `Topology.dualPerversity`: `dualPerversity d p s = -d s - p s`. -/
@[simp, grind =]
theorem dualPerversity_apply (d p : S → ℤ) (s : S) :
    dualPerversity d p s = -d s - p s := by
  rfl

/-- Perversity duality `(p^*)^* = p` is an involution for any dimension function `d : S → ℤ`. -/
@[simp, grind =]
theorem dualPerversity_dualPerversity (d p : S → ℤ) :
    dualPerversity d (dualPerversity d p) = p := by
  ext s
  simp only [dualPerversity_apply]
  omega

/-- Perversity duality reverses pointwise inequalities: `p₁^* ≤ p₂^* ↔ p₂ ≤ p₁`. -/
@[simp]
theorem dualPerversity_le_dualPerversity_iff {d p₁ p₂ : S → ℤ} :
    dualPerversity d p₁ ≤ dualPerversity d p₂ ↔ p₂ ≤ p₁ := by
  simp only [Pi.le_def, dualPerversity_apply]
  exact forall_congr' fun _ ↦ by omega

/-- Bundled involutive order-reversing isomorphism `(S → ℤ) ≃o (S → ℤ)ᵒᵈ` given by
`Topology.dualPerversity d`. -/
def dualPerversityOrderIso (d : S → ℤ) : (S → ℤ) ≃o (S → ℤ)ᵒᵈ where
  toFun p := OrderDual.toDual (dualPerversity d p)
  invFun p := dualPerversity d (OrderDual.ofDual p)
  left_inv := dualPerversity_dualPerversity d
  right_inv p := by
    change OrderDual.toDual (dualPerversity d (dualPerversity d (OrderDual.ofDual p))) = p
    rw [dualPerversity_dualPerversity, OrderDual.toDual_ofDual]
  map_rel_iff' {p₁ p₂} := by
    change OrderDual.toDual (dualPerversity d p₁) ≤ OrderDual.toDual (dualPerversity d p₂) ↔
      p₁ ≤ p₂
    rw [OrderDual.toDual_le_toDual, dualPerversity_le_dualPerversity_iff]

/-- Underlying function of `Topology.dualPerversityOrderIso`. -/
theorem dualPerversityOrderIso_def (d : S → ℤ) :
    ⇑(dualPerversityOrderIso d) = fun p ↦ OrderDual.toDual (dualPerversity d p) := by
  rfl

/-- Evaluation of `Topology.dualPerversityOrderIso d` at a perversity `p`. -/
@[simp, grind =]
theorem dualPerversityOrderIso_apply (d p : S → ℤ) :
    dualPerversityOrderIso d p = OrderDual.toDual (dualPerversity d p) := by
  rfl

/-- Evaluation of `(Topology.dualPerversityOrderIso d).symm` at an order-dual perversity `p`. -/
@[simp, grind =]
theorem dualPerversityOrderIso_symm_apply (d : S → ℤ) (p : (S → ℤ)ᵒᵈ) :
    (dualPerversityOrderIso d).symm p = dualPerversity d (OrderDual.ofDual p) := by
  rfl

/-- A perversity `p : S → ℤ` is self-dual relative to `d` if and only if `2 * p s = -d s` for
every `s : S`. -/
theorem dualPerversity_eq_self_iff {d p : S → ℤ} :
    dualPerversity d p = p ↔ ∀ s, 2 * p s = -d s := by
  rw [funext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [dualPerversity_apply]
  omega

/-- The *lower middle perversity* `p_{1/2}^-(d)(s) = ⌊-d(s) / 2⌋` relative to `d : S → ℤ`,
implemented via floored integer division `Int.fdiv (-d s) 2`. -/
def lowerMiddlePerversity (d : S → ℤ) : S → ℤ :=
  fun s ↦ Int.fdiv (-d s) 2

/-- Unfolded definition of `Topology.lowerMiddlePerversity`. -/
theorem lowerMiddlePerversity_def (d : S → ℤ) :
    lowerMiddlePerversity d = fun s ↦ Int.fdiv (-d s) 2 := by
  rfl

/-- Pointwise evaluation of `Topology.lowerMiddlePerversity`:
`lowerMiddlePerversity d s = Int.fdiv (-d s) 2`. -/
@[simp, grind =]
theorem lowerMiddlePerversity_apply (d : S → ℤ) (s : S) :
    lowerMiddlePerversity d s = Int.fdiv (-d s) 2 := by
  rfl

/-- The *upper middle perversity* `p_{1/2}^+(d)(s) = ⌈-d(s) / 2⌉ = -⌊d(s) / 2⌋` relative to
`d : S → ℤ`, implemented via floored integer division `-Int.fdiv (d s) 2`. -/
def upperMiddlePerversity (d : S → ℤ) : S → ℤ :=
  fun s ↦ -Int.fdiv (d s) 2

/-- Unfolded definition of `Topology.upperMiddlePerversity`. -/
theorem upperMiddlePerversity_def (d : S → ℤ) :
    upperMiddlePerversity d = fun s ↦ -Int.fdiv (d s) 2 := by
  rfl

/-- Pointwise evaluation of `Topology.upperMiddlePerversity`:
`upperMiddlePerversity d s = -Int.fdiv (d s) 2`. -/
@[simp, grind =]
theorem upperMiddlePerversity_apply (d : S → ℤ) (s : S) :
    upperMiddlePerversity d s = -Int.fdiv (d s) 2 := by
  rfl

/-- The *algebraic middle perversity* `p_alg(d)(s) = -d(s)` corresponding to real stratum
dimension `2 * d(s)`. -/
def algMiddlePerversity (d : S → ℤ) : S → ℤ :=
  fun s ↦ -d s

/-- Unfolded definition of `Topology.algMiddlePerversity`. -/
theorem algMiddlePerversity_def (d : S → ℤ) :
    algMiddlePerversity d = fun s ↦ -d s := by
  rfl

/-- Pointwise evaluation of `Topology.algMiddlePerversity`: `algMiddlePerversity d s = -d s`. -/
@[simp, grind =]
theorem algMiddlePerversity_apply (d : S → ℤ) (s : S) :
    algMiddlePerversity d s = -d s := by
  rfl

private lemma int_fdiv_two_eq_ediv (a : ℤ) : Int.fdiv a 2 = a / 2 :=
  Int.fdiv_eq_ediv_of_nonneg a (by decide)

/-- The dual perversity of the lower middle perversity `p_{1/2}^-(d)` relative to `d` equals the
upper middle perversity `p_{1/2}^+(d)`. -/
@[simp]
theorem dualPerversity_lowerMiddlePerversity (d : S → ℤ) :
    dualPerversity d (lowerMiddlePerversity d) = upperMiddlePerversity d := by
  ext s
  simp only [dualPerversity_apply, lowerMiddlePerversity_apply, upperMiddlePerversity_apply,
    int_fdiv_two_eq_ediv]
  omega

/-- The dual perversity of the upper middle perversity `p_{1/2}^+(d)` relative to `d` equals the
lower middle perversity `p_{1/2}^-(d)`. -/
@[simp]
theorem dualPerversity_upperMiddlePerversity (d : S → ℤ) :
    dualPerversity d (upperMiddlePerversity d) = lowerMiddlePerversity d := by
  rw [← dualPerversity_lowerMiddlePerversity, dualPerversity_dualPerversity]

/-- Pointwise dominance `p_{1/2}^-(d) ≤ p_{1/2}^+(d)` between the lower and upper middle
perversities. -/
theorem lowerMiddlePerversity_le_upperMiddlePerversity (d : S → ℤ) (s : S) :
    lowerMiddlePerversity d s ≤ upperMiddlePerversity d s := by
  simp only [lowerMiddlePerversity_apply, upperMiddlePerversity_apply, int_fdiv_two_eq_ediv]
  omega

/-- The lower middle perversity `p_{1/2}^-(d)` is self-dual relative to `d` if and only if `d s`
is even for every `s : S`. -/
theorem dualPerversity_lowerMiddlePerversity_eq_self_iff (d : S → ℤ) :
    dualPerversity d (lowerMiddlePerversity d) = lowerMiddlePerversity d ↔
      ∀ s, Even (d s) := by
  rw [funext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [dualPerversity_apply, lowerMiddlePerversity_apply, int_fdiv_two_eq_ediv,
    even_iff_two_dvd]
  omega

/-- The algebraic middle perversity `algMiddlePerversity d = -d` is unconditionally self-dual
relative to `2 * d`. -/
@[simp]
theorem dualPerversity_two_mul_algMiddlePerversity (d : S → ℤ) :
    dualPerversity (2 * d) (algMiddlePerversity d) = algMiddlePerversity d := by
  ext s
  change -(2 * d s) - -d s = -d s
  omega

/-- Scalar-multiple form of `dualPerversity_two_mul_algMiddlePerversity`. -/
theorem dualPerversity_two_smul_algMiddlePerversity (d : S → ℤ) :
    dualPerversity (2 • d) (algMiddlePerversity d) = algMiddlePerversity d := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using dualPerversity_two_mul_algMiddlePerversity d

end DualAndMiddlePerversity

section ComplementaryPerversity

variable {S : Type*} [TopologicalSpace S]

/-- A function `p : S → ℤ` is a *complementary perversity* relative to `d : S → ℤ` if every
specialization `x ⤳ y` in `S` satisfies `0 ≤ p y - p x` and `p y - p x ≤ d x - d y`. -/
def IsComplementaryPerversity (d p : S → ℤ) : Prop :=
  ∀ ⦃x y : S⦄, x ⤳ y → 0 ≤ p y - p x ∧ p y - p x ≤ d x - d y

/-- Unfolded definition of `Topology.IsComplementaryPerversity`. -/
theorem isComplementaryPerversity_def (d p : S → ℤ) :
    IsComplementaryPerversity d p =
      ∀ ⦃x y : S⦄, x ⤳ y → 0 ≤ p y - p x ∧ p y - p x ≤ d x - d y := by
  rfl

/-- Characterization of `Topology.IsComplementaryPerversity d p`: for every specialization `x ⤳ y`,
`0 ≤ p y - p x` and `p y - p x ≤ d x - d y`. -/
@[grind =]
theorem isComplementaryPerversity_iff {d p : S → ℤ} :
    IsComplementaryPerversity d p ↔
      ∀ ⦃x y : S⦄, x ⤳ y → 0 ≤ p y - p x ∧ p y - p x ≤ d x - d y := by
  rfl

/-- A function `p : S → ℤ` is a complementary perversity relative to `d` if and only if both `p`
and its dual `dualPerversity d p` are specialization-monotone. -/
theorem isComplementaryPerversity_iff_monotone_and_dual {d p : S → ℤ} :
    IsComplementaryPerversity d p ↔
      IsSpecializationMonotone p ∧ IsSpecializationMonotone (dualPerversity d p) := by
  simp only [isComplementaryPerversity_iff, isSpecializationMonotone_iff, dualPerversity_apply]
  constructor
  · intro h
    exact ⟨fun _ _ hxy ↦ by have := h hxy; omega, fun _ _ hxy ↦ by have := h hxy; omega⟩
  · rintro ⟨hp, hp'⟩ x y hxy
    have h₁ := hp hxy
    have h₂ := hp' hxy
    omega

/-- Every complementary perversity is specialization-monotone. -/
theorem IsComplementaryPerversity.isSpecializationMonotone {d p : S → ℤ}
    (hp : IsComplementaryPerversity d p) :
    IsSpecializationMonotone p :=
  (isComplementaryPerversity_iff_monotone_and_dual.mp hp).1

/-- Perversity duality preserves complementary perversities relative to `d`. -/
theorem IsComplementaryPerversity.dualPerversity {d p : S → ℤ}
    (hp : IsComplementaryPerversity d p) :
    IsComplementaryPerversity d (dualPerversity d p) := by
  rw [isComplementaryPerversity_iff_monotone_and_dual, dualPerversity_dualPerversity]
  exact (isComplementaryPerversity_iff_monotone_and_dual.mp hp).symm

/-- A dimension function `d : S → ℤ` admitting a complementary perversity is necessarily
specialization-antitone. -/
theorem IsComplementaryPerversity.isSpecializationAntitone_dim {d p : S → ℤ}
    (hp : IsComplementaryPerversity d p) :
    IsSpecializationAntitone d := by
  intro x y hxy
  have := hp hxy
  omega

/-- Whenever `d : S → ℤ` is specialization-antitone, the lower middle perversity `p_{1/2}^-(d)`
is a complementary perversity relative to `d`. -/
theorem IsSpecializationAntitone.isComplementaryPerversity_lowerMiddlePerversity {d : S → ℤ}
    (hd : IsSpecializationAntitone d) :
    IsComplementaryPerversity d (lowerMiddlePerversity d) := by
  intro x y hxy
  have hle : d y ≤ d x := hd hxy
  simp only [lowerMiddlePerversity_apply, int_fdiv_two_eq_ediv]
  omega

/-- Whenever `d : S → ℤ` is specialization-antitone, the upper middle perversity `p_{1/2}^+(d)`
is a complementary perversity relative to `d`. -/
theorem IsSpecializationAntitone.isComplementaryPerversity_upperMiddlePerversity {d : S → ℤ}
    (hd : IsSpecializationAntitone d) :
    IsComplementaryPerversity d (upperMiddlePerversity d) := by
  rw [← dualPerversity_lowerMiddlePerversity]
  exact hd.isComplementaryPerversity_lowerMiddlePerversity.dualPerversity

/-- Whenever `d : S → ℤ` is specialization-antitone, the algebraic middle perversity
`algMiddlePerversity d = -d` is a complementary perversity relative to `2 • d`. -/
theorem IsSpecializationAntitone.isComplementaryPerversity_algMiddlePerversity {d : S → ℤ}
    (hd : IsSpecializationAntitone d) :
    IsComplementaryPerversity (2 • d) (algMiddlePerversity d) := by
  intro x y hxy
  have hle : d y ≤ d x := hd hxy
  change 0 ≤ -d y - -d x ∧ -d y - -d x ≤ 2 * d x - 2 * d y
  omega

end ComplementaryPerversity

end Topology

/-! ### Schematic point-closure Krull dimension and immersion laws -/

namespace AlgebraicGeometry

section PointClosureKrullDim

/-- The *point-closure Krull dimension* `dim_X {x}⁻` of a point `x` on a scheme `X`, defined as
the topological Krull dimension of the Zariski closure `closure ({x} : Set X)` with the subspace
topology. -/
noncomputable def pointClosureKrullDim (X : Scheme.{u}) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDim (closure ({x} : Set X))

/-- Unfolded definition of `AlgebraicGeometry.pointClosureKrullDim`. -/
theorem pointClosureKrullDim_def (X : Scheme.{u}) (x : X) :
    pointClosureKrullDim X x = topologicalKrullDim (closure ({x} : Set X)) := by
  rfl

/-- Every point `x` of a scheme `X` has nonnegative point-closure Krull dimension
`0 ≤ pointClosureKrullDim X x` (since `closure {x}` is nonempty and irreducible). -/
theorem pointClosureKrullDim_nonneg (X : Scheme.{u}) (x : X) :
    0 ≤ pointClosureKrullDim X x := by
  rw [pointClosureKrullDim_def, ← TauCeti.height_eq_topologicalKrullDim_closure_singleton]
  exact WithBot.coe_le_coe.mpr bot_le

/-- The point-closure Krull dimension of any point `x : X` is bounded above by the Krull dimension
of `X`. -/
theorem pointClosureKrullDim_le_topologicalKrullDim (X : Scheme.{u}) (x : X) :
    pointClosureKrullDim X x ≤ topologicalKrullDim X :=
  topologicalKrullDim_subspace_le X (closure ({x} : Set X))

/-- Point-closure Krull dimension is antitone with respect to specialization: if `x ⤳ y` in `X`,
then `pointClosureKrullDim X y ≤ pointClosureKrullDim X x`. -/
theorem pointClosureKrullDim_anti_of_specializes {X : Scheme.{u}} {x y : X} (hxy : x ⤳ y) :
    pointClosureKrullDim X y ≤ pointClosureKrullDim X x :=
  (IsEmbedding.inclusion (specializes_iff_closure_subset.mp hxy)).isInducing.topologicalKrullDim_le

/-- At any closed point `x` of a scheme `X`, the point-closure Krull dimension vanishes:
`pointClosureKrullDim X x = 0`. -/
theorem pointClosureKrullDim_eq_zero_of_isClosed {X : Scheme.{u}} {x : X}
    (hx : IsClosed ({x} : Set X)) :
    pointClosureKrullDim X x = 0 := by
  refine le_antisymm ?_ (pointClosureKrullDim_nonneg X x)
  rw [pointClosureKrullDim_def, hx.closure_eq]
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- At the generic point `genericPoint X` of an irreducible scheme `X`, the point-closure Krull
dimension equals `topologicalKrullDim X`. -/
@[simp]
theorem pointClosureKrullDim_genericPoint (X : Scheme.{u}) [IrreducibleSpace X] :
    pointClosureKrullDim X (genericPoint X) = topologicalKrullDim X := by
  rw [pointClosureKrullDim_def, genericPoint_spec X]
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

/-- Along any preimmersion `i : Z ⟶ X`, point-closure Krull dimension satisfies
`pointClosureKrullDim Z z ≤ pointClosureKrullDim X (i z)`. -/
theorem pointClosureKrullDim_le_of_isPreimmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsPreimmersion i] (z : Z) :
    pointClosureKrullDim Z z ≤ pointClosureKrullDim X (i z) := by
  have hsub : i '' closure ({z} : Set Z) ⊆ closure ({i z} : Set X) := by
    have h := image_closure_subset_closure_image (f := i) (s := ({z} : Set Z)) i.continuous
    rwa [Set.image_singleton] at h
  exact ((i.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (closure ({i z} : Set X))
    fun w ↦ hsub ⟨w.1, w.2, rfl⟩).isInducing.topologicalKrullDim_le

/-- Along any closed immersion `i : Z ⟶ X`, point-closure Krull dimension is preserved with
equality: `pointClosureKrullDim X (i z) = pointClosureKrullDim Z z`. -/
@[simp]
theorem pointClosureKrullDim_eq_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) :
    pointClosureKrullDim X (i z) = pointClosureKrullDim Z z := by
  refine le_antisymm ?_ (pointClosureKrullDim_le_of_isPreimmersion i z)
  have heq : closure ({i z} : Set X) = i '' closure ({z} : Set Z) := by
    have h := i.isClosedEmbedding.closure_image_eq ({z} : Set Z)
    rwa [Set.image_singleton] at h
  have hpre : i ⁻¹' closure ({i z} : Set X) = closure ({z} : Set Z) := by
    rw [heq, i.isClosedEmbedding.injective.preimage_image]
  have hrange : closure ({i z} : Set X) ∩ Set.range i = closure ({i z} : Set X) := by
    rw [Set.inter_eq_left, heq]
    exact Set.image_subset_range _ _
  have hdim :=
    i.isClosedEmbedding.isEmbedding.topologicalKrullDim_preimage (closure ({i z} : Set X))
  rw [hpre, hrange] at hdim
  exact hdim.symm.le

private lemma preimage_closure_singleton_of_isOpenEmbedding {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] {i : Z → X} (hi : IsOpenEmbedding i) (z : Z) :
    i ⁻¹' closure ({i z} : Set X) = closure ({z} : Set Z) := by
  have hpre_sing : i ⁻¹' ({i z} : Set X) = {z} := by
    rw [← Set.image_singleton, hi.injective.preimage_image]
  refine Set.Subset.antisymm (fun w hw ↦ ?_) ?_
  · rw [mem_closure_iff]
    intro V hV hwV
    obtain ⟨y, ⟨v, hvV, rfl⟩, hyz⟩ :=
      mem_closure_iff.mp hw (i '' V) (hi.isOpenMap V hV) ⟨w, hwV, rfl⟩
    exact ⟨v, hvV, hi.injective hyz⟩
  · rw [← hpre_sing]
    exact hi.continuous.closure_preimage_subset ({i z} : Set X)

/-- Along an open immersion `i : Z ⟶ X` into a scheme `X` locally of finite type over a field `K`,
point-closure Krull dimension is preserved with equality:
`pointClosureKrullDim X (i z) = pointClosureKrullDim Z z`. -/
theorem pointClosureKrullDim_eq_of_isOpenImmersion {K : Type u} [Field K] {Z X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (i : Z ⟶ X) [IsOpenImmersion i] (z : Z) :
    pointClosureKrullDim X (i z) = pointClosureKrullDim Z z := by
  have hZ : IsIrreducible (closure ({i z} : Set X)) := isIrreducible_singleton.closure
  have hZc : IsClosed (closure ({i z} : Set X)) := isClosed_closure
  have hU : IsOpen (Set.range i) := i.isOpenEmbedding.isOpen_range
  have hZU : (closure ({i z} : Set X) ∩ Set.range i).Nonempty :=
    ⟨i z, subset_closure rfl, z, rfl⟩
  have h1 := TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
    f hZ hZc hU hZU
  have h2 := i.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage (closure ({i z} : Set X))
  rw [pointClosureKrullDim_def, ← h1, ← h2,
    preimage_closure_singleton_of_isOpenEmbedding i.isOpenEmbedding z, pointClosureKrullDim_def]

/-- On a quasi-compact scheme `X` locally of finite type over a field `K`, the locally closed image
`i(closure {z})` of a point closure along an open immersion `i : Z ⟶ X` has closure
`closure {i z}`, recovering `pointClosureKrullDim X (i z) = pointClosureKrullDim Z z` directly via
`TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed`. -/
theorem pointClosureKrullDim_eq_of_isOpenImmersion_of_compactSpace {K : Type u} [Field K]
    {Z X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X]
    (i : Z ⟶ X) [IsOpenImmersion i] (z : Z) :
    pointClosureKrullDim X (i z) = pointClosureKrullDim Z z := by
  have hsub : i '' closure ({z} : Set Z) ⊆ closure ({i z} : Set X) := by
    have h := image_closure_subset_closure_image (f := i) (s := ({z} : Set Z)) i.continuous
    rwa [Set.image_singleton] at h
  have himg : i '' closure ({z} : Set Z) = closure ({i z} : Set X) ∩ Set.range i := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hsub ⟨w, hw, rfl⟩, w, rfl⟩
    · rintro ⟨hy, w, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [← preimage_closure_singleton_of_isOpenEmbedding i.isOpenEmbedding z]
      exact hy
  have hlc : IsLocallyClosed (i '' closure ({z} : Set Z)) := by
    rw [himg]
    exact isClosed_closure.isLocallyClosed.inter i.isOpenEmbedding.isOpen_range.isLocallyClosed
  have hcl : closure (i '' closure ({z} : Set Z)) = closure ({i z} : Set X) := by
    refine Set.Subset.antisymm ?_
      (closure_mono (Set.singleton_subset_iff.mpr ⟨z, subset_closure rfl, rfl⟩))
    rw [himg]
    exact isClosed_closure.closure_subset_iff.mpr Set.inter_subset_left
  have hpre : i ⁻¹' (i '' closure ({z} : Set Z)) = closure ({z} : Set Z) :=
    i.isOpenEmbedding.injective.preimage_image _
  have hrange : (i '' closure ({z} : Set Z)) ∩ Set.range i = i '' closure ({z} : Set Z) :=
    Set.inter_eq_left.mpr (Set.image_subset_range _ _)
  have hemb :=
    i.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage (i '' closure ({z} : Set Z))
  rw [hpre, hrange] at hemb
  rw [pointClosureKrullDim_def, ← hcl,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed f hlc,
    ← hemb, pointClosureKrullDim_def]

end PointClosureKrullDim

section SchemeMiddlePerversity

private lemma exists_nat_eq_pointClosureKrullDim {X : Scheme.{u}}
    (hX : topologicalKrullDim X < ⊤) (x : X) :
    ∃ n : ℕ, ((n : ℕ∞) : WithBot ℕ∞) = pointClosureKrullDim X x := by
  have h0 := pointClosureKrullDim_nonneg X x
  have htop : pointClosureKrullDim X x < ⊤ :=
    (pointClosureKrullDim_le_topologicalKrullDim X x).trans_lt hX
  cases hd : pointClosureKrullDim X x with
  | bot => exact absurd (hd ▸ h0) (by decide)
  | coe m =>
    cases m with
    | top => exact absurd (hd ▸ htop) (lt_irrefl _)
    | coe n => exact ⟨n, rfl⟩

/-- Exact natural-number point-closure Krull dimension `d_X(x) : ℕ` on a scheme `X` of finite
Krull dimension `hX : topologicalKrullDim X < ⊤`, characterized without totalized clamping by
`((pointClosureNatDim X hX x : ℕ∞) : WithBot ℕ∞) = pointClosureKrullDim X x`. -/
noncomputable def pointClosureNatDim (X : Scheme.{u}) (hX : topologicalKrullDim X < ⊤)
    (x : X) : ℕ :=
  (exists_nat_eq_pointClosureKrullDim hX x).choose

/-- Coercing `pointClosureNatDim X hX x` back to `WithBot ℕ∞` recovers `pointClosureKrullDim X x`
exactly. -/
@[simp, grind =]
theorem coe_pointClosureNatDim (X : Scheme.{u}) (hX : topologicalKrullDim X < ⊤) (x : X) :
    (pointClosureNatDim X hX x : WithBot ℕ∞) = pointClosureKrullDim X x := by
  rw [← ENat.WithBot.coe_eq_natCast]
  exact (exists_nat_eq_pointClosureKrullDim hX x).choose_spec

/-- Characterization of `pointClosureNatDim X hX x = n` via `pointClosureKrullDim X x`. -/
theorem pointClosureNatDim_eq_iff {X : Scheme.{u}} (hX : topologicalKrullDim X < ⊤) {x : X}
    {n : ℕ} :
    pointClosureNatDim X hX x = n ↔ pointClosureKrullDim X x = (n : WithBot ℕ∞) := by
  rw [← coe_pointClosureNatDim X hX x]
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← ENat.WithBot.coe_eq_natCast, ← ENat.WithBot.coe_eq_natCast] at h
    exact Nat.cast_injective (WithBot.coe_injective h)

/-- At any closed point `x` of a finite-dimensional scheme `X`, `pointClosureNatDim X hX x = 0`. -/
theorem pointClosureNatDim_eq_zero_of_isClosed {X : Scheme.{u}} (hX : topologicalKrullDim X < ⊤)
    {x : X} (hx : IsClosed ({x} : Set X)) :
    pointClosureNatDim X hX x = 0 :=
  (pointClosureNatDim_eq_iff hX).mpr (pointClosureKrullDim_eq_zero_of_isClosed hx)

/-- Specialization antitonicity of `pointClosureNatDim X hX` on `ℕ`. -/
theorem pointClosureNatDim_anti_of_specializes {X : Scheme.{u}} (hX : topologicalKrullDim X < ⊤)
    {x y : X} (hxy : x ⤳ y) :
    pointClosureNatDim X hX y ≤ pointClosureNatDim X hX x := by
  have h := pointClosureKrullDim_anti_of_specializes hxy
  rw [← coe_pointClosureNatDim X hX y, ← coe_pointClosureNatDim X hX x,
    ← ENat.WithBot.coe_eq_natCast, ← ENat.WithBot.coe_eq_natCast,
    WithBot.coe_le_coe, Nat.cast_le] at h
  exact h

/-- Viewed as an integer-valued dimension function `x ↦ (pointClosureNatDim X hX x : ℤ)`,
point-closure dimension on a finite-dimensional scheme is specialization-antitone. -/
theorem isSpecializationAntitone_pointClosureNatDim (X : Scheme.{u})
    (hX : topologicalKrullDim X < ⊤) :
    Topology.IsSpecializationAntitone (fun x : X ↦ (pointClosureNatDim X hX x : ℤ)) :=
  fun _ _ hxy ↦ Int.ofNat_le.mpr (pointClosureNatDim_anti_of_specializes hX hxy)

/-- The *scheme algebraic middle perversity* `p_{mid, X}(x) = -d_X(x)` on a scheme `X` of finite
Krull dimension `hX : topologicalKrullDim X < ⊤`. -/
noncomputable def schemeMiddlePerversity (X : Scheme.{u}) (hX : topologicalKrullDim X < ⊤) :
    X → ℤ :=
  fun x ↦ -(pointClosureNatDim X hX x : ℤ)

/-- Unfolded definition of `AlgebraicGeometry.schemeMiddlePerversity`. -/
theorem schemeMiddlePerversity_def (X : Scheme.{u}) (hX : topologicalKrullDim X < ⊤) :
    schemeMiddlePerversity X hX = fun x ↦ -(pointClosureNatDim X hX x : ℤ) := by
  rfl

/-- Pointwise evaluation of `AlgebraicGeometry.schemeMiddlePerversity`:
`schemeMiddlePerversity X hX x = -(pointClosureNatDim X hX x : ℤ)`. -/
@[simp, grind =]
theorem schemeMiddlePerversity_apply (X : Scheme.{u}) (hX : topologicalKrullDim X < ⊤) (x : X) :
    schemeMiddlePerversity X hX x = -(pointClosureNatDim X hX x : ℤ) := by
  rfl

/-- `schemeMiddlePerversity X hX` agrees with `Topology.algMiddlePerversity` of the integer-valued
point-closure dimension function. -/
theorem schemeMiddlePerversity_eq_algMiddlePerversity (X : Scheme.{u})
    (hX : topologicalKrullDim X < ⊤) :
    schemeMiddlePerversity X hX =
      Topology.algMiddlePerversity (fun x : X ↦ (pointClosureNatDim X hX x : ℤ)) := by
  ext x
  simp

/-- On any scheme `X` of finite Krull dimension, `schemeMiddlePerversity X hX` is
specialization-monotone. -/
theorem isSpecializationMonotone_schemeMiddlePerversity (X : Scheme.{u})
    (hX : topologicalKrullDim X < ⊤) :
    Topology.IsSpecializationMonotone (schemeMiddlePerversity X hX) :=
  Topology.isSpecializationMonotone_neg_iff.mpr (isSpecializationAntitone_pointClosureNatDim X hX)

/-- On any scheme `X` of finite Krull dimension, `schemeMiddlePerversity X hX` is a complementary
perversity relative to `fun x ↦ 2 * (pointClosureNatDim X hX x : ℤ)`. -/
theorem isComplementaryPerversity_schemeMiddlePerversity (X : Scheme.{u})
    (hX : topologicalKrullDim X < ⊤) :
    Topology.IsComplementaryPerversity (fun x : X ↦ 2 * (pointClosureNatDim X hX x : ℤ))
      (schemeMiddlePerversity X hX) := by
  have h :=
    (isSpecializationAntitone_pointClosureNatDim X hX).isComplementaryPerversity_algMiddlePerversity
  rw [← schemeMiddlePerversity_eq_algMiddlePerversity] at h
  have h2 : (fun x : X ↦ 2 * (pointClosureNatDim X hX x : ℤ)) =
      2 • fun x : X ↦ (pointClosureNatDim X hX x : ℤ) := by
    ext x
    change 2 * (pointClosureNatDim X hX x : ℤ) = 2 * (pointClosureNatDim X hX x : ℤ)
    rfl
  rwa [h2]

/-- On any scheme `X` of finite Krull dimension, `schemeMiddlePerversity X hX` is self-dual
relative to `fun x ↦ 2 * (pointClosureNatDim X hX x : ℤ)`. -/
@[simp]
theorem dualPerversity_schemeMiddlePerversity (X : Scheme.{u})
    (hX : topologicalKrullDim X < ⊤) :
    Topology.dualPerversity (fun x : X ↦ 2 * (pointClosureNatDim X hX x : ℤ))
      (schemeMiddlePerversity X hX) = schemeMiddlePerversity X hX := by
  ext x
  simp only [Topology.dualPerversity_apply, schemeMiddlePerversity_apply]
  omega

/-- Every quasi-compact scheme `X` locally of finite type over a field `K` satisfies
`topologicalKrullDim X < ⊤`. -/
theorem topologicalKrullDim_lt_top_of_locallyOfFiniteType {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X] :
    topologicalKrullDim X < ⊤ :=
  lt_top_iff_ne_top.mpr
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType f)

/-- On any quasi-compact scheme `X` locally of finite type over a field `K`,
`schemeMiddlePerversity` is a self-dual complementary perversity relative to
`fun x ↦ 2 * (pointClosureNatDim X _ x : ℤ)`. -/
theorem isComplementaryPerversity_schemeMiddlePerversity_of_locallyOfFiniteType {K : Type u}
    [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X] :
    let hX := topologicalKrullDim_lt_top_of_locallyOfFiniteType f
    Topology.IsComplementaryPerversity (fun x : X ↦ 2 * (pointClosureNatDim X hX x : ℤ))
      (schemeMiddlePerversity X hX) ∧
    Topology.dualPerversity (fun x : X ↦ 2 * (pointClosureNatDim X hX x : ℤ))
      (schemeMiddlePerversity X hX) = schemeMiddlePerversity X hX :=
  ⟨isComplementaryPerversity_schemeMiddlePerversity X _,
    dualPerversity_schemeMiddlePerversity X _⟩

end SchemeMiddlePerversity

/-! ### Concrete witnesses on the rational affine line `𝔸¹_ℚ = Spec(ℚ[X])` -/

section Witnesses

/-- The rational affine line `Spec(ℚ[X])` has Krull dimension `1`. -/
theorem topologicalKrullDim_specRatPoly :
    topologicalKrullDim (Spec (.of ℚ[X])) = 1 := by
  change topologicalKrullDim (PrimeSpectrum ℚ[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

/-- Proof that `Spec(ℚ[X])` has finite Krull dimension `< ⊤`. -/
theorem topologicalKrullDim_specRatPoly_lt_top :
    topologicalKrullDim (Spec (.of ℚ[X])) < ⊤ := by
  rw [topologicalKrullDim_specRatPoly]
  exact WithBot.coe_lt_coe.mpr (by decide)

/-- The closed origin point `(X)` of `𝔸¹_ℚ = Spec(ℚ[X])`. -/
noncomputable def affineLineRatOrigin : Spec (.of ℚ[X]) :=
  (⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ : PrimeSpectrum ℚ[X])

/-- Unfolded definition of `AlgebraicGeometry.affineLineRatOrigin`. -/
theorem affineLineRatOrigin_def :
    affineLineRatOrigin =
      (⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
        PrimeSpectrum ℚ[X]) := by
  rfl

/-- The generic point `(0)` of `𝔸¹_ℚ = Spec(ℚ[X])`. -/
noncomputable def affineLineRatGeneric : Spec (.of ℚ[X]) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X])

/-- Unfolded definition of `AlgebraicGeometry.affineLineRatGeneric`. -/
theorem affineLineRatGeneric_def :
    affineLineRatGeneric = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) := by
  rfl

/-- `Spec(ℚ[X])` has distinct generic and closed points (`(0) ≠ (X)`). -/
theorem affineLineRatGeneric_ne_origin :
    affineLineRatGeneric ≠ affineLineRatOrigin := by
  intro h
  have hI : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
  have hX : (Polynomial.X : ℚ[X]) ∈ (⊥ : Ideal ℚ[X]) := by
    rw [hI]
    exact Ideal.subset_span rfl
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

/-- Non-vacuity witness: the rational affine line `𝔸¹_ℚ = Spec(ℚ[X])` is nontrivial. -/
theorem nontrivial_specRatPoly : Nontrivial (Spec (.of ℚ[X])) :=
  ⟨⟨affineLineRatGeneric, affineLineRatOrigin, affineLineRatGeneric_ne_origin⟩⟩

/-- The origin `(X)` is a closed point of `𝔸¹_ℚ = Spec(ℚ[X])`. -/
theorem isClosed_singleton_affineLineRatOrigin :
    IsClosed ({affineLineRatOrigin} : Set (Spec (.of ℚ[X]))) := by
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
      PrimeSpectrum ℚ[X])).mpr
    (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)

/-- On `𝔸¹_ℚ = Spec(ℚ[X])`, the generic point `(0)` specializes to the closed origin `(X)`. -/
theorem affineLineRatGeneric_specializes_origin :
    affineLineRatGeneric ⤳ affineLineRatOrigin := by
  change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) ⤳
    (⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
      PrimeSpectrum ℚ[X])
  exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le

/-- The closed origin `(X)` of `𝔸¹_ℚ = Spec(ℚ[X])` has point-closure Krull dimension `0`. -/
@[simp]
theorem pointClosureKrullDim_affineLineRatOrigin :
    pointClosureKrullDim (Spec (.of ℚ[X])) affineLineRatOrigin = 0 :=
  pointClosureKrullDim_eq_zero_of_isClosed isClosed_singleton_affineLineRatOrigin

/-- The generic point `(0)` of `𝔸¹_ℚ = Spec(ℚ[X])` has point-closure Krull dimension `1`. -/
@[simp]
theorem pointClosureKrullDim_affineLineRatGeneric :
    pointClosureKrullDim (Spec (.of ℚ[X])) affineLineRatGeneric = 1 := by
  have hcl : closure ({affineLineRatGeneric} : Set (Spec (.of ℚ[X]))) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, ← specializes_iff_mem_closure]
    exact (PrimeSpectrum.le_iff_specializes
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) p).mp bot_le
  rw [pointClosureKrullDim_def, hcl,
    (Homeomorph.Set.univ (Spec (.of ℚ[X]))).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_specRatPoly]

/-- On `𝔸¹_ℚ = Spec(ℚ[X])`, `pointClosureNatDim` evaluates to `0` at the closed origin `(X)`. -/
@[simp]
theorem pointClosureNatDim_affineLineRatOrigin :
    pointClosureNatDim (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
      affineLineRatOrigin = 0 :=
  (pointClosureNatDim_eq_iff _).mpr pointClosureKrullDim_affineLineRatOrigin

/-- On `𝔸¹_ℚ = Spec(ℚ[X])`, `pointClosureNatDim` evaluates to `1` at the generic point `(0)`. -/
@[simp]
theorem pointClosureNatDim_affineLineRatGeneric :
    pointClosureNatDim (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
      affineLineRatGeneric = 1 :=
  (pointClosureNatDim_eq_iff _).mpr pointClosureKrullDim_affineLineRatGeneric

/-- On `𝔸¹_ℚ = Spec(ℚ[X])`, `schemeMiddlePerversity` strictly increases from `-1` at the generic
point `(0)` to `0` at the closed origin `(X)`. -/
theorem schemeMiddlePerversity_affineLineRat_lt :
    schemeMiddlePerversity (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
        affineLineRatGeneric = -1 ∧
      schemeMiddlePerversity (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
        affineLineRatOrigin = 0 ∧
      schemeMiddlePerversity (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
        affineLineRatGeneric <
        schemeMiddlePerversity (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top
          affineLineRatOrigin := by
  simp

/-- Non-tautology witness: the negation `-schemeMiddlePerversity` (i.e. `x ↦ d_X(x)`) is *not*
specialization-monotone on `𝔸¹_ℚ = Spec(ℚ[X])`, hence not a complementary perversity. -/
theorem not_isSpecializationMonotone_neg_schemeMiddlePerversity_affineLineRat :
    ¬ Topology.IsSpecializationMonotone
      (-schemeMiddlePerversity (Spec (.of ℚ[X])) topologicalKrullDim_specRatPoly_lt_top) := by
  intro hmono
  have hle := hmono affineLineRatGeneric_specializes_origin
  simp at hle

/-- Odd-dimension non-self-duality witness: for the constant odd dimension function `d ≡ 1` on
`𝔸¹_ℚ = Spec(ℚ[X])`, `lowerMiddlePerversity` (`-1`) is not equal to its dual perversity (`0`). -/
theorem dualPerversity_lowerMiddlePerversity_const_one_ne :
    Topology.dualPerversity (Function.const (Spec (.of ℚ[X])) (1 : ℤ))
      (Topology.lowerMiddlePerversity (Function.const (Spec (.of ℚ[X])) (1 : ℤ))) ≠
    Topology.lowerMiddlePerversity (Function.const (Spec (.of ℚ[X])) (1 : ℤ)) := by
  intro heq
  have heven :=
    (Topology.dualPerversity_lowerMiddlePerversity_eq_self_iff
      (Function.const (Spec (.of ℚ[X])) (1 : ℤ))).mp heq affineLineRatOrigin
  exact Int.not_even_one heven

end Witnesses

end AlgebraicGeometry
