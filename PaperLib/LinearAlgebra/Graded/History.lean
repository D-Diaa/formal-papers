module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.History.Expansion
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# History Support Calculus, Deterministic Degree Collapse, and Graded Quiver Intertwiners

This module develops the algebraic support calculus, deterministic degree-transition collapse, and
intertwining functoriality of `Quiver.Path.composeLinear`, `Quiver.Path.homogeneousHistory`, and
`Quiver.Path.historySupport`:

1. **Algebraic support calculus for `historySupport`**: subadditivity over binary and `Finset` sums,
   monotonicity under scalar multiplication, exact invariance under torsion-free scalars,
   `IsSMulRegular` scalars, units, and negation, and difference bounds.
2. **Deterministic path degree transitions and path weights**: recursive transport of an incoming
   degree along arrow transition maps (`Quiver.Path.pathShift`), the associated canonical degree
   history (`Quiver.Path.degreesFrom`), additive path weights (`Quiver.Path.pathWeight`), and their
   concatenation and terminal-degree identities.
3. **Homogeneity of `composeLinear` and collapse of `homogeneousHistory`**: arrow-wise homogeneity
   implies path-weighted homogeneity of `composeLinear`, and when arrow maps carry each piece
   `ℳ b i` into `ℳ c (σ e i)`, every homogeneous input `x ∈ ℳ a i₀` concentrates on the single
   deterministic history `p.degreesFrom σ i₀`, forcing `(p.historySupport T ℳ x).card ≤ 1`.
4. **Intertwining and support invariance under graded quiver morphisms**: quiver representation
   morphisms compatible with vertex decompositions intertwine `composeLinear` and
   `homogeneousHistory` (including along injective degree reindexings via
   `DirectSum.map_decompose_shift`), contract `historySupport`, and preserve `historySupport`
   exactly when injective at the target vertex, complemented by sharp `card = 1` versus `card = 2`
   witnesses on `⨁ i : Bool, ℤ`.

## Main declarations

* `Quiver.Path.historySupport_add_subset`, `Quiver.Path.historySupport_sum_subset`,
  `Quiver.Path.historySupport_smul_subset`, `Quiver.Path.historySupport_smul_of_smul_eq_zero`,
  `Quiver.Path.historySupport_smul_of_isSMulRegular`, `Quiver.Path.historySupport_units_smul`,
  `Quiver.Path.historySupport_neg`, `Quiver.Path.historySupport_sub_subset`: algebraic support
  bounds and invariances for `Quiver.Path.historySupport`.
* `Quiver.Path.pathShift`, `Quiver.Path.degreesFrom`, `Quiver.Path.pathWeight`: deterministic
  endpoint degree shifts, canonical path degree histories, and additive path weights, together with
  `Quiver.Path.terminalDegree_degreesFrom`, `Quiver.Path.degreesComp_degreesFrom`, and
  `Quiver.Path.pathShift_add_eq`.
* `Quiver.Path.composeLinear_mem_of_mapsTo`, `Quiver.Path.isHomogeneous_composeLinear`,
  `Quiver.Path.homogeneousHistory_degreesFrom_apply_of_mem`,
  `Quiver.Path.homogeneousHistory_eq_zero_of_ne_degreesFrom`,
  `Quiver.Path.homogeneousHistory_apply_of_mem`,
  `Quiver.Path.historySupport_eq_ite_degreesFrom_of_mem`,
  `Quiver.Path.card_historySupport_le_one_of_mem`: homogeneity of `composeLinear` and collapse of
  `homogeneousHistory` on homogeneous inputs.
* `Quiver.Path.Degrees.map`, `Quiver.Path.composeLinear_intertwine`,
  `Quiver.Path.homogeneousHistory_intertwine_reindex`,
  `Quiver.Path.homogeneousHistory_intertwine`, `Quiver.Path.historySupport_intertwine_subset`,
  `Quiver.Path.historySupport_intertwine_of_injective`,
  `Quiver.Path.historySupport_map_linearEquiv`: intertwining and support invariance under graded
  quiver representation morphisms.
* `Quiver.Path.exists_card_historySupport_eq_one_summand_int`,
  `Quiver.Path.exists_card_historySupport_eq_two_summand_int`: non-degenerate `card = 1` and
  `card = 2` witnesses on `⨁ i : Bool, ℤ`.
-/

public section

open scoped BigOperators DirectSum

namespace Quiver.Path

section SupportSemiring

variable {Q : Type*} [Quiver Q] {a : Q}
  {R : Type*} [Semiring R]
  {M : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  (T : ∀ {b c : Q}, (b ⟶ c) → M b →ₗ[R] M c)
  {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  (ℳ : ∀ q, ι q → Submodule R (M q)) [∀ q, DirectSum.Decomposition (ℳ q)]

/-- The contributing history support of a sum of two inputs is contained in the union of their
contributing history supports. -/
theorem historySupport_add_subset {b : Q} (p : Path a b) (x y : M a) :
    p.historySupport T ℳ (x + y) ⊆ p.historySupport T ℳ x ∪ p.historySupport T ℳ y := by
  intro d hd
  rw [mem_historySupport, map_add] at hd
  rw [Finset.mem_union, mem_historySupport, mem_historySupport]
  by_contra! h
  exact hd (by rw [h.1, h.2, add_zero])

/-- The contributing history support of a finite sum of inputs is contained in the `biUnion` of the
individual contributing history supports. -/
theorem historySupport_sum_subset {κ : Type*} {b : Q} (p : Path a b) (s : Finset κ)
    (x : κ → M a) :
    p.historySupport T ℳ (∑ k ∈ s, x k) ⊆ s.biUnion (fun k ↦ p.historySupport T ℳ (x k)) := by
  intro d hd
  rw [mem_historySupport, map_sum] at hd
  obtain ⟨k, hks, hkd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact Finset.mem_biUnion.mpr ⟨k, hks, (mem_historySupport T ℳ p (x k) d).mpr hkd⟩

/-- Scaling an input by a scalar `r : R` shrinks or preserves its contributing history support. -/
theorem historySupport_smul_subset {b : Q} (p : Path a b) (r : R) (x : M a) :
    p.historySupport T ℳ (r • x) ⊆ p.historySupport T ℳ x := by
  intro d hd
  rw [mem_historySupport, map_smul] at hd
  exact (mem_historySupport T ℳ p x d).mpr (right_ne_zero_of_smul hd)

/-- Scaling an input by a scalar `r : R` that acts without nonzero torsion on the endpoint module
`M b` (`r • z = 0 → z = 0`) preserves its contributing history support exactly. -/
theorem historySupport_smul_of_smul_eq_zero {b : Q} (p : Path a b) {r : R}
    (hr : ∀ z : M b, r • z = 0 → z = 0) (x : M a) :
    p.historySupport T ℳ (r • x) = p.historySupport T ℳ x := by
  ext d
  simp only [mem_historySupport, map_smul, ne_eq]
  exact not_congr ⟨hr _, fun h ↦ by rw [h, smul_zero]⟩

/-- Scaling an input by a scalar `r : R` that acts regularly on the endpoint module `M b` preserves
its contributing history support exactly. -/
theorem historySupport_smul_of_isSMulRegular {b : Q} (p : Path a b) {r : R}
    (hr : IsSMulRegular (M b) r) (x : M a) :
    p.historySupport T ℳ (r • x) = p.historySupport T ℳ x :=
  historySupport_smul_of_smul_eq_zero T ℳ p (fun _ hz ↦ hr (hz.trans (smul_zero r).symm)) x

/-- Scaling an input by a unit `u : Rˣ` leaves its contributing history support unchanged. -/
@[simp]
theorem historySupport_units_smul {b : Q} (p : Path a b) (u : Rˣ) (x : M a) :
    p.historySupport T ℳ (u • x) = p.historySupport T ℳ x := by
  rw [Units.smul_def]
  refine historySupport_smul_of_isSMulRegular T ℳ p (fun y z h ↦ ?_) x
  dsimp only at h
  simpa only [← Units.smul_def, inv_smul_smul] using congrArg (u⁻¹ • ·) h

end SupportSemiring

section SupportRing

variable {Q : Type*} [Quiver Q] {a : Q}
  {R : Type*} [Ring R]
  {M : Q → Type*} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
  (T : ∀ {b c : Q}, (b ⟶ c) → M b →ₗ[R] M c)
  {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  (ℳ : ∀ q, ι q → Submodule R (M q)) [∀ q, DirectSum.Decomposition (ℳ q)]

/-- Negating an input leaves its contributing history support unchanged. -/
@[simp]
theorem historySupport_neg {b : Q} (p : Path a b) (x : M a) :
    p.historySupport T ℳ (-x) = p.historySupport T ℳ x := by
  ext d
  simp only [mem_historySupport, map_neg, neg_ne_zero]

/-- The contributing history support of a difference is contained in the union of the supports of
the two operands. -/
theorem historySupport_sub_subset {b : Q} (p : Path a b) (x y : M a) :
    p.historySupport T ℳ (x - y) ⊆ p.historySupport T ℳ x ∪ p.historySupport T ℳ y := by
  rw [sub_eq_add_neg, ← historySupport_neg T ℳ p y]
  exact historySupport_add_subset T ℳ p x (-y)

end SupportRing

section DeterministicDegrees

variable {Q : Type*} [Quiver Q] {a : Q} {ι : Q → Type*}

/-- Transport an incoming degree `i₀ : ι a` deterministically along a path `p : Path a b` using
arrow degree-transition maps `σ e : ι b → ι c`. -/
def pathShift (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) :
    ∀ {b : Q}, Path a b → ι b
  | _, nil => i₀
  | _, cons p e => σ e (pathShift σ i₀ p)

/-- Structural recursion equation for `Quiver.Path.pathShift`. -/
theorem pathShift_def (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b : Q}
    (p : Path a b) :
    p.pathShift σ i₀ =
      match p with
      | nil => i₀
      | cons q e => σ e (q.pathShift σ i₀) := by
  cases p <;> rfl

/-- Transporting a degree `i₀` along the empty path `nil` leaves `i₀` unchanged. -/
@[simp, grind =]
theorem pathShift_nil (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) :
    (nil : Path a a).pathShift σ i₀ = i₀ :=
  (rfl)

/-- Transporting `i₀` along `p.cons e` applies `σ e` to `p.pathShift σ i₀`. -/
@[simp, grind =]
theorem pathShift_cons (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b c : Q}
    (p : Path a b) (e : b ⟶ c) :
    (p.cons e).pathShift σ i₀ = σ e (p.pathShift σ i₀) :=
  (rfl)

/-- Transporting a degree along a concatenated path `p.comp q` transports first along `p` and then
along `q`. -/
@[simp, grind =]
theorem pathShift_comp (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b c : Q}
    (p : Path a b) (q : Path b c) :
    (p.comp q).pathShift σ i₀ = q.pathShift σ (p.pathShift σ i₀) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [comp_cons, pathShift_cons, ih]

/-- The deterministic degree history along `p : Path a b` generated from incoming degree `i₀ : ι a`
by recording `σ e (q.pathShift σ i₀)` after each arrow `e` of `p`. -/
def degreesFrom (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) :
    ∀ {b : Q} (p : Path a b), p.Degrees ι
  | _, nil => PUnit.unit
  | _, cons p e => (degreesFrom σ i₀ p, σ e (p.pathShift σ i₀))

/-- Structural recursion equation for `Quiver.Path.degreesFrom`. -/
theorem degreesFrom_def (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b : Q}
    (p : Path a b) :
    p.degreesFrom σ i₀ =
      match p with
      | nil => PUnit.unit
      | cons q e => (q.degreesFrom σ i₀, σ e (q.pathShift σ i₀)) := by
  cases p <;> rfl

/-- The deterministic degree history along the empty path `nil` is `PUnit.unit`. -/
@[simp, grind =]
theorem degreesFrom_nil (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) :
    (nil : Path a a).degreesFrom σ i₀ = PUnit.unit :=
  (rfl)

/-- Extending a path by an arrow `e` appends `σ e (p.pathShift σ i₀)` to `p.degreesFrom σ i₀`. -/
@[simp, grind =]
theorem degreesFrom_cons (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b c : Q}
    (p : Path a b) (e : b ⟶ c) :
    (p.cons e).degreesFrom σ i₀ =
      ((p.degreesFrom σ i₀, σ e (p.pathShift σ i₀)) : (p.cons e).Degrees ι) :=
  (rfl)

/-- The terminal degree of `p.degreesFrom σ i₀` starting from `i₀` equals `p.pathShift σ i₀`. -/
@[simp]
theorem terminalDegree_degreesFrom (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b : Q}
    (p : Path a b) :
    Degrees.terminalDegree i₀ p (p.degreesFrom σ i₀) = p.pathShift σ i₀ := by
  cases p with
  | nil => exact Degrees.terminalDegree_nil i₀ PUnit.unit
  | cons p e => exact Degrees.terminalDegree_cons i₀ p e _ _

/-- Splitting the deterministic history `(p.comp q).degreesFrom σ i₀` along `degreesComp` yields
the deterministic history on `p` paired with the deterministic history on `q` starting from
`p.pathShift σ i₀`. -/
theorem degreesComp_degreesFrom (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a) {b c : Q}
    (p : Path a b) (q : Path b c) :
    degreesComp (ι := ι) p q ((p.comp q).degreesFrom σ i₀) =
      (p.degreesFrom σ i₀, q.degreesFrom σ (p.pathShift σ i₀)) := by
  induction q with
  | nil => exact degreesComp_nil p (p.degreesFrom σ i₀)
  | cons q e ih =>
    change degreesComp (ι := ι) p (q.cons e)
        (((p.comp q).degreesFrom σ i₀, σ e ((p.comp q).pathShift σ i₀)) :
          ((p.comp q).cons e).Degrees ι) = _
    rw [degreesComp_cons, ih, pathShift_comp, degreesFrom_cons]

/-- Reassembling the deterministic histories on `p` and `q` via `(degreesComp p q).symm` recovers
the deterministic history on `p.comp q`. -/
theorem degreesComp_symm_degreesFrom (σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c) (i₀ : ι a)
    {b c : Q} (p : Path a b) (q : Path b c) :
    (degreesComp (ι := ι) p q).symm (p.degreesFrom σ i₀, q.degreesFrom σ (p.pathShift σ i₀)) =
      (p.comp q).degreesFrom σ i₀ :=
  (degreesComp (ι := ι) p q).symm_apply_eq.mpr (degreesComp_degreesFrom σ i₀ p q).symm

end DeterministicDegrees

section PathWeight

variable {Q : Type*} [Quiver Q] {a : Q} {A : Type*} [AddMonoid A]

/-- Total weight of a path `p : Path a b` obtained by summing arrow weights `wt e : A` from left to
right in path composition order. -/
def pathWeight (wt : ∀ {b c : Q}, (b ⟶ c) → A) : ∀ {b : Q}, Path a b → A
  | _, nil => 0
  | _, cons p e => pathWeight wt p + wt e

/-- Structural recursion equation for `Quiver.Path.pathWeight`. -/
theorem pathWeight_def (wt : ∀ {b c : Q}, (b ⟶ c) → A) {b : Q} (p : Path a b) :
    p.pathWeight wt =
      match p with
      | nil => 0
      | cons q e => q.pathWeight wt + wt e := by
  cases p <;> rfl

/-- The weight of the empty path `nil` is `0`. -/
@[simp, grind =]
theorem pathWeight_nil (wt : ∀ {b c : Q}, (b ⟶ c) → A) :
    (nil : Path a a).pathWeight wt = 0 :=
  (rfl)

/-- Extending a path `p` by an arrow `e` adds `wt e` on the right to `p.pathWeight wt`. -/
@[simp, grind =]
theorem pathWeight_cons (wt : ∀ {b c : Q}, (b ⟶ c) → A) {b c : Q} (p : Path a b) (e : b ⟶ c) :
    (p.cons e).pathWeight wt = p.pathWeight wt + wt e :=
  (rfl)

/-- Path weights add across path concatenation `p.comp q`. -/
@[simp, grind =]
theorem pathWeight_comp (wt : ∀ {b c : Q}, (b ⟶ c) → A) {b c : Q} (p : Path a b) (q : Path b c) :
    (p.comp q).pathWeight wt = p.pathWeight wt + q.pathWeight wt := by
  induction q with
  | nil => simp only [comp_nil, pathWeight_nil, add_zero]
  | cons q e ih => simp only [comp_cons, pathWeight_cons, ih, add_assoc]

/-- When each arrow `e` translates degrees on the right by `wt e`, `p.pathShift` translates an
initial degree `i₀ : A` to `i₀ + p.pathWeight wt`. -/
theorem pathShift_add_eq (wt : ∀ {b c : Q}, (b ⟶ c) → A) (i₀ : A) {b : Q} (p : Path a b) :
    p.pathShift (fun {_ _} e i ↦ i + wt e) i₀ = i₀ + p.pathWeight wt := by
  induction p with
  | nil => simp only [pathShift_nil, pathWeight_nil, add_zero]
  | cons p e ih => simp only [pathShift_cons, pathWeight_cons, ih, add_assoc]

end PathWeight

section Collapse

variable {Q : Type*} [Quiver Q] {a : Q}
  {R : Type*} [Semiring R]
  {M : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  (T : ∀ {b c : Q}, (b ⟶ c) → M b →ₗ[R] M c)

/-- If each arrow map `T e` carries `ℳ b i` into `ℳ c (σ e i)`, then `p.composeLinear T` carries
every `x ∈ ℳ a i₀` into `ℳ b (p.pathShift σ i₀)`. -/
theorem composeLinear_mem_of_mapsTo {ι S : Q → Type*} [∀ q, SetLike (S q) (M q)]
    {ℳ : ∀ q, ι q → S q} {σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c}
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b) :
    p.composeLinear T x ∈ ℳ b (p.pathShift σ i₀) := by
  induction p with
  | nil => simpa only [composeLinear_nil, LinearMap.id_apply, pathShift_nil] using hx
  | cons p e ih =>
    rw [composeLinear_cons, LinearMap.comp_apply, pathShift_cons]
    exact hT e (p.pathShift σ i₀) ih

/-- If every arrow map `T e` is homogeneous of degree `wt e` in an additive monoid `A`, then
`p.composeLinear T` is homogeneous of degree `p.pathWeight wt`. -/
theorem isHomogeneous_composeLinear {A : Type*} [AddMonoid A]
    {S : Q → Type*} [∀ q, SetLike (S q) (M q)] {ℳ : ∀ q, A → S q}
    {wt : ∀ {b c : Q}, (b ⟶ c) → A}
    (hT : ∀ {b c : Q} (e : b ⟶ c),
      TauCeti.LinearMap.IsHomogeneous (T e) (ℳ b) (ℳ c) (wt e))
    {b : Q} (p : Path a b) :
    TauCeti.LinearMap.IsHomogeneous (p.composeLinear T) (ℳ a) (ℳ b) (p.pathWeight wt) := by
  induction p with
  | nil =>
    rw [composeLinear_nil, pathWeight_nil]
    exact TauCeti.LinearMap.isHomogeneous_id (ℳ a)
  | cons p e ih =>
    rw [composeLinear_cons, pathWeight_cons]
    exact (hT e).comp ih

section DecompositionCollapse

variable {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  {ℳ : ∀ q, ι q → Submodule R (M q)} [∀ q, DirectSum.Decomposition (ℳ q)]
  {σ : ∀ {b c : Q}, (b ⟶ c) → ι b → ι c}

/-- Under deterministic arrow degree transitions `T e (ℳ b i) ⊆ ℳ c (σ e i)`, evaluating
`p.homogeneousHistory` at `p.degreesFrom σ i₀` on `x ∈ ℳ a i₀` recovers `p.composeLinear T x`. -/
theorem homogeneousHistory_degreesFrom_apply_of_mem
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b) :
    p.homogeneousHistory T ℳ (p.degreesFrom σ i₀) x = p.composeLinear T x := by
  induction p with
  | nil => simp only [homogeneousHistory_nil, composeLinear_nil]
  | cons p e ih =>
    rw [degreesFrom_cons, homogeneousHistory_cons_apply, ih, composeLinear_cons,
      LinearMap.comp_apply]
    exact DirectSum.decompose_of_mem_same (ℳ _)
      (hT e (p.pathShift σ i₀) (composeLinear_mem_of_mapsTo T hT hx p))

/-- Under deterministic arrow degree transitions `T e (ℳ b i) ⊆ ℳ c (σ e i)`, every history
`d ≠ p.degreesFrom σ i₀` annihilates `x ∈ ℳ a i₀`. -/
theorem homogeneousHistory_eq_zero_of_ne_degreesFrom
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b) :
    ∀ {d : p.Degrees ι}, d ≠ p.degreesFrom σ i₀ → p.homogeneousHistory T ℳ d x = 0 := by
  induction p with
  | nil =>
    intro d hd
    exact absurd (Subsingleton.elim d PUnit.unit) hd
  | cons p e ih =>
    rintro ⟨d₁, j⟩ hd
    by_cases hd₁ : d₁ = p.degreesFrom σ i₀
    · subst hd₁
      have hj : σ e (p.pathShift σ i₀) ≠ j := fun h ↦ hd (congrArg (Prod.mk _) h.symm)
      rw [homogeneousHistory_cons_apply, homogeneousHistory_degreesFrom_apply_of_mem T hT hx p]
      exact DirectSum.decompose_of_mem_ne (ℳ _)
        (hT e (p.pathShift σ i₀) (composeLinear_mem_of_mapsTo T hT hx p)) hj
    · rw [homogeneousHistory_cons_apply, ih hd₁]
      simp only [map_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]

/-- Pointwise collapse formula for `p.homogeneousHistory` on a homogeneous input `x ∈ ℳ a i₀`
under deterministic arrow degree transitions. -/
theorem homogeneousHistory_apply_of_mem
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b) (d : p.Degrees ι) :
    p.homogeneousHistory T ℳ d x =
      if d = p.degreesFrom σ i₀ then p.composeLinear T x else 0 := by
  split_ifs with hd
  · subst hd
    exact homogeneousHistory_degreesFrom_apply_of_mem T hT hx p
  · exact homogeneousHistory_eq_zero_of_ne_degreesFrom T hT hx p hd

/-- For a homogeneous input `x ∈ ℳ a i₀` under deterministic arrow degree transitions,
`p.historySupport T ℳ x` is empty if `p.composeLinear T x = 0` and the singleton
`{p.degreesFrom σ i₀}` otherwise. -/
theorem historySupport_eq_ite_degreesFrom_of_mem
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b)
    [Decidable (p.composeLinear T x = 0)] :
    p.historySupport T ℳ x =
      if p.composeLinear T x = 0 then ∅ else {p.degreesFrom σ i₀} := by
  ext d
  rw [mem_historySupport, homogeneousHistory_apply_of_mem T hT hx p d]
  by_cases hz : p.composeLinear T x = 0 <;> by_cases hd : d = p.degreesFrom σ i₀ <;>
    simp [hz, hd]

/-- Under deterministic arrow degree transitions, every homogeneous input `x ∈ ℳ a i₀` activates at
most one degree history along `p`. -/
theorem card_historySupport_le_one_of_mem
    (hT : ∀ {b c : Q} (e : b ⟶ c) (i : ι b) {y : M b}, y ∈ ℳ b i → T e y ∈ ℳ c (σ e i))
    {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) {b : Q} (p : Path a b) :
    (p.historySupport T ℳ x).card ≤ 1 := by
  classical
  rw [historySupport_eq_ite_degreesFrom_of_mem T hT hx p]
  split_ifs <;> simp

end DecompositionCollapse

end Collapse

section Intertwine

variable {Q : Type*} [Quiver Q] {a : Q}

/-- Push a path degree history forward entrywise along vertex degree maps `τ q : ι q → κ q`. -/
def Degrees.map {ι κ : Q → Type*} (τ : ∀ q, ι q → κ q) :
    ∀ {b : Q} (p : Path a b), p.Degrees ι → p.Degrees κ
  | _, nil, _ => PUnit.unit
  | _, cons p _, d => (Degrees.map τ p d.1, τ _ d.2)

/-- Structural recursion equation for `Quiver.Path.Degrees.map`. -/
theorem Degrees.map_def {ι κ : Q → Type*} (τ : ∀ q, ι q → κ q) {b : Q} (p : Path a b)
    (d : p.Degrees ι) :
    Degrees.map τ p d =
      match p, d with
      | nil, _ => PUnit.unit
      | cons q _, d => (Degrees.map τ q d.1, τ _ d.2) := by
  cases p <;> rfl

/-- Mapping a degree history along the empty path `nil` yields `PUnit.unit`. -/
@[simp, grind =]
theorem Degrees.map_nil {ι κ : Q → Type*} (τ : ∀ q, ι q → κ q) (d : (nil : Path a a).Degrees ι) :
    Degrees.map τ (nil : Path a a) d = PUnit.unit :=
  (rfl)

/-- Mapping a degree history `(d, i)` along `p.cons e` maps `d` along `p` and applies `τ c` to `i`.
-/
@[simp, grind =]
theorem Degrees.map_cons {ι κ : Q → Type*} (τ : ∀ q, ι q → κ q) {b c : Q} (p : Path a b)
    (e : b ⟶ c) (d : p.Degrees ι) (i : ι c) :
    Degrees.map τ (p.cons e) ((d, i) : (p.cons e).Degrees ι) = (Degrees.map τ p d, τ c i) :=
  (rfl)

/-- Mapping a degree history along vertexwise identity maps leaves the history unchanged. -/
@[simp]
theorem Degrees.map_id {ι : Q → Type*} {b : Q} (p : Path a b) :
    ∀ (d : p.Degrees ι), Degrees.map (fun _ ↦ id) p d = d := by
  induction p with
  | nil => intro d; exact Subsingleton.elim _ d
  | cons p _ ih => rintro ⟨d, i⟩; exact Prod.ext (ih d) rfl

/-- If each vertex degree map `τ q` is injective, then `Degrees.map τ p` is injective on path
histories. -/
theorem Degrees.map_injective {ι κ : Q → Type*} {τ : ∀ q, ι q → κ q}
    (hτ : ∀ q, Function.Injective (τ q)) {b : Q} (p : Path a b) :
    Function.Injective (Degrees.map τ p) := by
  induction p with
  | nil => intro _ _ _; exact Subsingleton.elim _ _
  | cons p _ ih =>
    rintro ⟨d₁, i₁⟩ ⟨d₂, i₂⟩ h
    exact Prod.ext (ih (congrArg Prod.fst h)) (hτ _ (congrArg Prod.snd h))

section LinearIntertwine

variable {R : Type*} [Semiring R]
  {M N : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  [∀ q, AddCommMonoid (N q)] [∀ q, Module R (N q)]
  {T : ∀ {b c : Q}, (b ⟶ c) → M b →ₗ[R] M c}
  {T' : ∀ {b c : Q}, (b ⟶ c) → N b →ₗ[R] N c}
  {φ : ∀ q, M q →ₗ[R] N q}

/-- A family of vertex linear maps `φ q : M q →ₗ[R] N q` intertwining every arrow map `T e` with
`T' e` intertwines `p.composeLinear T` with `p.composeLinear T'` along any path `p`. -/
theorem composeLinear_intertwine
    (hφ : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    {b : Q} (p : Path a b) :
    (φ b).comp (p.composeLinear T) = (p.composeLinear T').comp (φ a) := by
  induction p with
  | nil => simp only [composeLinear_nil, LinearMap.comp_id, LinearMap.id_comp]
  | cons p e ih =>
    rw [composeLinear_cons, composeLinear_cons, ← LinearMap.comp_assoc, hφ e,
      LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

/-- Pointwise form of `Quiver.Path.composeLinear_intertwine`. -/
theorem composeLinear_intertwine_apply
    (hφ : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    {b : Q} (p : Path a b) (x : M a) :
    φ b (p.composeLinear T x) = p.composeLinear T' (φ a x) :=
  LinearMap.congr_fun (composeLinear_intertwine hφ p) x

/-- A quiver representation morphism `φ` carrying each piece `ℳ q i` into `𝓝 q (τ q i)` along
injective degree maps `τ q` intertwines `homogeneousHistory` at `d` with `homogeneousHistory` at
`Degrees.map τ p d`. -/
theorem homogeneousHistory_intertwine_reindex
    {ι κ : Q → Type*} [∀ q, DecidableEq (ι q)] [∀ q, DecidableEq (κ q)]
    {ℳ : ∀ q, ι q → Submodule R (M q)} [∀ q, DirectSum.Decomposition (ℳ q)]
    {𝓝 : ∀ q, κ q → Submodule R (N q)} [∀ q, DirectSum.Decomposition (𝓝 q)]
    {τ : ∀ q, ι q → κ q} (hτ : ∀ q, Function.Injective (τ q))
    (hφ_comm : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    (hφ_hom : ∀ (q : Q) (i : ι q) {y : M q}, y ∈ ℳ q i → φ q y ∈ 𝓝 q (τ q i))
    {b : Q} (p : Path a b) :
    ∀ (d : p.Degrees ι),
      (φ b).comp (p.homogeneousHistory T ℳ d) =
        (p.homogeneousHistory T' 𝓝 (Degrees.map τ p d)).comp (φ a) := by
  induction p with
  | nil =>
    intro _
    simp only [homogeneousHistory_nil, LinearMap.comp_id, LinearMap.id_comp]
  | @cons u v p e ih =>
    rintro ⟨d, i⟩
    ext x
    simp only [LinearMap.comp_apply, Degrees.map_cons, homogeneousHistory_cons_apply]
    have hshift := DirectSum.map_decompose_shift (ℳ v) (𝓝 v) (φ v).toAddMonoidHom (τ v)
      (hτ v) (fun j y hy ↦ hφ_hom v j hy) i (T e (p.homogeneousHistory T ℳ d x))
    change φ v ((DirectSum.decompose (ℳ v) (T e (p.homogeneousHistory T ℳ d x)) i : ℳ v i) : M v) =
      _ at hshift
    rw [hshift]
    have hstep : φ _ (T e (p.homogeneousHistory T ℳ d x)) =
        T' e (p.homogeneousHistory T' 𝓝 (Degrees.map τ p d) (φ a x)) := by
      have hc := LinearMap.congr_fun (hφ_comm e) (p.homogeneousHistory T ℳ d x)
      have hi := LinearMap.congr_fun (ih d) x
      simp only [LinearMap.comp_apply] at hc hi
      rw [hc, hi]
    rw [LinearMap.toAddMonoidHom_coe, hstep]

variable {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  {ℳ : ∀ q, ι q → Submodule R (M q)} [∀ q, DirectSum.Decomposition (ℳ q)]
  {𝓝 : ∀ q, ι q → Submodule R (N q)} [∀ q, DirectSum.Decomposition (𝓝 q)]

/-- A degree-preserving morphism `φ` of graded quiver representations intertwines
`p.homogeneousHistory T ℳ d` with `p.homogeneousHistory T' 𝓝 d`. -/
theorem homogeneousHistory_intertwine
    (hφ_comm : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    (hφ_hom : ∀ (q : Q) (i : ι q) {y : M q}, y ∈ ℳ q i → φ q y ∈ 𝓝 q i)
    {b : Q} (p : Path a b) (d : p.Degrees ι) :
    (φ b).comp (p.homogeneousHistory T ℳ d) = (p.homogeneousHistory T' 𝓝 d).comp (φ a) := by
  simpa only [Degrees.map_id] using
    homogeneousHistory_intertwine_reindex (τ := fun _ ↦ id) (fun _ ↦ Function.injective_id)
      hφ_comm hφ_hom p d

/-- Pointwise form of `Quiver.Path.homogeneousHistory_intertwine`. -/
theorem homogeneousHistory_intertwine_apply
    (hφ_comm : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    (hφ_hom : ∀ (q : Q) (i : ι q) {y : M q}, y ∈ ℳ q i → φ q y ∈ 𝓝 q i)
    {b : Q} (p : Path a b) (d : p.Degrees ι) (x : M a) :
    φ b (p.homogeneousHistory T ℳ d x) = p.homogeneousHistory T' 𝓝 d (φ a x) :=
  LinearMap.congr_fun (homogeneousHistory_intertwine hφ_comm hφ_hom p d) x

/-- Pushing an input forward along a degree-preserving morphism of graded quiver representations
contracts or preserves `historySupport`. -/
theorem historySupport_intertwine_subset
    (hφ_comm : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    (hφ_hom : ∀ (q : Q) (i : ι q) {y : M q}, y ∈ ℳ q i → φ q y ∈ 𝓝 q i)
    {b : Q} (p : Path a b) (x : M a) :
    p.historySupport T' 𝓝 (φ a x) ⊆ p.historySupport T ℳ x := by
  intro d hd
  rw [mem_historySupport, ← homogeneousHistory_intertwine_apply hφ_comm hφ_hom p d x] at hd
  rw [mem_historySupport]
  exact fun hz ↦ hd (by rw [hz, map_zero])

/-- If a degree-preserving morphism `φ` of graded quiver representations is injective at the
endpoint vertex `b`, then `φ a x` has the exact same `historySupport` along `p` as `x`. -/
theorem historySupport_intertwine_of_injective
    (hφ_comm : ∀ {b c : Q} (e : b ⟶ c), (φ c).comp (T e) = (T' e).comp (φ b))
    (hφ_hom : ∀ (q : Q) (i : ι q) {y : M q}, y ∈ ℳ q i → φ q y ∈ 𝓝 q i)
    {b : Q} (p : Path a b) (hφ_inj : Function.Injective (φ b)) (x : M a) :
    p.historySupport T' 𝓝 (φ a x) = p.historySupport T ℳ x := by
  apply Finset.Subset.antisymm (historySupport_intertwine_subset hφ_comm hφ_hom p x)
  intro d hd
  rw [mem_historySupport] at hd ⊢
  rw [← homogeneousHistory_intertwine_apply hφ_comm hφ_hom p d x]
  exact fun hz ↦ hd (hφ_inj (hz.trans (map_zero (φ b)).symm))

/-- Transporting arrow maps and vertex decompositions along a family of vertex linear equivalences
`e q : M q ≃ₗ[R] N q` preserves `historySupport` identically. -/
@[simp]
theorem historySupport_map_linearEquiv (e : ∀ q, M q ≃ₗ[R] N q)
    [∀ q, DirectSum.Decomposition (fun i ↦ (ℳ q i).map (e q).toLinearMap)]
    {b : Q} (p : Path a b) (x : M a) :
    p.historySupport
        (fun {u v} f ↦ (e v).toLinearMap.comp ((T f).comp (e u).symm.toLinearMap))
        (fun q i ↦ (ℳ q i).map (e q).toLinearMap) (e a x) =
      p.historySupport T ℳ x := by
  refine historySupport_intertwine_of_injective (φ := fun q ↦ (e q).toLinearMap) ?_ ?_ p
    (e b).injective x
  · intro u v f
    ext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  · intro q i y hy
    exact Submodule.mem_map_of_mem hy

end LinearIntertwine

end Intertwine

section Witnesses

private def flipArrowSummandInt : (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
  DirectSum.toModule ℤ Bool (⨁ _ : Bool, ℤ) fun b ↦
    DirectSum.lof ℤ Bool (fun _ ↦ ℤ) (!b)

private def splitArrowSummandInt : (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
  DirectSum.toModule ℤ Bool (⨁ _ : Bool, ℤ) fun _ ↦
    DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false + DirectSum.lof ℤ Bool (fun _ ↦ ℤ) true

/-- On the nontrivial quiver `Bool` (`false ⟶ true`) with vertex modules `⨁ i : Bool, ℤ` graded by
`DirectSum.summand`, a degree-flipping arrow map sends the homogeneous generator in degree `false`
to a single contributing history (`card = 1`). -/
theorem exists_card_historySupport_eq_one_summand_int :
    ∃ (T : ∀ {b c : Bool}, (b ⟶ c) → (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ))
      (p : Path false true) (x : ⨁ _ : Bool, ℤ),
      x ∈ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) false ∧
        (p.historySupport T (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x).card = 1 := by
  let e : (false : Bool) ⟶ (true : Bool) := CategoryTheory.homOfLE (by decide)
  let p : Path false true := nil.cons e
  let x : ⨁ _ : Bool, ℤ := DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false 1
  refine ⟨fun {_ _} _ ↦ flipArrowSummandInt, p, x,
    DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1, ?_⟩
  have hT : ∀ {b c : Bool} (f : b ⟶ c) (i : Bool) {y : ⨁ _ : Bool, ℤ},
      y ∈ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) i →
        flipArrowSummandInt y ∈ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) (!i) := by
    intro b c _ i y hy
    obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hy
    rw [← DirectSum.lof_eq_of ℤ Bool (fun _ : Bool ↦ ℤ) i m, flipArrowSummandInt,
      DirectSum.toModule_lof]
    exact DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) (!i) m
  have hne : p.composeLinear (fun {_ _} _ ↦ flipArrowSummandInt) x ≠ 0 := by
    intro hz
    have hval := congrArg (fun z : ⨁ _ : Bool, ℤ ↦ z true) hz
    dsimp only [p, x, flipArrowSummandInt] at hval
    rw [composeLinear_cons, composeLinear_nil, LinearMap.comp_apply, LinearMap.id_apply,
      DirectSum.toModule_lof, Bool.not_false, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.zero_apply] at hval
    exact one_ne_zero hval
  rw [historySupport_eq_ite_degreesFrom_of_mem (σ := fun {_ _} _ b ↦ !b)
    (fun {_ _} _ ↦ flipArrowSummandInt) hT
    (DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1) p]
  split_ifs with h0
  · exact absurd h0 hne
  · exact Finset.card_singleton _

/-- On the nontrivial quiver `Bool` (`false ⟶ true`) with vertex modules `⨁ i : Bool, ℤ` graded by
`DirectSum.summand`, an inhomogeneous arrow map sends the homogeneous generator in degree `false`
into both histories `(PUnit.unit, false)` and `(PUnit.unit, true)`, giving `card = 2`. -/
theorem exists_card_historySupport_eq_two_summand_int :
    ∃ (T : ∀ {b c : Bool}, (b ⟶ c) → (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ))
      (p : Path false true) (x : ⨁ _ : Bool, ℤ),
      x ∈ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) false ∧
        (p.historySupport T (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x).card = 2 := by
  let e : (false : Bool) ⟶ (true : Bool) := CategoryTheory.homOfLE (by decide)
  let p : Path false true := nil.cons e
  let x : ⨁ _ : Bool, ℤ := DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false 1
  let T : ∀ {b c : Bool}, (b ⟶ c) → (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
    fun {_ _} _ ↦ splitArrowSummandInt
  refine ⟨T, p, x, DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1, ?_⟩
  have hmem : ∀ i : Bool,
      ((PUnit.unit, i) : p.Degrees (fun _ ↦ Bool)) ∈
        p.historySupport T (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x := by
    intro i
    rw [mem_historySupport]
    intro hz
    have hval := congrArg (fun z : ⨁ _ : Bool, ℤ ↦ z i) hz
    dsimp only [p, x, T, splitArrowSummandInt] at hval
    rw [homogeneousHistory_cons_apply, homogeneousHistory_nil, LinearMap.id_apply,
      DirectSum.coe_decompose_summand, DirectSum.of_eq_same, DirectSum.toModule_lof,
      LinearMap.add_apply, DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.zero_apply] at hval
    cases i
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero] at hval
      exact one_ne_zero hval
    · rw [DirectSum.of_eq_of_ne _ _ _ (by decide), DirectSum.of_eq_same, zero_add] at hval
      exact one_ne_zero hval
  have hset : p.historySupport T (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x =
      {(PUnit.unit, false), (PUnit.unit, true)} := by
    ext ⟨u, i⟩
    have hu : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    subst hu
    cases i <;> simp [hmem false, hmem true]
  rw [hset, Finset.card_pair (by decide)]

end Witnesses

end Quiver.Path
