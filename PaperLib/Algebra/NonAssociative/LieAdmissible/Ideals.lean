module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import PaperLib.RingTheory.NoncommutativeGeometry.Abelianization

/-!
# Subspace Products, Commutator Ideals, Central Chains, and Nonassociative Powers

This module develops the ideal-theoretic and filtration machinery for nonassociative and
Lie-admissible algebras over a commutative ring `R`:

1. **Subspace operations**: `R`-linear spans of pairwise products
   (`PaperLib.LieAdmissible.mulSubmodule`), commutator brackets
   (`PaperLib.LieAdmissible.bracketSubmodule`), and ternary associators
   (`PaperLib.LieAdmissible.associatorSubmodule`), with Galois-style upper-bound characterizations,
   lattice preservation, mutual inclusions between `mulSubmodule` and `bracketSubmodule`, and
   eliminators.
2. **Lie ideals, two-sided ideals, and commutator ideals**: predicate APIs
   `PaperLib.LieAdmissible.IsLieIdeal` (with order isomorphism
   `PaperLib.LieAdmissible.lieIdealOrderIso` onto `LieIdeal R A` over Lie-admissible algebras) and
   `PaperLib.LieAdmissible.IsTwoSidedIdeal`, the two-sided ideal closure
   `PaperLib.LieAdmissible.idealSpan` with `PaperLib.LieAdmissible.idealSpan_induction`, and
   Jennings's commutator ideal `PaperLib.LieAdmissible.commutatorIdeal` bridged to
   `TwoSidedIdeal.commutator` via `PaperLib.LieAdmissible.coe_commutatorIdeal_top_top`.
3. **Central chains of ideals and Jennings's criterion**: central ideal chains
   `PaperLib.LieAdmissible.IsCentralIdealChain`, the canonical lower central ideal chain
   `PaperLib.LieAdmissible.lowerCentralIdealChain`, finite central class
   `PaperLib.LieAdmissible.IsFiniteCentralClass`, Jennings's central-chain criterion
   `PaperLib.LieAdmissible.isFiniteCentralClass_iff_exists_centralIdealChain`, and the numerical
   invariant `PaperLib.LieAdmissible.centralClass`.
4. **Full nonassociative subspace powers**: recursive full powers
   `PaperLib.LieAdmissible.plenaryPow` (`V^n = ∑_{i=1}^{n-1} V^i V^{n-i}`, defining
   nonassociative nilpotency rather than the iterated-square derived/plenary series),
   nilpotency `PaperLib.LieAdmissible.IsPlenaryNilpotent`, and
   `PaperLib.LieAdmissible.plenaryNilpotencyIndex`.
5. **Lower central Lie chain and commutator ideals**: `PaperLib.LieAdmissible.lieLowerChain`, its
   exact identification `PaperLib.LieAdmissible.lieLowerChain_succ_eq_lowerCentralSeries` with
   `LieModule.lowerCentralSeries`, Jacobi submultiplicativity
   `PaperLib.LieAdmissible.bracketSubmodule_lieLowerChain_le`, equivalence with
   `LieModule.IsNilpotent` (`PaperLib.LieAdmissible.exists_lieLowerChain_eq_bot_iff_isNilpotent`),
   and the two-sided closures `PaperLib.LieAdmissible.ithCommutatorIdeal` bounded by
   `PaperLib.LieAdmissible.lowerCentralIdealChain`.

## Main declarations

- `PaperLib.LieAdmissible.mulSubmodule`, `PaperLib.LieAdmissible.bracketSubmodule`,
  `PaperLib.LieAdmissible.associatorSubmodule`: submodule product, bracket, and associator spans.
- `PaperLib.LieAdmissible.IsLieIdeal`, `PaperLib.LieAdmissible.lieIdealOrderIso`,
  `PaperLib.LieAdmissible.IsTwoSidedIdeal`, `PaperLib.LieAdmissible.idealSpan`,
  `PaperLib.LieAdmissible.commutatorIdeal`: Lie ideals, two-sided algebra ideals, ideal closure,
  and Jennings's commutator ideal.
- `PaperLib.LieAdmissible.IsCentralIdealChain`, `PaperLib.LieAdmissible.lowerCentralIdealChain`,
  `PaperLib.LieAdmissible.IsFiniteCentralClass`,
  `PaperLib.LieAdmissible.isFiniteCentralClass_iff_exists_centralIdealChain`,
  `PaperLib.LieAdmissible.centralClass`: central chains of ideals, Jennings's central-chain
  criterion, and central class.
- `PaperLib.LieAdmissible.plenaryPow`, `PaperLib.LieAdmissible.IsPlenaryNilpotent`,
  `PaperLib.LieAdmissible.plenaryNilpotencyIndex`: full nonassociative subspace powers and
  nilpotency index.
- `PaperLib.LieAdmissible.lieLowerChain`,
  `PaperLib.LieAdmissible.lieLowerChain_succ_eq_lowerCentralSeries`,
  `PaperLib.LieAdmissible.bracketSubmodule_lieLowerChain_le`,
  `PaperLib.LieAdmissible.exists_lieLowerChain_eq_bot_iff_isNilpotent`,
  `PaperLib.LieAdmissible.ithCommutatorIdeal`,
  `PaperLib.LieAdmissible.ithCommutatorIdeal_le_lowerCentralIdealChain`: lower central Lie chain
  and higher commutator ideals.
-/

public section

namespace PaperLib.LieAdmissible

/-! ### 1. Subspace products, brackets, and associators -/

private theorem mem_iSup_submodule_induction {R M : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [Module R M] {U : ι → Submodule R M} {p : M → Prop}
    (mem : ∀ i, ∀ x ∈ U i, p x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    {x : M} (hx : x ∈ ⨆ i, U i) : p x := by
  let P : AddSubmonoid M :=
    { carrier := {y | p y}, zero_mem' := zero, add_mem' := fun {a b} ha hb ↦ add a b ha hb }
  have hx' : x ∈ (sSup (Set.range U)).toAddSubmonoid := by rwa [sSup_range]
  rw [Submodule.toAddSubmonoid_sSup] at hx'
  refine sSup_le (a := P) ?_ hx'
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ y hy
  exact mem i y hy

section SubspaceOperations

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

variable (R) in
/-- The `R`-submodule of `A` spanned by all pairwise products `x * y` with `x ∈ U` and `y ∈ V`. -/
def mulSubmodule (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ U, ∃ y ∈ V, x * y = z}

variable (R) in
theorem mulSubmodule_def (U V : Submodule R A) :
    mulSubmodule R U V = Submodule.span R {z : A | ∃ x ∈ U, ∃ y ∈ V, x * y = z} := by
  unfold mulSubmodule; rfl

/-- Every product `x * y` with `x ∈ U` and `y ∈ V` lies in `mulSubmodule R U V`. -/
theorem mul_mem_mulSubmodule {U V : Submodule R A} {x y : A} (hx : x ∈ U) (hy : y ∈ V) :
    x * y ∈ mulSubmodule R U V :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem mulSubmodule_le_iff {U V W : Submodule R A} :
    mulSubmodule R U V ≤ W ↔ ∀ x ∈ U, ∀ y ∈ V, x * y ∈ W := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, by
    rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy⟩

/-- Monotonicity of `mulSubmodule` in both arguments. -/
@[gcongr] theorem mulSubmodule_mono {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    mulSubmodule R U₁ V₁ ≤ mulSubmodule R U₂ V₂ :=
  mulSubmodule_le_iff.2 fun _ hx _ hy ↦ mul_mem_mulSubmodule (hU hx) (hV hy)

@[simp, grind =] theorem mulSubmodule_bot_left (V : Submodule R A) :
    mulSubmodule R (⊥ : Submodule R A) V = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff]; rintro x hx y -
  rw [(Submodule.mem_bot R).1 hx, zero_mul, Submodule.mem_bot]

@[simp, grind =] theorem mulSubmodule_bot_right (U : Submodule R A) :
    mulSubmodule R U (⊥ : Submodule R A) = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff]; rintro x - y hy
  rw [(Submodule.mem_bot R).1 hy, mul_zero, Submodule.mem_bot]

/-- Right-distributivity of `mulSubmodule` over binary suprema in the first argument. -/
theorem mulSubmodule_sup_left (U₁ U₂ V : Submodule R A) :
    mulSubmodule R (U₁ ⊔ U₂) V = mulSubmodule R U₁ V ⊔ mulSubmodule R U₂ V := by
  refine le_antisymm (mulSubmodule_le_iff.2 ?_)
    (sup_le (mulSubmodule_mono le_sup_left le_rfl) (mulSubmodule_mono le_sup_right le_rfl))
  intro x hx y hy
  rcases Submodule.mem_sup.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [add_mul]
  exact Submodule.add_mem_sup (mul_mem_mulSubmodule hx₁ hy) (mul_mem_mulSubmodule hx₂ hy)

/-- Left-distributivity of `mulSubmodule` over binary suprema in the second argument. -/
theorem mulSubmodule_sup_right (U V₁ V₂ : Submodule R A) :
    mulSubmodule R U (V₁ ⊔ V₂) = mulSubmodule R U V₁ ⊔ mulSubmodule R U V₂ := by
  refine le_antisymm (mulSubmodule_le_iff.2 ?_)
    (sup_le (mulSubmodule_mono le_rfl le_sup_left) (mulSubmodule_mono le_rfl le_sup_right))
  intro x hx y hy
  rcases Submodule.mem_sup.1 hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem_sup (mul_mem_mulSubmodule hx hy₁) (mul_mem_mulSubmodule hx hy₂)

/-- `mulSubmodule` commutes with arbitrary indexed suprema in the first argument. -/
theorem mulSubmodule_iSup_left {ι : Sort*} (U : ι → Submodule R A) (V : Submodule R A) :
    mulSubmodule R (⨆ i, U i) V = ⨆ i, mulSubmodule R (U i) V := by
  refine le_antisymm (mulSubmodule_le_iff.2 fun x hx y hy ↦ ?_)
    (iSup_le fun i ↦ mulSubmodule_mono (le_iSup U i) le_rfl)
  exact mem_iSup_submodule_induction
    (fun i u hu ↦ Submodule.mem_iSup_of_mem i (mul_mem_mulSubmodule hu hy))
    (by rw [zero_mul]; exact zero_mem _)
    (fun u₁ u₂ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂) hx

/-- `mulSubmodule` commutes with arbitrary indexed suprema in the second argument. -/
theorem mulSubmodule_iSup_right {ι : Sort*} (U : Submodule R A) (V : ι → Submodule R A) :
    mulSubmodule R U (⨆ i, V i) = ⨆ i, mulSubmodule R U (V i) := by
  refine le_antisymm (mulSubmodule_le_iff.2 fun x hx y hy ↦ ?_)
    (iSup_le fun i ↦ mulSubmodule_mono le_rfl (le_iSup V i))
  exact mem_iSup_submodule_induction
    (fun i v hv ↦ Submodule.mem_iSup_of_mem i (mul_mem_mulSubmodule hx hv))
    (by rw [mul_zero]; exact zero_mem _)
    (fun v₁ v₂ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂) hy

/-- Induction principle for membership in `mulSubmodule R U V`. -/
@[elab_as_elim] theorem mulSubmodule_induction {U V : Submodule R A} {p : A → Prop} {z : A}
    (hz : z ∈ mulSubmodule R U V) (mem_mul : ∀ x ∈ U, ∀ y ∈ V, p (x * y)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : R) x, p x → p (r • x)) : p z := by
  refine Submodule.span_induction (p := fun z _ ↦ p z) ?_ zero
    (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) hz
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact mem_mul x hx y hy

variable (R) in
/-- The `R`-submodule of `A` spanned by all commutator brackets `⁅x, y⁆ = x * y - y * x` with
`x ∈ U` and `y ∈ V`. -/
def bracketSubmodule (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ U, ∃ y ∈ V, ⁅x, y⁆ = z}

variable (R) in
theorem bracketSubmodule_def (U V : Submodule R A) :
    bracketSubmodule R U V = Submodule.span R {z : A | ∃ x ∈ U, ∃ y ∈ V, ⁅x, y⁆ = z} := by
  unfold bracketSubmodule; rfl

/-- Every commutator `⁅x, y⁆` with `x ∈ U` and `y ∈ V` lies in `bracketSubmodule R U V`. -/
theorem lie_mem_bracketSubmodule {U V : Submodule R A} {x y : A} (hx : x ∈ U) (hy : y ∈ V) :
    ⁅x, y⁆ ∈ bracketSubmodule R U V :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem bracketSubmodule_le_iff {U V W : Submodule R A} :
    bracketSubmodule R U V ≤ W ↔ ∀ x ∈ U, ∀ y ∈ V, ⁅x, y⁆ ∈ W := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, by
    rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy⟩

/-- Symmetry `bracketSubmodule R U V = bracketSubmodule R V U` from skew-symmetry of `⁅·, ·⁆`. -/
theorem bracketSubmodule_comm (U V : Submodule R A) :
    bracketSubmodule R U V = bracketSubmodule R V U := by
  suffices ∀ P Q : Submodule R A, bracketSubmodule R P Q ≤ bracketSubmodule R Q P from
    le_antisymm (this U V) (this V U)
  intro P Q; rw [bracketSubmodule_le_iff]; intro x hx y hy
  have hskew : ⁅x, y⁆ = -⁅y, x⁆ := by simp only [Ring.lie_def, neg_sub]
  rw [hskew]; exact neg_mem (lie_mem_bracketSubmodule hy hx)

/-- Monotonicity of `bracketSubmodule` in both arguments. -/
@[gcongr]
theorem bracketSubmodule_mono {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    bracketSubmodule R U₁ V₁ ≤ bracketSubmodule R U₂ V₂ :=
  bracketSubmodule_le_iff.2 fun _ hx _ hy ↦ lie_mem_bracketSubmodule (hU hx) (hV hy)

@[simp, grind =] theorem bracketSubmodule_bot_left (V : Submodule R A) :
    bracketSubmodule R (⊥ : Submodule R A) V = ⊥ := by
  rw [eq_bot_iff, bracketSubmodule_le_iff]; rintro x hx y -
  rw [(Submodule.mem_bot R).1 hx, Ring.lie_def, zero_mul, mul_zero, sub_self, Submodule.mem_bot]

@[simp, grind =] theorem bracketSubmodule_bot_right (U : Submodule R A) :
    bracketSubmodule R U (⊥ : Submodule R A) = ⊥ := by
  rw [bracketSubmodule_comm, bracketSubmodule_bot_left]

/-- Distributivity of `bracketSubmodule` over binary suprema in the first argument. -/
theorem bracketSubmodule_sup_left (U₁ U₂ V : Submodule R A) :
    bracketSubmodule R (U₁ ⊔ U₂) V = bracketSubmodule R U₁ V ⊔ bracketSubmodule R U₂ V := by
  refine le_antisymm (bracketSubmodule_le_iff.2 ?_)
    (sup_le (bracketSubmodule_mono le_sup_left le_rfl)
      (bracketSubmodule_mono le_sup_right le_rfl))
  intro x hx y hy
  rcases Submodule.mem_sup.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hadd : ⁅x₁ + x₂, y⁆ = ⁅x₁, y⁆ + ⁅x₂, y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]; abel
  rw [hadd]
  exact Submodule.add_mem_sup (lie_mem_bracketSubmodule hx₁ hy) (lie_mem_bracketSubmodule hx₂ hy)

/-- Distributivity of `bracketSubmodule` over binary suprema in the second argument. -/
theorem bracketSubmodule_sup_right (U V₁ V₂ : Submodule R A) :
    bracketSubmodule R U (V₁ ⊔ V₂) = bracketSubmodule R U V₁ ⊔ bracketSubmodule R U V₂ := by
  rw [bracketSubmodule_comm U, bracketSubmodule_sup_left, bracketSubmodule_comm V₁,
    bracketSubmodule_comm V₂]

/-- The commutator submodule `[U, V]` is contained in `U V + V U`. -/
theorem bracketSubmodule_le_mulSubmodule_sup (U V : Submodule R A) :
    bracketSubmodule R U V ≤ mulSubmodule R U V ⊔ mulSubmodule R V U := by
  rw [bracketSubmodule_le_iff]; intro x hx y hy; rw [Ring.lie_def]
  exact Submodule.sub_mem_sup (mul_mem_mulSubmodule hx hy) (mul_mem_mulSubmodule hy hx)

/-- The product submodule `U V` is contained in `[U, V] + V U` via `x * y = ⁅x, y⁆ + y * x`. -/
theorem mulSubmodule_le_bracketSubmodule_sup (U V : Submodule R A) :
    mulSubmodule R U V ≤ bracketSubmodule R U V ⊔ mulSubmodule R V U := by
  rw [mulSubmodule_le_iff]; intro x hx y hy
  have hdecomp : x * y = ⁅x, y⁆ + y * x := by simp only [Ring.lie_def, sub_add_cancel]
  rw [hdecomp]
  exact Submodule.add_mem_sup (lie_mem_bracketSubmodule hx hy) (mul_mem_mulSubmodule hy hx)

/-- Induction principle for membership in `bracketSubmodule R U V`. -/
@[elab_as_elim] theorem bracketSubmodule_induction {U V : Submodule R A} {p : A → Prop} {z : A}
    (hz : z ∈ bracketSubmodule R U V) (mem_lie : ∀ x ∈ U, ∀ y ∈ V, p ⁅x, y⁆) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : R) x, p x → p (r • x)) : p z := by
  refine Submodule.span_induction (p := fun z _ ↦ p z) ?_ zero
    (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) hz
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact mem_lie x hx y hy

variable (R) in
/-- The `R`-submodule of `A` spanned by all associators `(x * y) * z - x * (y * z)` with
`x ∈ U`, `y ∈ V`, and `z ∈ W`. -/
def associatorSubmodule (U V W : Submodule R A) : Submodule R A :=
  Submodule.span R {t : A | ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, associator x y z = t}

variable (R) in
theorem associatorSubmodule_def (U V W : Submodule R A) :
    associatorSubmodule R U V W =
      Submodule.span R {t : A | ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, associator x y z = t} := by
  unfold associatorSubmodule; rfl

/-- Every associator `associator x y z` with `x ∈ U`, `y ∈ V`, `z ∈ W` lies in
`associatorSubmodule R U V W`. -/
theorem associator_mem_associatorSubmodule {U V W : Submodule R A} {x y z : A}
    (hx : x ∈ U) (hy : y ∈ V) (hz : z ∈ W) :
    associator x y z ∈ associatorSubmodule R U V W :=
  Submodule.subset_span ⟨x, hx, y, hy, z, hz, rfl⟩

@[grind =] theorem associatorSubmodule_le_iff {U V W T : Submodule R A} :
    associatorSubmodule R U V W ≤ T ↔
      ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, associator x y z ∈ T := by
  rw [associatorSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy z hz ↦ h ⟨x, hx, y, hy, z, hz, rfl⟩, by
    rintro h _ ⟨x, hx, y, hy, z, hz, rfl⟩; exact h x hx y hy z hz⟩

/-- Monotonicity of `associatorSubmodule` in all three arguments. -/
@[gcongr] theorem associatorSubmodule_mono {U₁ U₂ V₁ V₂ W₁ W₂ : Submodule R A}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (hW : W₁ ≤ W₂) :
    associatorSubmodule R U₁ V₁ W₁ ≤ associatorSubmodule R U₂ V₂ W₂ :=
  associatorSubmodule_le_iff.2 fun _ hx _ hy _ hz ↦
    associator_mem_associatorSubmodule (hU hx) (hV hy) (hW hz)

@[simp, grind =] theorem associatorSubmodule_bot_left (V W : Submodule R A) :
    associatorSubmodule R (⊥ : Submodule R A) V W = ⊥ := by
  rw [eq_bot_iff, associatorSubmodule_le_iff]; rintro x hx y - z -
  rw [(Submodule.mem_bot R).1 hx]; simp [associator_apply]

@[simp, grind =] theorem associatorSubmodule_bot_middle (U W : Submodule R A) :
    associatorSubmodule R U (⊥ : Submodule R A) W = ⊥ := by
  rw [eq_bot_iff, associatorSubmodule_le_iff]; rintro x - y hy z -
  rw [(Submodule.mem_bot R).1 hy]; simp [associator_apply]

@[simp, grind =] theorem associatorSubmodule_bot_right (U V : Submodule R A) :
    associatorSubmodule R U V (⊥ : Submodule R A) = ⊥ := by
  rw [eq_bot_iff, associatorSubmodule_le_iff]; rintro x - y - z hz
  rw [(Submodule.mem_bot R).1 hz]; simp [associator_apply]

/-- Induction principle for membership in `associatorSubmodule R U V W`. -/
@[elab_as_elim] theorem associatorSubmodule_induction {U V W : Submodule R A} {p : A → Prop}
    {t : A} (ht : t ∈ associatorSubmodule R U V W)
    (mem_associator : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, p (associator x y z)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : R) x, p x → p (r • x)) : p t := by
  refine Submodule.span_induction (p := fun t _ ↦ p t) ?_ zero
    (fun x y _ _ hx hy ↦ add x y hx hy) (fun r x _ hx ↦ smul r x hx) ht
  rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩; exact mem_associator x hx y hy z hz

end SubspaceOperations

/-! ### 2. Lie ideals, two-sided ideals, ideal spans, and commutator ideals -/

section Ideals

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

variable (R) in
/-- An `R`-submodule `V` of `A` is a *Lie ideal* of `A` if `⁅v, x⁆ ∈ V` for all `v ∈ V` and
`x : A`. -/
def IsLieIdeal (V : Submodule R A) : Prop := ∀ v ∈ V, ∀ x : A, ⁅v, x⁆ ∈ V

variable (R) in
theorem isLieIdeal_def (V : Submodule R A) :
    IsLieIdeal R V = (∀ v ∈ V, ∀ x : A, ⁅v, x⁆ ∈ V) := by unfold IsLieIdeal; rfl

@[grind =] theorem isLieIdeal_iff {V : Submodule R A} :
    IsLieIdeal R V ↔ ∀ v ∈ V, ∀ x : A, ⁅v, x⁆ ∈ V := Iff.rfl

/-- `V` is a Lie ideal of `A` iff `bracketSubmodule R V ⊤ ≤ V`. -/
theorem isLieIdeal_iff_bracketSubmodule_le {V : Submodule R A} :
    IsLieIdeal R V ↔ bracketSubmodule R V ⊤ ≤ V := by
  simp [isLieIdeal_iff, bracketSubmodule_le_iff]

/-- Right commutator closure `⁅v, x⁆ ∈ V` for a Lie ideal `V`. -/
theorem IsLieIdeal.lie_mem_right {V : Submodule R A} (hV : IsLieIdeal R V) {v : A} (hv : v ∈ V)
    (x : A) : ⁅v, x⁆ ∈ V :=
  hV v hv x

/-- Left commutator closure `⁅x, v⁆ ∈ V` for a Lie ideal `V` via `⁅x, v⁆ = -⁅v, x⁆`. -/
theorem IsLieIdeal.lie_mem_left {V : Submodule R A} (hV : IsLieIdeal R V) (x : A) {v : A}
    (hv : v ∈ V) : ⁅x, v⁆ ∈ V := by
  have hskew : ⁅x, v⁆ = -⁅v, x⁆ := by simp only [Ring.lie_def, neg_sub]
  rw [hskew]; exact V.neg_mem (hV v hv x)

@[simp] theorem isLieIdeal_bot : IsLieIdeal R (⊥ : Submodule R A) := by
  intro v hv x
  rw [(Submodule.mem_bot R).1 hv, Ring.lie_def, zero_mul, mul_zero, sub_self, Submodule.mem_bot]

@[simp] theorem isLieIdeal_top : IsLieIdeal R (⊤ : Submodule R A) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The supremum of two Lie ideals is a Lie ideal. -/
theorem IsLieIdeal.sup {U V : Submodule R A} (hU : IsLieIdeal R U) (hV : IsLieIdeal R V) :
    IsLieIdeal R (U ⊔ V) := by
  rw [isLieIdeal_iff_bracketSubmodule_le, bracketSubmodule_sup_left]
  exact sup_le ((isLieIdeal_iff_bracketSubmodule_le.1 hU).trans le_sup_left)
    ((isLieIdeal_iff_bracketSubmodule_le.1 hV).trans le_sup_right)

/-- The infimum of two Lie ideals is a Lie ideal. -/
theorem IsLieIdeal.inf {U V : Submodule R A} (hU : IsLieIdeal R U) (hV : IsLieIdeal R V) :
    IsLieIdeal R (U ⊓ V) :=
  fun _ hv x ↦ ⟨hU.lie_mem_right hv.1 x, hV.lie_mem_right hv.2 x⟩

variable (R) in
/-- An `R`-submodule `I` of `A` is a *two-sided algebra ideal* if it absorbs both left and right
multiplications by arbitrary elements of `A`. -/
def IsTwoSidedIdeal (I : Submodule R A) : Prop :=
  (∀ a : A, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, x * a ∈ I)

variable (R) in
theorem isTwoSidedIdeal_def (I : Submodule R A) :
    IsTwoSidedIdeal R I = ((∀ a : A, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, x * a ∈ I)) := by
  unfold IsTwoSidedIdeal; rfl

@[grind =] theorem isTwoSidedIdeal_iff {I : Submodule R A} :
    IsTwoSidedIdeal R I ↔ (∀ a : A, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, x * a ∈ I) := Iff.rfl

/-- `I` is a two-sided ideal of `A` iff `mulSubmodule R ⊤ I ≤ I` and `mulSubmodule R I ⊤ ≤ I`. -/
theorem isTwoSidedIdeal_iff_mulSubmodule_le {I : Submodule R A} :
    IsTwoSidedIdeal R I ↔ mulSubmodule R ⊤ I ≤ I ∧ mulSubmodule R I ⊤ ≤ I := by
  simp [isTwoSidedIdeal_iff, mulSubmodule_le_iff]

/-- Left multiplication absorption `a * x ∈ I` for `x ∈ I`. -/
theorem IsTwoSidedIdeal.mul_mem_left {I : Submodule R A} (hI : IsTwoSidedIdeal R I) (a : A)
    {x : A} (hx : x ∈ I) : a * x ∈ I :=
  hI.1 a x hx

/-- Right multiplication absorption `x * a ∈ I` for `x ∈ I`. -/
theorem IsTwoSidedIdeal.mul_mem_right {I : Submodule R A} (hI : IsTwoSidedIdeal R I) {x : A}
    (hx : x ∈ I) (a : A) : x * a ∈ I :=
  hI.2 x hx a

/-- Every two-sided algebra ideal is a Lie ideal under the commutator bracket. -/
theorem IsTwoSidedIdeal.isLieIdeal {I : Submodule R A} (hI : IsTwoSidedIdeal R I) :
    IsLieIdeal R I := by
  intro v hv x; rw [Ring.lie_def]
  exact I.sub_mem (hI.mul_mem_right hv x) (hI.mul_mem_left x hv)

@[simp] theorem isTwoSidedIdeal_bot : IsTwoSidedIdeal R (⊥ : Submodule R A) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rw [(Submodule.mem_bot R).1 hx, mul_zero, Submodule.mem_bot]
  · rw [(Submodule.mem_bot R).1 hx, zero_mul, Submodule.mem_bot]

@[simp] theorem isTwoSidedIdeal_top : IsTwoSidedIdeal R (⊤ : Submodule R A) :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top⟩

/-- The supremum of two two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdeal.sup {I J : Submodule R A} (hI : IsTwoSidedIdeal R I)
    (hJ : IsTwoSidedIdeal R J) : IsTwoSidedIdeal R (I ⊔ J) := by
  rw [isTwoSidedIdeal_iff_mulSubmodule_le, mulSubmodule_sup_right, mulSubmodule_sup_left]
  obtain ⟨hIl, hIr⟩ := isTwoSidedIdeal_iff_mulSubmodule_le.1 hI
  obtain ⟨hJl, hJr⟩ := isTwoSidedIdeal_iff_mulSubmodule_le.1 hJ
  exact ⟨sup_le (hIl.trans le_sup_left) (hJl.trans le_sup_right),
    sup_le (hIr.trans le_sup_left) (hJr.trans le_sup_right)⟩

/-- The infimum of two two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdeal.inf {I J : Submodule R A} (hI : IsTwoSidedIdeal R I)
    (hJ : IsTwoSidedIdeal R J) : IsTwoSidedIdeal R (I ⊓ J) :=
  ⟨fun a _ hx ↦ ⟨hI.mul_mem_left a hx.1, hJ.mul_mem_left a hx.2⟩,
    fun _ hx a ↦ ⟨hI.mul_mem_right hx.1 a, hJ.mul_mem_right hx.2 a⟩⟩

/-- Any `sInf` of two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdeal.sInf {𝒮 : Set (Submodule R A)} (h𝒮 : ∀ I ∈ 𝒮, IsTwoSidedIdeal R I) :
    IsTwoSidedIdeal R (sInf 𝒮) :=
  ⟨fun a _ hx ↦ Submodule.mem_sInf.2 fun I hI ↦
      (h𝒮 I hI).mul_mem_left a (Submodule.mem_sInf.1 hx I hI),
    fun _ hx a ↦ Submodule.mem_sInf.2 fun I hI ↦
      (h𝒮 I hI).mul_mem_right (Submodule.mem_sInf.1 hx I hI) a⟩

variable (R) in
/-- The two-sided ideal closure of an `R`-submodule `S` of `A`, defined as the intersection of all
two-sided `R`-ideals of `A` containing `S`. -/
def idealSpan (S : Submodule R A) : Submodule R A :=
  sInf {I : Submodule R A | S ≤ I ∧ IsTwoSidedIdeal R I}

variable (R) in
theorem idealSpan_def (S : Submodule R A) :
    idealSpan R S = sInf {I : Submodule R A | S ≤ I ∧ IsTwoSidedIdeal R I} := by
  unfold idealSpan; rfl

/-- Every submodule is contained in its two-sided ideal closure `idealSpan R S`. -/
theorem le_idealSpan (S : Submodule R A) : S ≤ idealSpan R S := le_sInf fun _ h ↦ h.1

/-- `idealSpan R S` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdeal_idealSpan (S : Submodule R A) : IsTwoSidedIdeal R (idealSpan R S) :=
  IsTwoSidedIdeal.sInf fun _ h ↦ h.2

/-- `idealSpan R S` is a Lie ideal of `A`. -/
theorem isLieIdeal_idealSpan (S : Submodule R A) : IsLieIdeal R (idealSpan R S) :=
  (isTwoSidedIdeal_idealSpan S).isLieIdeal

/-- Galois upper-bound property: for a two-sided ideal `I`, `idealSpan R S ≤ I ↔ S ≤ I`. -/
theorem idealSpan_le_of_isTwoSidedIdeal {S I : Submodule R A} (hI : IsTwoSidedIdeal R I) :
    idealSpan R S ≤ I ↔ S ≤ I :=
  ⟨(le_idealSpan S).trans, fun hS ↦ sInf_le ⟨hS, hI⟩⟩

/-- Idempotence on two-sided ideals: if `I` is already a two-sided ideal, `idealSpan R I = I`. -/
theorem IsTwoSidedIdeal.idealSpan_eq_self {I : Submodule R A} (hI : IsTwoSidedIdeal R I) :
    idealSpan R I = I :=
  le_antisymm ((idealSpan_le_of_isTwoSidedIdeal hI).2 le_rfl) (le_idealSpan I)

@[simp, grind =] theorem idealSpan_bot : idealSpan R (⊥ : Submodule R A) = ⊥ :=
  isTwoSidedIdeal_bot.idealSpan_eq_self

@[simp, grind =] theorem idealSpan_top : idealSpan R (⊤ : Submodule R A) = ⊤ :=
  isTwoSidedIdeal_top.idealSpan_eq_self

@[simp, grind =] theorem idealSpan_idealSpan (S : Submodule R A) :
    idealSpan R (idealSpan R S) = idealSpan R S :=
  (isTwoSidedIdeal_idealSpan S).idealSpan_eq_self

/-- Monotonicity of `idealSpan`. -/
@[gcongr]
theorem idealSpan_mono {S T : Submodule R A} (h : S ≤ T) : idealSpan R S ≤ idealSpan R T :=
  (idealSpan_le_of_isTwoSidedIdeal (isTwoSidedIdeal_idealSpan T)).2 (h.trans (le_idealSpan T))

/-- `idealSpan` preserves binary suprema. -/
theorem idealSpan_sup (S T : Submodule R A) :
    idealSpan R (S ⊔ T) = idealSpan R S ⊔ idealSpan R T :=
  le_antisymm
    ((idealSpan_le_of_isTwoSidedIdeal
      ((isTwoSidedIdeal_idealSpan S).sup (isTwoSidedIdeal_idealSpan T))).2
      (sup_le_sup (le_idealSpan S) (le_idealSpan T)))
    (sup_le (idealSpan_mono le_sup_left) (idealSpan_mono le_sup_right))

/-- Induction principle for membership in `idealSpan R S`. -/
@[elab_as_elim] theorem idealSpan_induction {S : Submodule R A} {p : A → Prop} {x : A}
    (hx : x ∈ idealSpan R S) (mem : ∀ s ∈ S, p s) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : R) x, p x → p (r • x))
    (left_mul : ∀ (a : A) x, p x → p (a * x)) (right_mul : ∀ x (a : A), p x → p (x * a)) :
    p x := by
  let J : Submodule R A :=
    { carrier := {y | p y}, zero_mem' := zero, add_mem' := fun {a b} ↦ add a b,
      smul_mem' := fun r {a} ↦ smul r a }
  have hJ : IsTwoSidedIdeal R J := ⟨fun a y hy ↦ left_mul a y hy, fun y hy a ↦ right_mul y a hy⟩
  exact (idealSpan_le_of_isTwoSidedIdeal hJ).2 mem hx

variable (R) in
/-- Jennings's commutator ideal `(U, V)` of two `R`-submodules `U, V ≤ A`, defined as the two-sided
ideal generated by `bracketSubmodule R U V`. -/
def commutatorIdeal (U V : Submodule R A) : Submodule R A :=
  idealSpan R (bracketSubmodule R U V)

variable (R) in
theorem commutatorIdeal_def (U V : Submodule R A) :
    commutatorIdeal R U V = idealSpan R (bracketSubmodule R U V) := by
  unfold commutatorIdeal; rfl

/-- `bracketSubmodule R U V` is contained in `commutatorIdeal R U V`. -/
theorem bracketSubmodule_le_commutatorIdeal (U V : Submodule R A) :
    bracketSubmodule R U V ≤ commutatorIdeal R U V :=
  le_idealSpan _

/-- Every commutator `⁅x, y⁆` with `x ∈ U` and `y ∈ V` lies in `commutatorIdeal R U V`. -/
theorem lie_mem_commutatorIdeal {U V : Submodule R A} {x y : A} (hx : x ∈ U) (hy : y ∈ V) :
    ⁅x, y⁆ ∈ commutatorIdeal R U V :=
  bracketSubmodule_le_commutatorIdeal U V (lie_mem_bracketSubmodule hx hy)

/-- `commutatorIdeal R U V` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdeal_commutatorIdeal (U V : Submodule R A) :
    IsTwoSidedIdeal R (commutatorIdeal R U V) :=
  isTwoSidedIdeal_idealSpan _

/-- `commutatorIdeal R U V` is a Lie ideal of `A`. -/
theorem isLieIdeal_commutatorIdeal (U V : Submodule R A) :
    IsLieIdeal R (commutatorIdeal R U V) :=
  isLieIdeal_idealSpan _

/-- Symmetry `commutatorIdeal R U V = commutatorIdeal R V U`. -/
theorem commutatorIdeal_comm (U V : Submodule R A) :
    commutatorIdeal R U V = commutatorIdeal R V U := by
  rw [commutatorIdeal_def, commutatorIdeal_def, bracketSubmodule_comm]

/-- Monotonicity of `commutatorIdeal` in both arguments. -/
@[gcongr] theorem commutatorIdeal_mono {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    commutatorIdeal R U₁ V₁ ≤ commutatorIdeal R U₂ V₂ :=
  idealSpan_mono (bracketSubmodule_mono hU hV)

/-- A two-sided ideal `I` contains `commutatorIdeal R U V` iff it contains `⁅x, y⁆` for all
`x ∈ U` and `y ∈ V`. -/
theorem commutatorIdeal_le_of_isTwoSidedIdeal {U V I : Submodule R A}
    (hI : IsTwoSidedIdeal R I) :
    commutatorIdeal R U V ≤ I ↔ ∀ x ∈ U, ∀ y ∈ V, ⁅x, y⁆ ∈ I := by
  rw [commutatorIdeal_def, idealSpan_le_of_isTwoSidedIdeal hI, bracketSubmodule_le_iff]

@[simp, grind =] theorem commutatorIdeal_bot_left (V : Submodule R A) :
    commutatorIdeal R (⊥ : Submodule R A) V = ⊥ := by simp [commutatorIdeal_def]

@[simp, grind =] theorem commutatorIdeal_bot_right (U : Submodule R A) :
    commutatorIdeal R U (⊥ : Submodule R A) = ⊥ := by simp [commutatorIdeal_def]

/-- Distributivity of `commutatorIdeal` over binary suprema in the first argument. -/
theorem commutatorIdeal_sup_left (U₁ U₂ V : Submodule R A) :
    commutatorIdeal R (U₁ ⊔ U₂) V = commutatorIdeal R U₁ V ⊔ commutatorIdeal R U₂ V := by
  rw [commutatorIdeal_def, bracketSubmodule_sup_left, idealSpan_sup]; rfl

/-- Distributivity of `commutatorIdeal` over binary suprema in the second argument. -/
theorem commutatorIdeal_sup_right (U V₁ V₂ : Submodule R A) :
    commutatorIdeal R U (V₁ ⊔ V₂) = commutatorIdeal R U V₁ ⊔ commutatorIdeal R U V₂ := by
  rw [commutatorIdeal_def, bracketSubmodule_sup_right, idealSpan_sup]; rfl

end Ideals

section CommutatorIdealBridge

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Over a scalar-compatible `R`-module structure on `A`, the carrier of `commutatorIdeal R ⊤ ⊤`
coincides with the ring-theoretic two-sided commutator ideal `TwoSidedIdeal.commutator A`. -/
theorem coe_commutatorIdeal_top_top :
    (commutatorIdeal R (⊤ : Submodule R A) ⊤ : Set A) = (TwoSidedIdeal.commutator A : Set A) := by
  have hsmul : ∀ (r : R) {z : A}, z ∈ TwoSidedIdeal.commutator A →
      r • z ∈ TwoSidedIdeal.commutator A := by
    intro r z hz
    let Kr : TwoSidedIdeal A := TwoSidedIdeal.mk'
      {w : A | r • w ∈ TwoSidedIdeal.commutator A}
      (by simp)
      (fun {x y} (hx : r • x ∈ TwoSidedIdeal.commutator A)
          (hy : r • y ∈ TwoSidedIdeal.commutator A) ↦ by
        change r • (x + y) ∈ TwoSidedIdeal.commutator A; rw [smul_add]
        exact (TwoSidedIdeal.commutator A).add_mem hx hy)
      (fun {x} (hx : r • x ∈ TwoSidedIdeal.commutator A) ↦ by
        change r • (-x) ∈ TwoSidedIdeal.commutator A; rw [smul_neg]
        exact (TwoSidedIdeal.commutator A).neg_mem hx)
      (fun {x y} (hy : r • y ∈ TwoSidedIdeal.commutator A) ↦ by
        change r • (x * y) ∈ TwoSidedIdeal.commutator A; rw [← mul_smul_comm]
        exact (TwoSidedIdeal.commutator A).mul_mem_left x (r • y) hy)
      (fun {x y} (hx : r • x ∈ TwoSidedIdeal.commutator A) ↦ by
        change r • (x * y) ∈ TwoSidedIdeal.commutator A; rw [← smul_mul_assoc]
        exact (TwoSidedIdeal.commutator A).mul_mem_right (r • x) y hx)
    have hle : TwoSidedIdeal.commutator A ≤ Kr := by
      rw [TwoSidedIdeal.commutator_le_iff]; intro x y; rw [TwoSidedIdeal.mem_mk']
      change r • (x * y - y * x) ∈ TwoSidedIdeal.commutator A
      rw [smul_sub, ← smul_mul_assoc r x y, ← mul_smul_comm r y x]
      exact TwoSidedIdeal.mul_sub_mul_mem_commutator (r • x) y
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).1 (hle hz)
  let C : Submodule R A :=
    { carrier := (TwoSidedIdeal.commutator A : Set A)
      zero_mem' := (TwoSidedIdeal.commutator A).zero_mem
      add_mem' := fun hx hy ↦ (TwoSidedIdeal.commutator A).add_mem hx hy
      smul_mem' := fun r {_} hz ↦ hsmul r hz }
  have hC : IsTwoSidedIdeal R C :=
    ⟨fun a x hx ↦ (TwoSidedIdeal.commutator A).mul_mem_left a x hx,
      fun x hx a ↦ (TwoSidedIdeal.commutator A).mul_mem_right x a hx⟩
  refine Set.Subset.antisymm ?_ ?_
  · have hle : commutatorIdeal R (⊤ : Submodule R A) ⊤ ≤ C := by
      rw [commutatorIdeal_le_of_isTwoSidedIdeal hC]; intro x _ y _
      change ⁅x, y⁆ ∈ TwoSidedIdeal.commutator A; rw [Ring.lie_def]
      exact TwoSidedIdeal.mul_sub_mul_mem_commutator x y
    exact hle
  · let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
      (commutatorIdeal R (⊤ : Submodule R A) ⊤ : Set A) (zero_mem _)
      (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
      (fun {a x} hx ↦ (isTwoSidedIdeal_commutatorIdeal ⊤ ⊤).mul_mem_left a hx)
      (fun {x a} hx ↦ (isTwoSidedIdeal_commutatorIdeal ⊤ ⊤).mul_mem_right hx a)
    have hle : TwoSidedIdeal.commutator A ≤ J := by
      rw [TwoSidedIdeal.commutator_le_iff]; intro x y; rw [TwoSidedIdeal.mem_mk']
      change x * y - y * x ∈ commutatorIdeal R (⊤ : Submodule R A) ⊤; rw [← Ring.lie_def]
      exact lie_mem_commutatorIdeal Submodule.mem_top Submodule.mem_top
    exact fun z hz ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).1 (hle hz)

end CommutatorIdealBridge

section LieAdmissibleIdeals

variable {R A : Type*} [CommRing R] [LieAdmissibleRing A] [LieAdmissibleAlgebra R A]

/-- Over a Lie-admissible algebra, the commutator bracket of two Lie ideals is a Lie ideal, proved
by Jacobi's `leibniz_lie` derivation law. -/
theorem IsLieIdeal.bracketSubmodule {U V : Submodule R A} (hU : IsLieIdeal R U)
    (hV : IsLieIdeal R V) : IsLieIdeal R (PaperLib.LieAdmissible.bracketSubmodule R U V) := by
  intro z hz x; rw [← lie_skew]
  refine neg_mem (bracketSubmodule_induction hz ?_ (by simp) ?_ ?_)
  · intro u hu v hv; rw [leibniz_lie]
    exact add_mem (lie_mem_bracketSubmodule (hU.lie_mem_left x hu) hv)
      (lie_mem_bracketSubmodule hu (hV.lie_mem_left x hv))
  · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
  · intro r y hy; rw [lie_smul]; exact Submodule.smul_mem _ r hy

/-- Bundle a submodule satisfying `IsLieIdeal R V` as a `LieIdeal R A`. -/
def IsLieIdeal.toLieIdeal {V : Submodule R A} (hV : IsLieIdeal R V) : LieIdeal R A where
  toSubmodule := V
  lie_mem {x _} hm := hV.lie_mem_left x hm

@[simp, grind =] theorem IsLieIdeal.toSubmodule_toLieIdeal {V : Submodule R A}
    (hV : IsLieIdeal R V) : hV.toLieIdeal.toSubmodule = V := by
  unfold IsLieIdeal.toLieIdeal; rfl

@[simp, grind =] theorem IsLieIdeal.mem_toLieIdeal {V : Submodule R A} (hV : IsLieIdeal R V)
    {x : A} : x ∈ hV.toLieIdeal ↔ x ∈ V := Iff.rfl

/-- Every `LieIdeal R A` satisfies `IsLieIdeal R` on its underlying `R`-submodule. -/
theorem isLieIdeal_toSubmodule (I : LieIdeal R A) : IsLieIdeal R I.toSubmodule := by
  intro v hv x; change ⁅v, x⁆ ∈ I; rw [← lie_skew]; exact I.neg_mem (I.lie_mem hv)

variable (R A) in
/-- Canonical order isomorphism between `R`-submodules satisfying `IsLieIdeal R` and Mathlib's
`LieIdeal R A` over a Lie-admissible `R`-algebra `A`. -/
def lieIdealOrderIso : {V : Submodule R A // IsLieIdeal R V} ≃o LieIdeal R A where
  toFun V := V.2.toLieIdeal
  invFun I := ⟨I.toSubmodule, isLieIdeal_toSubmodule I⟩
  left_inv V := Subtype.ext V.2.toSubmodule_toLieIdeal
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem lieIdealOrderIso_apply (V : {V : Submodule R A // IsLieIdeal R V}) :
    lieIdealOrderIso R A V = V.2.toLieIdeal := by unfold lieIdealOrderIso; rfl

@[simp, grind =] theorem lieIdealOrderIso_symm_apply (I : LieIdeal R A) :
    (lieIdealOrderIso R A).symm I = ⟨I.toSubmodule, isLieIdeal_toSubmodule I⟩ := by
  unfold lieIdealOrderIso; rfl

end LieAdmissibleIdeals

/-! ### 3. Central chains of ideals and Jennings's criterion -/

section CentralChains

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

variable (R) in
/-- An `ℕ`-indexed family `𝒜` of `R`-submodules of `A` is a *central ideal chain* (indexed from
`1`) if `𝒜 1 = ⊤`, each `𝒜 i` (`i ≥ 1`) is a two-sided ideal, `𝒜 (i + 1) ≤ 𝒜 i`, and
`commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1)` for all `i ≥ 1`. -/
def IsCentralIdealChain (𝒜 : ℕ → Submodule R A) : Prop :=
  𝒜 1 = ⊤ ∧ (∀ i ≥ 1, IsTwoSidedIdeal R (𝒜 i)) ∧ (∀ i ≥ 1, 𝒜 (i + 1) ≤ 𝒜 i) ∧
    (∀ i ≥ 1, commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1))

variable (R) in
theorem isCentralIdealChain_def (𝒜 : ℕ → Submodule R A) :
    IsCentralIdealChain R 𝒜 =
      (𝒜 1 = ⊤ ∧ (∀ i ≥ 1, IsTwoSidedIdeal R (𝒜 i)) ∧ (∀ i ≥ 1, 𝒜 (i + 1) ≤ 𝒜 i) ∧
        (∀ i ≥ 1, commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1))) := by
  unfold IsCentralIdealChain; rfl

@[grind =] theorem isCentralIdealChain_iff {𝒜 : ℕ → Submodule R A} :
    IsCentralIdealChain R 𝒜 ↔
      𝒜 1 = ⊤ ∧ (∀ i ≥ 1, IsTwoSidedIdeal R (𝒜 i)) ∧ (∀ i ≥ 1, 𝒜 (i + 1) ≤ 𝒜 i) ∧
        (∀ i ≥ 1, commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1)) := Iff.rfl

/-- Every central ideal chain is antitone on `{i : ℕ | 1 ≤ i}`. -/
theorem IsCentralIdealChain.antitone_on {𝒜 : ℕ → Submodule R A} (h𝒜 : IsCentralIdealChain R 𝒜)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : 𝒜 j ≤ 𝒜 i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hj : i ≤ j := Nat.le_of_lt_succ hlt
      exact (h𝒜.2.2.1 j (hi.trans hj)).trans (ih hj)

variable (R A) in
/-- The *lower central ideal chain* of `A`, indexed with `A_0 = A_1 = ⊤` and
`A_{i + 1} = commutatorIdeal R A_i ⊤` for `i ≥ 1`. -/
def lowerCentralIdealChain : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => commutatorIdeal R (lowerCentralIdealChain (n + 1)) ⊤

@[simp, grind =] theorem lowerCentralIdealChain_zero : lowerCentralIdealChain R A 0 = ⊤ := by
  unfold lowerCentralIdealChain; rfl

@[simp, grind =] theorem lowerCentralIdealChain_one : lowerCentralIdealChain R A 1 = ⊤ := by
  unfold lowerCentralIdealChain; rfl

/-- Recurrence
`lowerCentralIdealChain R A (i + 1) = commutatorIdeal R (lowerCentralIdealChain R A i) ⊤`
for `1 ≤ i`. -/
theorem lowerCentralIdealChain_succ {i : ℕ} (hi : 1 ≤ i) :
    lowerCentralIdealChain R A (i + 1) = commutatorIdeal R (lowerCentralIdealChain R A i) ⊤ :=
  match i, hi with | _ + 1, _ => rfl

/-- Symmetric recurrence
`lowerCentralIdealChain R A (i + 1) = commutatorIdeal R ⊤ (lowerCentralIdealChain R A i)` for
`1 ≤ i`. -/
theorem lowerCentralIdealChain_succ' {i : ℕ} (hi : 1 ≤ i) :
    lowerCentralIdealChain R A (i + 1) = commutatorIdeal R ⊤ (lowerCentralIdealChain R A i) := by
  rw [lowerCentralIdealChain_succ hi, commutatorIdeal_comm]

@[simp, grind =] theorem lowerCentralIdealChain_two :
    lowerCentralIdealChain R A 2 = commutatorIdeal R ⊤ ⊤ := by
  unfold lowerCentralIdealChain; rfl

/-- Every term of `lowerCentralIdealChain R A` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdeal_lowerCentralIdealChain (i : ℕ) :
    IsTwoSidedIdeal R (lowerCentralIdealChain R A i) :=
  match i with
  | 0 => isTwoSidedIdeal_top
  | 1 => isTwoSidedIdeal_top
  | _ + 2 => isTwoSidedIdeal_commutatorIdeal _ _

/-- Every term of `lowerCentralIdealChain R A` is a Lie ideal of `A`. -/
theorem isLieIdeal_lowerCentralIdealChain (i : ℕ) :
    IsLieIdeal R (lowerCentralIdealChain R A i) :=
  (isTwoSidedIdeal_lowerCentralIdealChain i).isLieIdeal

/-- `lowerCentralIdealChain R A` is antitone on `ℕ`. -/
theorem antitone_lowerCentralIdealChain : Antitone (lowerCentralIdealChain R A) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  match n with
  | 0 => exact le_rfl
  | k + 1 =>
    change commutatorIdeal R (lowerCentralIdealChain R A (k + 1)) ⊤ ≤
      lowerCentralIdealChain R A (k + 1)
    rw [commutatorIdeal_le_of_isTwoSidedIdeal (isTwoSidedIdeal_lowerCentralIdealChain (k + 1))]
    exact fun _ hx y _ ↦ (isLieIdeal_lowerCentralIdealChain (k + 1)).lie_mem_right hx y

/-- `lowerCentralIdealChain R A` forms a central ideal chain. -/
theorem isCentralIdealChain_lowerCentralIdealChain :
    IsCentralIdealChain R (lowerCentralIdealChain R A) :=
  ⟨rfl, fun i _ ↦ isTwoSidedIdeal_lowerCentralIdealChain i,
    fun i _ ↦ antitone_lowerCentralIdealChain (Nat.le_succ i),
    fun _ hi ↦ (lowerCentralIdealChain_succ' hi).symm.le⟩

/-- Extremality of `lowerCentralIdealChain`: for any chain `𝒜 : ℕ → Submodule R A` with
`⊤ ≤ 𝒜 1` and `commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1)` for all `i ≥ 1` (in particular any central
ideal chain), `lowerCentralIdealChain R A i ≤ 𝒜 i` holds for every `i ≥ 1`. -/
theorem lowerCentralIdealChain_le_of_commutatorIdeal_le {𝒜 : ℕ → Submodule R A}
    (h₁ : ⊤ ≤ 𝒜 1) (hstep : ∀ i ≥ 1, commutatorIdeal R ⊤ (𝒜 i) ≤ 𝒜 (i + 1)) :
    ∀ i ≥ 1, lowerCentralIdealChain R A i ≤ 𝒜 i := by
  intro i hi
  induction i with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact h₁
    · rw [lowerCentralIdealChain_succ' hk1]
      exact (commutatorIdeal_mono le_rfl (ih hk1)).trans (hstep k hk1)

variable (R A) in
/-- `A` is *of finite central class* over `R` if `lowerCentralIdealChain R A n = ⊥` for some
`n ≥ 1`. -/
def IsFiniteCentralClass : Prop := ∃ n ≥ 1, lowerCentralIdealChain R A n = ⊥

variable (R A) in
theorem isFiniteCentralClass_def :
    IsFiniteCentralClass R A = (∃ n ≥ 1, lowerCentralIdealChain R A n = ⊥) := by
  unfold IsFiniteCentralClass; rfl

@[grind =] theorem isFiniteCentralClass_iff :
    IsFiniteCentralClass R A ↔ ∃ n ≥ 1, lowerCentralIdealChain R A n = ⊥ := Iff.rfl

/-- Jennings's central-chain criterion: `A` is of finite central class iff `A` admits a central
ideal chain `𝒜` reaching `𝒜 (m + 1) = ⊥` for some `m : ℕ`. -/
theorem isFiniteCentralClass_iff_exists_centralIdealChain :
    IsFiniteCentralClass R A ↔
      ∃ (𝒜 : ℕ → Submodule R A) (m : ℕ), IsCentralIdealChain R 𝒜 ∧ 𝒜 (m + 1) = ⊥ := by
  rw [isFiniteCentralClass_iff]
  constructor
  · rintro ⟨n, hn, hbot⟩
    refine ⟨lowerCentralIdealChain R A, n - 1, isCentralIdealChain_lowerCentralIdealChain, ?_⟩
    rwa [Nat.sub_add_cancel hn]
  · rintro ⟨𝒜, m, h𝒜, hbot⟩
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), eq_bot_iff.2 ?_⟩
    rw [← hbot]
    exact lowerCentralIdealChain_le_of_commutatorIdeal_le h𝒜.1.symm.le h𝒜.2.2.2 (m + 1)
      (Nat.succ_le_succ (Nat.zero_le m))

variable (R A) in
/-- The *central class* of `A` over `R`, defined as the smallest `k : ℕ` such that
`lowerCentralIdealChain R A (k + 1) = ⊥` (taking value `0` when no such `k` exists). -/
noncomputable def centralClass : ℕ := sInf {k : ℕ | lowerCentralIdealChain R A (k + 1) = ⊥}

variable (R A) in
theorem centralClass_def :
    centralClass R A = sInf {k : ℕ | lowerCentralIdealChain R A (k + 1) = ⊥} := by
  unfold centralClass; rfl

/-- When `A` is of finite central class, `lowerCentralIdealChain R A (centralClass R A + 1) = ⊥`. -/
theorem lowerCentralIdealChain_centralClass_succ_eq_bot (h : IsFiniteCentralClass R A) :
    lowerCentralIdealChain R A (centralClass R A + 1) = ⊥ := by
  obtain ⟨n, hn, hbot⟩ := h
  have hmem : n - 1 ∈ {k : ℕ | lowerCentralIdealChain R A (k + 1) = ⊥} := by
    simpa only [Set.mem_ofPred_eq, Nat.sub_add_cancel hn] using hbot
  exact Nat.sInf_mem ⟨n - 1, hmem⟩

/-- Minimality of `centralClass`: if `lowerCentralIdealChain R A (k + 1) = ⊥`, then
`centralClass R A ≤ k`. -/
theorem centralClass_le_of_eq_bot {k : ℕ} (hk : lowerCentralIdealChain R A (k + 1) = ⊥) :
    centralClass R A ≤ k :=
  Nat.sInf_le hk

/-- For an algebra of finite central class, `centralClass R A = 0` iff `A` is a subsingleton. -/
theorem centralClass_eq_zero_iff (h : IsFiniteCentralClass R A) :
    centralClass R A = 0 ↔ Subsingleton A := by
  constructor
  · intro h0
    have hbot : lowerCentralIdealChain R A 1 = ⊥ := by
      simpa only [h0, zero_add] using lowerCentralIdealChain_centralClass_succ_eq_bot h
    rw [lowerCentralIdealChain_one] at hbot
    rw [← Submodule.subsingleton_iff R]
    exact subsingleton_of_bot_eq_top hbot.symm
  · intro _
    exact Nat.eq_zero_of_le_zero (centralClass_le_of_eq_bot (Subsingleton.elim _ _))

/-- Every nontrivial algebra of finite central class has positive central class
`1 ≤ centralClass R A`. -/
theorem pos_centralClass_of_nontrivial [Nontrivial A] (h : IsFiniteCentralClass R A) :
    1 ≤ centralClass R A := by
  rw [Nat.one_le_iff_ne_zero]; intro h0
  exact not_subsingleton A ((centralClass_eq_zero_iff h).1 h0)

end CentralChains

/-! ### 4. Plenary subspace powers and nilpotency index -/

section PlenaryPowers

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

variable (R) in
/-- Recursive *plenary powers* `V^{(n)}` of an `R`-submodule `V ≤ A`, with `V^{(0)} = ⊤`,
`V^{(1)} = V`, and `V^{(n)} = ⨆ i ∈ Ico 1 n, mulSubmodule R V^{(i)} V^{(n - i)}` for `n ≥ 2`. -/
def plenaryPow (V : Submodule R A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => V
  | m + 2 =>
    ⨆ i ∈ Finset.Ico 1 (m + 2), mulSubmodule R (plenaryPow V i) (plenaryPow V (m + 2 - i))
termination_by n => n
decreasing_by
  · simp_all only [Finset.mem_Ico]
  · simp_all only [Finset.mem_Ico]; omega

@[simp, grind =] theorem plenaryPow_zero (V : Submodule R A) : plenaryPow R V 0 = ⊤ := by
  rw [plenaryPow]

@[simp, grind =] theorem plenaryPow_one (V : Submodule R A) : plenaryPow R V 1 = V := by
  rw [plenaryPow]

/-- Defining supremum recurrence for `plenaryPow R V n` when `2 ≤ n`. -/
theorem plenaryPow_of_two_le {V : Submodule R A} {n : ℕ} (hn : 2 ≤ n) :
    plenaryPow R V n =
      ⨆ i ∈ Finset.Ico 1 n, mulSubmodule R (plenaryPow R V i) (plenaryPow R V (n - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [plenaryPow]

@[simp, grind =] theorem plenaryPow_two (V : Submodule R A) :
    plenaryPow R V 2 = mulSubmodule R V V := by
  rw [plenaryPow_of_two_le le_rfl]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  simp [hIco]

/-- Submultiplicativity
`mulSubmodule R (plenaryPow R V i) (plenaryPow R V j) ≤ plenaryPow R V (i + j)` for `1 ≤ i` and
`1 ≤ j`. -/
theorem mulSubmodule_plenaryPow_le {V : Submodule R A} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mulSubmodule R (plenaryPow R V i) (plenaryPow R V j) ≤ plenaryPow R V (i + j) := by
  rw [plenaryPow_of_two_le (n := i + j) (by omega)]
  refine le_iSup₂_of_le i (Finset.mem_Ico.2 ⟨hi, by omega⟩) ?_
  rw [Nat.add_sub_cancel_left]

/-- Monotonicity of `plenaryPow` with respect to the base submodule. -/
@[gcongr] theorem plenaryPow_mono {U V : Submodule R A} (hUV : U ≤ V) (n : ℕ) :
    plenaryPow R U n ≤ plenaryPow R V n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simpa using hUV
    | m + 2 =>
      rw [plenaryPow_of_two_le (V := U) (by omega), plenaryPow_of_two_le (V := V) (by omega)]
      refine iSup₂_mono fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact mulSubmodule_mono (ih i hi.2) (ih (m + 2 - i) (by omega))

/-- For any two-sided ideal `V`, the plenary power filtration `plenaryPow R V` is antitone. -/
theorem IsTwoSidedIdeal.antitone_plenaryPow {V : Submodule R A} (hI : IsTwoSidedIdeal R V) :
    Antitone (plenaryPow R V) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [plenaryPow_two, plenaryPow_one, mulSubmodule_le_iff]
      exact fun x hx y _ ↦ hI.mul_mem_right hx y
    | k + 2 =>
      rw [plenaryPow_of_two_le (n := k + 3) (by omega)]
      refine iSup₂_le fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · have hm : k + 3 - 1 = (k + 1) + 1 := by omega
        rw [hm]
        exact (mulSubmodule_mono le_rfl (ih (k + 1) (by omega))).trans
          (by simpa only [Nat.add_comm 1 (k + 1)] using
            mulSubmodule_plenaryPow_le le_rfl (Nat.succ_le_succ (Nat.zero_le k)))
      · have hi' : i = (i - 1) + 1 := by omega
        have hstep : plenaryPow R V i ≤ plenaryPow R V (i - 1) := by
          simpa only [← hi'] using ih (i - 1) (by omega)
        have hsum : i - 1 + (k + 3 - i) = k + 2 := by omega
        exact (mulSubmodule_mono hstep le_rfl).trans
          (hsum ▸ mulSubmodule_plenaryPow_le (by omega) (by omega))

/-- Plenary powers of `⊥` vanish in every positive degree `n ≥ 1`. -/
theorem plenaryPow_bot {n : ℕ} (hn : 1 ≤ n) : plenaryPow R (⊥ : Submodule R A) n = ⊥ :=
  eq_bot_iff.2 ((isTwoSidedIdeal_bot.antitone_plenaryPow hn).trans (plenaryPow_one ⊥).le)

variable (R) in
/-- An `R`-submodule `V ≤ A` is *plenary nilpotent* (nilpotent in the nonassociative sense) if
`plenaryPow R V n = ⊥` for some `n ≥ 1`. -/
def IsPlenaryNilpotent (V : Submodule R A) : Prop := ∃ n ≥ 1, plenaryPow R V n = ⊥

variable (R) in
theorem isPlenaryNilpotent_def (V : Submodule R A) :
    IsPlenaryNilpotent R V = (∃ n ≥ 1, plenaryPow R V n = ⊥) := by
  unfold IsPlenaryNilpotent; rfl

@[grind =] theorem isPlenaryNilpotent_iff {V : Submodule R A} :
    IsPlenaryNilpotent R V ↔ ∃ n ≥ 1, plenaryPow R V n = ⊥ := Iff.rfl

/-- The zero submodule `⊥` is plenary nilpotent. -/
theorem isPlenaryNilpotent_bot : IsPlenaryNilpotent R (⊥ : Submodule R A) :=
  ⟨1, le_rfl, plenaryPow_one ⊥⟩

/-- Submodules contained in a plenary nilpotent submodule are plenary nilpotent. -/
theorem IsPlenaryNilpotent.mono {U V : Submodule R A} (hV : IsPlenaryNilpotent R V)
    (hUV : U ≤ V) : IsPlenaryNilpotent R U := by
  obtain ⟨n, hn, hbot⟩ := hV
  exact ⟨n, hn, eq_bot_iff.2 ((plenaryPow_mono hUV n).trans hbot.le)⟩

variable (R) in
/-- The *plenary nilpotency index* of an `R`-submodule `V ≤ A`, defined as the smallest `n : ℕ`
such that `plenaryPow R V n = ⊥`. -/
noncomputable def plenaryNilpotencyIndex (V : Submodule R A) : ℕ :=
  sInf {n : ℕ | plenaryPow R V n = ⊥}

variable (R) in
theorem plenaryNilpotencyIndex_def (V : Submodule R A) :
    plenaryNilpotencyIndex R V = sInf {n : ℕ | plenaryPow R V n = ⊥} := by
  unfold plenaryNilpotencyIndex; rfl

/-- For a plenary nilpotent submodule `V`, `plenaryPow R V (plenaryNilpotencyIndex R V) = ⊥`. -/
theorem plenaryPow_plenaryNilpotencyIndex_eq_bot {V : Submodule R A}
    (h : IsPlenaryNilpotent R V) :
    plenaryPow R V (plenaryNilpotencyIndex R V) = ⊥ := by
  obtain ⟨n, _, hn⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | plenaryPow R V k = ⊥}) ⟨n, hn⟩

/-- Minimality of `plenaryNilpotencyIndex`: if `plenaryPow R V n = ⊥`, then
`plenaryNilpotencyIndex R V ≤ n`. -/
theorem plenaryNilpotencyIndex_le_of_eq_bot {V : Submodule R A} {n : ℕ}
    (hn : plenaryPow R V n = ⊥) : plenaryNilpotencyIndex R V ≤ n :=
  Nat.sInf_le hn

/-- When `A` is nontrivial, `plenaryPow R V 0 = ⊤ ≠ ⊥`, so `plenaryNilpotencyIndex R V` coincides
with `sInf {n : ℕ | 1 ≤ n ∧ plenaryPow R V n = ⊥}`. -/
theorem plenaryNilpotencyIndex_eq_sInf_pos [Nontrivial A] (V : Submodule R A) :
    plenaryNilpotencyIndex R V = sInf {n : ℕ | 1 ≤ n ∧ plenaryPow R V n = ⊥} := by
  rw [plenaryNilpotencyIndex_def]; congr 1; ext n
  simp only [Set.mem_ofPred_eq, iff_and_self]; intro hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [plenaryPow_zero] at hn; exact absurd hn top_ne_bot
  · exact hpos

/-- Over a nontrivial algebra `A`, every plenary nilpotent submodule `V` satisfies
`1 ≤ plenaryNilpotencyIndex R V`. -/
theorem one_le_plenaryNilpotencyIndex [Nontrivial A] {V : Submodule R A}
    (h : IsPlenaryNilpotent R V) : 1 ≤ plenaryNilpotencyIndex R V := by
  rw [Nat.one_le_iff_ne_zero]; intro h0
  have hbot := plenaryPow_plenaryNilpotencyIndex_eq_bot h
  rw [h0, plenaryPow_zero] at hbot; exact top_ne_bot hbot

end PlenaryPowers

/-! ### 5. Lower central Lie chain and higher commutator ideals -/

section LieLowerChain

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

variable (R A) in
/-- The *lower central Lie chain* `L_i` of `A` (indexed from `1`, with `L_0 = L_1 = ⊤`), defined
recursively by `L_{i + 1} = bracketSubmodule R ⊤ L_i` for `i ≥ 1`. -/
def lieLowerChain : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => bracketSubmodule R ⊤ (lieLowerChain (n + 1))

@[simp, grind =] theorem lieLowerChain_zero : lieLowerChain R A 0 = ⊤ := by
  unfold lieLowerChain; rfl

@[simp, grind =] theorem lieLowerChain_one : lieLowerChain R A 1 = ⊤ := by
  unfold lieLowerChain; rfl

/-- Recurrence `lieLowerChain R A (i + 1) = bracketSubmodule R ⊤ (lieLowerChain R A i)` for
`1 ≤ i`. -/
theorem lieLowerChain_succ {i : ℕ} (hi : 1 ≤ i) :
    lieLowerChain R A (i + 1) = bracketSubmodule R ⊤ (lieLowerChain R A i) :=
  match i, hi with | _ + 1, _ => rfl

@[simp, grind =] theorem lieLowerChain_two :
    lieLowerChain R A 2 = bracketSubmodule R ⊤ ⊤ := by
  unfold lieLowerChain; rfl

/-- `lieLowerChain R A` is antitone on `ℕ`. -/
theorem antitone_lieLowerChain : Antitone (lieLowerChain R A) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero => exact le_top
    | succ _ => exact bracketSubmodule_mono le_rfl ih

variable (R A) in
/-- The `i`-th *commutator ideal* `I_i` of `A`, defined as the two-sided ideal closure
`idealSpan R (lieLowerChain R A i)` of the `i`-th lower central Lie submodule. -/
def ithCommutatorIdeal (i : ℕ) : Submodule R A := idealSpan R (lieLowerChain R A i)

variable (R A) in
theorem ithCommutatorIdeal_def (i : ℕ) :
    ithCommutatorIdeal R A i = idealSpan R (lieLowerChain R A i) := by
  unfold ithCommutatorIdeal; rfl

@[simp, grind =] theorem ithCommutatorIdeal_zero : ithCommutatorIdeal R A 0 = ⊤ := by
  simp [ithCommutatorIdeal_def]

@[simp, grind =] theorem ithCommutatorIdeal_one : ithCommutatorIdeal R A 1 = ⊤ := by
  simp [ithCommutatorIdeal_def]

@[simp, grind =] theorem ithCommutatorIdeal_two :
    ithCommutatorIdeal R A 2 = commutatorIdeal R ⊤ ⊤ := by
  rw [ithCommutatorIdeal_def, lieLowerChain_two, commutatorIdeal_def]

/-- Inclusion `lieLowerChain R A i ≤ ithCommutatorIdeal R A i`. -/
theorem lieLowerChain_le_ithCommutatorIdeal (i : ℕ) :
    lieLowerChain R A i ≤ ithCommutatorIdeal R A i :=
  le_idealSpan _

/-- Every `ithCommutatorIdeal R A i` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdeal_ithCommutatorIdeal (i : ℕ) :
    IsTwoSidedIdeal R (ithCommutatorIdeal R A i) :=
  isTwoSidedIdeal_idealSpan _

/-- `ithCommutatorIdeal R A` is antitone on `ℕ`. -/
theorem antitone_ithCommutatorIdeal : Antitone (ithCommutatorIdeal R A) :=
  fun _ _ h ↦ idealSpan_mono (antitone_lieLowerChain h)

/-- Comparison between the higher commutator ideals generated by `lieLowerChain` and Jennings's
iterated `lowerCentralIdealChain`: `ithCommutatorIdeal R A i ≤ lowerCentralIdealChain R A i` for
every `i : ℕ`. -/
theorem ithCommutatorIdeal_le_lowerCentralIdealChain (i : ℕ) :
    ithCommutatorIdeal R A i ≤ lowerCentralIdealChain R A i := by
  rw [ithCommutatorIdeal_def,
    idealSpan_le_of_isTwoSidedIdeal (isTwoSidedIdeal_lowerCentralIdealChain i)]
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero => exact le_rfl
    | succ m =>
      change bracketSubmodule R ⊤ (lieLowerChain R A (m + 1)) ≤
        commutatorIdeal R (lowerCentralIdealChain R A (m + 1)) ⊤
      rw [commutatorIdeal_comm]
      exact (bracketSubmodule_mono le_rfl ih).trans (bracketSubmodule_le_commutatorIdeal _ _)

end LieLowerChain

section LieAdmissibleLowerChain

variable {R A : Type*} [CommRing R] [LieAdmissibleRing A] [LieAdmissibleAlgebra R A]

/-- Over a Lie-admissible algebra, every term `lieLowerChain R A i` is a Lie ideal of `A`. -/
theorem isLieIdeal_lieLowerChain (i : ℕ) : IsLieIdeal R (lieLowerChain R A i) := by
  induction i with
  | zero => exact isLieIdeal_top
  | succ k ih =>
    cases k with
    | zero => exact isLieIdeal_top
    | succ _ => exact isLieIdeal_top.bracketSubmodule ih

/-- Over a Lie-admissible algebra, the `1`-indexed `lieLowerChain` shifts to match Mathlib's
`0`-indexed `LieModule.lowerCentralSeries R A A` as `R`-submodules. -/
@[simp, grind =] theorem lieLowerChain_succ_eq_lowerCentralSeries (k : ℕ) :
    lieLowerChain R A (k + 1) = (LieModule.lowerCentralSeries R A A k).toSubmodule := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lieLowerChain_succ (Nat.succ_le_succ (Nat.zero_le k)), ih,
      LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      bracketSubmodule_def]
    congr 1

/-- Jacobi submultiplicativity of the lower central Lie chain:
`bracketSubmodule R (lieLowerChain R A i) (lieLowerChain R A j) ≤ lieLowerChain R A (i + j)` for
all `1 ≤ i` and `1 ≤ j`. -/
theorem bracketSubmodule_lieLowerChain_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    bracketSubmodule R (lieLowerChain R A i) (lieLowerChain R A j) ≤
      lieLowerChain R A (i + j) := by
  induction j generalizing i with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [lieLowerChain_one, bracketSubmodule_comm, ← lieLowerChain_succ hi]
    · rw [lieLowerChain_succ hk1, bracketSubmodule_le_iff]
      intro u hu z hz
      refine bracketSubmodule_induction hz ?_ (by simp) ?_ ?_
      · intro x _ v hv; rw [leibniz_lie]
        have hux : ⁅u, x⁆ ∈ lieLowerChain R A (i + 1) := by
          rw [lieLowerChain_succ hi, bracketSubmodule_comm]
          exact lie_mem_bracketSubmodule hu Submodule.mem_top
        have hterm1 : ⁅⁅u, x⁆, v⁆ ∈ lieLowerChain R A (i + (k + 1)) := by
          have hsub := ih (i := i + 1) (by omega) hk1 (lie_mem_bracketSubmodule hux hv)
          have heq : i + 1 + k = i + (k + 1) := by omega
          exact heq ▸ hsub
        have huv : ⁅u, v⁆ ∈ lieLowerChain R A (i + k) :=
          ih hi hk1 (lie_mem_bracketSubmodule hu hv)
        have hterm2 : ⁅x, ⁅u, v⁆⁆ ∈ lieLowerChain R A (i + (k + 1)) := by
          rw [← Nat.add_assoc, lieLowerChain_succ (by omega)]
          exact lie_mem_bracketSubmodule Submodule.mem_top huv
        exact add_mem hterm1 hterm2
      · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · intro r y hy; rw [lie_smul]; exact Submodule.smul_mem _ r hy

/-- Over a Lie-admissible `R`-algebra `A`, the lower central Lie chain reaches `⊥` iff the
associated Lie algebra `A⁻` is nilpotent (`LieModule.IsNilpotent A A`). -/
theorem exists_lieLowerChain_eq_bot_iff_isNilpotent :
    (∃ i ≥ 1, lieLowerChain R A i = ⊥) ↔ LieModule.IsNilpotent A A := by
  rw [LieModule.isNilpotent_iff R A A]
  constructor
  · rintro ⟨i, hi, hbot⟩
    refine ⟨i - 1, ?_⟩
    rw [← LieSubmodule.toSubmodule_eq_bot, ← lieLowerChain_succ_eq_lowerCentralSeries,
      Nat.sub_add_cancel hi, hbot]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
    rw [lieLowerChain_succ_eq_lowerCentralSeries, hk, LieSubmodule.bot_toSubmodule]

end LieAdmissibleLowerChain

end PaperLib.LieAdmissible
