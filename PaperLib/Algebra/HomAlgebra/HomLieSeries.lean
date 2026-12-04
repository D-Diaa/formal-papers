module

public import PaperLib.Algebra.HomAlgebra.NHomLie
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Subalgebras, Ideals, Center, and Derived/Central Series of $n$-Hom-Lie Algebras

Subobjects and solvability/nilpotency theory for skew-symmetric $n$-ary Hom-algebras and
$n$-Hom-Lie algebras over a commutative ring `R`, including weak and Hom-subalgebras, weak and
Hom-ideals, simplicity, the center $Z(\mathcal{A})$, the $k$-derived series $D_k^p(I)$, the
$k$-central descending series $C_k^p(I)$, $k$-solvability and $k$-nilpotency with their classes,
image preservation under surjective weak morphisms, weak-ideal and Hom-ideal properties of
consecutive terms, and nontriviality of the center of nontrivial nilpotent algebras.

## Main declarations

- `HomAlgebra.SkewNAryHomAlgebra.IsWeakSubalgebra`,
  `HomAlgebra.SkewNAryHomAlgebra.IsHomSubalgebra`,
  `HomAlgebra.SkewNAryHomAlgebra.IsWeakIdealIn`, `HomAlgebra.SkewNAryHomAlgebra.IsHomIdealIn`,
  `HomAlgebra.SkewNAryHomAlgebra.IsWeakIdeal`, `HomAlgebra.SkewNAryHomAlgebra.IsHomIdeal`,
  `HomAlgebra.SkewNAryHomAlgebra.IsSimple`: subalgebras, ideals, relative ideals, and simplicity.
- `HomAlgebra.SkewNAryHomAlgebra.bracketSubmodule`,
  `HomAlgebra.SkewNAryHomAlgebra.derivedSeries`, `HomAlgebra.SkewNAryHomAlgebra.centralSeries`,
  `HomAlgebra.SkewNAryHomAlgebra.center`: subspace bracket span, $k$-derived series, $k$-central
  descending series, and center.
- `HomAlgebra.SkewNAryHomAlgebra.IsSolvable`, `HomAlgebra.SkewNAryHomAlgebra.IsSolvableOfClass`,
  `HomAlgebra.SkewNAryHomAlgebra.IsNilpotent`, `HomAlgebra.SkewNAryHomAlgebra.IsNilpotentOfClass`:
  $k$-solvability and $k$-nilpotency predicates and exact classes.
- `HomAlgebra.SkewNAryHomAlgebra.WeakHom.map_derivedSeries`,
  `HomAlgebra.SkewNAryHomAlgebra.WeakHom.map_centralSeries`,
  `HomAlgebra.SkewNAryHomAlgebra.derivedSeries_succ_isWeakIdealIn`,
  `HomAlgebra.SkewNAryHomAlgebra.centralSeries_succ_isWeakIdealIn`,
  `HomAlgebra.SkewNAryHomAlgebra.derivedSeries_succ_isHomIdealIn`,
  `HomAlgebra.SkewNAryHomAlgebra.centralSeries_succ_isHomIdealIn`,
  `HomAlgebra.SkewNAryHomAlgebra.isNilpotentOfClass_succ_iff_centralSeries_le_center`,
  `HomAlgebra.SkewNAryHomAlgebra.center_ne_bot_of_isNilpotent`: core structural theorems and
  isomorphism invariance.
-/

public section

universe u v w

namespace HomAlgebra

namespace SkewNAryHomAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

private theorem map_eq_bot_iff_of_inj {f : M →ₗ[R] N} (hf : Function.Injective f)
    (S : Submodule R M) : Submodule.map f S = ⊥ ↔ S = ⊥ := by
  simp only [Submodule.eq_bot_iff, Submodule.mem_map]
  constructor
  · intro h x hx
    exact hf (by simpa using h (f x) ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [h x hx, map_zero]

private theorem mem_of_units_smul_mem {S : Submodule R M} {u : ℤˣ} {z : M}
    (h : u • z ∈ S) : z ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    simpa using S.neg_mem h

private theorem eq_zero_of_units_smul_eq_zero {u : ℤˣ} {z : M} (h : u • z = 0) : z = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    exact neg_eq_zero.mp h

/-! ### 1. Subalgebras, Ideals, and Simplicity -/

/-- A subspace `S` is a *weak subalgebra* of `A` if it is closed under the $n$-ary bracket. -/
def IsWeakSubalgebra {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Submodule R M) : Prop :=
  ∀ x : Fin n → M, (∀ i, x i ∈ S) → A.bracket x ∈ S

/-- Propositional unfolding of `IsWeakSubalgebra`. -/
theorem isWeakSubalgebra_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Submodule R M) :
    A.IsWeakSubalgebra S = (∀ x : Fin n → M, (∀ i, x i ∈ S) → A.bracket x ∈ S) := by rfl

/-- A subspace `S` is a *Hom-subalgebra* of `A` if it is a weak subalgebra invariant under every
twisting map `α_i`. -/
def IsHomSubalgebra {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Submodule R M) : Prop :=
  A.IsWeakSubalgebra S ∧ ∀ (i : Fin (n - 1)) (x : M), x ∈ S → A.twists i x ∈ S

/-- Propositional unfolding of `IsHomSubalgebra`. -/
theorem isHomSubalgebra_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Submodule R M) :
    A.IsHomSubalgebra S =
      (A.IsWeakSubalgebra S ∧ ∀ (i : Fin (n - 1)) (x : M), x ∈ S → A.twists i x ∈ S) := by rfl

/-- A subspace `J ⊆ S` is a *weak ideal of `S`* if bracketing one element of `J` with `n - 1`
elements of `S` always lands in `J`. -/
def IsWeakIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n) (J S : Submodule R M) : Prop :=
  J ≤ S ∧ ∀ (x : Fin n → M) (k : Fin n), x k ∈ J → (∀ i, x i ∈ S) → A.bracket x ∈ J

/-- Propositional unfolding of `IsWeakIdealIn`. -/
theorem isWeakIdealIn_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (J S : Submodule R M) :
    A.IsWeakIdealIn J S =
      (J ≤ S ∧ ∀ (x : Fin n → M) (k : Fin n), x k ∈ J → (∀ i, x i ∈ S) → A.bracket x ∈ J) := by
  rfl

/-- A subspace `J ⊆ S` is a *Hom-ideal of `S`* if it is a weak ideal of `S` and is invariant under
every twisting map `α_i`. -/
def IsHomIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n) (J S : Submodule R M) : Prop :=
  A.IsWeakIdealIn J S ∧ ∀ (i : Fin (n - 1)) (x : M), x ∈ J → A.twists i x ∈ J

/-- Propositional unfolding of `IsHomIdealIn`. -/
theorem isHomIdealIn_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (J S : Submodule R M) :
    A.IsHomIdealIn J S =
      (A.IsWeakIdealIn J S ∧ ∀ (i : Fin (n - 1)) (x : M), x ∈ J → A.twists i x ∈ J) := by rfl

/-- A subspace `I` is a *weak ideal* of `A` if `I` is a weak ideal of `⊤`. -/
def IsWeakIdeal {n : ℕ} (A : SkewNAryHomAlgebra R M n) (I : Submodule R M) : Prop :=
  A.IsWeakIdealIn I ⊤

/-- Propositional unfolding of `IsWeakIdeal`. -/
theorem isWeakIdeal_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (I : Submodule R M) :
    A.IsWeakIdeal I = A.IsWeakIdealIn I ⊤ := by rfl

/-- Simplified characterization of a weak ideal in `A` (in arity `m + 1`). -/
theorem isWeakIdeal_succ_iff {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1)) (I : Submodule R M) :
    A.IsWeakIdeal I ↔ ∀ (x : Fin m → M) (y : M), y ∈ I → A.bracket (Fin.snoc x y) ∈ I := by
  rw [isWeakIdeal_def, isWeakIdealIn_def]
  constructor
  · intro h x y hy
    exact h.2 (Fin.snoc x y) (Fin.last m) (by simpa using hy) (fun _ ↦ Submodule.mem_top)
  · intro h
    refine ⟨le_top, fun x k hk _ ↦ ?_⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
    have hperm : A.bracket (x ∘ σ) = Equiv.Perm.sign σ • A.bracket x := A.bracket.map_perm x σ
    have hlast : (x ∘ σ) (Fin.last m) ∈ I := by simp [σ, hk]
    have hsnoc : Fin.snoc (Fin.init (x ∘ σ)) ((x ∘ σ) (Fin.last m)) = x ∘ σ :=
      Fin.snoc_init_self (x ∘ σ)
    have hmem : A.bracket (x ∘ σ) ∈ I := by
      rw [← hsnoc]
      exact h _ _ hlast
    rw [hperm] at hmem
    exact mem_of_units_smul_mem hmem

/-- A subspace `I` is a *(Hom-)ideal* of `A` if it is a weak ideal invariant under every twisting
map `α_i`. -/
def IsHomIdeal {n : ℕ} (A : SkewNAryHomAlgebra R M n) (I : Submodule R M) : Prop :=
  A.IsHomIdealIn I ⊤

/-- Propositional unfolding of `IsHomIdeal`. -/
theorem isHomIdeal_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (I : Submodule R M) :
    A.IsHomIdeal I = A.IsHomIdealIn I ⊤ := by rfl

/-- The whole algebra `⊤` is always a Hom-ideal of `A`. -/
theorem isHomIdeal_top {n : ℕ} (A : SkewNAryHomAlgebra R M n) : A.IsHomIdeal ⊤ :=
  ⟨⟨le_refl _, fun _ _ _ _ ↦ Submodule.mem_top⟩, fun _ _ _ ↦ Submodule.mem_top⟩

/-- The trivial submodule `⊥` is always a Hom-ideal of `A` (for arity `m + 1`). -/
theorem isHomIdeal_bot {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1)) : A.IsHomIdeal ⊥ := by
  refine ⟨⟨bot_le, fun x k hk _ ↦ ?_⟩, fun i x hx ↦ ?_⟩
  · rw [Submodule.mem_bot] at hk ⊢
    exact A.bracket.map_coord_zero k hk
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- A Hom-ideal is a Hom-subalgebra when `0 < n`. -/
theorem IsHomIdeal.isHomSubalgebra {n : ℕ} {A : SkewNAryHomAlgebra R M n} {I : Submodule R M}
    (hI : A.IsHomIdeal I) (hn : 0 < n) : A.IsHomSubalgebra I :=
  ⟨fun x hx ↦ hI.1.2 x ⟨0, hn⟩ (hx ⟨0, hn⟩) (fun _ ↦ Submodule.mem_top), hI.2⟩

/-- A skew-symmetric $n$-ary Hom-algebra is *simple* if it is non-abelian and its only Hom-ideals
are `⊥` and `⊤`. -/
def IsSimple {n : ℕ} (A : SkewNAryHomAlgebra R M n) : Prop :=
  ¬ A.IsAbelian ∧ ∀ I : Submodule R M, A.IsHomIdeal I → I = ⊥ ∨ I = ⊤

/-- Propositional unfolding of `IsSimple`. -/
theorem isSimple_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.IsSimple = (¬ A.IsAbelian ∧ ∀ I : Submodule R M, A.IsHomIdeal I → I = ⊥ ∨ I = ⊤) := by rfl

/-! ### 2. Bracket Submodule, Derived Series, Central Descending Series, and Center -/

/-- The submodule spanned by all brackets `[x_1, ..., x_n]` with `x_i ∈ S i`. -/
def bracketSubmodule {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Fin n → Submodule R M) :
    Submodule R M :=
  Submodule.span R { z | ∃ x : Fin n → M, (∀ i, x i ∈ S i) ∧ A.bracket x = z }

/-- Definitional unfolding of `bracketSubmodule`. -/
theorem bracketSubmodule_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (S : Fin n → Submodule R M) :
    A.bracketSubmodule S =
      Submodule.span R { z | ∃ x : Fin n → M, (∀ i, x i ∈ S i) ∧ A.bracket x = z } := by rfl

/-- Any bracket of elements in `S i` lies in `bracketSubmodule A S`. -/
theorem bracket_mem_bracketSubmodule {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (S : Fin n → Submodule R M) {x : Fin n → M} (hx : ∀ i, x i ∈ S i) :
    A.bracket x ∈ A.bracketSubmodule S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- Monotonicity of `bracketSubmodule` in each slot. -/
theorem bracketSubmodule_mono {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    {S T : Fin n → Submodule R M} (h : ∀ i, S i ≤ T i) :
    A.bracketSubmodule S ≤ A.bracketSubmodule T :=
  Submodule.span_mono fun _ ⟨x, hx, hEq⟩ ↦ ⟨x, fun i ↦ h i (hx i), hEq⟩

/-- A `bracketSubmodule` is invariant under permuting its slot submodules. -/
theorem bracketSubmodule_comp_perm {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (S : Fin n → Submodule R M) (σ : Equiv.Perm (Fin n)) :
    A.bracketSubmodule (S ∘ σ) = A.bracketSubmodule S := by
  have hle : ∀ (T : Fin n → Submodule R M) (τ : Equiv.Perm (Fin n)),
      A.bracketSubmodule (T ∘ τ) ≤ A.bracketSubmodule T := fun T τ ↦ by
    refine Submodule.span_le.mpr fun z ⟨x, hx, hEq⟩ ↦ ?_
    have hmem : A.bracket (x ∘ τ.symm) ∈ A.bracketSubmodule T :=
      A.bracket_mem_bracketSubmodule T fun i ↦ by
        have := hx (τ.symm i)
        simpa using this
    have hperm : A.bracket (x ∘ τ.symm) = Equiv.Perm.sign τ.symm • A.bracket x :=
      A.bracket.map_perm x τ.symm
    rw [hperm, hEq] at hmem
    exact mem_of_units_smul_mem hmem
  refine le_antisymm (hle S σ) ?_
  have h := hle (S ∘ σ) σ.symm
  have hcomp : (S ∘ σ) ∘ σ.symm = S := by funext i; simp
  rwa [hcomp] at h

/-- Image of `bracketSubmodule` under a weak morphism `f : A → B`. -/
theorem WeakHom.map_bracketSubmodule {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (f : WeakHom A B) (S : Fin n → Submodule R M) :
    Submodule.map f.toLinearMap (A.bracketSubmodule S) =
      B.bracketSubmodule (fun i ↦ Submodule.map f.toLinearMap (S i)) := by
  rw [bracketSubmodule_def, bracketSubmodule_def, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨fun i ↦ f (x i), fun i ↦ ⟨x i, hx i, rfl⟩, (f.map_bracket x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    choose x hx using hy
    refine ⟨A.bracket x, ⟨x, fun i ↦ (hx i).1, rfl⟩, ?_⟩
    rw [WeakHom.coe_toLinearMap, f.map_bracket]
    congr 1
    funext i
    exact (hx i).2

/-- The $k$-derived series $D_k^p(I)$ of a subspace `I`. -/
def derivedSeries {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    ℕ → Submodule R M
  | 0 => I
  | p + 1 => A.bracketSubmodule (fun i : Fin n ↦ if i.val < k then A.derivedSeries k I p else ⊤)

/-- Base case `D_k^0(I) = I`. -/
@[simp, grind =]
theorem derivedSeries_zero {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    A.derivedSeries k I 0 = I := by rfl

/-- Recursive step for `derivedSeries`. -/
@[simp, grind =]
theorem derivedSeries_succ {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (p : ℕ) :
    A.derivedSeries k I (p + 1) =
      A.bracketSubmodule (fun i : Fin n ↦ if i.val < k then A.derivedSeries k I p else ⊤) := by
  rfl

/-- The $k$-central descending series $C_k^p(I)$ of a subspace `I`. -/
def centralSeries {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    ℕ → Submodule R M
  | 0 => I
  | p + 1 =>
      A.bracketSubmodule (fun i : Fin n ↦
        if i.val = 0 then A.centralSeries k I p else if i.val < k then I else ⊤)

/-- Base case `C_k^0(I) = I`. -/
@[simp, grind =]
theorem centralSeries_zero {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    A.centralSeries k I 0 = I := by rfl

/-- Recursive step for `centralSeries`. -/
@[simp, grind =]
theorem centralSeries_succ {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (p : ℕ) :
    A.centralSeries k I (p + 1) =
      A.bracketSubmodule (fun i : Fin n ↦
        if i.val = 0 then A.centralSeries k I p else if i.val < k then I else ⊤) := by rfl

/-- For the whole algebra `⊤`, all $k$-central descending series coincide for all `k`. -/
theorem centralSeries_top_eq {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k₁ k₂ : ℕ) (p : ℕ) :
    A.centralSeries k₁ ⊤ p = A.centralSeries k₂ ⊤ p := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [centralSeries_succ, ite_self, ih]

/-- For the whole algebra `⊤`, `D_k^1(⊤) = bracketSubmodule A (fun _ ↦ ⊤)`. -/
theorem derivedSeries_one_top {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) :
    A.derivedSeries k ⊤ 1 = A.bracketSubmodule (fun _ ↦ ⊤) := by
  simp only [derivedSeries_succ, derivedSeries_zero, ite_self]

/-- For the whole algebra `⊤`, `C_k^1(⊤) = bracketSubmodule A (fun _ ↦ ⊤)`. -/
theorem centralSeries_one_top {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) :
    A.centralSeries k ⊤ 1 = A.bracketSubmodule (fun _ ↦ ⊤) := by
  simp only [centralSeries_succ, centralSeries_zero, ite_self]

/-- A surjective weak morphism maps `D_k^r(I)` onto `D_k^r(f(I))`. -/
theorem WeakHom.map_derivedSeries {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (f : WeakHom A B) (hsurj : Function.Surjective f)
    (k : ℕ) (I : Submodule R M) (r : ℕ) :
    Submodule.map f.toLinearMap (A.derivedSeries k I r) =
      B.derivedSeries k (Submodule.map f.toLinearMap I) r := by
  have htop : Submodule.map f.toLinearMap ⊤ = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr hsurj)
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [derivedSeries_succ, f.map_bracketSubmodule]
    congr 1
    funext i
    split_ifs <;> simp [ih, htop]

/-- A surjective weak morphism maps `C_k^r(I)` onto `C_k^r(f(I))`. -/
theorem WeakHom.map_centralSeries {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (f : WeakHom A B) (hsurj : Function.Surjective f)
    (k : ℕ) (I : Submodule R M) (r : ℕ) :
    Submodule.map f.toLinearMap (A.centralSeries k I r) =
      B.centralSeries k (Submodule.map f.toLinearMap I) r := by
  have htop : Submodule.map f.toLinearMap ⊤ = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr hsurj)
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [centralSeries_succ, f.map_bracketSubmodule]
    congr 1
    funext i
    split_ifs <;> simp [ih, htop]

/-- The *center* of a skew-symmetric $n$-ary Hom-algebra `A`. -/
def center {n : ℕ} (A : SkewNAryHomAlgebra R M n) : Submodule R M where
  carrier := { z : M | ∀ (x : Fin n → M) (i : Fin n), x i = z → A.bracket x = 0 }
  add_mem' {z₁ z₂} hz₁ hz₂ x i hxi := by
    have hsplit : x = Function.update x i (z₁ + z₂) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [Function.update_of_ne hji]
    rw [hsplit, A.bracket.map_update_add]
    rw [hz₁ _ i (Function.update_self i z₁ x), hz₂ _ i (Function.update_self i z₂ x), add_zero]
  zero_mem' x i hxi := A.bracket.map_coord_zero i hxi
  smul_mem' c {z} hz x i hxi := by
    have hsplit : x = Function.update x i (c • z) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [Function.update_of_ne hji]
    rw [hsplit, A.bracket.map_update_smul, hz _ i (Function.update_self i z x), smul_zero]

/-- Membership characterization of `center`. -/
@[simp, grind =]
theorem mem_center_iff {n : ℕ} (A : SkewNAryHomAlgebra R M n) (z : M) :
    z ∈ A.center ↔ ∀ (x : Fin n → M) (i : Fin n), x i = z → A.bracket x = 0 := by rfl

/-- Characterization of `center` in arity `m + 1` via placing `z` in the last argument. -/
theorem mem_center_succ_iff {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1)) (z : M) :
    z ∈ A.center ↔ ∀ x : Fin m → M, A.bracket (Fin.snoc x z) = 0 := by
  constructor
  · intro hz x
    exact hz (Fin.snoc x z) (Fin.last m) (by simp)
  · intro hz x i hxi
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
    have hperm : A.bracket (x ∘ σ) = Equiv.Perm.sign σ • A.bracket x := A.bracket.map_perm x σ
    have hsnoc : Fin.snoc (Fin.init (x ∘ σ)) z = x ∘ σ := by
      have hlast : (x ∘ σ) (Fin.last m) = z := by simp [σ, hxi]
      rw [← hlast]
      exact Fin.snoc_init_self (x ∘ σ)
    have h0 : A.bracket (x ∘ σ) = 0 := by rw [← hsnoc]; exact hz _
    rw [h0] at hperm
    exact eq_zero_of_units_smul_eq_zero hperm.symm

/-- Equivalences preserve the center. -/
theorem Equiv.map_center {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) :
    Submodule.map e.toLinearEquiv.toLinearMap A.center = B.center := by
  ext y
  simp only [Submodule.mem_map, mem_center_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ x i hxi
    have h0 := hz (fun k ↦ e.symm (x k)) i (by simp [hxi])
    have h1 := congrArg e h0
    simp only [Equiv.map_bracket, Equiv.apply_symm_apply, Equiv.map_zero] at h1
    exact h1
  · intro hy
    refine ⟨e.symm y, fun x i hxi ↦ e.toLinearEquiv.injective ?_, e.apply_symm_apply y⟩
    rw [LinearEquiv.map_zero, Equiv.coe_toLinearEquiv, Equiv.map_bracket]
    exact hy (fun k ↦ e (x k)) i (by simp [hxi])

/-! ### 3. Solvability, Nilpotency, Ideal Chains, and Isomorphism Invariance -/

/-- A subspace `I` is *$k$-solvable* if its $k$-derived series reaches `⊥`. -/
def IsSolvable {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) : Prop :=
  ∃ r : ℕ, A.derivedSeries k I r = ⊥

/-- Propositional unfolding of `IsSolvable`. -/
theorem isSolvable_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    A.IsSolvable k I = ∃ r : ℕ, A.derivedSeries k I r = ⊥ := by rfl

/-- A subspace `I` is *$k$-solvable of class `r`* if `r` is the least natural number with
`D_k^r(I) = ⊥`. -/
def IsSolvableOfClass {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (r : ℕ) : Prop :=
  A.derivedSeries k I r = ⊥ ∧ ∀ s < r, A.derivedSeries k I s ≠ ⊥

/-- Propositional unfolding of `IsSolvableOfClass`. -/
theorem isSolvableOfClass_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (r : ℕ) :
    A.IsSolvableOfClass k I r =
      (A.derivedSeries k I r = ⊥ ∧ ∀ s < r, A.derivedSeries k I s ≠ ⊥) := by rfl

/-- A subspace `I` is *$k$-nilpotent* if its $k$-central descending series reaches `⊥`. -/
def IsNilpotent {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) : Prop :=
  ∃ r : ℕ, A.centralSeries k I r = ⊥

/-- Propositional unfolding of `IsNilpotent`. -/
theorem isNilpotent_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M) :
    A.IsNilpotent k I = ∃ r : ℕ, A.centralSeries k I r = ⊥ := by rfl

/-- A subspace `I` is *$k$-nilpotent of class `r`* if `r` is the least natural number with
`C_k^r(I) = ⊥`. -/
def IsNilpotentOfClass {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (r : ℕ) : Prop :=
  A.centralSeries k I r = ⊥ ∧ ∀ s < r, A.centralSeries k I s ≠ ⊥

/-- Propositional unfolding of `IsNilpotentOfClass`. -/
theorem isNilpotentOfClass_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ) (I : Submodule R M)
    (r : ℕ) :
    A.IsNilpotentOfClass k I r =
      (A.centralSeries k I r = ⊥ ∧ ∀ s < r, A.centralSeries k I s ≠ ⊥) := by rfl

/-- For the whole algebra `⊤`, $k$-nilpotency is independent of `k`. -/
theorem isNilpotent_top_iff {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k₁ k₂ : ℕ) :
    A.IsNilpotent k₁ ⊤ ↔ A.IsNilpotent k₂ ⊤ := by
  simp only [isNilpotent_def, A.centralSeries_top_eq k₁ k₂]

/-- For the whole algebra `⊤`, $k$-nilpotency of class `r` is independent of `k`. -/
theorem isNilpotentOfClass_top_iff {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k₁ k₂ r : ℕ) :
    A.IsNilpotentOfClass k₁ ⊤ r ↔ A.IsNilpotentOfClass k₂ ⊤ r := by
  simp only [isNilpotentOfClass_def, A.centralSeries_top_eq k₁ k₂]

/-- If `I` is a weak ideal of `A` and `1 ≤ k`, `1 ≤ n`, then `D_k` is descending. -/
theorem derivedSeries_succ_le {n : ℕ} (A : SkewNAryHomAlgebra R M n) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) (p : ℕ) :
    A.derivedSeries k I (p + 1) ≤ A.derivedSeries k I p := by
  induction p with
  | zero =>
    refine Submodule.span_le.mpr fun z ⟨x, hx, hEq⟩ ↦ ?_
    rw [← hEq]
    have h0 : x ⟨0, hn⟩ ∈ I := by
      have h0' := hx ⟨0, hn⟩
      have hk0 : (0 : ℕ) < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
      simpa [hk0] using h0'
    exact hI.2 x ⟨0, hn⟩ h0 (fun _ ↦ Submodule.mem_top)
  | succ p ih =>
    refine A.bracketSubmodule_mono fun i ↦ ?_
    split_ifs
    · exact ih
    · exact le_refl _

/-- If `I` is a weak ideal of `A` and `1 ≤ n`, then `C_k` is descending. -/
theorem centralSeries_succ_le {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ)
    (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) (p : ℕ) :
    A.centralSeries k I (p + 1) ≤ A.centralSeries k I p := by
  induction p with
  | zero =>
    refine Submodule.span_le.mpr fun z ⟨x, hx, hEq⟩ ↦ ?_
    rw [← hEq]
    have h0 : x ⟨0, hn⟩ ∈ I := by simpa using hx ⟨0, hn⟩
    exact hI.2 x ⟨0, hn⟩ h0 (fun _ ↦ Submodule.mem_top)
  | succ p ih =>
    refine A.bracketSubmodule_mono fun i ↦ ?_
    split_ifs
    · exact ih
    · exact le_refl _
    · exact le_refl _

/-- Antitonicity of `derivedSeries` for any weak ideal `I` when `1 ≤ k` and `1 ≤ n`. -/
theorem derivedSeries_antitone {n : ℕ} (A : SkewNAryHomAlgebra R M n) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) :
    Antitone (A.derivedSeries k I) :=
  antitone_nat_of_succ_le (A.derivedSeries_succ_le hk hn hI)

/-- Antitonicity of `centralSeries` for any weak ideal `I` when `1 ≤ n`. -/
theorem centralSeries_antitone {n : ℕ} (A : SkewNAryHomAlgebra R M n) (k : ℕ)
    (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) :
    Antitone (A.centralSeries k I) :=
  antitone_nat_of_succ_le (A.centralSeries_succ_le k hn hI)

/-- For any weak ideal `I` and `1 ≤ k`, `1 ≤ n`, `D_k^{p+1}(I)` is a weak ideal of `D_k^p(I)`. -/
theorem derivedSeries_succ_isWeakIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n) {k : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) (p : ℕ) :
    A.IsWeakIdealIn (A.derivedSeries k I (p + 1)) (A.derivedSeries k I p) := by
  refine ⟨A.derivedSeries_succ_le hk hn hI p, fun x _ _ hx ↦ ?_⟩
  refine A.bracket_mem_bracketSubmodule _ fun i ↦ ?_
  split_ifs
  · exact hx i
  · exact Submodule.mem_top

/-- For any weak ideal `I` and `1 ≤ n`, `C_k^{p+1}(I)` is a weak ideal of `C_k^p(I)`. -/
theorem centralSeries_succ_isWeakIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n) {k : ℕ}
    (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsWeakIdeal I) (p : ℕ) :
    A.IsWeakIdealIn (A.centralSeries k I (p + 1)) (A.centralSeries k I p) := by
  refine ⟨A.centralSeries_succ_le k hn hI p, fun x _ _ hx ↦ ?_⟩
  have hle : A.centralSeries k I p ≤ I :=
    A.centralSeries_antitone k hn hI (Nat.zero_le p)
  refine A.bracket_mem_bracketSubmodule _ fun i ↦ ?_
  split_ifs
  · exact hx i
  · exact hle (hx i)
  · exact Submodule.mem_top

/-- In particular, `D_k^1(⊤)` is a weak ideal of `A` when `1 ≤ k` and `1 ≤ n`. -/
theorem derivedSeries_one_top_isWeakIdeal {n : ℕ} (A : SkewNAryHomAlgebra R M n) {k : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) : A.IsWeakIdeal (A.derivedSeries k ⊤ 1) :=
  A.derivedSeries_succ_isWeakIdealIn hk hn A.isHomIdeal_top.1 0

/-- If all twisting maps preserve the bracket and `I` is a Hom-ideal, then every term `D_k^p(I)`
is invariant under all twisting maps. -/
theorem twist_mem_derivedSeries {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (htwist : ∀ (j : Fin (n - 1)) (x : Fin n → M),
      A.twists j (A.bracket x) = A.bracket (fun r ↦ A.twists j (x r)))
    (k : ℕ) {I : Submodule R M} (hI : A.IsHomIdeal I) (p : ℕ) (j : Fin (n - 1)) :
    ∀ x ∈ A.derivedSeries k I p, A.twists j x ∈ A.derivedSeries k I p := by
  induction p with
  | zero => exact fun x hx ↦ hI.2 j x hx
  | succ p ih =>
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, hv, rfl⟩
      rw [htwist j v]
      refine A.bracket_mem_bracketSubmodule _ fun i ↦ ?_
      split_ifs with hi
      · exact ih _ (by simpa [hi] using hv i)
      · exact Submodule.mem_top
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha

/-- If all twisting maps preserve the bracket and `I` is a Hom-ideal, then every term `C_k^p(I)`
is invariant under all twisting maps. -/
theorem twist_mem_centralSeries {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (htwist : ∀ (j : Fin (n - 1)) (x : Fin n → M),
      A.twists j (A.bracket x) = A.bracket (fun r ↦ A.twists j (x r)))
    (k : ℕ) {I : Submodule R M} (hI : A.IsHomIdeal I) (p : ℕ) (j : Fin (n - 1)) :
    ∀ x ∈ A.centralSeries k I p, A.twists j x ∈ A.centralSeries k I p := by
  induction p with
  | zero => exact fun x hx ↦ hI.2 j x hx
  | succ p ih =>
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, hv, rfl⟩
      rw [htwist j v]
      refine A.bracket_mem_bracketSubmodule _ fun i ↦ ?_
      split_ifs with hi0 hik
      · exact ih _ (by simpa [hi0] using hv i)
      · exact hI.2 j _ (by simpa [hi0, hik] using hv i)
      · exact Submodule.mem_top
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha

/-- If all twisting maps preserve the bracket and `I` is a Hom-ideal, then `D_k^{p+1}(I)` is a
Hom-ideal of `D_k^p(I)`. -/
theorem derivedSeries_succ_isHomIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (htwist : ∀ (j : Fin (n - 1)) (x : Fin n → M),
      A.twists j (A.bracket x) = A.bracket (fun r ↦ A.twists j (x r)))
    {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsHomIdeal I) (p : ℕ) :
    A.IsHomIdealIn (A.derivedSeries k I (p + 1)) (A.derivedSeries k I p) :=
  ⟨A.derivedSeries_succ_isWeakIdealIn hk hn hI.1 p,
    fun j x hx ↦ A.twist_mem_derivedSeries htwist k hI (p + 1) j x hx⟩

/-- If all twisting maps preserve the bracket and `I` is a Hom-ideal, then `C_k^{p+1}(I)` is a
Hom-ideal of `C_k^p(I)`. -/
theorem centralSeries_succ_isHomIdealIn {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (htwist : ∀ (j : Fin (n - 1)) (x : Fin n → M),
      A.twists j (A.bracket x) = A.bracket (fun r ↦ A.twists j (x r)))
    (k : ℕ) (hn : 1 ≤ n) {I : Submodule R M} (hI : A.IsHomIdeal I) (p : ℕ) :
    A.IsHomIdealIn (A.centralSeries k I (p + 1)) (A.centralSeries k I p) :=
  ⟨A.centralSeries_succ_isWeakIdealIn hn hI.1 p,
    fun j x hx ↦ A.twist_mem_centralSeries htwist k hI (p + 1) j x hx⟩

/-- In arity `m + 1`, `C_k^{p+1}(⊤) = ⊥` if and only if `C_k^p(⊤) ≤ Z(A)`. -/
theorem centralSeries_succ_top_eq_bot_iff {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1))
    (k p : ℕ) : A.centralSeries k ⊤ (p + 1) = ⊥ ↔ A.centralSeries k ⊤ p ≤ A.center := by
  simp only [centralSeries_succ, ite_self, bracketSubmodule_def, Submodule.span_eq_bot,
    Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h z hz
    rw [A.mem_center_succ_iff]
    intro x
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (Fin.last m)
    have hperm := A.bracket.map_perm (Fin.snoc x z) σ
    have h0 : A.bracket (Fin.snoc x z ∘ σ) = 0 := by
      refine h _ (Fin.snoc x z ∘ σ) ?_ rfl
      intro i
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simpa [σ] using hz
      · simp [hi]
    rw [h0] at hperm
    exact eq_zero_of_units_smul_eq_zero hperm.symm
  · intro h z x hx hEq
    rw [← hEq]
    have h0 : x 0 ∈ A.centralSeries k ⊤ p := by simpa using hx 0
    exact h h0 x 0 rfl

/-- A skew-symmetric `(m + 1)`-ary Hom-algebra is nilpotent of class `p + 1` if and only if
`⊥ < C_k^p(⊤) ≤ Z(A)`. -/
theorem isNilpotentOfClass_succ_iff_centralSeries_le_center {m : ℕ}
    (A : SkewNAryHomAlgebra R M (m + 1)) (k p : ℕ) :
    A.IsNilpotentOfClass k ⊤ (p + 1) ↔
      ⊥ < A.centralSeries k ⊤ p ∧ A.centralSeries k ⊤ p ≤ A.center := by
  have hant := A.centralSeries_antitone k (Nat.succ_pos m) A.isHomIdeal_top.1
  rw [isNilpotentOfClass_def, A.centralSeries_succ_top_eq_bot_iff]
  constructor
  · rintro ⟨hce, hmin⟩
    exact ⟨bot_lt_iff_ne_bot.mpr (hmin p (Nat.lt_succ_self p)), hce⟩
  · rintro ⟨hpos, hce⟩
    refine ⟨hce, fun s hs hbot ↦ ?_⟩
    have hle : A.centralSeries k ⊤ p ≤ A.centralSeries k ⊤ s := hant (Nat.lt_succ_iff.mp hs)
    rw [hbot, le_bot_iff] at hle
    exact (ne_of_gt hpos) hle

/-- Every nontrivial nilpotent skew-symmetric `(m + 1)`-ary Hom-algebra has a nontrivial center. -/
theorem center_ne_bot_of_isNilpotent {m : ℕ} [Nontrivial M] (A : SkewNAryHomAlgebra R M (m + 1))
    {k : ℕ} (hnil : A.IsNilpotent k ⊤) : A.center ≠ ⊥ := by
  classical
  let r := Nat.find hnil
  have hr : A.centralSeries k ⊤ r = ⊥ := Nat.find_spec hnil
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    rw [hr0, centralSeries_zero] at hr
    exact top_ne_bot hr
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
  have hne : A.centralSeries k ⊤ p ≠ ⊥ := Nat.find_min hnil (by omega)
  rw [hp] at hr
  have hle : A.centralSeries k ⊤ p ≤ A.center :=
    (A.centralSeries_succ_top_eq_bot_iff k p).mp hr
  intro hbot
  rw [hbot, le_bot_iff] at hle
  exact hne hle

private theorem Equiv.map_derivedSeries_top {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k s : ℕ) :
    Submodule.map e.toLinearEquiv.toLinearMap (A.derivedSeries k ⊤ s) = B.derivedSeries k ⊤ s := by
  have hsurj : Function.Surjective e.toHom.toWeakHom :=
    fun y ↦ ⟨e.symm y, by simp⟩
  have h := e.toHom.toWeakHom.map_derivedSeries hsurj k ⊤ s
  have htop : Submodule.map e.toLinearEquiv.toLinearMap ⊤ = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)
  rw [e.toHom_toLinearMap, htop] at h
  exact h

private theorem Equiv.map_centralSeries_top {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k s : ℕ) :
    Submodule.map e.toLinearEquiv.toLinearMap (A.centralSeries k ⊤ s) = B.centralSeries k ⊤ s := by
  have hsurj : Function.Surjective e.toHom.toWeakHom :=
    fun y ↦ ⟨e.symm y, by simp⟩
  have h := e.toHom.toWeakHom.map_centralSeries hsurj k ⊤ s
  have htop : Submodule.map e.toLinearEquiv.toLinearMap ⊤ = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)
  rw [e.toHom_toLinearMap, htop] at h
  exact h

/-- Equivalences preserve `IsSolvable` on `⊤`. -/
theorem Equiv.isSolvable_top_iff {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k : ℕ) :
    A.IsSolvable k ⊤ ↔ B.IsSolvable k ⊤ := by
  have hiff : ∀ s, A.derivedSeries k ⊤ s = ⊥ ↔ B.derivedSeries k ⊤ s = ⊥ := fun s ↦ by
    rw [← e.map_derivedSeries_top k s]
    exact (map_eq_bot_iff_of_inj e.toLinearEquiv.injective _).symm
  simp only [isSolvable_def, hiff]

/-- Equivalences preserve `IsSolvableOfClass` on `⊤`. -/
theorem Equiv.isSolvableOfClass_top_iff {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k r : ℕ) :
    A.IsSolvableOfClass k ⊤ r ↔ B.IsSolvableOfClass k ⊤ r := by
  have hiff : ∀ s, A.derivedSeries k ⊤ s = ⊥ ↔ B.derivedSeries k ⊤ s = ⊥ := fun s ↦ by
    rw [← e.map_derivedSeries_top k s]
    exact (map_eq_bot_iff_of_inj e.toLinearEquiv.injective _).symm
  simp only [isSolvableOfClass_def, hiff, ne_eq]

/-- Equivalences preserve `IsNilpotent` on `⊤`. -/
theorem Equiv.isNilpotent_top_iff {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k : ℕ) :
    A.IsNilpotent k ⊤ ↔ B.IsNilpotent k ⊤ := by
  have hiff : ∀ s, A.centralSeries k ⊤ s = ⊥ ↔ B.centralSeries k ⊤ s = ⊥ := fun s ↦ by
    rw [← e.map_centralSeries_top k s]
    exact (map_eq_bot_iff_of_inj e.toLinearEquiv.injective _).symm
  simp only [isNilpotent_def, hiff]

/-- Equivalences preserve `IsNilpotentOfClass` on `⊤`. -/
theorem Equiv.isNilpotentOfClass_top_iff {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k r : ℕ) :
    A.IsNilpotentOfClass k ⊤ r ↔ B.IsNilpotentOfClass k ⊤ r := by
  have hiff : ∀ s, A.centralSeries k ⊤ s = ⊥ ↔ B.centralSeries k ⊤ s = ⊥ := fun s ↦ by
    rw [← e.map_centralSeries_top k s]
    exact (map_eq_bot_iff_of_inj e.toLinearEquiv.injective _).symm
  simp only [isNilpotentOfClass_def, hiff, ne_eq]

/-- Equivalences preserve `Module.finrank` of each term of the derived series of `⊤`. -/
theorem Equiv.finrank_derivedSeries_top {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) (k r : ℕ) :
    Module.finrank R (A.derivedSeries k ⊤ r) = Module.finrank R (B.derivedSeries k ⊤ r) := by
  rw [← e.map_derivedSeries_top k r]
  exact (Submodule.equivMapOfInjective _ e.toLinearEquiv.injective _).finrank_eq

/-- Equivalences preserve `Module.finrank` of the center. -/
theorem Equiv.finrank_center {n : ℕ} {A : SkewNAryHomAlgebra R M n}
    {B : SkewNAryHomAlgebra R N n} (e : Equiv A B) :
    Module.finrank R A.center = Module.finrank R B.center := by
  rw [← e.map_center]
  exact (Submodule.equivMapOfInjective _ e.toLinearEquiv.injective _).finrank_eq

end SkewNAryHomAlgebra

/-- Non-degenerate inhabitation check: the nontrivial abelian `3`-Hom-Lie algebra on `Fin 2 → ℤ`
with nilpotent shift twist is multiplicative and has nontrivial center. -/
theorem NHomLieAlgebra.exists_nontrivial_center :
    ∃ A : NHomLieAlgebra ℤ (Fin 2 → ℤ) 3,
      A.toSkewNAryHomAlgebra.IsMultiplicative ∧ A.toSkewNAryHomAlgebra.center ≠ ⊥ := by
  let α : Module.End ℤ (Fin 2 → ℤ) :=
    { toFun := fun v i ↦ if i = 0 then v 1 else 0
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  refine ⟨NHomLieAlgebra.zero 3 (fun _ ↦ α), ?_, ?_⟩
  · rw [SkewNAryHomAlgebra.isMultiplicative_def]
    exact ⟨fun _ _ ↦ by simp [NHomLieAlgebra.zero_twists],
      fun _ _ ↦ by simp [NHomLieAlgebra.zero_bracket]⟩
  · intro hbot
    have h1 : (fun _ : Fin 2 ↦ (1 : ℤ)) ∈ (NHomLieAlgebra.zero 3 (fun _ ↦ α)).center := by
      intro _ _ _
      simp [NHomLieAlgebra.zero_bracket]
    rw [hbot, Submodule.mem_bot] at h1
    have := congrFun h1 0
    norm_num at this

end HomAlgebra
