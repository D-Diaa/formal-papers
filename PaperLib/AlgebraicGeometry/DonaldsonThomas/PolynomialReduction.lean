module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal Multivariable Polynomial Determination of Wall-Crossing Invariant Functionals

Across families of stability chambers, polarizations, or geometric backgrounds indexed by a state
type `Ω`, Joyce--Song and Feyzbakhsh--Thomas wall-crossing formulas express higher-rank generalized
Donaldson--Thomas invariants `ω ↦ I(v)(ω)` as universal multivariable polynomials evaluated at
invariants `ω ↦ I(b_i)(ω)` of simpler admissible classes `b_i` (such as rank-`0`, rank-`-1`, or
rank-`1` sheaf classes). Critically, both the finite tuple of admissible indices `b : Fin m → β` and
the multivariable polynomial `Q : MvPolynomial (Fin m) R` are uniform across all states `ω : Ω`.

We develop this domain-agnostic algebraic reduction calculus under standard Lean axioms inside
`AlgebraicGeometry`:

1. **Universal polynomial determination (`AlgebraicGeometry.IsPolyDeterminedBy`)**:
   uniform finite-arity `MvPolynomial` evaluation representation relative to `gen : β → Ω → R` and
   admissibility predicate `P : β → Prop`, with definitional unfolding, `@[simp, grind =]`
   characterizations, pointwise witness extraction, and functional congruence.
2. **Subsemiring, subring, and subalgebra closure**:
   admissible generators (`self`), constants (`const`, `zero`, `one`, `natCast`, `intCast`),
   tuple-concatenation and variable-renaming closure under `+` and `*`, scalar multiples, powers,
   finite sums and products, ring operations (`neg`, `sub`, `zsmul`), bundled `Subsemiring`,
   `Subring`, and `Subalgebra` structures (`polyDeterminedSubsemiring`, `polyDeterminedSubring`,
   `polyDeterminedSubalgebra`), canonical equality with `Algebra.adjoin R (gen '' {b | P b})`, and
   the Feyzbakhsh--Thomas large-volume wall-crossing polynomial combination lemma
   (`IsPolyDeterminedBy.of_add_sum_mul_prod`).
3. **Functoriality and universal polynomial transitivity**:
   predicate monotonicity (`mono_pred`), index pushforward (`map_index`), contravariant state
   pullback (`comp_state`), coefficient ring homomorphisms (`map_ringHom`), global multivariable
   polynomial transitivity (`trans`), and state-locus restricted transitivity (`trans_on`).
4. **Agreement rigidity, homogeneous zero-constant-term vanishing, and `(ℤ × ℤ) → ℚ` witnesses**:
   two-state agreement rigidity (`eq_of_forall_gen_eq`) and separation refutation
   (`not_isPolyDeterminedBy_of_exists_sep`), zero-constant-term homogeneous polynomial determination
   (`IsHomogPolyDeterminedBy`) with monadic `MvPolynomial.bind₁` transitivity and zero-state
   vanishing, an explicit three-step rank-reduction chain (`rk = 2 → 0 → -1 → 1`) on `(ℤ × ℤ) → ℚ`
   inhabited by an infinite non-constant family (`rankTowerInv`), and explicit rank-`1`-agreeing
   linear functionals (`rankOneSepFamily`) separating `(2, 0)` to refute tautological reduction.

## Main declarations

- `AlgebraicGeometry.IsPolyDeterminedBy`, `AlgebraicGeometry.isPolyDeterminedBy_def`,
  `AlgebraicGeometry.isPolyDeterminedBy_iff`,
  `AlgebraicGeometry.IsPolyDeterminedBy.exists_mvPolynomial_eval`
- `AlgebraicGeometry.polyDeterminedSubsemiring`, `AlgebraicGeometry.polyDeterminedSubring`,
  `AlgebraicGeometry.polyDeterminedSubalgebra`,
  `AlgebraicGeometry.mem_polyDeterminedSubalgebra_iff`,
  `AlgebraicGeometry.polyDeterminedSubalgebra_eq_adjoin`,
  `AlgebraicGeometry.IsPolyDeterminedBy.of_add_sum_mul_prod`
- `AlgebraicGeometry.IsPolyDeterminedBy.mono_pred`,
  `AlgebraicGeometry.IsPolyDeterminedBy.comp_state`,
  `AlgebraicGeometry.IsPolyDeterminedBy.trans`,
  `AlgebraicGeometry.IsPolyDeterminedBy.trans_on`
- `AlgebraicGeometry.IsPolyDeterminedBy.eq_of_forall_gen_eq`,
  `AlgebraicGeometry.not_isPolyDeterminedBy_of_exists_sep`,
  `AlgebraicGeometry.IsHomogPolyDeterminedBy`,
  `AlgebraicGeometry.IsHomogPolyDeterminedBy.trans`,
  `AlgebraicGeometry.IsHomogPolyDeterminedBy.apply_eq_zero_of_forall_gen_eq_zero`
- `AlgebraicGeometry.isPolyDeterminedBy_rank_two_to_one`,
  `AlgebraicGeometry.rankTowerInv`, `AlgebraicGeometry.isPolyDeterminedBy_rankTowerInv_two`,
  `AlgebraicGeometry.rankOneSepFamily`,
  `AlgebraicGeometry.not_isPolyDeterminedBy_rankOneSepFamily_two_zero`,
  `AlgebraicGeometry.not_isPolyDeterminedBy_eval_rank_two_zero`
-/

public section

namespace AlgebraicGeometry

section Core
variable {Ω β R : Type*} [CommSemiring R]
/-- A state functional `F : Ω → R` is **universally polynomially determined** by an indexed
generator family `gen : β → Ω → R` on an admissibility predicate `P : β → Prop` if there exist an
arity `m : ℕ`, a tuple `b : Fin m → β` of `P`-admissible indices, and a single multivariable
polynomial `Q : MvPolynomial (Fin m) R` evaluating to `F ω` at `(gen (b i) ω)_i` for every `ω : Ω`.
-/
def IsPolyDeterminedBy (gen : β → Ω → R) (P : β → Prop) (F : Ω → R) : Prop :=
  ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
    (∀ i : Fin m, P (b i)) ∧ ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q

/-- Definitional unfolding of `AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem isPolyDeterminedBy_def (gen : β → Ω → R) (P : β → Prop) (F : Ω → R) :
    IsPolyDeterminedBy gen P F =
      ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
        (∀ i : Fin m, P (b i)) ∧ ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q := by
  rfl

@[simp, grind =] theorem isPolyDeterminedBy_iff {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    IsPolyDeterminedBy gen P F ↔
      ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
        (∀ i : Fin m, P (b i)) ∧ ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q := by
  rfl

/-- Pointwise polynomial witness extraction at a distinguished state `ω₀ : Ω`, retaining the global
evaluation identity across all `ω : Ω`. -/
theorem IsPolyDeterminedBy.exists_mvPolynomial_eval {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) (ω₀ : Ω) :
    ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
      (∀ i : Fin m, P (b i)) ∧
      (∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q) ∧
      F ω₀ = MvPolynomial.eval (fun i ↦ gen (b i) ω₀) Q := by
  rcases h with ⟨m, b, Q, hb, hQ⟩; exact ⟨m, b, Q, hb, hQ, hQ ω₀⟩

/-- Pointwise equality transfers `AlgebraicGeometry.IsPolyDeterminedBy` to a target functional `G`.
-/
theorem IsPolyDeterminedBy.of_eq {gen : β → Ω → R} {P : β → Prop} {F G : Ω → R}
    (hF : IsPolyDeterminedBy gen P F) (hGF : ∀ ω : Ω, G ω = F ω) :
    IsPolyDeterminedBy gen P G := by
  rcases hF with ⟨m, b, Q, hb, hQ⟩; exact ⟨m, b, Q, hb, fun ω ↦ (hGF ω).trans (hQ ω)⟩

/-- Pointwise equality of functionals preserves `AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem IsPolyDeterminedBy.congr {gen : β → Ω → R} {P : β → Prop} {F G : Ω → R}
    (hFG : ∀ ω : Ω, F ω = G ω) : IsPolyDeterminedBy gen P F ↔ IsPolyDeterminedBy gen P G :=
  ⟨fun h ↦ h.of_eq fun ω ↦ (hFG ω).symm, fun h ↦ h.of_eq hFG⟩

/-- Pointwise agreement of two generator families on `P` transfers
`AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem IsPolyDeterminedBy.congr_gen {gen₁ gen₂ : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen₁ P F) (hgen : ∀ b : β, P b → ∀ ω : Ω, gen₁ b ω = gen₂ b ω) :
    IsPolyDeterminedBy gen₂ P F := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, Q, hb, fun ω ↦ ?_⟩
  have hfun : (fun i : Fin m ↦ gen₁ (b i) ω) = fun i : Fin m ↦ gen₂ (b i) ω :=
    funext fun i ↦ hgen (b i) (hb i) ω
  rw [hQ ω, hfun]
end Core

section SemiringClosure
variable {Ω β R : Type*} [CommSemiring R]
private lemma append_admissible {P : β → Prop} {m₁ m₂ : ℕ} {b₁ : Fin m₁ → β} {b₂ : Fin m₂ → β}
    (hb₁ : ∀ i : Fin m₁, P (b₁ i)) (hb₂ : ∀ j : Fin m₂, P (b₂ j)) (k : Fin (m₁ + m₂)) :
    P (Fin.append b₁ b₂ k) :=
  Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using hb₁ i)
    (fun j ↦ by simpa only [Fin.append_right] using hb₂ j) k

private lemma eval_rename_castAdd_append (gen : β → Ω → R) {m₁ m₂ : ℕ}
    (b₁ : Fin m₁ → β) (b₂ : Fin m₂ → β) (Q₁ : MvPolynomial (Fin m₁) R) (ω : Ω) :
    MvPolynomial.eval (fun k ↦ gen (Fin.append b₁ b₂ k) ω)
        (MvPolynomial.rename (Fin.castAdd m₂) Q₁) =
      MvPolynomial.eval (fun i ↦ gen (b₁ i) ω) Q₁ := by
  have hfun : ((fun k ↦ gen (Fin.append b₁ b₂ k) ω) ∘ Fin.castAdd m₂) =
      fun i ↦ gen (b₁ i) ω := funext fun i ↦ congrArg (fun x ↦ gen x ω) (Fin.append_left b₁ b₂ i)
  rw [MvPolynomial.eval_rename, hfun]

private lemma eval_rename_natAdd_append (gen : β → Ω → R) {m₁ m₂ : ℕ}
    (b₁ : Fin m₁ → β) (b₂ : Fin m₂ → β) (Q₂ : MvPolynomial (Fin m₂) R) (ω : Ω) :
    MvPolynomial.eval (fun k ↦ gen (Fin.append b₁ b₂ k) ω)
        (MvPolynomial.rename (Fin.natAdd m₁) Q₂) =
      MvPolynomial.eval (fun j ↦ gen (b₂ j) ω) Q₂ := by
  have hfun : ((fun k ↦ gen (Fin.append b₁ b₂ k) ω) ∘ Fin.natAdd m₁) =
      fun j ↦ gen (b₂ j) ω := funext fun j ↦ congrArg (fun x ↦ gen x ω) (Fin.append_right b₁ b₂ j)
  rw [MvPolynomial.eval_rename, hfun]

/-- Every admissible generator `gen b₀` (`P b₀`) is polynomially determined via `m = 1` and
`MvPolynomial.X 0`. -/
theorem IsPolyDeterminedBy.self {gen : β → Ω → R} {P : β → Prop} {b₀ : β} (hb₀ : P b₀) :
    IsPolyDeterminedBy gen P (gen b₀) :=
  ⟨1, fun _ ↦ b₀, MvPolynomial.X 0, fun _ ↦ hb₀, fun _ ↦ by simp⟩

/-- Every constant functional `fun _ ↦ c` is polynomially determined via `m = 0` and
`MvPolynomial.C c`. -/
theorem IsPolyDeterminedBy.const {gen : β → Ω → R} {P : β → Prop} (c : R) :
    IsPolyDeterminedBy gen P (fun _ ↦ c) :=
  ⟨0, Fin.elim0, MvPolynomial.C c, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

/-- The zero functional `0 : Ω → R` is universally polynomially determined. -/
theorem IsPolyDeterminedBy.zero {gen : β → Ω → R} {P : β → Prop} : IsPolyDeterminedBy gen P 0 :=
  IsPolyDeterminedBy.const 0

/-- The unit functional `1 : Ω → R` is universally polynomially determined. -/
theorem IsPolyDeterminedBy.one {gen : β → Ω → R} {P : β → Prop} : IsPolyDeterminedBy gen P 1 :=
  IsPolyDeterminedBy.const 1

/-- Natural-number constant functionals `(n : Ω → R)` are universally polynomially determined. -/
theorem IsPolyDeterminedBy.natCast {gen : β → Ω → R} {P : β → Prop} (n : ℕ) :
    IsPolyDeterminedBy gen P (n : Ω → R) :=
  IsPolyDeterminedBy.const (n : R)

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under pointwise addition via `Fin.append` and
`MvPolynomial.rename` along `Fin.castAdd` and `Fin.natAdd`. -/
theorem IsPolyDeterminedBy.add {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsPolyDeterminedBy gen P F₁) (h₂ : IsPolyDeterminedBy gen P F₂) :
    IsPolyDeterminedBy gen P (F₁ + F₂) := by
  rcases h₁ with ⟨m₁, b₁, Q₁, hb₁, hQ₁⟩; rcases h₂ with ⟨m₂, b₂, Q₂, hb₂, hQ₂⟩
  refine ⟨m₁ + m₂, Fin.append b₁ b₂,
    MvPolynomial.rename (Fin.castAdd m₂) Q₁ + MvPolynomial.rename (Fin.natAdd m₁) Q₂,
    append_admissible hb₁ hb₂, fun ω ↦ ?_⟩
  simp only [Pi.add_apply, map_add, eval_rename_castAdd_append, eval_rename_natAdd_append,
    ← hQ₁ ω, ← hQ₂ ω]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under pointwise multiplication via
`Fin.append` and `MvPolynomial.rename` along `Fin.castAdd` and `Fin.natAdd`. -/
theorem IsPolyDeterminedBy.mul {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsPolyDeterminedBy gen P F₁) (h₂ : IsPolyDeterminedBy gen P F₂) :
    IsPolyDeterminedBy gen P (F₁ * F₂) := by
  rcases h₁ with ⟨m₁, b₁, Q₁, hb₁, hQ₁⟩; rcases h₂ with ⟨m₂, b₂, Q₂, hb₂, hQ₂⟩
  refine ⟨m₁ + m₂, Fin.append b₁ b₂,
    MvPolynomial.rename (Fin.castAdd m₂) Q₁ * MvPolynomial.rename (Fin.natAdd m₁) Q₂,
    append_admissible hb₁ hb₂, fun ω ↦ ?_⟩
  simp only [Pi.mul_apply, map_mul, eval_rename_castAdd_append, eval_rename_natAdd_append,
    ← hQ₁ ω, ← hQ₂ ω]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under scalar multiplication by `c : R`. -/
theorem IsPolyDeterminedBy.smul {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (c : R) (h : IsPolyDeterminedBy gen P F) : IsPolyDeterminedBy gen P (c • F) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, c • Q, hb, fun ω ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eval, ← hQ ω]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under `ℕ`-scalar multiplication. -/
theorem IsPolyDeterminedBy.nsmul {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (n : ℕ) (h : IsPolyDeterminedBy gen P F) : IsPolyDeterminedBy gen P (n • F) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, n • Q, hb, fun ω ↦ ?_⟩
  simp only [Pi.smul_apply, map_nsmul, ← hQ ω]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under natural powers `F ^ n`. -/
theorem IsPolyDeterminedBy.pow {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) (n : ℕ) : IsPolyDeterminedBy gen P (F ^ n) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, Q ^ n, hb, fun ω ↦ ?_⟩
  simp only [Pi.pow_apply, map_pow, ← hQ ω]

/-- The unital `Subsemiring (Ω → R)` of functionals universally polynomially determined by `gen` on
`P`. -/
def polyDeterminedSubsemiring (gen : β → Ω → R) (P : β → Prop) : Subsemiring (Ω → R) where
  carrier := {F : Ω → R | IsPolyDeterminedBy gen P F}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := IsPolyDeterminedBy.one
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := IsPolyDeterminedBy.zero

/-- Underlying carrier characterization of `AlgebraicGeometry.polyDeterminedSubsemiring`. -/
theorem polyDeterminedSubsemiring_def (gen : β → Ω → R) (P : β → Prop) :
    (polyDeterminedSubsemiring gen P : Set (Ω → R)) = {F : Ω → R | IsPolyDeterminedBy gen P F} := by
  rfl

@[simp, grind =]
theorem mem_polyDeterminedSubsemiring_iff {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    F ∈ polyDeterminedSubsemiring gen P ↔ IsPolyDeterminedBy gen P F := by rfl

/-- The commutative `R`-`Subalgebra R (Ω → R)` of functionals universally polynomially determined by
`gen` on `P`. -/
def polyDeterminedSubalgebra (gen : β → Ω → R) (P : β → Prop) : Subalgebra R (Ω → R) where
  toSubsemiring := polyDeterminedSubsemiring gen P
  algebraMap_mem' c := IsPolyDeterminedBy.const c

/-- Underlying carrier characterization of `AlgebraicGeometry.polyDeterminedSubalgebra`. -/
theorem polyDeterminedSubalgebra_def (gen : β → Ω → R) (P : β → Prop) :
    (polyDeterminedSubalgebra gen P : Set (Ω → R)) = {F : Ω → R | IsPolyDeterminedBy gen P F} := by
  rfl

@[simp] theorem toSubsemiring_polyDeterminedSubalgebra (gen : β → Ω → R) (P : β → Prop) :
    (polyDeterminedSubalgebra gen P).toSubsemiring = polyDeterminedSubsemiring gen P := by rfl

@[simp, grind =]
theorem mem_polyDeterminedSubalgebra_iff {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    F ∈ polyDeterminedSubalgebra gen P ↔ IsPolyDeterminedBy gen P F := by rfl

/-- `AlgebraicGeometry.polyDeterminedSubalgebra gen P` is canonically equal to the `R`-subalgebra
`Algebra.adjoin R (gen '' {b | P b})` generated by the admissible functionals. -/
theorem polyDeterminedSubalgebra_eq_adjoin (gen : β → Ω → R) (P : β → Prop) :
    polyDeterminedSubalgebra gen P = Algebra.adjoin R (gen '' {b : β | P b}) := by
  apply le_antisymm
  · intro F hF
    rw [mem_polyDeterminedSubalgebra_iff, isPolyDeterminedBy_iff] at hF
    rcases hF with ⟨m, b, Q, hb, hQ⟩
    let A : Subalgebra R (Ω → R) := Algebra.adjoin R (gen '' {x : β | P x})
    let g : Fin m → A := fun i ↦ ⟨gen (b i), Algebra.subset_adjoin ⟨b i, hb i, rfl⟩⟩
    let G : A := MvPolynomial.aeval g Q
    have hFG : F = (G : Ω → R) := by
      ext ω
      have heval : (G : Ω → R) ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q := by
        change ((Pi.evalAlgHom R (fun _ : Ω ↦ R) ω).comp A.val) (MvPolynomial.aeval g Q) = _
        rw [MvPolynomial.comp_aeval_apply]; rfl
      exact (hQ ω).trans heval.symm
    exact hFG ▸ G.2
  · rw [Algebra.adjoin_le_iff]; rintro _ ⟨b, hb, rfl⟩; exact IsPolyDeterminedBy.self hb

/-- Membership in `Algebra.adjoin R (gen '' {b | P b})` is equivalent to
`AlgebraicGeometry.IsPolyDeterminedBy gen P`. -/
theorem isPolyDeterminedBy_iff_mem_adjoin {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    IsPolyDeterminedBy gen P F ↔ F ∈ Algebra.adjoin R (gen '' {b : β | P b}) := by
  rw [← polyDeterminedSubalgebra_eq_adjoin, mem_polyDeterminedSubalgebra_iff]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under finite sums `∑ i ∈ s, F i`. -/
theorem IsPolyDeterminedBy.finset_sum {ι : Type*} {gen : β → Ω → R} {P : β → Prop}
    {s : Finset ι} {F : ι → Ω → R} (h : ∀ i ∈ s, IsPolyDeterminedBy gen P (F i)) :
    IsPolyDeterminedBy gen P (∑ i ∈ s, F i) :=
  mem_polyDeterminedSubsemiring_iff.mp (sum_mem (S := polyDeterminedSubsemiring gen P)
    fun i hi ↦ mem_polyDeterminedSubsemiring_iff.mpr (h i hi))

/-- Pointwise finite-sum closure of `AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem IsPolyDeterminedBy.finset_sum_apply {ι : Type*} {gen : β → Ω → R} {P : β → Prop}
    {s : Finset ι} {F : ι → Ω → R} (h : ∀ i ∈ s, IsPolyDeterminedBy gen P (F i)) :
    IsPolyDeterminedBy gen P (fun ω ↦ ∑ i ∈ s, F i ω) :=
  (IsPolyDeterminedBy.finset_sum h).of_eq fun ω ↦ (Finset.sum_apply ω s F).symm

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under finite products `∏ i ∈ s, F i`. -/
theorem IsPolyDeterminedBy.finset_prod {ι : Type*} {gen : β → Ω → R} {P : β → Prop}
    {s : Finset ι} {F : ι → Ω → R} (h : ∀ i ∈ s, IsPolyDeterminedBy gen P (F i)) :
    IsPolyDeterminedBy gen P (∏ i ∈ s, F i) :=
  mem_polyDeterminedSubsemiring_iff.mp (prod_mem (S := polyDeterminedSubsemiring gen P)
    fun i hi ↦ mem_polyDeterminedSubsemiring_iff.mpr (h i hi))

/-- Pointwise finite-product closure of `AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem IsPolyDeterminedBy.finset_prod_apply {ι : Type*} {gen : β → Ω → R} {P : β → Prop}
    {s : Finset ι} {F : ι → Ω → R} (h : ∀ i ∈ s, IsPolyDeterminedBy gen P (F i)) :
    IsPolyDeterminedBy gen P (fun ω ↦ ∏ i ∈ s, F i ω) :=
  (IsPolyDeterminedBy.finset_prod h).of_eq fun ω ↦ (Finset.prod_apply ω s F).symm

/-- General finite-index wall-crossing polynomial combination lemma: if
`F ω = F₀ ω + ∑ i ∈ s, c i * ∏ j ∈ t i, G i j ω` pointwise on `Ω` and `F₀` together with all active
factors `G i j` are polynomially determined by `(gen, P)`, then so is `F`. -/
theorem IsPolyDeterminedBy.of_add_finset_sum_mul_prod
    {ι : Type*} {κ : ι → Type*} {gen : β → Ω → R} {P : β → Prop} {F F₀ : Ω → R}
    (s : Finset ι) (t : ∀ i, Finset (κ i)) {c : ι → R} {G : (i : ι) → κ i → Ω → R}
    (hF : ∀ ω : Ω, F ω = F₀ ω + ∑ i ∈ s, c i * ∏ j ∈ t i, G i j ω)
    (hF₀ : IsPolyDeterminedBy gen P F₀)
    (hG : ∀ i ∈ s, ∀ j ∈ t i, IsPolyDeterminedBy gen P (G i j)) :
    IsPolyDeterminedBy gen P F := by
  have hterm : ∀ i ∈ s, IsPolyDeterminedBy gen P (fun ω ↦ c i * ∏ j ∈ t i, G i j ω) :=
    fun i hi ↦ (IsPolyDeterminedBy.finset_prod_apply (hG i hi)).smul (c i)
  exact (hF₀.add (IsPolyDeterminedBy.finset_sum_apply hterm)).of_eq hF

/-- Large-volume wall-crossing polynomial combination lemma: if
`F ω = F₀ ω + ∑ i : Fin k, c i * ∏ j : Fin (r i), G i j ω` for all `ω : Ω`, and `F₀` and every
factor `G i j` are polynomially determined by `(gen, P)`, then `F` is polynomially determined by
`(gen, P)`. -/
theorem IsPolyDeterminedBy.of_add_sum_mul_prod {gen : β → Ω → R} {P : β → Prop} {F F₀ : Ω → R}
    {k : ℕ} {r : Fin k → ℕ} {c : Fin k → R} {G : (i : Fin k) → Fin (r i) → Ω → R}
    (hF : ∀ ω : Ω, F ω = F₀ ω + ∑ i : Fin k, c i * ∏ j : Fin (r i), G i j ω)
    (hF₀ : IsPolyDeterminedBy gen P F₀)
    (hG : ∀ (i : Fin k) (j : Fin (r i)), IsPolyDeterminedBy gen P (G i j)) :
    IsPolyDeterminedBy gen P F :=
  IsPolyDeterminedBy.of_add_finset_sum_mul_prod Finset.univ (fun _ ↦ Finset.univ) hF hF₀
    fun i _ j _ ↦ hG i j
end SemiringClosure

section CommRingClosure
variable {Ω β R : Type*} [CommRing R]
/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under pointwise negation over a commutative
ring. -/
theorem IsPolyDeterminedBy.neg {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) : IsPolyDeterminedBy gen P (-F) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, -Q, hb, fun ω ↦ ?_⟩; simp only [Pi.neg_apply, map_neg, ← hQ ω]

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under pointwise subtraction over a commutative
ring. -/
theorem IsPolyDeterminedBy.sub {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsPolyDeterminedBy gen P F₁) (h₂ : IsPolyDeterminedBy gen P F₂) :
    IsPolyDeterminedBy gen P (F₁ - F₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `AlgebraicGeometry.IsPolyDeterminedBy` under `ℤ`-scalar multiplication over a
commutative ring. -/
theorem IsPolyDeterminedBy.zsmul {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (z : ℤ) (h : IsPolyDeterminedBy gen P F) : IsPolyDeterminedBy gen P (z • F) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, z • Q, hb, fun ω ↦ ?_⟩; simp only [Pi.smul_apply, map_zsmul, ← hQ ω]

/-- Integer constant functionals `(z : Ω → R)` are universally polynomially determined over a
commutative ring. -/
theorem IsPolyDeterminedBy.intCast {gen : β → Ω → R} {P : β → Prop} (z : ℤ) :
    IsPolyDeterminedBy gen P (z : Ω → R) :=
  IsPolyDeterminedBy.const (z : R)

/-- The unital `Subring (Ω → R)` of functionals universally polynomially determined by `gen` on `P`
over a commutative ring `R`. -/
def polyDeterminedSubring (gen : β → Ω → R) (P : β → Prop) : Subring (Ω → R) where
  toSubsemiring := polyDeterminedSubsemiring gen P
  neg_mem' h := h.neg

/-- Underlying carrier characterization of `AlgebraicGeometry.polyDeterminedSubring`. -/
theorem polyDeterminedSubring_def (gen : β → Ω → R) (P : β → Prop) :
    (polyDeterminedSubring gen P : Set (Ω → R)) = {F : Ω → R | IsPolyDeterminedBy gen P F} := by
  rfl

@[simp, grind =]
theorem mem_polyDeterminedSubring_iff {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    F ∈ polyDeterminedSubring gen P ↔ IsPolyDeterminedBy gen P F := by rfl
end CommRingClosure

section Functoriality
variable {Ω Ω' β γ R S : Type*} [CommSemiring R] [CommSemiring S]
/-- Predicate monotonicity: enlarging the admissible index set from `P` to `P'` preserves
`AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem IsPolyDeterminedBy.mono_pred {gen : β → Ω → R} {P P' : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) (hPP' : ∀ x : β, P x → P' x) :
    IsPolyDeterminedBy gen P' F := by
  rcases h with ⟨m, b, Q, hb, hQ⟩; exact ⟨m, b, Q, fun i ↦ hPP' (b i) (hb i), hQ⟩

/-- Monotonicity of `AlgebraicGeometry.polyDeterminedSubalgebra` in the admissibility predicate. -/
theorem polyDeterminedSubalgebra_mono {gen : β → Ω → R} {P P' : β → Prop}
    (hPP' : ∀ x : β, P x → P' x) :
    polyDeterminedSubalgebra gen P ≤ polyDeterminedSubalgebra gen P' :=
  fun _ hF ↦ mem_polyDeterminedSubalgebra_iff.mpr
    ((mem_polyDeterminedSubalgebra_iff.mp hF).mono_pred hPP')

/-- Pushforward of `AlgebraicGeometry.IsPolyDeterminedBy` along an index map `g : β → γ` compatible
with the generator families on `P₁`. -/
theorem IsPolyDeterminedBy.map_index {gen₁ : β → Ω → R} {P₁ : β → Prop}
    {gen₂ : γ → Ω → R} {P₂ : γ → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen₁ P₁ F) (g : β → γ)
    (hgP : ∀ x : β, P₁ x → P₂ (g x))
    (hggen : ∀ x : β, P₁ x → ∀ ω : Ω, gen₁ x ω = gen₂ (g x) ω) :
    IsPolyDeterminedBy gen₂ P₂ F := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, g ∘ b, Q, fun i ↦ hgP (b i) (hb i), fun ω ↦ ?_⟩
  have hfun : (fun i : Fin m ↦ gen₁ (b i) ω) = fun i : Fin m ↦ gen₂ (g (b i)) ω :=
    funext fun i ↦ hggen (b i) (hb i) ω
  simpa only [Function.comp_apply, ← hfun] using hQ ω

/-- Contravariant state pullback of `AlgebraicGeometry.IsPolyDeterminedBy` along `f : Ω' → Ω`. -/
theorem IsPolyDeterminedBy.comp_state {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) (f : Ω' → Ω) :
    IsPolyDeterminedBy (fun b ω' ↦ gen b (f ω')) P (fun ω' ↦ F (f ω')) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩; exact ⟨m, b, Q, hb, fun ω' ↦ hQ (f ω')⟩

/-- Covariant base change of `AlgebraicGeometry.IsPolyDeterminedBy` along a ring homomorphism
`φ : R →+* S` via `MvPolynomial.map φ`. -/
theorem IsPolyDeterminedBy.map_ringHom {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) (φ : R →+* S) :
    IsPolyDeterminedBy (fun b ω ↦ φ (gen b ω)) P (fun ω ↦ φ (F ω)) := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  refine ⟨m, b, MvPolynomial.map φ Q, hb, fun ω ↦ ?_⟩
  dsimp only; rw [hQ ω, MvPolynomial.map_eval]; rfl

/-- **Universal multivariable polynomial transitivity**: if `F` is polynomially determined by
`(gen₁, P₁)` and every `P₁`-admissible generator `gen₁ b` is polynomially determined by
`(gen₂, P₂)`, then `F` is polynomially determined by `(gen₂, P₂)`. -/
theorem IsPolyDeterminedBy.trans {gen₁ : β → Ω → R} {P₁ : β → Prop}
    {gen₂ : γ → Ω → R} {P₂ : γ → Prop} {F : Ω → R}
    (h₁ : IsPolyDeterminedBy gen₁ P₁ F)
    (h₂ : ∀ b : β, P₁ b → IsPolyDeterminedBy gen₂ P₂ (gen₁ b)) :
    IsPolyDeterminedBy gen₂ P₂ F := by
  rcases h₁ with ⟨m, b, Q, hb, hQ⟩
  let A : Subalgebra R (Ω → R) := polyDeterminedSubalgebra gen₂ P₂
  let g : Fin m → A := fun i ↦ ⟨gen₁ (b i), mem_polyDeterminedSubalgebra_iff.mpr (h₂ (b i) (hb i))⟩
  let G : A := MvPolynomial.aeval g Q
  have hFG : F = (G : Ω → R) := by
    ext ω
    have heval : (G : Ω → R) ω = MvPolynomial.eval (fun i ↦ gen₁ (b i) ω) Q := by
      change ((Pi.evalAlgHom R (fun _ : Ω ↦ R) ω).comp A.val) (MvPolynomial.aeval g Q) = _
      rw [MvPolynomial.comp_aeval_apply]; rfl
    exact (hQ ω).trans heval.symm
  exact hFG ▸ mem_polyDeterminedSubalgebra_iff.mp G.2

/-- **State-locus restricted polynomial transitivity**: if `F` is polynomially determined by
`(gen₁, P₁)` on `Ω` and, on a state locus `U : Set Ω`, each `P₁`-admissible generator `gen₁ b` is
polynomially determined by `(gen₂, P₂)`, then the restriction of `F` to `U` is polynomially
determined by `(gen₂, P₂)`. -/
theorem IsPolyDeterminedBy.trans_on {gen₁ : β → Ω → R} {P₁ : β → Prop}
    {gen₂ : γ → Ω → R} {P₂ : γ → Prop} {U : Set Ω} {F : Ω → R}
    (h₁ : IsPolyDeterminedBy gen₁ P₁ F)
    (h₂ : ∀ b : β, P₁ b →
      IsPolyDeterminedBy (fun c (ω : U) ↦ gen₂ c ω) P₂ (fun ω : U ↦ gen₁ b ω)) :
    IsPolyDeterminedBy (fun c (ω : U) ↦ gen₂ c ω) P₂ (fun ω : U ↦ F ω) :=
  (h₁.comp_state Subtype.val).trans h₂
end Functoriality

section HomogeneousAndRigidity
variable {Ω Ω' β γ R : Type*} [CommSemiring R]
/-- **Agreement rigidity**: if `F` is polynomially determined by `(gen, P)` and two states
`ω₁, ω₂ : Ω` agree on every `P`-admissible generator, then `F ω₁ = F ω₂`. -/
theorem IsPolyDeterminedBy.eq_of_forall_gen_eq {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsPolyDeterminedBy gen P F) {ω₁ ω₂ : Ω}
    (hω : ∀ b : β, P b → gen b ω₁ = gen b ω₂) : F ω₁ = F ω₂ := by
  rcases h with ⟨m, b, Q, hb, hQ⟩
  have hfun : (fun i : Fin m ↦ gen (b i) ω₁) = fun i : Fin m ↦ gen (b i) ω₂ :=
    funext fun i ↦ hω (b i) (hb i)
  rw [hQ ω₁, hQ ω₂, hfun]

/-- Unbundled two-point separation criterion refuting `AlgebraicGeometry.IsPolyDeterminedBy`. -/
theorem not_isPolyDeterminedBy_of_sep {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    {ω₁ ω₂ : Ω} (hω : ∀ b : β, P b → gen b ω₁ = gen b ω₂) (hne : F ω₁ ≠ F ω₂) :
    ¬ IsPolyDeterminedBy gen P F :=
  fun h ↦ hne (h.eq_of_forall_gen_eq hω)

/-- **Two-point separation sharpness criterion**: if there exist two states `ω₁, ω₂ : Ω` agreeing on
all `P`-admissible generators while `F ω₁ ≠ F ω₂`, then `F` is not polynomially determined by
`(gen, P)`. -/
theorem not_isPolyDeterminedBy_of_exists_sep {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (hsep : ∃ ω₁ ω₂ : Ω, (∀ b : β, P b → gen b ω₁ = gen b ω₂) ∧ F ω₁ ≠ F ω₂) :
    ¬ IsPolyDeterminedBy gen P F := by
  rcases hsep with ⟨ω₁, ω₂, hω, hne⟩; exact not_isPolyDeterminedBy_of_sep hω hne

/-- A functional `F : Ω → R` is **homogeneously** (zero-constant-term) **polynomially determined**
by `(gen, P)` if it is universally represented by a multivariable polynomial `Q` satisfying
`MvPolynomial.constantCoeff Q = 0` on `P`-admissible generators. -/
def IsHomogPolyDeterminedBy (gen : β → Ω → R) (P : β → Prop) (F : Ω → R) : Prop :=
  ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
    MvPolynomial.constantCoeff Q = 0 ∧ (∀ i : Fin m, P (b i)) ∧
      ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q

/-- Definitional unfolding of `AlgebraicGeometry.IsHomogPolyDeterminedBy`. -/
theorem isHomogPolyDeterminedBy_def (gen : β → Ω → R) (P : β → Prop) (F : Ω → R) :
    IsHomogPolyDeterminedBy gen P F =
      ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
        MvPolynomial.constantCoeff Q = 0 ∧ (∀ i : Fin m, P (b i)) ∧
          ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q := by rfl

@[simp, grind =]
theorem isHomogPolyDeterminedBy_iff {gen : β → Ω → R} {P : β → Prop} {F : Ω → R} :
    IsHomogPolyDeterminedBy gen P F ↔
      ∃ (m : ℕ) (b : Fin m → β) (Q : MvPolynomial (Fin m) R),
        MvPolynomial.constantCoeff Q = 0 ∧ (∀ i : Fin m, P (b i)) ∧
          ∀ ω : Ω, F ω = MvPolynomial.eval (fun i ↦ gen (b i) ω) Q := by rfl

/-- Every homogeneously polynomially determined functional is polynomially determined. -/
theorem IsHomogPolyDeterminedBy.toIsPolyDeterminedBy {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) : IsPolyDeterminedBy gen P F := by
  rcases h with ⟨m, b, Q, _, hb, hQ⟩; exact ⟨m, b, Q, hb, hQ⟩

/-- Pointwise equality transfers `AlgebraicGeometry.IsHomogPolyDeterminedBy`. -/
theorem IsHomogPolyDeterminedBy.of_eq {gen : β → Ω → R} {P : β → Prop} {F G : Ω → R}
    (hF : IsHomogPolyDeterminedBy gen P F) (hGF : ∀ ω : Ω, G ω = F ω) :
    IsHomogPolyDeterminedBy gen P G := by
  rcases hF with ⟨m, b, Q, hQ0, hb, hQ⟩; exact ⟨m, b, Q, hQ0, hb, fun ω ↦ (hGF ω).trans (hQ ω)⟩

/-- Every admissible generator `gen b₀` (`P b₀`) is homogeneously polynomially determined via
`MvPolynomial.X 0`. -/
theorem IsHomogPolyDeterminedBy.self {gen : β → Ω → R} {P : β → Prop} {b₀ : β} (hb₀ : P b₀) :
    IsHomogPolyDeterminedBy gen P (gen b₀) :=
  ⟨1, fun _ ↦ b₀, MvPolynomial.X 0, MvPolynomial.constantCoeff_X R 0, fun _ ↦ hb₀, fun _ ↦ by simp⟩

/-- The zero functional `0 : Ω → R` is homogeneously polynomially determined. -/
theorem IsHomogPolyDeterminedBy.zero {gen : β → Ω → R} {P : β → Prop} :
    IsHomogPolyDeterminedBy gen P 0 :=
  ⟨0, Fin.elim0, 0, map_zero _, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under pointwise addition. -/
theorem IsHomogPolyDeterminedBy.add {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsHomogPolyDeterminedBy gen P F₁) (h₂ : IsHomogPolyDeterminedBy gen P F₂) :
    IsHomogPolyDeterminedBy gen P (F₁ + F₂) := by
  rcases h₁ with ⟨m₁, b₁, Q₁, hQ₁0, hb₁, hQ₁⟩; rcases h₂ with ⟨m₂, b₂, Q₂, hQ₂0, hb₂, hQ₂⟩
  refine ⟨m₁ + m₂, Fin.append b₁ b₂,
    MvPolynomial.rename (Fin.castAdd m₂) Q₁ + MvPolynomial.rename (Fin.natAdd m₁) Q₂, ?_,
    append_admissible hb₁ hb₂, fun ω ↦ ?_⟩
  · simp only [map_add, MvPolynomial.constantCoeff_rename, hQ₁0, hQ₂0, add_zero]
  · simp only [Pi.add_apply, map_add, eval_rename_castAdd_append, eval_rename_natAdd_append,
      ← hQ₁ ω, ← hQ₂ ω]

/-- Ideal-like right absorption: multiplying a homogeneously determined functional `F₁` by any
polynomially determined functional `F₂` yields a homogeneously determined functional `F₁ * F₂`. -/
theorem IsHomogPolyDeterminedBy.mul_right {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsHomogPolyDeterminedBy gen P F₁) (h₂ : IsPolyDeterminedBy gen P F₂) :
    IsHomogPolyDeterminedBy gen P (F₁ * F₂) := by
  rcases h₁ with ⟨m₁, b₁, Q₁, hQ₁0, hb₁, hQ₁⟩; rcases h₂ with ⟨m₂, b₂, Q₂, hb₂, hQ₂⟩
  refine ⟨m₁ + m₂, Fin.append b₁ b₂,
    MvPolynomial.rename (Fin.castAdd m₂) Q₁ * MvPolynomial.rename (Fin.natAdd m₁) Q₂, ?_,
    append_admissible hb₁ hb₂, fun ω ↦ ?_⟩
  · simp only [map_mul, MvPolynomial.constantCoeff_rename, hQ₁0, zero_mul]
  · simp only [Pi.mul_apply, map_mul, eval_rename_castAdd_append, eval_rename_natAdd_append,
      ← hQ₁ ω, ← hQ₂ ω]

/-- Ideal-like left absorption: multiplying any polynomially determined functional `F₁` by a
homogeneously determined functional `F₂` yields a homogeneously determined functional `F₁ * F₂`. -/
theorem IsHomogPolyDeterminedBy.mul_left {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsPolyDeterminedBy gen P F₁) (h₂ : IsHomogPolyDeterminedBy gen P F₂) :
    IsHomogPolyDeterminedBy gen P (F₁ * F₂) :=
  (h₂.mul_right h₁).of_eq fun ω ↦ mul_comm (F₁ ω) (F₂ ω)

/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under pointwise multiplication. -/
theorem IsHomogPolyDeterminedBy.mul {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsHomogPolyDeterminedBy gen P F₁) (h₂ : IsHomogPolyDeterminedBy gen P F₂) :
    IsHomogPolyDeterminedBy gen P (F₁ * F₂) :=
  h₁.mul_right h₂.toIsPolyDeterminedBy

/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under scalar multiplication by `c : R`.
-/
theorem IsHomogPolyDeterminedBy.smul {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (c : R) (h : IsHomogPolyDeterminedBy gen P F) : IsHomogPolyDeterminedBy gen P (c • F) := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩
  refine ⟨m, b, c • Q, ?_, hb, fun ω ↦ ?_⟩
  · simp only [MvPolynomial.constantCoeff_smul, hQ0, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eval, ← hQ ω]

/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under positive powers `F ^ n` (`n ≠ 0`).
-/
theorem IsHomogPolyDeterminedBy.pow {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) {n : ℕ} (hn : n ≠ 0) :
    IsHomogPolyDeterminedBy gen P (F ^ n) := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩
  refine ⟨m, b, Q ^ n, ?_, hb, fun ω ↦ ?_⟩
  · rw [map_pow, hQ0, zero_pow hn]
  · simp only [Pi.pow_apply, map_pow, ← hQ ω]

/-- Predicate monotonicity for `AlgebraicGeometry.IsHomogPolyDeterminedBy`. -/
theorem IsHomogPolyDeterminedBy.mono_pred {gen : β → Ω → R} {P P' : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) (hPP' : ∀ x : β, P x → P' x) :
    IsHomogPolyDeterminedBy gen P' F := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩; exact ⟨m, b, Q, hQ0, fun i ↦ hPP' (b i) (hb i), hQ⟩

/-- Contravariant state pullback for `AlgebraicGeometry.IsHomogPolyDeterminedBy` along `f : Ω' → Ω`.
-/
theorem IsHomogPolyDeterminedBy.comp_state {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) (f : Ω' → Ω) :
    IsHomogPolyDeterminedBy (fun b ω' ↦ gen b (f ω')) P (fun ω' ↦ F (f ω')) := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩; exact ⟨m, b, Q, hQ0, hb, fun ω' ↦ hQ (f ω')⟩

/-- **Zero-state vanishing**: if `F` is homogeneously polynomially determined by `(gen, P)` and
every `P`-admissible generator vanishes at `ω₀ : Ω`, then `F ω₀ = 0`. -/
theorem IsHomogPolyDeterminedBy.apply_eq_zero_of_forall_gen_eq_zero
    {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) {ω₀ : Ω} (hω₀ : ∀ b : β, P b → gen b ω₀ = 0) :
    F ω₀ = 0 := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩
  have hfun : (fun i : Fin m ↦ gen (b i) ω₀) = 0 := funext fun i ↦ hω₀ (b i) (hb i)
  rw [hQ ω₀, hfun, MvPolynomial.eval_zero, hQ0]

/-- Non-zero constant functionals fail `AlgebraicGeometry.IsHomogPolyDeterminedBy` whenever some
state `ω₀ : Ω` annihilates all `P`-admissible generators, strictly separating
`IsHomogPolyDeterminedBy` from `IsPolyDeterminedBy`. -/
theorem not_isHomogPolyDeterminedBy_const_of_ne_zero {gen : β → Ω → R} {P : β → Prop} {c : R}
    (hc : c ≠ 0) {ω₀ : Ω} (hω₀ : ∀ b : β, P b → gen b ω₀ = 0) :
    ¬ IsHomogPolyDeterminedBy gen P (fun _ ↦ c) :=
  fun h ↦ hc (h.apply_eq_zero_of_forall_gen_eq_zero hω₀)

/-- **Homogeneous multivariable polynomial transitivity**: composing zero-constant-term polynomial
determinations via `MvPolynomial.bind₁` preserves zero constant terms and admissibility. -/
theorem IsHomogPolyDeterminedBy.trans {gen₁ : β → Ω → R} {P₁ : β → Prop}
    {gen₂ : γ → Ω → R} {P₂ : γ → Prop} {F : Ω → R}
    (h₁ : IsHomogPolyDeterminedBy gen₁ P₁ F)
    (h₂ : ∀ b : β, P₁ b → IsHomogPolyDeterminedBy gen₂ P₂ (gen₁ b)) :
    IsHomogPolyDeterminedBy gen₂ P₂ F := by
  classical
  rcases h₁ with ⟨m, b, Q, hQ0, hb, hQ⟩
  have hsub : ∀ i : Fin m, ∃ (k : ℕ) (c : Fin k → γ) (P : MvPolynomial (Fin k) R),
      MvPolynomial.constantCoeff P = 0 ∧ (∀ j : Fin k, P₂ (c j)) ∧
      ∀ ω : Ω, gen₁ (b i) ω = MvPolynomial.eval (fun j ↦ gen₂ (c j) ω) P :=
    fun i ↦ h₂ (b i) (hb i)
  choose k c P hP0 hc hP using hsub
  let σ := Σ i : Fin m, Fin (k i)
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let d : Fin (Fintype.card σ) → γ := fun r ↦ c (e.symm r).1 (e.symm r).2
  let P' : Fin m → MvPolynomial (Fin (Fintype.card σ)) R :=
    fun i ↦ MvPolynomial.rename (fun j ↦ e ⟨i, j⟩) (P i)
  refine ⟨Fintype.card σ, d, MvPolynomial.bind₁ P' Q, ?_,
    fun r ↦ hc (e.symm r).1 (e.symm r).2, fun ω ↦ ?_⟩
  · rw [← MvPolynomial.eval_zero]
    change MvPolynomial.eval₂Hom (RingHom.id R) 0 (MvPolynomial.bind₁ P' Q) = 0
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hP'0 : (fun i : Fin m ↦ MvPolynomial.eval₂Hom (RingHom.id R) 0 (P' i)) = 0 := by
      ext i; change MvPolynomial.eval 0 (P' i) = 0
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_rename, hP0 i]
    rw [hP'0]; change MvPolynomial.eval 0 Q = 0; rw [MvPolynomial.eval_zero, hQ0]
  · rw [hQ ω]; symm
    change MvPolynomial.eval₂Hom (RingHom.id R) (fun r ↦ gen₂ (d r) ω) (MvPolynomial.bind₁ P' Q) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hinner : (fun i : Fin m ↦
        MvPolynomial.eval₂Hom (RingHom.id R) (fun r ↦ gen₂ (d r) ω) (P' i)) =
        fun i : Fin m ↦ gen₁ (b i) ω := by
      ext i
      have hd : ((fun r ↦ gen₂ (d r) ω) ∘ fun j ↦ e ⟨i, j⟩) = fun j ↦ gen₂ (c i j) ω :=
        funext fun j ↦ congrArg (fun p : σ ↦ gen₂ (c p.1 p.2) ω) (e.symm_apply_apply ⟨i, j⟩)
      change MvPolynomial.eval (fun r ↦ gen₂ (d r) ω)
        (MvPolynomial.rename (fun j ↦ e ⟨i, j⟩) (P i)) = gen₁ (b i) ω
      rw [MvPolynomial.eval_rename, hd, hP i ω]
    rw [hinner]; rfl
end HomogeneousAndRigidity

section HomogeneousCommRing
variable {Ω β R : Type*} [CommRing R]
/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under pointwise negation over a
commutative ring. -/
theorem IsHomogPolyDeterminedBy.neg {gen : β → Ω → R} {P : β → Prop} {F : Ω → R}
    (h : IsHomogPolyDeterminedBy gen P F) : IsHomogPolyDeterminedBy gen P (-F) := by
  rcases h with ⟨m, b, Q, hQ0, hb, hQ⟩
  refine ⟨m, b, -Q, ?_, hb, fun ω ↦ ?_⟩
  · simp only [map_neg, hQ0, neg_zero]
  · simp only [Pi.neg_apply, map_neg, ← hQ ω]

/-- Closure of `AlgebraicGeometry.IsHomogPolyDeterminedBy` under pointwise subtraction over a
commutative ring. -/
theorem IsHomogPolyDeterminedBy.sub {gen : β → Ω → R} {P : β → Prop} {F₁ F₂ : Ω → R}
    (h₁ : IsHomogPolyDeterminedBy gen P F₁) (h₂ : IsHomogPolyDeterminedBy gen P F₂) :
    IsHomogPolyDeterminedBy gen P (F₁ - F₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
end HomogeneousCommRing

section RankGradedWitnesses
/-- Step 1 of rank-graded reduction on `ℤ × ℤ` (`rk = Prod.fst`): a rank-`2` quadratic--cubic
wall-crossing functional `I (2, n)` expressed in rank-`0` functionals is homogeneously polynomially
determined by `{v : ℤ × ℤ | v.1 = 0}`. -/
theorem isHomogPolyDeterminedBy_rank_two_to_zero {Ω : Type*} (I : ℤ × ℤ → Ω → ℚ) (n : ℤ)
    (h20 : ∀ ω : Ω, I (2, n) ω =
      (1 / 2 : ℚ) * I (0, n) ω * I (0, n - 1) ω - (1 / 6 : ℚ) * I (0, 1) ω ^ 3 +
        I (0, 2 * n) ω) :
    IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0) (I (2, n)) := by
  have h0n : IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0) (I (0, n)) :=
    IsHomogPolyDeterminedBy.self rfl
  have h0nm1 : IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0) (I (0, n - 1)) :=
    IsHomogPolyDeterminedBy.self rfl
  have h01 : IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0) (I (0, 1)) :=
    IsHomogPolyDeterminedBy.self rfl
  have h02n : IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0) (I (0, 2 * n)) :=
    IsHomogPolyDeterminedBy.self rfl
  have hquad : IsHomogPolyDeterminedBy I (fun v : ℤ × ℤ ↦ v.1 = 0)
      (fun ω ↦ (1 / 2 : ℚ) * I (0, n) ω * I (0, n - 1) ω) :=
    ((h0n.mul h0nm1).smul (1 / 2 : ℚ)).of_eq fun ω ↦ by
      dsimp only [Pi.smul_apply, Pi.mul_apply]; ring
  have hcub := (h01.pow (by decide : (3 : ℕ) ≠ 0)).smul (1 / 6 : ℚ)
  exact ((hquad.sub hcub).add h02n).of_eq h20

/-- Step 2 of rank-graded reduction on `ℤ × ℤ`: every rank-`0` functional `I v` (`v.1 = 0`)
satisfying `I (0, d) = I (-1, d) * I (-1, -d) + d * I (-1, d + 1)` is homogeneously polynomially
determined by rank-`-1` classes `{u : ℤ × ℤ | u.1 = -1}`. -/
theorem isHomogPolyDeterminedBy_rank_zero_to_neg_one {Ω : Type*} (I : ℤ × ℤ → Ω → ℚ)
    (h0m1 : ∀ (d : ℤ) (ω : Ω),
      I (0, d) ω = I (-1, d) ω * I (-1, -d) ω + (d : ℚ) * I (-1, d + 1) ω)
    (v : ℤ × ℤ) (hv : v.1 = 0) :
    IsHomogPolyDeterminedBy I (fun u : ℤ × ℤ ↦ u.1 = -1) (I v) := by
  rcases v with ⟨r, d⟩; dsimp only at hv; subst hv
  have hm1d : IsHomogPolyDeterminedBy I (fun u : ℤ × ℤ ↦ u.1 = -1) (I (-1, d)) :=
    IsHomogPolyDeterminedBy.self rfl
  have hm1nd : IsHomogPolyDeterminedBy I (fun u : ℤ × ℤ ↦ u.1 = -1) (I (-1, -d)) :=
    IsHomogPolyDeterminedBy.self rfl
  have hm1dp1 : IsHomogPolyDeterminedBy I (fun u : ℤ × ℤ ↦ u.1 = -1) (I (-1, d + 1)) :=
    IsHomogPolyDeterminedBy.self rfl
  exact ((hm1d.mul hm1nd).add (hm1dp1.smul (d : ℚ))).of_eq (h0m1 d)

/-- Step 3 of rank-graded reduction on `ℤ × ℤ`: every rank-`-1` functional `I u` (`u.1 = -1`)
satisfying `I (-1, k) = I (1, -k) - (1 / 2) * I (1, 0) * I (1, 1 - k)` is homogeneously polynomially
determined by rank-`1` classes `{w : ℤ × ℤ | w.1 = 1}`. -/
theorem isHomogPolyDeterminedBy_rank_neg_one_to_one {Ω : Type*} (I : ℤ × ℤ → Ω → ℚ)
    (hm11 : ∀ (k : ℤ) (ω : Ω),
      I (-1, k) ω = I (1, -k) ω - (1 / 2 : ℚ) * I (1, 0) ω * I (1, 1 - k) ω)
    (u : ℤ × ℤ) (hu : u.1 = -1) :
    IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I u) := by
  rcases u with ⟨r, k⟩; dsimp only at hu; subst hu
  have h1nk : IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I (1, -k)) :=
    IsHomogPolyDeterminedBy.self rfl
  have h10 : IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I (1, 0)) :=
    IsHomogPolyDeterminedBy.self rfl
  have h11k : IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I (1, 1 - k)) :=
    IsHomogPolyDeterminedBy.self rfl
  have hprod : IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1)
      (fun ω ↦ (1 / 2 : ℚ) * I (1, 0) ω * I (1, 1 - k) ω) :=
    ((h10.mul h11k).smul (1 / 2 : ℚ)).of_eq fun ω ↦ by
      dsimp only [Pi.smul_apply, Pi.mul_apply]; ring
  exact (h1nk.sub hprod).of_eq (hm11 k)

/-- **Three-step homogeneous rank reduction (`rk = 2 → 0 → -1 → 1`)**: chaining the quadratic--cubic
rank-`2`-to-`0`, rank-`0`-to-`-1`, and rank-`-1`-to-`1` wall-crossing relations yields homogeneous
polynomial determination of `I (2, n)` by rank-`1` classes `Prod.fst = 1`. -/
theorem isHomogPolyDeterminedBy_rank_two_to_one {Ω : Type*} (I : ℤ × ℤ → Ω → ℚ) (n : ℤ)
    (h20 : ∀ ω : Ω, I (2, n) ω =
      (1 / 2 : ℚ) * I (0, n) ω * I (0, n - 1) ω - (1 / 6 : ℚ) * I (0, 1) ω ^ 3 +
        I (0, 2 * n) ω)
    (h0m1 : ∀ (d : ℤ) (ω : Ω),
      I (0, d) ω = I (-1, d) ω * I (-1, -d) ω + (d : ℚ) * I (-1, d + 1) ω)
    (hm11 : ∀ (k : ℤ) (ω : Ω),
      I (-1, k) ω = I (1, -k) ω - (1 / 2 : ℚ) * I (1, 0) ω * I (1, 1 - k) ω) :
    IsHomogPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I (2, n)) :=
  ((isHomogPolyDeterminedBy_rank_two_to_zero I n h20).trans
    (isHomogPolyDeterminedBy_rank_zero_to_neg_one I h0m1)).trans
    (isHomogPolyDeterminedBy_rank_neg_one_to_one I hm11)

/-- **Three-step universal polynomial rank reduction (`rk = 2 → 0 → -1 → 1`)**: any rank-graded
invariant family `I : ℤ × ℤ → Ω → ℚ` satisfying the three wall-crossing relations has `I (2, n)`
universally polynomially determined by rank-`1` classes `Prod.fst = 1`. -/
theorem isPolyDeterminedBy_rank_two_to_one {Ω : Type*} (I : ℤ × ℤ → Ω → ℚ) (n : ℤ)
    (h20 : ∀ ω : Ω, I (2, n) ω =
      (1 / 2 : ℚ) * I (0, n) ω * I (0, n - 1) ω - (1 / 6 : ℚ) * I (0, 1) ω ^ 3 +
        I (0, 2 * n) ω)
    (h0m1 : ∀ (d : ℤ) (ω : Ω),
      I (0, d) ω = I (-1, d) ω * I (-1, -d) ω + (d : ℚ) * I (-1, d + 1) ω)
    (hm11 : ∀ (k : ℤ) (ω : Ω),
      I (-1, k) ω = I (1, -k) ω - (1 / 2 : ℚ) * I (1, 0) ω * I (1, 1 - k) ω) :
    IsPolyDeterminedBy I (fun w : ℤ × ℤ ↦ w.1 = 1) (I (2, n)) :=
  (isHomogPolyDeterminedBy_rank_two_to_one I n h20 h0m1 hm11).toIsPolyDeterminedBy

private def rankTowerNegOne (φ : ℤ → ℚ) (k : ℤ) : ℚ :=
  φ (-k) - (1 / 2 : ℚ) * φ 0 * φ (1 - k)

private def rankTowerZero (φ : ℤ → ℚ) (d : ℤ) : ℚ :=
  rankTowerNegOne φ d * rankTowerNegOne φ (-d) + (d : ℚ) * rankTowerNegOne φ (d + 1)

private def rankTowerTwo (φ : ℤ → ℚ) (n : ℤ) : ℚ :=
  (1 / 2 : ℚ) * rankTowerZero φ n * rankTowerZero φ (n - 1) -
    (1 / 6 : ℚ) * rankTowerZero φ 1 ^ 3 + rankTowerZero φ (2 * n)

/-- Canonical `(ℤ × ℤ)`-indexed `ℚ`-valued functional family on the infinite-dimensional space
`Ω = (ℤ → ℚ)` of rank-`1` degree profiles, extending every `φ : ℤ → ℚ` across ranks `1`, `-1`, `0`,
and `2` by the three-step quadratic--cubic wall-crossing tower. -/
def rankTowerInv (v : ℤ × ℤ) (φ : ℤ → ℚ) : ℚ :=
  if v.1 = 1 then φ v.2
  else if v.1 = -1 then rankTowerNegOne φ v.2
  else if v.1 = 0 then rankTowerZero φ v.2
  else if v.1 = 2 then rankTowerTwo φ v.2
  else 0

private lemma rankTowerInv_neg_one_aux (k : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (-1, k) φ = rankTowerNegOne φ k := by simp [rankTowerInv]

private lemma rankTowerInv_zero_aux (d : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (0, d) φ = rankTowerZero φ d := by simp [rankTowerInv]

private lemma rankTowerInv_two_aux (n : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (2, n) φ = rankTowerTwo φ n := by simp [rankTowerInv]

@[simp, grind =] theorem rankTowerInv_one (d : ℤ) (φ : ℤ → ℚ) : rankTowerInv (1, d) φ = φ d := by
  simp [rankTowerInv]

@[simp, grind =] theorem rankTowerInv_neg_one (k : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (-1, k) φ =
      rankTowerInv (1, -k) φ - (1 / 2 : ℚ) * rankTowerInv (1, 0) φ * rankTowerInv (1, 1 - k) φ := by
  rw [rankTowerInv_neg_one_aux, rankTowerNegOne,
    rankTowerInv_one, rankTowerInv_one, rankTowerInv_one]

@[simp, grind =] theorem rankTowerInv_zero (d : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (0, d) φ =
      rankTowerInv (-1, d) φ * rankTowerInv (-1, -d) φ +
        (d : ℚ) * rankTowerInv (-1, d + 1) φ := by
  rw [rankTowerInv_zero_aux, rankTowerZero,
    rankTowerInv_neg_one_aux, rankTowerInv_neg_one_aux, rankTowerInv_neg_one_aux]

@[simp, grind =] theorem rankTowerInv_two (n : ℤ) (φ : ℤ → ℚ) :
    rankTowerInv (2, n) φ =
      (1 / 2 : ℚ) * rankTowerInv (0, n) φ * rankTowerInv (0, n - 1) φ -
        (1 / 6 : ℚ) * rankTowerInv (0, 1) φ ^ 3 + rankTowerInv (0, 2 * n) φ := by
  rw [rankTowerInv_two_aux, rankTowerTwo, rankTowerInv_zero_aux, rankTowerInv_zero_aux,
    rankTowerInv_zero_aux, rankTowerInv_zero_aux]

/-- Unconditional concrete positive witness: for every `n : ℤ`, the rank-`2` functional
`rankTowerInv (2, n)` on `ℤ → ℚ` is homogeneously polynomially determined by the rank-`1` classes
`{w : ℤ × ℤ | w.1 = 1}`. -/
theorem isHomogPolyDeterminedBy_rankTowerInv_two (n : ℤ) :
    IsHomogPolyDeterminedBy rankTowerInv (fun w : ℤ × ℤ ↦ w.1 = 1) (rankTowerInv (2, n)) :=
  isHomogPolyDeterminedBy_rank_two_to_one rankTowerInv n
    (rankTowerInv_two n) rankTowerInv_zero rankTowerInv_neg_one

/-- Unconditional concrete positive witness: for every `n : ℤ`, `rankTowerInv (2, n)` is universally
polynomially determined by the rank-`1` classes `{w : ℤ × ℤ | w.1 = 1}`. -/
theorem isPolyDeterminedBy_rankTowerInv_two (n : ℤ) :
    IsPolyDeterminedBy rankTowerInv (fun w : ℤ × ℤ ↦ w.1 = 1) (rankTowerInv (2, n)) :=
  (isHomogPolyDeterminedBy_rankTowerInv_two n).toIsPolyDeterminedBy

/-- At the zero rank-`1` profile `0 : ℤ → ℚ`, `rankTowerInv (2, 0)` vanishes. -/
theorem rankTowerInv_two_zero_at_zero : rankTowerInv (2, 0) 0 = 0 :=
  (isHomogPolyDeterminedBy_rankTowerInv_two 0).apply_eq_zero_of_forall_gen_eq_zero
    fun ⟨r, d⟩ hr ↦ by dsimp only at hr; subst hr; exact rankTowerInv_one d 0

/-- At the constant unit rank-`1` profile `fun _ ↦ 1`, `rankTowerInv (2, 0)` evaluates to
`19 / 128`. -/
theorem rankTowerInv_two_zero_at_const_one : rankTowerInv (2, 0) (fun _ ↦ 1) = 19 / 128 := by
  simp only [rankTowerInv_two, rankTowerInv_zero, rankTowerInv_neg_one, rankTowerInv_one]
  norm_num

/-- Non-constancy witness for `AlgebraicGeometry.rankTowerInv`: `rankTowerInv (2, 0)` takes distinct
rational values across `ℤ → ℚ`, confirming non-degenerate joint inhabitation of the three-step
rank-reduction hypotheses. -/
theorem exists_rankTowerInv_ne :
    ∃ φ₁ φ₂ : ℤ → ℚ, rankTowerInv (2, 0) φ₁ ≠ rankTowerInv (2, 0) φ₂ := by
  refine ⟨0, fun _ ↦ 1, ?_⟩
  rw [rankTowerInv_two_zero_at_zero, rankTowerInv_two_zero_at_const_one]
  norm_num

/-- First linear `ℚ`-valued functional `(r, d) ↦ d` on the rank--degree lattice `ℤ × ℤ`. -/
def rankOneSepLeft (v : ℤ × ℤ) : ℚ := v.2

/-- Definitional unfolding of `AlgebraicGeometry.rankOneSepLeft`. -/
theorem rankOneSepLeft_def (v : ℤ × ℤ) : rankOneSepLeft v = v.2 := by rfl

@[simp, grind =] theorem rankOneSepLeft_apply (r d : ℤ) : rankOneSepLeft (r, d) = d := by rfl

/-- Second linear `ℚ`-valued functional `(r, d) ↦ d + (r - 1)` on `ℤ × ℤ`, agreeing with
`rankOneSepLeft` on all rank-`1` classes (`r = 1`) while shifting higher ranks. -/
def rankOneSepRight (v : ℤ × ℤ) : ℚ := v.2 + (v.1 - 1)

/-- Definitional unfolding of `AlgebraicGeometry.rankOneSepRight`. -/
theorem rankOneSepRight_def (v : ℤ × ℤ) : rankOneSepRight v = v.2 + (v.1 - 1) := by rfl

@[simp, grind =]
theorem rankOneSepRight_apply (r d : ℤ) : rankOneSepRight (r, d) = d + (r - 1) := by rfl

/-- Two-element `Bool`-indexed family of `ℚ`-valued functions on `ℤ × ℤ` pairing `rankOneSepLeft`
(`false`) with `rankOneSepRight` (`true`). -/
def rankOneSepFamily : Bool → ℤ × ℤ → ℚ
  | false => rankOneSepLeft
  | true => rankOneSepRight

/-- Definitional unfolding of `AlgebraicGeometry.rankOneSepFamily`. -/
theorem rankOneSepFamily_def (b : Bool) :
    rankOneSepFamily b = Bool.rec rankOneSepLeft rankOneSepRight b := by cases b <;> rfl

@[simp, grind =]
theorem rankOneSepFamily_false (v : ℤ × ℤ) : rankOneSepFamily false v = rankOneSepLeft v := by rfl

@[simp, grind =]
theorem rankOneSepFamily_true (v : ℤ × ℤ) : rankOneSepFamily true v = rankOneSepRight v := by rfl

/-- `rankOneSepLeft` and `rankOneSepRight` agree identically on every rank-`1` class (`v.1 = 1`). -/
theorem rankOneSepLeft_eq_rankOneSepRight_of_fst_eq_one {v : ℤ × ℤ} (hv : v.1 = 1) :
    rankOneSepLeft v = rankOneSepRight v := by
  rcases v with ⟨r, d⟩; dsimp only at hv; subst hv; simp

/-- **Negative sharpness witness on `{rankOneSepLeft, rankOneSepRight}`**: on the two-function
family `rankOneSepFamily`, the rank-`2` value at `(2, 0)` is not polynomially determined by the
rank-`1` classes `Prod.fst = 1`. -/
theorem not_isPolyDeterminedBy_rankOneSepFamily_two_zero :
    ¬ IsPolyDeterminedBy (fun (v : ℤ × ℤ) (b : Bool) ↦ rankOneSepFamily b v)
        (fun v : ℤ × ℤ ↦ v.1 = 1) (fun b : Bool ↦ rankOneSepFamily b (2, 0)) := by
  refine not_isPolyDeterminedBy_of_exists_sep ⟨false, true, ?_, ?_⟩
  · intro v hv; exact rankOneSepLeft_eq_rankOneSepRight_of_fst_eq_one hv
  · norm_num

/-- **Negative sharpness witness on `(ℤ × ℤ) → ℚ`**: on the ambient space of all `ℚ`-valued
functions on `ℤ × ℤ`, evaluation at `(2, 0)` is not polynomially determined by evaluations on
rank-`1` classes `Prod.fst = 1`, proving that rank reduction is non-tautological without
wall-crossing relations. -/
theorem not_isPolyDeterminedBy_eval_rank_two_zero :
    ¬ IsPolyDeterminedBy (fun (v : ℤ × ℤ) (f : ℤ × ℤ → ℚ) ↦ f v)
        (fun v : ℤ × ℤ ↦ v.1 = 1) (fun f : ℤ × ℤ → ℚ ↦ f (2, 0)) := by
  refine not_isPolyDeterminedBy_of_exists_sep ⟨rankOneSepLeft, rankOneSepRight, ?_, ?_⟩
  · intro v hv; exact rankOneSepLeft_eq_rankOneSepRight_of_fst_eq_one hv
  · norm_num
end RankGradedWitnesses

end AlgebraicGeometry
