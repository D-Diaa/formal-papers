module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct

/-!
# Left-Right Greedy Reflection Steps and the $0$-Hecke Monoid Multiplication

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Building on `TauCeti.GroupTheory.Coxeter.DemazureProduct` (`CoxeterSystem.demazureProd`), this
module defines the left and right greedy $0$-Hecke reflection steps `cs.demazureLeftStep` and
`cs.demazureRightStep` together with the binary $0$-Hecke multiplication `cs.demazureMul` on `W`,
and proves single-step left-right associativity `(i ⋆ w) ⋆ j = i ⋆ (w ⋆ j)`, concatenation
congruence `δ₀(ω ++ τ) = δ₀(ω) ⋆ δ₀(τ)`, monoid associativity, and identity and generator laws
without finiteness or decidability assumptions on `B` or `W`.

## Main declarations

* `CoxeterSystem.demazureLeftStep`, `CoxeterSystem.demazureRightStep`: left and right greedy
  $0$-Hecke reflection steps on `W`.
* `CoxeterSystem.demazureRightStep_demazureLeftStep`: left-right step associativity
  `cs.demazureRightStep (cs.demazureLeftStep i w) j =`
  `cs.demazureLeftStep i (cs.demazureRightStep w j)`.
* `CoxeterSystem.demazureMul`: binary $0$-Hecke multiplication on `W`.
* `CoxeterSystem.demazureProd_append_congr`, `CoxeterSystem.demazureProd_append`: dependence of
  `cs.demazureProd (ω ++ τ)` solely on `cs.demazureProd ω` and `cs.demazureProd τ`, and evaluation
  via `cs.demazureMul`.
* `CoxeterSystem.demazureMul_assoc`, `CoxeterSystem.one_demazureMul`,
  `CoxeterSystem.demazureMul_one`, `CoxeterSystem.simple_demazureMul`,
  `CoxeterSystem.demazureMul_simple`, `CoxeterSystem.simple_demazureMul_idem`: associative monoid
  laws, single-letter step agreement, and left simple-reflection idempotence, plus `[Nontrivial]`
  witnesses on `Equiv.Perm (Fin 3)`.
-/

public section

namespace CoxeterSystem

section ZeroHecke

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **left $0$-Hecke reflection step** `sᵢ * w`: equals `w` if `i` is a left descent of `w`,
and `sᵢ * w` otherwise. -/
noncomputable def demazureLeftStep (i : B) (w : W) : W :=
  have := Classical.propDecidable (cs.IsLeftDescent w i)
  if cs.IsLeftDescent w i then w else cs.simple i * w

/-- Definitional unfolding of `cs.demazureLeftStep i w`. -/
theorem demazureLeftStep_def (i : B) (w : W) : cs.demazureLeftStep i w =
    (have := Classical.propDecidable (cs.IsLeftDescent w i)
     if cs.IsLeftDescent w i then w else cs.simple i * w) := (rfl)

/-- If `i` is a left descent of `w`, then `cs.demazureLeftStep i w = w`. -/
@[simp, grind =] theorem demazureLeftStep_of_isLeftDescent {i : B} {w : W}
    (h : cs.IsLeftDescent w i) : cs.demazureLeftStep i w = w := by
  classical exact cs.demazureLeftStep_def i w ▸ ite_eq_left h

/-- If `i` is not a left descent of `w`, then `cs.demazureLeftStep i w = cs.simple i * w`. -/
@[simp, grind =] theorem demazureLeftStep_of_not_isLeftDescent {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i) : cs.demazureLeftStep i w = cs.simple i * w := by
  classical exact cs.demazureLeftStep_def i w ▸ ite_eq_right h

/-- Applying `cs.demazureLeftStep i` to `1` yields `cs.simple i`. -/
@[simp] theorem demazureLeftStep_one (i : B) : cs.demazureLeftStep i 1 = cs.simple i := by
  rw [cs.demazureLeftStep_of_not_isLeftDescent (cs.not_isLeftDescent_one i), mul_one]

/-- Left $0$-Hecke reflection steps are idempotent: `sᵢ * (sᵢ * w) = sᵢ * w`. -/
@[simp] theorem demazureLeftStep_idem (i : B) (w : W) :
    cs.demazureLeftStep i (cs.demazureLeftStep i w) = cs.demazureLeftStep i w := by
  by_cases h : cs.IsLeftDescent w i
  · rw [cs.demazureLeftStep_of_isLeftDescent h, cs.demazureLeftStep_of_isLeftDescent h]
  · rw [cs.demazureLeftStep_of_not_isLeftDescent h]
    exact cs.demazureLeftStep_of_isLeftDescent
      (by rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left])

/-- Prepending a letter `i` to `cs.demazureProd` applies `cs.demazureLeftStep i`. -/
@[simp, grind =] theorem demazureProd_cons_eq_demazureLeftStep (i : B) (ω : List B) :
    cs.demazureProd (i :: ω) = cs.demazureLeftStep i (cs.demazureProd ω) := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_cons_of_isLeftDescent h, cs.demazureLeftStep_of_isLeftDescent h]
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h, cs.demazureLeftStep_of_not_isLeftDescent h]

/-- The **right $0$-Hecke reflection step** `w * sᵢ`: equals `w` if `i` is a right descent of `w`,
and `w * sᵢ` otherwise. -/
noncomputable def demazureRightStep (w : W) (i : B) : W :=
  have := Classical.propDecidable (cs.IsRightDescent w i)
  if cs.IsRightDescent w i then w else w * cs.simple i

/-- Definitional unfolding of `cs.demazureRightStep w i`. -/
theorem demazureRightStep_def (w : W) (i : B) : cs.demazureRightStep w i =
    (have := Classical.propDecidable (cs.IsRightDescent w i)
     if cs.IsRightDescent w i then w else w * cs.simple i) := (rfl)

/-- If `i` is a right descent of `w`, then `cs.demazureRightStep w i = w`. -/
@[simp, grind =] theorem demazureRightStep_of_isRightDescent {w : W} {i : B}
    (h : cs.IsRightDescent w i) : cs.demazureRightStep w i = w := by
  classical exact cs.demazureRightStep_def w i ▸ ite_eq_left h

/-- If `i` is not a right descent of `w`, then `cs.demazureRightStep w i = w * cs.simple i`. -/
@[simp, grind =] theorem demazureRightStep_of_not_isRightDescent {w : W} {i : B}
    (h : ¬ cs.IsRightDescent w i) : cs.demazureRightStep w i = w * cs.simple i := by
  classical exact cs.demazureRightStep_def w i ▸ ite_eq_right h

/-- Applying `cs.demazureRightStep · i` to `1` yields `cs.simple i`. -/
@[simp] theorem one_demazureRightStep (i : B) : cs.demazureRightStep 1 i = cs.simple i := by
  rw [cs.demazureRightStep_of_not_isRightDescent (cs.not_isRightDescent_one i), one_mul]

/-- Right $0$-Hecke reflection steps are idempotent: `(w * sᵢ) * sᵢ = w * sᵢ`. -/
@[simp] theorem demazureRightStep_idem (w : W) (i : B) :
    cs.demazureRightStep (cs.demazureRightStep w i) i = cs.demazureRightStep w i := by
  by_cases h : cs.IsRightDescent w i
  · rw [cs.demazureRightStep_of_isRightDescent h, cs.demazureRightStep_of_isRightDescent h]
  · rw [cs.demazureRightStep_of_not_isRightDescent h]
    exact cs.demazureRightStep_of_isRightDescent
      (by rwa [cs.isRightDescent_iff_not_isRightDescent_mul, cs.simple_mul_simple_cancel_right])

/-- Appending a letter `i` to `cs.demazureProd` applies `cs.demazureRightStep · i`. -/
@[grind =] theorem demazureProd_append_singleton_eq_demazureRightStep (ω : List B) (i : B) :
    cs.demazureProd (ω ++ [i]) = cs.demazureRightStep (cs.demazureProd ω) i := by
  by_cases h : cs.IsRightDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_append_singleton_of_isRightDescent h,
      cs.demazureRightStep_of_isRightDescent h]
  · rw [cs.demazureProd_append_singleton_of_not_isRightDescent h,
      cs.demazureRightStep_of_not_isRightDescent h]

/-- **Left-right associativity of single-letter $0$-Hecke steps**:
`(sᵢ * w) * sⱼ = sᵢ * (w * sⱼ)` for all `w : W` and `i, j : B`. -/
theorem demazureRightStep_demazureLeftStep (i : B) (w : W) (j : B) :
    cs.demazureRightStep (cs.demazureLeftStep i w) j =
      cs.demazureLeftStep i (cs.demazureRightStep w j) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hd : cs.demazureProd ω = cs.wordProd ω := cs.demazureProd_eq_wordProd_of_isReduced hω
  rw [← hd, ← cs.demazureProd_cons_eq_demazureLeftStep,
    ← cs.demazureProd_append_singleton_eq_demazureRightStep,
    ← cs.demazureProd_append_singleton_eq_demazureRightStep,
    ← cs.demazureProd_cons_eq_demazureLeftStep, List.cons_append]

/-- Iterating `cs.demazureLeftStep` along `ω` from `cs.demazureProd τ` evaluates
`cs.demazureProd (ω ++ τ)`. -/
theorem demazureProd_append_eq_foldr_demazureLeftStep (ω τ : List B) :
    cs.demazureProd (ω ++ τ) = ω.foldr cs.demazureLeftStep (cs.demazureProd τ) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.cons_append, List.foldr_cons, cs.demazureProd_cons_eq_demazureLeftStep, ih]

/-- Iterating `cs.demazureRightStep` along `τ` from `cs.demazureProd ω` evaluates
`cs.demazureProd (ω ++ τ)`. -/
theorem demazureProd_append_eq_foldl_demazureRightStep (ω τ : List B) :
    cs.demazureProd (ω ++ τ) = τ.foldl cs.demazureRightStep (cs.demazureProd ω) := by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ i ih =>
    rw [← List.append_assoc, cs.demazureProd_append_singleton_eq_demazureRightStep,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- **Concatenation congruence for the Demazure product**: `cs.demazureProd (ω ++ τ)` depends only
on `cs.demazureProd ω` and `cs.demazureProd τ`. -/
theorem demazureProd_append_congr {ω₁ ω₂ τ₁ τ₂ : List B}
    (hω : cs.demazureProd ω₁ = cs.demazureProd ω₂)
    (hτ : cs.demazureProd τ₁ = cs.demazureProd τ₂) :
    cs.demazureProd (ω₁ ++ τ₁) = cs.demazureProd (ω₂ ++ τ₂) := by
  rw [cs.demazureProd_append_eq_foldl_demazureRightStep ω₁ τ₁, hω,
    ← cs.demazureProd_append_eq_foldl_demazureRightStep ω₂ τ₁,
    cs.demazureProd_append_eq_foldr_demazureLeftStep ω₂ τ₁, hτ,
    ← cs.demazureProd_append_eq_foldr_demazureLeftStep ω₂ τ₂]

/-- The **binary $0$-Hecke (Demazure) multiplication** `u * v` on `W`, evaluating the left
$0$-Hecke steps of any reduced word for `u` starting at `v`. -/
noncomputable def demazureMul (u v : W) : W :=
  (cs.exists_isReduced u).choose.foldr cs.demazureLeftStep v

/-- Definitional unfolding of `cs.demazureMul u v`. -/
theorem demazureMul_def (u v : W) :
    cs.demazureMul u v = (cs.exists_isReduced u).choose.foldr cs.demazureLeftStep v := (rfl)

/-- **Demazure product of a word concatenation**: `δ₀(ω ++ τ) = cs.demazureMul (δ₀ ω) (δ₀ τ)`. -/
@[simp, grind =] theorem demazureProd_append (ω τ : List B) :
    cs.demazureProd (ω ++ τ) = cs.demazureMul (cs.demazureProd ω) (cs.demazureProd τ) := by
  let σ := (cs.exists_isReduced (cs.demazureProd ω)).choose
  have hσ_red : cs.IsReduced σ := (cs.exists_isReduced (cs.demazureProd ω)).choose_spec.1
  have hσ_prod : cs.demazureProd ω = cs.wordProd σ :=
    (cs.exists_isReduced (cs.demazureProd ω)).choose_spec.2
  have hσ_dem : cs.demazureProd σ = cs.demazureProd ω :=
    (cs.demazureProd_eq_wordProd_of_isReduced hσ_red).trans hσ_prod.symm
  rw [cs.demazureProd_append_congr hσ_dem.symm rfl,
    cs.demazureProd_append_eq_foldr_demazureLeftStep]
  rfl

/-- **Associativity of $0$-Hecke multiplication** on `W`. -/
theorem demazureMul_assoc (u v w : W) :
    cs.demazureMul (cs.demazureMul u v) w = cs.demazureMul u (cs.demazureMul v w) := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  obtain ⟨ω₃, h₃, rfl⟩ := cs.exists_isReduced w
  rw [← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₃,
    ← cs.demazureProd_append, ← cs.demazureProd_append,
    ← cs.demazureProd_append, ← cs.demazureProd_append, List.append_assoc]

/-- Left identity law `1 * w = w` for `cs.demazureMul`. -/
@[simp, grind =] theorem one_demazureMul (w : W) : cs.demazureMul 1 w = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, ← cs.demazureProd_nil,
    ← cs.demazureProd_append, List.nil_append]

/-- Right identity law `w * 1 = w` for `cs.demazureMul`. -/
@[simp, grind =] theorem demazureMul_one (w : W) : cs.demazureMul w 1 = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, ← cs.demazureProd_nil,
    ← cs.demazureProd_append, List.append_nil]

/-- Left multiplication by a simple reflection in `cs.demazureMul` agrees with
`cs.demazureLeftStep`. -/
@[simp, grind =] theorem simple_demazureMul (i : B) (w : W) :
    cs.demazureMul (cs.simple i) w = cs.demazureLeftStep i w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, ← cs.demazureProd_singleton i,
    ← cs.demazureProd_append, List.singleton_append, cs.demazureProd_cons_eq_demazureLeftStep]

/-- Right multiplication by a simple reflection in `cs.demazureMul` agrees with
`cs.demazureRightStep`. -/
@[simp, grind =] theorem demazureMul_simple (w : W) (i : B) :
    cs.demazureMul w (cs.simple i) = cs.demazureRightStep w i := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, ← cs.demazureProd_singleton i,
    ← cs.demazureProd_append, cs.demazureProd_append_singleton_eq_demazureRightStep]

/-- Applying `cs.demazureLeftStep i` to `cs.simple i` absorbs to `cs.simple i`. -/
@[simp, grind =] theorem demazureLeftStep_simple_self (i : B) :
    cs.demazureLeftStep i (cs.simple i) = cs.simple i :=
  cs.demazureLeftStep_of_isLeftDescent <| by
    rw [IsLeftDescent, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
    exact Nat.zero_lt_one

/-- Applying `cs.demazureRightStep · i` to `cs.simple i` absorbs to `cs.simple i`. -/
@[simp, grind =] theorem demazureRightStep_simple_self (i : B) :
    cs.demazureRightStep (cs.simple i) i = cs.simple i :=
  cs.demazureRightStep_of_isRightDescent <| by
    rw [IsRightDescent, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
    exact Nat.zero_lt_one

/-- Left $0$-Hecke multiplication by any simple reflection is idempotent on all of `W`:
`sᵢ * (sᵢ * w) = sᵢ * w`. -/
@[grind =] theorem simple_demazureMul_idem (i : B) (w : W) :
    cs.demazureMul (cs.simple i) (cs.demazureMul (cs.simple i) w) =
      cs.demazureMul (cs.simple i) w := by
  rw [cs.simple_demazureMul, cs.simple_demazureMul, cs.demazureLeftStep_idem]

/-- Reversal anti-involution for `cs.demazureMul`: `(u * v)⁻¹ = v⁻¹ * u⁻¹`. -/
@[simp, grind =] theorem inv_demazureMul (u v : W) :
    (cs.demazureMul u v)⁻¹ = cs.demazureMul v⁻¹ u⁻¹ := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂,
    ← cs.demazureProd_append, ← cs.demazureProd_reverse, List.reverse_append,
    cs.demazureProd_append, cs.demazureProd_reverse, cs.demazureProd_reverse]

end ZeroHecke

section NonVacuity

/-- `[Nontrivial]` witness for $0$-Hecke multiplication on `Equiv.Perm (Fin 3)` (`A₂`):
`s₀ * s₀ = s₀ ≠ 1` (idempotent absorption, differing from group multiplication `s₀ * s₀ = 1`) and
`s₀ * s₁ = s₀ s₁ ≠ s₁ s₀ = s₁ * s₀` (non-commutativity). -/
theorem exists_nontrivial_demazureMul_permThree :
    let cs := (CoxeterMatrix.A 2).toCoxeterSystem
    Nontrivial (CoxeterMatrix.A 2).Group ∧
      cs.demazureMul (cs.simple 0) (cs.simple 0) = cs.simple 0 ∧
      cs.demazureMul (cs.simple 0) (cs.simple 0) ≠ cs.simple 0 * cs.simple 0 ∧
      cs.demazureMul (cs.simple 0) (cs.simple 1) = cs.simple 0 * cs.simple 1 := by
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  have hne : cs.simple 0 ≠ 1 := fun h ↦ by
    have hl := congrArg cs.length h; simp at hl
  have h01 : ¬ cs.IsLeftDescent (cs.simple 1) 0 := by
    intro hd
    have hl : cs.length (cs.simple 0 * cs.simple 1) < cs.length (cs.simple 1) := hd
    rw [cs.length_simple] at hl
    have hmul : cs.simple 0 * cs.simple 1 = 1 :=
      cs.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hl)
    have hord : orderOf (cs.simple 0 * cs.simple 1) = 1 := orderOf_eq_one_iff.mpr hmul
    rw [cs.orderOf_simple_mul_simple] at hord
    exact absurd hord (by decide)
  refine ⟨⟨cs.simple 0, 1, hne⟩,
    by rw [cs.simple_demazureMul, cs.demazureLeftStep_simple_self], ?_, ?_⟩
  · rw [cs.simple_demazureMul, cs.demazureLeftStep_simple_self, cs.simple_mul_simple_self 0]
    exact hne
  · rw [cs.simple_demazureMul, cs.demazureLeftStep_of_not_isLeftDescent h01]

end NonVacuity

end CoxeterSystem

end
