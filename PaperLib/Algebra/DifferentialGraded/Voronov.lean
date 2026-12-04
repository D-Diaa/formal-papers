module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.DifferentialGraded.LInfinity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Voronov's Higher Derived Brackets

This module formalizes Voronov's higher derived bracket construction (Voronov 2005) on a
degree-`0` graded Lie algebra `(L, ℒ, bracket)` equipped with Voronov data
`V : VoronovQuadruple ℒ bracket` (an abelian subalgebra `a`, a homogeneous projection `P` onto
`a` whose kernel is a graded Lie subalgebra, and a degree-`1` element `Δ ∈ ker P` satisfying
`[Δ, Δ] = 0`). The shifted graded Lie algebra `L[1]` and the full two-component derived
$L_\infty[1]$-algebra `L'[1] ⊕ a` are developed in
`PaperLib.Algebra.DifferentialGraded.ShiftedLie` and
`PaperLib.Algebra.DifferentialGraded.VoronovDerived`.

## Main declarations

* `LInfinity.IsGradedLieSubalgebra`, `LInfinity.iterBracket`, `LInfinity.VoronovQuadruple`.
* `LInfinity.iterBracket_symm`, `LInfinity.iterBracket_bracket`, `LInfinity.jacobi_perm`,
  `LInfinity.fin_card_add_sub`.
* `LInfinity.abelianHomOp`, `LInfinity.abelianLInfinity`, `LInfinity.abelianLInfinity_op_of`.
* `LInfinity.exists_nontrivial_voronov_abelianLInfinity`,
  `LInfinity.exists_not_isGradedLieSubalgebra`,
  `LInfinity.exists_charTwo_bracket_delta_bracket_delta_ne_zero`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

/-! ### 1. Graded Lie subalgebras, iterated brackets, and Voronov quadruples -/

section SubalgebraClass

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommGroup L] [Module R L]

/-- A **graded Lie subalgebra** of `(L, ℒ, bracket)`: a homogeneous `R`-submodule `S` closed under
`bracket`. -/
class IsGradedLieSubalgebra (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (bracket : L →ₗ[R] L →ₗ[R] L) (S : Submodule R L) : Prop where
  /-- `S` is homogeneous with respect to the grading `ℒ`. -/
  isHomogeneous : DirectSum.SetLike.IsHomogeneous ℒ S
  /-- `S` is closed under the Lie bracket. -/
  bracket_mem : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → bracket x y ∈ S

end SubalgebraClass

section SubalgebraAndIterBracket

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] (bracket : L →ₗ[R] L →ₗ[R] L)

@[simp] theorem isGradedLieSubalgebra_iff {S : Submodule R L} :
    IsGradedLieSubalgebra ℒ bracket S ↔
      DirectSum.SetLike.IsHomogeneous ℒ S ∧ ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → bracket x y ∈ S :=
  ⟨fun h ↦ ⟨h.isHomogeneous, h.bracket_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

theorem IsGradedLieSubalgebra.top : IsGradedLieSubalgebra ℒ bracket (⊤ : Submodule R L) :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top⟩

theorem IsGradedLieSubalgebra.bot : IsGradedLieSubalgebra ℒ bracket (⊥ : Submodule R L) :=
  ⟨fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx; subst hx; simp,
   fun _ _ hx hy ↦ by rw [Submodule.mem_bot] at hx hy ⊢; subst hx hy; simp⟩

theorem IsGradedLieSubalgebra.inf {S₁ S₂ : Submodule R L}
    [h₁ : IsGradedLieSubalgebra ℒ bracket S₁] [h₂ : IsGradedLieSubalgebra ℒ bracket S₂] :
    IsGradedLieSubalgebra ℒ bracket (S₁ ⊓ S₂) :=
  ⟨fun i _ hx ↦ ⟨h₁.isHomogeneous i hx.1, h₂.isHomogeneous i hx.2⟩,
   fun _ _ hx hy ↦ ⟨h₁.bracket_mem hx.1 hy.1, h₂.bracket_mem hx.2 hy.2⟩⟩

/-- Left-nested iterated bracket `[⋯[[w, x₀], x₁], …, x_{m-1}]`. -/
def iterBracket (w : L) : ∀ {m : ℕ}, (Fin m → L) → L
  | 0, _ => w
  | _ + 1, x => iterBracket (bracket w (x 0)) (Fin.tail x)

@[simp] theorem iterBracket_zero (w : L) (x : Fin 0 → L) : iterBracket bracket w x = w := by rfl

theorem iterBracket_succ (w : L) {m : ℕ} (x : Fin (m + 1) → L) :
    iterBracket bracket w x = iterBracket bracket (bracket w (x 0)) (Fin.tail x) := by rfl

@[simp] theorem iterBracket_cons (w y : L) {m : ℕ} (x : Fin m → L) :
    iterBracket bracket w (Fin.cons y x) = iterBracket bracket (bracket w y) x := by
  simp [iterBracket_succ]

theorem iterBracket_snoc (w : L) :
    ∀ {m : ℕ} (x : Fin m → L) (y : L),
      iterBracket bracket w (Fin.snoc x y) = bracket (iterBracket bracket w x) y
  | 0, x, y => by
    have h0 : Fin.snoc (α := fun _ ↦ L) x y 0 = y := Fin.snoc_last (α := fun _ ↦ L) y x
    rw [iterBracket_succ, h0, Subsingleton.elim (Fin.tail _) x]; rfl
  | _ + 1, x, y => by
    have ht : Fin.tail (Fin.snoc (α := fun _ ↦ L) x y) = Fin.snoc (Fin.tail x) y := by
      ext s; refine Fin.lastCases (by simp [Fin.tail, Fin.snoc_last]) (fun r ↦ ?_) s
      change Fin.snoc (α := fun _ ↦ L) x y r.castSucc.succ = _
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [iterBracket_succ, show Fin.snoc (α := fun _ ↦ L) x y 0 = x 0 by simp, ht]
    exact iterBracket_snoc (bracket w (x 0)) (Fin.tail x) y

@[simp] theorem iterBracket_zero_left : ∀ {m : ℕ} (x : Fin m → L), iterBracket bracket 0 x = 0
  | 0, _ => by rfl
  | _ + 1, x => by simp [iterBracket_succ, iterBracket_zero_left]

theorem iterBracket_add_left :
    ∀ (w₁ w₂ : L) {m : ℕ} (x : Fin m → L),
      iterBracket bracket (w₁ + w₂) x = iterBracket bracket w₁ x + iterBracket bracket w₂ x
  | _, _, 0, _ => by rfl
  | w₁, w₂, _ + 1, x => by
    simp only [iterBracket_succ, map_add, LinearMap.add_apply]
    exact iterBracket_add_left (bracket w₁ (x 0)) (bracket w₂ (x 0)) (Fin.tail x)

theorem iterBracket_smul_left :
    ∀ (c : R) (w : L) {m : ℕ} (x : Fin m → L),
      iterBracket bracket (c • w) x = c • iterBracket bracket w x
  | _, _, 0, _ => by rfl
  | c, w, _ + 1, x => by
    simp only [iterBracket_succ, map_smul, LinearMap.smul_apply]
    exact iterBracket_smul_left c (bracket w (x 0)) (Fin.tail x)

theorem iterBracket_neg_left (w : L) {m : ℕ} (x : Fin m → L) :
    iterBracket bracket (-w) x = -iterBracket bracket w x := by
  have h := iterBracket_add_left bracket w (-w) x
  rw [add_neg_cancel, iterBracket_zero_left] at h; exact eq_neg_of_add_eq_zero_right h.symm

omit [AddCommGroup L] in
private lemma tail_update_succ {m : ℕ} (x : Fin (m + 1) → L) (s : Fin m) (v : L) :
    Fin.tail (Function.update x s.succ v) = Function.update (Fin.tail x) s v :=
  funext fun i ↦ by simp [Fin.tail, Function.update_apply]

/-- Additivity of `iterBracket bracket w` in an arbitrary argument slot `r`. -/
theorem iterBracket_update_add (w : L) :
    ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m → L) (r : Fin m) (y₁ y₂ : L),
      iterBracket bracket w (Function.update x r (y₁ + y₂)) =
        iterBracket bracket w (Function.update x r y₁) +
          iterBracket bracket w (Function.update x r y₂)
  | _ + 1, inst, x, r, y₁, y₂ => by
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    refine Fin.cases (by simp [iterBracket_succ, iterBracket_add_left]) (fun s ↦ by
      simp only [iterBracket_succ, Function.update_of_ne (Fin.succ_ne_zero s).symm,
        tail_update_succ]; exact iterBracket_update_add (bracket w (x 0)) (Fin.tail x) s y₁ y₂) r

/-- Scalar homogeneity of `iterBracket bracket w` in an arbitrary argument slot `r`. -/
theorem iterBracket_update_smul (w : L) :
    ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m → L) (r : Fin m) (c : R) (y : L),
      iterBracket bracket w (Function.update x r (c • y)) =
        c • iterBracket bracket w (Function.update x r y)
  | _ + 1, inst, x, r, c, y => by
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    refine Fin.cases (by simp [iterBracket_succ, iterBracket_smul_left]) (fun s ↦ by
      simp only [iterBracket_succ, Function.update_of_ne (Fin.succ_ne_zero s).symm,
        tail_update_succ]; exact iterBracket_update_smul (bracket w (x 0)) (Fin.tail x) s c y) r

/-- Multilinear map packaging `iterBracket bracket w` for arity `m`. -/
def iterBracketMultilinear (w : L) (m : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ L) L where
  toFun := iterBracket bracket w
  map_update_add' := iterBracket_update_add bracket w
  map_update_smul' := iterBracket_update_smul bracket w

@[simp] theorem iterBracketMultilinear_apply (w : L) (m : ℕ) (x : Fin m → L) :
    iterBracketMultilinear bracket w m x = iterBracket bracket w x := by rfl

omit [DirectSum.Decomposition ℒ] in
/-- Homogeneous degree closure of `iterBracket` for a degree-`0` graded Lie bracket. -/
theorem iterBracket_mem [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket] :
    ∀ {m : ℕ} {p : ℤ} {w : L} {d : Fin m → ℤ} {x : Fin m → L},
      w ∈ ℒ p → (∀ r, x r ∈ ℒ (d r)) → iterBracket bracket w x ∈ ℒ (p + ∑ r, d r)
  | 0, _, _, _, _, hw, _ => by simpa using hw
  | _ + 1, _, _, _, _, hw, hx => by
    rw [iterBracket_succ, Fin.sum_univ_succ, ← add_assoc]
    exact iterBracket_mem (by simpa only [add_zero] using hL.bracket_mem hw (hx 0))
      fun r ↦ hx r.succ

end SubalgebraAndIterBracket

section VoronovQuadrupleDef

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Voronov quadruple** (`V`-data) on a degree-`0` graded Lie algebra `(L, ℒ, bracket)`: an
abelian subalgebra `a`, a homogeneous idempotent projection `P` onto `a` whose kernel is a graded
Lie subalgebra, and a degree-`1` Maurer--Cartan element `Δ ∈ ker P`. -/
@[ext]
structure VoronovQuadruple (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ]
    (bracket : L →ₗ[R] L →ₗ[R] L) [TauCeti.IsGradedLieAlgebra ℒ 0 bracket] where
  /-- The abelian submodule `a ⊆ L`. -/
  a : Submodule R L
  /-- `a` is abelian under `bracket`. -/
  a_abelian : ∀ ⦃x y : L⦄, x ∈ a → y ∈ a → bracket x y = 0
  /-- The homogeneous idempotent projection `P : L → L` onto `a`. -/
  proj : L →ₗ[R] L
  /-- `P` preserves every homogeneous degree `ℒ i`. -/
  proj_homogeneous : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → proj x ∈ ℒ i
  /-- `P` is idempotent: `P (P x) = P x`. -/
  proj_idempotent : ∀ x : L, proj (proj x) = proj x
  /-- The image of `P` equals `a`. -/
  range_proj : LinearMap.range proj = a
  /-- `ker P` is closed under `bracket`. -/
  ker_proj_bracket_mem : ∀ ⦃x y : L⦄,
    x ∈ LinearMap.ker proj → y ∈ LinearMap.ker proj → bracket x y ∈ LinearMap.ker proj
  /-- The derived-bracket generator `Δ ∈ ℒ 1`. -/
  delta : L
  /-- `Δ` has homogeneous degree `1`. -/
  delta_mem_one : delta ∈ ℒ 1
  /-- `Δ` lies in `ker P`. -/
  delta_mem_ker : delta ∈ LinearMap.ker proj
  /-- Self-commutation `[Δ, Δ] = 0`. -/
  bracket_delta_self : bracket delta delta = 0

end VoronovQuadrupleDef

section VoronovQuadrupleAPI

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]

namespace VoronovQuadruple

variable (V : VoronovQuadruple ℒ bracket)

theorem proj_eq_self_of_mem {x : L} (hx : x ∈ V.a) : V.proj x = x := by
  rw [← V.range_proj] at hx; obtain ⟨y, rfl⟩ := hx; exact V.proj_idempotent y

@[simp] theorem proj_mem_a (x : L) : V.proj x ∈ V.a :=
  V.range_proj ▸ LinearMap.mem_range_self V.proj x

@[simp] theorem proj_delta : V.proj V.delta = 0 := LinearMap.mem_ker.mp V.delta_mem_ker

theorem sub_proj_mem_ker (x : L) : x - V.proj x ∈ LinearMap.ker V.proj := by
  rw [LinearMap.mem_ker, map_sub, V.proj_idempotent, sub_self]

private lemma coe_decompose_proj (i : ℤ) (x : L) :
    (DirectSum.decompose ℒ (V.proj x) i : L) = V.proj (DirectSum.decompose ℒ x i : L) := by
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add u v hu hv => simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, hu, hv]
  | @homogeneous j y =>
    by_cases hji : j = i
    · subst hji; simp [DirectSum.decompose_of_mem_same, V.proj_homogeneous y.2]
    · rw [DirectSum.decompose_of_mem_ne ℒ y.2 hji,
        DirectSum.decompose_of_mem_ne ℒ (V.proj_homogeneous y.2) hji]; simp

theorem isGradedLieSubalgebra_a : IsGradedLieSubalgebra ℒ bracket V.a where
  isHomogeneous i x hx := by
    have h := V.coe_decompose_proj i x; rw [V.proj_eq_self_of_mem hx] at h
    exact h ▸ V.proj_mem_a _
  bracket_mem _ _ hx hy := by rw [V.a_abelian hx hy]; exact zero_mem V.a

theorem isGradedLieSubalgebra_ker_proj :
    IsGradedLieSubalgebra ℒ bracket (LinearMap.ker V.proj) where
  isHomogeneous i x hx := by
    rw [LinearMap.mem_ker] at hx ⊢; have h := V.coe_decompose_proj i x
    simp [hx] at h; exact h.symm
  bracket_mem := V.ker_proj_bracket_mem

theorem proj_bracket_of_mem_ker {w z : L} (hw : w ∈ LinearMap.ker V.proj)
    (hz : z ∈ LinearMap.ker V.proj) : V.proj (bracket w z) = 0 :=
  LinearMap.mem_ker.mp (V.ker_proj_bracket_mem hw hz)

theorem proj_bracket_decompose (w z : L) :
    V.proj (bracket w z) = V.proj (bracket (V.proj w) z) + V.proj (bracket w (V.proj z)) := by
  have hker := V.proj_bracket_of_mem_ker (V.sub_proj_mem_ker w) (V.sub_proj_mem_ker z)
  have hab := V.a_abelian (V.proj_mem_a w) (V.proj_mem_a z)
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero, hab, sub_zero] at hker
  rw [← hker, add_sub_cancel]

theorem proj_bracket_eq_proj_bracket_proj_right {w : L} (hw : w ∈ LinearMap.ker V.proj) (z : L) :
    V.proj (bracket w (V.proj z)) = V.proj (bracket w z) := by
  rw [V.proj_bracket_decompose w z, LinearMap.mem_ker.mp hw]; simp

theorem proj_bracket_eq_proj_bracket_proj_left (w : L) {z : L} (hz : z ∈ LinearMap.ker V.proj) :
    V.proj (bracket (V.proj w) z) = V.proj (bracket w z) := by
  rw [V.proj_bracket_decompose w z, LinearMap.mem_ker.mp hz]; simp

theorem bracket_delta_bracket_delta [Invertible (2 : R)] (z : L) :
    bracket V.delta (bracket V.delta z) = 0 := by
  have hj := hL.jacobi_of_decomposition V.delta_mem_one V.delta_mem_one z
  simp only [add_zero, V.bracket_delta_self, map_zero, LinearMap.zero_apply, zero_add, mul_one,
    Int.negOnePow_one, Units.neg_smul, one_smul] at hj
  have h2 : (2 : R) • bracket V.delta (bracket V.delta z) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hj
  simpa [smul_smul] using congrArg (fun u : L ↦ ⅟(2 : R) • u) h2

end VoronovQuadruple

end VoronovQuadrupleAPI

/-! ### 2. Higher derived bracket combinatorics -/

section DerivedBracketCombinatorics

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]

/-- Distributivity of `Int.negOnePow` over finite sums. -/
theorem negOnePow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).negOnePow = ∏ i ∈ s, (f i).negOnePow := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.negOnePow_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, ih]

/-- Arithmetic identity `S.card + (m - S.card) = m` for `S : Finset (Fin m)`. -/
theorem fin_card_add_sub {m : ℕ} (S : Finset (Fin m)) : S.card + (m - S.card) = m :=
  Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))

/-- Cardinality `Sᶜ.card = m - S.card` for `S : Finset (Fin m)`. -/
theorem fin_card_compl {m : ℕ} (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega

/-- Equivariance of `iterBracket` under `ℤˣ`-scalar multiplication in the left seed. -/
theorem iterBracket_zsmul_units_left (bracket : L →ₗ[R] L →ₗ[R] L) (c : ℤˣ) (w : L)
    {m : ℕ} (x : Fin m → L) : iterBracket bracket (c • w) x = c • iterBracket bracket w x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, iterBracket_smul_left,
    Int.cast_smul_eq_zsmul R, ← Units.smul_def]

private lemma bracket_bracket_swap_of_mem_a (V : VoronovQuadruple ℒ bracket) {dx dy : ℤ} {x y : L}
    (hx : x ∈ ℒ dx) (hxa : x ∈ V.a) (hy : y ∈ ℒ dy) (hya : y ∈ V.a) (w : L) :
    bracket (bracket w y) x = (dx * dy).negOnePow • bracket (bracket w x) y := by
  induction w using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
  | @homogeneous p u =>
    have hj := hL.jacobi hx hy u.2
    rw [add_zero, V.a_abelian hxa hya, map_zero, LinearMap.zero_apply, zero_add] at hj
    have h1 := hL.skew hx (by simpa only [add_zero] using hL.bracket_mem u.2 hy)
    have h2 := hL.skew hy u.2
    have h3 := hL.skew hy (by simpa only [add_zero] using hL.bracket_mem u.2 hx)
    have h4 := hL.skew hx u.2
    simp only [add_zero] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
    simp only [map_neg, LinearMap.map_smul_of_tower, smul_neg, neg_neg, smul_smul, hj,
      ← Int.negOnePow_add]
    exact congrArg (· • bracket y (bracket x u.1)) (congrArg Int.negOnePow (by ring))

private lemma iterBracket_swap_adjacent_of_mem_a (V : VoronovQuadruple ℒ bracket) :
    ∀ {m : ℕ} (w : L) (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) (i j : Fin m),
      j.1 = i.1 + 1 → iterBracket bracket w (fun r ↦ (a (Equiv.swap i j r) : L)) =
        (d i * d j).negOnePow • iterBracket bracket w (fun r ↦ (a r : L))
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, _, i, j, _ => by have := i.isLt; have := j.isLt; omega
  | m + 2, w, d, a, i, j, hj => by
    cases i using Fin.cases with
    | zero =>
      obtain rfl : j = 1 := Fin.ext (by simpa using hj)
      have ht : Fin.tail (Fin.tail fun r ↦ (a (Equiv.swap (0 : Fin (m + 2)) 1 r) : L)) =
          Fin.tail (Fin.tail fun r ↦ (a r : L)) := funext fun s ↦ congrArg (fun r ↦ (a r : L))
        (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff]))
      rw [iterBracket_succ, iterBracket_succ, iterBracket_succ, iterBracket_succ]
      change iterBracket bracket (bracket (bracket w (a (Equiv.swap 0 1 0)).1)
          (a (Equiv.swap 0 1 1)).1) _ = _
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ht,
        bracket_bracket_swap_of_mem_a V (a 0).2.1 (a 0).2.2 (a 1).2.1 (a 1).2.2 w,
        iterBracket_zsmul_units_left]; rfl
    | succ i' =>
      cases m with
      | zero => have := i'.isLt; have := j.isLt; simp at hj; omega
      | succ m' =>
        obtain ⟨j', rfl⟩ : ∃ j' : Fin (m' + 2), j = j'.succ :=
          ⟨j.pred (by intro h; simp [h] at hj), (Fin.succ_pred _ _).symm⟩
        rw [iterBracket_succ, iterBracket_succ]
        change iterBracket bracket (bracket w (a (Equiv.swap i'.succ j'.succ 0) : L))
            (fun s ↦ (a (Equiv.swap i'.succ j'.succ s.succ) : L)) = _
        rw [congrArg (fun r ↦ (a r : L)) (Equiv.swap_apply_of_ne_of_ne
              (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm),
          show (fun s : Fin (m' + 2) ↦ (a (Equiv.swap i'.succ j'.succ s.succ) : L)) =
            fun s ↦ (a (Equiv.swap i' j' s).succ : L) from funext fun s ↦
              congrArg (fun r ↦ (a r : L))
                (by simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl)]
        exact iterBracket_swap_adjacent_of_mem_a V (bracket w (a 0 : L)) (d ∘ Fin.succ)
          (fun s ↦ a s.succ) i' j' (by simp only [Fin.val_succ] at hj; omega)

/-- Full Koszul permutation symmetry of `iterBracket` on homogeneous elements of `V.a`. -/
theorem iterBracket_symm (V : VoronovQuadruple ℒ bracket) (w : L) {m : ℕ} (d : Fin m → ℤ)
    (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) (σ : Equiv.Perm (Fin m)) :
    iterBracket bracket w (fun r ↦ (a (σ r) : L)) =
      koszulPermSign d σ • iterBracket bracket w (fun r ↦ (a r : L)) :=
  koszul_symm_of_adjacent_swap (L := fun i : ℤ ↦ ↥(ℒ i ⊓ V.a))
    (fun _ x ↦ iterBracket bracket w fun r ↦ (x r : L))
    (fun d' x' i j hj ↦ iterBracket_swap_adjacent_of_mem_a V w d' x' i j hj) d a σ

theorem iterBracket_symm_of_mem (V : VoronovQuadruple ℒ bracket) (w : L) {m : ℕ} (d : Fin m → ℤ)
    {a : Fin m → L} (ha : ∀ r, a r ∈ ℒ (d r) ⊓ V.a) (σ : Equiv.Perm (Fin m)) :
    iterBracket bracket w (fun r ↦ a (σ r)) = koszulPermSign d σ • iterBracket bracket w a :=
  iterBracket_symm V w d (fun r ↦ ⟨a r, ha r⟩) σ

/-- Moving a homogeneous `a`-element from head to tail inside `iterBracket`. -/
theorem iterBracket_cons_of_mem_a (V : VoronovQuadruple ℒ bracket) (w : L) {m : ℕ} {du : ℤ}
    (u : ↥(ℒ du ⊓ V.a)) (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    iterBracket bracket w (Fin.cons (u : L) fun r ↦ (a r : L)) =
      ((∑ r, d r) * du).negOnePow •
        bracket (iterBracket bracket w (fun r ↦ (a r : L))) (u : L) := by
  induction m generalizing w with
  | zero => simp [Int.negOnePow_zero]
  | succ m ih =>
    rw [iterBracket_cons, show (fun r : Fin (m + 1) ↦ (a r : L)) =
        Fin.cons (a 0 : L) fun r ↦ (a r.succ : L) from funext (Fin.cases rfl fun _ ↦ rfl),
      iterBracket_cons, bracket_bracket_swap_of_mem_a V (a 0).2.1 (a 0).2.2 u.2.1 u.2.2 w,
      iterBracket_zsmul_units_left, ← iterBracket_cons,
      ih (bracket w (a 0 : L)) (fun r ↦ d r.succ) (fun r ↦ a r.succ),
      iterBracket_cons, smul_smul, Fin.sum_univ_succ, ← Int.negOnePow_add]
    congr 1; exact congrArg Int.negOnePow (by ring)

theorem iterBracket_delta_cons_of_mem_a (V : VoronovQuadruple ℒ bracket) {m : ℕ} {du : ℤ}
    (u : ↥(ℒ du ⊓ V.a)) (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    iterBracket bracket V.delta (Fin.cons (u : L) fun r ↦ (a r : L)) =
      ((∑ r, d r) * du).negOnePow •
        bracket (iterBracket bracket V.delta (fun r ↦ (a r : L))) (u : L) :=
  iterBracket_cons_of_mem_a V V.delta u d a

theorem bracket_mem_a_iterBracket (V : VoronovQuadruple ℒ bracket) {p : ℤ} {w : L} (hw : w ∈ ℒ p)
    {m : ℕ} {du : ℤ} (u : ↥(ℒ du ⊓ V.a)) (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    bracket (u : L) (iterBracket bracket w (fun r ↦ (a r : L))) =
      -((p * du).negOnePow • iterBracket bracket w (Fin.cons (u : L) fun r ↦ (a r : L))) := by
  have hsk := hL.skew (iterBracket_mem bracket hw fun r ↦ (a r).2.1) u.2.1
  simp only [add_zero] at hsk; rw [hsk, iterBracket_cons_of_mem_a V w u d a, smul_smul]
  congr 2; rw [← Int.negOnePow_add, add_mul]

theorem bracket_mem_a_iterBracket_delta (V : VoronovQuadruple ℒ bracket) {m : ℕ} {s : ℤ}
    (u : ↥(ℒ (1 + s) ⊓ V.a)) (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    bracket (u : L) (iterBracket bracket V.delta (fun r ↦ (a r : L))) =
      s.negOnePow • iterBracket bracket V.delta (Fin.cons (u : L) fun r ↦ (a r : L)) := by
  rw [bracket_mem_a_iterBracket V V.delta_mem_one u d a, one_mul, Int.negOnePow_add,
    Int.negOnePow_one, neg_mul, one_mul, Units.neg_smul, neg_neg]

/-- Canonical `(S.card, m - S.card)`-shuffle permutation associated to `S : Finset (Fin m)`. -/
noncomputable def subsetShuffle {m : ℕ} (S : Finset (Fin m)) :
    Equiv.Perm (Fin (S.card + (m - S.card))) :=
  shuffleOfFinset (S.map (finCongr (fin_card_add_sub S).symm).toEmbedding) (by simp)

theorem subsetShuffle_mem_shuffles {m : ℕ} (S : Finset (Fin m)) :
    subsetShuffle S ∈ shuffles S.card (m - S.card) := shuffleOfFinset_mem_shuffles _ _

private lemma finCongr_orderEmbOfFin_map_eq {m n k : ℕ} (h : m = n) (T : Finset (Fin n))
    (hk : (T.map (finCongr h.symm).toEmbedding).card = k) (hT : T.card = k) (i : Fin k) :
    finCongr h ((T.map (finCongr h.symm).toEmbedding).orderEmbOfFin hk i) =
      T.orderEmbOfFin hT i := by
  subst h; have hmap : T.map (finCongr (rfl : m = m)).toEmbedding = T := by ext u; simp
  exact Fin.ext <| congrArg Fin.val <| congrFun (Finset.orderEmbOfFin_unique hT
    (fun j ↦ (Finset.ext_iff.mp hmap _).mp (Finset.orderEmbOfFin_mem (T.map _) hk j))
    ((T.map _).orderEmbOfFin hk).strictMono) i

theorem finCongr_subsetShuffle_castAdd {m : ℕ} (S : Finset (Fin m)) (a : Fin S.card) :
    finCongr (Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)))
        (subsetShuffle S (Fin.castAdd (m - S.card) a)) = S.orderEmbOfFin rfl a := by
  rw [subsetShuffle, shuffleOfFinset_castAdd_apply]
  exact finCongr_orderEmbOfFin_map_eq _ S _ rfl a

theorem finCongr_subsetShuffle_natAdd {m : ℕ} (S : Finset (Fin m))
    (hSc : Sᶜ.card = m - S.card) (b : Fin (m - S.card)) :
    finCongr (Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)))
        (subsetShuffle S (Fin.natAdd S.card b)) = Sᶜ.orderEmbOfFin hSc b := by
  let hS := fin_card_add_sub S; let S' := S.map (finCongr hS.symm).toEmbedding
  have hS'c : S'ᶜ.card = m - S.card := by have := Finset.card_compl S'; simp [S'] at this; omega
  have hc_eq : S'ᶜ = Sᶜ.map (finCongr hS.symm).toEmbedding := by ext u; simp [S']
  rw [subsetShuffle, shuffleOfFinset_natAdd_apply _ _ hS'c b,
    congrFun (Finset.orderEmbOfFin_unique ((Finset.card_map _).trans hSc)
      (fun j ↦ by rw [← hc_eq]; exact Finset.orderEmbOfFin_mem S'ᶜ hS'c j)
      (S'ᶜ.orderEmbOfFin hS'c).strictMono) b]
  exact finCongr_orderEmbOfFin_map_eq hS Sᶜ _ hSc b

private lemma prod_orderEmbOfFin {M : Type*} [CommMonoid M] {m k : ℕ}
    (T : Finset (Fin m)) (hT : T.card = k) (f : Fin m → M) :
    (∏ a : Fin k, f (T.orderEmbOfFin hT a)) = ∏ t ∈ T, f t := by
  rw [← Finset.prod_coe_sort T]; exact (T.orderIsoOfFin hT).toEquiv.prod_comp fun x : T ↦ f x.1

/-- Reindexing finite sums along `T.orderEmbOfFin`. -/
theorem sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] {m k : ℕ}
    (T : Finset (Fin m)) (hT : T.card = k) (f : Fin m → M) :
    (∑ a : Fin k, f (T.orderEmbOfFin hT a)) = ∑ t ∈ T, f t := by
  rw [← Finset.sum_coe_sort T]; exact (T.orderIsoOfFin hT).toEquiv.sum_comp fun x : T ↦ f x.1

theorem koszulPermSign_subsetShuffle {m : ℕ} (d : Fin m → ℤ) (S : Finset (Fin m)) :
    koszulPermSign
        (d ∘ finCongr (Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))))
        (subsetShuffle S) =
      ∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1 := by
  have hSc := fin_card_compl S
  rw [koszulPermSign_of_mem_shuffles _ (subsetShuffle_mem_shuffles S)]
  simp only [Function.comp_apply, finCongr_subsetShuffle_castAdd,
    finCongr_subsetShuffle_natAdd S hSc]
  have hlt : ∀ a b, (subsetShuffle S (Fin.natAdd S.card b) <
      subsetShuffle S (Fin.castAdd (m - S.card) a)) ↔
      (Sᶜ.orderEmbOfFin hSc b < S.orderEmbOfFin rfl a) := fun a b ↦ by
    rw [← finCongr_subsetShuffle_natAdd S hSc b, ← finCongr_subsetShuffle_castAdd S a]; rfl
  simp_rw [hlt]
  exact (Finset.prod_congr rfl fun a _ ↦ prod_orderEmbOfFin Sᶜ hSc (fun t ↦
      if t < S.orderEmbOfFin rfl a then (d (S.orderEmbOfFin rfl a) * d t).negOnePow else 1)).trans
    (prod_orderEmbOfFin S rfl fun s ↦ ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1)

theorem koszulPermSign_subsetShuffle_mul_compl {m : ℕ} (d : Fin m → ℤ) (S : Finset (Fin m)) :
    koszulPermSign
        (d ∘ finCongr (Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))))
        (subsetShuffle S) *
      koszulPermSign
        (d ∘ finCongr
          (Nat.add_sub_of_le ((Finset.card_le_univ Sᶜ).trans_eq (Fintype.card_fin m))))
        (subsetShuffle Sᶜ) = ((∑ s ∈ S, d s) * ∑ t ∈ Sᶜ, d t).negOnePow := by
  rw [koszulPermSign_subsetShuffle, koszulPermSign_subsetShuffle, compl_compl,
    Finset.prod_comm (s := Sᶜ) (t := S), ← Finset.prod_mul_distrib]
  have hprod : (∏ s ∈ S, (∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1) *
      (∏ t ∈ Sᶜ, if s < t then (d t * d s).negOnePow else 1)) =
      ∏ s ∈ S, ∏ t ∈ Sᶜ, (d s * d t).negOnePow := Finset.prod_congr rfl fun s hs ↦ by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun t ht ↦ ?_
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hs (Finset.mem_compl.mp ht)) with h | h <;>
      simp [h, asymm h, mul_comm]
  rw [hprod]; simp_rw [← negOnePow_sum, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma iterBracket_finset_congr (bracket : L →ₗ[R] L →ₗ[R] L) {m k₁ k₂ : ℕ} (w : L)
    (x : Fin m → L) {S₁ S₂ : Finset (Fin m)} (hS : S₁ = S₂) (h₁ : S₁.card = k₁)
    (h₂ : S₂.card = k₂) :
    iterBracket bracket w (fun a : Fin k₁ ↦ x (S₁.orderEmbOfFin h₁ a)) =
      iterBracket bracket w (fun b : Fin k₂ ↦ x (S₂.orderEmbOfFin h₂ b)) := by
  subst hS; obtain rfl : k₁ = k₂ := h₁.symm.trans h₂; rfl

private lemma sum_finset_succ_zero {M : Type*} [AddCommMonoid M] {m : ℕ}
    (F : Finset (Fin (m + 1)) → M) :
    ∑ S' : Finset (Fin (m + 1)), F S' =
      (∑ S : Finset (Fin m), F (insert (0 : Fin (m + 1)) (S.map (Fin.succEmb m)))) +
        ∑ S : Finset (Fin m), F (S.map (Fin.succEmb m)) := by
  let e : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    ⟨Sum.elim (fun S ↦ insert 0 (S.map (Fin.succEmb m))) (fun S ↦ S.map (Fin.succEmb m)),
     fun S' ↦ if (0 : Fin (m + 1)) ∈ S' then Sum.inl (Finset.univ.filter fun r ↦ r.succ ∈ S')
       else Sum.inr (Finset.univ.filter fun r ↦ r.succ ∈ S'),
     by rintro (S | S) <;> simp [Fin.succ_ne_zero],
     fun S' ↦ by by_cases h : (0 : Fin (m + 1)) ∈ S' <;>
       simp only [h, ↓reduceIte, Sum.elim] <;> ext r <;> cases r using Fin.cases <;>
       simp [h, Fin.succ_ne_zero]⟩
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl

private lemma iterBracket_map_succEmb (bracket : L →ₗ[R] L →ₗ[R] L) {m k : ℕ} (w : L)
    (x : Fin (m + 1) → L) (T : Finset (Fin m)) (hT : T.card = k)
    (hmap : (T.map (Fin.succEmb m)).card = k) :
    iterBracket bracket w (fun a : Fin k ↦ x ((T.map (Fin.succEmb m)).orderEmbOfFin hmap a)) =
      iterBracket bracket w fun a : Fin k ↦ x ((T.orderEmbOfFin hT a).succ) := by
  congr 1; funext a; exact congrArg x (congrFun (Finset.orderEmbOfFin_unique hmap (fun j ↦
    Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T hT j, rfl⟩)
    (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hT).strictMono h))) a).symm

private lemma iterBracket_insert_zero_map_succEmb (bracket : L →ₗ[R] L →ₗ[R] L) {m k : ℕ} (w : L)
    (x : Fin (m + 1) → L) (T : Finset (Fin m)) (hT : T.card = k)
    (hcard : (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).card = k + 1) :
    iterBracket bracket w (fun a : Fin (k + 1) ↦
        x ((insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).orderEmbOfFin hcard a)) =
      iterBracket bracket (bracket w (x 0)) fun a : Fin k ↦ x ((T.orderEmbOfFin hT a).succ) := by
  subst hT; rw [← iterBracket_cons]; congr 1; funext a
  have hord : (insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))).orderEmbOfFin hcard a =
      Fin.cons (α := fun _ ↦ Fin (m + 1)) 0 (fun b ↦ (T.orderEmbOfFin rfl b).succ) a :=
    (congrFun (Finset.orderEmbOfFin_unique hcard (Fin.cases (Finset.mem_insert_self _ _) fun s ↦
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T rfl s, rfl⟩))
      (fun u v huv ↦ by cases (v : Fin _) using Fin.cases with
        | zero => exact absurd huv (Fin.not_lt_zero _)
        | succ v' => cases (u : Fin _) using Fin.cases with
          | zero => exact Fin.succ_pos _
          | succ u' => exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin rfl).strictMono
              (Fin.succ_lt_succ_iff.mp huv)))) a).symm
  rw [hord]; cases a using Fin.cases <;> rfl

private lemma iterBracket_bracket_one (w : L) {q : ℤ} {z : L} (hz : z ∈ ℒ q)
    {dy : ℤ} {y : L} (hy : y ∈ ℒ dy) :
    bracket (bracket w z) y =
      (q * dy).negOnePow • bracket (bracket w y) z + bracket w (bracket z y) := by
  induction w using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]; abel
  | @homogeneous p u =>
    have hj := hL.jacobi u.2 hz hy
    have hsk := hL.skew (by simpa only [add_zero] using hL.bracket_mem u.2 hy) hz
    rw [add_zero] at hj hsk; rw [eq_sub_of_add_eq hj.symm, hsk, smul_neg, sub_neg_eq_add,
      smul_smul, add_comm (bracket u.1 (bracket z y))]
    congr 2; rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩

/-- Voronov's graded derivation formula for `iterBracket bracket (bracket w z) x`. -/
theorem iterBracket_bracket (w : L) {q : ℤ} {z : L} (hz : z ∈ ℒ q) :
    ∀ {m : ℕ} {d : Fin m → ℤ} {x : Fin m → L}, (∀ r, x r ∈ ℒ (d r)) →
      iterBracket bracket (bracket w z) x =
        ∑ S : Finset (Fin m),
          ((q * ∑ s ∈ S, d s).negOnePow *
            (∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s * d t).negOnePow else 1)) •
            bracket (iterBracket bracket w fun a : Fin S.card ↦ x (S.orderEmbOfFin rfl a))
              (iterBracket bracket z fun b : Fin (m - S.card) ↦ x (Sᶜ.orderEmbOfFin
                (by have := Finset.card_compl S; simp at this; omega) b))
  | 0, _, _, _ => by
    rw [iterBracket_zero, show (Finset.univ : Finset (Finset (Fin 0))) = {∅} from rfl]
    simp [iterBracket_zero]
  | m + 1, d, x, hx => by
    have h1 := iterBracket_bracket (bracket w (x 0)) hz (d := fun r ↦ d r.succ)
      (x := fun r ↦ x r.succ) fun r ↦ hx r.succ
    have h2 := iterBracket_bracket w (by simpa only [add_zero] using hL.bracket_mem hz (hx 0))
      (d := fun r ↦ d r.succ) (x := fun r ↦ x r.succ) fun r ↦ hx r.succ
    conv_lhs => rw [← Fin.cons_self_tail x, iterBracket_cons, iterBracket_bracket_one w hz (hx 0),
      iterBracket_add_left]
    change iterBracket bracket ((q * d 0).negOnePow • bracket (bracket w (x 0)) z)
        (fun r ↦ x r.succ) +
      iterBracket bracket (bracket w (bracket z (x 0))) (fun r ↦ x r.succ) = _
    rw [iterBracket_zsmul_units_left, h1, h2, Finset.smul_sum, sum_finset_succ_zero]
    have hnot0 : ∀ T : Finset (Fin m), (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := fun T h ↦ by
      rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact Fin.succ_ne_zero a ha
    have hsuc : ∀ r : Fin m, Fin.succEmb m r = r.succ := fun _ ↦ rfl
    congr 1 <;> refine Finset.sum_congr rfl fun S _ ↦ ?_
    · set S₁ := insert (0 : Fin (m + 1)) (S.map (Fin.succEmb m))
      have hS₁c : S₁.card = S.card + 1 := by simp [S₁, hnot0 S]
      have hS₁_compl : S₁ᶜ = Sᶜ.map (Fin.succEmb m) := by
        ext r; cases r using Fin.cases <;> simp [S₁, Fin.succ_ne_zero]
      have hprod1 : (∏ s ∈ S₁, ∏ t ∈ S₁ᶜ, if t < s then (d s * d t).negOnePow else 1) =
          ∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s.succ * d t.succ).negOnePow else 1 := by
        rw [Finset.prod_insert (hnot0 S), hS₁_compl, Finset.prod_eq_one (fun t ht ↦ by
          rcases Finset.mem_map.mp ht with ⟨_, _, rfl⟩
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.not_lt_zero _)), one_mul]
        simp only [Finset.prod_map, hsuc, Fin.succ_lt_succ_iff]
      rw [smul_smul, (iterBracket_finset_congr bracket w x rfl rfl hS₁c).trans
            (iterBracket_insert_zero_map_succEmb bracket w x S rfl hS₁c),
          (iterBracket_finset_congr bracket z x hS₁_compl (fin_card_compl S₁)
            ((Finset.card_map _).trans (fin_card_compl S))).trans
            (iterBracket_map_succEmb bracket z x Sᶜ (fin_card_compl S) _),
          Finset.sum_insert (hnot0 S), Finset.sum_map, hprod1]
      congr 1; simp only [hsuc, ← mul_assoc, ← Int.negOnePow_add, mul_add]
    · set S₀ := S.map (Fin.succEmb m)
      have hS₀_compl : S₀ᶜ = insert (0 : Fin (m + 1)) (Sᶜ.map (Fin.succEmb m)) := by
        ext r; cases r using Fin.cases <;> simp [S₀, Fin.succ_ne_zero]
      have hS₀c' : (insert (0 : Fin (m + 1)) (Sᶜ.map (Fin.succEmb m))).card = m - S.card + 1 := by
        simp [hnot0 Sᶜ, fin_card_compl S]
      have hprod0 : (∏ s ∈ S₀, ∏ t ∈ S₀ᶜ, if t < s then (d s * d t).negOnePow else 1) =
          ((∑ s ∈ S, d s.succ) * d 0).negOnePow *
            ∏ s ∈ S, ∏ t ∈ Sᶜ, if t < s then (d s.succ * d t.succ).negOnePow else 1 := by
        rw [Finset.prod_map, hS₀_compl]
        simp only [Finset.prod_insert (hnot0 Sᶜ), Finset.prod_map, hsuc, Fin.succ_pos, ↓reduceIte,
          Fin.succ_lt_succ_iff, Finset.prod_mul_distrib, ← negOnePow_sum, ← Finset.sum_mul]
      rw [(iterBracket_finset_congr bracket w x rfl rfl (Finset.card_map _)).trans
            (iterBracket_map_succEmb bracket w x S rfl _),
          (iterBracket_finset_congr bracket z x hS₀_compl (fin_card_compl S₀) hS₀c').trans
            (iterBracket_insert_zero_map_succEmb bracket z x Sᶜ (fin_card_compl S) hS₀c'),
          Finset.sum_map, hprod0]
      congr 1; simp only [hsuc, ← mul_assoc, ← Int.negOnePow_add, add_mul, mul_comm (d 0)]

/-- Projected derivation formula `V.proj [⋯[[w, z], a₀], …, a_{m-1}]` on `V.a`-elements. -/
theorem proj_iterBracket_bracket (V : VoronovQuadruple ℒ bracket) {p q : ℤ} {w z : L}
    (hw : w ∈ ℒ p) (hz : z ∈ ℒ q) {m : ℕ} (d : Fin m → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    V.proj (iterBracket bracket (bracket w z) (fun r ↦ (a r : L))) =
      ∑ S : Finset (Fin m),
        koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
          (-((q * p).negOnePow • V.proj (iterBracket bracket z (Fin.cons
              (V.proj (iterBracket bracket w fun b : Fin S.card ↦
                (a (S.orderEmbOfFin rfl b) : L)))
              fun c : Fin (m - S.card) ↦ (a (Sᶜ.orderEmbOfFin (fin_card_compl S) c) : L)))) +
            V.proj (iterBracket bracket w (Fin.cons
              (V.proj (iterBracket bracket z fun b : Fin S.card ↦
                (a (S.orderEmbOfFin rfl b) : L)))
              fun c : Fin (m - S.card) ↦ (a (Sᶜ.orderEmbOfFin (fin_card_compl S) c) : L)))) := by
  rw [iterBracket_bracket w hz fun r ↦ (a r).2.1, map_sum]; simp_rw [LinearMap.map_smul_of_tower]
  conv_lhs => arg 2; ext S; rw [V.proj_bracket_decompose, smul_add]
  simp_rw [smul_add, Finset.sum_add_distrib]; congr 1
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hUmem := sum_orderEmbOfFin S rfl d ▸
      iterBracket_mem bracket hw fun b ↦ (a (S.orderEmbOfFin rfl b)).2.1
    rw [bracket_mem_a_iterBracket V hz ⟨V.proj _, V.proj_homogeneous hUmem, V.proj_mem_a _⟩ _ _,
      map_neg, LinearMap.map_smul_of_tower, smul_neg, smul_smul, ← koszulPermSign_subsetShuffle,
      smul_neg, smul_smul]
    congr 2; rw [mul_comm _ (koszulPermSign _ _), mul_assoc]; congr 1
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨q * ∑ s ∈ S, d s, by ring⟩
  · refine Finset.sum_bij (fun S _ ↦ Sᶜ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using congrArg Compl.compl h)
      (fun S _ ↦ ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩) (fun S _ ↦ ?_)
    let W := iterBracket bracket z fun c : Fin (m - S.card) ↦
      (a (Sᶜ.orderEmbOfFin (fin_card_compl S) c) : L)
    have hWmem := sum_orderEmbOfFin Sᶜ (fin_card_compl S) d ▸
      iterBracket_mem bracket hz fun c ↦ (a (Sᶜ.orderEmbOfFin (fin_card_compl S) c)).2.1
    have hcons := iterBracket_cons_of_mem_a V w ⟨V.proj W, V.proj_homogeneous hWmem, V.proj_mem_a W⟩
      (fun b : Fin S.card ↦ d (S.orderEmbOfFin rfl b))
      (fun b : Fin S.card ↦ a (S.orderEmbOfFin rfl b))
    rw [sum_orderEmbOfFin S rfl] at hcons
    have hbr := (congrArg (fun v : L ↦ ((∑ s ∈ S, d s) * (q + ∑ t ∈ Sᶜ, d t)).negOnePow • v)
      hcons).symm
    simp only [smul_smul, Int.units_mul_self, one_smul] at hbr
    rw [hbr, iterBracket_cons, iterBracket_finset_congr bracket (bracket w (V.proj W))
        (fun r ↦ (a r : L)) (compl_compl S).symm rfl (fin_card_compl Sᶜ), ← iterBracket_cons,
      show W = iterBracket bracket z fun r ↦ (a (Sᶜ.orderEmbOfFin rfl r) : L) from
        iterBracket_finset_congr bracket z (fun r ↦ (a r : L)) rfl (fin_card_compl S) rfl,
      LinearMap.map_smul_of_tower, smul_smul, ← koszulPermSign_subsetShuffle]
    congr 1; set K1 := koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S)
    set K2 := koszulPermSign (d ∘ finCongr (fin_card_add_sub Sᶜ)) (subsetShuffle Sᶜ)
    rw [mul_right_comm _ K1, ← Int.negOnePow_add,
      show (q * ∑ s ∈ S, d s + (∑ s ∈ S, d s) * (q + ∑ t ∈ Sᶜ, d t)).negOnePow =
        ((∑ s ∈ S, d s) * ∑ t ∈ Sᶜ, d t).negOnePow from by
        rw [Int.negOnePow_eq_iff]; exact ⟨q * ∑ s ∈ S, d s, by ring⟩,
      ← koszulPermSign_subsetShuffle_mul_compl d S, mul_comm K1 K2, mul_assoc, Int.units_mul_self,
      mul_one]

end DerivedBracketCombinatorics

section JacobiPerm

variable {R : Type u} [CommRing R]

private def blockPerm {p q : ℕ} (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  ⟨Fin.addCases (fun a ↦ Fin.castAdd q (α a)) (fun b ↦ Fin.natAdd p (β b)),
   Fin.addCases (fun a ↦ Fin.castAdd q (α⁻¹ a)) (fun b ↦ Fin.natAdd p (β⁻¹ b)),
   Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp),
   Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)⟩

private def consPerm {q : ℕ} (β : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) :=
  ⟨Fin.cases 0 (fun b ↦ (β b).succ), Fin.cases 0 (fun b ↦ (β⁻¹ b).succ),
   Fin.cases (by simp) (fun _ ↦ by simp), Fin.cases (by simp) (fun _ ↦ by simp)⟩

private lemma koszulPermSign_blockPerm {p q : ℕ} (e : Fin (p + q) → ℤ)
    (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) :
    koszulPermSign e (blockPerm α β) =
      koszulPermSign (e ∘ Fin.castAdd q) α * koszulPermSign (e ∘ Fin.natAdd p) β := by
  simp only [koszulPermSign_def, Fin.prod_univ_add, Finset.prod_mul_distrib, blockPerm,
    Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right]
  have h0 : ∀ (a : Fin p) (b : Fin q), ¬(Fin.natAdd p (β b) < Fin.castAdd q (α a)) ∧
      ¬(Fin.natAdd p b < Fin.castAdd q a) := fun _ _ ↦
    ⟨by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
  simp only [h0, and_false, false_and, ↓reduceIte, Finset.prod_const_one, mul_one, one_mul]
  exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    simp only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left, Function.comp_apply])

private lemma koszulPermSign_consPerm {q : ℕ} (d₀ : ℤ) (d' : Fin q → ℤ)
    (β : Equiv.Perm (Fin q)) :
    koszulPermSign (Fin.cons (α := fun _ ↦ ℤ) d₀ d') (consPerm β) = koszulPermSign d' β := by
  simp [koszulPermSign_def, Fin.prod_univ_succ, show consPerm β 0 = 0 from rfl,
    show ∀ j : Fin q, consPerm β j.succ = (β j).succ from fun _ ↦ rfl, Fin.succ_lt_succ_iff]

private lemma image_shuffleOfFinset_castAdd {p q : ℕ} (S : Finset (Fin (p + q)))
    (hS : S.card = p) :
    Finset.univ.image (fun a : Fin p ↦ shuffleOfFinset S hS (Fin.castAdd q a)) = S := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, shuffleOfFinset_castAdd_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ Finset.orderEmbOfFin_mem S hS a, fun hy ↦
    ⟨(S.orderIsoOfFin hS).symm ⟨y, hy⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨y, hy⟩)⟩⟩

private lemma perm_eq_shuffle_mul_blockPerm {p q : ℕ} (π : Equiv.Perm (Fin (p + q))) :
    let S := Finset.univ.image fun a : Fin p ↦ π (Fin.castAdd q a)
    have hS : S.card = p := by
      simpa [S] using Finset.card_image_of_injective Finset.univ
        (fun a b h ↦ Fin.castAdd_injective p q (π.injective h))
    ∃ (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)),
      π = shuffleOfFinset S hS * blockPerm α β := by
  intro S hS; have hSc : Sᶜ.card = q := by have h := Finset.card_compl S; simp [hS] at h; omega
  have himL : ∀ a, π (Fin.castAdd q a) ∈ S := fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have himR : ∀ b, π (Fin.natAdd p b) ∈ Sᶜ := fun b ↦ by
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨a, _, hab⟩
    have h1 := congrArg Fin.val (π.injective hab)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1; omega
  refine ⟨Equiv.ofBijective (fun a ↦ (S.orderIsoOfFin hS).symm ⟨π (Fin.castAdd q a), himL a⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ h ↦ Fin.castAdd_injective p q
        (π.injective <| by
          simpa using congrArg (fun x ↦ (S.orderIsoOfFin hS x : Fin (p + q))) h), rfl⟩),
    Equiv.ofBijective (fun b ↦ (Sᶜ.orderIsoOfFin hSc).symm ⟨π (Fin.natAdd p b), himR b⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b₁ b₂ h ↦ Fin.natAdd_injective q p
        (π.injective <| by
          simpa using congrArg (fun x ↦ (Sᶜ.orderIsoOfFin hSc x : Fin (p + q))) h), rfl⟩),
    Equiv.ext (Fin.addCases
      (fun a ↦ by simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm, Equiv.coe_fn_mk,
        Fin.addCases_left, shuffleOfFinset_castAdd_apply]; exact
        (congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨_, himL a⟩)).symm)
      (fun b ↦ by simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm, Equiv.coe_fn_mk,
        Fin.addCases_right, shuffleOfFinset_natAdd_apply _ _ hSc]; exact
        (congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨_, himR b⟩)).symm))⟩

private lemma directSum_of_congr_idx {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] {n : ℕ}
    (d : Fin n → ℤ) (x : ∀ r, M (d r)) {a b : Fin n} (h : a = b) :
    DirectSum.of M (d a) (x a) = DirectSum.of M (d b) (x b) := by subst h; rfl

/-- Permutation invariance of `jacobiSummand op p q` for any homogeneous Koszul-symmetric `op`. -/
theorem jacobiSummand_perm {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, M i) (⨁ i : ℤ, M i))
    (hop_hom : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, M (d r)) (m : ℤ),
      m ≠ (∑ r, d r) + 1 → (op k (fun r ↦ DirectSum.of M (d r) (x r))) m = 0)
    (hop_symm : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, M (d r)) (σ : Equiv.Perm (Fin k)),
      op k (fun r ↦ DirectSum.of M (d (σ r)) (x (σ r))) =
        koszulPermSign d σ • op k (fun r ↦ DirectSum.of M (d r) (x r)))
    (p q : ℕ) (d : Fin (p + q) → ℤ) (x : ∀ r, M (d r)) (τ : Equiv.Perm (Fin (p + q))) :
    jacobiSummand op p q (d ∘ τ) (fun r ↦ x (τ r)) =
      koszulPermSign d τ • jacobiSummand op p q d x := by
  let u : Fin (p + q) → ⨁ i : ℤ, M i := fun r ↦ DirectSum.of M (d r) (x r)
  have hof : ∀ (k : ℕ) (d' : Fin k → ℤ) (x' : ∀ r, M (d' r)),
      op k (fun r ↦ DirectSum.of M (d' r) (x' r)) = DirectSum.of M ((∑ r, d' r) + 1)
          ((op k (fun r ↦ DirectSum.of M (d' r) (x' r))) ((∑ r, d' r) + 1)) := fun k d' x' ↦ by
    ext m; by_cases hm : m = (∑ r, d' r) + 1; · subst hm; simp
    · rw [hop_hom k d' x' m hm, DirectSum.of_eq_of_ne _ _ _ hm]
  have hcard : ∀ π : Equiv.Perm (Fin (p + q)),
      (Finset.univ.image fun a : Fin p ↦ π (Fin.castAdd q a)).card = p := fun π ↦ by
    simpa using Finset.card_image_of_injective Finset.univ
      (fun a b h ↦ Fin.castAdd_injective p q (π.injective h))
  let act : Equiv.Perm (Fin (p + q)) → Equiv.Perm (Fin (p + q)) := fun σ ↦
    shuffleOfFinset (Finset.univ.image fun a : Fin p ↦ (τ * σ) (Fin.castAdd q a)) (hcard (τ * σ))
  have him_act : ∀ σ, Finset.univ.image (fun a : Fin p ↦ act σ (Fin.castAdd q a)) =
      (Finset.univ.image fun a : Fin p ↦ σ (Fin.castAdd q a)).image τ := fun σ ↦ by
    rw [image_shuffleOfFinset_castAdd]; ext y; simp [Finset.mem_image]
  rw [jacobiSummand_def, jacobiSummand_def, Finset.smul_sum]
  refine Finset.sum_bij (fun σ _ ↦ act σ) (fun _ _ ↦ shuffleOfFinset_mem_shuffles _ _)
    (fun σ₁ h₁ σ₂ h₂ h ↦ ?_) (fun σ' hσ' ↦ ?_) (fun σ _ ↦ ?_)
  · rw [shuffle_eq_shuffleOfFinset h₁, shuffle_eq_shuffleOfFinset h₂]; congr 1
    exact Finset.image_injective τ.injective (by
      rw [← him_act σ₁, ← him_act σ₂]
      exact congrArg (fun π ↦ Finset.univ.image fun a : Fin p ↦ π (Fin.castAdd q a)) h)
  · let T := (Finset.univ.image fun a : Fin p ↦ σ' (Fin.castAdd q a)).image τ.symm
    have hT : T.card = p := (Finset.card_image_of_injective _ τ.symm.injective).trans (hcard σ')
    refine ⟨shuffleOfFinset T hT, shuffleOfFinset_mem_shuffles _ _, ?_⟩
    rw [shuffle_eq_shuffleOfFinset hσ']; dsimp only [act]; congr 1
    have heq : (Finset.univ.image fun a : Fin p ↦ (τ * shuffleOfFinset T hT) (Fin.castAdd q a)) =
        (Finset.univ.image fun a : Fin p ↦ shuffleOfFinset T hT (Fin.castAdd q a)).image τ := by
      ext y; simp [Finset.mem_image]
    rw [heq, image_shuffleOfFinset_castAdd T hT, Finset.image_image]; ext z; simp
  · obtain ⟨α, β, hπ⟩ := perm_eq_shuffle_mul_blockPerm (τ * σ); set σ' := act σ
    have hσ'_eq : σ' = shuffleOfFinset
        (Finset.univ.image fun a : Fin p ↦ (τ * σ) (Fin.castAdd q a)) (hcard (τ * σ)) := rfl
    have harg : (fun r ↦ DirectSum.of M ((d ∘ τ) (σ (Fin.castAdd q r)))
          (x (τ (σ (Fin.castAdd q r))))) = fun r ↦
        DirectSum.of M ((d ∘ σ' ∘ Fin.castAdd q) (α r)) (x (σ' (Fin.castAdd q (α r)))) :=
      funext fun r ↦ directSum_of_congr_idx d x (by
        rw [hσ'_eq]; simpa [Equiv.Perm.coe_mul, blockPerm] using congrArg (· (Fin.castAdd q r)) hπ)
    have htail : (fun s : Fin q ↦ DirectSum.of M ((d ∘ τ) (σ (Fin.natAdd p s)))
          (x (τ (σ (Fin.natAdd p s))))) = fun s ↦ u (σ' (Fin.natAdd p (β s))) :=
      funext fun s ↦ directSum_of_congr_idx d x (by
        rw [hσ'_eq]; simpa [Equiv.Perm.coe_mul, blockPerm] using congrArg (· (Fin.natAdd p s)) hπ)
    rw [harg, hop_symm p (d ∘ σ' ∘ Fin.castAdd q) (fun r ↦ x (σ' (Fin.castAdd q r))) α, htail]
    set w₀ := op p fun r ↦ u (σ' (Fin.castAdd q r))
    set tail₀ : Fin q → ⨁ i : ℤ, M i := fun s ↦ u (σ' (Fin.natAdd p s))
    let f0 : Fin (q + 1) → ⨁ i : ℤ, M i := Fin.cons w₀ (fun s ↦ tail₀ (β s))
    have hupd : Fin.cons (koszulPermSign (d ∘ σ' ∘ Fin.castAdd q) α • w₀)
          (fun s ↦ tail₀ (β s)) =
        Function.update f0 0 (((koszulPermSign (d ∘ σ' ∘ Fin.castAdd q) α : ℤ) : R) • w₀) :=
      funext (Fin.cases (by simp [f0, Units.smul_def, Int.cast_smul_eq_zsmul]) fun _ ↦ rfl)
    change koszulPermSign (d ∘ τ) σ • op (q + 1) (Fin.cons
      (koszulPermSign (d ∘ σ' ∘ Fin.castAdd q) α • w₀) (fun s ↦ tail₀ (β s))) = _
    rw [hupd, MultilinearMap.map_update_smul,
      show Function.update f0 0 w₀ = f0 from funext (Fin.cases rfl fun _ ↦ rfl)]
    simp only [RingHom.id_apply, f0, Int.cast_smul_eq_zsmul, ← Units.smul_def]
    let D₀ : ℤ := (∑ r : Fin p, d (σ' (Fin.castAdd q r))) + 1
    let d₁ : Fin (q + 1) → ℤ := Fin.cons D₀ (fun s ↦ d (σ' (Fin.natAdd p s)))
    let x₁ : ∀ r : Fin (q + 1), M (d₁ r) := Fin.cons (w₀ D₀) (fun s ↦ x (σ' (Fin.natAdd p s)))
    rw [show Fin.cons w₀ (fun s ↦ tail₀ (β s)) = fun r ↦ DirectSum.of M (d₁ (consPerm β r))
          (x₁ (consPerm β r)) from funext (Fin.cases (hof p _ _) fun _ ↦ rfl),
      hop_symm (q + 1) d₁ x₁ (consPerm β),
      ← show Fin.cons w₀ tail₀ = fun r ↦ DirectSum.of M (d₁ r) (x₁ r) from
        funext (Fin.cases (hof p _ _) fun _ ↦ rfl),
      koszulPermSign_consPerm D₀ _ β, smul_smul, smul_smul, smul_smul]; congr 1
    set K1 := koszulPermSign (d ∘ σ' ∘ Fin.castAdd q) α
    set K2 := koszulPermSign (d ∘ σ' ∘ Fin.natAdd p) β
    have hmul : koszulPermSign d τ * koszulPermSign (d ∘ τ) σ =
        koszulPermSign d σ' * (K1 * K2) := by
      rw [← koszulPermSign_mul d τ σ, hπ, hσ'_eq, koszulPermSign_mul d _ (blockPerm α β),
        koszulPermSign_blockPerm]; rfl
    calc koszulPermSign (d ∘ τ) σ * K1 * K2
        = koszulPermSign d τ * (koszulPermSign d τ * koszulPermSign (d ∘ τ) σ) * (K1 * K2) := by
          rw [mul_assoc _ K1 K2, ← mul_assoc (koszulPermSign d τ), Int.units_mul_self, one_mul]
      _ = koszulPermSign d τ * koszulPermSign d σ' * ((K1 * K1) * (K2 * K2)) := by
          rw [hmul, mul_assoc (koszulPermSign d τ), mul_assoc (koszulPermSign d σ'),
            mul_mul_mul_comm K1 K2 K1 K2, ← mul_assoc (koszulPermSign d τ)]
      _ = koszulPermSign d τ * koszulPermSign d σ' := by simp

private lemma jacobiSummand_congr {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, M i) (⨁ i : ℤ, M i))
    {p q : ℕ} {d₁ d₂ : Fin (p + q) → ℤ} {x₁ : ∀ r, M (d₁ r)} {x₂ : ∀ r, M (d₂ r)}
    (hd : d₁ = d₂) (hx : ∀ r, DirectSum.of M (d₁ r) (x₁ r) = DirectSum.of M (d₂ r) (x₂ r)) :
    jacobiSummand op p q d₁ x₁ = jacobiSummand op p q d₂ x₂ := by
  simp only [jacobiSummand_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show koszulPermSign d₁ σ = koszulPermSign d₂ σ by rw [hd]]; congr 2; funext r
  cases r using Fin.cases with
  | zero => simp only [Fin.cons_zero]; congr 1; funext a; exact hx (σ (Fin.castAdd q a))
  | succ s => simp only [Fin.cons_succ]; exact hx (σ (Fin.natAdd p s))

private lemma koszulPermSign_permCongr {m n : ℕ} (h : m = n) (d : Fin n → ℤ)
    (τ : Equiv.Perm (Fin n)) :
    koszulPermSign (d ∘ finCongr h) ((finCongr h).trans (τ.trans (finCongr h).symm)) =
      koszulPermSign d τ := by subst h; rfl

/-- Permutation invariance of the full higher Jacobi sum for any homogeneous Koszul-symmetric
`op` family. -/
theorem jacobi_perm {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, M i) (⨁ i : ℤ, M i))
    (hop_hom : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, M (d r)) (m : ℤ),
      m ≠ (∑ r, d r) + 1 → (op k (fun r ↦ DirectSum.of M (d r) (x r))) m = 0)
    (hop_symm : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, M (d r)) (σ : Equiv.Perm (Fin k)),
      op k (fun r ↦ DirectSum.of M (d (σ r)) (x (σ r))) =
        koszulPermSign d σ • op k (fun r ↦ DirectSum.of M (d r) (x r)))
    (n : ℕ) (d : Fin n → ℤ) (x : ∀ r, M (d r)) (τ : Equiv.Perm (Fin n)) :
    (∑ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand op i.1 (n - i.1)
        ((d ∘ τ) ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ x (τ (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)))) =
      koszulPermSign d τ • ∑ i ∈ (Finset.Icc 1 n).attach,
        jacobiSummand op i.1 (n - i.1)
          (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
          (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 + (n - i.1) = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
  let τ' : Equiv.Perm (Fin (i.1 + (n - i.1))) := (finCongr hi).trans (τ.trans (finCongr hi).symm)
  have hτ' : ∀ r, τ (finCongr hi r) = finCongr hi (τ' r) := fun r ↦ by simp [τ']
  rw [jacobiSummand_congr op (d₁ := (d ∘ τ) ∘ finCongr hi) (d₂ := (d ∘ finCongr hi) ∘ τ')
      (x₁ := fun r ↦ x (τ (finCongr hi r))) (x₂ := fun r ↦ x (finCongr hi (τ' r)))
      (funext fun r ↦ congrArg d (hτ' r)) (fun r ↦ directSum_of_congr_idx d x (hτ' r)),
    jacobiSummand_perm op hop_hom hop_symm i.1 (n - i.1) (d ∘ finCongr hi)
      (fun r ↦ x (finCongr hi r)) τ', koszulPermSign_permCongr hi d τ]

/-- Sufficient condition for vanishing of the higher Jacobi sum on an injective homogeneous
embedding. -/
theorem sum_jacobiSummand_ofHomogeneous_eq_zero
    {M : ℤ → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : Type w} [AddCommGroup N] [Module R N]
    (val : ∀ i : ℤ, M i →ₗ[R] N) (hval : ∀ i, Function.Injective (val i))
    (homOp : ∀ (k : ℕ) (d : Fin k → ℤ),
      MultilinearMap (RingHom.id R) (fun r : Fin k ↦ M (d r)) (M ((∑ r, d r) + 1)))
    (hzero : ∀ d, homOp 0 d = 0) {n : ℕ} (d : Fin n → ℤ) (x : ∀ r, M (d r))
    (hsum : (∑ S : Finset (Fin n),
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        val _ (homOp (n - S.card + 1)
          (Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
            fun c : Fin (n - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c))
          (Fin.cons (homOp S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
              (fun b ↦ x (S.orderEmbOfFin rfl b)))
            fun c ↦ x (Sᶜ.orderEmbOfFin (fin_card_compl S) c)))) = 0) :
    (∑ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand (fun k ↦ liftMultilinear fun d' ↦
        (DirectSum.lof R ℤ M ((∑ r, d' r) + 1)).compMultilinearMap (homOp k d'))
        i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r))) = 0 := by
  let u : Fin n → ⨁ i : ℤ, M i := fun r ↦ DirectSum.of M (d r) (x r)
  let op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, M i) (⨁ i : ℤ, M i) :=
    fun k ↦ liftMultilinear fun d' ↦
      (DirectSum.lof R ℤ M ((∑ r, d' r) + 1)).compMultilinearMap (homOp k d')
  have hop : ∀ (k : ℕ) (d' : Fin k → ℤ) (y : ∀ r, M (d' r)),
      op k (fun r ↦ DirectSum.of M (d' r) (y r)) =
        DirectSum.of M ((∑ r, d' r) + 1) (homOp k d' y) := fun k d' y ↦ by
    dsimp [op]; rw [liftMultilinear_of, LinearMap.compMultilinearMap_apply, DirectSum.lof_eq_of]
  let dS : ∀ S : Finset (Fin n), Fin (n - S.card + 1) → ℤ := fun S ↦
    Fin.cons ((∑ b : Fin S.card, d (S.orderEmbOfFin rfl b)) + 1)
      fun c : Fin (n - S.card) ↦ d (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
  let xS : ∀ S : Finset (Fin n), ∀ r : Fin (n - S.card + 1), M (dS S r) := fun S ↦
    Fin.cons (homOp S.card (fun b ↦ d (S.orderEmbOfFin rfl b))
      (fun b ↦ x (S.orderEmbOfFin rfl b))) fun c ↦ x (Sᶜ.orderEmbOfFin (fin_card_compl S) c)
  let X : Finset (Fin n) → ⨁ i : ℤ, M i := fun S ↦
    koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
      DirectSum.of M ((∑ r, dS S r) + 1) (homOp (n - S.card + 1) (dS S) (xS S))
  have hrow : ∀ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand op i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) =
      ∑ S ∈ (Finset.powersetCard i.1 (Finset.univ : Finset (Fin n))).attach, X S.1 := by
    intro i _; let hi : i.1 + (n - i.1) = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
    rw [jacobiSummand_def, sum_shuffles_eq_powersetCard]
    refine Finset.sum_bij (fun T _ ↦ ⟨T.1.map (finCongr hi).toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_map _).trans (Finset.mem_powersetCard.mp T.2).2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext
        (Finset.map_injective (finCongr hi).toEmbedding (congrArg Subtype.val h)))
      (fun S _ ↦ ⟨⟨S.1.map (finCongr hi.symm).toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp S.2).2⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (by ext w; simp)⟩) (fun T _ ↦ ?_)
    have hcore : ∀ (p' : ℕ) (hp' : p' + (n - p') = n) (S₀ : Finset (Fin n)) (hS₀ : p' = S₀.card)
        (T₀ : Finset (Fin (p' + (n - p')))) (hT₀ : T₀.card = p'),
        T₀ = S₀.map (finCongr hp'.symm).toEmbedding →
        koszulPermSign (d ∘ finCongr hp') (shuffleOfFinset T₀ hT₀) • op (n - p' + 1) (Fin.cons
          (op p' fun a ↦ u (finCongr hp' (shuffleOfFinset T₀ hT₀ (Fin.castAdd (n - p') a))))
          (fun b ↦ u (finCongr hp' (shuffleOfFinset T₀ hT₀ (Fin.natAdd p' b))))) = X S₀ := by
      intro p' hp' S₀ hS₀ T₀ hT₀ hEq; subst hS₀ hEq
      rw [show shuffleOfFinset (S₀.map (finCongr hp'.symm).toEmbedding) hT₀ = subsetShuffle S₀
            from rfl,
        show (fun a ↦ u (finCongr hp' (subsetShuffle S₀ (Fin.castAdd (n - S₀.card) a)))) =
          fun a ↦ u (S₀.orderEmbOfFin rfl a) from
            funext fun a ↦ directSum_of_congr_idx d x (finCongr_subsetShuffle_castAdd S₀ a),
        show (fun b ↦ u (finCongr hp' (subsetShuffle S₀ (Fin.natAdd S₀.card b)))) =
          fun b ↦ u (S₀ᶜ.orderEmbOfFin (fin_card_compl S₀) b) from
            funext fun b ↦ directSum_of_congr_idx d x (finCongr_subsetShuffle_natAdd S₀ _ b),
        hop, show Fin.cons (DirectSum.of M _ (homOp S₀.card (fun a ↦ d (S₀.orderEmbOfFin rfl a))
            (fun a ↦ x (S₀.orderEmbOfFin rfl a))))
          (fun b ↦ u (S₀ᶜ.orderEmbOfFin (fin_card_compl S₀) b)) =
          fun r ↦ DirectSum.of M (dS S₀ r) (xS S₀ r) from funext (Fin.cases rfl fun _ ↦ rfl), hop]
    exact hcore i.1 hi (T.1.map (finCongr hi).toEmbedding)
      ((Finset.card_map _).trans (Finset.mem_powersetCard.mp T.2).2).symm T.1
      (Finset.mem_powersetCard.mp T.2).2 (by ext w; simp)
  have hX0 : X ∅ = 0 := by
    have h0 : ∀ (k : ℕ) (hk : k = 0) d' x', homOp k d' x' = 0 := fun k hk _ _ ↦ by
      subst hk; simp [hzero]
    dsimp only [X, xS]; rw [MultilinearMap.map_coord_zero _ (0 : Fin (n - _ + 1))
      (Fin.cons_zero _ _ ▸ h0 _ Finset.card_empty _ _), map_zero, smul_zero]
  have hIco_eq : (∑ i ∈ (Finset.Icc 1 n).attach,
      ∑ S ∈ (Finset.powersetCard i.1 (Finset.univ : Finset (Fin n))).attach, X S.1) =
      ∑ S : Finset (Fin n), X S := by
    simp_rw [Finset.sum_attach (f := X)]
    rw [Finset.sum_attach (Finset.Icc 1 n) (fun i ↦ ∑ S ∈ Finset.powersetCard i Finset.univ, X S)]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
      (t := Finset.range (n + 1)) (g := Finset.card) (fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)))) X
    simp only [show ∀ i, (∑ S ∈ Finset.univ with S.card = i, X S) =
      ∑ S ∈ Finset.powersetCard i Finset.univ, X S from fun i ↦ Finset.sum_congr
      (by ext S; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl] at hfib
    rw [← hfib, Finset.range_eq_Ico, show Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) from by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.powersetCard_zero, Finset.sum_singleton, hX0, zero_add]
  rw [Finset.sum_congr rfl hrow, hIco_eq]
  set z : ⨁ i : ℤ, M i := ∑ S : Finset (Fin n), X S
  have hdeg : ∀ S : Finset (Fin n), (∑ r, dS S r) + 1 = (∑ r, d r) + 2 := fun S ↦ by
    dsimp only [dS]; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 := sum_orderEmbOfFin S rfl d; have h2 := sum_orderEmbOfFin Sᶜ (fin_card_compl S) d
    have h3 := Finset.sum_add_sum_compl S d; omega
  have hz_eq : z = DirectSum.of M ((∑ r, d r) + 2) (z ((∑ r, d r) + 2)) := by
    ext m; by_cases hm : m = (∑ r, d r) + 2; · subst hm; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hm]; dsimp only [z]; rw [DirectSum.sum_apply]
      exact Finset.sum_eq_zero fun S _ ↦ by dsimp only [X]; rw [Units.smul_def,
        DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by rw [hdeg S]; exact hm), smul_zero]
  have hvalz : val ((∑ r, d r) + 2) (z ((∑ r, d r) + 2)) = 0 := by
    have hto := congrArg (DirectSum.toModule R ℤ N val) hz_eq
    rw [← DirectSum.lof_eq_of R ℤ M ((∑ r, d r) + 2), DirectSum.toModule_lof] at hto
    rw [← hto]; dsimp only [z]; rw [map_sum]; refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans hsum
    dsimp only [X]; rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, map_smul,
      Int.cast_smul_eq_zsmul R, ← Units.smul_def, ← DirectSum.lof_eq_of R ℤ M,
      DirectSum.toModule_lof]
  rw [hz_eq, hval ((∑ r, d r) + 2) (hvalz.trans (map_zero _).symm), map_zero]

end JacobiPerm

/-! ### 3. Voronov's higher derived bracket algebras -/

section VoronovLInfinity

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L}
  [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket]

/-- Equivalence between subtype `DirectSum.of` equalities up to a `ℤˣ`-scalar factor. -/
theorem directSum_of_subtype_eq_smul {P : ℤ → Submodule R L} :
    ∀ {i₁ i₂ : ℤ} (_ : i₁ = i₂) (c : ℤˣ) (y₁ : ↥(P i₁)) (y₂ : ↥(P i₂)), (y₁ : L) = c • (y₂ : L) →
      DirectSum.of (fun i ↦ ↥(P i)) i₁ y₁ = c • DirectSum.of (fun i ↦ ↥(P i)) i₂ y₂
  | _, _, rfl, c, y₁, y₂, hy => by
    rw [show y₁ = c • y₂ from Subtype.ext (by simpa [Units.smul_def] using hy),
      Units.smul_def, Units.smul_def, map_zsmul]

/-- Coercion commute between subtype `Function.update` and ambient `L`. -/
theorem submodule_val_update {P : ℤ → Submodule R L} {k : ℕ} [DecidableEq (Fin k)]
    (d : Fin k → ℤ) (x : ∀ r, ↥(P (d r))) (r : Fin k) (z : ↥(P (d r))) :
    (fun s ↦ (Function.update x r z s : L)) = Function.update (fun s ↦ (x s : L)) r (z : L) := by
  ext s; dsimp [Function.update]; split_ifs with h <;> [subst h; skip] <;> rfl

omit [DirectSum.Decomposition ℒ] in
/-- Shifted three-term Jacobi identity for homogeneous elements of degree `d r + 1`. -/
theorem shiftedLieJacobiThree (d : Fin 3 → ℤ) (u : ∀ r : Fin 3, ↥(ℒ (d r + 1))) :
    (d 1 + 1).negOnePow • bracket (bracket (u 0).1 (u 1).1) (u 2).1 +
      (d 1 * d 2 + d 2 + 1).negOnePow • bracket (bracket (u 0).1 (u 2).1) (u 1).1 +
      (d 0 * d 1 + d 0 * d 2 + d 2 + 1).negOnePow •
        bracket (bracket (u 1).1 (u 2).1) (u 0).1 = 0 := by
  have hj := congrArg (fun v : L ↦ (d 1 + 1).negOnePow • v) (hL.jacobi (u 0).2 (u 1).2 (u 2).2)
  have h1 := hL.skew (by simpa only [add_zero] using hL.bracket_mem (u 1).2 (u 2).2) (u 0).2
  have h2 := hL.skew (by simpa only [add_zero] using hL.bracket_mem (u 0).2 (u 2).2) (u 1).2
  simp only [add_zero, h1, h2, smul_add, smul_neg, smul_smul, ← Int.negOnePow_add] at hj
  have hs1 : (d 1 + 1 + (d 1 + 1 + (d 2 + 1)) * (d 0 + 1)).negOnePow =
      (d 0 * d 1 + d 0 * d 2 + d 2 + 1).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨d 1 + d 0 + 1, by ring⟩
  have hs2 : (d 1 + 1 + ((d 0 + 1) * (d 1 + 1) + (d 0 + 1 + (d 2 + 1)) * (d 1 + 1))).negOnePow =
      -((d 1 * d 2 + d 2 + 1).negOnePow) := by
    rw [← neg_one_mul ((d 1 * d 2 + d 2 + 1).negOnePow), ← Int.negOnePow_one, ← Int.negOnePow_add,
      Int.negOnePow_eq_iff]; exact ⟨d 0 * d 1 + d 0 + 2 * d 1 + 1, by ring⟩
  rw [hs1, hs2, Units.neg_smul, neg_neg] at hj; rw [← hj, neg_add_cancel]

/-- Homogeneous $k$-ary multilinear higher derived bracket on `V.a`. -/
def abelianHomOp (V : VoronovQuadruple ℒ bracket) : ∀ (k : ℕ) (d : Fin k → ℤ),
    MultilinearMap (RingHom.id R) (fun r : Fin k ↦ ↥(ℒ (d r) ⊓ V.a)) (↥(ℒ ((∑ r, d r) + 1) ⊓ V.a))
  | 0, _ => 0
  | _ + 1, d =>
    { toFun := fun x ↦ ⟨V.proj (iterBracket bracket V.delta fun r ↦ (x r : L)),
        ⟨V.proj_homogeneous (by
          simpa only [add_comm 1 (∑ r, d r)] using
            iterBracket_mem bracket V.delta_mem_one fun r ↦ (x r).2.1), V.proj_mem_a _⟩⟩
      map_update_add' := fun {_} x r y₁ y₂ ↦ by
        ext; rw [Submodule.coe_add]; dsimp only
        simp_rw [submodule_val_update (P := fun i ↦ ℒ i ⊓ V.a), Submodule.coe_add]
        rw [iterBracket_update_add bracket V.delta _ r, map_add]
      map_update_smul' := fun {_} x r c y ↦ by
        ext; rw [RingHom.id_apply, SetLike.val_smul]; dsimp only
        simp_rw [submodule_val_update (P := fun i ↦ ℒ i ⊓ V.a), SetLike.val_smul]
        rw [iterBracket_update_smul bracket V.delta _ r, map_smul] }

/-- Vanishing of `abelianHomOp V 0 d`. -/
@[simp] theorem abelianHomOp_zero (V : VoronovQuadruple ℒ bracket) (d : Fin 0 → ℤ) :
    abelianHomOp V 0 d = 0 := by rfl

/-- Evaluation of `abelianHomOp V k d x` in ambient `L` for `k ≥ 1`. -/
theorem abelianHomOp_apply (V : VoronovQuadruple ℒ bracket) {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℤ)
    (x : ∀ r, ↥(ℒ (d r) ⊓ V.a)) : ((abelianHomOp V k d x : ↥(ℒ ((∑ r, d r) + 1) ⊓ V.a)) : L) =
      V.proj (iterBracket bracket V.delta fun r ↦ (x r : L)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rfl

/-- Koszul graded permutation symmetry of `abelianHomOp V`. -/
theorem abelianHomOp_symm (V : VoronovQuadruple ℒ bracket) (k : ℕ) (d : Fin k → ℤ)
    (x : ∀ r, ↥(ℒ (d r) ⊓ V.a)) (σ : Equiv.Perm (Fin k)) :
    DirectSum.of (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) ((∑ r, d (σ r)) + 1)
        (abelianHomOp V k (d ∘ σ) fun r ↦ x (σ r)) =
      koszulPermSign d σ •
        DirectSum.of (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1) (abelianHomOp V k d x) := by
  refine directSum_of_subtype_eq_smul (by rw [Equiv.sum_comp σ d]) _ _ _ ?_
  cases k with
  | zero => simp [abelianHomOp_zero]
  | succ k' =>
    simp only [abelianHomOp, MultilinearMap.coe_mk, Units.smul_def]
    rw [iterBracket_symm V V.delta d x σ, LinearMap.map_smul_of_tower, Units.smul_def]

/-- Derived bracket quadratic cancellation for `V.delta` over a ring with `Invertible (2 : R)`. -/
theorem sum_proj_iterBracket_delta_eq_zero (V : VoronovQuadruple ℒ bracket) [Invertible (2 : R)]
    {n : ℕ} (d : Fin n → ℤ) (x : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    ∑ S : Finset (Fin n),
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        V.proj (iterBracket bracket V.delta (Fin.cons
          (V.proj (iterBracket bracket V.delta fun b ↦ (x (S.orderEmbOfFin rfl b) : L)))
          fun c : Fin (n - S.card) ↦ (x (Sᶜ.orderEmbOfFin (fin_card_compl S) c) : L))) = 0 := by
  have hp := proj_iterBracket_bracket V V.delta_mem_one V.delta_mem_one d x
  rw [V.bracket_delta_self, iterBracket_zero_left, map_zero] at hp
  have h2 : (2 : R) • ∑ S : Finset (Fin n),
      koszulPermSign (d ∘ finCongr (fin_card_add_sub S)) (subsetShuffle S) •
        V.proj (iterBracket bracket V.delta (Fin.cons
          (V.proj (iterBracket bracket V.delta fun b ↦ (x (S.orderEmbOfFin rfl b) : L)))
          fun c : Fin (n - S.card) ↦ (x (Sᶜ.orderEmbOfFin (fin_card_compl S) c) : L))) = 0 := by
    rw [Finset.smul_sum, ← hp.symm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [one_mul, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg, ← two_smul R]
    simp_rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]; rw [smul_comm]
  simpa [smul_smul] using congrArg (fun u : L ↦ ⅟(2 : R) • u) h2

/-- Shifted higher Jacobi identity for `abelianHomOp V`. -/
theorem abelianHomOp_jacobi (V : VoronovQuadruple ℒ bracket) [Invertible (2 : R)] :
    ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d : Fin n → ℤ) (x : ∀ r, ↥(ℒ (d r) ⊓ V.a)),
      ∑ i ∈ (Finset.Icc 1 n).attach,
        jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a))
              ((∑ r, d' r) + 1)).compMultilinearMap (abelianHomOp V k d'))
          i.1 (n - i.1) (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
          (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0 := by
  intro n _ d x
  refine sum_jacobiSummand_ofHomogeneous_eq_zero (M := fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) (N := L)
    (fun i ↦ (ℒ i ⊓ V.a).subtype) (fun _ ↦ Subtype.val_injective)
    (abelianHomOp V) (abelianHomOp_zero V) d x ?_
  refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans (sum_proj_iterBracket_delta_eq_zero V d x)
  rw [Submodule.coe_subtype]; congr 1; by_cases hS : S.card = 0
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have h0_gen : ∀ (k : ℕ) (hk : k = 0) d' x', abelianHomOp V k d' x' = 0 := fun k hk _ _ ↦ by
      subst hk; rfl
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (n - _ + 1)) (h0_gen _ Finset.card_empty _ _),
      ZeroMemClass.coe_zero, show (iterBracket bracket V.delta fun b :
          Fin (∅ : Finset (Fin n)).card ↦ (x ((∅ : Finset (Fin n)).orderEmbOfFin rfl b) : L)) =
        V.delta from rfl, V.proj_delta, iterBracket_cons, map_zero, iterBracket_zero_left, map_zero]
  · rw [abelianHomOp_apply V (Nat.succ_le_succ (Nat.zero_le _))]; congr 2
    funext r; cases r using Fin.cases with
    | zero => exact abelianHomOp_apply V (Nat.pos_of_ne_zero hS) _ _
    | succ c => rfl

/-- **Voronov's first derived bracket theorem** (`(i)`): over any `[CommRing R]` with `2`
invertible, `V : VoronovQuadruple ℒ bracket` induces an `L∞[1]`-algebra structure on `a` with
`l_0 = 0` and `l_k(a_1, ..., a_k) = P[⋯[[Δ, a_1], a_2], ..., a_k]` for `k ≥ 1`. -/
def abelianLInfinity (V : VoronovQuadruple ℒ bracket) [Invertible (2 : R)] :
    LInfinity.Algebra R (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) :=
  Algebra.ofHomogeneous (abelianHomOp V) (abelianHomOp_zero V) (abelianHomOp_symm V)
    (abelianHomOp_jacobi V)

@[simp] theorem abelianLInfinity_op_zero (V : VoronovQuadruple ℒ bracket) [Invertible (2 : R)]
    (z : Fin 0 → ⨁ i : ℤ, ↥(ℒ i ⊓ V.a)) : (abelianLInfinity V).op 0 z = 0 := by
  rw [(abelianLInfinity V).op_zero]; rfl

theorem abelianLInfinity_op_of (V : VoronovQuadruple ℒ bracket) [Invertible (2 : R)] {k : ℕ}
    (hk : 1 ≤ k) (d : Fin k → ℤ) (a : ∀ r, ↥(ℒ (d r) ⊓ V.a)) :
    (abelianLInfinity V).op k (fun r ↦ DirectSum.of (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) (d r) (a r)) =
      DirectSum.of (fun i : ℤ ↦ ↥(ℒ i ⊓ V.a)) ((∑ r, d r) + 1)
        ⟨V.proj (iterBracket bracket V.delta fun r ↦ (a r : L)),
          V.proj_homogeneous (by
            simpa only [add_comm 1 (∑ r, d r)] using
              iterBracket_mem bracket V.delta_mem_one fun r ↦ (a r).2.1), V.proj_mem_a _⟩ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [abelianLInfinity, Algebra.ofHomogeneous_op_of]; dsimp only [abelianHomOp]; rfl

end VoronovLInfinity

/-! ### 4. Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

private def triGrading (R : Type u) [CommRing R] (M₀ M₁ M₂ : Type v) [AddCommGroup M₀]
    [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    ℤ → Submodule R (M₀ × M₁ × M₂)
  | 0 => LinearMap.ker (LinearMap.snd R M₀ (M₁ × M₂))
  | 1 => LinearMap.ker (LinearMap.prodMap (LinearMap.id : M₀ →ₗ[R] M₀) (LinearMap.snd R M₁ M₂))
  | 2 => LinearMap.ker (LinearMap.prodMap (LinearMap.id : M₀ →ₗ[R] M₀) (LinearMap.fst R M₁ M₂))
  | _ => ⊥

@[instance_reducible]
private def triGrading_decomp (R : Type u) [CommRing R] (M₀ M₁ M₂ : Type v) [AddCommGroup M₀]
    [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    DirectSum.Decomposition (triGrading R M₀ M₁ M₂) :=
  let ℒ := triGrading R M₀ M₁ M₂
  let p₀ : M₀ × M₁ × M₂ →ₗ[R] ↥(ℒ 0) :=
    { toFun := fun x ↦ ⟨(x.1, 0, 0), rfl⟩
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let p₁ : M₀ × M₁ × M₂ →ₗ[R] ↥(ℒ 1) :=
    { toFun := fun x ↦ ⟨(0, x.2.1, 0), rfl⟩
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let p₂ : M₀ × M₁ × M₂ →ₗ[R] ↥(ℒ 2) :=
    { toFun := fun x ↦ ⟨(0, 0, x.2.2), rfl⟩
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let dec : M₀ × M₁ × M₂ →ₗ[R] ⨁ i : ℤ, ↥(ℒ i) :=
    (DirectSum.lof R ℤ _ 0).comp p₀ + (DirectSum.lof R ℤ _ 1).comp p₁ +
      (DirectSum.lof R ℤ _ 2).comp p₂
  DirectSum.Decomposition.ofLinearMap ℒ dec
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, dec, map_add,
        DirectSum.coeLinearMap_lof, p₀, p₁, p₂, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> simp)
    (DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
      have hz (j : ℤ) (a : ↥(ℒ j)) (ha : (a : M₀ × M₁ × M₂) = 0) :
          DirectSum.lof R ℤ (fun k ↦ ↥(ℒ k)) j a = 0 := by rw [show a = 0 from Subtype.ext ha]; simp
      simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof, dec,
        p₀, p₁, p₂, LinearMap.coe_mk, AddHom.coe_mk]
      rcases i with ⟨_ | _ | _ | k⟩ | k
      · have hy' : y.2 = 0 := hy
        rw [hz 1 _ (by ext <;> simp [hy']), hz 2 _ (by ext <;> simp [hy']), add_zero, add_zero]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy']))
      · have hy' : y.1 = 0 ∧ y.2.2 = 0 := Prod.ext_iff.mp hy
        rw [hz 0 _ (by simp [hy'.1]), hz 2 _ (by simp [hy'.2]), zero_add, add_zero]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy'.1, hy'.2]))
      · have hy' : y.1 = 0 ∧ y.2.1 = 0 := Prod.ext_iff.mp hy
        rw [hz 0 _ (by simp [hy'.1]), hz 1 _ (by simp [hy'.2]), add_zero, zero_add]
        exact congrArg _ (Subtype.ext (by ext <;> simp [hy'.1, hy'.2]))
      all_goals obtain rfl : y = 0 := hy; rw [hz 0 _ rfl, hz 1 _ rfl, hz 2 _ rfl, hz _ _ rfl]; simp)

section TriGradingHelpers

variable {R : Type u} [CommRing R] {M₀ M₁ M₂ : Type v} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

private lemma mem_triGrading_one {x : M₀ × M₁ × M₂} (h0 : x.1 = 0) (h2 : x.2.2 = 0) :
    x ∈ triGrading R M₀ M₁ M₂ 1 :=
  LinearMap.mem_ker.mpr (by rw [LinearMap.prodMap_apply]; exact Prod.ext h0 h2)

private lemma triGrading_fst_eq_zero {x : M₀ × M₁ × M₂} {p : ℤ} (hp : p ≠ 0)
    (hx : x ∈ triGrading R M₀ M₁ M₂ p) : x.1 = 0 := by
  rcases p with ⟨_ | _ | _ | k⟩ | k <;>
    [exact absurd rfl hp; exact (Prod.ext_iff.mp hx).1; exact (Prod.ext_iff.mp hx).1;
      exact congrArg Prod.fst hx; exact congrArg Prod.fst hx]

private lemma triGrading_snd_fst_eq_zero {x : M₀ × M₁ × M₂} {p : ℤ} (hp : p ≠ 1)
    (hx : x ∈ triGrading R M₀ M₁ M₂ p) : x.2.1 = 0 := by
  rcases p with ⟨_ | _ | _ | k⟩ | k <;>
    [exact (Prod.ext_iff.mp hx).1; exact absurd rfl hp; exact (Prod.ext_iff.mp hx).2;
      exact congrArg (fun u ↦ u.2.1) hx; exact congrArg (fun u ↦ u.2.1) hx]

end TriGradingHelpers

private def ex1Bracket (R : Type u) [CommRing R] :
    (R × (R × R × R) × R) →ₗ[R] (R × (R × R × R) × R) →ₗ[R] (R × (R × R × R) × R) :=
  LinearMap.mk₂ R (fun x y ↦
      (0, (x.2.1.2.1 * y.1 - x.1 * y.2.1.2.1, 0, x.2.1.1 * y.1 - x.1 * y.2.1.1), 0))
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

private lemma ex1GradedLie (R : Type u) [CommRing R] :
    TauCeti.IsGradedLieAlgebra (triGrading R R (R × R × R) R) 0 (ex1Bracket R) where
  bracket_mem := fun {p q x y} hx hy ↦ by
    rw [add_zero]
    by_cases h01 : p = 0 ∧ q = 1
    · rw [h01.1, h01.2]; exact mem_triGrading_one rfl rfl
    · by_cases h10 : p = 1 ∧ q = 0
      · rw [h10.1, h10.2]; exact mem_triGrading_one rfl rfl
      · suffices ex1Bracket R x y = 0 by rw [this]; exact zero_mem _
        rcases not_and_or.mp h01 with hp0 | hq1 <;> rcases not_and_or.mp h10 with hp1 | hq0
        · ext <;> simp [ex1Bracket, triGrading_fst_eq_zero hp0 hx,
            triGrading_snd_fst_eq_zero hp1 hx]
        · ext <;> simp [ex1Bracket, triGrading_fst_eq_zero hp0 hx, triGrading_fst_eq_zero hq0 hy]
        · ext <;> simp [ex1Bracket, triGrading_snd_fst_eq_zero hq1 hy,
            triGrading_snd_fst_eq_zero hp1 hx]
        · ext <;> simp [ex1Bracket, triGrading_snd_fst_eq_zero hq1 hy,
            triGrading_fst_eq_zero hq0 hy]
  skew := fun {p q x y} hx hy ↦ by
    simp only [add_zero]; by_cases hpq : p = 0 ∨ q = 0
    · rw [show p * q = 0 from by rcases hpq with rfl | rfl <;> simp, Int.negOnePow_zero, one_smul]
      ext <;> simp [ex1Bracket] <;> ring
    · obtain ⟨hp, hq⟩ := not_or.mp hpq
      ext <;> simp [ex1Bracket, triGrading_fst_eq_zero hp hx, triGrading_fst_eq_zero hq hy]
  jacobi := fun {p q r x y z} hx hy _ ↦ by
    simp only [add_zero]; by_cases hpq : p = 0 ∨ q = 0
    · rw [show p * q = 0 from by rcases hpq with rfl | rfl <;> simp, Int.negOnePow_zero, one_smul]
      ext <;> simp [ex1Bracket]; ring
    · obtain ⟨hp, hq⟩ := not_or.mp hpq
      ext <;> simp [ex1Bracket, triGrading_fst_eq_zero hp hx, triGrading_fst_eq_zero hq hy]

/-- Over any commutative ring `R` with `2` invertible and `Nontrivial R`, there exists a graded
Lie algebra `(L, ℒ, bracket)` with `VoronovQuadruple ℒ bracket` whose induced `abelianLInfinity`
algebra has a nontrivial quadratic higher derived bracket `l₂(v, v) ≠ 0` (even though `l₁(v) = 0`).
-/
theorem exists_nontrivial_voronov_abelianLInfinity (R : Type u) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L)
      (ℒ : ℤ → Submodule R L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[R] L →ₗ[R] L) (_ : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
      (V : VoronovQuadruple ℒ bracket) (v : ↥(ℒ 0 ⊓ V.a)),
      (abelianLInfinity V).op 1 ![DirectSum.of _ 0 v] = 0 ∧
        (abelianLInfinity V).op 2 ![DirectSum.of _ 0 v, DirectSum.of _ 0 v] ≠ 0 := by
  let ℒ := triGrading R R (R × R × R) R
  have hDec : DirectSum.Decomposition ℒ := triGrading_decomp R R (R × R × R) R
  have hLie : TauCeti.IsGradedLieAlgebra ℒ 0 (ex1Bracket R) := ex1GradedLie R
  let proj : (R × (R × R × R) × R) →ₗ[R] (R × (R × R × R) × R) :=
    { toFun := fun x ↦ (x.1, (0, 0, x.2.1.2.2), 0)
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let V : VoronovQuadruple ℒ (ex1Bracket R) :=
    { a := LinearMap.range proj
      a_abelian := fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by subst hx hy; ext <;> simp [ex1Bracket, proj]
      proj := proj
      proj_homogeneous := fun {p x} hx ↦ by
        rcases p with ⟨_ | _ | _ | k⟩ | k
        · have hx' : x.2 = 0 := hx
          exact show (proj x).2 = 0 by ext <;> simp [proj, congrArg (fun u ↦ u.1.2.2) hx']
        · exact Prod.ext (Prod.ext_iff.mp hx).1 rfl
        · have h1' : x.1 = 0 := (Prod.ext_iff.mp hx).1
          have h22 : x.2.1.2.2 = 0 := congrArg (fun u ↦ u.2.2) (Prod.ext_iff.mp hx).2
          exact Prod.ext h1' (by ext <;> simp [proj, h22])
        all_goals obtain rfl : x = 0 := hx; rw [map_zero]; exact zero_mem _
      proj_idempotent := fun _ ↦ by ext <;> simp [proj]
      range_proj := rfl
      ker_proj_bracket_mem := fun {x y} hx hy ↦ by
        rw [LinearMap.mem_ker] at hx hy ⊢
        have hx1 : x.1 = 0 := congrArg Prod.fst hx; have hy1 : y.1 = 0 := congrArg Prod.fst hy
        ext <;> simp [proj, ex1Bracket, hx1, hy1]
      delta := (0, (0, 1, 0), 0), delta_mem_one := rfl
      delta_mem_ker := by rw [LinearMap.mem_ker]; ext <;> simp [proj]
      bracket_delta_self := by ext <;> simp [ex1Bracket] }
  let v : ↥(ℒ 0 ⊓ V.a) := ⟨(1, (0, 0, 0), 0), ⟨rfl, ⟨(1, (0, 0, 0), 0), rfl⟩⟩⟩
  refine ⟨_, inferInstance, inferInstance, ℒ, hDec, ex1Bracket R, hLie, V, v, ?_, ?_⟩
  · rw [show ![DirectSum.of (fun i ↦ ↥(ℒ i ⊓ V.a)) 0 v] = fun _ : Fin 1 ↦ DirectSum.of _ 0 v
      from funext fun r ↦ by fin_cases r; rfl,
      abelianLInfinity_op_of V (le_refl 1) (fun _ ↦ 0) (fun _ ↦ v),
      ← map_zero (DirectSum.of (fun i ↦ ↥(ℒ i ⊓ V.a)) ((∑ _ : Fin 1, (0 : ℤ)) + 1))]
    congr 1; ext <;> simp [iterBracket_succ, iterBracket_zero, V, v, ex1Bracket, proj]
  · rw [show ![DirectSum.of (fun i ↦ ↥(ℒ i ⊓ V.a)) 0 v, DirectSum.of _ 0 v] =
      fun _ : Fin 2 ↦ DirectSum.of _ 0 v from funext fun r ↦ by fin_cases r <;> rfl,
      abelianLInfinity_op_of V (by omega : 1 ≤ 2) (fun _ ↦ 0) (fun _ ↦ v)]
    intro hzero
    have heval := congrArg (fun z : ⨁ i : ℤ, ↥(ℒ i ⊓ V.a) ↦
      ((z 1 : ↥(ℒ 1 ⊓ V.a)) : R × (R × R × R) × R).2.1.2.2) hzero
    have hm : iterBracket (ex1Bracket R) V.delta (fun _ : Fin 2 ↦ (v : R × (R × R × R) × R)) ∈
        ℒ 1 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_zero, add_zero] using
        iterBracket_mem (ex1Bracket R) V.delta_mem_one fun _ : Fin 2 ↦ v.2.1
    have hs := directSum_of_subtype_eq_smul (P := fun i ↦ ℒ i ⊓ V.a) (i₂ := 1) (by simp) 1
      ⟨V.proj (iterBracket (ex1Bracket R) V.delta fun _ : Fin 2 ↦ (v : R × (R × R × R) × R)),
        ⟨(by simp : ((∑ _ : Fin 2, (0 : ℤ)) + 1) = 1) ▸ V.proj_homogeneous hm, V.proj_mem_a _⟩⟩
      ⟨(0, (0, 0, 1), 0), ⟨rfl, ⟨(0, (0, 0, 1), 0), rfl⟩⟩⟩
      (by simp [iterBracket_succ, iterBracket_zero, Fin.tail, V, v, ex1Bracket, proj])
    simp only [one_smul] at hs
    rw [hs, DirectSum.of_eq_same, DirectSum.zero_apply, ZeroMemClass.coe_zero] at heval
    simp only [Prod.fst_zero, Prod.snd_zero] at heval; exact one_ne_zero heval

/-- Negative separation witness for `IsGradedLieSubalgebra`: in `Matrix (Fin 2) (Fin 2) R` with
trivial grading and commutator bracket, the off-diagonal subspace is homogeneous yet fails
bracket closure over any nontrivial commutative ring `R`. -/
theorem exists_not_isGradedLieSubalgebra (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L)
      (ℒ : ℤ → Submodule R L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[R] L →ₗ[R] L) (_ : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
      (S : Submodule R L),
      DirectSum.SetLike.IsHomogeneous ℒ S ∧ ¬ IsGradedLieSubalgebra ℒ bracket S := by
  let ℒ := TauCeti.trivialGrading R (Matrix (Fin 2) (Fin 2) R)
  let bracket := TauCeti.gradedCommutator ℒ
  let offDiag : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
    { carrier := {M | M 0 0 = 0 ∧ M 1 1 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun c _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
  refine ⟨Matrix (Fin 2) (Fin 2) R, inferInstance, inferInstance, ℒ, inferInstance, bracket,
    (TauCeti.witness_isDGLieAlgebra_matrix R).2.1.toIsGradedLieAlgebra, offDiag,
    fun i M hM ↦ ?_, fun hsub ↦ ?_⟩
  · change ((DirectSum.decompose ℒ M i : ↥(ℒ i)) : Matrix (Fin 2) (Fin 2) R) ∈ offDiag
    rw [TauCeti.proj_trivialGrading (R := R) (A := Matrix (Fin 2) (Fin 2) R) i M]
    split_ifs <;> [exact hM; exact offDiag.zero_mem]
  · let e01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
    let e10 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
    have h00 := (hsub.bracket_mem (show e01 ∈ offDiag from ⟨by simp [e01], by simp [e01]⟩)
      (show e10 ∈ offDiag from ⟨by simp [e10], by simp [e10]⟩)).1
    dsimp only [bracket, ℒ] at h00; rw [TauCeti.gradedCommutator_trivialGrading] at h00
    simp [e01, e10, Matrix.mul_apply] at h00

private def ex2Bracket : (ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) →ₗ[ZMod 2]
    (ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦
      (0, (0, x.2.1.1 * y.1 + x.1 * y.2.1.1), x.2.1.1 * y.2.1.2 + x.2.1.2 * y.2.1.1))
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

private lemma zmod2_units_smul (c : ℤˣ) (u : ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) : c • u = u := by
  rcases Int.units_eq_one_or c with rfl | rfl; · exact one_smul _ _
  rw [Units.neg_smul, one_smul]; ext <;> exact CharTwo.neg_eq _

private lemma ex2GradedLie :
    TauCeti.IsGradedLieAlgebra (triGrading (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2)) 0
      ex2Bracket where
  bracket_mem := fun {p q x y} hx hy ↦ by
    rw [add_zero]; by_cases hp1 : p = 1 <;> by_cases hq1 : q = 1
    · rw [hp1, hq1]; exact LinearMap.mem_ker.mpr (Prod.ext rfl (Prod.ext rfl (by
        simp [ex2Bracket, triGrading_fst_eq_zero (by omega : p ≠ 0) hx,
          triGrading_fst_eq_zero (by omega : q ≠ 0) hy])))
    · by_cases hq0 : q = 0
      · rw [hp1, hq0]
        exact mem_triGrading_one rfl (by simp [ex2Bracket, triGrading_snd_fst_eq_zero hq1 hy])
      · suffices ex2Bracket x y = 0 by rw [this]; exact zero_mem _
        ext <;> simp [ex2Bracket, triGrading_fst_eq_zero hq0 hy, triGrading_snd_fst_eq_zero hq1 hy]
    · by_cases hp0 : p = 0
      · rw [hp0, hq1]
        exact mem_triGrading_one rfl (by simp [ex2Bracket, triGrading_snd_fst_eq_zero hp1 hx])
      · suffices ex2Bracket x y = 0 by rw [this]; exact zero_mem _
        ext <;> simp [ex2Bracket, triGrading_fst_eq_zero hp0 hx, triGrading_snd_fst_eq_zero hp1 hx]
    · suffices ex2Bracket x y = 0 by rw [this]; exact zero_mem _
      ext <;> simp [ex2Bracket, triGrading_snd_fst_eq_zero hp1 hx,
        triGrading_snd_fst_eq_zero hq1 hy]
  skew := fun {p q x y} _ _ ↦ by
    rw [add_zero, zmod2_units_smul]; ext <;> simp [ex2Bracket, CharTwo.neg_eq, mul_comm, add_comm]
  jacobi := fun {p q r x y z} _ _ _ ↦ by
    simp only [add_zero, zmod2_units_smul]
    ext <;> simp [ex2Bracket]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]

/-- Characteristic-`2` necessity witness: over `ZMod 2`, `VoronovQuadruple` data can satisfy
`[Δ, Δ] = 0` while `P[Δ, P[Δ, x]] ≠ 0`, so `abelianLInfinity` requires `2` to be invertible. -/
theorem exists_charTwo_bracket_delta_bracket_delta_ne_zero :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module (ZMod 2) L)
      (ℒ : ℤ → Submodule (ZMod 2) L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[ZMod 2] L →ₗ[ZMod 2] L) (_ : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
      (V : VoronovQuadruple ℒ bracket) (x : ↥(ℒ 0 ⊓ V.a)),
      V.proj (bracket V.delta (V.proj (bracket V.delta (x : L)))) ≠ 0 := by
  let ℒ := triGrading (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2)
  have hDec : DirectSum.Decomposition ℒ := triGrading_decomp _ _ _ _
  have hLie : TauCeti.IsGradedLieAlgebra ℒ 0 ex2Bracket := ex2GradedLie
  let proj : (ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) →ₗ[ZMod 2]
      (ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2) :=
    { toFun := fun x ↦ (x.1, (0, x.2.1.2), x.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  let V : VoronovQuadruple ℒ ex2Bracket :=
    { a := LinearMap.range proj
      a_abelian := fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by subst hx hy; ext <;> simp [ex2Bracket, proj]
      proj := proj
      proj_homogeneous := fun {p x} hx ↦ by
        rcases p with ⟨_ | _ | _ | k⟩ | k
        · have hx' : x.2 = 0 := hx
          exact show (proj x).2 = 0 by
            ext <;> simp [proj, congrArg (fun u ↦ u.1.2) hx', congrArg Prod.snd hx']
        · exact hx
        · have h1' : x.1 = 0 := (Prod.ext_iff.mp hx).1
          have h2' : x.2.1.2 = 0 := congrArg Prod.snd (Prod.ext_iff.mp hx).2
          exact LinearMap.mem_ker.mpr (by simp [proj, h1', h2'])
        all_goals obtain rfl : x = 0 := hx; rw [map_zero]; exact zero_mem _
      proj_idempotent := fun _ ↦ by ext <;> simp [proj]
      range_proj := rfl
      ker_proj_bracket_mem := fun {x y} hx hy ↦ by
        rw [LinearMap.mem_ker] at hx hy ⊢
        have hx1 : x.1 = 0 := congrArg Prod.fst hx
        have hx3 : x.2.1.2 = 0 := congrArg (fun u ↦ u.2.1.2) hx
        have hy1 : y.1 = 0 := congrArg Prod.fst hy
        have hy3 : y.2.1.2 = 0 := congrArg (fun u ↦ u.2.1.2) hy
        ext <;> simp [proj, ex2Bracket, hx1, hx3, hy1, hy3]
      delta := (0, (1, 0), 0), delta_mem_one := rfl
      delta_mem_ker := by rw [LinearMap.mem_ker]; ext <;> simp [proj]
      bracket_delta_self := by ext <;> simp [ex2Bracket] }
  let x : ↥(ℒ 0 ⊓ V.a) := ⟨(1, (0, 0), 0), ⟨rfl, ⟨(1, (0, 0), 0), rfl⟩⟩⟩
  refine ⟨_, inferInstance, inferInstance, ℒ, hDec, ex2Bracket, hLie, V, x, fun h0 ↦ ?_⟩
  have h4 := congrArg (fun u ↦ u.2.2) h0; simp [V, x, ex2Bracket, proj] at h4

end SeparationWitnesses

end LInfinity
