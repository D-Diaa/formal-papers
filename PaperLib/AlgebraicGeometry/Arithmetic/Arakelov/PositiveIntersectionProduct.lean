module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# Positive Arithmetic Intersection Products and Chen's Differentiability Theorem

This module develops an abstract, universe-polymorphic theory of positive arithmetic intersection
products $\langle \overline{L}_1 \cdots \overline{L}_k \rangle \cdot \overline{M}_{k+1} \cdots
\overline{M}_d$ and the arithmetic volume function $\widehat{\mathrm{vol}}$, culminating in
Huayi Chen's first-variation differentiability theorem
$$\left.\frac{d}{dt}\right|_{t=0} \widehat{\mathrm{vol}}(\overline{L} + t\overline{M})
  = d \, \langle \overline{L}^{d-1} \rangle \cdot \overline{M}$$
under standard Lean axioms.

## Main Definitions & Theorems

- `ArithIntersectionCone`: symmetric $d$-multilinear intersection form ($d \ge 1$) with nef and
  pseudo-effective cones, monotonicity, birational directedness, and nef generation.
- `ArithIntersectionCone.posInter`, `arakelovVol`, `posDegNef`, `posDeg`, `posDegLinearMap`,
  and `HasYuanSiu` (the Yuan--Siu bigness inequality).
- Single-minorant formulas (`posSelfInter_eq_sSup_single`, `arakelovVol_eq_sSup`,
  `posDegNef_eq_sSup`), agreement on nef classes, permutation symmetry, monotonicity, homogeneity,
  superadditivity, line and normed-interior continuity (`continuousAt_arakelovVol_line`,
  `continuousAt_arakelovVol`), and Chen's differentiability theorem (`hasDerivAt_arakelovVol`).
- Concrete models: blown-up arithmetic surface (`blownUpSurfaceCone`), projective spaces
  (`projectiveSpaceCone`, `arithPointCone`), and sharpness witnesses (`euclideanCone`).
-/

public section

open Filter Topology

namespace PaperLib.AlgebraicGeometry.Arakelov

/-- An abstract arithmetic intersection cone system of dimension `d ≥ 1` on a real vector space `E`,
modeling the symmetric multilinear arithmetic intersection pairing together with the nef and
pseudo-effective cones across birational models. -/
structure ArithIntersectionCone (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The arithmetic dimension is at least `1`. -/
  hd : 1 ≤ d
  /-- The `d`-multilinear arithmetic intersection form. -/
  inter : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ E) ℝ
  /-- Symmetry of the intersection form under permutations of the `d` slots. -/
  inter_symm : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → E), inter (x ∘ σ) = inter x
  /-- The pointed cone of nef classes. -/
  nefCone : PointedCone ℝ E
  /-- The pointed cone of (pseudo-)effective classes. -/
  effCone : PointedCone ℝ E
  /-- Every nef class is pseudo-effective. -/
  nef_le_eff : nefCone ≤ effCone
  /-- Nonnegativity of the intersection form on nef tuples. -/
  inter_nef_nonneg : ∀ x : Fin d → E, (∀ i, x i ∈ nefCone) → 0 ≤ inter x
  /-- Slotwise monotonicity along effective differences when the other `d - 1` slots are nef. -/
  inter_mono_slot : ∀ (x : Fin d → E) (i : Fin d) (y : E),
    (∀ j, j ≠ i → x j ∈ nefCone) → y - x i ∈ effCone → inter x ≤ inter (Function.update x i y)
  /-- Directedness of nef minorants below any class `L`. -/
  nef_directed : ∀ {L A₁ A₂ : E},
    A₁ ∈ nefCone → A₂ ∈ nefCone → L - A₁ ∈ effCone → L - A₂ ∈ effCone →
    ∃ A₃ ∈ nefCone, A₃ - A₁ ∈ effCone ∧ A₃ - A₂ ∈ effCone ∧ L - A₃ ∈ effCone
  /-- Every class is a difference of two nef classes. -/
  exists_nef_sub : ∀ L : E, ∃ M₁ ∈ nefCone, ∃ M₂ ∈ nefCone, L = M₁ - M₂
/-- Concatenation of a `k`-tuple `A` and a `(d - k)`-tuple `M` into a `d`-tuple. -/
def joinTuple {d k : ℕ} {E : Type*} (hk : k ≤ d) (A : Fin k → E) (M : Fin (d - k) → E) :
    Fin d → E := fun i ↦ if h : i.1 < k then A ⟨i.1, h⟩ else M ⟨i.1 - k, by omega⟩
@[simp] theorem joinTuple_apply {d k : ℕ} {E : Type*} (hk : k ≤ d) (A : Fin k → E)
    (M : Fin (d - k) → E) (i : Fin d) :
    joinTuple hk A M i = if h : i.1 < k then A ⟨i.1, h⟩ else M ⟨i.1 - k, by omega⟩ := by
  unfold joinTuple; rfl
private lemma prefix_update_eq {n m : ℕ} {α : Type*} (hm : m < n) (x y : Fin n → α) :
    (fun i : Fin n ↦ if i.1 < m + 1 then y i else x i) =
      Function.update (fun i : Fin n ↦ if i.1 < m then y i else x i) ⟨m, hm⟩ (y ⟨m, hm⟩) := by
  ext i; by_cases hi : i = ⟨m, hm⟩
  · subst hi; simp
  · have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
    rw [Function.update_of_ne hi]; simp [show i.1 < m + 1 ↔ i.1 < m by omega]
private lemma prefix_update_base {n m : ℕ} {α : Type*} (hm : m < n) (x y : Fin n → α) :
    Function.update (fun i : Fin n ↦ if i.1 < m then y i else x i) ⟨m, hm⟩ (x ⟨m, hm⟩) =
      fun i : Fin n ↦ if i.1 < m then y i else x i := by
  ext i; by_cases hi : i = ⟨m, hm⟩
  · subst hi; simp
  · rw [Function.update_of_ne hi]
private lemma sSup_add_le_of_forall {S₁ S₂ : Set ℝ} {c : ℝ}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a + b ≤ c) :
    sSup S₁ + sSup S₂ ≤ c := by
  rw [← le_sub_iff_add_le]; refine csSup_le h₁ fun a ha ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine csSup_le h₂ fun b hb ↦ ?_; rw [le_sub_iff_add_le, add_comm]; exact h a ha b hb

namespace ArithIntersectionCone
section CoreDefs
variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

/-- Effective partial preorder `A ≤_eff L`, meaning `L - A ∈ S.effCone`. -/
def EffLe (A L : E) : Prop := L - A ∈ S.effCone
/-- `L` admits at least one nef minorant in `S`. -/
def HasNefMinorant (L : E) : Prop := ∃ A ∈ S.nefCone, S.EffLe A L
/-- `L` is big: it admits a nef minorant and absorbs every nef class up to positive scaling. -/
def IsBig (L : E) : Prop :=
  S.HasNefMinorant L ∧ ∀ M ∈ S.nefCone, ∃ c : ℝ, 0 < c ∧ S.EffLe M (c • L)
/-- The top self-intersection `A^d = S.inter (A, ..., A)`. -/
def selfInter (A : E) : ℝ := S.inter (fun _ ↦ A)
/-- The mixed intersection `A^{d-1} · B`. -/
def mixedPair (A B : E) : ℝ := S.inter (Function.update (fun _ ↦ A) ⟨0, S.hd⟩ B)
/-- The positive intersection product `⟨L₁ ⋯ L_k⟩ · M_{k+1} ⋯ M_d`. -/
noncomputable def posInter {k : ℕ} (hk : k ≤ d) (L : Fin k → E) (M : Fin (d - k) → E) : ℝ :=
  sSup { r : ℝ | ∃ A : Fin k → E,
    (∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) (L i)) ∧ r = S.inter (joinTuple hk A M) }
/-- The diagonal positive intersection product `⟨L^k⟩ · M_{k+1} ⋯ M_d`. -/
noncomputable def posSelfInter {k : ℕ} (hk : k ≤ d) (L : E) (M : Fin (d - k) → E) : ℝ :=
  S.posInter hk (fun _ ↦ L) M
/-- The arithmetic volume `vol̂(L) = ⟨L^d⟩`. -/
noncomputable def arakelovVol (L : E) : ℝ :=
  S.posSelfInter (le_refl d) L (fun i ↦ absurd i.isLt (by omega))
/-- The positive intersection pairing `⟨L^{d-1}⟩ · M` for a nef class `M`. -/
noncomputable def posDegNef (L M : E) : ℝ :=
  S.posSelfInter (Nat.sub_le d 1) L (fun _ ↦ M)
/-- The Yuan--Siu bigness inequality: `A^d - d · A^{d-1} · B ≤ vol̂(A - B)` for nef `A, B`. -/
def HasYuanSiu : Prop :=
  ∀ A B : E, A ∈ S.nefCone → B ∈ S.nefCone →
    S.selfInter A - (d : ℝ) * S.mixedPair A B ≤ S.arakelovVol (A - B)
/-- The canonical linear extension `⟨L^{d-1}⟩ · M` to arbitrary `M : E`. -/
noncomputable def posDeg (L M : E) : ℝ :=
  S.posDegNef L (S.exists_nef_sub M).choose -
    S.posDegNef L (S.exists_nef_sub M).choose_spec.2.choose
@[simp] theorem effLe_iff (A L : E) : S.EffLe A L ↔ L - A ∈ S.effCone := Iff.rfl
theorem hasNefMinorant_iff (L : E) :
    S.HasNefMinorant L ↔ ∃ A ∈ S.nefCone, S.EffLe A L := Iff.rfl
theorem isBig_iff (L : E) :
    S.IsBig L ↔ S.HasNefMinorant L ∧ ∀ M ∈ S.nefCone, ∃ c : ℝ, 0 < c ∧ S.EffLe M (c • L) := Iff.rfl
@[simp] theorem selfInter_apply (A : E) :
    S.selfInter A = S.inter (fun _ ↦ A) := by unfold selfInter; rfl
@[simp] theorem mixedPair_apply (A B : E) :
    S.mixedPair A B = S.inter (Function.update (fun _ ↦ A) ⟨0, S.hd⟩ B) := by unfold mixedPair; rfl
theorem posInter_def {k : ℕ} (hk : k ≤ d) (L : Fin k → E) (M : Fin (d - k) → E) :
    S.posInter hk L M = sSup { r : ℝ | ∃ A : Fin k → E,
      (∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) (L i)) ∧ r = S.inter (joinTuple hk A M) } := by
  unfold posInter; rfl
@[simp] theorem posSelfInter_apply {k : ℕ} (hk : k ≤ d) (L : E) (M : Fin (d - k) → E) :
    S.posSelfInter hk L M = S.posInter hk (fun _ ↦ L) M := by unfold posSelfInter; rfl
theorem arakelovVol_def (L : E) :
    S.arakelovVol L = S.posSelfInter (le_refl d) L (fun i ↦ absurd i.isLt (by omega)) := by
  unfold arakelovVol; rfl
theorem posDegNef_def (L M : E) :
    S.posDegNef L M = S.posSelfInter (Nat.sub_le d 1) L (fun _ ↦ M) := by unfold posDegNef; rfl
theorem hasYuanSiu_iff :
    S.HasYuanSiu ↔ ∀ A B : E, A ∈ S.nefCone → B ∈ S.nefCone →
      S.selfInter A - (d : ℝ) * S.mixedPair A B ≤ S.arakelovVol (A - B) := Iff.rfl

end CoreDefs

section BasicOrderAndCone

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

/-- Nonnegative real scaling preserves `S.nefCone`. -/
theorem smul_mem_nefCone {c : ℝ} (hc : 0 ≤ c) {A : E} (hA : A ∈ S.nefCone) :
    c • A ∈ S.nefCone := S.nefCone.smul_mem hc hA
/-- Nonnegative real scaling preserves `S.effCone`. -/
theorem smul_mem_effCone {c : ℝ} (hc : 0 ≤ c) {A : E} (hA : A ∈ S.effCone) :
    c • A ∈ S.effCone := S.effCone.smul_mem hc hA
/-- Every class in `E` is dominated in the effective order by a nef class. -/
theorem exists_nef_ge (L : E) : ∃ B ∈ S.nefCone, S.EffLe L B := by
  rcases S.exists_nef_sub L with ⟨M₁, hM₁, M₂, hM₂, hL⟩
  exact ⟨M₁, hM₁, by rw [effLe_iff, hL, sub_sub_cancel]; exact S.nef_le_eff hM₂⟩
/-- Reflexivity of the effective order. -/
theorem effLe_refl (L : E) : S.EffLe L L := by rw [effLe_iff, sub_self]; exact S.effCone.zero_mem
/-- Transitivity of the effective order. -/
theorem effLe_trans {A B C : E} (h₁ : S.EffLe A B) (h₂ : S.EffLe B C) : S.EffLe A C := by
  rw [effLe_iff] at h₁ h₂ ⊢; rw [show C - A = (C - B) + (B - A) by abel]
  exact S.effCone.add_mem h₂ h₁
/-- Additivity of the effective order. -/
theorem effLe_add {A₁ B₁ A₂ B₂ : E} (h₁ : S.EffLe A₁ B₁) (h₂ : S.EffLe A₂ B₂) :
    S.EffLe (A₁ + A₂) (B₁ + B₂) := by
  rw [effLe_iff] at h₁ h₂ ⊢; rw [show B₁ + B₂ - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) by abel]
  exact S.effCone.add_mem h₁ h₂
/-- Nonnegative scaling preserves the effective order. -/
theorem effLe_smul {c : ℝ} (hc : 0 ≤ c) {A B : E} (h : S.EffLe A B) :
    S.EffLe (c • A) (c • B) := by
  rw [effLe_iff] at h ⊢; rw [← smul_sub]; exact S.smul_mem_effCone hc h
/-- Adding a pseudo-effective class increases a class in the effective order. -/
theorem effLe_add_right {A B : E} (hB : B ∈ S.effCone) : S.EffLe A (A + B) := by
  rw [effLe_iff, add_sub_cancel_left]; exact hB
/-- Every nef class has a nef minorant (itself). -/
theorem hasNefMinorant_of_nef {A : E} (hA : A ∈ S.nefCone) : S.HasNefMinorant A :=
  ⟨A, hA, S.effLe_refl A⟩
/-- Having a nef minorant is upward-closed in the effective order. -/
theorem hasNefMinorant_mono {L₁ L₂ : E} (hL₁ : S.HasNefMinorant L₁) (hle : S.EffLe L₁ L₂) :
    S.HasNefMinorant L₂ := by rcases hL₁ with ⟨A, hA, hAL₁⟩; exact ⟨A, hA, S.effLe_trans hAL₁ hle⟩
/-- Sums of classes with nef minorants have nef minorants. -/
theorem hasNefMinorant_add {L₁ L₂ : E} (h₁ : S.HasNefMinorant L₁) (h₂ : S.HasNefMinorant L₂) :
    S.HasNefMinorant (L₁ + L₂) := by
  rcases h₁ with ⟨A₁, hA₁, hle₁⟩; rcases h₂ with ⟨A₂, hA₂, hle₂⟩
  exact ⟨A₁ + A₂, S.nefCone.add_mem hA₁ hA₂, S.effLe_add hle₁ hle₂⟩
/-- Nonnegative scalar multiples of classes with nef minorants have nef minorants. -/
theorem hasNefMinorant_smul {c : ℝ} (hc : 0 ≤ c) {L : E} (hL : S.HasNefMinorant L) :
    S.HasNefMinorant (c • L) := by
  rcases hL with ⟨A, hA, hle⟩; exact ⟨c • A, S.smul_mem_nefCone hc hA, S.effLe_smul hc hle⟩
/-- Componentwise monotonicity of `S.inter` on nef tuples. -/
theorem inter_mono {x y : Fin d → E}
    (hx : ∀ i, x i ∈ S.nefCone) (hy : ∀ i, y i ∈ S.nefCone)
    (hle : ∀ i, S.EffLe (x i) (y i)) : S.inter x ≤ S.inter y := by
  suffices ∀ m : ℕ, m ≤ d →
      S.inter x ≤ S.inter (fun i : Fin d ↦ if i.1 < m then y i else x i) by
    simpa [Fin.isLt] using this d (le_refl d)
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans (ih (Nat.le_of_succ_le hm)) ?_; rw [prefix_update_eq hm x y]
    apply S.inter_mono_slot _ ⟨m, hm⟩ (y ⟨m, hm⟩)
    · intro j _; split_ifs <;> [exact hy j; exact hx j]
    · simp only [lt_irrefl, ↓reduceIte]; exact hle ⟨m, hm⟩
/-- Monotonicity of `mixedPair` in the first argument on nef classes. -/
theorem mixedPair_mono_left {A₁ A₂ M : E} (hA₁ : A₁ ∈ S.nefCone) (hA₂ : A₂ ∈ S.nefCone)
    (h12 : S.EffLe A₁ A₂) (hM : M ∈ S.nefCone) : S.mixedPair A₁ M ≤ S.mixedPair A₂ M := by
  apply S.inter_mono
  · intro i; by_cases hi : i = ⟨0, S.hd⟩
    · subst hi; simpa using hM
    · rw [Function.update_of_ne hi]; exact hA₁
  · intro i; by_cases hi : i = ⟨0, S.hd⟩
    · subst hi; simpa using hM
    · rw [Function.update_of_ne hi]; exact hA₂
  · intro i; by_cases hi : i = ⟨0, S.hd⟩
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact h12
/-- `mixedPair` is symmetric in the slot where `B` is placed. -/
theorem inter_update_const_eq_mixedPair (A B : E) (i : Fin d) :
    S.inter (Function.update (fun _ ↦ A) i B) = S.mixedPair A B := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i ⟨0, S.hd⟩
  have hcomp : Function.update (fun _ : Fin d ↦ A) ⟨0, S.hd⟩ B ∘ σ =
      Function.update (fun _ : Fin d ↦ A) i B := by
    ext j; by_cases hj : j = i
    · subst hj; simp [σ]
    · have hσ : σ j ≠ ⟨0, S.hd⟩ := fun h ↦ hj (by simpa [σ] using congrArg σ h)
      simp [Function.update_of_ne hj, Function.update_of_ne hσ]
  rw [mixedPair_apply, ← S.inter_symm σ (Function.update (fun _ ↦ A) ⟨0, S.hd⟩ B), hcomp]
/-- `joinTuple` with `k = d - 1` and constant `A, M` yields `mixedPair A M`. -/
theorem inter_joinTuple_sub_one (A M : E) :
    S.inter (joinTuple (Nat.sub_le d 1) (fun _ ↦ A) (fun _ ↦ M)) = S.mixedPair A M := by
  have hlt : d - 1 < d := Nat.sub_lt S.hd Nat.one_pos
  have heq : joinTuple (Nat.sub_le d 1) (fun _ ↦ A) (fun _ ↦ M) =
      Function.update (fun _ : Fin d ↦ A) ⟨d - 1, hlt⟩ M := by
    ext i; by_cases hi : i = ⟨d - 1, hlt⟩
    · subst hi; simp
    · have hne : i.1 ≠ d - 1 := fun h ↦ hi (Fin.ext h)
      rw [Function.update_of_ne hi, joinTuple_apply]; split_ifs <;> [rfl; omega]
  rw [heq, S.inter_update_const_eq_mixedPair]
/-- `mixedPair` is additive in the second argument. -/
theorem mixedPair_add_right (A B₁ B₂ : E) :
    S.mixedPair A (B₁ + B₂) = S.mixedPair A B₁ + S.mixedPair A B₂ := by
  simp only [mixedPair_apply]; exact S.inter.map_update_add (fun _ ↦ A) ⟨0, S.hd⟩ B₁ B₂
/-- `mixedPair` is homogeneous in the second argument. -/
theorem mixedPair_smul_right (A B : E) (c : ℝ) :
    S.mixedPair A (c • B) = c * S.mixedPair A B := by
  rw [mixedPair_apply, S.inter.map_update_smul, RingHom.id_apply, smul_eq_mul, mixedPair_apply]
/-- `mixedPair` vanishes when the second argument is `0`. -/
theorem mixedPair_zero_right (A : E) : S.mixedPair A 0 = 0 := by
  rw [← zero_smul ℝ (0 : E), S.mixedPair_smul_right, zero_mul]
/-- First-order binomial lower bound for nef classes:
`A^d + d · t · A^{d-1} · B ≤ (A + t • B)^d` for `t ≥ 0`. -/
theorem selfInter_add_smul_ge {A B : E} (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone)
    {t : ℝ} (ht : 0 ≤ t) :
    S.selfInter A + (d : ℝ) * t * S.mixedPair A B ≤ S.selfInter (A + t • B) := by
  have hAB : A + t • B ∈ S.nefCone := S.nefCone.add_mem hA (S.smul_mem_nefCone ht hB)
  have hle : S.EffLe A (A + t • B) := S.effLe_add_right (S.nef_le_eff (S.smul_mem_nefCone ht hB))
  suffices ∀ m : ℕ, m ≤ d →
      S.selfInter A + (m : ℝ) * t * S.mixedPair A B ≤
        S.inter (fun i : Fin d ↦ if i.1 < m then A + t • B else A) by
    simpa [selfInter_apply, Fin.isLt] using this d (le_refl d)
  intro m hm; induction m with
  | zero => simp [selfInter_apply]
  | succ m ih =>
    rw [prefix_update_eq hm (fun _ ↦ A) (fun _ ↦ A + t • B), S.inter.map_update_add,
      prefix_update_base hm (fun _ ↦ A) (fun _ ↦ A + t • B), S.inter.map_update_smul,
      RingHom.id_apply, smul_eq_mul]
    have hmono : S.mixedPair A B ≤
        S.inter (Function.update (fun i : Fin d ↦ if i.1 < m then A + t • B else A) ⟨m, hm⟩ B) := by
      rw [← S.inter_update_const_eq_mixedPair A B ⟨m, hm⟩]
      apply S.inter_mono
      · intro i; by_cases hi : i = ⟨m, hm⟩
        · subst hi; simpa using hB
        · rw [Function.update_of_ne hi]; exact hA
      · intro i; by_cases hi : i = ⟨m, hm⟩
        · subst hi; simpa using hB
        · rw [Function.update_of_ne hi]; split_ifs <;> [exact hAB; exact hA]
      · intro i; by_cases hi : i = ⟨m, hm⟩
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          split_ifs <;> [exact hle; exact S.effLe_refl A]
    have hmul := mul_le_mul_of_nonneg_left hmono ht
    have hstep := ih (Nat.le_of_succ_le hm); push_cast; linarith
/-- Any finite tuple of nef minorants of `L` is dominated by a single nef minorant of `L`. -/
theorem nef_directed_fin {k : ℕ} {L : E} (hL : S.HasNefMinorant L)
    {A : Fin k → E} (hA : ∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) L) :
    ∃ A' ∈ S.nefCone, S.EffLe A' L ∧ ∀ i, S.EffLe (A i) A' := by
  induction k with
  | zero => rcases hL with ⟨A₀, hA₀, hle₀⟩; exact ⟨A₀, hA₀, hle₀, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    rcases ih (fun i ↦ hA i.castSucc) with ⟨B, hB, hBL, hleB⟩
    rcases hA (Fin.last k) with ⟨hAlast, hlelast⟩
    rcases S.nef_directed hB hAlast hBL hlelast with ⟨C, hC, hBC, hlastC, hCL⟩
    exact ⟨C, hC, hCL, Fin.lastCases hlastC fun j ↦ S.effLe_trans (hleB j) hBC⟩

end BasicOrderAndCone

section IsBigHelpers

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {S : ArithIntersectionCone d E}

/-- Every big class is pseudo-effective. -/
theorem IsBig.mem_effCone {L : E} (hL : S.IsBig L) : L ∈ S.effCone := by
  rcases hL.2 0 S.nefCone.zero_mem with ⟨c, hc, hle⟩
  rw [effLe_iff, sub_zero] at hle
  have h := S.smul_mem_effCone (inv_nonneg.mpr hc.le) hle; rwa [inv_smul_smul₀ hc.ne'] at h
/-- A big class absorbs any class `M` bilaterally: `M ≤_eff c • L` and `-M ≤_eff c • L`. -/
theorem IsBig.exists_absorb {L : E} (hL : S.IsBig L) (M : E) :
    ∃ c : ℝ, 0 < c ∧ S.EffLe M (c • L) ∧ S.EffLe (-M) (c • L) := by
  rcases S.exists_nef_ge M with ⟨B₁, hB₁, hMB₁⟩; rcases S.exists_nef_ge (-M) with ⟨B₂, hB₂, hMB₂⟩
  rcases hL.2 B₁ hB₁ with ⟨c₁, hc₁, hB₁L⟩; rcases hL.2 B₂ hB₂ with ⟨c₂, hc₂, hB₂L⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_, ?_⟩
  · refine S.effLe_trans (S.effLe_trans hMB₁ hB₁L) ?_; rw [effLe_iff, ← sub_smul]
    exact S.smul_mem_effCone (sub_nonneg.mpr (le_max_left _ _)) hL.mem_effCone
  · refine S.effLe_trans (S.effLe_trans hMB₂ hB₂L) ?_; rw [effLe_iff, ← sub_smul]
    exact S.smul_mem_effCone (sub_nonneg.mpr (le_max_right _ _)) hL.mem_effCone
/-- Two-sided effective sandwich along a line through a big class. -/
theorem IsBig.line_sandwich {L : E} (hL : S.IsBig L) (M : E) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ,
      S.EffLe ((1 - c * |t|) • L) (L + t • M) ∧ S.EffLe (L + t • M) ((1 + c * |t|) • L) := by
  rcases hL.exists_absorb M with ⟨c, hc, hM, hnegM⟩
  have hstep : ∀ {s : ℝ} {X : E}, 0 ≤ s → S.EffLe X (c • L) → S.EffLe (-X) (c • L) →
      S.EffLe ((1 - c * s) • L) (L + s • X) ∧ S.EffLe (L + s • X) ((1 + c * s) • L) :=
    fun {s X} hs hX hnegX ↦ ⟨by
      rw [effLe_iff, show L + s • X - (1 - c * s) • L = s • (c • L - (-X)) by
        rw [sub_smul, one_smul, mul_comm c s, mul_smul, sub_neg_eq_add, smul_add]; abel]
      exact S.smul_mem_effCone hs hnegX, by
      rw [effLe_iff, show (1 + c * s) • L - (L + s • X) = s • (c • L - X) by
        rw [add_smul, one_smul, mul_comm c s, mul_smul, smul_sub]; abel]
      exact S.smul_mem_effCone hs hX⟩
  refine ⟨c, hc, fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hstep ht hM hnegM
  · rw [abs_of_nonpos ht, show L + t • M = L + (-t) • (-M) by rw [smul_neg, neg_smul, neg_neg]]
    exact hstep (neg_nonneg.mpr ht) hnegM (by simpa using hM)

end IsBigHelpers

section StructuralProperties

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

private lemma joinTuple_nef {k : ℕ} {hk : k ≤ d} {A : Fin k → E} {M : Fin (d - k) → E}
    (hA : ∀ i, A i ∈ S.nefCone) (hM : ∀ j, M j ∈ S.nefCone) :
    ∀ i, joinTuple hk A M i ∈ S.nefCone := fun i ↦ by
  rw [joinTuple_apply]; split_ifs with h
  · exact hA ⟨i.1, h⟩
  · exact hM ⟨i.1 - k, by omega⟩

omit [AddCommGroup E] [Module ℝ E] in
private lemma joinTuple_update_left {k : ℕ} (hk : k ≤ d) (A : Fin k → E)
    (M : Fin (d - k) → E) (i : Fin k) (v : E) :
    joinTuple hk (Function.update A i v) M =
      Function.update (joinTuple hk A M) ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ v := by
  ext j; by_cases hj : j = ⟨i.1, lt_of_lt_of_le i.isLt hk⟩
  · subst hj; simp [i.isLt]
  · rw [Function.update_of_ne hj, joinTuple_apply, joinTuple_apply]
    split_ifs with h
    · have hne : (⟨j.1, h⟩ : Fin k) ≠ i :=
        fun heq ↦ hj (Fin.ext (by simpa using congrArg Fin.val heq))
      rw [Function.update_of_ne hne]
    · rfl
private lemma bddAbove_posInter_set {k : ℕ} (hk : k ≤ d) (L : Fin k → E)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    BddAbove { r : ℝ | ∃ A : Fin k → E,
      (∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) (L i)) ∧ r = S.inter (joinTuple hk A M) } := by
  choose B hB hLB using fun i : Fin k ↦ S.exists_nef_ge (L i)
  refine ⟨S.inter (joinTuple hk B M), ?_⟩
  rintro r ⟨A, hA, rfl⟩
  apply S.inter_mono (S.joinTuple_nef (fun i ↦ (hA i).1) hM) (S.joinTuple_nef hB hM)
  intro i; rw [joinTuple_apply, joinTuple_apply]; split_ifs with h
  · exact S.effLe_trans (hA ⟨i.1, h⟩).2 (hLB ⟨i.1, h⟩)
  · exact S.effLe_refl _
/-- Nonnegativity of `posInter` when the fixed slots `M` are nef. -/
theorem posInter_nonneg {k : ℕ} (hk : k ≤ d) (L : Fin k → E)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) : 0 ≤ S.posInter hk L M := by
  rw [posInter_def]
  exact Real.sSup_nonneg fun _ ⟨A, hA, hr⟩ ↦
    hr ▸ S.inter_nef_nonneg _ (S.joinTuple_nef (fun i ↦ (hA i).1) hM)
/-- Nonnegativity of `posSelfInter` when the fixed slots `M` are nef. -/
theorem posSelfInter_nonneg {k : ℕ} (hk : k ≤ d) (L : E)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) : 0 ≤ S.posSelfInter hk L M :=
  S.posInter_nonneg hk (fun _ ↦ L) hM
/-- Nonnegativity of the arithmetic volume `arakelovVol`. -/
theorem arakelovVol_nonneg (L : E) : 0 ≤ S.arakelovVol L :=
  S.posSelfInter_nonneg (le_refl d) L (fun i ↦ absurd i.isLt (by omega))
/-- Nonnegativity of `posDegNef` for nef `M`. -/
theorem posDegNef_nonneg (L : E) {M : E} (hM : M ∈ S.nefCone) : 0 ≤ S.posDegNef L M :=
  S.posSelfInter_nonneg (Nat.sub_le d 1) L (fun _ ↦ hM)
/-- Every nef minorant tuple gives a lower bound on `posInter`. -/
theorem le_posInter {k : ℕ} (hk : k ≤ d) {L : Fin k → E} {M : Fin (d - k) → E}
    (hM : ∀ j, M j ∈ S.nefCone) {A : Fin k → E}
    (hA : ∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) (L i)) :
    S.inter (joinTuple hk A M) ≤ S.posInter hk L M := by
  rw [posInter_def]; exact le_csSup (S.bddAbove_posInter_set hk L hM) ⟨A, hA, rfl⟩
/-- Diagonal / single-minorant supremum formula for `posSelfInter`, proved from `nef_directed`. -/
theorem posSelfInter_eq_sSup_single {k : ℕ} (hk : k ≤ d) {L : E} (hL : S.HasNefMinorant L)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posSelfInter hk L M =
      sSup { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧
        r = S.inter (joinTuple hk (fun _ ↦ A) M) } := by
  rw [posSelfInter_apply, posInter_def]; rcases hL with ⟨A₀, hA₀, hle₀⟩
  have hbdd_single : BddAbove { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧
      r = S.inter (joinTuple hk (fun _ ↦ A) M) } := by
    rcases S.bddAbove_posInter_set hk (fun _ ↦ L) hM with ⟨C, hC⟩
    exact ⟨C, fun _ ⟨A, hA, hAL, hr⟩ ↦ hr ▸ hC ⟨fun _ ↦ A, fun _ ↦ ⟨hA, hAL⟩, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨_, fun _ ↦ A₀, fun _ ↦ ⟨hA₀, hle₀⟩, rfl⟩ fun _ ⟨A, hA, hr⟩ ↦ ?_
    rcases S.nef_directed_fin ⟨A₀, hA₀, hle₀⟩ hA with ⟨A', hA', hA'L, hle'⟩
    refine hr ▸ le_trans ?_ (le_csSup hbdd_single ⟨A', hA', hA'L, rfl⟩)
    apply S.inter_mono (S.joinTuple_nef (fun i ↦ (hA i).1) hM) (S.joinTuple_nef (fun _ ↦ hA') hM)
    intro i; rw [joinTuple_apply, joinTuple_apply]; split_ifs with h
    · exact hle' ⟨i.1, h⟩
    · exact S.effLe_refl _
  · refine csSup_le_csSup (S.bddAbove_posInter_set hk (fun _ ↦ L) hM) ⟨_, A₀, hA₀, hle₀, rfl⟩
      fun _ ⟨A, hA, hAL, hr⟩ ↦ ⟨fun _ ↦ A, fun _ ↦ ⟨hA, hAL⟩, hr⟩
/-- Single-minorant supremum formula for `arakelovVol`. -/
theorem arakelovVol_eq_sSup (L : E) :
    S.arakelovVol L = sSup { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A } := by
  by_cases hL : S.HasNefMinorant L
  · rw [arakelovVol_def,
      S.posSelfInter_eq_sSup_single (le_refl d) hL (fun i ↦ absurd i.isLt (by omega))]
    congr 1; ext r; constructor <;> rintro ⟨A, hA, hAL, rfl⟩ <;>
      exact ⟨A, hA, hAL, by simp only [selfInter_apply]; congr 1; ext i; simp [i.isLt]⟩
  · have h1 : { r : ℝ | ∃ A : Fin d → E, (∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) L) ∧
        r = S.inter (joinTuple (le_refl d) A (fun i ↦ absurd i.isLt (by omega))) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hA _; exact hL ⟨A ⟨0, S.hd⟩, (hA ⟨0, S.hd⟩).1, (hA ⟨0, S.hd⟩).2⟩
    have h2 : { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hA hAL _; exact hL ⟨A, hA, hAL⟩
    rw [arakelovVol_def, posSelfInter_apply, posInter_def, h1, h2]
/-- Single-minorant supremum formula for `posDegNef`. -/
theorem posDegNef_eq_sSup {L M : E} (hL : S.HasNefMinorant L) (hM : M ∈ S.nefCone) :
    S.posDegNef L M = sSup { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.mixedPair A M } := by
  rw [posDegNef_def, S.posSelfInter_eq_sSup_single (Nat.sub_le d 1) hL (fun _ ↦ hM)]
  congr 1; ext r; constructor <;> rintro ⟨A, hA, hAL, rfl⟩ <;>
    exact ⟨A, hA, hAL, by rw [S.inter_joinTuple_sub_one]⟩
/-- Lower bound on `arakelovVol` from any nef minorant. -/
theorem selfInter_le_arakelovVol {L A : E} (hA : A ∈ S.nefCone) (hAL : S.EffLe A L) :
    S.selfInter A ≤ S.arakelovVol L := by
  rw [S.arakelovVol_eq_sSup]; rcases S.exists_nef_ge L with ⟨C, hC, hLC⟩
  exact le_csSup ⟨S.selfInter C, fun _ ⟨B, hB, hBL, hr⟩ ↦
    hr ▸ S.inter_mono (fun _ ↦ hB) (fun _ ↦ hC) (fun _ ↦ S.effLe_trans hBL hLC)⟩ ⟨A, hA, hAL, rfl⟩
/-- Lower bound on `posDegNef` from any nef minorant. -/
theorem mixedPair_le_posDegNef {L M A : E} (hA : A ∈ S.nefCone) (hAL : S.EffLe A L)
    (hM : M ∈ S.nefCone) : S.mixedPair A M ≤ S.posDegNef L M := by
  rw [S.posDegNef_eq_sSup ⟨A, hA, hAL⟩ hM]; rcases S.exists_nef_ge L with ⟨C, hC, hLC⟩
  exact le_csSup ⟨S.mixedPair C M, fun _ ⟨B, hB, hBL, hr⟩ ↦
    hr ▸ S.mixedPair_mono_left hB hC (S.effLe_trans hBL hLC) hM⟩ ⟨A, hA, hAL, rfl⟩
/-- Agreement of `posInter` with the ordinary intersection product on nef classes. -/
theorem posInter_of_nef {k : ℕ} (hk : k ≤ d) {L : Fin k → E} {M : Fin (d - k) → E}
    (hL : ∀ i, L i ∈ S.nefCone) (hM : ∀ j, M j ∈ S.nefCone) :
    S.posInter hk L M = S.inter (joinTuple hk L M) := by
  apply le_antisymm
  · rw [posInter_def]
    refine csSup_le ⟨_, L, fun i ↦ ⟨hL i, S.effLe_refl (L i)⟩, rfl⟩ fun _ ⟨A, hA, hr⟩ ↦ hr ▸ ?_
    apply S.inter_mono (S.joinTuple_nef (fun i ↦ (hA i).1) hM) (S.joinTuple_nef hL hM)
    intro i; rw [joinTuple_apply, joinTuple_apply]; split_ifs with h
    · exact (hA ⟨i.1, h⟩).2
    · exact S.effLe_refl _
  · exact S.le_posInter hk hM (fun i ↦ ⟨hL i, S.effLe_refl (L i)⟩)
/-- Agreement of `posSelfInter` with `inter` on nef classes. -/
theorem posSelfInter_of_nef {k : ℕ} (hk : k ≤ d) {L : E} (hL : L ∈ S.nefCone)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posSelfInter hk L M = S.inter (joinTuple hk (fun _ ↦ L) M) :=
  S.posInter_of_nef hk (fun _ ↦ hL) hM
/-- Agreement of `arakelovVol` with `selfInter` on nef classes. -/
theorem arakelovVol_of_nef {L : E} (hL : L ∈ S.nefCone) : S.arakelovVol L = S.selfInter L := by
  rw [arakelovVol_def, S.posSelfInter_of_nef (le_refl d) hL (fun i ↦ absurd i.isLt (by omega)),
    selfInter_apply]; congr 1; ext i; simp [i.isLt]
/-- Agreement of `posDegNef` with `mixedPair` on nef classes. -/
theorem posDegNef_of_nef {L M : E} (hL : L ∈ S.nefCone) (hM : M ∈ S.nefCone) :
    S.posDegNef L M = S.mixedPair L M := by
  rw [posDegNef_def, S.posSelfInter_of_nef (Nat.sub_le d 1) hL (fun _ ↦ hM),
    S.inter_joinTuple_sub_one]
/-- `posDegNef L 0 = 0` whenever `L` has a nef minorant. -/
theorem posDegNef_zero_right {L : E} (hL : S.HasNefMinorant L) : S.posDegNef L 0 = 0 := by
  rw [S.posDegNef_eq_sSup hL S.nefCone.zero_mem]; rcases hL with ⟨A₀, hA₀, hle₀⟩
  have hset : { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.mixedPair A 0 } = {0} := by
    ext r; simp only [Set.mem_ofPred_eq, mixedPair_zero_right, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨A₀, hA₀, hle₀, h⟩⟩
  rw [hset, csSup_singleton]
/-- Symmetry of `posInter` under permutations of the `k` positive slots. -/
theorem posInter_comp_equiv {k : ℕ} (hk : k ≤ d) (σ : Equiv.Perm (Fin k))
    (L : Fin k → E) (M : Fin (d - k) → E) : S.posInter hk (L ∘ σ) M = S.posInter hk L M := by
  let extPerm : Equiv.Perm (Fin d) :=
    { toFun := fun i ↦ if h : i.1 < k then ⟨(σ ⟨i.1, h⟩).1, lt_of_lt_of_le (σ ⟨i.1, h⟩).isLt hk⟩
        else i
      invFun := fun i ↦
        if h : i.1 < k then ⟨(σ.symm ⟨i.1, h⟩).1, lt_of_lt_of_le (σ.symm ⟨i.1, h⟩).isLt hk⟩
        else i
      left_inv := fun i ↦ by by_cases h : i.1 < k <;> simp [h]
      right_inv := fun i ↦ by by_cases h : i.1 < k <;> simp [h] }
  have hjoin : ∀ A : Fin k → E, joinTuple hk (A ∘ σ) M = joinTuple hk A M ∘ extPerm := fun A ↦ by
    ext i; simp only [Function.comp_apply, joinTuple_apply, extPerm, Equiv.coe_fn_mk]
    by_cases h : i.1 < k
    · simp [h, (σ ⟨i.1, h⟩).isLt]
    · simp [h]
  rw [posInter_def, posInter_def]; congr 1; ext r; constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A ∘ σ.symm, fun i ↦ by simpa using hA (σ.symm i), ?_⟩
    conv_lhs => rw [show A = (A ∘ σ.symm) ∘ σ by ext i; simp, hjoin]
    exact S.inter_symm extPerm _
  · rintro ⟨A, hA, rfl⟩; exact ⟨A ∘ σ, fun i ↦ hA (σ i), by rw [hjoin, S.inter_symm extPerm]⟩
/-- Monotonicity of `posInter` in the effective order. -/
theorem posInter_mono {k : ℕ} (hk : k ≤ d) {L₁ L₂ : Fin k → E}
    (hle : ∀ i, S.EffLe (L₁ i) (L₂ i)) {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posInter hk L₁ M ≤ S.posInter hk L₂ M := by
  rw [posInter_def, posInter_def]
  by_cases hne : { r : ℝ | ∃ A : Fin k → E,
      (∀ i, A i ∈ S.nefCone ∧ S.EffLe (A i) (L₁ i)) ∧ r = S.inter (joinTuple hk A M) }.Nonempty
  · exact csSup_le_csSup (S.bddAbove_posInter_set hk L₂ hM) hne fun _ ⟨A, hA, hr⟩ ↦
      ⟨A, fun i ↦ ⟨(hA i).1, S.effLe_trans (hA i).2 (hle i)⟩, hr⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact S.posInter_nonneg hk L₂ hM
/-- Monotonicity of `posSelfInter` in the effective order. -/
theorem posSelfInter_mono {k : ℕ} (hk : k ≤ d) {L₁ L₂ : E} (hle : S.EffLe L₁ L₂)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posSelfInter hk L₁ M ≤ S.posSelfInter hk L₂ M := S.posInter_mono hk (fun _ ↦ hle) hM
/-- Monotonicity of `arakelovVol` in the effective order. -/
theorem arakelovVol_mono {L₁ L₂ : E} (hle : S.EffLe L₁ L₂) :
    S.arakelovVol L₁ ≤ S.arakelovVol L₂ :=
  S.posSelfInter_mono (le_refl d) hle (fun i ↦ absurd i.isLt (by omega))
/-- Monotonicity of `posDegNef` in the first argument. -/
theorem posDegNef_mono {L₁ L₂ M : E} (hle : S.EffLe L₁ L₂) (hM : M ∈ S.nefCone) :
    S.posDegNef L₁ M ≤ S.posDegNef L₂ M := S.posSelfInter_mono (Nat.sub_le d 1) hle (fun _ ↦ hM)
/-- Positive homogeneity of `posInter` in a single positive slot. -/
theorem posInter_smul_slot {k : ℕ} (hk : k ≤ d) (L : Fin k → E) (M : Fin (d - k) → E)
    (i : Fin k) {c : ℝ} (hc : 0 < c) :
    S.posInter hk (Function.update L i (c • L i)) M = c * S.posInter hk L M := by
  rw [posInter_def, posInter_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc.le]
  congr 1; ext r; simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]; constructor
  · rintro ⟨A, hA, rfl⟩
    let A' : Fin k → E := Function.update A i (c⁻¹ • A i)
    refine ⟨S.inter (joinTuple hk A' M), ⟨A', fun j ↦ ?_, rfl⟩, ?_⟩
    · by_cases hj : j = i
      · subst hj; have hAi := hA j; simp only [Function.update_self] at hAi
        have hle := S.effLe_smul (inv_nonneg.mpr hc.le) hAi.2; rw [inv_smul_smul₀ hc.ne'] at hle
        simpa [A'] using ⟨S.smul_mem_nefCone (inv_nonneg.mpr hc.le) hAi.1, hle⟩
      · simpa [A', Function.update_of_ne hj] using hA j
    · have hAeq : A = Function.update A' i (c • A' i) := by
        ext j; by_cases hj : j = i
        · subst hj; simp [A', smul_inv_smul₀ hc.ne']
        · simp [A', Function.update_of_ne hj]
      have hback : Function.update (joinTuple hk A' M) ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ (A' i) =
          joinTuple hk A' M := by rw [← joinTuple_update_left, Function.update_eq_self]
      conv_rhs =>
        rw [hAeq, joinTuple_update_left, S.inter.map_update_smul, RingHom.id_apply, smul_eq_mul,
          hback]
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨Function.update A i (c • A i), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using ⟨S.smul_mem_nefCone hc.le (hA j).1, S.effLe_smul hc.le (hA j).2⟩
      · simpa [Function.update_of_ne hj] using hA j
    · have hback : Function.update (joinTuple hk A M) ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ (A i) =
          joinTuple hk A M := by rw [← joinTuple_update_left, Function.update_eq_self]
      rw [joinTuple_update_left, S.inter.map_update_smul, RingHom.id_apply, smul_eq_mul, hback]
private lemma inter_joinTuple_smul_left {k : ℕ} (hk : k ≤ d) (c : ℝ)
    (A : Fin k → E) (M : Fin (d - k) → E) :
    S.inter (joinTuple hk (fun i ↦ c • A i) M) = c ^ k * S.inter (joinTuple hk A M) := by
  suffices ∀ m : ℕ, (hm : m ≤ k) →
      S.inter (joinTuple hk (fun i : Fin k ↦ if i.1 < m then c • A i else A i) M) =
        c ^ m * S.inter (joinTuple hk A M) by simpa [Fin.isLt] using this k (le_refl k)
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [prefix_update_eq hm A (fun i ↦ c • A i), joinTuple_update_left, S.inter.map_update_smul,
      RingHom.id_apply, ← joinTuple_update_left, prefix_update_base hm A (fun i ↦ c • A i),
      smul_eq_mul, ih (Nat.le_of_succ_le hm), pow_succ]; ring
/-- Positive homogeneity of `posSelfInter` of degree `k`. -/
theorem posSelfInter_smul {k : ℕ} (hk : k ≤ d) (L : E) (M : Fin (d - k) → E)
    {c : ℝ} (hc : 0 < c) : S.posSelfInter hk (c • L) M = c ^ k * S.posSelfInter hk L M := by
  rw [posSelfInter_apply, posSelfInter_apply, posInter_def, posInter_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (pow_nonneg hc.le k)]
  congr 1; ext r; simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]; constructor
  · rintro ⟨A, hA, rfl⟩
    let A' : Fin k → E := fun i ↦ c⁻¹ • A i
    refine ⟨S.inter (joinTuple hk A' M), ⟨A', fun i ↦ ?_, rfl⟩, ?_⟩
    · have hle := S.effLe_smul (inv_nonneg.mpr hc.le) (hA i).2; rw [inv_smul_smul₀ hc.ne'] at hle
      exact ⟨S.smul_mem_nefCone (inv_nonneg.mpr hc.le) (hA i).1, hle⟩
    · conv_rhs => rw [show A = fun i ↦ c • A' i by ext i; simp [A', smul_inv_smul₀ hc.ne'],
        S.inter_joinTuple_smul_left]
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨fun i ↦ c • A i, fun i ↦ ⟨S.smul_mem_nefCone hc.le (hA i).1,
      S.effLe_smul hc.le (hA i).2⟩, (S.inter_joinTuple_smul_left hk c A M).symm⟩
/-- Positive homogeneity of `arakelovVol` of degree `d`. -/
theorem arakelovVol_smul (L : E) {c : ℝ} (hc : 0 < c) :
    S.arakelovVol (c • L) = c ^ d * S.arakelovVol L :=
  S.posSelfInter_smul (le_refl d) L (fun i ↦ absurd i.isLt (by omega)) hc
/-- Positive homogeneity of `posDegNef` of degree `d - 1` in the first argument. -/
theorem posDegNef_smul_left (L M : E) {c : ℝ} (hc : 0 < c) :
    S.posDegNef (c • L) M = c ^ (d - 1) * S.posDegNef L M :=
  S.posSelfInter_smul (Nat.sub_le d 1) L (fun _ ↦ M) hc
/-- Nonnegative homogeneity of `posDegNef` in the second (nef) argument. -/
theorem posDegNef_smul_right {L M : E} (hL : S.HasNefMinorant L) (hM : M ∈ S.nefCone)
    {c : ℝ} (hc : 0 ≤ c) : S.posDegNef L (c • M) = c * S.posDegNef L M := by
  rw [S.posDegNef_eq_sSup hL (S.smul_mem_nefCone hc hM), S.posDegNef_eq_sSup hL hM,
    ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc]
  congr 1; ext r; simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  exact ⟨fun ⟨A, hA, hAL, hr⟩ ↦ ⟨S.mixedPair A M, ⟨A, hA, hAL, rfl⟩,
      by rw [hr, S.mixedPair_smul_right]⟩,
    fun ⟨_, ⟨A, hA, hAL, rfl⟩, hr⟩ ↦ ⟨A, hA, hAL, by rw [← hr, S.mixedPair_smul_right]⟩⟩
/-- Slotwise superadditivity of `posInter`. -/
theorem posInter_add_slot {k : ℕ} (hk : k ≤ d) (L : Fin k → E) (i : Fin k) (L₁ L₂ : E)
    (hL₁ : S.HasNefMinorant L₁) (hL₂ : S.HasNefMinorant L₂)
    (hL : ∀ j, j ≠ i → S.HasNefMinorant (L j))
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posInter hk (Function.update L i L₁) M + S.posInter hk (Function.update L i L₂) M ≤
      S.posInter hk (Function.update L i (L₁ + L₂)) M := by
  have hne : ∀ X : E, S.HasNefMinorant X →
      { r : ℝ | ∃ A : Fin k → E,
        (∀ j, A j ∈ S.nefCone ∧ S.EffLe (A j) (Function.update L i X j)) ∧
        r = S.inter (joinTuple hk A M) }.Nonempty := fun X hX ↦ by
    have hex : ∀ j, ∃ a ∈ S.nefCone, S.EffLe a (Function.update L i X j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [hasNefMinorant_iff] using hX
      · simpa [Function.update_of_ne hj, hasNefMinorant_iff] using hL j hj
    choose A hA using hex; exact ⟨_, A, hA, rfl⟩
  rw [posInter_def, posInter_def]
  refine sSup_add_le_of_forall (hne L₁ hL₁) (hne L₂ hL₂) ?_
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  choose C hCnef hCprop using fun j : Fin k ↦ show ∃ c ∈ S.nefCone,
      (j ≠ i → S.EffLe (A j) c ∧ S.EffLe (B j) c ∧ S.EffLe c (L j)) from by
    by_cases hj : j = i
    · exact ⟨0, S.nefCone.zero_mem, fun h ↦ absurd hj h⟩
    · have hAj := hA j; have hBj := hB j; rw [Function.update_of_ne hj] at hAj hBj
      rcases S.nef_directed hAj.1 hBj.1 hAj.2 hBj.2 with ⟨c, hc, hAc, hBc, hcL⟩
      exact ⟨c, hc, fun _ ↦ ⟨hAc, hBc, hcL⟩⟩
  have hAi : A i ∈ S.nefCone ∧ S.EffLe (A i) L₁ := by simpa using hA i
  have hBi : B i ∈ S.nefCone ∧ S.EffLe (B i) L₂ := by simpa using hB i
  have hle_upd : ∀ (X : Fin k → E) (hX : ∀ j, X j ∈ S.nefCone)
      (hXC : ∀ j, j ≠ i → S.EffLe (X j) (C j)),
      S.inter (joinTuple hk X M) ≤ S.inter (joinTuple hk (Function.update C i (X i)) M) :=
    fun X hX hXC ↦ S.inter_mono (S.joinTuple_nef hX hM) (S.joinTuple_nef (fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hX j
      · simp [Function.update_of_ne hj, hCnef j]) hM) (fun j ↦ by
      rw [joinTuple_apply, joinTuple_apply]; split_ifs with h
      · by_cases hj : (⟨j.1, h⟩ : Fin k) = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hXC ⟨j.1, h⟩ hj
      · exact S.effLe_refl _)
  have h1 := hle_upd A (fun j ↦ (hA j).1) (fun j hj ↦ (hCprop j hj).1)
  have h2 := hle_upd B (fun j ↦ (hB j).1) (fun j hj ↦ (hCprop j hj).2.1)
  have hadd : S.inter (joinTuple hk (Function.update C i (A i)) M) +
      S.inter (joinTuple hk (Function.update C i (B i)) M) =
      S.inter (joinTuple hk (Function.update C i (A i + B i)) M) := by
    simp only [joinTuple_update_left]
    exact (S.inter.map_update_add (joinTuple hk C M)
      ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ (A i) (B i)).symm
  have htop : S.inter (joinTuple hk (Function.update C i (A i + B i)) M) ≤
      S.posInter hk (Function.update L i (L₁ + L₂)) M := S.le_posInter hk hM fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      exact ⟨S.nefCone.add_mem hAi.1 hBi.1, S.effLe_add hAi.2 hBi.2⟩
    · simp only [Function.update_of_ne hj]; exact ⟨hCnef j, (hCprop j hj).2.2⟩
  linarith
/-- Superadditivity of `posSelfInter` for `1 ≤ k`. -/
theorem posSelfInter_add {k : ℕ} (hk : k ≤ d) (hk1 : 1 ≤ k) {L₁ L₂ : E}
    (hL₁ : S.HasNefMinorant L₁) (hL₂ : S.HasNefMinorant L₂)
    {M : Fin (d - k) → E} (hM : ∀ j, M j ∈ S.nefCone) :
    S.posSelfInter hk L₁ M + S.posSelfInter hk L₂ M ≤ S.posSelfInter hk (L₁ + L₂) M := by
  rw [S.posSelfInter_eq_sSup_single hk hL₁ hM, S.posSelfInter_eq_sSup_single hk hL₂ hM]
  rcases hL₁ with ⟨A₀, hA₀, hle₀⟩; rcases hL₂ with ⟨B₀, hB₀, hleB₀⟩
  refine sSup_add_le_of_forall ⟨_, A₀, hA₀, hle₀, rfl⟩ ⟨_, B₀, hB₀, hleB₀, rfl⟩ ?_
  rintro _ ⟨A, hA, hAL₁, rfl⟩ _ ⟨B, hB, hBL₂, rfl⟩
  let idx : Fin d := ⟨0, lt_of_lt_of_le hk1 hk⟩; have hk0 : 0 < k := hk1
  have hAB : A + B ∈ S.nefCone := S.nefCone.add_mem hA hB
  have hsplit : S.inter (joinTuple hk (fun _ ↦ A + B) M) =
      S.inter (Function.update (joinTuple hk (fun _ ↦ A + B) M) idx A) +
      S.inter (Function.update (joinTuple hk (fun _ ↦ A + B) M) idx B) := by
    have hup : Function.update (joinTuple hk (fun _ ↦ A + B) M) idx (A + B) =
        joinTuple hk (fun _ ↦ A + B) M := by
      ext i; by_cases hi : i = idx
      · subst hi; simp [idx, hk0]
      · rw [Function.update_of_ne hi]
    conv_lhs => rw [← hup, S.inter.map_update_add]
  have hbranch : ∀ (X Y : E), X ∈ S.nefCone → Y ∈ S.nefCone →
      S.inter (joinTuple hk (fun _ ↦ X) M) ≤
        S.inter (Function.update (joinTuple hk (fun _ ↦ X + Y) M) idx X) := fun X Y hX hY ↦
    S.inter_mono (S.joinTuple_nef (fun _ ↦ hX) hM) (fun i ↦ by
      by_cases hi : i = idx
      · subst hi; simpa using hX
      · rw [Function.update_of_ne hi]; exact S.joinTuple_nef (fun _ ↦ S.nefCone.add_mem hX hY) hM i)
      (fun i ↦ by
        by_cases hi : i = idx
        · subst hi; simp [idx, hk0]
        · rw [Function.update_of_ne hi, joinTuple_apply, joinTuple_apply]; split_ifs
          · exact S.effLe_add_right (S.nef_le_eff hY)
          · exact S.effLe_refl _)
  have h1 := hbranch A B hA hB; have h2 := hbranch B A hB hA; rw [add_comm B A] at h2
  have htop : S.inter (joinTuple hk (fun _ ↦ A + B) M) ≤ S.posSelfInter hk (L₁ + L₂) M := by
    rw [posSelfInter_apply]; exact S.le_posInter hk hM (fun _ ↦ ⟨hAB, S.effLe_add hAL₁ hBL₂⟩)
  linarith
/-- Superadditivity of `arakelovVol`. -/
theorem arakelovVol_add {L₁ L₂ : E} (hL₁ : S.HasNefMinorant L₁) (hL₂ : S.HasNefMinorant L₂) :
    S.arakelovVol L₁ + S.arakelovVol L₂ ≤ S.arakelovVol (L₁ + L₂) :=
  S.posSelfInter_add (le_refl d) S.hd hL₁ hL₂ (fun i ↦ absurd i.isLt (by omega))
/-- Exact additivity of `posDegNef` in the second (nef) argument. -/
theorem posDegNef_add {L M₁ M₂ : E} (hL : S.HasNefMinorant L)
    (hM₁ : M₁ ∈ S.nefCone) (hM₂ : M₂ ∈ S.nefCone) :
    S.posDegNef L (M₁ + M₂) = S.posDegNef L M₁ + S.posDegNef L M₂ := by
  have hM₁₂ : M₁ + M₂ ∈ S.nefCone := S.nefCone.add_mem hM₁ hM₂
  rcases hL with ⟨A₀, hA₀, hle₀⟩; apply le_antisymm
  · rw [S.posDegNef_eq_sSup ⟨A₀, hA₀, hle₀⟩ hM₁₂]
    refine csSup_le ⟨_, A₀, hA₀, hle₀, rfl⟩ fun _ ⟨A, hA, hAL, hr⟩ ↦ ?_
    rw [hr, S.mixedPair_add_right]
    exact add_le_add (S.mixedPair_le_posDegNef hA hAL hM₁) (S.mixedPair_le_posDegNef hA hAL hM₂)
  · rw [S.posDegNef_eq_sSup ⟨A₀, hA₀, hle₀⟩ hM₁, S.posDegNef_eq_sSup ⟨A₀, hA₀, hle₀⟩ hM₂]
    refine sSup_add_le_of_forall ⟨_, A₀, hA₀, hle₀, rfl⟩ ⟨_, A₀, hA₀, hle₀, rfl⟩ ?_
    rintro _ ⟨A₁, hA₁, hA₁L, rfl⟩ _ ⟨A₂, hA₂, hA₂L, rfl⟩
    rcases S.nef_directed hA₁ hA₂ hA₁L hA₂L with ⟨A₃, hA₃, h13, h23, h3L⟩
    have h1 := S.mixedPair_mono_left hA₁ hA₃ h13 hM₁
    have h2 := S.mixedPair_mono_left hA₂ hA₃ h23 hM₂
    have htop := S.mixedPair_le_posDegNef hA₃ h3L hM₁₂; rw [S.mixedPair_add_right] at htop; linarith
/-- Well-definedness of `posDegNef L M₁ - posDegNef L M₂` on differences of nef classes. -/
theorem posDegNef_sub_eq_of_sub_eq {L M₁ M₂ M₁' M₂' : E} (hL : S.HasNefMinorant L)
    (hM₁ : M₁ ∈ S.nefCone) (hM₂ : M₂ ∈ S.nefCone)
    (hM₁' : M₁' ∈ S.nefCone) (hM₂' : M₂' ∈ S.nefCone) (heq : M₁ - M₂ = M₁' - M₂') :
    S.posDegNef L M₁ - S.posDegNef L M₂ = S.posDegNef L M₁' - S.posDegNef L M₂' := by
  have hsum : M₁ + M₂' = M₁' + M₂ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using congrArg (· + (M₂ + M₂')) heq
  have h1 := S.posDegNef_add hL hM₁ hM₂'; have h2 := S.posDegNef_add hL hM₁' hM₂
  rw [hsum] at h1; linarith
/-- Evaluation of `posDeg` on any difference of two nef classes. -/
theorem posDeg_sub_of_nef {L M₁ M₂ : E} (hL : S.HasNefMinorant L)
    (hM₁ : M₁ ∈ S.nefCone) (hM₂ : M₂ ∈ S.nefCone) :
    S.posDeg L (M₁ - M₂) = S.posDegNef L M₁ - S.posDegNef L M₂ := by
  unfold posDeg; have hspec := (S.exists_nef_sub (M₁ - M₂)).choose_spec
  exact S.posDegNef_sub_eq_of_sub_eq hL hspec.1 hspec.2.choose_spec.1 hM₁ hM₂
    hspec.2.choose_spec.2.symm
/-- Agreement of `posDeg` with `posDegNef` on nef classes. -/
theorem posDeg_of_nef {L M : E} (hL : S.HasNefMinorant L) (hM : M ∈ S.nefCone) :
    S.posDeg L M = S.posDegNef L M := by
  have h := S.posDeg_sub_of_nef hL hM S.nefCone.zero_mem
  rwa [sub_zero, S.posDegNef_zero_right hL, sub_zero] at h
/-- Additivity of `posDeg L` in the second argument. -/
theorem posDeg_add {L : E} (hL : S.HasNefMinorant L) (M N : E) :
    S.posDeg L (M + N) = S.posDeg L M + S.posDeg L N := by
  rcases S.exists_nef_sub M with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rcases S.exists_nef_sub N with ⟨N₁, hN₁, N₂, hN₂, rfl⟩
  rw [show (M₁ - M₂) + (N₁ - N₂) = (M₁ + N₁) - (M₂ + N₂) by abel,
    S.posDeg_sub_of_nef hL (S.nefCone.add_mem hM₁ hN₁) (S.nefCone.add_mem hM₂ hN₂),
    S.posDeg_sub_of_nef hL hM₁ hM₂, S.posDeg_sub_of_nef hL hN₁ hN₂,
    S.posDegNef_add hL hM₁ hN₁, S.posDegNef_add hL hM₂ hN₂]; ring
/-- Full `ℝ`-homogeneity of `posDeg L` in the second argument. -/
theorem posDeg_smul {L : E} (hL : S.HasNefMinorant L) (c : ℝ) (M : E) :
    S.posDeg L (c • M) = c * S.posDeg L M := by
  rcases S.exists_nef_sub M with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rcases le_total 0 c with hc | hc
  · rw [smul_sub, S.posDeg_sub_of_nef hL (S.smul_mem_nefCone hc hM₁) (S.smul_mem_nefCone hc hM₂),
      S.posDeg_sub_of_nef hL hM₁ hM₂,
      S.posDegNef_smul_right hL hM₁ hc, S.posDegNef_smul_right hL hM₂ hc]; ring
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    rw [show c • (M₁ - M₂) = (-c) • M₂ - (-c) • M₁ by rw [smul_sub, neg_smul, neg_smul]; abel,
      S.posDeg_sub_of_nef hL (S.smul_mem_nefCone hnc hM₂) (S.smul_mem_nefCone hnc hM₁),
      S.posDeg_sub_of_nef hL hM₁ hM₂,
      S.posDegNef_smul_right hL hM₂ hnc, S.posDegNef_smul_right hL hM₁ hnc]; ring
/-- The positive intersection functional `M ↦ ⟨L^{d-1}⟩ · M` packaged as an `ℝ`-linear map. -/
noncomputable def posDegLinearMap {L : E} (hL : S.HasNefMinorant L) : E →ₗ[ℝ] ℝ where
  toFun := S.posDeg L
  map_add' := S.posDeg_add hL
  map_smul' c M := by simp [S.posDeg_smul hL c M]
@[simp] theorem posDegLinearMap_apply {L : E} (hL : S.HasNefMinorant L) (M : E) :
    S.posDegLinearMap hL M = S.posDeg L M := by unfold posDegLinearMap; rfl

end StructuralProperties

section Continuity

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

/-- Continuity of `t ↦ ⟨(L + t • M)^k⟩ · N` at `t = 0` for big `L`, any `M : E`, and nef `N`. -/
theorem continuousAt_posSelfInter_line {k : ℕ} (hk : k ≤ d) {L : E} (hL : S.IsBig L)
    (M : E) {N : Fin (d - k) → E} (hN : ∀ j, N j ∈ S.nefCone) :
    ContinuousAt (fun t : ℝ ↦ S.posSelfInter hk (L + t • M) N) 0 := by
  rcases hL.line_sandwich M with ⟨c, hc, hsand⟩
  rw [ContinuousAt, zero_smul, add_zero]
  let g : ℝ → ℝ := fun t ↦ (1 - c * |t|) ^ k * S.posSelfInter hk L N
  let h : ℝ → ℝ := fun t ↦ (1 + c * |t|) ^ k * S.posSelfInter hk L N
  have hg : Tendsto g (𝓝 0) (𝓝 (S.posSelfInter hk L N)) := by
    have hc' : Continuous g := by fun_prop
    simpa [g] using (hc'.continuousAt (x := 0)).tendsto
  have hh : Tendsto h (𝓝 0) (𝓝 (S.posSelfInter hk L N)) := by
    have hc' : Continuous h := by fun_prop
    simpa [h] using (hc'.continuousAt (x := 0)).tendsto
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, |t| < c⁻¹ :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using inv_pos.mpr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [hnhds] with t ht
    have hmul : c * |t| < 1 := by
      have := mul_lt_mul_of_pos_left ht hc; rwa [mul_inv_cancel₀ hc.ne'] at this
    rw [show g t = S.posSelfInter hk ((1 - c * |t|) • L) N from
      (S.posSelfInter_smul hk L N (by linarith)).symm]
    exact S.posSelfInter_mono hk (hsand t).1 hN
  · filter_upwards [hnhds] with t _
    rw [show h t = S.posSelfInter hk ((1 + c * |t|) • L) N from
      (S.posSelfInter_smul hk L N (by positivity)).symm]
    exact S.posSelfInter_mono hk (hsand t).2 hN
/-- Line continuity of `arakelovVol` at a big class `L` in any direction `M`. -/
theorem continuousAt_arakelovVol_line {L : E} (hL : S.IsBig L) (M : E) :
    ContinuousAt (fun t : ℝ ↦ S.arakelovVol (L + t • M)) 0 :=
  S.continuousAt_posSelfInter_line (le_refl d) hL M (fun i ↦ absurd i.isLt (by omega))
/-- Line continuity of `posDegNef (·) N` at a big class `L` in any direction `M`. -/
theorem continuousAt_posDegNef_line {L : E} (hL : S.IsBig L) (M : E)
    {N : E} (hN : N ∈ S.nefCone) : ContinuousAt (fun t : ℝ ↦ S.posDegNef (L + t • M) N) 0 :=
  S.continuousAt_posSelfInter_line (Nat.sub_le d 1) hL M (fun _ ↦ hN)
/-- Continuity of `X ↦ ⟨X^k⟩ · M` at every point in the normed interior of `effCone`. -/
theorem continuousAt_posSelfInter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ArithIntersectionCone d F) {k : ℕ} (hk : k ≤ d) {L : F}
    (hInt : L ∈ interior (T.effCone : Set F))
    {M : Fin (d - k) → F} (hM : ∀ j, M j ∈ T.nefCone) :
    ContinuousAt (fun X : F ↦ T.posSelfInter hk X M) L := by
  rcases Metric.isOpen_iff.mp isOpen_interior L hInt with ⟨r, hr, hball⟩
  rw [Metric.continuousAt_iff]; intro η hη
  let V := T.posSelfInter hk L M
  have hcont_pow : ContinuousAt (fun s : ℝ ↦ s ^ k * V) 1 := by fun_prop
  rcases Metric.continuousAt_iff.mp hcont_pow η hη with ⟨ε₀, hε₀, hε₀_spec⟩
  let ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_ltε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  refine ⟨ε * r, mul_pos hε_pos hr, fun X hX ↦ ?_⟩
  have hdist : ‖X - L‖ < ε * r := by simpa [dist_eq_norm] using hX
  let Z : F := ε⁻¹ • (X - L)
  have hZ_norm : ‖Z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    calc ε⁻¹ * ‖X - L‖ < ε⁻¹ * (ε * r) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hε_pos)
      _ = r := by field_simp [hε_pos.ne']
  have hlo : T.EffLe ((1 - ε) • L) X := by
    rw [effLe_iff, show X - (1 - ε) • L = ε • (L + Z) by
      simp only [Z, smul_add, smul_inv_smul₀ hε_pos.ne', sub_smul, one_smul]; abel]
    exact T.smul_mem_effCone hε_pos.le (interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hZ_norm)))
  have hhi : T.EffLe X ((1 + ε) • L) := by
    rw [effLe_iff, show (1 + ε) • L - X = ε • (L - Z) by
      simp only [Z, smul_sub, smul_inv_smul₀ hε_pos.ne', add_smul, one_smul]; abel]
    exact T.smul_mem_effCone hε_pos.le (interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hZ_norm)))
  have hle_lo : (1 - ε) ^ k * V ≤ T.posSelfInter hk X M := by
    rw [← T.posSelfInter_smul hk L M (by linarith)]; exact T.posSelfInter_mono hk hlo hM
  have hle_hi : T.posSelfInter hk X M ≤ (1 + ε) ^ k * V := by
    rw [← T.posSelfInter_smul hk L M (by linarith)]; exact T.posSelfInter_mono hk hhi hM
  have h1_dist : |(1 - ε) ^ k * V - V| < η := by
    simpa [Real.dist_eq] using hε₀_spec (x := 1 - ε) (by
      rw [Real.dist_eq, show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]; exact hε_ltε₀)
  have h2_dist : |(1 + ε) ^ k * V - V| < η := by
    simpa [Real.dist_eq] using hε₀_spec (x := 1 + ε) (by
      rw [Real.dist_eq, show (1 + ε) - 1 = ε by ring, abs_of_pos hε_pos]; exact hε_ltε₀)
  rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h1_dist h2_dist; constructor <;> linarith
/-- Continuity of `arakelovVol` at every point in the normed interior of `effCone`. -/
theorem continuousAt_arakelovVol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ArithIntersectionCone d F) {L : F} (hInt : L ∈ interior (T.effCone : Set F)) :
    ContinuousAt T.arakelovVol L :=
  T.continuousAt_posSelfInter (le_refl d) hInt (fun i ↦ absurd i.isLt (by omega))

end Continuity

section ChenDifferentiability

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

/-- Nef-direction first-order lower bound on `arakelovVol` for all `t : ℝ`, derived from
`HasYuanSiu` (for `t ≤ 0`) and the nef binomial lower bound plus directedness (for `t ≥ 0`). -/
theorem arakelovVol_add_smul_ge (hSiu : S.HasYuanSiu) {L M : E}
    (hL : S.HasNefMinorant L) (hM : M ∈ S.nefCone) (t : ℝ) :
    S.arakelovVol L + (d : ℝ) * t * S.posDegNef L M ≤ S.arakelovVol (L + t • M) := by
  rcases hL with ⟨A₀, hA₀, hle₀⟩
  rcases le_total 0 t with ht | ht
  · rw [S.arakelovVol_eq_sSup, S.posDegNef_eq_sSup ⟨A₀, hA₀, hle₀⟩ hM, ← le_sub_iff_add_le]
    refine csSup_le ⟨_, A₀, hA₀, hle₀, rfl⟩ fun _ ⟨A₁, hA₁, hA₁L, hr₁⟩ ↦ ?_
    rw [hr₁, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mul_zero, zero_mul, zero_smul, add_zero, le_sub_iff_add_le, zero_add]
      exact S.selfInter_le_arakelovVol hA₁ hA₁L
    · have hdt : 0 < (d : ℝ) * t := mul_pos (Nat.cast_pos.mpr S.hd) ht_pos
      rw [← le_div_iff₀' hdt]
      refine csSup_le ⟨_, A₀, hA₀, hle₀, rfl⟩ fun _ ⟨A₂, hA₂, hA₂L, hr₂⟩ ↦ ?_
      rw [hr₂, le_div_iff₀' hdt, le_sub_iff_add_le, add_comm]
      rcases S.nef_directed hA₁ hA₂ hA₁L hA₂L with ⟨A₃, hA₃, h13, h23, h3L⟩
      have hvol13 : S.selfInter A₁ ≤ S.selfInter A₃ :=
        S.inter_mono (fun _ ↦ hA₁) (fun _ ↦ hA₃) (fun _ ↦ h13)
      have hbin := S.selfInter_add_smul_ge hA₃ hM ht
      have htop : S.selfInter (A₃ + t • M) ≤ S.arakelovVol (L + t • M) :=
        S.selfInter_le_arakelovVol (S.nefCone.add_mem hA₃ (S.smul_mem_nefCone ht hM))
          (S.effLe_add h3L (S.effLe_refl (t • M)))
      have hmul := mul_le_mul_of_nonneg_left (S.mixedPair_mono_left hA₂ hA₃ h23 hM) hdt.le
      linarith
  · let s : ℝ := -t; have hs : 0 ≤ s := neg_nonneg.mpr ht
    rw [show L + t • M = L - s • M by simp [s, neg_smul, sub_neg_eq_add], S.arakelovVol_eq_sSup]
    have hgoal : sSup { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A } ≤
        S.arakelovVol (L - s • M) + (d : ℝ) * s * S.posDegNef L M := by
      refine csSup_le ⟨_, A₀, hA₀, hle₀, rfl⟩ fun _ ⟨A, hA, hAL, hr⟩ ↦ ?_
      have hsiu := hSiu A (s • M) hA (S.smul_mem_nefCone hs hM)
      rw [S.mixedPair_smul_right] at hsiu
      have hmono : S.arakelovVol (A - s • M) ≤ S.arakelovVol (L - s • M) :=
        S.arakelovVol_mono (by rw [effLe_iff] at hAL ⊢; simpa [sub_sub_sub_cancel_right] using hAL)
      have hmul := mul_le_mul_of_nonneg_left (S.mixedPair_le_posDegNef hA hAL hM)
        (mul_nonneg (Nat.cast_nonneg d) hs)
      rw [hr]; linarith
    rw [show t = -s by simp [s]]; linarith
/-- Chen's first-variation differentiability theorem in any difference of nef directions
`M₁ - M₂` at a big class `L`. -/
theorem hasDerivAt_arakelovVol_sub (hSiu : S.HasYuanSiu) {L M₁ M₂ : E}
    (hL : S.IsBig L) (hM₁ : M₁ ∈ S.nefCone) (hM₂ : M₂ ∈ S.nefCone) :
    HasDerivAt (fun t : ℝ ↦ S.arakelovVol (L + t • (M₁ - M₂)))
      ((d : ℝ) * (S.posDegNef L M₁ - S.posDegNef L M₂)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rcases hL.line_sandwich M₁ with ⟨c₁, hc₁, hsand₁⟩
  rcases hL.line_sandwich (M₁ - M₂) with ⟨c₂, hc₂, hsand₂⟩
  let c : ℝ := max c₁ c₂; have hc : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
  let lo : ℝ → ℝ := fun t ↦ (d : ℝ) * (S.posDegNef L M₁ - S.posDegNef (L + t • M₁) M₂)
  let hi : ℝ → ℝ := fun t ↦
    (d : ℝ) * (S.posDegNef (L + t • M₁) M₁ - S.posDegNef (L + t • (M₁ - M₂)) M₂)
  have hlim_lo : Tendsto lo (𝓝[≠] 0) (𝓝 ((d : ℝ) * (S.posDegNef L M₁ - S.posDegNef L M₂))) := by
    have h1 := (S.continuousAt_posDegNef_line hL M₁ hM₂).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [lo] using (tendsto_const_nhds.sub h1).const_mul (d : ℝ)
  have hlim_hi : Tendsto hi (𝓝[≠] 0) (𝓝 ((d : ℝ) * (S.posDegNef L M₁ - S.posDegNef L M₂))) := by
    simpa [hi] using (((S.continuousAt_posDegNef_line hL M₁ hM₁).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).sub ((S.continuousAt_posDegNef_line hL (M₁ - M₂)
        hM₂).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))).const_mul (d : ℝ)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < c⁻¹ :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using inv_pos.mpr hc)))
  have hbounds : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      min (lo t) (hi t) ≤ t⁻¹ * (S.arakelovVol (L + t • (M₁ - M₂)) - S.arakelovVol L) ∧
      t⁻¹ * (S.arakelovVol (L + t • (M₁ - M₂)) - S.arakelovVol L) ≤ max (lo t) (hi t) := by
    filter_upwards [hsmall] with t ⟨ht0, htc⟩
    have hct : c * |t| < 1 := by
      have := mul_lt_mul_of_pos_left htc hc; rwa [mul_inv_cancel₀ hc.ne'] at this
    have hc₁t : 0 < 1 - c₁ * |t| := by
      linarith [mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (abs_nonneg t)]
    have hc₂t : 0 < 1 - c₂ * |t| := by
      linarith [mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (abs_nonneg t)]
    have hL₁_min := S.hasNefMinorant_mono (S.hasNefMinorant_smul hc₁t.le hL.1) (hsand₁ t).1
    have hL₂_min := S.hasNefMinorant_mono (S.hasNefMinorant_smul hc₂t.le hL.1) (hsand₂ t).1
    have hlow1 := S.arakelovVol_add_smul_ge hSiu hL.1 hM₁ t
    have hlow2 := S.arakelovVol_add_smul_ge hSiu hL₁_min hM₂ (-t)
    rw [show (L + t • M₁) + (-t) • M₂ = L + t • (M₁ - M₂) by rw [smul_sub, neg_smul]; abel] at hlow2
    have hhi1 := S.arakelovVol_add_smul_ge hSiu hL₂_min hM₂ t
    rw [show L + t • (M₁ - M₂) + t • M₂ = L + t • M₁ by rw [smul_sub]; abel] at hhi1
    have hhi2 := S.arakelovVol_add_smul_ge hSiu hL₁_min hM₁ (-t)
    rw [show L + t • M₁ + (-t) • M₁ = L by rw [neg_smul]; abel] at hhi2
    have hdiff_lo : t * lo t ≤ S.arakelovVol (L + t • (M₁ - M₂)) - S.arakelovVol L := by
      simp only [lo]; linarith
    have hdiff_hi : S.arakelovVol (L + t • (M₁ - M₂)) - S.arakelovVol L ≤ t * hi t := by
      simp only [hi]; linarith
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have h1 := mul_le_mul_of_nonpos_left hdiff_lo (inv_lt_zero.mpr ht_neg).le
      have h2 := mul_le_mul_of_nonpos_left hdiff_hi (inv_lt_zero.mpr ht_neg).le
      rw [inv_mul_cancel_left₀ ht0] at h1 h2
      exact ⟨le_trans (min_le_right _ _) h2, le_trans h1 (le_max_left _ _)⟩
    · have h1 := mul_le_mul_of_nonneg_left hdiff_lo (inv_pos.mpr ht_pos).le
      have h2 := mul_le_mul_of_nonneg_left hdiff_hi (inv_pos.mpr ht_pos).le
      rw [inv_mul_cancel_left₀ ht0] at h1 h2
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_lo.min hlim_hi)
    (by simpa using hlim_lo.max hlim_hi)
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
/-- Chen's first-variation differentiability theorem in a nef direction `M`. -/
theorem hasDerivAt_arakelovVol_nef (hSiu : S.HasYuanSiu) {L M : E}
    (hL : S.IsBig L) (hM : M ∈ S.nefCone) :
    HasDerivAt (fun t : ℝ ↦ S.arakelovVol (L + t • M)) ((d : ℝ) * S.posDegNef L M) 0 := by
  simpa [S.posDegNef_zero_right hL.1] using
    S.hasDerivAt_arakelovVol_sub hSiu hL hM S.nefCone.zero_mem
/-- Chen's first-variation differentiability theorem in an arbitrary direction `M : E`. -/
theorem hasDerivAt_arakelovVol (hSiu : S.HasYuanSiu) {L : E} (hL : S.IsBig L) (M : E) :
    HasDerivAt (fun t : ℝ ↦ S.arakelovVol (L + t • M)) ((d : ℝ) * S.posDeg L M) 0 := by
  rcases S.exists_nef_sub M with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rw [S.posDeg_sub_of_nef hL.1 hM₁ hM₂]
  exact S.hasDerivAt_arakelovVol_sub hSiu hL hM₁ hM₂

end ChenDifferentiability

end ArithIntersectionCone

/-! ## Concrete Canonical Models and Sharpness Witnesses -/

section ConcreteModels

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma fin2_perm_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1 <;> simp_all
/-- The bilinear intersection form `(r₁, h₁, v₁) · (r₂, h₂, v₂) = r₁ h₂ + r₂ h₁ - v₁ v₂`. -/
def blownUpSurfaceInter : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ ℝ × ℝ × ℝ) ℝ where
  toFun x := (x 0).1 * (x 1).2.1 + (x 1).1 * (x 0).2.1 - (x 0).2.2 * (x 1).2.2
  map_update_add' x i a b := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
  map_update_smul' x i c a := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
@[simp] theorem blownUpSurfaceInter_apply (x : Fin 2 → ℝ × ℝ × ℝ) :
    blownUpSurfaceInter x = (x 0).1 * (x 1).2.1 + (x 1).1 * (x 0).2.1 - (x 0).2.2 * (x 1).2.2 := by
  unfold blownUpSurfaceInter; rfl
/-- The pseudo-effective cone `{(r, h, v) | 0 ≤ r ∧ 0 ≤ h ∧ 0 ≤ r + h + v}`. -/
def blownUpSurfaceEffCone : PointedCone ℝ (ℝ × ℝ × ℝ) where
  carrier := { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.1 + p.2.1 + p.2.2 }
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨r₁, h₁, v₁⟩ ⟨r₂, h₂, v₂⟩ ⟨hr₁, hh₁, hs₁⟩ ⟨hr₂, hh₂, hs₂⟩
    exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ ⟨r, h, v⟩ ⟨hr, hh, hs⟩
    refine ⟨mul_nonneg hc hr, mul_nonneg hc hh, ?_⟩
    change 0 ≤ c * r + c * h + c * v
    rw [show c * r + c * h + c * v = c * (r + h + v) by ring]; exact mul_nonneg hc hs
@[simp] theorem mem_blownUpSurfaceEffCone (p : ℝ × ℝ × ℝ) :
    p ∈ blownUpSurfaceEffCone ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.1 + p.2.1 + p.2.2 := Iff.rfl
/-- The nef cone `{(r, h, v) | 0 ≤ r ∧ 0 ≤ h ∧ v ≤ 0 ∧ 0 ≤ r + v ∧ 0 ≤ h + v}`. -/
def blownUpSurfaceNefCone : PointedCone ℝ (ℝ × ℝ × ℝ) where
  carrier := { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ≤ 0 ∧ 0 ≤ p.1 + p.2.2 ∧ 0 ≤ p.2.1 + p.2.2 }
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨r₁, h₁, v₁⟩ ⟨r₂, h₂, v₂⟩ ⟨hr₁, hh₁, hv₁, hrv₁, hhv₁⟩ ⟨hr₂, hh₂, hv₂, hrv₂, hhv₂⟩
    exact ⟨by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ ⟨r, h, v⟩ ⟨hr, hh, hv, hrv, hhv⟩
    refine ⟨mul_nonneg hc hr, mul_nonneg hc hh, mul_nonpos_of_nonneg_of_nonpos hc hv, ?_, ?_⟩
    · change 0 ≤ c * r + c * v; rw [← mul_add]; exact mul_nonneg hc hrv
    · change 0 ≤ c * h + c * v; rw [← mul_add]; exact mul_nonneg hc hhv
@[simp] theorem mem_blownUpSurfaceNefCone (p : ℝ × ℝ × ℝ) :
    p ∈ blownUpSurfaceNefCone ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ≤ 0 ∧ 0 ≤ p.1 + p.2.2 ∧ 0 ≤ p.2.1 + p.2.2 := Iff.rfl
/-- The Zariski positive part of an effective class `(r, h, v)` on the blown-up surface. -/
def blownUpSurfacePosPart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let s := p.1 + p.2.1 + p.2.2; let r' := min p.1 s; let h' := min p.2.1 s
  (r', h', min 0 (s - r' - h'))
private lemma blownUpSurfacePosPart_spec {L : ℝ × ℝ × ℝ} (hL : L ∈ blownUpSurfaceEffCone) :
    blownUpSurfacePosPart L ∈ blownUpSurfaceNefCone ∧
      L - blownUpSurfacePosPart L ∈ blownUpSurfaceEffCone ∧
      ∀ A ∈ blownUpSurfaceNefCone, L - A ∈ blownUpSurfaceEffCone →
        blownUpSurfacePosPart L - A ∈ blownUpSurfaceEffCone := by
  rcases L with ⟨r, h, v⟩; rcases hL with ⟨hr, hh, hs⟩
  simp only [blownUpSurfacePosPart, mem_blownUpSurfaceNefCone, mem_blownUpSurfaceEffCone,
    Prod.fst_sub, Prod.snd_sub]
  refine ⟨⟨le_min hr hs, le_min hh hs, min_le_left _ _, ?_, ?_⟩,
    ⟨by linarith [min_le_left r (r + h + v)], by linarith [min_le_left h (r + h + v)],
     by linarith [min_le_right 0 (r + h + v - min r (r + h + v) - min h (r + h + v))]⟩, ?_⟩
  · rcases le_total (r + h + v - min r (r + h + v) - min h (r + h + v)) 0 with hmin | hmin
    · rw [min_eq_right hmin]; linarith [min_le_right h (r + h + v)]
    · rw [min_eq_left hmin]; linarith [le_min hr hs]
  · rcases le_total (r + h + v - min r (r + h + v) - min h (r + h + v)) 0 with hmin | hmin
    · rw [min_eq_right hmin]; linarith [min_le_right r (r + h + v)]
    · rw [min_eq_left hmin]; linarith [le_min hh hs]
  · rintro ⟨r₁, h₁, v₁⟩ ⟨hr₁, hh₁, hv₁, hrv₁, hhv₁⟩ ⟨hr_le, hh_le, hs_le⟩
    refine ⟨sub_nonneg.mpr (le_min (by linarith) (by linarith)),
      sub_nonneg.mpr (le_min (by linarith) (by linarith)), ?_⟩
    rcases le_total 0 (r + h + v - min r (r + h + v) - min h (r + h + v)) with hmin | hmin
    · rw [min_eq_left hmin]
      linarith [le_min (by linarith : r₁ ≤ r) (by linarith : r₁ ≤ r + h + v),
        le_min (by linarith : h₁ ≤ h) (by linarith : h₁ ≤ r + h + v)]
    · rw [min_eq_right hmin]; linarith
private lemma blownUp_pair_nonneg {a b : ℝ × ℝ × ℝ} (ha : a ∈ blownUpSurfaceNefCone)
    (hb : b ∈ blownUpSurfaceEffCone) : 0 ≤ a.1 * b.2.1 + b.1 * a.2.1 - a.2.2 * b.2.2 := by
  rcases a with ⟨r₁, h₁, v₁⟩; rcases b with ⟨r₂, h₂, v₂⟩
  rcases ha with ⟨_, _, hv₁, hrv₁, hhv₁⟩; rcases hb with ⟨hr₂, hh₂, hs₂⟩
  rw [show r₁ * h₂ + r₂ * h₁ - v₁ * v₂ =
    (r₁ + v₁) * h₂ + (h₁ + v₁) * r₂ + (-v₁) * (r₂ + h₂ + v₂) by ring]; nlinarith
/-- The canonical 3-parameter blown-up arithmetic surface intersection system (`d = 2`). -/
def blownUpSurfaceCone : ArithIntersectionCone 2 (ℝ × ℝ × ℝ) where
  hd := by omega
  inter := blownUpSurfaceInter
  inter_symm := fun σ x ↦ by
    rcases fin2_perm_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [blownUpSurfaceInter_apply, h0, h1]
    · simp only [blownUpSurfaceInter_apply, Function.comp_apply, h0, h1]; ring
  nefCone := blownUpSurfaceNefCone
  effCone := blownUpSurfaceEffCone
  nef_le_eff := fun _ ⟨hr, hh, _, hrv, _⟩ ↦ ⟨hr, hh, by linarith⟩
  inter_nef_nonneg := fun x hx ↦
    blownUp_pair_nonneg (hx 0) ⟨(hx 1).1, (hx 1).2.1, by linarith [(hx 1).2.1, (hx 1).2.2.2.1]⟩
  inter_mono_slot := fun x i y hx hy ↦ by
    rcases fin2_cases i with rfl | rfl
    · have h0 := blownUp_pair_nonneg (hx 1 (by decide)) hy
      simp only [blownUpSurfaceInter_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp only [Prod.fst_sub, Prod.snd_sub] at h0; linarith
    · have h0 := blownUp_pair_nonneg (hx 0 (by decide)) hy
      simp only [blownUpSurfaceInter_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp only [Prod.fst_sub, Prod.snd_sub] at h0; linarith
  nef_directed := fun {L A₁ A₂} hA₁ hA₂ hLA₁ hLA₂ ↦ by
    have hL : L ∈ blownUpSurfaceEffCone := by
      rw [show L = A₁ + (L - A₁) by abel]
      exact blownUpSurfaceEffCone.add_mem
        ⟨hA₁.1, hA₁.2.1, by linarith [hA₁.2.1, hA₁.2.2.2.1]⟩ hLA₁
    rcases blownUpSurfacePosPart_spec hL with ⟨hPnef, hPL, hPdom⟩
    exact ⟨blownUpSurfacePosPart L, hPnef, hPdom A₁ hA₁ hLA₁, hPdom A₂ hA₂ hLA₂, hPL⟩
  exists_nef_sub := by
    rintro ⟨r, h, v⟩
    let v₁ : ℝ := min v 0; let v₂ : ℝ := min (-v) 0
    have hv₁ : v₁ ≤ 0 := min_le_right _ _; have hv₂ : v₂ ≤ 0 := min_le_right _ _
    have hvsub : v₁ - v₂ = v := by
      rcases le_total v 0 with hv | hv
      · simp [v₁, v₂, min_eq_left hv, min_eq_right (neg_nonneg.mpr hv)]
      · simp [v₁, v₂, min_eq_right hv, min_eq_left (neg_nonpos.mpr hv)]
    let r₂ : ℝ := max 0 (-r) - v₁ - v₂; let h₂ : ℝ := max 0 (-h) - v₁ - v₂
    refine ⟨(r + r₂, h + h₂, v₁),
      ⟨by linarith [le_max_right 0 (-r)], by linarith [le_max_right 0 (-h)], hv₁,
       by linarith [le_max_right 0 (-r)], by linarith [le_max_right 0 (-h)]⟩,
      (r₂, h₂, v₂),
      ⟨by linarith [le_max_left 0 (-r)], by linarith [le_max_left 0 (-h)], hv₂,
       by linarith [le_max_left 0 (-r)], by linarith [le_max_left 0 (-h)]⟩,
      by ext <;> simp [hvsub]⟩
@[simp] theorem blownUpSurfaceCone_inter : blownUpSurfaceCone.inter = blownUpSurfaceInter := by
  unfold blownUpSurfaceCone; rfl
@[simp] theorem blownUpSurfaceCone_effCone :
    blownUpSurfaceCone.effCone = blownUpSurfaceEffCone := by
  unfold blownUpSurfaceCone; rfl
@[simp] theorem blownUpSurfaceCone_nefCone :
    blownUpSurfaceCone.nefCone = blownUpSurfaceNefCone := by
  unfold blownUpSurfaceCone; rfl
/-- On the blown-up surface, every effective class satisfies `selfInter L ≤ arakelovVol L`. -/
theorem arakelovVol_blownUpSurfaceCone_ge_selfInter {L : ℝ × ℝ × ℝ}
    (hL : L ∈ blownUpSurfaceEffCone) :
    blownUpSurfaceCone.selfInter L ≤ blownUpSurfaceCone.arakelovVol L := by
  rcases blownUpSurfacePosPart_spec hL with ⟨hPnef, hPL, _⟩
  refine le_trans ?_ (blownUpSurfaceCone.selfInter_le_arakelovVol hPnef hPL)
  rcases L with ⟨r, h, v⟩; rcases hL with ⟨hr, hh, hs⟩
  simp only [ArithIntersectionCone.selfInter_apply, blownUpSurfaceCone,
    blownUpSurfaceInter_apply, blownUpSurfacePosPart]
  rcases le_total 0 v with hv | hv
  · rw [min_eq_left (by linarith : r ≤ r + h + v), min_eq_left (by linarith : h ≤ r + h + v),
      min_eq_left (by linarith : 0 ≤ r + h + v - r - h)]; nlinarith
  · rcases le_total 0 (r + v) with hrv | hrv <;> rcases le_total 0 (h + v) with hhv | hhv
    · rw [min_eq_left (by linarith : r ≤ r + h + v), min_eq_left (by linarith : h ≤ r + h + v),
        min_eq_right (by linarith : r + h + v - r - h ≤ 0)]; nlinarith
    · rw [min_eq_right (by linarith : r + h + v ≤ r), min_eq_left (by linarith : h ≤ r + h + v),
        min_eq_right (by linarith : r + h + v - (r + h + v) - h ≤ 0)]; nlinarith
    · rw [min_eq_left (by linarith : r ≤ r + h + v), min_eq_right (by linarith : r + h + v ≤ h),
        min_eq_right (by linarith : r + h + v - r - (r + h + v) ≤ 0)]; nlinarith
    · rw [min_eq_right (by linarith : r + h + v ≤ r), min_eq_right (by linarith : r + h + v ≤ h),
        min_eq_right (by linarith : r + h + v - (r + h + v) - (r + h + v) ≤ 0)]; nlinarith
/-- The blown-up arithmetic surface satisfies the Yuan--Siu bigness inequality unconditionally. -/
theorem hasYuanSiu_blownUpSurfaceCone : blownUpSurfaceCone.HasYuanSiu := by
  rintro ⟨r₁, h₁, v₁⟩ ⟨r₂, h₂, v₂⟩ ⟨hr₁, hh₁, hv₁, hrv₁, hhv₁⟩ ⟨hr₂, hh₂, hv₂, hrv₂, hhv₂⟩
  have h0eq : (⟨0, blownUpSurfaceCone.hd⟩ : Fin 2) = 0 := rfl
  have hself : ∀ r h v : ℝ, blownUpSurfaceCone.selfInter (r, h, v) = 2 * r * h - v ^ 2 :=
    fun r h v ↦ by simp [blownUpSurfaceCone]; ring
  have hmix : blownUpSurfaceCone.mixedPair (r₁, h₁, v₁) (r₂, h₂, v₂) =
      r₂ * h₁ + r₁ * h₂ - v₂ * v₁ := by simp [blownUpSurfaceCone, h0eq]
  by_cases heff : (r₁, h₁, v₁) - (r₂, h₂, v₂) ∈ blownUpSurfaceEffCone
  · have hge := arakelovVol_blownUpSurfaceCone_ge_selfInter heff
    have hB_nonneg : 0 ≤ blownUpSurfaceCone.selfInter (r₂, h₂, v₂) :=
      blownUpSurfaceCone.inter_nef_nonneg _ (fun _ ↦ ⟨hr₂, hh₂, hv₂, hrv₂, hhv₂⟩)
    change blownUpSurfaceCone.selfInter (r₁, h₁, v₁) -
      (2 : ℝ) * blownUpSurfaceCone.mixedPair (r₁, h₁, v₁) (r₂, h₂, v₂) ≤ _
    have hid : blownUpSurfaceCone.selfInter ((r₁, h₁, v₁) - (r₂, h₂, v₂)) =
        blownUpSurfaceCone.selfInter (r₁, h₁, v₁) -
        (2 : ℝ) * blownUpSurfaceCone.mixedPair (r₁, h₁, v₁) (r₂, h₂, v₂) +
        blownUpSurfaceCone.selfInter (r₂, h₂, v₂) := by
      change blownUpSurfaceCone.selfInter (r₁ - r₂, h₁ - h₂, v₁ - v₂) = _
      rw [hself, hself, hself, hmix]; ring
    linarith
  · refine le_trans ?_ (blownUpSurfaceCone.arakelovVol_nonneg _)
    change blownUpSurfaceCone.selfInter (r₁, h₁, v₁) -
      (2 : ℝ) * blownUpSurfaceCone.mixedPair (r₁, h₁, v₁) (r₂, h₂, v₂) ≤ 0
    rw [hself, hmix]
    by_cases hr : r₁ < r₂
    · have hprod := mul_le_mul (by linarith : -v₁ ≤ r₁) (by linarith : -v₂ ≤ h₂) (by linarith) hr₁
      nlinarith
    · by_cases hh : h₁ < h₂
      · have hprod := mul_le_mul (by linarith : -v₁ ≤ h₁) (by linarith : -v₂ ≤ r₂) (by linarith) hh₁
        nlinarith
      · push Not at hr hh
        have hs : r₁ + h₁ + v₁ < r₂ + h₂ + v₂ := by
          by_contra h; push Not at h; apply heff
          simp only [mem_blownUpSurfaceEffCone, Prod.fst_sub, Prod.snd_sub]
          exact ⟨by linarith, by linarith, by linarith⟩
        let a := r₁ + v₁; let b := h₁ + v₁; let c := -v₁
        let a' := r₂ + v₂; let b' := h₂ + v₂; let c' := -v₂
        have hid : 2 * (r₂ * h₁ + r₁ * h₂ - v₂ * v₁) - (2 * r₁ * h₁ - v₁ ^ 2) =
            2 * (a' - a) * b + 2 * a * b' + 2 * a * c' + 2 * b * c' +
            2 * c * ((a' + b' + c') - (a + b + c)) + c * c := by
          simp only [a, b, c, a', b', c']; ring
        have ha' : a ≤ a' := by linarith
        have hb' : b ≤ b' := by linarith
        have hs' : a + b + c ≤ a' + b' + c' := by linarith
        nlinarith
private lemma prod_erase_update_self {d : ℕ} (x : Fin d → ℝ × ℝ) (i : Fin d) (v : ℝ × ℝ) :
    ∏ j ∈ Finset.univ.erase i, (Function.update x i v j).1 =
      ∏ j ∈ Finset.univ.erase i, (x j).1 :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private lemma prod_erase_update_ne {d : ℕ} (x : Fin d → ℝ × ℝ) {i k : Fin d} (hi : i ≠ k)
    (v : ℝ × ℝ) :
    ∏ j ∈ Finset.univ.erase i, (Function.update x k v j).1 =
      v.1 * ∏ j ∈ (Finset.univ.erase i).erase k, (x j).1 := by
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase _ _ hk_mem, Function.update_self]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
/-- The multilinear intersection form `∑ i, (x i).2 * ∏_{j ≠ i} (x j).1` on `ℙ^{d-1}_ℤ`. -/
def projectiveSpaceInter (d : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ ℝ × ℝ) ℝ where
  toFun x := ∑ i : Fin d, (x i).2 * ∏ j ∈ Finset.univ.erase i, (x j).1
  map_update_add' x k a b := by
    have hdec : ‹DecidableEq (Fin d)› = instDecidableEqFin d := Subsingleton.elim _ _; subst hdec
    simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · subst hi; rw [Function.update_self, Function.update_self, Function.update_self, Prod.snd_add,
        prod_erase_update_self, prod_erase_update_self, prod_erase_update_self]; ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi,
        prod_erase_update_ne x hi, prod_erase_update_ne x hi, prod_erase_update_ne x hi,
        Prod.fst_add]; ring
  map_update_smul' x k c a := by
    have hdec : ‹DecidableEq (Fin d)› = instDecidableEqFin d := Subsingleton.elim _ _; subst hdec
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · subst hi; rw [Function.update_self, Function.update_self, Prod.smul_snd, smul_eq_mul,
        prod_erase_update_self, prod_erase_update_self]; ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi,
        prod_erase_update_ne x hi, prod_erase_update_ne x hi, Prod.smul_fst, smul_eq_mul]; ring
@[simp] theorem projectiveSpaceInter_apply (d : ℕ) (x : Fin d → ℝ × ℝ) :
    projectiveSpaceInter d x = ∑ i : Fin d, (x i).2 * ∏ j ∈ Finset.univ.erase i, (x j).1 := by
  unfold projectiveSpaceInter; rfl
/-- The nonnegative quadrant cone `{(r, h) | 0 ≤ r ∧ 0 ≤ h}` on `ℝ × ℝ`. -/
def nonnegPairCone : PointedCone ℝ (ℝ × ℝ) where
  carrier := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 }
  zero_mem' := ⟨le_refl 0, le_refl 0⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨add_nonneg h1 h3, add_nonneg h2 h4⟩
  smul_mem' := fun ⟨_, hc⟩ _ ⟨h1, h2⟩ ↦ ⟨mul_nonneg hc h1, mul_nonneg hc h2⟩
@[simp] theorem mem_nonnegPairCone (p : ℝ × ℝ) : p ∈ nonnegPairCone ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl
private lemma real_eq_max_sub (r : ℝ) : r = max r 0 - max (-r) 0 := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
/-- The arithmetic projective space intersection system of arbitrary dimension `d ≥ 2`. -/
def projectiveSpaceCone (d : ℕ) (hd : 2 ≤ d) : ArithIntersectionCone d (ℝ × ℝ) where
  hd := by omega
  inter := projectiveSpaceInter d
  inter_symm := fun σ x ↦ by
    simp only [projectiveSpaceInter_apply, Function.comp_apply]
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_; congr 1
    refine Finset.prod_nbij (fun j ↦ σ j) (fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact fun h ↦ hj (σ.injective h)) (fun _ _ _ _ h ↦ σ.injective h) (fun k hk ↦ by
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact ⟨σ.symm k, Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h ↦ hk (by simpa using congrArg σ h), Finset.mem_univ _⟩), σ.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  nefCone := nonnegPairCone
  effCone := nonnegPairCone
  nef_le_eff := le_refl _
  inter_nef_nonneg := fun x hx ↦ by
    simp only [projectiveSpaceInter_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i).2 (Finset.prod_nonneg fun j _ ↦ (hx j).1)
  inter_mono_slot := fun x i y hx hy ↦ by
    have hdiff : projectiveSpaceInter d (Function.update x i y) - projectiveSpaceInter d x =
        projectiveSpaceInter d (Function.update x i (y - x i)) := by
      conv_lhs => rw [show y = x i + (y - x i) by abel,
        (projectiveSpaceInter d).map_update_add, Function.update_eq_self]
      ring
    have hnn : 0 ≤ projectiveSpaceInter d (Function.update x i (y - x i)) := by
      simp only [projectiveSpaceInter_apply]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ ?_)
      · by_cases hk : k = i
        · subst hk; simpa using hy.2
        · rw [Function.update_of_ne hk]; exact (hx k hk).2
      · by_cases hj : j = i
        · subst hj; simpa using hy.1
        · rw [Function.update_of_ne hj]; exact (hx j hj).1
    linarith
  nef_directed := fun {L A₁ A₂} hA₁ _ hLA₁ hLA₂ ↦
    ⟨(max A₁.1 A₂.1, max A₁.2 A₂.2),
      ⟨le_trans hA₁.1 (le_max_left _ _), le_trans hA₁.2 (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_left _ _), sub_nonneg.mpr (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_right _ _), sub_nonneg.mpr (le_max_right _ _)⟩,
      ⟨sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.1) (sub_nonneg.mp hLA₂.1)),
       sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.2) (sub_nonneg.mp hLA₂.2))⟩⟩
  exists_nef_sub := fun p ↦
    ⟨(max p.1 0, max p.2 0), ⟨le_max_right _ _, le_max_right _ _⟩,
      (max (-p.1) 0, max (-p.2) 0), ⟨le_max_right _ _, le_max_right _ _⟩,
      Prod.ext (real_eq_max_sub p.1) (real_eq_max_sub p.2)⟩
private lemma bernoulli_sub_pow (n : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ n - (n : ℝ) * b * a ^ (n - 1) ≤ (a - b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢; have ha : 0 ≤ a := le_trans hb hba
      have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hba)
      have hrem : (a - b) * (a ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * b * a ^ m) -
          (a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * b * a ^ (m + 1)) =
          ((m + 1 : ℕ) : ℝ) * b ^ 2 * a ^ m := by push_cast; ring
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * b ^ 2 * a ^ m := by positivity
      rw [show (a - b) ^ (m + 2) = (a - b) * (a - b) ^ (m + 1) by ring]; linarith
/-- Arithmetic projective spaces of all dimensions `d ≥ 2` satisfy the Yuan--Siu inequality. -/
theorem hasYuanSiu_projectiveSpaceCone (d : ℕ) (hd : 2 ≤ d) :
    (projectiveSpaceCone d hd).HasYuanSiu := by
  rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ⟨hr₁, hh₁⟩ ⟨hr₂, hh₂⟩
  have hself : ∀ r h : ℝ,
      (projectiveSpaceCone d hd).selfInter (r, h) = (d : ℝ) * h * r ^ (d - 1) := fun r h ↦ by
    simp only [ArithIntersectionCone.selfInter_apply, projectiveSpaceCone,
      projectiveSpaceInter_apply, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]; ring
  have hmix : (projectiveSpaceCone d hd).mixedPair (r₁, h₁) (r₂, h₂) =
      h₂ * r₁ ^ (d - 1) + ((d - 1 : ℕ) : ℝ) * h₁ * r₂ * r₁ ^ (d - 2) := by
    simp only [ArithIntersectionCone.mixedPair_apply, projectiveSpaceCone,
      projectiveSpaceInter_apply]
    let i0 : Fin d := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Function.update_self,
      prod_erase_update_self, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; congr 1
    have hterm : ∀ i ∈ Finset.univ.erase i0,
        (Function.update (fun _ : Fin d ↦ (r₁, h₁)) i0 (r₂, h₂) i).2 *
        ∏ j ∈ Finset.univ.erase i, (Function.update (fun _ : Fin d ↦ (r₁, h₁)) i0 (r₂, h₂) j).1 =
        h₁ * (r₂ * r₁ ^ (d - 2)) := fun i hi ↦ by
      have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
      have hi0_mem : i0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [Function.update_of_ne hne, prod_erase_update_ne _ hne, Finset.prod_const,
        Finset.card_erase_of_mem hi0_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [hself r₁ h₁, hmix]
  by_cases hcond : r₂ ≤ r₁ ∧ h₂ ≤ h₁
  · rw [(projectiveSpaceCone d hd).arakelovVol_of_nef
      ⟨sub_nonneg.mpr hcond.1, sub_nonneg.mpr hcond.2⟩]
    change _ ≤ (projectiveSpaceCone d hd).selfInter (r₁ - r₂, h₁ - h₂)
    rw [hself (r₁ - r₂) (h₁ - h₂)]
    have hbern := bernoulli_sub_pow (d - 1) hr₂ hcond.1
    rw [show d - 1 - 1 = d - 2 by omega] at hbern
    have hmul := mul_le_mul_of_nonneg_left hbern
      (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hcond.2))
    have hrem : 0 ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) * h₂ * r₂ * r₁ ^ (d - 2) := by positivity
    linarith
  · refine le_trans ?_ ((projectiveSpaceCone d hd).arakelovVol_nonneg _)
    rcases le_or_gt h₁ h₂ with hh | hh
    · have h1 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (sub_nonpos.mpr hh))
        (pow_nonneg hr₁ (d - 1))
      have h2 : 0 ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) * h₁ * r₂ * r₁ ^ (d - 2) := by positivity
      linarith
    · have hr : r₁ < r₂ := by by_contra h; push Not at h; exact hcond ⟨h, hh.le⟩
      have hd1_ge : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
      have hcmp : (h₁ - h₂) * r₁ ≤ ((d - 1 : ℕ) : ℝ) * h₁ * r₂ := by
        have h1 := mul_le_mul_of_nonneg_right (by linarith : h₁ - h₂ ≤ h₁) hr₁
        have h2 := mul_le_mul_of_nonneg_left hr.le hh₁
        have h3 := le_mul_of_one_le_left (mul_nonneg hh₁ hr₂) hd1_ge; linarith
      have hmul := mul_le_mul_of_nonneg_left hcmp
        (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hr₁ (d - 2)))
      have hpow : r₁ ^ (d - 1) = r₁ * r₁ ^ (d - 2) := by
        rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
      rw [hpow]; linarith
/-- The nonnegative ray `{r : ℝ | 0 ≤ r}` as a pointed cone in `ℝ`. -/
def nonnegRealCone : PointedCone ℝ ℝ where
  carrier := { r : ℝ | 0 ≤ r }
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; exact add_nonneg hx hy
  smul_mem' := fun ⟨_, hc⟩ _ hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; exact mul_nonneg hc hx
@[simp] theorem mem_nonnegRealCone (r : ℝ) :
    r ∈ nonnegRealCone ↔ 0 ≤ r := by unfold nonnegRealCone; simp
/-- The 1-dimensional arithmetic point system `Spec ℤ` (`d = 1`, `E = ℝ`). -/
def arithPointCone : ArithIntersectionCone 1 ℝ where
  hd := le_refl 1
  inter :=
    { toFun := fun x ↦ x 0
      map_update_add' := fun x i a b ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _; simp
      map_update_smul' := fun x i c a ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _; simp }
  inter_symm := fun σ x ↦ by simp [Subsingleton.elim (σ 0) 0]
  nefCone := nonnegRealCone
  effCone := nonnegRealCone
  nef_le_eff := le_refl _
  inter_nef_nonneg := fun x hx ↦ (mem_nonnegRealCone _).mp (hx 0)
  inter_mono_slot := fun x i y _ hy ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa using sub_nonneg.mp ((mem_nonnegRealCone _).mp hy)
  nef_directed := fun {L A₁ A₂} hA₁ _ hLA₁ hLA₂ ↦ by
    simp only [mem_nonnegRealCone] at hA₁ hLA₁ hLA₂ ⊢
    exact ⟨max A₁ A₂, le_trans hA₁ (le_max_left _ _), sub_nonneg.mpr (le_max_left _ _),
      sub_nonneg.mpr (le_max_right _ _),
      sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁) (sub_nonneg.mp hLA₂))⟩
  exists_nef_sub := fun r ↦ by
    simp only [mem_nonnegRealCone]
    exact ⟨max r 0, le_max_right _ _, max (-r) 0, le_max_right _ _, real_eq_max_sub r⟩
/-- `arithPointCone` satisfies the Yuan--Siu inequality. -/
theorem hasYuanSiu_arithPointCone : arithPointCone.HasYuanSiu := by
  intro a b _ _
  have hself : ∀ r : ℝ, arithPointCone.selfInter r = r := fun _ ↦ by simp [arithPointCone]
  have hmix : arithPointCone.mixedPair a b = b := by
    have h0 : (⟨0, arithPointCone.hd⟩ : Fin 1) = 0 := rfl; simp [arithPointCone, h0]
  rw [hself a, hmix, Nat.cast_one, one_mul]
  by_cases hba : b ≤ a
  · rw [arithPointCone.arakelovVol_of_nef ((mem_nonnegRealCone _).mpr (sub_nonneg.mpr hba)),
      hself]
  · exact le_trans (by linarith) (arithPointCone.arakelovVol_nonneg _)
/-- Positive-definite Euclidean system on `ℝ × ℝ` (`inter (r₁, h₁) (r₂, h₂) = r₁ r₂ + h₁ h₂`),
satisfying every axiom of `ArithIntersectionCone` while violating `HasYuanSiu`. -/
def euclideanCone : ArithIntersectionCone 2 (ℝ × ℝ) where
  hd := by omega
  inter :=
    { toFun := fun x ↦ (x 0).1 * (x 1).1 + (x 0).2 * (x 1).2
      map_update_add' := fun x i a b ↦ by
        have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec; rcases fin2_cases i with rfl | rfl <;> simp <;> ring
      map_update_smul' := fun x i c a ↦ by
        have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec; rcases fin2_cases i with rfl | rfl <;> simp <;> ring }
  inter_symm := fun σ x ↦ by
    rcases fin2_perm_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [MultilinearMap.coe_mk, Function.comp_apply, h0, h1]
    · simp only [MultilinearMap.coe_mk, Function.comp_apply, h0, h1]; ring
  nefCone := nonnegPairCone
  effCone := nonnegPairCone
  nef_le_eff := le_refl _
  inter_nef_nonneg := fun x hx ↦
    add_nonneg (mul_nonneg (hx 0).1 (hx 1).1) (mul_nonneg (hx 0).2 (hx 1).2)
  inter_mono_slot := fun x i y hx hy ↦ by
    rcases fin2_cases i with rfl | rfl
    · have hx1 := hx 1 (by decide)
      simp only [MultilinearMap.coe_mk, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      nlinarith [hx1.1, hx1.2, sub_nonneg.mp hy.1, sub_nonneg.mp hy.2]
    · have hx0 := hx 0 (by decide)
      simp only [MultilinearMap.coe_mk, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      nlinarith [hx0.1, hx0.2, sub_nonneg.mp hy.1, sub_nonneg.mp hy.2]
  nef_directed := (projectiveSpaceCone 2 (le_refl 2)).nef_directed
  exists_nef_sub := (projectiveSpaceCone 2 (le_refl 2)).exists_nef_sub
/-- Sharpness witness: `HasYuanSiu` is genuinely independent of `ArithIntersectionCone`. -/
theorem not_hasYuanSiu_euclideanCone : ¬ euclideanCone.HasYuanSiu := by
  intro hSiu
  have h := hSiu (1, 0) (0, 1) ⟨zero_le_one, le_refl 0⟩ ⟨le_refl 0, zero_le_one⟩
  have hvol : euclideanCone.arakelovVol ((1, 0) - (0, 1)) = 0 := by
    rw [euclideanCone.arakelovVol_eq_sSup]
    have hempty : { r : ℝ | ∃ A ∈ euclideanCone.nefCone,
        euclideanCone.EffLe A ((1, 0) - (0, 1)) ∧ r = euclideanCone.selfInter A } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro ⟨a, b⟩ ⟨_, hb⟩ hle _; have h2 := hle.2; simp only [Prod.snd_sub] at h2; linarith
    rw [hempty, Real.sSup_empty]
  have h0 : (⟨0, euclideanCone.hd⟩ : Fin 2) = 0 := rfl
  have hself : euclideanCone.selfInter (1, 0) = 1 := by simp [euclideanCone]
  have hmix : euclideanCone.mixedPair (1, 0) (0, 1) = 0 := by simp [euclideanCone, h0]
  rw [hvol, hself, hmix] at h; norm_num at h
/-- Sharpness witness: nonnegativity on the nef cone (`inter_nef_nonneg`) is independent of
multilinearity and symmetry. -/
theorem exists_symmetric_multilinear_not_nef_nonneg :
    ∃ (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ ℝ) ℝ),
      (∀ (σ : Equiv.Perm (Fin 1)) (x : Fin 1 → ℝ), f (x ∘ σ) = f x) ∧
      ¬ (∀ x : Fin 1 → ℝ, (∀ i, x i ∈ arithPointCone.nefCone) → 0 ≤ f x) := by
  refine ⟨-arithPointCone.inter, fun σ x ↦ by simp [arithPointCone.inter_symm σ x], fun h ↦ ?_⟩
  have h1 := h (fun _ ↦ 1) (fun _ ↦ (mem_nonnegRealCone 1).mpr zero_le_one)
  simp [arithPointCone] at h1; norm_num at h1

end ConcreteModels

end PaperLib.AlgebraicGeometry.Arakelov
