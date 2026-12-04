module

public import Mathlib.GroupTheory.Commutator.Basic
public import PaperLib.GroupTheory.Geometric.DehnFunction.Basic
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension

import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retraction Monotonicity, Direct Product Dehn Functions, and Coabelian Subgroups

This module establishes three fundamental structural theorems for Dehn functions of finitely
presented groups and coabelian subgroups:

1. **Retraction monotonicity (Brick, 1993)**: if $H$ is a finitely presented retract of a finitely
   presented group $G$ (meaning there exist homomorphisms $\iota : H \to G$ and $\sigma : G \to H$
   with $\sigma \circ \iota = \mathrm{id}_H$, in particular for a subgroup $H \le G$ with a
   group-theoretic retraction $\sigma : G \to H$), then $\delta_H \preccurlyeq \delta_G$
   (`PaperLib.Group.asymptoticallyDominates_dehnFunction_of_retract`,
   `PaperLib.Subgroup.asymptoticallyDominates_dehnFunction_of_retract`).
2. **Direct product Dehn function**:
   * For any two finite presentations $P_1$ of $G_1$ and $P_2$ of $G_2$, the product presentation
     $P_1 \times P_2$ satisfies
     $$\delta_{P_1 \times P_2}(n) \le \delta_{P_1}(n) + \delta_{P_2}(n) + n^2$$
     (`PaperLib.Group.Presentation.dehnFunction_prod_le`).
   * Whenever $G_1$ and $G_2$ are infinite finitely presented groups, the Dehn function of
     $G_1 \times G_2$ satisfies the quadratic lower bound $n^2 \preccurlyeq \delta_{G_1 \times G_2}$
     via an area-vs-commutator-pairing lower bound on commutators $[u_n, v_n]$ of geodesic words in
     $G_1$ and $G_2$ (`PaperLib.Group.asymptoticallyDominates_sq_dehnFunction_prod`), yielding the
     exact equivalence
     $$\delta_{G_1 \times G_2}(n) \simeq \max\bigl(n^2,\, \delta_{G_1}(n),\, \delta_{G_2}(n)\bigr)$$
     (`PaperLib.Group.dehnFunction_prod_asymptoticallyEquivalent`).
   * By induction, for any $k \ge 2$ infinite finitely presented groups $G_1, \ldots, G_k$,
     $$\delta_{\prod_{i=1}^k G_i}(n) \simeq \max\bigl(n^2,\, \max_i \delta_{G_i}(n)\bigr)$$
     (`PaperLib.Group.dehnFunction_pi_asymptoticallyEquivalent`).
3. **Coabelian subgroups**: a subgroup $H \le G$ is **coabelian** (`PaperLib.Subgroup.IsCoabelian`)
   iff $[G, G] \le H$, equivalently $H \trianglelefteq G$ and $G / H$ is abelian
   (`PaperLib.Subgroup.isCoabelian_iff_normal_and_comm`).

## Main definitions

* `PaperLib.Subgroup.IsRetraction`: group-theoretic retraction onto a subgroup $H \le G$.
* `PaperLib.Subgroup.IsCoabelian`: coabelian subgroup ($[G, G] \le H$).

## Main results

* `PaperLib.Group.asymptoticallyDominates_dehnFunction_of_retract`,
  `PaperLib.Subgroup.asymptoticallyDominates_dehnFunction_of_retract`: Brick's retraction lemma
  $\delta_H \preccurlyeq \delta_G$.
* `PaperLib.Group.Presentation.dehnFunction_prod_le`,
  `PaperLib.Group.asymptoticallyDominates_dehnFunction_prod_upper`,
  `PaperLib.Group.asymptoticallyDominates_sq_dehnFunction_prod`,
  `PaperLib.Group.dehnFunction_prod_asymptoticallyEquivalent`,
  `PaperLib.Group.dehnFunction_pi_asymptoticallyEquivalent`,
  `PaperLib.Group.asymptoticallyDominates_dehnFunction_pi_of_pairs`:
  Dehn function of finite direct products.
* `PaperLib.Subgroup.isCoabelian_iff_normal_and_comm`,
  `PaperLib.Subgroup.isCoabelian_ker_of_commGroup`,
  `PaperLib.Subgroup.isCoabelian_ker_of_addCommGroup`: characterization of coabelian subgroups.

## References

* S. G. Brick, *On Dehn functions and products of groups*, Trans. Amer. Math. Soc. **335** (1993),
  no. 1, 369–384. `doi:10.1090/s0002-9947-1993-1102884-1`
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, Berlin, 1999.
  `doi:10.1007/978-3-662-12494-9`, ISBN `978-3-642-08399-0`
* R. Kropholler and C. Llosa Isenrich, *Dehn functions of coabelian subgroups of direct products
  of groups*, J. Lond. Math. Soc. (2) **107** (2023), no. 1, 123–152.
  `doi:10.1112/jlms.12682`
-/

public section

namespace PaperLib

open scoped commutatorElement

/-! ### 1. Group-Theoretic Retractions and Retraction Monotonicity -/

section Retraction

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism $\sigma : G \to H$ is a **group-theoretic retraction** onto a subgroup
$H \le G$ if $\sigma(h) = h$ for every $h \in H$. -/
@[expose]
def Subgroup.IsRetraction (H : Subgroup G) (σ : G →* H) : Prop :=
  ∀ h : H, σ h.1 = h

/-- Unfolding lemma for `PaperLib.Subgroup.IsRetraction`. -/
lemma Subgroup.isRetraction_def (H : Subgroup G) (σ : G →* H) :
    Subgroup.IsRetraction H σ = (∀ h : H, σ h.1 = h) := rfl

/-- Characterization lemma for `PaperLib.Subgroup.IsRetraction`. -/
@[grind =]
lemma Subgroup.isRetraction_iff {H : Subgroup G} {σ : G →* H} :
    Subgroup.IsRetraction H σ ↔ ∀ h : H, σ h.1 = h := Iff.rfl

/-- `PaperLib.Subgroup.IsRetraction` is equivalent to `σ.comp H.subtype = MonoidHom.id H`. -/
lemma Subgroup.isRetraction_iff_comp {H : Subgroup G} {σ : G →* H} :
    Subgroup.IsRetraction H σ ↔ σ.comp H.subtype = MonoidHom.id H :=
  ⟨fun h ↦ MonoidHom.ext h, fun h x ↦ DFunLike.congr_fun h x⟩

/-- **Brick's Retraction Lemma (homomorphism form)**: if `ι : H →* G` and `σ : G →* H` satisfy
`σ.comp ι = MonoidHom.id H`, and `G`, `H` are finitely presented, then
$\delta_H \preccurlyeq \delta_G$. -/
theorem Group.asymptoticallyDominates_dehnFunction_of_retract
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H]
    {ι : H →* G} {σ : G →* H} (hret : σ.comp ι = MonoidHom.id H) :
    Group.AsymptoticallyDominates (Group.dehnFunction H) (Group.dehnFunction G) := by
  rw [Group.dehnFunction_def H, Group.dehnFunction_def G]
  exact Group.Presentation.asymptoticallyDominates_dehnFunction_of_retract
    (Group.defaultPresentation H) (Group.defaultPresentation G)
    (Group.finite_defaultPresentation_rel G) hret

/-- **Brick's Retraction Lemma (subgroup form)**: if `H ≤ G` is finitely presented, `G` is finitely
presented, and `σ : G →* H` is a group-theoretic retraction, then
$\delta_H \preccurlyeq \delta_G$. -/
theorem Subgroup.asymptoticallyDominates_dehnFunction_of_retract
    [Group.IsFinitelyPresented G] {H : Subgroup G} [Group.IsFinitelyPresented H]
    {σ : G →* H} (hσ : Subgroup.IsRetraction H σ) :
    Group.AsymptoticallyDominates (Group.dehnFunction H) (Group.dehnFunction G) :=
  Group.asymptoticallyDominates_dehnFunction_of_retract
    (Subgroup.isRetraction_iff_comp.mp hσ)

end Retraction

/-! ### 2. Direct Product Presentation Upper Bound -/

section ProductUpperBound

variable {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]

/-- Splitting a list of signed generators over `ι₁ ⊕ ι₂` into its left part and right part. -/
private def splitLeft (L : List ((ι₁ ⊕ ι₂) × Bool)) : List (ι₁ × Bool) :=
  L.filterMap fun p ↦ match p with
    | (Sum.inl a, b) => some (a, b)
    | (Sum.inr _, _) => none

private def splitRight (L : List ((ι₁ ⊕ ι₂) × Bool)) : List (ι₂ × Bool) :=
  L.filterMap fun p ↦ match p with
    | (Sum.inl _, _) => none
    | (Sum.inr c, b) => some (c, b)

private lemma splitLeft_length_add_splitRight_length (L : List ((ι₁ ⊕ ι₂) × Bool)) :
    (splitLeft L).length + (splitRight L).length = L.length := by
  induction L with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a | c, b⟩
    · have h1 : splitLeft ((Sum.inl a, b) :: tl) = (a, b) :: splitLeft tl := rfl
      have h2 : splitRight ((Sum.inl a, b) :: tl) = splitRight tl := rfl
      rw [h1, h2, List.length_cons, List.length_cons]; omega
    · have h1 : splitLeft ((Sum.inr c, b) :: tl) = splitLeft tl := rfl
      have h2 : splitRight ((Sum.inr c, b) :: tl) = (c, b) :: splitRight tl := rfl
      rw [h1, h2, List.length_cons, List.length_cons]; omega

/-- The commutator of a single signed left letter and a single signed right letter has area `≤ 1`
in `PresentedGroup.prodRelators R₁ R₂`. -/
private lemma enatRelatorArea_comm_single (R₁ : Set (FreeGroup ι₁)) (R₂ : Set (FreeGroup ι₂))
    (a : ι₁) (b₁ : Bool) (c : ι₂) (b₂ : Bool) :
    FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
      (FreeGroup.mk [(Sum.inr c, b₂)] * FreeGroup.mk [(Sum.inl a, b₁)] *
        (FreeGroup.mk [(Sum.inl a, b₁)] * FreeGroup.mk [(Sum.inr c, b₂)])⁻¹) ≤ 1 := by
  have hmem : ⁅FreeGroup.of (Sum.inl a : ι₁ ⊕ ι₂), FreeGroup.of (Sum.inr c : ι₁ ⊕ ι₂)⁆ ∈
      PresentedGroup.prodRelators R₁ R₂ :=
    PresentedGroup.mem_prodRelators_iff.mpr (Or.inr ⟨a, c, rfl⟩)
  have h1 : FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
      ⁅FreeGroup.of (Sum.inl a : ι₁ ⊕ ι₂), FreeGroup.of (Sum.inr c : ι₁ ⊕ ι₂)⁆ ≤ 1 :=
    FreeGroup.enatRelatorArea_le_one_of_mem hmem
  set x : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.of (Sum.inl a)
  set y : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.of (Sum.inr c)
  have hcomm : ⁅x, y⁆ = x * y * x⁻¹ * y⁻¹ := rfl
  cases b₁ <;> cases b₂
  · change FreeGroup.enatRelatorArea _ (y⁻¹ * x⁻¹ * (x⁻¹ * y⁻¹)⁻¹) ≤ 1
    have heq : y⁻¹ * x⁻¹ * (x⁻¹ * y⁻¹)⁻¹ = (y⁻¹ * x⁻¹) * ⁅x, y⁆⁻¹ * (y⁻¹ * x⁻¹)⁻¹ := by
      rw [hcomm]; group
    rw [heq, FreeGroup.enatRelatorArea_conj, FreeGroup.enatRelatorArea_inv]; exact h1
  · change FreeGroup.enatRelatorArea _ (y * x⁻¹ * (x⁻¹ * y)⁻¹) ≤ 1
    have heq : y * x⁻¹ * (x⁻¹ * y)⁻¹ = x⁻¹ * ⁅x, y⁆ * x := by
      rw [hcomm]; group
    rw [heq, FreeGroup.enatRelatorArea_inv_conj]; exact h1
  · change FreeGroup.enatRelatorArea _ (y⁻¹ * x * (x * y⁻¹)⁻¹) ≤ 1
    have heq : y⁻¹ * x * (x * y⁻¹)⁻¹ = y⁻¹ * ⁅x, y⁆ * y := by
      rw [hcomm]; group
    rw [heq, FreeGroup.enatRelatorArea_inv_conj]; exact h1
  · change FreeGroup.enatRelatorArea _ (y * x * (x * y)⁻¹) ≤ 1
    have heq : y * x * (x * y)⁻¹ = ⁅x, y⁆⁻¹ := by
      rw [hcomm]; group
    rw [heq, FreeGroup.enatRelatorArea_inv]; exact h1

/-- Pushing a single signed right letter past a list of left letters costs at most `L₁.length`
commutator relators. -/
private lemma enatRelatorArea_push_right_past_left
    (R₁ : Set (FreeGroup ι₁)) (R₂ : Set (FreeGroup ι₂))
    (c : ι₂) (b₂ : Bool) (L₁ : List (ι₁ × Bool)) :
    FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
      (FreeGroup.mk [(Sum.inr c, b₂)] * FreeGroup.map Sum.inl (FreeGroup.mk L₁) *
        (FreeGroup.map Sum.inl (FreeGroup.mk L₁) * FreeGroup.mk [(Sum.inr c, b₂)])⁻¹) ≤
      (L₁.length : ℕ∞) := by
  induction L₁ with
  | nil =>
    set r : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(Sum.inr c, b₂)]
    have heq : r * FreeGroup.map Sum.inl (FreeGroup.mk []) *
        (FreeGroup.map Sum.inl (FreeGroup.mk []) * r)⁻¹ = 1 := by
      change r * FreeGroup.map Sum.inl 1 * (FreeGroup.map Sum.inl 1 * r)⁻¹ = 1
      rw [map_one]; group
    rw [heq, FreeGroup.enatRelatorArea_one]; exact bot_le
  | cons p tl ih =>
    rcases p with ⟨a, b₁⟩
    set r : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(Sum.inr c, b₂)]
    set x : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(Sum.inl a, b₁)]
    set u : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.map Sum.inl (FreeGroup.mk tl)
    have hmap : FreeGroup.map (Sum.inl : ι₁ → ι₁ ⊕ ι₂) (FreeGroup.mk ((a, b₁) :: tl)) = x * u := by
      change FreeGroup.map Sum.inl (FreeGroup.mk [(a, b₁)] * FreeGroup.mk tl) = x * u
      rw [map_mul]
      cases b₁ <;> rfl
    rw [hmap]
    have hsplit : r * (x * u) * (x * u * r)⁻¹ =
        (r * x * (x * r)⁻¹) * (x * (r * u * (u * r)⁻¹) * x⁻¹) := by group
    rw [hsplit]
    have h1 := enatRelatorArea_comm_single R₁ R₂ a b₁ c b₂
    have h2 : FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
        (x * (r * u * (u * r)⁻¹) * x⁻¹) ≤ (tl.length : ℕ∞) := by
      rw [FreeGroup.enatRelatorArea_conj]; exact ih
    have hle := (FreeGroup.enatRelatorArea_mul_le _ _ _).trans (add_le_add h1 h2)
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hle

/-- Reordering any signed word `L` over `ι₁ ⊕ ι₂` into `(splitLeft L) * (splitRight L)` has area
at most `(splitLeft L).length * (splitRight L).length`. -/
private lemma enatRelatorArea_split_prod
    (R₁ : Set (FreeGroup ι₁)) (R₂ : Set (FreeGroup ι₂)) (L : List ((ι₁ ⊕ ι₂) × Bool)) :
    FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
      (FreeGroup.mk L *
        (FreeGroup.map Sum.inl (FreeGroup.mk (splitLeft L)) *
          FreeGroup.map Sum.inr (FreeGroup.mk (splitRight L)))⁻¹) ≤
      (((splitLeft L).length * (splitRight L).length : ℕ) : ℕ∞) := by
  induction L with
  | nil =>
    change FreeGroup.enatRelatorArea _
      (1 * (FreeGroup.map Sum.inl 1 * FreeGroup.map Sum.inr 1)⁻¹) ≤ 0
    simp only [map_one, mul_one, inv_one, FreeGroup.enatRelatorArea_one, le_refl]
  | cons p tl ih =>
    rcases p with ⟨a | c, b⟩
    · have hsl : splitLeft ((Sum.inl a, b) :: tl) = (a, b) :: splitLeft tl := rfl
      have hsr : splitRight ((Sum.inl a, b) :: tl) = splitRight tl := rfl
      rw [hsl, hsr]
      set x : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(Sum.inl a, b)]
      set w : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk tl
      set u : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.map Sum.inl (FreeGroup.mk (splitLeft tl))
      set v : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.map Sum.inr (FreeGroup.mk (splitRight tl))
      have hL : FreeGroup.mk ((Sum.inl a, b) :: tl) = x * w := rfl
      have hu : FreeGroup.map (Sum.inl : ι₁ → ι₁ ⊕ ι₂) (FreeGroup.mk ((a, b) :: splitLeft tl)) =
          x * u := by
        change FreeGroup.map Sum.inl (FreeGroup.mk [(a, b)] * FreeGroup.mk (splitLeft tl)) = x * u
        rw [map_mul]; cases b <;> rfl
      rw [hL, hu]
      have hconj : x * w * (x * u * v)⁻¹ = x * (w * (u * v)⁻¹) * x⁻¹ := by group
      rw [hconj, FreeGroup.enatRelatorArea_conj]
      refine ih.trans (Nat.cast_le.mpr ?_)
      simp only [List.length_cons]
      nlinarith
    · have hsl : splitLeft ((Sum.inr c, b) :: tl) = splitLeft tl := rfl
      have hsr : splitRight ((Sum.inr c, b) :: tl) = (c, b) :: splitRight tl := rfl
      rw [hsl, hsr]
      set y : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(Sum.inr c, b)]
      set w : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk tl
      set u : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.map Sum.inl (FreeGroup.mk (splitLeft tl))
      set v : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.map Sum.inr (FreeGroup.mk (splitRight tl))
      have hL : FreeGroup.mk ((Sum.inr c, b) :: tl) = y * w := rfl
      have hv : FreeGroup.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂) (FreeGroup.mk ((c, b) :: splitRight tl)) =
          y * v := by
        change FreeGroup.map Sum.inr (FreeGroup.mk [(c, b)] * FreeGroup.mk (splitRight tl)) = y * v
        rw [map_mul]; cases b <;> rfl
      rw [hL, hv]
      have hsplit : y * w * (u * (y * v))⁻¹ =
          (y * (w * (u * v)⁻¹) * y⁻¹) * (y * u * (u * y)⁻¹) := by group
      rw [hsplit]
      have hpush := enatRelatorArea_push_right_past_left R₁ R₂ c b (splitLeft tl)
      have h1 : FreeGroup.enatRelatorArea (PresentedGroup.prodRelators R₁ R₂)
          (y * (w * (u * v)⁻¹) * y⁻¹) ≤
          (((splitLeft tl).length * (splitRight tl).length : ℕ) : ℕ∞) := by
        rw [FreeGroup.enatRelatorArea_conj]; exact ih
      have hle := (FreeGroup.enatRelatorArea_mul_le _ _ _).trans (add_le_add h1 hpush)
      refine hle.trans_eq ?_
      simp only [List.length_cons, Nat.mul_succ, Nat.cast_add, Nat.cast_mul]

/-- **Direct product upper bound on presentations**: for any presentations `P₁` of `G₁` and `P₂` of
`G₂` on finite generating sets, the product presentation `P₁.prod P₂` satisfies
$$\delta_{P_1 \times P_2}(n) \le \delta_{P_1}(n) + \delta_{P_2}(n) + n^2.$$ -/
theorem Group.Presentation.dehnFunction_prod_le [Finite ι₁] [Finite ι₂]
    (P₁ : Group.Presentation G₁ ι₁) (P₂ : Group.Presentation G₂ ι₂) (n : ℕ) :
    Group.Presentation.dehnFunction (P₁.prod P₂) n ≤
      Group.Presentation.dehnFunction P₁ n + Group.Presentation.dehnFunction P₂ n + n ^ 2 := by
  refine Group.Presentation.dehnFunction_le_of_forall (P₁.prod P₂) fun w hw hlen ↦ ?_
  rw [← Nat.cast_le (α := ℕ∞), FreeGroup.coe_relatorArea_eq ((P₁.prod P₂).ker_lift ▸ hw)]
  obtain ⟨L, rfl, hLlen⟩ := FreeGroup.exists_mk_eq_and_length_eq_wordLength w
  let u := FreeGroup.mk (splitLeft L)
  let v := FreeGroup.mk (splitRight L)
  have hsum : (splitLeft L).length + (splitRight L).length = L.length :=
    splitLeft_length_add_splitRight_length L
  have hulen : FreeGroup.wordLength u ≤ n :=
    (FreeGroup.wordLength_mk_le _).trans (by omega)
  have hvlen : FreeGroup.wordLength v ≤ n :=
    (FreeGroup.wordLength_mk_le _).trans (by omega)
  have hsplit_area := enatRelatorArea_split_prod P₁.rel P₂.rel L
  have hprod_rel : (P₁.prod P₂).rel = PresentedGroup.prodRelators P₁.rel P₂.rel :=
    Group.Presentation.prod_rel P₁ P₂
  have hker_uv : P₁.lift u = 1 ∧ P₂.lift v = 1 := by
    have heq : ∀ M : List ((ι₁ ⊕ ι₂) × Bool),
        (P₁.prod P₂).lift (FreeGroup.mk M) =
          (P₁.lift (FreeGroup.mk (splitLeft M)), P₂.lift (FreeGroup.mk (splitRight M))) := by
      intro M
      induction M with
      | nil =>
        change (P₁.prod P₂).lift 1 = (P₁.lift 1, P₂.lift 1)
        simp only [map_one]; rfl
      | cons p tl ih =>
        rcases p with ⟨a | c, b⟩
        · have h1 : FreeGroup.mk ((Sum.inl a, b) :: tl) =
              FreeGroup.mk [(Sum.inl a, b)] * FreeGroup.mk tl := rfl
          have h2 : FreeGroup.mk (splitLeft ((Sum.inl a, b) :: tl)) =
              FreeGroup.mk [(a, b)] * FreeGroup.mk (splitLeft tl) := rfl
          have h3 : splitRight ((Sum.inl a, b) :: tl) = splitRight tl := rfl
          rw [h1, map_mul, ih, h2, map_mul, h3]
          cases b
          · change (P₁.prod P₂).lift (FreeGroup.of (Sum.inl a))⁻¹ * _ =
              ((P₁.lift (FreeGroup.of a)⁻¹) * _, _)
            simp [Group.Presentation.prod_val_inl]
          · change (P₁.prod P₂).lift (FreeGroup.of (Sum.inl a)) * _ =
              ((P₁.lift (FreeGroup.of a)) * _, _)
            simp [Group.Presentation.prod_val_inl]
        · have h1 : FreeGroup.mk ((Sum.inr c, b) :: tl) =
              FreeGroup.mk [(Sum.inr c, b)] * FreeGroup.mk tl := rfl
          have h2 : splitLeft ((Sum.inr c, b) :: tl) = splitLeft tl := rfl
          have h3 : FreeGroup.mk (splitRight ((Sum.inr c, b) :: tl)) =
              FreeGroup.mk [(c, b)] * FreeGroup.mk (splitRight tl) := rfl
          rw [h1, map_mul, ih, h2, h3, map_mul]
          cases b
          · change (P₁.prod P₂).lift (FreeGroup.of (Sum.inr c))⁻¹ * _ =
              (_, (P₂.lift (FreeGroup.of c)⁻¹) * _)
            simp [Group.Presentation.prod_val_inr]
          · change (P₁.prod P₂).lift (FreeGroup.of (Sum.inr c)) * _ =
              (_, (P₂.lift (FreeGroup.of c)) * _)
            simp [Group.Presentation.prod_val_inr]
    have h1 := MonoidHom.mem_ker.mp hw
    rw [heq L] at h1
    exact Prod.ext_iff.mp h1
  have hu_area : FreeGroup.enatRelatorArea (P₁.prod P₂).rel (FreeGroup.map Sum.inl u) ≤
      (Group.Presentation.dehnFunction P₁ n : ℕ∞) := by
    rw [Group.Presentation.coe_dehnFunction_eq_enatDehnFunction P₁ n, hprod_rel]
    exact (FreeGroup.enatRelatorArea_map_le (FreeGroup.map Sum.inl)
      (fun r hr ↦ PresentedGroup.mem_prodRelators_iff.mpr (Or.inl (Or.inl ⟨r, hr, rfl⟩))) u).trans
      (Group.Presentation.enatRelatorArea_le_enatDehnFunction P₁
        (MonoidHom.mem_ker.mpr hker_uv.1) hulen)
  have hv_area : FreeGroup.enatRelatorArea (P₁.prod P₂).rel (FreeGroup.map Sum.inr v) ≤
      (Group.Presentation.dehnFunction P₂ n : ℕ∞) := by
    rw [Group.Presentation.coe_dehnFunction_eq_enatDehnFunction P₂ n, hprod_rel]
    exact (FreeGroup.enatRelatorArea_map_le (FreeGroup.map Sum.inr)
      (fun r hr ↦ PresentedGroup.mem_prodRelators_iff.mpr (Or.inl (Or.inr ⟨r, hr, rfl⟩))) v).trans
      (Group.Presentation.enatRelatorArea_le_enatDehnFunction P₂
        (MonoidHom.mem_ker.mpr hker_uv.2) hvlen)
  have hsq : (splitLeft L).length * (splitRight L).length ≤ n ^ 2 := by
    have h1 : (splitLeft L).length ≤ n := by omega
    have h2 : (splitRight L).length ≤ n := by omega
    calc (splitLeft L).length * (splitRight L).length ≤ n * n := Nat.mul_le_mul h1 h2
      _ = n ^ 2 := (sq n).symm
  have hdecomp : FreeGroup.mk L =
      (FreeGroup.mk L * (FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v)⁻¹) *
        (FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v) := by group
  rw [hdecomp]
  calc FreeGroup.enatRelatorArea (P₁.prod P₂).rel _
    _ ≤ FreeGroup.enatRelatorArea (P₁.prod P₂).rel
          (FreeGroup.mk L * (FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v)⁻¹) +
        (FreeGroup.enatRelatorArea (P₁.prod P₂).rel (FreeGroup.map Sum.inl u) +
          FreeGroup.enatRelatorArea (P₁.prod P₂).rel (FreeGroup.map Sum.inr v)) :=
      (FreeGroup.enatRelatorArea_mul_le _ _ _).trans
        (add_le_add_right (FreeGroup.enatRelatorArea_mul_le _ _ _) _)
    _ ≤ (n ^ 2 : ℕ∞) +
        ((Group.Presentation.dehnFunction P₁ n : ℕ∞) +
          (Group.Presentation.dehnFunction P₂ n : ℕ∞)) := by
      refine add_le_add ?_ (add_le_add hu_area hv_area)
      rw [hprod_rel]
      exact hsplit_area.trans (Nat.cast_le.mpr hsq)
    _ = ((Group.Presentation.dehnFunction P₁ n +
          Group.Presentation.dehnFunction P₂ n + n ^ 2 : ℕ) : ℕ∞) := by
      push_cast; ring

/-- Upper bound for the direct product Dehn function:
$\delta_{G_1 \times G_2} \preccurlyeq \max(n^2, \delta_{G_1}, \delta_{G_2})$. -/
theorem Group.asymptoticallyDominates_dehnFunction_prod_upper
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.AsymptoticallyDominates (Group.dehnFunction (G₁ × G₂))
      (fun n ↦ max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n))) := by
  let P₁ := Group.defaultPresentation G₁
  let P₂ := Group.defaultPresentation G₂
  have hR₁ := Group.finite_defaultPresentation_rel G₁
  have hR₂ := Group.finite_defaultPresentation_rel G₂
  have hRprod : (P₁.prod P₂).rel.Finite := by
    rw [Group.Presentation.prod_rel, PresentedGroup.prodRelators_def]
    refine ((hR₁.image _).union (hR₂.image _)).union ?_
    let α₁ := Fin (Group.defaultPresentationIndex G₁)
    let α₂ := Fin (Group.defaultPresentationIndex G₂)
    have hfin : (Set.univ : Set (α₁ × α₂)).Finite := Set.finite_univ
    refine (hfin.image fun p : α₁ × α₂ ↦
      ⁅FreeGroup.of (Sum.inl p.1 : α₁ ⊕ α₂), FreeGroup.of (Sum.inr p.2 : α₁ ⊕ α₂)⁆).subset ?_
    rintro r ⟨a, b, rfl⟩
    exact ⟨(a, b), trivial, rfl⟩
  have heq := Group.dehnFunction_asymptoticallyEquivalent (P₁.prod P₂) hRprod
  have hmono_target : Monotone (fun n ↦
      max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n))) := by
    intro a b hab
    exact max_le_max (Nat.pow_le_pow_left hab 2)
      (max_le_max (Group.dehnFunction_mono G₁ hab) (Group.dehnFunction_mono G₂ hab))
  have hdom : Group.AsymptoticallyDominates (Group.Presentation.dehnFunction (P₁.prod P₂))
      (fun n ↦ max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n))) := by
    refine Group.asymptoticallyDominates_of_linear_bound hmono_target (A := 3) (B := 1) (D := 0)
        (E := 0) (F := 0) fun n ↦ ?_
    simp only [one_mul, add_zero, zero_mul]
    have hle := Group.Presentation.dehnFunction_prod_le P₁ P₂ n
    have h1 : Group.Presentation.dehnFunction P₁ n ≤
        max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n)) := by
      rw [Group.dehnFunction_def G₁]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Group.Presentation.dehnFunction P₂ n ≤
        max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n)) := by
      rw [Group.dehnFunction_def G₂]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : n ^ 2 ≤ max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n)) :=
      le_max_left _ _
    omega
  exact heq.1.trans_of_monotone hdom hmono_target

end ProductUpperBound

/-! ### 3. Quadratic Lower Bound for Products of Infinite Groups via Bilinear Area Functional -/

section ProductLowerBound

variable {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]

/-- In any infinite finitely generated group (`P : Group.Presentation G ι` with `[Finite ι]`),
for every `n : ℕ` there exists a word `w : FreeGroup ι` of length `≤ n` whose image `P.lift w`
cannot be represented by any word of length `< n` (a geodesic word of length `n`). -/
private lemma exists_geodesic_word_of_infinite [Finite ι₁] [Infinite G₁]
    (P : Group.Presentation G₁ ι₁) (n : ℕ) :
    ∃ w : FreeGroup ι₁, FreeGroup.wordLength w = n ∧
      ∀ v : FreeGroup ι₁, P.lift v = P.lift w → n ≤ FreeGroup.wordLength v := by
  have hball_fin : ∀ k : ℕ, (P.lift '' { v : FreeGroup ι₁ | FreeGroup.wordLength v ≤ k }).Finite :=
    fun k ↦ (FreeGroup.finite_setOf_wordLength_le k).image P.lift
  -- Pick an element outside the ball of radius `n - 1`, then take a minimal-length word for it
  -- and truncate to prefix of length `n`.
  induction n with
  | zero => exact ⟨1, by simp, fun _ _ ↦ Nat.zero_le _⟩
  | succ m _ =>
    obtain ⟨g, -, hg⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ (hball_fin m)
    have hne : { k : ℕ | ∃ L : List (ι₁ × Bool),
        P.lift (FreeGroup.mk L) = g ∧ L.length = k }.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := P.lift_surjective g
      obtain ⟨L₀, rfl, _⟩ := FreeGroup.exists_mk_eq_and_length_eq_wordLength w₀
      exact ⟨L₀.length, L₀, hw₀, rfl⟩
    let d := sInf { k : ℕ | ∃ L : List (ι₁ × Bool), P.lift (FreeGroup.mk L) = g ∧ L.length = k }
    obtain ⟨L, hLg, hLlen⟩ := Nat.sInf_mem hne
    have hd_gt : m < d := by
      by_contra hle
      push Not at hle
      exact hg ⟨FreeGroup.mk L, (FreeGroup.wordLength_mk_le L).trans (by omega), hLg⟩
    let L' := L.take (m + 1)
    have hL'len : L'.length = m + 1 := List.length_take_of_le (by omega)
    have hmin_prefix : ∀ v : FreeGroup ι₁,
        P.lift v = P.lift (FreeGroup.mk L') → m + 1 ≤ FreeGroup.wordLength v := by
      intro v hv
      by_contra hlt
      push Not at hlt
      obtain ⟨Lv, rfl, hLvlen⟩ := FreeGroup.exists_mk_eq_and_length_eq_wordLength v
      have hcat : P.lift (FreeGroup.mk (Lv ++ L.drop (m + 1))) = g := by
        have hsplit : FreeGroup.mk L = FreeGroup.mk L' * FreeGroup.mk (L.drop (m + 1)) := by
          have happ : L' ++ L.drop (m + 1) = L := List.take_append_drop (m + 1) L
          conv_lhs => rw [← happ]
          rfl
        have hcat_eq : FreeGroup.mk (Lv ++ L.drop (m + 1)) =
            FreeGroup.mk Lv * FreeGroup.mk (L.drop (m + 1)) := rfl
        rw [hcat_eq, map_mul, hv, ← map_mul, ← hsplit, hLg]
      have hd_le : d ≤ (Lv ++ L.drop (m + 1)).length :=
        Nat.sInf_le ⟨Lv ++ L.drop (m + 1), hcat, rfl⟩
      rw [List.length_append, List.length_drop, hLvlen, hLlen] at hd_le
      omega
    refine ⟨FreeGroup.mk L', le_antisymm ((FreeGroup.wordLength_mk_le L').trans_eq hL'len)
      (hmin_prefix (FreeGroup.mk L') rfl), hmin_prefix⟩

/-- Integer-valued signed intersection area functional on lists over `ι₁ ⊕ ι₂`. -/
private def discreteAreaList (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) : G₁ → G₂ → List ((ι₁ ⊕ ι₂) × Bool) → ℤ
  | _, _, [] => 0
  | g₁, g₂, (s, b) :: tl =>
    let step : FreeGroup (ι₁ ⊕ ι₂) := FreeGroup.mk [(s, b)]
    let g₁' := g₁ * p₁ step
    let g₂' := g₂ * p₂ step
    f₁ g₁ * (f₂ g₂' - f₂ g₂) + discreteAreaList p₁ p₂ f₁ f₂ g₁' g₂' tl

private lemma discreteAreaList_append (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁)
    (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂) (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ)
    (g₁ : G₁) (g₂ : G₂) (L₁ L₂ : List ((ι₁ ⊕ ι₂) × Bool)) :
    discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ (L₁ ++ L₂) =
      discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ L₁ +
        discreteAreaList p₁ p₂ f₁ f₂ (g₁ * p₁ (FreeGroup.mk L₁))
          (g₂ * p₂ (FreeGroup.mk L₁)) L₂ := by
  induction L₁ generalizing g₁ g₂ with
  | nil =>
    have hnil : FreeGroup.mk ([] : List ((ι₁ ⊕ ι₂) × Bool)) = 1 := rfl
    simp [discreteAreaList, hnil]
  | cons p tl ih =>
    rcases p with ⟨s, b⟩
    simp only [List.cons_append, discreteAreaList]
    have hmk : FreeGroup.mk ((s, b) :: tl) = FreeGroup.mk [(s, b)] * FreeGroup.mk tl := rfl
    rw [hmk, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ih, add_assoc]

private lemma freeGroup_mk_cancel_pair (s : ι₁ ⊕ ι₂) (b : Bool) :
    FreeGroup.mk [(s, b)] * FreeGroup.mk [(s, !b)] = 1 := by
  cases b
  · change (FreeGroup.of s)⁻¹ * FreeGroup.of s = 1; group
  · change FreeGroup.of s * (FreeGroup.of s)⁻¹ = 1; group

/-- Canceling an adjacent inverse pair `(s, b) :: (s, !b)` leaves `discreteAreaList` unchanged
provided each letter acts trivially on at least one of the two factors `G₁`, `G₂`. -/
private lemma discreteAreaList_cancel_pair
    (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) (s : ι₁ ⊕ ι₂) (b : Bool) :
    discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ [(s, b), (s, !b)] = 0 := by
  have hstep_inv := freeGroup_mk_cancel_pair s b
  have hp2 : p₂ (FreeGroup.mk [(s, b)]) * p₂ (FreeGroup.mk [(s, !b)]) = 1 := by
    rw [← map_mul, hstep_inv, map_one]
  simp only [discreteAreaList, mul_assoc, hp2, mul_one, add_zero]
  rcases hdisj s with h1 | h2
  · have hb : p₁ (FreeGroup.mk [(s, b)]) = 1 := by
      cases b
      · change p₁ (FreeGroup.of s)⁻¹ = 1; rw [map_inv, h1, inv_one]
      · exact h1
    rw [hb, mul_one]; ring
  · have hb : p₂ (FreeGroup.mk [(s, b)]) = 1 := by
      cases b
      · change p₂ (FreeGroup.of s)⁻¹ = 1; rw [map_inv, h2, inv_one]
      · exact h2
    rw [hb, mul_one]; ring

/-- Since `discreteAreaList` is invariant under elementary free-group cancellations, it descends to
a well-defined function `discreteArea : G₁ → G₂ → FreeGroup (ι₁ ⊕ ι₂) → ℤ`. -/
private def discreteArea (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) : FreeGroup (ι₁ ⊕ ι₂) → ℤ :=
  Quot.lift (discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂) <| by
    intro L₁ L₂ hstep
    cases hstep with
    | @not L₃ L₄ s b =>
      have h1 := discreteAreaList_append p₁ p₂ f₁ f₂ g₁ g₂ L₃ ((s, b) :: (s, !b) :: L₄)
      have h2 := discreteAreaList_append p₁ p₂ f₁ f₂ g₁ g₂ L₃ L₄
      have h3 := discreteAreaList_append p₁ p₂ f₁ f₂
        (g₁ * p₁ (FreeGroup.mk L₃)) (g₂ * p₂ (FreeGroup.mk L₃)) [(s, b), (s, !b)] L₄
      have hcancel := discreteAreaList_cancel_pair p₁ p₂ hdisj f₁ f₂
        (g₁ * p₁ (FreeGroup.mk L₃)) (g₂ * p₂ (FreeGroup.mk L₃)) s b
      have hinv : FreeGroup.mk [(s, b), (s, !b)] = 1 := freeGroup_mk_cancel_pair s b
      have hcons : ((s, b) :: (s, !b) :: L₄) = [(s, b), (s, !b)] ++ L₄ := rfl
      rw [h1, h2, hcons, h3, hcancel, hinv, map_one, map_one, mul_one, mul_one, zero_add]

private lemma discreteArea_mul (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) (u v : FreeGroup (ι₁ ⊕ ι₂)) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ (u * v) =
      discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ u +
        discreteArea p₁ p₂ hdisj f₁ f₂ (g₁ * p₁ u) (g₂ * p₂ u) v := by
  obtain ⟨L₁, rfl⟩ := Quot.exists_rep u
  obtain ⟨L₂, rfl⟩ := Quot.exists_rep v
  exact discreteAreaList_append p₁ p₂ f₁ f₂ g₁ g₂ L₁ L₂

private lemma discreteArea_one (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ 1 = 0 := rfl

private lemma discreteArea_inv (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁) (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) (w : FreeGroup (ι₁ ⊕ ι₂)) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ w⁻¹ =
      -discreteArea p₁ p₂ hdisj f₁ f₂ (g₁ * p₁ w⁻¹) (g₂ * p₂ w⁻¹) w := by
  have h := discreteArea_mul p₁ p₂ hdisj f₁ f₂ g₁ g₂ w⁻¹ w
  rw [inv_mul_cancel, discreteArea_one] at h
  linarith

private lemma discreteArea_conj_of_ker (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁)
    (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂)
    {r : FreeGroup (ι₁ ⊕ ι₂)} (hr₁ : p₁ r = 1) (hr₂ : p₂ r = 1) (u : FreeGroup (ι₁ ⊕ ι₂)) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ (u⁻¹ * r * u) =
      discreteArea p₁ p₂ hdisj f₁ f₂ (g₁ * p₁ u⁻¹) (g₂ * p₂ u⁻¹) r := by
  rw [discreteArea_mul, discreteArea_mul, map_mul, map_mul, hr₁, hr₂, mul_one, mul_one,
    discreteArea_inv]
  linarith

/-- `discreteArea` vanishes on words supported purely in `ι₁` (where `p₂ = 1`). -/
private lemma discreteArea_map_inl (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁)
    (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (hp₂ : ∀ a : ι₁, p₂ (FreeGroup.of (Sum.inl a)) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) (w : FreeGroup ι₁) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ (FreeGroup.map Sum.inl w) = 0 := by
  induction w using FreeGroup.induction_on generalizing g₁ g₂ with
  | one => rw [map_one, discreteArea_one]
  | of a =>
    change discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ [(Sum.inl a, true)] = 0
    simp only [discreteAreaList, add_zero]
    change f₁ g₁ * (f₂ (g₂ * p₂ (FreeGroup.of (Sum.inl a))) - f₂ g₂) = 0
    rw [hp₂ a, mul_one, sub_self, mul_zero]
  | inv_of a _ =>
    change discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ [(Sum.inl a, false)] = 0
    simp only [discreteAreaList, add_zero]
    change f₁ g₁ * (f₂ (g₂ * p₂ (FreeGroup.of (Sum.inl a))⁻¹) - f₂ g₂) = 0
    rw [map_inv, hp₂ a, inv_one, mul_one, sub_self, mul_zero]
  | mul u v ihu ihv =>
    rw [map_mul, discreteArea_mul, ihu, ihv, add_zero]

/-- On words supported purely in `ι₂` (where `p₁ = 1`), `discreteArea` telescopes to
`f₁ g₁ * (f₂ (g₂ * p₂ (map inr w)) - f₂ g₂)`. -/
private lemma discreteArea_map_inr (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁)
    (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (hp₁ : ∀ b : ι₂, p₁ (FreeGroup.of (Sum.inr b)) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂) (w : FreeGroup ι₂) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ (FreeGroup.map Sum.inr w) =
      f₁ g₁ * (f₂ (g₂ * p₂ (FreeGroup.map Sum.inr w)) - f₂ g₂) := by
  have hp1_all : ∀ u : FreeGroup ι₂, p₁ (FreeGroup.map Sum.inr u) = 1 := by
    intro u
    induction u using FreeGroup.induction_on with
    | one => simp
    | of b => simpa using hp₁ b
    | inv_of b _ => simp [hp₁ b]
    | mul x y ihx ihy => simp [ihx, ihy]
  induction w using FreeGroup.induction_on generalizing g₁ g₂ with
  | one => simp [discreteArea_one]
  | of b =>
    change discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ [(Sum.inr b, true)] =
      f₁ g₁ * (f₂ (g₂ * p₂ (FreeGroup.mk [(Sum.inr b, true)])) - f₂ g₂)
    simp [discreteAreaList]
  | inv_of b _ =>
    change discreteAreaList p₁ p₂ f₁ f₂ g₁ g₂ [(Sum.inr b, false)] =
      f₁ g₁ * (f₂ (g₂ * p₂ (FreeGroup.mk [(Sum.inr b, false)])) - f₂ g₂)
    simp [discreteAreaList]
  | mul u v ihu ihv =>
    rw [map_mul, discreteArea_mul, ihu, hp1_all u, mul_one, ihv, map_mul, mul_assoc]
    ring

/-- Evaluation of `discreteArea` on a commutator `⁅map inl u, map inr v⁆` gives the exact
bilinear product `(f₁ (g₁ * p₁ (map inl u)) - f₁ g₁) * (f₂ (g₂ * p₂ (map inr v)) - f₂ g₂)`. -/
private lemma discreteArea_comm_inl_inr (p₁ : FreeGroup (ι₁ ⊕ ι₂) →* G₁)
    (p₂ : FreeGroup (ι₁ ⊕ ι₂) →* G₂)
    (hdisj : ∀ s : ι₁ ⊕ ι₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1)
    (hp₁ : ∀ b : ι₂, p₁ (FreeGroup.of (Sum.inr b)) = 1)
    (hp₂ : ∀ a : ι₁, p₂ (FreeGroup.of (Sum.inl a)) = 1)
    (f₁ : G₁ → ℤ) (f₂ : G₂ → ℤ) (g₁ : G₁) (g₂ : G₂)
    (u : FreeGroup ι₁) (v : FreeGroup ι₂) :
    discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂
        ⁅(FreeGroup.map (Sum.inl : ι₁ → ι₁ ⊕ ι₂) u),
         (FreeGroup.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂) v)⁆ =
      (f₁ (g₁ * p₁ (FreeGroup.map Sum.inl u)) - f₁ g₁) *
        (f₂ (g₂ * p₂ (FreeGroup.map Sum.inr v)) - f₂ g₂) := by
  have hp1_inr : ∀ z : FreeGroup ι₂, p₁ (FreeGroup.map Sum.inr z) = 1 := fun z ↦ by
    induction z using FreeGroup.induction_on with
    | one => simp
    | of b => simpa using hp₁ b
    | inv_of b _ => simp [hp₁ b]
    | mul x y ihx ihy => simp [ihx, ihy]
  have hp2_inl : ∀ z : FreeGroup ι₁, p₂ (FreeGroup.map Sum.inl z) = 1 := fun z ↦ by
    induction z using FreeGroup.induction_on with
    | one => simp
    | of a => simpa using hp₂ a
    | inv_of a _ => simp [hp₂ a]
    | mul x y ihx ihy => simp [ihx, ihy]
  have hcomm : ⁅(FreeGroup.map (Sum.inl : ι₁ → ι₁ ⊕ ι₂) u),
        (FreeGroup.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂) v)⁆ =
      FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v *
        FreeGroup.map Sum.inl u⁻¹ * FreeGroup.map Sum.inr v⁻¹ := by
    rw [commutatorElement_def, map_inv, map_inv]
  rw [hcomm, discreteArea_mul, discreteArea_mul, discreteArea_mul]
  rw [discreteArea_map_inl p₁ p₂ hdisj hp₂, discreteArea_map_inr p₁ p₂ hdisj hp₁,
    discreteArea_map_inl p₁ p₂ hdisj hp₂, discreteArea_map_inr p₁ p₂ hdisj hp₁]
  simp only [map_mul, map_inv, hp1_inr, hp2_inl, mul_one, one_mul, inv_one,
    mul_inv_cancel, mul_inv_cancel_right]
  ring

/-- Distance from identity in `G` with respect to `P : Group.Presentation G ι`, as an `ℤ`-valued
1-Lipschitz function. -/
private noncomputable def wordDistFromOne (P : Group.Presentation G₁ ι₁) (g : G₁) : ℤ :=
  ((sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = g ∧ FreeGroup.wordLength w = k } : ℕ) : ℤ)

private lemma wordDistFromOne_one (P : Group.Presentation G₁ ι₁) : wordDistFromOne P 1 = 0 := by
  unfold wordDistFromOne
  have h0 : sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = 1 ∧ FreeGroup.wordLength w = k } = 0 :=
    Nat.le_zero.mp (Nat.sInf_le ⟨1, map_one _, FreeGroup.wordLength_one⟩)
  rw [h0, Nat.cast_zero]

private lemma wordDistFromOne_abs_sub_le_one (P : Group.Presentation G₁ ι₁) (g : G₁) (a : ι₁) :
    |wordDistFromOne P (g * P.val a) - wordDistFromOne P g| ≤ 1 := by
  have hne : ∀ x : G₁,
      { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = x ∧ FreeGroup.wordLength w = k }.Nonempty := by
    intro x
    obtain ⟨w, hw⟩ := P.lift_surjective x
    exact ⟨FreeGroup.wordLength w, w, hw, rfl⟩
  obtain ⟨w₁, hw₁, hl₁⟩ := Nat.sInf_mem (hne g)
  obtain ⟨w₂, hw₂, hl₂⟩ := Nat.sInf_mem (hne (g * P.val a))
  have hup : sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = g * P.val a ∧
      FreeGroup.wordLength w = k } ≤
      sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = g ∧ FreeGroup.wordLength w = k } + 1 := by
    have h1 := Nat.sInf_le (s := { k : ℕ | ∃ w : FreeGroup ι₁,
      P.lift w = g * P.val a ∧ FreeGroup.wordLength w = k })
      ⟨w₁ * FreeGroup.of a, by rw [map_mul, hw₁, Group.Presentation.lift_of], rfl⟩
    have h2 : FreeGroup.wordLength (w₁ * FreeGroup.of a) ≤ FreeGroup.wordLength w₁ + 1 := by
      simpa using FreeGroup.wordLength_mul_le w₁ (FreeGroup.of a)
    omega
  have hdn : sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = g ∧ FreeGroup.wordLength w = k } ≤
      sInf { k : ℕ | ∃ w : FreeGroup ι₁, P.lift w = g * P.val a ∧
        FreeGroup.wordLength w = k } + 1 := by
    have h1 := Nat.sInf_le (s := { k : ℕ | ∃ w : FreeGroup ι₁,
      P.lift w = g ∧ FreeGroup.wordLength w = k })
      ⟨w₂ * (FreeGroup.of a)⁻¹, by rw [map_mul, map_inv, hw₂, Group.Presentation.lift_of]; group,
        rfl⟩
    have h2 : FreeGroup.wordLength (w₂ * (FreeGroup.of a)⁻¹) ≤ FreeGroup.wordLength w₂ + 1 := by
      simpa using FreeGroup.wordLength_mul_le w₂ (FreeGroup.of a)⁻¹
    omega
  rw [wordDistFromOne, wordDistFromOne, abs_le]
  constructor <;> omega

/-- **Quadratic lower bound for direct products of infinite finitely presented groups**:
for any two infinite finitely presented groups $G_1, G_2$,
$n^2 \preccurlyeq \delta_{G_1 \times G_2}(n)$. -/
theorem Group.asymptoticallyDominates_sq_dehnFunction_prod
    [Infinite G₁] [Infinite G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.AsymptoticallyDominates (fun n ↦ n ^ 2) (Group.dehnFunction (G₁ × G₂)) := by
  let P₁ := Group.defaultPresentation G₁
  let P₂ := Group.defaultPresentation G₂
  let P := P₁.prod P₂
  let α₁ := Fin (Group.defaultPresentationIndex G₁)
  let α₂ := Fin (Group.defaultPresentationIndex G₂)
  have hR₁ := Group.finite_defaultPresentation_rel G₁
  have hR₂ := Group.finite_defaultPresentation_rel G₂
  have hRprod : P.rel.Finite := by
    rw [Group.Presentation.prod_rel, PresentedGroup.prodRelators_def]
    refine ((hR₁.image _).union (hR₂.image _)).union ?_
    have hfin : (Set.univ : Set (α₁ × α₂)).Finite := Set.finite_univ
    refine (hfin.image fun p : α₁ × α₂ ↦
      ⁅FreeGroup.of (Sum.inl p.1 : α₁ ⊕ α₂), FreeGroup.of (Sum.inr p.2 : α₁ ⊕ α₂)⁆).subset ?_
    rintro r ⟨a, b, rfl⟩
    exact ⟨(a, b), trivial, rfl⟩
  let p₁ : FreeGroup (α₁ ⊕ α₂) →* G₁ := (MonoidHom.fst G₁ G₂).comp P.lift
  let p₂ : FreeGroup (α₁ ⊕ α₂) →* G₂ := (MonoidHom.snd G₁ G₂).comp P.lift
  have hp1_inl : ∀ a : α₁, p₁ (FreeGroup.of (Sum.inl a)) = P₁.val a := fun a ↦ by simp [p₁, P]
  have hp1_inr : ∀ b : α₂, p₁ (FreeGroup.of (Sum.inr b)) = 1 := fun b ↦ by simp [p₁, P]
  have hp2_inl : ∀ a : α₁, p₂ (FreeGroup.of (Sum.inl a)) = 1 := fun a ↦ by simp [p₂, P]
  have hp2_inr : ∀ b : α₂, p₂ (FreeGroup.of (Sum.inr b)) = P₂.val b := fun b ↦ by simp [p₂, P]
  have hdisj : ∀ s : α₁ ⊕ α₂, p₁ (FreeGroup.of s) = 1 ∨ p₂ (FreeGroup.of s) = 1 := by
    rintro (a | b)
    · exact Or.inr (hp2_inl a)
    · exact Or.inl (hp1_inr b)
  let f₁ := wordDistFromOne P₁
  let f₂ := wordDistFromOne P₂
  have hrel_bound : ∀ c ∈ FreeGroup.signedConjugateRelators P.rel, ∀ g₁ g₂,
      |discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ c| ≤ 1 := by
    intro c hc g₁ g₂
    obtain ⟨r, hr, s, u, rfl⟩ := FreeGroup.mem_signedConjugateRelators_iff.mp hc
    have hrker : P.lift r = 1 :=
      MonoidHom.mem_ker.mp (P.ker_lift.symm ▸ Subgroup.subset_normalClosure hr)
    have hr1 : p₁ r = 1 := by simp [p₁, hrker]
    have hr2 : p₂ r = 1 := by simp [p₂, hrker]
    have hs1 : p₁ (if s then r else r⁻¹) = 1 := by cases s <;> simp [hr1]
    have hs2 : p₂ (if s then r else r⁻¹) = 1 := by cases s <;> simp [hr2]
    rw [discreteArea_conj_of_ker p₁ p₂ hdisj f₁ f₂ g₁ g₂ hs1 hs2 u]
    have hbase : ∀ x₁ x₂, |discreteArea p₁ p₂ hdisj f₁ f₂ x₁ x₂ r| ≤ 1 := by
      intro x₁ x₂
      rw [Group.Presentation.prod_rel, PresentedGroup.mem_prodRelators_iff] at hr
      rcases hr with (⟨r₁, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨a, b, rfl⟩
      · rw [discreteArea_map_inl p₁ p₂ hdisj hp2_inl]; simp
      · rw [discreteArea_map_inr p₁ p₂ hdisj hp1_inr]
        have hr2ker : P₂.lift r₂ = 1 :=
          MonoidHom.mem_ker.mp (P₂.ker_lift.symm ▸ Subgroup.subset_normalClosure hr₂)
        have hp2_r2 : p₂ (FreeGroup.map Sum.inr r₂) = 1 := by
          have : p₂.comp (FreeGroup.map Sum.inr) = P₂.lift :=
            FreeGroup.ext_hom _ _ fun b ↦ by simp [hp2_inr]
          simpa [MonoidHom.comp_apply, hr2ker] using DFunLike.congr_fun this r₂
        rw [hp2_r2, mul_one, sub_self, mul_zero]; simp
      · have hcomm_eq := discreteArea_comm_inl_inr p₁ p₂ hdisj hp1_inr hp2_inl f₁ f₂ x₁ x₂
          (FreeGroup.of a) (FreeGroup.of b)
        simp only [FreeGroup.map.of, hp1_inl, hp2_inr] at hcomm_eq
        rw [hcomm_eq, abs_mul]
        have h1 := wordDistFromOne_abs_sub_le_one P₁ x₁ a
        have h2 := wordDistFromOne_abs_sub_le_one P₂ x₂ b
        nlinarith [abs_nonneg (f₁ (x₁ * P₁.val a) - f₁ x₁),
          abs_nonneg (f₂ (x₂ * P₂.val b) - f₂ x₂)]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, discreteArea_inv, abs_neg]
      exact hbase _ _
    · simp only [↓reduceIte]
      exact hbase _ _
  have harea_ge : ∀ w ∈ P.lift.ker,
      (|discreteArea p₁ p₂ hdisj f₁ f₂ 1 1 w| : ℤ) ≤ (FreeGroup.relatorArea P.rel w : ℤ) := by
    intro w hw
    have hne : FreeGroup.enatRelatorArea P.rel w ≠ ⊤ :=
      FreeGroup.enatRelatorArea_ne_top_iff.mpr (P.ker_lift ▸ hw)
    obtain ⟨l, hl, rfl, hlen⟩ := FreeGroup.exists_list_of_enatRelatorArea_ne_top hne
    have hrel_len : FreeGroup.relatorArea P.rel l.prod = l.length := by
      rw [FreeGroup.relatorArea_def, hlen]; rfl
    rw [hrel_len]
    suffices h : ∀ g₁ g₂,
        |discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ l.prod| ≤ (l.length : ℤ) from h 1 1
    clear hw hne hlen hrel_len
    induction l with
    | nil => intro g₁ g₂; simp [discreteArea_one]
    | cons c tl ih =>
      intro g₁ g₂
      rw [List.prod_cons, discreteArea_mul]
      have hc := hrel_bound c (hl c List.mem_cons_self) g₁ g₂
      have htl := ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx)) (g₁ * p₁ c) (g₂ * p₂ c)
      calc |discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ c +
              discreteArea p₁ p₂ hdisj f₁ f₂ (g₁ * p₁ c) (g₂ * p₂ c) tl.prod|
        _ ≤ |discreteArea p₁ p₂ hdisj f₁ f₂ g₁ g₂ c| +
              |discreteArea p₁ p₂ hdisj f₁ f₂ (g₁ * p₁ c) (g₂ * p₂ c) tl.prod| := abs_add_le _ _
        _ ≤ 1 + (tl.length : ℤ) := add_le_add hc htl
        _ = ((c :: tl).length : ℤ) := by simp; ring
  have hP_ge : ∀ n : ℕ, n ^ 2 ≤ Group.Presentation.dehnFunction P (4 * n) := by
    intro n
    obtain ⟨u, hulen, humin⟩ := exists_geodesic_word_of_infinite P₁ n
    obtain ⟨v, hvlen, hvmin⟩ := exists_geodesic_word_of_infinite P₂ n
    let w : FreeGroup (α₁ ⊕ α₂) :=
      ⁅FreeGroup.map (Sum.inl : α₁ → α₁ ⊕ α₂) u, FreeGroup.map (Sum.inr : α₂ → α₁ ⊕ α₂) v⁆
    have hw_ker : w ∈ P.lift.ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement]
      have hu1 : ∀ z : FreeGroup α₁, p₂ (FreeGroup.map Sum.inl z) = 1 := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => simp
        | of a => simpa using hp2_inl a
        | inv_of a _ => simp [hp2_inl a]
        | mul x y ihx ihy => simp [ihx, ihy]
      have hv1 : ∀ z : FreeGroup α₂, p₁ (FreeGroup.map Sum.inr z) = 1 := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => simp
        | of b => simpa using hp1_inr b
        | inv_of b _ => simp [hp1_inr b]
        | mul x y ihx ihy => simp [ihx, ihy]
      have hpu : (P.lift (FreeGroup.map Sum.inl u)).2 = 1 := hu1 u
      have hpv : (P.lift (FreeGroup.map Sum.inr v)).1 = 1 := hv1 v
      rw [commutatorElement_def]
      ext
      · simp [hpv]
      · simp [hpu]
    have hw_len : FreeGroup.wordLength w ≤ 4 * n := by
      rw [show w = FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v *
          (FreeGroup.map Sum.inl u)⁻¹ * (FreeGroup.map Sum.inr v)⁻¹ from rfl]
      have h1 := FreeGroup.wordLength_mul_le
        (FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v * (FreeGroup.map Sum.inl u)⁻¹)
        (FreeGroup.map Sum.inr v)⁻¹
      have h2 := FreeGroup.wordLength_mul_le
        (FreeGroup.map Sum.inl u * FreeGroup.map Sum.inr v) (FreeGroup.map Sum.inl u)⁻¹
      have h3 := FreeGroup.wordLength_mul_le (FreeGroup.map Sum.inl u) (FreeGroup.map Sum.inr v)
      have hu' : FreeGroup.wordLength (FreeGroup.map (Sum.inl : α₁ → α₁ ⊕ α₂) u) ≤ n :=
        (FreeGroup.wordLength_freeGroupMap_le _ _).trans_eq hulen
      have hv' : FreeGroup.wordLength (FreeGroup.map (Sum.inr : α₂ → α₁ ⊕ α₂) v) ≤ n :=
        (FreeGroup.wordLength_freeGroupMap_le _ _).trans_eq hvlen
      simp only [FreeGroup.wordLength_inv] at h1 h2
      omega
    have hval := discreteArea_comm_inl_inr p₁ p₂ hdisj hp1_inr hp2_inl f₁ f₂ 1 1 u v
    have hp1_u : p₁ (FreeGroup.map Sum.inl u) = P₁.lift u := by
      have : p₁.comp (FreeGroup.map Sum.inl) = P₁.lift :=
        FreeGroup.ext_hom _ _ fun a ↦ by simp [hp1_inl]
      exact DFunLike.congr_fun this u
    have hp2_v : p₂ (FreeGroup.map Sum.inr v) = P₂.lift v := by
      have : p₂.comp (FreeGroup.map Sum.inr) = P₂.lift :=
        FreeGroup.ext_hom _ _ fun b ↦ by simp [hp2_inr]
      exact DFunLike.congr_fun this v
    have hf1_u : f₁ (P₁.lift u) = n := by
      dsimp only [f₁, wordDistFromOne]
      have hle : sInf { k : ℕ | ∃ z : FreeGroup _, P₁.lift z = P₁.lift u ∧
          FreeGroup.wordLength z = k } ≤ n := Nat.sInf_le ⟨u, rfl, hulen⟩
      have hge : n ≤ sInf { k : ℕ | ∃ z : FreeGroup _, P₁.lift z = P₁.lift u ∧
          FreeGroup.wordLength z = k } :=
        le_csInf ⟨n, u, rfl, hulen⟩ fun k ⟨z, hz, hzk⟩ ↦ hzk ▸ humin z hz
      exact_mod_cast le_antisymm hle hge
    have hf2_v : f₂ (P₂.lift v) = n := by
      dsimp only [f₂, wordDistFromOne]
      have hle : sInf { k : ℕ | ∃ z : FreeGroup _, P₂.lift z = P₂.lift v ∧
          FreeGroup.wordLength z = k } ≤ n := Nat.sInf_le ⟨v, rfl, hvlen⟩
      have hge : n ≤ sInf { k : ℕ | ∃ z : FreeGroup _, P₂.lift z = P₂.lift v ∧
          FreeGroup.wordLength z = k } :=
        le_csInf ⟨n, v, rfl, hvlen⟩ fun k ⟨z, hz, hzk⟩ ↦ hzk ▸ hvmin z hz
      exact_mod_cast le_antisymm hle hge
    have hf1_1 : f₁ 1 = 0 := wordDistFromOne_one P₁
    have hf2_1 : f₂ 1 = 0 := wordDistFromOne_one P₂
    have harea_n2 : (n ^ 2 : ℤ) ≤ (FreeGroup.relatorArea P.rel w : ℤ) := by
      have h1 := harea_ge w hw_ker
      rw [hval, one_mul, one_mul, hp1_u, hp2_v, hf1_u, hf2_v,
        hf1_1, hf2_1, sub_zero, ← sq, abs_of_nonneg (sq_nonneg (n : ℤ))] at h1
      exact h1
    have hnat : n ^ 2 ≤ FreeGroup.relatorArea P.rel w := by exact_mod_cast harea_n2
    exact hnat.trans (Group.Presentation.relatorArea_le_dehnFunction P hw_ker hw_len)
  have hdomP : Group.AsymptoticallyDominates (fun n ↦ n ^ 2)
      (Group.Presentation.dehnFunction P) :=
    Group.asymptoticallyDominates_of_linear_bound (Group.Presentation.dehnFunction_mono P)
      (A := 1) (B := 4) (D := 0) (E := 0) (F := 0) fun n ↦ by simpa using hP_ge n
  have heq := Group.dehnFunction_asymptoticallyEquivalent P hRprod
  exact hdomP.trans_of_monotone heq.2 (Group.dehnFunction_mono (G₁ × G₂))

/-- **Direct product Dehn function (binary case)**:
for any two infinite finitely presented groups $G_1, G_2$,
$$\delta_{G_1 \times G_2}(n) \simeq \max\bigl(n^2,\, \delta_{G_1}(n),\, \delta_{G_2}(n)\bigr).$$ -/
theorem Group.dehnFunction_prod_asymptoticallyEquivalent
    [Infinite G₁] [Infinite G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.AsymptoticallyEquivalent (Group.dehnFunction (G₁ × G₂))
      (fun n ↦ max (n ^ 2) (max (Group.dehnFunction G₁ n) (Group.dehnFunction G₂ n))) := by
  refine ⟨Group.asymptoticallyDominates_dehnFunction_prod_upper, ?_⟩
  have hmono := Group.dehnFunction_mono (G₁ × G₂)
  rw [Group.asymptoticallyDominates_max_iff hmono, Group.asymptoticallyDominates_max_iff hmono]
  refine ⟨Group.asymptoticallyDominates_sq_dehnFunction_prod,
    Group.asymptoticallyDominates_dehnFunction_of_retract
      (ι := MonoidHom.inl G₁ G₂) (σ := MonoidHom.fst G₁ G₂) (by ext x; rfl),
    Group.asymptoticallyDominates_dehnFunction_of_retract
      (ι := MonoidHom.inr G₁ G₂) (σ := MonoidHom.snd G₁ G₂) (by ext x; rfl)⟩

/-- Helper instance: a finite product `∀ i : Fin k, G i` of finitely presented groups is finitely
presented. -/
theorem Group.isFinitelyPresented_pi_fin : ∀ (k : ℕ) (G : Fin k → Type*)
    [∀ i, Group (G i)] [∀ i, Group.IsFinitelyPresented (G i)],
    Group.IsFinitelyPresented (∀ i : Fin k, G i)
  | 0, G, _, _ => by
    have : Unique (∀ i : Fin 0, G i) := Unique.mk' _
    exact inferInstance
  | k + 1, G, _, _ => by
    have : Group.IsFinitelyPresented (∀ i : Fin k, G i.succ) :=
      Group.isFinitelyPresented_pi_fin k (fun i ↦ G i.succ)
    let e : (G 0 × (∀ i : Fin k, G i.succ)) ≃* (∀ i : Fin (k + 1), G i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
        right_inv := fun f ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun _ _ ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    exact Group.IsFinitelyPresented.equiv e

/-- **Direct product Dehn function (`k ≥ 2` factors)**:
for $k \ge 2$ infinite finitely presented groups $G_1, \ldots, G_k$,
$$\delta_{\prod_{i=1}^k G_i}(n) \simeq
\max\Bigl(n^2,\, \max_{i : \mathrm{Fin}\, k} \delta_{G_i}(n)\Bigr).$$ -/
theorem Group.dehnFunction_pi_asymptoticallyEquivalent {k : ℕ} (hk : 2 ≤ k)
    (G : Fin k → Type*) [∀ i, Group (G i)] [∀ i, Infinite (G i)]
    [∀ i, Group.IsFinitelyPresented (G i)]
    [Group.IsFinitelyPresented (∀ i : Fin k, G i)] :
    Group.AsymptoticallyEquivalent (Group.dehnFunction (∀ i : Fin k, G i))
      (fun n ↦ max (n ^ 2) (Finset.univ.sup fun i : Fin k ↦ Group.dehnFunction (G i) n)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    let e : (G 0 × G 1) ≃* (∀ i : Fin 2, G i) :=
      { toFun := fun p i ↦
          match i with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by funext i; fin_cases i <;> rfl
        map_mul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }
    have he := Group.dehnFunction_asymptoticallyEquivalent_of_mulEquiv e.symm
    have hp := Group.dehnFunction_prod_asymptoticallyEquivalent (G₁ := G 0) (G₂ := G 1)
    have hsup_eq : (fun n ↦ max (n ^ 2) (Finset.univ.sup fun i : Fin 2 ↦
        Group.dehnFunction (G i) n)) =
        (fun n ↦ max (n ^ 2) (max (Group.dehnFunction (G 0) n) (Group.dehnFunction (G 1) n))) := by
      funext n; congr 1
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      simp
    rw [hsup_eq]
    have hmono : Monotone (fun n ↦
        max (n ^ 2) (max (Group.dehnFunction (G 0) n) (Group.dehnFunction (G 1) n))) :=
      fun _ _ h ↦ max_le_max (Nat.pow_le_pow_left h 2)
        (max_le_max (Group.dehnFunction_mono (G 0) h) (Group.dehnFunction_mono (G 1) h))
    exact he.trans_of_monotone (Group.dehnFunction_mono _) hmono hp
  | succ m hm ih =>
    let H := ∀ i : Fin m, G i.succ
    have : Group.IsFinitelyPresented H := Group.isFinitelyPresented_pi_fin m (fun i ↦ G i.succ)
    have : Infinite H := by
      let i0 : Fin m := ⟨0, by omega⟩
      exact Infinite.of_surjective (fun f : H ↦ f i0) fun x ↦
        ⟨fun j ↦ if h : j = i0 then h ▸ x else 1, by simp⟩
    let e : (G 0 × H) ≃* (∀ i : Fin (m + 1), G i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
        right_inv := fun f ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun _ _ ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have he := Group.dehnFunction_asymptoticallyEquivalent_of_mulEquiv e.symm
    have hp := Group.dehnFunction_prod_asymptoticallyEquivalent (G₁ := G 0) (G₂ := H)
    have hH := ih (fun i ↦ G i.succ)
    have hmono_sq : Monotone (fun n : ℕ ↦ n ^ 2) := fun _ _ h ↦ Nat.pow_le_pow_left h 2
    have hmono_0 := Group.dehnFunction_mono (G 0)
    have hmono_H := Group.dehnFunction_mono H
    have hmono_sub : Monotone (fun n ↦
        max (n ^ 2) (Finset.univ.sup fun i : Fin m ↦ Group.dehnFunction (G i.succ) n)) :=
      fun _ _ h ↦ max_le_max (hmono_sq h) (Finset.sup_mono_fun fun i _ ↦
        Group.dehnFunction_mono (G i.succ) h)
    have hmono_goal : Monotone (fun n ↦
        max (n ^ 2) (Finset.univ.sup fun i : Fin (m + 1) ↦ Group.dehnFunction (G i) n)) :=
      fun _ _ h ↦ max_le_max (hmono_sq h) (Finset.sup_mono_fun fun i _ ↦
        Group.dehnFunction_mono (G i) h)
    have hinner := Group.asymptoticallyEquivalent_max_of_equiv hmono_0 hmono_H hmono_0 hmono_sub
      (Group.AsymptoticallyEquivalent.refl_of_monotone hmono_0) hH
    have houter := Group.asymptoticallyEquivalent_max_of_equiv hmono_sq
      (fun _ _ h ↦ max_le_max (hmono_0 h) (hmono_H h)) hmono_sq
      (fun _ _ h ↦ max_le_max (hmono_0 h) (hmono_sub h))
      (Group.AsymptoticallyEquivalent.refl_of_monotone hmono_sq) hinner
    have hcollapse : (fun n ↦ max (n ^ 2) (max (Group.dehnFunction (G 0) n)
        (max (n ^ 2) (Finset.univ.sup fun i : Fin m ↦ Group.dehnFunction (G i.succ) n)))) =
        (fun n ↦ max (n ^ 2)
          (Finset.univ.sup fun i : Fin (m + 1) ↦ Group.dehnFunction (G i) n)) := by
      funext n
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      simp only [Function.Embedding.coeFn_mk]
      change max (n ^ 2) (max (Group.dehnFunction (G 0) n)
          (max (n ^ 2) (Finset.univ.sup fun i : Fin m ↦ Group.dehnFunction (G i.succ) n))) =
        max (n ^ 2) (max (Group.dehnFunction (G 0) n)
          (Finset.univ.sup fun i : Fin m ↦ Group.dehnFunction (G i.succ) n))
      omega
    rw [hcollapse] at houter
    have hstep1 := he.trans_of_monotone (Group.dehnFunction_mono _)
      (fun _ _ h ↦ max_le_max (hmono_sq h) (max_le_max (hmono_0 h) (hmono_H h))) hp
    exact hstep1.trans_of_monotone (Group.dehnFunction_mono _) hmono_goal houter

/-- Corollary: if $G = \prod_{i=1}^k G_i$ ($k \ge 2$) with all $G_i$ infinite and finitely
presented, and $K$ is finitely presented with $\delta_{G_i \times G_j} \preccurlyeq \delta_K$ for
all $i \ne j$, then $\delta_G \preccurlyeq \delta_K$. -/
theorem Group.asymptoticallyDominates_dehnFunction_pi_of_pairs {k : ℕ} (hk : 2 ≤ k)
    (G : Fin k → Type*) [∀ i, Group (G i)] [∀ i, Infinite (G i)]
    [∀ i, Group.IsFinitelyPresented (G i)] [Group.IsFinitelyPresented (∀ i : Fin k, G i)]
    {K : Type*} [Group K] [Group.IsFinitelyPresented K]
    (hpairs : ∀ i j : Fin k, i ≠ j →
      Group.AsymptoticallyDominates (Group.dehnFunction (G i × G j)) (Group.dehnFunction K)) :
    Group.AsymptoticallyDominates (Group.dehnFunction (∀ i : Fin k, G i))
      (Group.dehnFunction K) := by
  have hpi := Group.dehnFunction_pi_asymptoticallyEquivalent hk G
  have hK := Group.dehnFunction_mono K
  have hdom_target : Group.AsymptoticallyDominates
      (fun n ↦ max (n ^ 2) (Finset.univ.sup fun i : Fin k ↦ Group.dehnFunction (G i) n))
      (Group.dehnFunction K) := by
    rw [Group.asymptoticallyDominates_max_iff hK,
      Group.asymptoticallyDominates_finset_sup_iff _ _ hK]
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by
      have hv : i0.val = i1.val := congrArg Fin.val h
      dsimp only [i0, i1] at hv
      omega
    have hsq : Group.AsymptoticallyDominates (fun n ↦ n ^ 2) (Group.dehnFunction K) :=
      (Group.asymptoticallyDominates_sq_dehnFunction_prod
        (G₁ := G i0) (G₂ := G i1)).trans_of_monotone (hpairs i0 i1 h01) hK
    refine ⟨hsq, fun i _ ↦ ?_⟩
    obtain ⟨j, hij⟩ : ∃ j : Fin k, i ≠ j := by
      by_cases h : i = i0
      · exact ⟨i1, h ▸ h01⟩
      · exact ⟨i0, h⟩
    have hret : Group.AsymptoticallyDominates (Group.dehnFunction (G i))
        (Group.dehnFunction (G i × G j)) :=
      Group.asymptoticallyDominates_dehnFunction_of_retract
        (ι := MonoidHom.inl (G i) (G j)) (σ := MonoidHom.fst (G i) (G j)) (by ext x; rfl)
    exact hret.trans_of_monotone (hpairs i j hij) hK
  exact hpi.1.trans_of_monotone hdom_target hK

end ProductLowerBound

/-! ### 4. Coabelian Subgroups -/

section Coabelian

variable {G : Type*} [Group G]

/-- A subgroup $H \le G$ is **coabelian** if it contains the derived subgroup $[G, G]$
(`_root_.commutator G`). -/
@[expose]
def Subgroup.IsCoabelian (H : Subgroup G) : Prop :=
  _root_.commutator G ≤ H

/-- Unfolding lemma for `PaperLib.Subgroup.IsCoabelian`. -/
lemma Subgroup.isCoabelian_def (H : Subgroup G) :
    Subgroup.IsCoabelian H = (_root_.commutator G ≤ H) := rfl

/-- Characterization lemma for `PaperLib.Subgroup.IsCoabelian`. -/
@[simp, grind =]
lemma Subgroup.isCoabelian_iff {H : Subgroup G} :
    Subgroup.IsCoabelian H ↔ _root_.commutator G ≤ H := Iff.rfl

/-- A subgroup $H \le G$ is coabelian iff $H$ is normal in $G$ and the quotient $G / H$ is
abelian (all elements commute). -/
theorem Subgroup.isCoabelian_iff_normal_and_comm {H : Subgroup G} :
    Subgroup.IsCoabelian H ↔ ∃ (_ : H.Normal), ∀ x y : G ⧸ H, x * y = y * x := by
  constructor
  · intro hH
    have hnorm : H.Normal := by
      refine ⟨fun n hn g ↦ ?_⟩
      have hcomm : ⁅g, n⁆ ∈ H := hH (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
        (Subgroup.mem_top n))
      have heq : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
      rw [heq]
      exact H.mul_mem hcomm hn
    refine ⟨hnorm, fun x y ↦ ?_⟩
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [QuotientGroup.eq]
        have heq : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by rw [commutatorElement_def]; group
        rw [heq]
        exact hH (Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹)
          (Subgroup.mem_top a⁻¹))
  · rintro ⟨hnorm, hcomm⟩
    rw [Subgroup.isCoabelian_iff, commutator_eq_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨a, b, rfl⟩
    have hq : (QuotientGroup.mk a : G ⧸ H) * QuotientGroup.mk b =
        QuotientGroup.mk b * QuotientGroup.mk a := hcomm _ _
    have hq' : QuotientGroup.mk (a * b) = (QuotientGroup.mk (b * a) : G ⧸ H) := hq
    have hmem : (b * a)⁻¹ * (a * b) ∈ H := QuotientGroup.eq.mp hq'.symm
    have hconj := hnorm.conj_mem _ hmem (a * b)
    have heq : a * b * ((b * a)⁻¹ * (a * b)) * (a * b)⁻¹ = ⁅a, b⁆ := by
      rw [commutatorElement_def]; group
    rwa [heq] at hconj

/-- The kernel of any homomorphism from `G` into a commutative group `A` is coabelian. -/
theorem Subgroup.isCoabelian_ker_of_commGroup {A : Type*} [CommGroup A] (φ : G →* A) :
    Subgroup.IsCoabelian φ.ker := by
  rw [Subgroup.isCoabelian_iff, commutator_eq_closure]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨a, b, rfl⟩
  simp [MonoidHom.mem_ker, commutatorElement_def]

/-- The kernel of any homomorphism from `G` into an additive commutative group `A` (via
`Multiplicative A`) is coabelian. -/
theorem Subgroup.isCoabelian_ker_of_addCommGroup {A : Type*} [AddCommGroup A]
    (φ : G →* Multiplicative A) : Subgroup.IsCoabelian φ.ker :=
  Subgroup.isCoabelian_ker_of_commGroup φ

end Coabelian

end PaperLib
