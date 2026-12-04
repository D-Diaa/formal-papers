module

public import PaperLib.Order.Domain.Kegelspitze
public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete Distributions, Subprobability Valuations, and Choquet Integration

Foundational theory of discrete dcpos (`Order.DiscreteDcpo`), discrete subprobability
distributions (`Order.DiscreteSubprobDist`), continuous subprobability valuations on topological
spaces (`Order.SubprobValuation`) and on dcpos equipped with the Scott topology
(`Order.DcpoSubprobValuation`), simple valuations (`Order.SubprobValuation.IsSimpleValuation`),
and Choquet integration of lower semicontinuous `[0, 1]`-valued maps
(`Order.SubprobValuation.choquetIntegral`). All proofs use standard Lean axioms only.

## Main declarations

- `Order.DiscreteDcpo`, `Order.DiscreteDcpo.equiv`, `Order.discreteDcpoFunctor`: discrete dcpos
  with equality order, directed-completeness, continuity, and the functor `Type u ⥤ Order.DcpoCat`.
- `Order.DiscreteSubprobDist`, `Order.DiscreteSubprobDist.zero`,
  `Order.DiscreteSubprobDist.dirac`: discrete subprobability distributions with pointwise
  `PartialOrder`, `IsDirectedComplete`, and `Kegelspitze` instances.
- `Order.SubprobValuation`, `Order.SubprobValuation.zero`, `Order.SubprobValuation.dirac`,
  `Order.SubprobValuation.finSum`, `Order.SubprobValuation.IsSimpleValuation`,
  `Order.DcpoSubprobValuation`: subprobability valuations with pointwise `Kegelspitze` structure
  and finite subconvex combinations of point masses.
- `Order.SubprobValuation.choquetIntegral`, `Order.SubprobValuation.choquetIntegral_zero`,
  `Order.SubprobValuation.choquetIntegral_dirac`,
  `Order.SubprobValuation.choquetIntegral_convComb`,
  `Order.SubprobValuation.choquetIntegral_mono_left`,
  `Order.SubprobValuation.choquetIntegral_mono_right`,
  `Order.SubprobValuation.scottContinuous_choquetIntegral_left`,
  `Order.SubprobValuation.scottContinuous_choquetIntegral_right`,
  `Order.SubprobValuation.choquetIntegralScott`: Choquet integration and its linearity,
  monotonicity, and separate Scott-continuity in both the valuation and the integrand.
-/

@[expose] public section

universe u v

namespace Order

open CategoryTheory TopologicalSpace PaperLib

/-! ### 1. Discrete Dcpos -/

/-- Wrapper equipping any type `X` with the discrete partial order `x ≤ y ↔ x = y`. -/
structure DiscreteDcpo (X : Type u) : Type u where
  /-- Underlying element of `X`. -/
  val : X

namespace DiscreteDcpo

/-- Equivalence between `DiscreteDcpo X` and `X`. -/
def equiv (X : Type u) : DiscreteDcpo X ≃ X where
  toFun := DiscreteDcpo.val
  invFun := DiscreteDcpo.mk
  left_inv _ := rfl
  right_inv _ := rfl

theorem equiv_def (X : Type u) : (equiv X : DiscreteDcpo X → X) = DiscreteDcpo.val := by rfl

@[simp, grind =] theorem equiv_apply {X : Type u} (x : DiscreteDcpo X) : equiv X x = x.val := by
  rfl

@[simp, grind =] theorem equiv_symm_apply {X : Type u} (x : X) : (equiv X).symm x = ⟨x⟩ := by rfl

@[ext] theorem ext {X : Type u} {x y : DiscreteDcpo X} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Discrete partial order on `DiscreteDcpo X`: `x ≤ y ↔ x = y`. -/
instance instPartialOrder {X : Type u} : PartialOrder (DiscreteDcpo X) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, h'⟩ ↦ h' h.symm⟩

@[simp, grind =] theorem le_iff {X : Type u} {x y : DiscreteDcpo X} : x ≤ y ↔ x = y := Iff.rfl

@[simp] theorem not_lt {X : Type u} (x y : DiscreteDcpo X) : ¬ (x < y) := id

/-- Every nonempty directed subset of a discrete poset is a singleton, hence has a LUB. -/
instance instIsDirectedComplete {X : Type u} : IsDirectedComplete (DiscreteDcpo X) where
  exists_isLUB D hne hdir := by
    rcases hne with ⟨x, hx⟩
    refine ⟨x, fun y hy ↦ ?_, fun b hb ↦ hb hx⟩
    obtain ⟨z, _, hxz, hyz⟩ := hdir x hx y hy
    exact hyz.trans hxz.symm

/-- Every element of `DiscreteDcpo X` is way-below itself (and only itself). -/
@[simp, grind =] theorem wayBelow_iff {X : Type u} {x y : DiscreteDcpo X} :
    WayBelow x y ↔ x = y := by
  constructor
  · intro h; exact h.le_of_preorder
  · intro hxy D u hne _ hu hy
    subst hxy
    rcases hne with ⟨d, hd⟩
    have hdu : d = u := hu.1 hd
    exact ⟨d, hd, hy.trans hdu.symm⟩

/-- Every discrete dcpo is a continuous domain. -/
instance instIsContinuousPreorder {X : Type u} : IsContinuousPreorder (DiscreteDcpo X) where
  nonempty_wayBelow x := ⟨x, wayBelow_iff.2 rfl⟩
  directedOn_wayBelow x a ha b hb := by
    rw [Set.mem_ofPred_eq, wayBelow_iff] at ha hb
    exact ⟨x, wayBelow_iff.2 rfl, ha, hb⟩
  isLUB_wayBelow x := by
    refine ⟨fun a ha ↦ (wayBelow_iff.1 ha), fun b hb ↦ hb (wayBelow_iff.2 rfl)⟩

/-- Any function out of `DiscreteDcpo X` into a preorder is automatically Scott-continuous. -/
theorem scottContinuous_of_discrete {X : Type u} {P : Type*} [Preorder P]
    (f : DiscreteDcpo X → P) : ScottContinuous f := by
  intro D hne _ u hu
  have hD : D = {u} := by
    ext z; constructor
    · intro hz; exact hu.1 hz
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨d, hd⟩ := hne
      exact (hu.1 hd) ▸ hd
  rw [hD, Set.image_singleton]
  exact isLUB_singleton

/-- Lift any function `f : X → Y` to a `ScottContinuousHom` between discrete dcpos. -/
def map {X Y : Type u} (f : X → Y) :
    ScottContinuousHom (DiscreteDcpo X) (DiscreteDcpo Y) where
  toFun x := ⟨f x.val⟩
  scottContinuous' := scottContinuous_of_discrete _

theorem map_def {X Y : Type u} (f : X → Y) :
    (map f : DiscreteDcpo X → DiscreteDcpo Y) = fun x ↦ ⟨f x.val⟩ := by rfl

@[simp, grind =] theorem map_apply {X Y : Type u} (f : X → Y) (x : DiscreteDcpo X) :
    map f x = ⟨f x.val⟩ := by rfl

end DiscreteDcpo

/-- The discrete-dcpo functor `Type u ⥤ Order.DcpoCat.{u}`. -/
def discreteDcpoFunctor : Type u ⥤ DcpoCat.{u} where
  obj X := DcpoCat.of (DiscreteDcpo X)
  map f := DcpoCat.ofHom (DiscreteDcpo.map f)
  map_id _ := DcpoCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := DcpoCat.hom_ext fun _ ↦ rfl

theorem discreteDcpoFunctor_obj (X : Type u) :
    discreteDcpoFunctor.obj X = DcpoCat.of (DiscreteDcpo X) := by rfl

@[simp, grind =] theorem discreteDcpoFunctor_map_apply {X Y : Type u} (f : X ⟶ Y)
    (x : DiscreteDcpo X) : (discreteDcpoFunctor.map f) x = DiscreteDcpo.mk (f x.val) := by rfl

/-! ### 2. Discrete Subprobability Distributions -/

/-- A **discrete subprobability distribution** on `X`: a function `g : X → [0, 1]` whose real
values are summable with total mass `∑' x, (g x : ℝ) ≤ 1`. -/
structure DiscreteSubprobDist (X : Type u) : Type u where
  /-- Point mass assigned to each element of `X`. -/
  toFun : X → Set.Icc (0 : ℝ) 1
  /-- Summability of the real-valued point masses. -/
  summable' : Summable (fun x ↦ (toFun x : ℝ))
  /-- Subprobability mass bound `∑' x, (toFun x : ℝ) ≤ 1`. -/
  tsum_le_one' : ∑' x, (toFun x : ℝ) ≤ 1

namespace DiscreteSubprobDist

variable {X : Type u}

/-- `FunLike` instance for `DiscreteSubprobDist`. -/
instance instFunLike : FunLike (DiscreteSubprobDist X) X (Set.Icc (0 : ℝ) 1) where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr

@[ext] theorem ext {g₁ g₂ : DiscreteSubprobDist X} (h : ∀ x : X, g₁ x = g₂ x) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

theorem summable (g : DiscreteSubprobDist X) : Summable (fun x ↦ (g x : ℝ)) := g.summable'

theorem tsum_le_one (g : DiscreteSubprobDist X) : ∑' x, (g x : ℝ) ≤ 1 := g.tsum_le_one'

theorem sum_le_one (g : DiscreteSubprobDist X) (s : Finset X) :
    ∑ x ∈ s, (g x : ℝ) ≤ 1 :=
  (g.summable.sum_le_tsum s fun x _ ↦ (g x).2.1).trans g.tsum_le_one

/-- Pointwise partial order on `DiscreteSubprobDist X`. -/
instance instPartialOrder : PartialOrder (DiscreteSubprobDist X) :=
  PartialOrder.lift (DFunLike.coe : DiscreteSubprobDist X → X → Set.Icc (0 : ℝ) 1)
    DFunLike.coe_injective

theorem le_iff {g₁ g₂ : DiscreteSubprobDist X} : g₁ ≤ g₂ ↔ ∀ x : X, g₁ x ≤ g₂ x := Iff.rfl

/-- The zero discrete subprobability distribution. -/
def zero : DiscreteSubprobDist X where
  toFun _ := 0
  summable' := summable_zero
  tsum_le_one' := by simp

theorem zero_def : (zero : DiscreteSubprobDist X).toFun = fun _ ↦ 0 := by rfl

@[simp, grind =] theorem zero_apply (x : X) : (zero : DiscreteSubprobDist X) x = 0 := by rfl

/-- The Dirac point-mass distribution `δ_x` at `x : X`. -/
noncomputable def dirac (x : X) : DiscreteSubprobDist X where
  toFun y := @ite _ (y = x) (Classical.propDecidable _) 1 0
  summable' := by
    classical
    refine summable_of_ne_finset_zero (s := {x}) fun y hy ↦ ?_
    simp only [Finset.mem_singleton] at hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]; rfl
  tsum_le_one' := by
    classical
    have hfun : (fun y : X ↦ ((@ite (Set.Icc (0 : ℝ) 1) (y = x) (Classical.propDecidable _) 1 0 :
        Set.Icc (0 : ℝ) 1) : ℝ)) = fun y ↦ if y = x then (1 : ℝ) else 0 := by
      funext y; split_ifs <;> rfl
    rw [hfun, tsum_ite_eq]

theorem dirac_def (x : X) :
    (dirac x : X → Set.Icc (0 : ℝ) 1) =
      fun y ↦ @ite _ (y = x) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] theorem dirac_self (x : X) : dirac x x = 1 := by
  classical
  rw [dirac_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp, grind =] theorem dirac_of_ne {x y : X} (h : y ≠ x) : dirac x y = 0 := by
  classical
  rw [dirac_def]; exact ite_eq_right_iff.mpr fun hy ↦ absurd hy h

private lemma exists_pointwise_lub_dist {S : Set (DiscreteSubprobDist X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    ∃ u : DiscreteSubprobDist X,
      ∀ x : X, IsLUB ((fun g : DiscreteSubprobDist X ↦ g x) '' S) (u x) := by
  let ufun : X → Set.Icc (0 : ℝ) 1 := fun x ↦
    Order.directedSup ((fun g : DiscreteSubprobDist X ↦ g x) '' S)
      (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h x))
  have hu : ∀ x : X, IsLUB ((fun g : DiscreteSubprobDist X ↦ g x) '' S) (ufun x) :=
    fun x ↦ Order.isLUB_directedSup _ _
  have hfin : ∀ s : Finset X, ∑ x ∈ s, (ufun x : ℝ) ≤ 1 := by
    intro s
    by_contra hlt; push Not at hlt
    let ε : ℝ := ∑ x ∈ s, (ufun x : ℝ) - 1
    have hε : 0 < ε := sub_pos.2 hlt
    have hsne : s.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp only [Finset.sum_empty] at hlt; linarith
    let δ : ℝ := ε / (s.card : ℝ)
    have hδ : 0 < δ := div_pos hε (Nat.cast_pos.2 hsne.card_pos)
    have hex : ∀ x ∈ s, ∃ g ∈ S, (ufun x : ℝ) - δ < (g x : ℝ) := by
      intro x _
      by_contra hall; push Not at hall
      rcases hne with ⟨g₀, hg₀⟩
      let m : Set.Icc (0 : ℝ) 1 :=
        ⟨max 0 ((ufun x : ℝ) - δ),
          ⟨le_max_left _ _, max_le zero_le_one (by linarith [(ufun x).2.2])⟩⟩
      have hle : (ufun x : ℝ) ≤ (m : ℝ) := Subtype.coe_le_coe.2 <| (hu x).2 <| by
        rintro _ ⟨g, hg, rfl⟩
        exact Subtype.coe_le_coe.1 (le_trans (hall g hg) (le_max_right _ _))
      change (ufun x : ℝ) ≤ max 0 ((ufun x : ℝ) - δ) at hle
      rcases max_cases (0 : ℝ) ((ufun x : ℝ) - δ) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hle
        linarith [hall g₀ hg₀, (g₀ x).2.1, (ufun x).2.1]
      · rw [hm] at hle; linarith
    have hcommon : ∀ t : Finset X, t ⊆ s →
        ∃ g ∈ S, ∀ x ∈ t, (ufun x : ℝ) - δ < (g x : ℝ) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; rcases hne with ⟨g₀, hg₀⟩; exact ⟨g₀, hg₀, fun _ h ↦ by simp at h⟩
      | insert a t ha ih =>
        intro hts
        obtain ⟨g₁, hg₁, h₁⟩ := ih (fun x hx ↦ hts (Finset.mem_insert_of_mem hx))
        obtain ⟨g₂, hg₂, h₂⟩ := hex a (hts (Finset.mem_insert_self a t))
        obtain ⟨g, hgS, hg₁g, hg₂g⟩ := hdir g₁ hg₁ g₂ hg₂
        refine ⟨g, hgS, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxt
        · exact lt_of_lt_of_le h₂ (Subtype.coe_le_coe.2 (hg₂g x))
        · exact lt_of_lt_of_le (h₁ x hxt) (Subtype.coe_le_coe.2 (hg₁g x))
    obtain ⟨g, _, hg⟩ := hcommon s (Finset.Subset.refl s)
    have hsumlt : ∑ x ∈ s, ((ufun x : ℝ) - δ) < ∑ x ∈ s, (g x : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hsne hg
    have hsum_eq : ∑ x ∈ s, ((ufun x : ℝ) - δ) = 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [δ, ε]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hsne.card_pos.ne')]
      ring
    linarith [g.sum_le_one s]
  have hsum : Summable (fun x ↦ (ufun x : ℝ)) :=
    summable_of_sum_le (fun x ↦ (ufun x).2.1) hfin
  have htsum : ∑' x, (ufun x : ℝ) ≤ 1 :=
    Real.tsum_le_of_sum_le (fun x ↦ (ufun x).2.1) hfin
  exact ⟨⟨ufun, hsum, htsum⟩, hu⟩

/-- Directed-completeness of `DiscreteSubprobDist X` via pointwise suprema. -/
instance instIsDirectedComplete : IsDirectedComplete (DiscreteSubprobDist X) where
  exists_isLUB S hne hdir := by
    obtain ⟨u, hu⟩ := exists_pointwise_lub_dist hne hdir
    exact ⟨u, ⟨fun g hg x ↦ (hu x).1 ⟨g, hg, rfl⟩,
      fun b hb x ↦ (hu x).2 (by rintro _ ⟨g, hg, rfl⟩; exact hb hg x)⟩⟩

/-- Pointwise barycentric algebra structure on `DiscreteSubprobDist X`. -/
noncomputable instance instBarycentricAlgebra :
    BarycentricAlgebra (DiscreteSubprobDist X) where
  op p g₁ g₂ :=
    { toFun := fun x ↦ BarycentricAlgebra.op p (g₁ x) (g₂ x)
      summable' := by
        have hfun : (fun x ↦ ((BarycentricAlgebra.op p (g₁ x) (g₂ x) : Set.Icc (0 : ℝ) 1) : ℝ)) =
            fun x ↦ (1 - (p : ℝ)) * (g₁ x : ℝ) + (p : ℝ) * (g₂ x : ℝ) := by
          funext x; exact BarycentricAlgebra.coe_op_unitInterval p (g₁ x) (g₂ x)
        rw [hfun]
        exact (g₁.summable.mul_left _).add (g₂.summable.mul_left _)
      tsum_le_one' := by
        have hfun : (fun x ↦ ((BarycentricAlgebra.op p (g₁ x) (g₂ x) : Set.Icc (0 : ℝ) 1) : ℝ)) =
            fun x ↦ (1 - (p : ℝ)) * (g₁ x : ℝ) + (p : ℝ) * (g₂ x : ℝ) := by
          funext x; exact BarycentricAlgebra.coe_op_unitInterval p (g₁ x) (g₂ x)
        rw [hfun, (g₁.summable.mul_left _).tsum_add (g₂.summable.mul_left _),
          tsum_mul_left, tsum_mul_left]
        nlinarith [g₁.tsum_le_one, g₂.tsum_le_one, p.2.1, p.2.2] }
  op_self p g := ext fun x ↦ BarycentricAlgebra.op_self p (g x)
  op_symm p g₁ g₂ := ext fun x ↦ BarycentricAlgebra.op_symm p (g₁ x) (g₂ x)
  op_assoc p r g₁ g₂ g₃ := ext fun x ↦ BarycentricAlgebra.op_assoc p r (g₁ x) (g₂ x) (g₃ x)

/-- Bottom element `zero` on `DiscreteSubprobDist X`. -/
instance instBot : Bot (DiscreteSubprobDist X) := ⟨zero⟩

@[simp, grind =] theorem bot_eq_zero : (⊥ : DiscreteSubprobDist X) = zero := rfl

/-- Pointed barycentric algebra structure on `DiscreteSubprobDist X`. -/
noncomputable instance instPointedBarycentricAlgebra :
    PointedBarycentricAlgebra (DiscreteSubprobDist X) where

@[simp, grind =] theorem convComb_apply (r : Set.Icc (0 : ℝ) 1) (g₁ g₂ : DiscreteSubprobDist X)
    (x : X) :
    BarycentricAlgebra.convComb r g₁ g₂ x = BarycentricAlgebra.convComb r (g₁ x) (g₂ x) := by
  classical
  rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]
  split_ifs <;> rfl

@[simp, grind =] theorem smulUnit_apply (r : Set.Icc (0 : ℝ) 1) (g : DiscreteSubprobDist X)
    (x : X) :
    PointedBarycentricAlgebra.smulUnit r g x = PointedBarycentricAlgebra.smulUnit r (g x) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def,
    convComb_apply, bot_eq_zero, zero_apply]; rfl

/-- Pointwise Kegelspitze structure on `DiscreteSubprobDist X`. -/
noncomputable instance instKegelspitze : Kegelspitze (DiscreteSubprobDist X) :=
  have hpw : ∀ {S : Set (DiscreteSubprobDist X)} {u : DiscreteSubprobDist X},
      S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S u →
      ∀ x : X, IsLUB ((fun g : DiscreteSubprobDist X ↦ g x) '' S) (u x) := by
    intro S u hne hdir hS x
    obtain ⟨u₀, hu₀⟩ := exists_pointwise_lub_dist hne hdir
    exact (hS.unique ⟨fun g hg y ↦ (hu₀ y).1 ⟨g, hg, rfl⟩,
      fun b hb y ↦ (hu₀ y).2 (by rintro _ ⟨g, hg, rfl⟩; exact hb hg y)⟩) ▸ hu₀ x
  have hof : ∀ {S : Set (DiscreteSubprobDist X)} {w : DiscreteSubprobDist X},
      (∀ x : X, IsLUB ((fun g : DiscreteSubprobDist X ↦ g x) '' S) (w x)) → IsLUB S w :=
    fun h ↦ ⟨fun g hg x ↦ (h x).1 ⟨g, hg, rfl⟩,
      fun b hb x ↦ (h x).2 (by rintro _ ⟨g, hg, rfl⟩; exact hb hg x)⟩
  { scottContinuous_smulUnit := scottContinuous_of_eval (fun r _ ↦ r) (fun g x ↦ g x)
      (fun g x ↦ g x) PointedBarycentricAlgebra.smulUnit
      (fun _ ↦ PointedBarycentricAlgebra.smulUnit) smulUnit_apply
      (fun _ ↦ Kegelspitze.scottContinuous_smulUnit) (fun _ ↦ monotone_id)
      (fun x _ _ h ↦ h x) (fun _ _ h _ ↦ by simpa using h) hpw hof
    scottContinuous_convComb := fun r ↦ scottContinuous_of_eval (fun g x ↦ g x) (fun g x ↦ g x)
      (fun g x ↦ g x) (BarycentricAlgebra.convComb r) (fun _ ↦ BarycentricAlgebra.convComb r)
      (convComb_apply r) (fun _ ↦ Kegelspitze.scottContinuous_convComb r) (fun x _ _ h ↦ h x)
      (fun x _ _ h ↦ h x) hpw hpw hof }

end DiscreteSubprobDist

/-! ### 3. Continuous Subprobability Valuations -/

/-- A **continuous subprobability valuation** on a topological space `X`: a Scott-continuous,
strict (`ν ∅ = 0`), modular map `Opens X → [0, 1]`. -/
structure SubprobValuation (X : Type u) [TopologicalSpace X] : Type u where
  /-- Valuation on open subsets of `X`. -/
  toFun : Opens X → Set.Icc (0 : ℝ) 1
  /-- Scott-continuity with respect to the inclusion order on `Opens X`. -/
  scottContinuous' : ScottContinuous toFun
  /-- Strictness at the empty open set. -/
  map_bot' : toFun ⊥ = 0
  /-- Modularity: `ν(U) + ν(V) = ν(U ∪ V) + ν(U ∩ V)`. -/
  modular' (U V : Opens X) :
    (toFun U : ℝ) + (toFun V : ℝ) = (toFun (U ⊔ V) : ℝ) + (toFun (U ⊓ V) : ℝ)

/-- Continuous subprobability valuations on a poset `D` equipped with its Scott topology. -/
abbrev DcpoSubprobValuation (D : Type u) [PartialOrder D] : Type u :=
  SubprobValuation (Topology.WithScott D)

namespace SubprobValuation

section Basic
variable {X : Type u} [TopologicalSpace X]

/-- `FunLike` instance for `SubprobValuation X`. -/
instance instFunLike : FunLike (SubprobValuation X) (Opens X) (Set.Icc (0 : ℝ) 1) where
  coe ν := ν.toFun
  coe_injective ν₁ ν₂ h := by cases ν₁; cases ν₂; congr

@[ext] theorem ext {ν₁ ν₂ : SubprobValuation X} (h : ∀ U : Opens X, ν₁ U = ν₂ U) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

theorem scottContinuous (ν : SubprobValuation X) : ScottContinuous ν := ν.scottContinuous'

theorem monotone (ν : SubprobValuation X) : Monotone ν := ν.scottContinuous'.monotone

@[simp, grind =] theorem map_bot (ν : SubprobValuation X) : ν ⊥ = 0 := ν.map_bot'

theorem modular (ν : SubprobValuation X) (U V : Opens X) :
    (ν U : ℝ) + (ν V : ℝ) = (ν (U ⊔ V) : ℝ) + (ν (U ⊓ V) : ℝ) := ν.modular' U V

/-- Pointwise (stochastic) partial order on `SubprobValuation X`. -/
instance instPartialOrder : PartialOrder (SubprobValuation X) :=
  PartialOrder.lift (DFunLike.coe : SubprobValuation X → Opens X → Set.Icc (0 : ℝ) 1)
    DFunLike.coe_injective

theorem le_iff {ν₁ ν₂ : SubprobValuation X} : ν₁ ≤ ν₂ ↔ ∀ U : Opens X, ν₁ U ≤ ν₂ U := Iff.rfl

/-- The zero subprobability valuation. -/
def zero : SubprobValuation X where
  toFun _ := 0
  scottContinuous' := ScottContinuous.const 0
  map_bot' := rfl
  modular' _ _ := by simp

theorem zero_def : (zero : SubprobValuation X).toFun = fun _ ↦ 0 := by rfl

@[simp, grind =] theorem zero_apply (U : Opens X) : (zero : SubprobValuation X) U = 0 := by rfl

/-- The Dirac valuation `δ_x` assigning `1` to open sets containing `x` and `0` otherwise. -/
noncomputable def dirac (x : X) : SubprobValuation X where
  toFun U := @ite _ (x ∈ U) (Classical.propDecidable _) 1 0
  scottContinuous' D _ _ U hU := by
    classical
    have hUeq : (U : Set X) = ⋃ V ∈ D, (V : Set X) := by
      have hsup : U = sSup D := hU.sSup_eq.symm
      rw [hsup]; simp only [Opens.coe_sSup, Set.biUnion_eq_iUnion]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨V, hVD, rfl⟩
      dsimp only
      split_ifs with hV hU'
      · exact le_rfl
      · exact absurd ((hU.1 hVD) hV) hU'
      · exact zero_le_one
      · exact le_rfl
    · intro b hb
      dsimp only
      split_ifs with hxU
      · have hx : x ∈ ⋃ V ∈ D, (V : Set X) := hUeq ▸ hxU
        rcases Set.mem_iUnion₂.1 hx with ⟨V, hVD, hxV⟩
        have hVb := hb ⟨V, hVD, rfl⟩
        dsimp only at hVb
        split_ifs at hVb with h
        · exact hVb
        · exact absurd hxV h
      · exact b.2.1
  map_bot' := by
    classical
    exact ite_eq_right_iff.mpr fun h ↦ False.elim h
  modular' U V := by
    classical
    by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;>
      simp [hxU, hxV, Opens.mem_sup, Opens.mem_inf]

theorem dirac_def (x : X) :
    (dirac x : Opens X → Set.Icc (0 : ℝ) 1) =
      fun U ↦ @ite _ (x ∈ U) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] theorem dirac_apply_of_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    dirac x U = 1 := by
  classical
  rw [dirac_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem dirac_apply_of_not_mem {x : X} {U : Opens X} (hx : x ∉ U) :
    dirac x U = 0 := by
  classical
  rw [dirac_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma exists_gt_sub_of_lub_Icc {S : Set (Set.Icc (0 : ℝ) 1)} (hne : S.Nonempty)
    {u : Set.Icc (0 : ℝ) 1} (hu : IsLUB S u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ S, (u : ℝ) - δ < (s : ℝ) := by
  by_contra h; push Not at h; rcases hne with ⟨s₀, hs₀⟩
  let m : Set.Icc (0 : ℝ) 1 :=
    ⟨max 0 ((u : ℝ) - δ), ⟨le_max_left _ _, max_le zero_le_one (by linarith [u.2.2])⟩⟩
  have hle : (u : ℝ) ≤ (m : ℝ) := Subtype.coe_le_coe.2 <|
    hu.2 fun s hs ↦ Subtype.coe_le_coe.1 (le_trans (h s hs) (le_max_right _ _))
  change (u : ℝ) ≤ max 0 ((u : ℝ) - δ) at hle
  rcases max_cases (0 : ℝ) ((u : ℝ) - δ) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at hle; linarith [h s₀ hs₀, s₀.2.1, u.2.1]
  · rw [hm] at hle; linarith

private lemma exists_pointwise_lub_val {S : Set (SubprobValuation X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    ∃ u : SubprobValuation X,
      ∀ U : Opens X, IsLUB ((fun ν : SubprobValuation X ↦ ν U) '' S) (u U) := by
  let ufun : Opens X → Set.Icc (0 : ℝ) 1 := fun U ↦
    Order.directedSup ((fun ν : SubprobValuation X ↦ ν U) '' S)
      (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h U))
  have hu : ∀ U : Opens X, IsLUB ((fun ν : SubprobValuation X ↦ ν U) '' S) (ufun U) :=
    fun U ↦ Order.isLUB_directedSup _ _
  have hsc : ScottContinuous ufun := by
    intro E hEne hEdir U hEU
    refine ⟨?_, ?_⟩
    · rintro _ ⟨V, hVE, rfl⟩
      exact (hu V).2 <| by
        rintro _ ⟨ν, hνS, rfl⟩
        exact (ν.monotone (hEU.1 hVE)).trans ((hu U).1 ⟨ν, hνS, rfl⟩)
    · intro b hb
      exact (hu U).2 <| by
        rintro _ ⟨ν, hνS, rfl⟩
        exact (ν.scottContinuous hEne hEdir hEU).2 <| by
          rintro _ ⟨V, hVE, rfl⟩
          exact ((hu V).1 ⟨ν, hνS, rfl⟩).trans (hb ⟨V, hVE, rfl⟩)
  have hbot : ufun ⊥ = 0 := by
    apply le_antisymm
    · exact (hu ⊥).2 <| by rintro _ ⟨ν, _, rfl⟩; simp
    · exact (ufun ⊥).2.1
  have hmod : ∀ U V : Opens X,
      (ufun U : ℝ) + (ufun V : ℝ) = (ufun (U ⊔ V) : ℝ) + (ufun (U ⊓ V) : ℝ) := by
    intro U V
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      let δ : ℝ := ((ufun U : ℝ) + (ufun V : ℝ) - ((ufun (U ⊔ V) : ℝ) + (ufun (U ⊓ V) : ℝ))) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨_, ⟨ν₁, hν₁, rfl⟩, h1⟩ := exists_gt_sub_of_lub_Icc (hne.image _) (hu U) hδ
      obtain ⟨_, ⟨ν₂, hν₂, rfl⟩, h2⟩ := exists_gt_sub_of_lub_Icc (hne.image _) (hu V) hδ
      obtain ⟨ν, hνS, h₁ν, h₂ν⟩ := hdir ν₁ hν₁ ν₂ hν₂
      have hU : (ufun U : ℝ) - δ < (ν U : ℝ) := lt_of_lt_of_le h1 (Subtype.coe_le_coe.2 (h₁ν U))
      have hV : (ufun V : ℝ) - δ < (ν V : ℝ) := lt_of_lt_of_le h2 (Subtype.coe_le_coe.2 (h₂ν V))
      have hsup : (ν (U ⊔ V) : ℝ) ≤ (ufun (U ⊔ V) : ℝ) :=
        Subtype.coe_le_coe.2 ((hu (U ⊔ V)).1 ⟨ν, hνS, rfl⟩)
      have hinf : (ν (U ⊓ V) : ℝ) ≤ (ufun (U ⊓ V) : ℝ) :=
        Subtype.coe_le_coe.2 ((hu (U ⊓ V)).1 ⟨ν, hνS, rfl⟩)
      have hm := ν.modular U V
      dsimp [δ] at hU hV; linarith
    · by_contra hlt; push Not at hlt
      let δ : ℝ := ((ufun (U ⊔ V) : ℝ) + (ufun (U ⊓ V) : ℝ) - ((ufun U : ℝ) + (ufun V : ℝ))) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨_, ⟨ν₁, hν₁, rfl⟩, h1⟩ := exists_gt_sub_of_lub_Icc (hne.image _) (hu (U ⊔ V)) hδ
      obtain ⟨_, ⟨ν₂, hν₂, rfl⟩, h2⟩ := exists_gt_sub_of_lub_Icc (hne.image _) (hu (U ⊓ V)) hδ
      obtain ⟨ν, hνS, h₁ν, h₂ν⟩ := hdir ν₁ hν₁ ν₂ hν₂
      have hsup : (ufun (U ⊔ V) : ℝ) - δ < (ν (U ⊔ V) : ℝ) :=
        lt_of_lt_of_le h1 (Subtype.coe_le_coe.2 (h₁ν (U ⊔ V)))
      have hinf : (ufun (U ⊓ V) : ℝ) - δ < (ν (U ⊓ V) : ℝ) :=
        lt_of_lt_of_le h2 (Subtype.coe_le_coe.2 (h₂ν (U ⊓ V)))
      have hU : (ν U : ℝ) ≤ (ufun U : ℝ) := Subtype.coe_le_coe.2 ((hu U).1 ⟨ν, hνS, rfl⟩)
      have hV : (ν V : ℝ) ≤ (ufun V : ℝ) := Subtype.coe_le_coe.2 ((hu V).1 ⟨ν, hνS, rfl⟩)
      have hm := ν.modular U V
      dsimp [δ] at hsup hinf; linarith
  exact ⟨⟨ufun, hsc, hbot, hmod⟩, hu⟩

/-- Directed-completeness of `SubprobValuation X` via pointwise suprema. -/
instance instIsDirectedComplete : IsDirectedComplete (SubprobValuation X) where
  exists_isLUB S hne hdir := by
    obtain ⟨u, hu⟩ := exists_pointwise_lub_val hne hdir
    exact ⟨u, ⟨fun ν hν U ↦ (hu U).1 ⟨ν, hν, rfl⟩,
      fun b hb U ↦ (hu U).2 (by rintro _ ⟨ν, hν, rfl⟩; exact hb hν U)⟩⟩

theorem isLUB_apply_of_directed {S : Set (SubprobValuation X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) {u : SubprobValuation X} (hu : IsLUB S u) (U : Opens X) :
    IsLUB ((fun ν : SubprobValuation X ↦ ν U) '' S) (u U) := by
  obtain ⟨u₀, hu₀⟩ := exists_pointwise_lub_val hne hdir
  exact (hu.unique ⟨fun ν hν V ↦ (hu₀ V).1 ⟨ν, hν, rfl⟩,
    fun b hb V ↦ (hu₀ V).2 (by rintro _ ⟨ν, hν, rfl⟩; exact hb hν V)⟩) ▸ hu₀ U

/-- Pointwise barycentric algebra structure on `SubprobValuation X`. -/
noncomputable instance instBarycentricAlgebra :
    BarycentricAlgebra (SubprobValuation X) where
  op p ν₁ ν₂ :=
    { toFun := fun U ↦ BarycentricAlgebra.op p (ν₁ U) (ν₂ U)
      scottContinuous' := by
        let r : Set.Icc (0 : ℝ) 1 := ⟨1 - (p : ℝ), ⟨sub_nonneg.2 p.2.2.le, sub_le_self 1 p.2.1.le⟩⟩
        have hfun : (fun U : Opens X ↦ BarycentricAlgebra.op p (ν₁ U) (ν₂ U)) =
            (fun q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
              BarycentricAlgebra.convComb r q.1 q.2) ∘ (fun U : Opens X ↦ (ν₁ U, ν₂ U)) := by
          funext U; change BarycentricAlgebra.op p (ν₁ U) (ν₂ U) = BarycentricAlgebra.convComb r _ _
          rw [BarycentricAlgebra.convComb_of_mem_Ioo (sub_pos.2 p.2.2) (sub_lt_self 1 p.2.1)]
          congr 1; exact Subtype.ext (by simp [r])
        rw [hfun]
        exact (ScottContinuous.prodMk ν₁.scottContinuous ν₂.scottContinuous).comp
          (Kegelspitze.scottContinuous_convComb r)
      map_bot' := by
        rw [ν₁.map_bot, ν₂.map_bot, BarycentricAlgebra.op_self]
      modular' U V := by
        simp only [BarycentricAlgebra.coe_op_unitInterval]
        have h1 := ν₁.modular U V
        have h2 := ν₂.modular U V
        calc
          (1 - (p : ℝ)) * (ν₁ U : ℝ) + (p : ℝ) * (ν₂ U : ℝ) +
              ((1 - (p : ℝ)) * (ν₁ V : ℝ) + (p : ℝ) * (ν₂ V : ℝ))
            = (1 - (p : ℝ)) * ((ν₁ U : ℝ) + (ν₁ V : ℝ)) +
                (p : ℝ) * ((ν₂ U : ℝ) + (ν₂ V : ℝ)) := by ring
          _ = (1 - (p : ℝ)) * ((ν₁ (U ⊔ V) : ℝ) + (ν₁ (U ⊓ V) : ℝ)) +
                (p : ℝ) * ((ν₂ (U ⊔ V) : ℝ) + (ν₂ (U ⊓ V) : ℝ)) := by rw [h1, h2]
          _ = (1 - (p : ℝ)) * (ν₁ (U ⊔ V) : ℝ) + (p : ℝ) * (ν₂ (U ⊔ V) : ℝ) +
                ((1 - (p : ℝ)) * (ν₁ (U ⊓ V) : ℝ) + (p : ℝ) * (ν₂ (U ⊓ V) : ℝ)) := by ring }
  op_self p ν := ext fun U ↦ BarycentricAlgebra.op_self p (ν U)
  op_symm p ν₁ ν₂ := ext fun U ↦ BarycentricAlgebra.op_symm p (ν₁ U) (ν₂ U)
  op_assoc p r ν₁ ν₂ ν₃ := ext fun U ↦ BarycentricAlgebra.op_assoc p r (ν₁ U) (ν₂ U) (ν₃ U)

/-- Bottom element `zero` on `SubprobValuation X`. -/
instance instBot : Bot (SubprobValuation X) := ⟨zero⟩

@[simp, grind =] theorem bot_eq_zero : (⊥ : SubprobValuation X) = zero := rfl

/-- Pointed barycentric algebra structure on `SubprobValuation X`. -/
noncomputable instance instPointedBarycentricAlgebra :
    PointedBarycentricAlgebra (SubprobValuation X) where

@[simp, grind =] theorem op_apply (p : Set.Ioo (0 : ℝ) 1) (ν₁ ν₂ : SubprobValuation X)
    (U : Opens X) :
    BarycentricAlgebra.op p ν₁ ν₂ U = BarycentricAlgebra.op p (ν₁ U) (ν₂ U) := by rfl

@[simp, grind =] theorem convComb_apply (r : Set.Icc (0 : ℝ) 1) (ν₁ ν₂ : SubprobValuation X)
    (U : Opens X) :
    BarycentricAlgebra.convComb r ν₁ ν₂ U = BarycentricAlgebra.convComb r (ν₁ U) (ν₂ U) := by
  classical
  rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]
  split_ifs <;> simp

@[simp, grind =] theorem smulUnit_apply (r : Set.Icc (0 : ℝ) 1) (ν : SubprobValuation X)
    (U : Opens X) :
    PointedBarycentricAlgebra.smulUnit r ν U = PointedBarycentricAlgebra.smulUnit r (ν U) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def,
    convComb_apply, bot_eq_zero, zero_apply]; rfl

/-- Pointwise Kegelspitze structure on `SubprobValuation X`. -/
noncomputable instance instKegelspitze : Kegelspitze (SubprobValuation X) :=
  have hof : ∀ {S : Set (SubprobValuation X)} {w : SubprobValuation X},
      (∀ U : Opens X, IsLUB ((fun ν : SubprobValuation X ↦ ν U) '' S) (w U)) → IsLUB S w :=
    fun h ↦ ⟨fun ν hν U ↦ (h U).1 ⟨ν, hν, rfl⟩,
      fun b hb U ↦ (h U).2 (by rintro _ ⟨ν, hν, rfl⟩; exact hb hν U)⟩
  { scottContinuous_smulUnit := scottContinuous_of_eval (fun r _ ↦ r) (fun ν U ↦ ν U)
      (fun ν U ↦ ν U) PointedBarycentricAlgebra.smulUnit
      (fun _ ↦ PointedBarycentricAlgebra.smulUnit) smulUnit_apply
      (fun _ ↦ Kegelspitze.scottContinuous_smulUnit) (fun _ ↦ monotone_id)
      (fun U _ _ h ↦ h U) (fun _ _ h _ ↦ by simpa using h)
      (fun hne hdir hS U ↦ isLUB_apply_of_directed hne hdir hS U) hof
    scottContinuous_convComb := fun r ↦ scottContinuous_of_eval (fun ν U ↦ ν U) (fun ν U ↦ ν U)
      (fun ν U ↦ ν U) (BarycentricAlgebra.convComb r) (fun _ ↦ BarycentricAlgebra.convComb r)
      (convComb_apply r) (fun _ ↦ Kegelspitze.scottContinuous_convComb r) (fun U _ _ h ↦ h U)
      (fun U _ _ h ↦ h U)
      (fun hne hdir hS U ↦ isLUB_apply_of_directed hne hdir hS U)
      (fun hne hdir hS U ↦ isLUB_apply_of_directed hne hdir hS U) hof }

/-- Finite subconvex combination `∑ i ∈ s, w i • ν i` of subprobability valuations when
`∑ i ∈ s, (w i : ℝ) ≤ 1`. -/
noncomputable def finSum {ι : Type*} (s : Finset ι) (w : ι → Set.Icc (0 : ℝ) 1)
    (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1) (ν : ι → SubprobValuation X) : SubprobValuation X where
  toFun U :=
    ⟨∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ),
      ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (w i).2.1 (ν i U).2.1,
       (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (w i).2.1 (ν i U).2.2).trans hw⟩⟩
  scottContinuous' D hne hdir U hU := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨V, hVD, rfl⟩
      exact Subtype.coe_le_coe.1 <| Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 ((ν i).monotone (hU.1 hVD))) (w i).2.1
    · intro b hb
      apply Subtype.coe_le_coe.1
      change ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) ≤ (b : ℝ)
      by_contra hlt; push Not at hlt
      let ε : ℝ := ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) - (b : ℝ)
      have hε : 0 < ε := sub_pos.2 hlt
      have hsne : s.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h; simp only [Finset.sum_empty] at hlt; linarith [b.2.1]
      let δ : ℝ := ε / (s.card : ℝ)
      have hδ : 0 < δ := div_pos hε (Nat.cast_pos.2 hsne.card_pos)
      have hex : ∀ i ∈ s, ∃ V ∈ D, (w i : ℝ) * (ν i U : ℝ) - δ < (w i : ℝ) * (ν i V : ℝ) := by
        intro i _
        by_cases hwi : (w i : ℝ) = 0
        · rcases hne with ⟨V₀, hV₀⟩; exact ⟨V₀, hV₀, by simp [hwi, hδ]⟩
        · have hwpos : 0 < (w i : ℝ) := lt_of_le_of_ne (w i).2.1 (Ne.symm hwi)
          obtain ⟨_, ⟨V, hVD, rfl⟩, hV⟩ := exists_gt_sub_of_lub_Icc (hne.image _)
            ((ν i).scottContinuous hne hdir hU) (div_pos hδ hwpos)
          refine ⟨V, hVD, ?_⟩
          have hmul := mul_lt_mul_of_pos_left hV hwpos
          rw [mul_sub, mul_div_cancel₀ _ hwpos.ne'] at hmul
          exact hmul
      have hcommon : ∀ t : Finset ι, t ⊆ s →
          ∃ V ∈ D, ∀ i ∈ t, (w i : ℝ) * (ν i U : ℝ) - δ < (w i : ℝ) * (ν i V : ℝ) := by
        classical
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; rcases hne with ⟨V₀, hV₀⟩; exact ⟨V₀, hV₀, fun _ h ↦ by simp at h⟩
        | insert a t ha ih =>
          intro hts
          obtain ⟨V₁, hV₁, h₁⟩ := ih (fun i hi ↦ hts (Finset.mem_insert_of_mem hi))
          obtain ⟨V₂, hV₂, h₂⟩ := hex a (hts (Finset.mem_insert_self a t))
          obtain ⟨V, hVD, h₁V, h₂V⟩ := hdir V₁ hV₁ V₂ hV₂
          refine ⟨V, hVD, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | hit
          · exact lt_of_lt_of_le h₂ <|
              mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 ((ν i).monotone h₂V)) (w i).2.1
          · exact lt_of_lt_of_le (h₁ i hit) <|
              mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 ((ν i).monotone h₁V)) (w i).2.1
      obtain ⟨V, hVD, hV⟩ := hcommon s (Finset.Subset.refl s)
      have hsumlt : ∑ i ∈ s, ((w i : ℝ) * (ν i U : ℝ) - δ) <
          ∑ i ∈ s, (w i : ℝ) * (ν i V : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hsne hV
      have hsum_eq : ∑ i ∈ s, ((w i : ℝ) * (ν i U : ℝ) - δ) = (b : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp [δ, ε]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hsne.card_pos.ne')]
        ring
      have hVb : ∑ i ∈ s, (w i : ℝ) * (ν i V : ℝ) ≤ (b : ℝ) :=
        Subtype.coe_le_coe.2 (hb ⟨V, hVD, rfl⟩)
      linarith
  map_bot' := Subtype.ext <| by simp
  modular' U V := by
    change (∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ)) + (∑ i ∈ s, (w i : ℝ) * (ν i V : ℝ)) =
      (∑ i ∈ s, (w i : ℝ) * (ν i (U ⊔ V) : ℝ)) + (∑ i ∈ s, (w i : ℝ) * (ν i (U ⊓ V) : ℝ))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := (ν i).modular U V
    rw [← mul_add, hm, mul_add]

theorem finSum_def {ι : Type*} (s : Finset ι) (w : ι → Set.Icc (0 : ℝ) 1)
    (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1) (ν : ι → SubprobValuation X) (U : Opens X) :
    (finSum s w hw ν U : ℝ) = ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) := by rfl

@[simp, norm_cast, grind =] theorem coe_finSum_apply {ι : Type*} (s : Finset ι)
    (w : ι → Set.Icc (0 : ℝ) 1) (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1) (ν : ι → SubprobValuation X)
    (U : Opens X) : (finSum s w hw ν U : ℝ) = ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) := by rfl

/-- Predicate identifying **simple subprobability valuations** (finite subconvex combinations
of Dirac valuations). -/
def IsSimpleValuation (ν : SubprobValuation X) : Prop :=
  ∃ (n : ℕ) (w : Fin n → Set.Icc (0 : ℝ) 1) (hw : ∑ i : Fin n, (w i : ℝ) ≤ 1)
    (x : Fin n → X), ν = finSum Finset.univ w hw (fun i ↦ dirac (x i))

theorem isSimpleValuation_def (ν : SubprobValuation X) :
    IsSimpleValuation ν =
      (∃ (n : ℕ) (w : Fin n → Set.Icc (0 : ℝ) 1) (hw : ∑ i : Fin n, (w i : ℝ) ≤ 1)
        (x : Fin n → X), ν = finSum Finset.univ w hw (fun i ↦ dirac (x i))) := by rfl

@[simp, grind =] theorem isSimpleValuation_iff {ν : SubprobValuation X} :
    IsSimpleValuation ν ↔
      ∃ (n : ℕ) (w : Fin n → Set.Icc (0 : ℝ) 1) (hw : ∑ i : Fin n, (w i : ℝ) ≤ 1)
        (x : Fin n → X), ν = finSum Finset.univ w hw (fun i ↦ dirac (x i)) := Iff.rfl

theorem isSimpleValuation_zero : IsSimpleValuation (zero : SubprobValuation X) := by
  refine ⟨0, Fin.elim0, by simp, Fin.elim0, ext fun U ↦ Subtype.ext ?_⟩
  simp

theorem isSimpleValuation_dirac (x : X) : IsSimpleValuation (dirac x) := by
  refine ⟨1, fun _ ↦ 1, by simp, fun _ ↦ x, ext fun U ↦ Subtype.ext ?_⟩
  simp

theorem isSimpleValuation_convComb {ν₁ ν₂ : SubprobValuation X} (r : Set.Icc (0 : ℝ) 1)
    (h₁ : IsSimpleValuation ν₁) (h₂ : IsSimpleValuation ν₂) :
    IsSimpleValuation (BarycentricAlgebra.convComb r ν₁ ν₂) := by
  rcases h₁ with ⟨n₁, w₁, hw₁, x₁, rfl⟩
  rcases h₂ with ⟨n₂, w₂, hw₂, x₂, rfl⟩
  let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
  let w : Fin (n₁ + n₂) → Set.Icc (0 : ℝ) 1 := fun k ↦
    match e k with
    | Sum.inl i => PointedBarycentricAlgebra.smulUnit r (w₁ i)
    | Sum.inr j => PointedBarycentricAlgebra.smulUnit (unitInterval.symm r) (w₂ j)
  let x : Fin (n₁ + n₂) → X := fun k ↦
    match e k with
    | Sum.inl i => x₁ i
    | Sum.inr j => x₂ j
  have hw : ∑ k : Fin (n₁ + n₂), (w k : ℝ) ≤ 1 := by
    have hsplit : ∑ k : Fin (n₁ + n₂), (w k : ℝ) =
        (∑ i : Fin n₁, (r : ℝ) * (w₁ i : ℝ)) +
        (∑ j : Fin n₂, (1 - (r : ℝ)) * (w₂ j : ℝ)) := by
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [w, e]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [w, e, unitInterval.coe_symm_eq]
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hw₁, hw₂, r.2.1, r.2.2]
  refine ⟨n₁ + n₂, w, hw, x, ext fun U ↦ Subtype.ext ?_⟩
  rw [convComb_apply, BarycentricAlgebra.convComb_unitInterval, coe_finSum_apply,
    coe_finSum_apply, coe_finSum_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  have hL : ∑ i : Fin n₁, (w (e.symm (Sum.inl i)) : ℝ) * (dirac (x (e.symm (Sum.inl i))) U : ℝ) =
      (r : ℝ) * ∑ i : Fin n₁, (w₁ i : ℝ) * (dirac (x₁ i) U : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, x, e, mul_assoc]
  have hR : ∑ j : Fin n₂, (w (e.symm (Sum.inr j)) : ℝ) * (dirac (x (e.symm (Sum.inr j))) U : ℝ) =
      (1 - (r : ℝ)) * ∑ j : Fin n₂, (w₂ j : ℝ) * (dirac (x₂ j) U : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, x, e, unitInterval.coe_symm_eq, mul_assoc]
  rw [hL, hR]

theorem isSimpleValuation_smulUnit {ν : SubprobValuation X} (r : Set.Icc (0 : ℝ) 1)
    (h : IsSimpleValuation ν) : IsSimpleValuation (PointedBarycentricAlgebra.smulUnit r ν) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, bot_eq_zero]
  exact isSimpleValuation_convComb r h isSimpleValuation_zero

end Basic

/-! ### 4. Choquet Integration -/

section Choquet
variable {X : Type u} [TopologicalSpace X]

/-- Superlevel open set `{x : X | t < (f x : ℝ)}` for a lower semicontinuous `[0, 1]`-valued map. -/
def superlevelOpen (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) (t : ℝ) : Opens X :=
  ⟨{x : X | t < (f x : ℝ)}, hf t⟩

theorem superlevelOpen_def (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) (t : ℝ) :
    (superlevelOpen f hf t : Set X) = {x : X | t < (f x : ℝ)} := by rfl

@[simp, grind =] theorem mem_superlevelOpen_iff (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) {t : ℝ} {x : X} :
    x ∈ superlevelOpen f hf t ↔ t < (f x : ℝ) := Iff.rfl

theorem superlevelOpen_antitone (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) : Antitone (superlevelOpen f hf) :=
  fun _ _ hst _ hx ↦ lt_of_le_of_lt hst hx

/-- Every Scott-continuous map `f : D → [0, 1]` has Scott-open superlevel sets `{x | t < f x}`. -/
theorem isOpen_superlevel_of_scottContinuous {D : Type u} [PartialOrder D]
    {f : D → Set.Icc (0 : ℝ) 1} (hf : ScottContinuous f) (t : ℝ) :
    IsOpen {x : Topology.WithScott D | t < (f (Topology.WithScott.ofScott x) : ℝ)} := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  refine ⟨?_, ?_⟩
  · intro x y hxy hx
    exact lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (hf.monotone hxy))
  · intro S _ hSne hSdir u hSu hu
    have hflub := hf hSne hSdir hSu
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hle : ∀ s ∈ S, (f (Topology.WithScott.ofScott s) : ℝ) ≤ t := by
      intro s hs
      by_contra hlt; push Not at hlt
      have : s ∈ S ∩ {x : Topology.WithScott D | t < (f (Topology.WithScott.ofScott x) : ℝ)} :=
        ⟨hs, hlt⟩
      rw [hdisj] at this; exact this
    change t < (f (Topology.WithScott.ofScott u) : ℝ) at hu
    by_cases ht0 : t < 0
    · rcases hSne with ⟨s₀, hs₀⟩
      linarith [(f (Topology.WithScott.ofScott s₀)).2.1, hle s₀ hs₀]
    · push Not at ht0
      by_cases ht1 : 1 ≤ t
      · linarith [(f (Topology.WithScott.ofScott u)).2.2, hu]
      · push Not at ht1
        let m : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht0, ht1.le⟩⟩
        have hub : m ∈ upperBounds (f '' (Topology.WithScott.ofScott '' S)) := by
          rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          exact Subtype.coe_le_coe.1 (hle s hs)
        have hfu : (f (Topology.WithScott.ofScott u) : ℝ) ≤ t := by
          rw [Set.image_image] at hub
          exact Subtype.coe_le_coe.2 (hflub.2 hub)
        linarith

private lemma antitone_valuation_superlevel (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    Antitone (fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ)) :=
  fun _ _ hst ↦ Subtype.coe_le_coe.2 (ν.monotone (superlevelOpen_antitone f hf hst))

private lemma intervalIntegrable_valuation_superlevel (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ)) MeasureTheory.volume a b :=
  (antitone_valuation_superlevel ν f hf).intervalIntegrable

/-- The **Choquet integral** `∫ x, f x dν = ∫ t in 0..1, ν({x | t < f x}) dt` of a lower
semicontinuous map `f : X → [0, 1]` against a subprobability valuation `ν`. -/
noncomputable def choquetIntegral (ν : SubprobValuation X) (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) : Set.Icc (0 : ℝ) 1 :=
  ⟨∫ t in (0 : ℝ)..1, (ν (superlevelOpen f hf t) : ℝ),
    ⟨by
      have h0 : (∫ _ in (0 : ℝ)..1, (0 : ℝ)) ≤
          ∫ t in (0 : ℝ)..1, (ν (superlevelOpen f hf t) : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (intervalIntegrable_valuation_superlevel ν f hf 0 1) fun t _ ↦
            (ν (superlevelOpen f hf t)).2.1
      simpa using h0,
     by
      have h1 : (∫ t in (0 : ℝ)..1, (ν (superlevelOpen f hf t) : ℝ)) ≤
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_valuation_superlevel ν f hf 0 1) intervalIntegrable_const fun t _ ↦
            (ν (superlevelOpen f hf t)).2.2
      simpa using h1⟩⟩

theorem choquetIntegral_def (ν : SubprobValuation X) (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    (choquetIntegral ν f hf : ℝ) = ∫ t in (0 : ℝ)..1, (ν (superlevelOpen f hf t) : ℝ) := by rfl

@[simp, norm_cast, grind =] theorem coe_choquetIntegral (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    (choquetIntegral ν f hf : ℝ) = ∫ t in (0 : ℝ)..1, (ν (superlevelOpen f hf t) : ℝ) := by rfl

@[simp, grind =] theorem choquetIntegral_zero (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    choquetIntegral zero f hf = 0 := Subtype.ext <| by
  simp [coe_choquetIntegral]

@[simp, grind =] theorem choquetIntegral_dirac (x : X) (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    choquetIntegral (dirac x) f hf = f x := Subtype.ext <| by
  rw [coe_choquetIntegral]
  set c : ℝ := (f x : ℝ)
  have hc0 : 0 ≤ c := (f x).2.1
  have hc1 : c ≤ 1 := (f x).2.2
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (dirac x (superlevelOpen f hf t) : ℝ))
      MeasureTheory.volume 0 c := intervalIntegrable_valuation_superlevel (dirac x) f hf 0 c
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (dirac x (superlevelOpen f hf t) : ℝ))
      MeasureTheory.volume c 1 := intervalIntegrable_valuation_superlevel (dirac x) f hf c 1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft : ∫ t in (0 : ℝ)..c, (dirac x (superlevelOpen f hf t) : ℝ) = c := by
    have hcongr : ∫ t in (0 : ℝ)..c, (dirac x (superlevelOpen f hf t) : ℝ) =
        ∫ _ in (0 : ℝ)..c, (1 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hc0 fun t ht ↦ by
        have hx : x ∈ superlevelOpen f hf t := ht.2
        simp [dirac_apply_of_mem hx]
    rw [hcongr]; simp
  have hright : ∫ t in c..1, (dirac x (superlevelOpen f hf t) : ℝ) = 0 := by
    have hcongr : ∫ t in c..1, (dirac x (superlevelOpen f hf t) : ℝ) =
        ∫ _ in c..1, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hc1 fun t ht ↦ by
        have hx : x ∉ superlevelOpen f hf t := not_lt.2 ht.1.le
        simp [dirac_apply_of_not_mem hx]
    rw [hcongr]; simp
  rw [hleft, hright, add_zero]

theorem choquetIntegral_convComb (r : Set.Icc (0 : ℝ) 1) (ν₁ ν₂ : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    choquetIntegral (BarycentricAlgebra.convComb r ν₁ ν₂) f hf =
      BarycentricAlgebra.convComb r (choquetIntegral ν₁ f hf) (choquetIntegral ν₂ f hf) :=
  Subtype.ext <| by
    rw [coe_choquetIntegral, BarycentricAlgebra.convComb_unitInterval,
      coe_choquetIntegral, coe_choquetIntegral]
    have hfun : (fun t : ℝ ↦ (BarycentricAlgebra.convComb r ν₁ ν₂ (superlevelOpen f hf t) : ℝ)) =
        fun t ↦ (r : ℝ) * (ν₁ (superlevelOpen f hf t) : ℝ) +
          (1 - (r : ℝ)) * (ν₂ (superlevelOpen f hf t) : ℝ) := by
      funext t
      rw [convComb_apply, BarycentricAlgebra.convComb_unitInterval]
    rw [hfun, intervalIntegral.integral_add
        ((intervalIntegrable_valuation_superlevel ν₁ f hf 0 1).const_mul _)
        ((intervalIntegrable_valuation_superlevel ν₂ f hf 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem choquetIntegral_smulUnit (r : Set.Icc (0 : ℝ) 1) (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    choquetIntegral (PointedBarycentricAlgebra.smulUnit r ν) f hf =
      PointedBarycentricAlgebra.smulUnit r (choquetIntegral ν f hf) := by
  rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def,
    bot_eq_zero, choquetIntegral_convComb, choquetIntegral_zero]; rfl

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b hfs), ih hfs]

theorem choquetIntegral_finSum {ι : Type*} (s : Finset ι) (w : ι → Set.Icc (0 : ℝ) 1)
    (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1) (ν : ι → SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    (choquetIntegral (finSum s w hw ν) f hf : ℝ) =
      ∑ i ∈ s, (w i : ℝ) * (choquetIntegral (ν i) f hf : ℝ) := by
  rw [coe_choquetIntegral]
  have hfun : (fun t : ℝ ↦ (finSum s w hw ν (superlevelOpen f hf t) : ℝ)) =
      fun t ↦ ∑ i ∈ s, (w i : ℝ) * (ν i (superlevelOpen f hf t) : ℝ) := by
    funext t; exact coe_finSum_apply s w hw ν (superlevelOpen f hf t)
  rw [hfun, intervalIntegral_finset_sum s _ 0 1 fun i _ ↦
    (intervalIntegrable_valuation_superlevel (ν i) f hf 0 1).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, coe_choquetIntegral]

theorem choquetIntegral_mono_left {ν₁ ν₂ : SubprobValuation X} (h : ν₁ ≤ ν₂)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    choquetIntegral ν₁ f hf ≤ choquetIntegral ν₂ f hf :=
  Subtype.coe_le_coe.1 <| intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_valuation_superlevel ν₁ f hf 0 1)
    (intervalIntegrable_valuation_superlevel ν₂ f hf 0 1)
    fun t _ ↦ Subtype.coe_le_coe.2 (h (superlevelOpen f hf t))

theorem choquetIntegral_mono_right (ν : SubprobValuation X)
    {f g : X → Set.Icc (0 : ℝ) 1}
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    (hg : ∀ t : ℝ, IsOpen {x : X | t < (g x : ℝ)})
    (hfg : ∀ x : X, f x ≤ g x) :
    choquetIntegral ν f hf ≤ choquetIntegral ν g hg :=
  Subtype.coe_le_coe.1 <| intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_valuation_superlevel ν f hf 0 1)
    (intervalIntegrable_valuation_superlevel ν g hg 0 1)
    fun _ _ ↦ Subtype.coe_le_coe.2 <| ν.monotone fun x hx ↦
      lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (hfg x))

private lemma antitone_integral_le_upper_riemann {g : ℝ → ℝ} (hg : Antitone g)
    (h0 : ∀ t, 0 ≤ g t) (h1 : ∀ t, g t ≤ 1) {N : ℕ} (hN : 0 < N) :
    ∫ t in (0 : ℝ)..1, g t ≤
      (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, g (((k + 1 : ℕ) : ℝ) / (N : ℝ))) + 1 / (N : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsplit : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (f := g) (μ := MeasureTheory.volume) fun _ _ ↦ hg.intervalIntegrable
    simpa [a, div_self hNpos.ne'] using h
  rw [← hsplit]
  have hterm : ∀ k ∈ Finset.range N,
      ∫ t in a k..a (k + 1), g t ≤ (1 / (N : ℝ)) * g (a k) := by
    intro k _
    have hak : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hNpos.le
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hak
      hg.intervalIntegrable intervalIntegrable_const fun t ht ↦ hg ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hdiff : a (k + 1) - a k = 1 / (N : ℝ) := by
      dsimp [a]; push_cast; rw [add_div, add_sub_cancel_left]
    rwa [hdiff] at hle
  have hsumle : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t ≤
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g (a k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hshift : ∑ k ∈ Finset.range N, g (a k) =
      g (a 0) + (∑ k ∈ Finset.range N, g (a (k + 1))) - g (a N) := by
    have h1' : ∑ k ∈ Finset.range N, g (a (k + 1)) + g (a 0) =
        ∑ k ∈ Finset.range (N + 1), g (a k) := by
      rw [Finset.sum_range_succ', add_comm]
    have h2' : ∑ k ∈ Finset.range (N + 1), g (a k) =
        ∑ k ∈ Finset.range N, g (a k) + g (a N) := Finset.sum_range_succ _ N
    linarith
  have hg0 : g (a 0) ≤ 1 := h1 _
  have hgN : 0 ≤ g (a N) := h0 _
  have hbound : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g (a k) ≤
      (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, g (a (k + 1))) + 1 / (N : ℝ) := by
    rw [hshift]
    have : g (a 0) + (∑ k ∈ Finset.range N, g (a (k + 1))) - g (a N) ≤
        (∑ k ∈ Finset.range N, g (a (k + 1))) + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (one_div_nonneg.2 hNpos.le)
    linarith
  exact hsumle.trans hbound

private lemma lower_riemann_le_antitone_integral {g : ℝ → ℝ} (hg : Antitone g)
    {N : ℕ} (hN : 0 < N) :
    (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, g (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ≤
      ∫ t in (0 : ℝ)..1, g t := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsplit : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (f := g) (μ := MeasureTheory.volume) fun _ _ ↦ hg.intervalIntegrable
    simpa [a, div_self hNpos.ne'] using h
  rw [← hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hak : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hNpos.le
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hak
    intervalIntegrable_const hg.intervalIntegrable fun t ht ↦ hg ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hdiff : a (k + 1) - a k = 1 / (N : ℝ) := by
    dsimp [a]; push_cast; rw [add_div, add_sub_cancel_left]
  rwa [hdiff] at hle

/-- Choquet integration is Scott-continuous in the valuation argument `ν`. -/
theorem scottContinuous_choquetIntegral_left (f : X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    ScottContinuous (fun ν : SubprobValuation X ↦ choquetIntegral ν f hf) := by
  intro S hne hdir u hu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ν, hνS, rfl⟩; exact choquetIntegral_mono_left (hu.1 hνS) f hf
  · intro b hb
    apply Subtype.coe_le_coe.1
    by_contra hlt; push Not at hlt
    let ε : ℝ := (choquetIntegral u f hf : ℝ) - (b : ℝ)
    have hε : 0 < ε := sub_pos.2 hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      subst hN0; simp at hN; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hinv : 1 / (N : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hNreal (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hε).1 hN; linarith
    have hup := antitone_integral_le_upper_riemann
      (antitone_valuation_superlevel u f hf)
      (fun t ↦ (u (superlevelOpen f hf t)).2.1)
      (fun t ↦ (u (superlevelOpen f hf t)).2.2) hNpos
    let pts : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hex : ∀ k ∈ Finset.range N, ∃ ν ∈ S,
        (u (superlevelOpen f hf (pts k)) : ℝ) - ε / 2 <
          (ν (superlevelOpen f hf (pts k)) : ℝ) := by
      intro k _
      obtain ⟨_, ⟨ν, hνS, rfl⟩, hν⟩ := exists_gt_sub_of_lub_Icc (hne.image _)
        (isLUB_apply_of_directed hne hdir hu (superlevelOpen f hf (pts k))) (half_pos hε)
      exact ⟨ν, hνS, hν⟩
    have hcommon : ∀ t : Finset ℕ, t ⊆ Finset.range N →
        ∃ ν ∈ S, ∀ k ∈ t,
          (u (superlevelOpen f hf (pts k)) : ℝ) - ε / 2 <
            (ν (superlevelOpen f hf (pts k)) : ℝ) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; rcases hne with ⟨ν₀, hν₀⟩; exact ⟨ν₀, hν₀, fun _ h ↦ by simp at h⟩
      | insert a t ha ih =>
        intro hts
        obtain ⟨ν₁, hν₁, h₁⟩ := ih (fun k hk ↦ hts (Finset.mem_insert_of_mem hk))
        obtain ⟨ν₂, hν₂, h₂⟩ := hex a (hts (Finset.mem_insert_self a t))
        obtain ⟨ν, hνS, h₁ν, h₂ν⟩ := hdir ν₁ hν₁ ν₂ hν₂
        refine ⟨ν, hνS, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hkt
        · exact lt_of_lt_of_le h₂ (Subtype.coe_le_coe.2 (h₂ν _))
        · exact lt_of_lt_of_le (h₁ k hkt) (Subtype.coe_le_coe.2 (h₁ν _))
    obtain ⟨ν, hνS, hν⟩ := hcommon (Finset.range N) (Finset.Subset.refl _)
    have hsumlt : ∑ k ∈ Finset.range N, ((u (superlevelOpen f hf (pts k)) : ℝ) - ε / 2) <
        ∑ k ∈ Finset.range N, (ν (superlevelOpen f hf (pts k)) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hNpos.ne') hν
    have hsum_sub : (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, ((u (superlevelOpen f hf (pts k)) : ℝ) - ε / 2) =
        (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, (u (superlevelOpen f hf (pts k)) : ℝ)) - ε / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1; field_simp
    have hlow := lower_riemann_le_antitone_integral (antitone_valuation_superlevel ν f hf) hNpos
    have hνb : (choquetIntegral ν f hf : ℝ) ≤ (b : ℝ) :=
      Subtype.coe_le_coe.2 (hb ⟨ν, hνS, rfl⟩)
    rw [coe_choquetIntegral] at hνb
    have hmul : (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, ((u (superlevelOpen f hf (pts k)) : ℝ) - ε / 2) <
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, (ν (superlevelOpen f hf (pts k)) : ℝ) :=
      mul_lt_mul_of_pos_left hsumlt (one_div_pos.2 hNreal)
    dsimp [ε] at hinv hsum_sub hmul
    rw [coe_choquetIntegral] at hinv hsum_sub hmul
    linarith

/-- Choquet integration is Scott-continuous in the integrand `f : ScottContinuousHom D [0, 1]`. -/
theorem scottContinuous_choquetIntegral_right {D : Type u} [PartialOrder D]
    (ν : DcpoSubprobValuation D) :
    ScottContinuous (fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦
      choquetIntegral ν (fun x : Topology.WithScott D ↦ f (Topology.WithScott.ofScott x))
        (isOpen_superlevel_of_scottContinuous f.scottContinuous)) := by
  intro S hne hdir u hu
  let toF (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
      Topology.WithScott D → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ f (Topology.WithScott.ofScott x)
  have hopen (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
      ∀ t : ℝ, IsOpen {x : Topology.WithScott D | t < (toF f x : ℝ)} :=
    isOpen_superlevel_of_scottContinuous f.scottContinuous
  have hpw : ∀ x : D, IsLUB ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦ f x) '' S)
      (u x) := by
    intro x
    let u₀ : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) :=
      Order.directedSup S hne hdir
    have hu_eq : u = u₀ := hu.unique (Order.isLUB_directedSup hne hdir)
    subst hu_eq
    have hlu : ∀ y : D, IsLUB ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦ f y) '' S)
        (Order.directedSup ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦ f y) '' S)
          (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h y))) :=
      fun y ↦ Order.isLUB_directedSup _ _
    let wfun : D → Set.Icc (0 : ℝ) 1 := fun y ↦
      Order.directedSup ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦ f y) '' S)
        (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h y))
    have hwsc : ScottContinuous wfun := by
      intro E hEne hEdir d hEd
      refine ⟨?_, ?_⟩
      · rintro _ ⟨e, he, rfl⟩
        exact (hlu e).2 <| by
          rintro _ ⟨f, hf, rfl⟩
          exact (f.monotone (hEd.1 he)).trans ((hlu d).1 ⟨f, hf, rfl⟩)
      · intro b hb
        exact (hlu d).2 <| by
          rintro _ ⟨f, hf, rfl⟩
          exact (f.scottContinuous hEne hEdir hEd).2 <| by
            rintro _ ⟨e, he, rfl⟩
            exact ((hlu e).1 ⟨f, hf, rfl⟩).trans (hb ⟨e, he, rfl⟩)
    let w : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) := ⟨wfun, hwsc⟩
    have hw_lub : IsLUB S w :=
      ⟨fun f hf y ↦ (hlu y).1 ⟨f, hf, rfl⟩,
       fun b hb y ↦ (hlu y).2 (by rintro _ ⟨f, hf, rfl⟩; exact hb hf y)⟩
    have hwu : u₀ = w := (Order.isLUB_directedSup hne hdir).unique hw_lub
    rw [hwu]; exact hlu x
  have hsuper_lub : ∀ t : ℝ,
      IsLUB ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦
        superlevelOpen (toF f) (hopen f) t) '' S)
        (superlevelOpen (toF u) (hopen u) t) := by
    intro t
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hfS, rfl⟩ x hx
      exact lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (hu.1 hfS (Topology.WithScott.ofScott x)))
    · intro W hW x hx
      have hpos : 0 < (u (Topology.WithScott.ofScott x) : ℝ) - t := sub_pos.2 hx
      obtain ⟨_, ⟨f, hfS, rfl⟩, hf⟩ :=
        exists_gt_sub_of_lub_Icc (hne.image _) (hpw (Topology.WithScott.ofScott x)) hpos
      have hxf : x ∈ superlevelOpen (toF f) (hopen f) t := by
        change t < (f (Topology.WithScott.ofScott x) : ℝ); linarith
      exact hW ⟨f, hfS, rfl⟩ hxf
  have hval_lub : ∀ t : ℝ,
      IsLUB ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦
        ν (superlevelOpen (toF f) (hopen f) t)) '' S)
        (ν (superlevelOpen (toF u) (hopen u) t)) := by
    intro t
    have hdirO : DirectedOn (· ≤ ·)
        ((fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦
          superlevelOpen (toF f) (hopen f) t) '' S) :=
      directedOn_image.mpr (hdir.mono fun f₁ f₂ h x hx ↦
        lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (h (Topology.WithScott.ofScott x))))
    have hres := ν.scottContinuous (hne.image _) hdirO (hsuper_lub t)
    simpa [Set.image_image] using hres
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hfS, rfl⟩
    exact choquetIntegral_mono_right ν (hopen f) (hopen u) fun x ↦ hu.1 hfS _
  · intro b hb
    apply Subtype.coe_le_coe.1
    by_contra hlt; push Not at hlt
    let ε : ℝ := (choquetIntegral ν (toF u) (hopen u) : ℝ) - (b : ℝ)
    have hε : 0 < ε := sub_pos.2 hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      subst hN0; simp at hN; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hinv : 1 / (N : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hNreal (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hε).1 hN; linarith
    have hup := antitone_integral_le_upper_riemann
      (antitone_valuation_superlevel ν (toF u) (hopen u))
      (fun t ↦ (ν (superlevelOpen (toF u) (hopen u) t)).2.1)
      (fun t ↦ (ν (superlevelOpen (toF u) (hopen u) t)).2.2) hNpos
    let pts : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hex : ∀ k ∈ Finset.range N, ∃ f ∈ S,
        (ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ) - ε / 2 <
          (ν (superlevelOpen (toF f) (hopen f) (pts k)) : ℝ) := by
      intro k _
      obtain ⟨_, ⟨f, hfS, rfl⟩, hf⟩ := exists_gt_sub_of_lub_Icc (hne.image _)
        (hval_lub (pts k)) (half_pos hε)
      exact ⟨f, hfS, hf⟩
    have hcommon : ∀ t : Finset ℕ, t ⊆ Finset.range N →
        ∃ f ∈ S, ∀ k ∈ t,
          (ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ) - ε / 2 <
            (ν (superlevelOpen (toF f) (hopen f) (pts k)) : ℝ) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; rcases hne with ⟨f₀, hf₀⟩; exact ⟨f₀, hf₀, fun _ h ↦ by simp at h⟩
      | insert a t ha ih =>
        intro hts
        obtain ⟨f₁, hf₁, h₁⟩ := ih (fun k hk ↦ hts (Finset.mem_insert_of_mem hk))
        obtain ⟨f₂, hf₂, h₂⟩ := hex a (hts (Finset.mem_insert_self a t))
        obtain ⟨f, hfS, h₁f, h₂f⟩ := hdir f₁ hf₁ f₂ hf₂
        refine ⟨f, hfS, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hkt
        · exact lt_of_lt_of_le h₂ <| Subtype.coe_le_coe.2 <|
            ν.monotone fun x hx ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (h₂f _))
        · exact lt_of_lt_of_le (h₁ k hkt) <| Subtype.coe_le_coe.2 <|
            ν.monotone fun x hx ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.2 (h₁f _))
    obtain ⟨f, hfS, hf⟩ := hcommon (Finset.range N) (Finset.Subset.refl _)
    have hsumlt : ∑ k ∈ Finset.range N,
          ((ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ) - ε / 2) <
        ∑ k ∈ Finset.range N, (ν (superlevelOpen (toF f) (hopen f) (pts k)) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hNpos.ne') hf
    have hsum_sub : (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, ((ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ) - ε / 2) =
        (1 / (N : ℝ)) *
          (∑ k ∈ Finset.range N, (ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ)) - ε / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1; field_simp
    have hlow := lower_riemann_le_antitone_integral
      (antitone_valuation_superlevel ν (toF f) (hopen f)) hNpos
    have hfb : (choquetIntegral ν (toF f) (hopen f) : ℝ) ≤ (b : ℝ) :=
      Subtype.coe_le_coe.2 (hb ⟨f, hfS, rfl⟩)
    rw [coe_choquetIntegral] at hfb
    have hmul : (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, ((ν (superlevelOpen (toF u) (hopen u) (pts k)) : ℝ) - ε / 2) <
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          (ν (superlevelOpen (toF f) (hopen f) (pts k)) : ℝ) :=
      mul_lt_mul_of_pos_left hsumlt (one_div_pos.2 hNreal)
    dsimp [ε] at hinv hsum_sub hmul
    rw [coe_choquetIntegral] at hinv hsum_sub hmul
    linarith

/-- Convenience wrapper for Choquet integration of a `ScottContinuousHom D [0, 1]` against a
subprobability valuation `ν : DcpoSubprobValuation D`. -/
noncomputable def choquetIntegralScott {D : Type u} [PartialOrder D]
    (ν : DcpoSubprobValuation D)
    (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) : Set.Icc (0 : ℝ) 1 :=
  choquetIntegral ν (fun x : Topology.WithScott D ↦ f (Topology.WithScott.ofScott x))
    (isOpen_superlevel_of_scottContinuous f.scottContinuous)

theorem choquetIntegralScott_def {D : Type u} [PartialOrder D]
    (ν : DcpoSubprobValuation D) (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    choquetIntegralScott ν f =
      choquetIntegral ν (fun x : Topology.WithScott D ↦ f (Topology.WithScott.ofScott x))
        (isOpen_superlevel_of_scottContinuous f.scottContinuous) := by rfl

@[simp, grind =] theorem choquetIntegralScott_zero {D : Type u} [PartialOrder D]
    (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    choquetIntegralScott (zero : DcpoSubprobValuation D) f = 0 :=
  choquetIntegral_zero _ _

@[simp, grind =] theorem choquetIntegralScott_dirac {D : Type u} [PartialOrder D]
    (x : D) (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    choquetIntegralScott (dirac (Topology.WithScott.toScott x)) f = f x :=
  choquetIntegral_dirac _ _ _

theorem choquetIntegralScott_convComb {D : Type u} [PartialOrder D]
    (r : Set.Icc (0 : ℝ) 1) (ν₁ ν₂ : DcpoSubprobValuation D)
    (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    choquetIntegralScott (BarycentricAlgebra.convComb r ν₁ ν₂) f =
      BarycentricAlgebra.convComb r (choquetIntegralScott ν₁ f) (choquetIntegralScott ν₂ f) :=
  choquetIntegral_convComb r ν₁ ν₂ _ _

theorem choquetIntegralScott_finSum {D : Type u} [PartialOrder D]
    {ι : Type*} (s : Finset ι) (w : ι → Set.Icc (0 : ℝ) 1)
    (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1) (ν : ι → DcpoSubprobValuation D)
    (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    (choquetIntegralScott (finSum s w hw ν) f : ℝ) =
      ∑ i ∈ s, (w i : ℝ) * (choquetIntegralScott (ν i) f : ℝ) :=
  choquetIntegral_finSum s w hw ν _ _

theorem scottContinuous_choquetIntegralScott_left {D : Type u} [PartialOrder D]
    (f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1)) :
    ScottContinuous (fun ν : DcpoSubprobValuation D ↦ choquetIntegralScott ν f) :=
  scottContinuous_choquetIntegral_left _ _

theorem scottContinuous_choquetIntegralScott_right {D : Type u} [PartialOrder D]
    (ν : DcpoSubprobValuation D) :
    ScottContinuous (fun f : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) ↦
      choquetIntegralScott ν f) :=
  scottContinuous_choquetIntegral_right ν

end Choquet

end SubprobValuation

/-! ### 5. Non-Degeneracy Witnesses -/

/-- A nontrivial two-point discrete subprobability distribution on `Fin 2`. -/
theorem exists_nontrivial_discreteSubprobDist_fin2 :
    ∃ g : DiscreteSubprobDist (Fin 2), g ≠ DiscreteSubprobDist.zero :=
  ⟨DiscreteSubprobDist.dirac 0, fun h ↦ by
    have h0 := congrArg (fun d : DiscreteSubprobDist (Fin 2) ↦ (d 0 : ℝ)) h
    simp at h0⟩

/-- On the discrete two-point space `Bool`, Dirac valuations are distinct from `zero`. -/
theorem dirac_ne_zero_bool :
    (SubprobValuation.dirac true : SubprobValuation Bool) ≠ SubprobValuation.zero := fun h ↦ by
  have h1 := congrArg (fun ν : SubprobValuation Bool ↦ (ν ⊤ : ℝ)) h
  simp at h1

end Order
