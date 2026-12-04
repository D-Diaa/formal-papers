/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.Stationary
public import PaperLib.Order.Ideal.Basic

/-!
# Katětov Order on Set Ideals and Ideal Ultrafilters

This module develops the Katětov preorder (`Order.Ideal.KatetovLe`) on ideals over power sets
(`Order.Ideal (Set α)`), together with its basic preorder, monotonicity, and properness transfer
properties, its duality with filter pushforwards (`Filter.map f G ≤ F`) and ultrafilter
Rudin–Keisler reducibility (`Ultrafilter.map f U = V`) via `Filter.negligibleIdeal`, and
ideal-avoiding filters and ultrafilters (`Filter.IsIdealUltrafilterOn` and
`Filter.IsIdealUltrafilter`). Non-vacuity and sharpness witnesses are proved for the finite ideal
`Order.Ideal.finite ℕ`, principal ideals, and the natural density-zero ideal
`Order.Ideal.densityZero`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.Ideal.KatetovLe`: the Katětov preorder `I.KatetovLe J` on ideals over power sets, holding
  when there exists `f : β → α` such that `f ⁻¹' A ∈ J` for all `A ∈ I`.
- `Filter.IsIdealUltrafilterOn`: predicate expressing that a filter `F : Filter β` avoids an
  ideal `I : Order.Ideal (Set α)` (`¬ I.KatetovLe F.negligibleIdeal`).
- `Filter.IsIdealUltrafilter`: specialization of ideal avoidance to ultrafilters `U : Ultrafilter ℕ`
  (`I`-ultrafilters).

## Main results

- `Order.Ideal.katetovLe_def`, `Order.Ideal.katetovLe_iff`, `Order.Ideal.KatetovLe.refl`,
  `Order.Ideal.KatetovLe.trans`, `Order.Ideal.KatetovLe.of_le`,
  `Order.Ideal.KatetovLe.mono_left`, `Order.Ideal.KatetovLe.mono_right`,
  `Order.Ideal.KatetovLe.isProper`, `Order.Ideal.katetovLe_bot`, `Order.Ideal.katetovLe_top`,
  `Order.Ideal.not_katetovLe_top_of_isProper`: the Katětov preorder on set ideals and its
  order-theoretic and properness API.
- `Order.Ideal.katetovLe_negligibleIdeal_iff`,
  `Order.Ideal.katetovLe_negligibleIdeal_right_iff`,
  `Filter.exists_map_le_of_katetovLe`, `Ultrafilter.katetovLe_negligibleIdeal_iff`,
  `Ultrafilter.exists_map_eq_of_katetovLe`: duality between Katětov reducibility of negligible
  ideals, filter pushforwards, and ultrafilter Rudin–Keisler reducibility.
- `Filter.isIdealUltrafilterOn_def`, `Filter.isIdealUltrafilterOn_iff`,
  `Filter.isIdealUltrafilterOn_iff_forall_not_map_le`,
  `Filter.isIdealUltrafilterOn_iff_forall_isPositiveSet`,
  `Filter.IsIdealUltrafilterOn.of_katetovLe`, `Filter.IsIdealUltrafilterOn.mono`,
  `Filter.IsIdealUltrafilterOn.mono_filter`,
  `Filter.IsIdealUltrafilterOn.ultrafilter_iff_forall_mem`,
  `Filter.IsIdealUltrafilterOn.ultrafilter_iff_forall_image_mem`,
  `Filter.isIdealUltrafilter_def`, `Filter.isIdealUltrafilter_iff`,
  `Filter.isIdealUltrafilter_iff_isIdealUltrafilterOn`,
  `Filter.isIdealUltrafilter_iff_forall_mem`, `Filter.isIdealUltrafilter_iff_forall_image_mem`,
  `Filter.IsIdealUltrafilter.of_katetovLe`, `Filter.IsIdealUltrafilter.mono`: characterizations
  and monotonicity of ideal-avoiding filters and `I`-ultrafilters.
- `Order.Ideal.katetovLe_finite_nat_self`,
  `Order.Ideal.not_katetovLe_finite_nat_principal_empty`,
  `Order.Ideal.finite_katetovLe_densityZero`,
  `Order.Ideal.not_katetovLe_densityZero_finite_nat`,
  `Filter.isIdealUltrafilter_finite_iff_exists_pure`, `Filter.isIdealUltrafilter_finite_pure`,
  `Filter.not_isIdealUltrafilter_finite_hyperfilter`, `Filter.isIdealUltrafilter_top`,
  `Filter.not_isIdealUltrafilter_bot`: non-vacuity and strict separation witnesses.

## References

- M. Katětov, *Products of filters*, Comment. Math. Univ. Carolin. (1968).
- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer (1974),
  `doi:10.1007/978-3-642-65780-1`.
- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters
  (1995), `doi:10.1201/9781439863466`.
- I. Farah, *Analytic quotients: theory of liftings for quotients over analytic ideals on the
  integers*, Mem. Amer. Math. Soc. (2000), `doi:10.1090/memo/0702`.
- M. Hrušák, *Combinatorics of filters and ideals*, Contemp. Math., Amer. Math. Soc. (2011),
  `doi:10.1090/conm/533/10503`.

## Tags

Katětov order, set ideals, negligible ideal, ideal ultrafilters, Rudin–Keisler reducibility
-/

public section

open Filter Set

universe u v w

section KatetovOrder

namespace Order.Ideal

/-- The Katětov preorder `I.KatetovLe J` on ideals over power sets: there exists a map
`f : β → α` pulling every member of `I` back into `J`. -/
@[expose]
def KatetovLe {α : Type u} {β : Type v}
    (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) : Prop :=
  ∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J

/-- Definitional equality unfolding `Order.Ideal.KatetovLe`. -/
theorem katetovLe_def {α : Type u} {β : Type v}
    (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) :
    I.KatetovLe J = (∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.KatetovLe`. -/
@[simp, grind =]
theorem katetovLe_iff {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} :
    I.KatetovLe J ↔ ∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J :=
  Iff.rfl

/-- Reflexivity of the Katětov preorder on set ideals. -/
theorem KatetovLe.refl {α : Type u} (I : Order.Ideal (Set α)) : I.KatetovLe I :=
  ⟨id, fun _ hA ↦ hA⟩

/-- Transitivity of the Katětov preorder on set ideals. -/
theorem KatetovLe.trans {α : Type u} {β : Type v} {γ : Type w}
    {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} {K : Order.Ideal (Set γ)}
    (hIJ : I.KatetovLe J) (hJK : J.KatetovLe K) :
    I.KatetovLe K := by
  obtain ⟨f, hf⟩ := katetovLe_iff.mp hIJ
  obtain ⟨g, hg⟩ := katetovLe_iff.mp hJK
  exact ⟨f ∘ g, fun A hA ↦ hg (f ⁻¹' A) (hf A hA)⟩

/-- Inclusion of ideals on the same carrier implies Katětov reducibility. -/
theorem KatetovLe.of_le {α : Type u} {I J : Order.Ideal (Set α)} (hIJ : I ≤ J) :
    I.KatetovLe J :=
  ⟨id, fun _ hA ↦ hIJ hA⟩

/-- Passing to a smaller ideal on the left preserves Katětov reducibility. -/
theorem KatetovLe.mono_left {α : Type u} {β : Type v}
    {I' I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hI : I' ≤ I) (hIJ : I.KatetovLe J) :
    I'.KatetovLe J :=
  (KatetovLe.of_le hI).trans hIJ

/-- Passing to a larger ideal on the right preserves Katětov reducibility. -/
theorem KatetovLe.mono_right {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {J J' : Order.Ideal (Set β)}
    (hJ : J ≤ J') (hIJ : I.KatetovLe J) :
    I.KatetovLe J' :=
  hIJ.trans (KatetovLe.of_le hJ)

/-- Properness transfers downward along Katětov reducibility: if `I.KatetovLe J` and `J` is
proper, then `I` is proper. -/
theorem KatetovLe.isProper {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (hIJ : I.KatetovLe J) (hJ : J.IsProper) :
    I.IsProper := by
  obtain ⟨f, hf⟩ := katetovLe_iff.mp hIJ
  refine isProper_iff_top_notMem.mpr fun htop ↦ hJ.top_notMem ?_
  have huniv : (Set.univ : Set α) ∈ I := htop
  simpa only [Set.top_eq_univ, Set.preimage_univ] using hf Set.univ huniv

/-- On a nonempty carrier `α`, the bottom ideal `⊥` is Katětov-below every ideal on `Set β`. -/
theorem katetovLe_bot {α : Type u} {β : Type v} [Nonempty α] (J : Order.Ideal (Set β)) :
    (⊥ : Order.Ideal (Set α)).KatetovLe J := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun _ ↦ a, fun A hA ↦ ?_⟩
  have hbot : A = ∅ := by
    change A ∈ (Order.Ideal.principal (∅ : Set α)) at hA
    rwa [mem_principal, Set.subset_empty_iff] at hA
  subst hbot
  simpa only [Set.preimage_empty, Set.bot_eq_empty] using J.bot_mem

/-- On a nonempty carrier `α`, every ideal on `Set α` is Katětov-below the top ideal `⊤` on
`Set β`. -/
theorem katetovLe_top {α : Type u} {β : Type v} [Nonempty α] (I : Order.Ideal (Set α)) :
    I.KatetovLe (⊤ : Order.Ideal (Set β)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨fun _ ↦ a, fun _ _ ↦ trivial⟩

/-- No proper ideal `J` can lie Katětov-above the top ideal `⊤`. -/
theorem not_katetovLe_top_of_isProper {α : Type u} {β : Type v}
    {J : Order.Ideal (Set β)} (hJ : J.IsProper) :
    ¬ (⊤ : Order.Ideal (Set α)).KatetovLe J :=
  fun h ↦ (h.isProper hJ).top_notMem trivial

end Order.Ideal

end KatetovOrder

section FilterDuality

namespace Order.Ideal

/-- Katětov reducibility between negligible ideals `F.negligibleIdeal` and `G.negligibleIdeal`
is equivalent to the existence of a map pushing `G` into `F`. -/
theorem katetovLe_negligibleIdeal_iff {α : Type u} {β : Type v}
    {F : Filter α} {G : Filter β} :
    F.negligibleIdeal.KatetovLe G.negligibleIdeal ↔ ∃ f : β → α, Filter.map f G ≤ F := by
  rw [katetovLe_iff]
  refine exists_congr fun f ↦ ⟨fun hf A hAF ↦ ?_, fun hf A hAF ↦ ?_⟩
  · have hAc : Aᶜ ∈ F.negligibleIdeal := by
      rw [Filter.mem_negligibleIdeal_iff, compl_compl]
      exact hAF
    have hpre := hf Aᶜ hAc
    rw [Filter.mem_negligibleIdeal_iff, ← Set.preimage_compl, compl_compl] at hpre
    exact hpre
  · rw [Filter.mem_negligibleIdeal_iff, ← Set.preimage_compl]
    exact hf hAF

/-- Katětov reducibility from an arbitrary ideal `I` into `G.negligibleIdeal` is equivalent to
the existence of a map pushing `G` into `I.complFilter`. -/
theorem katetovLe_negligibleIdeal_right_iff {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {G : Filter β} :
    I.KatetovLe G.negligibleIdeal ↔ ∃ f : β → α, Filter.map f G ≤ I.complFilter := by
  have heq : I.complFilter.negligibleIdeal = I := Order.Ideal.negligibleIdeal_complFilter I
  nth_rw 1 [← heq]
  exact katetovLe_negligibleIdeal_iff

end Order.Ideal

namespace Filter

/-- From Katětov reducibility `F.negligibleIdeal.KatetovLe G.negligibleIdeal`, extract a map
`f : β → α` satisfying `Filter.map f G ≤ F`. -/
theorem exists_map_le_of_katetovLe {α : Type u} {β : Type v} {F : Filter α} {G : Filter β}
    (h : F.negligibleIdeal.KatetovLe G.negligibleIdeal) :
    ∃ f : β → α, Filter.map f G ≤ F :=
  Order.Ideal.katetovLe_negligibleIdeal_iff.mp h

end Filter

namespace Ultrafilter

/-- Katětov reducibility between the negligible ideals of two ultrafilters `V : Ultrafilter α`
and `U : Ultrafilter β` is equivalent to Rudin–Keisler reducibility `∃ f : β → α,
Ultrafilter.map f U = V`. -/
theorem katetovLe_negligibleIdeal_iff {α : Type u} {β : Type v}
    {V : Ultrafilter α} {U : Ultrafilter β} :
    (V : Filter α).negligibleIdeal.KatetovLe (U : Filter β).negligibleIdeal ↔
      ∃ f : β → α, Ultrafilter.map f U = V := by
  rw [Order.Ideal.katetovLe_negligibleIdeal_iff]
  refine exists_congr fun f ↦ ?_
  rw [← Ultrafilter.coe_map, Ultrafilter.coe_le_coe]

/-- From Katětov reducibility `(V : Filter α).negligibleIdeal.KatetovLe
(U : Filter β).negligibleIdeal` between ultrafilters, extract a map `f : β → α` pushing `U`
onto `V`. -/
theorem exists_map_eq_of_katetovLe {α : Type u} {β : Type v}
    {V : Ultrafilter α} {U : Ultrafilter β}
    (h : (V : Filter α).negligibleIdeal.KatetovLe (U : Filter β).negligibleIdeal) :
    ∃ f : β → α, Ultrafilter.map f U = V :=
  katetovLe_negligibleIdeal_iff.mp h

end Ultrafilter

end FilterDuality

section IdealUltrafilters

namespace Filter

/-- A filter `F` on `β` avoids an ideal `I` on `Set α` (the general filter form of an
`I`-ultrafilter) if `I` is not Katětov-reducible to `F.negligibleIdeal`. -/
@[expose]
def IsIdealUltrafilterOn {α : Type u} {β : Type v}
    (I : Order.Ideal (Set α)) (F : Filter β) : Prop :=
  ¬ I.KatetovLe F.negligibleIdeal

/-- Definitional equality unfolding `Filter.IsIdealUltrafilterOn`. -/
theorem isIdealUltrafilterOn_def {α : Type u} {β : Type v}
    (I : Order.Ideal (Set α)) (F : Filter β) :
    IsIdealUltrafilterOn I F = (¬ I.KatetovLe F.negligibleIdeal) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsIdealUltrafilterOn`. -/
theorem isIdealUltrafilterOn_iff {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {F : Filter β} :
    IsIdealUltrafilterOn I F ↔ ¬ I.KatetovLe F.negligibleIdeal :=
  Iff.rfl

/-- `IsIdealUltrafilterOn I F` holds if and only if no map `f : β → α` pushes `F` below
`I.complFilter`. -/
theorem isIdealUltrafilterOn_iff_forall_not_map_le {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {F : Filter β} :
    IsIdealUltrafilterOn I F ↔ ∀ f : β → α, ¬ Filter.map f F ≤ I.complFilter := by
  rw [isIdealUltrafilterOn_iff, Order.Ideal.katetovLe_negligibleIdeal_right_iff, not_exists]

/-- `IsIdealUltrafilterOn I F` holds if and only if for every map `f : β → α`, some member
`A ∈ I` has `F`-positive preimage `f ⁻¹' A`. -/
theorem isIdealUltrafilterOn_iff_forall_isPositiveSet {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {F : Filter β} :
    IsIdealUltrafilterOn I F ↔ ∀ f : β → α, ∃ A ∈ I, F.IsPositiveSet (f ⁻¹' A) := by
  rw [isIdealUltrafilterOn_iff, Order.Ideal.katetovLe_iff]
  push Not
  simp only [Filter.isPositiveSet_iff_notMem_negligibleIdeal]

/-- Upward closure of `IsIdealUltrafilterOn` along the Katětov order on ideals: if
`I.KatetovLe I'` and `F` avoids `I`, then `F` avoids `I'`. -/
theorem IsIdealUltrafilterOn.of_katetovLe {α : Type u} {γ : Type w} {β : Type v}
    {I : Order.Ideal (Set α)} {I' : Order.Ideal (Set γ)} {F : Filter β}
    (hII' : I.KatetovLe I') (hI : IsIdealUltrafilterOn I F) :
    IsIdealUltrafilterOn I' F :=
  fun h ↦ hI (hII'.trans h)

/-- Monotonicity of `IsIdealUltrafilterOn` in the ideal argument: if `I ≤ J` and `F` avoids `I`,
then `F` avoids `J`. -/
theorem IsIdealUltrafilterOn.mono {α : Type u} {β : Type v}
    {I J : Order.Ideal (Set α)} {F : Filter β}
    (hIJ : I ≤ J) (hI : IsIdealUltrafilterOn I F) :
    IsIdealUltrafilterOn J F :=
  hI.of_katetovLe (Order.Ideal.KatetovLe.of_le hIJ)

/-- Monotonicity of `IsIdealUltrafilterOn` in the filter argument: if `F ≤ G` and `F` avoids
`I`, then `G` avoids `I`. -/
theorem IsIdealUltrafilterOn.mono_filter {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {F G : Filter β}
    (hFG : F ≤ G) (hF : IsIdealUltrafilterOn I F) :
    IsIdealUltrafilterOn I G :=
  fun h ↦ hF (h.mono_right (Filter.negligibleIdeal_le_iff.mpr hFG))

/-- For an ultrafilter `U : Ultrafilter β`, `IsIdealUltrafilterOn I (U : Filter β)` holds if and
only if every map `f : β → α` pulls some member of `I` back into `U`. -/
theorem IsIdealUltrafilterOn.ultrafilter_iff_forall_mem {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {U : Ultrafilter β} :
    IsIdealUltrafilterOn I (U : Filter β) ↔ ∀ f : β → α, ∃ A ∈ I, f ⁻¹' A ∈ U := by
  rw [isIdealUltrafilterOn_iff_forall_isPositiveSet]
  refine forall_congr' fun f ↦ exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [Filter.isPositiveSet_iff, Ultrafilter.mem_coe, Ultrafilter.compl_notMem_iff]

/-- For an ultrafilter `U : Ultrafilter β`, `IsIdealUltrafilterOn I (U : Filter β)` holds if and
only if every map `f : β → α` sends some member `S ∈ U` into `I`. -/
theorem IsIdealUltrafilterOn.ultrafilter_iff_forall_image_mem {α : Type u} {β : Type v}
    {I : Order.Ideal (Set α)} {U : Ultrafilter β} :
    IsIdealUltrafilterOn I (U : Filter β) ↔ ∀ f : β → α, ∃ S ∈ U, f '' S ∈ I := by
  rw [IsIdealUltrafilterOn.ultrafilter_iff_forall_mem]
  refine forall_congr' fun f ↦ ⟨fun ⟨A, hAI, hpre⟩ ↦ ?_, fun ⟨S, hSU, himg⟩ ↦ ?_⟩
  · exact ⟨f ⁻¹' A, hpre, I.lower (Set.image_preimage_subset f A) hAI⟩
  · exact ⟨f '' S, himg, Filter.mem_of_superset hSU (Set.subset_preimage_image f S)⟩

/-- An ultrafilter `U : Ultrafilter ℕ` is an *`I`-ultrafilter* for an ideal
`I : Order.Ideal (Set α)` if `I` is not Katětov-reducible to `(U : Filter ℕ).negligibleIdeal`. -/
@[expose]
def IsIdealUltrafilter {α : Type u} (I : Order.Ideal (Set α)) (U : Ultrafilter ℕ) : Prop :=
  ¬ I.KatetovLe (U : Filter ℕ).negligibleIdeal

/-- Definitional equality unfolding `Filter.IsIdealUltrafilter`. -/
theorem isIdealUltrafilter_def {α : Type u} (I : Order.Ideal (Set α)) (U : Ultrafilter ℕ) :
    IsIdealUltrafilter I U = (¬ I.KatetovLe (U : Filter ℕ).negligibleIdeal) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsIdealUltrafilter`. -/
theorem isIdealUltrafilter_iff {α : Type u} {I : Order.Ideal (Set α)} {U : Ultrafilter ℕ} :
    IsIdealUltrafilter I U ↔ ¬ I.KatetovLe (U : Filter ℕ).negligibleIdeal :=
  Iff.rfl

/-- Identification of `Filter.IsIdealUltrafilter` with `Filter.IsIdealUltrafilterOn` at
`(U : Filter ℕ)`. -/
@[simp, grind =]
theorem isIdealUltrafilter_iff_isIdealUltrafilterOn {α : Type u}
    {I : Order.Ideal (Set α)} {U : Ultrafilter ℕ} :
    IsIdealUltrafilter I U ↔ IsIdealUltrafilterOn I (U : Filter ℕ) :=
  Iff.rfl

/-- Preimage characterization of `I`-ultrafilters on `ℕ`. -/
theorem isIdealUltrafilter_iff_forall_mem {α : Type u}
    {I : Order.Ideal (Set α)} {U : Ultrafilter ℕ} :
    IsIdealUltrafilter I U ↔ ∀ f : ℕ → α, ∃ A ∈ I, f ⁻¹' A ∈ U :=
  IsIdealUltrafilterOn.ultrafilter_iff_forall_mem

/-- Image characterization of `I`-ultrafilters on `ℕ`: `U` is an `I`-ultrafilter if and only
if every `f : ℕ → α` maps some member `S ∈ U` to a set `f '' S ∈ I`. -/
theorem isIdealUltrafilter_iff_forall_image_mem {α : Type u}
    {I : Order.Ideal (Set α)} {U : Ultrafilter ℕ} :
    IsIdealUltrafilter I U ↔ ∀ f : ℕ → α, ∃ S ∈ U, f '' S ∈ I :=
  IsIdealUltrafilterOn.ultrafilter_iff_forall_image_mem

/-- Upward closure of `IsIdealUltrafilter` along the Katětov order on ideals. -/
theorem IsIdealUltrafilter.of_katetovLe {α : Type u} {γ : Type w}
    {I : Order.Ideal (Set α)} {I' : Order.Ideal (Set γ)} {U : Ultrafilter ℕ}
    (hII' : I.KatetovLe I') (hI : IsIdealUltrafilter I U) :
    IsIdealUltrafilter I' U :=
  IsIdealUltrafilterOn.of_katetovLe hII' hI

/-- Monotonicity of `IsIdealUltrafilter` in the ideal argument: if `I ≤ J` and `U` is an
`I`-ultrafilter, then `U` is a `J`-ultrafilter. -/
theorem IsIdealUltrafilter.mono {α : Type u}
    {I J : Order.Ideal (Set α)} {U : Ultrafilter ℕ}
    (hIJ : I ≤ J) (hI : IsIdealUltrafilter I U) :
    IsIdealUltrafilter J U :=
  IsIdealUltrafilterOn.mono hIJ hI

end Filter

end IdealUltrafilters

section Witnesses

namespace Order.Ideal

/-- Positive reflexivity witness: `Order.Ideal.finite ℕ` is Katětov-reducible to itself. -/
theorem katetovLe_finite_nat_self :
    (PaperLib.Order.Ideal.finite ℕ).KatetovLe (PaperLib.Order.Ideal.finite ℕ) :=
  KatetovLe.refl (PaperLib.Order.Ideal.finite ℕ)

/-- Sharpness witness: `Order.Ideal.finite ℕ` is not Katětov-reducible to the empty principal
ideal on `Fin 2`. -/
theorem not_katetovLe_finite_nat_principal_empty :
    ¬ (PaperLib.Order.Ideal.finite ℕ).KatetovLe
        (Order.Ideal.principal (∅ : Set (Fin 2))) := by
  rw [katetovLe_iff]
  rintro ⟨f, hf⟩
  have hrange : Set.range f ∈ PaperLib.Order.Ideal.finite ℕ :=
    PaperLib.Order.Ideal.mem_finite.mpr (Set.finite_range f)
  have hpre := hf (Set.range f) hrange
  rw [Set.preimage_range, mem_principal] at hpre
  exact Set.notMem_empty (0 : Fin 2) (hpre (Set.mem_univ 0))

/-- Inclusion witness: `Order.Ideal.finite ℕ` is Katětov-below `Order.Ideal.densityZero`. -/
theorem finite_katetovLe_densityZero :
    (PaperLib.Order.Ideal.finite ℕ).KatetovLe Order.Ideal.densityZero :=
  KatetovLe.of_le Order.Ideal.finite_lt_densityZero.le

private lemma upperNaturalDensity_eq_zero_of_prefixCardIcc_le_sqrt_add_one {A : Set ℕ}
    (hcard : ∀ N : ℕ, Dynamics.prefixCardIcc A N ≤ Nat.sqrt N + 1) :
    Dynamics.upperNaturalDensity A = 0 := by
  refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg A)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨M : ℕ, hM⟩ := exists_nat_one_div_lt (half_pos hε)
  have hM_pos : 0 < M + 1 := Nat.succ_pos M
  refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
  refine (Filter.eventually_ge_atTop ((M + 1) ^ 2)).mono fun N hN ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (Nat.one_le_pow 2 (M + 1) hM_pos) hN
    exact_mod_cast this
  have hM_le_sqrt : M + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa only [sq] using hN)
  have hsqrt_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hM_pos hM_le_sqrt
  have hsqrt_sq : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  have hM_le_N : (M + 1 : ℝ) ≤ (N : ℝ) := by
    have h1 : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
    exact_mod_cast h1.trans hN
  have hterm1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
    have h1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤
        (Nat.sqrt N : ℝ) / ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) :=
      div_le_div_of_nonneg_left hsqrt_pos.le (mul_pos hsqrt_pos hsqrt_pos) hsqrt_sq
    have h2 : (Nat.sqrt N : ℝ) / ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) =
        1 / (Nat.sqrt N : ℝ) := by
      field_simp [hsqrt_pos.ne']
    have h3 : 1 / (Nat.sqrt N : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_le_sqrt)
    exact h1.trans (h2.le.trans h3)
  have hterm2 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hM_le_N
  calc (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)
      ≤ ((Nat.sqrt N : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard N) hN_pos.le
    _ = (Nat.sqrt N : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_div _ _ _
    _ ≤ 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := add_le_add hterm1 hterm2
    _ ≤ ε / 2 + ε / 2 := add_le_add hM.le hM.le
    _ = ε := add_halves ε

/-- Strict separation witness: `Order.Ideal.densityZero` is not Katětov-below
`Order.Ideal.finite ℕ`. -/
theorem not_katetovLe_densityZero_finite_nat :
    ¬ Order.Ideal.densityZero.KatetovLe (PaperLib.Order.Ideal.finite ℕ) := by
  rw [katetovLe_iff]
  rintro ⟨f, hf⟩
  -- Step 1: Rule out an infinite fiber `f ⁻¹' {k}`, since `{k} ∈ Order.Ideal.densityZero`.
  by_cases hfib : ∃ k : ℕ, (f ⁻¹' {k}).Infinite
  · obtain ⟨k, hk⟩ := hfib
    have hmem : ({k} : Set ℕ) ∈ Order.Ideal.densityZero :=
      isAdmissible_densityZero.singleton_mem k
    exact hk (PaperLib.Order.Ideal.mem_finite.mp (hf {k} hmem))
  · push Not at hfib
    have hfin : ∀ k : ℕ, (f ⁻¹' {k}).Finite := hfib
    -- Step 2: Deduce `R := Set.range f` is infinite and thin `R` along squares `e (k ^ 2)`.
    let R : Set ℕ := Set.range f
    have hR_inf : R.Infinite := by
      intro hR_fin
      have huniv : (Set.univ : Set ℕ) ⊆ ⋃ k ∈ R, f ⁻¹' {k} := fun n _ ↦
        Set.mem_iUnion₂.mpr ⟨f n, ⟨n, rfl⟩, rfl⟩
      have hU_fin : (⋃ k ∈ R, f ⁻¹' {k}).Finite := hR_fin.biUnion fun k _ ↦ hfin k
      exact Set.infinite_univ (hU_fin.subset huniv)
    let e : ℕ → ℕ := Nat.nth (· ∈ R)
    have he_strict : StrictMono e := Nat.nth_strictMono hR_inf
    let a : ℕ → ℕ := fun k ↦ e (k ^ 2)
    have ha_inj : Function.Injective a := fun k₁ k₂ hk ↦ by
      have hsq : k₁ ^ 2 = k₂ ^ 2 := he_strict.injective hk
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    let A : Set ℕ := Set.range a
    have hA_sub : A ⊆ R := by
      rintro _ ⟨k, rfl⟩
      exact Nat.nth_mem_of_infinite hR_inf (k ^ 2)
    have hA_inf : A.Infinite := Set.infinite_range_of_injective ha_inj
    -- Step 3: `A` has infinite preimage under `f`, yet `A ∈ Order.Ideal.densityZero`.
    have hpre_inf : (f ⁻¹' A).Infinite := by
      intro hpre_fin
      have himg : f '' (f ⁻¹' A) = A := Set.image_preimage_eq_iff.mpr hA_sub
      exact hA_inf (himg ▸ hpre_fin.image f)
    have hA_dens : A ∈ Order.Ideal.densityZero := by
      rw [mem_densityZero_iff]
      refine upperNaturalDensity_eq_zero_of_prefixCardIcc_le_sqrt_add_one fun N ↦ ?_
      have hsub : A ∩ Set.Icc 1 N ⊆ ((Finset.range (Nat.sqrt N + 1)).image a : Set ℕ) := by
        rintro x ⟨⟨k, rfl⟩, _, hxN⟩
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩)
        have hle : k * k ≤ N := by
          have hk2 : k ^ 2 ≤ e (k ^ 2) := he_strict.id_le (k ^ 2)
          simpa only [sq] using hk2.trans hxN
        exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hle)
      calc Dynamics.prefixCardIcc A N
          = (A ∩ Set.Icc 1 N).ncard := Dynamics.prefixCardIcc_def A N
        _ ≤ (((Finset.range (Nat.sqrt N + 1)).image a : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((Finset.range (Nat.sqrt N + 1)).image a).card := Set.ncard_coe_finset _
        _ ≤ (Finset.range (Nat.sqrt N + 1)).card := Finset.card_image_le
        _ = Nat.sqrt N + 1 := Finset.card_range _
    exact hpre_inf (PaperLib.Order.Ideal.mem_finite.mp (hf A hA_dens))

end Order.Ideal

namespace Filter

/-- Characterization of `Order.Ideal.finite ℕ`-ultrafilters: an ultrafilter `U` on `ℕ` is
`(Order.Ideal.finite ℕ)`-avoiding if and only if `U` is principal. -/
theorem isIdealUltrafilter_finite_iff_exists_pure (U : Ultrafilter ℕ) :
    IsIdealUltrafilter (PaperLib.Order.Ideal.finite ℕ) U ↔ ∃ n : ℕ, U = pure n := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases U.le_cofinite_or_eq_pure with hle | hpure
    · exfalso
      apply hU
      rw [Order.Ideal.finite_eq_negligibleIdeal_cofinite ℕ]
      exact Order.Ideal.KatetovLe.of_le (Filter.negligibleIdeal_le_iff.mpr hle)
    · exact hpure
  · rintro ⟨n, rfl⟩
    rw [isIdealUltrafilter_iff_forall_mem]
    intro f
    exact ⟨{f n}, PaperLib.Order.Ideal.mem_finite.mpr (Set.finite_singleton (f n)), rfl⟩

/-- Positive witness: every principal ultrafilter `pure n` on `ℕ` is an
`(Order.Ideal.finite ℕ)`-ultrafilter. -/
theorem isIdealUltrafilter_finite_pure (n : ℕ) :
    IsIdealUltrafilter (PaperLib.Order.Ideal.finite ℕ) (pure n) :=
  (isIdealUltrafilter_finite_iff_exists_pure (pure n)).mpr ⟨n, rfl⟩

/-- Negative witness: `Filter.hyperfilter ℕ` is not an `(Order.Ideal.finite ℕ)`-ultrafilter. -/
theorem not_isIdealUltrafilter_finite_hyperfilter :
    ¬ IsIdealUltrafilter (PaperLib.Order.Ideal.finite ℕ) (Filter.hyperfilter ℕ) := by
  intro h
  obtain ⟨n, hn⟩ := (isIdealUltrafilter_finite_iff_exists_pure (Filter.hyperfilter ℕ)).mp h
  have hmem : ({n} : Set ℕ) ∈ Filter.hyperfilter ℕ := by
    rw [hn]
    rfl
  exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n) hmem

/-- Every ultrafilter on `ℕ` avoids the top ideal `⊤`. -/
theorem isIdealUltrafilter_top {α : Type u} (U : Ultrafilter ℕ) :
    IsIdealUltrafilter (⊤ : Order.Ideal (Set α)) U :=
  Order.Ideal.not_katetovLe_top_of_isProper
    (Filter.isProper_negligibleIdeal_iff.mpr U.neBot)

/-- On a nonempty carrier `α`, no ultrafilter on `ℕ` avoids the bottom ideal `⊥`. -/
theorem not_isIdealUltrafilter_bot {α : Type u} [Nonempty α] (U : Ultrafilter ℕ) :
    ¬ IsIdealUltrafilter (⊥ : Order.Ideal (Set α)) U :=
  not_not.mpr (Order.Ideal.katetovLe_bot (U : Filter ℕ).negligibleIdeal)

end Filter

end Witnesses
